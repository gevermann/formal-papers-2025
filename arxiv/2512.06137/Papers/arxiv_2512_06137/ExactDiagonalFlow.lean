module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Papers.arxiv_2512_06137.Analyticity

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Exact Diagonal Flow, Metric Flattening, and Scale-Ratio Reduction

Exact coordinate reduction and closed-form integration of the entropic free-energy gradient flow
for Schatten-`p` spectral energies in the deep linear network (`arXiv:2512.06137v1`):
`λ`-coordinate metric flattening, gradient-flow system in `λ = σ^{1/N}`, scale-and-ratio `(s, u)`
reductions for `d = 2` and general `d ≥ 2`, finite collision limits and invariance of `u ≡ 1`,
scalar ODE reduction on the isotropic diagonal locus `diagonalChamber d`, hypergeometric and
integral quadratures, and the stationary-equilibrium counterexample to unrestricted quadrature.

## Main declarations

* `Papers.«arxiv-2512.06137».sigmaOfLambda`, `Papers.«arxiv-2512.06137».lambdaOfSigma`,
  `Papers.«arxiv-2512.06137».bijOn_sigmaOfLambda_svChamber`,
  `Papers.«arxiv-2512.06137».chamberMetric_sigmaOfLambda_fderiv`: `N`-th power coordinate map
  between `λ`-coordinates and `σ`-coordinates and flattening of `chamberMetric` to `N ∑ dλ_i^2`.
* `Papers.«arxiv-2512.06137».varphiN`, `Papers.«arxiv-2512.06137».lambdaSystemRHS`,
  `Papers.«arxiv-2512.06137».hasDerivAt_sigma_chamber_flow_iff_lambda`,
  `Papers.«arxiv-2512.06137».hasDerivAt_sigma_schatten_flow_iff_lambda`: pair interaction kernel
  `φ_N` and equivalence between the chamber gradient flow and the `λ`-coordinate ODE system.
* `Papers.«arxiv-2512.06137».diagRatioKernel`, `Papers.«arxiv-2512.06137».scaleRatioLambda`,
  `Papers.«arxiv-2512.06137».hasDerivAt_lambda_system_d2_iff`,
  `Papers.«arxiv-2512.06137».hasDerivAt_lambda_system_scaleRatio_iff`: scale-and-ratio ODE systems
  for `d = 2` and general `d ≥ 2`.
* `Papers.«arxiv-2512.06137».tendsto_varphiN_diag`,
  `Papers.«arxiv-2512.06137».tendsto_diagRatioKernel_one`,
  `Papers.«arxiv-2512.06137».gdRatioRHS_const_one`,
  `Papers.«arxiv-2512.06137».hasDerivAt_scaleRatio_const_one_iff`: collision limits `(N - 1)/(2Na)`
  and `(N - 1)/(2N)` and invariance of the isotropic locus `u ≡ 1`.
* `Papers.«arxiv-2512.06137».schattenEquilibriumSigma`,
  `Papers.«arxiv-2512.06137».schattenEquilibriumScale`,
  `Papers.«arxiv-2512.06137».diagonalQuadrature`,
  `Papers.«arxiv-2512.06137».hasDerivAt_diagonalQuadrature`,
  `Papers.«arxiv-2512.06137».hasDerivAt_vecDiag_schatten_flow_iff_scalar_ode`,
  `Papers.«arxiv-2512.06137».diagonal_quadrature_of_lt`,
  `Papers.«arxiv-2512.06137».diagonal_integral_quadrature_of_ne`: exact scalar ODE on
  `diagonalChamber d`, Gauss `₂F₁` quadrature on `(0, s_⋆)`, and integral quadrature on
  `(0, s_⋆)` and `(s_⋆, ∞)`.
* `Papers.«arxiv-2512.06137».not_exists_quadrature_at_equilibrium`,
  `Papers.«arxiv-2512.06137».not_exists_quadrature_at_schatten_equilibrium`: stationary-trajectory
  counterexamples showing that quadrature requires `s(t) ≠ s_⋆`.

## Source correspondence

* Section 1 (`\label{subsec:results}`, `chen_kotwal_menon-v2.tex`, lines 368–406):
  - Eq. `\label{eq:eq-scale}`: `schattenEquilibriumSigma`, `schattenEquilibriumScale`,
    `schattenEquilibriumScale_rpow_mul`.
  - Eq. `\label{eq:T-def}`: `diagonalQuadrature`.
  - Theorem 1.7 (`\label{thm:diagonal}`, fourth theorem in Section 1; eqs. `\label{eq:s-ode}`,
    `\label{eq:s-quadrature}`): `hasDerivAt_vecDiag_schatten_flow_iff_scalar_ode`,
    `diagonal_quadrature_of_lt`, `diagonal_integral_quadrature_of_ne`,
    `diagonal_integral_quadrature_of_lt`, `diagonal_integral_quadrature_of_gt`,
    `not_exists_quadrature_at_equilibrium`, `not_exists_quadrature_at_schatten_equilibrium`.
* Section 7 (`\label{sec:exact-flow}`, `chen_kotwal_menon-v2.tex`, lines 1681–1828):
  - Eq. `\label{eq:metric-lambda}`: `sigmaOfLambda`, `lambdaOfSigma`,
    `bijOn_sigmaOfLambda_svChamber`, `chamberMetric_sigmaOfLambda_fderiv`.
  - Lemma 7.1 (`\label{lem:lambda-flow}`, eqs. `\label{eq:lambda-gradflow}`,
    `\label{eq:lambda-system}`): `varphiN`, `lambdaSystemRHS`,
    `hasDerivAt_sigma_chamber_flow_iff_lambda`, `hasDerivAt_sigma_schatten_flow_iff_lambda`,
    `lambdaSystemRHS_of_distinct`.
  - Eq. `\label{eq:scale-ratio}`: `scaleRatioLambda`, `scaleRatioLambda_mem_svChamber_iff`.
  - Lemma 7.2 (`\label{lem:d2}`, eqs. `\label{eq:d2-s}`, `\label{eq:d2-u}`): `diagRatioKernel`,
    `hasDerivAt_lambda_system_d2_iff`, `hasDerivAt_lambda_system_d2_of_ne_one_iff`.
  - Eq. `\label{eq:varphiN}` & Lemma 7.3 (`\label{lem:gd}`, eqs. `\label{eq:gd-s}`,
    `\label{eq:gd-ui}`): `gdScaleRHS`, `gdRatioRHS`, `hasDerivAt_lambda_system_scaleRatio_iff`,
    `hasDerivAt_lambda_system_scaleRatio_of_distinct_iff`.
  - Lemma 7.4 (`\label{lem:collisions}`, eqs. `\label{eq:varphi-limit}`,
    `\label{eq:diag-kernel-limit}`): `tendsto_varphiN_diag`, `tendsto_varphiN_offDiag`,
    `tendsto_diagRatioKernel_one`, `gdRatioRHS_const_one`, `hasDerivAt_scaleRatio_const_one_iff`.
  - Eqs. `\label{eq:s-ode-from-gd}`, `\label{eq:s-separate}`, `\label{eq:z-separate}`,
    `\label{eq:hypergeo-primitive}`: `hasDerivAt_hypergeometric_primitive`,
    `hasDerivAt_diagonalQuadrature`, `diagonal_integral_eq_z_integral`.

## Formalization notes

* In `\label{thm:diagonal}` (`chen_kotwal_menon-v2.tex`, lines 400–404, `arXiv:2512.06137v1`), the
  quadrature `t - t_0 = 𝒯(s(t)) - 𝒯(s_0)` is stated for every solution of
  `s' = -s^{ν - 1} + s_⋆^ν / s` with `s(t_0) = s_0 > 0`. At the stationary equilibrium initial
  datum `s_0 = s_⋆ > 0`, the constant trajectory `s(t) ≡ s_⋆` solves the scalar ODE for all `t`,
  whereas `T(s(t)) - T(s(0)) = 0 ≠ t` for every `t ≠ 0` and every function `T : ℝ → ℝ`
  (`not_exists_quadrature_at_equilibrium`, `not_exists_quadrature_at_schatten_equilibrium`), and
  the Gauss series `₂F₁(1, 2/ν; 1 + 2/ν; (s / s_⋆)^ν)` has unit radius of convergence
  `|(s / s_⋆)^ν| < 1`. Separating variables requires `s(t) ≠ s_⋆`, giving the exact `₂F₁`
  quadrature on `0 < s(t) < s_⋆` (`diagonal_quadrature_of_lt`) and the integral quadrature
  `t - t_0 = ∫_{s(t_0)}^{s(t)} u / (s_⋆^ν - u^ν) du` on both `(0, s_⋆)` and `(s_⋆, ∞)`
  (`diagonal_integral_quadrature_of_ne`).
-/

public section

namespace Papers.arxiv_2512_06137

open Filter Finset Polynomial Topology
open scoped BigOperators

private lemma rpow_sub_one_mul {x : ℝ} (hx : 0 < x) (a : ℝ) : x ^ (a - 1) * x = x ^ a := by
  have h := Real.rpow_add hx (a - 1) 1
  rwa [sub_add_cancel, Real.rpow_one, eq_comm] at h

/-! ### 1. `λ`-Coordinates and Flattening of the Chamber Metric -/

/-- Forward `N`-th power coordinate map `σ(λ)_i = λ_i^N` from root singular values `λ` to singular
values `σ`. -/
def sigmaOfLambda (N d : ℕ) (lam : Fin d → ℝ) : Fin d → ℝ := fun i ↦ lam i ^ N

@[simp]
theorem sigmaOfLambda_apply (N d : ℕ) (lam : Fin d → ℝ) (i : Fin d) :
    sigmaOfLambda N d lam i = lam i ^ N := by rfl

/-- Definitional expansion of `sigmaOfLambda`. -/
theorem sigmaOfLambda_def (N d : ℕ) (lam : Fin d → ℝ) :
    sigmaOfLambda N d lam = fun i ↦ lam i ^ N := by rfl

/-- Inverse `N`-th root coordinate map `λ(σ)_i = σ_i^{1/N}` from singular values `σ` to root
singular values `λ`. -/
noncomputable def lambdaOfSigma (N d : ℕ) (σ : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ σ i ^ ((1 : ℝ) / N)

@[simp]
theorem lambdaOfSigma_apply (N d : ℕ) (σ : Fin d → ℝ) (i : Fin d) :
    lambdaOfSigma N d σ i = σ i ^ ((1 : ℝ) / N) := by rfl

/-- Definitional expansion of `lambdaOfSigma`. -/
theorem lambdaOfSigma_def (N d : ℕ) (σ : Fin d → ℝ) :
    lambdaOfSigma N d σ = fun i ↦ σ i ^ ((1 : ℝ) / N) := by rfl

/-- Left inverse identity `lambdaOfSigma N d (sigmaOfLambda N d lam) = lam` on nonnegative vectors
when `1 ≤ N`. -/
theorem lambdaOfSigma_sigmaOfLambda {N d : ℕ} (hN : 1 ≤ N) {lam : Fin d → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) :
    lambdaOfSigma N d (sigmaOfLambda N d lam) = lam := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  funext i; simp only [lambdaOfSigma_apply, sigmaOfLambda_apply]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hnonneg i), mul_one_div_cancel hN0, Real.rpow_one]

/-- Right inverse identity `sigmaOfLambda N d (lambdaOfSigma N d σ) = σ` on nonnegative vectors
when `1 ≤ N`. -/
theorem sigmaOfLambda_lambdaOfSigma {N d : ℕ} (hN : 1 ≤ N) {σ : Fin d → ℝ}
    (hnonneg : ∀ i, 0 ≤ σ i) :
    sigmaOfLambda N d (lambdaOfSigma N d σ) = σ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  funext i; simp only [sigmaOfLambda_apply, lambdaOfSigma_apply]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hnonneg i), one_div_mul_cancel hN0, Real.rpow_one]

/-- Bijection of `sigmaOfLambda N d` on the open positive orthant `{v : Fin d → ℝ | ∀ i, 0 < v i}`
for `1 ≤ N`. -/
theorem bijOn_sigmaOfLambda_pos {N d : ℕ} (hN : 1 ≤ N) :
    Set.BijOn (sigmaOfLambda N d) {lam : Fin d → ℝ | ∀ i, 0 < lam i}
      {σ : Fin d → ℝ | ∀ i, 0 < σ i} := by
  refine ⟨fun lam hlam i ↦ pow_pos (hlam i) N, fun lam₁ h₁ lam₂ h₂ heq ↦ ?_, fun σ hσ ↦ ?_⟩
  · rw [← lambdaOfSigma_sigmaOfLambda hN (fun i ↦ (h₁ i).le), heq,
      lambdaOfSigma_sigmaOfLambda hN (fun i ↦ (h₂ i).le)]
  · exact ⟨lambdaOfSigma N d σ, fun i ↦ Real.rpow_pos_of_pos (hσ i) _,
      sigmaOfLambda_lambdaOfSigma hN fun i ↦ (hσ i).le⟩

/-- For `1 ≤ N` and strictly positive `lam`, `sigmaOfLambda N d lam` lies in `svChamber d` if and
only if `lam` lies in `svChamber d`. -/
theorem sigmaOfLambda_mem_svChamber_iff {N d : ℕ} (hN : 1 ≤ N) {lam : Fin d → ℝ}
    (hpos : ∀ i, 0 < lam i) :
    sigmaOfLambda N d lam ∈ svChamber d ↔ lam ∈ svChamber d := by
  have hNne : N ≠ 0 := by omega
  rw [mem_svChamber_iff, mem_svChamber_iff]
  refine ⟨fun ⟨hanti, _⟩ ↦ ⟨fun i j hij ↦ ?_, hpos⟩,
    fun ⟨hanti, _⟩ ↦ ⟨fun i j hij ↦ pow_le_pow_left₀ (hpos j).le (hanti hij) N,
      fun i ↦ pow_pos (hpos i) N⟩⟩
  exact (pow_le_pow_iff_left₀ (hpos j).le (hpos i).le hNne).mp (hanti hij)

/-- Bijection of `sigmaOfLambda N d` from `svChamber d` onto `svChamber d` for `1 ≤ N`. -/
theorem bijOn_sigmaOfLambda_svChamber {N d : ℕ} (hN : 1 ≤ N) :
    Set.BijOn (sigmaOfLambda N d) (svChamber d) (svChamber d) := by
  refine ⟨fun lam hlam ↦
      (sigmaOfLambda_mem_svChamber_iff hN (mem_svChamber_iff.mp hlam).2).mpr hlam,
    fun lam₁ h₁ lam₂ h₂ heq ↦ ?_, fun σ hσ ↦ ?_⟩
  · rw [← lambdaOfSigma_sigmaOfLambda hN (fun i ↦ ((mem_svChamber_iff.mp h₁).2 i).le), heq,
      lambdaOfSigma_sigmaOfLambda hN (fun i ↦ ((mem_svChamber_iff.mp h₂).2 i).le)]
  · have hpos : ∀ i, 0 < σ i := (mem_svChamber_iff.mp hσ).2
    have hlam_pos : ∀ i, 0 < lambdaOfSigma N d σ i := fun i ↦ Real.rpow_pos_of_pos (hpos i) _
    have hinv := sigmaOfLambda_lambdaOfSigma hN fun i ↦ (hpos i).le
    exact ⟨lambdaOfSigma N d σ,
      (sigmaOfLambda_mem_svChamber_iff hN hlam_pos).mp (hinv.symm ▸ hσ), hinv⟩

/-- Bijection of `sigmaOfLambda N d` from `svChamberOpen d` onto `svChamberOpen d` for `1 ≤ N`. -/
theorem bijOn_sigmaOfLambda_svChamberOpen {N d : ℕ} (hN : 1 ≤ N) :
    Set.BijOn (sigmaOfLambda N d) (svChamberOpen d) (svChamberOpen d) := by
  have hNne : N ≠ 0 := by omega
  refine ⟨fun lam hlam ↦ ?_, fun lam₁ h₁ lam₂ h₂ heq ↦ ?_, fun σ hσ ↦ ?_⟩
  · rcases mem_svChamberOpen_iff.mp hlam with ⟨hanti, hpos⟩
    exact mem_svChamberOpen_iff.mpr
      ⟨fun i j hij ↦ pow_lt_pow_left₀ (hanti hij) (hpos j).le hNne, fun i ↦ pow_pos (hpos i) N⟩
  · rw [← lambdaOfSigma_sigmaOfLambda hN (fun i ↦ ((mem_svChamberOpen_iff.mp h₁).2 i).le), heq,
      lambdaOfSigma_sigmaOfLambda hN (fun i ↦ ((mem_svChamberOpen_iff.mp h₂).2 i).le)]
  · rcases mem_svChamberOpen_iff.mp hσ with ⟨hanti, hpos⟩
    refine ⟨lambdaOfSigma N d σ, mem_svChamberOpen_iff.mpr ⟨fun i j hij ↦
        Real.rpow_lt_rpow (hpos j).le (hanti hij) (by positivity),
      fun i ↦ Real.rpow_pos_of_pos (hpos i) _⟩,
      sigmaOfLambda_lambdaOfSigma hN fun i ↦ (hpos i).le⟩

/-- Fréchet derivative of `sigmaOfLambda N d` at any `lam : Fin d → ℝ`. -/
theorem hasFDerivAt_sigmaOfLambda (N d : ℕ) (lam : Fin d → ℝ) :
    HasFDerivAt (sigmaOfLambda N d)
      (ContinuousLinearMap.pi fun i : Fin d ↦
        ((N : ℝ) * lam i ^ (N - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) lam := by
  rw [funext (sigmaOfLambda_def N d), hasFDerivAt_pi]
  intro i
  simpa [Function.comp_def] using (hasDerivAt_pow N (lam i)).comp_hasFDerivAt lam
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt (x := lam))

/-- Coordinate evaluation `(d(sigmaOfLambda N d)_λ(dλ))_i = N λ_i^{N - 1} dλ_i`. -/
theorem fderiv_sigmaOfLambda_apply (N d : ℕ) (lam dlam : Fin d → ℝ) (i : Fin d) :
    fderiv ℝ (sigmaOfLambda N d) lam dlam i = (N : ℝ) * lam i ^ (N - 1) * dlam i := by
  rw [(hasFDerivAt_sigmaOfLambda N d lam).fderiv]; simp

/-- Flattening of the pushforward chamber metric `chamberMetric` under `σ = sigmaOfLambda N d λ`:
pulling back `chamberMetric` along `fderiv ℝ (sigmaOfLambda N d) lam` yields the scaled Euclidean
metric `N ∑_{i = 1}^d dλ_{1, i} dλ_{2, i}`. -/
theorem chamberMetric_sigmaOfLambda_fderiv {N d : ℕ} (hN : 1 ≤ N) {lam : Fin d → ℝ}
    (hpos : ∀ i, 0 < lam i) (dlam₁ dlam₂ : Fin d → ℝ) :
    chamberMetric N d (sigmaOfLambda N d lam)
        (fderiv ℝ (sigmaOfLambda N d) lam dlam₁)
        (fderiv ℝ (sigmaOfLambda N d) lam dlam₂) =
      (N : ℝ) * ∑ i : Fin d, dlam₁ i * dlam₂ i := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chamberMetric_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sigmaOfLambda_apply, fderiv_sigmaOfLambda_apply, fderiv_sigmaOfLambda_apply]
  have hrpow1 : (lam i ^ N) ^ ((2 : ℝ) / N - 2) = lam i ^ (2 - 2 * (N : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos i).le]; congr 1; field_simp [hN0]
  have hrpow2 : lam i ^ (N - 1) * lam i ^ (N - 1) = lam i ^ (2 * (N : ℝ) - 2) := by
    rw [← pow_add, ← Real.rpow_natCast]; congr 1
    rw [show N - 1 + (N - 1) = 2 * N - 2 by omega, Nat.cast_sub (by omega : 2 ≤ 2 * N)]
    push_cast; ring
  have hunit : (lam i ^ N) ^ ((2 : ℝ) / N - 2) * (lam i ^ (N - 1) * lam i ^ (N - 1)) = 1 := by
    rw [hrpow1, hrpow2, ← Real.rpow_add (hpos i),
      show 2 - 2 * (N : ℝ) + (2 * (N : ℝ) - 2) = 0 by ring, Real.rpow_zero]
  calc
    (N : ℝ)⁻¹ * (lam i ^ N) ^ ((2 : ℝ) / N - 2) *
        ((N : ℝ) * lam i ^ (N - 1) * dlam₁ i) * ((N : ℝ) * lam i ^ (N - 1) * dlam₂ i)
        = ((N : ℝ)⁻¹ * (N : ℝ)) * (N : ℝ) *
            ((lam i ^ N) ^ ((2 : ℝ) / N - 2) * (lam i ^ (N - 1) * lam i ^ (N - 1))) *
            (dlam₁ i * dlam₂ i) := by ring
    _ = (N : ℝ) * (dlam₁ i * dlam₂ i) := by rw [inv_mul_cancel₀ hN0, hunit]; ring

/-! ### 2. Pair Interaction Kernel `φ_N` and Gradient Flow in `λ`-Coordinates -/

/-- Pair interaction kernel `φ_N(a, b) = a^{2N - 1} / (a^{2N} - b^{2N}) - a / (N (a^2 - b^2))`
for `a ≠ b`, extended continuously by `(N - 1) / (2 N a)` along the diagonal `a = b`. -/
noncomputable def varphiN (N : ℕ) (a b : ℝ) : ℝ :=
  if a = b then ((N : ℝ) - 1) / (2 * (N : ℝ) * a)
  else a ^ (2 * N - 1) / (a ^ (2 * N) - b ^ (2 * N)) - a / ((N : ℝ) * (a ^ 2 - b ^ 2))

/-- Definitional expansion of `varphiN`. -/
theorem varphiN_def (N : ℕ) (a b : ℝ) :
    varphiN N a b =
      if a = b then ((N : ℝ) - 1) / (2 * (N : ℝ) * a)
      else a ^ (2 * N - 1) / (a ^ (2 * N) - b ^ (2 * N)) -
        a / ((N : ℝ) * (a ^ 2 - b ^ 2)) := by rfl

/-- Off-diagonal rational formula for `varphiN`. -/
theorem varphiN_of_ne (N : ℕ) {a b : ℝ} (hab : a ≠ b) :
    varphiN N a b =
      a ^ (2 * N - 1) / (a ^ (2 * N) - b ^ (2 * N)) - a / ((N : ℝ) * (a ^ 2 - b ^ 2)) := by
  simp [varphiN_def, hab]

@[simp]
theorem varphiN_self (N : ℕ) (a : ℝ) :
    varphiN N a a = ((N : ℝ) - 1) / (2 * (N : ℝ) * a) := by
  simp [varphiN_def]

/-- Homogeneity of degree `-1`: `φ_N(c a, c b) = c⁻¹ φ_N(a, b)` for `1 ≤ N` and `c ≠ 0`. -/
theorem varphiN_mul {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    varphiN N (c * a) (c * b) = c⁻¹ * varphiN N a b := by
  by_cases hab : a = b
  · subst hab; simp only [varphiN_self, div_eq_mul_inv, mul_inv]; ring
  · have hcab : c * a ≠ c * b := fun h ↦ hab (mul_left_cancel₀ hc h)
    rw [varphiN_of_ne N hcab, varphiN_of_ne N hab]
    have hpow2N : (c * a) ^ (2 * N) - (c * b) ^ (2 * N) =
        c ^ (2 * N - 1) * (c * (a ^ (2 * N) - b ^ (2 * N))) := by
      rw [mul_pow, mul_pow, ← mul_sub, ← mul_assoc, ← pow_succ, show 2 * N - 1 + 1 = 2 * N by omega]
    have hterm1 : (c * a) ^ (2 * N - 1) / ((c * a) ^ (2 * N) - (c * b) ^ (2 * N)) =
        c⁻¹ * (a ^ (2 * N - 1) / (a ^ (2 * N) - b ^ (2 * N))) := by
      rw [mul_pow, hpow2N, mul_div_mul_left _ _ (pow_ne_zero _ hc)]
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hterm2 : (c * a) / ((N : ℝ) * ((c * a) ^ 2 - (c * b) ^ 2)) =
        c⁻¹ * (a / ((N : ℝ) * (a ^ 2 - b ^ 2))) := by
      rw [show (N : ℝ) * ((c * a) ^ 2 - (c * b) ^ 2) = c * (c * ((N : ℝ) * (a ^ 2 - b ^ 2))) by
        ring, mul_div_mul_left _ _ hc]
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hterm1, hterm2]; ring

/-- Smooth polynomial-ratio representation `φ_N(a, b) = (2 N)⁻¹ ∂_1 Φ_N(a, b) / Φ_N(a, b)` on
`(0, ∞) × (0, ∞)` for `1 ≤ N`. -/
theorem varphiN_eq_dPhiN1_div_phiN {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    varphiN N a b = (1 / (2 * (N : ℝ))) * (dPhiN1 N a b / phiN N a b) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hab : a = b
  · subst hab; rw [varphiN_self]
    rcases eq_or_lt_of_le hN with rfl | hN2
    · simp [dPhiN1_def]
    · rw [dPhiN1_self hN, phiN_diag hN,
        show a ^ (2 * N - 2) = a ^ (2 * N - 3) * a by rw [← pow_succ]; congr 1; omega]
      field_simp [hN0, ha.ne', pow_ne_zero (2 * N - 3) ha.ne']
  · rw [varphiN_of_ne N hab, (phiN_mul_sub_sq N a b).symm]
    have hsub2 : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hab ((sq_eq_sq₀ ha.le hb.le).mp h)
    field_simp [hN0, hsub2, (phiN_pos hN ha hb).ne']
    linarith [sub_sq_mul_dPhiN1_add N a b]

/-- Relation `φ_N(a, b) = a^{N - 1} r_N(a^N, b^N)` between `varphiN` and the singular-value
entropy gradient kernel `rN` for `1 ≤ N` and `a, b > 0`. -/
theorem varphiN_eq_pow_mul_rN {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    varphiN N a b = a ^ (N - 1) * rN N (a ^ N) (b ^ N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hroot {x : ℝ} (hx : 0 < x) : (x ^ N) ^ ((1 : ℝ) / N) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, mul_one_div_cancel hN0, Real.rpow_one]
  rw [rN_eq_dPhiN1 hN (pow_pos ha N) (pow_pos hb N), hroot ha, hroot hb,
    varphiN_eq_dPhiN1_div_phiN hN ha hb]
  have hexp : a ^ (N - 1) * (a ^ N) ^ ((1 : ℝ) / N - 1) = 1 := by
    rw [← Real.rpow_natCast a (N - 1), ← Real.rpow_natCast a N, ← Real.rpow_mul ha.le,
      ← Real.rpow_add ha, show ((N - 1 : ℕ) : ℝ) + (N : ℝ) * ((1 : ℝ) / N - 1) = 0 by
        rw [Nat.cast_sub hN]; push_cast; field_simp [hN0]; ring, Real.rpow_zero]
  linear_combination ((1 / (2 * (N : ℝ))) * (dPhiN1 N a b / phiN N a b)) * hexp.symm

private lemma differentiableAt_lambdaOfSigma {N d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    DifferentiableAt ℝ (lambdaOfSigma N d) σ := by
  rw [funext (lambdaOfSigma_def N d), differentiableAt_pi]
  intro i
  exact (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / N)
    (Or.inl (hpos i).ne')).differentiableAt.comp σ
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).differentiableAt)

/-- Coordinate chain rule `∂_{λ_i}(F ∘ sigmaOfLambda)(λ(σ)) = N λ_i^{N - 1} ∂_{σ_i} F(σ)` for any
function `F : (Fin d → ℝ) → ℝ` at any `σ` with strictly positive coordinates (`1 ≤ N`). -/
theorem fderiv_comp_sigmaOfLambda_single {N d : ℕ} (hN : 1 ≤ N) (F : (Fin d → ℝ) → ℝ)
    {σ : Fin d → ℝ} (hpos : ∀ j, 0 < σ j) (i : Fin d) :
    fderiv ℝ (fun μ ↦ F (sigmaOfLambda N d μ)) (lambdaOfSigma N d σ) (Pi.single i 1) =
      (N : ℝ) * (lambdaOfSigma N d σ i) ^ (N - 1) * fderiv ℝ F σ (Pi.single i 1) := by
  set lam := lambdaOfSigma N d σ
  have hsigma : sigmaOfLambda N d lam = σ := sigmaOfLambda_lambdaOfSigma hN fun j ↦ (hpos j).le
  by_cases hdiff : DifferentiableAt ℝ F σ
  · have hcomp : fderiv ℝ (F ∘ sigmaOfLambda N d) lam =
        (fderiv ℝ F σ).comp (fderiv ℝ (sigmaOfLambda N d) lam) := by
      simpa [hsigma] using fderiv_comp lam (hsigma.symm ▸ hdiff)
        (hasFDerivAt_sigmaOfLambda N d lam).differentiableAt
    change fderiv ℝ (F ∘ sigmaOfLambda N d) lam (Pi.single i 1) = _
    have hvec : fderiv ℝ (sigmaOfLambda N d) lam (Pi.single i 1) =
        ((N : ℝ) * lam i ^ (N - 1)) • Pi.single i (1 : ℝ) := by
      ext j; rw [fderiv_sigmaOfLambda_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hij : j = i <;> simp [hij]
    rw [hcomp, ContinuousLinearMap.comp_apply, hvec, map_smul, smul_eq_mul]
  · have hnot_comp : ¬ DifferentiableAt ℝ (fun μ ↦ F (sigmaOfLambda N d μ)) lam := by
      intro hcomp_diff
      have hback := DifferentiableAt.comp σ hcomp_diff (differentiableAt_lambdaOfSigma hpos)
      have hopen : IsOpen {τ : Fin d → ℝ | ∀ j, 0 < τ j} := by
        simpa only [Set.ofPred_forall] using
          isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)
      have hev : F =ᶠ[𝓝 σ] ((fun μ ↦ F (sigmaOfLambda N d μ)) ∘ lambdaOfSigma N d) := by
        filter_upwards [hopen.mem_nhds hpos] with τ hτ
        simp only [Function.comp_apply, sigmaOfLambda_lambdaOfSigma hN fun j ↦ (hτ j).le]
      exact hdiff (hback.congr_of_eventuallyEq hev)
    rw [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hnot_comp]
    simp

/-- In coordinates `λ_i = σ_i^{1/N}`, a positive trajectory `σ` satisfies the `i`-th component of
the chamber gradient flow `σ_i' = -N σ_i^{2 - 2/N} ∂_{σ_i} F_β(σ)` if and only if `λ = σ^{1/N}`
satisfies the Euclidean-rescaled gradient flow `λ_i' = -(1 / N) ∂_{λ_i} F_β(σ(λ))`. -/
theorem hasDerivAt_sigma_chamber_flow_iff_lambda {N d : ℕ} (hN : 1 ≤ N) (E : SpectralEnergy)
    (β : ℝ) {σ : ℝ → Fin d → ℝ} {t : ℝ} (hpos : ∀ᶠ s in 𝓝 t, ∀ j, 0 < σ s j) (i : Fin d) :
    HasDerivAt (fun s ↦ σ s i)
        (-(N : ℝ) * (σ t i) ^ (2 - (2 : ℝ) / N) *
          fderiv ℝ (freeEnergyChamber E N d β) (σ t) (Pi.single i 1)) t ↔
      HasDerivAt (fun s ↦ lambdaOfSigma N d (σ s) i)
        (-(1 / (N : ℝ)) *
          fderiv ℝ (fun μ ↦ freeEnergyChamber E N d β (sigmaOfLambda N d μ))
            (lambdaOfSigma N d (σ t)) (Pi.single i 1)) t := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos_t : ∀ j, 0 < σ t j := hpos.self_of_nhds
  set F := freeEnergyChamber E N d β
  set lam_i := lambdaOfSigma N d (σ t) i
  have hlam_pos : 0 < lam_i := Real.rpow_pos_of_pos (hpos_t i) _
  have hchain := fderiv_comp_sigmaOfLambda_single hN F hpos_t i
  have hlam_pow : lam_i ^ N = σ t i := by
    rw [← sigmaOfLambda_apply N d (lambdaOfSigma N d (σ t)) i,
      sigmaOfLambda_lambdaOfSigma hN fun j ↦ (hpos_t j).le]
  constructor
  · intro hσ_deriv
    refine ((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / N)
      (Or.inl (hpos_t i).ne')).comp t hσ_deriv).congr_deriv ?_
    rw [hchain]
    have hrpow : (σ t i) ^ ((1 : ℝ) / N - 1) * (σ t i) ^ (2 - (2 : ℝ) / N) = lam_i ^ (N - 1) := by
      rw [← Real.rpow_add (hpos_t i), ← hlam_pow, ← Real.rpow_natCast lam_i N,
        ← Real.rpow_mul hlam_pos.le, ← Real.rpow_natCast lam_i (N - 1)]
      congr 1; rw [Nat.cast_sub hN]; push_cast; field_simp [hN0]; ring
    linear_combination -(1 / (N : ℝ)) * (N : ℝ) * fderiv ℝ F (σ t) (Pi.single i 1) * hrpow
  · intro hlam_deriv
    have hev : (fun s ↦ σ s i) =ᶠ[𝓝 t] ((fun x ↦ x ^ N) ∘ fun s ↦ lambdaOfSigma N d (σ s) i) := by
      filter_upwards [hpos] with s hs
      simp only [Function.comp_apply, ← sigmaOfLambda_apply,
        sigmaOfLambda_lambdaOfSigma hN fun j ↦ (hs j).le]
    refine (((hasDerivAt_pow N lam_i).comp t hlam_deriv).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hchain]
    have hrpow : lam_i ^ (N - 1) * lam_i ^ (N - 1) = (σ t i) ^ (2 - (2 : ℝ) / N) := by
      rw [← hlam_pow, ← pow_add, ← Real.rpow_natCast lam_i, ← Real.rpow_natCast lam_i N,
        ← Real.rpow_mul hlam_pos.le]
      congr 1; rw [show N - 1 + (N - 1) = 2 * N - 2 by omega, Nat.cast_sub (by omega : 2 ≤ 2 * N)]
      push_cast; field_simp [hN0]
    calc
      (N : ℝ) * lam_i ^ (N - 1) *
          (-(1 / (N : ℝ)) * ((N : ℝ) * lam_i ^ (N - 1) * fderiv ℝ F (σ t) (Pi.single i 1)))
          = -(((N : ℝ) * (1 / (N : ℝ))) * (N : ℝ) * (lam_i ^ (N - 1) * lam_i ^ (N - 1)) *
              fderiv ℝ F (σ t) (Pi.single i 1)) := by ring
      _ = -(N : ℝ) * (σ t i) ^ (2 - (2 : ℝ) / N) * fderiv ℝ F (σ t) (Pi.single i 1) := by
            rw [mul_one_div_cancel hN0, one_mul, hrpow]; ring

/-- Right-hand side `-\lambda_i^{Np - 1} + β⁻¹ ∑_{k ≠ i} φ_N(\lambda_i, \lambda_k)` of the
Schatten-`p` gradient-flow ODE system in `λ`-coordinates. -/
noncomputable def lambdaSystemRHS (N : ℕ) {d : ℕ} (p β : ℝ) (lam : Fin d → ℝ) (i : Fin d) : ℝ :=
  -(lam i) ^ ((N : ℝ) * p - 1) + β⁻¹ * ∑ k ∈ Finset.univ.erase i, varphiN N (lam i) (lam k)

@[simp]
theorem lambdaSystemRHS_apply (N : ℕ) {d : ℕ} (p β : ℝ) (lam : Fin d → ℝ) (i : Fin d) :
    lambdaSystemRHS N p β lam i =
      -(lam i) ^ ((N : ℝ) * p - 1) +
        β⁻¹ * ∑ k ∈ Finset.univ.erase i, varphiN N (lam i) (lam k) := by rfl

/-- Off-diagonal rational expansion of `lambdaSystemRHS` when `λ_i ≠ λ_k` for all `k ≠ i`. -/
theorem lambdaSystemRHS_of_distinct (N : ℕ) {d : ℕ} (p β : ℝ) {lam : Fin d → ℝ} {i : Fin d}
    (hdist : ∀ k, k ≠ i → lam i ≠ lam k) :
    lambdaSystemRHS N p β lam i =
      -(lam i) ^ ((N : ℝ) * p - 1) +
        β⁻¹ * ∑ k ∈ Finset.univ.erase i,
          (lam i ^ (2 * N - 1) / (lam i ^ (2 * N) - lam k ^ (2 * N)) -
            lam i / ((N : ℝ) * (lam i ^ 2 - lam k ^ 2))) := by
  rw [lambdaSystemRHS_apply]; congr 2
  exact Finset.sum_congr rfl fun k hk ↦ varphiN_of_ne N (hdist k (Finset.ne_of_mem_erase hk))

private lemma hasFDerivAt_schattenEnergy_evalChamber {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    HasFDerivAt (schattenEnergy p hp).evalChamber
      (∑ i : Fin d, (σ i ^ (p - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := by
  have hp0 : p ≠ 0 := by linarith
  have hterm (i : Fin d) : HasFDerivAt (fun τ : Fin d → ℝ ↦ (1 / p) * τ i ^ p)
      ((σ i ^ (p - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 / p) * x ^ p) (σ i ^ (p - 1)) (σ i) :=
      ((Real.hasDerivAt_rpow_const (p := p) (Or.inl (hpos i).ne')).const_mul (1 / p)).congr_deriv
        (by field_simp [hp0])
    simpa [Function.comp_def] using hd1.comp_hasFDerivAt σ
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt (x := σ))
  exact (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by
      rw [schattenEnergy_evalChamber, Finset.mul_sum, Finset.sum_apply])

/-- Explicit coordinate evaluation of `-(1 / N) ∂_{λ_i} F_β(σ(λ))` for the Schatten-`p` spectral
energy: it equals `lambdaSystemRHS N p β lam i` on the entire positive orthant `{λ | ∀ j, 0 < λ j}`,
including points with colliding coordinates. -/
theorem neg_inv_N_partial_freeEnergy_sigmaOfLambda_schatten {N d : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 ≤ p) (β : ℝ) {lam : Fin d → ℝ} (hpos : ∀ j, 0 < lam j) (i : Fin d) :
    -(1 / (N : ℝ)) *
        fderiv ℝ (fun μ ↦ freeEnergyChamber (schattenEnergy p hp) N d β (sigmaOfLambda N d μ))
          lam (Pi.single i 1) =
      lambdaSystemRHS N p β lam i := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set σ := sigmaOfLambda N d lam
  have hσ_pos : ∀ j, 0 < σ j := fun j ↦ pow_pos (hpos j) N
  have hchain := fderiv_comp_sigmaOfLambda_single hN
    (freeEnergyChamber (schattenEnergy p hp) N d β) hσ_pos i
  rw [lambdaOfSigma_sigmaOfLambda hN fun j ↦ (hpos j).le] at hchain
  have hfderiv_F : HasFDerivAt (freeEnergyChamber (schattenEnergy p hp) N d β)
      ((∑ j : Fin d, (σ j ^ (p - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) -
        β⁻¹ • ∑ j : Fin d, (∑ k ∈ Finset.univ.erase j, rN N (σ j) (σ k)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) σ :=
    ((hasFDerivAt_schattenEnergy_evalChamber hp hσ_pos).sub
      ((hasFDerivAt_dlnEntropyChamber hN hσ_pos).const_smul β⁻¹)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [freeEnergyChamber_def])
  have hF_i : fderiv ℝ (freeEnergyChamber (schattenEnergy p hp) N d β) σ (Pi.single i 1) =
      σ i ^ (p - 1) - β⁻¹ * ∑ k ∈ Finset.univ.erase i, rN N (σ i) (σ k) := by
    rw [hfderiv_F.fderiv]; simp [Pi.single_apply, Finset.sum_ite_eq']
  rw [hchain, hF_i, lambdaSystemRHS_apply]
  have hpow_E : lam i ^ (N - 1) * (σ i) ^ (p - 1) = (lam i) ^ ((N : ℝ) * p - 1) := by
    dsimp only [σ]
    rw [sigmaOfLambda_apply, ← Real.rpow_natCast (lam i) (N - 1), ← Real.rpow_natCast (lam i) N,
      ← Real.rpow_mul (hpos i).le, ← Real.rpow_add (hpos i)]
    congr 1; rw [Nat.cast_sub hN]; push_cast; ring
  have hsum_rN : lam i ^ (N - 1) * ∑ k ∈ Finset.univ.erase i, rN N (σ i) (σ k) =
      ∑ k ∈ Finset.univ.erase i, varphiN N (lam i) (lam k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [σ]
    rw [sigmaOfLambda_apply, sigmaOfLambda_apply, ← varphiN_eq_pow_mul_rN hN (hpos i) (hpos k)]
  rw [← hpow_E, ← hsum_rN]; field_simp [hN0]; ring

/-- Equivalence between the Schatten-`p` chamber gradient flow for `σ(t)` and the `λ`-coordinate
ODE system `λ_i' = -λ_i^{Np - 1} + β⁻¹ ∑_{k ≠ i} φ_N(λ_i, λ_k)` (`1 ≤ N`, `1 ≤ p`). -/
theorem hasDerivAt_sigma_schatten_flow_iff_lambda {N d : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p)
    (β : ℝ) {σ : ℝ → Fin d → ℝ} {t : ℝ} (hpos : ∀ᶠ s in 𝓝 t, ∀ j, 0 < σ s j) (i : Fin d) :
    HasDerivAt (fun s ↦ σ s i)
        (-(N : ℝ) * (σ t i) ^ (2 - (2 : ℝ) / N) *
          fderiv ℝ (freeEnergyChamber (schattenEnergy p hp) N d β) (σ t) (Pi.single i 1)) t ↔
      HasDerivAt (fun s ↦ lambdaOfSigma N d (σ s) i)
        (lambdaSystemRHS N p β (lambdaOfSigma N d (σ t)) i) t := by
  have hpos_lam : ∀ j, 0 < lambdaOfSigma N d (σ t) j :=
    fun j ↦ Real.rpow_pos_of_pos (hpos.self_of_nhds j) _
  rw [hasDerivAt_sigma_chamber_flow_iff_lambda hN (schattenEnergy p hp) β hpos i,
    neg_inv_N_partial_freeEnergy_sigmaOfLambda_schatten hN hp β hpos_lam i]

/-! ### 3. Scale-and-Ratio Reductions for `d = 2` and General `d ≥ 2` -/

/-- Diagonal ratio kernel `K_N(u) = -(u^{2N} - 1)⁻¹ + (N (u^2 - 1))⁻¹` for `u ≠ 1`, extended
continuously by `(N - 1) / (2 N)` at `u = 1`. -/
noncomputable def diagRatioKernel (N : ℕ) (u : ℝ) : ℝ :=
  if u = 1 then ((N : ℝ) - 1) / (2 * (N : ℝ))
  else -(1 / (u ^ (2 * N) - 1)) + 1 / ((N : ℝ) * (u ^ 2 - 1))

/-- Definitional expansion of `diagRatioKernel`. -/
theorem diagRatioKernel_def (N : ℕ) (u : ℝ) :
    diagRatioKernel N u =
      if u = 1 then ((N : ℝ) - 1) / (2 * (N : ℝ))
      else -(1 / (u ^ (2 * N) - 1)) + 1 / ((N : ℝ) * (u ^ 2 - 1)) := by rfl

/-- Off-diagonal formula for `diagRatioKernel` when `u ≠ 1`. -/
theorem diagRatioKernel_of_ne (N : ℕ) {u : ℝ} (hu : u ≠ 1) :
    diagRatioKernel N u = -(1 / (u ^ (2 * N) - 1)) + 1 / ((N : ℝ) * (u ^ 2 - 1)) := by
  simp [diagRatioKernel_def, hu]

@[simp]
theorem diagRatioKernel_one (N : ℕ) :
    diagRatioKernel N 1 = ((N : ℝ) - 1) / (2 * (N : ℝ)) := by
  simp [diagRatioKernel_def]

/-- Exact identity `diagRatioKernel N u = varphiN N 1 u` for all `N : ℕ` and `u : ℝ`. -/
theorem diagRatioKernel_eq_varphiN (N : ℕ) (u : ℝ) :
    diagRatioKernel N u = varphiN N 1 u := by
  by_cases hu : u = 1
  · subst hu; simp
  · rw [diagRatioKernel_of_ne N hu, varphiN_of_ne N (fun h ↦ hu h.symm)]
    simp only [one_pow]
    rw [show (1 : ℝ) - u ^ (2 * N) = -(u ^ (2 * N) - 1) by ring,
      show (N : ℝ) * (1 - u ^ 2) = -((N : ℝ) * (u ^ 2 - 1)) by ring,
      div_neg, div_neg, sub_neg_eq_add]

/-- Scale-and-ratio parameterization `λ_i = u_i s` for `i < d - 1` and `λ_{d - 1} = s`. -/
def scaleRatioLambda {d : ℕ} (s : ℝ) (u : Fin (d - 1) → ℝ) : Fin d → ℝ :=
  fun i ↦ if h : i.1 < d - 1 then u ⟨i.1, h⟩ * s else s

/-- Definitional expansion of `scaleRatioLambda`. -/
theorem scaleRatioLambda_def {d : ℕ} (s : ℝ) (u : Fin (d - 1) → ℝ) :
    scaleRatioLambda s u = fun i ↦ if h : i.1 < d - 1 then u ⟨i.1, h⟩ * s else s := by rfl

@[simp]
theorem scaleRatioLambda_apply_lt {d : ℕ} (s : ℝ) (u : Fin (d - 1) → ℝ) {i : Fin d}
    (hi : i.1 < d - 1) :
    scaleRatioLambda s u i = u ⟨i.1, hi⟩ * s := by
  simp [scaleRatioLambda_def, hi]

/-- Evaluation of `scaleRatioLambda` at a cast index `i : Fin (d - 1)`. -/
theorem scaleRatioLambda_apply_cast {d : ℕ} (s : ℝ) (u : Fin (d - 1) → ℝ)
    (i : Fin (d - 1)) (hi : i.1 < d) :
    scaleRatioLambda s u ⟨i.1, hi⟩ = u i * s := by
  simp [i.2]

@[simp]
theorem scaleRatioLambda_apply_last {d : ℕ} (s : ℝ) (u : Fin (d - 1) → ℝ) (hlast : d - 1 < d) :
    scaleRatioLambda s u ⟨d - 1, hlast⟩ = s := by
  simp [scaleRatioLambda_def]

/-- For `1 ≤ d`, `scaleRatioLambda s u` lies in the ordered chamber `svChamber d` if and only if
`0 < s`, `u` is `Antitone`, and `1 ≤ u i` for all `i : Fin (d - 1)`. -/
theorem scaleRatioLambda_mem_svChamber_iff {d : ℕ} (hd : 1 ≤ d) {s : ℝ} {u : Fin (d - 1) → ℝ} :
    scaleRatioLambda s u ∈ svChamber d ↔ 0 < s ∧ Antitone u ∧ ∀ i : Fin (d - 1), 1 ≤ u i := by
  rw [mem_svChamber_iff]
  constructor
  · rintro ⟨hanti, hpos⟩
    have hs : 0 < s := scaleRatioLambda_apply_last s u (by omega) ▸ hpos ⟨d - 1, by omega⟩
    refine ⟨hs, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hle := hanti (show (⟨i.1, by omega⟩ : Fin d) ≤ ⟨j.1, by omega⟩ from hij)
      simp only [scaleRatioLambda_apply_cast] at hle; nlinarith
    · have hle := hanti (show (⟨i.1, by omega⟩ : Fin d) ≤ ⟨d - 1, by omega⟩ from Nat.le_of_lt i.2)
      simp only [scaleRatioLambda_apply_cast, scaleRatioLambda_apply_last] at hle; nlinarith
  · rintro ⟨hs, hanti, hu1⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · by_cases hj : j.1 < d - 1
      · have hi : i.1 < d - 1 := lt_of_le_of_lt hij hj
        rw [scaleRatioLambda_apply_lt _ _ hi, scaleRatioLambda_apply_lt _ _ hj]
        exact mul_le_mul_of_nonneg_right
          (hanti (show (⟨i.1, hi⟩ : Fin (d - 1)) ≤ ⟨j.1, hj⟩ from hij)) hs.le
      · rw [show j = ⟨d - 1, by omega⟩ from Fin.ext (by simp; omega), scaleRatioLambda_apply_last]
        by_cases hi : i.1 < d - 1
        · rw [scaleRatioLambda_apply_lt _ _ hi]; nlinarith [hu1 ⟨i.1, hi⟩]
        · rw [show i = ⟨d - 1, by omega⟩ from Fin.ext (by simp; omega), scaleRatioLambda_apply_last]
    · by_cases hi : i.1 < d - 1
      · rw [scaleRatioLambda_apply_lt _ _ hi]
        exact mul_pos (lt_of_lt_of_le zero_lt_one (hu1 ⟨i.1, hi⟩)) hs
      · rw [show i = ⟨d - 1, by omega⟩ from Fin.ext (by simp; omega), scaleRatioLambda_apply_last]
        exact hs

/-- Right-hand side of the common-scale ODE `s'` in the `(s, u)` system for general `d`. -/
noncomputable def gdScaleRHS (N d : ℕ) (p β s : ℝ) (u : Fin (d - 1) → ℝ) : ℝ :=
  -s ^ ((N : ℝ) * p - 1) + β⁻¹ * s⁻¹ * ∑ j : Fin (d - 1), diagRatioKernel N (u j)

@[simp]
theorem gdScaleRHS_apply (N d : ℕ) (p β s : ℝ) (u : Fin (d - 1) → ℝ) :
    gdScaleRHS N d p β s u =
      -s ^ ((N : ℝ) * p - 1) + β⁻¹ * s⁻¹ * ∑ j : Fin (d - 1), diagRatioKernel N (u j) := by rfl

/-- Right-hand side of the `i`-th ratio ODE `u_i'` in the `(s, u)` system for general `d`. -/
noncomputable def gdRatioRHS (N d : ℕ) (p β s : ℝ) (u : Fin (d - 1) → ℝ)
    (i : Fin (d - 1)) : ℝ :=
  s ^ ((N : ℝ) * p - 2) * (u i - (u i) ^ ((N : ℝ) * p - 1)) +
    β⁻¹ * (s ^ 2)⁻¹ *
      ((∑ k ∈ Finset.univ.erase i, varphiN N (u i) (u k)) + varphiN N (u i) 1 -
        u i * ∑ j : Fin (d - 1), diagRatioKernel N (u j))

@[simp]
theorem gdRatioRHS_apply (N d : ℕ) (p β s : ℝ) (u : Fin (d - 1) → ℝ) (i : Fin (d - 1)) :
    gdRatioRHS N d p β s u i =
      s ^ ((N : ℝ) * p - 2) * (u i - (u i) ^ ((N : ℝ) * p - 1)) +
        β⁻¹ * (s ^ 2)⁻¹ *
          ((∑ k ∈ Finset.univ.erase i, varphiN N (u i) (u k)) + varphiN N (u i) 1 -
            u i * ∑ j : Fin (d - 1), diagRatioKernel N (u j)) := by rfl

private lemma sum_erase_last_eq_sum_pred {d : ℕ} (hd : 1 ≤ d) (g : Fin d → ℝ) :
    ∑ k ∈ Finset.univ.erase (⟨d - 1, by omega⟩ : Fin d), g k =
      ∑ j : Fin (d - 1), g ⟨j.1, by omega⟩ := by
  symm
  refine Finset.sum_bij (fun (j : Fin (d - 1)) _ ↦ (⟨j.1, by omega⟩ : Fin d))
    (fun j _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ (ne_of_lt j.2) (Fin.mk.inj h), Finset.mem_univ _⟩)
    (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  have hne : k.1 ≠ d - 1 := fun h ↦ (Finset.ne_of_mem_erase hk) (Fin.ext h)
  exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma sum_erase_lt_eq_sum_erase_add_last {d : ℕ} (hd : 1 ≤ d) (i : Fin (d - 1))
    (g : Fin d → ℝ) :
    ∑ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin d), g k =
      (∑ k ∈ Finset.univ.erase i, g ⟨k.1, by omega⟩) + g ⟨d - 1, by omega⟩ := by
  let last : Fin d := ⟨d - 1, by omega⟩
  let i' : Fin d := ⟨i.1, by omega⟩
  have hlast_mem : last ∈ Finset.univ.erase i' :=
    Finset.mem_erase.mpr ⟨fun h ↦ (ne_of_lt i.2) (Fin.mk.inj h).symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ g hlast_mem, add_comm]; congr 1; symm
  refine Finset.sum_bij (fun (j : Fin (d - 1)) _ ↦ (⟨j.1, by omega⟩ : Fin d))
    (fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ (ne_of_lt j.2) (Fin.mk.inj h),
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext (Fin.mk.inj h)),
        Finset.mem_univ _⟩⟩)
    (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  have hk1 : k ≠ last := Finset.ne_of_mem_erase hk
  have hk2 : k ≠ i' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
  have hne : k.1 ≠ d - 1 := fun h ↦ hk1 (Fin.ext h)
  exact ⟨⟨k.1, by omega⟩,
    Finset.mem_erase.mpr ⟨fun h ↦ hk2 (Fin.ext (by subst h; rfl)), Finset.mem_univ _⟩,
    Fin.ext rfl⟩

private lemma lambdaSystemRHS_scaleRatio_last {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (p β : ℝ) {s : ℝ} (hs : 0 < s) (u : Fin (d - 1) → ℝ) :
    lambdaSystemRHS N p β (scaleRatioLambda s u) ⟨d - 1, by omega⟩ =
      gdScaleRHS N d p β s u := by
  rw [lambdaSystemRHS_apply, scaleRatioLambda_apply_last, sum_erase_last_eq_sum_pred hd,
    gdScaleRHS_apply]
  congr 1
  have hsum : ∑ j : Fin (d - 1), varphiN N s (scaleRatioLambda s u ⟨j.1, by omega⟩) =
      s⁻¹ * ∑ j : Fin (d - 1), diagRatioKernel N (u j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [scaleRatioLambda_apply_cast, show u j * s = s * u j by ring,
      show varphiN N s (s * u j) = varphiN N (s * 1) (s * u j) by rw [mul_one],
      varphiN_mul hN hs.ne' 1 (u j), ← diagRatioKernel_eq_varphiN]
  rw [hsum, ← mul_assoc]

private lemma lambdaSystemRHS_scaleRatio_lt {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (p β : ℝ) {s : ℝ} (hs : 0 < s) {u : Fin (d - 1) → ℝ} (hu : ∀ i, 0 < u i)
    (i : Fin (d - 1)) :
    lambdaSystemRHS N p β (scaleRatioLambda s u) ⟨i.1, by omega⟩ =
      gdRatioRHS N d p β s u i * s + u i * gdScaleRHS N d p β s u := by
  rw [lambdaSystemRHS_apply, scaleRatioLambda_apply_cast,
    sum_erase_lt_eq_sum_erase_add_last hd i, scaleRatioLambda_apply_last,
    gdRatioRHS_apply, gdScaleRHS_apply]
  have hmul_pow : (u i * s) ^ ((N : ℝ) * p - 1) =
      (u i) ^ ((N : ℝ) * p - 1) * s ^ ((N : ℝ) * p - 1) := Real.mul_rpow (hu i).le hs.le
  have hs_pow : s ^ ((N : ℝ) * p - 2) * s = s ^ ((N : ℝ) * p - 1) := by
    rw [show (N : ℝ) * p - 2 = (N : ℝ) * p - 1 - 1 by ring, rpow_sub_one_mul hs]
  have hsum_k : ∑ k ∈ Finset.univ.erase i,
        varphiN N (u i * s) (scaleRatioLambda s u ⟨k.1, by omega⟩) =
      s⁻¹ * ∑ k ∈ Finset.univ.erase i, varphiN N (u i) (u k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [scaleRatioLambda_apply_cast, show u i * s = s * u i by ring,
      show u k * s = s * u k by ring, varphiN_mul hN hs.ne']
  have hlast_term : varphiN N (u i * s) s = s⁻¹ * varphiN N (u i) 1 := by
    rw [show u i * s = s * u i by ring,
      show varphiN N (s * u i) s = varphiN N (s * u i) (s * 1) by rw [mul_one],
      varphiN_mul hN hs.ne']
  rw [hmul_pow, hsum_k, hlast_term, ← hs_pow]; field_simp [hs.ne']; ring

/-- Equivalence between the general-`d` `λ`-coordinate Schatten-`p` ODE system and the `(s, u)`
scale-and-ratio ODE system (`1 ≤ N`, `1 ≤ d`, `0 < s(t)`, `∀ i, 0 < u(t)_i`). -/
theorem hasDerivAt_lambda_system_scaleRatio_iff {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (p β : ℝ) {s : ℝ → ℝ} {u : ℝ → Fin (d - 1) → ℝ} {t : ℝ}
    (hs : 0 < s t) (hu : ∀ i, 0 < u t i) :
    (∀ j : Fin d,
      HasDerivAt (fun τ ↦ scaleRatioLambda (s τ) (u τ) j)
        (lambdaSystemRHS N p β (scaleRatioLambda (s t) (u t)) j) t) ↔
      (HasDerivAt s (gdScaleRHS N d p β (s t) (u t)) t ∧
        ∀ i : Fin (d - 1), HasDerivAt (fun τ ↦ u τ i) (gdRatioRHS N d p β (s t) (u t) i) t) := by
  constructor
  · intro hlam
    have hs_deriv : HasDerivAt s (gdScaleRHS N d p β (s t) (u t)) t := by
      have hlast := hlam ⟨d - 1, by omega⟩
      simp only [scaleRatioLambda_apply_last,
        lambdaSystemRHS_scaleRatio_last hN hd p β hs (u t)] at hlast
      exact hlast
    refine ⟨hs_deriv, fun i ↦ ?_⟩
    have hi := hlam ⟨i.1, by omega⟩
    simp only [scaleRatioLambda_apply_cast, lambdaSystemRHS_scaleRatio_lt hN hd p β hs hu i] at hi
    have hev : (fun τ ↦ u τ i) =ᶠ[𝓝 t] ((fun τ ↦ u τ i * s τ) / s) := by
      filter_upwards [hs_deriv.continuousAt.eventually_ne hs.ne'] with τ hτ
      exact (mul_div_cancel_right₀ (u τ i) hτ).symm
    refine ((hi.div hs_deriv hs.ne').congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [hs.ne']; ring
  · rintro ⟨hs_deriv, hu_deriv⟩ j
    by_cases hj : j.1 < d - 1
    · let i : Fin (d - 1) := ⟨j.1, hj⟩
      rw [show j = ⟨i.1, by omega⟩ from Fin.ext rfl]
      simp only [scaleRatioLambda_apply_cast, lambdaSystemRHS_scaleRatio_lt hN hd p β hs hu i]
      exact (hu_deriv i).mul hs_deriv
    · rw [show j = ⟨d - 1, by omega⟩ from Fin.ext (by simp; omega)]
      simp only [scaleRatioLambda_apply_last, lambdaSystemRHS_scaleRatio_last hN hd p β hs (u t)]
      exact hs_deriv

/-- Explicit off-diagonal rational form of the `(s, u)` ODE system for `d ≥ 2` when the ratios are
pairwise distinct and distinct from `1`. -/
theorem hasDerivAt_lambda_system_scaleRatio_of_distinct_iff {N d : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d)
    (p β : ℝ) {s : ℝ → ℝ} {u : ℝ → Fin (d - 1) → ℝ} {t : ℝ}
    (hs : 0 < s t) (hu : ∀ i, 0 < u t i) (hu1 : ∀ j, u t j ≠ 1)
    (hdist : ∀ i k, i ≠ k → u t i ≠ u t k) :
    (∀ j : Fin d,
      HasDerivAt (fun τ ↦ scaleRatioLambda (s τ) (u τ) j)
        (lambdaSystemRHS N p β (scaleRatioLambda (s t) (u t)) j) t) ↔
      (HasDerivAt s
          (-(s t) ^ ((N : ℝ) * p - 1) +
            β⁻¹ * (s t)⁻¹ * ∑ j : Fin (d - 1),
              (-(1 / ((u t j) ^ (2 * N) - 1)) + 1 / ((N : ℝ) * ((u t j) ^ 2 - 1)))) t ∧
        ∀ i : Fin (d - 1),
          HasDerivAt (fun τ ↦ u τ i)
            ((s t) ^ ((N : ℝ) * p - 2) * (u t i - (u t i) ^ ((N : ℝ) * p - 1)) +
              β⁻¹ * ((s t) ^ 2)⁻¹ *
                ((∑ k ∈ Finset.univ.erase i,
                    ((u t i) ^ (2 * N - 1) / ((u t i) ^ (2 * N) - (u t k) ^ (2 * N)) -
                      u t i / ((N : ℝ) * ((u t i) ^ 2 - (u t k) ^ 2)))) +
                  ((u t i) ^ (2 * N - 1) / ((u t i) ^ (2 * N) - 1) -
                    u t i / ((N : ℝ) * ((u t i) ^ 2 - 1))) -
                  u t i * ∑ j : Fin (d - 1),
                    (-(1 / ((u t j) ^ (2 * N) - 1)) +
                      1 / ((N : ℝ) * ((u t j) ^ 2 - 1))))) t) := by
  have hd1 : 1 ≤ d := by omega
  rw [hasDerivAt_lambda_system_scaleRatio_iff hN hd1 p β hs hu]
  have hsum : ∑ j : Fin (d - 1), diagRatioKernel N (u t j) =
      ∑ j : Fin (d - 1), (-(1 / ((u t j) ^ (2 * N) - 1)) + 1 / ((N : ℝ) * ((u t j) ^ 2 - 1))) :=
    Finset.sum_congr rfl fun j _ ↦ diagRatioKernel_of_ne N (hu1 j)
  have hpair : ∀ i : Fin (d - 1),
      (∑ k ∈ Finset.univ.erase i, varphiN N (u t i) (u t k)) + varphiN N (u t i) 1 =
        (∑ k ∈ Finset.univ.erase i,
          ((u t i) ^ (2 * N - 1) / ((u t i) ^ (2 * N) - (u t k) ^ (2 * N)) -
            u t i / ((N : ℝ) * ((u t i) ^ 2 - (u t k) ^ 2)))) +
          ((u t i) ^ (2 * N - 1) / ((u t i) ^ (2 * N) - 1) -
            u t i / ((N : ℝ) * ((u t i) ^ 2 - 1))) := by
    intro i
    congr 1
    · exact Finset.sum_congr rfl fun k hk ↦
        varphiN_of_ne N (hdist i k (Finset.ne_of_mem_erase hk).symm)
    · simpa [one_pow] using varphiN_of_ne N (hu1 i)
  simp only [gdScaleRHS_apply, gdRatioRHS_apply, hsum, hpair]

/-- Two-dimensional scale-and-ratio reduction (`d = 2`): under `λ(τ) = ![u(τ) s(τ), s(τ)]` with
`s(t) > 0` and `u(t) > 0`, the `λ`-system is equivalent to the coupled `(s, u)` ODEs via
`diagRatioKernel` and `varphiN`. -/
theorem hasDerivAt_lambda_system_d2_iff {N : ℕ} (hN : 1 ≤ N) (p β : ℝ)
    {s u : ℝ → ℝ} {t : ℝ} (hs : 0 < s t) (hu : 0 < u t) :
    (∀ j : Fin 2,
      HasDerivAt (fun τ ↦ (![u τ * s τ, s τ] : Fin 2 → ℝ) j)
        (lambdaSystemRHS N p β ![u t * s t, s t] j) t) ↔
      (HasDerivAt s (-(s t) ^ ((N : ℝ) * p - 1) + β⁻¹ * (s t)⁻¹ * diagRatioKernel N (u t)) t ∧
        HasDerivAt u
          ((s t) ^ ((N : ℝ) * p - 2) * (u t - (u t) ^ ((N : ℝ) * p - 1)) +
            β⁻¹ * ((s t) ^ 2)⁻¹ * (varphiN N (u t) 1 - u t * diagRatioKernel N (u t))) t) := by
  have hparam : ∀ τ : ℝ, (![u τ * s τ, s τ] : Fin 2 → ℝ) =
      scaleRatioLambda (s τ) (fun _ : Fin 1 ↦ u τ) := by
    intro τ; ext j; fin_cases j <;> simp [scaleRatioLambda_def]
  simp_rw [hparam]
  rw [hasDerivAt_lambda_system_scaleRatio_iff hN (by decide : 1 ≤ 2) p β hs (fun _ ↦ hu),
    Fin.forall_fin_one]
  simp [gdScaleRHS_apply, gdRatioRHS_apply]

/-- Explicit off-diagonal two-dimensional `(s, u)` system when `u(t) ≠ 1`: the rational interaction
term simplifies to `(u^{2N - 1} + u) / (u^{2N} - 1) - 2 u / (N (u^2 - 1))`. -/
theorem hasDerivAt_lambda_system_d2_of_ne_one_iff {N : ℕ} (hN : 1 ≤ N) (p β : ℝ)
    {s u : ℝ → ℝ} {t : ℝ} (hs : 0 < s t) (hu : 0 < u t) (hu1 : u t ≠ 1) :
    (∀ j : Fin 2,
      HasDerivAt (fun τ ↦ (![u τ * s τ, s τ] : Fin 2 → ℝ) j)
        (lambdaSystemRHS N p β ![u t * s t, s t] j) t) ↔
      (HasDerivAt s
          (-(s t) ^ ((N : ℝ) * p - 1) +
            β⁻¹ * (s t)⁻¹ * (-(1 / ((u t) ^ (2 * N) - 1)) + 1 / ((N : ℝ) * ((u t) ^ 2 - 1)))) t ∧
        HasDerivAt u
          ((s t) ^ ((N : ℝ) * p - 2) * (u t - (u t) ^ ((N : ℝ) * p - 1)) +
            β⁻¹ * ((s t) ^ 2)⁻¹ *
              (((u t) ^ (2 * N - 1) + u t) / ((u t) ^ (2 * N) - 1) -
                2 * u t / ((N : ℝ) * ((u t) ^ 2 - 1)))) t) := by
  rw [hasDerivAt_lambda_system_d2_iff hN p β hs hu, diagRatioKernel_of_ne N hu1,
    varphiN_of_ne N hu1]
  have hrat : (u t) ^ (2 * N - 1) / ((u t) ^ (2 * N) - 1 ^ (2 * N)) -
        u t / ((N : ℝ) * ((u t) ^ 2 - 1 ^ 2)) -
        u t * (-(1 / ((u t) ^ (2 * N) - 1)) + 1 / ((N : ℝ) * ((u t) ^ 2 - 1))) =
      ((u t) ^ (2 * N - 1) + u t) / ((u t) ^ (2 * N) - 1) -
        2 * u t / ((N : ℝ) * ((u t) ^ 2 - 1)) := by
    simp only [one_pow, div_eq_mul_inv]; ring
  rw [hrat]

/-! ### 4. Collision Limits and Invariance of Isotropic Ratios -/

private lemma continuousOn_finset_sum {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} {U : Set X} (hf : ∀ a ∈ s, ContinuousOn (f a) U) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Joint continuity of `varphiN N` on `(0, ∞) × (0, ∞)` for `1 ≤ N`. -/
theorem continuousOn_varphiN {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun q : ℝ × ℝ ↦ varphiN N q.1 q.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hdphi : ContinuousOn (fun q : ℝ × ℝ ↦ dPhiN1 N q.1 q.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    simp only [dPhiN1_def]
    exact continuousOn_finset_sum _ fun m _ ↦
      (continuousOn_const.mul (continuous_fst.continuousOn.pow _)).mul
        (continuous_snd.continuousOn.pow _)
  have hphi : ContinuousOn (fun q : ℝ × ℝ ↦ phiN N q.1 q.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    simp only [phiN_def]
    exact continuousOn_finset_sum _ fun m _ ↦
      (continuous_fst.continuousOn.pow _).mul (continuous_snd.continuousOn.pow _)
  refine (continuousOn_const.mul (hdphi.div hphi fun q hq ↦ (phiN_pos hN hq.1 hq.2).ne')).congr
    fun q hq ↦ varphiN_eq_dPhiN1_div_phiN hN hq.1 hq.2

/-- Continuity of `b ↦ varphiN N a b` at the collision point `b = a > 0` (`1 ≤ N`). -/
theorem continuousAt_varphiN_diag {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    ContinuousAt (varphiN N a) a := by
  have hcont := (continuousOn_varphiN hN).continuousAt
    ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds (⟨ha, ha⟩ : (a, a) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0))
  simpa [Function.comp_def] using hcont.comp (continuousAt_const.prodMk continuousAt_id)

/-- Punctured collision limit `lim_{b → a, b ≠ a} φ_N(a, b) = (N - 1) / (2 N a)` for `1 ≤ N` and
`a > 0`. -/
theorem tendsto_varphiN_diag {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun b : ℝ ↦ varphiN N a b) (𝓝[≠] a)
      (𝓝 (((N : ℝ) - 1) / (2 * (N : ℝ) * a))) := by
  simpa [varphiN_self] using
    (continuousAt_varphiN_diag hN ha).tendsto.mono_left nhdsWithin_le_nhds

/-- Explicit off-diagonal rational collision limit
`lim_{b → a, b ≠ a} (a^{2N - 1} / (a^{2N} - b^{2N}) - a / (N (a^2 - b^2))) = (N - 1) / (2 N a)`
for `1 ≤ N` and `a > 0`. -/
theorem tendsto_varphiN_offDiag {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    Tendsto
      (fun b : ℝ ↦ a ^ (2 * N - 1) / (a ^ (2 * N) - b ^ (2 * N)) - a / ((N : ℝ) * (a ^ 2 - b ^ 2)))
      (𝓝[≠] a) (𝓝 (((N : ℝ) - 1) / (2 * (N : ℝ) * a))) := by
  refine (tendsto_varphiN_diag hN ha).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact varphiN_of_ne N fun h ↦ hb h.symm

/-- Continuity of `diagRatioKernel N` at `u = 1` for `1 ≤ N`. -/
theorem continuousAt_diagRatioKernel_one {N : ℕ} (hN : 1 ≤ N) :
    ContinuousAt (diagRatioKernel N) 1 := by
  rw [funext (diagRatioKernel_eq_varphiN N)]
  exact continuousAt_varphiN_diag hN zero_lt_one

/-- Punctured diagonal limit
`lim_{u → 1, u ≠ 1} (-(u^{2N} - 1)⁻¹ + (N (u^2 - 1))⁻¹) = (N - 1) / (2 N)` for `1 ≤ N`. -/
theorem tendsto_diagRatioKernel_one {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun u : ℝ ↦ -(1 / (u ^ (2 * N) - 1)) + 1 / ((N : ℝ) * (u ^ 2 - 1)))
      (𝓝[≠] 1) (𝓝 (((N : ℝ) - 1) / (2 * (N : ℝ)))) := by
  have ht : Tendsto (diagRatioKernel N) (𝓝[≠] 1) (𝓝 (((N : ℝ) - 1) / (2 * (N : ℝ)))) := by
    simpa [diagRatioKernel_one] using
      (continuousAt_diagRatioKernel_one hN).tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact diagRatioKernel_of_ne N hu

/-- On the isotropic ratio locus `u = fun _ ↦ 1`, the ratio vector field `gdRatioRHS` vanishes
identically in every coordinate `i : Fin (d - 1)`. -/
theorem gdRatioRHS_const_one (N d : ℕ) (p β s : ℝ) (i : Fin (d - 1)) :
    gdRatioRHS N d p β s (fun _ : Fin (d - 1) ↦ 1) i = 0 := by
  rw [gdRatioRHS_apply, Real.one_rpow, sub_self, mul_zero, zero_add]
  simp only [varphiN_self, mul_one, diagRatioKernel_one, one_mul, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin]
  have hcard : ((Finset.univ.erase i).card : ℝ) + 1 = ((d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_erase_add_one (Finset.mem_univ i)).trans (Finset.card_fin (d - 1))
  rw [show ((Finset.univ.erase i).card : ℝ) * (((N : ℝ) - 1) / (2 * (N : ℝ))) +
        ((N : ℝ) - 1) / (2 * (N : ℝ)) - ((d - 1 : ℕ) : ℝ) * (((N : ℝ) - 1) / (2 * (N : ℝ))) = 0 by
      linear_combination (((N : ℝ) - 1) / (2 * (N : ℝ))) * hcard, mul_zero]

/-- Invariance of `u ≡ 1` in `(s, u)`-coordinates: `(s(t), fun _ ↦ 1)` solves the `(s, u)` system
if and only if `s(t)` solves the scalar ODE
`s' = -s^{Np - 1} + β⁻¹ s⁻¹ ((d - 1) (N - 1) / (2 N))`. -/
theorem hasDerivAt_scaleRatio_const_one_iff (N d : ℕ) (p β : ℝ) {s : ℝ → ℝ} {t : ℝ} :
    (HasDerivAt s (gdScaleRHS N d p β (s t) (fun _ : Fin (d - 1) ↦ 1)) t ∧
      ∀ i : Fin (d - 1),
        HasDerivAt (fun _ : ℝ ↦ (1 : ℝ))
          (gdRatioRHS N d p β (s t) (fun _ : Fin (d - 1) ↦ 1) i) t) ↔
      HasDerivAt s
        (-(s t) ^ ((N : ℝ) * p - 1) +
          β⁻¹ * (s t)⁻¹ * (((d - 1 : ℕ) : ℝ) * (((N : ℝ) - 1) / (2 * (N : ℝ))))) t := by
  have hu0 (i : Fin (d - 1)) : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ))
      (gdRatioRHS N d p β (s t) (fun _ : Fin (d - 1) ↦ 1) i) t := by
    rw [gdRatioRHS_const_one]; exact hasDerivAt_const t (1 : ℝ)
  have hs_rhs : gdScaleRHS N d p β (s t) (fun _ : Fin (d - 1) ↦ 1) =
      -(s t) ^ ((N : ℝ) * p - 1) +
        β⁻¹ * (s t)⁻¹ * (((d - 1 : ℕ) : ℝ) * (((N : ℝ) - 1) / (2 * (N : ℝ)))) := by
    simp [gdScaleRHS_apply]
  rw [hs_rhs]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hu0⟩⟩

/-! ### 5. Exact Diagonal Solution, Hypergeometric Quadrature, and Equilibrium Erratum -/

/-- Equilibrium singular value `σ_⋆ = (((d - 1) / (2 β)) (1 - 1 / N))^{1 / p}` of the Schatten-`p`
free energy. -/
noncomputable def schattenEquilibriumSigma (N d : ℕ) (p β : ℝ) : ℝ :=
  (((d : ℝ) - 1) / (2 * β) * (1 - 1 / (N : ℝ))) ^ (1 / p)

/-- Definitional expansion of `schattenEquilibriumSigma`. -/
theorem schattenEquilibriumSigma_def (N d : ℕ) (p β : ℝ) :
    schattenEquilibriumSigma N d p β =
      (((d : ℝ) - 1) / (2 * β) * (1 - 1 / (N : ℝ))) ^ (1 / p) := by rfl

/-- Equilibrium root scale `s_⋆ = σ_⋆^{1 / N}` in `λ`-coordinates for the Schatten-`p` free
energy. -/
noncomputable def schattenEquilibriumScale (N d : ℕ) (p β : ℝ) : ℝ :=
  schattenEquilibriumSigma N d p β ^ ((1 : ℝ) / N)

/-- Definitional expansion of `schattenEquilibriumScale`. -/
theorem schattenEquilibriumScale_def (N d : ℕ) (p β : ℝ) :
    schattenEquilibriumScale N d p β =
      schattenEquilibriumSigma N d p β ^ ((1 : ℝ) / N) := by rfl

/-- Strict positivity of `schattenEquilibriumSigma` when `2 ≤ N`, `2 ≤ d`, and `0 < β`. -/
theorem schattenEquilibriumSigma_pos {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) (p : ℝ)
    {β : ℝ} (hβ : 0 < β) :
    0 < schattenEquilibriumSigma N d p β := by
  rw [schattenEquilibriumSigma_def]
  have hd1 : 0 < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : 0 < 1 - 1 / (N : ℝ) := by
    linarith [(div_lt_one (by linarith : (0 : ℝ) < N)).mpr (by linarith : (1 : ℝ) < N)]
  exact Real.rpow_pos_of_pos (mul_pos (div_pos hd1 (by positivity)) hN1) _

/-- Strict positivity of `schattenEquilibriumScale` when `2 ≤ N`, `2 ≤ d`, and `0 < β`. -/
theorem schattenEquilibriumScale_pos {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) (p : ℝ)
    {β : ℝ} (hβ : 0 < β) :
    0 < schattenEquilibriumScale N d p β :=
  Real.rpow_pos_of_pos (schattenEquilibriumSigma_pos hN hd p hβ) _

/-- Balance power identity `s_⋆^{N p} = ((d - 1) / (2 β)) (1 - 1 / N)` for `1 ≤ N`, `1 ≤ d`,
`0 < p`, and `0 < β`. -/
theorem schattenEquilibriumScale_rpow_mul {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {p β : ℝ} (hp : 0 < p) (hβ : 0 < β) :
    schattenEquilibriumScale N d p β ^ ((N : ℝ) * p) =
      ((d : ℝ) - 1) / (2 * β) * (1 - 1 / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set C := ((d : ℝ) - 1) / (2 * β) * (1 - 1 / (N : ℝ))
  have hC : 0 ≤ C := by
    have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
    have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN1 : 0 ≤ 1 - 1 / (N : ℝ) := by
      linarith [(div_le_one (by linarith : (0 : ℝ) < N)).mpr hN_ge]
    exact mul_nonneg (div_nonneg hd1 (by positivity)) hN1
  rw [schattenEquilibriumScale_def, schattenEquilibriumSigma_def,
    ← Real.rpow_mul (Real.rpow_nonneg hC _), ← Real.rpow_mul hC,
    show 1 / p * ((1 : ℝ) / (N : ℝ) * ((N : ℝ) * p)) = 1 by field_simp [hN0, hp.ne'],
    Real.rpow_one]

/-- Gauss hypergeometric quadrature function
`𝒯(s) = (s^2 / (2 s_⋆^ν)) ₂F₁(1, 2 / ν; 1 + 2 / ν; (s / s_⋆)^ν)`. -/
noncomputable def diagonalQuadrature (ν sStar s : ℝ) : ℝ :=
  (s ^ 2 / (2 * sStar ^ ν)) *
    ordinaryHypergeometric (1 : ℝ) (2 / ν) (1 + 2 / ν) ((s / sStar) ^ ν)

/-- Definitional expansion of `diagonalQuadrature`. -/
theorem diagonalQuadrature_def (ν sStar s : ℝ) :
    diagonalQuadrature ν sStar s =
      (s ^ 2 / (2 * sStar ^ ν)) *
        ordinaryHypergeometric (1 : ℝ) (2 / ν) (1 + 2 / ν) ((s / sStar) ^ ν) := by rfl

private lemma ascPochhammer_eval_mul_add_eq (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval a * (a + (n : ℝ)) = a * (ascPochhammer ℝ n).eval (a + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast
    linear_combination (a + (m : ℝ) + 1) * ih

private lemma ascPochhammer_eval_two (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
  have h := ascPochhammer_eval_mul_add_eq (1 : ℝ) n
  rw [ascPochhammer_eval_one, show (1 : ℝ) + 1 = 2 by ring, one_mul] at h
  linear_combination -h

private lemma ordinaryHypergeometricCoefficient_one_left {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ordinaryHypergeometricCoefficient (1 : ℝ) a (1 + a) n = a / (a + (n : ℝ)) := by
  have han : a + (n : ℝ) ≠ 0 := by positivity
  have hpoch_ne : (ascPochhammer ℝ n).eval (a + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
    linarith [show 0 < a + 1 + (k : ℝ) by positivity]
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one, add_comm (1 : ℝ) a]
  rw [eq_div_iff han]
  calc
    (n.factorial : ℝ)⁻¹ * (n.factorial : ℝ) * (ascPochhammer ℝ n).eval a *
        ((ascPochhammer ℝ n).eval (a + 1))⁻¹ * (a + (n : ℝ))
        = ((n.factorial : ℝ)⁻¹ * (n.factorial : ℝ)) *
            ((ascPochhammer ℝ n).eval a * (a + (n : ℝ))) *
            ((ascPochhammer ℝ n).eval (a + 1))⁻¹ := by ring
    _ = a := by
          rw [inv_mul_cancel₀ hn_ne, one_mul, ascPochhammer_eval_mul_add_eq,
            mul_inv_cancel_right₀ hpoch_ne]

private lemma ordinaryHypergeometricCoefficient_two_left {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ordinaryHypergeometricCoefficient (2 : ℝ) (a + 1) (a + 2) n =
      ((n : ℝ) + 1) * ((a + 1) / (a + 1 + (n : ℝ))) := by
  have han : a + 1 + (n : ℝ) ≠ 0 := by positivity
  have hpoch_ne : (ascPochhammer ℝ n).eval (a + 2) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
    linarith [show 0 < a + 2 + (k : ℝ) by positivity]
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hid := ascPochhammer_eval_mul_add_eq (a + 1) n
  rw [show a + 1 + 1 = a + 2 by ring] at hid
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_two]
  rw [← mul_div_assoc, eq_div_iff han]
  calc
    (n.factorial : ℝ)⁻¹ * (((n : ℝ) + 1) * (n.factorial : ℝ)) *
        (ascPochhammer ℝ n).eval (a + 1) *
        ((ascPochhammer ℝ n).eval (a + 2))⁻¹ * (a + 1 + (n : ℝ))
        = ((n.factorial : ℝ)⁻¹ * (n.factorial : ℝ)) * ((n : ℝ) + 1) *
            ((ascPochhammer ℝ n).eval (a + 1) * (a + 1 + (n : ℝ))) *
            ((ascPochhammer ℝ n).eval (a + 2))⁻¹ := by ring
    _ = ((n : ℝ) + 1) * (a + 1) := by
          rw [inv_mul_cancel₀ hn_ne, one_mul, hid, mul_assoc, mul_inv_cancel_right₀ hpoch_ne]

/-- Hypergeometric primitive derivative: for `0 < a` and `0 < z < 1`, the function
`w ↦ (w^a / a) ₂F₁(1, a; 1 + a; w)` has derivative `z^{a - 1} / (1 - z)` at `z`. -/
theorem hasDerivAt_hypergeometric_primitive {a z : ℝ} (ha : 0 < a) (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (fun w : ℝ ↦ (w ^ a / a) * ordinaryHypergeometric (1 : ℝ) a (1 + a) w)
      (z ^ (a - 1) / (1 - z)) z := by
  have ha0 : a ≠ 0 := ha.ne'
  have ha1_ne : 1 + a ≠ 0 := by positivity
  have hznorm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hz0]
  have hc : ∀ n : ℕ, (1 + a) + (n : ℝ) ≠ 0 := fun _ ↦ by positivity
  have hd_pow : HasDerivAt (fun w : ℝ ↦ w ^ a / a) (z ^ (a - 1)) z :=
    ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hz0.ne')).div_const a).congr_deriv
      (by field_simp [ha0])
  refine (hd_pow.mul (hasDerivAt_ordinaryHypergeometric (1 : ℝ) a hc hznorm)).congr_deriv ?_
  have hsum1 : HasSum (fun n : ℕ ↦ (a / (a + (n : ℝ))) * z ^ n)
      (ordinaryHypergeometric (1 : ℝ) a (1 + a) z) :=
    (hasSum_ordinaryHypergeometric (1 : ℝ) a (1 + a) hznorm).congr_fun fun n ↦ by
      rw [ordinaryHypergeometricCoefficient_one_left ha n]
  have hsum2_raw : HasSum
      (fun m : ℕ ↦ ((m : ℝ) + 1) / (a + 1 + (m : ℝ)) * z ^ (m + 1))
      ((z / (1 + a)) * ordinaryHypergeometric (1 + 1) (a + 1) (1 + a + 1) z) := by
    refine ((hasSum_ordinaryHypergeometric ((1 : ℝ) + 1) (a + 1) (1 + a + 1) hznorm).mul_left
      (z / (1 + a))).congr_fun fun m ↦ ?_
    rw [show (1 : ℝ) + 1 = 2 by ring, show (1 : ℝ) + a + 1 = a + 2 by ring,
      ordinaryHypergeometricCoefficient_two_left ha m, pow_succ]
    have hm_den : a + 1 + (m : ℝ) ≠ 0 := by positivity
    field_simp [ha1_ne, hm_den]; ring
  have hsum2 : HasSum (fun n : ℕ ↦ ((n : ℝ) / (a + (n : ℝ))) * z ^ n)
      ((z / (1 + a)) * ordinaryHypergeometric (1 + 1) (a + 1) (1 + a + 1) z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_div, zero_mul,
      sub_zero]
    exact hsum2_raw.congr_fun fun m ↦ by push_cast; congr 2; ring
  have hcomb : ordinaryHypergeometric (1 : ℝ) a (1 + a) z +
      (z / (1 + a)) * ordinaryHypergeometric (1 + 1) (a + 1) (1 + a + 1) z = (1 - z)⁻¹ := by
    refine (hsum1.add hsum2).unique ((hasSum_geometric_of_lt_one hz0.le hz1).congr_fun fun n ↦ ?_)
    have hden : a + (n : ℝ) ≠ 0 := by positivity
    rw [← add_mul, ← add_div, div_self hden, one_mul]
  have hpow_z : z ^ a / a * (1 * a / (1 + a)) = z ^ (a - 1) * (z / (1 + a)) := by
    rw [← rpow_sub_one_mul hz0 a]; field_simp [ha0, ha1_ne]
  rw [← mul_assoc (z ^ a / a), hpow_z, mul_assoc (z ^ (a - 1)), ← mul_add, hcomb, div_eq_mul_inv]

/-- Exact derivative `𝒯'(s) = s / (s_⋆^ν - s^ν)` of `diagonalQuadrature ν sStar` for `0 < ν`,
`0 < sStar`, and `0 < s < sStar`. -/
theorem hasDerivAt_diagonalQuadrature {ν sStar s : ℝ} (hν : 0 < ν) (hsStar : 0 < sStar)
    (hs0 : 0 < s) (hs1 : s < sStar) :
    HasDerivAt (diagonalQuadrature ν sStar) (s / (sStar ^ ν - s ^ ν)) s := by
  have hν0 : ν ≠ 0 := hν.ne'
  have hsStar0 : sStar ≠ 0 := hsStar.ne'
  set a := 2 / ν
  have ha : 0 < a := by positivity
  set z := (s / sStar) ^ ν
  have hquot_pos : 0 < s / sStar := div_pos hs0 hsStar
  have hz0 : 0 < z := Real.rpow_pos_of_pos hquot_pos ν
  have hz1 : z < 1 := Real.rpow_lt_one hquot_pos.le ((div_lt_one hsStar).mpr hs1) hν
  have hd_z : HasDerivAt (fun w : ℝ ↦ (w / sStar) ^ ν)
      (ν * (s / sStar) ^ (ν - 1) * (1 / sStar)) s := by
    simpa [Function.comp_def, one_div] using
      (Real.hasDerivAt_rpow_const (p := ν) (Or.inl hquot_pos.ne')).comp s
        ((hasDerivAt_id s).div_const sStar)
  have hd_scaled := ((hasDerivAt_hypergeometric_primitive ha hz0 hz1).comp s hd_z).const_mul
    (sStar ^ (2 - ν) / ν)
  have hsν_ne : sStar ^ ν ≠ 0 := (Real.rpow_pos_of_pos hsStar ν).ne'
  have hs_split : sStar ^ (2 - ν) = sStar ^ 2 / sStar ^ ν := by
    rw [Real.rpow_sub hsStar, Real.rpow_two]
  have hev : diagonalQuadrature ν sStar =ᶠ[𝓝 s] fun w ↦ (sStar ^ (2 - ν) / ν) *
        (((fun u ↦ (u ^ a / a) * ordinaryHypergeometric (1 : ℝ) a (1 + a) u) ∘
          fun w ↦ (w / sStar) ^ ν) w) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs0] with w hw
    have hwq : 0 < w / sStar := div_pos hw hsStar
    have hza : ((w / sStar) ^ ν) ^ a = w ^ 2 / sStar ^ 2 := by
      rw [← Real.rpow_mul hwq.le, show ν * a = (2 : ℕ) by dsimp [a]; field_simp [hν0],
        Real.rpow_natCast, div_pow]
    have hpref : (sStar ^ (2 - ν) / ν) * ((w ^ 2 / sStar ^ 2) / a) = w ^ 2 / (2 * sStar ^ ν) := by
      dsimp only [a]; rw [hs_split]; field_simp [hν0, hsStar0, hsν_ne]
    simp only [Function.comp_apply, diagonalQuadrature_def, hza, ← mul_assoc, hpref, a]
  refine (hd_scaled.congr_of_eventuallyEq hev).congr_deriv ?_
  have hz_prod : z ^ (a - 1) * (s / sStar) ^ (ν - 1) = s / sStar := by
    dsimp only [z]
    rw [← Real.rpow_mul hquot_pos.le, ← Real.rpow_add hquot_pos,
      show ν * (a - 1) + (ν - 1) = 1 by dsimp [a]; field_simp [hν0]; ring, Real.rpow_one]
  have h1z : 1 - z = (sStar ^ ν - s ^ ν) / sStar ^ ν := by
    dsimp only [z]; rw [Real.div_rpow hs0.le hsStar.le]; field_simp [hsν_ne]
  have hsub_ne : sStar ^ ν - s ^ ν ≠ 0 := (sub_pos.mpr (Real.rpow_lt_rpow hs0.le hs1 hν)).ne'
  calc
    (sStar ^ (2 - ν) / ν) * ((z ^ (a - 1) / (1 - z)) * (ν * (s / sStar) ^ (ν - 1) * (1 / sStar)))
        = (sStar ^ (2 - ν) / ν) * (ν * (z ^ (a - 1) * (s / sStar) ^ (ν - 1)) * (1 / sStar)) /
            (1 - z) := by ring
    _ = (sStar ^ 2 / sStar ^ ν / ν) * (ν * (s / sStar) * (1 / sStar)) /
          ((sStar ^ ν - s ^ ν) / sStar ^ ν) := by rw [hz_prod, h1z, hs_split]
    _ = s / (sStar ^ ν - s ^ ν) := by field_simp [hν0, hsStar0, hsν_ne, hsub_ne]

/-- Along `diagonalChamber d`, the isotropic curve `σ(τ) = vecDiag d (s(τ)^N)` (`s > 0`) solves
the Schatten-`p` chamber gradient flow if and only if `s` solves the scalar ODE
`s' = -s^{ν - 1} + s_⋆^ν / s` with `ν = N p` and `s_⋆ = schattenEquilibriumScale N d p β`. -/
theorem hasDerivAt_vecDiag_schatten_flow_iff_scalar_ode {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {p : ℝ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β) {s : ℝ → ℝ} {t : ℝ}
    (hs : ∀ᶠ τ in 𝓝 t, 0 < s τ) :
    (∀ i : Fin d,
      HasDerivAt (fun τ ↦ vecDiag d (s τ ^ N) i)
        (-(N : ℝ) * (vecDiag d (s t ^ N) i) ^ (2 - (2 : ℝ) / N) *
          fderiv ℝ (freeEnergyChamber (schattenEnergy p hp) N d β)
            (vecDiag d (s t ^ N)) (Pi.single i 1)) t) ↔
      HasDerivAt s
        (-(s t) ^ ((N : ℝ) * p - 1) +
          schattenEquilibriumScale N d p β ^ ((N : ℝ) * p) / s t) t := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_t : 0 < s t := hs.self_of_nhds
  have hpos_vec : ∀ᶠ τ in 𝓝 t, ∀ j : Fin d, 0 < vecDiag d (s τ ^ N) j := by
    filter_upwards [hs] with τ hτ j; simpa using pow_pos hτ N
  have hlam_eq : ∀ᶠ τ in 𝓝 t, ∀ i : Fin d,
      lambdaOfSigma N d (vecDiag d (s τ ^ N)) i = s τ := by
    filter_upwards [hs] with τ hτ i
    have h := congrFun (lambdaOfSigma_sigmaOfLambda hN (lam := vecDiag d (s τ))
      (fun j ↦ by rw [vecDiag_apply]; exact hτ.le)) i
    simpa [sigmaOfLambda_def, vecDiag_def] using h
  have hlam_t : lambdaOfSigma N d (vecDiag d (s t ^ N)) = vecDiag d (s t) := by
    ext i; rw [vecDiag_apply]; exact hlam_eq.self_of_nhds i
  have hrhs_eq : ∀ i : Fin d,
      lambdaSystemRHS N p β (vecDiag d (s t)) i =
        -(s t) ^ ((N : ℝ) * p - 1) +
          schattenEquilibriumScale N d p β ^ ((N : ℝ) * p) / s t := by
    intro i
    rw [lambdaSystemRHS_apply, schattenEquilibriumScale_rpow_mul hN hd (by linarith) hβ]
    simp only [vecDiag_apply, varphiN_self, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
    congr 1; field_simp [hN0, hβ.ne', hs_t.ne']
  constructor
  · intro hall
    let i₀ : Fin d := ⟨0, by omega⟩
    have hi₀ := (hasDerivAt_sigma_schatten_flow_iff_lambda hN hp β hpos_vec i₀).mp (hall i₀)
    rw [hlam_t, hrhs_eq i₀] at hi₀
    exact hi₀.congr_of_eventuallyEq (by filter_upwards [hlam_eq] with τ hτ; exact (hτ i₀).symm)
  · intro hs_ode i
    rw [hasDerivAt_sigma_schatten_flow_iff_lambda hN hp β hpos_vec i, hlam_t, hrhs_eq i]
    exact hs_ode.congr_of_eventuallyEq (by filter_upwards [hlam_eq] with τ hτ; exact hτ i)

/-- Exact Gauss hypergeometric quadrature on `(0, s_⋆)`: every solution `s` of
`s' = -s^{ν - 1} + s_⋆^ν / s` on a convex time set `I` satisfying `0 < s(τ) < s_⋆` obeys
`t - t₀ = diagonalQuadrature ν sStar (s t) - diagonalQuadrature ν sStar (s t₀)`. -/
theorem diagonal_quadrature_of_lt {ν sStar : ℝ} (hν : 0 < ν) (hsStar : 0 < sStar)
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    {s : ℝ → ℝ} (hdom : ∀ τ ∈ I, 0 < s τ ∧ s τ < sStar)
    (hode : ∀ τ ∈ I, HasDerivAt s (-(s τ) ^ (ν - 1) + sStar ^ ν / s τ) τ) :
    t - t₀ = diagonalQuadrature ν sStar (s t) - diagonalQuadrature ν sStar (s t₀) := by
  have huIcc : Set.uIcc t₀ t ⊆ I := hI.ordConnected.uIcc_subset ht₀ ht
  have hcomp : ∀ τ ∈ Set.uIcc t₀ t,
      HasDerivAt (fun r ↦ diagonalQuadrature ν sStar (s r)) 1 τ := by
    intro τ hτ
    rcases hdom τ (huIcc hτ) with ⟨hs0, hs1⟩
    refine ((hasDerivAt_diagonalQuadrature hν hsStar hs0 hs1).comp τ
      (hode τ (huIcc hτ))).congr_deriv ?_
    have hsub_ne : sStar ^ ν - (s τ) ^ ν ≠ 0 :=
      (sub_pos.mpr (Real.rpow_lt_rpow hs0.le hs1 hν)).ne'
    have hnum : s τ * (-(s τ) ^ (ν - 1) + sStar ^ ν / s τ) = sStar ^ ν - (s τ) ^ ν := by
      rw [mul_add, mul_neg, mul_comm (s τ) ((s τ) ^ (ν - 1)), rpow_sub_one_mul hs0,
        mul_div_cancel₀ _ hs0.ne']; ring
    rw [div_mul_eq_mul_div, hnum, div_self hsub_ne]
  simpa [intervalIntegral.integral_const] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp intervalIntegrable_const

/-- Separation-of-variables integral quadrature `t - t₀ = ∫_{s(t₀)}^{s(t)} u / (s_⋆^ν - u^ν) du`
for every positive non-equilibrium solution (`0 < s(τ)` and `s(τ) ≠ s_⋆`) on a convex time set `I`,
covering both sub-equilibrium `(0, s_⋆)` and super-equilibrium `(s_⋆, ∞)` regimes. -/
theorem diagonal_integral_quadrature_of_ne {ν sStar : ℝ} (hν : 0 < ν) (hsStar : 0 < sStar)
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    {s : ℝ → ℝ} (hdom : ∀ τ ∈ I, 0 < s τ ∧ s τ ≠ sStar)
    (hode : ∀ τ ∈ I, HasDerivAt s (-(s τ) ^ (ν - 1) + sStar ^ ν / s τ) τ) :
    t - t₀ = ∫ u in s t₀..s t, u / (sStar ^ ν - u ^ ν) := by
  have huIcc : Set.uIcc t₀ t ⊆ I := hI.ordConnected.uIcc_subset ht₀ ht
  let s' : ℝ → ℝ := fun τ ↦ -(s τ) ^ (ν - 1) + sStar ^ ν / s τ
  let g : ℝ → ℝ := fun u ↦ u / (sStar ^ ν - u ^ ν)
  have hs_deriv : ∀ τ ∈ Set.uIcc t₀ t, HasDerivAt s (s' τ) τ := fun τ hτ ↦ hode τ (huIcc hτ)
  have hs_cont : ContinuousOn s (Set.uIcc t₀ t) :=
    fun τ hτ ↦ (hs_deriv τ hτ).continuousAt.continuousWithinAt
  have hs'_cont : ContinuousOn s' (Set.uIcc t₀ t) :=
    (ContinuousOn.neg (ContinuousOn.rpow hs_cont continuousOn_const
      fun τ hτ ↦ Or.inl (hdom τ (huIcc hτ)).1.ne')).add
      (continuousOn_const.div hs_cont fun τ hτ ↦ (hdom τ (huIcc hτ)).1.ne')
  have hg_cont : ContinuousOn g (s '' Set.uIcc t₀ t) := by
    refine continuousOn_id.div (continuousOn_const.sub
      (ContinuousOn.rpow continuousOn_id continuousOn_const ?_)) ?_
    · rintro _ ⟨τ, hτ, rfl⟩; exact Or.inl (hdom τ (huIcc hτ)).1.ne'
    · rintro _ ⟨τ, hτ, rfl⟩ hsub
      rcases hdom τ (huIcc hτ) with ⟨hs0, hsne⟩
      exact hsne ((Real.rpow_left_inj hs0.le hsStar.le hν.ne').mp (sub_eq_zero.mp hsub).symm)
  have hunit : ∀ τ ∈ Set.uIcc t₀ t, (g ∘ s) τ * s' τ = 1 := by
    intro τ hτ
    rcases hdom τ (huIcc hτ) with ⟨hs0, hsne⟩
    have hsub_ne : sStar ^ ν - (s τ) ^ ν ≠ 0 := fun hsub ↦
      hsne ((Real.rpow_left_inj hs0.le hsStar.le hν.ne').mp (sub_eq_zero.mp hsub).symm)
    dsimp only [Function.comp_apply, g, s']
    have hnum : s τ * (-(s τ) ^ (ν - 1) + sStar ^ ν / s τ) = sStar ^ ν - (s τ) ^ ν := by
      rw [mul_add, mul_neg, mul_comm (s τ) ((s τ) ^ (ν - 1)), rpow_sub_one_mul hs0,
        mul_div_cancel₀ _ hs0.ne']; ring
    rw [div_mul_eq_mul_div, hnum, div_self hsub_ne]
  rw [← intervalIntegral.integral_comp_mul_deriv' hs_deriv hs'_cont hg_cont,
    intervalIntegral.integral_congr hunit]
  simp [intervalIntegral.integral_const]

/-- Separation-of-variables integral quadrature on `(0, s_⋆)`. -/
theorem diagonal_integral_quadrature_of_lt {ν sStar : ℝ} (hν : 0 < ν) (hsStar : 0 < sStar)
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    {s : ℝ → ℝ} (hdom : ∀ τ ∈ I, 0 < s τ ∧ s τ < sStar)
    (hode : ∀ τ ∈ I, HasDerivAt s (-(s τ) ^ (ν - 1) + sStar ^ ν / s τ) τ) :
    t - t₀ = ∫ u in s t₀..s t, u / (sStar ^ ν - u ^ ν) :=
  diagonal_integral_quadrature_of_ne hν hsStar hI ht₀ ht
    (fun τ hτ ↦ ⟨(hdom τ hτ).1, (hdom τ hτ).2.ne⟩) hode

/-- Separation-of-variables integral quadrature on `(s_⋆, ∞)`. -/
theorem diagonal_integral_quadrature_of_gt {ν sStar : ℝ} (hν : 0 < ν) (hsStar : 0 < sStar)
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    {s : ℝ → ℝ} (hdom : ∀ τ ∈ I, sStar < s τ)
    (hode : ∀ τ ∈ I, HasDerivAt s (-(s τ) ^ (ν - 1) + sStar ^ ν / s τ) τ) :
    t - t₀ = ∫ u in s t₀..s t, u / (sStar ^ ν - u ^ ν) :=
  diagonal_integral_quadrature_of_ne hν hsStar hI ht₀ ht
    (fun τ hτ ↦ ⟨hsStar.trans (hdom τ hτ), (hdom τ hτ).ne'⟩) hode

/-- Change-of-variables identity `∫_{s₀}^{s₁} u / (s_⋆^ν - u^ν) du =`
`(s_⋆^{2 - ν} / ν) ∫_{(s₀/s_⋆)^ν}^{(s₁/s_⋆)^ν} z^{2/ν - 1} / (1 - z) dz` under `z = (u / s_⋆)^ν`. -/
theorem diagonal_integral_eq_z_integral {ν sStar s₀ s₁ : ℝ} (hν : 0 < ν) (hsStar : 0 < sStar)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hne : ∀ u ∈ Set.uIcc s₀ s₁, u ≠ sStar) :
    (∫ u in s₀..s₁, u / (sStar ^ ν - u ^ ν)) =
      (sStar ^ (2 - ν) / ν) *
        ∫ z in (s₀ / sStar) ^ ν..(s₁ / sStar) ^ ν, z ^ (2 / ν - 1) / (1 - z) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have hsStar0 : sStar ≠ 0 := hsStar.ne'
  have hu_pos : ∀ u ∈ Set.uIcc s₀ s₁, 0 < u := fun u hu ↦ lt_of_lt_of_le (lt_min hs₀ hs₁) hu.1
  let psi : ℝ → ℝ := fun u ↦ (u / sStar) ^ ν
  let psi' : ℝ → ℝ := fun u ↦ ν * (u / sStar) ^ (ν - 1) * (1 / sStar)
  let G : ℝ → ℝ := fun z ↦ z ^ (2 / ν - 1) / (1 - z)
  have hpsi_deriv : ∀ u ∈ Set.uIcc s₀ s₁, HasDerivAt psi (psi' u) u := fun u hu ↦ by
    simpa [psi, psi', Function.comp_def, one_div] using
      (Real.hasDerivAt_rpow_const (p := ν) (Or.inl (div_pos (hu_pos u hu) hsStar).ne')).comp u
        ((hasDerivAt_id u).div_const sStar)
  have hpsi'_cont : ContinuousOn psi' (Set.uIcc s₀ s₁) :=
    (continuousOn_const.mul (ContinuousOn.rpow (continuousOn_id.div_const sStar) continuousOn_const
      fun u hu ↦ Or.inl (div_pos (hu_pos u hu) hsStar).ne')).mul continuousOn_const
  have hG_cont : ContinuousOn G (psi '' Set.uIcc s₀ s₁) := by
    refine (ContinuousOn.rpow continuousOn_id continuousOn_const ?_).div
      (continuousOn_const.sub continuousOn_id) ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact Or.inl (Real.rpow_pos_of_pos (div_pos (hu_pos u hu) hsStar) ν).ne'
    · rintro _ ⟨u, hu, rfl⟩ hsub
      have hz1 : (u / sStar) ^ ν = (1 : ℝ) ^ ν := by
        rw [Real.one_rpow]; linarith [sub_eq_zero.mp hsub]
      have hq1 : u / sStar = 1 :=
        (Real.rpow_left_inj (div_pos (hu_pos u hu) hsStar).le zero_le_one hν0).mp hz1
      exact hne u hu ((div_eq_one_iff_eq hsStar0).mp hq1)
  rw [← intervalIntegral.integral_comp_mul_deriv' hpsi_deriv hpsi'_cont hG_cont,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  have hu0 : 0 < u := hu_pos u hu
  have hq : 0 < u / sStar := div_pos hu0 hsStar
  have hz_prod : ((u / sStar) ^ ν) ^ (2 / ν - 1) * (u / sStar) ^ (ν - 1) = u / sStar := by
    rw [← Real.rpow_mul hq.le, ← Real.rpow_add hq,
      show ν * (2 / ν - 1) + (ν - 1) = 1 by field_simp [hν0]; ring, Real.rpow_one]
  have hsν_ne : sStar ^ ν ≠ 0 := (Real.rpow_pos_of_pos hsStar ν).ne'
  have h1z : 1 - (u / sStar) ^ ν = (sStar ^ ν - u ^ ν) / sStar ^ ν := by
    rw [Real.div_rpow hu0.le hsStar.le]; field_simp [hsν_ne]
  have hs_split : sStar ^ (2 - ν) = sStar ^ 2 / sStar ^ ν := by
    rw [Real.rpow_sub hsStar, Real.rpow_two]
  have hsub_ne : sStar ^ ν - u ^ ν ≠ 0 := fun hsub ↦
    hne u hu ((Real.rpow_left_inj hu0.le hsStar.le hν0).mp (sub_eq_zero.mp hsub).symm)
  dsimp only [Function.comp_apply, G, psi, psi']
  symm
  calc
    (sStar ^ (2 - ν) / ν) *
        ((((u / sStar) ^ ν) ^ (2 / ν - 1) / (1 - (u / sStar) ^ ν)) *
          (ν * (u / sStar) ^ (ν - 1) * (1 / sStar)))
        = (sStar ^ (2 - ν) / ν) *
            (ν * (((u / sStar) ^ ν) ^ (2 / ν - 1) * (u / sStar) ^ (ν - 1)) * (1 / sStar)) /
            (1 - (u / sStar) ^ ν) := by ring
    _ = (sStar ^ 2 / sStar ^ ν / ν) * (ν * (u / sStar) * (1 / sStar)) /
          ((sStar ^ ν - u ^ ν) / sStar ^ ν) := by rw [hz_prod, h1z, hs_split]
    _ = u / (sStar ^ ν - u ^ ν) := by field_simp [hν0, hsStar0, hsν_ne, hsub_ne]

/-- Stationary-equilibrium counterexample to unrestricted scalar quadrature: for any `ν : ℝ` and
`0 < s_⋆`, the constant trajectory `s(t) = s_⋆` satisfies `s(0) = s_⋆ > 0` and solves
`s' = -s^{ν - 1} + s_⋆^ν / s` globally on `ℝ`, yet no function `T : ℝ → ℝ` satisfies
`∀ t, t - 0 = T(s(t)) - T(s(0))`. -/
theorem not_exists_quadrature_at_equilibrium (ν : ℝ) {sStar : ℝ} (hsStar : 0 < sStar) :
    let s : ℝ → ℝ := fun _ ↦ sStar
    0 < s 0 ∧
      (∀ t : ℝ, HasDerivAt s (-(s t) ^ (ν - 1) + sStar ^ ν / s t) t) ∧
      ¬ ∃ T : ℝ → ℝ, ∀ t : ℝ, t - 0 = T (s t) - T (s 0) := by
  dsimp only
  refine ⟨hsStar, fun t ↦ ?_, ?_⟩
  · have hdiv : sStar ^ ν / sStar = sStar ^ (ν - 1) :=
      (div_eq_iff hsStar.ne').mpr (rpow_sub_one_mul hsStar ν).symm
    rw [hdiv, neg_add_cancel]
    exact hasDerivAt_const t sStar
  · rintro ⟨T, hT⟩
    linarith [hT 1]

/-- Stationary-equilibrium counterexample instantiated on the Schatten-`p` chamber gradient flow in
`diagonalChamber d`: for `2 ≤ N`, `2 ≤ d`, `1 ≤ p`, and `0 < β`, the equilibrium trajectory
`σ(t) = vecDiag d (s_⋆^N)` lies in `diagonalChamber d`, solves the Schatten-`p` chamber gradient
flow for all `t : ℝ`, and `s(t) = s_⋆ > 0` solves the scalar ODE while admitting no quadrature
function `T : ℝ → ℝ` with `∀ t, t - 0 = T(s(t)) - T(s(0))`. -/
theorem not_exists_quadrature_at_schatten_equilibrium {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β) :
    let sStar := schattenEquilibriumScale N d p β
    let s : ℝ → ℝ := fun _ ↦ sStar
    (∀ t : ℝ, vecDiag d (s t ^ N) ∈ diagonalChamber d) ∧
      (∀ t : ℝ, ∀ i : Fin d,
        HasDerivAt (fun τ ↦ vecDiag d (s τ ^ N) i)
          (-(N : ℝ) * (vecDiag d (s t ^ N) i) ^ (2 - (2 : ℝ) / N) *
            fderiv ℝ (freeEnergyChamber (schattenEnergy p hp) N d β)
              (vecDiag d (s t ^ N)) (Pi.single i 1)) t) ∧
      0 < s 0 ∧
      (∀ t : ℝ, HasDerivAt s (-(s t) ^ ((N : ℝ) * p - 1) + sStar ^ ((N : ℝ) * p) / s t) t) ∧
      ¬ ∃ T : ℝ → ℝ, ∀ t : ℝ, t - 0 = T (s t) - T (s 0) := by
  dsimp only
  set sStar := schattenEquilibriumScale N d p β
  have hsStar : 0 < sStar := schattenEquilibriumScale_pos hN hd p hβ
  rcases not_exists_quadrature_at_equilibrium ((N : ℝ) * p) hsStar with ⟨hs0, hode, hnoT⟩
  refine ⟨fun _ ↦ vecDiag_mem_diagonalChamber (pow_pos hsStar N), fun t ↦ ?_, hs0, hode, hnoT⟩
  exact (hasDerivAt_vecDiag_schatten_flow_iff_scalar_ode (by omega) (by omega) hp hβ
    (Filter.Eventually.of_forall fun _ ↦ hsStar)).mpr (hode t)

end Papers.arxiv_2512_06137
