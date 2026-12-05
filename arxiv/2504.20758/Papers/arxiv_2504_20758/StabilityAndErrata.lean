module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naratip Santitissadeekorn, Martin Short,
   David J. B. Lloyd, "Influence network reconstruction from discrete time-series of count data
   modelled by multidimensional Hawkes processes", arXiv:2504.20758,
   https://arxiv.org/abs/2504.20758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DiscreteStability.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2504_20758.HawkesModelAndSurrogate

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hawkes Mean Stability, ABM Movement & Normalized Metrics, and Source Discrepancies

Formalizes Section 5 (discrete-time linear Hawkes mean stability, ABM movement distribution,
normalized Frobenius and Hellinger network error metrics) together with compiling source-errata
counterexamples for N. Santitissadeekorn, M. Short, and D. J. B. Lloyd, *Influence network
reconstruction from discrete time-series of count data modelled by multidimensional Hawkes
processes* (`arXiv:2504.20758`, `main_revised1_PhysD.tex`) under
standard Lean axioms.

## Main declarations

- **Section 5.1 (Discrete-time linear Hawkes mean stability)**:
  - `hawkesMeanStep`, `hawkesMeanTransition`, `hawkesScaledMatrix`, `hawkesMeanSteadyState`
  - `complexifiedSpectrum_hawkesMeanTransition_iff`,
    `hawkesMeanTransition_isDiscreteAttracting`
  - `isUnit_one_sub_of_isDiscreteAttracting`, `isUnit_one_sub_scaledA`,
    `isUnit_one_sub_hawkesMeanTransition`
  - `hawkesMeanStep_fixedPoint`, `hawkesMeanStep_fixedPoint_unique`,
    `hawkesMean_steadyState_unique_and_tendsto`,
    `tendsto_norm_iterate_sub_steadyState_of_opNorm_lt_one`
  - `section51_stability_witness` (concrete coupled $3 \times 3$ system with $\gamma = 7/40$,
    $\delta t = 1$, and operator norm $> 1$)
- **Section 5.2 (ABM movement probability and normalized matrix metrics)**:
  - `abmMovementProb`, `isProbDist_abmMovementProb`, `abmDynamicStep`, `abmDynamicStep_nonneg`
  - `normalizedMatrix`, `sum_normalizedMatrix_eq_one`, `isProbDist_normalizedMatrix_uncurry`
  - `matrixFrobDistSq`, `matrixFrobDist`, `matrixHellingerSq`, `matrixHellinger`,
    nonnegativity, symmetry, zero-iff characterizations, triangle inequalities,
    Bhattacharyya identity, and `section52_abm_and_metrics_witness`
- **Compiled source discrepancy counterexamples** (all standing assumptions satisfied):
  - `erratum_eq211_q_deltan_exp`: `eq:Qeval_LGCP` (`\exp(\lambda_k)` vs `\lambda_k`, spurious
    `1 / (2 * N_s)`)
  - `erratum_eq305_surrogate_sign`: `eq:NLL` surrogate leading `-` sign before `\sum Q_k \Delta N_k`
  - `erratum_eq320_amgm_factor`: `eq:MMupper2` AM-GM coefficient `2` in numerator instead of
    denominator
  - `erratum_eq326_missing_parens`: `eq:MMupdate_all` missing parentheses around quadratic-formula
    numerators
  - `erratum_eq345_quartic_vs_cubic`: `eq:order4` Beta-regularized `\gamma` update quartic vs
    exact cubic stationary equation `betaRegCubicTrue`
    (`-D x^3 + (D + E + c + d - 2) x - (E + c - 1) = 0`)

## Source correspondence

From `main_revised1_PhysD.tex` (`arXiv:2504.20758`):
- Section 5.1 (stability criterion for `eq:dh` with $\gamma = 0.175$, $\delta t = 1$).
- Section 5.2 (ABM dynamics and movement distribution $q(s, s''; t)$, normalized Frobenius and
  Hellinger metrics).
- Sections 2.1 (`eq:Qeval_LGCP`) and 3 (`eq:NLL` surrogate, `eq:MMupper2`, `eq:MMupdate_all`,
  `eq:order4`): see `README.md#formalization-notes` and Section 3 of this module for five
  compiled counterexamples and their repaired formulas.
-/

@[expose] public section

namespace Papers.arxiv_2504_20758

open scoped BigOperators Matrix Topology
open Filter

/-! ### 1. Discrete-time linear Hawkes mean stability (Section 5.1) -/

section HawkesMeanStability

/-- One-step expected-intensity transition matrix `γ • I + dt • A` for the discrete-time
linear Hawkes mean recursion under Poisson count expectations `E[ΔN_k | λ_k] = dt • λ_k`. -/
def hawkesMeanTransition {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (γ dt : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A

lemma hawkesMeanTransition_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (γ dt : ℝ) :
    hawkesMeanTransition A γ dt = γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A :=
  rfl

/-- Effective excitation matrix `(dt / (1 - γ)) • A` governing discrete-time mean stability. -/
noncomputable def hawkesScaledMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (γ dt : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (dt / (1 - γ)) • A

lemma hawkesScaledMatrix_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (γ dt : ℝ) :
    hawkesScaledMatrix A γ dt = (dt / (1 - γ)) • A :=
  rfl

/-- Expected-intensity one-step affine map
`lam ↦ (1 - γ) • μ + (γ • I + dt • A) *ᵥ lam`. -/
def hawkesMeanStep {m : ℕ} (μ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (γ dt : ℝ)
    (lam : Fin m → ℝ) : Fin m → ℝ :=
  (1 - γ) • μ + (γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A) *ᵥ lam

lemma hawkesMeanStep_def {m : ℕ} (μ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (γ dt : ℝ)
    (lam : Fin m → ℝ) :
    hawkesMeanStep μ A γ dt lam =
      (1 - γ) • μ + (γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A) *ᵥ lam :=
  rfl

/-- Expresses `hawkesMeanStep` in terms of `hawkesMeanTransition`. -/
lemma hawkesMeanStep_eq_transition {m : ℕ} (μ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (γ dt : ℝ) (lam : Fin m → ℝ) :
    hawkesMeanStep μ A γ dt lam = (1 - γ) • μ + hawkesMeanTransition A γ dt *ᵥ lam :=
  rfl

/-- Steady-state intensity vector `(I - (dt / (1 - γ)) • A)⁻¹ *ᵥ μ`. -/
noncomputable def hawkesMeanSteadyState {m : ℕ} (μ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (γ dt : ℝ) : Fin m → ℝ :=
  (1 - (dt / (1 - γ)) • A)⁻¹ *ᵥ μ

lemma hawkesMeanSteadyState_def {m : ℕ} (μ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (γ dt : ℝ) :
    hawkesMeanSteadyState μ A γ dt = (1 - (dt / (1 - γ)) • A)⁻¹ *ᵥ μ :=
  rfl

private lemma aeval_complex_charpoly_eq_det {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (z : ℂ) :
    Polynomial.aeval z M.charpoly =
      (Matrix.scalar (Fin m) z - M.map (algebraMap ℝ ℂ)).det := by
  have hmap : (M.map (algebraMap ℝ ℂ)).charpoly.eval z = Polynomial.aeval z M.charpoly := by
    rw [Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def]
  rw [← hmap, Matrix.eval_charpoly]

private lemma scalar_sub_hawkesMeanTransition_map {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : γ ≠ 1) (dt : ℝ) (z : ℂ) :
    Matrix.scalar (Fin m) z - (γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A).map
        (algebraMap ℝ ℂ) =
      ((1 - γ : ℝ) : ℂ) •
        (Matrix.scalar (Fin m) ((z - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ)) -
          ((dt / (1 - γ)) • A).map (algebraMap ℝ ℂ)) := by
  have h1γ : (1 - γ : ℝ) ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hc : (1 - (γ : ℂ)) ≠ 0 := by
    have : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1γ
    simpa using this
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.map_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, Complex.coe_algebraMap,
      mul_one, Complex.ofReal_sub, Complex.ofReal_one]
    push_cast
    field_simp [hc]
    ring
  · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, zero_sub,
      Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
      mul_zero, zero_add, Complex.coe_algebraMap, Complex.ofReal_sub, Complex.ofReal_one]
    push_cast
    field_simp [hc]

/-- Spectral affine shift connecting the transition matrix `γ • I + dt • A` and the scaled matrix
`(dt / (1 - γ)) • A` for `γ ≠ 1`: `z` lies in the complexified spectrum of `γ • I + dt • A` if
and only if `(z - γ) / (1 - γ)` lies in the complexified spectrum of `(dt / (1 - γ)) • A`. -/
theorem complexifiedSpectrum_hawkesMeanTransition_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : γ ≠ 1) (dt : ℝ) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum
        (Matrix.toLin' (γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A)) ↔
      (z - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ) ∈
        Dynamics.complexifiedSpectrum (Matrix.toLin' ((dt / (1 - γ)) • A)) := by
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    aeval_complex_charpoly_eq_det, aeval_complex_charpoly_eq_det,
    scalar_sub_hawkesMeanTransition_map A hγ dt z, Matrix.det_smul, Fintype.card_fin]
  have h1γ : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hγ.symm)
  rw [mul_eq_zero, or_iff_right (pow_ne_zero m h1γ)]

/-- **Mean stability criterion**: whenever `0 ≤ γ < 1` and `(dt / (1 - γ)) • A` is
discrete-time attracting (all eigenvalues have modulus `< 1`), the expected-intensity transition
matrix `γ • I + dt • A` is also discrete-time attracting. -/
theorem hawkesMeanTransition_isDiscreteAttracting {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {γ dt : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hatt : Dynamics.IsDiscreteAttracting (Matrix.toLin' (hawkesScaledMatrix A γ dt))) :
    Dynamics.IsDiscreteAttracting
      (Matrix.toLin' (hawkesMeanTransition A γ dt)) := by
  intro z hz
  rw [hawkesMeanTransition_def, complexifiedSpectrum_hawkesMeanTransition_iff A hγ1.ne dt z] at hz
  rw [hawkesScaledMatrix_def] at hatt
  have hnorm : ‖(z - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ)‖ < 1 := hatt _ hz
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [norm_div, Complex.norm_of_nonneg h1γ.le, div_lt_one h1γ] at hnorm
  have hγ_norm : ‖(γ : ℂ)‖ = γ := Complex.norm_of_nonneg hγ0
  calc ‖z‖ = ‖(γ : ℂ) + (z - (γ : ℂ))‖ := by ring_nf
    _ ≤ ‖(γ : ℂ)‖ + ‖z - (γ : ℂ)‖ := norm_add_le _ _
    _ < γ + (1 - γ) := by linarith [hγ_norm, hnorm]
    _ = 1 := by ring

/-- Any discrete-time attracting real matrix `M` satisfies `IsUnit (1 - M)`. -/
theorem isUnit_one_sub_of_isDiscreteAttracting {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hatt : Dynamics.IsDiscreteAttracting (Matrix.toLin' M)) :
    IsUnit (1 - M) := by
  have hnot : (1 : ℂ) ∉ Dynamics.complexifiedSpectrum (Matrix.toLin' M) := by
    intro hmem
    have hlt := hatt 1 hmem
    simp at hlt
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    aeval_complex_charpoly_eq_det] at hnot
  have hdet : (1 - M).det ≠ 0 := by
    intro h0
    apply hnot
    have hmap : Matrix.scalar (Fin m) (1 : ℂ) - M.map (algebraMap ℝ ℂ) =
        (1 - M).map (algebraMap ℝ ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hmap]
    change ((RingHom.mapMatrix (algebraMap ℝ ℂ)) (1 - M)).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  exact (Matrix.isUnit_iff_isUnit_det (1 - M)).mpr (Ne.isUnit hdet)

/-- Under the mean-stability condition, `1 - (dt / (1 - γ)) • A` is invertible. -/
theorem isUnit_one_sub_scaledA {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (γ dt : ℝ)
    (hatt : Dynamics.IsDiscreteAttracting (Matrix.toLin' (hawkesScaledMatrix A γ dt))) :
    IsUnit (1 - hawkesScaledMatrix A γ dt) :=
  isUnit_one_sub_of_isDiscreteAttracting _ hatt

/-- Under the mean-stability condition with `0 ≤ γ < 1`,
`1 - (γ • I + dt • A)` is invertible. -/
theorem isUnit_one_sub_hawkesMeanTransition {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {γ dt : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hatt : Dynamics.IsDiscreteAttracting (Matrix.toLin' (hawkesScaledMatrix A γ dt))) :
    IsUnit (1 - hawkesMeanTransition A γ dt) :=
  isUnit_one_sub_of_isDiscreteAttracting _
    (hawkesMeanTransition_isDiscreteAttracting A hγ0 hγ1 hatt)

private lemma one_sub_hawkesMeanTransition_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : γ ≠ 1) (dt : ℝ) :
    (1 : Matrix (Fin m) (Fin m) ℝ) - (γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A) =
      (1 - γ) • ((1 : Matrix (Fin m) (Fin m) ℝ) - (dt / (1 - γ)) • A) := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    field_simp [h1γ]
    ring
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, zero_sub, mul_zero, zero_add]
    field_simp [h1γ]

/-- Fixed-point property: `hawkesMeanSteadyState μ A γ dt` is a fixed point of
`hawkesMeanStep μ A γ dt` whenever `γ ≠ 1` and `1 - (dt / (1 - γ)) • A` is invertible. -/
theorem hawkesMeanStep_fixedPoint {m : ℕ} (μ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : γ ≠ 1) (dt : ℝ) (hu : IsUnit (1 - (dt / (1 - γ)) • A)) :
    hawkesMeanStep μ A γ dt (hawkesMeanSteadyState μ A γ dt) =
      hawkesMeanSteadyState μ A γ dt := by
  let S : Matrix (Fin m) (Fin m) ℝ := 1 - (dt / (1 - γ)) • A
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hu
  have hmul : (1 - (γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A)) *ᵥ
      hawkesMeanSteadyState μ A γ dt = (1 - γ) • μ := by
    rw [one_sub_hawkesMeanTransition_eq A hγ dt, hawkesMeanSteadyState_def, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec]
    change (1 - γ) • ((S * S⁻¹) *ᵥ μ) = (1 - γ) • μ
    rw [Matrix.mul_nonsing_inv S hdet, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at hmul
  rw [hawkesMeanStep_def]
  exact hmul.symm

/-- Uniqueness of the fixed point of `hawkesMeanStep μ A γ dt` whenever `γ ≠ 1` and both
`1 - (dt / (1 - γ)) • A` and `1 - (γ • I + dt • A)` are invertible. -/
theorem hawkesMeanStep_fixedPoint_unique {m : ℕ} (μ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : γ ≠ 1) (dt : ℝ) (hu : IsUnit (1 - (dt / (1 - γ)) • A))
    {lam : Fin m → ℝ} (hfp : hawkesMeanStep μ A γ dt lam = lam) :
    lam = hawkesMeanSteadyState μ A γ dt := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hdetS : IsUnit (1 - (dt / (1 - γ)) • A).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hdetT : IsUnit (1 - (γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A)).det := by
    rw [one_sub_hawkesMeanTransition_eq A hγ dt, Matrix.det_smul, Fintype.card_fin]
    exact (Ne.isUnit (pow_ne_zero m h1γ)).mul hdetS
  have hfpStar := hawkesMeanStep_fixedPoint μ A hγ dt hu
  have hdiff : (1 - (γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A)) *ᵥ
      (lam - hawkesMeanSteadyState μ A γ dt) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
    have h1 : lam = (1 - γ) • μ + (γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A) *ᵥ lam :=
      hfp.symm
    have h2 : hawkesMeanSteadyState μ A γ dt =
        (1 - γ) • μ + (γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A) *ᵥ
          hawkesMeanSteadyState μ A γ dt :=
      hfpStar.symm
    ext i
    have hi1 := congrFun h1 i
    have hi2 := congrFun h2 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi1 hi2 ⊢
    linarith
  have hmul := congrArg (fun v ↦
    (1 - (γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A))⁻¹ *ᵥ v) hdiff
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hmul
  exact sub_eq_zero.mp hmul

/-- Exact error propagation identity for iterates of `hawkesMeanStep` around the steady state. -/
theorem hawkesMeanStep_iterate_sub_steadyState {m : ℕ} (μ : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : γ ≠ 1) (dt : ℝ)
    (hu : IsUnit (1 - (dt / (1 - γ)) • A)) (lam₀ : Fin m → ℝ) (k : ℕ) :
    (hawkesMeanStep μ A γ dt)^[k] lam₀ - hawkesMeanSteadyState μ A γ dt =
      ((γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A) ^ k) *ᵥ
        (lam₀ - hawkesMeanSteadyState μ A γ dt) := by
  let T := γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A
  let lamStar := hawkesMeanSteadyState μ A γ dt
  have hfp : hawkesMeanStep μ A γ dt lamStar = lamStar :=
    hawkesMeanStep_fixedPoint μ A hγ dt hu
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep : hawkesMeanStep μ A γ dt ((hawkesMeanStep μ A γ dt)^[k] lam₀) - lamStar =
        T *ᵥ ((hawkesMeanStep μ A γ dt)^[k] lam₀ - lamStar) := by
      conv_lhs => rw [← hfp]
      rw [hawkesMeanStep_def, hawkesMeanStep_def, Matrix.mulVec_sub]
      ext i
      simp [T]
    rw [hstep, ih, Matrix.mulVec_mulVec, pow_succ']

private lemma isUnit_toContinuousLinearMap_of_isUnit_toLinearMap {m : ℕ}
    (f : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ))
    (hu : IsUnit (f : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ))) :
    IsUnit f := by
  obtain ⟨g, hfg, hgf⟩ := isUnit_iff_exists.mp hu
  let gCLM : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ) := g.toContinuousLinearMap
  refine isUnit_iff_exists.mpr ⟨gCLM, ?_, ?_⟩
  · ext x i
    exact congrFun (congrFun (congrArg DFunLike.coe hfg) x) i
  · ext x i
    exact congrFun (congrFun (congrArg DFunLike.coe hgf) x) i

private lemma complexCLM_pow_mulVec {m : ℕ} (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    ∀ k : ℕ, ∀ v : Fin (m + 1) → ℝ,
      (((Matrix.toLin' (T.map (algebraMap ℝ ℂ))).toContinuousLinearMap ^ k)
          (fun i ↦ (v i : ℂ))) =
        fun i ↦ (((T ^ k) *ᵥ v) i : ℂ) := by
  let Tℂ : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ) :=
    (Matrix.toLin' (T.map (algebraMap ℝ ℂ))).toContinuousLinearMap
  intro k
  induction k with
  | zero =>
    intro v
    ext i
    simp
  | succ k ih =>
    intro v
    rw [pow_succ']
    change Tℂ ((Tℂ ^ k) (fun i ↦ (v i : ℂ))) = fun i ↦ (((T ^ (k + 1)) *ᵥ v) i : ℂ)
    rw [ih v]
    ext i
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change (Matrix.toLin' (T.map (algebraMap ℝ ℂ))) (fun j ↦ (((T ^ k) *ᵥ v) j : ℂ)) i =
      ((T *ᵥ ((T ^ k) *ᵥ v)) i : ℂ)
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private lemma norm_ofReal_comp_eq {m : ℕ} (w : Fin (m + 1) → ℝ) :
    ‖fun i ↦ (w i : ℂ)‖ = ‖w‖ := by
  simp only [Pi.norm_def, Complex.nnNorm_real]

private lemma opNorm_clm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] E) : ∀ k : ℕ, ‖f ^ k‖ ≤ ‖f‖ ^ k
  | 0 => by
    rw [pow_zero, pow_zero]
    change ‖ContinuousLinearMap.id ℝ E‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  | k + 1 => by
    rw [pow_succ', pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le f (f ^ k)).trans
      (mul_le_mul_of_nonneg_left (opNorm_clm_pow_le f k) (norm_nonneg f))

/-- Quantitative spectral-radius geometric decay: for any discrete-time attracting real matrix `T`,
there exist constants `C > 0` and `r ∈ [0, 1)` such that `‖(T ^ k) *ᵥ v‖ ≤ C * r ^ k * ‖v‖` for
all `k : ℕ` and `v : Fin m → ℝ`. -/
theorem norm_matrix_pow_mulVec_le_of_isDiscreteAttracting {m : ℕ}
    (T : Matrix (Fin m) (Fin m) ℝ)
    (hatt : Dynamics.IsDiscreteAttracting (Matrix.toLin' T)) :
    ∃ C > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1, ∀ (k : ℕ) (v : Fin m → ℝ),
      ‖(T ^ k) *ᵥ v‖ ≤ C * r ^ k * ‖v‖ := by
  cases m with
  | zero =>
    refine ⟨1, one_pos, 0, ⟨le_rfl, zero_lt_one⟩, fun k v ↦ ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0
    have hz : ((T ^ k) *ᵥ (0 : Fin 0 → ℝ)) = 0 := Matrix.mulVec_zero _
    rw [hz, norm_zero, mul_zero]
  | succ m =>
    let Tℂ : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ) :=
      (Matrix.toLin' (T.map (algebraMap ℝ ℂ))).toContinuousLinearMap
    have hspec : ∀ z ∈ spectrum ℂ Tℂ,
        z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' T) := by
      intro z hz
      rw [spectrum.mem_iff] at hz
      have hlin : ¬ IsUnit ((algebraMap ℂ ((Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ)) z - Tℂ :
          (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ)) :
          (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ)) :=
        fun hu ↦ hz (isUnit_toContinuousLinearMap_of_isUnit_toLinearMap _ hu)
      have heq : ((algebraMap ℂ ((Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ)) z - Tℂ :
          (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ)) :
          (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ)) =
          Matrix.toLin' (Matrix.scalar (Fin (m + 1)) z - T.map (algebraMap ℝ ℂ)) := by
        apply LinearMap.ext
        intro x
        ext i
        simp [Tℂ, Matrix.toLin'_apply, Matrix.scalar_apply]
      rw [heq] at hlin
      have hmat : ¬ IsUnit (Matrix.scalar (Fin (m + 1)) z - T.map (algebraMap ℝ ℂ)) := by
        intro hu
        have hu' : IsUnit (Matrix.toLinAlgEquiv' (n := Fin (m + 1)) (R := ℂ)
            (Matrix.scalar (Fin (m + 1)) z - T.map (algebraMap ℝ ℂ))) :=
          hu.map (Matrix.toLinAlgEquiv' (n := Fin (m + 1)) (R := ℂ)).toRingHom.toMonoidHom
        exact hlin hu'
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        ← aeval_complex_charpoly_eq_det] at hmat
      exact (Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly T z).mpr hmat
    obtain ⟨z₀, hz₀_mem, hz₀_rad⟩ := spectrum.exists_nnNorm_eq_spectralRadius Tℂ
    have hz₀_lt : ‖z₀‖ < 1 := hatt z₀ (hspec z₀ hz₀_mem)
    have hrad_eq : gelfandRadius Tℂ = ‖z₀‖ := by
      have hgf := spectrum.spectralRadius_eq_gelfandRadius Tℂ
      rw [← hz₀_rad] at hgf
      have hcoe : (‖z₀‖₊ : ENNReal) = ENNReal.ofReal ‖z₀‖ := (ofReal_norm z₀).symm
      rw [hcoe] at hgf
      exact (ENNReal.ofReal_eq_ofReal_iff (gelfandRadius_nonneg Tℂ) (norm_nonneg z₀)).mp hgf.symm
    let r : ℝ := (gelfandRadius Tℂ + 1) / 2
    have hr_nonneg : 0 ≤ r := by
      have hg0 : 0 ≤ gelfandRadius Tℂ := gelfandRadius_nonneg Tℂ
      dsimp only [r]
      linarith
    have hr_lt : r < 1 := by
      dsimp only [r]
      linarith [hrad_eq, hz₀_lt]
    have hg_lt : gelfandRadius Tℂ < r := by
      dsimp only [r]
      linarith [hrad_eq, hz₀_lt]
    obtain ⟨C, hC_pos, hC_bound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Tℂ hg_lt
    refine ⟨C, hC_pos, r, ⟨hr_nonneg, hr_lt⟩, fun k v ↦ ?_⟩
    rw [← norm_ofReal_comp_eq ((T ^ k) *ᵥ v), ← complexCLM_pow_mulVec T k v]
    have h1 : ‖(Tℂ ^ k) (fun i ↦ (v i : ℂ))‖ ≤ ‖Tℂ ^ k‖ * ‖fun i ↦ (v i : ℂ)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    rw [norm_ofReal_comp_eq v] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hC_bound k) (norm_nonneg v))

/-- Direct norm convergence under the stronger operator-norm contraction hypothesis
`‖(Matrix.toLin' (γ • I + dt • A)).toContinuousLinearMap‖ < 1`. -/
theorem tendsto_norm_iterate_sub_steadyState_of_opNorm_lt_one {m : ℕ} (μ : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : γ ≠ 1) (dt : ℝ)
    (hu : IsUnit (1 - (dt / (1 - γ)) • A))
    (hop : ‖(Matrix.toLin' (γ • (1 : Matrix (Fin m) (Fin m) ℝ) +
        dt • A)).toContinuousLinearMap‖ < 1)
    (lam₀ : Fin m → ℝ) :
    Tendsto
      (fun k ↦ ‖(hawkesMeanStep μ A γ dt)^[k] lam₀ - hawkesMeanSteadyState μ A γ dt‖)
      atTop (𝓝 0) := by
  let T := γ • (1 : Matrix (Fin m) (Fin m) ℝ) + dt • A
  let TCLM : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := (Matrix.toLin' T).toContinuousLinearMap
  have hle : ∀ k : ℕ,
      ‖(hawkesMeanStep μ A γ dt)^[k] lam₀ - hawkesMeanSteadyState μ A γ dt‖ ≤
        ‖TCLM‖ ^ k * ‖lam₀ - hawkesMeanSteadyState μ A γ dt‖ := by
    intro k
    rw [hawkesMeanStep_iterate_sub_steadyState μ A hγ dt hu lam₀ k]
    have heq : (T ^ k) *ᵥ (lam₀ - hawkesMeanSteadyState μ A γ dt) =
        (TCLM ^ k) (lam₀ - hawkesMeanSteadyState μ A γ dt) := by
      have hpow : ∀ n : ℕ, ∀ v : Fin m → ℝ, (TCLM ^ n) v = (T ^ n) *ᵥ v := by
        intro n
        induction n with
        | zero => intro v; simp
        | succ n ih =>
          intro v
          rw [pow_succ']
          change TCLM ((TCLM ^ n) v) = _
          rw [ih v]
          change (Matrix.toLin' T) ((T ^ n) *ᵥ v) = _
          rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, pow_succ']
      exact (hpow k _).symm
    rw [heq]
    exact (TCLM ^ k).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (opNorm_clm_pow_le TCLM k) (norm_nonneg _))
  have hzero : Tendsto (fun k : ℕ ↦ ‖TCLM‖ ^ k * ‖lam₀ - hawkesMeanSteadyState μ A γ dt‖)
      atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg TCLM) hop
    simpa using hpow.mul_const ‖lam₀ - hawkesMeanSteadyState μ A γ dt‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ norm_nonneg _) hle

/-- **Unique steady state and global geometric convergence (Section 5.1)**: under `0 ≤ γ < 1` and
`Dynamics.IsDiscreteAttracting (Matrix.toLin' (hawkesScaledMatrix A γ dt))`,
`hawkesMeanSteadyState μ A γ dt` is the unique fixed point of `hawkesMeanStep μ A γ dt`, and
iterates from any initial intensity `lam₀` converge geometrically to it in norm. -/
theorem hawkesMean_steadyState_unique_and_tendsto {m : ℕ} (μ : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) {γ dt : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hatt : Dynamics.IsDiscreteAttracting (Matrix.toLin' (hawkesScaledMatrix A γ dt))) :
    let lamStar := hawkesMeanSteadyState μ A γ dt
    hawkesMeanStep μ A γ dt lamStar = lamStar ∧
      (∀ lam, hawkesMeanStep μ A γ dt lam = lam → lam = lamStar) ∧
      ∃ C > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
        (∀ (lam₀ : Fin m → ℝ) (k : ℕ),
          ‖(hawkesMeanStep μ A γ dt)^[k] lam₀ - lamStar‖ ≤ C * r ^ k * ‖lam₀ - lamStar‖) ∧
        (∀ lam₀ : Fin m → ℝ,
          Tendsto (fun k ↦ ‖(hawkesMeanStep μ A γ dt)^[k] lam₀ - lamStar‖) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ (hawkesMeanStep μ A γ dt)^[k] lam₀) atTop (𝓝 lamStar)) := by
  intro lamStar
  have hu := isUnit_one_sub_scaledA A γ dt hatt
  have hattT := hawkesMeanTransition_isDiscreteAttracting A hγ0 hγ1 hatt
  rw [hawkesMeanTransition_def] at hattT
  rw [hawkesScaledMatrix_def] at hu
  obtain ⟨C, hC_pos, r, ⟨hr0, hr1⟩, hgeom⟩ :=
    norm_matrix_pow_mulVec_le_of_isDiscreteAttracting _ hattT
  refine ⟨hawkesMeanStep_fixedPoint μ A hγ1.ne dt hu,
    fun lam hlam ↦ hawkesMeanStep_fixedPoint_unique μ A hγ1.ne dt hu hlam,
    C, hC_pos, r, ⟨hr0, hr1⟩, fun lam₀ k ↦ ?_, fun lam₀ ↦ ?_⟩
  · rw [hawkesMeanStep_iterate_sub_steadyState μ A hγ1.ne dt hu lam₀ k]
    exact hgeom k (lam₀ - lamStar)
  · have hbound : ∀ k : ℕ, ‖(hawkesMeanStep μ A γ dt)^[k] lam₀ - lamStar‖ ≤
        C * r ^ k * ‖lam₀ - lamStar‖ := fun k ↦ by
      rw [hawkesMeanStep_iterate_sub_steadyState μ A hγ1.ne dt hu lam₀ k]
      exact hgeom k (lam₀ - lamStar)
    have hzero : Tendsto (fun k ↦ C * r ^ k * ‖lam₀ - lamStar‖) atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      simpa using (hpow.const_mul C).mul_const ‖lam₀ - lamStar‖
    have hnorm0 : Tendsto (fun k ↦ ‖(hawkesMeanStep μ A γ dt)^[k] lam₀ - lamStar‖)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
        (fun _ ↦ norm_nonneg _) hbound
    exact ⟨hnorm0, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0⟩

/-- Concrete Section 5.1 stability witness (`γ = 7 / 40`, `dt = 1`, `μ = ![5, 23/5, 21/5]`) on
a non-symmetric nonnegative `3 × 3` excitation network whose transition matrix has operator norm
`> 1` yet satisfies the eigenvalue stability criterion and converges geometrically to its unique
steady state. -/
theorem section51_stability_witness :
    let γ : ℝ := 7 / 40
    let dt : ℝ := 1
    let μ : Fin 3 → ℝ := ![5, 23 / 5, 21 / 5]
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1 / 5, 1 / 10, 1], ![1 / 10, 1 / 5, 1], ![0, 0, 1 / 4]]
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < μ i) ∧
      Dynamics.IsDiscreteAttracting (Matrix.toLin' (hawkesScaledMatrix A γ dt)) ∧
      Dynamics.IsDiscreteAttracting (Matrix.toLin' (hawkesMeanTransition A γ dt)) ∧
      1 < ‖(Matrix.toLin' (hawkesMeanTransition A γ dt)).toContinuousLinearMap‖ ∧
      ∀ lam₀ : Fin 3 → ℝ,
        Tendsto (fun k ↦ (hawkesMeanStep μ A γ dt)^[k] lam₀) atTop
          (𝓝 (hawkesMeanSteadyState μ A γ dt)) := by
  intro γ dt μ A
  have hAnn : ∀ i j, 0 ≤ A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hμpos : ∀ i, 0 < μ i := by
    intro i; fin_cases i <;> norm_num [μ]
  let S : Matrix (Fin 3) (Fin 3) ℝ := hawkesScaledMatrix A γ dt
  have hchar : S.charpoly =
      (Polynomial.X - Polynomial.C (4 / 11 : ℝ)) *
        (Polynomial.X - Polynomial.C (4 / 33 : ℝ)) *
        (Polynomial.X - Polynomial.C (10 / 33 : ℝ)) := by
    refine Polynomial.funext fun t ↦ ?_
    rw [Matrix.eval_charpoly, Matrix.det_fin_three]
    simp [S, hawkesScaledMatrix_def, A, γ, dt]
    ring
  have hattS : Dynamics.IsDiscreteAttracting (Matrix.toLin' S) := by
    intro z hz
    rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar] at hz
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap,
      mul_eq_zero, sub_eq_zero] at hz
    rcases hz with (rfl | rfl) | rfl <;>
      · rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hattT :=
    hawkesMeanTransition_isDiscreteAttracting A (by norm_num [γ]) (by norm_num [γ]) hattS
  have hop : 1 < ‖(Matrix.toLin' (hawkesMeanTransition A γ dt)).toContinuousLinearMap‖ := by
    let TCLM := (Matrix.toLin' (hawkesMeanTransition A γ dt)).toContinuousLinearMap
    let ones : Fin 3 → ℝ := fun _ ↦ 1
    have hones : ‖ones‖ = 1 := by
      rw [Pi.norm_def]
      simp [ones, Finset.sup_const]
    have happly : TCLM ones 0 = 59 / 40 := by
      change (hawkesMeanTransition A γ dt *ᵥ ones) 0 = 59 / 40
      simp [hawkesMeanTransition_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, γ, dt, A, ones]
      norm_num
    have hnorm59 : (59 / 40 : ℝ) ≤ ‖TCLM ones‖ := by
      have h0 : ‖TCLM ones 0‖ ≤ ‖TCLM ones‖ := norm_le_pi_norm (TCLM ones) 0
      rw [happly, Real.norm_of_nonneg (by norm_num)] at h0
      exact h0
    have hle := TCLM.le_opNorm ones
    rw [hones, mul_one] at hle
    linarith
  obtain ⟨_, _, _, _, _, _, _, hconv⟩ :=
    hawkesMean_steadyState_unique_and_tendsto μ A (by norm_num [γ]) (by norm_num [γ]) hattS
  exact ⟨hAnn, hμpos, hattS, hattT, hop, fun lam₀ ↦ (hconv lam₀).2⟩

end HawkesMeanStability

/-! ### 2. ABM movement probability and normalized network metrics (Section 5.2) -/

section ABMMetrics

/-- Discrete ABM movement probability `q(s, j; t) = A_j / ∑_{s' ∈ N(s)} A_{s'}` for `j ∈ N(s)`
and `0` outside the neighborhood `nbhd`. -/
noncomputable def abmMovementProb {m : ℕ} (A : Fin m → ℝ) (nbhd : Fin m → Bool) : Fin m → ℝ :=
  fun j ↦ if nbhd j then A j / ∑ s, (if nbhd s then A s else 0) else 0

lemma abmMovementProb_def {m : ℕ} (A : Fin m → ℝ) (nbhd : Fin m → Bool) :
    abmMovementProb A nbhd =
      fun j ↦ if nbhd j then A j / ∑ s, (if nbhd s then A s else 0) else 0 :=
  rfl

@[simp, grind =]
lemma abmMovementProb_apply {m : ℕ} (A : Fin m → ℝ) (nbhd : Fin m → Bool) (j : Fin m) :
    abmMovementProb A nbhd j =
      if nbhd j then A j / ∑ s, (if nbhd s then A s else 0) else 0 :=
  rfl

/-- Outside the neighborhood `nbhd`, the ABM movement probability vanishes. -/
lemma abmMovementProb_eq_zero_of_not_nbhd {m : ℕ} (A : Fin m → ℝ) {nbhd : Fin m → Bool}
    {j : Fin m} (hj : nbhd j = false) : abmMovementProb A nbhd j = 0 := by
  simp [hj]

/-- Every ABM movement vector with nonnegative neighbor rates and at least one strictly positive
neighbor rate is a valid finite probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_abmMovementProb {m : ℕ} (A : Fin m → ℝ) (nbhd : Fin m → Bool)
    (hnonneg : ∀ j, nbhd j = true → 0 ≤ A j)
    (hpos : ∃ j, nbhd j = true ∧ 0 < A j) :
    ProbabilityTheory.IsProbDist (abmMovementProb A nbhd) := by
  obtain ⟨j₀, hj₀_mem, hj₀_pos⟩ := hpos
  let Z : ℝ := ∑ s : Fin m, (if nbhd s then A s else 0)
  have hterm_nn : ∀ s : Fin m, 0 ≤ (if nbhd s then A s else 0) := fun s ↦ by
    split_ifs with hs
    · exact hnonneg s hs
    · exact le_rfl
  have hZ_pos : 0 < Z := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun s _ ↦ hterm_nn s) (Finset.mem_univ j₀))
    simp [hj₀_mem, hj₀_pos]
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [abmMovementProb_apply]
    split_ifs with hj
    · exact div_nonneg (hnonneg j hj) hZ_pos.le
    · exact le_rfl
  · have hsum : ∑ j : Fin m, abmMovementProb A nbhd j =
        ∑ j : Fin m, (if nbhd j then A j else 0) / Z := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abmMovementProb_apply]
      split_ifs with hj
      · rfl
      · simp
    rw [hsum, ← Finset.sum_div]
    exact div_self hZ_pos.ne'

/-- ABM movement probability defined from the neighborhood `{j | 0 < W s j}` of node `s`. -/
noncomputable def abmInfluenceMovementProb {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (A : Fin m → ℝ) (s : Fin m) : Fin m → ℝ :=
  abmMovementProb A (fun j ↦ decide (0 < W s j))

lemma abmInfluenceMovementProb_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (A : Fin m → ℝ) (s : Fin m) :
    abmInfluenceMovementProb W A s = abmMovementProb A (fun j ↦ decide (0 < W s j)) := rfl

/-- One-step deterministic update of the dynamic ABM excitation intensity `B_s(t + δt)`. -/
noncomputable def abmDynamicStep {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (η ω : Fin m → ℝ) (dt : ℝ)
    (B : Fin m → ℝ) (E : Fin m → ℕ) (s : Fin m) : ℝ :=
  ((1 - η s) * B s + η s * ∑ s' : Fin m, if 0 < W s s' then B s' else 0) * (1 - ω s * dt) +
    ∑ s' : Fin m, if 0 < W s s' then W s s' * (E s' : ℝ) else 0

lemma abmDynamicStep_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (η ω : Fin m → ℝ) (dt : ℝ)
    (B : Fin m → ℝ) (E : Fin m → ℕ) (s : Fin m) :
    abmDynamicStep W η ω dt B E s =
      ((1 - η s) * B s + η s * ∑ s' : Fin m, if 0 < W s s' then B s' else 0) * (1 - ω s * dt) +
        ∑ s' : Fin m, if 0 < W s s' then W s s' * (E s' : ℝ) else 0 := rfl

/-- Nonnegativity of `abmDynamicStep` when `0 ≤ η s ≤ 1`, `0 ≤ 1 - ω s * dt`, and `0 ≤ B`. -/
lemma abmDynamicStep_nonneg {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (η ω : Fin m → ℝ) (dt : ℝ)
    (B : Fin m → ℝ) (E : Fin m → ℕ)
    (hη0 : ∀ s, 0 ≤ η s) (hη1 : ∀ s, η s ≤ 1) (hω : ∀ s, 0 ≤ 1 - ω s * dt)
    (hB : ∀ s, 0 ≤ B s) (s : Fin m) :
    0 ≤ abmDynamicStep W η ω dt B E s := by
  rw [abmDynamicStep_def]
  have hdiff : 0 ≤ (1 - η s) * B s + η s * ∑ s' : Fin m, if 0 < W s s' then B s' else 0 := by
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr (hη1 s)) (hB s))
      (mul_nonneg (hη0 s) (Finset.sum_nonneg fun s' _ ↦ ?_))
    split_ifs <;> [exact hB s'; exact le_rfl]
  refine add_nonneg (mul_nonneg hdiff (hω s)) (Finset.sum_nonneg fun s' _ ↦ ?_)
  split_ifs with hW <;> [exact mul_nonneg hW.le (Nat.cast_nonneg _); exact le_rfl]

/-- Total-entry normalization `W / ∑ i, ∑ j, W i j` of a weight matrix `W`. -/
noncomputable def normalizedMatrix {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (∑ i : Fin m, ∑ j : Fin m, W i j)⁻¹ • W

lemma normalizedMatrix_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    normalizedMatrix W = (∑ i : Fin m, ∑ j : Fin m, W i j)⁻¹ • W :=
  rfl

@[simp, grind =]
lemma normalizedMatrix_apply {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    normalizedMatrix W i j = (∑ r : Fin m, ∑ c : Fin m, W r c)⁻¹ * W i j :=
  rfl

/-- Entrywise nonnegativity of `normalizedMatrix W` when all entries of `W` are nonnegative. -/
lemma normalizedMatrix_nonneg {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (i j : Fin m) :
    0 ≤ normalizedMatrix W i j := by
  rw [normalizedMatrix_apply]
  refine mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun r _ ↦
    Finset.sum_nonneg fun c _ ↦ hW r c)) (hW i j)

/-- Normalization property: the entries of `normalizedMatrix W` sum to `1` whenever the total
sum of `W` is strictly positive. -/
theorem sum_normalizedMatrix_eq_one {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hpos : 0 < ∑ i : Fin m, ∑ j : Fin m, W i j) :
    ∑ i : Fin m, ∑ j : Fin m, normalizedMatrix W i j = 1 := by
  simp only [normalizedMatrix_apply, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hpos.ne'

/-- Any nonnegative matrix with strictly positive total entry sum normalizes to a joint
probability distribution on `Fin m × Fin m`. -/
theorem isProbDist_normalizedMatrix_uncurry {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hpos : 0 < ∑ i : Fin m, ∑ j : Fin m, W i j) :
    ProbabilityTheory.IsProbDist (Function.uncurry (normalizedMatrix W)) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun p ↦ normalizedMatrix_nonneg hW p.1 p.2, ?_⟩
  rw [Fintype.sum_prod_type]
  exact sum_normalizedMatrix_eq_one hpos

/-- Squared Frobenius distance `∑ i, ∑ j, (U i j - V i j)^2` between two real matrices. -/
def matrixFrobDistSq {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, (U i j - V i j) ^ 2

lemma matrixFrobDistSq_def {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    matrixFrobDistSq U V = ∑ i : Fin m, ∑ j : Fin m, (U i j - V i j) ^ 2 :=
  rfl

/-- Frobenius distance `Real.sqrt (matrixFrobDistSq U V)`. -/
noncomputable def matrixFrobDist {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Real.sqrt (matrixFrobDistSq U V)

lemma matrixFrobDist_def {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    matrixFrobDist U V = Real.sqrt (matrixFrobDistSq U V) :=
  rfl

/-- Squared Hellinger distance `(1 / 2) * ∑ i, ∑ j, (Real.sqrt (U i j) - Real.sqrt (V i j))^2`. -/
noncomputable def matrixHellingerSq {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (Real.sqrt (U i j) - Real.sqrt (V i j)) ^ 2

lemma matrixHellingerSq_def {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    matrixHellingerSq U V =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (Real.sqrt (U i j) - Real.sqrt (V i j)) ^ 2 :=
  rfl

/-- Hellinger distance `Real.sqrt (matrixHellingerSq U V)`. -/
noncomputable def matrixHellinger {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Real.sqrt (matrixHellingerSq U V)

lemma matrixHellinger_def {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    matrixHellinger U V = Real.sqrt (matrixHellingerSq U V) :=
  rfl

/-- Nonnegativity of the squared Frobenius distance `matrixFrobDistSq`. -/
theorem matrixFrobDistSq_nonneg {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ matrixFrobDistSq U V :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of the Frobenius distance `matrixFrobDist`. -/
theorem matrixFrobDist_nonneg {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ matrixFrobDist U V :=
  Real.sqrt_nonneg _

/-- Symmetry of the squared Frobenius distance `matrixFrobDistSq`. -/
theorem matrixFrobDistSq_symm {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    matrixFrobDistSq U V = matrixFrobDistSq V U :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of the Frobenius distance `matrixFrobDist`. -/
theorem matrixFrobDist_symm {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    matrixFrobDist U V = matrixFrobDist V U := by
  rw [matrixFrobDist_def, matrixFrobDist_def, matrixFrobDistSq_symm]

/-- Vanishing of `matrixFrobDistSq U U` on identical matrices. -/
@[simp]
theorem matrixFrobDistSq_self {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    matrixFrobDistSq U U = 0 := by
  simp [matrixFrobDistSq_def]

/-- Identity of indiscernibles for `matrixFrobDistSq`: `matrixFrobDistSq U V = 0 ↔ U = V`. -/
theorem matrixFrobDistSq_eq_zero_iff {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    matrixFrobDistSq U V = 0 ↔ U = V := by
  rw [matrixFrobDistSq_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by subst h; simp⟩
  have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (U i j - V i j))).mp
    (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)

/-- Identity of indiscernibles for `matrixFrobDist`: `matrixFrobDist U V = 0 ↔ U = V`. -/
theorem matrixFrobDist_eq_zero_iff {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    matrixFrobDist U V = 0 ↔ U = V := by
  rw [matrixFrobDist_def, Real.sqrt_eq_zero (matrixFrobDistSq_nonneg U V),
    matrixFrobDistSq_eq_zero_iff]

/-- Nonnegativity of the squared Hellinger distance `matrixHellingerSq`. -/
theorem matrixHellingerSq_nonneg {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ matrixHellingerSq U V :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of the Hellinger distance `matrixHellinger`. -/
theorem matrixHellinger_nonneg {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ matrixHellinger U V :=
  Real.sqrt_nonneg _

/-- Symmetry of the squared Hellinger distance `matrixHellingerSq`. -/
theorem matrixHellingerSq_symm {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    matrixHellingerSq U V = matrixHellingerSq V U := by
  rw [matrixHellingerSq_def, matrixHellingerSq_def]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of the Hellinger distance `matrixHellinger`. -/
theorem matrixHellinger_symm {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    matrixHellinger U V = matrixHellinger V U := by
  rw [matrixHellinger_def, matrixHellinger_def, matrixHellingerSq_symm]

/-- Vanishing of `matrixHellingerSq U U` on identical matrices. -/
@[simp]
theorem matrixHellingerSq_self {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    matrixHellingerSq U U = 0 := by
  simp [matrixHellingerSq_def]

/-- Hellinger identity-of-indiscernibles for nonnegative matrices: `matrixHellingerSq U V = 0 ↔
U = V` whenever all entries of `U` and `V` are nonnegative. -/
theorem matrixHellingerSq_eq_zero_iff {m : ℕ} {U V : Matrix (Fin m) (Fin m) ℝ}
    (hU : ∀ i j, 0 ≤ U i j) (hV : ∀ i j, 0 ≤ V i j) :
    matrixHellingerSq U V = 0 ↔ U = V := by
  rw [matrixHellingerSq_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by subst h; simp⟩
  have hij := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ sq_nonneg (Real.sqrt (U i j) - Real.sqrt (V i j)))).mp
    (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact (Real.sqrt_inj (hU i j) (hV i j)).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hij))

/-- Identity of indiscernibles for `matrixHellinger` on entrywise nonnegative matrices. -/
theorem matrixHellinger_eq_zero_iff {m : ℕ} {U V : Matrix (Fin m) (Fin m) ℝ}
    (hU : ∀ i j, 0 ≤ U i j) (hV : ∀ i j, 0 ≤ V i j) :
    matrixHellinger U V = 0 ↔ U = V := by
  rw [matrixHellinger_def, Real.sqrt_eq_zero (matrixHellingerSq_nonneg U V),
    matrixHellingerSq_eq_zero_iff hU hV]

/-- Bhattacharyya-coefficient identity for squared Hellinger distance on normalized nonnegative
matrices: `matrixHellingerSq U V = 1 - ∑ i, ∑ j, Real.sqrt (U i j * V i j)`. -/
theorem matrixHellingerSq_eq_one_sub_bhattacharyya {m : ℕ} {U V : Matrix (Fin m) (Fin m) ℝ}
    (hU : ∀ i j, 0 ≤ U i j) (hV : ∀ i j, 0 ≤ V i j)
    (hsumU : ∑ i, ∑ j, U i j = 1) (hsumV : ∑ i, ∑ j, V i j = 1) :
    matrixHellingerSq U V = 1 - ∑ i, ∑ j, Real.sqrt (U i j * V i j) := by
  rw [matrixHellingerSq_def]
  have hterm : ∀ i j : Fin m,
      (Real.sqrt (U i j) - Real.sqrt (V i j)) ^ 2 =
        U i j + V i j - 2 * Real.sqrt (U i j * V i j) := fun i j ↦ by
    rw [sub_sq, Real.sq_sqrt (hU i j), Real.sq_sqrt (hV i j), Real.sqrt_mul (hU i j)]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsumU, hsumV]
  ring

/-- Upper bound `matrixHellingerSq U V ≤ 1` for normalized nonnegative matrices. -/
theorem matrixHellingerSq_le_one {m : ℕ} {U V : Matrix (Fin m) (Fin m) ℝ}
    (hU : ∀ i j, 0 ≤ U i j) (hV : ∀ i j, 0 ≤ V i j)
    (hsumU : ∑ i, ∑ j, U i j = 1) (hsumV : ∑ i, ∑ j, V i j = 1) :
    matrixHellingerSq U V ≤ 1 := by
  rw [matrixHellingerSq_eq_one_sub_bhattacharyya hU hV hsumU hsumV]
  have hnn : 0 ≤ ∑ i, ∑ j, Real.sqrt (U i j * V i j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.sqrt_nonneg _
  linarith

private lemma sqrt_sum_add_sq_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    Real.sqrt (∑ p, (u p + v p) ^ 2) ≤
      Real.sqrt (∑ p, u p ^ 2) + Real.sqrt (∑ p, v p ^ 2) := by
  have hu : 0 ≤ ∑ p, u p ^ 2 := Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  have hv : 0 ≤ ∑ p, v p ^ 2 := Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hcs : (∑ p, u p * v p) ^ 2 ≤ (∑ p, u p ^ 2) * ∑ p, v p ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hcross : ∑ p, u p * v p ≤ Real.sqrt (∑ p, u p ^ 2) * Real.sqrt (∑ p, v p ^ 2) := by
    rw [← Real.sqrt_mul hu]
    exact Real.le_sqrt_of_sq_le hcs
  calc ∑ p, (u p + v p) ^ 2
      = ∑ p, (u p ^ 2 + 2 * (u p * v p) + v p ^ 2) :=
        Finset.sum_congr rfl fun p _ ↦ by ring
    _ = (∑ p, u p ^ 2) + 2 * (∑ p, u p * v p) + (∑ p, v p ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (∑ p, u p ^ 2) + 2 * (Real.sqrt (∑ p, u p ^ 2) * Real.sqrt (∑ p, v p ^ 2)) +
          (∑ p, v p ^ 2) := by linarith
    _ = (Real.sqrt (∑ p, u p ^ 2) + Real.sqrt (∑ p, v p ^ 2)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
        ring

private lemma sum_fin_prod {m : ℕ} (f : Fin m → Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, f i j) = ∑ p : Fin m × Fin m, f p.1 p.2 :=
  (Fintype.sum_prod_type (fun p : Fin m × Fin m ↦ f p.1 p.2)).symm

/-- Triangle inequality for the matrix Frobenius distance. -/
theorem matrixFrobDist_triangle {m : ℕ} (U V W : Matrix (Fin m) (Fin m) ℝ) :
    matrixFrobDist U W ≤ matrixFrobDist U V + matrixFrobDist V W := by
  rw [matrixFrobDist_def, matrixFrobDist_def, matrixFrobDist_def,
    matrixFrobDistSq_def, matrixFrobDistSq_def, matrixFrobDistSq_def,
    sum_fin_prod (fun i j ↦ (U i j - W i j) ^ 2),
    sum_fin_prod (fun i j ↦ (U i j - V i j) ^ 2),
    sum_fin_prod (fun i j ↦ (V i j - W i j) ^ 2)]
  simpa only [sub_add_sub_cancel] using
    sqrt_sum_add_sq_le (fun p : Fin m × Fin m ↦ U p.1 p.2 - V p.1 p.2)
      (fun p : Fin m × Fin m ↦ V p.1 p.2 - W p.1 p.2)

/-- Triangle inequality for the matrix Hellinger distance. -/
theorem matrixHellinger_triangle {m : ℕ} (U V W : Matrix (Fin m) (Fin m) ℝ) :
    matrixHellinger U W ≤ matrixHellinger U V + matrixHellinger V W := by
  rw [matrixHellinger_def, matrixHellinger_def, matrixHellinger_def,
    matrixHellingerSq_def, matrixHellingerSq_def, matrixHellingerSq_def,
    sum_fin_prod (fun i j ↦ (Real.sqrt (U i j) - Real.sqrt (W i j)) ^ 2),
    sum_fin_prod (fun i j ↦ (Real.sqrt (U i j) - Real.sqrt (V i j)) ^ 2),
    sum_fin_prod (fun i j ↦ (Real.sqrt (V i j) - Real.sqrt (W i j)) ^ 2)]
  have hsqrt := sqrt_sum_add_sq_le
    (fun p : Fin m × Fin m ↦ Real.sqrt (U p.1 p.2) - Real.sqrt (V p.1 p.2))
    (fun p : Fin m × Fin m ↦ Real.sqrt (V p.1 p.2) - Real.sqrt (W p.1 p.2))
  simp only [sub_add_sub_cancel] at hsqrt
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
    ← mul_add]
  exact mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)

/-- Concrete `m = 3` witness verifying ABM movement probability distribution, normalized matrix
unit sum, nonnegativity, and Hellinger / Frobenius identities. -/
theorem section52_abm_and_metrics_witness :
    let A : Fin 3 → ℝ := ![1, 2, 3]
    let nbhd : Fin 3 → Bool := ![true, false, true]
    let W₁ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]
    let W₂ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 2, 0], ![1, 0, 1], ![0, 0, 0]]
    ProbabilityTheory.IsProbDist (abmMovementProb A nbhd) ∧
      abmMovementProb A nbhd = ![1 / 4, 0, 3 / 4] ∧
      ProbabilityTheory.IsProbDist (Function.uncurry (normalizedMatrix W₁)) ∧
      ProbabilityTheory.IsProbDist (Function.uncurry (normalizedMatrix W₂)) ∧
      matrixHellingerSq (normalizedMatrix W₁) (normalizedMatrix W₂) ≤ 1 ∧
      0 < matrixFrobDist (normalizedMatrix W₁) (normalizedMatrix W₂) := by
  intro A nbhd W₁ W₂
  have hpdA : ProbabilityTheory.IsProbDist (abmMovementProb A nbhd) :=
    isProbDist_abmMovementProb A nbhd (fun j hj ↦ by fin_cases j <;> simp_all [A, nbhd])
      ⟨0, rfl, by norm_num [A]⟩
  have heval : abmMovementProb A nbhd = ![1 / 4, 0, 3 / 4] := by
    ext j
    fin_cases j <;> simp [A, nbhd, Fin.sum_univ_three] <;> norm_num
  have hW₁_nn : ∀ i j, 0 ≤ W₁ i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W₁]
  have hW₂_nn : ∀ i j, 0 ≤ W₂ i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W₂]
  have hsum1 : ∑ i : Fin 3, ∑ j : Fin 3, W₁ i j = 4 := by
    simp [Fin.sum_univ_three, W₁]; norm_num
  have hsum2 : ∑ i : Fin 3, ∑ j : Fin 3, W₂ i j = 4 := by
    simp [Fin.sum_univ_three, W₂]; norm_num
  have hpd1 := isProbDist_normalizedMatrix_uncurry hW₁_nn (by linarith)
  have hpd2 := isProbDist_normalizedMatrix_uncurry hW₂_nn (by linarith)
  have hhell : matrixHellingerSq (normalizedMatrix W₁) (normalizedMatrix W₂) ≤ 1 :=
    matrixHellingerSq_le_one (normalizedMatrix_nonneg hW₁_nn) (normalizedMatrix_nonneg hW₂_nn)
      (sum_normalizedMatrix_eq_one (by linarith)) (sum_normalizedMatrix_eq_one (by linarith))
  have hne : normalizedMatrix W₁ ≠ normalizedMatrix W₂ := by
    intro heq
    have h01 := congrFun₂ heq 0 1
    rw [normalizedMatrix_apply, normalizedMatrix_apply, hsum1, hsum2] at h01
    norm_num [W₁, W₂] at h01
  have hfrob : 0 < matrixFrobDist (normalizedMatrix W₁) (normalizedMatrix W₂) :=
    lt_of_le_of_ne (matrixFrobDist_nonneg _ _)
      fun h0 ↦ hne ((matrixFrobDist_eq_zero_iff _ _).mp h0.symm)
  exact ⟨hpdA, heval, hpd1, hpd2, hhell, hfrob⟩

end ABMMetrics

/-! ### 3. Compiled source discrepancy counterexamples -/

section SourceErrata

/-- Literal `Q_{ΔN}` expression printed in `eq:Qeval_LGCP` of `main_revised1_PhysD.tex`:
`(1 / (2 * N_s)) * ∑ ℓ, ∑ k, (ΔN_k * log(λ_k) - exp(λ_k) * δt)`. -/
noncomputable def qDeltaNPaper {Ns K : ℕ} (lam : Fin Ns → Fin K → ℝ) (ΔN : Fin K → ℕ)
    (dt : ℝ) : ℝ :=
  (1 / (2 * (Ns : ℝ))) *
    ∑ ℓ : Fin Ns, ∑ k : Fin K, ((ΔN k : ℝ) * Real.log (lam ℓ k) - Real.exp (lam ℓ k) * dt)

lemma qDeltaNPaper_def {Ns K : ℕ} (lam : Fin Ns → Fin K → ℝ) (ΔN : Fin K → ℕ) (dt : ℝ) :
    qDeltaNPaper lam ΔN dt = (1 / (2 * (Ns : ℝ))) * ∑ ℓ : Fin Ns, ∑ k : Fin K,
      ((ΔN k : ℝ) * Real.log (lam ℓ k) - Real.exp (lam ℓ k) * dt) := rfl

/-- Exact `Q_{ΔN}` observation term from Poisson log-likelihood:
`(1 / N_s) * ∑ ℓ, ∑ k, (ΔN_k * log(λ_k) - λ_k * δt)`. -/
noncomputable def qDeltaNTrue {Ns K : ℕ} (lam : Fin Ns → Fin K → ℝ) (ΔN : Fin K → ℕ)
    (dt : ℝ) : ℝ :=
  (1 / (Ns : ℝ)) *
    ∑ ℓ : Fin Ns, ∑ k : Fin K, ((ΔN k : ℝ) * Real.log (lam ℓ k) - lam ℓ k * dt)

lemma qDeltaNTrue_def {Ns K : ℕ} (lam : Fin Ns → Fin K → ℝ) (ΔN : Fin K → ℕ) (dt : ℝ) :
    qDeltaNTrue lam ΔN dt = (1 / (Ns : ℝ)) *
      ∑ ℓ : Fin Ns, ∑ k : Fin K, ((ΔN k : ℝ) * Real.log (lam ℓ k) - lam ℓ k * dt) := rfl

/-- **Source Erratum 1 (`eq:Qeval_LGCP`)**: the printed `Q_{ΔN}` formula has a spurious `1/2`
prefactor and replaces `-λ_k δt` with `-exp(λ_k) δt`. At `Ns = 1, K = 1, dt = 1, ΔN = 1` (with
valid LGCP intensities `λ = exp(x) + g > 0`), the printed expression differs from `qDeltaNTrue` at
`λ = 1` (`exp 0 + 0`) and is not maximized at `λ = ΔN / dt = 1`, being strictly larger at `λ = 1/2`
(`exp(log(1/2)) + 0`). -/
theorem erratum_eq211_q_deltan_exp :
    let ΔN : Fin 1 → ℕ := fun _ ↦ 1
    let dt : ℝ := 1
    qDeltaNPaper (Ns := 1) (K := 1) (fun _ _ ↦ (1 : ℝ)) ΔN dt ≠
        qDeltaNTrue (Ns := 1) (K := 1) (fun _ _ ↦ (1 : ℝ)) ΔN dt ∧
      IsMaxOn (fun lam : ℝ ↦ qDeltaNTrue (Ns := 1) (K := 1) (fun _ _ ↦ lam) ΔN dt)
        (Set.Ioi 0) 1 ∧
      ¬ IsMaxOn (fun lam : ℝ ↦ qDeltaNPaper (Ns := 1) (K := 1) (fun _ _ ↦ lam) ΔN dt)
        (Set.Ioi 0) 1 ∧
      qDeltaNPaper (Ns := 1) (K := 1) (fun _ _ ↦ Real.exp (Real.log (1 / 2)) + 0) ΔN dt >
        qDeltaNPaper (Ns := 1) (K := 1) (fun _ _ ↦ Real.exp 0 + 0) ΔN dt := by
  intro ΔN dt
  have hexp_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 1.66 := by
    have hlt : Real.exp (1 : ℝ) < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hne : qDeltaNPaper (Ns := 1) (K := 1) (fun _ _ ↦ (1 : ℝ)) ΔN dt ≠
      qDeltaNTrue (Ns := 1) (K := 1) (fun _ _ ↦ (1 : ℝ)) ΔN dt := by
    simp only [qDeltaNPaper_def, qDeltaNTrue_def, ΔN, dt, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Nat.cast_one, one_mul, Real.log_one, zero_sub, mul_one]
    linarith
  have hmaxTrue :
      IsMaxOn (fun lam : ℝ ↦ qDeltaNTrue (Ns := 1) (K := 1) (fun _ _ ↦ lam) ΔN dt)
        (Set.Ioi 0) 1 := by
    intro lam hlam
    change qDeltaNTrue (Ns := 1) (K := 1) (fun _ _ ↦ lam) ΔN dt ≤
      qDeltaNTrue (Ns := 1) (K := 1) (fun _ _ ↦ (1 : ℝ)) ΔN dt
    simp only [qDeltaNTrue_def, ΔN, dt, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Nat.cast_one, one_mul, Real.log_one, zero_sub, mul_one, div_one]
    linarith [Real.log_le_sub_one_of_pos (Set.mem_Ioi.mp hlam)]
  have hstrict :
      qDeltaNPaper (Ns := 1) (K := 1) (fun _ _ ↦ Real.exp (Real.log (1 / 2)) + 0) ΔN dt >
        qDeltaNPaper (Ns := 1) (K := 1) (fun _ _ ↦ Real.exp 0 + 0) ΔN dt := by
    rw [Real.exp_log (by norm_num), add_zero, Real.exp_zero, add_zero]
    simp only [qDeltaNPaper_def, ΔN, dt, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Nat.cast_one, one_mul, Real.log_one, zero_sub, mul_one]
    rw [show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
    linarith
  have hnotMax :
      ¬ IsMaxOn (fun lam : ℝ ↦ qDeltaNPaper (Ns := 1) (K := 1) (fun _ _ ↦ lam) ΔN dt)
        (Set.Ioi 0) 1 := by
    intro hmax
    have hgt := hstrict
    rw [Real.exp_log (by norm_num), add_zero, Real.exp_zero, add_zero] at hgt
    exact hgt.not_ge (hmax (show (1 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num))
  exact ⟨hne, hmaxTrue, hnotMax, hstrict⟩

/-- Literal MM surrogate formula printed in Section 3 (below `eq:NLL`) with a minus sign in front
of `∑ k, Q_k ΔN_k`. -/
noncomputable def mmSurrogatePaper {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μ μCur : ℝ) (α γ αCur γCur : Fin m → ℝ) : ℝ :=
  -∑ k ∈ Finset.Icc 1 K, (ΔN_self k : ℝ) * jensenStepSurrogate ΔN k μ μCur α γ αCur γCur +
    ∑ k ∈ Finset.Icc 1 K, hawkesIntensityPairwise μ α γ ΔN k

lemma mmSurrogatePaper_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μ μCur : ℝ) (α γ αCur γCur : Fin m → ℝ) :
    mmSurrogatePaper K ΔN_self ΔN μ μCur α γ αCur γCur =
      -∑ k ∈ Finset.Icc 1 K, (ΔN_self k : ℝ) * jensenStepSurrogate ΔN k μ μCur α γ αCur γCur +
        ∑ k ∈ Finset.Icc 1 K, hawkesIntensityPairwise μ α γ ΔN k := rfl

/-- **Source Erratum 2 (Section 3 surrogate sign)**: because `jensenStepSurrogate` upper-bounds
`-log λ_k`, the assembled surrogate requires `+ ∑ k, ΔN_k Q_k`, not `- ∑ k, ΔN_k Q_k`. At
`m = 1, K = 1, dt = 1, ΔN = [0, 1], ΔN_self k = ΔN k 0, μCur = 2, αCur = ![1], γCur = ![1 / 2]`,
the printed surrogate violates both tightness (`Q(θCur | θCur) ≠ L(θCur)`) and majorization
(`Q(θ | θCur) < L(θ)` at `μ = 1 / 2`), whereas `mmExactSurrogate` satisfies both. -/
theorem erratum_eq305_surrogate_sign :
    let ΔN : ℕ → Fin 1 → ℕ := fun k _ ↦ if k = 1 then 1 else 0
    let ΔN_self : ℕ → ℕ := fun k ↦ ΔN k 0
    let μCur : ℝ := 2
    let μ : ℝ := 1 / 2
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let γ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    (0 < μCur ∧ 0 < μ ∧ (∀ j, 0 < α j) ∧ (∀ j, 0 < γ j ∧ γ j < 1) ∧ ∀ j, ΔN 0 j = 0) ∧
      mmSurrogatePaper 1 ΔN_self ΔN μCur μCur α γ α γ ≠
        nodeNegLogLik 1 ΔN_self ΔN 1 μCur α γ ∧
      mmSurrogatePaper 1 ΔN_self ΔN μ μCur α γ α γ <
        nodeNegLogLik 1 ΔN_self ΔN 1 μ α γ ∧
      mmExactSurrogate 1 ΔN_self ΔN 1 μCur μCur α γ α γ =
        nodeNegLogLik 1 ΔN_self ΔN 1 μCur α γ ∧
      nodeNegLogLik 1 ΔN_self ΔN 1 μ α γ ≤
        mmExactSurrogate 1 ΔN_self ΔN 1 μ μCur α γ α γ := by
  intro ΔN ΔN_self μCur μ α γ
  have hstand :
      0 < μCur ∧ 0 < μ ∧ (∀ j, 0 < α j) ∧ (∀ j, 0 < γ j ∧ γ j < 1) ∧ ∀ j, ΔN 0 j = 0 :=
    ⟨by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun _ ↦ by simp [ΔN]⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hlamCur : hawkesIntensityPairwise μCur α γ ΔN 1 = 2 := by
    simp [hawkesIntensityPairwise_def, hawkesPhi_def, ΔN, μCur]
  have hlam : hawkesIntensityPairwise μ α γ ΔN 1 = 1 / 2 := by
    simp [hawkesIntensityPairwise_def, hawkesPhi_def, ΔN, μ]
  have hQ_self : jensenStepSurrogate ΔN 1 μCur μCur α γ α γ = -Real.log 2 := by
    rw [jensenStepSurrogate_self (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) ΔN 1,
      hlamCur]
  have hQ_step : jensenStepSurrogate ΔN 1 μ μCur α γ α γ = Real.log 2 := by
    rw [jensenStepSurrogate_def, hlamCur]
    simp [ΔN, μCur, μ, one_div, Real.log_inv]
  have htight_fail : mmSurrogatePaper 1 ΔN_self ΔN μCur μCur α γ α γ ≠
      nodeNegLogLik 1 ΔN_self ΔN 1 μCur α γ := by
    rw [mmSurrogatePaper_def, nodeNegLogLik_def, hIcc1]
    simp only [Finset.sum_singleton, ΔN_self, ΔN, ↓reduceIte, Nat.cast_one, one_mul,
      hQ_self, hlamCur]
    linarith
  have hmaj_fail : mmSurrogatePaper 1 ΔN_self ΔN μ μCur α γ α γ <
      nodeNegLogLik 1 ΔN_self ΔN 1 μ α γ := by
    rw [mmSurrogatePaper_def, nodeNegLogLik_def, hIcc1]
    simp only [Finset.sum_singleton, ΔN_self, ΔN, ↓reduceIte, Nat.cast_one, one_mul,
      hQ_step, hlam, one_div, Real.log_inv]
    linarith
  have hexact_self := mmExactSurrogate_self 1 ΔN_self ΔN 1 (μCur := μCur) (αCur := α) (γCur := γ)
    (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hexact_maj := mmExactSurrogate_majorizes 1 ΔN_self ΔN 1 (μ := μ) (μCur := μCur)
    (α := α) (γ := γ) (αCur := α) (γCur := γ) (by norm_num) (by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  exact ⟨hstand, htight_fail, hmaj_fail, hexact_self, hexact_maj⟩

/-- Literal `H^j` expression printed below `eq:MMupper2` of `main_revised1_PhysD.tex`, with factor
`2` in the numerator of the second term. -/
noncomputable def amgmUpperPaper (αCur γCur α γ : ℝ) : ℝ :=
  (αCur / (2 * (1 + γCur))) * (1 + γ) ^ 2 + (2 * (1 + γCur) / αCur) * α ^ 2

lemma amgmUpperPaper_def (αCur γCur α γ : ℝ) :
    amgmUpperPaper αCur γCur α γ =
      (αCur / (2 * (1 + γCur))) * (1 + γ) ^ 2 + (2 * (1 + γCur) / αCur) * α ^ 2 := rfl

/-- Corrected tight AM-GM upper bound for `(1 + γ) * α`:
`(αCur / (2 * (1 + γCur))) * (1 + γ)^2 + ((1 + γCur) / (2 * αCur)) * α^2`. -/
noncomputable def amgmUpperTrue (αCur γCur α γ : ℝ) : ℝ :=
  (αCur / (2 * (1 + γCur))) * (1 + γ) ^ 2 + ((1 + γCur) / (2 * αCur)) * α ^ 2

lemma amgmUpperTrue_def (αCur γCur α γ : ℝ) :
    amgmUpperTrue αCur γCur α γ =
      (αCur / (2 * (1 + γCur))) * (1 + γ) ^ 2 + ((1 + γCur) / (2 * αCur)) * α ^ 2 := rfl

/-- Majorization and tightness of the corrected AM-GM surrogate `amgmUpperTrue`. -/
theorem amgmUpperTrue_ge_and_self {αCur γCur α γ : ℝ} (hαCur : 0 < αCur) (hγCur : 0 ≤ γCur) :
    (1 + γ) * α ≤ amgmUpperTrue αCur γCur α γ ∧
      amgmUpperTrue αCur γCur αCur γCur = (1 + γCur) * αCur := by
  have hx : 0 < 1 + γCur := by linarith
  have hdiff : amgmUpperTrue αCur γCur α γ - (1 + γ) * α =
      (αCur * (1 + γ) - (1 + γCur) * α) ^ 2 / (2 * αCur * (1 + γCur)) := by
    rw [amgmUpperTrue_def]; field_simp [hαCur.ne', hx.ne']; ring
  have hle : (1 + γ) * α ≤ amgmUpperTrue αCur γCur α γ := by
    have hnn : 0 ≤ (αCur * (1 + γ) - (1 + γCur) * α) ^ 2 / (2 * αCur * (1 + γCur)) := by
      positivity
    linarith
  have hself : amgmUpperTrue αCur γCur αCur γCur = (1 + γCur) * αCur := by
    rw [amgmUpperTrue_def]; field_simp [hαCur.ne', hx.ne']; ring
  exact ⟨hle, hself⟩

/-- **Source Erratum 3 (`eq:MMupper2` AM-GM factor)**: at `α = αCur = 1, γ = γCur = 1 / 2`
(satisfying `α > 0, 0 < γ < 1`), the printed `H^j` equals `15 / 4 ≠ 3 / 2 = (1 + γCur) * αCur`,
violating MM tightness. -/
theorem erratum_eq320_amgm_factor :
    let αCur : ℝ := 1
    let γCur : ℝ := 1 / 2
    (0 < αCur ∧ 0 < γCur ∧ γCur < 1) ∧
      amgmUpperPaper αCur γCur αCur γCur = 15 / 4 ∧
      amgmUpperPaper αCur γCur αCur γCur ≠ (1 + γCur) * αCur ∧
      amgmUpperTrue αCur γCur αCur γCur = (1 + γCur) * αCur := by
  norm_num [amgmUpperPaper_def, amgmUpperTrue_def]

/-- Literal `α` update printed in `eq:MMupdate_all` without parentheses around the numerator:
`-B + sqrt(B^2 + 4 A C) / (2 A)`. -/
noncomputable def mmAlphaUpdatePaper (A B C : ℝ) : ℝ :=
  -B + Real.sqrt (B ^ 2 + 4 * A * C) / (2 * A)

lemma mmAlphaUpdatePaper_def (A B C : ℝ) :
    mmAlphaUpdatePaper A B C = -B + Real.sqrt (B ^ 2 + 4 * A * C) / (2 * A) := rfl

/-- Corrected `α` update from `A α^2 + B α - C = 0`:
`(-B + sqrt(B^2 + 4 A C)) / (2 A)`. -/
noncomputable def mmAlphaUpdateTrue (A B C : ℝ) : ℝ :=
  (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)

lemma mmAlphaUpdateTrue_def (A B C : ℝ) :
    mmAlphaUpdateTrue A B C = (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := rfl

/-- Literal `γ` update printed in `eq:MMupdate_all` without parentheses around the numerator:
`-D + sqrt(D^2 + 4 D E) / (2 D)`. -/
noncomputable def mmGammaUpdatePaper (D E : ℝ) : ℝ :=
  -D + Real.sqrt (D ^ 2 + 4 * D * E) / (2 * D)

lemma mmGammaUpdatePaper_def (D E : ℝ) :
    mmGammaUpdatePaper D E = -D + Real.sqrt (D ^ 2 + 4 * D * E) / (2 * D) := rfl

/-- Corrected `γ` update from `D γ^2 + D γ - E = 0`:
`(-D + sqrt(D^2 + 4 D E)) / (2 D)`. -/
noncomputable def mmGammaUpdateTrue (D E : ℝ) : ℝ :=
  (-D + Real.sqrt (D ^ 2 + 4 * D * E)) / (2 * D)

lemma mmGammaUpdateTrue_def (D E : ℝ) :
    mmGammaUpdateTrue D E = (-D + Real.sqrt (D ^ 2 + 4 * D * E)) / (2 * D) := rfl

private lemma sqrt_between {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha2 : a ^ 2 < x) (hb2 : x < b ^ 2) : a < Real.sqrt x ∧ Real.sqrt x < b :=
  ⟨by rw [← Real.sqrt_sq ha]; exact Real.sqrt_lt_sqrt (sq_nonneg a) ha2,
   by rw [← Real.sqrt_sq hb]; exact Real.sqrt_lt_sqrt ((sq_nonneg a).trans ha2.le) hb2⟩

/-- **Source Erratum 4 (`eq:MMupdate_all` missing parentheses)**: `(A, B, C) = (1, 2, 1)` arises
from a genuine `m = 1, K = 3` Hawkes process (`μCur = 3 / 2, αCur = 3 / 2, γCur = 1 / 2`,
`ΔN = [0, 1, 2, 0]`), where the literal printed `α` update is negative (`-2 + sqrt 2 < 0`),
violating `α > 0`, whereas the parenthesized formula is strictly positive (`sqrt 2 - 1 > 0`) and
solves `A α^2 + B α - C = 0`. Likewise `(D, E) = (2, 1)` arises from the `m = 1, K = 4`
Hawkes trajectory `ΔN2 = [0, 2, 0, 2, 0]` (`μCur = 3 / 2, αCur = 3 / 2, γCur = 1 / 2`), where
`mmGammaUpdatePaper D E < 0 < mmGammaUpdateTrue D E`. -/
theorem erratum_eq326_missing_parens :
    let ΔN : ℕ → Fin 1 → ℕ := fun k _ ↦ if k = 1 then 1 else if k = 2 then 2 else 0
    let ΔN_self : ℕ → ℕ := fun k ↦ ΔN k 0
    let μCur : ℝ := 3 / 2
    let αCur : Fin 1 → ℝ := fun _ ↦ 3 / 2
    let γCur : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let A : ℝ := (∑ l ∈ Finset.Icc 1 1, (ΔN l 0 : ℝ)) * (1 + γCur 0) / αCur 0
    let B : ℝ := (ΔN 2 0 : ℝ)
    let C : ℝ := ∑ k ∈ Finset.Icc 1 3, ∑ l ∈ Finset.range k,
      (ΔN_self k : ℝ) * hawkesPhi αCur γCur ΔN k l 0 / hawkesIntensityPairwise μCur αCur γCur ΔN k
    let ΔN2 : ℕ → Fin 1 → ℕ := fun k _ ↦ if k = 1 then 2 else if k = 3 then 2 else 0
    let ΔN2_self : ℕ → ℕ := fun k ↦ ΔN2 k 0
    let D : ℝ := (∑ l ∈ Finset.Icc 1 2, (ΔN2 l 0 : ℝ)) * αCur 0 / (1 + γCur 0)
    let E : ℝ := ∑ k ∈ Finset.Icc 1 4, ∑ l ∈ Finset.range k,
      ((k - l - 1 : ℕ) : ℝ) * (ΔN2_self k : ℝ) * hawkesPhi αCur γCur ΔN2 k l 0 /
        hawkesIntensityPairwise μCur αCur γCur ΔN2 k
    (0 < μCur ∧ 0 < αCur 0 ∧ 0 < γCur 0 ∧ γCur 0 < 1 ∧ ΔN 0 0 = 0 ∧ ΔN2 0 0 = 0) ∧
      (A = 1 ∧ B = 2 ∧ C = 1 ∧ D = 2 ∧ E = 1) ∧
      mmAlphaUpdatePaper A B C < 0 ∧
      0 < mmAlphaUpdateTrue A B C ∧
      A * mmAlphaUpdateTrue A B C ^ 2 + B * mmAlphaUpdateTrue A B C - C = 0 ∧
      mmGammaUpdatePaper D E < 0 ∧
      0 < mmGammaUpdateTrue D E ∧
      D * mmGammaUpdateTrue D E ^ 2 + D * mmGammaUpdateTrue D E - E = 0 := by
  intro ΔN ΔN_self μCur αCur γCur A B C ΔN2 ΔN2_self D E
  have hA : A = 1 := by simp [A, ΔN, αCur, γCur]; norm_num
  have hB : B = 2 := by simp [B, ΔN]
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hlam2 : hawkesIntensityPairwise μCur αCur γCur ΔN 2 = 3 := by
    simp [hawkesIntensityPairwise_def, Finset.sum_range_succ, hawkesPhi_def, ΔN, μCur, αCur]
  have hC : C = 1 := by
    change (∑ k ∈ Finset.Icc 1 3, ∑ l ∈ Finset.range k,
      (ΔN_self k : ℝ) * hawkesPhi αCur γCur ΔN k l 0 /
        hawkesIntensityPairwise μCur αCur γCur ΔN k) = 1
    rw [hIcc3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, ΔN_self, hawkesPhi_def, hlam2]
    simp [ΔN]
    norm_num [αCur, γCur]
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hD : D = 2 := by
    change (∑ l ∈ Finset.Icc 1 2, (ΔN2 l 0 : ℝ)) * αCur 0 / (1 + γCur 0) = 2
    rw [hIcc2]; simp [ΔN2, αCur, γCur]; norm_num
  have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hlam2_3 : hawkesIntensityPairwise μCur αCur γCur ΔN2 3 = 3 := by
    simp [hawkesIntensityPairwise_def, Finset.sum_range_succ, hawkesPhi_def, ΔN2, μCur, αCur, γCur]
  have hE : E = 1 := by
    change (∑ k ∈ Finset.Icc 1 4, ∑ l ∈ Finset.range k,
      ((k - l - 1 : ℕ) : ℝ) * (ΔN2_self k : ℝ) * hawkesPhi αCur γCur ΔN2 k l 0 /
        hawkesIntensityPairwise μCur αCur γCur ΔN2 k) = 1
    rw [hIcc4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, ΔN2_self, hawkesPhi_def, hlam2_3, ΔN2, αCur, γCur]
    norm_num
  have hsqrt8 := sqrt_between (x := 8) (a := 2) (b := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hApap : mmAlphaUpdatePaper A B C < 0 := by
    rw [hA, hB, hC, mmAlphaUpdatePaper_def]; norm_num; linarith [hsqrt8.2]
  have hAtrue_pos : 0 < mmAlphaUpdateTrue A B C := by
    rw [hA, hB, hC, mmAlphaUpdateTrue_def]; norm_num; linarith [hsqrt8.1]
  have hAtrue_root : A * mmAlphaUpdateTrue A B C ^ 2 + B * mmAlphaUpdateTrue A B C - C = 0 := by
    rw [hA, hB, hC, mmAlphaUpdateTrue_def]; norm_num; nlinarith [hsq8]
  have hsqrt12 := sqrt_between (x := 12) (a := 2) (b := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hsq12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hGpap : mmGammaUpdatePaper D E < 0 := by
    rw [hD, hE, mmGammaUpdatePaper_def]; norm_num; linarith [hsqrt12.2]
  have hGtrue : 0 < mmGammaUpdateTrue D E := by
    rw [hD, hE, mmGammaUpdateTrue_def]; norm_num; linarith [hsqrt12.1]
  have hGtrue_root : D * mmGammaUpdateTrue D E ^ 2 + D * mmGammaUpdateTrue D E - E = 0 := by
    rw [hD, hE, mmGammaUpdateTrue_def]; norm_num; nlinarith [hsq12]
  exact ⟨⟨by norm_num, by norm_num [αCur], by norm_num [γCur], by norm_num [γCur],
    by simp [ΔN], by simp [ΔN2]⟩,
    ⟨hA, hB, hC, hD, hE⟩, hApap, hAtrue_pos, hAtrue_root, hGpap, hGtrue, hGtrue_root⟩

/-- Beta`(c, d)`-regularized surrogate objective for `x = γ^j ∈ (0, 1)`:
`(1 / 2) * D * (1 + x)^2 - (E + c - 1) * log x - (d - 1) * log (1 - x)`. -/
noncomputable def betaRegGammaSurrogate (D E c d x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * D * (1 + x) ^ 2 - (E + c - 1) * Real.log x - (d - 1) * Real.log (1 - x)

lemma betaRegGammaSurrogate_def (D E c d x : ℝ) :
    betaRegGammaSurrogate D E c d x =
      (1 / 2 : ℝ) * D * (1 + x) ^ 2 - (E + c - 1) * Real.log x - (d - 1) * Real.log (1 - x) :=
  rfl

/-- Exact cubic stationary polynomial `-D x^3 + (D + E + c + d - 2) x - (E + c - 1)` for the
Beta`(c, d)`-regularized `γ^j` update on `(0, 1)`. -/
def betaRegCubicTrue (D E c d x : ℝ) : ℝ :=
  -D * x ^ 3 + (D + E + c + d - 2) * x - (E + c - 1)

lemma betaRegCubicTrue_def (D E c d x : ℝ) :
    betaRegCubicTrue D E c d x = -D * x ^ 3 + (D + E + c + d - 2) * x - (E + c - 1) := rfl

/-- Literal quartic polynomial printed in `eq:order4` of `main_revised1_PhysD.tex`:
`-D x^4 + (D + E) x^2 + (c - d - E) x - a`. -/
def betaRegQuarticPaper (D E c d a x : ℝ) : ℝ :=
  -D * x ^ 4 + (D + E) * x ^ 2 + (c - d - E) * x - a

lemma betaRegQuarticPaper_def (D E c d a x : ℝ) :
    betaRegQuarticPaper D E c d a x = -D * x ^ 4 + (D + E) * x ^ 2 + (c - d - E) * x - a := rfl

/-- Every root `x₀ ∈ (0, 1)` of the exact cubic `betaRegCubicTrue D E c d` is the unique global
minimizer of the Beta`(c, d)`-regularized surrogate `betaRegGammaSurrogate D E c d` on
`Set.Ioo 0 1` whenever `0 < D`, `0 ≤ E`, `1 < c`, and `1 < d`. -/
theorem betaRegGammaSurrogate_isMinOn_of_cubic {D E c d x₀ : ℝ}
    (hD : 0 < D) (hE : 0 ≤ E) (hc : 1 < c) (hd : 1 < d)
    (hx₀ : x₀ ∈ Set.Ioo 0 1) (hroot : betaRegCubicTrue D E c d x₀ = 0) :
    IsMinOn (betaRegGammaSurrogate D E c d) (Set.Ioo 0 1) x₀ ∧
      ∀ x ∈ Set.Ioo 0 1, betaRegGammaSurrogate D E c d x ≤ betaRegGammaSurrogate D E c d x₀ →
        x = x₀ := by
  obtain ⟨hx0_pos, hx0_lt1⟩ := hx₀
  have h1mx0 : 0 < 1 - x₀ := sub_pos.mpr hx0_lt1
  have hA : 0 ≤ E + c - 1 := by linarith
  have hB : 0 ≤ d - 1 := by linarith
  have hstat : D * (1 + x₀) - (E + c - 1) / x₀ + (d - 1) / (1 - x₀) = 0 := by
    have hmul : -D * x₀ ^ 3 + (D + E + c + d - 2) * x₀ - (E + c - 1) = 0 := hroot
    field_simp [hx0_pos.ne', h1mx0.ne']
    nlinarith [hmul]
  have hdiff_ge : ∀ x ∈ Set.Ioo 0 1,
      (1 / 2 : ℝ) * D * (x - x₀) ^ 2 ≤
        betaRegGammaSurrogate D E c d x - betaRegGammaSurrogate D E c d x₀ := by
    intro x hx
    obtain ⟨hx_pos, hx_lt1⟩ := hx
    have h1mx : 0 < 1 - x := sub_pos.mpr hx_lt1
    have hlog1 : Real.log x - Real.log x₀ ≤ (x - x₀) / x₀ := by
      have hr := Real.log_le_sub_one_of_pos (div_pos hx_pos hx0_pos)
      rw [Real.log_div hx_pos.ne' hx0_pos.ne'] at hr
      have hid : x / x₀ - 1 = (x - x₀) / x₀ := by field_simp [hx0_pos.ne']
      linarith
    have hlog2 : Real.log (1 - x) - Real.log (1 - x₀) ≤ -(x - x₀) / (1 - x₀) := by
      have hr := Real.log_le_sub_one_of_pos (div_pos h1mx h1mx0)
      rw [Real.log_div h1mx.ne' h1mx0.ne'] at hr
      have hid : (1 - x) / (1 - x₀) - 1 = -(x - x₀) / (1 - x₀) := by
        field_simp [h1mx0.ne']; ring
      linarith
    have hm1 := mul_le_mul_of_nonneg_left hlog1 hA
    have hm2 := mul_le_mul_of_nonneg_left hlog2 hB
    have hquad : (1 / 2 : ℝ) * D * (1 + x) ^ 2 - (1 / 2 : ℝ) * D * (1 + x₀) ^ 2 =
        D * (1 + x₀) * (x - x₀) + (1 / 2 : ℝ) * D * (x - x₀) ^ 2 := by ring
    have hlin : D * (1 + x₀) * (x - x₀) - (E + c - 1) * ((x - x₀) / x₀) -
        (d - 1) * (-(x - x₀) / (1 - x₀)) = 0 := by
      have hid : D * (1 + x₀) * (x - x₀) - (E + c - 1) * ((x - x₀) / x₀) -
          (d - 1) * (-(x - x₀) / (1 - x₀)) =
          (x - x₀) * (D * (1 + x₀) - (E + c - 1) / x₀ + (d - 1) / (1 - x₀)) := by ring
      rw [hid, hstat, mul_zero]
    simp only [betaRegGammaSurrogate_def]
    linarith [hquad, hm1, hm2, hlin]
  refine ⟨fun x hx ↦ ?_, fun x hx hle ↦ ?_⟩
  · have h := hdiff_ge x hx
    have hnn : 0 ≤ (1 / 2 : ℝ) * D * (x - x₀) ^ 2 := by positivity
    change betaRegGammaSurrogate D E c d x₀ ≤ betaRegGammaSurrogate D E c d x
    linarith
  · have h := hdiff_ge x hx
    have hsq0 : (x - x₀) ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))

/-- **Source Erratum 5 (`eq:order4` quartic vs exact cubic)**: `(D, E) = (8, 4)` arises from the
concrete `m = 1, K = 4` Hawkes trajectory `ΔN = [0, 4, 0, 5, 0]`, `μCur = 3 / 2, αCur = 3,
γCur = 1 / 2`, with Beta prior parameters `c = 4 > 1, d = 2 > 1` and Gamma prior parameter
`a = 1 > 0` (or `a = 10 > 0`). The unique global minimizer `x₀ = 1 / 2 ∈ (0, 1)` of the
Beta-regularized surrogate solves the exact cubic `betaRegCubicTrue 8 4 4 2 (1 / 2) = 0`, whereas
`betaRegQuarticPaper 8 4 4 2 1 (1 / 2) = 1 / 2 ≠ 0` and at `a = 10` the paper's quartic is
strictly negative on all of `[0, 1]`. -/
theorem erratum_eq345_quartic_vs_cubic :
    let ΔN : ℕ → Fin 1 → ℕ := fun k _ ↦ if k = 1 then 4 else if k = 3 then 5 else 0
    let ΔN_self : ℕ → ℕ := fun k ↦ ΔN k 0
    let μCur : ℝ := 3 / 2
    let αCur : Fin 1 → ℝ := fun _ ↦ 3
    let γCur : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let D : ℝ := (∑ l ∈ Finset.Icc 1 2, (ΔN l 0 : ℝ)) * αCur 0 / (1 + γCur 0)
    let E : ℝ := ∑ k ∈ Finset.Icc 1 4, ∑ l ∈ Finset.range k,
      ((k - l - 1 : ℕ) : ℝ) * (ΔN_self k : ℝ) * hawkesPhi αCur γCur ΔN k l 0 /
        hawkesIntensityPairwise μCur αCur γCur ΔN k
    (0 < μCur ∧ 0 < αCur 0 ∧ 0 < γCur 0 ∧ γCur 0 < 1 ∧ ΔN 0 0 = 0) ∧
      (D = 8 ∧ E = 4) ∧
      ((1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧ betaRegCubicTrue D E 4 2 (1 / 2) = 0) ∧
      IsMinOn (betaRegGammaSurrogate D E 4 2) (Set.Ioo 0 1) (1 / 2) ∧
      betaRegQuarticPaper D E 4 2 1 (1 / 2) = 1 / 2 ∧
      betaRegQuarticPaper D E 4 2 1 (1 / 2) ≠ 0 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, betaRegQuarticPaper D E 4 2 10 x < 0 := by
  intro ΔN ΔN_self μCur αCur γCur D E
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hD : D = 8 := by
    change (∑ l ∈ Finset.Icc 1 2, (ΔN l 0 : ℝ)) * αCur 0 / (1 + γCur 0) = 8
    rw [hIcc2]; simp [ΔN, αCur, γCur]; norm_num
  have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hlam3 : hawkesIntensityPairwise μCur αCur γCur ΔN 3 = 15 / 2 := by
    simp [hawkesIntensityPairwise_def, Finset.sum_range_succ, hawkesPhi_def, ΔN, μCur, αCur, γCur]
    norm_num
  have hE : E = 4 := by
    change (∑ k ∈ Finset.Icc 1 4, ∑ l ∈ Finset.range k,
      ((k - l - 1 : ℕ) : ℝ) * (ΔN_self k : ℝ) * hawkesPhi αCur γCur ΔN k l 0 /
        hawkesIntensityPairwise μCur αCur γCur ΔN k) = 4
    rw [hIcc4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, ΔN_self, hawkesPhi_def, hlam3]
    simp [ΔN]
    norm_num [αCur, γCur]
  have hcubic : betaRegCubicTrue D E 4 2 (1 / 2) = 0 := by
    rw [hD, hE, betaRegCubicTrue_def]; norm_num
  have hmin := (betaRegGammaSurrogate_isMinOn_of_cubic (by rw [hD]; norm_num)
    (by rw [hE]; norm_num) (by norm_num : (1 : ℝ) < 4) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hcubic).1
  have hq1 : betaRegQuarticPaper D E 4 2 1 (1 / 2) = 1 / 2 := by
    rw [hD, hE, betaRegQuarticPaper_def]; norm_num
  have hq10 : ∀ x ∈ Set.Icc (0 : ℝ) 1, betaRegQuarticPaper D E 4 2 10 x < 0 := by
    intro x hx
    rw [hD, hE, betaRegQuarticPaper_def]
    have hx0 : 0 ≤ x := hx.1
    nlinarith [sq_nonneg (x ^ 2 - 3 / 4)]
  exact ⟨⟨by norm_num, by norm_num [αCur], by norm_num [γCur], by norm_num [γCur], rfl⟩,
    ⟨hD, hE⟩, ⟨by norm_num, hcubic⟩, hmin, hq1, by rw [hq1]; norm_num, hq10⟩

end SourceErrata

end Papers.arxiv_2504_20758
