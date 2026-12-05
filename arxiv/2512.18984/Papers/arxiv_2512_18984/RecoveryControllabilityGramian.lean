module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18984.RemainderAndLinearBound
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Post-Outage LTV Recovery Controllability Gramian and Duhamel Steering Characterization

Formalizes the finite-horizon linear time-varying (LTV) error-recovery dynamics, state-transition
matrix properties, repaired backward/adjoint continuous controllability Gramian, and variation of
constants terminal steering characterizations from Section 5.7 of `arXiv:2512.18984v1`
(`sections/experimental_results.tex`, `eq:error_plus`–`eq:gramian_continuous_recovery` and
`eq:recovery_bc`) under standard Lean axioms. All propagator, Gramian, and trajectory hypotheses
are kept strictly local to the recovery interval `[τ₂, τ₂ + Trec]` and support trajectories driven
by piecewise-continuous controls with finite discontinuity sets.

## Main declarations

* `Papers.arxiv_2512_18984.clmToMatrix`, `Papers.arxiv_2512_18984.clmToMatrix_mulVec`,
  `Papers.arxiv_2512_18984.continuous_clmToMatrix`,
  `Papers.arxiv_2512_18984.norm_clmToMatrix_le`.
* `Papers.arxiv_2512_18984.ltvPropagatorMat`, `Papers.arxiv_2512_18984.ltvPropagatorMat_mulVec`,
  `Papers.arxiv_2512_18984.ltvPropagatorMat_mul`,
  `Papers.arxiv_2512_18984.ltvPropagatorMat_mul_swap`,
  `Papers.arxiv_2512_18984.continuousOn_ltvPropagatorMat_right`,
  `Papers.arxiv_2512_18984.ltvPropagatorMat_const`.
* `Papers.arxiv_2512_18984.ltvRecoveryGramian`,
  `Papers.arxiv_2512_18984.transpose_ltvRecoveryGramian`,
  `Papers.arxiv_2512_18984.isSymm_ltvRecoveryGramian`,
  `Papers.arxiv_2512_18984.ltvRecoveryGramian_const_eq_weightedControllabilityGramian`,
  `Papers.arxiv_2512_18984.dotProduct_ltvRecoveryGramian_mulVec`,
  `Papers.arxiv_2512_18984.posSemidef_ltvRecoveryGramian`,
  `Papers.arxiv_2512_18984.posDef_ltvRecoveryGramian_iff`.
* `Papers.arxiv_2512_18984.ltvStateTrajectory`,
  `Papers.arxiv_2512_18984.ltvStateTrajectory_eq_propagator_apply`,
  `Papers.arxiv_2512_18984.continuousOn_ltvStateTrajectory`,
  `Papers.arxiv_2512_18984.hasDerivAt_ltvStateTrajectory_of_continuousAt`,
  `Papers.arxiv_2512_18984.ltv_duhamel_terminal_eq`,
  `Papers.arxiv_2512_18984.ltv_steering_integral_eq_neg_iff`.

## Source correspondence

* `sections/experimental_results.tex`, §5.7 (`eq:error_plus`, `eq:ltv_error_recovery`,
  `eq:stm_def`, `eq:gramian_continuous_recovery`, `eq:recovery_bc`), `arXiv:2512.18984v1`.

## Formalization Notes

* Under the forward state-transition matrix convention `(d/dt) Φ(t, s) = A_t Φ(t, s)`,
  `Φ(s, s) = I` (`eq:stm_def`), variation of constants requires the backward propagator
  `Φ(τ₂, t) = Φ(t, τ₂)⁻¹` inside the continuous controllability Gramian rather than the forward
  propagator `Φ(t, τ₂)` printed in `eq:gramian_continuous_recovery`. Here `ltvRecoveryGramian`
  formalizes the repaired backward/adjoint Gramian; the forward-Gramian counterexample is proved
  in `MinimumEnergyRecovery.lean` (see `README.md#formalization-notes`, §6).
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology intervalIntegral

namespace Papers.arxiv_2512_18984

section LTVRecoveryGramian

open scoped Matrix.Norms.L2Operator

/-- Matrix representation of a continuous linear map `(Fin m → ℝ) →L[ℝ] (Fin n → ℝ)`. -/
noncomputable def clmToMatrix {m n : ℕ} (L : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :
    Matrix (Fin n) (Fin m) ℝ := LinearMap.toMatrix' L.toLinearMap

/-- Definitional characterization of `clmToMatrix`. -/
theorem clmToMatrix_def {m n : ℕ} (L : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :
    clmToMatrix L = LinearMap.toMatrix' L.toLinearMap := by rfl

/-- Applying `clmToMatrix L` via `Matrix.mulVec` recovers `L x`. -/
@[simp, grind =]
theorem clmToMatrix_mulVec {m n : ℕ} (L : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) (x : Fin m → ℝ) :
    clmToMatrix L *ᵥ x = L x := by
  change (LinearMap.toMatrix' L.toLinearMap).toLin' x = L.toLinearMap x
  rw [Matrix.toLin'_toMatrix']

/-- Matrix multiplication compatibility of `clmToMatrix` with `ContinuousLinearMap.comp`. -/
@[simp]
theorem clmToMatrix_comp {k m n : ℕ} (L₁ : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (L₂ : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) :
    clmToMatrix (L₁.comp L₂) = clmToMatrix L₁ * clmToMatrix L₂ := by
  simp [clmToMatrix, ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix'_comp]

/-- Algebra-multiplication compatibility of `clmToMatrix` on endomorphisms. -/
@[simp]
theorem clmToMatrix_mul {n : ℕ} (L₁ L₂ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    clmToMatrix (L₁ * L₂) = clmToMatrix L₁ * clmToMatrix L₂ := clmToMatrix_comp L₁ L₂

/-- Identity compatibility of `clmToMatrix`. -/
@[simp]
theorem clmToMatrix_id {n : ℕ} :
    clmToMatrix (ContinuousLinearMap.id ℝ (Fin n → ℝ)) = 1 := by simp [clmToMatrix]

/-- Round-trip of `Matrix.mulVecLin.toContinuousLinearMap` under `clmToMatrix`. -/
@[simp]
theorem clmToMatrix_mulVecLin {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    clmToMatrix M.mulVecLin.toContinuousLinearMap = M := by
  ext i j; simp [clmToMatrix, LinearMap.toMatrix'_apply]

/-- Continuity of `clmToMatrix`. -/
theorem continuous_clmToMatrix {m n : ℕ} :
    Continuous (clmToMatrix : ((Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) → Matrix (Fin n) (Fin m) ℝ) :=
  ({ toFun := clmToMatrix
     map_add' := fun _ _ ↦ by ext i j; simp [clmToMatrix, LinearMap.toMatrix'_apply]
     map_smul' := fun _ _ ↦ by ext i j; simp [clmToMatrix, LinearMap.toMatrix'_apply] } :
    ((Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ).continuous_of_finiteDimensional

/-- Operator-norm bound on `clmToMatrix L` in terms of `‖L‖`. -/
theorem norm_clmToMatrix_le {m n : ℕ} (L : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :
    ‖clmToMatrix L‖ ≤ (Fintype.card (Fin n) : ℝ) * ‖L‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hx : ‖x.ofLp‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j ↦ PiLp.norm_apply_le x j
  have hmap : ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
      (clmToMatrix L) x = (EuclideanSpace.equiv (Fin n) ℝ).symm (L x.ofLp) := by
    ext i; exact congrFun (clmToMatrix_mulVec L x.ofLp) i
  rw [hmap, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin n, ‖L x.ofLp i‖ ^ 2 ≤ ∑ _i : Fin n, (‖L‖ * ‖x‖) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (((norm_le_pi_norm (L x.ofLp) i).trans (L.le_opNorm x.ofLp)).trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg L))) 2
  refine (Real.sqrt_le_sqrt hsum).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
  have hcard : Real.sqrt (Fintype.card (Fin n) : ℝ) ≤ (Fintype.card (Fin n) : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (Fin n)) with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ (Fintype.card (Fin n) : ℝ) := by exact_mod_cast hpos
      exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by nlinarith⟩
  calc Real.sqrt (Fintype.card (Fin n) : ℝ) * (‖L‖ * ‖x‖)
      ≤ (Fintype.card (Fin n) : ℝ) * (‖L‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (Fintype.card (Fin n) : ℝ) * ‖L‖ * ‖x‖ := by ring

/-- Matrix representation `Φ_mat(t, s)` of `ODE.l1LinearPropagator A t s` on `Fin n → ℝ`
(`eq:stm_def`). -/
noncomputable def ltvPropagatorMat {n : ℕ} (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (t s : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := clmToMatrix (ODE.l1LinearPropagator A t s)

/-- Definitional characterization of `ltvPropagatorMat`. -/
theorem ltvPropagatorMat_def {n : ℕ} (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (t s : ℝ) :
    ltvPropagatorMat A t s = clmToMatrix (ODE.l1LinearPropagator A t s) := by rfl

/-- Applying `ltvPropagatorMat A t s` via `Matrix.mulVec` matches `ODE.l1LinearPropagator`. -/
@[simp, grind =]
theorem ltvPropagatorMat_mulVec {n : ℕ} (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (t s : ℝ)
    (x : Fin n → ℝ) : ltvPropagatorMat A t s *ᵥ x = ODE.l1LinearPropagator A t s x :=
  clmToMatrix_mulVec (ODE.l1LinearPropagator A t s) x

/-- Identity at coinciding times: `Φ_mat(t, t) = 1` (`eq:stm_def`). -/
@[simp]
theorem ltvPropagatorMat_self {n : ℕ} (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (t : ℝ) :
    ltvPropagatorMat A t t = 1 := by
  rw [ltvPropagatorMat_def, ODE.l1LinearPropagator_self]; exact clmToMatrix_id

/-- Local Chapman–Kolmogorov cocycle identity for `ltvPropagatorMat` on `[a, b]`. -/
theorem ltvPropagatorMat_mul {n : ℕ} {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {a b t u s : ℝ}
    (hab : a ≤ b) (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b))
    (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) (hs : s ∈ Icc a b) :
    ltvPropagatorMat A t u * ltvPropagatorMat A u s = ltvPropagatorMat A t s := by
  rw [ltvPropagatorMat_def, ltvPropagatorMat_def, ltvPropagatorMat_def, ← clmToMatrix_mul]
  change clmToMatrix (ODE.l1LinearPropagator A t u ∘L ODE.l1LinearPropagator A u s) = _
  rw [ODE.l1LinearPropagator_comp hab hA_meas hA_norm hs hu ht]

/-- Local time-reversal inverse identity for `ltvPropagatorMat` on `[a, b]`. -/
theorem ltvPropagatorMat_mul_swap {n : ℕ} {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {a b t s : ℝ}
    (hab : a ≤ b) (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    ltvPropagatorMat A t s * ltvPropagatorMat A s t = 1 := by
  rw [ltvPropagatorMat_mul hab hA_meas hA_norm ht hs ht, ltvPropagatorMat_self]

/-- Continuity of `s ↦ ltvPropagatorMat A s₀ s` on `[a, b]` under local $L^1$ integrability. -/
theorem continuousOn_ltvPropagatorMat_right {n : ℕ} {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {a b s₀ : ℝ} (hab : a ≤ b) (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) (hs₀ : s₀ ∈ Icc a b) :
    ContinuousOn (fun s ↦ ltvPropagatorMat A s₀ s) (Icc a b) :=
  continuous_clmToMatrix.comp_continuousOn
    (continuousOn_l1LinearPropagator_right hab hA_meas hA_norm hs₀)

/-- For a constant matrix `A₀`, `ltvPropagatorMat` reduces to `NormedSpace.exp ((t - s) • A₀)`. -/
theorem ltvPropagatorMat_const {n : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    ltvPropagatorMat (fun _ ↦ A₀.mulVecLin.toContinuousLinearMap) t s =
      NormedSpace.exp ((t - s) • A₀) := by
  let ψ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    { toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext x i; simp
      map_smul' := fun _ _ ↦ by ext x i; simp }
  have hψ_pow : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ), ψ (M ^ k) = ψ M ^ k := fun M k ↦ by
    induction k with
    | zero => ext x i; simp [ψ]
    | succ k ih =>
        refine ContinuousLinearMap.ext fun x ↦ ?_
        rw [pow_succ, pow_succ, mul_apply_eq_comp, ← ih]
        simp [ψ, Matrix.mulVec_mulVec]
  have hsum : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • ((t - s) • A₀) ^ k)
      (NormedSpace.exp ((t - s) • A₀)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) ((t - s) • A₀)).congr
      fun k ↦ NormedSpace.expSeries_apply_eq ((t - s) • A₀) k).hasSum
  have hsum_exp : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • ((t - s) • ψ A₀) ^ k)
      (NormedSpace.exp ((t - s) • ψ A₀)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) ((t - s) • ψ A₀)).congr
      fun k ↦ NormedSpace.expSeries_apply_eq ((t - s) • ψ A₀) k).hasSum
  have hexp_ψ : NormedSpace.exp ((t - s) • ψ A₀) = ψ (NormedSpace.exp ((t - s) • A₀)) :=
    hsum_exp.unique ((hsum.map ψ.toAddMonoidHom ψ.continuous_of_finiteDimensional).congr_fun
      fun k ↦ by dsimp [Function.comp_def]; rw [ψ.map_smul, hψ_pow, ψ.map_smul])
  rw [ltvPropagatorMat_def, ODE.l1LinearPropagator_const]
  change clmToMatrix (NormedSpace.exp ((t - s) • ψ A₀)) = _
  rw [hexp_ψ]; exact clmToMatrix_mulVecLin (NormedSpace.exp ((t - s) • A₀))

/-- Corrected post-outage LTV backward/adjoint continuous controllability Gramian on `[τ₂, τ₂ +
Trec]` (`§5.7`): `W(τ₂, Trec) = ∫ t in τ₂..(τ₂ + Trec), Φ(τ₂, t) B(t) B(t)ᵀ Φ(τ₂, t)ᵀ dt`. -/
noncomputable def ltvRecoveryGramian {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ Trec : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ t in τ₂..(τ₂ + Trec),
    let Φ := ltvPropagatorMat A τ₂ t; let Bt := clmToMatrix (B t); Φ * Bt * Btᵀ * Φᵀ

/-- Definitional integral formula for `ltvRecoveryGramian`. -/
theorem ltvRecoveryGramian_def {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ Trec : ℝ) :
    ltvRecoveryGramian A B τ₂ Trec =
      ∫ t in τ₂..(τ₂ + Trec),
        ltvPropagatorMat A τ₂ t * clmToMatrix (B t) * (clmToMatrix (B t))ᵀ *
          (ltvPropagatorMat A τ₂ t)ᵀ := by rfl

/-- On a zero-length horizon `Trec = 0`, `ltvRecoveryGramian` vanishes. -/
@[simp, grind =]
theorem ltvRecoveryGramian_zero {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ : ℝ) : ltvRecoveryGramian A B τ₂ 0 = 0 := by simp [ltvRecoveryGramian]

private noncomputable def matrixTransposeLI (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗᵢ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap
  norm_map' M := by
    change ‖Mᵀ‖ = ‖M‖
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

/-- Transposing `ltvRecoveryGramian` leaves it unchanged unconditionally. -/
@[simp]
theorem transpose_ltvRecoveryGramian {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ Trec : ℝ) :
    (ltvRecoveryGramian A B τ₂ Trec)ᵀ = ltvRecoveryGramian A B τ₂ Trec := by
  change matrixTransposeLI n (ltvRecoveryGramian A B τ₂ Trec) = _
  rw [ltvRecoveryGramian_def, ← (matrixTransposeLI n).intervalIntegral_comp_comm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change (ltvPropagatorMat A τ₂ t * clmToMatrix (B t) * (clmToMatrix (B t))ᵀ *
    (ltvPropagatorMat A τ₂ t)ᵀ)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc]

/-- The corrected LTV continuous recovery Gramian is symmetric (`§5.7`). -/
theorem isSymm_ltvRecoveryGramian {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ Trec : ℝ) : (ltvRecoveryGramian A B τ₂ Trec).IsSymm :=
  transpose_ltvRecoveryGramian A B τ₂ Trec

/-- LTI bridge: for constant `(A₀, B₀)`, `ltvRecoveryGramian` equals
`exp(τ₂ • A₀) * Matrix.weightedControllabilityGramian A₀ B₀ (fun _ ↦ 1) τ₂ (τ₂ + Trec) *
exp(τ₂ • A₀)ᵀ`. -/
theorem ltvRecoveryGramian_const_eq_weightedControllabilityGramian {n m : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) (τ₂ Trec : ℝ) :
    ltvRecoveryGramian (fun _ ↦ A₀.mulVecLin.toContinuousLinearMap)
        (fun _ ↦ B₀.mulVecLin.toContinuousLinearMap) τ₂ Trec =
      NormedSpace.exp (τ₂ • A₀) *
        Matrix.weightedControllabilityGramian A₀ B₀ (fun _ ↦ 1) τ₂ (τ₂ + Trec) *
        (NormedSpace.exp (τ₂ • A₀))ᵀ := by
  let E : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (τ₂ • A₀)
  let conjL : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun M ↦ E * M * Eᵀ
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp }
  have hexp_cont : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • M) := fun M ↦
    (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_exp_smul_const M t).continuousAt).comp continuous_neg
  have hint_w : IntervalIntegrable (fun s : ℝ ↦ (1 : ℝ) •
      (NormedSpace.exp ((-s) • A₀) * B₀ * B₀ᵀ * NormedSpace.exp ((-s) • A₀ᵀ)))
      volume τ₂ (τ₂ + Trec) := by
    refine Continuous.intervalIntegrable ?_ τ₂ (τ₂ + Trec)
    have hmul : Continuous fun s : ℝ ↦
        NormedSpace.exp ((-s) • A₀) * (B₀ * B₀ᵀ) * NormedSpace.exp ((-s) • A₀ᵀ) :=
      continuous_mul.comp ((continuous_mul.comp ((hexp_cont A₀).prodMk continuous_const)).prodMk
        (hexp_cont A₀ᵀ))
    simpa only [one_smul, Matrix.mul_assoc] using hmul
  have hcomm := conjL.toContinuousLinearMap.intervalIntegral_comp_comm hint_w
  change ltvRecoveryGramian _ _ τ₂ Trec =
    conjL.toContinuousLinearMap
      (Matrix.weightedControllabilityGramian A₀ B₀ (fun _ ↦ 1) τ₂ (τ₂ + Trec))
  rw [Matrix.weightedControllabilityGramian_def, ← hcomm, ltvRecoveryGramian_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change _ = E * ((1 : ℝ) •
    (NormedSpace.exp ((-t) • A₀) * B₀ * B₀ᵀ * NormedSpace.exp ((-t) • A₀ᵀ))) * Eᵀ
  rw [one_smul, ltvPropagatorMat_const, clmToMatrix_mulVecLin]
  have hexp_split : NormedSpace.exp ((τ₂ - t) • A₀) = E * NormedSpace.exp ((-t) • A₀) := by
    rw [sub_eq_add_neg, add_smul]
    exact Matrix.exp_add_of_commute (τ₂ • A₀) ((-t) • A₀)
      (((Commute.refl A₀).smul_left τ₂).smul_right (-t))
  rw [hexp_split, Matrix.transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_smul]
  simp only [E, Matrix.mul_assoc]

private lemma continuous_matrix_mul_fin {a b c : ℕ} :
    Continuous (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦ p.1 * p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦
    ∑ k : Fin b, p.1 i k * p.2 k j)
  fun_prop

/-- Local interval-integrability of the LTV recovery Gramian integrand on `[τ₂, τ₂ + Trec]` under
local $L^1$ integrability of `A` and local $L^2$ integrability of `B`. -/
theorem intervalIntegrable_ltvGramianIntegrand {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hB_sq : IntegrableOn (fun τ ↦ ‖B τ‖ ^ 2) (Icc τ₂ (τ₂ + Trec))) :
    IntervalIntegrable (fun t : ℝ ↦
      ltvPropagatorMat A τ₂ t * clmToMatrix (B t) * (clmToMatrix (B t))ᵀ *
        (ltvPropagatorMat A τ₂ t)ᵀ) volume τ₂ (τ₂ + Trec) := by
  have hle : τ₂ ≤ τ₂ + Trec := by linarith
  have hΦ_cont := continuousOn_ltvPropagatorMat_right hle hA_meas hA_norm (left_mem_Icc.mpr hle)
  obtain ⟨MΦ, hMΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ_cont
  let CΦ : ℝ := max MΦ 0; let Cn : ℝ := (Fintype.card (Fin n) : ℝ)
  let evB (i : Fin n) (j : Fin m) : ((Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun L ↦ clmToMatrix L i j
      map_add' := fun _ _ ↦ by simp [clmToMatrix, LinearMap.toMatrix'_apply]
      map_smul' := fun _ _ ↦ by simp [clmToMatrix, LinearMap.toMatrix'_apply] }
  let evΦ (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hB_entry : ∀ i j,
      AEStronglyMeasurable (fun t ↦ clmToMatrix (B t) i j)
        (volume.restrict (Icc τ₂ (τ₂ + Trec))) := fun i j ↦
    (evB i j).continuous_of_finiteDimensional.comp_aestronglyMeasurable hB_meas
  have hΦ_entry : ∀ i j,
      AEStronglyMeasurable (fun t ↦ ltvPropagatorMat A τ₂ t i j)
        (volume.restrict (Icc τ₂ (τ₂ + Trec))) := fun i j ↦
    ((evΦ i j).continuous_of_finiteDimensional.comp_continuousOn
      hΦ_cont).aestronglyMeasurable (μ := volume) measurableSet_Icc
  let Eij (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun p q ↦ if p = i then if q = j then 1 else 0 else 0
  have hmeas_prod : AEStronglyMeasurable (fun t : ℝ ↦
      ltvPropagatorMat A τ₂ t * clmToMatrix (B t) * (clmToMatrix (B t))ᵀ *
        (ltvPropagatorMat A τ₂ t)ᵀ) (volume.restrict (Icc τ₂ (τ₂ + Trec))) := by
    have hbasis : (fun t : ℝ ↦
        ltvPropagatorMat A τ₂ t * clmToMatrix (B t) * (clmToMatrix (B t))ᵀ *
          (ltvPropagatorMat A τ₂ t)ᵀ) =
        ∑ i : Fin n, ∑ j : Fin n, fun t : ℝ ↦
          ((ltvPropagatorMat A τ₂ t * clmToMatrix (B t) * (clmToMatrix (B t))ᵀ *
            (ltvPropagatorMat A τ₂ t)ᵀ) i j) • Eij i j := by
      ext t p q
      simp [Eij, Finset.sum_apply, Matrix.sum_apply]
    rw [hbasis]
    refine Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
        AEStronglyMeasurable.smul_const ?_ (Eij i j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun k₁ _ ↦
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k₂ _ ↦
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k₃ _ ↦
          (hΦ_entry i k₃).mul (hB_entry k₃ k₂)).mul (hB_entry k₁ k₂)).mul (hΦ_entry j k₁)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
  refine (hB_sq.const_mul (CΦ ^ 2 * Cn ^ 2)).mono' hmeas_prod ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  let Φ := ltvPropagatorMat A τ₂ t; let Bt := clmToMatrix (B t)
  have hΦt : ‖Φᵀ‖ = ‖Φ‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose Φ
  have hBtt : ‖Btᵀ‖ = ‖Bt‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose Bt
  have hnorm_prod : ‖Φ * Bt * Btᵀ * Φᵀ‖ ≤ ‖Φ‖ * ‖Bt‖ * ‖Btᵀ‖ * ‖Φᵀ‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))
  rw [hΦt, hBtt] at hnorm_prod
  have h1 : ‖Φ‖ * ‖Bt‖ ≤ CΦ * (Cn * ‖B t‖) := mul_le_mul ((hMΦ t ht).trans (le_max_left _ _))
    (norm_clmToMatrix_le (B t)) (norm_nonneg _) (le_max_right _ _)
  have hsq : ‖Φ‖ * ‖Bt‖ * ‖Bt‖ * ‖Φ‖ ≤ (CΦ * (Cn * ‖B t‖)) ^ 2 := by
    calc ‖Φ‖ * ‖Bt‖ * ‖Bt‖ * ‖Φ‖ = (‖Φ‖ * ‖Bt‖) ^ 2 := by ring
      _ ≤ (CΦ * (Cn * ‖B t‖)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  exact hnorm_prod.trans (hsq.trans_eq (by ring))

/-- Local continuity of the adjoint map `t ↦ B(t)ᵀ Φ(τ₂, t)ᵀ η` on `[τ₂, τ₂ + Trec]`. -/
theorem continuousOn_ltvAdjointMulVec {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (hB_cont : ContinuousOn B (Icc τ₂ (τ₂ + Trec))) (η : Fin n → ℝ) :
    ContinuousOn (fun t : ℝ ↦
      (clmToMatrix (B t))ᵀ *ᵥ ((ltvPropagatorMat A τ₂ t)ᵀ *ᵥ η)) (Icc τ₂ (τ₂ + Trec)) := by
  have hle : τ₂ ≤ τ₂ + Trec := by linarith
  let ev : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun M ↦ Mᵀ *ᵥ η
      map_add' := fun _ _ ↦ by rw [Matrix.transpose_add, Matrix.add_mulVec]
      map_smul' := fun _ _ ↦ by simp [Matrix.transpose_smul, Matrix.smul_mulVec] }
  have heq : (fun t : ℝ ↦ (clmToMatrix (B t))ᵀ *ᵥ ((ltvPropagatorMat A τ₂ t)ᵀ *ᵥ η)) =
      fun t : ℝ ↦ ev (ltvPropagatorMat A τ₂ t * clmToMatrix (B t)) := by
    ext t i; simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_mul,
      Matrix.mulVec_mulVec]
  rw [heq]
  have hΦ_cont := continuousOn_ltvPropagatorMat_right hle hA_meas hA_norm (left_mem_Icc.mpr hle)
  have hB_mat : ContinuousOn (fun t ↦ clmToMatrix (B t)) (Icc τ₂ (τ₂ + Trec)) :=
    (continuous_clmToMatrix (m := m) (n := n)).comp_continuousOn hB_cont
  exact ev.continuous_of_finiteDimensional.comp_continuousOn
    (continuous_matrix_mul_fin.comp_continuousOn (hΦ_cont.prodMk hB_mat))

/-- Quadratic-form integral identity (`§5.7`) under `[τ₂, τ₂ + Trec]`-local integrability:
`η ⬝ᵥ (W *ᵥ η) = ∫ t in τ₂..(τ₂ + Trec), ‖B(t)ᵀ Φ(τ₂, t)ᵀ η‖₂² dt`. -/
theorem dotProduct_ltvRecoveryGramian_mulVec {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hB_sq : IntegrableOn (fun τ ↦ ‖B τ‖ ^ 2) (Icc τ₂ (τ₂ + Trec))) (η : Fin n → ℝ) :
    η ⬝ᵥ (ltvRecoveryGramian A B τ₂ Trec *ᵥ η) =
      ∫ t in τ₂..(τ₂ + Trec),
        ((clmToMatrix (B t))ᵀ *ᵥ ((ltvPropagatorMat A τ₂ t)ᵀ *ᵥ η)) ⬝ᵥ
          ((clmToMatrix (B t))ᵀ *ᵥ ((ltvPropagatorMat A τ₂ t)ᵀ *ᵥ η)) := by
  let q : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ η ⬝ᵥ (M *ᵥ η)
      map_add' := fun _ _ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hcomm := q.toContinuousLinearMap.intervalIntegral_comp_comm
    (intervalIntegrable_ltvGramianIntegrand hT hA_meas hA_norm hB_meas hB_sq)
  change q.toContinuousLinearMap (ltvRecoveryGramian A B τ₂ Trec) = _
  rw [ltvRecoveryGramian_def, ← hcomm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change η ⬝ᵥ ((ltvPropagatorMat A τ₂ t * clmToMatrix (B t) * (clmToMatrix (B t))ᵀ *
    (ltvPropagatorMat A τ₂ t)ᵀ) *ᵥ η) = _
  rw [Matrix.mul_assoc (ltvPropagatorMat A τ₂ t * clmToMatrix (B t)) (clmToMatrix (B t))ᵀ
    (ltvPropagatorMat A τ₂ t)ᵀ, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]

/-- Positive semidefiniteness of `ltvRecoveryGramian` for `0 ≤ Trec` (`§5.7`). -/
theorem posSemidef_ltvRecoveryGramian {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hB_sq : IntegrableOn (fun τ ↦ ‖B τ‖ ^ 2) (Icc τ₂ (τ₂ + Trec))) :
    (ltvRecoveryGramian A B τ₂ Trec).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isSymm_ltvRecoveryGramian A B τ₂ Trec, fun η ↦ ?_⟩
  rw [star_trivial, dotProduct_ltvRecoveryGramian_mulVec hT hA_meas hA_norm hB_meas hB_sq η]
  exact intervalIntegral.integral_nonneg (by linarith) fun t _ ↦
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

private lemma eq_zero_on_Icc_of_integral_nonneg_eq_zero {φ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_nn : ∀ t ∈ Icc a b, 0 ≤ φ t) (hint0 : ∫ t in a..b, φ t = 0) :
    ∀ t ∈ Icc a b, φ t = 0 := by
  intro t₀ ht₀; by_contra hne
  have hpos : 0 < φ t₀ := lt_of_le_of_ne (hφ_nn t₀ ht₀) (Ne.symm hne)
  obtain ⟨δ, _, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hφ_cont t₀ ht₀).eventually (Ioi_mem_nhds hpos))
  let l : ℝ := max a (t₀ - δ); let r : ℝ := min b (t₀ + δ)
  have hlr : l < r := by
    simp only [l, r, max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have hsub : Ioo l r ⊆ Function.support φ ∩ Ioc a b := fun t ht ↦ by
    have ht_Icc : t ∈ Icc a b := ⟨(le_max_left _ _).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    have hdist : t ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right a (t₀ - δ), ht.1],
        by linarith [min_le_right b (t₀ + δ), ht.2]⟩
    exact ⟨Function.mem_support.mpr (hδ ⟨hdist, ht_Icc⟩).ne',
      ⟨(le_max_left _ _).trans_lt ht.1, ht.2.le.trans (min_le_left _ _)⟩⟩
  have h0ae : 0 ≤ᵐ[volume.restrict (uIoc a b)] φ := by
    rw [Filter.EventuallyLE, uIoc_of_le hab.le, ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht ↦ hφ_nn t (Ioc_subset_Icc_self ht)
  have hpos_int : 0 < ∫ t in a..b, φ t :=
    (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' h0ae
      (hφ_cont.intervalIntegrable_of_Icc hab.le)).mpr ⟨hab,
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlr) :
        0 < volume (Ioo l r)).trans_le (measure_mono hsub)⟩
  linarith

/-- Finite-horizon LTV controllability Gramian criterion (`§5.7`) under `[τ₂, τ₂ + Trec]`-local
continuity: for `0 < Trec`, `W.PosDef ↔ ∀ η ≠ 0, ∃ t ∈ [τ₂, τ₂ + Trec), B(t)ᵀ Φ(τ₂, t)ᵀ η ≠ 0`. -/
theorem posDef_ltvRecoveryGramian_iff {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 < Trec)
    (hA_cont : ContinuousOn A (Icc τ₂ (τ₂ + Trec)))
    (hB_cont : ContinuousOn B (Icc τ₂ (τ₂ + Trec))) :
    (ltvRecoveryGramian A B τ₂ Trec).PosDef ↔
      ∀ η : Fin n → ℝ, η ≠ 0 →
        ∃ t ∈ Ico τ₂ (τ₂ + Trec),
          (clmToMatrix (B t))ᵀ *ᵥ ((ltvPropagatorMat A τ₂ t)ᵀ *ᵥ η) ≠ 0 := by
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))) :=
    hA_cont.aestronglyMeasurable measurableSet_Icc
  have hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)) :=
    hA_cont.norm.integrableOn_Icc
  have hB_meas : AEStronglyMeasurable B (volume.restrict (Icc τ₂ (τ₂ + Trec))) :=
    hB_cont.aestronglyMeasurable measurableSet_Icc
  have hB_sq : IntegrableOn (fun τ ↦ ‖B τ‖ ^ 2) (Icc τ₂ (τ₂ + Trec)) :=
    (hB_cont.norm.pow 2).integrableOn_Icc
  let g : (Fin n → ℝ) → ℝ → ℝ := fun η t ↦
    ((clmToMatrix (B t))ᵀ *ᵥ ((ltvPropagatorMat A τ₂ t)ᵀ *ᵥ η)) ⬝ᵥ
      ((clmToMatrix (B t))ᵀ *ᵥ ((ltvPropagatorMat A τ₂ t)ᵀ *ᵥ η))
  have hg_cont : ∀ η, ContinuousOn (g η) (Icc τ₂ (τ₂ + Trec)) := fun η ↦ by
    have h1 := continuousOn_ltvAdjointMulVec hT.le hA_meas hA_norm hB_cont η
    change ContinuousOn (fun t ↦ ∑ i : Fin m, _ * _) _; fun_prop
  constructor
  · intro hW η hη
    have hpos : 0 < η ⬝ᵥ (ltvRecoveryGramian A B τ₂ Trec *ᵥ η) := by
      simpa [star_trivial] using hW.dotProduct_mulVec_pos hη
    rw [dotProduct_ltvRecoveryGramian_mulVec hT.le hA_meas hA_norm hB_meas hB_sq η] at hpos
    by_contra hall; push Not at hall
    have hg_ae : ∀ᵐ t ∂(volume.restrict (Ioc τ₂ (τ₂ + Trec))), g η t = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [mem_ae_iff.mpr (by simp [measure_singleton] :
        volume (({τ₂ + Trec} : Set ℝ)ᶜᶜ) = 0)] with t ht ht_ioc
      dsimp only [g]; rw [hall t ⟨ht_ioc.1.le, lt_of_le_of_ne ht_ioc.2 ht⟩, dotProduct_zero]
    have hint0 : ∫ t in τ₂..(τ₂ + Trec), g η t = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]; exact integral_eq_zero_of_ae hg_ae
    linarith
  · intro hcrit
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨isSymm_ltvRecoveryGramian A B τ₂ Trec, fun η hη ↦ ?_⟩
    rw [star_trivial, dotProduct_ltvRecoveryGramian_mulVec hT.le hA_meas hA_norm hB_meas hB_sq η]
    have hnn : 0 ≤ ∫ t in τ₂..(τ₂ + Trec), g η t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    refine lt_of_le_of_ne hnn fun hint0 ↦ ?_
    obtain ⟨t₀, ht₀, hne⟩ := hcrit η hη
    have h0 := eq_zero_on_Icc_of_integral_nonneg_eq_zero (by linarith) (hg_cont η)
      (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) hint0.symm t₀
      (Ico_subset_Icc_self ht₀)
    exact hne (dotProduct_self_eq_zero.mp h0)

end LTVRecoveryGramian

section LTVRecoveryTrajectories

/-- Explicit Duhamel state trajectory `ξ(t) = Φ(t, τ₂) ξ⁺ + ∫ s in τ₂..t, Φ(t, s) B(s) u(s) ds`
for the LTV error-recovery dynamics (`eq:ltv_error_recovery`). -/
noncomputable def ltvStateTrajectory {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ : ℝ) (ξPlus : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) : Fin n → ℝ :=
  ODE.l1LinearPropagator A t τ₂ ξPlus +
    ∫ s in τ₂..t, ODE.l1LinearPropagator A t s (B s (u s))

/-- Definitional formula for `ltvStateTrajectory`. -/
theorem ltvStateTrajectory_def {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ : ℝ) (ξPlus : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) :
    ltvStateTrajectory A B τ₂ ξPlus u t =
      ODE.l1LinearPropagator A t τ₂ ξPlus +
        ∫ s in τ₂..t, ODE.l1LinearPropagator A t s (B s (u s)) := by rfl

/-- Initial value of `ltvStateTrajectory` at `t = τ₂` (`eq:recovery_bc`). -/
@[simp, grind =]
theorem ltvStateTrajectory_init {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ : ℝ) (ξPlus : Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    ltvStateTrajectory A B τ₂ ξPlus u τ₂ = ξPlus := by simp [ltvStateTrajectory_def]

/-- Local interval-integrability of `s ↦ Φ(τ₂, s) B(s) u(s)` on `[τ₂, τ₂ + Trec]` whenever
`s ↦ B(s) u(s)` is interval-integrable and `A` is locally $L^1$. -/
theorem intervalIntegrable_propagator_apply_of_int {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec))) {u : ℝ → Fin m → ℝ}
    (hBu_int : IntervalIntegrable (fun s ↦ B s (u s)) volume τ₂ (τ₂ + Trec)) :
    IntervalIntegrable (fun s ↦ ODE.l1LinearPropagator A τ₂ s (B s (u s)))
      volume τ₂ (τ₂ + Trec) := by
  have hle : τ₂ ≤ τ₂ + Trec := by linarith
  have hU_cont := continuousOn_l1LinearPropagator_right hle hA_meas hA_norm (left_mem_Icc.mpr hle)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle] at hBu_int ⊢
  refine (hBu_int.norm.const_mul (max M 0)).mono' ?_ ?_
  · exact Continuous.comp_aestronglyMeasurable
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fin n → ℝ) (F := Fin n → ℝ)).continuous
      ((hU_cont.aestronglyMeasurable measurableSet_Icc).prodMk hBu_int.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ((ODE.l1LinearPropagator A τ₂ s).le_opNorm (B s (u s))).trans
      (mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _))

/-- Factored Duhamel formula `ξ(t) = Φ(t, τ₂) (ξ⁺ + ∫ s in τ₂..t, Φ(τ₂, s) B(s) u(s) ds)` on
`[τ₂, τ₂ + Trec]`. -/
theorem ltvStateTrajectory_eq_propagator_apply {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec))) (ξPlus : Fin n → ℝ)
    {u : ℝ → Fin m → ℝ} (hBu_int : IntervalIntegrable (fun s ↦ B s (u s)) volume τ₂ (τ₂ + Trec))
    {t : ℝ} (ht : t ∈ Icc τ₂ (τ₂ + Trec)) :
    ltvStateTrajectory A B τ₂ ξPlus u t =
      ODE.l1LinearPropagator A t τ₂
        (ξPlus + ∫ s in τ₂..t, ODE.l1LinearPropagator A τ₂ s (B s (u s))) := by
  have hle : τ₂ ≤ τ₂ + Trec := by linarith
  have hτ₂ : τ₂ ∈ Icc τ₂ (τ₂ + Trec) := left_mem_Icc.mpr hle
  have hint := intervalIntegrable_propagator_apply_of_int hT hA_meas hA_norm hBu_int
  have hcomm := (ODE.l1LinearPropagator A t τ₂).intervalIntegral_comp_comm
    (hint.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hle]; exact Icc_subset_Icc_right ht.2))
  rw [ltvStateTrajectory_def, map_add, ← hcomm]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  change ODE.l1LinearPropagator A t s (B s (u s)) =
    (ODE.l1LinearPropagator A t τ₂ ∘L ODE.l1LinearPropagator A τ₂ s) (B s (u s))
  rw [ODE.l1LinearPropagator_comp hle hA_meas hA_norm ⟨hs.1, hs.2.trans ht.2⟩ hτ₂ ht]

/-- Continuity of `ltvStateTrajectory` on `[τ₂, τ₂ + Trec]` under local $L^1$ bounds. -/
theorem continuousOn_ltvStateTrajectory {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec))) (ξPlus : Fin n → ℝ)
    {u : ℝ → Fin m → ℝ}
    (hBu_int : IntervalIntegrable (fun s ↦ B s (u s)) volume τ₂ (τ₂ + Trec)) :
    ContinuousOn (ltvStateTrajectory A B τ₂ ξPlus u) (Icc τ₂ (τ₂ + Trec)) := by
  have hle : τ₂ ≤ τ₂ + Trec := by linarith
  have hτ₂ : τ₂ ∈ Icc τ₂ (τ₂ + Trec) := left_mem_Icc.mpr hle
  have hΦ_cont : ContinuousOn (fun t ↦ ODE.l1LinearPropagator A t τ₂) (Icc τ₂ (τ₂ + Trec)) :=
    (ODE.absolutelyContinuousOnInterval_l1LinearPropagator
      hle hA_meas hA_norm hτ₂).continuousOn.mono (by rw [uIcc_of_le hle])
  have hprim : ContinuousOn (fun t ↦ ∫ s in τ₂..t, ODE.l1LinearPropagator A τ₂ s (B s (u s)))
      (Icc τ₂ (τ₂ + Trec)) := by
    have hp := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_propagator_apply_of_int hT hA_meas hA_norm hBu_int)
      (uIcc_of_le hle ▸ hτ₂)
    rwa [uIcc_of_le hle] at hp
  exact (hΦ_cont.clm_apply (continuousOn_const.add hprim)).congr fun t ht ↦
    ltvStateTrajectory_eq_propagator_apply hT hA_meas hA_norm ξPlus hBu_int ht

/-- Differentiability of `ltvStateTrajectory` at any interior continuity point of `A`, `B`, `u`. -/
theorem hasDerivAt_ltvStateTrajectory_of_continuousAt {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec))) (ξPlus : Fin n → ℝ)
    {u : ℝ → Fin m → ℝ} (hBu_int : IntervalIntegrable (fun s ↦ B s (u s)) volume τ₂ (τ₂ + Trec))
    {t : ℝ} (ht : t ∈ Ioo τ₂ (τ₂ + Trec))
    (hA_at : ContinuousAt A t) (hB_at : ContinuousAt B t) (hu_at : ContinuousAt u t) :
    HasDerivAt (ltvStateTrajectory A B τ₂ ξPlus u)
      (A t (ltvStateTrajectory A B τ₂ ξPlus u t) + B t (u t)) t := by
  have hle : τ₂ ≤ τ₂ + Trec := by linarith
  have hτ₂ : τ₂ ∈ Icc τ₂ (τ₂ + Trec) := left_mem_Icc.mpr hle
  have ht_icc : t ∈ Icc τ₂ (τ₂ + Trec) := Ioo_subset_Icc_self ht
  let U : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun r ↦ ODE.l1LinearPropagator A r τ₂
  let Uinv : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun r ↦ ODE.l1LinearPropagator A τ₂ r
  let z : ℝ → Fin n → ℝ := fun r ↦ ξPlus + ∫ s in τ₂..r, Uinv s (B s (u s))
  have hint := intervalIntegrable_propagator_apply_of_int hT hA_meas hA_norm hBu_int
  have hz_deriv : HasDerivAt z (Uinv t (B t (u t))) t :=
    (intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set
        (by rw [uIcc_of_le ht.1.le, uIcc_of_le hle]; exact Icc_subset_Icc_right ht.2.le))
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hint).aestronglyMeasurable
        (Icc_mem_nhds ht.1 ht.2))
      (((continuousOn_l1LinearPropagator_right hle hA_meas hA_norm hτ₂).continuousAt
        (Icc_mem_nhds ht.1 ht.2)).clm_apply (hB_at.clm_apply hu_at))).const_add ξPlus
  have hU_int : ∀ r ∈ Icc τ₂ (τ₂ + Trec), U r = 1 + ∫ τ in τ₂..r, A τ ∘L U τ := by
    rw [← uIcc_of_le hle]
    exact ODE.l1LinearPropagator_eq_one_add_intervalIntegral
      (by rwa [uIcc_of_le hle]) (by rwa [uIcc_of_le hle])
  have hU_cont : ContinuousOn U (Icc τ₂ (τ₂ + Trec)) :=
    (ODE.absolutelyContinuousOnInterval_l1LinearPropagator
      hle hA_meas hA_norm hτ₂).continuousOn.mono (by rw [uIcc_of_le hle])
  obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
  have hcomp_cont : Continuous (fun p : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ×
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ↦ p.1 ∘L p.2) :=
    (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := Fin n → ℝ) (F := Fin n → ℝ)
      (G := Fin n → ℝ)).continuous
  have hAU_icc : IntegrableOn (fun τ ↦ A τ ∘L U τ) (Icc τ₂ (τ₂ + Trec)) := by
    refine (hA_norm.const_mul (max MA 0)).mono'
      (hcomp_cont.comp_aestronglyMeasurable
        (hA_meas.prodMk (hU_cont.aestronglyMeasurable measurableSet_Icc))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    calc ‖A τ ∘L U τ‖ ≤ ‖A τ‖ * ‖U τ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ max MA 0 * ‖A τ‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right ((hMA τ hτ).trans (le_max_left MA 0)) (norm_nonneg _)
  have hU_deriv : HasDerivAt U (A t ∘L U t) t := by
    have hd := (intervalIntegral.integral_hasDerivAt_right
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hAU_icc).mono_set
        (by rw [uIcc_of_le ht.1.le, uIcc_of_le hle]; exact Icc_subset_Icc_right ht.2.le))
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hAU_icc.aestronglyMeasurable
        (Icc_mem_nhds ht.1 ht.2))
      ((hcomp_cont.tendsto (A t, U t)).comp
        (hA_at.prodMk (hU_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))))).const_add
      (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr; exact hU_int r hr
  have hswap : U t (Uinv t (B t (u t))) = B t (u t) := by
    change (ODE.l1LinearPropagator A t τ₂ ∘L ODE.l1LinearPropagator A τ₂ t) (B t (u t)) = _
    rw [ODE.l1LinearPropagator_comp hle hA_meas hA_norm ht_icc hτ₂ ht_icc,
      ODE.l1LinearPropagator_self, one_apply_eq_self]
  refine ((hU_deriv.clm_apply hz_deriv).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    exact ltvStateTrajectory_eq_propagator_apply hT hA_meas hA_norm ξPlus hBu_int hr
  · rw [ContinuousLinearMap.comp_apply,
      ← ltvStateTrajectory_eq_propagator_apply hT hA_meas hA_norm ξPlus hBu_int ht_icc, hswap]

/-- Two-time Duhamel terminal representation on `[τ₂, τ₂ + Trec]` (`§5.7`) for trajectories
differentiable off a finite breakpoint set `F : Finset ℝ`. -/
theorem ltv_duhamel_terminal_eq {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    {ξPlus : Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hBu_int : IntervalIntegrable (fun s ↦ B s (u s)) volume τ₂ (τ₂ + Trec))
    {ξ : ℝ → Fin n → ℝ} (hξ_init : ξ τ₂ = ξPlus)
    (hξ_cont : ContinuousOn ξ (Icc τ₂ (τ₂ + Trec))) {F : Finset ℝ}
    (hξ_deriv : ∀ t ∈ Ioo τ₂ (τ₂ + Trec) \ (F : Set ℝ),
      HasDerivAt ξ (A t (ξ t) + B t (u t)) t) :
    ξ (τ₂ + Trec) =
      ODE.l1LinearPropagator A (τ₂ + Trec) τ₂
        (ξPlus + ∫ s in τ₂..(τ₂ + Trec), ODE.l1LinearPropagator A τ₂ s (B s (u s))) := by
  have hle : τ₂ ≤ τ₂ + Trec := by linarith
  have hduh := duhamel_eq_on_Icc_init hle hA_meas hA_norm hBu_int hξ_cont hξ_deriv
    (right_mem_Icc.mpr hle)
  rw [hξ_init] at hduh
  have htraj_eq : ODE.l1LinearPropagator A (τ₂ + Trec) τ₂ ξPlus +
      ∫ s in τ₂..(τ₂ + Trec), ODE.l1LinearPropagator A (τ₂ + Trec) s (B s (u s)) =
      ltvStateTrajectory A B τ₂ ξPlus u (τ₂ + Trec) := rfl
  rw [hduh, htraj_eq]
  exact ltvStateTrajectory_eq_propagator_apply hT hA_meas hA_norm ξPlus hBu_int
    (right_mem_Icc.mpr hle)

/-- Characterization of zero terminal state `ξ(τ₂ + Trec) = 0` (`eq:recovery_bc`) for trajectories
differentiable off a finite breakpoint set `F : Finset ℝ`. -/
theorem ltv_steering_integral_eq_neg_iff {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    {ξPlus : Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hBu_int : IntervalIntegrable (fun s ↦ B s (u s)) volume τ₂ (τ₂ + Trec))
    {ξ : ℝ → Fin n → ℝ} (hξ_init : ξ τ₂ = ξPlus)
    (hξ_cont : ContinuousOn ξ (Icc τ₂ (τ₂ + Trec))) {F : Finset ℝ}
    (hξ_deriv : ∀ t ∈ Ioo τ₂ (τ₂ + Trec) \ (F : Set ℝ),
      HasDerivAt ξ (A t (ξ t) + B t (u t)) t) :
    ξ (τ₂ + Trec) = 0 ↔
      ∫ s in τ₂..(τ₂ + Trec), ODE.l1LinearPropagator A τ₂ s (B s (u s)) = -ξPlus := by
  have hle : τ₂ ≤ τ₂ + Trec := by linarith
  rw [ltv_duhamel_terminal_eq hT hA_meas hA_norm hBu_int hξ_init hξ_cont hξ_deriv]
  let I : Fin n → ℝ := ∫ s in τ₂..(τ₂ + Trec), ODE.l1LinearPropagator A τ₂ s (B s (u s))
  constructor
  · intro h0
    have hinv := congrArg (fun z ↦ ODE.l1LinearPropagator A τ₂ (τ₂ + Trec) z) h0
    change (ODE.l1LinearPropagator A τ₂ (τ₂ + Trec) ∘L
      ODE.l1LinearPropagator A (τ₂ + Trec) τ₂) (ξPlus + I) =
      ODE.l1LinearPropagator A τ₂ (τ₂ + Trec) 0 at hinv
    rw [map_zero,
      ODE.l1LinearPropagator_comp_swap (by rwa [uIcc_of_le hle]) (by rwa [uIcc_of_le hle]),
      one_apply_eq_self] at hinv
    exact eq_neg_of_add_eq_zero_right hinv
  · intro hI
    change ODE.l1LinearPropagator A (τ₂ + Trec) τ₂ (ξPlus + I) = 0
    dsimp only [I]; rw [hI, add_neg_cancel, map_zero]

end LTVRecoveryTrajectories

end Papers.arxiv_2512_18984
