module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asmaa Eldesoukey, Mahmoud Abdelgalil,
   Tryphon T. Georgiou, "Collective steering: Tracer-informed dynamics", arXiv:2505.01975,
   https://arxiv.org/abs/2505.01975. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01975.TracerTrajectories

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2505_01975.Variational
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Pontryagin Necessary Conditions for Tracer-Trajectory Collective Steering

This module formalizes Proposition 5 (`\eqref{eq:neccPhi2}`, `\eqref{eq:Rt-mat}`,
`\eqref{eq:neccP2}`, `\eqref{eq:Bmatrix}`, `\eqref{eq:surfnecc2}`) of Eldesoukey, Abdelgalil,
and Georgiou, *Collective steering: Tracer-informed dynamics* (`arXiv:2505.01975`), establishing
$C^1$ regularity of the optimal state transition $\Phi^\star$ and costate $P^\star$, continuity
of the reduced null-space control $R^\star$, the closed-form Pontryagin feedback law
$R_t^\star = -(M_t B_t + P_t^\star (\Phi_t^\star)^\top) N_t^\top (N_t B_t N_t^\top)^{-1}$ with
$B_t = \Phi_t^\star S_0 (\Phi_t^\star)^\top + \varepsilon I$, the nonhomogeneous costate ODE
$\dot{P}_t^\star = -(K_t^\star)^\top (K_t^\star \Phi_t^\star S_0 + P_t^\star)$, and terminal
transversality $P_1^\star \perp T_{\Phi_1^\star}\mathcal{S}$ for Problem $3'$ and Problem 3. All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.01975».problem3WeightMatrix`,
  `Papers.«arxiv-2505.01975».posDef_problem3WeightMatrix`,
  `Papers.«arxiv-2505.01975».continuousOn_problem3WeightMatrix`:
  the regularized covariance weight matrix $B_t = \Phi_t S_0 \Phi_t^\top + \varepsilon I$ and
  its positive definiteness and continuity.
* `Papers.«arxiv-2505.01975».problem3OptimalControl`,
  `Papers.«arxiv-2505.01975».continuousOn_problem3OptimalControl`:
  the closed-form Pontryagin reduced null-space control $R_t^\star$ and its continuity.
* `Papers.«arxiv-2505.01975».necessary_conditions_problem3Prime`,
  `Papers.«arxiv-2505.01975».necessary_conditions_problem3`:
  Pontryagin two-point boundary-value necessary conditions and $C^1$ regularity for Problem $3'$
  and Problem 3.

## Source correspondence

* Section III.B (`\label{sec:problem 2}`, lines 527–546 of `main.tex`), Proposition 5
  (`\eqref{eq:neccPhi2}`, `\eqref{eq:Rt-mat}`, `\eqref{eq:neccP2}`, `\eqref{eq:Bmatrix}`,
  `\eqref{eq:surfnecc2}`): `problem3WeightMatrix`, `problem3OptimalControl`,
  `necessary_conditions_problem3Prime`, `necessary_conditions_problem3`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder NNReal
  Papers.arxiv_2505_01975.Frobenius RealInnerProductSpace Topology

namespace Papers.arxiv_2505_01975

/-! ### Weight Matrix and Optimal Null-Space Control Definitions -/

section WeightAndControl

/-- Regularized state covariance weight matrix $B_t := \Phi_t S_0 \Phi_t^\top + \varepsilon I$
appearing in the Pontryagin optimal null-space control of Problem 3 and Problem $3'$. -/
noncomputable def problem3WeightMatrix {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Φ t * S₀ * (Φ t)ᵀ + ε • 1

/-- Definitional unfolding of `problem3WeightMatrix`. -/
theorem problem3WeightMatrix_def {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    problem3WeightMatrix S₀ ε Φ t = Φ t * S₀ * (Φ t)ᵀ + ε • 1 := rfl

@[simp, grind =]
theorem problem3WeightMatrix_apply {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    problem3WeightMatrix S₀ ε Φ t = Φ t * S₀ * (Φ t)ᵀ + ε • 1 := rfl

/-- For any positive-semidefinite $S_0$ and $\varepsilon > 0$, the regularized weight matrix
$B_t = \Phi_t S_0 \Phi_t^\top + \varepsilon I$ is symmetric positive definite at every `t`. -/
theorem posDef_problem3WeightMatrix {n : ℕ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosSemidef) {ε : ℝ} (hε : 0 < ε) (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (problem3WeightMatrix S₀ ε Φ t).PosDef := by
  rw [problem3WeightMatrix_apply, Matrix.posDef_iff_dotProduct_mulVec]
  have hS₀_symm : S₀ᵀ = S₀ := (Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian).eq
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one, hS₀_symm, Matrix.mul_assoc]
  · have h1 : (Φ t * S₀ * (Φ t)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS₀.mul_mul_conjTranspose_same (Φ t)
    have hnn : 0 ≤ star x ⬝ᵥ (Φ t * S₀ * (Φ t)ᵀ) *ᵥ x := by
      simpa using h1.re_dotProduct_nonneg x
    have hpos : 0 < star x ⬝ᵥ ((ε • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) := by
      simpa using ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hε).dotProduct_mulVec_pos hx
    rw [Matrix.add_mulVec, dotProduct_add]
    linarith

/-- Continuity of `problem3WeightMatrix S₀ ε Φ` on `[0, 1]` whenever `Φ` is continuous on
`[0, 1]`. -/
theorem continuousOn_problem3WeightMatrix {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hΦ : ContinuousOn Φ (Icc (0 : ℝ) 1)) :
    ContinuousOn (problem3WeightMatrix S₀ ε Φ) (Icc (0 : ℝ) 1) :=
  (continuousOn_matrix_mul (continuousOn_matrix_mul hΦ continuousOn_const)
    ((matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.comp_continuousOn hΦ)).add
    continuousOn_const

/-- Optimal reduced null-space feedback control
$R_t = -(M_t B_t + P_t \Phi_t^\top) N_t^\top (N_t B_t N_t^\top)^{-1}$
with $B_t = \Phi_t S_0 \Phi_t^\top + \varepsilon I$, $M_t = \dot{Y}_t (Y_t^\top Y_t)^{-1} Y_t^\top$,
and $N_t = N_0 \Psi_t^{-1}$. -/
noncomputable def problem3OptimalControl {n m : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) (ε : ℝ)
    (Φ P : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin (n - m)) ℝ :=
  -(tracerProjGain Y t * problem3WeightMatrix S₀ ε Φ t + P t * (Φ t)ᵀ) *
    (nullSpaceCurve Y N₀ t)ᵀ *
    (nullSpaceCurve Y N₀ t * problem3WeightMatrix S₀ ε Φ t * (nullSpaceCurve Y N₀ t)ᵀ)⁻¹

/-- Definitional unfolding of `problem3OptimalControl`. -/
theorem problem3OptimalControl_def {n m : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) (ε : ℝ)
    (Φ P : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    problem3OptimalControl S₀ Y N₀ ε Φ P t =
      -(tracerProjGain Y t * problem3WeightMatrix S₀ ε Φ t + P t * (Φ t)ᵀ) *
        (nullSpaceCurve Y N₀ t)ᵀ *
        (nullSpaceCurve Y N₀ t * problem3WeightMatrix S₀ ε Φ t * (nullSpaceCurve Y N₀ t)ᵀ)⁻¹ := rfl

@[simp, grind =]
theorem problem3OptimalControl_apply {n m : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) (ε : ℝ)
    (Φ P : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    problem3OptimalControl S₀ Y N₀ ε Φ P t =
      -(tracerProjGain Y t * problem3WeightMatrix S₀ ε Φ t + P t * (Φ t)ᵀ) *
        (nullSpaceCurve Y N₀ t)ᵀ *
        (nullSpaceCurve Y N₀ t * problem3WeightMatrix S₀ ε Φ t * (nullSpaceCurve Y N₀ t)ᵀ)⁻¹ := rfl

/-- Continuity of `problem3OptimalControl S₀ Y N₀ ε Φ P` on `[0, 1]` whenever `Y` is `C¹` of full
column rank, `N₀` is an initial null-space basis, $S_0 \succeq 0$, $\varepsilon > 0$, and `Φ, P`
are continuous on `[0, 1]`. -/
theorem continuousOn_problem3OptimalControl {n m : ℕ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosSemidef) {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hY_c1 : IsC1Curve Y) (hY_rk : IsFullColumnRankCurve Y)
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} (hN₀ : IsInitialNullBasis (Y 0) N₀)
    {ε : ℝ} (hε : 0 < ε) {Φ P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hΦ : ContinuousOn Φ (Icc (0 : ℝ) 1)) (hP : ContinuousOn P (Icc (0 : ℝ) 1)) :
    ContinuousOn (problem3OptimalControl S₀ Y N₀ ε Φ P) (Icc (0 : ℝ) 1) := by
  have hM := continuousOn_tracerProjGain hY_c1 hY_rk
  have hB := continuousOn_problem3WeightMatrix S₀ ε hΦ
  have hN := continuousOn_nullSpaceCurve Y N₀
  have hNt : ContinuousOn (fun t ↦ (nullSpaceCurve Y N₀ t)ᵀ) (Icc (0 : ℝ) 1) :=
    (matrixTransposeCLM (p := Fin (n - m)) (q := Fin n)).continuous.comp_continuousOn hN
  have hΦt : ContinuousOn (fun t ↦ (Φ t)ᵀ) (Icc (0 : ℝ) 1) :=
    (matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.comp_continuousOn hΦ
  have hnum : ContinuousOn
      (fun t ↦ -(tracerProjGain Y t * problem3WeightMatrix S₀ ε Φ t + P t * (Φ t)ᵀ))
      (Icc (0 : ℝ) 1) :=
    ((continuousOn_matrix_mul hM hB).add (continuousOn_matrix_mul hP hΦt)).neg
  have hgram : ContinuousOn
      (fun t ↦ nullSpaceCurve Y N₀ t * problem3WeightMatrix S₀ ε Φ t * (nullSpaceCurve Y N₀ t)ᵀ)
      (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_mul (continuousOn_matrix_mul hN hB) hNt
  have hinv : ContinuousOn
      (fun t ↦ (nullSpaceCurve Y N₀ t * problem3WeightMatrix S₀ ε Φ t *
        (nullSpaceCurve Y N₀ t)ᵀ)⁻¹)
      (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_inv hgram fun t ht ↦
      (posDef_nullSpaceCurve_conj hN₀ (posDef_problem3WeightMatrix hS₀ hε Φ t) ht).isUnit
  exact continuousOn_matrix_mul (continuousOn_matrix_mul hnum hNt) hinv

end WeightAndControl

/-! ### Variational Submersion and Stationarity on the Terminal Tangent Subspace -/

section VariationalHelpers

private lemma integral_Icc_eq_intervalIntegral_tr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ t in Icc a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private theorem finiteDimensional_matrix_tr (p q : ℕ) :
    FiniteDimensional ℝ (Matrix (Fin p) (Fin q) ℝ) :=
  inferInstance

private def reducedSymSubmodule {n : ℕ} (P₀ : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {H | Hᵀ = H ∧ P₀ * H * P₀ = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    refine ⟨by rw [Matrix.transpose_add, hA.1, hB.1], ?_⟩
    calc P₀ * (A + B) * P₀
      _ = P₀ * A * P₀ + P₀ * B * P₀ := by simp [Matrix.mul_add, Matrix.add_mul]
      _ = 0 := by rw [hA.2, hB.2, add_zero]
  smul_mem' c {A} hA := by
    refine ⟨by rw [Matrix.transpose_smul, hA.1], ?_⟩
    calc P₀ * (c • A) * P₀
      _ = c • (P₀ * A * P₀) := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = 0 := by rw [hA.2, smul_zero]

private noncomputable def reducedSymProjCLM {n : ℕ} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    (hP₀_symm : P₀ᵀ = P₀) (hP₀_idem : P₀ * P₀ = P₀) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] reducedSymSubmodule P₀ := by
  have : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℝ) := finiteDimensional_matrix_tr n n
  exact LinearMap.toContinuousLinearMap
    { toFun := fun M ↦
        ⟨(1 / 2 : ℝ) • ((M + Mᵀ) - P₀ * (M + Mᵀ) * P₀), by
          refine ⟨?_, ?_⟩
          · show ((1 / 2 : ℝ) • ((M + Mᵀ) - P₀ * (M + Mᵀ) * P₀))ᵀ =
              (1 / 2 : ℝ) • ((M + Mᵀ) - P₀ * (M + Mᵀ) * P₀)
            simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_add,
              Matrix.transpose_transpose, Matrix.transpose_mul, hP₀_symm, Matrix.mul_assoc]
            congr 1
            abel_nf
          · show P₀ * ((1 / 2 : ℝ) • ((M + Mᵀ) - P₀ * (M + Mᵀ) * P₀)) * P₀ = 0
            calc P₀ * ((1 / 2 : ℝ) • ((M + Mᵀ) - P₀ * (M + Mᵀ) * P₀)) * P₀
              _ = (1 / 2 : ℝ) • (P₀ * (M + Mᵀ) * P₀ - (P₀ * P₀) * (M + Mᵀ) * (P₀ * P₀)) := by
                  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
                    Matrix.mul_assoc]
              _ = 0 := by rw [hP₀_idem, sub_self, smul_zero]⟩
      map_add' := fun A B ↦ by
        ext1
        rw [Submodule.coe_add]
        ext i j
        simp [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply]
        ring
      map_smul' := fun c A ↦ by
        ext1
        rw [Submodule.coe_smul]
        ext i j
        simp [Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply]
        ring }

private lemma reducedSymProjCLM_val_of_symm {n : ℕ} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    (hP₀_symm : P₀ᵀ = P₀) (hP₀_idem : P₀ * P₀ = P₀) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : Dᵀ = D) :
    (reducedSymProjCLM hP₀_symm hP₀_idem D).1 = D - P₀ * D * P₀ := by
  change (1 / 2 : ℝ) • ((D + Dᵀ) - P₀ * (D + Dᵀ) * P₀) = D - P₀ * D * P₀
  rw [hD, ← two_smul ℝ D, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul]
  norm_num

private lemma exists_orthProj_of_colSpace {n m : ℕ} (z₀ : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (P₀ P₀c : Matrix (Fin n) (Fin n) ℝ),
      P₀ᵀ = P₀ ∧ P₀ * P₀ = P₀ ∧ P₀ * z₀ = z₀ ∧
      P₀c = 1 - P₀ ∧ P₀cᵀ = P₀c ∧ P₀c * P₀c = P₀c ∧
      P₀ * P₀c = 0 ∧ P₀c * P₀ = 0 ∧ P₀ + P₀c = 1 ∧ P₀c * z₀ = 0 ∧
      (∀ U : Matrix (Fin n) (Fin n) ℝ, U * z₀ = z₀ → U * P₀ = P₀) := by
  classical
  have hz₀_apply : ∀ v : EuclideanSpace ℝ (Fin m),
      (z₀.toEuclideanLin v).ofLp = z₀ *ᵥ v.ofLp := fun v ↦ by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) z₀ v
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range z₀.toEuclideanLin
  let P₀ : Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm U.starProjection
  have hP₀_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) P₀ = U.starProjection :=
    StarAlgEquiv.apply_symm_apply _ _
  have hP₀_symm : P₀ᵀ = P₀ := by
    have hstar : star P₀ = P₀ := by
      dsimp [P₀]
      rw [← map_star, (isSelfAdjoint_starProjection U).star_eq]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hstar
  have hP₀_idem : P₀ * P₀ = P₀ := by
    dsimp [P₀]
    rw [← map_mul, U.isIdempotentElem_starProjection.eq]
  have hP₀_z₀ : P₀ * z₀ = z₀ := by
    ext i j
    let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single j 1)
    have hmem : z₀.toEuclideanLin w ∈ U := LinearMap.mem_range_self _ w
    have hfix : Matrix.toEuclideanCLM (𝕜 := ℝ) P₀ (z₀.toEuclideanLin w) =
        z₀.toEuclideanLin w := by
      rw [hP₀_clm, U.starProjection_eq_self_iff]
      exact hmem
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hfix
    rw [Matrix.ofLp_toEuclideanCLM, hz₀_apply, Matrix.mulVec_mulVec] at hcoord
    simpa only [w, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hcoord
  obtain ⟨L, hP₀_L⟩ : ∃ L : Matrix (Fin m) (Fin n) ℝ, P₀ = z₀ * L := by
    have hex : ∀ j : Fin n, ∃ u : EuclideanSpace ℝ (Fin m),
        z₀.toEuclideanLin u = U.starProjection (WithLp.toLp 2 (Pi.single j 1)) :=
      fun j ↦ U.range_starProjection.le ⟨_, rfl⟩
    choose u hu using hex
    refine ⟨Matrix.of fun k j ↦ (u j).ofLp k, Matrix.ext fun i j ↦ ?_⟩
    have hcol : Matrix.toEuclideanCLM (𝕜 := ℝ) P₀ (WithLp.toLp 2 (Pi.single j 1)) =
        z₀.toEuclideanLin (u j) := by rw [hP₀_clm, hu j]
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hcol
    rw [Matrix.ofLp_toEuclideanCLM, hz₀_apply] at hcoord
    rw [Matrix.mul_apply]
    simpa only [Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hcoord
  let P₀c : Matrix (Fin n) (Fin n) ℝ := 1 - P₀
  refine ⟨P₀, P₀c, hP₀_symm, hP₀_idem, hP₀_z₀, rfl,
    by simp [P₀c, Matrix.transpose_sub, hP₀_symm],
    by simp only [P₀c, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, hP₀_idem]; abel,
    by simp [P₀c, Matrix.mul_sub, hP₀_idem],
    by simp [P₀c, Matrix.sub_mul, hP₀_idem],
    by simp [P₀c],
    by rw [Matrix.sub_mul, Matrix.one_mul, hP₀_z₀, sub_self],
    fun M hM ↦ ?_⟩
  calc M * P₀
    _ = (M * z₀) * L := by rw [hP₀_L, Matrix.mul_assoc]
    _ = P₀ := by rw [hM, hP₀_L]

private lemma eq_one_of_proj_mul_transpose_sub_one_eq_zero {n : ℕ}
    {P₀ P₀c U : Matrix (Fin n) (Fin n) ℝ}
    (hP₀_symm : P₀ᵀ = P₀) (hP₀_idem : P₀ * P₀ = P₀) (hP₀c_symm : P₀cᵀ = P₀c)
    (hP₀c_idem : P₀c * P₀c = P₀c)
    (hP₀_P₀c : P₀ * P₀c = 0) (hP₀c_P₀ : P₀c * P₀ = 0) (hsum : P₀ + P₀c = 1)
    (hUP₀ : U * P₀ = P₀) (hunit : IsUnit (P₀ + P₀c * Uᵀ * P₀c))
    (hproj : (U * Uᵀ - 1) - P₀ * (U * Uᵀ - 1) * P₀ = 0) :
    U * Uᵀ = 1 := by
  have hU_decomp : U = P₀ + U * P₀c := by
    calc U = U * (P₀ + P₀c) := by rw [hsum, Matrix.mul_one]
      _ = P₀ + U * P₀c := by rw [Matrix.mul_add, hUP₀]
  have hUt_decomp : Uᵀ = P₀ + P₀c * Uᵀ := by
    calc Uᵀ = (P₀ + U * P₀c)ᵀ := congrArg Matrix.transpose hU_decomp
      _ = P₀ + P₀c * Uᵀ := by rw [Matrix.transpose_add, Matrix.transpose_mul, hP₀_symm, hP₀c_symm]
  have hUUt : U * Uᵀ = P₀ + U * P₀c * Uᵀ := by
    calc U * Uᵀ
      _ = (P₀ + U * P₀c) * (P₀ + P₀c * Uᵀ) := by rw [← hU_decomp, ← hUt_decomp]
      _ = (P₀ * P₀ + P₀ * (P₀c * Uᵀ)) + ((U * P₀c) * P₀ + (U * P₀c) * (P₀c * Uᵀ)) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      _ = (P₀ + (P₀ * P₀c) * Uᵀ) + (U * (P₀c * P₀) + U * ((P₀c * P₀c) * Uᵀ)) := by
          rw [hP₀_idem, Matrix.mul_assoc P₀ P₀c Uᵀ, Matrix.mul_assoc U P₀c P₀,
            Matrix.mul_assoc U P₀c (P₀c * Uᵀ), Matrix.mul_assoc P₀c P₀c Uᵀ]
      _ = P₀ + U * P₀c * Uᵀ := by
          rw [hP₀_P₀c, Matrix.zero_mul, add_zero, hP₀c_P₀, Matrix.mul_zero, zero_add,
            hP₀c_idem, Matrix.mul_assoc]
  have hblock12 : P₀ * (U * Uᵀ - 1) * P₀c = 0 := by
    have hmul := congrArg (fun X ↦ P₀ * X * P₀c) hproj
    rw [Matrix.mul_zero, Matrix.zero_mul] at hmul
    calc P₀ * (U * Uᵀ - 1) * P₀c
      _ = P₀ * (U * Uᵀ - 1) * P₀c - ((P₀ * P₀) * (U * Uᵀ - 1)) * (P₀ * P₀c) := by
          rw [hP₀_idem, hP₀_P₀c, Matrix.mul_zero, sub_zero]
      _ = P₀ * ((U * Uᵀ - 1) - P₀ * (U * Uᵀ - 1) * P₀) * P₀c := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := hmul
  have hprod0 : (P₀ * U * P₀c) * (P₀c * Uᵀ * P₀c) = 0 := by
    have h1 : P₀ * (U * Uᵀ - 1) * P₀c = (P₀ * U * P₀c) * (P₀c * Uᵀ * P₀c) := by
      rw [hUUt]
      calc P₀ * (P₀ + U * P₀c * Uᵀ - 1) * P₀c
        _ = (P₀ * P₀) * P₀c + P₀ * (U * P₀c * Uᵀ) * P₀c - P₀ * (1 * P₀c) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_assoc]
        _ = (P₀ * U * P₀c) * (P₀c * Uᵀ * P₀c) := by
            simp only [Matrix.mul_assoc, hP₀_idem, hP₀_P₀c, Matrix.one_mul, zero_add, sub_zero]
            rw [← Matrix.mul_assoc P₀c P₀c, hP₀c_idem]
    rw [← h1, hblock12]
  have hP₀UP₀c : P₀ * U * P₀c = 0 := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hfull : (P₀ * U * P₀c) * (P₀ + P₀c * Uᵀ * P₀c) = 0 := by
      calc (P₀ * U * P₀c) * (P₀ + P₀c * Uᵀ * P₀c)
        _ = P₀ * U * (P₀c * P₀) + (P₀ * U * P₀c) * (P₀c * Uᵀ * P₀c) := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = 0 := by rw [hP₀c_P₀, Matrix.mul_zero, zero_add, hprod0]
    calc P₀ * U * P₀c
      _ = ((P₀ * U * P₀c) * (P₀ + P₀c * Uᵀ * P₀c)) * (P₀ + P₀c * Uᵀ * P₀c)⁻¹ :=
          (Matrix.mul_nonsing_inv_cancel_right _ _ hdet).symm
      _ = 0 := by rw [hfull, Matrix.zero_mul]
  have hblock11 : P₀ * (U * Uᵀ - 1) * P₀ = 0 := by
    rw [hUUt]
    calc P₀ * (P₀ + U * P₀c * Uᵀ - 1) * P₀
      _ = (P₀ * P₀) * P₀ + P₀ * (U * P₀c * Uᵀ) * P₀ - P₀ * (1 * P₀) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
      _ = (P₀ * U * P₀c) * (P₀ * U * P₀c)ᵀ := by
          simp only [Matrix.mul_assoc, hP₀_idem, Matrix.one_mul, add_sub_cancel_left]
          simp only [Matrix.transpose_mul, hP₀_symm, hP₀c_symm, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P₀c P₀c, hP₀c_idem]
      _ = 0 := by rw [hP₀UP₀c, Matrix.zero_mul]
  have hsub0 : U * Uᵀ - 1 = 0 := by
    have h1 := congrArg (· + P₀ * (U * Uᵀ - 1) * P₀) hproj
    simpa only [sub_add_cancel, zero_add, hblock11] using h1
  exact sub_eq_zero.mp hsub0

private lemma isOpen_glSet_tr (n : ℕ) : IsOpen (glSet n) := by
  have heq : glSet n = Matrix.det ⁻¹' {(0 : ℝ)}ᶜ := by
    ext A
    rw [mem_preimage, mem_compl_iff, mem_singleton_iff, mem_glSet_iff_det_ne_zero]
  rw [heq]
  exact isOpen_compl_singleton.preimage continuous_id.matrix_det

private lemma mul_nullSpace_rightPinverse_eq_of_mul_tracer_eq_zero {n m p : ℕ}
    {Y : ℝ → Matrix (Fin n) (Fin m) ℝ} {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ}
    (hY_c1 : IsC1Curve Y) (hY_rk : IsFullColumnRankCurve Y)
    (hN₀ : IsInitialNullBasis (Y 0) N₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {Z : Matrix (Fin p) (Fin n) ℝ} (hZY : Z * Y t = 0) :
    Z * (nullSpaceCurve Y N₀ t)ᵀ *
      (nullSpaceCurve Y N₀ t * (nullSpaceCurve Y N₀ t)ᵀ)⁻¹ *
      nullSpaceCurve Y N₀ t = Z := by
  set Yt := Y t
  set Nt := nullSpaceCurve Y N₀ t
  have hYt : Yt.rank = m := hY_rk t ht
  have hNY : Nt * Yt = 0 := nullSpaceCurve_mul_tracer_eq_zero hY_c1 hY_rk hN₀.1 ht
  have hNt_inj : Function.Injective Ntᵀ.mulVec :=
    mulVec_injective_transpose_nullSpaceCurve hN₀ ht
  have hPD : (Nt * Ntᵀ).PosDef := posDef_nullSpaceCurve_mul_transpose hN₀ ht
  have hdet : IsUnit (Nt * Ntᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hYt_inj : Function.Injective Yt.mulVec := rank_eq_iff_mulVec_injective.mp hYt
  let M : Matrix (Fin n) (Fin m ⊕ Fin (n - m)) ℝ := Matrix.fromCols Yt Ntᵀ
  have hM_inj : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    change M *ᵥ w = 0 at hw
    let u : Fin m → ℝ := w ∘ Sum.inl
    let v : Fin (n - m) → ℝ := w ∘ Sum.inr
    have hw_eq : w = Sum.elim u v := by ext (_ | _) <;> rfl
    rw [hw_eq, Matrix.fromCols_mulVec_sumElim] at hw
    have horth : (Ntᵀ *ᵥ v) ⬝ᵥ (Yt *ᵥ u) = 0 := by
      calc (Ntᵀ *ᵥ v) ⬝ᵥ (Yt *ᵥ u)
        _ = (v ᵥ* Nt) ⬝ᵥ (Yt *ᵥ u) := by rw [Matrix.mulVec_transpose]
        _ = v ⬝ᵥ (Nt *ᵥ (Yt *ᵥ u)) := (Matrix.dotProduct_mulVec v Nt (Yt *ᵥ u)).symm
        _ = v ⬝ᵥ ((Nt * Yt) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hNY, Matrix.zero_mulVec, dotProduct_zero]
    have hv0 : Ntᵀ *ᵥ v = 0 := by
      have hdot := congrArg ((Ntᵀ *ᵥ v) ⬝ᵥ ·) hw
      rw [dotProduct_add, horth, zero_add, dotProduct_zero, dotProduct_self_eq_zero] at hdot
      exact hdot
    have hv_zero : v = 0 := hNt_inj (by simpa using hv0)
    have hu_zero : u = 0 := by
      rw [hv_zero, Matrix.mulVec_zero, add_zero] at hw
      exact hYt_inj (by simpa using hw)
    rw [hw_eq, hu_zero, hv_zero]
    ext (_ | _) <;> rfl
  have hM_surj : Function.Surjective M.mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hdom : Module.finrank ℝ (Fin m ⊕ Fin (n - m) → ℝ) = n := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      have hm_le : m ≤ n := le_of_rank_eq hYt
      omega
    have hker0 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 :=
      Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hM_inj)
    change Module.finrank ℝ (LinearMap.range M.mulVecLin) = n
    omega
  set D : Matrix (Fin p) (Fin n) ℝ := Z - Z * Ntᵀ * (Nt * Ntᵀ)⁻¹ * Nt
  have hDY : D * Yt = 0 := by
    simp [D, Matrix.sub_mul, Matrix.mul_assoc, hZY, hNY]
  have hDNt : D * Ntᵀ = 0 := by
    calc D * Ntᵀ
      _ = Z * Ntᵀ - Z * Ntᵀ * ((Nt * Ntᵀ)⁻¹ * (Nt * Ntᵀ)) := by
          simp [D, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, sub_self]
  have hDM : D * M = 0 := by
    simp [M, Matrix.mul_fromCols, hDY, hDNt]
  suffices hD0 : D = 0 by exact (sub_eq_zero.mp hD0).symm
  ext i j
  obtain ⟨w, hw⟩ := hM_surj (Pi.single j 1)
  have h1 := congrArg (fun v : Fin p → ℝ ↦ v i) (congrArg (D *ᵥ ·) hw)
  rw [Matrix.mulVec_mulVec, hDM, Matrix.zero_mulVec] at h1
  simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, Pi.zero_apply, Matrix.zero_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h1.symm

private noncomputable def matrixMulTransposeBilin (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun A B : Matrix (Fin n) (Fin n) ℝ ↦ A * Bᵀ)
      (fun A B C ↦ Matrix.add_mul A B Cᵀ)
      (fun c A B ↦ Matrix.smul_mul c A Bᵀ)
      (fun A B C ↦ by rw [Matrix.transpose_add, Matrix.mul_add])
      (fun c A B ↦ by rw [Matrix.transpose_smul, Matrix.mul_smul]))
    1 (fun A B ↦ by
      change ‖A * Bᵀ‖ ≤ 1 * ‖A‖ * ‖B‖
      rw [one_mul, ← Matrix.frobenius_norm_transpose B]
      exact Matrix.frobenius_norm_mul A Bᵀ)

private lemma hasStrictFDerivAt_mul_transpose_sub_one (n : ℕ) :
    HasStrictFDerivAt (fun U : Matrix (Fin n) (Fin n) ℝ ↦ U * Uᵀ - 1)
      (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ) +
        matrixTransposeCLM (p := Fin n) (q := Fin n)) 1 := by
  have hprod := (matrixMulTransposeBilin n).isBoundedBilinearMap.hasStrictFDerivAt
    ((1 : Matrix (Fin n) (Fin n) ℝ), 1)
  have hid_pair : HasStrictFDerivAt
      (fun U : Matrix (Fin n) (Fin n) ℝ ↦ (U, U))
      ((ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)).prod
        (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ))) 1 :=
    (ContinuousLinearMap.id ℝ _).hasStrictFDerivAt.prodMk
      (ContinuousLinearMap.id ℝ _).hasStrictFDerivAt
  have hcomp := (HasStrictFDerivAt.comp (1 : Matrix (Fin n) (Fin n) ℝ)
    (f := fun U : Matrix (Fin n) (Fin n) ℝ ↦ (U, U)) hprod hid_pair).sub_const
    (1 : Matrix (Fin n) (Fin n) ℝ)
  refine hcomp.congr_fderiv ?_
  ext1 X
  simp [matrixMulTransposeBilin, add_comm]

private lemma exists_localInverse_curve {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Θ : X → X) (e : X ≃L[ℝ] X) (v : X)
    (hΘ_zero : Θ 0 = 0)
    (hΘ_fderiv : HasStrictFDerivAt Θ (e : X →L[ℝ] X) 0) :
    ∃ γ : ℝ → X, γ 0 = 0 ∧ HasDerivAt γ (e.symm v) 0 ∧
      (∀ᶠ τ : ℝ in 𝓝 0, Θ (γ τ) = τ • v) := by
  let Ψ_inv := hΘ_fderiv.localInverse Θ e 0
  have hΨ_zero : Ψ_inv 0 = 0 := by simpa only [hΘ_zero] using hΘ_fderiv.localInverse_apply_image
  have hΨ_fderiv : HasFDerivAt Ψ_inv (e.symm : X →L[ℝ] X) 0 := by
    simpa only [hΘ_zero] using hΘ_fderiv.to_localInverse.hasFDerivAt
  let ι_line : ℝ → X := fun τ ↦ τ • v
  have hι0 : ι_line 0 = 0 := zero_smul ℝ v
  have hι_deriv : HasDerivAt ι_line v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hΨ_fderiv0 : HasFDerivAt Ψ_inv (e.symm : X →L[ℝ] X) (ι_line 0) := by rwa [hι0]
  refine ⟨fun τ ↦ Ψ_inv (ι_line τ), by dsimp only; rw [hι0, hΨ_zero], ?_, ?_⟩
  · exact (hΨ_fderiv0.comp_hasDerivAt 0 hι_deriv).congr_deriv rfl
  · have h1 : ∀ᶠ y in 𝓝 (ι_line 0), Θ (Ψ_inv y) = y := by
      have h2 := hΘ_fderiv.eventually_right_inverse
      rw [hΘ_zero] at h2
      rwa [hι0]
    exact hι_deriv.continuousAt.tendsto.eventually h1

private lemma hasStrictFDerivAt_orth_defect {n : ℕ} {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : X → Matrix (Fin n) (Fin n) ℝ) (L : X →L[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hU0 : U 0 = 1) (hU : HasStrictFDerivAt U L 0) :
    HasStrictFDerivAt (fun x ↦ U x * (U x)ᵀ - 1)
      ((ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ) +
        matrixTransposeCLM (p := Fin n) (q := Fin n)).comp L) 0 := by
  have hq0 : HasStrictFDerivAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M * Mᵀ - 1)
      (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ) +
        matrixTransposeCLM (p := Fin n) (q := Fin n)) (U 0) := by
    rw [hU0]
    exact hasStrictFDerivAt_mul_transpose_sub_one n
  exact hq0.comp 0 hU

/-- Local inverse-function curve lifting a tangent direction into the projected orthogonal
constraint `π (U(γ(τ)) U(γ(τ))ᵀ - I) = 0` near `τ = 0`. -/
private lemma exists_orth_lifting_curve {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (π : Matrix (Fin n) (Fin n) ℝ →L[ℝ] E)
    (U_end : ℝ × E → Matrix (Fin n) (Fin n) ℝ)
    (L_U : ℝ × E →L[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hU_end_zero : U_end 0 = 1)
    (hU_fderiv : HasStrictFDerivAt U_end L_U 0)
    (hright : ∀ p : ℝ × E, π (L_U p + (L_U p)ᵀ) = p.2) :
    ∃ γ : ℝ → ℝ × E, γ 0 = 0 ∧ HasDerivAt γ (1, 0) 0 ∧
      (∀ᶠ τ : ℝ in 𝓝 0, π (U_end (γ τ) * (U_end (γ τ))ᵀ - 1) = 0) := by
  let Θ : ℝ × E → ℝ × E := fun p ↦ (p.1, π (U_end p * (U_end p)ᵀ - 1))
  have hΘ_zero : Θ 0 = 0 := by
    ext1; · rfl
    · change π (U_end 0 * (U_end 0)ᵀ - 1) = 0
      rw [hU_end_zero]
      simp
  let idCLM : (ℝ × E) →L[ℝ] (ℝ × E) := ContinuousLinearMap.id ℝ (ℝ × E)
  let idCLE : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
    ContinuousLinearEquiv.equivOfInverse idCLM idCLM (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hΘ_fderiv : HasStrictFDerivAt Θ (idCLE : (ℝ × E) →L[ℝ] (ℝ × E)) 0 := by
    have h2 := π.hasStrictFDerivAt.comp 0
      (hasStrictFDerivAt_orth_defect U_end L_U hU_end_zero hU_fderiv)
    have h1 := (ContinuousLinearMap.fst ℝ ℝ E).hasStrictFDerivAt (x := 0)
    refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    ext1; · rfl
    · exact hright p
  obtain ⟨γ, hγ0, hγ_deriv, hright_ev⟩ :=
    exists_localInverse_curve Θ idCLE (1, 0) hΘ_zero hΘ_fderiv
  refine ⟨γ, hγ0, hγ_deriv.congr_deriv rfl, ?_⟩
  filter_upwards [hright_ev] with τ hτ
  simpa [Θ] using congrArg Prod.snd hτ

private lemma exists_orth_perturbation_problem3Prime {n m : ℕ}
    {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} {ε : ℝ}
    {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀ ∈ symPosDefSet n) (hY_c1 : IsC1Curve Y)
    (hY_rk : IsFullColumnRankCurve Y) (hN₀ : IsInitialNullBasis (Y 0) N₀)
    (hOpt : IsOptimalProblem3Prime S₀ S₁ Y N₀ ε Kstar Φstar)
    {W : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ} (hW_sq : IsSquareIntegrableOn W)
    (hW_tan : linStateTransition Kstar (fun t ↦ W t * nullSpaceCurve Y N₀ t) 1 ∈
      terminalTangentSubmodule S₀ (Y 0) (Φstar 1)) :
    ∃ (C P₀ P₀c : Matrix (Fin n) (Fin n) ℝ)
      (hP₀_symm : P₀ᵀ = P₀) (hP₀_idem : P₀ * P₀ = P₀)
      (_ : P₀cᵀ = P₀c) (_ : P₀c * P₀c = P₀c)
      (_ : P₀ * P₀c = 0) (_ : P₀c * P₀ = 0)
      (_ : P₀ + P₀c = 1)
      (δK : (ℝ × reducedSymSubmodule P₀) →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ))
      (U_end : ℝ × reducedSymSubmodule P₀ → Matrix (Fin n) (Fin n) ℝ)
      (L_U : (ℝ × reducedSymSubmodule P₀) →L[ℝ] Matrix (Fin n) (Fin n) ℝ),
      C * Cᵀ = S₀ ∧ IsUnit C.det ∧
      (∀ p, IsSquareIntegrableOn (δK p)) ∧
      δK (1, 0) = (fun t ↦ W t * nullSpaceCurve Y N₀ t) ∧
      U_end 0 = 1 ∧
      (∀ p, U_end p * P₀ = P₀) ∧
      (∀ p, stateTransition (fun s ↦ Kstar s + δK p s) 1 = Φstar 1 * C * U_end p * C⁻¹) ∧
      (∀ p, IsAdmissibleProblem3Prime S₀ S₁ Y N₀
        (alignedGain (fun s ↦ Kstar s + δK p s)) (stateTransition (fun s ↦ Kstar s + δK p s)) ↔
        S₁ = stateTransition (fun s ↦ Kstar s + δK p s) 1 * S₀ *
          (stateTransition (fun s ↦ Kstar s + δK p s) 1)ᵀ) ∧
      HasStrictFDerivAt U_end L_U 0 ∧
      (∀ p : ℝ × reducedSymSubmodule P₀,
        reducedSymProjCLM hP₀_symm hP₀_idem (L_U p + (L_U p)ᵀ) = p.2) := by
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hadm3 := (isAdmissibleProblem3_iff_isAdmissibleProblem3Prime (ε := ε)
    hY_c1 hY_rk hN₀).mpr hOpt.1
  rcases hadm3 with ⟨hKstar_sq, hPair_star, hCov, hTr, _⟩
  rcases hOpt.1.2.2.1 with ⟨R₀, hR₀_sq, hKstar_R₀_ae, _⟩
  have hS₀_symm : S₀.IsSymm := isSymm_of_mem_symPosDefSet hS₀
  have hΦ₀_eq : ∀ t ∈ Icc (0 : ℝ) 1, Φstar t = stateTransition Kstar t :=
    fun t ht ↦ hPair_star.eqOn_stateTransition ht
  have hΦ₁_unit : IsUnit (Φstar 1) := hPair_star.isUnit h1_mem
  have hΦ₁_det : IsUnit (Φstar 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hΦ₁_unit
  have hΦ₁t_det : IsUnit (Φstar 1)ᵀ.det := by simpa using hΦ₁_det
  obtain ⟨C_gl, hC_sq⟩ := Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq hS₀
  set C : Matrix (Fin n) (Fin n) ℝ := (C_gl : Matrix (Fin n) (Fin n) ℝ)
  have hC_unit : IsUnit C := C_gl.isUnit
  have hC_det : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC_unit
  have hCt_det : IsUnit Cᵀ.det := by simpa using hC_det
  set z₀ : Matrix (Fin n) (Fin m) ℝ := C⁻¹ * Y 0
  obtain ⟨P₀, P₀c, hP₀_symm, hP₀_idem, hP₀_z₀, hP₀c_def, hP₀c_symm, hP₀c_idem,
    hP₀_P₀c, hP₀c_P₀, hsum_P₀, hP₀c_z₀, hUP₀_of⟩ := exists_orthProj_of_colSpace z₀
  let Φ₀ : ℝ → Matrix (Fin n) (Fin n) ℝ := stateTransition Kstar
  set N : ℝ → Matrix (Fin (n - m)) (Fin n) ℝ := nullSpaceCurve Y N₀
  have hN_cont : ContinuousOn N (Icc (0 : ℝ) 1) := continuousOn_nullSpaceCurve Y N₀
  have hQ_pinv_cont : ContinuousOn (fun s ↦ (N s)ᵀ * (N s * (N s)ᵀ)⁻¹) (Icc (0 : ℝ) 1) := by
    have hNt : ContinuousOn (fun s ↦ (N s)ᵀ) (Icc (0 : ℝ) 1) :=
      (matrixTransposeCLM (p := Fin (n - m)) (q := Fin n)).continuous.comp_continuousOn hN_cont
    have hInv : ContinuousOn (fun s ↦ (N s * (N s)ᵀ)⁻¹) (Icc (0 : ℝ) 1) :=
      continuousOn_matrix_inv (continuousOn_matrix_mul hN_cont hNt)
        fun s hs ↦ isUnit_nullSpaceCurve_mul_transpose hN₀ hs
    exact continuousOn_matrix_mul hNt hInv
  have hΦ₀_cont : ContinuousOn Φ₀ (Icc (0 : ℝ) 1) := continuousOn_stateTransition
  have hΦ₀inv_cont : ContinuousOn (fun s ↦ (Φ₀ s)⁻¹) (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      (absolutelyContinuousOnInterval_inv_stateTransition Kstar).continuousOn
  let Z_lin : reducedSymSubmodule P₀ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun H ↦ P₀ * H.1 + (1 / 2 : ℝ) • P₀c * H.1
      map_add' := fun H₁ H₂ ↦ by
        simp only [Submodule.coe_add, Matrix.mul_add, add_assoc, add_left_comm]
      map_smul' := fun c H ↦ by
        ext i j
        simp [SetLike.val_smul, Matrix.add_apply, Matrix.smul_apply]
        ring }
  let V_H : reducedSymSubmodule P₀ →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin (n - m)) ℝ) :=
    { toFun := fun H s ↦
        Φ₀ s * C * Z_lin H * P₀c * C⁻¹ * (Φ₀ s)⁻¹ * ((N s)ᵀ * (N s * (N s)ᵀ)⁻¹)
      map_add' := fun H₁ H₂ ↦ by
        ext s; simp only [map_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c H ↦ by
        ext s
        simp only [map_smul, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hVH_cont : ∀ H : reducedSymSubmodule P₀, ContinuousOn (V_H H) (Icc (0 : ℝ) 1) := fun H ↦ by
    have h1 : ContinuousOn (fun s ↦ Φ₀ s * (C * Z_lin H * P₀c * C⁻¹)) (Icc (0 : ℝ) 1) :=
      continuousOn_matrix_mul hΦ₀_cont continuousOn_const
    have h2 : ContinuousOn
        (fun s ↦ (Φ₀ s * (C * Z_lin H * P₀c * C⁻¹)) * (Φ₀ s)⁻¹) (Icc (0 : ℝ) 1) :=
      continuousOn_matrix_mul h1 hΦ₀inv_cont
    refine (continuousOn_matrix_mul h2 hQ_pinv_cont).congr fun s _ ↦ ?_
    simp [V_H, Matrix.mul_assoc]
  have hVH_N : ∀ (H : reducedSymSubmodule P₀) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      V_H H s * N s = Φ₀ s * C * Z_lin H * P₀c * C⁻¹ * (Φ₀ s)⁻¹ := by
    intro H s hs
    have hΦd : IsUnit (Φ₀ s).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_stateTransition Kstar hs)
    have hZY : (P₀c * C⁻¹ * (Φ₀ s)⁻¹) * Y s = 0 := by
      rw [hTr s hs, hΦ₀_eq s hs]
      calc (P₀c * C⁻¹ * (Φ₀ s)⁻¹) * (Φ₀ s * Y 0)
        _ = P₀c * (C⁻¹ * (((Φ₀ s)⁻¹ * Φ₀ s) * Y 0)) := by simp only [Matrix.mul_assoc]
        _ = P₀c * z₀ := by rw [Matrix.nonsing_inv_mul _ hΦd, Matrix.one_mul]
        _ = 0 := hP₀c_z₀
    have hfac := mul_nullSpace_rightPinverse_eq_of_mul_tracer_eq_zero hY_c1 hY_rk hN₀ hs hZY
    calc V_H H s * N s
      _ = Φ₀ s * C * Z_lin H *
            ((P₀c * C⁻¹ * (Φ₀ s)⁻¹) * (nullSpaceCurve Y N₀ s)ᵀ *
              (nullSpaceCurve Y N₀ s * (nullSpaceCurve Y N₀ s)ᵀ)⁻¹ * nullSpaceCurve Y N₀ s) := by
          dsimp only [V_H, N, LinearMap.coe_mk, AddHom.coe_mk]; simp only [← Matrix.mul_assoc]
      _ = Φ₀ s * C * Z_lin H * P₀c * C⁻¹ * (Φ₀ s)⁻¹ := by
          rw [hfac]; simp only [Matrix.mul_assoc]
  let δR : (ℝ × reducedSymSubmodule P₀) →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin (n - m)) ℝ) :=
    { toFun := fun p t ↦ p.1 • W t + V_H p.2 t
      map_add' := fun p q ↦ by
        ext t i j
        simp [Prod.fst_add, Prod.snd_add, add_smul, map_add, Pi.add_apply, Matrix.add_apply,
          Matrix.smul_apply]
        ring
      map_smul' := fun c p ↦ by
        ext t
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, map_smul,
          RingHom.id_apply, Pi.smul_apply, smul_add] }
  let δK : (ℝ × reducedSymSubmodule P₀) →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    { toFun := fun p t ↦ δR p t * N t
      map_add' := fun p q ↦ by ext t; simp [map_add, Matrix.add_mul]
      map_smul' := fun c p ↦ by ext t; simp [map_smul, Matrix.smul_mul] }
  have hδK_10 : δK (1, 0) = fun t ↦ W t * N t := by ext t; simp [δK, δR]
  have hδR_sq : ∀ p : ℝ × reducedSymSubmodule P₀, IsSquareIntegrableOn (δR p) := fun p ↦
    (hW_sq.const_smul p.1).add (isSquareIntegrableOn_of_continuousOn (hVH_cont p.2))
  have hδK_sq : ∀ p : ℝ × reducedSymSubmodule P₀, IsSquareIntegrableOn (δK p) := fun p ↦
    (hδR_sq p).mul_continuousOn hN_cont
  let K_p (p : ℝ × reducedSymSubmodule P₀) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := Kstar t + δK p t
  let Φ_p (p : ℝ × reducedSymSubmodule P₀) : ℝ → Matrix (Fin n) (Fin n) ℝ := stateTransition (K_p p)
  have hKp_sq : ∀ p : ℝ × reducedSymSubmodule P₀, IsSquareIntegrableOn (K_p p) := fun p ↦
    hKstar_sq.add (hδK_sq p)
  have hKp_gain : ∀ p : ℝ × reducedSymSubmodule P₀, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      K_p p t = problem3Gain Y N₀ (fun s ↦ R₀ s + δR p s) t := fun p ↦ by
    filter_upwards [hKstar_R₀_ae] with t ht
    dsimp [K_p, δK, N]
    rw [ht, problem3Gain_apply, tracerProjGain_apply, timeDeriv_def, Matrix.add_mul, add_assoc]
  have hΦp_tr : ∀ p : ℝ × reducedSymSubmodule P₀, ∀ t ∈ Icc (0 : ℝ) 1, Y t = Φ_p p t * Y 0 :=
    fun p ↦ by
    have hal_ae := alignedGain_ae_eq (hKp_sq p).integrableOn
    have hdyn_Kstar := (tracer_deriv_of_isStateTransitionPair hY_c1 hPair_star hTr).2
    have hdyn_al : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        timeDeriv Y t = alignedGain (K_p p) t * Y t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hal_ae, hdyn_Kstar] with t ht hal hdy
      rw [hal, show K_p p t = Kstar t + δR p t * N t from rfl, Matrix.add_mul,
        Matrix.mul_assoc, nullSpaceCurve_mul_tracer_eq_zero hY_c1 hY_rk hN₀.1 ht,
        Matrix.mul_zero, add_zero, hdy]
    exact tracer_eq_of_isStateTransitionPair hY_c1
      (isStateTransitionPair_alignedGain (hKp_sq p).integrableOn) hdyn_al
  let conjCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ C⁻¹ * (Φstar 1)⁻¹ * X * C
        map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X ↦ by simp }
  let U_end (p : ℝ × reducedSymSubmodule P₀) : Matrix (Fin n) (Fin n) ℝ := conjCLM (Φ_p p 1)
  have hU_end_zero : U_end 0 = 1 := by
    have hK0 : K_p 0 = Kstar := by ext t; simp [K_p, map_zero]
    change C⁻¹ * (Φstar 1)⁻¹ * stateTransition (K_p 0) 1 * C = 1
    rw [hK0, ← hΦ₀_eq 1 h1_mem, show C⁻¹ * (Φstar 1)⁻¹ * Φstar 1 * C =
      C⁻¹ * ((Φstar 1)⁻¹ * Φstar 1) * C by simp [Matrix.mul_assoc],
      Matrix.nonsing_inv_mul _ hΦ₁_det, mul_one, Matrix.nonsing_inv_mul C hC_det]
  have hU_end_z₀ : ∀ p : ℝ × reducedSymSubmodule P₀, U_end p * z₀ = z₀ := fun p ↦ by
    change (C⁻¹ * (Φstar 1)⁻¹ * Φ_p p 1 * C) * (C⁻¹ * Y 0) = C⁻¹ * Y 0
    calc C⁻¹ * (Φstar 1)⁻¹ * Φ_p p 1 * C * (C⁻¹ * Y 0)
      _ = C⁻¹ * (Φstar 1)⁻¹ * (Φ_p p 1 * ((C * C⁻¹) * Y 0)) := by simp only [Matrix.mul_assoc]
      _ = C⁻¹ * (((Φstar 1)⁻¹ * Φstar 1) * Y 0) := by
          rw [Matrix.mul_nonsing_inv C hC_det, Matrix.one_mul, ← hΦp_tr p 1 h1_mem, hTr 1 h1_mem]
          simp only [Matrix.mul_assoc]
      _ = C⁻¹ * Y 0 := by rw [Matrix.nonsing_inv_mul _ hΦ₁_det, Matrix.one_mul]
  have hU_end_P₀ : ∀ p : ℝ × reducedSymSubmodule P₀, U_end p * P₀ = P₀ :=
    fun p ↦ hUP₀_of _ (hU_end_z₀ p)
  set A_W : Matrix (Fin n) (Fin n) ℝ :=
    C⁻¹ * (Φstar 1)⁻¹ * linStateTransition Kstar (fun t ↦ W t * N t) 1 * C
  have hAW_skew : A_Wᵀ = -A_W := by
    rw [mem_terminalTangentSubmodule_iff] at hW_tan
    set ΔΦ := linStateTransition Kstar (fun t ↦ W t * N t) 1
    have h1 : Φstar 1 * C * A_W * Cᵀ * (Φstar 1)ᵀ = ΔΦ * S₀ * (Φstar 1)ᵀ := by
      calc Φstar 1 * C * (C⁻¹ * (Φstar 1)⁻¹ * ΔΦ * C) * Cᵀ * (Φstar 1)ᵀ
        _ = (Φstar 1 * (C * C⁻¹) * (Φstar 1)⁻¹) * ΔΦ * (C * Cᵀ) * (Φstar 1)ᵀ := by
            simp [Matrix.mul_assoc]
        _ = ΔΦ * S₀ * (Φstar 1)ᵀ := by
            rw [Matrix.mul_nonsing_inv C hC_det, mul_one,
              Matrix.mul_nonsing_inv _ hΦ₁_det, one_mul, hC_sq]
    have h2 : Φstar 1 * C * A_Wᵀ * Cᵀ * (Φstar 1)ᵀ = Φstar 1 * S₀ * ΔΦᵀ := by
      have htr := congrArg Matrix.transpose h1
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hS₀_symm.eq,
        Matrix.mul_assoc] using htr
    have hsum : Φstar 1 * C * (A_W + A_Wᵀ) * Cᵀ * (Φstar 1)ᵀ = 0 := by
      calc Φstar 1 * C * (A_W + A_Wᵀ) * Cᵀ * (Φstar 1)ᵀ
        _ = Φstar 1 * C * A_W * Cᵀ * (Φstar 1)ᵀ + Φstar 1 * C * A_Wᵀ * Cᵀ * (Φstar 1)ᵀ := by
            simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = ΔΦ * S₀ * (Φstar 1)ᵀ + Φstar 1 * S₀ * ΔΦᵀ := by rw [h1, h2]
        _ = 0 := hW_tan.1
    have hcancel : A_W + A_Wᵀ = 0 := by
      calc A_W + A_Wᵀ
        _ = (C⁻¹ * (Φstar 1)⁻¹) * (Φstar 1 * C * (A_W + A_Wᵀ) * Cᵀ * (Φstar 1)ᵀ) *
              (((Φstar 1)ᵀ)⁻¹ * (Cᵀ)⁻¹) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (Φstar 1)ᵀ ((Φstar 1)ᵀ)⁻¹,
              Matrix.mul_nonsing_inv _ hΦ₁t_det, one_mul,
              Matrix.mul_nonsing_inv Cᵀ hCt_det, mul_one,
              ← Matrix.mul_assoc (Φstar 1)⁻¹ (Φstar 1),
              Matrix.nonsing_inv_mul _ hΦ₁_det, one_mul,
              ← Matrix.mul_assoc C⁻¹ C, Matrix.nonsing_inv_mul C hC_det, one_mul]
        _ = 0 := by rw [hsum, Matrix.mul_zero, Matrix.zero_mul]
    exact eq_neg_of_add_eq_zero_right hcancel
  let L_U : (ℝ × reducedSymSubmodule P₀) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ p.1 • A_W + Z_lin p.2 * P₀c
        map_add' := fun p q ↦ by
          simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add, Matrix.add_mul]; abel
        map_smul' := fun c p ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, map_smul,
            Matrix.smul_mul, smul_add, RingHom.id_apply] }
  have hLU_eq : ∀ p : ℝ × reducedSymSubmodule P₀,
      L_U p = conjCLM (linStateTransition Kstar (δK p) 1) := by
    intro p
    rcases p with ⟨τ, H⟩
    have hsplit : δK (τ, H) = fun s ↦ τ • (W s * N s) + V_H H s * N s := by
      ext s i j; dsimp [δK, δR]; rw [Matrix.add_mul, Matrix.smul_mul]; simp
    have hi1 := ((hW_sq.mul_continuousOn hN_cont).const_smul τ).integrableOn
    have hi2 := ((isSquareIntegrableOn_of_continuousOn (hVH_cont H)).mul_continuousOn
      hN_cont).integrableOn
    have hterm2 : linStateTransition Kstar (fun s ↦ V_H H s * N s) 1 =
        Φstar 1 * C * (Z_lin H * P₀c) * C⁻¹ := by
      rw [linStateTransition_def, ← hΦ₀_eq 1 h1_mem]
      have hconst_int : ∀ s ∈ uIcc (0 : ℝ) 1,
          (Φ₀ s)⁻¹ * (V_H H s * N s) * Φ₀ s = C * (Z_lin H * P₀c) * C⁻¹ := fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        have hΦd := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_stateTransition Kstar hs)
        rw [hVH_N H hs]
        calc (Φ₀ s)⁻¹ * (Φ₀ s * C * Z_lin H * P₀c * C⁻¹ * (Φ₀ s)⁻¹) * Φ₀ s
          _ = ((Φ₀ s)⁻¹ * Φ₀ s) * C * Z_lin H * P₀c * C⁻¹ * ((Φ₀ s)⁻¹ * Φ₀ s) := by
              simp only [Matrix.mul_assoc]
          _ = C * (Z_lin H * P₀c) * C⁻¹ := by
              rw [Matrix.nonsing_inv_mul _ hΦd, Matrix.one_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      rw [intervalIntegral.integral_congr hconst_int, intervalIntegral.integral_const, sub_zero,
        one_smul]
      simp only [Matrix.mul_assoc]
    rw [hsplit, linStateTransition_add Kstar hi1 hi2 h1_mem, linStateTransition_smul]
    change τ • A_W + Z_lin H * P₀c =
      C⁻¹ * (Φstar 1)⁻¹ * (τ • linStateTransition Kstar (fun s ↦ W s * N s) 1 +
        linStateTransition Kstar (fun s ↦ V_H H s * N s) 1) * C
    rw [hterm2]
    calc τ • A_W + Z_lin H * P₀c
      _ = τ • (C⁻¹ * (Φstar 1)⁻¹ * linStateTransition Kstar (fun s ↦ W s * N s) 1 * C) +
            (C⁻¹ * (Φstar 1)⁻¹ * Φstar 1 * C) * (Z_lin H * P₀c) * (C⁻¹ * C) := by
          dsimp only [A_W]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (Φstar 1)⁻¹ (Φstar 1),
            Matrix.nonsing_inv_mul _ hΦ₁_det, one_mul,
            ← Matrix.mul_assoc C⁻¹ C, Matrix.nonsing_inv_mul C hC_det, one_mul, mul_one]
      _ = C⁻¹ * (Φstar 1)⁻¹ * (τ • linStateTransition Kstar (fun s ↦ W s * N s) 1 +
            Φstar 1 * C * (Z_lin H * P₀c) * C⁻¹) * C := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
  have hΦ_fderiv : HasStrictFDerivAt (fun p ↦ Φ_p p 1)
      (linStateTransitionEndCLM Kstar δK) 0 :=
    hasStrictFDerivAt_stateTransition_one_of_affine hKstar_sq hδK_sq
  have hU_fderiv : HasStrictFDerivAt U_end L_U 0 := by
    have hcomp := conjCLM.hasStrictFDerivAt.comp 0 hΦ_fderiv
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    change conjCLM (linStateTransitionEndCLM Kstar δK p) = L_U p
    rw [linStateTransitionEndCLM_apply Kstar hδK_sq p, hLU_eq p]
  have hright : ∀ p : ℝ × reducedSymSubmodule P₀,
      reducedSymProjCLM hP₀_symm hP₀_idem (L_U p + (L_U p)ᵀ) = p.2 := by
    rintro ⟨τ, H⟩
    ext1
    change (reducedSymProjCLM hP₀_symm hP₀_idem ((τ • A_W + Z_lin H * P₀c) +
      (τ • A_W + Z_lin H * P₀c)ᵀ)).1 = H.1
    have harg : (τ • A_W + Z_lin H * P₀c) + (τ • A_W + Z_lin H * P₀c)ᵀ = H.1 := by
      have h1_exp : Z_lin H * P₀c = P₀ * H.1 * P₀c + (1 / 2 : ℝ) • P₀c * H.1 * P₀c := by
        dsimp [Z_lin]; rw [Matrix.add_mul]
      have h2_exp : (Z_lin H * P₀c)ᵀ = P₀c * H.1 * P₀ + (1 / 2 : ℝ) • P₀c * H.1 * P₀c := by
        rw [h1_exp]
        simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
          Matrix.smul_mul, hP₀_symm, hP₀c_symm, H.2.1, Matrix.mul_assoc]
      have hhalf : (1 / 2 : ℝ) • P₀c * H.1 * P₀c + (1 / 2 : ℝ) • P₀c * H.1 * P₀c =
          P₀c * H.1 * P₀c := by
        rw [Matrix.smul_mul, Matrix.smul_mul, ← add_smul]
        norm_num
      rw [Matrix.transpose_add, Matrix.transpose_smul, hAW_skew, smul_neg, h2_exp, h1_exp]
      calc τ • A_W + (P₀ * H.1 * P₀c + (1 / 2 : ℝ) • P₀c * H.1 * P₀c) +
            (-(τ • A_W) + (P₀c * H.1 * P₀ + (1 / 2 : ℝ) • P₀c * H.1 * P₀c))
        _ = (τ • A_W + -(τ • A_W)) +
              (P₀ * H.1 * P₀c + P₀c * H.1 * P₀ +
                ((1 / 2 : ℝ) • P₀c * H.1 * P₀c + (1 / 2 : ℝ) • P₀c * H.1 * P₀c)) := by abel
        _ = P₀ * H.1 * P₀c + P₀c * H.1 * P₀ + P₀c * H.1 * P₀c + P₀ * H.1 * P₀ := by
            rw [add_neg_cancel, zero_add, hhalf, H.2.2, add_zero]
        _ = (P₀ + P₀c) * H.1 * (P₀ + P₀c) := by
            simp only [Matrix.add_mul, Matrix.mul_add]; abel
        _ = H.1 := by rw [hsum_P₀, Matrix.one_mul, Matrix.mul_one]
    rw [harg, reducedSymProjCLM_val_of_symm hP₀_symm hP₀_idem H.2.1, H.2.2, sub_zero]
  have hΦ_rec : ∀ p, Φ_p p 1 = Φstar 1 * C * U_end p * C⁻¹ := fun p ↦ by
    change Φ_p p 1 = Φstar 1 * C * (C⁻¹ * (Φstar 1)⁻¹ * Φ_p p 1 * C) * C⁻¹
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv C hC_det, mul_one,
      ← Matrix.mul_assoc C C⁻¹, Matrix.mul_nonsing_inv C hC_det, one_mul,
      ← Matrix.mul_assoc (Φstar 1) (Φstar 1)⁻¹, Matrix.mul_nonsing_inv _ hΦ₁_det, one_mul]
  have hadm_iff : ∀ p, IsAdmissibleProblem3Prime S₀ S₁ Y N₀
      (alignedGain (K_p p)) (Φ_p p) ↔ S₁ = Φ_p p 1 * S₀ * (Φ_p p 1)ᵀ := fun p ↦ by
    refine ⟨fun h ↦ h.1.2, fun hS1 ↦ ?_⟩
    refine ⟨⟨by simp [Φ_p], hS1⟩, hΦp_tr p 1 h1_mem,
      ⟨fun s ↦ R₀ s + δR p s, hR₀_sq.add (hδR_sq p), ?_, fun R' _ hK_R' ↦ ?_⟩,
      isStateTransitionPair_alignedGain (hKp_sq p).integrableOn⟩
    · filter_upwards [alignedGain_ae_eq (hKp_sq p).integrableOn, hKp_gain p] with t h1 h2 using
        h1.trans h2
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        alignedGain_ae_eq (hKp_sq p).integrableOn, hKp_gain p, hK_R'] with t ht h1 h2 h3
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_nullSpaceCurve_mul_transpose hN₀ ht)
      have hNN : N t * ((N t)ᵀ * (N t * (N t)ᵀ)⁻¹) = 1 := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]
      have hmul_eq : R' t * N t = (R₀ t + δR p t) * N t :=
        add_left_cancel (by simpa only [problem3Gain_apply] using h3.symm.trans (h1.trans h2))
      calc R' t
        _ = (R' t * N t) * (N t)ᵀ * (N t * (N t)ᵀ)⁻¹ := by
            simp only [Matrix.mul_assoc, hNN, Matrix.mul_one]
        _ = ((R₀ t + δR p t) * N t) * (N t)ᵀ * (N t * (N t)ᵀ)⁻¹ := by rw [hmul_eq]
        _ = R₀ t + δR p t := by
            simp only [Matrix.mul_assoc, hNN, Matrix.mul_one]
  refine ⟨C, P₀, P₀c, hP₀_symm, hP₀_idem, hP₀c_symm, hP₀c_idem, hP₀_P₀c, hP₀c_P₀,
    hsum_P₀, δK, U_end, L_U, hC_sq, hC_det, hδK_sq, hδK_10, hU_end_zero, hU_end_P₀,
    hΦ_rec, hadm_iff, hU_fderiv, hright⟩

private lemma problem3Cost_alignedGain_eq {n : ℕ}
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    {K : ℝ → Matrix (Fin n) (Fin n) ℝ} (hK_sq : IsSquareIntegrableOn K) :
    problem3Cost S₀ ε (alignedGain K) (stateTransition K) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        (K t * (stateTransition K t * S₀ * (stateTransition K t)ᵀ + ε • 1) * (K t)ᵀ).trace := by
  rw [problem3Cost_eq_integral_trace S₀ ε hK_sq.alignedGain continuousOn_stateTransition]
  congr 1
  rw [← integral_Icc_eq_intervalIntegral_tr zero_le_one,
    ← integral_Icc_eq_intervalIntegral_tr zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [alignedGain_ae_eq hK_sq.integrableOn] with t ht
  rw [ht]

private lemma eventually_cost_le_along_lifting_curve {n m : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} {ε : ℝ}
    {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hY_c1 : IsC1Curve Y) (hY_rk : IsFullColumnRankCurve Y)
    (hN₀ : IsInitialNullBasis (Y 0) N₀)
    (hOpt : IsOptimalProblem3Prime S₀ S₁ Y N₀ ε Kstar Φstar)
    {C P₀ P₀c : Matrix (Fin n) (Fin n) ℝ}
    (hP₀_symm : P₀ᵀ = P₀) (hP₀_idem : P₀ * P₀ = P₀)
    (hP₀c_symm : P₀cᵀ = P₀c) (hP₀c_idem : P₀c * P₀c = P₀c)
    (hP₀_P₀c : P₀ * P₀c = 0) (hP₀c_P₀ : P₀c * P₀ = 0)
    (hsum_P₀ : P₀ + P₀c = 1)
    (δK : (ℝ × E) →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ))
    (U_end : ℝ × E → Matrix (Fin n) (Fin n) ℝ)
    (L_U : (ℝ × E) →L[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hC_sq : C * Cᵀ = S₀) (hC_det : IsUnit C.det)
    (hδK_sq : ∀ p, IsSquareIntegrableOn (δK p))
    (hU_end_zero : U_end 0 = 1)
    (hU_end_P₀ : ∀ p, U_end p * P₀ = P₀)
    (hΦ_rec : ∀ p, stateTransition (fun s ↦ Kstar s + δK p s) 1 = Φstar 1 * C * U_end p * C⁻¹)
    (hadm_iff : ∀ p, IsAdmissibleProblem3Prime S₀ S₁ Y N₀
      (alignedGain (fun s ↦ Kstar s + δK p s)) (stateTransition (fun s ↦ Kstar s + δK p s)) ↔
      S₁ = stateTransition (fun s ↦ Kstar s + δK p s) 1 * S₀ *
        (stateTransition (fun s ↦ Kstar s + δK p s) 1)ᵀ)
    (hU_fderiv : HasStrictFDerivAt U_end L_U 0)
    {γ : ℝ → ℝ × E}
    (hγ0 : γ 0 = 0) (hγ_deriv : HasDerivAt γ (1, 0) 0)
    (hproj_ev : ∀ᶠ τ : ℝ in 𝓝 0,
      (U_end (γ τ) * (U_end (γ τ))ᵀ - 1) - P₀ * (U_end (γ τ) * (U_end (γ τ))ᵀ - 1) * P₀ = 0) :
    ∀ᶠ τ : ℝ in 𝓝 0,
      problem3Cost S₀ ε Kstar Φstar ≤
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
          ((Kstar t + δK (γ τ) t) *
            (stateTransition (fun s ↦ Kstar s + δK (γ τ) s) t * S₀ *
              (stateTransition (fun s ↦ Kstar s + δK (γ τ) s) t)ᵀ + ε • 1) *
            (Kstar t + δK (γ τ) t)ᵀ).trace := by
  have hKstar_sq := ((isAdmissibleProblem3_iff_isAdmissibleProblem3Prime (ε := ε)
    hY_c1 hY_rk hN₀).mpr hOpt.1).1
  have hCt_det : IsUnit Cᵀ.det := by simpa using hC_det
  have hunit_ev : ∀ᶠ τ : ℝ in 𝓝 0, IsUnit (P₀ + P₀c * (U_end (γ τ))ᵀ * P₀c) := by
    let g_proj : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun U ↦ P₀ + P₀c * Uᵀ * P₀c
    have hg_cont : Continuous g_proj :=
      continuous_const.add (((matrixMulCLM (p := Fin n) (q := Fin n) (r := Fin n)).flip
        P₀c).continuous.comp ((matrixMulCLM (p := Fin n) (q := Fin n) (r := Fin n)
        P₀c).continuous.comp (matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous))
    have hg0 : g_proj (U_end (γ 0)) = 1 := by
      rw [hγ0, hU_end_zero]
      dsimp [g_proj]
      rw [Matrix.transpose_one, Matrix.mul_one, hP₀c_idem, hsum_P₀]
    have hopen : {U : Matrix (Fin n) (Fin n) ℝ | IsUnit (g_proj U)} ∈ 𝓝 (U_end (γ 0)) :=
      ((isOpen_glSet_tr n).preimage hg_cont).mem_nhds
        (show g_proj (U_end (γ 0)) ∈ glSet n by rw [hg0]; exact isUnit_one)
    have hcont_Uγ : ContinuousAt (fun τ ↦ U_end (γ τ)) 0 := by
      have hU0 : ContinuousAt U_end (γ 0) := by rw [hγ0]; exact hU_fderiv.hasFDerivAt.continuousAt
      exact hU0.comp hγ_deriv.continuousAt
    exact hcont_Uγ.tendsto.eventually hopen
  filter_upwards [hproj_ev, hunit_ev] with τ hproj0 hUτ
  have hU_orth : U_end (γ τ) * (U_end (γ τ))ᵀ = 1 :=
    eq_one_of_proj_mul_transpose_sub_one_eq_zero hP₀_symm hP₀_idem hP₀c_symm hP₀c_idem
      hP₀_P₀c hP₀c_P₀ hsum_P₀ (hU_end_P₀ (γ τ)) hUτ hproj0
  have hS1_τ : S₁ =
      stateTransition (fun s ↦ Kstar s + δK (γ τ) s) 1 * S₀ *
        (stateTransition (fun s ↦ Kstar s + δK (γ τ) s) 1)ᵀ := by
    calc S₁
      _ = Φstar 1 * (C * (U_end (γ τ) * (U_end (γ τ))ᵀ) * Cᵀ) * (Φstar 1)ᵀ := by
          rw [hU_orth, Matrix.mul_one, hC_sq, hOpt.1.1.2]
      _ = (Φstar 1 * C * U_end (γ τ) * C⁻¹) * (C * Cᵀ) *
            (Φstar 1 * C * U_end (γ τ) * C⁻¹)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc C⁻¹ C, Matrix.nonsing_inv_mul C hC_det, one_mul,
            ← Matrix.mul_assoc Cᵀ (Cᵀ)⁻¹, Matrix.mul_nonsing_inv Cᵀ hCt_det, one_mul]
      _ = stateTransition (fun s ↦ Kstar s + δK (γ τ) s) 1 * S₀ *
            (stateTransition (fun s ↦ Kstar s + δK (γ τ) s) 1)ᵀ := by
          rw [hΦ_rec (γ τ), ← hC_sq]
  have hKp_τ_sq : IsSquareIntegrableOn (fun s ↦ Kstar s + δK (γ τ) s) :=
    hKstar_sq.add (hδK_sq (γ τ))
  rw [← problem3Cost_alignedGain_eq S₀ ε hKp_τ_sq]
  exact hOpt.2 _ _ ((hadm_iff (γ τ)).mpr hS1_τ)

private lemma exists_pi_lifting_curve {n : ℕ}
    {P₀ : Matrix (Fin n) (Fin n) ℝ}
    (hP₀_symm : P₀ᵀ = P₀) (hP₀_idem : P₀ * P₀ = P₀)
    (U_end : ℝ × reducedSymSubmodule P₀ → Matrix (Fin n) (Fin n) ℝ)
    (L_U : (ℝ × reducedSymSubmodule P₀) →L[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hU_end_zero : U_end 0 = 1)
    (hU_fderiv : HasStrictFDerivAt U_end L_U 0)
    (hright : ∀ p : ℝ × reducedSymSubmodule P₀,
      reducedSymProjCLM hP₀_symm hP₀_idem (L_U p + (L_U p)ᵀ) = p.2) :
    ∃ (projLM : (ℝ × (Fin n → Fin n → ℝ)) →ₗ[ℝ] (ℝ × reducedSymSubmodule P₀))
      (γ_pi : ℝ → ℝ × (Fin n → Fin n → ℝ)),
      γ_pi 0 = 0 ∧ HasDerivAt γ_pi (1, 0) 0 ∧ projLM (1, 0) = (1, 0) ∧
      (∀ᶠ τ : ℝ in 𝓝 0,
        (U_end (projLM (γ_pi τ)) * (U_end (projLM (γ_pi τ)))ᵀ - 1) -
          P₀ * (U_end (projLM (γ_pi τ)) * (U_end (projLM (γ_pi τ)))ᵀ - 1) * P₀ = 0) := by
  have : CompleteSpace (reducedSymSubmodule P₀) := FiniteDimensional.completeSpace ℝ _
  have : FiniteDimensional ℝ (ℝ × reducedSymSubmodule P₀) := inferInstance
  obtain ⟨γ, hγ0, hγ_deriv, hright_ev⟩ := exists_orth_lifting_curve
    (reducedSymProjCLM hP₀_symm hP₀_idem) U_end L_U hU_end_zero hU_fderiv hright
  let emb : (ℝ × reducedSymSubmodule P₀) →L[ℝ] (ℝ × (Fin n → Fin n → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ (p.1, fun i j ↦ p.2.1 i j)
        map_add' := fun p q ↦ by ext <;> simp [Submodule.coe_add]
        map_smul' := fun c p ↦ by ext <;> simp [SetLike.val_smul] }
  let projLM : (ℝ × (Fin n → Fin n → ℝ)) →ₗ[ℝ] (ℝ × reducedSymSubmodule P₀) :=
    { toFun := fun q ↦ (q.1, reducedSymProjCLM hP₀_symm hP₀_idem (Matrix.of q.2))
      map_add' := fun q₁ q₂ ↦ by
        ext1; · rfl
        · dsimp only [Prod.fst_add, Prod.snd_add]
          exact map_add (reducedSymProjCLM hP₀_symm hP₀_idem) (Matrix.of q₁.2) (Matrix.of q₂.2)
      map_smul' := fun c q ↦ by
        ext1; · rfl
        · dsimp only [Prod.smul_fst, Prod.smul_snd]
          exact map_smul (reducedSymProjCLM hP₀_symm hP₀_idem) c (Matrix.of q.2) }
  have hproj_emb : ∀ p : ℝ × reducedSymSubmodule P₀, projLM (emb p) = p := fun p ↦ by
    ext1; · rfl
    · ext1; change (reducedSymProjCLM hP₀_symm hP₀_idem p.2.1).1 = p.2.1
      rw [reducedSymProjCLM_val_of_symm hP₀_symm hP₀_idem p.2.2.1, p.2.2.2, sub_zero]
  have h10 : (1, (0 : Fin n → Fin n → ℝ)) = emb (1, 0) := by ext <;> simp [emb]
  refine ⟨projLM, fun τ ↦ emb (γ τ), by simp [hγ0], ?_,
    by rw [h10, hproj_emb], ?_⟩
  · have hcomp : HasDerivAt (fun τ ↦ emb (γ τ)) (emb (1, 0)) 0 :=
      emb.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    rwa [← h10] at hcomp
  · filter_upwards [hright_ev] with τ hsnd
    rw [hproj_emb]
    have hDsymm : (U_end (γ τ) * (U_end (γ τ))ᵀ - 1)ᵀ = U_end (γ τ) * (U_end (γ τ))ᵀ - 1 := by
      simp [Matrix.transpose_sub, Matrix.transpose_mul]
    rw [← reducedSymProjCLM_val_of_symm hP₀_symm hP₀_idem hDsymm]
    exact congrArg Subtype.val hsnd

/-- Existence of a feasible smooth curve of reduced null-space controls passing through `0`
with tangent direction `W` at `0`, constructed via the inverse function theorem on the
normal-projected terminal covariance constraint. -/
private lemma exists_feasible_curve_problem3Prime {n m : ℕ}
    {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} {ε : ℝ}
    {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀ ∈ symPosDefSet n) (hY_c1 : IsC1Curve Y)
    (hY_rk : IsFullColumnRankCurve Y) (hN₀ : IsInitialNullBasis (Y 0) N₀)
    (_ : 0 < ε) (hOpt : IsOptimalProblem3Prime S₀ S₁ Y N₀ ε Kstar Φstar)
    {W : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ} (hW_sq : IsSquareIntegrableOn W)
    (hW_tan : linStateTransition Kstar (fun t ↦ W t * nullSpaceCurve Y N₀ t) 1 ∈
      terminalTangentSubmodule S₀ (Y 0) (Φstar 1)) :
    ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P)
      (_ : FiniteDimensional ℝ P)
      (δK : P →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ)) (γ : ℝ → P) (p' : P),
      (∀ p, IsSquareIntegrableOn (δK p)) ∧
      γ 0 = 0 ∧
      HasDerivAt γ p' 0 ∧
      δK p' = (fun t ↦ W t * nullSpaceCurve Y N₀ t) ∧
      (∀ᶠ τ : ℝ in 𝓝 0,
        problem3Cost S₀ ε Kstar Φstar ≤
          (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
            ((Kstar t + δK (γ τ) t) *
              (stateTransition (fun s ↦ Kstar s + δK (γ τ) s) t * S₀ *
                (stateTransition (fun s ↦ Kstar s + δK (γ τ) s) t)ᵀ + ε • 1) *
              (Kstar t + δK (γ τ) t)ᵀ).trace) := by
  obtain ⟨C, P₀, P₀c, hP₀_symm, hP₀_idem, hP₀c_symm, hP₀c_idem,
    hP₀_P₀c, hP₀c_P₀, hsum_P₀, δK, U_end, L_U, hC_sq, hC_det,
    hδK_sq, hδK_10, hU_end_zero, hU_end_P₀, hΦ_rec, hadm_iff, hU_fderiv, hright⟩ :=
    exists_orth_perturbation_problem3Prime hS₀ hY_c1 hY_rk hN₀ hOpt hW_sq hW_tan
  obtain ⟨projLM, γ_pi, hγ0, hγ_deriv, hproj10, hproj_ev⟩ :=
    exists_pi_lifting_curve hP₀_symm hP₀_idem U_end L_U hU_end_zero hU_fderiv hright
  have : FiniteDimensional ℝ (ℝ × reducedSymSubmodule P₀) := inferInstance
  let projCLM : (ℝ × (Fin n → Fin n → ℝ)) →L[ℝ] (ℝ × reducedSymSubmodule P₀) :=
    LinearMap.toContinuousLinearMap projLM
  have hU_comp_fderiv : HasStrictFDerivAt (fun q ↦ U_end (projLM q)) (L_U.comp projCLM) 0 := by
    have h0 : projCLM 0 = 0 := map_zero projCLM
    have hU0 : HasStrictFDerivAt U_end L_U (projCLM 0) := h0 ▸ hU_fderiv
    exact hU0.comp 0 projCLM.hasStrictFDerivAt
  exact ⟨ℝ × (Fin n → Fin n → ℝ), Prod.normedAddCommGroup, Prod.normedSpace, inferInstance,
    δK.comp projLM, γ_pi, (1, 0), fun q ↦ hδK_sq (projLM q), hγ0, hγ_deriv,
    by change δK (projLM (1, 0)) = _; rw [hproj10, hδK_10],
    eventually_cost_le_along_lifting_curve (E := Fin n → Fin n → ℝ) hY_c1 hY_rk hN₀ hOpt
      hP₀_symm hP₀_idem hP₀c_symm hP₀c_idem hP₀_P₀c hP₀c_P₀ hsum_P₀
      (δK.comp projLM) (fun q ↦ U_end (projLM q)) (L_U.comp projCLM)
      hC_sq hC_det (fun q ↦ hδK_sq (projLM q))
      (by change U_end (projLM 0) = 1; rw [map_zero, hU_end_zero])
      (fun q ↦ hU_end_P₀ (projLM q)) (fun q ↦ hΦ_rec (projLM q)) (fun q ↦ hadm_iff (projLM q))
      hU_comp_fderiv hγ0 hγ_deriv hproj_ev⟩

/-- First-order stationarity of the Problem $3'$ cost along every admissible null-space
variation `W` whose linearized terminal state `linStateTransition Kstar (W * N) 1` lies in
`terminalTangentSubmodule S₀ (Y 0) (Φstar 1)`. -/
private lemma integral_trace_eq_zero_of_mem_terminalTangentSubmodule {n m : ℕ}
    {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} {ε : ℝ}
    {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀ ∈ symPosDefSet n) (hY_c1 : IsC1Curve Y)
    (hY_rk : IsFullColumnRankCurve Y) (hN₀ : IsInitialNullBasis (Y 0) N₀)
    (hε : 0 < ε) (hOpt : IsOptimalProblem3Prime S₀ S₁ Y N₀ ε Kstar Φstar)
    {W : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ} (hW_sq : IsSquareIntegrableOn W)
    (hW_tan : linStateTransition Kstar (fun t ↦ W t * nullSpaceCurve Y N₀ t) 1 ∈
      terminalTangentSubmodule S₀ (Y 0) (Φstar 1)) :
    ∫ t in (0 : ℝ)..1,
      (((Kstar t * problem3WeightMatrix S₀ ε Φstar t)ᵀ * (W t * nullSpaceCurve Y N₀ t)) +
        (((Kstar t)ᵀ * (Kstar t * Φstar t * S₀))ᵀ *
          linStateTransition Kstar (fun s ↦ W s * nullSpaceCurve Y N₀ s) t)).trace = 0 := by
  have hadm3 := (isAdmissibleProblem3_iff_isAdmissibleProblem3Prime (ε := ε)
    hY_c1 hY_rk hN₀).mpr hOpt.1
  rcases hadm3 with ⟨hKstar_sq, hPair_star, _, _, _⟩
  have hS₀_symm : S₀.IsSymm := isSymm_of_mem_symPosDefSet hS₀
  have hΦ₀_eq : ∀ t ∈ Icc (0 : ℝ) 1, Φstar t = stateTransition Kstar t :=
    fun t ht ↦ hPair_star.eqOn_stateTransition ht
  obtain ⟨P, _, _, _, δK, γ, p', hδK_sq, hγ0, hγ_deriv, hδp', hmin_ev⟩ :=
    exists_feasible_curve_problem3Prime hS₀ hY_c1 hY_rk hN₀ hε hOpt hW_sq hW_tan
  let f_obj : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
    ((Kstar t + δK (γ τ) t) *
      (stateTransition (fun s ↦ Kstar s + δK (γ τ) s) t * S₀ *
        (stateTransition (fun s ↦ Kstar s + δK (γ τ) s) t)ᵀ + ε • 1) *
      (Kstar t + δK (γ τ) t)ᵀ).trace
  have hf0 : f_obj 0 = problem3Cost S₀ ε Kstar Φstar := by
    have hK0 : ∀ t, Kstar t + δK (γ 0) t = Kstar t := fun t ↦ by simp [hγ0, map_zero]
    rw [problem3Cost_eq_integral_trace S₀ ε hKstar_sq hPair_star.continuousOn]
    dsimp [f_obj]; simp_rw [hK0]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht; rw [hΦ₀_eq t ht]
  have hloc_min : IsLocalMin f_obj 0 := by
    change ∀ᶠ τ : ℝ in 𝓝 0, f_obj 0 ≤ f_obj τ; rw [hf0]; exact hmin_ev
  have hderiv : HasDerivAt f_obj
      (∫ t in (0 : ℝ)..1,
        (((Kstar t * (stateTransition Kstar t * S₀ * (stateTransition Kstar t)ᵀ + ε • 1))ᵀ *
            δK p' t) +
          (((Kstar t)ᵀ * (Kstar t * stateTransition Kstar t * S₀))ᵀ *
            linStateTransition Kstar (δK p') t)).trace) 0 :=
    hasDerivAt_integral_trace_stateTransition_quad hKstar_sq hδK_sq hγ0 hγ_deriv hS₀_symm ε
  have hzero := hloc_min.deriv_eq_zero
  rw [hderiv.deriv, hδp'] at hzero
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans hzero
  rw [uIcc_of_le zero_le_one] at ht
  simp only [hΦ₀_eq t ht, problem3WeightMatrix_apply]

end VariationalHelpers

/-! ### Pontryagin Necessary Conditions of Optimality and $C^1$ Regularity -/

section NecessaryConditions

/-- **Pontryagin necessary conditions of optimality for Problem $3'$**:
given $S_0 \in \mathrm{Sym}^+(n)$, a $C^1$ full-column-rank tracer curve $Y$ on $[0, 1]$, an
initial null-space basis $N_0$, $\varepsilon > 0$, and an absolute minimizer `(Kstar, Φstar)`
satisfying `IsOptimalProblem3Prime S₀ S₁ Y N₀ ε Kstar Φstar`, there exist
`Rstar : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ` and `Pstar : ℝ → Matrix (Fin n) (Fin n) ℝ` such that
`Φstar` and `Pstar` are $C^1$ on `[0, 1]`, `Rstar` is continuous (hence square-integrable) on
`[0, 1]`, and the state-transition ODE, optimal reduced control law, costate ODE, and terminal
transversality conditions all hold everywhere on `[0, 1]`. -/
theorem necessary_conditions_problem3Prime {n m : ℕ}
    {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} {ε : ℝ}
    {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀ ∈ symPosDefSet n) (hY_c1 : IsC1Curve Y)
    (hY_rk : IsFullColumnRankCurve Y) (hN₀ : IsInitialNullBasis (Y 0) N₀)
    (hε : 0 < ε) (hOpt : IsOptimalProblem3Prime S₀ S₁ Y N₀ ε Kstar Φstar) :
    ∃ (Rstar : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ)
      (Pstar : ℝ → Matrix (Fin n) (Fin n) ℝ),
      (IsC1Curve Φstar ∧ IsC1Curve Pstar ∧
        ContinuousOn Rstar (Icc (0 : ℝ) 1) ∧ IsSquareIntegrableOn Rstar) ∧
      (Φstar 0 = 1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φstar (Kstar t * Φstar t) (Icc (0 : ℝ) 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Kstar t = problem3Gain Y N₀ Rstar t ∧
        Rstar t = problem3OptimalControl S₀ Y N₀ ε Φstar Pstar t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt Pstar
          (-(Kstar t)ᵀ * (Kstar t * Φstar t * S₀ + Pstar t)) (Icc (0 : ℝ) 1) t) ∧
      (Φstar 1 ∈ terminalSurface S₀ S₁ (Y 0) (Y 1) ∧
        IsTerminalNormal S₀ S₁ (Y 0) (Y 1) (Φstar 1) (Pstar 1)) := by
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hadm3 := (isAdmissibleProblem3_iff_isAdmissibleProblem3Prime (ε := ε)
    hY_c1 hY_rk hN₀).mpr hOpt.1
  rcases hadm3 with ⟨hKstar_sq, hPair_star, hCov, hTr, _⟩
  rcases hOpt.1.2.2.1 with ⟨R₀, hR₀_sq, hKstar_R₀_ae, _⟩
  have hΦ₀_eq : ∀ t ∈ Icc (0 : ℝ) 1, Φstar t = stateTransition Kstar t :=
    fun t ht ↦ hPair_star.eqOn_stateTransition ht
  set M := tracerProjGain Y
  set N := nullSpaceCurve Y N₀
  set B := problem3WeightMatrix S₀ ε Φstar
  have hM_cont : ContinuousOn M (Icc (0 : ℝ) 1) := continuousOn_tracerProjGain hY_c1 hY_rk
  have hN_cont : ContinuousOn N (Icc (0 : ℝ) 1) := continuousOn_nullSpaceCurve Y N₀
  have hB_cont : ContinuousOn B (Icc (0 : ℝ) 1) :=
    continuousOn_problem3WeightMatrix S₀ ε hPair_star.continuousOn
  let L2Rect : Submodule ℝ (ℝ → Matrix (Fin n) (Fin (n - m)) ℝ) :=
    { carrier := {W | IsSquareIntegrableOn W}
      zero_mem' := isSquareIntegrableOn_zero
      add_mem' := fun h₁ h₂ ↦ h₁.add h₂
      smul_mem' := fun c _ hW ↦ hW.const_smul c }
  let T_tan := terminalTangentSubmodule S₀ (Y 0) (Φstar 1)
  let L_q : L2Rect →ₗ[ℝ] (Matrix (Fin n) (Fin n) ℝ ⧸ T_tan) :=
    { toFun := fun W ↦
        Submodule.Quotient.mk (linStateTransition Kstar (fun t ↦ W.1 t * N t) 1)
      map_add' := fun W₁ W₂ ↦ by
        have hi₁ := (W₁.2.mul_continuousOn hN_cont).integrableOn
        have hi₂ := (W₂.2.mul_continuousOn hN_cont).integrableOn
        change Submodule.Quotient.mk
          (linStateTransition Kstar (fun t ↦ (W₁.1 t + W₂.1 t) * N t) 1) = _
        simp_rw [Matrix.add_mul]
        rw [linStateTransition_add Kstar hi₁ hi₂ h1_mem, Submodule.Quotient.mk_add]
      map_smul' := fun c W ↦ by
        change Submodule.Quotient.mk
          (linStateTransition Kstar (fun t ↦ (c • W.1 t) * N t) 1) = _
        simp_rw [Matrix.smul_mul]
        rw [linStateTransition_smul, Submodule.Quotient.mk_smul, RingHom.id_apply] }
  have hKB_sq : IsSquareIntegrableOn (fun t ↦ Kstar t * B t) := hKstar_sq.mul_continuousOn hB_cont
  have hF_int : IntegrableOn (fun t ↦ -(Kstar t)ᵀ * (Kstar t * Φstar t * S₀)) (Icc (0 : ℝ) 1) := by
    have hΦS₀ : ContinuousOn (fun t ↦ Φstar t * S₀) (Icc (0 : ℝ) 1) :=
      continuousOn_matrix_mul hPair_star.continuousOn continuousOn_const
    have hKΦS₀ : IsSquareIntegrableOn (fun t ↦ Kstar t * (Φstar t * S₀)) :=
      hKstar_sq.mul_continuousOn hΦS₀
    have heq : (fun t ↦ -(Kstar t)ᵀ * (Kstar t * Φstar t * S₀)) =
        fun t ↦ -(Kstar t)ᵀ * (Kstar t * (Φstar t * S₀)) := by ext t; simp [Matrix.mul_assoc]
    rw [heq]
    exact integrableOn_matrix_mul_of_sq hKstar_sq.transpose.neg hKΦS₀
  have hF_lin_int : ∀ Δ : ℝ → Matrix (Fin n) (Fin n) ℝ, IsSquareIntegrableOn Δ →
      IntegrableOn (fun t ↦ (((Kstar t)ᵀ * (Kstar t * Φstar t * S₀))ᵀ *
        linStateTransition Kstar Δ t).trace) (Icc (0 : ℝ) 1) := fun Δ hΔ ↦ by
    have htr_int : IntegrableOn (fun t ↦ ((Kstar t)ᵀ * (Kstar t * Φstar t * S₀))ᵀ)
        (Icc (0 : ℝ) 1) := by
      have h1 := ((matrixTransposeCLM (p := Fin n) (q := Fin n)).integrable_comp hF_int).congr
        (Eventually.of_forall fun _ ↦ rfl)
      have heq : (fun t ↦ ((Kstar t)ᵀ * (Kstar t * Φstar t * S₀))ᵀ) =
          fun t ↦ -(-(Kstar t)ᵀ * (Kstar t * Φstar t * S₀))ᵀ := by
        funext t; refine Matrix.ext fun i j ↦ ?_
        simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.neg_mul, neg_neg]
      rw [heq]; exact h1.neg
    have hprod := integrableOn_matrix_mul_right_of_continuousOn htr_int
      (continuousOn_linStateTransition (K₀ := Kstar) hΔ.integrableOn)
    exact ((matrixTraceCLM n).integrable_comp hprod).congr
      (Eventually.of_forall fun _ ↦ matrixTraceCLM_apply _)
  have hint_fn : ∀ W : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ, IsSquareIntegrableOn W →
      IntervalIntegrable (fun t ↦ (((Kstar t * B t)ᵀ * (W t * N t)) +
        (((Kstar t)ᵀ * (Kstar t * Φstar t * S₀))ᵀ *
          linStateTransition Kstar (fun s ↦ W s * N s) t)).trace) volume 0 1 := fun W hW ↦ by
    have hΔ_sq := hW.mul_continuousOn hN_cont
    have hint : IntegrableOn (fun t ↦ (((Kstar t * B t)ᵀ * (W t * N t)) +
        (((Kstar t)ᵀ * (Kstar t * Φstar t * S₀))ᵀ *
          linStateTransition Kstar (fun s ↦ W s * N s) t)).trace) (Icc (0 : ℝ) 1) := by
      simpa only [Pi.add_def, Matrix.trace_add] using
        (hKB_sq.integrableOn_trace_transpose_mul hΔ_sq).add (hF_lin_int _ hΔ_sq)
    exact intervalIntegrable_sub_Icc hint h1_mem
  let φ_cost : L2Rect →ₗ[ℝ] ℝ :=
    { toFun := fun W ↦ ∫ t in (0 : ℝ)..1,
        (((Kstar t * B t)ᵀ * (W.1 t * N t)) +
          (((Kstar t)ᵀ * (Kstar t * Φstar t * S₀))ᵀ *
            linStateTransition Kstar (fun s ↦ W.1 s * N s) t)).trace
      map_add' := fun W₁ W₂ ↦ by
        have hΔ₁ := (W₁.2.mul_continuousOn hN_cont).integrableOn
        have hΔ₂ := (W₂.2.mul_continuousOn hN_cont).integrableOn
        rw [← intervalIntegral.integral_add (hint_fn W₁.1 W₁.2) (hint_fn W₂.1 W₂.2)]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        have hsum_Δ : (fun s ↦ (W₁.1 s + W₂.1 s) * N s) =
            fun s ↦ W₁.1 s * N s + W₂.1 s * N s := by ext s; rw [Matrix.add_mul]
        change (((Kstar t * B t)ᵀ * ((W₁.1 t + W₂.1 t) * N t)) +
          (((Kstar t)ᵀ * (Kstar t * Φstar t * S₀))ᵀ *
            linStateTransition Kstar (fun s ↦ (W₁.1 s + W₂.1 s) * N s) t)).trace = _
        rw [hsum_Δ, linStateTransition_add Kstar hΔ₁ hΔ₂ ht, Matrix.add_mul,
          Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
          Matrix.trace_add, Matrix.trace_add]
        ring
      map_smul' := fun c W ↦ by
        have hsm_Δ : (fun s ↦ (c • W.1 s) * N s) = fun s ↦ c • (W.1 s * N s) := by
          ext s; rw [Matrix.smul_mul]
        change (∫ t in (0 : ℝ)..1,
          (((Kstar t * B t)ᵀ * ((c • W.1 t) * N t)) +
            (((Kstar t)ᵀ * (Kstar t * Φstar t * S₀))ᵀ *
              linStateTransition Kstar (fun s ↦ (c • W.1 s) * N s) t)).trace) = _
        simp_rw [hsm_Δ, linStateTransition_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
          Matrix.trace_smul, intervalIntegral.integral_smul, RingHom.id_apply] }
  have hker : LinearMap.ker L_q ≤ LinearMap.ker φ_cost := by
    intro W hW
    rw [LinearMap.mem_ker] at hW ⊢
    exact integral_trace_eq_zero_of_mem_terminalTangentSubmodule hS₀ hY_c1 hY_rk hN₀ hε hOpt
      W.2 ((Submodule.Quotient.mk_eq_zero T_tan).mp hW)
  obtain ⟨μ, hμ⟩ := exists_linear_multiplier_of_ker_le L_q φ_cost hker
  let ν : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ := μ.comp (Submodule.mkQ T_tan)
  classical
  let P₁ : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ -ν (Matrix.single i j 1)
  have hν_trace : ∀ V : Matrix (Fin n) (Fin n) ℝ, ν V = -(P₁ᵀ * V).trace := fun V ↦ by
    have hV : V = ∑ i : Fin n, ∑ j : Fin n, V i j • Matrix.single i j (1 : ℝ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · intro hi; exact absurd (Finset.mem_univ j) hi
      · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    conv_lhs => rw [hV]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [P₁]; ring
  have hΦ₁_surf : Φstar 1 ∈ terminalSurface S₀ S₁ (Y 0) (Y 1) :=
    ⟨hPair_star.isUnit h1_mem, (hCov.2).symm, (hTr 1 h1_mem).symm⟩
  have hP₁_norm : IsTerminalNormal S₀ S₁ (Y 0) (Y 1) (Φstar 1) P₁ := by
    intro V hV
    have hν0 : ν V = 0 := by
      change μ (Submodule.Quotient.mk V) = 0
      rw [(Submodule.Quotient.mk_eq_zero T_tan).mpr (tangentConeAt_terminalSurface_subset
        hΦ₁_surf hV), map_zero]
    rw [hν_trace] at hν0
    exact neg_eq_zero.mp hν0
  let F_costate : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ -(Kstar t)ᵀ * (Kstar t * Φstar t * S₀)
  let Pstar : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    backwardAffineMatrixODE (fun t ↦ -(Kstar t)ᵀ) F_costate P₁
  have hPstar_one : Pstar 1 = P₁ := backwardAffineMatrixODE_one _ F_costate P₁
  have hPstar_cont : ContinuousOn Pstar (Icc (0 : ℝ) 1) := continuousOn_backwardAffineMatrixODE
  let G_ctrl : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ :=
    fun t ↦ (Kstar t * B t + Pstar t * (Φstar t)ᵀ) * (N t)ᵀ
  have hG_sq : IsSquareIntegrableOn G_ctrl := by
    have hPΦt_cont : ContinuousOn (fun t ↦ Pstar t * (Φstar t)ᵀ) (Icc (0 : ℝ) 1) :=
      continuousOn_matrix_mul hPstar_cont
        ((matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.comp_continuousOn
          hPair_star.continuousOn)
    have hNt_cont : ContinuousOn (fun t ↦ (N t)ᵀ) (Icc (0 : ℝ) 1) :=
      (matrixTransposeCLM (p := Fin (n - m)) (q := Fin n)).continuous.comp_continuousOn hN_cont
    exact (hKB_sq.add (isSquareIntegrableOn_of_continuousOn hPΦt_cont)).mul_continuousOn hNt_cont
  have hG_zero : ∀ W : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ, IsSquareIntegrableOn W →
      (∫ t in (0 : ℝ)..1, ((G_ctrl t)ᵀ * W t).trace) = 0 := by
    intro W hW_sq
    let W_sub : L2Rect := ⟨W, hW_sq⟩
    have hstat := congrArg (fun f : L2Rect →ₗ[ℝ] ℝ ↦ f W_sub) hμ
    change φ_cost W_sub = ν (linStateTransition Kstar (fun t ↦ W t * N t) 1) at hstat
    rw [hν_trace] at hstat
    let Δ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ W t * N t
    have hΔ_sq : IsSquareIntegrableOn Δ := hW_sq.mul_continuousOn hN_cont
    have hibp := trace_terminal_mul_linStateTransition_eq_integral hKstar_sq hΔ_sq hF_int P₁
    have hsum_zero : φ_cost W_sub +
        (∫ t in (0 : ℝ)..1, (((F_costate t)ᵀ * linStateTransition Kstar Δ t) +
          ((Pstar t)ᵀ * (Δ t * stateTransition Kstar t))).trace) = 0 := by
      dsimp only [Pstar]; rw [← hibp, hstat, neg_add_cancel]
    have hi₂ : IntervalIntegrable
        (fun t ↦ (((F_costate t)ᵀ * linStateTransition Kstar Δ t) +
          ((Pstar t)ᵀ * (Δ t * stateTransition Kstar t))).trace) volume 0 1 := by
      have hP_sq := isSquareIntegrableOn_of_continuousOn hPstar_cont
      have hΔΦ_sq := hΔ_sq.mul_continuousOn (continuousOn_stateTransition (K := Kstar))
      have hF_tr_int : IntegrableOn
          (fun t ↦ ((F_costate t)ᵀ * linStateTransition Kstar Δ t).trace) (Icc (0 : ℝ) 1) := by
        refine (hF_lin_int Δ hΔ_sq).neg.congr (Eventually.of_forall fun t ↦ ?_)
        dsimp only [Pi.neg_apply, F_costate]; simp
      have hint_sum : IntegrableOn
          (fun t ↦ (((F_costate t)ᵀ * linStateTransition Kstar Δ t) +
            ((Pstar t)ᵀ * (Δ t * stateTransition Kstar t))).trace) (Icc (0 : ℝ) 1) := by
        simpa only [Pi.add_def, Matrix.trace_add] using
          hF_tr_int.add (hP_sq.integrableOn_trace_transpose_mul hΔΦ_sq)
      exact intervalIntegrable_sub_Icc hint_sum h1_mem
    dsimp only [φ_cost, W_sub, LinearMap.coe_mk, AddHom.coe_mk] at hsum_zero
    rw [← intervalIntegral.integral_add (hint_fn W hW_sq) hi₂] at hsum_zero
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans hsum_zero
    rw [uIcc_of_le zero_le_one] at ht
    have hF_neg : (F_costate t)ᵀ = -((Kstar t)ᵀ * (Kstar t * Φstar t * S₀))ᵀ := by simp [F_costate]
    have hc1 : (((Kstar t * B t) * (N t)ᵀ)ᵀ * W t).trace =
        ((Kstar t * B t)ᵀ * (W t * N t)).trace := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    have hc2 : (((Pstar t * (Φstar t)ᵀ) * (N t)ᵀ)ᵀ * W t).trace =
        ((Pstar t)ᵀ * (W t * N t * stateTransition Kstar t)).trace := by
      calc (((Pstar t * (Φstar t)ᵀ) * (N t)ᵀ)ᵀ * W t).trace
        _ = ((N t * Φstar t) * ((Pstar t)ᵀ * W t)).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = ((Pstar t)ᵀ * W t * (N t * Φstar t)).trace := Matrix.trace_mul_comm _ _
        _ = ((Pstar t)ᵀ * (W t * N t * stateTransition Kstar t)).trace := by
            rw [← hΦ₀_eq t ht]; simp only [Matrix.mul_assoc]
    dsimp only [G_ctrl, φ_cost, W_sub, Δ]
    rw [Matrix.add_mul, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add,
      hc1, hc2, hF_neg, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_neg]
    ring
  have hG_ae_zero := ae_eq_zero_of_integral_trace_transpose_mul_eq_zero hG_sq hG_zero
  let Rstar : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ :=
    problem3OptimalControl S₀ Y N₀ ε Φstar Pstar
  have hR₀_ae_eq : R₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] Rstar := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hKstar_R₀_ae, hG_ae_zero] with t ht hKt hGt
    have hB_pd : (B t).PosDef := posDef_problem3WeightMatrix hS₀.posSemidef hε Φstar t
    have hNB_pd := posDef_nullSpaceCurve_conj hN₀ hB_pd ht
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hNB_pd.isUnit
    have hlin : (M t * B t + Pstar t * (Φstar t)ᵀ) * (N t)ᵀ +
        R₀ t * (N t * B t * (N t)ᵀ) = 0 := by
      calc (M t * B t + Pstar t * (Φstar t)ᵀ) * (N t)ᵀ + R₀ t * (N t * B t * (N t)ᵀ)
        _ = ((M t + R₀ t * N t) * B t + Pstar t * (Φstar t)ᵀ) * (N t)ᵀ := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]; abel
        _ = G_ctrl t := by rw [← problem3Gain_apply, ← hKt]
        _ = 0 := hGt
    have hsolve : R₀ t * (N t * B t * (N t)ᵀ) =
        -(M t * B t + Pstar t * (Φstar t)ᵀ) * (N t)ᵀ := by
      rw [Matrix.neg_mul]; exact eq_neg_of_add_eq_zero_right hlin
    calc R₀ t
      _ = (R₀ t * (N t * B t * (N t)ᵀ)) * (N t * B t * (N t)ᵀ)⁻¹ :=
          (Matrix.mul_nonsing_inv_cancel_right _ _ hdet).symm
      _ = Rstar t := by rw [hsolve]; rfl
  have hRstar_cont : ContinuousOn Rstar (Icc (0 : ℝ) 1) :=
    continuousOn_problem3OptimalControl hS₀.posSemidef hY_c1 hY_rk hN₀ hε
      hPair_star.continuousOn hPstar_cont
  let K_cont : ℝ → Matrix (Fin n) (Fin n) ℝ := problem3Gain Y N₀ Rstar
  have hK_cont : ContinuousOn K_cont (Icc (0 : ℝ) 1) :=
    hM_cont.add (continuousOn_matrix_mul hRstar_cont hN_cont)
  have hK_ae_cont : Kstar =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] K_cont := by
    filter_upwards [hKstar_R₀_ae, hR₀_ae_eq] with t hKt hRt
    rw [hKt, problem3Gain_apply, hRt, ← problem3Gain_apply]
  obtain ⟨_, hΦstar_c1, hKstar_eq, hΦstar_deriv⟩ :=
    eq_and_isC1Curve_of_isStateTransitionPair_of_ae_eq_continuousOn hPair_star hK_cont hK_ae_cont
  have hKstar_cont : ContinuousOn Kstar (Icc (0 : ℝ) 1) := hK_cont.congr fun t ht ↦ hKstar_eq t ht
  have hnegKt_cont : ContinuousOn (fun t ↦ -(Kstar t)ᵀ) (Icc (0 : ℝ) 1) :=
    ((matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.comp_continuousOn hKstar_cont).neg
  have hF_cont : ContinuousOn F_costate (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_mul hnegKt_cont
      (continuousOn_matrix_mul (continuousOn_matrix_mul hKstar_cont hPair_star.continuousOn)
        continuousOn_const)
  obtain ⟨hPstar_c1, hPstar_deriv⟩ := isC1Curve_and_hasDerivWithinAt_backwardAffineMatrixODE
    hnegKt_cont hF_cont P₁
  refine ⟨Rstar, Pstar,
    ⟨hΦstar_c1, hPstar_c1, hRstar_cont, isSquareIntegrableOn_of_continuousOn hRstar_cont⟩,
    ⟨hPair_star.initial, hΦstar_deriv⟩, fun t ht ↦ ⟨hKstar_eq t ht, rfl⟩, fun t ht ↦ ?_,
    ⟨hΦ₁_surf, hPstar_one ▸ hP₁_norm⟩⟩
  refine (hPstar_deriv t ht).congr_deriv ?_
  dsimp only [F_costate, Pstar]; simp only [Matrix.neg_mul, Matrix.mul_add]; abel

/-- **Pontryagin necessary conditions of optimality for Problem 3**:
given $S_0 \in \mathrm{Sym}^+(n)$, a $C^1$ full-column-rank tracer curve $Y$ on $[0, 1]$, an
initial null-space basis $N_0$, $\varepsilon > 0$, and an absolute minimizer `(Kstar, Φstar)`
satisfying `IsOptimalProblem3 S₀ S₁ Y ε Kstar Φstar`, there exist
`Rstar : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ` and `Pstar : ℝ → Matrix (Fin n) (Fin n) ℝ` satisfying
full $C^1$/continuous regularity, the state-transition ODE, the closed-form optimal reduced
control law
$R_t^\star = -(M_t B_t + P_t^\star (\Phi_t^\star)^\top) N_t^\top (N_t B_t N_t^\top)^{-1}$,
the costate ODE $\dot{P}_t^\star = -(K_t^\star)^\top (K_t^\star \Phi_t^\star S_0 + P_t^\star)$,
and the mixed terminal boundary conditions $\Phi_1^\star \in \mathcal{S}$ and
$P_1^\star \perp T_{\Phi_1^\star}\mathcal{S}$. -/
theorem necessary_conditions_problem3 {n m : ℕ}
    {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} {ε : ℝ}
    {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀ ∈ symPosDefSet n) (hY_c1 : IsC1Curve Y)
    (hY_rk : IsFullColumnRankCurve Y) (hN₀ : IsInitialNullBasis (Y 0) N₀)
    (hε : 0 < ε) (hOpt : IsOptimalProblem3 S₀ S₁ Y ε Kstar Φstar) :
    ∃ (Rstar : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ)
      (Pstar : ℝ → Matrix (Fin n) (Fin n) ℝ),
      (IsC1Curve Φstar ∧ IsC1Curve Pstar ∧
        ContinuousOn Rstar (Icc (0 : ℝ) 1) ∧ IsSquareIntegrableOn Rstar) ∧
      (Φstar 0 = 1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φstar (Kstar t * Φstar t) (Icc (0 : ℝ) 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Kstar t = problem3Gain Y N₀ Rstar t ∧
        Rstar t = problem3OptimalControl S₀ Y N₀ ε Φstar Pstar t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt Pstar
          (-(Kstar t)ᵀ * (Kstar t * Φstar t * S₀ + Pstar t)) (Icc (0 : ℝ) 1) t) ∧
      (Φstar 1 ∈ terminalSurface S₀ S₁ (Y 0) (Y 1) ∧
        IsTerminalNormal S₀ S₁ (Y 0) (Y 1) (Φstar 1) (Pstar 1)) :=
  necessary_conditions_problem3Prime hS₀ hY_c1 hY_rk hN₀ hε
    ((isOptimalProblem3_iff_isOptimalProblem3Prime hY_c1 hY_rk hN₀).mp hOpt)

end NecessaryConditions

end Papers.arxiv_2505_01975
