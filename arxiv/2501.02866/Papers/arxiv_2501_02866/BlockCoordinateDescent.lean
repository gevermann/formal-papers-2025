module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory",
   arXiv:2501.02866v1, https://arxiv.org/abs/2501.02866. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_02866.BilinearPrograms
public import Papers.arxiv_2501_02866.StepConstrained

import Mathlib.Analysis.Convex.Function

/-!
# Block Coordinate Descent, Slack Subproblems, and Feasibility Conditions

Formalization of Section 6 (BCD Solution Procedure), Remark 5, and Remark 4 from Balci and Bakolas
(`arXiv:2501.02866v1`) under standard Lean axioms.

## Source correspondence
- `\eqref{eq:bilinear-sample-problem}`–`\eqref{eq:bilinear-sample-iterations}`: biconvexity,
  non-PSD Hessian, and `bcd_alternating_monotone_and_feasible`.
- Remark 5, `\eqref{eq:softBilinearSubProblem1}`–`\eqref{eq:stepBilinearSubProblem2}`:
  `StepBilinearVars.ofBlocks`, subproblem/slack predicates, blockwise convexity, nonemptiness,
  slack recovery, and artificial-infeasibility / literal-iterate counterexamples.
- `\eqref{eq:example-constr-infeasible}`, Remark 4:
  small-`q` infeasibility, componentwise feasibility for `r ≤ q`, and `q`-monotonicity.

## Formalization notes (`arXiv:2501.02866v1`)
- **Line 983 (`\eqref{eq:totalBilinearSubProblem2}`)**: prose writes
  $\mathrm{tr}(\mathbf{C}_{k+1}^\top \boldsymbol{\beta}) \leq \kappa$ instead of
  $\mathrm{tr}(\mathbf{C}_{k+1}^\top \tilde{\boldsymbol{\lambda}}) \leq \kappa$
  (`\eqref{eq:totalBilinearSubProblem2-constr}`, line 987).
- **Lines 1000–1001 (`\eqref{eq:stepBilinearSubProblem2}`)**: display omits
  `\eqref{eq:stepBilinear-constr3}`; a zero-objective literal iterate can violate joint
  feasibility (`stepBilinearSubProblem2_literal_counterexample`).
- **Minor slips**: line 974 cites `\eqref{eq:totalBilinear}` for `\eqref{eq:softBilinear}`; line
  1010 repeats $\mathcal{S}_\mathrm{soft}^1$ for $\mathcal{S}_\mathrm{soft}^2$; lines 1024/1026
  write strict `<` where `≤` suffices.
-/

public section
noncomputable section
open Convexity MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace MatrixOrder ComplexOrder
namespace Papers.arxiv_2501_02866
section LocalHelpers
private lemma weightedNormSq_comb {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) (x y : EuclideanSpace ℝ ι) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    weightedNormSq W (a • x + b • y) ≤ a * weightedNormSq W x + b * weightedNormSq W y := by
  have hd : a * weightedNormSq W x + b * weightedNormSq W y - weightedNormSq W (a • x + b • y) =
      a * b * weightedNormSq W (x - y) := by
    simp only [weightedNormSq_def, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      show b = 1 - a by linarith]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (weightedNormSq_nonneg hW (x - y))]
private lemma psd_fromBlocks_gram {ι κ : Type*} [Finite ι] [Fintype κ] {S : Matrix κ κ ℝ}
    (hS : S.PosSemidef) (A : Matrix ι κ ℝ) :
    (fromBlocks (A * S * Aᵀ) (A * S) (A * S)ᵀ S).PosSemidef := by
  classical
  have := Fintype.ofFinite ι; let C : Matrix (ι ⊕ κ) (κ ⊕ κ) ℝ := fromBlocks A 0 1 0
  rw [show fromBlocks (A * S * Aᵀ) (A * S) (A * S)ᵀ S = C * fromBlocks S 0 0 0 * Cᴴ by
    simp only [C, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, transpose_one,
      transpose_zero, transpose_mul, fromBlocks_multiply, Matrix.mul_zero, Matrix.one_mul,
      Matrix.mul_one, add_zero, (isHermitian_iff_isSymm.mp hS.isHermitian).eq, Matrix.mul_assoc]]
  exact (posSemidef_fromBlocks_diag hS .zero).mul_mul_conjTranspose_same C
private lemma trace_quad_psd {ι κ : Type*} [Fintype ι] [Fintype κ] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (X : Matrix ι κ ℝ) :
    0 ≤ (W * X * S * Xᵀ).trace := by
  classical
  rw [← PosSemidef.sqrt_mul_transpose_sqrt hS, show W * X * (CFC.sqrt S * (CFC.sqrt S)ᵀ) * Xᵀ =
    (W * (X * CFC.sqrt S)) * (X * CFC.sqrt S)ᵀ by simp only [transpose_mul, Matrix.mul_assoc],
    trace_mul_comm, ← Matrix.mul_assoc]
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    (hW.mul_mul_conjTranspose_same (X * CFC.sqrt S)ᵀ).trace_nonneg
private lemma optMeanVal_comb {N n m : ℕ} (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (μ₀ μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : optMeanVal sys cost μ₀ (a • μ₁ + b • μ₂) ≤
      a * optMeanVal sys cost μ₀ μ₁ + b * optMeanVal sys cost μ₀ μ₂ := by
  let u₁ := optMeanControl sys cost μ₀ μ₁; let u₂ := optMeanControl sys cost μ₀ μ₂
  let z u := (gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin u - xRefStack cost
  have hctrl : optMeanControl sys cost μ₀ (a • μ₁ + b • μ₂) = a • u₁ + b • u₂ := by
    ext i; simp only [u₁, u₂, optMeanControl_def, optMeanDual_def, map_add, map_sub, map_smul,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, show b = 1 - a by linarith]
    ring
  have hz : z (a • u₁ + b • u₂) = a • z u₁ + b • z u₂ := by
    ext i; simp only [z, map_add, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, show b = 1 - a by linarith]; ring
  simp only [optMeanVal_def, meanSteeringObj_def]
  rw [hctrl, show (gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin (a • u₁ + b • u₂)
    - xRefStack cost = z (a • u₁ + b • u₂) from rfl, hz]
  linarith [weightedNormSq_comb (posDef_rStack cost).posSemidef u₁ u₂ ha hb hab,
    weightedNormSq_comb (posSemidef_qStack cost) (z u₁) (z u₂) ha hb hab]
private lemma optCovVal_nonneg {N n m : ℕ} {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m) {S₀ Sd : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosDef) (hSd : Sd.PosSemidef) : 0 ≤ optCovVal sys cost S₀ Sd := by
  obtain ⟨L, -, hv⟩ := (isLeast_covSteeringObj hctrl cost hS₀ hSd).1
  rw [← hv, covSteeringObj_def]; exact add_nonneg (trace_quad_psd (posDef_rStack cost).posSemidef
    hS₀.posSemidef L) (trace_quad_psd (posSemidef_qStack cost) hS₀.posSemidef _)
private lemma trace_quad_add_S {ι κ : Type*} [Fintype ι] [Fintype κ] {W : Matrix ι ι ℝ}
    (hW : W.IsSymm) {P : Matrix κ κ ℝ} (hP : P.IsSymm) (X Y : Matrix ι κ ℝ) :
    (W * (X + Y) * P * (X + Y)ᵀ).trace = (W * X * P * Xᵀ).trace + (W * Y * P * Yᵀ).trace +
      2 * (Yᵀ * W * X * P).trace := by
  have h1 : (W * X * P * Yᵀ).trace = (Yᵀ * W * X * P).trace := by
    rw [trace_mul_comm (W * X * P) Yᵀ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have h2 : (W * Y * P * Xᵀ).trace = (Yᵀ * W * X * P).trace := by
    rw [← trace_transpose (W * Y * P * Xᵀ), show (W * Y * P * Xᵀ)ᵀ = (X * P) * (Yᵀ * W) by
      simp only [transpose_mul, transpose_transpose, hW.eq, hP.eq, Matrix.mul_assoc],
      trace_mul_comm (X * P) (Yᵀ * W), ← Matrix.mul_assoc]
  rw [show W * (X + Y) * P * (X + Y)ᵀ = W * X * P * Xᵀ + W * Y * P * Yᵀ + W * X * P * Yᵀ +
      W * Y * P * Xᵀ by
    simp only [transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel,
    trace_add, trace_add, trace_add, h1, h2]; ring
private lemma trace_quad_cong {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (W : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) (G : Matrix κ τ ℝ) (P : Matrix τ τ ℝ) :
    (W * (X * G) * P * (X * G)ᵀ).trace = (Xᵀ * W * X * (G * P * Gᵀ)).trace := by
  rw [show W * (X * G) * P * (X * G)ᵀ = W * X * (G * P * Gᵀ) * Xᵀ by
    simp only [transpose_mul, Matrix.mul_assoc], trace_mul_comm (W * X * (G * P * Gᵀ)) Xᵀ]
  simp only [Matrix.mul_assoc]
private lemma optCovVal_le_covObj {N n m : ℕ} {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m) {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosSemidef) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    optCovVal sys cost S₀ (gmmClosedLoopMat sys L * S₀ * (gmmClosedLoopMat sys L)ᵀ) ≤
      covSteeringObj sys cost S₀ L := by
  let G := gmmClosedLoopMat sys L; let Sd := G * S₀ * Gᵀ
  have hS₀s : S₀.IsSymm := isHermitian_iff_isSymm.mp hS₀.isHermitian
  have hSd : Sd.PosSemidef := by
    simpa only [Sd, conjTranspose_eq_transpose_of_trivial] using hS₀.mul_mul_conjTranspose_same G
  have hopt := (isLeast_covSteeringSdpObj sys cost hS₀ hSd).2 ⟨theta8Mat sys cost * G * S₀,
    mem_twoSidedSdpFeasible_iff.mpr (by
      simpa only [Sd, transpose_mul, Matrix.mul_assoc] using
        psd_fromBlocks_gram hS₀ (theta8Mat sys cost * G)), rfl⟩
  let Gram := controllabilityGramian sys; let A₁ := theta1Mat sys cost * (bnMat sys)ᵀ * Gram⁻¹
  let L₁ := A₁ * G - theta4Mat sys cost; let Δ := L - L₁; let HA := huMat sys * A₁
  let M := meanCovWeightMat sys cost; let B := bnMat sys
  have hBA₁ : B * A₁ = 1 := by simp only [A₁, B, Gram, ← Matrix.mul_assoc,
    bnMat_mul_theta1Mat hctrl cost, bnMat_mul_transpose, mul_nonsing_inv _
    (isControllable_iff.mp hctrl)]
  have hBΔ : B * Δ = 0 := by
    have h4 : B * theta4Mat sys cost = stateTransition sys N 0 := by
      rw [theta4Mat_def, Matrix.mul_add, bnMat_mul_theta2Mat hctrl cost, add_zero, theta3Mat_def,
        show B * (theta1Mat sys cost * ((bnMat sys)ᵀ * Gram⁻¹ * stateTransition sys N 0)) =
          (B * A₁) * stateTransition sys N 0 by simp only [A₁, B, Gram, Matrix.mul_assoc],
        hBA₁, Matrix.one_mul]
    rw [show Δ = L - L₁ from rfl, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, hBA₁,
      Matrix.one_mul, h4]; simp [G, B, gmmClosedLoopMat_def]
  have horth : (Δᵀ * rStack cost * L₁ * S₀).trace +
      ((huMat sys * Δ)ᵀ * qStack cost * (gammaMat sys + huMat sys * L₁) * S₀).trace = 0 := by
    have hMM := mul_nonsing_inv M (isUnit_det_meanCovWeightMat sys cost)
    have hK : rStack cost * L₁ + (huMat sys)ᵀ * qStack cost * (gammaMat sys + huMat sys * L₁) =
        (1 - M * nullProjMat sys cost) * (M * (Bᵀ * Gram⁻¹ * G - theta3Mat sys) +
          (huMat sys)ᵀ * qStack cost * gammaMat sys) := by
      simp only [L₁, A₁, B, M, meanCovWeightMat_def, theta4Mat_def, theta1Mat_def, theta2Mat_def,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc]; abel
    have hP : 1 - M * nullProjMat sys cost = Bᵀ * ((B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹) := by
      rw [nullProjMat_def]; change 1 - M * (M⁻¹ - M⁻¹ * Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹) = _
      rw [Matrix.mul_sub, hMM, sub_sub_cancel]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc M, hMM, Matrix.one_mul]
    rw [show (Δᵀ * rStack cost * L₁ * S₀).trace + ((huMat sys * Δ)ᵀ * qStack cost *
        (gammaMat sys + huMat sys * L₁) * S₀).trace = (Δᵀ * (rStack cost * L₁ +
        (huMat sys)ᵀ * qStack cost * (gammaMat sys + huMat sys * L₁)) * S₀).trace by
      simp only [transpose_mul, Matrix.mul_add, Matrix.add_mul, trace_add, Matrix.mul_assoc],
      hK, hP, Matrix.mul_assoc Bᵀ, ← Matrix.mul_assoc Δᵀ, ← transpose_mul B Δ, hBΔ,
      transpose_zero, Matrix.zero_mul, Matrix.zero_mul, trace_zero]
  have hΔ_nn : 0 ≤ (rStack cost * Δ * S₀ * Δᵀ).trace +
      (qStack cost * (huMat sys * Δ) * S₀ * (huMat sys * Δ)ᵀ).trace :=
    add_nonneg (trace_quad_psd (posDef_rStack cost).posSemidef hS₀ Δ)
      (trace_quad_psd (posSemidef_qStack cost) hS₀ (huMat sys * Δ))
  have hR := trace_quad_add_S (isSymm_rStack cost) hS₀s (A₁ * G) (-theta4Mat sys cost)
  have hQ := trace_quad_add_S (isSymm_qStack cost) hS₀s (HA * G) (theta5Mat sys cost)
  simp only [← sub_eq_add_neg, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, trace_neg,
    trace_quad_cong (rStack cost) A₁ G S₀, trace_quad_cong (qStack cost) HA G S₀,
    show G * S₀ * Gᵀ = Sd from rfl] at hR hQ
  have hR4 := trace_quad_cong (rStack cost) (theta4Mat sys cost) 1 S₀
  have hQ5 := trace_quad_cong (qStack cost) (theta5Mat sys cost) 1 S₀
  simp only [Matrix.mul_one, Matrix.one_mul, transpose_one] at hR4 hQ5
  rw [hR4] at hR; rw [hQ5] at hQ
  have h6 : (A₁ᵀ * rStack cost * A₁ * Sd).trace + (HAᵀ * qStack cost * HA * Sd).trace =
      (theta6Mat sys cost * Sd).trace := by
    rw [← trace_add, ← Matrix.add_mul]; congr 2; simp only [A₁, HA, theta6Mat_def, Gram,
      meanCovWeightMat_def, transpose_mul, transpose_transpose, show (Gram⁻¹)ᵀ = Gram⁻¹ by
        rw [transpose_nonsing_inv, (isSymm_controllabilityGramian sys).eq],
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have h7 : ((theta4Mat sys cost)ᵀ * rStack cost * theta4Mat sys cost * S₀).trace +
      ((theta5Mat sys cost)ᵀ * qStack cost * theta5Mat sys cost * S₀).trace =
      (theta7Mat sys cost * S₀).trace := by rw [← trace_add, ← Matrix.add_mul, ← theta7Mat_def]
  have h8 : ((theta5Mat sys cost)ᵀ * qStack cost * (HA * G) * S₀).trace -
      ((theta4Mat sys cost)ᵀ * rStack cost * (A₁ * G) * S₀).trace =
      (theta8Mat sys cost * G * S₀).trace := by
    rw [← trace_sub]; congr 1; simp only [theta8Mat_def, HA, A₁, Gram, Matrix.sub_mul,
      Matrix.mul_assoc]
  have hSt_L₁ : gammaMat sys + huMat sys * L₁ = HA * G + theta5Mat sys cost := by
    simp only [L₁, HA, theta5Mat_def, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hL : L = L₁ + Δ := by simp [Δ]
  rw [covSteeringSdpObj_def, trace_add, trace_transpose] at hopt
  rw [covSteeringObj_def, show gammaMat sys + huMat sys * L = (gammaMat sys + huMat sys * L₁) +
      huMat sys * Δ by rw [hL, Matrix.mul_add]; abel, hL,
    trace_quad_add_S (isSymm_rStack cost) hS₀s L₁ Δ,
    trace_quad_add_S (isSymm_qStack cost) hS₀s _ (huMat sys * Δ), ← hL, hSt_L₁]
  rw [hSt_L₁] at horth; change (rStack cost * L₁ * S₀ * L₁ᵀ).trace = _ at hR
  change optCovVal sys cost S₀ Sd ≤ _ at hopt; linarith
private lemma sum_fin_pad {q q' : ℕ} (hqq' : q ≤ q') (f : Fin q' → ℝ) (g : Fin q → ℝ)
    (hl : ∀ j : Fin q, f (Fin.castLE hqq' j) = g j) (hr : ∀ j : Fin q', q ≤ j.val → f j = 0) :
    ∑ j : Fin q', f j = ∑ j : Fin q, g j := by
  let e : Fin (q + (q' - q)) ≃ Fin q' := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add, Finset.sum_congr rfl fun j _ ↦ by
      rw [show e (Fin.castAdd (q' - q) j) = Fin.castLE hqq' j from Fin.ext rfl, hl j],
    Finset.sum_eq_zero fun j _ ↦ hr _ (by simp [e]), add_zero]
private lemma buresEpi_comb {n : ℕ} {μd μ₁ μ₂ : EuclideanSpace ℝ (Fin n)}
    {S₁ S₂ Sd Y₁ Y₂ : Matrix (Fin n) (Fin n) ℝ} {t₁ t₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h1 : ‖μd - μ₁‖ ^ 2 + S₁.trace + Sd.trace + (Y₁ + Y₁ᵀ).trace ≤ t₁)
    (h2 : ‖μd - μ₂‖ ^ 2 + S₂.trace + Sd.trace + (Y₂ + Y₂ᵀ).trace ≤ t₂) :
    ‖μd - (a • μ₁ + b • μ₂)‖ ^ 2 + (a • S₁ + b • S₂).trace + Sd.trace +
      ((a • Y₁ + b • Y₂) + (a • Y₁ + b • Y₂)ᵀ).trace ≤ a * t₁ + b * t₂ := by
  have hn := weightedNormSq_comb Matrix.PosSemidef.one (μd - μ₁) (μd - μ₂) ha hb hab
  simp only [weightedNormSq_one, transpose_add, transpose_smul, trace_add, trace_smul,
    smul_eq_mul] at hn h1 h2 ⊢
  rw [show μd - (a • μ₁ + b • μ₂) = a • (μd - μ₁) + b • (μd - μ₂) by
    ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      show b = 1 - a by linarith]; ring]
  nlinarith [hn, h1, h2, show a * Sd.trace + b * Sd.trace = Sd.trace by rw [← add_mul, hab,
    one_mul]]
private lemma fromBlocks_comb {ι κ : Type*} {A₁ A₂ : Matrix ι ι ℝ} {B₁ B₂ : Matrix ι κ ℝ}
    {C : Matrix κ κ ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : (Matrix.fromBlocks A₁ B₁ B₁ᵀ C).PosSemidef)
    (h2 : (Matrix.fromBlocks A₂ B₂ B₂ᵀ C).PosSemidef) :
    (Matrix.fromBlocks (a • A₁ + b • A₂) (a • B₁ + b • B₂) (a • B₁ + b • B₂)ᵀ C).PosSemidef := by
  rw [show fromBlocks (a • A₁ + b • A₂) (a • B₁ + b • B₂) (a • B₁ + b • B₂)ᵀ C =
    a • fromBlocks A₁ B₁ B₁ᵀ C + b • fromBlocks A₂ B₂ B₂ᵀ C by
    simp [fromBlocks_smul, fromBlocks_add, ← add_smul, hab]]; exact (h1.smul ha).add (h2.smul hb)
private lemma affineCov_comb {ι κ τ : Type*} [Fintype κ] [Fintype τ] {S₁ S₂ : Matrix ι ι ℝ}
    {Y₁ Y₂ : Matrix κ τ ℝ} {M₁ M₂ : Matrix κ κ ℝ} {C₀ : Matrix ι ι ℝ} {A : Matrix ι τ ℝ}
    {B : Matrix ι κ ℝ} {a b : ℝ} (hab : a + b = 1)
    (h1 : S₁ = C₀ + A * Y₁ᵀ * Bᵀ + B * Y₁ * Aᵀ + B * M₁ * Bᵀ)
    (h2 : S₂ = C₀ + A * Y₂ᵀ * Bᵀ + B * Y₂ * Aᵀ + B * M₂ * Bᵀ) :
    a • S₁ + b • S₂ = C₀ + A * (a • Y₁ + b • Y₂)ᵀ * Bᵀ +
      B * (a • Y₁ + b • Y₂) * Aᵀ + B * (a • M₁ + b • M₂) * Bᵀ := by
  rw [h1, h2]; ext i j; simp only [transpose_add, transpose_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    show b = 1 - a by linarith]; ring
end LocalHelpers
section BiconvexAndAbstractBcd

/-- For each fixed `x : ℝ`, `y ↦ x * y` is convex on `Set.univ`. -/
theorem convexOn_mul_fix_left (x : ℝ) : ConvexOn ℝ Set.univ (fun y : ℝ ↦ x * y) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq <| by simp only [smul_eq_mul]; ring⟩
/-- For each fixed `y : ℝ`, `x ↦ x * y` is convex on `Set.univ`. -/
theorem convexOn_mul_fix_right (y : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x * y) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq <| by simp only [smul_eq_mul]; ring⟩
/-- The constant Hessian `[[0, 1], [1, 0]]` of `(x, y) ↦ x * y` is not positive semidefinite. -/
theorem hessian_mul_not_posSemidef :
    ¬ (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0).PosSemidef := by
  intro h; have hv := h.dotProduct_mulVec_nonneg (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1)
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hv; norm_num at hv
/-- The bilinear product `(x, y) ↦ x * y` is not jointly convex on `ℝ × ℝ`. -/
theorem not_convexOn_mul : ¬ ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  intro h; have hc := h.2 (Set.mem_univ ((1 : ℝ), (-1 : ℝ))) (Set.mem_univ ((-1 : ℝ), (1 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc; norm_num at hc
/-- Abstract two-block BCD preserves joint feasibility `C` and yields an `Antitone` objective. -/
theorem bcd_alternating_monotone_and_feasible {X Y : Type*} (F₀ : X → Y → ℝ) (C : Set (X × Y))
    (x : ℕ → X) (y : ℕ → Y) (h0 : (x 0, y 0) ∈ C)
    (hx : ∀ k, (x (k + 1), y k) ∈ C ∧ IsMinOn (fun x' ↦ F₀ x' (y k)) {x' | (x', y k) ∈ C}
      (x (k + 1))) (hy : ∀ k, (x (k + 1), y (k + 1)) ∈ C ∧
      IsMinOn (fun y' ↦ F₀ (x (k + 1)) y') {y' | (x (k + 1), y') ∈ C} (y (k + 1))) :
    (∀ k, (x k, y k) ∈ C ∧ F₀ (x (k + 1)) (y (k + 1)) ≤ F₀ (x (k + 1)) (y k) ∧
      F₀ (x (k + 1)) (y k) ≤ F₀ (x k) (y k)) ∧ Antitone (fun k ↦ F₀ (x k) (y k)) := by
  have hf : ∀ k, (x k, y k) ∈ C := fun k ↦ match k with | 0 => h0 | k + 1 => (hy k).1
  exact ⟨fun k ↦ ⟨hf k, (hy k).2 (hx k).1, (hx k).2 (hf k)⟩,
    antitone_nat_of_succ_le fun k ↦ ((hy k).2 (hx k).1).trans ((hx k).2 (hf k))⟩

end BiconvexAndAbstractBcd
section SubproblemDefs
variable {N n m r q t : ℕ}
/-- Assemble a `StepBilinearVars` tuple from `StepBlock1` and `SoftBlock2`. -/
def StepBilinearVars.ofBlocks (b1 : StepBlock1 N n m r q t) (b2 : SoftBlock2 r q t) :
    StepBilinearVars N n m r q t := ⟨b1, b2.lamTilde, b2.beta, b2.pN⟩
theorem StepBilinearVars.ofBlocks_def (b1 : StepBlock1 N n m r q t) (b2 : SoftBlock2 r q t) :
    StepBilinearVars.ofBlocks b1 b2 = ⟨b1, b2.lamTilde, b2.beta, b2.pN⟩ := by rfl
@[simp, grind =] theorem StepBilinearVars.ofBlocks_b1 (b1 : StepBlock1 N n m r q t)
    (b2 : SoftBlock2 r q t) : (StepBilinearVars.ofBlocks b1 b2).b1 = b1 := by rfl
@[simp, grind =] theorem StepBilinearVars.ofBlocks_lamTilde (b1 : StepBlock1 N n m r q t)
    (b2 : SoftBlock2 r q t) : (StepBilinearVars.ofBlocks b1 b2).lamTilde = b2.lamTilde := by rfl
@[simp, grind =] theorem StepBilinearVars.ofBlocks_beta (b1 : StepBlock1 N n m r q t)
    (b2 : SoftBlock2 r q t) : (StepBilinearVars.ofBlocks b1 b2).beta = b2.beta := by rfl
@[simp, grind =] theorem StepBilinearVars.ofBlocks_pN (b1 : StepBlock1 N n m r q t)
    (b2 : SoftBlock2 r q t) : (StepBilinearVars.ofBlocks b1 b2).pN = b2.pN := by rfl
/-- First BCD subproblem feasibility for total-cost-constrained GMM steering. -/
def IsTotalBilinearSubProblem1Feasible (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (κ : ℝ) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (b2_fixed : SoftBlock2 r q t)
    (b1 : SoftBlock1 r q t n) : Prop :=
  IsSoftBilinearBlock1Feasible sys cost g₀ gd b1 ∧ (b1.Cᵀ * b2_fixed.lamTilde).trace ≤ κ
/-- Second BCD subproblem feasibility for total-cost-constrained GMM steering. -/
def IsTotalBilinearSubProblem2Feasible (κ : ℝ) (g₀ : GaussianMixture r n)
    (gd : GaussianMixture t n) (b1_fixed : SoftBlock1 r q t n) (b2 : SoftBlock2 r q t) : Prop :=
  IsSoftBilinearBlock2Feasible g₀ gd b2 ∧ (b1_fixed.Cᵀ * b2.lamTilde).trace ≤ κ
/-- Structural equality and SDP constraints on `StepBlock1`. -/
def IsStepBlock1StructFeasible (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (gd : GaussianMixture t n) (b1 : StepBlock1 N n m r q t) : Prop :=
  (∀ i j, b1.muN j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
    (bnMat sys).toEuclideanLin (b1.uBar i j)) ∧ (∀ i j, ‖gd.means j - b1.muN i‖ ^ 2 +
    (b1.SigmaN i).trace + (gd.covs j).trace + (b1.Ybures i j + (b1.Ybures i j)ᵀ).trace ≤
    b1.T i j) ∧ (∀ i j, (fromBlocks (b1.SigmaN i) (b1.Ybures i j) (b1.Ybures i j)ᵀ
    (gd.covs j)).PosSemidef) ∧ (∀ i j, b1.SigmaN j = stateTransition sys N 0 * g₀.covs i *
    (stateTransition sys N 0)ᵀ + stateTransition sys N 0 * (b1.Yctrl i j)ᵀ * (bnMat sys)ᵀ +
    bnMat sys * b1.Yctrl i j * (stateTransition sys N 0)ᵀ + bnMat sys * b1.Mctrl i j *
    (bnMat sys)ᵀ) ∧ (∀ i j, b1.SigmaTraj i j = gammaMat sys * g₀.covs i * (gammaMat sys)ᵀ +
    gammaMat sys * (b1.Yctrl i j)ᵀ * (huMat sys)ᵀ + huMat sys * b1.Yctrl i j * (gammaMat sys)ᵀ +
    huMat sys * b1.Mctrl i j * (huMat sys)ᵀ) ∧ (∀ i j,
    (fromBlocks (b1.Mctrl i j) (b1.Yctrl i j) (b1.Yctrl i j)ᵀ (g₀.covs i)).PosSemidef)
/-- First BCD subproblem feasibility for step-cost-constrained GMM steering. -/
def IsStepBilinearSubProblem1Feasible (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (κ : Fin N → ℝ) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (b2_fixed : SoftBlock2 r q t) (b1 : StepBlock1 N n m r q t) : Prop :=
  IsStepBlock1StructFeasible sys g₀ gd b1 ∧ ∀ k, ∑ i, ∑ j, b2_fixed.lamTilde i j *
    stepConvexStageCost sys cost κ k (g₀.means i) (b1.uBar i j) (b1.Mctrl i j)
      (b1.SigmaTraj i j) ≤ 1
/-- Repaired second BCD subproblem feasibility for step-cost-constrained GMM steering. -/
def IsStepBilinearSubProblem2Feasible (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (κ : Fin N → ℝ) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (b1_fixed : StepBlock1 N n m r q t) (b2 : SoftBlock2 r q t) : Prop :=
  IsSoftBilinearBlock2Feasible g₀ gd b2 ∧ ∀ k, ∑ i, ∑ j, b2.lamTilde i j * stepConvexStageCost
    sys cost κ k (g₀.means i) (b1_fixed.uBar i j) (b1_fixed.Mctrl i j)
    (b1_fixed.SigmaTraj i j) ≤ 1
/-- Literal second BCD subproblem predicate omitting the stage-cost coupling inequality. -/
def IsStepBilinearSubProblem2LiteralFeasible (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (b2 : SoftBlock2 r q t) : Prop := IsSoftBilinearBlock2Feasible g₀ gd b2
/-- Slack helper feasibility predicate for block 1 of the total-cost bilinear program. -/
def IsTotalSlackSubProblem1Feasible (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (b2_fixed : SoftBlock2 r q t)
    (b1 : SoftBlock1 r q t n) (sSlack : ℝ) : Prop :=
  IsSoftBilinearBlock1Feasible sys cost g₀ gd b1 ∧ (b1.Cᵀ * b2_fixed.lamTilde).trace ≤ sSlack
/-- Slack helper feasibility predicate for block 2 of the total-cost bilinear program. -/
def IsTotalSlackSubProblem2Feasible (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (b1_fixed : SoftBlock1 r q t n) (b2 : SoftBlock2 r q t) (sSlack : ℝ) : Prop :=
  IsSoftBilinearBlock2Feasible g₀ gd b2 ∧ (b1_fixed.Cᵀ * b2.lamTilde).trace ≤ sSlack
/-- Slack helper feasibility predicate for block 1 of the step-cost bilinear program. -/
def IsStepSlackSubProblem1Feasible (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (κ : Fin N → ℝ) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (b2_fixed : SoftBlock2 r q t) (b1 : StepBlock1 N n m r q t) (sSlack : ℝ) : Prop :=
  IsStepBlock1StructFeasible sys g₀ gd b1 ∧ ∀ k, ∑ i, ∑ j, b2_fixed.lamTilde i j *
    stepConvexStageCost sys cost κ k (g₀.means i) (b1.uBar i j) (b1.Mctrl i j)
      (b1.SigmaTraj i j) ≤ sSlack
/-- Slack helper feasibility predicate for block 2 of the step-cost bilinear program. -/
def IsStepSlackSubProblem2Feasible (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (κ : Fin N → ℝ) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (b1_fixed : StepBlock1 N n m r q t) (b2 : SoftBlock2 r q t) (sSlack : ℝ) : Prop :=
  IsSoftBilinearBlock2Feasible g₀ gd b2 ∧ ∀ k, ∑ i, ∑ j, b2.lamTilde i j * stepConvexStageCost
    sys cost κ k (g₀.means i) (b1_fixed.uBar i j) (b1_fixed.Mctrl i j)
    (b1_fixed.SigmaTraj i j) ≤ sSlack
section SubproblemIff
variable {sys : LinearDynamics N n m} {cost : QuadraticCost N n m}
  {g₀ : GaussianMixture r n} {gd : GaussianMixture t n}
@[simp, grind =] theorem isTotalBilinearSubProblem1Feasible_iff {κ : ℝ}
    {b2_fixed : SoftBlock2 r q t} {b1 : SoftBlock1 r q t n} :
    IsTotalBilinearSubProblem1Feasible sys cost κ g₀ gd b2_fixed b1 ↔
      IsSoftBilinearBlock1Feasible sys cost g₀ gd b1 ∧ (b1.Cᵀ * b2_fixed.lamTilde).trace ≤ κ :=
  Iff.rfl
@[simp, grind =] theorem isTotalBilinearSubProblem2Feasible_iff {κ : ℝ}
    {b1_fixed : SoftBlock1 r q t n} {b2 : SoftBlock2 r q t} :
    IsTotalBilinearSubProblem2Feasible κ g₀ gd b1_fixed b2 ↔
      IsSoftBilinearBlock2Feasible g₀ gd b2 ∧ (b1_fixed.Cᵀ * b2.lamTilde).trace ≤ κ := Iff.rfl
@[simp, grind =] theorem isStepBlock1StructFeasible_iff {b1 : StepBlock1 N n m r q t} :
    IsStepBlock1StructFeasible sys g₀ gd b1 ↔ (∀ i j, b1.muN j =
      (stateTransition sys N 0).toEuclideanLin (g₀.means i) + (bnMat sys).toEuclideanLin
      (b1.uBar i j)) ∧ (∀ i j, ‖gd.means j - b1.muN i‖ ^ 2 + (b1.SigmaN i).trace +
      (gd.covs j).trace + (b1.Ybures i j + (b1.Ybures i j)ᵀ).trace ≤ b1.T i j) ∧ (∀ i j,
      (fromBlocks (b1.SigmaN i) (b1.Ybures i j) (b1.Ybures i j)ᵀ (gd.covs j)).PosSemidef) ∧
      (∀ i j, b1.SigmaN j = stateTransition sys N 0 * g₀.covs i * (stateTransition sys N 0)ᵀ +
      stateTransition sys N 0 * (b1.Yctrl i j)ᵀ * (bnMat sys)ᵀ + bnMat sys * b1.Yctrl i j *
      (stateTransition sys N 0)ᵀ + bnMat sys * b1.Mctrl i j * (bnMat sys)ᵀ) ∧ (∀ i j,
      b1.SigmaTraj i j = gammaMat sys * g₀.covs i * (gammaMat sys)ᵀ + gammaMat sys *
      (b1.Yctrl i j)ᵀ * (huMat sys)ᵀ + huMat sys * b1.Yctrl i j * (gammaMat sys)ᵀ + huMat sys *
      b1.Mctrl i j * (huMat sys)ᵀ) ∧ (∀ i j, (fromBlocks (b1.Mctrl i j) (b1.Yctrl i j)
      (b1.Yctrl i j)ᵀ (g₀.covs i)).PosSemidef) := Iff.rfl
@[simp, grind =] theorem isStepBilinearSubProblem1Feasible_iff {κ : Fin N → ℝ}
    {b2_fixed : SoftBlock2 r q t} {b1 : StepBlock1 N n m r q t} :
    IsStepBilinearSubProblem1Feasible sys cost κ g₀ gd b2_fixed b1 ↔
      IsStepBlock1StructFeasible sys g₀ gd b1 ∧ ∀ k, ∑ i, ∑ j, b2_fixed.lamTilde i j *
        stepConvexStageCost sys cost κ k (g₀.means i) (b1.uBar i j) (b1.Mctrl i j)
          (b1.SigmaTraj i j) ≤ 1 := Iff.rfl
@[simp, grind =] theorem isStepBilinearSubProblem2Feasible_iff {κ : Fin N → ℝ}
    {b1_fixed : StepBlock1 N n m r q t} {b2 : SoftBlock2 r q t} :
    IsStepBilinearSubProblem2Feasible sys cost κ g₀ gd b1_fixed b2 ↔
      IsSoftBilinearBlock2Feasible g₀ gd b2 ∧ ∀ k, ∑ i, ∑ j, b2.lamTilde i j * stepConvexStageCost
        sys cost κ k (g₀.means i) (b1_fixed.uBar i j) (b1_fixed.Mctrl i j)
        (b1_fixed.SigmaTraj i j) ≤ 1 := Iff.rfl
@[simp, grind =] theorem isStepBilinearSubProblem2LiteralFeasible_iff {b2 : SoftBlock2 r q t} :
    IsStepBilinearSubProblem2LiteralFeasible g₀ gd b2 ↔
      IsSoftBilinearBlock2Feasible g₀ gd b2 := Iff.rfl
@[simp, grind =] theorem isTotalSlackSubProblem1Feasible_iff {b2_fixed : SoftBlock2 r q t}
    {b1 : SoftBlock1 r q t n} {sSlack : ℝ} : IsTotalSlackSubProblem1Feasible sys cost g₀ gd
      b2_fixed b1 sSlack ↔ IsSoftBilinearBlock1Feasible sys cost g₀ gd b1 ∧
      (b1.Cᵀ * b2_fixed.lamTilde).trace ≤ sSlack := Iff.rfl
@[simp, grind =] theorem isTotalSlackSubProblem2Feasible_iff {b1_fixed : SoftBlock1 r q t n}
    {b2 : SoftBlock2 r q t} {sSlack : ℝ} : IsTotalSlackSubProblem2Feasible g₀ gd b1_fixed b2
      sSlack ↔ IsSoftBilinearBlock2Feasible g₀ gd b2 ∧ (b1_fixed.Cᵀ * b2.lamTilde).trace ≤
      sSlack := Iff.rfl
@[simp, grind =] theorem isStepSlackSubProblem1Feasible_iff {κ : Fin N → ℝ}
    {b2_fixed : SoftBlock2 r q t} {b1 : StepBlock1 N n m r q t} {sSlack : ℝ} :
    IsStepSlackSubProblem1Feasible sys cost κ g₀ gd b2_fixed b1 sSlack ↔
      IsStepBlock1StructFeasible sys g₀ gd b1 ∧ ∀ k, ∑ i, ∑ j, b2_fixed.lamTilde i j *
        stepConvexStageCost sys cost κ k (g₀.means i) (b1.uBar i j) (b1.Mctrl i j)
          (b1.SigmaTraj i j) ≤ sSlack := Iff.rfl
@[simp, grind =] theorem isStepSlackSubProblem2Feasible_iff {κ : Fin N → ℝ}
    {b1_fixed : StepBlock1 N n m r q t} {b2 : SoftBlock2 r q t} {sSlack : ℝ} :
    IsStepSlackSubProblem2Feasible sys cost κ g₀ gd b1_fixed b2 sSlack ↔
      IsSoftBilinearBlock2Feasible g₀ gd b2 ∧ ∀ k, ∑ i, ∑ j, b2.lamTilde i j * stepConvexStageCost
        sys cost κ k (g₀.means i) (b1_fixed.uBar i j) (b1_fixed.Mctrl i j)
        (b1_fixed.SigmaTraj i j) ≤ sSlack := Iff.rfl
end SubproblemIff
end SubproblemDefs
section BlockwiseConvexity
variable {N n m r q t : ℕ}
/-- With `b2` fixed, `b1 ↦ softBilinearObj κ ⟨b1, b2⟩` is convex on `Set.univ`. -/
theorem convexOn_softBilinearObj_block1 (κ : ℝ) (b2 : SoftBlock2 r q t) :
    ConvexOn ℝ Set.univ (fun b1 : SoftBlock1 r q t n ↦ softBilinearObj κ ⟨b1, b2⟩) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq <| by simp [softBilinearObj_def, transpose_add,
    transpose_smul, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul]; ring⟩
/-- With `b1` fixed, `b2 ↦ softBilinearObj κ ⟨b1, b2⟩` is convex on `Set.univ`. -/
theorem convexOn_softBilinearObj_block2 (κ : ℝ) (b1 : SoftBlock1 r q t n) :
    ConvexOn ℝ Set.univ (fun b2 : SoftBlock2 r q t ↦ softBilinearObj κ ⟨b1, b2⟩) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq <| by
    simp [softBilinearObj_def, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul]; ring⟩
/-- The first-block SDP epigraph constraint set of the soft bilinear program is convex. -/
theorem convex_isSoftBilinearBlock1Feasible (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) :
    Convex ℝ {b1 : SoftBlock1 r q t n | IsSoftBilinearBlock1Feasible sys cost g₀ gd b1} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq, isSoftBilinearBlock1Feasible_iff] at hx hy ⊢
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ buresEpi_comb ha hb hab (hx.2.2.1 i j)
    (hy.2.2.1 i j), fun i j ↦ fromBlocks_comb ha hb hab (hx.2.2.2 i j) (hy.2.2.2 i j)⟩
  · have hlin : covSteeringSdpObj sys cost (g₀.covs i) (a • x.SigmaN j + b • y.SigmaN j)
        (a • x.L i j + b • y.L i j) = a * covSteeringSdpObj sys cost (g₀.covs i) (x.SigmaN j)
        (x.L i j) + b * covSteeringSdpObj sys cost (g₀.covs i) (y.SigmaN j) (y.L i j) := by
      simp only [covSteeringSdpObj_def, Matrix.mul_add, Matrix.mul_smul, transpose_add,
        transpose_smul, trace_add, trace_smul, smul_eq_mul, show b = 1 - a by linarith]; ring
    simp only [SoftBlock1.add_muN, SoftBlock1.smul_muN, SoftBlock1.add_SigmaN,
      SoftBlock1.smul_SigmaN, SoftBlock1.add_L, SoftBlock1.smul_L, SoftBlock1.add_C,
      SoftBlock1.smul_C, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    nlinarith [optMeanVal_comb sys cost (g₀.means i) (x.muN j) (y.muN j) ha hb hab, hlin,
      hx.1 i j, hy.1 i j]
  · rw [mem_twoSidedSdpFeasible_iff]; simp only [SoftBlock1.add_SigmaN, SoftBlock1.smul_SigmaN,
      SoftBlock1.add_L, SoftBlock1.smul_L, Pi.add_apply, Pi.smul_apply, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact fromBlocks_comb ha hb hab (mem_twoSidedSdpFeasible_iff.mp (hx.2.1 i j))
      (mem_twoSidedSdpFeasible_iff.mp (hy.2.1 i j))
/-- The second-block transportation polytope `{b2 | IsSoftBilinearBlock2Feasible g₀ gd b2}` is
convex. -/
theorem convex_isSoftBilinearBlock2Feasible (g₀ : GaussianMixture r n)
    (gd : GaussianMixture t n) :
    Convex ℝ {b2 : SoftBlock2 r q t | IsSoftBilinearBlock2Feasible g₀ gd b2} := by
  intro x hx y hy a b ha hb hab; rw [Set.mem_ofPred_eq, isSoftBilinearBlock2Feasible_iff,
    mem_transportPolytope_iff, mem_transportPolytope_iff] at hx hy ⊢
  have hs : ∀ {ι : Type} [Fintype ι] {f g : ι → ℝ} {sf sg : ℝ}, ∑ k, f k = sf → ∑ k, g k = sg →
      ∑ k, (a * f k + b * g k) = a * sf + b * sg := fun hf hg ↦ by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hf, hg]
  refine ⟨⟨fun i j ↦ add_nonneg (mul_nonneg ha (hx.1.1 i j)) (mul_nonneg hb (hy.1.1 i j)),
      fun i ↦ by simpa [← add_mul, hab] using hs (hx.1.2.1 i) (hy.1.2.1 i),
      fun j ↦ by simpa using hs (hx.1.2.2 j) (hy.1.2.2 j)⟩,
    ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hx.2.1 i j)) (mul_nonneg hb (hy.2.1 i j)),
      fun i ↦ by simpa using hs (hx.2.2.1 i) (hy.2.2.1 i),
      fun j ↦ by simpa [← add_mul, hab] using hs (hx.2.2.2 j) (hy.2.2.2 j)⟩⟩
/-- With `b2` fixed, `b1 ↦ totalBilinearObj ⟨b1, b2⟩` is convex on `Set.univ`. -/
theorem convexOn_totalBilinearObj_block1 (b2 : SoftBlock2 r q t) :
    ConvexOn ℝ Set.univ (fun b1 : SoftBlock1 r q t n ↦ totalBilinearObj ⟨b1, b2⟩) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq <| by simp [totalBilinearObj_def,
    transpose_add, transpose_smul, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul]⟩
/-- With `b1` fixed, `b2 ↦ totalBilinearObj ⟨b1, b2⟩` is convex on `Set.univ`. -/
theorem convexOn_totalBilinearObj_block2 (b1 : SoftBlock1 r q t n) :
    ConvexOn ℝ Set.univ (fun b2 : SoftBlock2 r q t ↦ totalBilinearObj ⟨b1, b2⟩) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq <| by
    simp [totalBilinearObj_def, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul]⟩
/-- The feasible set `{b1 | IsTotalBilinearSubProblem1Feasible ... b2_fixed b1}` is convex. -/
theorem convex_totalBilinearSubProblem1Feasible (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (κ : ℝ) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (b2_fixed : SoftBlock2 r q t) : Convex ℝ {b1 : SoftBlock1 r q t n |
      IsTotalBilinearSubProblem1Feasible sys cost κ g₀ gd b2_fixed b1} :=
  fun _ hx _ hy a b ha hb hab ↦ ⟨convex_isSoftBilinearBlock1Feasible sys cost g₀ gd hx.1 hy.1 ha
    hb hab, by simp only [SoftBlock1.add_C, SoftBlock1.smul_C, transpose_add, transpose_smul,
    Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]; nlinarith [hx.2, hy.2,
    show a * κ + b * κ = κ by rw [← add_mul, hab, one_mul]]⟩
/-- The feasible set `{b2 | IsTotalBilinearSubProblem2Feasible κ g₀ gd b1_fixed b2}` is convex. -/
theorem convex_totalBilinearSubProblem2Feasible (κ : ℝ) (g₀ : GaussianMixture r n)
    (gd : GaussianMixture t n) (b1_fixed : SoftBlock1 r q t n) : Convex ℝ {b2 : SoftBlock2 r q t |
      IsTotalBilinearSubProblem2Feasible κ g₀ gd b1_fixed b2} :=
  fun _ hx _ hy a b ha hb hab ↦ ⟨convex_isSoftBilinearBlock2Feasible g₀ gd hx.1 hy.1 ha hb hab, by
    simp only [SoftBlock2.add_lamTilde, SoftBlock2.smul_lamTilde, Matrix.mul_add, Matrix.mul_smul,
      trace_add, trace_smul, smul_eq_mul]; nlinarith [hx.2, hy.2, show a * κ + b * κ = κ by
      rw [← add_mul, hab, one_mul]]⟩
/-- With `b2` fixed, `b1 ↦ stepBilinearObj (StepBilinearVars.ofBlocks b1 b2)` is convex on
`Set.univ`. -/
theorem convexOn_stepBilinearObj_block1 (b2 : SoftBlock2 r q t) : ConvexOn ℝ Set.univ
    (fun b1 : StepBlock1 N n m r q t ↦ stepBilinearObj (StepBilinearVars.ofBlocks b1 b2)) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq <| by
    simp [stepBilinearObj_def, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul]⟩
/-- With `b1` fixed, `b2 ↦ stepBilinearObj (StepBilinearVars.ofBlocks b1 b2)` is convex on
`Set.univ`. -/
theorem convexOn_stepBilinearObj_block2 (b1 : StepBlock1 N n m r q t) : ConvexOn ℝ Set.univ
    (fun b2 : SoftBlock2 r q t ↦ stepBilinearObj (StepBilinearVars.ofBlocks b1 b2)) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq <| by simp [stepBilinearObj_def,
    transpose_add, transpose_smul, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul]⟩
private lemma convex_isStepBlock1StructFeasible (sys : LinearDynamics N n m)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) :
    Convex ℝ {b1 : StepBlock1 N n m r q t | IsStepBlock1StructFeasible sys g₀ gd b1} := by
  intro x hx y hy a b ha hb hab; rw [Set.mem_ofPred_eq, isStepBlock1StructFeasible_iff] at hx hy ⊢
  refine ⟨fun i j ↦ ?_, fun i j ↦ buresEpi_comb ha hb hab (hx.2.1 i j) (hy.2.1 i j),
    fun i j ↦ fromBlocks_comb ha hb hab (hx.2.2.1 i j) (hy.2.2.1 i j),
    fun i j ↦ affineCov_comb hab (hx.2.2.2.1 i j) (hy.2.2.2.1 i j),
    fun i j ↦ affineCov_comb hab (hx.2.2.2.2.1 i j) (hy.2.2.2.2.1 i j),
    fun i j ↦ fromBlocks_comb ha hb hab (hx.2.2.2.2.2 i j) (hy.2.2.2.2.2 i j)⟩
  simp only [StepBlock1.add_muN, StepBlock1.smul_muN, StepBlock1.add_uBar, StepBlock1.smul_uBar,
    Pi.add_apply, Pi.smul_apply, map_add, map_smul, hx.1 i j, hy.1 i j]; ext k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, show b = 1 - a by linarith]; ring
private lemma stepStageCost_comb (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    {κ : Fin N → ℝ} (hκ : ∀ k, 0 ≤ κ k) (k : Fin N) (μ₀ : EuclideanSpace ℝ (Fin n))
    (u₁ u₂ : EuclideanSpace ℝ (Fin N × Fin m)) (M₁ M₂ : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)
    (S₁ S₂ : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    stepConvexStageCost sys cost κ k μ₀ (a • u₁ + b • u₂) (a • M₁ + b • M₂) (a • S₁ + b • S₂) ≤
      a * stepConvexStageCost sys cost κ k μ₀ u₁ M₁ S₁ +
        b * stepConvexStageCost sys cost κ k μ₀ u₂ M₂ S₂ := by
  have hk := one_div_nonneg.mpr (hκ k); let Pu := projControl N m k
  let Px := projState N n k.castSucc; let z u := Px.toEuclideanLin
    ((gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin u) - cost.xRef k.castSucc
  have h1 := weightedNormSq_comb ((cost.posDef_R k).posSemidef.smul hk)
    (Pu.toEuclideanLin u₁) (Pu.toEuclideanLin u₂) ha hb hab
  have h2 := weightedNormSq_comb ((cost.posSemidef_Q k.castSucc).smul hk) (z u₁) (z u₂) ha hb hab
  simp only [stepConvexStageCost_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
  rw [show Pu.toEuclideanLin (a • u₁ + b • u₂) = a • Pu.toEuclideanLin u₁ +
      b • Pu.toEuclideanLin u₂ by rw [map_add, map_smul, map_smul],
    show Px.toEuclideanLin ((gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin
        (a • u₁ + b • u₂)) - cost.xRef k.castSucc = a • z u₁ + b • z u₂ by
      ext i; simp [z, show b = 1 - a by linarith]; ring]
  dsimp only [Pu, Px, z] at h1 h2 ⊢; linarith [h1, h2]
/-- Under `∀ k, 0 ≤ κ k` and `∀ i j, 0 ≤ b2_fixed.lamTilde i j`, the feasible set of the first
step-cost BCD subproblem is convex. -/
theorem convex_stepBilinearSubProblem1Feasible (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) {κ : Fin N → ℝ} (hκ : ∀ k, 0 ≤ κ k) (g₀ : GaussianMixture r n)
    (gd : GaussianMixture t n) {b2_fixed : SoftBlock2 r q t}
    (hlam : ∀ i j, 0 ≤ b2_fixed.lamTilde i j) : Convex ℝ {b1 : StepBlock1 N n m r q t |
      IsStepBilinearSubProblem1Feasible sys cost κ g₀ gd b2_fixed b1} := by
  intro x hx y hy a b ha hb hab; rw [Set.mem_ofPred_eq, isStepBilinearSubProblem1Feasible_iff]
  at hx hy ⊢; refine ⟨convex_isStepBlock1StructFeasible sys g₀ gd hx.1 hy.1 ha hb hab, fun k ↦ ?_⟩
  refine le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
    simpa only [StepBlock1.add_uBar, StepBlock1.smul_uBar, StepBlock1.add_Mctrl,
      StepBlock1.smul_Mctrl, StepBlock1.add_SigmaTraj, StepBlock1.smul_SigmaTraj, Pi.add_apply,
      Pi.smul_apply] using mul_le_mul_of_nonneg_left (stepStageCost_comb sys cost hκ k
      (g₀.means i) (x.uBar i j) (y.uBar i j) (x.Mctrl i j) (y.Mctrl i j) (x.SigmaTraj i j)
      (y.SigmaTraj i j) ha hb hab) (hlam i j)) ?_
  simp only [mul_add, mul_left_comm _ a, mul_left_comm _ b, Finset.sum_add_distrib,
    ← Finset.mul_sum]; nlinarith [hx.2 k, hy.2 k, show a * 1 + b * 1 = 1 by linarith]
/-- The feasible set `{b2 | IsStepBilinearSubProblem2Feasible ... b1_fixed b2}` is convex. -/
theorem convex_stepBilinearSubProblem2Feasible (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (κ : Fin N → ℝ) (g₀ : GaussianMixture r n)
    (gd : GaussianMixture t n) (b1_fixed : StepBlock1 N n m r q t) :
    Convex ℝ {b2 : SoftBlock2 r q t |
      IsStepBilinearSubProblem2Feasible sys cost κ g₀ gd b1_fixed b2} :=
  fun _ hx _ hy a b ha hb hab ↦ ⟨convex_isSoftBilinearBlock2Feasible g₀ gd hx.1 hy.1 ha hb hab,
    fun k ↦ by simp only [SoftBlock2.add_lamTilde, SoftBlock2.smul_lamTilde, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum]; nlinarith [hx.2 k, hy.2 k, show a * 1 + b * 1 = 1 by linarith]⟩
end BlockwiseConvexity
section SubproblemFeasibilityAndSlacks
variable {N n m r q t : ℕ} {sys : LinearDynamics N n m} {cost : QuadraticCost N n m}
  {g₀ : GaussianMixture r n} {gd : GaussianMixture t n} {sSlack : ℝ}
/-- The first BCD subproblem of the soft-constrained bilinear program is always nonempty. -/
theorem nonempty_isSoftBilinearBlock1Feasible (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) :
    {b1 : SoftBlock1 r q t n | IsSoftBilinearBlock1Feasible sys cost g₀ gd b1}.Nonempty :=
  let ⟨b1, _, _, hf, _, _⟩ :=
    exists_softBilinear_tight_update sys cost g₀ gd 0 0 (fun _ ↦ Matrix.PosSemidef.zero)
  ⟨b1, hf⟩
/-- The second BCD subproblem of the soft bilinear program is nonempty when `0 < q`. -/
theorem nonempty_isSoftBilinearBlock2Feasible (hq : 0 < q) (g₀ : GaussianMixture r n)
    (gd : GaussianMixture t n) :
    {b2 : SoftBlock2 r q t | IsSoftBilinearBlock2Feasible g₀ gd b2}.Nonempty := by
  let pN : Fin q → ℝ := Pi.single ⟨0, hq⟩ 1
  have hpN : IsWeightVec pN :=
    ⟨fun _ ↦ by simp only [pN, Pi.single_apply]; positivity, by simp [pN]⟩
  exact ⟨⟨Matrix.vecMulVec g₀.realWeights pN, Matrix.vecMulVec pN gd.realWeights, pN⟩,
    isSoftBilinearBlock2Feasible_iff.mpr ⟨vecMulVec_mem_transportPolytope
      g₀.isWeightVec_realWeights hpN, vecMulVec_mem_transportPolytope hpN
      gd.isWeightVec_realWeights⟩⟩
/-- Total-cost slack recovery for block 1 (`sSlack ≤ κ`). -/
theorem isTotalBilinearSubProblem1Feasible_of_slack {κ : ℝ} {b2_fixed : SoftBlock2 r q t}
    {b1 : SoftBlock1 r q t n} (h : IsTotalSlackSubProblem1Feasible sys cost g₀ gd b2_fixed b1
      sSlack) (hs : sSlack ≤ κ) :
    IsTotalBilinearSubProblem1Feasible sys cost κ g₀ gd b2_fixed b1 := ⟨h.1, h.2.trans hs⟩
/-- Total-cost slack recovery for block 2 (`sSlack ≤ κ`). -/
theorem isTotalBilinearSubProblem2Feasible_of_slack {κ : ℝ} {b1_fixed : SoftBlock1 r q t n}
    {b2 : SoftBlock2 r q t} (h : IsTotalSlackSubProblem2Feasible g₀ gd b1_fixed b2 sSlack)
    (hs : sSlack ≤ κ) :
    IsTotalBilinearSubProblem2Feasible κ g₀ gd b1_fixed b2 := ⟨h.1, h.2.trans hs⟩
/-- Joint total-cost feasibility from block-1 slack `sSlack ≤ κ` and a feasible block 2. -/
theorem isTotalBilinearFeasible_of_totalSlack1 {κ : ℝ} {b2_fixed : SoftBlock2 r q t}
    {b1 : SoftBlock1 r q t n} (h1 : IsTotalSlackSubProblem1Feasible sys cost g₀ gd b2_fixed b1
      sSlack) (h2 : IsSoftBilinearBlock2Feasible g₀ gd b2_fixed) (hs : sSlack ≤ κ) :
    IsTotalBilinearFeasible sys cost κ g₀ gd ⟨b1, b2_fixed⟩ :=
  isTotalBilinearFeasible_iff.mpr ⟨isSoftBilinearFeasible_iff.mpr ⟨h1.1, h2⟩, h1.2.trans hs⟩
/-- Joint total-cost feasibility from block-2 slack `sSlack ≤ κ` and a feasible block 1. -/
theorem isTotalBilinearFeasible_of_totalSlack2 {κ : ℝ} {b1_fixed : SoftBlock1 r q t n}
    {b2 : SoftBlock2 r q t} (h2 : IsTotalSlackSubProblem2Feasible g₀ gd b1_fixed b2 sSlack)
    (h1 : IsSoftBilinearBlock1Feasible sys cost g₀ gd b1_fixed) (hs : sSlack ≤ κ) :
    IsTotalBilinearFeasible sys cost κ g₀ gd ⟨b1_fixed, b2⟩ :=
  isTotalBilinearFeasible_iff.mpr ⟨isSoftBilinearFeasible_iff.mpr ⟨h1, h2.1⟩, h2.2.trans hs⟩
/-- Step-cost slack recovery for block 1 (`sSlack ≤ 1`). -/
theorem isStepBilinearSubProblem1Feasible_of_slack {κ : Fin N → ℝ} {b2_fixed : SoftBlock2 r q t}
    {b1 : StepBlock1 N n m r q t} (h : IsStepSlackSubProblem1Feasible sys cost κ g₀ gd b2_fixed b1
      sSlack) (hs : sSlack ≤ 1) :
    IsStepBilinearSubProblem1Feasible sys cost κ g₀ gd b2_fixed b1 :=
  ⟨h.1, fun k ↦ (h.2 k).trans hs⟩
/-- Step-cost slack recovery for block 2 (`sSlack ≤ 1`). -/
theorem isStepBilinearSubProblem2Feasible_of_slack {κ : Fin N → ℝ}
    {b1_fixed : StepBlock1 N n m r q t} {b2 : SoftBlock2 r q t}
    (h : IsStepSlackSubProblem2Feasible sys cost κ g₀ gd b1_fixed b2 sSlack) (hs : sSlack ≤ 1) :
    IsStepBilinearSubProblem2Feasible sys cost κ g₀ gd b1_fixed b2 :=
  ⟨h.1, fun k ↦ (h.2 k).trans hs⟩
/-- Joint step-cost bilinear feasibility from block-1 slack `sSlack ≤ 1` and feasible block 2. -/
theorem isStepBilinearFeasible_of_stepSlack1 {κ : Fin N → ℝ} {b2_fixed : SoftBlock2 r q t}
    {b1 : StepBlock1 N n m r q t} (h1 : IsStepSlackSubProblem1Feasible sys cost κ g₀ gd b2_fixed b1
      sSlack) (h2 : IsSoftBilinearBlock2Feasible g₀ gd b2_fixed) (hs : sSlack ≤ 1) :
    IsStepBilinearFeasible sys cost κ g₀ gd (StepBilinearVars.ofBlocks b1 b2_fixed) := by
  rcases h1 with ⟨⟨hm, hB, hY, hSN, hST, hM⟩, hst⟩; rw [isSoftBilinearBlock2Feasible_iff] at h2
  exact isStepBilinearFeasible_iff.mpr ⟨h2.1, h2.2, hm, hB, hY, hSN, hST, hM,
    fun k ↦ (hst k).trans hs⟩
/-- Joint step-cost bilinear feasibility from block-2 slack `sSlack ≤ 1` and feasible block 1. -/
theorem isStepBilinearFeasible_of_stepSlack2 {κ : Fin N → ℝ} {b1_fixed : StepBlock1 N n m r q t}
    {b2 : SoftBlock2 r q t} (h2 : IsStepSlackSubProblem2Feasible sys cost κ g₀ gd b1_fixed b2
      sSlack) (h1 : IsStepBlock1StructFeasible sys g₀ gd b1_fixed) (hs : sSlack ≤ 1) :
    IsStepBilinearFeasible sys cost κ g₀ gd (StepBilinearVars.ofBlocks b1_fixed b2) := by
  rcases h1 with ⟨hm, hB, hY, hSN, hST, hM⟩
  rw [isStepSlackSubProblem2Feasible_iff, isSoftBilinearBlock2Feasible_iff] at h2
  exact isStepBilinearFeasible_iff.mpr ⟨h2.1.1, h2.1.2, hm, hB, hY, hSN, hST, hM,
    fun k ↦ (h2.2 k).trans hs⟩
end SubproblemFeasibilityAndSlacks
section Proposition4AndMonoQ
variable {N n m r q t : ℕ}
private def diagPN (g₀ : GaussianMixture r n) (q : ℕ) : Fin q → ℝ :=
  fun j ↦ if h : j.val < r then g₀.realWeights ⟨j.val, h⟩ else 0
private def diagLam (g₀ : GaussianMixture r n) (q : ℕ) : Matrix (Fin r) (Fin q) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then g₀.realWeights i else 0
private def diagMuN (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (uTilde : Fin r → EuclideanSpace ℝ (Fin N × Fin m)) (q : ℕ) :
    Fin q → EuclideanSpace ℝ (Fin n) := fun j ↦ if h : j.val < r then
  (stateTransition sys N 0).toEuclideanLin (g₀.means ⟨j.val, h⟩) +
    (bnMat sys).toEuclideanLin (uTilde ⟨j.val, h⟩) else 0
private def diagSigmaN (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (LTilde : Fin r → Matrix (Fin N × Fin m) (Fin n) ℝ) (q : ℕ) :
    Fin q → Matrix (Fin n) (Fin n) ℝ := fun j ↦ if h : j.val < r then
  gmmClosedLoopMat sys (LTilde ⟨j.val, h⟩) * g₀.covs ⟨j.val, h⟩ *
    (gmmClosedLoopMat sys (LTilde ⟨j.val, h⟩))ᵀ else 0
private lemma diagSigmaN_psd (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (LTilde : Fin r → Matrix (Fin N × Fin m) (Fin n) ℝ) (q : ℕ) (j : Fin q) :
    (diagSigmaN sys g₀ LTilde q j).PosSemidef := by
  dsimp only [diagSigmaN]; split_ifs with hj
  exacts [by simpa only [conjTranspose_eq_transpose_of_trivial] using
    (g₀.posSemidef ⟨j.val, hj⟩).mul_mul_conjTranspose_same _, .zero]
private lemma diagLam_row {r q n : ℕ} (hrq : r ≤ q) (g₀ : GaussianMixture r n) (f : Fin q → ℝ)
    (i : Fin r) : ∑ j, diagLam g₀ q i j * f j = g₀.realWeights i * f (Fin.castLE hrq i) := by
  rw [Finset.sum_eq_single (Fin.castLE hrq i) (fun j _ h ↦ by
    simp [diagLam, show i.val ≠ j.val from fun hv ↦ h (Fin.ext hv.symm)])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [diagLam]
private lemma diag_polytope (hrq : r ≤ q) (g₀ : GaussianMixture r n) :
    diagLam g₀ q ∈ transportPolytope g₀.realWeights (diagPN g₀ q) := by
  rw [mem_transportPolytope_iff]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [diagLam, Matrix.of_apply]; split_ifs
    exacts [g₀.isWeightVec_realWeights.nonneg i, le_rfl]
  · simpa using diagLam_row hrq g₀ (fun _ ↦ 1) i
  · dsimp only [diagPN]; split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j.val, hj⟩ (fun i _ h ↦ by
        simp [diagLam, show i.val ≠ j.val from fun hv ↦ h (Fin.ext hv)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [diagLam]
    · exact Finset.sum_eq_zero fun i _ ↦ by
        simp [diagLam, show i.val ≠ j.val from fun h ↦ hj (h ▸ i.isLt)]
/-- Sufficient componentwise feasibility condition for the total-cost-constrained bilinear
program when `r ≤ q`. -/
theorem exists_isTotalBilinearFeasible_of_le {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m) (κ : ℝ)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (hrq : r ≤ q)
    (uTilde : Fin r → EuclideanSpace ℝ (Fin N × Fin m))
    (LTilde : Fin r → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (hle : ∀ i, meanSteeringObj sys cost (g₀.means i) (uTilde i) +
      covSteeringObj sys cost (g₀.covs i) (LTilde i) ≤ κ) :
    ∃ S : SoftBilinearVars r q t n, IsTotalBilinearFeasible sys cost κ g₀ gd S := by
  have hlam := diag_polytope hrq g₀
  have hpN := isWeightVec_of_mem_transportPolytope_right g₀.isWeightVec_realWeights hlam
  obtain ⟨b1, -, -, hb1, hC_eq, -⟩ := exists_softBilinear_tight_update sys cost g₀ gd
    (diagMuN sys g₀ uTilde q) (diagSigmaN sys g₀ LTilde q) (diagSigmaN_psd sys g₀ LTilde q)
  refine ⟨⟨b1, ⟨diagLam g₀ q, Matrix.vecMulVec (diagPN g₀ q) gd.realWeights, diagPN g₀ q⟩⟩,
    isTotalBilinearFeasible_iff.mpr ⟨isSoftBilinearFeasible_iff.mpr ⟨hb1,
      isSoftBilinearBlock2Feasible_iff.mpr ⟨hlam, vecMulVec_mem_transportPolytope hpN
        gd.isWeightVec_realWeights⟩⟩, ?_⟩⟩
  rw [trace_transpose_mul_eq_discreteOMTObj, discreteOMTObj_def]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, g₀.isWeightVec_realWeights.sum_eq_one, one_mul])
  rw [diagLam_row hrq g₀ (b1.C i) i]
  have hm := (isLeast_meanSteeringObj hctrl cost (g₀.means i)
    (diagMuN sys g₀ uTilde q (Fin.castLE hrq i))).2 ⟨uTilde i, mem_meanSteeringFeasible_iff.mpr
      (by simp only [diagMuN, Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]), rfl⟩
  have hc := optCovVal_le_covObj hctrl cost (g₀.posSemidef i) (LTilde i)
  rw [show gmmClosedLoopMat sys (LTilde i) * g₀.covs i * (gmmClosedLoopMat sys (LTilde i))ᵀ =
    diagSigmaN sys g₀ LTilde q (Fin.castLE hrq i) by
    simp only [diagSigmaN, Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]] at hc
  exact mul_le_mul_of_nonneg_left ((hC_eq i _).symm ▸ (add_le_add hm hc).trans (hle i))
    (g₀.isWeightVec_realWeights.nonneg i)
/-- Sufficient componentwise stage-cost feasibility condition for the step-cost-constrained
bilinear program when `r ≤ q` and `g₀.IsPosDef`. -/
theorem exists_isStepBilinearFeasible_of_le {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m) {κ : Fin N → ℝ} (hκ : ∀ k, 0 < κ k)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) (gd : GaussianMixture t n) (hrq : r ≤ q)
    (uTilde : Fin r → EuclideanSpace ℝ (Fin N × Fin m))
    (LTilde : Fin r → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (hle : ∀ i k, stepExpectedAffineCost sys cost k (g₀.means i) (g₀.covs i)
      (uTilde i) (LTilde i) ≤ κ k) :
    ∃ S : StepBilinearVars N n m r q t, IsStepBilinearFeasible sys cost κ g₀ gd S := by
  classical
  have hlam := diag_polytope hrq g₀; have hPSD := diagSigmaN_psd sys g₀ LTilde q
  have hpN := isWeightVec_of_mem_transportPolytope_right g₀.isWeightVec_realWeights hlam
  let muN := diagMuN sys g₀ uTilde q; let SigmaN := diagSigmaN sys g₀ LTilde q
  choose Loff hLoff using fun i j ↦ (isLeast_covSteeringObj hctrl cost (hg₀ i) (hPSD j)).1
  let uBar i j := if i.val = j.val then uTilde i else optMeanControl sys cost (g₀.means i) (muN j)
  let Lij i j := if i.val = j.val then LTilde i else Loff i j
  let S : StepBilinearVars N n m r q t :=
    { b1 := { T := Matrix.of fun i j ↦ ‖gd.means j - muN i‖ ^ 2 + (SigmaN i).trace +
                (gd.covs j).trace, muN := muN, SigmaN := SigmaN, Ybures := 0, uBar := uBar,
              Mctrl := fun i j ↦ Lij i j * g₀.covs i * (Lij i j)ᵀ, Yctrl := fun i j ↦
                Lij i j * g₀.covs i, SigmaTraj := fun i j ↦ (gammaMat sys + huMat sys *
                Lij i j) * g₀.covs i * (gammaMat sys + huMat sys * Lij i j)ᵀ }
      lamTilde := diagLam g₀ q, beta := Matrix.vecMulVec (diagPN g₀ q) gd.realWeights,
      pN := diagPN g₀ q }
  have hS0 : ∀ i, (g₀.covs i).IsSymm := fun i ↦ isHermitian_iff_isSymm.mp (hg₀ i).isHermitian
  refine ⟨S, isStepBilinearFeasible_iff.mpr ⟨hlam, vecMulVec_mem_transportPolytope hpN
    gd.isWeightVec_realWeights, fun i j ↦ ?_, fun _ _ ↦ by simp [S], fun i j ↦ by
      simpa only [S, Pi.zero_apply, transpose_zero] using
        posSemidef_fromBlocks_diag (hPSD i) (gd.posSemidef j), fun i j ↦ ?_, fun i j ↦ by
      dsimp only [S]; simp only [transpose_add, transpose_mul, (hS0 i).eq, Matrix.add_mul,
        Matrix.mul_add, Matrix.mul_assoc]; abel,
    fun i j ↦ psd_fromBlocks_gram (hg₀ i).posSemidef (Lij i j), fun k ↦ ?_⟩⟩
  · dsimp only [S, uBar]; split_ifs with hij
    · simp only [muN, diagMuN, hij ▸ i.isLt, ↓reduceDIte,
        show (⟨j.val, hij ▸ i.isLt⟩ : Fin r) = i from Fin.ext hij.symm]
    · exact mem_meanSteeringFeasible_iff.mp
        (optMeanControl_mem_meanSteeringFeasible hctrl cost (g₀.means i) (muN j))
  · have hcov : SigmaN j =
        gmmClosedLoopMat sys (Lij i j) * g₀.covs i * (gmmClosedLoopMat sys (Lij i j))ᵀ := by
      dsimp only [Lij]; split_ifs with hij
      · simp only [SigmaN, diagSigmaN, hij ▸ i.isLt, ↓reduceDIte,
          show (⟨j.val, hij ▸ i.isLt⟩ : Fin r) = i from Fin.ext hij.symm]
      · exact mem_covSteeringFeasible_iff.mp (hLoff i j).1
    dsimp only [S]; rw [hcov, gmmClosedLoopMat_def]; simp only [transpose_add, transpose_mul,
      (hS0 i).eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  · refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq g₀.isWeightVec_realWeights.sum_eq_one
    rw [diagLam_row hrq g₀ (fun j ↦ stepConvexStageCost sys cost κ k (g₀.means i)
      (S.b1.uBar i j) (S.b1.Mctrl i j) (S.b1.SigmaTraj i j)) i]
    dsimp only [S, uBar, Lij]; simp only [show i.val = (Fin.castLE hrq i).val from rfl,
      ↓reduceIte, stepConvexStageCost_eq_one_div_mul_stepExpectedAffineCost]
    have hle1 : (1 / κ k) * stepExpectedAffineCost sys cost k (g₀.means i) (g₀.covs i)
        (uTilde i) (LTilde i) ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (hκ k)]; exact hle i k
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hle1 (g₀.isWeightVec_realWeights.nonneg i)
private def padIdx {q q' : ℕ} (hq : 0 < q) (j : Fin q') : Fin q :=
  if h : j.val < q then ⟨j.val, h⟩ else ⟨0, hq⟩
private def padB2 {r q q' t : ℕ} (b2 : SoftBlock2 r q t) : SoftBlock2 r q' t :=
  { lamTilde := Matrix.of fun i j ↦ if h : j.val < q then b2.lamTilde i ⟨j.val, h⟩ else 0
    beta := Matrix.of fun j k ↦ if h : j.val < q then b2.beta ⟨j.val, h⟩ k else 0
    pN := fun j ↦ if h : j.val < q then b2.pN ⟨j.val, h⟩ else 0 }
private lemma padB2_feas {r q q' t n : ℕ} (hqq' : q ≤ q') {g₀ : GaussianMixture r n}
    {gd : GaussianMixture t n} {b2 : SoftBlock2 r q t}
    (hb2 : IsSoftBilinearBlock2Feasible g₀ gd b2) :
    IsSoftBilinearBlock2Feasible g₀ gd (padB2 (q' := q') b2) := by
  rw [isSoftBilinearBlock2Feasible_iff, mem_transportPolytope_iff, mem_transportPolytope_iff]
    at hb2 ⊢
  refine ⟨⟨fun i j ↦ by dsimp [padB2]; split_ifs with h; exacts [hb2.1.1 i ⟨j.val, h⟩, le_rfl],
      fun i ↦ (sum_fin_pad hqq' _ (b2.lamTilde i) (fun j ↦ by simp [padB2, j.isLt])
        (fun j hj ↦ by simp [padB2, Nat.not_lt.mpr hj])).trans (hb2.1.2.1 i), fun j ↦ by
        dsimp only [padB2]; split_ifs with hj
        · simpa only [← hb2.1.2.2 ⟨j.val, hj⟩] using Finset.sum_congr rfl fun i _ ↦ by simp [hj]
        · exact Finset.sum_eq_zero fun i _ ↦ by simp [hj]⟩,
    ⟨fun j k ↦ by dsimp [padB2]; split_ifs with h; exacts [hb2.2.1 ⟨j.val, h⟩ k, le_rfl],
      fun j ↦ by
        dsimp only [padB2]; split_ifs with hj
        · simpa only [← hb2.2.2.1 ⟨j.val, hj⟩] using Finset.sum_congr rfl fun k _ ↦ by simp [hj]
        · exact Finset.sum_eq_zero fun k _ ↦ by simp [hj],
      fun k ↦ (sum_fin_pad hqq' _ (fun j ↦ b2.beta j k) (fun j ↦ by simp [padB2, j.isLt])
        (fun j hj ↦ by simp [padB2, Nat.not_lt.mpr hj])).trans (hb2.2.2.2 k)⟩⟩
private lemma sum_padB2_lam {r q q' t : ℕ} (hq : 0 < q) (hqq' : q ≤ q') (b2 : SoftBlock2 r q t)
    (f : Fin r → Fin q → ℝ) : ∑ i, ∑ j, (padB2 (q' := q') b2).lamTilde i j * f i (padIdx hq j)
      = ∑ i, ∑ j, b2.lamTilde i j * f i j :=
  Finset.sum_congr rfl fun i _ ↦ sum_fin_pad hqq' _ _ (fun j ↦ by simp [padB2, padIdx, j.isLt])
    (fun j hj ↦ by simp [padB2, Nat.not_lt.mpr hj])
private lemma sum_padB2_beta {r q q' t : ℕ} (hq : 0 < q) (hqq' : q ≤ q') (b2 : SoftBlock2 r q t)
    (f : Fin q → Fin t → ℝ) : ∑ j, ∑ k, (padB2 (q' := q') b2).beta j k * f (padIdx hq j) k =
      ∑ j, ∑ k, b2.beta j k * f j k :=
  sum_fin_pad hqq' _ _ (fun j ↦ Finset.sum_congr rfl fun k _ ↦ by simp [padB2, padIdx, j.isLt])
    (fun j hj ↦ Finset.sum_eq_zero fun k _ ↦ by simp [padB2, Nat.not_lt.mpr hj])
/-- Monotonicity of total-cost bilinear feasibility and optimal value in `q ≤ q'` (`0 < q`). -/
theorem totalBilinear_feasible_mono_q {sys : LinearDynamics N n m} {cost : QuadraticCost N n m}
    {κ : ℝ} {g₀ : GaussianMixture r n} {gd : GaussianMixture t n} {q q' : ℕ}
    (hq : 0 < q) (hqq' : q ≤ q') {S : SoftBilinearVars r q t n}
    (hS : IsTotalBilinearFeasible sys cost κ g₀ gd S) : ∃ S' : SoftBilinearVars r q' t n,
      IsTotalBilinearFeasible sys cost κ g₀ gd S' ∧ totalBilinearObj S' = totalBilinearObj S := by
  obtain ⟨hS_soft, htrC⟩ := isTotalBilinearFeasible_iff.mp hS
  obtain ⟨hb1, hb2⟩ := isSoftBilinearFeasible_iff.mp hS_soft; let idx := padIdx (q' := q') hq
  let b1' : SoftBlock1 r q' t n :=
    { C := Matrix.of fun i j ↦ S.b1.C i (idx j), T := Matrix.of fun j k ↦ S.b1.T (idx j) k,
      L := fun i j ↦ S.b1.L i (idx j), Y := fun j k ↦ S.b1.Y (idx j) k,
      muN := fun j ↦ S.b1.muN (idx j), SigmaN := fun j ↦ S.b1.SigmaN (idx j) }
  rw [isSoftBilinearBlock1Feasible_iff] at hb1
  refine ⟨⟨b1', padB2 (q' := q') S.b2⟩, isTotalBilinearFeasible_iff.mpr
      ⟨isSoftBilinearFeasible_iff.mpr ⟨isSoftBilinearBlock1Feasible_iff.mpr
        ⟨fun i j ↦ hb1.1 i (idx j), fun i j ↦ hb1.2.1 i (idx j), fun j k ↦ hb1.2.2.1 (idx j) k,
          fun j k ↦ hb1.2.2.2 (idx j) k⟩, padB2_feas hqq' hb2⟩, ?_⟩, ?_⟩
  · rw [trace_transpose_mul_eq_discreteOMTObj, discreteOMTObj_def] at htrC ⊢
    simpa only [b1', idx, Matrix.of_apply, sum_padB2_lam hq hqq' S.b2 S.b1.C] using htrC
  · simp only [totalBilinearObj_def, trace_transpose_mul_eq_discreteOMTObj, discreteOMTObj_def,
      b1', idx, Matrix.of_apply]; exact sum_padB2_beta hq hqq' S.b2 S.b1.T
/-- Monotonicity of step-cost bilinear feasibility and optimal value in `q ≤ q'` (`0 < q`). -/
theorem stepBilinear_feasible_mono_q {sys : LinearDynamics N n m} {cost : QuadraticCost N n m}
    {κ : Fin N → ℝ} {g₀ : GaussianMixture r n} {gd : GaussianMixture t n} {q q' : ℕ}
    (hq : 0 < q) (hqq' : q ≤ q') {S : StepBilinearVars N n m r q t}
    (hS : IsStepBilinearFeasible sys cost κ g₀ gd S) : ∃ S' : StepBilinearVars N n m r q' t,
      IsStepBilinearFeasible sys cost κ g₀ gd S' ∧ stepBilinearObj S' = stepBilinearObj S := by
  rcases isStepBilinearFeasible_iff.mp hS with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  let idx := padIdx (q' := q') hq; let b2 : SoftBlock2 r q t := ⟨S.lamTilde, S.beta, S.pN⟩
  let b1' : StepBlock1 N n m r q' t :=
    { T := Matrix.of fun j k ↦ S.b1.T (idx j) k, muN := fun j ↦ S.b1.muN (idx j),
      SigmaN := fun j ↦ S.b1.SigmaN (idx j), Ybures := fun j k ↦ S.b1.Ybures (idx j) k,
      uBar := fun i j ↦ S.b1.uBar i (idx j), Mctrl := fun i j ↦ S.b1.Mctrl i (idx j),
      Yctrl := fun i j ↦ S.b1.Yctrl i (idx j), SigmaTraj := fun i j ↦ S.b1.SigmaTraj i (idx j) }
  have hb2' := isSoftBilinearBlock2Feasible_iff.mp
    (padB2_feas (b2 := b2) hqq' (isSoftBilinearBlock2Feasible_iff.mpr ⟨h1, h2⟩))
  exact ⟨StepBilinearVars.ofBlocks b1' (padB2 (q' := q') b2), isStepBilinearFeasible_iff.mpr
      ⟨hb2'.1, hb2'.2, fun i j ↦ h3 i (idx j), fun j k ↦ h4 (idx j) k, fun j k ↦ h5 (idx j) k,
        fun i j ↦ h6 i (idx j), fun i j ↦ h7 i (idx j), fun i j ↦ h8 i (idx j), fun k ↦
        (sum_padB2_lam hq hqq' b2 (fun i j ↦ stepConvexStageCost sys cost κ k (g₀.means i)
          (S.b1.uBar i j) (S.b1.Mctrl i j) (S.b1.SigmaTraj i j))).symm ▸ h9 k⟩, by
    simp only [stepBilinearObj_eq_discreteOMTObj, discreteOMTObj_def,
      StepBilinearVars.ofBlocks_beta, StepBilinearVars.ofBlocks_b1, b1', idx, Matrix.of_apply]
    exact sum_padB2_beta hq hqq' b2 S.b1.T⟩
end Proposition4AndMonoQ
section Counterexamples
private def si2d : LinearDynamics 1 2 2 := singleIntegrator2D 1 1
private def si2dCost : QuadraticCost 1 2 2 := singleIntegrator2DCost 1 0 le_rfl
private def vecX (a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else 0)
private def uOfDiff (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1 × Fin 2) :=
  WithLp.toLp 2 (fun p : Fin 1 × Fin 2 ↦ v.ofLp p.2)
private lemma wv1_ok : IsWeightVec (fun _ : Fin 1 ↦ (1 : ℝ)) := ⟨fun _ ↦ zero_le_one, by simp⟩
private lemma wv2_ok : IsWeightVec (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
  ⟨fun _ ↦ by norm_num, by simp only [Fin.sum_univ_two]; norm_num⟩
private def gmmOne : GaussianMixture 1 2 :=
  mkGaussianMixture wv1_ok (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ .one)
private def gmmTwo4 : GaussianMixture 2 2 :=
  mkGaussianMixture wv2_ok (fun i ↦ if i = 0 then 0 else vecX 4) (fun _ ↦ 1) (fun _ ↦ .one)
private lemma gmmOne_pd : gmmOne.IsPosDef := fun _ ↦ by simp [gmmOne, Matrix.PosDef.one]
private lemma gmmOne_pw : gmmOne.IsPosWeights := fun _ ↦ by simp [gmmOne]
private lemma gmmTwo4_pd : gmmTwo4.IsPosDef := fun _ ↦ by simp [gmmTwo4, Matrix.PosDef.one]
private lemma gmmTwo4_pw : gmmTwo4.IsPosWeights :=
  fun _ ↦ by rw [gmmTwo4, mkGaussianMixture_realWeights]; norm_num
private lemma si2d_ctrl : si2d.IsControllable :=
  isControllable_singleIntegrator2D (by decide) one_ne_zero
private lemma si2dCost_q : qStack si2dCost = 0 := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [qStack_apply, si2dCost, singleIntegrator2DCost_def]
private lemma gmmOne_lam {t : ℕ} {gd : GaussianMixture t 2} {b2 : SoftBlock2 1 1 t}
    (hb2 : IsSoftBilinearBlock2Feasible gmmOne gd b2) : b2.lamTilde 0 0 = 1 := by
  simpa [gmmOne, Fin.sum_univ_one] using
    (mem_transportPolytope_iff.mp (isSoftBilinearBlock2Feasible_iff.mp hb2).1).2.1 0
private lemma gmmTwo4_b2_feas {M N : Matrix (Fin 2) (Fin 2) ℝ} {p : Fin 2 → ℝ}
    (hM0 : ∀ i j, 0 ≤ M i j) (hMr : ∀ i, M i 0 + M i 1 = 1 / 2) (hMc : ∀ j, M 0 j + M 1 j = p j)
    (hN0 : ∀ i j, 0 ≤ N i j) (hNr : ∀ i, N i 0 + N i 1 = p i) (hNc : ∀ j, N 0 j + N 1 j = 1 / 2) :
    IsSoftBilinearBlock2Feasible gmmTwo4 gmmTwo4 ⟨M, N, p⟩ :=
  isSoftBilinearBlock2Feasible_iff.mpr
    ⟨mem_transportPolytope_iff.mpr ⟨hM0, fun i ↦ by rw [Fin.sum_univ_two, hMr i, gmmTwo4,
        mkGaussianMixture_realWeights], fun j ↦ by rw [Fin.sum_univ_two, hMc j]⟩,
      mem_transportPolytope_iff.mpr ⟨hN0, fun i ↦ by rw [Fin.sum_univ_two, hNr i],
        fun j ↦ by rw [Fin.sum_univ_two, hNc j, gmmTwo4, mkGaussianMixture_realWeights]⟩⟩
private def b2HalfDiag (p : Bool) : SoftBlock2 2 2 2 :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if (i.val = j.val) = p then 1 / 2 else 0,
    Matrix.of fun i j : Fin 2 ↦ if i.val = j.val then 1 / 2 else 0, fun _ ↦ 1 / 2⟩
private def b2Col0 : SoftBlock2 2 2 2 :=
  ⟨Matrix.of fun _ j ↦ if j.val = 0 then 1 / 2 else 0,
    Matrix.of fun j _ ↦ if j.val = 0 then 1 / 2 else 0, fun j ↦ if j.val = 0 then 1 else 0⟩
private lemma b2Col0_feas : IsSoftBilinearBlock2Feasible gmmTwo4 gmmTwo4 b2Col0 :=
  gmmTwo4_b2_feas (fun _ _ ↦ by dsimp [b2Col0]; split_ifs <;> norm_num) (fun _ ↦ by simp)
    (fun j ↦ by dsimp [b2Col0]; fin_cases j <;> norm_num)
    (fun _ _ ↦ by dsimp [b2Col0]; split_ifs <;> norm_num)
    (fun j ↦ by dsimp [b2Col0]; fin_cases j <;> norm_num) (fun _ ↦ by simp)
private lemma si2d_bnMat_sub {μ₀ μN : EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 1 × Fin 2)}
    (h : μN = (stateTransition si2d 1 0).toEuclideanLin μ₀ + (bnMat si2d).toEuclideanLin u) :
    (bnMat si2d).toEuclideanLin u = μN - μ₀ := by
  ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) h
  simp only [si2d, stateTransition_singleIntegrator2D, toLpLin_one, LinearMap.id_apply,
    WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sub, Pi.sub_apply] at hi ⊢; linarith
private lemma si2d_optMeanVal_eq (μ₀ μ₁ : EuclideanSpace ℝ (Fin 2)) :
    optMeanVal si2d si2dCost μ₀ μ₁ = ‖μ₁ - μ₀‖ ^ 2 := by
  have hr : rStack si2dCost = 1 := by
    ext ⟨k₁, _⟩ ⟨k₂, _⟩; fin_cases k₁; fin_cases k₂
    simp [rStack_apply, si2dCost, singleIntegrator2DCost_def, Matrix.one_apply]
  have hns : ∀ u : EuclideanSpace ℝ (Fin 1 × Fin 2), ‖(bnMat si2d).toEuclideanLin u‖ ^ 2 =
      ‖u‖ ^ 2 := fun u ↦ by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type,
      Fin.sum_univ_one]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [si2d, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  rw [optMeanVal_def, meanSteeringObj_def, hr, si2dCost_q, weightedNormSq_one,
    weightedNormSq_zero_left, add_zero, ← hns, si2d_bnMat_sub (mem_meanSteeringFeasible_iff.mp
      (optMeanControl_mem_meanSteeringFeasible si2d_ctrl si2dCost μ₀ μ₁))]
private lemma si2d_stage_ge (μ₀ μN : EuclideanSpace ℝ (Fin 2))
    {uBar : EuclideanSpace ℝ (Fin 1 × Fin 2)}
    (hm : μN = (stateTransition si2d 1 0).toEuclideanLin μ₀ + (bnMat si2d).toEuclideanLin uBar)
    {Mctrl : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ} (hM : Mctrl.PosSemidef)
    (S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    ‖μN - μ₀‖ ^ 2 ≤ stepConvexStageCost si2d si2dCost (fun _ ↦ 1) 0 μ₀ uBar Mctrl S := by
  have hnp : (projControl 1 2 0).toEuclideanLin uBar = (bnMat si2d).toEuclideanLin uBar := by
    ext i; fin_cases i <;> simp [si2d, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have htr : 0 ≤ (projControl 1 2 0 * Mctrl * (projControl 1 2 0)ᵀ).trace := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hM.mul_mul_conjTranspose_same (projControl 1 2 0)).trace_nonneg
  rw [stepConvexStageCost_def]; dsimp only
  simp only [div_one, one_smul, show si2dCost.R 0 = 1 by simp [si2dCost,
    singleIntegrator2DCost_def], show si2dCost.Q (Fin.castSucc 0) = 0 by simp [si2dCost,
    singleIntegrator2DCost_def], Matrix.one_mul, Matrix.zero_mul, trace_zero, weightedNormSq_one,
    weightedNormSq_zero_left, add_zero, hnp, si2d_bnMat_sub hm]; linarith
private lemma gmmTwo4_mean_lb (μ : EuclideanSpace ℝ (Fin 2)) :
    4 ≤ (1 / 2 : ℝ) * ‖μ - gmmTwo4.means 0‖ ^ 2 + (1 / 2 : ℝ) * ‖μ - gmmTwo4.means 1‖ ^ 2 := by
  have hsq : ∀ v w : EuclideanSpace ℝ (Fin 2), (v.ofLp 0 - w.ofLp 0) ^ 2 ≤ ‖v - w‖ ^ 2 :=
    fun v w ↦ by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs,
      sq_abs, WithLp.ofLp_sub, Pi.sub_apply]; linarith [sq_nonneg (v.ofLp 1 - w.ofLp 1)]
  have h0 := hsq μ (gmmTwo4.means 0); have h1 := hsq μ (gmmTwo4.means 1)
  rw [(by simp [gmmTwo4] : (gmmTwo4.means 0).ofLp 0 = 0)] at h0
  rw [(by simp [gmmTwo4, vecX] : (gmmTwo4.means 1).ofLp 0 = 4)] at h1
  nlinarith [sq_nonneg (μ.ofLp 0 - 2)]
private lemma gmmTwo4_total_contra {q t : ℕ} {gd : GaussianMixture t 2} {b1 : SoftBlock1 2 q t 2}
    (hb1 : IsSoftBilinearBlock1Feasible si2d si2dCost gmmTwo4 gd b1) (j : Fin q)
    (h : (1 / 2 : ℝ) * b1.C 0 j + (1 / 2 : ℝ) * b1.C 1 j ≤ 1) : False := by
  have hbd : ∀ i : Fin 2, ‖b1.muN j - gmmTwo4.means i‖ ^ 2 ≤ b1.C i j := fun i ↦ by
    have h0 := (softBilinear_tight_bounds hb1).1 i j; rw [si2d_optMeanVal_eq] at h0
    linarith [optCovVal_nonneg si2d_ctrl si2dCost (gmmTwo4_pd i)
      (posSemidef_SigmaN_of_isSoftBilinearBlock1Feasible hb1 j)]
  linarith [gmmTwo4_mean_lb (b1.muN j), hbd 0, hbd 1]
private lemma gmmTwo4_step_contra {μ : EuclideanSpace ℝ (Fin 2)}
    {u0 u1 : EuclideanSpace ℝ (Fin 1 × Fin 2)} {M0 M1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ}
    {S0 S1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hm0 : μ = (stateTransition si2d 1
      0).toEuclideanLin (gmmTwo4.means 0) + (bnMat si2d).toEuclideanLin u0)
    (hm1 : μ = (stateTransition si2d 1 0).toEuclideanLin (gmmTwo4.means 1) +
      (bnMat si2d).toEuclideanLin u1) (hM0 : M0.PosSemidef) (hM1 : M1.PosSemidef)
    (h : (1 / 2 : ℝ) * stepConvexStageCost si2d si2dCost (fun _ ↦ 1) 0 (gmmTwo4.means 0) u0 M0
      S0 + (1 / 2 : ℝ) * stepConvexStageCost si2d si2dCost (fun _ ↦ 1) 0 (gmmTwo4.means 1) u1 M1
      S1 ≤ 1) : False := by
  linarith [si2d_stage_ge (gmmTwo4.means 0) μ hm0 hM0 S0,
    si2d_stage_ge (gmmTwo4.means 1) μ hm1 hM1 S1, gmmTwo4_mean_lb μ]
private lemma si2d_struct_mk {r q t : ℕ} {g₀ : GaussianMixture r 2} {gd : GaussianMixture t 2}
    (hg₀ : ∀ i, g₀.covs i = 1) (hgd : ∀ j, gd.covs j = 1) (muN : Fin q → EuclideanSpace ℝ (Fin 2))
    (Ybures : Fin q → Fin t → Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin q) (Fin t) ℝ)
    (hT : ∀ i j, ‖gd.means j - muN i‖ ^ 2 + 4 + (Ybures i j + (Ybures i j)ᵀ).trace ≤ T i j)
    (hY : ∀ i j, (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) (Ybures i j)
      (Ybures i j)ᵀ 1).PosSemidef) : IsStepBlock1StructFeasible si2d g₀ gd
      { T := T, muN := muN, SigmaN := fun _ ↦ 1, Ybures := Ybures,
        uBar := fun i j ↦ uOfDiff (muN j - g₀.means i), Mctrl := 0, Yctrl := 0,
        SigmaTraj := fun _ _ ↦ gammaMat si2d * (gammaMat si2d)ᵀ } :=
  isStepBlock1StructFeasible_iff.mpr ⟨fun i j ↦ by rw [show (bnMat si2d).toEuclideanLin (uOfDiff
      (muN j - g₀.means i)) = muN j - g₀.means i by ext k; fin_cases k <;> simp [si2d,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, uOfDiff]]; simp [si2d],
    fun i j ↦ by have := hT i j; rw [hgd j, show (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 by
      norm_num [Matrix.trace, Fin.sum_univ_two]]; linarith,
    fun i j ↦ by simpa [hgd j] using hY i j, fun i j ↦ by simp [si2d, hg₀ i],
    fun i j ↦ by simp [hg₀ i], fun i j ↦ by
      simpa only [hg₀ i, Pi.zero_apply, transpose_zero] using
        posSemidef_fromBlocks_diag Matrix.PosSemidef.zero Matrix.PosSemidef.one⟩
private lemma si2d_total_feas1 {r : ℕ} (g₀ : GaussianMixture r 2) :
    ∃ S : SoftBilinearVars r r 1 2, IsTotalBilinearFeasible si2d si2dCost 1 g₀ gmmOne S :=
  exists_isTotalBilinearFeasible_of_le si2d_ctrl si2dCost 1 g₀ gmmOne le_rfl 0 0
    (fun _ ↦ by simp [meanSteeringObj_def, covSteeringObj_def, si2dCost_q])
private lemma si2d_step_feas1 {r : ℕ} {g₀ : GaussianMixture r 2} (hg₀ : g₀.IsPosDef) :
    ∃ S : StepBilinearVars 1 2 2 r r 1, IsStepBilinearFeasible si2d si2dCost (fun _ ↦ 1) g₀
      gmmOne S := exists_isStepBilinearFeasible_of_le si2d_ctrl si2dCost (fun _ ↦ zero_lt_one) hg₀
  gmmOne le_rfl 0 0 (fun _ k ↦ by
    fin_cases k; rw [stepExpectedAffineCost_def]; simp [si2dCost, singleIntegrator2DCost_def])
/-- Genuine artificial-infeasibility witness for the first total-cost BCD subproblem. -/
theorem not_nonempty_totalBilinearSubProblem1_example :
    ∃ (sys : LinearDynamics 1 2 2) (cost : QuadraticCost 1 2 2) (g₀ gd : GaussianMixture 2 2)
      (b2_fixed : SoftBlock2 2 2 2), sys = singleIntegrator2D 1 1 ∧ sys.IsControllable ∧
      g₀.IsPosDef ∧ g₀.IsPosWeights ∧ gd.IsPosDef ∧
      (∃ S : SoftBilinearVars 2 2 2 2, IsTotalBilinearFeasible sys cost 1 g₀ gd S) ∧
      IsSoftBilinearBlock2Feasible g₀ gd b2_fixed ∧
      ¬ {b1 | IsTotalBilinearSubProblem1Feasible sys cost 1 g₀ gd b2_fixed b1}.Nonempty := by
  refine ⟨si2d, si2dCost, gmmTwo4, gmmTwo4, b2Col0, rfl, si2d_ctrl, gmmTwo4_pd, gmmTwo4_pw,
    gmmTwo4_pd, exists_isTotalBilinearFeasible_of_le si2d_ctrl si2dCost 1 gmmTwo4 gmmTwo4 le_rfl 0
      0 (fun _ ↦ by simp [meanSteeringObj_def, covSteeringObj_def, si2dCost_q]), b2Col0_feas,
    fun ⟨b1, hb1, htr⟩ ↦ ?_⟩
  rw [trace_transpose_mul_eq_discreteOMTObj, discreteOMTObj_def] at htr
  simp only [b2Col0, Matrix.of_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte,
    one_ne_zero, zero_mul, add_zero] at htr; exact gmmTwo4_total_contra hb1 0 htr
/-- Genuine artificial-infeasibility witness for the second total-cost BCD subproblem. -/
theorem not_nonempty_totalBilinearSubProblem2_example :
    ∃ (sys : LinearDynamics 1 2 2) (cost : QuadraticCost 1 2 2) (g₀ gd : GaussianMixture 1 2)
      (b1_fixed : SoftBlock1 1 1 1 2), sys = singleIntegrator2D 1 1 ∧ sys.IsControllable ∧
      g₀.IsPosDef ∧ g₀.IsPosWeights ∧ gd.IsPosDef ∧
      (∃ S : SoftBilinearVars 1 1 1 2, IsTotalBilinearFeasible sys cost 1 g₀ gd S) ∧
      IsSoftBilinearBlock1Feasible sys cost g₀ gd b1_fixed ∧
      ¬ {b2 | IsTotalBilinearSubProblem2Feasible 1 g₀ gd b1_fixed b2}.Nonempty := by
  obtain ⟨b1_fixed, -, -, hb1, hC_eq, -⟩ := exists_softBilinear_tight_update si2d si2dCost gmmOne
    gmmOne (fun _ ↦ vecX 2) (fun _ ↦ 1) (fun _ ↦ .one)
  refine ⟨si2d, si2dCost, gmmOne, gmmOne, b1_fixed, rfl, si2d_ctrl, gmmOne_pd, gmmOne_pw,
    gmmOne_pd, si2d_total_feas1 gmmOne, hb1, fun ⟨b2, hb2, htr⟩ ↦ ?_⟩
  rw [trace_transpose_mul_eq_discreteOMTObj, discreteOMTObj_def, Fin.sum_univ_one,
    Fin.sum_univ_one, gmmOne_lam hb2, one_mul] at htr
  have hm : optMeanVal si2d si2dCost (gmmOne.means 0) (vecX 2) = 4 := by
    rw [si2d_optMeanVal_eq, (by simp [gmmOne] : gmmOne.means 0 = 0), sub_zero,
      show ‖vecX 2‖ ^ 2 = 4 by simp [vecX, EuclideanSpace.norm_sq_eq]; norm_num]
  linarith [hC_eq 0 0, optCovVal_nonneg si2d_ctrl si2dCost (gmmOne_pd 0) .one]
/-- Genuine counterexample showing that the literal second BCD subproblem for step-cost steering
admits a zero-objective iterate from a feasible first block that violates both the repaired
subproblem constraint and joint feasibility. -/
theorem stepBilinearSubProblem2_literal_counterexample :
    ∃ (sys : LinearDynamics 1 2 2) (cost : QuadraticCost 1 2 2) (g₀ gd : GaussianMixture 2 2)
      (b1_fixed : StepBlock1 1 2 2 2 2 2) (b2_feas b2_lit : SoftBlock2 2 2 2),
      sys = singleIntegrator2D 1 1 ∧ sys.IsControllable ∧ g₀.IsPosDef ∧ g₀.IsPosWeights ∧
      gd.IsPosDef ∧ IsStepBilinearFeasible sys cost (fun _ ↦ 1) g₀ gd
        (StepBilinearVars.ofBlocks b1_fixed b2_feas) ∧ IsStepBilinearSubProblem1Feasible sys
        cost (fun _ ↦ 1) g₀ gd b2_feas b1_fixed ∧ IsStepBilinearSubProblem2LiteralFeasible g₀ gd
        b2_lit ∧ stepBilinearObj (StepBilinearVars.ofBlocks b1_fixed b2_lit) = 0 ∧
      ¬ IsStepBilinearSubProblem2Feasible sys cost (fun _ ↦ 1) g₀ gd b1_fixed b2_lit ∧
      ¬ IsStepBilinearFeasible sys cost (fun _ ↦ 1) g₀ gd
        (StepBilinearVars.ofBlocks b1_fixed b2_lit) := by
  let b1_fixed : StepBlock1 1 2 2 2 2 2 :=
    { T := Matrix.of fun i j ↦ ‖gmmTwo4.means j - gmmTwo4.means i‖ ^ 2, muN := gmmTwo4.means,
      SigmaN := fun _ ↦ 1, Ybures := fun _ _ ↦ -1, uBar := fun i j ↦ uOfDiff (gmmTwo4.means j -
        gmmTwo4.means i), Mctrl := 0, Yctrl := 0, SigmaTraj := fun _ _ ↦ gammaMat si2d *
        (gammaMat si2d)ᵀ }
  have hstruct : IsStepBlock1StructFeasible si2d gmmTwo4 gmmTwo4 b1_fixed :=
    si2d_struct_mk (fun _ ↦ by simp [gmmTwo4]) (fun _ ↦ by simp [gmmTwo4]) gmmTwo4.means
      (fun _ _ ↦ -1) _ (fun _ _ ↦ by simp [trace_add, trace_neg]; norm_num [Matrix.trace,
        Fin.sum_univ_two]) (fun _ _ ↦ by
        have h := psd_fromBlocks_gram (S := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosSemidef.one
          (-1 : Matrix (Fin 2) (Fin 2) ℝ)
        simpa [Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul, transpose_neg, transpose_one]
          using h)
  have hb2h : ∀ p : Bool, IsSoftBilinearBlock2Feasible gmmTwo4 gmmTwo4 (b2HalfDiag p) := fun p ↦
    gmmTwo4_b2_feas (fun _ _ ↦ by dsimp [b2HalfDiag]; split_ifs <;> norm_num)
      (fun i ↦ by dsimp [b2HalfDiag]; fin_cases i <;> cases p <;> simp)
      (fun j ↦ by dsimp [b2HalfDiag]; fin_cases j <;> cases p <;> simp)
      (fun _ _ ↦ by dsimp [b2HalfDiag]; split_ifs <;> norm_num)
      (fun i ↦ by dsimp [b2HalfDiag]; fin_cases i <;> simp)
      (fun j ↦ by dsimp [b2HalfDiag]; fin_cases j <;> simp)
  have hfeas : IsStepBilinearFeasible si2d si2dCost (fun _ ↦ 1) gmmTwo4 gmmTwo4
      (StepBilinearVars.ofBlocks b1_fixed (b2HalfDiag true)) := by
    refine isStepBilinearFeasible_of_stepSlack1 (sSlack := 0) ⟨hstruct, fun k ↦ ?_⟩ (hb2h true)
      zero_le_one
    fin_cases k; rw [Fin.sum_univ_two]
    have hd : ∀ i : Fin 2, stepConvexStageCost si2d si2dCost (fun _ ↦ 1) 0 (gmmTwo4.means i)
        (b1_fixed.uBar i i) (b1_fixed.Mctrl i i) (b1_fixed.SigmaTraj i i) = 0 := fun i ↦ by
      rw [stepConvexStageCost_def]; dsimp only [b1_fixed]
      rw [sub_self, show uOfDiff 0 = 0 by ext; rfl]; simp [si2dCost, singleIntegrator2DCost_def]
    simp [b2HalfDiag, hd 0, hd 1]
  have hnot2 : ¬ IsStepBilinearSubProblem2Feasible si2d si2dCost (fun _ ↦ 1) gmmTwo4 gmmTwo4
      b1_fixed (b2HalfDiag false) := by
    rintro ⟨-, hstep⟩
    have h01 := si2d_stage_ge (gmmTwo4.means 0) (gmmTwo4.means 1)
      ((isStepBlock1StructFeasible_iff.mp hstruct).1 0 1) .zero (b1_fixed.SigmaTraj 0 1)
    have h16 : (16 : ℝ) ≤ ‖gmmTwo4.means 1 - gmmTwo4.means 0‖ ^ 2 := by
      rw [show gmmTwo4.means 1 - gmmTwo4.means 0 = vecX 4 by
        ext i; fin_cases i <;> simp [gmmTwo4, vecX]]
      simp [vecX, EuclideanSpace.norm_sq_eq]; norm_num
    have h10_nn : 0 ≤ stepConvexStageCost si2d si2dCost (fun _ ↦ 1) 0 (gmmTwo4.means 1)
        (b1_fixed.uBar 1 0) (b1_fixed.Mctrl 1 0) (b1_fixed.SigmaTraj 1 0) :=
      le_trans (sq_nonneg _) (si2d_stage_ge (gmmTwo4.means 1) (gmmTwo4.means 0)
        ((isStepBlock1StructFeasible_iff.mp hstruct).1 1 0) .zero (b1_fixed.SigmaTraj 1 0))
    have hk0 := hstep 0; simp only [Fin.sum_univ_two, b2HalfDiag, Matrix.of_apply] at hk0
    dsimp only [b1_fixed] at h01 h10_nn hk0; simp only [Pi.zero_apply] at h01 h10_nn hk0
    norm_num at hk0; linarith
  exact ⟨si2d, si2dCost, gmmTwo4, gmmTwo4, b1_fixed, b2HalfDiag true, b2HalfDiag false, rfl,
    si2d_ctrl, gmmTwo4_pd, gmmTwo4_pw, gmmTwo4_pd, hfeas, ⟨hstruct,
      (isStepBilinearFeasible_iff.mp hfeas).2.2.2.2.2.2.2.2⟩, hb2h false, by
      rw [stepBilinearObj_eq_discreteOMTObj, discreteOMTObj_def, Fin.sum_univ_two]
      simp [b1_fixed, b2HalfDiag], hnot2,
    fun h ↦ hnot2 ⟨hb2h false, (isStepBilinearFeasible_iff.mp h).2.2.2.2.2.2.2.2⟩⟩
/-- Genuine artificial-infeasibility witness for the first step-cost BCD subproblem. -/
theorem not_nonempty_stepBilinearSubProblem1_example :
    ∃ (sys : LinearDynamics 1 2 2) (cost : QuadraticCost 1 2 2) (g₀ gd : GaussianMixture 2 2)
      (b2_fixed : SoftBlock2 2 2 2), sys = singleIntegrator2D 1 1 ∧ sys.IsControllable ∧
      g₀.IsPosDef ∧ g₀.IsPosWeights ∧ gd.IsPosDef ∧ (∃ S : StepBilinearVars 1 2 2 2 2 2,
        IsStepBilinearFeasible sys cost (fun _ ↦ 1) g₀ gd S) ∧ IsSoftBilinearBlock2Feasible g₀ gd
        b2_fixed ∧ ¬ {b1 | IsStepBilinearSubProblem1Feasible sys cost (fun _ ↦ 1) g₀ gd b2_fixed
          b1}.Nonempty := by
  refine ⟨si2d, si2dCost, gmmTwo4, gmmTwo4, b2Col0, rfl, si2d_ctrl, gmmTwo4_pd, gmmTwo4_pw,
    gmmTwo4_pd, exists_isStepBilinearFeasible_of_le si2d_ctrl si2dCost (fun _ ↦ zero_lt_one)
      gmmTwo4_pd gmmTwo4 le_rfl 0 0 (fun _ k ↦ by
        fin_cases k; rw [stepExpectedAffineCost_def]
        simp [si2dCost, singleIntegrator2DCost_def]), b2Col0_feas, fun ⟨b1, hb1, hstep⟩ ↦ ?_⟩
  have hs := isStepBlock1StructFeasible_iff.mp hb1
  have hk0 := hstep 0; simp only [Fin.sum_univ_two, b2Col0, Matrix.of_apply, Fin.val_zero,
    Fin.val_one, ↓reduceIte, one_ne_zero, zero_mul, add_zero] at hk0
  exact gmmTwo4_step_contra (hs.1 0 0) (hs.1 1 0) (posSemidef_of_fromBlocks_posSemidef_left
    (hs.2.2.2.2.2 0 0)) (posSemidef_of_fromBlocks_posSemidef_left (hs.2.2.2.2.2 1 0)) hk0
/-- Genuine artificial-infeasibility witness for the second step-cost BCD subproblem. -/
theorem not_nonempty_stepBilinearSubProblem2_example :
    ∃ (sys : LinearDynamics 1 2 2) (cost : QuadraticCost 1 2 2) (g₀ gd : GaussianMixture 1 2)
      (b1_fixed : StepBlock1 1 2 2 1 1 1), sys = singleIntegrator2D 1 1 ∧ sys.IsControllable ∧
      g₀.IsPosDef ∧ g₀.IsPosWeights ∧ gd.IsPosDef ∧ (∃ S : StepBilinearVars 1 2 2 1 1 1,
        IsStepBilinearFeasible sys cost (fun _ ↦ 1) g₀ gd S) ∧ IsStepBlock1StructFeasible sys g₀
        gd b1_fixed ∧ ¬ {b2 | IsStepBilinearSubProblem2Feasible sys cost (fun _ ↦ 1) g₀ gd
          b1_fixed b2}.Nonempty := by
  let b1_fixed : StepBlock1 1 2 2 1 1 1 :=
    { T := fun _ _ ↦ 8, muN := fun _ ↦ vecX 2, SigmaN := fun _ ↦ 1, Ybures := 0,
      uBar := fun i j ↦ uOfDiff (vecX 2 - gmmOne.means i), Mctrl := 0, Yctrl := 0,
      SigmaTraj := fun _ _ ↦ gammaMat si2d * (gammaMat si2d)ᵀ }
  have hstruct : IsStepBlock1StructFeasible si2d gmmOne gmmOne b1_fixed :=
    si2d_struct_mk (fun _ ↦ by simp [gmmOne]) (fun _ ↦ by simp [gmmOne]) (fun _ ↦ vecX 2) 0
      (fun _ _ ↦ 8) (fun _ _ ↦ by simp [gmmOne, vecX, EuclideanSpace.norm_sq_eq]; norm_num)
      (fun _ _ ↦ by simpa only [Pi.zero_apply, transpose_zero] using
        posSemidef_fromBlocks_diag .one .one)
  refine ⟨si2d, si2dCost, gmmOne, gmmOne, b1_fixed, rfl, si2d_ctrl, gmmOne_pd, gmmOne_pw,
    gmmOne_pd, si2d_step_feas1 gmmOne_pd, hstruct, fun ⟨b2, hb2, h⟩ ↦ ?_⟩
  have hc0 := si2d_stage_ge (gmmOne.means 0) (b1_fixed.muN 0)
    ((isStepBlock1StructFeasible_iff.mp hstruct).1 0 0) .zero (b1_fixed.SigmaTraj 0 0)
  have hk0 := h 0; simp only [Fin.sum_univ_one, gmmOne_lam hb2, one_mul] at hk0
  dsimp only [b1_fixed] at hc0 hk0
  have h4 : ‖vecX 2 - gmmOne.means 0‖ ^ 2 = 4 := by
    simp [gmmOne, vecX, EuclideanSpace.norm_sq_eq]; norm_num
  simp only [Pi.zero_apply] at hc0 hk0; linarith
/-- Explicit `r = 2, q = 1, t = 1` controllable `singleIntegrator2D 1 1` instance with budget
`κ = 1` where both `IsTotalBilinearFeasible` and `IsStepBilinearFeasible` are infeasible. -/
theorem exists_infeasible_small_q_totalBilinear_and_stepBilinear :
    ∃ (sys : LinearDynamics 1 2 2) (cost : QuadraticCost 1 2 2) (g₀ : GaussianMixture 2 2)
      (gd : GaussianMixture 1 2), sys = singleIntegrator2D 1 1 ∧ sys.IsControllable ∧
      g₀.IsPosDef ∧ g₀.IsPosWeights ∧ gd.IsPosDef ∧ (∀ S : SoftBilinearVars 2 1 1 2,
        ¬ IsTotalBilinearFeasible sys cost 1 g₀ gd S) ∧ (∀ S : StepBilinearVars 1 2 2 2 1 1,
        ¬ IsStepBilinearFeasible sys cost (fun _ ↦ 1) g₀ gd S) := by
  have h24 : ∀ {p : Fin 1 → ℝ} {M : Matrix (Fin 2) (Fin 1) ℝ},
      M ∈ transportPolytope gmmTwo4.realWeights p → M 0 0 = 1 / 2 ∧ M 1 0 = 1 / 2 := fun hM ↦
    have hr := (mem_transportPolytope_iff.mp hM).2.1
    ⟨by have h := hr 0; rwa [gmmTwo4, mkGaussianMixture_realWeights, Fin.sum_univ_one] at h,
      by have h := hr 1; rwa [gmmTwo4, mkGaussianMixture_realWeights, Fin.sum_univ_one] at h⟩
  refine ⟨si2d, si2dCost, gmmTwo4, gmmOne, rfl, si2d_ctrl, gmmTwo4_pd, gmmTwo4_pw,
    gmmOne_pd, fun S hS ↦ ?_, fun S hS ↦ ?_⟩
  · obtain ⟨hS_soft, htr⟩ := isTotalBilinearFeasible_iff.mp hS
    obtain ⟨hb1, hb2⟩ := isSoftBilinearFeasible_iff.mp hS_soft
    obtain ⟨h0, h1⟩ := h24 (isSoftBilinearBlock2Feasible_iff.mp hb2).1
    rw [trace_transpose_mul_eq_discreteOMTObj, discreteOMTObj_def, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one, h0, h1] at htr; exact gmmTwo4_total_contra hb1 0 htr
  · rcases isStepBilinearFeasible_iff.mp hS with ⟨hlam, -, hm, -, -, -, -, hM, hstep⟩
    obtain ⟨h0, h1⟩ := h24 hlam; have hk0 := hstep 0
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, h0, h1] at hk0
    exact gmmTwo4_step_contra (hm 0 0) (hm 1 0) (posSemidef_of_fromBlocks_posSemidef_left
      (hM 0 0)) (posSemidef_of_fromBlocks_posSemidef_left (hM 1 0)) hk0
end Counterexamples
end Papers.arxiv_2501_02866
end
end
