module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyi Teng, Dan Wang, Wei Chen, Yulong Gao,
   "Quadratic Truncated Random Return in Distributional LQR: Positive Definiteness, Density, and
   Log-Concavity", arXiv:2510.23332, https://arxiv.org/abs/2510.23332. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BlockSpectralGershgorin
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Definitions for Quadratic Truncated Random Return in Distributional LQR

This module defines the standing discrete-time LQR control objects, the quadratic truncated random
return $G_N^K(x)$, the symmetric block matrix $H_N$, linear and constant quadratic-form
coefficients $L_N, c$, the congruence-scaled closed-loop matrix $\hat{A}_K$, the spectral bound
$\bar{\lambda}$, and the block diagonal dominance quantities $\phi_i$ from Sections 2–3 of
`arXiv:2510.23332v1`.

## Main declarations

* `Papers.arxiv_2510_23332.closedLoopMat`, `Papers.arxiv_2510_23332.closedLoopCost`,
  `Papers.arxiv_2510_23332.IsLyapunovSol`, `Papers.arxiv_2510_23332.IsLyapunovSol.isSymm`,
  `Papers.arxiv_2510_23332.IsLyapunovSol.posDef`,
  `Papers.arxiv_2510_23332.IsLyapunovSol.posDef_of_l2_opNorm_lt_one`.
* `Papers.arxiv_2510_23332.truncatedReturn`, `Papers.arxiv_2510_23332.blockHBlock`,
  `Papers.arxiv_2510_23332.blockH`, `Papers.arxiv_2510_23332.linearCoeff`,
  `Papers.arxiv_2510_23332.constCoeff`, `Papers.arxiv_2510_23332.quadReturnForm`,
  `Papers.arxiv_2510_23332.stackVec`, `Papers.arxiv_2510_23332.stackLinearEquiv`.
* `Papers.arxiv_2510_23332.scaledClosedLoopMat`,
  `Papers.arxiv_2510_23332.spectralBoundBar`, `Papers.arxiv_2510_23332.phiTerm`,
  `Papers.arxiv_2510_23332.AssumptionPhi`.

## Source correspondence

* `Sec/problem.tex:32-47` (`\eqref{Eq:Lyapunov}`): `closedLoopMat`, `closedLoopCost`,
  `IsLyapunovSol`.
* `Sec/problem.tex:71-77` (`\eqref{eq:approxreturn}`): `truncatedReturn`.
* `Sec/main-results.tex:4-21` (`\eqref{Eq:qudratic}`, `\eqref{Eq:Hmatrix}`): `blockHBlock`,
  `blockH`, `linearCoeff`, `constCoeff`, `quadReturnForm`.
* `Sec/main-results.tex:32-63` (`\eqref{Eq:barlambda}`, `\eqref{Eq:phi}`, `Ass:phi`):
  `scaledClosedLoopMat`, `spectralBoundBar`, `phiTerm`, `AssumptionPhi`.
-/

public section

noncomputable section

open Filter Matrix
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2510_23332

section ClosedLoopAndLyapunov

/-- Closed-loop state transition matrix $A_K = A + B K$. -/
def closedLoopMat {n p : Type*} [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) : Matrix n n ℝ :=
  A + B * K

/-- Definitional formula for `closedLoopMat`. -/
theorem closedLoopMat_def {n p : Type*} [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) : closedLoopMat A B K = A + B * K := by
  unfold closedLoopMat; rfl

/-- Entrywise evaluation of `closedLoopMat`. -/
@[simp, grind =]
theorem closedLoopMat_apply {n p : Type*} [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) (i j : n) :
    closedLoopMat A B K i j = A i j + (B * K) i j := by
  unfold closedLoopMat; rfl

/-- Closed-loop quadratic stage cost matrix $Q_K = Q + K^\top R K$. -/
def closedLoopCost {n p : Type*} [Fintype p] (Q : Matrix n n ℝ) (R : Matrix p p ℝ)
    (K : Matrix p n ℝ) : Matrix n n ℝ :=
  Q + Kᵀ * R * K

/-- Definitional formula for `closedLoopCost`. -/
theorem closedLoopCost_def {n p : Type*} [Fintype p] (Q : Matrix n n ℝ) (R : Matrix p p ℝ)
    (K : Matrix p n ℝ) : closedLoopCost Q R K = Q + Kᵀ * R * K := by
  unfold closedLoopCost; rfl

/-- Entrywise evaluation of `closedLoopCost`. -/
@[simp, grind =]
theorem closedLoopCost_apply {n p : Type*} [Fintype p] (Q : Matrix n n ℝ) (R : Matrix p p ℝ)
    (K : Matrix p n ℝ) (i j : n) :
    closedLoopCost Q R K i j = Q i j + (Kᵀ * R * K) i j := by
  unfold closedLoopCost; rfl

/-- Symmetry of `closedLoopCost` when `Q` and `R` are symmetric. -/
theorem isSymm_closedLoopCost {n p : Type*} [Fintype p] {Q : Matrix n n ℝ} {R : Matrix p p ℝ}
    (K : Matrix p n ℝ) (hQ : Q.IsSymm) (hR : R.IsSymm) : (closedLoopCost Q R K).IsSymm := by
  rw [closedLoopCost_def]
  refine hQ.add ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hR.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `closedLoopCost` when `Q` and `R` are positive semidefinite. -/
theorem posSemidef_closedLoopCost {n p : Type*} [Finite n] [Fintype p] {Q : Matrix n n ℝ}
    {R : Matrix p p ℝ} (K : Matrix p n ℝ) (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (closedLoopCost Q R K).PosSemidef := by
  let _ := Fintype.ofFinite n
  rw [closedLoopCost_def]
  refine hQ.add ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hR.conjTranspose_mul_mul_same K

/-- Positive definiteness of `closedLoopCost` when `Q` is positive definite and `R` is positive
semidefinite (in particular when `Q ≻ 0` and `R ≻ 0`). -/
theorem posDef_closedLoopCost {n p : Type*} [Finite n] [Fintype p] {Q : Matrix n n ℝ}
    {R : Matrix p p ℝ} (K : Matrix p n ℝ) (hQ : Q.PosDef) (hR : R.PosSemidef) :
    (closedLoopCost Q R K).PosDef := by
  let _ := Fintype.ofFinite n
  rw [closedLoopCost_def]
  exact Matrix.posDef_of_posDef_of_posSemidef_sub hQ (by
    simpa only [add_sub_cancel_left, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.conjTranspose_mul_mul_same K)

/-- Discounted discrete-time Lyapunov / Stein equation
$P = Q + K^\top R K + \gamma (A + B K)^\top P (A + B K)$ (`Eq:Lyapunov`). -/
def IsLyapunovSol {n p : Type*} [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (γ : ℝ)
    (P : Matrix n n ℝ) : Prop :=
  P = closedLoopCost Q R K + γ • ((closedLoopMat A B K)ᵀ * P * closedLoopMat A B K)

/-- Definitional formula for `IsLyapunovSol`. -/
theorem isLyapunovSol_def {n p : Type*} [Fintype n] [Fintype p] (A : Matrix n n ℝ)
    (B : Matrix n p ℝ) (K : Matrix p n ℝ) (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (γ : ℝ)
    (P : Matrix n n ℝ) :
    IsLyapunovSol A B K Q R γ P =
      (P = closedLoopCost Q R K + γ • ((closedLoopMat A B K)ᵀ * P * closedLoopMat A B K)) := by
  unfold IsLyapunovSol; rfl

/-- Characterization of `IsLyapunovSol`. -/
@[simp, grind =]
theorem isLyapunovSol_iff {n p : Type*} [Fintype n] [Fintype p] {A : Matrix n n ℝ}
    {B : Matrix n p ℝ} {K : Matrix p n ℝ} {Q : Matrix n n ℝ} {R : Matrix p p ℝ} {γ : ℝ}
    {P : Matrix n n ℝ} :
    IsLyapunovSol A B K Q R γ P ↔
      P = closedLoopCost Q R K + γ • ((closedLoopMat A B K)ᵀ * P * closedLoopMat A B K) := by
  unfold IsLyapunovSol; exact Iff.rfl

/-- Rewrites the discounted Lyapunov equation `IsLyapunovSol` in terms of `Matrix.steinLinearMap`
with scaled closed-loop transition `Real.sqrt γ • closedLoopMat A B K`. -/
theorem IsLyapunovSol.steinLinearMap_eq {n p : Type*} [Fintype n] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} {K : Matrix p n ℝ} {Q : Matrix n n ℝ}
    {R : Matrix p p ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hP : IsLyapunovSol A B K Q R γ P) (hγ : 0 ≤ γ) :
    Matrix.steinLinearMap (Real.sqrt γ • closedLoopMat A B K) P = closedLoopCost Q R K := by
  rw [Matrix.steinLinearMap_apply]
  have hsq : (Real.sqrt γ • closedLoopMat A B K)ᵀ * P * (Real.sqrt γ • closedLoopMat A B K) =
      γ • ((closedLoopMat A B K)ᵀ * P * closedLoopMat A B K) := by
    rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
      Real.mul_self_sqrt hγ]
  rw [hsq]
  have hsol := hP
  rw [isLyapunovSol_iff] at hsol
  nth_rewrite 1 [hsol]
  simp only [add_sub_cancel_right]

/-- A real matrix with spectral operator norm `‖M‖ < 1` is Schur stable (`M ^ k → 0`). -/
theorem isSchurStable_of_l2_opNorm_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ‖M‖ < 1) : M.IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  have hpow : Tendsto (fun k : ℕ ↦ ‖M‖ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg M) hM
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hpow
  have hpow_le : ‖M ^ k‖ ≤ ‖M‖ ^ k := by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      exact Matrix.l2_opNorm_one_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (Matrix.l2_opNorm_mul (M ^ k) M).trans
        (mul_le_mul_of_nonneg_right ih (norm_nonneg M))
  exact (Matrix.norm_apply_le_l2_opNorm (M ^ k) i j).trans hpow_le

/-- If `M` is Schur stable and `γ ≤ 1`, then `Real.sqrt γ • M` is Schur stable. -/
theorem isSchurStable_sqrt_smul_of_isSchurStable {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSchurStable) {γ : ℝ} (hγ1 : γ ≤ 1) :
    (Real.sqrt γ • M).IsSchurStable := by
  rw [Matrix.isSchurStable_iff] at hM ⊢
  have hs0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  have hs1 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr hγ1
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hMij : Tendsto (fun k : ℕ ↦ (M ^ k) i j) atTop (𝓝 0) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i) j
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [norm_zero] using hMij.norm)
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hs0 k)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs0 hs1)

private lemma tendsto_sum_stein_of_isLyapunovSol {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {A : Matrix n n ℝ} {B : Matrix n p ℝ} {K : Matrix p n ℝ} {Q : Matrix n n ℝ}
    {R : Matrix p p ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hP : IsLyapunovSol A B K Q R γ P) (hγ : 0 ≤ γ)
    (hStab : (Real.sqrt γ • closedLoopMat A B K).IsSchurStable) :
    Tendsto (fun T : ℕ ↦ ∑ k ∈ Finset.range T,
      ((Real.sqrt γ • closedLoopMat A B K)ᵀ ^ k) * closedLoopCost Q R K *
        ((Real.sqrt γ • closedLoopMat A B K) ^ k)) atTop (𝓝 P) := by
  let S := Real.sqrt γ • closedLoopMat A B K
  have hstein : Matrix.steinLinearMap S P = closedLoopCost Q R K := hP.steinLinearMap_eq hγ
  have hsum_eq (T : ℕ) :
      (∑ k ∈ Finset.range T, (Sᵀ ^ k) * closedLoopCost Q R K * (S ^ k)) =
        P - (Sᵀ ^ T) * P * (S ^ T) := by
    simpa only [hstein] using Matrix.sum_conj_steinLinearMap S P T
  have hS_lim : Tendsto (fun T : ℕ ↦ S ^ T) atTop (𝓝 0) :=
    Matrix.isSchurStable_iff.mp hStab
  have hST_lim : Tendsto (fun T : ℕ ↦ Sᵀ ^ T) atTop (𝓝 0) :=
    Matrix.isSchurStable_iff.mp hStab.transpose
  have hrem_lim : Tendsto (fun T : ℕ ↦ (Sᵀ ^ T) * P * (S ^ T)) atTop (𝓝 0) := by
    have hmul := (hST_lim.mul (tendsto_const_nhds (x := P))).mul hS_lim
    simpa only [Matrix.zero_mul, Matrix.mul_zero] using hmul
  have hlim : Tendsto (fun T : ℕ ↦ P - (Sᵀ ^ T) * P * (S ^ T)) atTop (𝓝 (P - 0)) :=
    tendsto_const_nhds.sub hrem_lim
  rw [sub_zero] at hlim
  exact hlim.congr fun T ↦ (hsum_eq T).symm

/-- Every solution `P` of the discounted Lyapunov equation with symmetric `Q, R`, `0 ≤ γ`, and
Schur-stable `Real.sqrt γ • A_K` is symmetric. -/
theorem IsLyapunovSol.isSymm {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} {K : Matrix p n ℝ} {Q : Matrix n n ℝ}
    {R : Matrix p p ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hP : IsLyapunovSol A B K Q R γ P) (hQ : Q.IsSymm) (hR : R.IsSymm) (hγ : 0 ≤ γ)
    (hStab : (Real.sqrt γ • closedLoopMat A B K).IsSchurStable) : P.IsSymm := by
  let S := Real.sqrt γ • closedLoopMat A B K
  let F : ℕ → Matrix n n ℝ := fun T ↦
    ∑ k ∈ Finset.range T, (Sᵀ ^ k) * closedLoopCost Q R K * (S ^ k)
  have hlim : Tendsto F atTop (𝓝 P) := tendsto_sum_stein_of_isLyapunovSol hP hγ hStab
  have hsymm_F (T : ℕ) : (F T)ᵀ = F T := by
    have hQK := isSymm_closedLoopCost K hQ hR
    dsimp [F]
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hQK.eq, ← Matrix.transpose_pow,
      Matrix.transpose_transpose, Matrix.transpose_pow, Matrix.mul_assoc]
  have hlimT : Tendsto (fun T : ℕ ↦ (F T)ᵀ) atTop (𝓝 Pᵀ) :=
    (continuous_id.matrix_transpose.tendsto P).comp hlim
  have hlimT' : Tendsto F atTop (𝓝 Pᵀ) := hlimT.congr hsymm_F
  exact tendsto_nhds_unique hlimT' hlim

/-- Every solution `P` of the discounted Lyapunov equation with `Q ≻ 0`, `R ⪰ 0`, `0 ≤ γ`, and
Schur-stable `Real.sqrt γ • A_K` is positive definite. -/
theorem IsLyapunovSol.posDef {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} {K : Matrix p n ℝ} {Q : Matrix n n ℝ}
    {R : Matrix p p ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hP : IsLyapunovSol A B K Q R γ P) (hQ : Q.PosDef) (hR : R.PosSemidef) (hγ : 0 ≤ γ)
    (hStab : (Real.sqrt γ • closedLoopMat A B K).IsSchurStable) : P.PosDef := by
  let S := Real.sqrt γ • closedLoopMat A B K
  let F : ℕ → Matrix n n ℝ := fun T ↦
    ∑ k ∈ Finset.range T, (Sᵀ ^ k) * closedLoopCost Q R K * (S ^ k)
  have hQK : (closedLoopCost Q R K).PosDef := posDef_closedLoopCost K hQ hR
  have hP_symm : P.IsSymm := hP.isSymm hQ.isHermitian.isSymm hR.isHermitian.isSymm hγ hStab
  have hlim : Tendsto F atTop (𝓝 P) := tendsto_sum_stein_of_isLyapunovSol hP hγ hStab
  have hsub_psd : (P - closedLoopCost Q R K).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hP_symm.sub hQK.isHermitian, fun v ↦ ?_⟩
    have hcont : Continuous (fun M : Matrix n n ℝ ↦ v ⬝ᵥ (M - closedLoopCost Q R K) *ᵥ v) := by
      simp only [dotProduct, mulVec]
      fun_prop
    have hlim_v : Tendsto (fun m : ℕ ↦ v ⬝ᵥ (F (m + 1) - closedLoopCost Q R K) *ᵥ v)
        atTop (𝓝 (v ⬝ᵥ (P - closedLoopCost Q R K) *ᵥ v)) :=
      (hcont.tendsto P).comp (hlim.comp (tendsto_add_atTop_nat 1))
    refine ge_of_tendsto hlim_v (Eventually.of_forall fun m ↦ ?_)
    have hFm : (F (m + 1) - closedLoopCost Q R K).PosSemidef := by
      have hsplit : F (m + 1) =
          closedLoopCost Q R K +
            ∑ k ∈ Finset.Ico 1 (m + 1), (Sᵀ ^ k) * closedLoopCost Q R K * (S ^ k) := by
        dsimp [F]
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
        simp only [pow_zero, Matrix.one_mul, Matrix.mul_one]
      rw [hsplit, add_sub_cancel_left]
      refine Finset.sum_induction _ (fun M : Matrix n n ℝ ↦ M.PosSemidef)
        (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k _ ↦ ?_
      have hterm : (Sᵀ ^ k) * closedLoopCost Q R K * (S ^ k) =
          (S ^ k)ᴴ * closedLoopCost Q R K * (S ^ k) := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow]
      rw [hterm]
      exact hQK.posSemidef.conjTranspose_mul_mul_same (S ^ k)
    simpa only [star_trivial] using hFm.dotProduct_mulVec_nonneg v
  exact Matrix.posDef_of_posDef_of_posSemidef_sub hQK hsub_psd

/-- Under the standing contraction assumption `‖A_K‖ < 1`, `Q ≻ 0`, `R ⪰ 0`, and `0 ≤ γ ≤ 1`,
any Lyapunov solution `P` is positive definite. -/
theorem IsLyapunovSol.posDef_of_l2_opNorm_lt_one {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {A : Matrix n n ℝ} {B : Matrix n p ℝ} {K : Matrix p n ℝ} {Q : Matrix n n ℝ}
    {R : Matrix p p ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hP : IsLyapunovSol A B K Q R γ P) (hQ : Q.PosDef) (hR : R.PosSemidef)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hAK : ‖closedLoopMat A B K‖ < 1) : P.PosDef :=
  hP.posDef hQ hR hγ0
    (isSchurStable_sqrt_smul_of_isSchurStable (isSchurStable_of_l2_opNorm_lt_one hAK) hγ1)

/-- If a positive-semidefinite matrix `P` solves `IsLyapunovSol` with `Q ≻ 0`, `R ⪰ 0`, and
`0 ≤ γ`, then `P` is positive definite without an explicit stability assumption. -/
theorem IsLyapunovSol.posDef_of_posSemidef {n p : Type*} [Fintype n] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} {K : Matrix p n ℝ} {Q : Matrix n n ℝ}
    {R : Matrix p p ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hP : IsLyapunovSol A B K Q R γ P) (hP_psd : P.PosSemidef)
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hγ : 0 ≤ γ) : P.PosDef := by
  have hQK : (closedLoopCost Q R K).PosDef := posDef_closedLoopCost K hQ hR
  have hsub : (P - closedLoopCost Q R K).PosSemidef := by
    have hsol := hP
    rw [isLyapunovSol_iff] at hsol
    nth_rewrite 1 [hsol]
    rw [add_sub_cancel_left]
    refine Matrix.PosSemidef.smul ?_ hγ
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP_psd.conjTranspose_mul_mul_same (closedLoopMat A B K)
  exact Matrix.posDef_of_posDef_of_posSemidef_sub hQK hsub

/-- Uniqueness of solutions to the discounted Lyapunov equation when `Real.sqrt γ • A_K` is
Schur stable. -/
theorem IsLyapunovSol.eq_of_isLyapunovSol {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} {K : Matrix p n ℝ} {Q : Matrix n n ℝ}
    {R : Matrix p p ℝ} {γ : ℝ} {P₁ P₂ : Matrix n n ℝ}
    (hP₁ : IsLyapunovSol A B K Q R γ P₁) (hP₂ : IsLyapunovSol A B K Q R γ P₂) (hγ : 0 ≤ γ)
    (hStab : (Real.sqrt γ • closedLoopMat A B K).IsSchurStable) : P₁ = P₂ :=
  tendsto_nhds_unique
    (tendsto_sum_stein_of_isLyapunovSol hP₁ hγ hStab)
    (tendsto_sum_stein_of_isLyapunovSol hP₂ hγ hStab)

end ClosedLoopAndLyapunov

section QuadraticReturnAndBlocks

/-- Truncated random return $G_N^K(x)$ from `\eqref{eq:approxreturn}` over `N` noise vectors
$w_0, \dots, w_{N-1} \in \mathbb{R}^n$. -/
def truncatedReturn {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) (w : Fin N → n → ℝ) : ℝ :=
  let A_K := closedLoopMat A B K
  x ⬝ᵥ (P *ᵥ x) +
    2 * ∑ k : Fin N, γ ^ (k.1 + 1) * (w k ⬝ᵥ (P *ᵥ (A_K ^ (k.1 + 1) *ᵥ x))) +
    ∑ k : Fin N, γ ^ (k.1 + 1) * (w k ⬝ᵥ (P *ᵥ w k)) +
    2 * ∑ k : Fin N, γ ^ (k.1 + 1) *
      (w k ⬝ᵥ (P *ᵥ ∑ τ ∈ Finset.filter (fun t : Fin N ↦ t.1 < k.1) Finset.univ,
        A_K ^ (k.1 - τ.1) *ᵥ w τ))

/-- Definitional formula for `truncatedReturn`. -/
theorem truncatedReturn_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) (w : Fin N → n → ℝ) :
    truncatedReturn A B K P γ N x w =
      let A_K := closedLoopMat A B K
      x ⬝ᵥ (P *ᵥ x) +
        2 * ∑ k : Fin N, γ ^ (k.1 + 1) * (w k ⬝ᵥ (P *ᵥ (A_K ^ (k.1 + 1) *ᵥ x))) +
        ∑ k : Fin N, γ ^ (k.1 + 1) * (w k ⬝ᵥ (P *ᵥ w k)) +
        2 * ∑ k : Fin N, γ ^ (k.1 + 1) *
          (w k ⬝ᵥ (P *ᵥ ∑ τ ∈ Finset.filter (fun t : Fin N ↦ t.1 < k.1) Finset.univ,
            A_K ^ (k.1 - τ.1) *ᵥ w τ)) := by
  unfold truncatedReturn; rfl

/-- `(i, j)`-th $n \times n$ block of the symmetric block matrix $H_N$ (`\eqref{Eq:Hmatrix}`),
using 0-based `i, j : Fin N` corresponding to 1-based indices `i.1 + 1, j.1 + 1`. -/
def blockHBlock {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) {N : ℕ} (i j : Fin N) : Matrix n n ℝ :=
  let A_K := closedLoopMat A B K
  if i = j then γ ^ (i.1 + 1) • P
  else if i < j then γ ^ (j.1 + 1) • ((A_K ^ (j.1 - i.1))ᵀ * P)
  else γ ^ (i.1 + 1) • (P * A_K ^ (i.1 - j.1))

/-- Definitional formula for `blockHBlock`. -/
theorem blockHBlock_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) {N : ℕ} (i j : Fin N) :
    blockHBlock A B K P γ i j =
      if i = j then γ ^ (i.1 + 1) • P
      else if i < j then γ ^ (j.1 + 1) • ((closedLoopMat A B K ^ (j.1 - i.1))ᵀ * P)
      else γ ^ (i.1 + 1) • (P * closedLoopMat A B K ^ (i.1 - j.1)) := by
  unfold blockHBlock; rfl

/-- Diagonal blocks of `blockHBlock`. -/
@[simp]
theorem blockHBlock_diag {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) {N : ℕ} (i : Fin N) :
    blockHBlock A B K P γ i i = γ ^ (i.1 + 1) • P := by
  simp [blockHBlock]

/-- Upper off-diagonal blocks (`i < j`) of `blockHBlock`. -/
theorem blockHBlock_of_lt {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) {N : ℕ} {i j : Fin N} (hij : i < j) :
    blockHBlock A B K P γ i j =
      γ ^ (j.1 + 1) • ((closedLoopMat A B K ^ (j.1 - i.1))ᵀ * P) := by
  simp [blockHBlock, hij.ne, hij]

/-- Lower off-diagonal blocks (`j < i`) of `blockHBlock`. -/
theorem blockHBlock_of_gt {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) {N : ℕ} {i j : Fin N} (hij : j < i) :
    blockHBlock A B K P γ i j =
      γ ^ (i.1 + 1) • (P * closedLoopMat A B K ^ (i.1 - j.1)) := by
  simp [blockHBlock, hij.ne', hij.not_gt]

/-- Transpose symmetry across blocks of `blockHBlock` when `P` is symmetric. -/
theorem blockHBlock_transpose {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    {P : Matrix n n ℝ} (hP : P.IsSymm) (γ : ℝ) {N : ℕ} (i j : Fin N) :
    (blockHBlock A B K P γ i j)ᵀ = blockHBlock A B K P γ j i := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [blockHBlock_of_lt A B K P γ hij, blockHBlock_of_gt A B K P γ hij,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq]
  · simp [hP.eq]
  · rw [blockHBlock_of_gt A B K P γ hij, blockHBlock_of_lt A B K P γ hij,
      Matrix.transpose_smul, Matrix.transpose_mul, hP.eq]

/-- Block symmetric matrix $H_N \in \mathbb{R}^{Nn \times Nn}$ (`\eqref{Eq:Hmatrix}`), assembled
via `Matrix.ofSigmaBlocks` on `Σ _ : Fin N, n`. -/
def blockH {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) :
    Matrix (Σ _ : Fin N, n) (Σ _ : Fin N, n) ℝ :=
  Matrix.ofSigmaBlocks (blockHBlock A B K P γ (N := N))

/-- Definitional formula for `blockH`. -/
theorem blockH_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) :
    blockH A B K P γ N = Matrix.ofSigmaBlocks (blockHBlock A B K P γ (N := N)) := by
  unfold blockH; rfl

/-- Entrywise evaluation of `blockH`. -/
@[simp]
theorem blockH_apply {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) {N : ℕ} (a b : Σ _ : Fin N, n) :
    blockH A B K P γ N a b = blockHBlock A B K P γ a.1 b.1 a.2 b.2 := by
  unfold blockH; rfl

/-- `blockH` is symmetric whenever `P` is symmetric. -/
theorem isSymm_blockH {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    {P : Matrix n n ℝ} (hP : P.IsSymm) (γ : ℝ) (N : ℕ) :
    (blockH A B K P γ N).IsSymm := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [Matrix.transpose_apply, blockH_apply]
  exact congrFun (congrFun (blockHBlock_transpose A B K hP γ j i) u) v

/-- `blockH` is Hermitian whenever `P` is symmetric. -/
theorem isHermitian_blockH {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    {P : Matrix n n ℝ} (hP : P.IsSymm) (γ : ℝ) (N : ℕ) :
    (blockH A B K P γ N).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_blockH A B K hP γ N)

/-- Linear coefficient vector $L_N \in \mathbb{R}^{Nn}$ with $i$-th block
$\gamma^{i+1} P A_K^{i+1} x$ (`Sec/main-results.tex:20`, 0-based `i : Fin N`). -/
def linearCoeff {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) : (Σ _ : Fin N, n) → ℝ :=
  fun ⟨i, u⟩ ↦ (γ ^ (i.1 + 1) • (P *ᵥ (closedLoopMat A B K ^ (i.1 + 1) *ᵥ x))) u

/-- Definitional formula for `linearCoeff`. -/
theorem linearCoeff_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) :
    linearCoeff A B K P γ N x =
      fun ⟨i, u⟩ ↦ (γ ^ (i.1 + 1) • (P *ᵥ (closedLoopMat A B K ^ (i.1 + 1) *ᵥ x))) u := by
  unfold linearCoeff; rfl

/-- Coordinatewise evaluation of `linearCoeff`. -/
@[simp]
theorem linearCoeff_apply {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) {N : ℕ} (x : n → ℝ) (i : Fin N) (u : n) :
    linearCoeff A B K P γ N x ⟨i, u⟩ =
      γ ^ (i.1 + 1) * (P *ᵥ (closedLoopMat A B K ^ (i.1 + 1) *ᵥ x)) u := by
  unfold linearCoeff; rfl

/-- Constant quadratic offset $c = x^\top P x$. -/
def constCoeff {n : Type*} [Fintype n] (P : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (P *ᵥ x)

/-- Definitional formula for `constCoeff`. -/
theorem constCoeff_def {n : Type*} [Fintype n] (P : Matrix n n ℝ) (x : n → ℝ) :
    constCoeff P x = x ⬝ᵥ (P *ᵥ x) := by
  unfold constCoeff; rfl

/-- Quadratic form representation $S(z) = z^\top H_N z + 2 L_N^\top z + c$
(`\eqref{Eq:qudratic}`). -/
def quadReturnForm {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) (z : (Σ _ : Fin N, n) → ℝ) : ℝ :=
  z ⬝ᵥ (blockH A B K P γ N *ᵥ z) + 2 * (linearCoeff A B K P γ N x ⬝ᵥ z) + constCoeff P x

/-- Definitional formula for `quadReturnForm`. -/
theorem quadReturnForm_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) (z : (Σ _ : Fin N, n) → ℝ) :
    quadReturnForm A B K P γ N x z =
      z ⬝ᵥ (blockH A B K P γ N *ᵥ z) + 2 * (linearCoeff A B K P γ N x ⬝ᵥ z) +
        constCoeff P x := by
  unfold quadReturnForm; rfl

/-- Stack a sequence of noise vectors `w : Fin N → n → ℝ` into a single vector on `Σ _ : Fin N, n`,
representing $Z = [w_0^\top, \dots, w_{N-1}^\top]^\top$. -/
def stackVec {n : Type*} {N : ℕ} (w : Fin N → n → ℝ) : (Σ _ : Fin N, n) → ℝ :=
  fun p ↦ w p.1 p.2

/-- Definitional formula for `stackVec`. -/
theorem stackVec_def {n : Type*} {N : ℕ} (w : Fin N → n → ℝ) :
    stackVec w = fun p ↦ w p.1 p.2 := by
  unfold stackVec; rfl

/-- Coordinatewise evaluation of `stackVec`. -/
@[simp]
theorem stackVec_apply {n : Type*} {N : ℕ} (w : Fin N → n → ℝ) (i : Fin N) (u : n) :
    stackVec w ⟨i, u⟩ = w i u := by
  unfold stackVec; rfl

/-- Canonical linear equivalence `(Fin N → n → ℝ) ≃ₗ[ℝ] ((Σ _ : Fin N, n) → ℝ)` stacking `N`
noise vectors in $\mathbb{R}^n$ into $\mathbb{R}^{Nn}$. -/
def stackLinearEquiv (n : Type*) (N : ℕ) : (Fin N → n → ℝ) ≃ₗ[ℝ] ((Σ _ : Fin N, n) → ℝ) where
  toFun w p := w p.1 p.2
  invFun z i u := z ⟨i, u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `stackLinearEquiv`. -/
@[simp]
theorem stackLinearEquiv_apply {n : Type*} {N : ℕ} (w : Fin N → n → ℝ) :
    stackLinearEquiv n N w = stackVec w := by
  unfold stackLinearEquiv stackVec; rfl

/-- Evaluation of `(stackLinearEquiv n N).symm`. -/
@[simp]
theorem stackLinearEquiv_symm_apply {n : Type*} {N : ℕ} (z : (Σ _ : Fin N, n) → ℝ)
    (i : Fin N) (u : n) : (stackLinearEquiv n N).symm z i u = z ⟨i, u⟩ := by
  unfold stackLinearEquiv; rfl

end QuadraticReturnAndBlocks

section SpectralBounds

/-- Similarity-scaled closed-loop matrix $\hat{A}_K = P^{1/2} A_K P^{-1/2}$
(`Lem:AhatK`). -/
def scaledClosedLoopMat {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) : Matrix n n ℝ :=
  CFC.sqrt P * closedLoopMat A B K * (CFC.sqrt P)⁻¹

/-- Definitional formula for `scaledClosedLoopMat`. -/
theorem scaledClosedLoopMat_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) :
    scaledClosedLoopMat A B K P = CFC.sqrt P * closedLoopMat A B K * (CFC.sqrt P)⁻¹ := by
  unfold scaledClosedLoopMat; rfl

/-- Matrix power identity $\hat{A}_K^m = P^{1/2} A_K^m P^{-1/2}$ when `P.PosDef`. -/
theorem scaledClosedLoopMat_pow {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    {P : Matrix n n ℝ} (hP : P.PosDef) (m : ℕ) :
    scaledClosedLoopMat A B K P ^ m = CFC.sqrt P * closedLoopMat A B K ^ m * (CFC.sqrt P)⁻¹ := by
  have hunit : IsUnit (CFC.sqrt P) := hP.isStrictlyPositive.isUnit_cfcSqrt P
  have hdet : IsUnit (CFC.sqrt P).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinv_r : (CFC.sqrt P)⁻¹ * CFC.sqrt P = 1 := Matrix.nonsing_inv_mul _ hdet
  have hinv_l : CFC.sqrt P * (CFC.sqrt P)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one, hinv_l]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, scaledClosedLoopMat_def]
    calc CFC.sqrt P * closedLoopMat A B K ^ m * (CFC.sqrt P)⁻¹ *
          (CFC.sqrt P * closedLoopMat A B K * (CFC.sqrt P)⁻¹)
        = CFC.sqrt P * closedLoopMat A B K ^ m * ((CFC.sqrt P)⁻¹ * CFC.sqrt P) *
            closedLoopMat A B K * (CFC.sqrt P)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = CFC.sqrt P * (closedLoopMat A B K ^ m * closedLoopMat A B K) * (CFC.sqrt P)⁻¹ := by
            rw [hinv_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Spectral bound $\bar{\lambda} = \bigl[\frac{1}{\gamma}
(1 - \lambda_{\min}(P^{-1/2} Q_K P^{-1/2}))\bigr]^{1/2}$ from `\eqref{Eq:barlambda}`. -/
def spectralBoundBar {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Nonempty n]
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) : ℝ :=
  by classical
  exact if hM : ((CFC.sqrt P)⁻¹ * closedLoopCost Q R K * (CFC.sqrt P)⁻¹).IsHermitian
    then Real.sqrt (γ⁻¹ * (1 - hM.minEigenvalue)) else 0

/-- Explicit formula for `spectralBoundBar` whenever the congruence
$P^{-1/2} Q_K P^{-1/2}$ is Hermitian (for instance when `Q` and `R` are symmetric). -/
theorem spectralBoundBar_eq {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Nonempty n]
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ)
    (hM : ((CFC.sqrt P)⁻¹ * closedLoopCost Q R K * (CFC.sqrt P)⁻¹).IsHermitian) :
    spectralBoundBar Q R K P γ = Real.sqrt (γ⁻¹ * (1 - hM.minEigenvalue)) := by
  classical
  unfold spectralBoundBar
  simp only [hM, ↓reduceDIte]

/-- `spectralBoundBar` is always nonnegative. -/
theorem spectralBoundBar_nonneg {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Nonempty n]
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ) :
    0 ≤ spectralBoundBar Q R K P γ := by
  classical
  dsimp [spectralBoundBar]
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- Row-sum bound quantity $\phi_i = \sum_{j=1}^{i+1} \bar{\lambda}^j +
\sum_{j=1}^{N-(i+1)} (\gamma \bar{\lambda})^j$ (`\eqref{Eq:phi}`, 0-based `i : Fin N`). -/
def phiTerm (lamBar γ : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  (∑ j ∈ Finset.Icc 1 (i.1 + 1), lamBar ^ j) +
    ∑ j ∈ Finset.Icc 1 (N - (i.1 + 1)), (γ * lamBar) ^ j

/-- Definitional formula for `phiTerm`. -/
theorem phiTerm_def (lamBar γ : ℝ) (N : ℕ) (i : Fin N) :
    phiTerm lamBar γ N i =
      (∑ j ∈ Finset.Icc 1 (i.1 + 1), lamBar ^ j) +
        ∑ j ∈ Finset.Icc 1 (N - (i.1 + 1)), (γ * lamBar) ^ j := by
  unfold phiTerm; rfl

/-- `phiTerm` is nonnegative when `0 ≤ lamBar` and `0 ≤ γ`. -/
theorem phiTerm_nonneg {lamBar γ : ℝ} (hlam : 0 ≤ lamBar) (hγ : 0 ≤ γ) (N : ℕ) (i : Fin N) :
    0 ≤ phiTerm lamBar γ N i := by
  rw [phiTerm_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hlam _)
    (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (mul_nonneg hγ hlam) _)

/-- Block diagonal dominance assumption (`Ass:phi`): $\phi_i < 1$ for all $i = 1, \dots, N$. -/
def AssumptionPhi (lamBar γ : ℝ) (N : ℕ) : Prop :=
  ∀ i : Fin N, phiTerm lamBar γ N i < 1

/-- Definitional formula for `AssumptionPhi`. -/
theorem assumptionPhi_def (lamBar γ : ℝ) (N : ℕ) :
    AssumptionPhi lamBar γ N = (∀ i : Fin N, phiTerm lamBar γ N i < 1) := by
  unfold AssumptionPhi; rfl

/-- Characterization of `AssumptionPhi`. -/
@[simp, grind =]
theorem assumptionPhi_iff {lamBar γ : ℝ} {N : ℕ} :
    AssumptionPhi lamBar γ N ↔ ∀ i : Fin N, phiTerm lamBar γ N i < 1 := by
  unfold AssumptionPhi; exact Iff.rfl

end SpectralBounds

end Papers.arxiv_2510_23332
