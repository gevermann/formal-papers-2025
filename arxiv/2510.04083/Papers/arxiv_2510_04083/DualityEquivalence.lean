module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuexin Cao, Yibei Li, Zhuo Zou, Xiaoming
   Hu, "Inverse Continuous-Time Linear Quadratic Regulator: From Control Cost Matrix to Entire
   Cost Reconstruction", arXiv:2510.04083, https://arxiv.org/abs/2510.04083. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04083.ControlCostPointwise

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Structural Equivalence of Continuous-Time Inverse LQR Problems (Section 5, Proposition 5.1)

Formalization of Section 5 (`jssc-module.tex`, lines 871–942) of
`arXiv:2510.04083v1`, establishing the duality and structural equivalence between reconstructing
the control cost matrix `R` (Problem 1a) and reconstructing the state/terminal cost matrices
`(Q, F)` (Problem 2) via an auxiliary linear time-varying quadratic regulator (LQR-B):

1. **Auxiliary LTV LQR-B Formulation (Eq. (41), `jssc-module.tex:886-892`)**:
   - `Papers.«arxiv-2510.04083».dualStateMatrix` ($\bar{A}(t) = 0$),
     `Papers.«arxiv-2510.04083».dualInputMatrix` ($\bar{B}(t) = K(t)$),
     `Papers.«arxiv-2510.04083».dualTerminalCost` ($\bar{F} = R$),
     `Papers.«arxiv-2510.04083».dualStateCost` ($\bar{Q}(t) = B^{\mathsf{T}} P(t) B$),
     `Papers.«arxiv-2510.04083».dualControlCost` ($\bar{R}(t) = P(t)$).
   - Positive definiteness (`posDef_dualControlCost`, `posDef_dualStateCost`), constant DRE
     solution $\bar{P}(t) = R$ (`isTimeVaryingMatrixDREOn_dual`), optimal feedback law
     $v(t) = B z(t)$ (`dual_optimalFeedback_eq`, `lqrContinuousFeedback_dual_eq`), and forward
     trajectory optimality and uniqueness (`dual_lqrContinuousCost_feedback_le`,
     `dual_eqOn_feedback_of_lqrContinuousCost_eq`, `dual_eqOn_closedLoop_of_lqrContinuousCost_eq`).
2. **Proposition 5.1 (`jssc-module.tex:909-913`)**:
   - Part 1: Equivalence
     `problem1aSolutions A B Q F K t₀ t_f = dualProblem2aFSolutions B K P t₀ t_f`
     (`problem1aSolutions_eq_dualProblem2aFSolutions`,
     `problem1aSolutions_eq_dualProblem2aFSolutions_of_square`,
     `problem1aSolutions_and_dualProblem2aFSolutions_eq_singleton`).
   - Part 2: Equivalence of `dualProblem1aSolutions B K R t₀ t_f` with the primal feedback
     equations (`mem_dualProblem1aSolutions_iff_primal`), pseudoinverse + nullspace
     parametrization (`mem_dualProblem1aSolutions_iff_exists_mul_transpose`,
     `mem_dualProblem1aSolutions_iff_exists_mul_transpose_of_nonempty`), and embedding of
     Problem 2b DRE solutions (`matrixDRESol_mem_dualProblem1aSolutions`,
     `matrixDRESol_mem_dualProblem1aSolutions_of_square`).
3. **Concrete `Fin 2` Witness and Rectangular `m < n` Counterexample**:
   - `Papers.«arxiv-2510.04083».inverseLQR_duality_fin2_witness` verifying LQR-B positivity,
     constant DRE solution $\bar{P}(t) = I_2$, optimal feedback $B = I_2$, and both parts of
     Proposition 5.1 on the `Fin 2` rotational LQR system.
   - `Papers.«arxiv-2510.04083».section5_rectangular_posDef_counterexample` showing that for
     rectangular `m < n`, full rank of `B` and `K(t)` does not imply `P(t) ≻ 0` on `[t₀, t_f]`,
     explaining why the rectangular statements carry `hP_pd` while square `m = n` versions drop it.

## Main declarations

- `Papers.«arxiv-2510.04083».dualStateMatrix`, `Papers.«arxiv-2510.04083».dualInputMatrix`,
  `Papers.«arxiv-2510.04083».dualTerminalCost`, `Papers.«arxiv-2510.04083».dualStateCost`,
  `Papers.«arxiv-2510.04083».dualControlCost`.
- `Papers.«arxiv-2510.04083».posDef_dualControlCost`,
  `Papers.«arxiv-2510.04083».posDef_dualStateCost`,
  `Papers.«arxiv-2510.04083».isTimeVaryingMatrixDREOn_dual`,
  `Papers.«arxiv-2510.04083».dual_optimalFeedback_eq`,
  `Papers.«arxiv-2510.04083».lqrContinuousFeedback_dual_eq`,
  `Papers.«arxiv-2510.04083».dual_lqrContinuousCost_feedback_le`,
  `Papers.«arxiv-2510.04083».dual_eqOn_feedback_of_lqrContinuousCost_eq`,
  `Papers.«arxiv-2510.04083».dual_eqOn_closedLoop_of_lqrContinuousCost_eq`.
- `Papers.«arxiv-2510.04083».dualProblem2aFSolutions`,
  `Papers.«arxiv-2510.04083».problem1aSolutions_eq_dualProblem2aFSolutions`,
  `Papers.«arxiv-2510.04083».problem1aSolutions_eq_dualProblem2aFSolutions_of_square`,
  `Papers.«arxiv-2510.04083».problem1aSolutions_and_dualProblem2aFSolutions_eq_singleton`.
- `Papers.«arxiv-2510.04083».dualProblem1aSolutions`,
  `Papers.«arxiv-2510.04083».mem_dualProblem1aSolutions_iff_primal`,
  `Papers.«arxiv-2510.04083».mem_dualProblem1aSolutions_iff_exists_mul_transpose`,
  `Papers.«arxiv-2510.04083».mem_dualProblem1aSolutions_iff_exists_mul_transpose_of_nonempty`,
  `Papers.«arxiv-2510.04083».matrixDRESol_mem_dualProblem1aSolutions`,
  `Papers.«arxiv-2510.04083».matrixDRESol_mem_dualProblem1aSolutions_of_square`.
- `Papers.«arxiv-2510.04083».inverseLQR_duality_fin2_witness`,
  `Papers.«arxiv-2510.04083».section5_rectangular_posDef_counterexample`.

## Source correspondence

Corresponds to `arXiv:2510.04083v1` (`jssc-module.tex`, lines 871–942):
- Eq. (41) (`jssc-module.tex:886-892`): `dualStateMatrix`, `dualInputMatrix`, `dualTerminalCost`,
  `dualStateCost`, `dualControlCost`, `posDef_dualControlCost`, `posDef_dualStateCost`,
  `isTimeVaryingMatrixDREOn_dual`, `dual_optimalFeedback_eq`, `lqrContinuousFeedback_dual_eq`,
  `dual_lqrContinuousCost_feedback_le`, `dual_eqOn_feedback_of_lqrContinuousCost_eq`,
  `dual_eqOn_closedLoop_of_lqrContinuousCost_eq`.
- Proposition 5.1 (`jssc-module.tex:909-913`): `dualProblem2aFSolutions`,
  `problem1aSolutions_eq_dualProblem2aFSolutions`,
  `problem1aSolutions_eq_dualProblem2aFSolutions_of_square`,
  `problem1aSolutions_and_dualProblem2aFSolutions_eq_singleton`, `dualProblem1aSolutions`,
  `mem_dualProblem1aSolutions_iff_primal`, `mem_dualProblem1aSolutions_iff_exists_mul_transpose`,
  `mem_dualProblem1aSolutions_iff_exists_mul_transpose_of_nonempty`,
  `matrixDRESol_mem_dualProblem1aSolutions`,
  `matrixDRESol_mem_dualProblem1aSolutions_of_square`,
  `section5_rectangular_posDef_counterexample`.
-/

public section

open Matrix Set

namespace Papers.arxiv_2510_04083

/-! ### Private Continuity, Symmetry, and Square-PosDef Helpers -/

section PrivateHelpers

private lemma continuousOn_matrix_mul {X l m n : Type*} [TopologicalSpace X] [Fintype m]
    {A : X → Matrix l m ℝ} {B : X → Matrix m n ℝ} {s : Set X}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) : ContinuousOn (fun t ↦ A t * B t) s :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hA.prodMk hB)

private lemma hasDerivWithinAt_matrix_const {m n : Type*} [Finite m] [Finite n]
    (C : Matrix m n ℝ) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun _ : ℝ ↦ C) 0 s t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  change HasDerivWithinAt (fun _ : ℝ ↦ fun i j ↦ C i j) (fun _ _ ↦ (0 : ℝ)) s t
  exact (hasDerivWithinAt_pi (φ := fun _ : ℝ ↦ fun i j ↦ C i j) (φ' := fun _ _ ↦ (0 : ℝ))).mpr
    fun i ↦ (hasDerivWithinAt_pi (φ := fun _ : ℝ ↦ fun j ↦ C i j) (φ' := fun _ ↦ (0 : ℝ))).mpr
      fun j ↦ hasDerivWithinAt_const t s (C i j)

private lemma isSymm_backwardSylvesterSol_of_dual_feedbackEq {n m : ℕ}
    {A Q F : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {R_bar : Matrix (Fin m) (Fin m) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ ≤ t_f) (hQ : Q.IsSymm) (hF : F.IsSymm) (hK : ContinuousOn K (Icc t₀ t_f))
    (hR : R_bar.IsSymm)
    (hFb : ∀ t ∈ Icc t₀ t_f,
      (K t)ᵀ * R_bar = -(backwardSylvesterSol A Q B K F t₀ t_f t) * B) :
    ∀ t ∈ Icc t₀ t_f, (backwardSylvesterSol A Q B K F t₀ t_f t).IsSymm := by
  let P := backwardSylvesterSol A Q B K F t₀ t_f
  have hPsylv := isBackwardSylvesterOn_backwardSylvesterSol (A := A) (Q := Q) (B := B) (F := F)
    ht hK
  let Y : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ P t - (P t)ᵀ
  have hY_end : Y t_f = 0 := by
    simp only [Y, P, backwardSylvesterSol_end, hF.eq, sub_self]
  have hY_sylv : IsBackwardSylvesterOn A 0 B (fun _ ↦ 0) Y t₀ t_f := by
    rw [isBackwardSylvesterOn_iff]; intro t ht_mem
    have hPB : P t * B = -(K t)ᵀ * R_bar := by
      calc P t * B = -(-P t * B) := by rw [Matrix.neg_mul, neg_neg]
        _ = -((K t)ᵀ * R_bar) := congrArg (-·) (hFb t ht_mem).symm
        _ = -(K t)ᵀ * R_bar := (Matrix.neg_mul _ _).symm
    let D : Matrix (Fin n) (Fin n) ℝ := -(Aᵀ * P t) - P t * A + (K t)ᵀ * R_bar * K t - Q
    have hD_eq : -(Aᵀ * P t) - P t * (A + B * K t) - Q = D := by
      dsimp only [D]
      simp only [Matrix.mul_add, ← Matrix.mul_assoc (P t) B (K t), hPB, Matrix.neg_mul]
      abel
    have hP_deriv : HasDerivWithinAt P D (Icc t₀ t_f) t :=
      hD_eq ▸ hPsylv t ht_mem
    have hP_ij : ∀ i j : Fin n, HasDerivWithinAt (fun s ↦ P s i j) (D i j) (Icc t₀ t_f) t :=
      fun i j ↦ hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hP_deriv i) j
    have hY_deriv : HasDerivWithinAt Y (D - Dᵀ) (Icc t₀ t_f) t :=
      hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦
        (hP_ij i j).sub (hP_ij j i)
    have hDT : Dᵀ = -(Aᵀ * (P t)ᵀ) - (P t)ᵀ * A + (K t)ᵀ * R_bar * K t - Q := by
      dsimp only [D]
      simp only [transpose_sub, transpose_add, transpose_neg, transpose_mul, transpose_transpose,
        hR.eq, hQ.eq, Matrix.mul_assoc]
      abel
    have hY_rhs :
        D - Dᵀ = -(Aᵀ * Y t) - Y t * (A + B * (0 : Matrix (Fin m) (Fin n) ℝ)) - 0 := by
      rw [hDT]
      dsimp only [D]
      simp only [Y, Matrix.mul_zero, add_zero, sub_zero, Matrix.mul_sub, Matrix.sub_mul]
      abel
    exact hY_rhs ▸ hY_deriv
  have h0_sylv : IsBackwardSylvesterOn A 0 B (fun _ ↦ 0) (fun _ ↦ 0) t₀ t_f := by
    rw [isBackwardSylvesterOn_iff]; intro t _
    simpa using hasDerivWithinAt_matrix_const (0 : Matrix (Fin n) (Fin n) ℝ) (Icc t₀ t_f) t
  have hY_eq := eqOn_backwardSylvesterSol ht continuousOn_const hY_end hY_sylv
  have h0_eq := eqOn_backwardSylvesterSol ht continuousOn_const rfl h0_sylv
  intro t ht_mem
  have hYt0 : Y t = 0 := (hY_eq ht_mem).trans (h0_eq ht_mem).symm
  exact (sub_eq_zero.mp hYt0).symm

private lemma posDef_of_posSemidef_of_square_feedbackEq {m : ℕ}
    {B P K R : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) (hK : K.rank = m) (hEq : Bᵀ * P = -R * K) :
    P.PosDef := by
  have hRunit : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hPrank : P.rank = m := by
    refine le_antisymm P.rank_le_width ?_
    calc m = K.rank := hK.symm
      _ = (-R * K).rank := by
            rw [Matrix.neg_mul, rank_neg, rank_mul_eq_right_of_isUnit_det R K hRunit]
      _ = (Bᵀ * P).rank := by rw [hEq]
      _ ≤ P.rank := rank_mul_le_right Bᵀ P
  have hPinj : Function.Injective P.mulVec :=
    P.rank_eq_card_iff_mulVec_injective.mp (by simpa using hPrank)
  exact hP.posDef_iff_mulVec_injective.mpr hPinj

end PrivateHelpers

/-! ### 1. Auxiliary LTV LQR-B Definitions and Forward Optimality -/

section AuxiliaryLQRB

/-- Auxiliary LTV LQR-B state matrix $\bar{A}(t) = 0 \in \mathbb{R}^{m \times m}$
(Eq. (41), `jssc-module.tex:886`). -/
@[expose] def dualStateMatrix {m : ℕ} : ℝ → Matrix (Fin m) (Fin m) ℝ :=
  fun _ ↦ 0

/-- Definitional formula for `Papers.«arxiv-2510.04083».dualStateMatrix`. -/
theorem dualStateMatrix_def {m : ℕ} :
    dualStateMatrix (m := m) = fun _ : ℝ ↦ (0 : Matrix (Fin m) (Fin m) ℝ) := rfl

@[simp, grind =]
theorem dualStateMatrix_apply {m : ℕ} (t : ℝ) : dualStateMatrix (m := m) t = 0 := rfl

/-- Auxiliary LTV LQR-B input matrix $\bar{B}(t) = K(t) \in \mathbb{R}^{m \times n}$
(Eq. (41), `jssc-module.tex:886`). -/
@[expose]
def dualInputMatrix {m n : ℕ} (K : ℝ → Matrix (Fin m) (Fin n) ℝ) : ℝ → Matrix (Fin m) (Fin n) ℝ :=
  K

/-- Definitional formula for `Papers.«arxiv-2510.04083».dualInputMatrix`. -/
theorem dualInputMatrix_def {m n : ℕ} (K : ℝ → Matrix (Fin m) (Fin n) ℝ) :
    dualInputMatrix K = K := rfl

@[simp, grind =]
theorem dualInputMatrix_apply {m n : ℕ} (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t : ℝ) :
    dualInputMatrix K t = K t := rfl

/-- Auxiliary LTV LQR-B terminal cost matrix $\bar{F} = R \in \mathbb{R}^{m \times m}$
(Eq. (41), `jssc-module.tex:886`). -/
@[expose] def dualTerminalCost {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  R

/-- Definitional formula for `Papers.«arxiv-2510.04083».dualTerminalCost`. -/
theorem dualTerminalCost_def {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) :
    dualTerminalCost R = R := rfl

@[simp, grind =]
theorem dualTerminalCost_apply {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    dualTerminalCost R i j = R i j := rfl

/-- Auxiliary LTV LQR-B running state cost $\bar{Q}(t) = B^{\mathsf{T}} P(t) B$
(Eq. (41), `jssc-module.tex:886`). -/
@[expose] def dualStateCost {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Bᵀ * P t * B

/-- Definitional formula for `Papers.«arxiv-2510.04083».dualStateCost`. -/
theorem dualStateCost_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    dualStateCost B P = fun t ↦ Bᵀ * P t * B := rfl

@[simp, grind =]
theorem dualStateCost_apply {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    dualStateCost B P t = Bᵀ * P t * B := rfl

/-- Auxiliary LTV LQR-B running control cost $\bar{R}(t) = P(t)$
(Eq. (41), `jssc-module.tex:886`). -/
@[expose]
def dualControlCost {n : ℕ} (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P t

/-- Definitional formula for `Papers.«arxiv-2510.04083».dualControlCost`. -/
theorem dualControlCost_def {n : ℕ} (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    dualControlCost P = P := rfl

@[simp, grind =]
theorem dualControlCost_apply {n : ℕ} (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    dualControlCost P t = P t := rfl

/-- Positive definiteness of $\bar{R}(t) = P(t)$ (Eq. (41), `jssc-module.tex:886`). -/
theorem posDef_dualControlCost {n : ℕ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hP : (P t).PosDef) : (dualControlCost P t).PosDef := hP

/-- Positive definiteness of $\bar{Q}(t) = B^{\mathsf{T}} P(t) B$ when $P(t) \succ 0$ and
$\mathrm{rank}(B) = m$ (Eq. (41), `jssc-module.tex:886`). -/
theorem posDef_dualStateCost {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hP : (P t).PosDef) (hB : B.rank = m) : (dualStateCost B P t).PosDef := by
  have hBinj : Function.Injective B.mulVec :=
    B.rank_eq_card_iff_mulVec_injective.mp (by simpa using hB)
  rw [dualStateCost_apply, ← conjTranspose_eq_transpose_of_trivial]
  exact hP.conjTranspose_mul_mul_same hBinj

/-- Symmetry of $\bar{Q}(t) = B^{\mathsf{T}} P(t) B$ when $P(t)$ is symmetric. -/
theorem isSymm_dualStateCost {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hP : (P t).IsSymm) :
    (dualStateCost B P t).IsSymm := by
  rw [dualStateCost_apply, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    hP.eq, Matrix.mul_assoc]

/-- Continuity of $\bar{Q}(t) = B^{\mathsf{T}} P(t) B$ on `[t₀, t_f]` when `P` is continuous. -/
theorem continuousOn_dualStateCost {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t_f : ℝ}
    (hP : ContinuousOn P (Icc t₀ t_f)) :
    ContinuousOn (dualStateCost B P) (Icc t₀ t_f) :=
  continuousOn_matrix_mul (continuousOn_matrix_mul continuousOn_const hP) continuousOn_const

/-- **Constant DRE solution for LQR-B** (Eq. (41), `jssc-module.tex:886`): if `t₀ ≤ t_f`, `R` is
symmetric, `P(t) ≻ 0`, and `Bᵀ * P(t) = -R * K(t)` on `[t₀, t_f]`, then the constant function
$\bar{P}(t) = R$ solves the time-varying matrix DRE of LQR-B on `[t₀, t_f]`. -/
theorem isTimeVaryingMatrixDREOn_dual {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {t₀ t_f : ℝ}
    (_ht : t₀ ≤ t_f) (hR : R.IsSymm)
    (hP_pd : ∀ t ∈ Icc t₀ t_f, (P t).PosDef)
    (hEq : ∀ t ∈ Icc t₀ t_f, Bᵀ * P t = -R * K t) :
    Matrix.IsTimeVaryingMatrixDREOn (dualStateMatrix (m := m)) (dualStateCost B P)
      (dualInputMatrix K) (dualControlCost P) (fun _ ↦ R) t₀ t_f := by
  classical
  rw [Matrix.isTimeVaryingMatrixDREOn_iff]; intro t ht_mem
  have hPt_pd := hP_pd t ht_mem
  have hPt_symm : (P t).IsSymm := hPt_pd.isHermitian.isSymm
  have hPt_unit : IsUnit (P t).det := (isUnit_iff_isUnit_det (P t)).mp hPt_pd.isUnit
  have hKtTR : (K t)ᵀ * R = -(P t * B) := by
    have htr := congrArg transpose (hEq t ht_mem)
    simp only [transpose_mul, transpose_transpose, hPt_symm.eq, Matrix.neg_mul, transpose_neg,
      hR.eq] at htr
    calc (K t)ᵀ * R = -(-((K t)ᵀ * R)) := (neg_neg _).symm
      _ = -(P t * B) := by rw [← htr]
  have hrhs0 :
      Matrix.matrixDRERHS (dualStateMatrix (m := m) t) (dualInputMatrix K t)
        (dualControlCost P t)⁻¹ (dualStateCost B P t) R = 0 := by
    rw [Matrix.matrixDRERHS_def]
    simp only [dualStateMatrix_apply, dualInputMatrix_apply, dualStateCost_apply,
      dualControlCost_apply, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, neg_zero, sub_zero]
    have hRK : R * K t = -(Bᵀ * P t) := by
      calc R * K t = -(-R * K t) := by rw [Matrix.neg_mul, neg_neg]
        _ = -(Bᵀ * P t) := by rw [hEq t ht_mem]
    have hquad : R * K t * (P t)⁻¹ * (K t)ᵀ * R = Bᵀ * P t * B := by
      calc R * K t * (P t)⁻¹ * (K t)ᵀ * R
          = (R * K t) * (P t)⁻¹ * ((K t)ᵀ * R) := by simp only [Matrix.mul_assoc]
        _ = (-(Bᵀ * P t)) * (P t)⁻¹ * (-(P t * B)) := by rw [hRK, hKtTR]
        _ = Bᵀ * ((P t * (P t)⁻¹) * P t) * B := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        _ = Bᵀ * P t * B := by
              rw [Matrix.mul_nonsing_inv _ hPt_unit, Matrix.one_mul]
    rw [hquad, zero_add, sub_self]
  exact hrhs0.symm ▸ hasDerivWithinAt_matrix_const R (Icc t₀ t_f) t

/-- **Optimal feedback identities for LQR-B** (Eq. (41), `jssc-module.tex:886`): when `R` is
symmetric, `P(t) ≻ 0`, and `Bᵀ * P(t) = -R * K(t)` on `[t₀, t_f]`, we have
`K(t)ᵀ * R = -P(t) * B` and `-P(t)⁻¹ * K(t)ᵀ * R = B` for all `t ∈ [t₀, t_f]`. -/
theorem dual_optimalFeedback_eq {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {t₀ t_f : ℝ}
    (hR : R.IsSymm)
    (hP_pd : ∀ t ∈ Icc t₀ t_f, (P t).PosDef)
    (hEq : ∀ t ∈ Icc t₀ t_f, Bᵀ * P t = -R * K t) :
    (∀ t ∈ Icc t₀ t_f, (K t)ᵀ * R = -(dualControlCost P t) * B) ∧
      (∀ t ∈ Icc t₀ t_f, -(dualControlCost P t)⁻¹ * (K t)ᵀ * R = B) := by
  classical
  have h1 : ∀ t ∈ Icc t₀ t_f, (K t)ᵀ * R = -(dualControlCost P t) * B := fun t ht ↦ by
    have hPt_symm : (P t).IsSymm := (hP_pd t ht).isHermitian.isSymm
    have htr := congrArg transpose (hEq t ht)
    simp only [transpose_mul, transpose_transpose, hPt_symm.eq, Matrix.neg_mul, transpose_neg,
      hR.eq] at htr
    rw [dualControlCost_apply, Matrix.neg_mul]
    calc (K t)ᵀ * R = -(-((K t)ᵀ * R)) := (neg_neg _).symm
      _ = -(P t * B) := by rw [← htr]
  refine ⟨h1, fun t ht ↦ ?_⟩
  have hPt_unit : IsUnit (P t).det := (isUnit_iff_isUnit_det (P t)).mp (hP_pd t ht).isUnit
  have hfb := h1 t ht
  rw [dualControlCost_apply] at hfb ⊢
  calc -(P t)⁻¹ * (K t)ᵀ * R = -(P t)⁻¹ * ((K t)ᵀ * R) := by simp only [Matrix.mul_assoc]
    _ = -(P t)⁻¹ * (-P t * B) := by rw [hfb]
    _ = ((P t)⁻¹ * P t) * B := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    _ = B := by rw [Matrix.nonsing_inv_mul _ hPt_unit, Matrix.one_mul]

/-- The LQR-B Riccati state-feedback law `lqrContinuousFeedback (K t) (P t) R z` simplifies
identically to `B *ᵥ z` (Eq. (41), `jssc-module.tex:886`). -/
theorem lqrContinuousFeedback_dual_eq {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {t₀ t_f : ℝ}
    (hR : R.IsSymm)
    (hP_pd : ∀ t ∈ Icc t₀ t_f, (P t).PosDef)
    (hEq : ∀ t ∈ Icc t₀ t_f, Bᵀ * P t = -R * K t)
    {t : ℝ} (ht : t ∈ Icc t₀ t_f) (z : Fin m → ℝ) :
    Matrix.lqrContinuousFeedback (dualInputMatrix K t) (dualControlCost P t) R z = B *ᵥ z := by
  have hfb := (dual_optimalFeedback_eq hR hP_pd hEq).2 t ht
  simp only [Matrix.neg_mul] at hfb
  rw [Matrix.lqrContinuousFeedback_def, dualInputMatrix_apply, ← neg_mulVec, hfb]

/-- **Forward trajectory optimality for LQR-B** (Eq. (41), `jssc-module.tex:886`): along any
closed-loop trajectory `zStar` with `zStar'(t) = K(t) *ᵥ (B *ᵥ zStar(t))` and `zStar(t₀) = z₀`,
the LQR-B cost equals `z₀ ⬝ᵥ (R *ᵥ z₀)` and is less than or equal to the LQR-B cost of every
controlled trajectory `(z, v)` with continuous `v` starting at `z₀`. -/
theorem dual_lqrContinuousCost_feedback_le {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ ≤ t_f) (hK : ContinuousOn K (Icc t₀ t_f)) (hP_cont : ContinuousOn P (Icc t₀ t_f))
    (hR : R.IsSymm) (hP_pd : ∀ t ∈ Icc t₀ t_f, (P t).PosDef)
    (hEq : ∀ t ∈ Icc t₀ t_f, Bᵀ * P t = -R * K t)
    {zStar z : ℝ → Fin m → ℝ} {v : ℝ → Fin n → ℝ} {z₀ : Fin m → ℝ}
    (hzStar₀ : zStar t₀ = z₀)
    (hzStar : Matrix.IsControlledStateTrajectoryOn (dualStateMatrix (m := m))
      (dualInputMatrix K) zStar (fun t ↦ B *ᵥ zStar t) t₀ t_f)
    (hz₀ : z t₀ = z₀)
    (hz : Matrix.IsControlledStateTrajectoryOn (dualStateMatrix (m := m))
      (dualInputMatrix K) z v t₀ t_f)
    (hv : ContinuousOn v (Icc t₀ t_f)) :
    Matrix.lqrContinuousCost (dualStateCost B P) (dualControlCost P) (dualTerminalCost R)
        t₀ t_f zStar (fun t ↦ B *ᵥ zStar t) = z₀ ⬝ᵥ (R *ᵥ z₀) ∧
      Matrix.lqrContinuousCost (dualStateCost B P) (dualControlCost P) (dualTerminalCost R)
          t₀ t_f zStar (fun t ↦ B *ᵥ zStar t) ≤
        Matrix.lqrContinuousCost (dualStateCost B P) (dualControlCost P) (dualTerminalCost R)
          t₀ t_f z v := by
  have hDRE := isTimeVaryingMatrixDREOn_dual ht hR hP_pd hEq
  have hQ_symm : ∀ t ∈ Icc t₀ t_f, (dualStateCost B P t).IsSymm := fun t ht' ↦
    isSymm_dualStateCost B (hP_pd t ht').isHermitian.isSymm
  have hQ_cont := continuousOn_dualStateCost B hP_cont
  have hzStar_fb : Matrix.IsControlledStateTrajectoryOn (dualStateMatrix (m := m))
      (dualInputMatrix K) zStar
      (fun t ↦ Matrix.lqrContinuousFeedback (dualInputMatrix K t) (dualControlCost P t) R
        (zStar t)) t₀ t_f := by
    intro t ht'
    refine (hzStar t ht').congr_deriv ?_
    dsimp only
    rw [lqrContinuousFeedback_dual_eq hR hP_pd hEq ht' (zStar t)]
  have hcost_fb :
      Matrix.lqrContinuousCost (dualStateCost B P) (dualControlCost P) (dualTerminalCost R)
        t₀ t_f zStar
        (fun t ↦ Matrix.lqrContinuousFeedback (dualInputMatrix K t) (dualControlCost P t) R
          (zStar t)) =
      Matrix.lqrContinuousCost (dualStateCost B P) (dualControlCost P) (dualTerminalCost R)
        t₀ t_f zStar (fun t ↦ B *ᵥ zStar t) := by
    rw [Matrix.lqrContinuousCost_def, Matrix.lqrContinuousCost_def]
    congr 1
    refine intervalIntegral.integral_congr fun t ht' ↦ ?_
    rw [uIcc_of_le ht] at ht'
    rw [lqrContinuousFeedback_dual_eq hR hP_pd hEq ht' (zStar t)]
  have hval := Matrix.lqrContinuousCost_feedback_eq
    (A := dualStateMatrix (m := m)) (B := dualInputMatrix K)
    (Q := dualStateCost B P) (R := dualControlCost P)
    (P := fun _ ↦ R) (F := dualTerminalCost R)
    ht continuousOn_const hK hQ_cont hP_cont hQ_symm hP_pd hR hDRE rfl hzStar₀ hzStar_fb
  have hle := Matrix.lqrContinuousCost_feedback_le
    (A := dualStateMatrix (m := m)) (B := dualInputMatrix K)
    (Q := dualStateCost B P) (R := dualControlCost P)
    (P := fun _ ↦ R) (F := dualTerminalCost R)
    ht continuousOn_const hK hQ_cont hP_cont hQ_symm hP_pd hR hDRE rfl hzStar₀ hzStar_fb
    hz₀ hz hv
  rw [hcost_fb] at hval hle
  exact ⟨hval, hle⟩

/-- **Feedback uniqueness for LQR-B** (Eq. (41), `jssc-module.tex:886`): on `t₀ < t_f`, any
controlled trajectory `(z, v)` from `z₀` with continuous `v` attaining the optimal cost
`z₀ ⬝ᵥ (R *ᵥ z₀)` satisfies `v(t) = B *ᵥ z(t)` for all `t ∈ [t₀, t_f]`. -/
theorem dual_eqOn_feedback_of_lqrContinuousCost_eq {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hK : ContinuousOn K (Icc t₀ t_f)) (hP_cont : ContinuousOn P (Icc t₀ t_f))
    (hR : R.IsSymm) (hP_pd : ∀ t ∈ Icc t₀ t_f, (P t).PosDef)
    (hEq : ∀ t ∈ Icc t₀ t_f, Bᵀ * P t = -R * K t)
    {z : ℝ → Fin m → ℝ} {v : ℝ → Fin n → ℝ} {z₀ : Fin m → ℝ}
    (hz₀ : z t₀ = z₀)
    (hz : Matrix.IsControlledStateTrajectoryOn (dualStateMatrix (m := m))
      (dualInputMatrix K) z v t₀ t_f)
    (hv : ContinuousOn v (Icc t₀ t_f))
    (hcost : Matrix.lqrContinuousCost (dualStateCost B P) (dualControlCost P)
      (dualTerminalCost R) t₀ t_f z v = z₀ ⬝ᵥ (R *ᵥ z₀)) :
    EqOn v (fun t ↦ B *ᵥ z t) (Icc t₀ t_f) := by
  have hDRE := isTimeVaryingMatrixDREOn_dual ht.le hR hP_pd hEq
  have hQ_symm : ∀ t ∈ Icc t₀ t_f, (dualStateCost B P t).IsSymm := fun t ht' ↦
    isSymm_dualStateCost B (hP_pd t ht').isHermitian.isSymm
  have hQ_cont := continuousOn_dualStateCost B hP_cont
  have hfb := Matrix.eqOn_feedback_of_lqrContinuousCost_eq
    (A := dualStateMatrix (m := m)) (B := dualInputMatrix K)
    (Q := dualStateCost B P) (R := dualControlCost P)
    (P := fun _ ↦ R) (F := dualTerminalCost R)
    ht continuousOn_const hK hQ_cont hP_cont hQ_symm hP_pd hR hDRE rfl hz₀ hz hv hcost
  intro t ht'
  exact (hfb ht').trans (lqrContinuousFeedback_dual_eq hR hP_pd hEq ht' (z t))

/-- **Joint state-control uniqueness for LQR-B** (Eq. (41), `jssc-module.tex:886`): on
`t₀ < t_f`, any optimal admissible pair `(z, v)` from `z₀` coincides with the closed-loop
trajectory `zStar` and optimal feedback `vStar(t) = B *ᵥ zStar(t)` on `[t₀, t_f]`. -/
theorem dual_eqOn_closedLoop_of_lqrContinuousCost_eq {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hK : ContinuousOn K (Icc t₀ t_f)) (hP_cont : ContinuousOn P (Icc t₀ t_f))
    (hR : R.IsSymm) (hP_pd : ∀ t ∈ Icc t₀ t_f, (P t).PosDef)
    (hEq : ∀ t ∈ Icc t₀ t_f, Bᵀ * P t = -R * K t)
    {zStar z : ℝ → Fin m → ℝ} {v : ℝ → Fin n → ℝ} {z₀ : Fin m → ℝ}
    (hzStar₀ : zStar t₀ = z₀)
    (hzStar : Matrix.IsControlledStateTrajectoryOn (dualStateMatrix (m := m))
      (dualInputMatrix K) zStar (fun t ↦ B *ᵥ zStar t) t₀ t_f)
    (hz₀ : z t₀ = z₀)
    (hz : Matrix.IsControlledStateTrajectoryOn (dualStateMatrix (m := m))
      (dualInputMatrix K) z v t₀ t_f)
    (hv : ContinuousOn v (Icc t₀ t_f))
    (hcost : Matrix.lqrContinuousCost (dualStateCost B P) (dualControlCost P)
      (dualTerminalCost R) t₀ t_f z v = z₀ ⬝ᵥ (R *ᵥ z₀)) :
    EqOn z zStar (Icc t₀ t_f) ∧ EqOn v (fun t ↦ B *ᵥ zStar t) (Icc t₀ t_f) := by
  have hDRE := isTimeVaryingMatrixDREOn_dual ht.le hR hP_pd hEq
  have hQ_symm : ∀ t ∈ Icc t₀ t_f, (dualStateCost B P t).IsSymm := fun t ht' ↦
    isSymm_dualStateCost B (hP_pd t ht').isHermitian.isSymm
  have hQ_cont := continuousOn_dualStateCost B hP_cont
  have hzStar_fb : Matrix.IsControlledStateTrajectoryOn (dualStateMatrix (m := m))
      (dualInputMatrix K) zStar
      (fun t ↦ Matrix.lqrContinuousFeedback (dualInputMatrix K t) (dualControlCost P t) R
        (zStar t)) t₀ t_f := by
    intro t ht'
    refine (hzStar t ht').congr_deriv ?_
    dsimp only
    rw [lqrContinuousFeedback_dual_eq hR hP_pd hEq ht' (zStar t)]
  have hval := Matrix.lqrContinuousCost_feedback_eq
    (A := dualStateMatrix (m := m)) (B := dualInputMatrix K)
    (Q := dualStateCost B P) (R := dualControlCost P)
    (P := fun _ ↦ R) (F := dualTerminalCost R)
    ht.le continuousOn_const hK hQ_cont hP_cont hQ_symm hP_pd hR hDRE rfl hzStar₀ hzStar_fb
  obtain ⟨hz_eq, hv_eq⟩ := Matrix.eqOn_closedLoop_of_lqrContinuousCost_eq
    (A := dualStateMatrix (m := m)) (B := dualInputMatrix K)
    (Q := dualStateCost B P) (R := dualControlCost P)
    (P := fun _ ↦ R) (F := dualTerminalCost R)
    ht continuousOn_const hK hQ_cont hP_cont hQ_symm hP_pd hR hDRE rfl hzStar₀ hzStar_fb
    hz₀ hz hv (hcost.trans hval.symm)
  refine ⟨hz_eq, fun t ht' ↦ ?_⟩
  exact (hv_eq ht').trans (lqrContinuousFeedback_dual_eq hR hP_pd hEq ht' (zStar t))

end AuxiliaryLQRB

/-! ### 2. Structural Equivalence of Problem 1(a) and Problem 2(a) (Proposition 5.1) -/

section Proposition8

/-- Solution set for Problem 2(a) on the auxiliary LTV LQR-B system
(`jssc-module.tex:909-913`): constant positive definite terminal
matrices `R_bar` solving the LQR-B DRE with positive definite control cost `R̄(t) = P(t)`,
`Q̄(t) = Bᵀ * P(t) * B`, and generating the optimal LQR-B feedback `K̄(t) = B`. -/
@[expose] def dualProblem2aFSolutions {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t₀ t_f : ℝ) : Set (Matrix (Fin m) (Fin m) ℝ) :=
  { R_bar | R_bar.PosDef ∧
    (∀ t ∈ Set.Icc t₀ t_f, (dualControlCost P t).PosDef) ∧
    Matrix.IsTimeVaryingMatrixDREOn (dualStateMatrix (m := m)) (dualStateCost B P)
      (dualInputMatrix K) (dualControlCost P) (fun _ ↦ R_bar) t₀ t_f ∧
    ∀ t ∈ Set.Icc t₀ t_f, (K t)ᵀ * R_bar = -(dualControlCost P t) * B }

/-- Definitional formula for `Papers.«arxiv-2510.04083».dualProblem2aFSolutions`. -/
theorem dualProblem2aFSolutions_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t₀ t_f : ℝ) :
    dualProblem2aFSolutions B K P t₀ t_f =
      { R_bar | R_bar.PosDef ∧
        (∀ t ∈ Set.Icc t₀ t_f, (dualControlCost P t).PosDef) ∧
        Matrix.IsTimeVaryingMatrixDREOn (dualStateMatrix (m := m)) (dualStateCost B P)
          (dualInputMatrix K) (dualControlCost P) (fun _ ↦ R_bar) t₀ t_f ∧
        ∀ t ∈ Set.Icc t₀ t_f, (K t)ᵀ * R_bar = -(dualControlCost P t) * B } := rfl

@[simp, grind =]
theorem mem_dualProblem2aFSolutions_iff {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {t₀ t_f : ℝ} {R_bar : Matrix (Fin m) (Fin m) ℝ} :
    R_bar ∈ dualProblem2aFSolutions B K P t₀ t_f ↔
      R_bar.PosDef ∧
        (∀ t ∈ Set.Icc t₀ t_f, (dualControlCost P t).PosDef) ∧
        Matrix.IsTimeVaryingMatrixDREOn (dualStateMatrix (m := m)) (dualStateCost B P)
          (dualInputMatrix K) (dualControlCost P) (fun _ ↦ R_bar) t₀ t_f ∧
        ∀ t ∈ Set.Icc t₀ t_f, (K t)ᵀ * R_bar = -(dualControlCost P t) * B := Iff.rfl

/-- **Proposition 5.1, Part 1** (`jssc-module.tex:909-913`): when
`t₀ ≤ t_f`, `Q, F ≽ 0`, `K` is continuous on `[t₀, t_f]`, and the backward Sylvester solution
`P(t)` is positive definite on `[t₀, t_f]`, the solution set of Problem 1(a) for LQR-A equals
the constant positive definite solution set `dualProblem2aFSolutions` of Problem 2(a) for LQR-B.
-/
theorem problem1aSolutions_eq_dualProblem2aFSolutions {n m : ℕ}
    {A Q F : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hF : F.PosSemidef)
    (hK : ContinuousOn K (Icc t₀ t_f))
    (hP_pd : ∀ t ∈ Icc t₀ t_f, (backwardSylvesterSol A Q B K F t₀ t_f t).PosDef) :
    problem1aSolutions A B Q F K t₀ t_f =
      dualProblem2aFSolutions B K (backwardSylvesterSol A Q B K F t₀ t_f) t₀ t_f := by
  ext R_bar
  rw [mem_problem1aSolutions_iff, mem_dualProblem2aFSolutions_iff]
  constructor
  · rintro ⟨hR, hEq⟩
    exact ⟨hR, fun t ht_mem ↦ posDef_dualControlCost (hP_pd t ht_mem),
      isTimeVaryingMatrixDREOn_dual ht hR.isHermitian.isSymm hP_pd hEq,
      (dual_optimalFeedback_eq hR.isHermitian.isSymm hP_pd hEq).1⟩
  · rintro ⟨hR, _, _, hFb⟩
    have hPsymm := isSymm_backwardSylvesterSol_of_dual_feedbackEq ht hQ.isHermitian.isSymm
      hF.isHermitian.isSymm hK hR.isHermitian.isSymm hFb
    refine ⟨hR, fun t ht_mem ↦ ?_⟩
    have htr := congrArg transpose (hFb t ht_mem)
    simp only [dualControlCost_apply, transpose_mul, transpose_transpose,
      hR.isHermitian.isSymm.eq, Matrix.neg_mul, transpose_neg, (hPsymm t ht_mem).eq] at htr
    calc Bᵀ * backwardSylvesterSol A Q B K F t₀ t_f t
        = -(-(Bᵀ * backwardSylvesterSol A Q B K F t₀ t_f t)) := (neg_neg _).symm
      _ = -(R_bar * K t) := by rw [← htr]
      _ = -R_bar * K t := (Matrix.neg_mul _ _).symm

/-- **Proposition 5.1, Part 1 (square full-rank specialization)**: when `n = m` and
`∀ t ∈ [t₀, t_f], (K t).rank = m`, positive definiteness of `backwardSylvesterSol` holds
automatically whenever solutions exist, so `problem1aSolutions` and `dualProblem2aFSolutions`
coincide without an explicit `P(t) ≻ 0` hypothesis. -/
theorem problem1aSolutions_eq_dualProblem2aFSolutions_of_square {m : ℕ}
    {A Q F B : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin m) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hF : F.PosSemidef)
    (hK : ContinuousOn K (Icc t₀ t_f))
    (hK_rank : ∀ t ∈ Icc t₀ t_f, (K t).rank = m) :
    problem1aSolutions A B Q F K t₀ t_f =
      dualProblem2aFSolutions B K (backwardSylvesterSol A Q B K F t₀ t_f) t₀ t_f := by
  ext R_bar
  constructor
  · intro hR
    rcases mem_problem1aSolutions_iff.mp hR with ⟨hR_pd, hEq⟩
    have hP_eq := eqOn_matrixDRESol_of_isBackwardSylvesterOn ht hQ hR_pd hF
      (isBackwardSylvesterOn_backwardSylvesterSol ht hK) hEq backwardSylvesterSol_end
    have hP_pd : ∀ t ∈ Icc t₀ t_f, (backwardSylvesterSol A Q B K F t₀ t_f t).PosDef :=
      fun t ht_mem ↦ by
        have hPsd : (backwardSylvesterSol A Q B K F t₀ t_f t).PosSemidef := by
          rw [hP_eq ht_mem]
          exact posSemidef_matrixDRESol ht hQ hR_pd hF t ht_mem
        exact posDef_of_posSemidef_of_square_feedbackEq hPsd hR_pd (hK_rank t ht_mem)
          (hEq t ht_mem)
    rw [← problem1aSolutions_eq_dualProblem2aFSolutions ht hQ hF hK hP_pd]
    exact hR
  · intro hR
    rcases mem_dualProblem2aFSolutions_iff.mp hR with ⟨hR_pd, _, _, hFb⟩
    have hPsymm := isSymm_backwardSylvesterSol_of_dual_feedbackEq ht hQ.isHermitian.isSymm
      hF.isHermitian.isSymm hK hR_pd.isHermitian.isSymm hFb
    refine mem_problem1aSolutions_iff.mpr ⟨hR_pd, fun t ht_mem ↦ ?_⟩
    have htr := congrArg transpose (hFb t ht_mem)
    simp only [dualControlCost_apply, transpose_mul, transpose_transpose,
      hR_pd.isHermitian.isSymm.eq, Matrix.neg_mul, transpose_neg, (hPsymm t ht_mem).eq] at htr
    calc Bᵀ * backwardSylvesterSol A Q B K F t₀ t_f t
        = -(-(Bᵀ * backwardSylvesterSol A Q B K F t₀ t_f t)) := (neg_neg _).symm
      _ = -(R_bar * K t) := by rw [← htr]
      _ = -R_bar * K t := (Matrix.neg_mul _ _).symm

/-- **Proposition 5.1, Part 1 (unique singleton characterization)**
(`jssc-module.tex:909-913`): whenever non-empty and
`(K t₁).rank = m` at some `t₁ ∈ [t₀, t_f]`, both `problem1aSolutions` and
`dualProblem2aFSolutions` equal the singleton `{particularRPosDef B (P t₁) (K t₁)}`. -/
theorem problem1aSolutions_and_dualProblem2aFSolutions_eq_singleton {n m : ℕ}
    {A Q F : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f t₁ : ℝ}
    (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hF : F.PosSemidef)
    (hK : ContinuousOn K (Icc t₀ t_f))
    (hP_pd : ∀ t ∈ Icc t₀ t_f, (backwardSylvesterSol A Q B K F t₀ t_f t).PosDef)
    (hne : (problem1aSolutions A B Q F K t₀ t_f).Nonempty)
    (ht₁ : t₁ ∈ Icc t₀ t_f) (hKt₁ : (K t₁).rank = m) :
    problem1aSolutions A B Q F K t₀ t_f =
        {particularRPosDef B (backwardSylvesterSol A Q B K F t₀ t_f t₁) (K t₁)} ∧
      dualProblem2aFSolutions B K (backwardSylvesterSol A Q B K F t₀ t_f) t₀ t_f =
        {particularRPosDef B (backwardSylvesterSol A Q B K F t₀ t_f t₁) (K t₁)} := by
  have hwp := problem1a_wellPosed_of_exists_rank_eq ht hQ hF hK hne ht₁ hKt₁
  have hsing : problem1aSolutions A B Q F K t₀ t_f =
      {particularRPosDef B (backwardSylvesterSol A Q B K F t₀ t_f t₁) (K t₁)} := by
    ext R
    simp only [mem_singleton_iff]
    exact ⟨hwp.2.2.2.2.2 R, fun hR ↦ hR ▸ hwp.2.2.2.2.1⟩
  rw [← problem1aSolutions_eq_dualProblem2aFSolutions ht hQ hF hK hP_pd]
  exact ⟨hsing, hsing⟩

/-- Solution set for Problem 1(a) on the auxiliary LTV LQR-B system
(`jssc-module.tex:909-913`): trajectories `R_bar : ℝ → ℝ^{n×n}`
with `R_bar(t) ≻ 0` satisfying `K(t)ᵀ * R = -R_bar(t) * B` on `[t₀, t_f]`. -/
@[expose] def dualProblem1aSolutions {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (t₀ t_f : ℝ) : Set (ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  { R_bar | ∀ t ∈ Set.Icc t₀ t_f, (R_bar t).PosDef ∧ (K t)ᵀ * R = -(R_bar t) * B }

/-- Definitional formula for `Papers.«arxiv-2510.04083».dualProblem1aSolutions`. -/
theorem dualProblem1aSolutions_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (t₀ t_f : ℝ) :
    dualProblem1aSolutions B K R t₀ t_f =
      { R_bar | ∀ t ∈ Set.Icc t₀ t_f, (R_bar t).PosDef ∧ (K t)ᵀ * R = -(R_bar t) * B } := rfl

@[simp, grind =]
theorem mem_dualProblem1aSolutions_iff {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {t₀ t_f : ℝ} {R_bar : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    R_bar ∈ dualProblem1aSolutions B K R t₀ t_f ↔
      ∀ t ∈ Set.Icc t₀ t_f, (R_bar t).PosDef ∧ (K t)ᵀ * R = -(R_bar t) * B := Iff.rfl

/-- **Proposition 5.1, Part 2 (primal equivalence)**
(`jssc-module.tex:909-913`): for symmetric `R`,
`P ∈ dualProblem1aSolutions B K R t₀ t_f` holds iff `P(t) ≻ 0` and `Bᵀ * P(t) = -R * K(t)` for
all `t ∈ [t₀, t_f]`. -/
theorem mem_dualProblem1aSolutions_iff_primal {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {t₀ t_f : ℝ} (hR : R.IsSymm)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    P ∈ dualProblem1aSolutions B K R t₀ t_f ↔
      ∀ t ∈ Icc t₀ t_f, (P t).PosDef ∧ Bᵀ * P t = -R * K t := by
  rw [mem_dualProblem1aSolutions_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun hP ↦ ?_
  have hPsymm : (P t).IsSymm := hP.isHermitian.isSymm
  constructor
  · intro hFb
    have htr := congrArg transpose hFb
    simp only [transpose_mul, transpose_transpose, hR.eq, Matrix.neg_mul, transpose_neg,
      hPsymm.eq] at htr
    calc Bᵀ * P t = -(-(Bᵀ * P t)) := (neg_neg _).symm
      _ = -(R * K t) := by rw [← htr]
      _ = -R * K t := (Matrix.neg_mul _ _).symm
  · intro hEq
    have htr := congrArg transpose hEq
    simp only [transpose_mul, transpose_transpose, hPsymm.eq, Matrix.neg_mul, transpose_neg,
      hR.eq] at htr
    calc (K t)ᵀ * R = -(-((K t)ᵀ * R)) := (neg_neg _).symm
      _ = -(P t * B) := by rw [← htr]
      _ = -(P t) * B := (Matrix.neg_mul _ _).symm

/-- **Proposition 5.1, Part 2 (pseudoinverse + nullspace parametrization)**
(`jssc-module.tex:928-934`, line 931): when
`R ∈ symmAdmissibleR B K t₀ t_f` and `Bᵀ * P_star(t) = -R * K(t)` is pointwise consistent with
some `P_star(t) ≻ 0`, `P ∈ dualProblem1aSolutions B K R t₀ t_f` holds iff at each `t ∈ [t₀, t_f]`
there exists `W : Matrix (Fin n) (Fin (n - B.rank)) ℝ` with injective `W.mulVec`, `Bᵀ * W = 0`,
and `P t = -(K t)ᵀ * R * (R * K t * B).pinv * R * K t + W * Wᵀ`. -/
theorem mem_dualProblem1aSolutions_iff_exists_mul_transpose {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {t₀ t_f : ℝ}
    (hR : R ∈ symmAdmissibleR B K t₀ t_f)
    (hCons : ∀ t ∈ Icc t₀ t_f,
      ∃ P_star : Matrix (Fin n) (Fin n) ℝ, P_star.PosDef ∧ Bᵀ * P_star = -R * K t)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    P ∈ dualProblem1aSolutions B K R t₀ t_f ↔
      ∀ t ∈ Icc t₀ t_f,
        ∃ W : Matrix (Fin n) (Fin (n - B.rank)) ℝ,
          Function.Injective W.mulVec ∧ Bᵀ * W = 0 ∧
          P t = -(K t)ᵀ * R * (R * K t * B).pinv * R * K t + W * Wᵀ := by
  have hR_pd : R.PosDef := (mem_symmAdmissibleR_iff.mp hR).1
  have hR_symm : R.IsSymm := hR_pd.isHermitian.isSymm
  rw [mem_dualProblem1aSolutions_iff]
  refine forall₂_congr fun t ht ↦ ?_
  obtain ⟨P_star, hP_star_pd, hP_star_eq⟩ := hCons t ht
  have hFb_star : (K t)ᵀ * R = -P_star * B := by
    have htr := congrArg transpose hP_star_eq
    simp only [transpose_mul, transpose_transpose, hP_star_pd.isHermitian.isSymm.eq,
      Matrix.neg_mul, transpose_neg, hR_symm.eq] at htr
    calc (K t)ᵀ * R = -(-((K t)ᵀ * R)) := (neg_neg _).symm
      _ = -(P_star * B) := by rw [← htr]
      _ = -P_star * B := (Matrix.neg_mul _ _).symm
  have hStrict : IsStrictAdmissibleGainAt (K t) B :=
    (exists_posDef_posDef_feedbackEq_iff (K t) B).mp ⟨P_star, R, hP_star_pd, hR_pd, hFb_star⟩
  rw [hStrict.2]
  simpa only [particularRPosDef_def, transpose_transpose] using
    posDef_feedbackEq_iff_particularRPosDef_add_mul_transpose hR_pd
      ⟨P_star, hP_star_pd, hFb_star⟩ (P t)

/-- **Proposition 5.1, Part 2 (non-empty trajectory form)**: when `R ∈ symmAdmissibleR B K t₀ t_f`
and `dualProblem1aSolutions B K R t₀ t_f` is non-empty, `P ∈ dualProblem1aSolutions B K R t₀ t_f`
is characterized pointwise by `P t = -(K t)ᵀ * R * (R * K t * B).pinv * R * K t + W * Wᵀ`. -/
theorem mem_dualProblem1aSolutions_iff_exists_mul_transpose_of_nonempty {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {t₀ t_f : ℝ}
    (hR : R ∈ symmAdmissibleR B K t₀ t_f)
    (hne : (dualProblem1aSolutions B K R t₀ t_f).Nonempty)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    P ∈ dualProblem1aSolutions B K R t₀ t_f ↔
      ∀ t ∈ Icc t₀ t_f,
        ∃ W : Matrix (Fin n) (Fin (n - B.rank)) ℝ,
          Function.Injective W.mulVec ∧ Bᵀ * W = 0 ∧
          P t = -(K t)ᵀ * R * (R * K t * B).pinv * R * K t + W * Wᵀ := by
  obtain ⟨P_star, hP_star⟩ := hne
  have hR_symm : R.IsSymm := (mem_symmAdmissibleR_iff.mp hR).1.isHermitian.isSymm
  have hCons : ∀ t ∈ Icc t₀ t_f,
      ∃ P₀ : Matrix (Fin n) (Fin n) ℝ, P₀.PosDef ∧ Bᵀ * P₀ = -R * K t := fun t ht ↦
    ⟨P_star t, (mem_dualProblem1aSolutions_iff_primal hR_symm P_star).mp hP_star t ht⟩
  exact mem_dualProblem1aSolutions_iff_exists_mul_transpose hR hCons P

/-- **Proposition 5.1, Part 2 (embedding of Problem 2b DRE solutions)**
(`jssc-module.tex:909-913`): every
`(Q, F) ∈ problem2bSolutions A B R K t₀ t_f` whose canonical DRE solution
`matrixDRESol A B Q R F t₀ t_f` is positive definite on `[t₀, t_f]` lies in
`dualProblem1aSolutions B K R t₀ t_f`. -/
theorem matrixDRESol_mem_dualProblem1aSolutions {n m : ℕ}
    {A Q F : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (hQF : (Q, F) ∈ problem2bSolutions A B R K t₀ t_f)
    (hP_pd : ∀ t ∈ Icc t₀ t_f, (matrixDRESol A B Q R F t₀ t_f t).PosDef) :
    matrixDRESol A B Q R F t₀ t_f ∈ dualProblem1aSolutions B K R t₀ t_f := by
  rcases isGeneratedFeedback_iff.mp (mem_problem2bSolutions_iff.mp hQF) with ⟨_, _, hR, hEq⟩
  exact (mem_dualProblem1aSolutions_iff_primal hR.isHermitian.isSymm _).mpr
    fun t ht ↦ ⟨hP_pd t ht, hEq t ht⟩

/-- **Proposition 5.1, Part 2 (square full-rank embedding)**: when `n = m` and
`∀ t ∈ [t₀, t_f], (K t).rank = m`, every `(Q, F) ∈ problem2bSolutions A B R K t₀ t_f` has
`matrixDRESol A B Q R F t₀ t_f ∈ dualProblem1aSolutions B K R t₀ t_f`. -/
theorem matrixDRESol_mem_dualProblem1aSolutions_of_square {m : ℕ}
    {A Q F B R : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin m) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ ≤ t_f)
    (hQF : (Q, F) ∈ problem2bSolutions A B R K t₀ t_f)
    (hK_rank : ∀ t ∈ Icc t₀ t_f, (K t).rank = m) :
    matrixDRESol A B Q R F t₀ t_f ∈ dualProblem1aSolutions B K R t₀ t_f := by
  rcases isGeneratedFeedback_iff.mp (mem_problem2bSolutions_iff.mp hQF) with ⟨hQ, hF, hR, hEq⟩
  refine matrixDRESol_mem_dualProblem1aSolutions hQF fun t ht_mem ↦ ?_
  exact posDef_of_posSemidef_of_square_feedbackEq
    (posSemidef_matrixDRESol ht hQ hR hF t ht_mem) hR (hK_rank t ht_mem) (hEq t ht_mem)

end Proposition8

/-! ### 3. Concrete `Fin 2` Rotational LQR Duality Witness -/

section Witnesses

/-- Concrete `Fin 2` witness verifying Section 5 (Eq. (41) and Proposition 5.1,
`jssc-module.tex:886-913`) on the rotational LQR system
`A = [[0, 1], [-1, 0]]`, `B = R = F = I₂`, `Q = 0`, `P(t) = (2 - t)⁻¹ • I₂`, `K(t) = -P(t)` on
`[0, 1]`:
1. `(dualControlCost P t).PosDef` and `(dualStateCost B P t).PosDef` for all `t ∈ [0, 1]`.
2. Constant DRE solution $\bar{P}(t) = I_2$ for LQR-B.
3. Optimal feedback law `B = I₂` for LQR-B (`(K t)ᵀ * 1 = -(dualControlCost P t) * B` and
   `lqrContinuousFeedback (dualInputMatrix K t) (dualControlCost P t) 1 z = B *ᵥ z`).
4. Proposition 5.1, Part 1: `problem1aSolutions` equals `dualProblem2aFSolutions`, and both equal
   `{I₂}`.
5. Proposition 5.1, Part 2: `I₂ ∈ symmAdmissibleR B K 0 1`,
   `(Q, F) ∈ problem2bSolutions A B 1 K 0 1`,
   `matrixDRESol A B Q 1 F 0 1 ∈ dualProblem1aSolutions B K 1 0 1`, and
   `P ∈ dualProblem1aSolutions B K 1 0 1`. -/
theorem inverseLQR_duality_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let F : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (2 - t)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ -P t
    (∀ t ∈ Icc (0 : ℝ) 1, (dualControlCost P t).PosDef ∧ (dualStateCost B P t).PosDef) ∧
      Matrix.IsTimeVaryingMatrixDREOn (dualStateMatrix (m := 2)) (dualStateCost B P)
        (dualInputMatrix K) (dualControlCost P) (fun _ ↦ R) 0 1 ∧
      ((∀ t ∈ Icc (0 : ℝ) 1, (K t)ᵀ * R = -(dualControlCost P t) * B) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : Fin 2 → ℝ,
          Matrix.lqrContinuousFeedback (dualInputMatrix K t) (dualControlCost P t) R z =
            B *ᵥ z)) ∧
      (problem1aSolutions A B Q F K 0 1 =
          dualProblem2aFSolutions B K (backwardSylvesterSol A Q B K F 0 1) 0 1 ∧
        problem1aSolutions A B Q F K 0 1 = {R}) ∧
      (R ∈ symmAdmissibleR B K 0 1 ∧
        (Q, F) ∈ problem2bSolutions A B R K 0 1 ∧
        matrixDRESol A B Q R F 0 1 ∈ dualProblem1aSolutions B K R 0 1 ∧
        P ∈ dualProblem1aSolutions B K R 0 1) := by
  intro A B Q R F P K
  obtain ⟨_, hP_sylv, hP_eq_sylv, hP_eq_dre⟩ := Matrix.backwardSylvester_fin2_witness
  have hP_pd : ∀ t ∈ Icc (0 : ℝ) 1, (P t).PosDef := fun t ht ↦
    PosDef.one.smul (inv_pos.mpr (by linarith [ht.2]))
  have hB_rank : B.rank = 2 := by simp [B]
  have hEq : ∀ t ∈ Icc (0 : ℝ) 1, Bᵀ * P t = -R * K t := fun t _ ↦ by
    simp [B, R, K]
  have hK_rank : ∀ t ∈ Icc (0 : ℝ) 1, (K t).rank = 2 := fun t ht ↦ by
    have hunit : IsUnit (K t) := by
      rw [isUnit_iff_isUnit_det]
      have hdet : (K t).det = ((2 - t)⁻¹) ^ 2 := by
        simp only [K, P, det_neg, det_smul, Fintype.card_fin, det_one, mul_one]
        ring
      rw [hdet]
      exact (pow_ne_zero 2 (inv_ne_zero (by linarith [ht.2]))).isUnit
    simpa using (K t).rank_eq_card_iff_mulVec_injective.mpr
      (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
  have hCont : ContinuousOn K (Icc (0 : ℝ) 1) := by
    have hinv : ContinuousOn (fun t : ℝ ↦ (2 - t)⁻¹) (Icc (0 : ℝ) 1) :=
      ((continuousOn_const (c := (2 : ℝ))).sub continuousOn_id).inv₀
        fun t ht ↦ show (2 : ℝ) - t ≠ 0 by linarith [ht.2]
    exact (hinv.smul continuousOn_const).neg
  have hGen : IsGeneratedFeedback A B Q F R K 0 1 := by
    refine ⟨PosSemidef.zero, PosDef.one.posSemidef, PosDef.one, fun t ht ↦ ?_⟩
    have hPeq := (hP_eq_dre ht).symm
    dsimp only at hPeq
    rw [hPeq]
    exact hEq t ht
  have hP1a_R : R ∈ problem1aSolutions A B Q F K 0 1 :=
    (mem_problem1aSolutions_iff_isGeneratedFeedback (A := A) (B := B) (Q := Q) (F := F)
      (K := K) zero_le_one PosSemidef.zero PosDef.one.posSemidef hCont).mpr hGen
  have hSyl_pd : ∀ t ∈ Icc (0 : ℝ) 1, (backwardSylvesterSol A Q B K F 0 1 t).PosDef :=
    fun t ht ↦ by
      have hPeq := (hP_eq_sylv ht).symm
      dsimp only at hPeq
      rw [hPeq]
      exact hP_pd t ht
  have hProp8_1_eq := problem1aSolutions_eq_dualProblem2aFSolutions
    (A := A) (Q := Q) (F := F) (B := B) (K := K)
    zero_le_one PosSemidef.zero PosDef.one.posSemidef hCont hSyl_pd
  have hR₀_eq :
      particularRPosDef B (backwardSylvesterSol A Q B K F 0 1 0) (K 0) = R := by
    have hP0 : backwardSylvesterSol A Q B K F 0 1 0 = P 0 := by
      have h := (hP_eq_sylv ⟨le_refl 0, zero_le_one⟩).symm
      dsimp only at h
      exact h
    have hK0_det : IsUnit (K 0).det := by
      have hdet : (K 0).det = (1 / 4 : ℝ) := by
        simp [K, P, Matrix.det_fin_two]; norm_num
      rw [hdet]; norm_num
    have hP0_det : IsUnit (P 0).det :=
      (isUnit_iff_isUnit_det (P 0)).mp (hP_pd 0 ⟨le_refl 0, zero_le_one⟩).isUnit
    have hPBK0_unit : IsUnit (P 0 * B * K 0) := by
      rw [isUnit_iff_isUnit_det, det_mul, det_mul]
      exact (hP0_det.mul (by simp [B] : IsUnit B.det)).mul hK0_det
    have hPBK0_inv : (P 0 * B * K 0)⁻¹ = (-4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine inv_eq_left_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, P, K] <;> norm_num
    rw [particularRPosDef_def, hP0, hPBK0_unit.pinv_eq_inv, hPBK0_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, R, P] <;> norm_num
  have hProp8_1_sing := (problem1aSolutions_and_dualProblem2aFSolutions_eq_singleton
    (A := A) (Q := Q) (F := F) (B := B) (K := K)
    zero_le_one PosSemidef.zero PosDef.one.posSemidef hCont hSyl_pd ⟨R, hP1a_R⟩
    ⟨le_refl 0, zero_le_one⟩ (hK_rank 0 ⟨le_refl 0, zero_le_one⟩)).1
  rw [hR₀_eq] at hProp8_1_sing
  have hP_dual1a : P ∈ dualProblem1aSolutions B K R 0 1 :=
    (mem_dualProblem1aSolutions_iff_primal isSymm_one P).mpr
      fun t ht ↦ ⟨hP_pd t ht, hEq t ht⟩
  exact ⟨fun t ht ↦
      ⟨posDef_dualControlCost (hP_pd t ht), posDef_dualStateCost (hP_pd t ht) hB_rank⟩,
    isTimeVaryingMatrixDREOn_dual zero_le_one isSymm_one hP_pd hEq,
    ⟨(dual_optimalFeedback_eq isSymm_one hP_pd hEq).1,
      fun t ht z ↦ lqrContinuousFeedback_dual_eq isSymm_one hP_pd hEq ht z⟩,
    ⟨hProp8_1_eq, hProp8_1_sing⟩,
    hGen.mem_symmAdmissibleR, hGen,
    matrixDRESol_mem_dualProblem1aSolutions_of_square
      (A := A) (Q := Q) (F := F) (B := B) (R := R) (K := K) zero_le_one hGen hK_rank,
    hP_dual1a⟩

/-- **Counterexample to the rectangular `m < n` claim `P(t) ≻ 0` in Section 5
(`jssc-module.tex:892`, Proposition 5.1)**: for `n = 2`, `m = 1` (`m < n`), `A = 0`,
`B = [1; 0]`, `Q = 0`, `F = diag(1, 0) ∈ 𝕊²₊`, `R = [1] ∈ 𝕊¹₊₊`, and
`K(t) = [-(2 - t)⁻¹, 0]` on `[0, 1]`, all standing assumptions of Section 5 hold
(`IsGeneratedFeedback`, `B.rank = 1`, `∀ t ∈ [0, 1], (K t).rank = 1`), yet
`P(t) = (2 - t)⁻¹ diag(1, 0)` is singular (`¬ (P t).PosDef`) for all `t ∈ [0, 1]`,
`R ∉ dualProblem2aFSolutions`, `problem1aSolutions ≠ dualProblem2aFSolutions`, and
`matrixDRESol ∉ dualProblem1aSolutions`. This explains why `hP_pd` is mathematically required in
the rectangular `m < n` statements (`problem1aSolutions_eq_dualProblem2aFSolutions`,
`matrixDRESol_mem_dualProblem1aSolutions`) and is dropped only in the square `m = n`
specializations. -/
theorem section5_rectangular_posDef_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let F : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 0]
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : ℝ → Matrix (Fin 1) (Fin 2) ℝ :=
      fun t ↦ Matrix.of fun _ j ↦ if j = 0 then -(2 - t)⁻¹ else 0
    IsGeneratedFeedback A B Q F R K 0 1 ∧
      B.rank = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (K t).rank = 1) ∧
      R ∈ problem1aSolutions A B Q F K 0 1 ∧
      (Q, F) ∈ problem2bSolutions A B R K 0 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ¬ (backwardSylvesterSol A Q B K F 0 1 t).PosDef) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ¬ (matrixDRESol A B Q R F 0 1 t).PosDef) ∧
      R ∉ dualProblem2aFSolutions B K (backwardSylvesterSol A Q B K F 0 1) 0 1 ∧
      problem1aSolutions A B Q F K 0 1 ≠
        dualProblem2aFSolutions B K (backwardSylvesterSol A Q B K F 0 1) 0 1 ∧
      matrixDRESol A B Q R F 0 1 ∉ dualProblem1aSolutions B K R 0 1 := by
  intro A B Q F R K
  have hF_psd : F.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (2 - t)⁻¹ • F
  have hP_end : P 1 = F := by dsimp [P]; norm_num
  have hSylv : IsBackwardSylvesterOn A Q B K P 0 1 := by
    rw [isBackwardSylvesterOn_iff]; intro t ht
    have hne : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) - s) (-1) t :=
      ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hinv : HasDerivAt (fun s : ℝ ↦ (2 - s)⁻¹) ((2 - t)⁻¹ ^ 2) t :=
      (hsub.inv hne).congr_deriv (by rw [inv_pow]; ring)
    open scoped Matrix.Norms.Elementwise in
    refine (hinv.hasDerivWithinAt.smul_const F).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Q, F, B, K, P, Matrix.mul_apply, of_apply, sq]
  have hK_cont : ContinuousOn K (Icc (0 : ℝ) 1) := by
    have hinv : ContinuousOn (fun t : ℝ ↦ (2 - t)⁻¹) (Icc (0 : ℝ) 1) :=
      ((continuousOn_const (c := (2 : ℝ))).sub continuousOn_id).inv₀
        fun t ht ↦ show (2 : ℝ) - t ≠ 0 by linarith [ht.2]
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i; fin_cases j
    · exact (continuousOn_iff_continuous_domRestrict.mp hinv).neg
    · exact continuous_const
  have hEq_P : ∀ t ∈ Icc (0 : ℝ) 1, Bᵀ * P t = -R * K t := fun t _ ↦ by
    ext i j; fin_cases i; fin_cases j <;> simp [B, F, R, K, P, of_apply]
  have hdre : EqOn P (matrixDRESol A B Q R F 0 1) (Icc 0 1) :=
    eqOn_matrixDRESol_of_isBackwardSylvesterOn zero_le_one PosSemidef.zero PosDef.one hF_psd
      hSylv hEq_P hP_end
  have hsyl : EqOn P (backwardSylvesterSol A Q B K F 0 1) (Icc 0 1) :=
    fun t ht ↦ (eqOn_backwardSylvesterSol zero_le_one hK_cont hP_end hSylv ht).trans
      (eqOn_backwardSylvesterSol zero_le_one hK_cont backwardSylvesterSol_end
        (isBackwardSylvesterOn_backwardSylvesterSol zero_le_one hK_cont) ht).symm
  have hGen : IsGeneratedFeedback A B Q F R K 0 1 := by
    refine ⟨PosSemidef.zero, hF_psd, PosDef.one, fun t ht ↦ ?_⟩
    rw [← hdre ht]
    exact hEq_P t ht
  have hTB_eq : Bᵀ * B = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [B, Matrix.mul_apply, of_apply]
  have hB_rank : B.rank = 1 := by
    refine le_antisymm B.rank_le_width ?_
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp
      _ = (Bᵀ * B).rank := by rw [hTB_eq]
      _ ≤ B.rank := rank_mul_le_right Bᵀ B
  have hK_rank : ∀ t ∈ Icc (0 : ℝ) 1, (K t).rank = 1 := fun t ht ↦ by
    refine le_antisymm (K t).rank_le_height ?_
    have hKB : K t * B = (-(2 - t)⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [K, B, Matrix.mul_apply, of_apply]
    have hdet : (K t * B).det ≠ 0 := by
      rw [hKB]; simp only [det_smul, Fintype.card_fin, pow_one, det_one, mul_one]
      exact neg_ne_zero.mpr (inv_ne_zero (by linarith [ht.2]))
    have hinj : Function.Injective (K t * B).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hdet.isUnit)
    calc 1 = (K t * B).rank := by
          simpa using ((K t * B).rank_eq_card_iff_mulVec_injective.mpr hinj).symm
      _ ≤ (K t).rank := rank_mul_le_left (K t) B
  have hP1a_R : R ∈ problem1aSolutions A B Q F K 0 1 :=
    (mem_problem1aSolutions_iff_isGeneratedFeedback zero_le_one PosSemidef.zero hF_psd hK_cont).mpr
      hGen
  have hP_not_pd : ∀ t ∈ Icc (0 : ℝ) 1, ¬ (P t).PosDef := fun t _ hpd ↦ by
    have hpos := hpd.re_dotProduct_pos (x := ![0, 1]) (fun h0 ↦ by simpa using congrFun h0 1)
    simp [P, F, mulVec, dotProduct, Fin.sum_univ_two] at hpos
  have hsyl_not_pd : ∀ t ∈ Icc (0 : ℝ) 1, ¬ (backwardSylvesterSol A Q B K F 0 1 t).PosDef :=
    fun t ht hpd ↦ hP_not_pd t ht (by rwa [hsyl ht])
  have hdre_not_pd : ∀ t ∈ Icc (0 : ℝ) 1, ¬ (matrixDRESol A B Q R F 0 1 t).PosDef :=
    fun t ht hpd ↦ hP_not_pd t ht (by rwa [hdre ht])
  have hR_not_dual2a :
      R ∉ dualProblem2aFSolutions B K (backwardSylvesterSol A Q B K F 0 1) 0 1 := by
    intro hmem
    rcases mem_dualProblem2aFSolutions_iff.mp hmem with ⟨_, hP_pd, _, _⟩
    exact hsyl_not_pd 0 ⟨le_refl 0, zero_le_one⟩ (hP_pd 0 ⟨le_refl 0, zero_le_one⟩)
  have hne_sets :
      problem1aSolutions A B Q F K 0 1 ≠
        dualProblem2aFSolutions B K (backwardSylvesterSol A Q B K F 0 1) 0 1 := fun heq ↦
    hR_not_dual2a (heq ▸ hP1a_R)
  have hdre_not_dual1a : matrixDRESol A B Q R F 0 1 ∉ dualProblem1aSolutions B K R 0 1 := by
    intro hmem
    exact hdre_not_pd 1 ⟨zero_le_one, le_refl 1⟩
      ((mem_dualProblem1aSolutions_iff.mp hmem) 1 ⟨zero_le_one, le_refl 1⟩).1
  exact ⟨hGen, hB_rank, hK_rank, hP1a_R, hGen, hsyl_not_pd, hdre_not_pd,
    hR_not_dual2a, hne_sets, hdre_not_dual1a⟩

end Witnesses

end Papers.arxiv_2510_04083
