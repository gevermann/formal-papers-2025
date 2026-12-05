module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nobile, Sébastien Riffaud, "High-order
   BUG dynamical low-rank integrators based on explicit Runge--Kutta methods",
   arXiv:2502.07040 (v7), https://arxiv.org/abs/2502.07040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07040.ErrorEstimation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Local and Global Convergence of Explicit Runge–Kutta BUG Integrators

Formalization of Section 3.3 (*Main convergence theorems*, `main.tex:916-1148`) and Sections 4.1–4.3
(*Numerical experiments*, `main.tex:1170-1441`) of *High-order BUG dynamical low-rank integrators
based on explicit Runge--Kutta methods* (`arXiv:2502.07040 (v7)`):

1. **Trajectory neighborhood boundedness**: `norm_rkBugRollout_le`, showing that the rank-`r`
   Runge–Kutta BUG trajectory remains inside `closedBall 0 (‖X₀.toMatrix‖_F + R_V)` on `[0, T]`.
2. **Local error bound**: `rkBug_local_error_bound_of_stages_ball` and Theorem 1
   (`rkBug_local_error_bound`), proving
   `‖Y_{k+1} - Φ^{t_k → t_k + h}_F(Y_k)‖_F ≤ C_loc h (ε_r + γ_r + h^p)` with `C_loc > 0`
   independent of `r`, `h`, `t_k`, and `X`.
3. **Global error bound**: Theorem 2 (`rkBug_global_error_bound`), proving `‖Y_k - A(t_k)‖_F ≤
C_glob (δ_r + ε_r + γ_r + h^p)` under
   localized Assumption 1 (`HasLipschitzRHS`) and localized Assumption 2 (`HasSmoothFlowRHS`) via
   Lady Windermere's fan and discrete exponential sum bounds.
4. **Order-`p` regimes**: Remark 2 (`rkBug_order_p_regime`, `rkBug_full_rank_order_p`).
5. **Sections 4.1–4.3 benchmark operators and non-vacuous RK4 witnesses**: `discreteLaplacian1D`,
   `allenCahnRHS`, `allenCahnGridPt`, `allenCahnInit`, `lyapunovRHS`, `lyapunovGridPt`,
   `lyapunovInit`, `lyapunovForcing`, `schrodingerLinearOp`, `schrodingerRHS`, `schrodingerInit`,
   `forcedLowRankRHS`, `nonvacuous_rk4_bug_convergence`, and `nonvacuous_lyapunov_rk4_convergence`.

## Main declarations

- `norm_rkBugRollout_le`.
- `rkBug_local_error_bound_of_stages_ball`, `rkBug_local_error_bound` (Theorem 1).
- `rkBug_global_error_bound` (Theorem 2).
- `rkBug_order_p_regime`, `rkBug_full_rank_order_p` (Remark 2).
- `discreteLaplacian1D`, `allenCahnRHS`, `allenCahnGridPt`, `allenCahnInit`, `lyapunovRHS`,
  `lyapunovGridPt`, `lyapunovInit`, `lyapunovForcing`, `schrodingerLinearOp`, `schrodingerRHS`,
  `schrodingerInit`, `forcedLowRankRHS`, `forcedLowRankRHS_hasLipschitzRHS`,
  `forcedLowRankRHS_hasSmoothFlow`, `nonvacuous_rk4_bug_convergence`, `lyapunovRHS_hasLipschitzRHS`,
  `lyapunovRHS_hasSmoothFlow`, `nonvacuous_lyapunov_rk4_convergence` (Sections 4.1–4.3).

## Source correspondence

- `main.tex` (`arXiv:2502.07040 (v7)`):
  - Theorem 1 (`\label{theo:T1}`, `\label{eq:t1_1}`–`\label{eq:t1_4}`, `main.tex:996-1072`):
    `rkBug_local_error_bound`.
  - Theorem 2 (`\label{theo:T2}`, `main.tex:1076-1140`):
    `rkBug_global_error_bound`.
  - Remark 2 (`main.tex:1144`, after Theorem 2): `rkBug_order_p_regime`,
    `rkBug_full_rank_order_p`.
  - Sections 4.1–4.3 (`\label{sec:4}`, `main.tex:1170-1441`): `discreteLaplacian1D`, `allenCahnRHS`,
    `allenCahnGridPt`, `allenCahnInit`, `lyapunovRHS`, `lyapunovGridPt`, `lyapunovInit`,
    `lyapunovForcing`, `schrodingerLinearOp`, `schrodingerRHS`, `schrodingerInit`,
    `lyapunovRHS_hasLipschitzRHS`, `lyapunovRHS_hasSmoothFlow`,
    `nonvacuous_lyapunov_rk4_convergence`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius ContDiff

namespace Papers.arxiv_2502_07040

section ConvergenceAnalysis

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma rangeProjector_mul_toMatrix_mul_rangeProjector_eq {r : ℕ}
    {p q : Type*} [Fintype p] [Fintype q]
    {K : Matrix ι p ℝ} {L : Matrix κ q ℝ} (X : FactoredState ι κ r)
    (hUK : LinearMap.range X.U.mulVecLin ≤ LinearMap.range K.mulVecLin)
    (hVL : LinearMap.range X.V.mulVecLin ≤ LinearMap.range L.mulVecLin) :
    K.rangeProjector * X.toMatrix * L.rangeProjector = X.toMatrix := by
  have hU : K.rangeProjector * X.U = X.U := Matrix.rangeProjector_mul_of_range_le hUK
  have hV : L.rangeProjector * X.V = X.V := Matrix.rangeProjector_mul_of_range_le hVL
  have hVt : X.Vᵀ * L.rangeProjector = X.Vᵀ := by
    calc X.Vᵀ * L.rangeProjector = (L.rangeProjectorᵀ * X.V)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (L.rangeProjector * X.V)ᵀ := by rw [Matrix.isSymm_rangeProjector L]
      _ = X.Vᵀ := by rw [hV]
  calc K.rangeProjector * X.toMatrix * L.rangeProjector
      = (K.rangeProjector * X.U) * X.S * (X.Vᵀ * L.rangeProjector) := by
          rw [FactoredState.toMatrix_def]; simp only [Matrix.mul_assoc]
    _ = X.toMatrix := by rw [hU, hVt, FactoredState.toMatrix_def]

/-- Every iterate `Y_k` of the Runge–Kutta BUG rollout on `[0, T_end]` remains bounded in
Frobenius norm by `‖X₀.toMatrix‖_F + rkBugNeighborhoodRadius T_rk F T_end L h₀ X₀.toMatrix`
(Section 3.1, `main.tex:701-717`). -/
theorem norm_rkBugRollout_le [DecidableEq κ] {s r : ℕ}
    {T_rk : ButcherTableau s} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (hnodes : ∀ i, T_rk.nodes i ∈ Set.Icc 0 1)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ : ℝ}
    (hF : HasLipschitzRHS F T_end L)
    {h : ℝ} (hh : 0 ≤ h) (hh_le : h ≤ h₀) (X₀ : FactoredState ι κ r)
    {k : ℕ} (hk : (k : ℝ) * h ≤ T_end) :
    ‖(rkBugRollout T_rk hr F h X₀ k).toMatrix‖ ≤
      ‖X₀.toMatrix‖ + rkBugNeighborhoodRadius T_rk F T_end L h₀ X₀.toMatrix := by
  have hdiff :=
    rkBugRollout_mem_closedBall_neighborhoodRadius T_rk hr hF hnodes hh hh_le X₀ hk
  exact (norm_le_norm_sub_add _ X₀.toMatrix).trans
    ((add_le_add hdiff le_rfl).trans_eq (add_comm _ _))

private lemma rkBugStep_sub_explicitStep_le_of_stages_ball [DecidableEq ι] [DecidableEq κ]
    {s : ℕ} [NeZero s] {T_rk : ButcherTableau s}
    (hnodes : ∀ i, T_rk.nodes i ∈ Set.Icc 0 1)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hh₀ : 0 < h₀) :
    ∃ C_bug > 0, ∀ {r : ℕ} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
      (Y₀ : Matrix ι κ ℝ) (R : ℝ) {t_k h : ℝ},
      t_k ∈ Set.Icc 0 T_end → h ∈ Set.Ioc 0 h₀ → t_k + h ≤ T_end →
      ∀ (X : FactoredState ι κ r), X.toMatrix ∈ Metric.closedBall Y₀ R →
        (∀ j : Fin s, rkBugStages T_rk hr F t_k h X j ∈ Metric.ball Y₀ R) →
        ‖rkBugStep T_rk hr F t_k h X - T_rk.explicitStepNonauto F t_k h X.toMatrix‖ ≤
          C_bug * h *
            (tangentProjErr F T_end Y₀ R r + truncationErrRate T_rk hr F T_end Y₀ R h) := by
  choose C_stage hC_stage_pos hC_stage_bound using
    fun i : Fin s ↦ stage_error_le_of_stages_ball hnodes hF hh₀ i
  let C_B : ℝ := ∑ i : Fin s, |T_rk.weights i|
  let C_BL : ℝ := ∑ i : Fin s, |T_rk.weights i| * L * C_stage i
  let C_bug : ℝ := max (C_B + C_BL * h₀) (1 + C_BL * h₀)
  have hCBL_nn : 0 ≤ C_BL := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) hF.pos_L.le) (hC_stage_pos i).le
  have h1_pos : 0 < 1 + C_BL * h₀ := by linarith [mul_nonneg hCBL_nn hh₀.le]
  have hCB_le : C_B + C_BL * h₀ ≤ C_bug := le_max_left _ _
  have h1_le : 1 + C_BL * h₀ ≤ C_bug := le_max_right _ _
  refine ⟨C_bug, lt_of_lt_of_le h1_pos h1_le, ?_⟩
  intro r hr Y₀ R t_k h ht_k hh hth X hX_ball hstages
  have hε := tangentProjErr_nonneg F T_end Y₀ R r
  have hγ := truncationErrRate_nonneg T_rk hr F T_end Y₀ R hh.1
  have hnodes_in : ∀ i : Fin s, t_k + h * T_rk.nodes i ∈ Set.Icc 0 T_end := fun i ↦
    ⟨by nlinarith [ht_k.1, hh.1, (hnodes i).1],
     by nlinarith [hth, hh.1, (hnodes i).2]⟩
  have h1 :
      ‖rkBugStep T_rk hr F t_k h X - rkBugAugmentedStep T_rk hr F t_k h X‖ ≤
        h * truncationErrRate T_rk hr F T_end Y₀ R h := by
    rw [norm_sub_rev]
    exact norm_augmentedStep_sub_step_le hr hF ht_k hh.1 hth hnodes_in hX_ball
  set K := rkBugFinalKMat T_rk hr F t_k h X
  set Lmat := rkBugFinalLMat T_rk hr F t_k h X
  have hY : K.rangeProjector * X.toMatrix * Lmat.rangeProjector = X.toMatrix :=
    rangeProjector_mul_toMatrix_mul_rangeProjector_eq X
      (range_U_le_rkBugFinalKMat T_rk hr F t_k h X)
      (range_V_le_rkBugFinalLMat T_rk hr F t_k h X)
  have hdiff : rkBugAugmentedStep T_rk hr F t_k h X -
      T_rk.explicitStepNonauto F t_k h X.toMatrix =
      h • ∑ i : Fin s, T_rk.weights i •
        (K.rangeProjector *
            F (t_k + h * T_rk.nodes i) (rkBugStages T_rk hr F t_k h X i) *
            Lmat.rangeProjector -
          F (t_k + h * T_rk.nodes i)
            (T_rk.explicitStagesNonauto F t_k h X.toMatrix i)) := by
    rw [rkBugAugmentedStep_eq_rangeProjector, T_rk.explicitStepNonauto_eq_add_smul]
    dsimp only [K, Lmat]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    rw [hY, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_sub]
  have h2 : ‖rkBugAugmentedStep T_rk hr F t_k h X -
      T_rk.explicitStepNonauto F t_k h X.toMatrix‖ ≤
      h * (C_B * tangentProjErr F T_end Y₀ R r +
        C_BL * h₀ * (tangentProjErr F T_end Y₀ R r +
          truncationErrRate T_rk hr F T_end Y₀ R h)) := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hh.1.le]
    refine mul_le_mul_of_nonneg_left ?_ hh.1.le
    calc ‖∑ i : Fin s, T_rk.weights i •
            (K.rangeProjector *
                F (t_k + h * T_rk.nodes i) (rkBugStages T_rk hr F t_k h X i) *
                Lmat.rangeProjector -
              F (t_k + h * T_rk.nodes i)
                (T_rk.explicitStagesNonauto F t_k h X.toMatrix i))‖
        ≤ ∑ i : Fin s, ‖T_rk.weights i •
            (K.rangeProjector *
                F (t_k + h * T_rk.nodes i) (rkBugStages T_rk hr F t_k h X i) *
                Lmat.rangeProjector -
              F (t_k + h * T_rk.nodes i)
                (T_rk.explicitStagesNonauto F t_k h X.toMatrix i))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin s,
          (|T_rk.weights i| * tangentProjErr F T_end Y₀ R r +
            |T_rk.weights i| * L * C_stage i * h *
              (tangentProjErr F T_end Y₀ R r + truncationErrRate T_rk hr F T_end Y₀ R h)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          by_cases hb : T_rk.weights i = 0
          · simp [hb]
          · have hgal : ‖K.rangeProjector *
                  F (t_k + h * T_rk.nodes i) (rkBugStages T_rk hr F t_k h X i) *
                  Lmat.rangeProjector -
                F (t_k + h * T_rk.nodes i) (rkBugStages T_rk hr F t_k h X i)‖ ≤
                tangentProjErr F T_end Y₀ R r := by
              rw [norm_sub_rev]
              have hL2 := galerkin_proj_error_le_tangent_final T_rk hr F t_k h X hb
              dsimp only at hL2
              rw [rkBugFinalLeftBasis_def, rkBugFinalRightBasis_def, rkBugStages_def] at hL2
              set Fi := F (t_k +
                h * T_rk.nodes i) (rkBugStagesFactored T_rk hr F t_k h X i).toMatrix
              have hUhat : K.orthoCols * K.orthoColsᵀ * Fi * Lmat.orthoCols * Lmat.orthoColsᵀ =
                  K.rangeProjector * Fi * Lmat.rangeProjector := by
                calc K.orthoCols * K.orthoColsᵀ * Fi * Lmat.orthoCols * Lmat.orthoColsᵀ
                    = (K.orthoCols * K.orthoColsᵀ) * Fi * (Lmat.orthoCols * Lmat.orthoColsᵀ) := by
                        simp only [Matrix.mul_assoc]
                  _ = K.rangeProjector * Fi * Lmat.rangeProjector := by
                        rw [Matrix.orthoCols_mul_transpose, Matrix.orthoCols_mul_transpose]
              rw [hUhat] at hL2
              rw [rkBugStages_def]
              have hstage_ball : (rkBugStagesFactored T_rk hr F t_k h X i).toMatrix ∈
                  Metric.ball Y₀ R := by
                simpa only [rkBugStages_def] using hstages i
              exact hL2.trans (norm_sub_factoredTangentProj_le_tangentProjErr_of_mem_ball hF
                (hnodes_in i) (rkBugStagesFactored T_rk hr F t_k h X i) hstage_ball)
            have hlip : ‖F (t_k + h * T_rk.nodes i) (rkBugStages T_rk hr F t_k h X i) -
                F (t_k + h * T_rk.nodes i)
                  (T_rk.explicitStagesNonauto F t_k h X.toMatrix i)‖ ≤
                L * (C_stage i * h *
                  (tangentProjErr F T_end Y₀ R r + truncationErrRate T_rk hr F T_end Y₀ R h)) :=
              (hF.lipschitz (hnodes_in i) _ _).trans
                (mul_le_mul_of_nonneg_left
                  (hC_stage_bound i hr Y₀ R ht_k hh hth X hX_ball hstages) hF.pos_L.le)
            have hsplit : ‖K.rangeProjector *
                  F (t_k + h * T_rk.nodes i) (rkBugStages T_rk hr F t_k h X i) *
                  Lmat.rangeProjector -
                F (t_k + h * T_rk.nodes i)
                  (T_rk.explicitStagesNonauto F t_k h X.toMatrix i)‖ ≤
                tangentProjErr F T_end Y₀ R r +
                  L * (C_stage i * h *
                    (tangentProjErr F T_end Y₀ R r + truncationErrRate T_rk hr F T_end Y₀ R h)) :=
              (norm_sub_le_norm_sub_add_norm_sub _
                (F (t_k + h * T_rk.nodes i) (rkBugStages T_rk hr F t_k h X i)) _).trans
                (add_le_add hgal hlip)
            calc |T_rk.weights i| *
                  ‖K.rangeProjector *
                      F (t_k + h * T_rk.nodes i) (rkBugStages T_rk hr F t_k h X i) *
                      Lmat.rangeProjector -
                    F (t_k + h * T_rk.nodes i)
                      (T_rk.explicitStagesNonauto F t_k h X.toMatrix i)‖
                ≤ |T_rk.weights i| * (tangentProjErr F T_end Y₀ R r +
                    L * (C_stage i * h *
                      (tangentProjErr F T_end Y₀ R r +
                        truncationErrRate T_rk hr F T_end Y₀ R h))) :=
                  mul_le_mul_of_nonneg_left hsplit (abs_nonneg _)
              _ = |T_rk.weights i| * tangentProjErr F T_end Y₀ R r +
                    |T_rk.weights i| * L * C_stage i * h *
                      (tangentProjErr F T_end Y₀ R r +
                        truncationErrRate T_rk hr F T_end Y₀ R h) := by
                  ring
      _ = C_B * tangentProjErr F T_end Y₀ R r +
            C_BL * h *
              (tangentProjErr F T_end Y₀ R r + truncationErrRate T_rk hr F T_end Y₀ R h) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ C_B * tangentProjErr F T_end Y₀ R r +
            C_BL * h₀ *
              (tangentProjErr F T_end Y₀ R r + truncationErrRate T_rk hr F T_end Y₀ R h) := by
          have hsum_nn : 0 ≤ tangentProjErr F T_end Y₀ R r +
              truncationErrRate T_rk hr F T_end Y₀ R h := add_nonneg hε hγ
          have hh_le : h ≤ h₀ := hh.2
          gcongr
  have h12 : ‖rkBugStep T_rk hr F t_k h X - T_rk.explicitStepNonauto F t_k h X.toMatrix‖ ≤
      ‖rkBugStep T_rk hr F t_k h X - rkBugAugmentedStep T_rk hr F t_k h X‖ +
        ‖rkBugAugmentedStep T_rk hr F t_k h X - T_rk.explicitStepNonauto F t_k h X.toMatrix‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  calc ‖rkBugStep T_rk hr F t_k h X - T_rk.explicitStepNonauto F t_k h X.toMatrix‖
      ≤ h * truncationErrRate T_rk hr F T_end Y₀ R h +
          h * (C_B * tangentProjErr F T_end Y₀ R r +
            C_BL * h₀ *
              (tangentProjErr F T_end Y₀ R r + truncationErrRate T_rk hr F T_end Y₀ R h)) :=
        h12.trans (add_le_add h1 h2)
    _ = h * ((C_B + C_BL * h₀) * tangentProjErr F T_end Y₀ R r +
          (1 + C_BL * h₀) * truncationErrRate T_rk hr F T_end Y₀ R h) := by
        ring
    _ ≤ h * (C_bug * tangentProjErr F T_end Y₀ R r +
          C_bug * truncationErrRate T_rk hr F T_end Y₀ R h) := by
        have hh1 : 0 ≤ h := hh.1.le
        gcongr
    _ = C_bug * h *
          (tangentProjErr F T_end Y₀ R r + truncationErrRate T_rk hr F T_end Y₀ R h) := by
        ring

/-- Localized one-step local error bound when `X.toMatrix ∈ Metric.closedBall 0 R_rk`,
`X.toMatrix ∈ Metric.closedBall Y₀ R`, and all RK–BUG internal stages lie in
`Metric.ball Y₀ R` (Theorem 1, `main.tex:996-1072`). -/
theorem rkBug_local_error_bound_of_stages_ball [DecidableEq ι] [DecidableEq κ]
    {s p : ℕ} [NeZero s] {T_rk : ButcherTableau s} (hT : T_rk.IsExplicit)
    (hord : T_rk.HasFaaButcherOrder p) (hp : 1 ≤ p)
    (hnodes : ∀ i, T_rk.nodes i ∈ Set.Icc 0 1)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ R_rk : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hF_smooth : HasSmoothFlowRHS p T_end F)
    (hh₀ : 0 < h₀) (hR_rk : 0 ≤ R_rk) :
    ∃ C_loc > 0, ∀ {r : ℕ} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
      (Y₀ : Matrix ι κ ℝ) (R : ℝ) {t_k h : ℝ},
      t_k ∈ Set.Icc 0 T_end → h ∈ Set.Ioc 0 h₀ → t_k + h ≤ T_end →
      ∀ (X : FactoredState ι κ r),
        X.toMatrix ∈ Metric.closedBall (0 : Matrix ι κ ℝ) R_rk →
        X.toMatrix ∈ Metric.closedBall Y₀ R →
        (∀ j : Fin s, rkBugStages T_rk hr F t_k h X j ∈ Metric.ball Y₀ R) →
        ‖rkBugStep T_rk hr F t_k h X - exactFlow F T_end t_k (t_k + h) X.toMatrix‖ ≤
          C_loc * h *
            (tangentProjErr F T_end Y₀ R r +
              truncationErrRate T_rk hr F T_end Y₀ R h + h ^ p) := by
  obtain ⟨C_bug, hCBug_pos, hCBug⟩ :=
    rkBugStep_sub_explicitStep_le_of_stages_ball hnodes hF hh₀
  obtain ⟨C_L, hCL_pos, hCL⟩ :=
    rk_local_error_le hT hord hp hnodes hF hF_smooth hh₀ hR_rk
  refine ⟨max C_bug C_L, lt_of_lt_of_le hCBug_pos (le_max_left _ _), ?_⟩
  intro r hr Y₀ R t_k h ht_k hh hth X hX_rk hX_ball hstages
  have h1 := hCBug hr Y₀ R ht_k hh hth X hX_ball hstages
  have h2 := hCL t_k ht_k h hh hth X.toMatrix hX_rk
  have htri : ‖rkBugStep T_rk hr F t_k h X - exactFlow F T_end t_k (t_k + h) X.toMatrix‖ ≤
      ‖rkBugStep T_rk hr F t_k h X - T_rk.explicitStepNonauto F t_k h X.toMatrix‖ +
        ‖T_rk.explicitStepNonauto F t_k h X.toMatrix -
          exactFlow F T_end t_k (t_k + h) X.toMatrix‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hε := tangentProjErr_nonneg F T_end Y₀ R r
  have hγ := truncationErrRate_nonneg T_rk hr F T_end Y₀ R hh.1
  have hh1 : 0 ≤ h := hh.1.le
  have hhp : 0 ≤ h ^ p := pow_nonneg hh1 p
  have hC1 : C_bug ≤ max C_bug C_L := le_max_left _ _
  have hC2 : C_L ≤ max C_bug C_L := le_max_right _ _
  calc ‖rkBugStep T_rk hr F t_k h X - exactFlow F T_end t_k (t_k + h) X.toMatrix‖
      ≤ C_bug * h * (tangentProjErr F T_end Y₀ R r + truncationErrRate T_rk hr F T_end Y₀ R h) +
          C_L * h ^ (p + 1) :=
        htri.trans (add_le_add h1 h2)
    _ = h * (C_bug * (tangentProjErr F T_end Y₀ R r +
          truncationErrRate T_rk hr F T_end Y₀ R h) + C_L * h ^ p) := by
        rw [pow_succ']
        ring
    _ ≤ h * (max C_bug C_L * (tangentProjErr F T_end Y₀ R r +
          truncationErrRate T_rk hr F T_end Y₀ R h) + max C_bug C_L * h ^ p) := by
        gcongr
    _ = max C_bug C_L * h *
          (tangentProjErr F T_end Y₀ R r + truncationErrRate T_rk hr F T_end Y₀ R h + h ^ p) := by
        ring

/-- **Theorem 1 (`\label{theo:T1}`, `main.tex:996-1072`)**: under Assumption 1 (`HasLipschitzRHS`)
and localized Assumption 2 (`HasSmoothFlowRHS`), for any `Y₀` and `R₀ ≥ 0`, setting
`R := stageRadius T_rk F T_end L h₀ Y₀ R₀ + 1`, the local truncation error of the explicit
Runge–Kutta BUG integrator satisfies
`‖Y_{k+1} - Φ^{t_k → t_k + h}_F(Y_k)‖_F ≤ C_loc h (ε_r + γ_r + h^p)` for all
`X.toMatrix ∈ Metric.closedBall Y₀ R₀` and `h ∈ (0, h₀]`, with `C_loc > 0` independent of `r`,
`h`, `t_k`, and `X`. -/
theorem rkBug_local_error_bound [DecidableEq ι] [DecidableEq κ] {s p : ℕ} [NeZero s]
    {T_rk : ButcherTableau s} (hT : T_rk.IsExplicit)
    (hord : T_rk.HasFaaButcherOrder p) (hp : 1 ≤ p)
    (hnodes : ∀ i, T_rk.nodes i ∈ Set.Icc 0 1)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hF_smooth : HasSmoothFlowRHS p T_end F)
    (hh₀ : 0 < h₀) (Y₀ : Matrix ι κ ℝ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ C_loc > 0, ∀ {r : ℕ} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
      {t_k h : ℝ}, t_k ∈ Set.Icc 0 T_end → h ∈ Set.Ioc 0 h₀ → t_k + h ≤ T_end →
      ∀ (X : FactoredState ι κ r), X.toMatrix ∈ Metric.closedBall Y₀ R₀ →
        let R := stageRadius T_rk F T_end L h₀ Y₀ R₀ + 1
        ‖rkBugStep T_rk hr F t_k h X - exactFlow F T_end t_k (t_k + h) X.toMatrix‖ ≤
          C_loc * h *
            (tangentProjErr F T_end Y₀ R r +
              truncationErrRate T_rk hr F T_end Y₀ R h + h ^ p) := by
  let R_rk : ℝ := ‖Y₀‖ + R₀
  obtain ⟨C_loc, hCLoc_pos, hCLoc⟩ := rkBug_local_error_bound_of_stages_ball
    hT hord hp hnodes hF hF_smooth hh₀ (by positivity : 0 ≤ R_rk)
  refine ⟨C_loc, hCLoc_pos, ?_⟩
  intro r hr t_k h ht_k hh hth X hX_ball
  have hX_norm : ‖X.toMatrix - Y₀‖ ≤ R₀ := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hX_ball
  have hX_rk : X.toMatrix ∈ Metric.closedBall (0 : Matrix ι κ ℝ) R_rk := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_norm_sub_add X.toMatrix Y₀).trans
      ((add_le_add hX_norm le_rfl).trans_eq (add_comm _ _))
  let R : ℝ := stageRadius T_rk F T_end L h₀ Y₀ R₀ + 1
  have hX_R : X.toMatrix ∈ Metric.closedBall Y₀ R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hle := le_stageRadius (T_end := T_end) T_rk F hF.pos_L.le hh₀.le hR₀ Y₀
    linarith
  have hnodes_in : ∀ j : Fin s, t_k + h * T_rk.nodes j ∈ Set.Icc 0 T_end := fun j ↦
    ⟨by nlinarith [ht_k.1, hh.1, (hnodes j).1], by nlinarith [hth, hh.1, (hnodes j).2]⟩
  have hstages : ∀ j : Fin s, rkBugStages T_rk hr F t_k h X j ∈ Metric.ball Y₀ R := fun j ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hj := rkBugStages_mem_closedBall_stageRadius T_rk hr hF hh.1.le hh.2 hnodes_in Y₀
      hX_norm j
    linarith
  exact hCLoc hr Y₀ R ht_k hh hth X hX_rk hX_R hstages

private lemma sum_exp_mul_le {L h : ℝ} (hL : 0 < L) (k : ℕ) :
    ∑ m ∈ Finset.range k, h * Real.exp (L * ((m : ℝ) * h)) ≤
      (Real.exp (L * ((k : ℝ) * h)) - 1) / L := by
  have hstep : ∀ m : ℕ,
      h * Real.exp (L * ((m : ℝ) * h)) ≤
        Real.exp (L * (((m + 1 : ℕ) : ℝ) * h)) / L -
          Real.exp (L * ((m : ℝ) * h)) / L := by
    intro m
    have hexp : L * h ≤ Real.exp (L * h) - 1 := by
      linarith [Real.add_one_le_exp (L * h)]
    have hmul : L * h * Real.exp (L * ((m : ℝ) * h)) ≤
        (Real.exp (L * h) - 1) * Real.exp (L * ((m : ℝ) * h)) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
    have hpow : Real.exp (L * (((m + 1 : ℕ) : ℝ) * h)) =
        Real.exp (L * h) * Real.exp (L * ((m : ℝ) * h)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hpow, ← sub_div, le_div_iff₀ hL]
    linarith
  calc ∑ m ∈ Finset.range k, h * Real.exp (L * ((m : ℝ) * h))
      ≤ ∑ m ∈ Finset.range k,
          (Real.exp (L * (((m + 1 : ℕ) : ℝ) * h)) / L -
            Real.exp (L * ((m : ℝ) * h)) / L) :=
        Finset.sum_le_sum fun m _ ↦ hstep m
    _ = (Real.exp (L * ((k : ℝ) * h)) - 1) / L :=
        (Finset.sum_range_sub (fun m ↦ Real.exp (L * ((m : ℝ) * h)) / L) k).trans
          (by simp [sub_div])

private lemma rkBugRollout_eq_init_of_rhsNormAtInit_eq_zero [DecidableEq κ] {s r : ℕ}
    {T_rk : ButcherTableau s} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (hnodes : ∀ i, T_rk.nodes i ∈ Set.Icc 0 1)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ : ℝ}
    (hF : HasLipschitzRHS F T_end L) {h : ℝ} (hh : 0 ≤ h) (hh_le : h ≤ h₀)
    (X₀ : FactoredState ι κ r) (hM_zero : rhsNormAtInit F T_end X₀.toMatrix = 0)
    {k : ℕ} (hk : (k : ℝ) * h ≤ T_end) :
    (rkBugRollout T_rk hr F h X₀ k).toMatrix = X₀.toMatrix := by
  have hF_zero : ∀ t ∈ Set.Icc 0 T_end, F t X₀.toMatrix = 0 :=
    (rhsNormAtInit_eq_zero_iff hF X₀.toMatrix).mp hM_zero
  have hsum := rkBugRollout_sub_init_sum_le T_rk hr hF hnodes hh hh_le X₀ hk
  have hzero : ∑ l ∈ Finset.range k,
      (∑ i : Fin s, stepGrowthCoeff T_rk L h₀ i *
        ‖F ((l : ℝ) * h + h * T_rk.nodes i) X₀.toMatrix‖) *
        (1 + h * stepGrowthCoeff0 T_rk L h₀) ^ (k - 1 - l) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlk : l < k := Finset.mem_range.mp hl
    have hin : ∑ i : Fin s, stepGrowthCoeff T_rk L h₀ i *
        ‖F ((l : ℝ) * h + h * T_rk.nodes i) X₀.toMatrix‖ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have ht_in : (l : ℝ) * h + h * T_rk.nodes i ∈ Set.Icc 0 T_end := by
        refine ⟨by have := (hnodes i).1; positivity, ?_⟩
        have hl1 : ((l : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast l.succ_le_of_lt hlk
        nlinarith [(hnodes i).2, mul_le_mul_of_nonneg_right hl1 hh]
      rw [hF_zero _ ht_in, norm_zero, mul_zero]
    rw [hin, zero_mul]
  rw [hzero, mul_zero] at hsum
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hsum)

private lemma exactFlow_eq_init_of_rhsNormAtInit_eq_zero
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L : ℝ}
    (hF : HasLipschitzRHS F T_end L) (Y₀ : Matrix ι κ ℝ)
    (hM_zero : rhsNormAtInit F T_end Y₀ = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T_end) :
    exactFlow F T_end 0 t Y₀ = Y₀ := by
  have hF_zero : ∀ s ∈ Set.Icc 0 T_end, F s Y₀ = 0 :=
    (rhsNormAtInit_eq_zero_iff hF Y₀).mp hM_zero
  have heq := eq_exactFlow_of_hasDerivWithinAt hF ⟨le_rfl, hF.nonneg_T⟩
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ Y₀) (Set.Icc 0 T_end)) rfl
    (fun s hs ↦ by
      rw [hF_zero s hs]
      exact hasDerivWithinAt_const s (Set.Icc 0 T_end) Y₀)
  exact (heq ht).symm

/-- **Theorem 2 (`\label{theo:T2}`, `main.tex:1076-1140`)**:
let `δ_r = ‖Y_0 - A_0‖_F` and `R_V = rkBugNeighborhoodRadius T_rk F T_end L h₀ X₀.toMatrix`.
Under Assumption 1 (`HasLipschitzRHS`) and localized Assumption 2 (`HasSmoothFlowRHS`), for any
initial rank-`r` state `X₀` with `‖X₀.toMatrix‖_F ≤ R₀`, the global error of the explicit
Runge–Kutta BUG integrator satisfies
`‖Y_k - A(t_k)‖_F ≤ C_glob (δ_r + ε_r + γ_r + h^p)` for `0 ≤ t_k = k h ≤ T_end` and
`h ∈ (0, h₀]`, with `C_glob > 0` independent of `r`, `X₀`, `h`, and `k`. -/
theorem rkBug_global_error_bound [DecidableEq ι] [DecidableEq κ] {s p : ℕ} [NeZero s]
    {T_rk : ButcherTableau s} (hT : T_rk.IsExplicit)
    (hord : T_rk.HasFaaButcherOrder p) (hp : 1 ≤ p)
    (hnodes : ∀ i, T_rk.nodes i ∈ Set.Icc 0 1)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ R₀ : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hF_smooth : HasSmoothFlowRHS p T_end F)
    (hh₀ : 0 < h₀) (hR₀ : 0 ≤ R₀) (A₀ : Matrix ι κ ℝ) :
    ∃ C_glob > 0, ∀ {r : ℕ} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
      (X₀ : FactoredState ι κ r), ‖X₀.toMatrix‖ ≤ R₀ →
      ∀ {h : ℝ}, h ∈ Set.Ioc 0 h₀ →
      ∀ {k : ℕ}, (k : ℝ) * h ≤ T_end →
        let R_V := rkBugNeighborhoodRadius T_rk F T_end L h₀ X₀.toMatrix
        ‖(rkBugRollout T_rk hr F h X₀ k).toMatrix -
            exactFlow F T_end 0 ((k : ℝ) * h) A₀‖ ≤
          C_glob *
            (‖X₀.toMatrix - A₀‖ + tangentProjErr F T_end X₀.toMatrix R_V r +
              truncationErrRate T_rk hr F T_end X₀.toMatrix R_V h + h ^ p) := by
  let R_unif : ℝ := R₀ + uniformNeighborhoodRadius T_rk F T_end L h₀ R₀
  have hR_unif : 0 ≤ R_unif := add_nonneg hR₀
    (uniformNeighborhoodRadius_nonneg T_rk F hF.nonneg_T hF.pos_L hh₀.le hR₀)
  obtain ⟨C_loc, hCLoc_pos, hCLoc⟩ :=
    rkBug_local_error_bound_of_stages_ball hT hord hp hnodes hF hF_smooth hh₀ hR_unif
  let C_glob : ℝ := max (Real.exp (L * T_end)) (C_loc * ((Real.exp (L * T_end) - 1) / L))
  have hCGlob_pos : 0 < C_glob := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  refine ⟨C_glob, hCGlob_pos, ?_⟩
  intro r hr X₀ hX₀_R₀ h hh k hk
  let R_V : ℝ := rkBugNeighborhoodRadius T_rk F T_end L h₀ X₀.toMatrix
  have hε := tangentProjErr_nonneg F T_end X₀.toMatrix R_V r
  have hγ := truncationErrRate_nonneg T_rk hr F T_end X₀.toMatrix R_V hh.1
  have hhp : 0 ≤ h ^ p := pow_nonneg hh.1.le p
  let E_step : ℝ := tangentProjErr F T_end X₀.toMatrix R_V r +
    truncationErrRate T_rk hr F T_end X₀.toMatrix R_V h + h ^ p
  have hE_nn : 0 ≤ E_step := add_nonneg (add_nonneg hε hγ) hhp
  rcases (rhsNormAtInit_nonneg F T_end X₀.toMatrix).eq_or_lt with hM_zero | hM_pos
  · have hroll_eq := rkBugRollout_eq_init_of_rhsNormAtInit_eq_zero hr hnodes hF hh.1.le hh.2
      X₀ hM_zero.symm hk
    have htk_mem : (k : ℝ) * h ∈ Set.Icc 0 T_end :=
      ⟨mul_nonneg (Nat.cast_nonneg _) hh.1.le, hk⟩
    have hflow_eq := exactFlow_eq_init_of_rhsNormAtInit_eq_zero hF X₀.toMatrix hM_zero.symm htk_mem
    have hlip := exactFlow_zero_lipschitz hF htk_mem X₀.toMatrix A₀
    have hexp_le : Real.exp (L * ((k : ℝ) * h)) ≤ Real.exp (L * T_end) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk hF.pos_L.le)
    calc ‖(rkBugRollout T_rk hr F h X₀ k).toMatrix -
            exactFlow F T_end 0 ((k : ℝ) * h) A₀‖
        = ‖exactFlow F T_end 0 ((k : ℝ) * h) X₀.toMatrix -
            exactFlow F T_end 0 ((k : ℝ) * h) A₀‖ := by
          rw [hroll_eq, hflow_eq]
      _ ≤ Real.exp (L * ((k : ℝ) * h)) * ‖X₀.toMatrix - A₀‖ := hlip
      _ ≤ Real.exp (L * T_end) * ‖X₀.toMatrix - A₀‖ := by
          have hδ_nn : 0 ≤ ‖X₀.toMatrix - A₀‖ := norm_nonneg _
          gcongr
      _ ≤ C_glob * ‖X₀.toMatrix - A₀‖ := by
          have h1 : Real.exp (L * T_end) ≤ C_glob := le_max_left _ _
          have hδ_nn : 0 ≤ ‖X₀.toMatrix - A₀‖ := norm_nonneg _
          gcongr
      _ ≤ C_glob * (‖X₀.toMatrix - A₀‖ + E_step) := by
          linarith [mul_nonneg hCGlob_pos.le hE_nn]
      _ = C_glob *
            (‖X₀.toMatrix - A₀‖ + tangentProjErr F T_end X₀.toMatrix R_V r +
              truncationErrRate T_rk hr F T_end X₀.toMatrix R_V h + h ^ p) := by
          dsimp only [E_step]
          ring
  · have hfan : ∀ m : ℕ, (m : ℝ) * h ≤ T_end →
        ‖(rkBugRollout T_rk hr F h X₀ m).toMatrix -
            exactFlow F T_end 0 ((m : ℝ) * h) A₀‖ ≤
          Real.exp (L * ((m : ℝ) * h)) * ‖X₀.toMatrix - A₀‖ +
            C_loc * E_step * ∑ j ∈ Finset.range m, h * Real.exp (L * ((j : ℝ) * h)) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [rkBugRollout_zero]
        simp [exactFlow_self F ⟨le_rfl, hF.nonneg_T⟩]
      | succ m ih =>
        intro hm1
        have hT_pos : 0 < T_end := by
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          nlinarith [hh.1]
        have hm0 : (m : ℝ) * h ≤ T_end := by
          have : (m : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith [hh.1]
          linarith
        set t_m : ℝ := (m : ℝ) * h
        set t_m1 : ℝ := ((m + 1 : ℕ) : ℝ) * h
        have htm_mem : t_m ∈ Set.Icc 0 T_end := ⟨mul_nonneg (Nat.cast_nonneg _) hh.1.le, hm0⟩
        have htm1_eq : t_m1 = t_m + h := by dsimp only [t_m1, t_m]; push_cast; ring
        have htm1_mem : t_m1 ∈ Set.Icc 0 T_end :=
          ⟨mul_nonneg (Nat.cast_nonneg _) hh.1.le, hm1⟩
        have hflow_split : exactFlow F T_end 0 t_m1 A₀ =
            exactFlow F T_end t_m (t_m + h) (exactFlow F T_end 0 t_m A₀) := by
          rw [← htm1_eq]
          exact (exactFlow_trans hF ⟨le_rfl, hF.nonneg_T⟩ htm_mem htm1_mem A₀).symm
        set Y_m := rkBugRollout T_rk hr F h X₀ m
        have hYm_RV : Y_m.toMatrix ∈ Metric.closedBall X₀.toMatrix R_V := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact rkBugRollout_mem_closedBall_neighborhoodRadius
            T_rk hr hF hnodes hh.1.le hh.2 X₀ hm0
        have hRV_unif : R_V ≤ uniformNeighborhoodRadius T_rk F T_end L h₀ R₀ :=
          rkBugNeighborhoodRadius_le_uniform T_rk hF hh₀.le hX₀_R₀
        have hYm_unif : Y_m.toMatrix ∈ Metric.closedBall (0 : Matrix ι κ ℝ) R_unif := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have h1 : ‖Y_m.toMatrix - X₀.toMatrix‖ ≤ R_V := by
            simpa only [Metric.mem_closedBall, dist_eq_norm] using hYm_RV
          exact (norm_le_norm_sub_add Y_m.toMatrix X₀.toMatrix).trans
            (by dsimp only [R_unif]; linarith)
        have hstages_RV : ∀ j : Fin s,
            rkBugStages T_rk hr F t_m h Y_m j ∈ Metric.ball X₀.toMatrix R_V := fun j ↦ by
          rw [Metric.mem_ball, dist_eq_norm]
          exact rkBugStages_rollout_sub_init_lt_neighborhoodRadius
            T_rk hr hF hnodes hh.1.le hh.2 X₀ hm1 j hT_pos (hord.isOrderOne hp) hM_pos
        have hloc : ‖rkBugStep T_rk hr F t_m h Y_m -
              exactFlow F T_end t_m (t_m + h) Y_m.toMatrix‖ ≤
            C_loc * h * E_step :=
          hCLoc hr X₀.toMatrix R_V htm_mem hh (htm1_eq ▸ hm1) Y_m hYm_unif hYm_RV hstages_RV
        have hprop : ‖exactFlow F T_end t_m (t_m + h) Y_m.toMatrix -
            exactFlow F T_end t_m (t_m + h) (exactFlow F T_end 0 t_m A₀)‖ ≤
            Real.exp (L * h) * ‖Y_m.toMatrix - exactFlow F T_end 0 t_m A₀‖ := by
          have hsub : t_m + h - t_m = h := add_sub_cancel_left t_m h
          have hlip := exactFlow_lipschitz hF htm_mem (htm1_eq ▸ htm1_mem) (by linarith [hh.1])
            Y_m.toMatrix (exactFlow F T_end 0 t_m A₀)
          rwa [hsub] at hlip
        have hstep_tri : ‖(rkBugRollout T_rk hr F h X₀ (m + 1)).toMatrix -
            exactFlow F T_end 0 t_m1 A₀‖ ≤
            C_loc * h * E_step +
              Real.exp (L * h) * ‖Y_m.toMatrix - exactFlow F T_end 0 t_m A₀‖ := by
          rw [rkBugRollout_succ, ← rkBugStep_def, hflow_split]
          exact (norm_sub_le_norm_sub_add_norm_sub _
            (exactFlow F T_end t_m (t_m + h) Y_m.toMatrix) _).trans (add_le_add hloc hprop)
        have hexp_prod : Real.exp (L * h) * Real.exp (L * t_m) = Real.exp (L * t_m1) := by
          rw [← Real.exp_add, htm1_eq]
          congr 1
          ring
        have hsum_shift : Real.exp (L * h) *
            (∑ j ∈ Finset.range m, h * Real.exp (L * ((j : ℝ) * h))) + h =
            ∑ j ∈ Finset.range (m + 1), h * Real.exp (L * ((j : ℝ) * h)) := by
          rw [Finset.sum_range_succ', Finset.mul_sum]
          simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj1 : Real.exp (L * h) * Real.exp (L * ((j : ℝ) * h)) =
              Real.exp (L * (((j + 1 : ℕ) : ℝ) * h)) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
          calc Real.exp (L * h) * (h * Real.exp (L * ((j : ℝ) * h)))
              = h * (Real.exp (L * h) * Real.exp (L * ((j : ℝ) * h))) := by ring
            _ = h * Real.exp (L * (((j + 1 : ℕ) : ℝ) * h)) := by rw [hj1]
        have hih := ih hm0
        have hexp_nn : 0 ≤ Real.exp (L * h) := Real.exp_nonneg _
        calc ‖(rkBugRollout T_rk hr F h X₀ (m + 1)).toMatrix - exactFlow F T_end 0 t_m1 A₀‖
            ≤ C_loc * h * E_step +
                Real.exp (L * h) *
                  (Real.exp (L * t_m) * ‖X₀.toMatrix - A₀‖ +
                    C_loc * E_step * ∑ j ∈ Finset.range m, h * Real.exp (L * ((j : ℝ) * h))) := by
              refine hstep_tri.trans ?_
              gcongr
          _ = (Real.exp (L * h) * Real.exp (L * t_m)) * ‖X₀.toMatrix - A₀‖ +
                C_loc * E_step *
                  (Real.exp (L * h) *
                    (∑ j ∈ Finset.range m, h * Real.exp (L * ((j : ℝ) * h))) + h) := by
              ring
          _ = Real.exp (L * t_m1) * ‖X₀.toMatrix - A₀‖ +
                C_loc * E_step *
                  ∑ j ∈ Finset.range (m + 1), h * Real.exp (L * ((j : ℝ) * h)) := by
              rw [hexp_prod, hsum_shift]
    have hexp_le : Real.exp (L * ((k : ℝ) * h)) ≤ Real.exp (L * T_end) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk hF.pos_L.le)
    have hriem_le :
        ∑ j ∈ Finset.range k, h * Real.exp (L * ((j : ℝ) * h)) ≤
          (Real.exp (L * T_end) - 1) / L :=
      (sum_exp_mul_le hF.pos_L k).trans
        (div_le_div_of_nonneg_right (sub_le_sub_right hexp_le 1) hF.pos_L.le)
    calc ‖(rkBugRollout T_rk hr F h X₀ k).toMatrix - exactFlow F T_end 0 ((k : ℝ) * h) A₀‖
        ≤ Real.exp (L * ((k : ℝ) * h)) * ‖X₀.toMatrix - A₀‖ +
            C_loc * E_step * ∑ j ∈ Finset.range k, h * Real.exp (L * ((j : ℝ) * h)) :=
          hfan k hk
      _ ≤ Real.exp (L * T_end) * ‖X₀.toMatrix - A₀‖ +
            C_loc * E_step * ((Real.exp (L * T_end) - 1) / L) := by
          have hCLoc_nn : 0 ≤ C_loc := hCLoc_pos.le
          have hδ_nn : 0 ≤ ‖X₀.toMatrix - A₀‖ := norm_nonneg _
          gcongr
      _ = Real.exp (L * T_end) * ‖X₀.toMatrix - A₀‖ +
            (C_loc * ((Real.exp (L * T_end) - 1) / L)) * E_step := by
          ring
      _ ≤ C_glob * ‖X₀.toMatrix - A₀‖ + C_glob * E_step := by
          have h1 : Real.exp (L * T_end) ≤ C_glob := le_max_left _ _
          have h2 : C_loc * ((Real.exp (L * T_end) - 1) / L) ≤ C_glob := le_max_right _ _
          have hδ_nn : 0 ≤ ‖X₀.toMatrix - A₀‖ := norm_nonneg _
          gcongr
      _ = C_glob *
            (‖X₀.toMatrix - A₀‖ + tangentProjErr F T_end X₀.toMatrix R_V r +
              truncationErrRate T_rk hr F T_end X₀.toMatrix R_V h + h ^ p) := by
          dsimp only [E_step]
          ring

/-- **Remark 2 (order-`p` convergence regime, `main.tex:1144`)**: when `δ_r, ε_r, γ_r ≤ C₀ h^p` on
the localized neighborhood radius `R_V = rkBugNeighborhoodRadius T_rk F T_end L h₀ X₀.toMatrix`, the
explicit Runge–Kutta BUG integrator retains the full convergence order `p` of the underlying
Runge–Kutta tableau. -/
theorem rkBug_order_p_regime [DecidableEq ι] [DecidableEq κ] {s p : ℕ} [NeZero s]
    {T_rk : ButcherTableau s} (hT : T_rk.IsExplicit)
    (hord : T_rk.HasFaaButcherOrder p) (hp : 1 ≤ p)
    (hnodes : ∀ i, T_rk.nodes i ∈ Set.Icc 0 1)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ R₀ C₀ : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hF_smooth : HasSmoothFlowRHS p T_end F)
    (hh₀ : 0 < h₀) (hR₀ : 0 ≤ R₀) (A₀ : Matrix ι κ ℝ) :
    ∃ C_ord > 0, ∀ {r : ℕ} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
      (X₀ : FactoredState ι κ r), ‖X₀.toMatrix‖ ≤ R₀ →
      ∀ {h : ℝ}, h ∈ Set.Ioc 0 h₀ →
      let R_V := rkBugNeighborhoodRadius T_rk F T_end L h₀ X₀.toMatrix
      ‖X₀.toMatrix - A₀‖ ≤ C₀ * h ^ p →
      tangentProjErr F T_end X₀.toMatrix R_V r ≤ C₀ * h ^ p →
      truncationErrRate T_rk hr F T_end X₀.toMatrix R_V h ≤ C₀ * h ^ p →
      ∀ {k : ℕ}, (k : ℝ) * h ≤ T_end →
        ‖(rkBugRollout T_rk hr F h X₀ k).toMatrix -
            exactFlow F T_end 0 ((k : ℝ) * h) A₀‖ ≤
          C_ord * h ^ p := by
  obtain ⟨C_glob, hCG_pos, hCG⟩ :=
    rkBug_global_error_bound hT hord hp hnodes hF hF_smooth hh₀ hR₀ A₀
  refine ⟨C_glob * (3 * max C₀ 0 + 1), by positivity, ?_⟩
  intro r hr X₀ hX₀ h hh R_V hδ hε hγ k hk
  have hhp : 0 ≤ h ^ p := pow_nonneg hh.1.le p
  have hC₀ : C₀ * h ^ p ≤ max C₀ 0 * h ^ p :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hhp
  calc ‖(rkBugRollout T_rk hr F h X₀ k).toMatrix - exactFlow F T_end 0 ((k : ℝ) * h) A₀‖
      ≤ C_glob *
          (‖X₀.toMatrix - A₀‖ + tangentProjErr F T_end X₀.toMatrix R_V r +
            truncationErrRate T_rk hr F T_end X₀.toMatrix R_V h + h ^ p) :=
        hCG hr X₀ hX₀ hh hk
    _ ≤ C_glob * (max C₀ 0 * h ^ p + max C₀ 0 * h ^ p + max C₀ 0 * h ^ p + h ^ p) := by
        have hCG_nn : 0 ≤ C_glob := hCG_pos.le
        have hδ' : ‖X₀.toMatrix - A₀‖ ≤ max C₀ 0 * h ^ p := hδ.trans hC₀
        have hε' : tangentProjErr F T_end X₀.toMatrix R_V r ≤ max C₀ 0 * h ^ p := hε.trans hC₀
        have hγ' : truncationErrRate T_rk hr F T_end X₀.toMatrix R_V h ≤ max C₀ 0 * h ^ p :=
          hγ.trans hC₀
        gcongr
    _ = C_glob * (3 * max C₀ 0 + 1) * h ^ p := by
        ring

/-- **Remark 2 (full-rank limit `r = min(|ι|, |κ|)`, `main.tex:1144`)**: when
`r = min(|ι|, |κ|)` and `X₀ = truncFactoredState A₀ hr`, we have `δ_r = ε_r = γ_r = 0` and the
global error satisfies `‖Y_k - A(t_k)‖_F ≤ C_glob h^p`. -/
theorem rkBug_full_rank_order_p [DecidableEq κ] {s p : ℕ} [NeZero s]
    {T_rk : ButcherTableau s} (hT : T_rk.IsExplicit)
    (hord : T_rk.HasFaaButcherOrder p) (hp : 1 ≤ p)
    (hnodes : ∀ i, T_rk.nodes i ∈ Set.Icc 0 1)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hF_smooth : HasSmoothFlowRHS p T_end F)
    (hh₀ : 0 < h₀) (A₀ : Matrix ι κ ℝ) :
    ∃ C_glob > 0, ∀ {r : ℕ} (hr : r = min (Fintype.card ι) (Fintype.card κ))
      {h : ℝ}, h ∈ Set.Ioc 0 h₀ →
      ∀ {k : ℕ}, (k : ℝ) * h ≤ T_end →
        ‖(rkBugRollout T_rk hr.le F h (truncFactoredState A₀ hr.le) k).toMatrix -
            exactFlow F T_end 0 ((k : ℝ) * h) A₀‖ ≤
          C_glob * h ^ p := by
  classical
  obtain ⟨C_glob, hCG_pos, hCG⟩ :=
    rkBug_global_error_bound hT hord hp hnodes hF hF_smooth hh₀ (norm_nonneg A₀) A₀
  refine ⟨C_glob, hCG_pos, ?_⟩
  intro r hr h hh k hk
  let X₀ := truncFactoredState A₀ hr.le
  let R_V := rkBugNeighborhoodRadius T_rk F T_end L h₀ X₀.toMatrix
  have hX₀_eq : X₀.toMatrix = A₀ := by
    rw [toMatrix_truncFactoredState,
      Matrix.truncatedSVD_eq_self_of_min_le (hr := (min_comm _ _).trans_le hr.ge)]
  have hX₀_norm : ‖X₀.toMatrix‖ ≤ ‖A₀‖ := by
    rw [hX₀_eq]
  have hδ : ‖X₀.toMatrix - A₀‖ = 0 := by
    rw [hX₀_eq, sub_self, norm_zero]
  have hε := tangentProjErr_eq_zero_of_min_le F T_end X₀.toMatrix R_V hr
  have hγ := truncationErrRate_eq_zero_of_min_le T_rk hr F T_end X₀.toMatrix R_V h
  have hbound := hCG hr.le X₀ hX₀_norm hh hk
  dsimp only at hbound
  rw [hδ, hε, hγ] at hbound
  simpa only [zero_add] using hbound

end ConvergenceAnalysis

/-! ### Sections 4.1–4.3 Benchmark Operators and Intended-Domain Witnesses -/

section NumericalExperimentOperators

/-- **Sections 4.1–4.2**: discrete 1D second-derivative matrix
`L = (n^2 / (4 π^2)) tridiag(1, -2, 1) ∈ ℝ^{n × n}` used in the Allen–Cahn and Lyapunov
benchmark equations. -/
noncomputable def discreteLaplacian1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((n : ℝ) ^ 2 / (4 * Real.pi ^ 2)) •
    Matrix.of fun i j : Fin n ↦
      if i = j then (-2 : ℝ)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
      else 0

/-- **Section 4.1 (Allen–Cahn equation)**:
`F(t, A) = θ (L A + A L) + A - A ⊙ A ⊙ A` on `ℝ^{n × n}`. -/
noncomputable def allenCahnRHS {n : ℕ} (θ : ℝ) :
    ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
  fun _ A ↦
    let L := discreteLaplacian1D n
    θ • (L * A + A * L) + A - Matrix.hadamard (Matrix.hadamard A A) A

/-- **Section 4.2 (Lyapunov equation)**:
`F(t, A) = L A + A L + θ C / ‖C‖_F` on `ℝ^{n × n}`. -/
noncomputable def lyapunovRHS {n : ℕ} (θ : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
  fun _ A ↦
    let L := discreteLaplacian1D n
    L * A + A * L + (θ / ‖C‖) • C

/-- **Section 4.1 (Allen–Cahn grid point)**: `x_i = (2 π i) / n` on `[0, 2π]` (`n = 128`). -/
noncomputable def allenCahnGridPt (n : ℕ) (i : Fin n) : ℝ :=
  2 * Real.pi * (i : ℝ) / (n : ℝ)

/-- **Section 4.1 (Allen–Cahn initial condition)**:
`(A_0)_{i,j} = (exp(-tan^2(x_i)) + exp(-tan^2(y_j))) sin(x_i) sin(y_j) /
(1 + exp(|csc(-x_i/2)|) + exp(|csc(-y_j/2)|))`. -/
noncomputable def allenCahnInit (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    let xi := allenCahnGridPt n i
    let yj := allenCahnGridPt n j
    ((Real.exp (-((Real.tan xi) ^ 2)) + Real.exp (-((Real.tan yj) ^ 2))) *
        Real.sin xi * Real.sin yj) /
      (1 + Real.exp |(Real.sin (-xi / 2))⁻¹| + Real.exp |(Real.sin (-yj / 2))⁻¹|)

/-- **Section 4.2 (Lyapunov grid point)**: `x_i = -π + (2 π i) / (n - 1)` on `[-π, π]`. -/
noncomputable def lyapunovGridPt (n : ℕ) (i : Fin n) : ℝ :=
  -Real.pi + 2 * Real.pi * (i : ℝ) / ((n - 1 : ℕ) : ℝ)

/-- **Section 4.2 (Lyapunov initial condition)**:
`(A_0)_{i,j} = sin(x_i) sin(y_j)`. -/
noncomputable def lyapunovInit (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.sin (lyapunovGridPt n i) * Real.sin (lyapunovGridPt n j)

/-- **Section 4.2 (Lyapunov forcing matrix)**:
`C_{i,j} = ∑_{l=1}^{11} 10^{-(l-1)} exp(-l (x_i^2 + y_j^2))`. -/
noncomputable def lyapunovForcing (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    let xi := lyapunovGridPt n i
    let yj := lyapunovGridPt n j
    ∑ l ∈ Finset.range 11,
      (10 : ℝ) ^ (-(l : ℤ)) * Real.exp (-((l + 1 : ℕ) : ℝ) * (xi ^ 2 + yj ^ 2))

/-- **Section 4.3 (Discrete nonlinear Schrödinger equation)**:
`F(t, A) = 0.5 i (D A + A D) + θ i |A|^2 ⊙ A` on `ℂ^{n × n}` with tridiagonal stencil
`D = tridiag(1, 0, 1) ∈ ℝ^{n × n}`. -/
noncomputable def schrodingerLinearOp (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦
    if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (1 : ℂ) else 0

/-- **Section 4.3 (Discrete nonlinear Schrödinger equation RHS)**:
`F(t, A) = (1 / 2) i (D A + A D) + θ i (|A|^2 ⊙ A)` on `ℂ^{n × n}`. -/
noncomputable def schrodingerRHS {n : ℕ} (θ : ℝ) :
    ℝ → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ :=
  fun _ A ↦
    let D := schrodingerLinearOp n
    ((1 / 2 : ℂ) * Complex.I) • (D * A + A * D) +
      ((θ : ℂ) * Complex.I) •
        Matrix.hadamard (Matrix.of fun i j ↦ ((‖A i j‖ ^ 2 : ℝ) : ℂ)) A

/-- **Section 4.3 (Schrödinger initial condition)**:
`(A_0)_{j,l} = exp(-(j - 60)^2 / 100 - (l - 50)^2 / 100) +
exp(-(j - 50)^2 / 100 - (l - 40)^2 / 100)` (`1`-based indices `(j.1 + 1, l.1 + 1)`). -/
noncomputable def schrodingerInit (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j l ↦
    let j1 : ℝ := (j.1 + 1 : ℕ)
    let l1 : ℝ := (l.1 + 1 : ℕ)
    ((Real.exp (-((j1 - 60) ^ 2) / 100 - ((l1 - 50) ^ 2) / 100) +
      Real.exp (-((j1 - 50) ^ 2) / 100 - ((l1 - 40) ^ 2) / 100) : ℝ) : ℂ)

/-- Time-dependent low-rank matrix forcing `F(t, A) = cos(t) G₁ + sin(t) G₂`, globally smooth
and uniformly Lipschitz on `Matrix ι κ ℝ`. -/
noncomputable def forcedLowRankRHS {ι κ : Type*} (G₁ G₂ : Matrix ι κ ℝ) :
    ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ :=
  fun t _ ↦ Real.cos t • G₁ + Real.sin t • G₂

/-- `forcedLowRankRHS G₁ G₂` satisfies Assumption 1 (`HasLipschitzRHS`) with Lipschitz constant
`L = 1` on `[0, T]`. -/
theorem forcedLowRankRHS_hasLipschitzRHS {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G₁ G₂ : Matrix ι κ ℝ) {T : ℝ} (hT : 0 ≤ T) :
    HasLipschitzRHS (forcedLowRankRHS G₁ G₂) T 1 := by
  refine HasLipschitzRHS.mk hT zero_lt_one ?_ ?_
  · intro t _ X Z
    simp [forcedLowRankRHS]
  · intro _
    exact ((Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)).continuousOn

/-- `forcedLowRankRHS G₁ G₂` satisfies localized Assumption 2 (`HasSmoothFlowRHS p T`) for every
order `p : ℕ` and horizon `T : ℝ`. -/
theorem forcedLowRankRHS_hasSmoothFlow {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ℕ) (T : ℝ) (G₁ G₂ : Matrix ι κ ℝ) :
    HasSmoothFlowRHS p T (forcedLowRankRHS G₁ G₂) := by
  refine HasSmoothFlowRHS.of_contDiff ?_
  unfold Function.uncurry forcedLowRankRHS
  exact ((Real.contDiff_cos.comp contDiff_fst).smul contDiff_const).add
    ((Real.contDiff_sin.comp contDiff_fst).smul contDiff_const)

/-- **Intended-domain non-vacuity witness (forced low-rank ODE)**: on `4 × 4` matrices integrated
at rank `r = 2` with the classic fourth-order Runge–Kutta method (`classicRK4Tableau`, `p = 4`),
all hypotheses of Theorems 1 and 2 hold jointly and yield the `O(δ_2 + ε_2 + γ_2 + h^4)` global
error bound. -/
theorem nonvacuous_rk4_bug_convergence :
    let A₀ : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ if i = j ∧ i.1 < 2 then 1 else 0
    let G₁ : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else 0
    let G₂ : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 0 then 1 else 0
    let F := forcedLowRankRHS G₁ G₂
    let hr : 2 ≤ min (Fintype.card (Fin 4)) (Fintype.card (Fin 4)) := by decide
    let X₀ := truncFactoredState A₀ hr
    let R_V := rkBugNeighborhoodRadius classicRK4Tableau F 1 1 1 X₀.toMatrix
    ∃ C_glob > 0, ∀ {h : ℝ}, h ∈ Set.Ioc 0 (1 : ℝ) →
      ∀ {k : ℕ}, (k : ℝ) * h ≤ 1 →
        ‖(rkBugRollout classicRK4Tableau hr F h X₀ k).toMatrix -
            exactFlow F 1 0 ((k : ℝ) * h) A₀‖ ≤
          C_glob *
            (‖X₀.toMatrix - A₀‖ +
              tangentProjErr F 1 X₀.toMatrix R_V 2 +
              truncationErrRate classicRK4Tableau hr F 1 X₀.toMatrix R_V h +
              h ^ 4) := by
  intro A₀ G₁ G₂ F hr X₀ R_V
  have hF := forcedLowRankRHS_hasLipschitzRHS G₁ G₂ zero_le_one
  have hF_smooth := forcedLowRankRHS_hasSmoothFlow 4 1 G₁ G₂
  obtain ⟨C_glob, hCG_pos, hCG⟩ := rkBug_global_error_bound
    classicRK4Tableau_isExplicit NumericalAnalysis.classicRK4Tableau_hasFaaButcherOrder_four
    (by decide : 1 ≤ 4) NumericalAnalysis.classicRK4Tableau_nodes_mem_Icc
    hF hF_smooth zero_lt_one (norm_nonneg A₀) A₀
  refine ⟨C_glob, hCG_pos, ?_⟩
  intro h hh k hk
  have hX₀ : ‖X₀.toMatrix‖ ≤ ‖A₀‖ := by
    dsimp only [X₀]
    rw [toMatrix_truncFactoredState]
    exact Matrix.frobenius_norm_truncatedSVD_le A₀ 2
  exact hCG hr X₀ hX₀ hh hk

/-- The Section 4.2 linear Lyapunov operator `lyapunovRHS θ C` satisfies Assumption 1
(`HasLipschitzRHS`) on `[0, T]` with Lipschitz constant `2 * ‖discreteLaplacian1D n‖_F + 1`. -/
theorem lyapunovRHS_hasLipschitzRHS {n : ℕ} (θ : ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    HasLipschitzRHS (lyapunovRHS θ C) T (2 * ‖discreteLaplacian1D n‖ + 1) := by
  refine HasLipschitzRHS.mk hT (by positivity) ?_ ?_
  · intro t _ X Z
    dsimp only [lyapunovRHS]
    set L := discreteLaplacian1D n
    have hsub : (L * X + X * L + (θ / ‖C‖) • C) - (L * Z + Z * L + (θ / ‖C‖) • C) =
        L * (X - Z) + (X - Z) * L := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hsub]
    have h1 : ‖L * (X - Z)‖ ≤ ‖L‖ * ‖X - Z‖ := Matrix.frobenius_norm_mul L (X - Z)
    have h2 : ‖(X - Z) * L‖ ≤ ‖X - Z‖ * ‖L‖ := Matrix.frobenius_norm_mul (X - Z) L
    have h3 : ‖L * (X - Z) + (X - Z) * L‖ ≤ ‖L * (X - Z)‖ + ‖(X - Z) * L‖ := norm_add_le _ _
    nlinarith [norm_nonneg (X - Z)]
  · intro _
    exact continuousOn_const

/-- The Section 4.2 linear Lyapunov operator `lyapunovRHS θ C` satisfies localized Assumption 2
(`HasSmoothFlowRHS p T`) for every order `p : ℕ` and horizon `T : ℝ`. -/
theorem lyapunovRHS_hasSmoothFlow {n : ℕ} (p : ℕ) (T θ : ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    HasSmoothFlowRHS p T (lyapunovRHS θ C) := by
  refine HasSmoothFlowRHS.of_contDiff ?_
  let L := discreteLaplacian1D n
  let leftMul : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ L * A
        map_add' := fun A B ↦ Matrix.mul_add L A B
        map_smul' := fun c A ↦ Matrix.mul_smul L c A }
      ‖L‖ (fun A ↦ Matrix.frobenius_norm_mul L A)
  let rightMul : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A * L
        map_add' := fun A B ↦ Matrix.add_mul A B L
        map_smul' := fun c A ↦ Matrix.smul_mul c A L }
      ‖L‖ (fun A ↦ (Matrix.frobenius_norm_mul A L).trans_eq (mul_comm _ _))
  have heq : Function.uncurry (lyapunovRHS θ C) =
      fun tx : ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        leftMul tx.2 + rightMul tx.2 + (θ / ‖C‖) • C := by
    ext ⟨t, A⟩ i j
    rfl
  rw [heq]
  exact ((leftMul.contDiff.comp contDiff_snd).add
    (rightMul.contDiff.comp contDiff_snd)).add contDiff_const

/-- **Intended-domain non-vacuity witness (Section 4.2 linear Lyapunov benchmark)**: instantiates
Theorem 2 (`rkBug_global_error_bound`) directly on the unbounded linear matrix ODE
`lyapunovRHS 1 (lyapunovForcing 4)` with initial datum `A₀ = lyapunovInit 4`, rank `r = 2`,
time horizon `T = 10`, and `classicRK4Tableau` (`p = 4`). -/
theorem nonvacuous_lyapunov_rk4_convergence :
    let A₀ : Matrix (Fin 4) (Fin 4) ℝ := lyapunovInit 4
    let F := lyapunovRHS 1 (lyapunovForcing 4)
    let L := 2 * ‖discreteLaplacian1D 4‖ + 1
    let hr : 2 ≤ min (Fintype.card (Fin 4)) (Fintype.card (Fin 4)) := by decide
    let X₀ := truncFactoredState A₀ hr
    let R_V := rkBugNeighborhoodRadius classicRK4Tableau F 10 L 1 X₀.toMatrix
    ∃ C_glob > 0, ∀ {h : ℝ}, h ∈ Set.Ioc 0 (1 : ℝ) →
      ∀ {k : ℕ}, (k : ℝ) * h ≤ 10 →
        ‖(rkBugRollout classicRK4Tableau hr F h X₀ k).toMatrix -
            exactFlow F 10 0 ((k : ℝ) * h) A₀‖ ≤
          C_glob *
            (‖X₀.toMatrix - A₀‖ +
              tangentProjErr F 10 X₀.toMatrix R_V 2 +
              truncationErrRate classicRK4Tableau hr F 10 X₀.toMatrix R_V h +
              h ^ 4) := by
  intro A₀ F L hr X₀ R_V
  have hF := lyapunovRHS_hasLipschitzRHS 1 (lyapunovForcing 4) (by norm_num : (0 : ℝ) ≤ 10)
  have hF_smooth := lyapunovRHS_hasSmoothFlow 4 10 1 (lyapunovForcing 4)
  obtain ⟨C_glob, hCG_pos, hCG⟩ := rkBug_global_error_bound
    classicRK4Tableau_isExplicit NumericalAnalysis.classicRK4Tableau_hasFaaButcherOrder_four
    (by decide : 1 ≤ 4) NumericalAnalysis.classicRK4Tableau_nodes_mem_Icc
    hF hF_smooth zero_lt_one (norm_nonneg A₀) A₀
  refine ⟨C_glob, hCG_pos, ?_⟩
  intro h hh k hk
  have hX₀ : ‖X₀.toMatrix‖ ≤ ‖A₀‖ := by
    dsimp only [X₀]
    rw [toMatrix_truncFactoredState]
    exact Matrix.frobenius_norm_truncatedSVD_le A₀ 2
  exact hCG hr X₀ hX₀ hh hk

end NumericalExperimentOperators

end Papers.arxiv_2502_07040
