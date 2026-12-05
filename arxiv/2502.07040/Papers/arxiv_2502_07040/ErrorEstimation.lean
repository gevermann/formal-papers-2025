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

public import Papers.arxiv_2502_07040.RKLocalError

/-!
# Error Estimation for Explicit Runge–Kutta BUG Integrators

Formalization of Section 3 intermediate error estimates from
*High-order BUG dynamical low-rank integrators based on explicit Runge--Kutta methods*
(`arXiv:2502.07040v7`):

1. **Proposition 3**:
   `galerkin_proj_error_le_tangent_final` and `galerkin_proj_error_le_tangent_stage`.
2. **Tangent-space projection error parameter `ε_r`**:
   `tangentProjErr` localized to `Matrix.lowRankManifold ι κ r ∩ Metric.closedBall Y₀ R`.
3. **Proposition 4**:
   `truncation_error_final_le` and `truncation_error_stage_le` via `localBallRHSBound`.
4. **Truncation error rate `γ_r`**: `truncationErrRate` localized to
   `Metric.closedBall Y₀ R` with uniform bound via `stageRadius`.
5. **Lemma 4 (`\label{theo:L3}`, `main.tex:922-991`)**: `stage_error_le_of_stages_ball` and
   `stage_error_le`.

## Main declarations

- `galerkin_proj_error_le_tangent_final`, `galerkin_proj_error_le_tangent_stage` (Proposition 3).
- `tangentProjErr`, `tangentProjErr_nonneg`, `tangentProjErr_le`,
  `norm_sub_tangentProj_le_tangentProjErr`,
  `norm_sub_factoredTangentProj_le_tangentProjErr_of_mem_ball`,
  `norm_sub_factoredTangentProj_le_tangentProjErr_of_isUnit`, `tangentProjErr_eq_zero_of_min_le`.
- `truncation_error_final_le`, `truncation_error_stage_le` (Proposition 4).
- `truncationErrRate`, `truncationErrRate_nonneg`, `truncationErrRate_le_uniform`,
  `norm_augmentedStep_sub_step_le`, `norm_augmentedStage_sub_stage_le`,
  `truncationErrRate_eq_zero_of_min_le`.
- `stage_error_le_of_stages_ball`, `stage_error_le` (Lemma 4).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2502_07040

/-! ### 1. Proposition 3 and Tangent-Space Error `ε_r` -/

section GalerkinComparison

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Proposition 3 (`\label{theo:P3}`, final step `\label{eq:p3_1}`)**: for every stage `i` with
`b_i ≠ 0`, the two-sided Galerkin projection onto `(Û_{k+1}, V̂_{k+1})` is at least as accurate as
the tangent-space projection at `Y_{(i)}`. -/
theorem galerkin_proj_error_le_tangent_final [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) {i : Fin s} (hb : T.weights i ≠ 0) :
    let Uhat := rkBugFinalLeftBasis T hr F t_k h X
    let Vhat := rkBugFinalRightBasis T hr F t_k h X
    let Fi := F (t_k + h * T.nodes i) (rkBugStages T hr F t_k h X i)
    ‖Fi - Uhat * Uhatᵀ * Fi * Vhat * Vhatᵀ‖ ≤
      ‖Fi - factoredTangentProj (rkBugStagesFactored T hr F t_k h X i) Fi‖ := by
  dsimp only
  rw [rkBugFinalLeftBasis_def, rkBugFinalRightBasis_def, factoredTangentProj_def, rkBugStages_def]
  set K := rkBugFinalKMat T hr F t_k h X
  set L := rkBugFinalLMat T hr F t_k h X
  set Yi := rkBugStagesFactored T hr F t_k h X i
  set Fi := F (t_k + h * T.nodes i) Yi.toMatrix
  have hUhat : K.orthoCols * K.orthoColsᵀ * Fi * L.orthoCols * L.orthoColsᵀ =
      K.rangeProjector * Fi * L.rangeProjector := by
    calc K.orthoCols * K.orthoColsᵀ * Fi * L.orthoCols * L.orthoColsᵀ
        = (K.orthoCols * K.orthoColsᵀ) * Fi * (L.orthoCols * L.orthoColsᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = K.rangeProjector * Fi * L.rangeProjector := by
            rw [Matrix.orthoCols_mul_transpose, Matrix.orthoCols_mul_transpose]
  rw [hUhat]
  have hK := range_stage_le_rkBugFinalKMat T hr F t_k h X hb
  have hL := range_stage_le_rkBugFinalLMat T hr F t_k h X hb
  rw [rkBugStages_def] at hK hL
  exact Matrix.frobenius_norm_sub_rangeProjector_mul_le_sub_factorTangentProj
    hK.1 hK.2 hL.1 hL.2

/-- **Proposition 3 (`\label{theo:P3}`, internal stage `\label{eq:p3_2}`)**: for every `j < i`
with `a_{i,j} ≠ 0`, the two-sided Galerkin projection onto `(Û_{(i)}, V̂_{(i)})` is at least as
accurate as the tangent-space projection at `Y_{(j)}`. -/
theorem galerkin_proj_error_le_tangent_stage [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) {i j : Fin s} (hj : j.1 < i.1) (ha : T.matrix i j ≠ 0) :
    let Uhat := (rkBugStageKMat T F t_k h X i
      (fun l _ ↦ rkBugStagesFactored T hr F t_k h X l)).orthoCols
    let Vhat := (rkBugStageLMat T F t_k h X i
      (fun l _ ↦ rkBugStagesFactored T hr F t_k h X l)).orthoCols
    let Fj := F (t_k + h * T.nodes j) (rkBugStages T hr F t_k h X j)
    ‖Fj - Uhat * Uhatᵀ * Fj * Vhat * Vhatᵀ‖ ≤
      ‖Fj - factoredTangentProj (rkBugStagesFactored T hr F t_k h X j) Fj‖ := by
  dsimp only
  rw [factoredTangentProj_def, rkBugStages_def]
  set K := rkBugStageKMat T F t_k h X i (fun l _ ↦ rkBugStagesFactored T hr F t_k h X l)
  set L := rkBugStageLMat T F t_k h X i (fun l _ ↦ rkBugStagesFactored T hr F t_k h X l)
  set Yj := rkBugStagesFactored T hr F t_k h X j
  set Fj := F (t_k + h * T.nodes j) Yj.toMatrix
  have hUhat : K.orthoCols * K.orthoColsᵀ * Fj * L.orthoCols * L.orthoColsᵀ =
      K.rangeProjector * Fj * L.rangeProjector := by
    calc K.orthoCols * K.orthoColsᵀ * Fj * L.orthoCols * L.orthoColsᵀ
        = (K.orthoCols * K.orthoColsᵀ) * Fj * (L.orthoCols * L.orthoColsᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = K.rangeProjector * Fj * L.rangeProjector := by
            rw [Matrix.orthoCols_mul_transpose, Matrix.orthoCols_mul_transpose]
  rw [hUhat]
  have hK := range_prev_le_rkBugStageKMat T hr F t_k h X hj ha
  have hL := range_prev_le_rkBugStageLMat T hr F t_k h X hj ha
  rw [rkBugStages_def] at hK hL
  exact Matrix.frobenius_norm_sub_rangeProjector_mul_le_sub_factorTangentProj
    hK.1 hK.2 hL.1 hL.2

/-- **Tangent-space projection error `ε_r` (`\label{eq:def_epsilon}`, `main.tex:801-813`)**:
supremum of `‖F(t, Y) - P_r(Y) F(t, Y)‖_F` over `t ∈ [0, T]` and
`Y ∈ Matrix.lowRankManifold ι κ r ∩ Metric.closedBall Y₀ R`. -/
noncomputable def tangentProjErr [DecidableEq ι] [DecidableEq κ]
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T : ℝ) (Y₀ : Matrix ι κ ℝ) (R : ℝ)
    (r : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ t ∈ Set.Icc 0 T,
    ∃ Y ∈ Matrix.lowRankManifold ι κ r ∩ Metric.closedBall Y₀ R,
    d = ‖F t Y - tangentProj Y (F t Y)‖ }

private lemma norm_sub_lowRankTangentProj_le_four_mul [DecidableEq ι] [DecidableEq κ]
    (Y Z : Matrix ι κ ℝ) : ‖Z - tangentProj Y Z‖ ≤ 4 * ‖Z‖ := by
  have h1 := Matrix.frobenius_norm_mul_le_of_isSymm_idempotent
    (Matrix.isSymm_rangeProjector Y) (Matrix.rangeProjector_mul_self Y) Z
  have h2 := Matrix.frobenius_norm_mul_right_le_of_isSymm_idempotent
    (Matrix.isSymm_rangeProjector Yᵀ) (Matrix.rangeProjector_mul_self Yᵀ) Z
  have h3 := Matrix.frobenius_norm_mul_mul_le_of_isSymm_idempotent
    (Matrix.isSymm_rangeProjector Y) (Matrix.rangeProjector_mul_self Y)
    (Matrix.isSymm_rangeProjector Yᵀ) (Matrix.rangeProjector_mul_self Yᵀ) Z
  rw [tangentProj_def, Matrix.lowRankTangentProj_eq_rangeProjector]
  have ha := norm_sub_le Z
    (Y.rangeProjector * Z - Y.rangeProjector * Z * (Yᵀ).rangeProjector + Z * (Yᵀ).rangeProjector)
  have hb := norm_add_le
    (Y.rangeProjector * Z - Y.rangeProjector * Z * (Yᵀ).rangeProjector) (Z * (Yᵀ).rangeProjector)
  have hc := norm_sub_le (Y.rangeProjector * Z) (Y.rangeProjector * Z * (Yᵀ).rangeProjector)
  linarith

private lemma tangentProjErr_bddAbove [DecidableEq ι] [DecidableEq κ]
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T L : ℝ} (hF : HasLipschitzRHS F T L)
    (Y₀ : Matrix ι κ ℝ) (R : ℝ) (r : ℕ) :
    BddAbove { d : ℝ | ∃ t ∈ Set.Icc 0 T,
      ∃ Y ∈ Matrix.lowRankManifold ι κ r ∩ Metric.closedBall Y₀ R,
      d = ‖F t Y - tangentProj Y (F t Y)‖ } :=
  ⟨4 * localBallRHSBound F T L Y₀ R, fun _ ⟨t, ht, Y, hY, hd⟩ ↦ hd ▸
    (norm_sub_lowRankTangentProj_le_four_mul Y _).trans
      (mul_le_mul_of_nonneg_left (norm_le_localBallRHSBound hF ht hY.2) (by norm_num))⟩

/-- `tangentProjErr` is nonnegative unconditionally. -/
theorem tangentProjErr_nonneg [DecidableEq ι] [DecidableEq κ]
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T : ℝ) (Y₀ : Matrix ι κ ℝ) (R : ℝ)
    (r : ℕ) : 0 ≤ tangentProjErr F T Y₀ R r :=
  Real.sSup_nonneg <| by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _

/-- Under Assumption 1 (`HasLipschitzRHS`), `tangentProjErr` is bounded above by
`4 * localBallRHSBound F T L Y₀ R` for `0 ≤ R`. -/
theorem tangentProjErr_le [DecidableEq ι] [DecidableEq κ]
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T L : ℝ} (hF : HasLipschitzRHS F T L)
    (Y₀ : Matrix ι κ ℝ) {R : ℝ} (hR : 0 ≤ R) (r : ℕ) :
    tangentProjErr F T Y₀ R r ≤ 4 * localBallRHSBound F T L Y₀ R := by
  have hb_nn : 0 ≤ 4 * localBallRHSBound F T L Y₀ R :=
    mul_nonneg (by norm_num) (localBallRHSBound_nonneg F hF.pos_L.le Y₀ hR)
  refine Real.sSup_le ?_ hb_nn
  rintro d ⟨t, ht, Y, hY, rfl⟩
  exact (norm_sub_lowRankTangentProj_le_four_mul Y _).trans
    (mul_le_mul_of_nonneg_left (norm_le_localBallRHSBound hF ht hY.2) (by norm_num))

/-- Every matrix `Y ∈ Matrix.lowRankManifold ι κ r ∩ Metric.closedBall Y₀ R` at `t ∈ [0, T]`
satisfies `‖F(t, Y) - tangentProj Y (F(t, Y))‖ ≤ tangentProjErr F T Y₀ R r`. -/
theorem norm_sub_tangentProj_le_tangentProjErr [DecidableEq ι] [DecidableEq κ]
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T L : ℝ} (hF : HasLipschitzRHS F T L)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {Y₀ : Matrix ι κ ℝ} {R : ℝ} {r : ℕ}
    {Y : Matrix ι κ ℝ} (hYM : Y ∈ Matrix.lowRankManifold ι κ r)
    (hYB : Y ∈ Metric.closedBall Y₀ R) :
    ‖F t Y - tangentProj Y (F t Y)‖ ≤ tangentProjErr F T Y₀ R r :=
  le_csSup (tangentProjErr_bddAbove hF Y₀ R r) ⟨t, ht, Y, ⟨hYM, hYB⟩, rfl⟩

/-- Under Assumption 1 (`HasLipschitzRHS`), every rank-`r` factored state `X` (even with singular
core `X.S`) in `Metric.ball Y₀ R` at `t ∈ [0, T]` satisfies
`‖F(t, X.toMatrix) - factoredTangentProj X (F(t, X.toMatrix))‖ ≤ tangentProjErr F T Y₀ R r`. -/
theorem norm_sub_factoredTangentProj_le_tangentProjErr_of_mem_ball [DecidableEq ι] [DecidableEq κ]
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T L : ℝ} (hF : HasLipschitzRHS F T L)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {Y₀ : Matrix ι κ ℝ} {R : ℝ} {r : ℕ}
    (X : FactoredState ι κ r) (hX : X.toMatrix ∈ Metric.ball Y₀ R) :
    ‖F t X.toMatrix - factoredTangentProj X (F t X.toMatrix)‖ ≤
      tangentProjErr F T Y₀ R r := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hX
  have hδpos : 0 < min (ε / (2 * L)) ((R - ‖X.toMatrix - Y₀‖) / 2) :=
    lt_min (div_pos hε (mul_pos zero_lt_two hF.pos_L)) (half_pos (sub_pos.mpr hX))
  obtain ⟨Y', hY'M, hY'dist, hY'proj⟩ :=
    Matrix.exists_mem_lowRankManifold_norm_sub_lt_and_lowRankTangentProj_eq X.S
      X.U_unitary X.V_unitary hδpos
  have hY'dist_mat : ‖Y' - X.toMatrix‖ < min (ε / (2 * L)) ((R - ‖X.toMatrix - Y₀‖) / 2) := by
    simpa only [FactoredState.toMatrix_def] using hY'dist
  have hY'B : Y' ∈ Metric.closedBall Y₀ R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hlt := hY'dist_mat.trans_le (min_le_right _ _)
    linarith [norm_sub_le_norm_sub_add_norm_sub Y' X.toMatrix Y₀]
  have hdiff_F : ‖F t X.toMatrix - F t Y'‖ < ε / 2 := by
    have hlt : L * ‖X.toMatrix - Y'‖ < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left
      ((norm_sub_rev X.toMatrix Y' ▸ hY'dist_mat).trans_le (min_le_left _ _)) hF.pos_L
    refine (hF.lipschitz ht X.toMatrix Y').trans_lt (hlt.trans_eq ?_)
    have hLne : L ≠ 0 := hF.pos_L.ne'; field_simp
  have hproj_diff :
      ‖factoredTangentProj X (F t X.toMatrix) - tangentProj Y' (F t Y')‖ < ε / 2 := by
    rw [factoredTangentProj_def, ← hY'proj (F t X.toMatrix), tangentProj_def]
    have heq : Matrix.lowRankTangentProj Y' (F t X.toMatrix) -
        Matrix.lowRankTangentProj Y' (F t Y') =
        Matrix.lowRankTangentProj Y' (F t X.toMatrix - F t Y') := by
      simp only [Matrix.lowRankTangentProj_def, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [heq]
    exact (Matrix.frobenius_norm_lowRankTangentProj_le Y' _).trans_lt hdiff_F
  have htri : ‖F t X.toMatrix - factoredTangentProj X (F t X.toMatrix)‖ ≤
      ‖F t Y' - tangentProj Y' (F t Y')‖ +
        (‖F t X.toMatrix - F t Y'‖ +
          ‖factoredTangentProj X (F t X.toMatrix) - tangentProj Y' (F t Y')‖) := by
    have hid : F t X.toMatrix - factoredTangentProj X (F t X.toMatrix) =
        (F t Y' - tangentProj Y' (F t Y')) +
          ((F t X.toMatrix - F t Y') -
            (factoredTangentProj X (F t X.toMatrix) - tangentProj Y' (F t Y'))) := by abel
    rw [hid]; exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  linarith [norm_sub_tangentProj_le_tangentProjErr hF ht hY'M hY'B]

/-- Under Assumption 1 (`HasLipschitzRHS`), every nonsingular-core factored state `X`
(`IsUnit X.S`) in `Metric.closedBall Y₀ R` at `t ∈ [0, T]` satisfies
`‖F(t, X.toMatrix) - factoredTangentProj X (F(t, X.toMatrix))‖ ≤ tangentProjErr F T Y₀ R r`. -/
theorem norm_sub_factoredTangentProj_le_tangentProjErr_of_isUnit [DecidableEq ι] [DecidableEq κ]
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T L : ℝ} (hF : HasLipschitzRHS F T L)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {Y₀ : Matrix ι κ ℝ} {R : ℝ} {r : ℕ}
    {X : FactoredState ι κ r} (hS : IsUnit X.S) (hX : X.toMatrix ∈ Metric.closedBall Y₀ R) :
    ‖F t X.toMatrix - factoredTangentProj X (F t X.toMatrix)‖ ≤ tangentProjErr F T Y₀ R r := by
  rw [← tangentProj_toMatrix_eq_of_isUnit hS]
  exact norm_sub_tangentProj_le_tangentProjErr hF ht
    (X.toMatrix_mem_lowRankManifold_of_isUnit hS) hX

/-- Full-rank vanishing: when `r = min(|ι|, |κ|)`, `ε_r = 0`. -/
theorem tangentProjErr_eq_zero_of_min_le [DecidableEq ι] [DecidableEq κ]
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T : ℝ) (Y₀ : Matrix ι κ ℝ) (R : ℝ)
    {r : ℕ} (hr : r = min (Fintype.card ι) (Fintype.card κ)) :
    tangentProjErr F T Y₀ R r = 0 := by
  have hzero : ∀ d ∈ { d : ℝ | ∃ t ∈ Set.Icc 0 T,
      ∃ Y ∈ Matrix.lowRankManifold ι κ r ∩ Metric.closedBall Y₀ R,
      d = ‖F t Y - tangentProj Y (F t Y)‖ }, d = 0 := by
    rintro d ⟨t, _, Y, hY, rfl⟩
    rw [tangentProj_def, Matrix.lowRankTangentProj_eq_self_of_mem_lowRankManifold_min hr hY.1,
      sub_self, norm_zero]
  exact le_antisymm (Real.sSup_le (fun d hd ↦ (hzero d hd).le) le_rfl)
    (tangentProjErr_nonneg F T Y₀ R r)

end GalerkinComparison

/-! ### 2. Proposition 4 and Truncation Rate `γ_r` -/

section TruncationError

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma rangeProjector_mul_toMatrix_mul_rangeProjector_eq {r : ℕ}
    {p q : Type*} [Fintype p] [Fintype q] {K : Matrix ι p ℝ} {L : Matrix κ q ℝ}
    (X : FactoredState ι κ r)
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

private lemma localBallRHSBound_nonneg_of_mem {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ}
    {T L R : ℝ} (hF : HasLipschitzRHS F T L) {Y₀ Z : Matrix ι κ ℝ}
    (hZ : Z ∈ Metric.closedBall Y₀ R) : 0 ≤ localBallRHSBound F T L Y₀ R := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hZ
  exact localBallRHSBound_nonneg F hF.pos_L.le Y₀ ((norm_nonneg _).trans hZ)

private lemma truncation_error_proj_le [DecidableEq κ] {s r k_bnd : ℕ}
    {p q : Type*} [Fintype p] [Fintype q]
    (K : Matrix ι p ℝ) (Lmat : Matrix κ q ℝ) (X : FactoredState ι κ r)
    (hUK : LinearMap.range X.U.mulVecLin ≤ LinearMap.range K.mulVecLin)
    (hVL : LinearMap.range X.V.mulVecLin ≤ LinearMap.range Lmat.mulVecLin)
    (w : Fin s → ℝ) (M : Fin s → Matrix ι κ ℝ) {h B : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    (hM : ∀ j : Fin s, w j ≠ 0 → ‖M j‖ ≤ B)
    (hrank : (K.rangeProjector * (X.toMatrix + h • ∑ j, w j • M j) * Lmat.rangeProjector).rank ≤
      k_bnd) :
    let Yhat := K.rangeProjector * (X.toMatrix + h • ∑ j, w j • M j) * Lmat.rangeProjector
    ‖Yhat - Yhat.truncatedSVD r‖ ≤
      h * (Real.sqrt ((min (min (Fintype.card κ) (Fintype.card ι)) k_bnd - r : ℕ) : ℝ) *
        (∑ j : Fin s, |w j|) * B) := by
  dsimp only
  set Yhat := K.rangeProjector * (X.toMatrix + h • ∑ j, w j • M j) * Lmat.rangeProjector
  set E : Matrix ι κ ℝ := h • ∑ j : Fin s, w j • (K.rangeProjector * M j * Lmat.rangeProjector)
  have hY := rangeProjector_mul_toMatrix_mul_rangeProjector_eq X hUK hVL
  have haug_eq : Yhat = X.toMatrix + E := by
    dsimp only [Yhat, E]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul, hY]
  have hE_norm : ‖E‖ ≤ h * ((∑ j : Fin s, |w j|) * B) := by
    dsimp only [E]; rw [norm_smul, Real.norm_of_nonneg hh]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (Finset.sum_mul Finset.univ (fun j : Fin s ↦ |w j|) B).symm)) hh
    by_cases hw : w j = 0
    · simp [hw]
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((Matrix.frobenius_norm_mul_mul_le_of_isSymm_idempotent
        (Matrix.isSymm_rangeProjector K) (Matrix.rangeProjector_mul_self K)
        (Matrix.isSymm_rangeProjector Lmat) (Matrix.rangeProjector_mul_self Lmat) _).trans
        (hM j hw)) (abs_nonneg _)
  have hsq := Matrix.frobenius_norm_add_sub_truncatedSVD_sq_le_card E X.rank_toMatrix_le
    (haug_eq ▸ hrank)
  rw [← haug_eq] at hsq
  set m_cnt : ℝ := ((min (min (Fintype.card κ) (Fintype.card ι)) k_bnd - r : ℕ) : ℝ)
  have hC_nn : 0 ≤ Real.sqrt m_cnt * (∑ j : Fin s, |w j|) * B :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hB
  have hm : 0 ≤ m_cnt := Nat.cast_nonneg _
  refine (sq_le_sq₀ (norm_nonneg (_ : Matrix ι κ ℝ)) (mul_nonneg hh hC_nn)).mp ?_
  calc ‖Yhat - Yhat.truncatedSVD r‖ ^ 2 ≤ m_cnt * ‖E‖ ^ 2 := hsq
    _ ≤ m_cnt * (h * ((∑ j : Fin s, |w j|) * B)) ^ 2 := by gcongr
    _ = (h * (Real.sqrt m_cnt * (∑ j : Fin s, |w j|) * B)) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt hm]; ring

/-- **Proposition 4 (`\label{theo:P4}`, final step `\label{eq:p4_1}`)**: under Assumption 1
(`HasLipschitzRHS`), when all stages lie in `Metric.closedBall Y₀ R`, the rank-`r` SVD truncation
error at the final update satisfies `‖Ŷ_{k+1} - ⟦Ŷ_{k+1}⟧_r‖_F ≤ C h`. -/
theorem truncation_error_final_le [DecidableEq κ] {s r : ℕ} [NeZero s]
    {T_rk : ButcherTableau s} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L : ℝ}
    (hF : HasLipschitzRHS F T_end L) (Y₀ : Matrix ι κ ℝ) (R : ℝ)
    {t_k h : ℝ} (hh : 0 ≤ h) (hnodes : ∀ i, t_k + h * T_rk.nodes i ∈ Set.Icc 0 T_end)
    (X : FactoredState ι κ r)
    (hstages : ∀ i, rkBugStages T_rk hr F t_k h X i ∈ Metric.closedBall Y₀ R) :
    ‖rkBugAugmentedStep T_rk hr F t_k h X - rkBugStep T_rk hr F t_k h X‖ ≤
      h * (Real.sqrt ((min (min (Fintype.card κ) (Fintype.card ι)) (2 * r * s) - r : ℕ) : ℝ) *
        (∑ i : Fin s, |T_rk.weights i|) * localBallRHSBound F T_end L Y₀ R) := by
  rw [rkBugStep_eq_truncatedSVD, rkBugAugmentedStep_eq_rangeProjector]
  exact truncation_error_proj_le (rkBugFinalKMat T_rk hr F t_k h X)
    (rkBugFinalLMat T_rk hr F t_k h X) X (range_U_le_rkBugFinalKMat T_rk hr F t_k h X)
    (range_V_le_rkBugFinalLMat T_rk hr F t_k h X) T_rk.weights
    (fun i ↦ F (t_k + h * T_rk.nodes i) (rkBugStages T_rk hr F t_k h X i)) hh
    (localBallRHSBound_nonneg_of_mem hF (hstages 0))
    (fun i _ ↦ norm_le_localBallRHSBound hF (hnodes i) (hstages i))
    (by rw [← rkBugAugmentedStep_eq_rangeProjector]; exact rank_rkBugAugmentedStep_le _ _ _ _ _ _)

/-- **Proposition 4 (`\label{theo:P4}`, internal stages `\label{eq:p4_2}`)**: under Assumption 1
(`HasLipschitzRHS`), when all preceding stages `j < i` lie in `Metric.closedBall Y₀ R`, the
rank-`r` SVD truncation error at stage `i` (`i.1 ≠ 0`) satisfies `‖Ŷ_{(i+1)} - ⟦Ŷ_{(i+1)}⟧_r‖_F ≤
  C h`. -/
theorem truncation_error_stage_le [DecidableEq κ] {s r : ℕ}
    {T_rk : ButcherTableau s} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L : ℝ}
    (hF : HasLipschitzRHS F T_end L) (Y₀ : Matrix ι κ ℝ) (R : ℝ)
    {t_k h : ℝ} (hh : 0 ≤ h) (hnodes : ∀ j, t_k + h * T_rk.nodes j ∈ Set.Icc 0 T_end)
    (X : FactoredState ι κ r) {i : Fin s} (hi : i.1 ≠ 0)
    (hstages : ∀ j : Fin s, j.1 < i.1 →
      rkBugStages T_rk hr F t_k h X j ∈ Metric.closedBall Y₀ R) :
    ‖rkBugAugmentedStage T_rk hr F t_k h X i - rkBugStages T_rk hr F t_k h X i‖ ≤
      h * (Real.sqrt
        ((min (min (Fintype.card κ) (Fintype.card ι)) (2 * r * (i.1 + 1)) - r : ℕ) : ℝ) *
        (∑ j : Fin s, if j.1 < i.1 then |T_rk.matrix i j| else 0) *
        localBallRHSBound F T_end L Y₀ R) := by
  rw [rkBugStages_of_ne_zero T_rk hr F t_k h X hi,
    rkBugAugmentedStage_eq_rangeProjector T_rk hr F t_k h X hi]
  let w : Fin s → ℝ := fun j ↦ if j.1 < i.1 then T_rk.matrix i j else 0
  have hsum : (∑ j : Fin s, if j.1 < i.1 then
        T_rk.matrix i j • F (t_k + h * T_rk.nodes j) (rkBugStages T_rk hr F t_k h X j) else 0) =
      ∑ j : Fin s, w j • F (t_k + h * T_rk.nodes j) (rkBugStages T_rk hr F t_k h X j) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [w, ite_smul]
  have hw_abs : (∑ j : Fin s, |w j|) = ∑ j : Fin s, if j.1 < i.1 then |T_rk.matrix i j| else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j.1 < i.1 <;> simp only [w, hj, ↓reduceIte, abs_zero]
  rw [hsum, ← hw_abs]
  exact truncation_error_proj_le
    (rkBugStageKMat T_rk F t_k h X i (fun l _ ↦ rkBugStagesFactored T_rk hr F t_k h X l))
    (rkBugStageLMat T_rk F t_k h X i (fun l _ ↦ rkBugStagesFactored T_rk hr F t_k h X l))
    X (range_U_le_rkBugStageKMat T_rk hr F t_k h X i)
    (range_V_le_rkBugStageLMat T_rk hr F t_k h X i) w
    (fun j ↦ F (t_k + h * T_rk.nodes j) (rkBugStages T_rk hr F t_k h X j)) hh
    (localBallRHSBound_nonneg_of_mem hF (hstages ⟨0, Fin.pos i⟩ (Nat.pos_of_ne_zero hi)))
    (fun j hj ↦ norm_le_localBallRHSBound hF (hnodes j)
      (hstages j (by by_contra hle; exact hj (by simp only [w, hle, ↓reduceIte]))))
    (by rw [← hsum, ← rkBugAugmentedStage_eq_rangeProjector T_rk hr F t_k h X hi]
        exact rank_rkBugAugmentedStage_le _ _ _ _ _ _ i)

/-- **Localized truncation error rate `γ_r` (`\label{eq:def_gamma}`, `main.tex:880-894`)**:
uniform SVD truncation error rate across all stages, steps, and `X.toMatrix ∈ closedBall Y₀ R`
on `[0, T_end]`. -/
noncomputable def truncationErrRate [DecidableEq κ] {s r : ℕ}
    (T_rk : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T_end : ℝ) (Y₀ : Matrix ι κ ℝ) (R h : ℝ) : ℝ :=
  sSup { d : ℝ | ∃ t_k ∈ Set.Icc 0 T_end, ∃ (_hth : t_k + h ≤ T_end)
    (_hnodes : ∀ i, t_k + h * T_rk.nodes i ∈ Set.Icc 0 T_end),
    ∃ X : FactoredState ι κ r, X.toMatrix ∈ Metric.closedBall Y₀ R ∧
      (d = (1 / h) * ‖rkBugAugmentedStep T_rk hr F t_k h X - rkBugStep T_rk hr F t_k h X‖ ∨
      ∃ i : Fin s, i.1 ≠ 0 ∧
        d = (1 / h) *
          ‖rkBugAugmentedStage T_rk hr F t_k h X i - rkBugStages T_rk hr F t_k h X i‖) }

/-- `truncationErrRate` is nonnegative for any `h > 0`. -/
theorem truncationErrRate_nonneg [DecidableEq κ] {s r : ℕ}
    (T_rk : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T_end : ℝ) (Y₀ : Matrix ι κ ℝ) (R : ℝ)
    {h : ℝ} (hh : 0 < h) :
    0 ≤ truncationErrRate T_rk hr F T_end Y₀ R h :=
  Real.sSup_nonneg <| by rintro _ ⟨_, _, _, _, _, _, rfl | ⟨_, _, rfl⟩⟩ <;> positivity

private noncomputable def uniformTruncationBound {s : ℕ} (T_rk : ButcherTableau s) (B : ℝ) : ℝ :=
  Real.sqrt ((min (Fintype.card κ) (Fintype.card ι) : ℕ) : ℝ) *
    ((∑ i : Fin s, |T_rk.weights i|) +
      ∑ i : Fin s, ∑ j : Fin s, if j.1 < i.1 then |T_rk.matrix i j| else 0) * B

private lemma truncationErrRate_mem_le_uniform [DecidableEq κ] {s r : ℕ} [NeZero s]
    {T_rk : ButcherTableau s} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L : ℝ}
    (hF : HasLipschitzRHS F T_end L) (Y₀ : Matrix ι κ ℝ) (R : ℝ) {h₀ h : ℝ}
    (hh : h ∈ Set.Ioc 0 h₀)
    {d : ℝ} (hd : d ∈ { d : ℝ | ∃ t_k ∈ Set.Icc 0 T_end, ∃ (_hth : t_k + h ≤ T_end)
      (_hnodes : ∀ i, t_k + h * T_rk.nodes i ∈ Set.Icc 0 T_end),
      ∃ X : FactoredState ι κ r, X.toMatrix ∈ Metric.closedBall Y₀ R ∧
        (d = (1 / h) * ‖rkBugAugmentedStep T_rk hr F t_k h X - rkBugStep T_rk hr F t_k h X‖ ∨
        ∃ i : Fin s, i.1 ≠ 0 ∧
          d = (1 / h) *
            ‖rkBugAugmentedStage T_rk hr F t_k h X i - rkBugStages T_rk hr F t_k h X i‖) }) :
    d ≤ uniformTruncationBound (ι := ι) (κ := κ) T_rk
      (localBallRHSBound F T_end L Y₀ (stageRadius T_rk F T_end L h₀ Y₀ R)) := by
  rcases hd with ⟨t_k, _, _, hnodes, X, hX, rfl | ⟨i, hi, rfl⟩⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hX
    set R' := stageRadius T_rk F T_end L h₀ Y₀ R
    have hstages : ∀ j, rkBugStages T_rk hr F t_k h X j ∈ Metric.closedBall Y₀ R' := fun j ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact rkBugStages_mem_closedBall_stageRadius T_rk hr hF hh.1.le hh.2 hnodes Y₀ hX j
    have h4 := truncation_error_final_le hr hF Y₀ R' hh.1.le hnodes X hstages
    have hB_nn := localBallRHSBound_nonneg_of_mem hF (hstages 0)
    rw [one_div, inv_mul_le_iff₀ hh.1]; refine h4.trans ?_
    have hsqrt : Real.sqrt ((min (min (Fintype.card κ) (Fintype.card ι)) (2 * r * s) - r : ℕ) : ℝ) ≤
        Real.sqrt ((min (Fintype.card κ) (Fintype.card ι) : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (min_le_left _ _)))
    have hw : ∑ i : Fin s, |T_rk.weights i| ≤ (∑ i : Fin s, |T_rk.weights i|) +
        ∑ i : Fin s, ∑ j : Fin s, if j.1 < i.1 then |T_rk.matrix i j| else 0 :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun l _ ↦
        Finset.sum_nonneg fun j _ ↦ by by_cases hj : j.1 < l.1 <;> simp [hj])
    have hh0 := hh.1.le
    dsimp only [uniformTruncationBound]; gcongr
  · rw [Metric.mem_closedBall, dist_eq_norm] at hX
    set R' := stageRadius T_rk F T_end L h₀ Y₀ R
    have hstages : ∀ j : Fin s, j.1 < i.1 →
        rkBugStages T_rk hr F t_k h X j ∈ Metric.closedBall Y₀ R' := fun j _ ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact rkBugStages_mem_closedBall_stageRadius T_rk hr hF hh.1.le hh.2 hnodes Y₀ hX j
    have h4 := truncation_error_stage_le hr hF Y₀ R' hh.1.le hnodes X hi hstages
    have hB_nn := localBallRHSBound_nonneg_of_mem hF
      (hstages ⟨0, Fin.pos i⟩ (Nat.pos_of_ne_zero hi))
    rw [one_div, inv_mul_le_iff₀ hh.1]; refine h4.trans ?_
    have hsqrt : Real.sqrt
        ((min (min (Fintype.card κ) (Fintype.card ι)) (2 * r * (i.1 + 1)) - r : ℕ) : ℝ) ≤
        Real.sqrt ((min (Fintype.card κ) (Fintype.card ι) : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (min_le_left _ _)))
    have ha : ∑ j : Fin s, (if j.1 < i.1 then |T_rk.matrix i j| else 0) ≤
        (∑ l : Fin s, |T_rk.weights l|) +
          ∑ l : Fin s, ∑ j : Fin s, if j.1 < l.1 then |T_rk.matrix l j| else 0 :=
      (Finset.single_le_sum
        (f := fun l : Fin s ↦ ∑ j : Fin s, if j.1 < l.1 then |T_rk.matrix l j| else 0)
        (fun l _ ↦ Finset.sum_nonneg fun j _ ↦ by by_cases hj : j.1 < l.1 <;> simp [hj])
        (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have hh0 := hh.1.le
    dsimp only [uniformTruncationBound]; gcongr

private lemma truncationErrRate_bddAbove [DecidableEq κ] {s r : ℕ} [NeZero s]
    {T_rk : ButcherTableau s} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L : ℝ}
    (hF : HasLipschitzRHS F T_end L) (Y₀ : Matrix ι κ ℝ) (R : ℝ) {h : ℝ} (hh : 0 < h) :
    BddAbove { d : ℝ | ∃ t_k ∈ Set.Icc 0 T_end, ∃ (_hth : t_k + h ≤ T_end)
      (_hnodes : ∀ i, t_k + h * T_rk.nodes i ∈ Set.Icc 0 T_end),
      ∃ X : FactoredState ι κ r, X.toMatrix ∈ Metric.closedBall Y₀ R ∧
        (d = (1 / h) * ‖rkBugAugmentedStep T_rk hr F t_k h X - rkBugStep T_rk hr F t_k h X‖ ∨
        ∃ i : Fin s, i.1 ≠ 0 ∧
          d = (1 / h) *
            ‖rkBugAugmentedStage T_rk hr F t_k h X i - rkBugStages T_rk hr F t_k h X i‖) } :=
  ⟨uniformTruncationBound (ι := ι) (κ := κ) T_rk
      (localBallRHSBound F T_end L Y₀ (stageRadius T_rk F T_end L h Y₀ R)),
    fun _ hd ↦ truncationErrRate_mem_le_uniform hr hF Y₀ R ⟨hh, le_rfl⟩ hd⟩

/-- **Uniform upper bound on `γ_r`**: under Assumption 1
(`HasLipschitzRHS`), `γ_r` is bounded independently of `h ∈ (0, h₀]` and `r`. -/
theorem truncationErrRate_le_uniform [DecidableEq κ] {s r : ℕ} [NeZero s]
    {T_rk : ButcherTableau s} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L : ℝ}
    (hF : HasLipschitzRHS F T_end L) (Y₀ : Matrix ι κ ℝ) (R : ℝ) {h₀ h : ℝ}
    (hh₀ : 0 ≤ h₀) (hh : h ∈ Set.Ioc 0 h₀) (hR : 0 ≤ R) :
    truncationErrRate T_rk hr F T_end Y₀ R h ≤
      Real.sqrt ((min (Fintype.card κ) (Fintype.card ι) : ℕ) : ℝ) *
        ((∑ i : Fin s, |T_rk.weights i|) +
          ∑ i : Fin s, ∑ j : Fin s, if j.1 < i.1 then |T_rk.matrix i j| else 0) *
        localBallRHSBound F T_end L Y₀ (stageRadius T_rk F T_end L h₀ Y₀ R) := by
  have hB_nn : 0 ≤ localBallRHSBound F T_end L Y₀ (stageRadius T_rk F T_end L h₀ Y₀ R) :=
    localBallRHSBound_nonneg F hF.pos_L.le Y₀ (stageRadius_nonneg T_rk F hF.pos_L.le hh₀ hR Y₀)
  have hnonneg : 0 ≤ uniformTruncationBound (ι := ι) (κ := κ) T_rk
      (localBallRHSBound F T_end L Y₀ (stageRadius T_rk F T_end L h₀ Y₀ R)) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun l _ ↦
        Finset.sum_nonneg fun j _ ↦ by by_cases hj : j.1 < l.1 <;> simp [hj]))) hB_nn
  exact Real.sSup_le (fun _ hd ↦ truncationErrRate_mem_le_uniform hr hF Y₀ R hh hd) hnonneg

/-- **Final-step truncation error bound**:
`‖Ŷ_{k+1} - Y_{k+1}‖_F ≤ h γ_r` whenever `X.toMatrix ∈ Metric.closedBall Y₀ R`. -/
theorem norm_augmentedStep_sub_step_le [DecidableEq κ] {s r : ℕ} [NeZero s]
    {T_rk : ButcherTableau s} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L : ℝ}
    (hF : HasLipschitzRHS F T_end L) {Y₀ : Matrix ι κ ℝ} {R : ℝ}
    {t_k h : ℝ} (ht_k : t_k ∈ Set.Icc 0 T_end) (hh : 0 < h) (hth : t_k + h ≤ T_end)
    (hnodes : ∀ i, t_k + h * T_rk.nodes i ∈ Set.Icc 0 T_end)
    {X : FactoredState ι κ r} (hX : X.toMatrix ∈ Metric.closedBall Y₀ R) :
    ‖rkBugAugmentedStep T_rk hr F t_k h X - rkBugStep T_rk hr F t_k h X‖ ≤
      h * truncationErrRate T_rk hr F T_end Y₀ R h := by
  have hmem := le_csSup (truncationErrRate_bddAbove hr hF Y₀ R hh)
    ⟨t_k, ht_k, hth, hnodes, X, hX, Or.inl rfl⟩
  calc ‖rkBugAugmentedStep T_rk hr F t_k h X - rkBugStep T_rk hr F t_k h X‖
      = h * ((1 / h) * ‖rkBugAugmentedStep T_rk hr F t_k h X - rkBugStep T_rk hr F t_k h X‖) := by
          field_simp [hh.ne']
    _ ≤ h * truncationErrRate T_rk hr F T_end Y₀ R h := mul_le_mul_of_nonneg_left hmem hh.le

/-- **Stage-level truncation error bound**:
`‖Ŷ_{(i)} - Y_{(i)}‖_F ≤ h γ_r` for every stage `i : Fin s` (`i.1 ≠ 0`) whenever
`X.toMatrix ∈ Metric.closedBall Y₀ R`. -/
theorem norm_augmentedStage_sub_stage_le [DecidableEq κ] {s r : ℕ} [NeZero s]
    {T_rk : ButcherTableau s} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L : ℝ}
    (hF : HasLipschitzRHS F T_end L) {Y₀ : Matrix ι κ ℝ} {R : ℝ}
    {t_k h : ℝ} (ht_k : t_k ∈ Set.Icc 0 T_end) (hh : 0 < h) (hth : t_k + h ≤ T_end)
    (hnodes : ∀ i, t_k + h * T_rk.nodes i ∈ Set.Icc 0 T_end)
    {X : FactoredState ι κ r} (hX : X.toMatrix ∈ Metric.closedBall Y₀ R)
    {i : Fin s} (hi : i.1 ≠ 0) :
    ‖rkBugAugmentedStage T_rk hr F t_k h X i - rkBugStages T_rk hr F t_k h X i‖ ≤
      h * truncationErrRate T_rk hr F T_end Y₀ R h := by
  have hmem := le_csSup (truncationErrRate_bddAbove hr hF Y₀ R hh)
    ⟨t_k, ht_k, hth, hnodes, X, hX, Or.inr ⟨i, hi, rfl⟩⟩
  calc ‖rkBugAugmentedStage T_rk hr F t_k h X i - rkBugStages T_rk hr F t_k h X i‖
      = h * ((1 / h) *
            ‖rkBugAugmentedStage T_rk hr F t_k h X i - rkBugStages T_rk hr F t_k h X i‖) := by
          field_simp [hh.ne']
    _ ≤ h * truncationErrRate T_rk hr F T_end Y₀ R h := mul_le_mul_of_nonneg_left hmem hh.le

/-- Full-rank vanishing: when `r = min(|ι|, |κ|)`, `γ_r = 0`. -/
theorem truncationErrRate_eq_zero_of_min_le [DecidableEq κ] {s r : ℕ}
    (T_rk : ButcherTableau s) (hr : r = min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T_end : ℝ) (Y₀ : Matrix ι κ ℝ) (R h : ℝ) :
    truncationErrRate T_rk hr.le F T_end Y₀ R h = 0 := by
  have hzero : ∀ d ∈ { d : ℝ | ∃ t_k ∈ Set.Icc 0 T_end, ∃ (_hth : t_k + h ≤ T_end)
      (_hnodes : ∀ i, t_k + h * T_rk.nodes i ∈ Set.Icc 0 T_end),
      ∃ X : FactoredState ι κ r, X.toMatrix ∈ Metric.closedBall Y₀ R ∧
        (d = (1 / h) *
            ‖rkBugAugmentedStep T_rk hr.le F t_k h X - rkBugStep T_rk hr.le F t_k h X‖ ∨
        ∃ i : Fin s, i.1 ≠ 0 ∧
          d = (1 / h) *
            ‖rkBugAugmentedStage T_rk hr.le F t_k h X i -
              rkBugStages T_rk hr.le F t_k h X i‖) }, d = 0 := by
    rintro d ⟨t_k, _, _, _, X, _, rfl | ⟨i, hi, rfl⟩⟩
    · rw [rkBugStep_eq_truncatedSVD,
        Matrix.truncatedSVD_eq_self_of_min_le (hr := (min_comm _ _).trans_le hr.ge),
        sub_self, norm_zero, mul_zero]
    · rw [rkBugStages_of_ne_zero T_rk hr.le F t_k h X hi,
        Matrix.truncatedSVD_eq_self_of_min_le (hr := (min_comm _ _).trans_le hr.ge),
        sub_self, norm_zero, mul_zero]
  refine le_antisymm (Real.sSup_le (fun d hd ↦ (hzero d hd).le) le_rfl) ?_
  by_cases hne : { d : ℝ | ∃ t_k ∈ Set.Icc 0 T_end, ∃ (_hth : t_k + h ≤ T_end)
      (_hnodes : ∀ i, t_k + h * T_rk.nodes i ∈ Set.Icc 0 T_end),
      ∃ X : FactoredState ι κ r, X.toMatrix ∈ Metric.closedBall Y₀ R ∧
        (d = (1 / h) *
            ‖rkBugAugmentedStep T_rk hr.le F t_k h X - rkBugStep T_rk hr.le F t_k h X‖ ∨
        ∃ i : Fin s, i.1 ≠ 0 ∧
          d = (1 / h) *
            ‖rkBugAugmentedStage T_rk hr.le F t_k h X i -
              rkBugStages T_rk hr.le F t_k h X i‖) }.Nonempty
  · obtain ⟨d, hd⟩ := hne
    rw [← hzero d hd]
    exact le_csSup ⟨0, fun x hx ↦ (hzero x hx).le⟩ hd
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    unfold truncationErrRate; rw [hne, Real.sSup_empty]

end TruncationError

/-! ### 3. Lemma 4: Stage-Wise Local Approximation Error -/

section StageError

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma galerkin_stage_sub_le [DecidableEq ι] [DecidableEq κ] {s r : ℕ}
    {T_rk : ButcherTableau s} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L : ℝ} (hF : HasLipschitzRHS F T_end L)
    {Y₀ : Matrix ι κ ℝ} {R t_k h : ℝ} (X : FactoredState ι κ r) {i j : Fin s}
    (hj : j.1 < i.1) (ha : T_rk.matrix i j ≠ 0) (htj : t_k + h * T_rk.nodes j ∈ Set.Icc 0 T_end)
    (hstage : rkBugStages T_rk hr F t_k h X j ∈ Metric.ball Y₀ R) :
    let K := rkBugStageKMat T_rk F t_k h X i (fun l _ ↦ rkBugStagesFactored T_rk hr F t_k h X l)
    let Lmat := rkBugStageLMat T_rk F t_k h X i (fun l _ ↦ rkBugStagesFactored T_rk hr F t_k h X l)
    let Fj := F (t_k + h * T_rk.nodes j) (rkBugStages T_rk hr F t_k h X j)
    ‖K.rangeProjector * Fj * Lmat.rangeProjector - Fj‖ ≤ tangentProjErr F T_end Y₀ R r := by
  dsimp only; rw [norm_sub_rev, rkBugStages_def]
  rw [rkBugStages_def] at hstage
  have hL2 := galerkin_proj_error_le_tangent_stage T_rk hr F t_k h X hj ha
  dsimp only at hL2
  rw [rkBugStages_def] at hL2
  set K := rkBugStageKMat T_rk F t_k h X i (fun l _ ↦ rkBugStagesFactored T_rk hr F t_k h X l)
  set Lmat := rkBugStageLMat T_rk F t_k h X i (fun l _ ↦ rkBugStagesFactored T_rk hr F t_k h X l)
  set Fj := F (t_k + h * T_rk.nodes j) (rkBugStagesFactored T_rk hr F t_k h X j).toMatrix
  have hUhat : K.orthoCols * K.orthoColsᵀ * Fj * Lmat.orthoCols * Lmat.orthoColsᵀ =
      K.rangeProjector * Fj * Lmat.rangeProjector := by
    calc K.orthoCols * K.orthoColsᵀ * Fj * Lmat.orthoCols * Lmat.orthoColsᵀ
        = (K.orthoCols * K.orthoColsᵀ) * Fj * (Lmat.orthoCols * Lmat.orthoColsᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = K.rangeProjector * Fj * Lmat.rangeProjector := by
            rw [Matrix.orthoCols_mul_transpose, Matrix.orthoCols_mul_transpose]
  rw [hUhat] at hL2
  exact hL2.trans (norm_sub_factoredTangentProj_le_tangentProjErr_of_mem_ball
    hF htj (rkBugStagesFactored T_rk hr F t_k h X j) hstage)

private lemma stage_error_step_of_stages_ball [DecidableEq ι] [DecidableEq κ] {s r : ℕ} [NeZero s]
    {T_rk : ButcherTableau s} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ : ℝ}
    (hF : HasLipschitzRHS F T_end L) (Y₀ : Matrix ι κ ℝ) (R : ℝ)
    {t_k h : ℝ} (ht_k : t_k ∈ Set.Icc 0 T_end) (hh : h ∈ Set.Ioc 0 h₀) (hth : t_k + h ≤ T_end)
    (hnodes_in : ∀ j : Fin s, t_k + h * T_rk.nodes j ∈ Set.Icc 0 T_end)
    (X : FactoredState ι κ r) (hX : X.toMatrix ∈ Metric.closedBall Y₀ R)
    (hstages : ∀ j : Fin s, rkBugStages T_rk hr F t_k h X j ∈ Metric.ball Y₀ R)
    {n : ℕ} (hn : n < s) (hn0 : n ≠ 0) (C_prev : ∀ j : Fin s, j.1 < n → ℝ)
    (hC_prev_pos : ∀ j : Fin s, ∀ hj : j.1 < n, 0 < C_prev j hj)
    (hC_prev_bound : ∀ j : Fin s, ∀ hj : j.1 < n,
      ‖rkBugStages T_rk hr F t_k h X j - T_rk.explicitStagesNonauto F t_k h X.toMatrix j‖ ≤
        C_prev j hj * h * (tangentProjErr F T_end Y₀ R r +
          truncationErrRate T_rk hr F T_end Y₀ R h)) :
    let i_fin : Fin s := ⟨n, hn⟩
    let C_A : ℝ := ∑ j : Fin s, if j.1 < n then |T_rk.matrix i_fin j| else 0
    let C_Lsum : ℝ := ∑ j : Fin s,
      if hj : j.1 < n then |T_rk.matrix i_fin j| * L * C_prev j hj else 0
    ‖rkBugStages T_rk hr F t_k h X i_fin - T_rk.explicitStagesNonauto F t_k h X.toMatrix i_fin‖ ≤
      (C_A + C_Lsum * h₀ + 1) * h *
        (tangentProjErr F T_end Y₀ R r + truncationErrRate T_rk hr F T_end Y₀ R h) := by
  dsimp only
  let i_fin : Fin s := ⟨n, hn⟩
  let ε_r := tangentProjErr F T_end Y₀ R r
  let γ_r := truncationErrRate T_rk hr F T_end Y₀ R h
  let C_A : ℝ := ∑ j : Fin s, if j.1 < n then |T_rk.matrix i_fin j| else 0
  let C_Lsum : ℝ := ∑ j : Fin s,
    if hj : j.1 < n then |T_rk.matrix i_fin j| * L * C_prev j hj else 0
  have hε : 0 ≤ ε_r := tangentProjErr_nonneg F T_end Y₀ R r
  have hγ : 0 ≤ γ_r := truncationErrRate_nonneg T_rk hr F T_end Y₀ R hh.1
  have h1 : ‖rkBugStages T_rk hr F t_k h X i_fin - rkBugAugmentedStage T_rk hr F t_k h X i_fin‖ ≤
      h * γ_r := by
    rw [norm_sub_rev]
    exact norm_augmentedStage_sub_stage_le hr hF ht_k hh.1 hth hnodes_in hX hn0
  set K := rkBugStageKMat T_rk F t_k h X i_fin (fun l _ ↦ rkBugStagesFactored T_rk hr F t_k h X l)
  set Lmat :=
    rkBugStageLMat T_rk F t_k h X i_fin (fun l _ ↦ rkBugStagesFactored T_rk hr F t_k h X l)
  have hY := rangeProjector_mul_toMatrix_mul_rangeProjector_eq X
    (range_U_le_rkBugStageKMat T_rk hr F t_k h X i_fin)
    (range_V_le_rkBugStageLMat T_rk hr F t_k h X i_fin)
  have hdiff : rkBugAugmentedStage T_rk hr F t_k h X i_fin -
      T_rk.explicitStagesNonauto F t_k h X.toMatrix i_fin =
      h • ∑ j : Fin s, if j.1 < n then T_rk.matrix i_fin j •
        (K.rangeProjector * F (t_k + h * T_rk.nodes j) (rkBugStages T_rk hr F t_k h X j) *
            Lmat.rangeProjector -
          F (t_k + h * T_rk.nodes j) (T_rk.explicitStagesNonauto F t_k h X.toMatrix j))
      else 0 := by
    rw [rkBugAugmentedStage_eq_rangeProjector T_rk hr F t_k h X hn0,
      T_rk.explicitStagesNonauto_apply]
    simp only [Matrix.mul_add, Matrix.add_mul, hY, add_sub_add_left_eq_sub, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · dsimp only [K, Lmat]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    · simp
  have hterm : ∀ j : Fin s, ‖if j.1 < n then T_rk.matrix i_fin j •
        (K.rangeProjector * F (t_k + h * T_rk.nodes j) (rkBugStages T_rk hr F t_k h X j) *
            Lmat.rangeProjector -
          F (t_k + h * T_rk.nodes j) (T_rk.explicitStagesNonauto F t_k h X.toMatrix j)) else 0‖ ≤
      (if j.1 < n then |T_rk.matrix i_fin j| else 0) * ε_r +
        (if hj : j.1 < n then |T_rk.matrix i_fin j| * L * C_prev j hj else 0) *
          h * (ε_r + γ_r) := fun j ↦ by
    by_cases hj : j.1 < n
    · simp only [hj, ↓reduceDIte, ↓reduceIte, norm_smul, Real.norm_eq_abs]
      by_cases ha : T_rk.matrix i_fin j = 0
      · simp [ha]
      · have hgal := galerkin_stage_sub_le hr hF X hj ha (hnodes_in j) (hstages j)
        have hlip : ‖F (t_k + h * T_rk.nodes j) (rkBugStages T_rk hr F t_k h X j) -
            F (t_k + h * T_rk.nodes j) (T_rk.explicitStagesNonauto F t_k h X.toMatrix j)‖ ≤
            L * (C_prev j hj * h * (ε_r + γ_r)) :=
          (hF.lipschitz (hnodes_in j) _ _).trans
            (mul_le_mul_of_nonneg_left (hC_prev_bound j hj) hF.pos_L.le)
        have hsplit := (norm_sub_le_norm_sub_add_norm_sub _
          (F (t_k + h * T_rk.nodes j) (rkBugStages T_rk hr F t_k h X j)) _).trans
          (add_le_add hgal hlip)
        exact (mul_le_mul_of_nonneg_left hsplit (abs_nonneg _)).trans_eq (by ring)
    · simp [hj]
  have h2 : ‖rkBugAugmentedStage T_rk hr F t_k h X i_fin -
      T_rk.explicitStagesNonauto F t_k h X.toMatrix i_fin‖ ≤
      h * (C_A * ε_r + C_Lsum * h * (ε_r + γ_r)) := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hh.1.le]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_)) hh.1.le
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  have hCL_nn : 0 ≤ C_Lsum := Finset.sum_nonneg fun j _ ↦ by
    split_ifs with hj
    · exact mul_nonneg (mul_nonneg (abs_nonneg _) hF.pos_L.le) (hC_prev_pos j hj).le
    · exact le_rfl
  have hCA_nn : 0 ≤ C_A := Finset.sum_nonneg fun j _ ↦ by by_cases hj : j.1 < n <;> simp [hj]
  have hsum_nn : 0 ≤ ε_r + γ_r := add_nonneg hε hγ
  have htri := norm_sub_le_norm_sub_add_norm_sub (rkBugStages T_rk hr F t_k h X i_fin)
    (rkBugAugmentedStage T_rk hr F t_k h X i_fin)
    (T_rk.explicitStagesNonauto F t_k h X.toMatrix i_fin)
  have hh1 : 0 ≤ h := hh.1.le
  calc ‖rkBugStages T_rk hr F t_k h X i_fin - T_rk.explicitStagesNonauto F t_k h X.toMatrix i_fin‖
      ≤ h * γ_r + h * (C_A * ε_r + C_Lsum * h * (ε_r + γ_r)) := htri.trans (add_le_add h1 h2)
    _ ≤ h * (ε_r + γ_r) + h * (C_A * (ε_r + γ_r) + C_Lsum * h₀ * (ε_r + γ_r)) := by
        have hle1 : γ_r ≤ ε_r + γ_r := le_add_of_nonneg_left hε
        have hle2 : ε_r ≤ ε_r + γ_r := le_add_of_nonneg_right hγ
        have hle3 : h ≤ h₀ := hh.2
        gcongr
    _ = (C_A + C_Lsum * h₀ + 1) * h * (ε_r + γ_r) := by ring

/-- **Lemma 4 (`\label{theo:L3}`, localized ball version, `main.tex:922-991`)**: starting from
`Z_k = Y_k = X.toMatrix ∈ closedBall Y₀ R` with all RK–BUG stages inside `Metric.ball Y₀ R`, the
local stage approximation error satisfies `‖Y_{(i)} - Z_{(i)}‖_F ≤ C_i h (ε_r + γ_r)`. -/
theorem stage_error_le_of_stages_ball [DecidableEq ι] [DecidableEq κ] {s : ℕ} [NeZero s]
    {T_rk : ButcherTableau s} (hnodes : ∀ i, T_rk.nodes i ∈ Set.Icc 0 1)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hh₀ : 0 < h₀) (i : Fin s) :
    ∃ C_i > 0, ∀ {r : ℕ} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
      (Y₀ : Matrix ι κ ℝ) (R : ℝ) {t_k h : ℝ},
      t_k ∈ Set.Icc 0 T_end → h ∈ Set.Ioc 0 h₀ → t_k + h ≤ T_end →
      ∀ (X : FactoredState ι κ r), X.toMatrix ∈ Metric.closedBall Y₀ R →
        (∀ j : Fin s, rkBugStages T_rk hr F t_k h X j ∈ Metric.ball Y₀ R) →
        ‖rkBugStages T_rk hr F t_k h X i - T_rk.explicitStagesNonauto F t_k h X.toMatrix i‖ ≤
          C_i * h * (tangentProjErr F T_end Y₀ R r + truncationErrRate T_rk hr F T_end Y₀ R h) := by
  rcases i with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; refine ⟨1, zero_lt_one, fun {r} hr Y₀ R {t_k h} _ hh _ X _ _ ↦ ?_⟩
      change ‖rkBugStages T_rk hr F t_k h X 0 - T_rk.explicitStagesNonauto F t_k h X.toMatrix 0‖ ≤ _
      rw [rkBugStages_zero, T_rk.explicitStagesNonauto_zero, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one hh.1.le)
        (add_nonneg (tangentProjErr_nonneg F T_end Y₀ R r)
          (truncationErrRate_nonneg T_rk hr F T_end Y₀ R hh.1))
    · choose C_prev hC_prev_pos hC_prev_bound using fun (j : Fin s) (hj : j.1 < n) ↦ ih j.1 hj j.2
      let i_fin : Fin s := ⟨n, hn⟩
      let C_A : ℝ := ∑ j : Fin s, if j.1 < n then |T_rk.matrix i_fin j| else 0
      let C_Lsum : ℝ := ∑ j : Fin s,
        if hj : j.1 < n then |T_rk.matrix i_fin j| * L * C_prev j hj else 0
      refine ⟨C_A + C_Lsum * h₀ + 1, ?_, fun {r} hr Y₀ R {t_k h} ht_k hh hth X hX hstages ↦ ?_⟩
      · have hCA_nn : 0 ≤ C_A :=
          Finset.sum_nonneg fun j _ ↦ by by_cases hj : j.1 < n <;> simp [hj]
        have hCL_nn : 0 ≤ C_Lsum := Finset.sum_nonneg fun j _ ↦ by
          split_ifs with hj
          · exact mul_nonneg (mul_nonneg (abs_nonneg _) hF.pos_L.le) (hC_prev_pos j hj).le
          · exact le_rfl
        linarith [mul_nonneg hCL_nn hh₀.le]
      · have hnodes_in : ∀ j : Fin s, t_k + h * T_rk.nodes j ∈ Set.Icc 0 T_end := fun j ↦
          ⟨by nlinarith [ht_k.1, hh.1, (hnodes j).1], by nlinarith [hth, hh.1, (hnodes j).2]⟩
        exact stage_error_step_of_stages_ball hr hF Y₀ R ht_k hh hth hnodes_in X hX hstages hn
          hn0 C_prev hC_prev_pos
          (fun j hj ↦ hC_prev_bound j hj hr Y₀ R ht_k hh hth X hX hstages)

/-- **Lemma 4 (`\label{theo:L3}`, `main.tex:922-991`)**: starting from
`X.toMatrix ∈ Metric.closedBall Y₀ R₀`, the stage approximation error satisfies
`‖Y_{(i)} - Z_{(i)}‖_F ≤ C_i h (ε_r + γ_r)` on `Metric.closedBall Y₀ R` with
`R = stageRadius T_rk F T_end L h₀ Y₀ R₀ + 1`. -/
theorem stage_error_le [DecidableEq ι] [DecidableEq κ] {s : ℕ} [NeZero s]
    {T_rk : ButcherTableau s} (hnodes : ∀ i, T_rk.nodes i ∈ Set.Icc 0 1)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hh₀ : 0 < h₀) (i : Fin s) :
    ∃ C_i > 0, ∀ {r : ℕ} (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
      (Y₀ : Matrix ι κ ℝ) (R₀ : ℝ) {t_k h : ℝ},
      t_k ∈ Set.Icc 0 T_end → h ∈ Set.Ioc 0 h₀ → t_k + h ≤ T_end →
      ∀ (X : FactoredState ι κ r), X.toMatrix ∈ Metric.closedBall Y₀ R₀ →
        let R := stageRadius T_rk F T_end L h₀ Y₀ R₀ + 1
        ‖rkBugStages T_rk hr F t_k h X i - T_rk.explicitStagesNonauto F t_k h X.toMatrix i‖ ≤
          C_i * h * (tangentProjErr F T_end Y₀ R r + truncationErrRate T_rk hr F T_end Y₀ R h) := by
  obtain ⟨C_i, hC_pos, hC⟩ := stage_error_le_of_stages_ball hnodes hF hh₀ i
  refine ⟨C_i, hC_pos, fun {r} hr Y₀ R₀ {t_k h} ht_k hh hth X hX ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hX
  have hR₀ : 0 ≤ R₀ := (norm_nonneg _).trans hX
  let R : ℝ := stageRadius T_rk F T_end L h₀ Y₀ R₀ + 1
  have hX_R : X.toMatrix ∈ Metric.closedBall Y₀ R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hle := le_stageRadius (T_end := T_end) T_rk F hF.pos_L.le hh₀.le hR₀ Y₀
    linarith
  have hnodes_in : ∀ j : Fin s, t_k + h * T_rk.nodes j ∈ Set.Icc 0 T_end := fun j ↦
    ⟨by nlinarith [ht_k.1, hh.1, (hnodes j).1], by nlinarith [hth, hh.1, (hnodes j).2]⟩
  have hstages : ∀ j : Fin s, rkBugStages T_rk hr F t_k h X j ∈ Metric.ball Y₀ R := fun j ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hj := rkBugStages_mem_closedBall_stageRadius T_rk hr hF hh.1.le hh.2 hnodes_in Y₀ hX j
    linarith
  exact hC hr Y₀ R ht_k hh hth X hX_R hstages

end StageError

end Papers.arxiv_2502_07040
