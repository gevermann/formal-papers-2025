module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mordechay Buzaglo, Nicolò Pollini,
   "First-order equivalent static loads for dynamic response structural optimization",
   arXiv:2508.07222v1, https://arxiv.org/abs/2508.07222v1, DOI:
   https://doi.org/10.1016/j.compstruc.2025.108071. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07222.TwoBar

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Two-Bar Analytical KKT Separation and Dynamic Non-Convexity

Formalization under standard Lean axioms of the analytical separation between ESL and F-ESL
and the non-convexity of the reduced dynamic compliance objective on both the single-step window
($s_t = n_t = 1$) and the Section 5.1 time window ($s_t = 1000$, $n_t = 1010$, $\Delta t = 0.2$,
$t \in [200, 202]$) from Mordechay Buzaglo and Nicolò Pollini, *First-order equivalent static
loads for dynamic response structural optimization* (`arXiv:2508.07222v1`,
`manuscript.tex`).

## Main declarations

- **Single-step separation & non-convexity (`s_t = 1, n_t = 1`)**:
  `Papers.arxiv_2508_07222.twoBarNewmarkDispl_one`,
  `Papers.arxiv_2508_07222.twoBarDynProgram_obj_one_one`,
  `Papers.arxiv_2508_07222.twoBarDynProgram_one_one_strictMin_optDesign`,
  `Papers.arxiv_2508_07222.isMinOn_twoBarDynProgram_one_one_optDesign`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_twoBarEquivStaticLoad_one_optDesign_zero_pos`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_twoBarEquivStaticLoad_one_optDesign_one_neg`,
  `Papers.arxiv_2508_07222.fderiv_twoBarEquivStaticLoad_one_optDesign_ne_zero`,
  `Papers.arxiv_2508_07222.existsUnique_twoBarFeslKKT_one_one_optDesign`,
  `Papers.arxiv_2508_07222.isMinOn_twoBarFeslProgram_one_one_optDesign`,
  `Papers.arxiv_2508_07222.existsUnique_twoBarDynKKT_one_one_optDesign`,
  `Papers.arxiv_2508_07222.not_exists_kkt_twoBarEslProgram_one_one_optDesign`,
  `Papers.arxiv_2508_07222.not_exists_kkt_twoBarDynProgram_one_one_eslDesign`,
  `Papers.arxiv_2508_07222.not_convexOn_twoBarDynProgram_one_one`.
- **Multi-step window separation, ESL collapse & non-convexity (`s_t = 1000, n_t = 1010`)**:
  `Papers.arxiv_2508_07222.twoBarRecDp`,
  `Papers.arxiv_2508_07222.twoBarRecDp_def`,
  `Papers.arxiv_2508_07222.twoBarRecD0`,
  `Papers.arxiv_2508_07222.twoBarRecD0_def`,
  `Papers.arxiv_2508_07222.twoBarRecDm`,
  `Papers.arxiv_2508_07222.twoBarRecDm_def`,
  `Papers.arxiv_2508_07222.twoBarNewmarkDispl_threeTerm`,
  `Papers.arxiv_2508_07222.sin_pi_div_ten`,
  `Papers.arxiv_2508_07222.sum_fin11_trig_sq`,
  `Papers.arxiv_2508_07222.exists_twoBarNewmarkDispl_ne_zero_window1000_initDesign`,
  `Papers.arxiv_2508_07222.exists_twoBarNewmarkDispl_ne_zero_window1000_optDesign`,
  `Papers.arxiv_2508_07222.exists_twoBarNewmarkDispl_ne_zero_window1000_eslDesign`,
  `Papers.arxiv_2508_07222.twoBarEsl_outerIterSeq_collapse_window1000`,
  `Papers.arxiv_2508_07222.twoBarEsl_outerIterSeq_collapse_init_window1000`,
  `Papers.arxiv_2508_07222.twoBarEslStep_outerIterSeq_collapse_init_window1000`,
  `Papers.arxiv_2508_07222.not_exists_kkt_twoBarEslProgram_1000_1010_optDesign`,
  `Papers.arxiv_2508_07222.twoBarDynProgram_1000_1010_opt_lt_esl`,
  `Papers.arxiv_2508_07222.not_convexOn_twoBarDynProgram_1000_1010`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2508.07222v1`):

- `\label{subsec:studycasedes}`, `\label{tab:resultstable_example1}`:
  all single-step and multi-step ($t \in [200, 202]$) KKT separation, ESL collapse,
  nonvanishing load sensitivity, and dynamic non-convexity theorems.

## Formalization notes

In Section 5.1 (`\label{subsec:studycasedes}`, line 482 of `arXiv:2508.07222v1`), the text states
that both the dynamic response optimization problem and its static sub-problems are convex. While
the ESL and F-ESL static sub-problems $(\mathcal{P}^1_{S,W})$ are convex on the feasible polygon
(proved in `TwoBar`), the reduced dynamic compliance objective of $(\mathcal{P}^1_D)$ is
non-convex on the feasible polygon, established here both for $s_t = n_t = 1$
(`not_convexOn_twoBarDynProgram_one_one`) and on the Section 5.1 time window $s_t = 1000$,
$n_t = 1010$ at $\Delta t = 0.2$ (`not_convexOn_twoBarDynProgram_1000_1010`).
-/

public section

namespace Papers.arxiv_2508_07222

open Optimization Filter Matrix Set
open scoped Topology BigOperators ContDiff

noncomputable section

private lemma contDiff_twoBarCoord' (i : Fin 2) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma hasFDerivAt_twoBarAffine' (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * y 0 + b * y 1 + c)
      (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_mul a |>.add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).const_mul b)).add_const c

private lemma sin_pi_div_ten_pos : 0 < Real.sin (Real.pi / 10) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-! ### 1. Analytical Separation and Non-Convexity on Single-Step Window ($s_t = 1, n_t = 1$) -/

section SingleStepSeparation

private lemma sum_twoBarWindow_one_one (F : ℕ → ℝ) :
    ∑ k : TwoBarWindow 1 1, F k.1.1 = F 1 := by
  refine Finset.sum_eq_single (⟨⟨1, by omega⟩, le_rfl⟩ : TwoBarWindow 1 1) ?_ ?_
  · rintro ⟨⟨m, hm1⟩, hm2⟩ _ hne
    have hmeq : m = 1 := by dsimp at hm2; omega
    subst hmeq; exact absurd rfl hne
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Closed-form step-1 displacement of `twoBarNewmarkDispl twoBarDt 1 x 0` for `0 < x 0` and
`0 < x 1`. -/
theorem twoBarNewmarkDispl_one {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    twoBarNewmarkDispl twoBarDt 1 x 0 =
      Real.sin (Real.pi / 10) / (51 * x 0 + (227 / 3) * x 1 + 1) := by
  have hstep : newmarkRollout (averageAccelerationScheme twoBarDt) twoBarMassMat
      (fun _ ↦ twoBarDampingMat) twoBarStiffnessMat (fun m _ ↦ twoBarLoad twoBarDt m) 0 1 x =
      newmarkStep (averageAccelerationScheme twoBarDt) twoBarMassMat (fun _ ↦ twoBarDampingMat)
        twoBarStiffnessMat (fun _ ↦ twoBarLoad twoBarDt 1) x (0, 0, 0) := by
    rw [newmarkRollout_succ, newmarkRollout_zero]; rfl
  rw [newmarkStep_def] at hstep
  rw [twoBarNewmarkDispl_def, newmarkDispl_def]
  dsimp only
  rw [hstep]; dsimp only
  simp only [GeneralizedAlphaScheme.displPred_apply, GeneralizedAlphaScheme.velPred_apply,
    smul_zero, add_zero, Matrix.mulVec_zero, sub_zero, GeneralizedAlphaScheme.displUpdate_apply]
  have hadm := GeneralizedAlphaScheme.isAdmissible_averageAccelerationScheme twoBarDt_pos
  have hAeff_pos := (averageAccelerationScheme twoBarDt).posDef_accelEffectiveMatrix hadm
    (posDef_twoBarMassMat hx₀ hx₁) posDef_twoBarDampingMat.posSemidef
    (posDef_twoBarStiffnessMat hx₀ hx₁).posSemidef
  have hAeff_val : (averageAccelerationScheme twoBarDt).accelEffectiveMatrix
      (twoBarMassMat x) twoBarDampingMat (twoBarStiffnessMat x) 0 0 =
      (51 * x 0 + (227 / 3) * x 1 + 1) / 100 := by
    rw [GeneralizedAlphaScheme.accelEffectiveMatrix_apply, averageAccelerationScheme_alphaM,
      averageAccelerationScheme_alphaF, averageAccelerationScheme_gamma,
      averageAccelerationScheme_beta, averageAccelerationScheme_dt, twoBarDt_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, twoBarMassMat_apply,
      twoBarDampingMat_apply, twoBarStiffnessMat_apply, twoBarMass_def, twoBarDamping_def,
      twoBarStiffness_def]; ring
  have hden_pos : 0 < 51 * x 0 + (227 / 3) * x 1 + 1 := by positivity
  have hmul := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0)
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hAeff_pos.isUnit))
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, hAeff_val] at hmul
  have hinv : ((averageAccelerationScheme twoBarDt).accelEffectiveMatrix
      (twoBarMassMat x) twoBarDampingMat (twoBarStiffnessMat x))⁻¹ 0 0 =
      100 / (51 * x 0 + (227 / 3) * x 1 + 1) := by
    field_simp [hden_pos.ne'] at hmul ⊢; linarith
  have hload : twoBarLoad twoBarDt 1 0 = Real.sin (Real.pi / 10) := by
    rw [twoBarLoad_apply, twoBarLoadAmp_def, twoBarFreq_def, twoBarDt_def]
    simp only [Nat.cast_one, one_mul]; congr 1; ring
  have hvec : (((averageAccelerationScheme twoBarDt).accelEffectiveMatrix
      (twoBarMassMat x) twoBarDampingMat (twoBarStiffnessMat x))⁻¹ *ᵥ twoBarLoad twoBarDt 1) 0 =
      100 * Real.sin (Real.pi / 10) / (51 * x 0 + (227 / 3) * x 1 + 1) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one]; rw [hinv, hload]; ring
  simp only [zero_add, Pi.smul_apply, smul_eq_mul]
  rw [hvec, averageAccelerationScheme_beta, averageAccelerationScheme_dt, twoBarDt_def]
  field_simp [hden_pos.ne']; ring

/-- Closed-form objective `(twoBarDynProgram twoBarDt 1 1).obj x` for `0 < x 0` and `0 < x 1`. -/
theorem twoBarDynProgram_obj_one_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    (twoBarDynProgram twoBarDt 1 1).obj x =
      (Real.sin (Real.pi / 10) ^ 2 / 5) *
        (twoBarStiffness x / (51 * x 0 + (227 / 3) * x 1 + 1) ^ 2) := by
  rw [twoBarDynProgram_def, dynResponseProgram_def, responseProgram_obj, twoBarComplianceObj_def]
  rw [sum_twoBarWindow_one_one
    (fun m ↦ twoBarStiffness x * (twoBarNewmarkDispl twoBarDt m x 0) ^ 2)]
  rw [twoBarNewmarkDispl_one hx₀ hx₁, twoBarDt_def]
  have hden_ne : 51 * x 0 + (227 / 3) * x 1 + 1 ≠ 0 := by positivity
  field_simp [hden_ne]

/-- Strict unique global optimality of `twoBarOptDesign = (0.1, 0.6)` for
`(twoBarDynProgram twoBarDt 1 1).obj` on `twoBarFeasibleSet`. -/
theorem twoBarDynProgram_one_one_strictMin_optDesign :
    ∀ x ∈ twoBarFeasibleSet, x ≠ twoBarOptDesign →
      (twoBarDynProgram twoBarDt 1 1).obj twoBarOptDesign <
        (twoBarDynProgram twoBarDt 1 1).obj x := by
  have hopt_val : (twoBarDynProgram twoBarDt 1 1).obj twoBarOptDesign =
      (Real.sin (Real.pi / 10) ^ 2 / 5) * (2 / 10609) := by
    rw [twoBarDynProgram_obj_one_one (by simp) (by simp), twoBarStiffness_def]; simp; norm_num
  have hS_pos : 0 < Real.sin (Real.pi / 10) ^ 2 / 5 :=
    div_pos (sq_pos_of_pos sin_pi_div_ten_pos) (by norm_num)
  intro x hx hne
  have hxpos := twoBarFeasibleSet_pos_coords hx
  rw [twoBarDynProgram_obj_one_one hxpos.1 hxpos.2, hopt_val]
  refine mul_lt_mul_of_pos_left ?_ hS_pos
  have hD_pos : 0 < 51 * x 0 + (227 / 3) * x 1 + 1 := by linarith [hxpos.1, hxpos.2]
  rw [div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos hD_pos)]
  rw [mem_twoBarFeasibleSet_iff, twoBarVolumeCon_eq] at hx
  let w₁ : ℝ := 2 * (x 1 - 1 / 10)
  let w₂ : ℝ := -(4 / 3) * (x 0 + (3 / 2) * x 1 - 1)
  let w₃ : ℝ := (4 / 3) * (x 0 - 1 / 10)
  have hx0_ge : 1 / 10 ≤ x 0 := by simpa [twoBarXMin_def] using (hx.2 0).1
  have hx1_ge : 1 / 10 ≤ x 1 := by simpa [twoBarXMin_def] using (hx.2 1).1
  have hw₁ : 0 ≤ w₁ := by dsimp only [w₁]; linarith
  have hw₂ : 0 ≤ w₂ := by dsimp only [w₂]; linarith [hx.1]
  have hw₃ : 0 ≤ w₃ := by dsimp only [w₃]; linarith
  have hid : 10609 * twoBarStiffness x - 2 * (51 * x 0 + (227 / 3) * x 1 + 1) ^ 2 =
      (25103 / 18) * w₂ + (312065 / 72) * w₃ +
        2 * (w₁ * w₂ * (103 / 2 - 41 / 3) ^ 2 + w₁ * w₃ * (103 / 2 - 623 / 12) ^ 2 +
          w₂ * w₃ * (41 / 3 - 623 / 12) ^ 2) := by
    rw [twoBarStiffness_def]; dsimp only [w₁, w₂, w₃]; ring
  have hw_pos : 0 < w₂ ∨ 0 < w₃ := by
    by_contra hnot; push Not at hnot
    have hw₂0 : w₂ = 0 := le_antisymm hnot.1 hw₂
    have hw₃0 : w₃ = 0 := le_antisymm hnot.2 hw₃
    have hx0_eq : x 0 = 1 / 10 := by dsimp only [w₃] at hw₃0; linarith
    have hx1_eq : x 1 = 3 / 5 := by dsimp only [w₂] at hw₂0; linarith
    exact hne (by ext i; fin_cases i <;> simp [hx0_eq, hx1_eq])
  have hstrict : 0 < 10609 * twoBarStiffness x - 2 * (51 * x 0 + (227 / 3) * x 1 + 1) ^ 2 := by
    rw [hid]
    have hquad : 0 ≤ 2 * (w₁ * w₂ * (103 / 2 - 41 / 3) ^ 2 +
        w₁ * w₃ * (103 / 2 - 623 / 12) ^ 2 + w₂ * w₃ * (41 / 3 - 623 / 12) ^ 2) := by positivity
    rcases hw_pos with hw₂p | hw₃p <;> nlinarith
  linarith

/-- Global optimality of `twoBarOptDesign = (0.1, 0.6)` for `(twoBarDynProgram twoBarDt 1 1).obj`
on `twoBarFeasibleSet`. -/
theorem isMinOn_twoBarDynProgram_one_one_optDesign :
    IsMinOn (twoBarDynProgram twoBarDt 1 1).obj twoBarFeasibleSet twoBarOptDesign := by
  intro x hx; by_cases hxe : x = twoBarOptDesign
  · rw [hxe]; exact le_rfl
  · exact (twoBarDynProgram_one_one_strictMin_optDesign x hx hxe).le

private lemma hasFDerivAt_twoBarLinearDiv {num den : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f' g' : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hnum : HasFDerivAt num f' x) (hden : HasFDerivAt den g' x) (hd0 : den x ≠ 0) :
    HasFDerivAt (fun y ↦ num y / den y)
      (((den x)⁻¹ • f') - ((num x / (den x) ^ 2) • g')) x := by
  have hinv : HasFDerivAt (fun y ↦ (den y)⁻¹) (-((den x) ^ 2)⁻¹ • g') x :=
    (hasDerivAt_inv hd0).comp_hasFDerivAt x hden
  rw [show (fun y ↦ num y / den y) = fun y ↦ num y * (den y)⁻¹ from
    funext fun y ↦ div_eq_mul_inv _ _]
  convert hnum.mul hinv using 1; ext v; simp [smul_eq_mul]; ring

private lemma fderiv_twoBarEquivStaticLoad_one_at {x : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    ∀ v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (equivStaticLoad twoBarStiffnessMat (twoBarNewmarkDispl twoBarDt 1)) x v 0 =
        Real.sin (Real.pi / 10) *
          ((v 0 + (2 / 3) * v 1) * (51 * x 0 + (227 / 3) * x 1 + 1) -
            (x 0 + (2 / 3) * x 1) * (51 * v 0 + (227 / 3) * v 1)) /
          (51 * x 0 + (227 / 3) * x 1 + 1) ^ 2 := by
  have hevt_pos : ∀ᶠ y in 𝓝 x, 0 < y 0 ∧ 0 < y 1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.eventually
      (Ioi_mem_nhds hx₀)).and
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.eventually
        (Ioi_mem_nhds hx₁))
  have hevt_eq :
      (fun y ↦ equivStaticLoad twoBarStiffnessMat (twoBarNewmarkDispl twoBarDt 1) y 0) =ᶠ[𝓝 x]
      fun y ↦ Real.sin (Real.pi / 10) *
        ((1 * y 0 + (2 / 3) * y 1 + 0) / (51 * y 0 + (227 / 3) * y 1 + 1)) := by
    filter_upwards [hevt_pos] with y hy
    rw [equivStaticLoad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      twoBarStiffnessMat_apply, twoBarStiffness_def, twoBarNewmarkDispl_one hy.1 hy.2]
    ring
  have hD_ne : 51 * x 0 + (227 / 3) * x 1 + 1 ≠ 0 := by positivity
  have hq := (hasFDerivAt_twoBarLinearDiv (hasFDerivAt_twoBarAffine' 1 (2 / 3) 0 x)
    (hasFDerivAt_twoBarAffine' 51 (227 / 3) 1 x) hD_ne).const_mul (Real.sin (Real.pi / 10))
  have hesl_diff : DifferentiableAt ℝ
      (equivStaticLoad twoBarStiffnessMat (twoBarNewmarkDispl twoBarDt 1)) x := by
    rw [equivStaticLoad_def]
    exact differentiableAt_mulVec
      ((isMatrixContDiffAt_twoBarStiffnessMat x).isMatrixDifferentiableAt (by simp))
      (differentiableAt_twoBarNewmarkDispl twoBarDt_pos 1 hx₀ hx₁)
  intro v
  have hf_entry : fderiv ℝ
      (fun y ↦ equivStaticLoad twoBarStiffnessMat (twoBarNewmarkDispl twoBarDt 1) y 0) x v =
      fderiv ℝ (equivStaticLoad twoBarStiffnessMat (twoBarNewmarkDispl twoBarDt 1)) x v 0 := by
    rw [fderiv_apply hesl_diff 0]; rfl
  rw [← hf_entry, hevt_eq.fderiv_eq, hq.fderiv]
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]
  field_simp [hD_ne]; ring

/-- Nonvanishing $x_1$-partial derivative of the equivalent static load at `twoBarOptDesign`. -/
theorem vecPartialDeriv_twoBarEquivStaticLoad_one_optDesign_zero_pos :
    0 < vecPartialDeriv (equivStaticLoad twoBarStiffnessMat (twoBarNewmarkDispl twoBarDt 1))
      twoBarOptDesign 0 0 := by
  rw [vecPartialDeriv_apply, fderiv_twoBarEquivStaticLoad_one_at (by simp) (by simp)]
  have hsin := sin_pi_div_ten_pos
  have h0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
  have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
  rw [h0, h1, twoBarOptDesign_apply_zero, twoBarOptDesign_apply_one]; norm_num; positivity

/-- Nonvanishing $x_2$-partial derivative of the equivalent static load at `twoBarOptDesign`. -/
theorem vecPartialDeriv_twoBarEquivStaticLoad_one_optDesign_one_neg :
    vecPartialDeriv (equivStaticLoad twoBarStiffnessMat (twoBarNewmarkDispl twoBarDt 1))
      twoBarOptDesign 1 0 < 0 := by
  rw [vecPartialDeriv_apply, fderiv_twoBarEquivStaticLoad_one_at (by simp) (by simp)]
  have hsin := sin_pi_div_ten_pos
  have h0 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
  have h1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
  rw [h0, h1, twoBarOptDesign_apply_zero, twoBarOptDesign_apply_one]; norm_num; linarith

/-- Nonvanishing gradient $\nabla \mathbf{f}_1^{\mathrm{eq}}(\mathbf{x}^*_{\mathrm{opt}}) \neq 0$
at `twoBarOptDesign` (Section 3 line 331 & Section 5.1 line 595). -/
theorem fderiv_twoBarEquivStaticLoad_one_optDesign_ne_zero :
    fderiv ℝ (equivStaticLoad twoBarStiffnessMat (twoBarNewmarkDispl twoBarDt 1))
      twoBarOptDesign ≠ 0 := by
  intro h0; have hpos := vecPartialDeriv_twoBarEquivStaticLoad_one_optDesign_zero_pos
  rw [vecPartialDeriv_apply, h0] at hpos; simp at hpos

/-- **F-ESL optimality recognition on the 1-step window**. -/
theorem existsUnique_twoBarFeslKKT_one_one_optDesign :
    ∃! p : (Empty → ℝ) × (Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ),
      (twoBarFeslProgram twoBarDt 1 1 twoBarOptDesign).IsKKTPoint twoBarOptDesign p.1 p.2 ∧
        (twoBarDynProgram twoBarDt 1 1).IsKKTPoint twoBarOptDesign p.1 p.2 := by
  have hfeas : (twoBarDynProgram twoBarDt 1 1).IsFeasible twoBarOptDesign := by
    rw [← NonlinearProgram.mem_feasibleSet_iff, twoBarDynProgram_feasibleSet]
    exact twoBarOptDesign_mem_feasibleSet
  have hmin : IsLocalMinOn (twoBarDynProgram twoBarDt 1 1).obj
      (twoBarDynProgram twoBarDt 1 1).feasibleSet twoBarOptDesign := by
    rw [twoBarDynProgram_feasibleSet]
    exact isMinOn_twoBarDynProgram_one_one_optDesign.isLocalMinOn
  have hobj_eq : (twoBarDynProgram twoBarDt 1 1).obj =
      fun x ↦ twoBarComplianceObj twoBarDt x
        (fun k : TwoBarWindow 1 1 ↦ twoBarNewmarkDispl twoBarDt k.1.1 x) :=
    funext fun x ↦ by rw [twoBarDynProgram_def, dynResponseProgram_def, responseProgram_obj]
  have hobj_cd : ContDiffAt ℝ 1 (twoBarDynProgram twoBarDt 1 1).obj twoBarOptDesign := by
    rw [hobj_eq]
    exact contDiffAt_dynComposite
      (fun k : TwoBarWindow 1 1 ↦
        (contDiffAt_twoBarNewmarkDispl twoBarDt_pos k.1.1 (by simp) (by simp)).of_le le_top)
      ((contDiff_twoBarComplianceObj twoBarDt).contDiffAt.of_le le_top)
  have hIneq_cd : ∀ j : Unit ⊕ (Fin 2 ⊕ Fin 2),
      ContDiffAt ℝ 1 ((twoBarDynProgram twoBarDt 1 1).ineqCon j) twoBarOptDesign := by
    intro j; rw [twoBarDynProgram_def, dynResponseProgram_def]
    let g : Unit → EuclideanSpace ℝ (Fin 2) → (TwoBarWindow 1 1 → Fin 1 → ℝ) → ℝ :=
      fun _ x _ ↦ twoBarVolumeCon x
    let u : TwoBarWindow 1 1 → EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) :=
      fun k ↦ twoBarNewmarkDispl twoBarDt k.1.1
    rcases j with ⟨⟩ | (i | i)
    · rw [show (responseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax)
          (twoBarComplianceObj twoBarDt) g u).ineqCon (Sum.inl ()) = fun x ↦ -twoBarVolumeCon x
        from funext fun x ↦ responseProgram_ineqCon_inl _ _ _ g u () x]
      exact contDiff_twoBarVolumeCon.neg.contDiffAt.of_le le_top
    · rw [show (responseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax)
          (twoBarComplianceObj twoBarDt) g u).ineqCon (Sum.inr (Sum.inl i)) =
          fun x ↦ x i - twoBarXMin
        from funext fun x ↦ responseProgram_ineqCon_lower _ _ _ g u i x]
      exact ((contDiff_twoBarCoord' i).sub contDiff_const).contDiffAt.of_le le_top
    · rw [show (responseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax)
          (twoBarComplianceObj twoBarDt) g u).ineqCon (Sum.inr (Sum.inr i)) =
          fun x ↦ twoBarXMax - x i
        from funext fun x ↦ responseProgram_ineqCon_upper _ _ _ g u i x]
      exact (contDiff_const.sub (contDiff_twoBarCoord' i)).contDiffAt.of_le le_top
  obtain ⟨p, hp, huniq⟩ :=
    (twoBarDynProgram twoBarDt 1 1).existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      hfeas hmin (hobj_cd.differentiableAt one_ne_zero) isEmptyElim hIneq_cd
      (hasLICQ_twoBarDynProgram twoBarDt 1 1 twoBarOptDesign_mem_feasibleSet)
  have hiff := twoBarFeslProgram_isKKTPoint_iff twoBarDt_pos 1 1
    twoBarOptDesign_mem_feasibleSet p.1 p.2
  exact ⟨p, ⟨hiff.2 hp, hp⟩, fun q hq ↦ huniq q hq.2⟩

/-- **Global optimality of `twoBarOptDesign` for its own F-ESL sub-problem** on the 1-step window.
-/
theorem isMinOn_twoBarFeslProgram_one_one_optDesign :
    IsMinOn (twoBarFeslProgram twoBarDt 1 1 twoBarOptDesign).obj
      twoBarFeasibleSet twoBarOptDesign := by
  obtain ⟨p, hp, _⟩ := existsUnique_twoBarFeslKKT_one_one_optDesign
  exact isMinOn_twoBarFeslProgram_of_isKKTPoint twoBarDt_pos.le 1 1 twoBarOptDesign hp.1

/-- Unconditional joint-hypothesis instantiation of
`existsUnique_twoBarDynKKT_of_isLocalMinOn_fesl` at `twoBarOptDesign` for `s_t = n_t = 1`
using `isMinOn_twoBarFeslProgram_one_one_optDesign`. -/
theorem existsUnique_twoBarDynKKT_one_one_optDesign :
    ∃! p : (Empty → ℝ) × (Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ),
      (twoBarFeslProgram twoBarDt 1 1 twoBarOptDesign).IsKKTPoint twoBarOptDesign p.1 p.2 ∧
        (twoBarDynProgram twoBarDt 1 1).IsKKTPoint twoBarOptDesign p.1 p.2 :=
  existsUnique_twoBarDynKKT_of_isLocalMinOn_fesl twoBarDt_pos 1 1
    twoBarOptDesign_mem_feasibleSet isMinOn_twoBarFeslProgram_one_one_optDesign.isLocalMinOn

/-- **Failure of ESL to recognize `twoBarOptDesign`**: `twoBarOptDesign` admits NO KKT
multipliers for `twoBarEslProgram twoBarDt 1 1 twoBarOptDesign`. -/
theorem not_exists_kkt_twoBarEslProgram_one_one_optDesign :
    ¬ ∃ (μ : Empty → ℝ) (lam : Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ),
      (twoBarEslProgram twoBarDt 1 1 twoBarOptDesign).IsKKTPoint twoBarOptDesign μ lam := by
  rintro ⟨μ, lam, hkkt⟩
  have hmin := isMinOn_twoBarEslProgram_of_isKKTPoint twoBarDt_pos.le 1 1 twoBarOptDesign hkkt
  have hnz : ∃ k : TwoBarWindow 1 1, twoBarNewmarkDispl twoBarDt k.1.1 twoBarOptDesign 0 ≠ 0 :=
    ⟨(⟨⟨1, by omega⟩, le_rfl⟩ : TwoBarWindow 1 1), by
      rw [twoBarNewmarkDispl_one (by simp) (by simp)]
      exact div_ne_zero sin_pi_div_ten_pos.ne' (by simp; norm_num)⟩
  have hlt := twoBarEslProgram_strictMin_twoBarEslDesign twoBarDt_pos 1 1 (by simp)
    (by simp) hnz twoBarOptDesign twoBarOptDesign_mem_feasibleSet
    twoBarEslDesign_ne_twoBarOptDesign.symm
  exact absurd (hmin twoBarEslDesign_mem_feasibleSet) (not_le.mpr hlt)

/-- **Failure of ESL final point `twoBarEslDesign` on `twoBarDynProgram`**: `twoBarEslDesign`
admits NO KKT multipliers for `twoBarDynProgram twoBarDt 1 1`. -/
theorem not_exists_kkt_twoBarDynProgram_one_one_eslDesign :
    ¬ ∃ (μ : Empty → ℝ) (lam : Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ),
      (twoBarDynProgram twoBarDt 1 1).IsKKTPoint twoBarEslDesign μ lam := by
  rintro ⟨μ, lam, hkkt⟩
  let d : EuclideanSpace ℝ (Fin 2) := twoBarOptDesign - twoBarEslDesign
  have hd0 : d 0 = -3 / 4 := by dsimp only [d]; simp; norm_num
  have hd1 : d 1 = 1 / 2 := by dsimp only [d]; simp; norm_num
  have hstat := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦ L d) hkkt.stationarity
  have hinact_x0 : lam (Sum.inr (Sum.inl 0)) = 0 :=
    hkkt.lam_eq_zero_of_not_mem_activeSet (by
      rw [NonlinearProgram.mem_activeSet_iff, twoBarDynProgram_def, dynResponseProgram_def,
        responseProgram_ineqCon_lower, twoBarXMin_def]
      simp only [twoBarEslDesign_apply_zero]
      norm_num)
  have hinact_u0 : lam (Sum.inr (Sum.inr 0)) = 0 :=
    hkkt.lam_eq_zero_of_not_mem_activeSet (by
      rw [NonlinearProgram.mem_activeSet_iff, twoBarDynProgram_def, dynResponseProgram_def,
        responseProgram_ineqCon_upper, twoBarXMax_def]
      simp only [twoBarEslDesign_apply_zero]
      norm_num)
  have hinact_u1 : lam (Sum.inr (Sum.inr 1)) = 0 :=
    hkkt.lam_eq_zero_of_not_mem_activeSet (by
      rw [NonlinearProgram.mem_activeSet_iff, twoBarDynProgram_def, dynResponseProgram_def,
        responseProgram_ineqCon_upper, twoBarXMax_def]
      simp only [twoBarEslDesign_apply_one]
      norm_num)
  have hvol_d : fderiv ℝ ((twoBarDynProgram twoBarDt 1 1).ineqCon (Sum.inl ()))
      twoBarEslDesign d = 0 := by
    rw [show (twoBarDynProgram twoBarDt 1 1).ineqCon (Sum.inl ()) =
        fun z ↦ (-1) * z 0 + (-(3 / 2)) * z 1 + 1 from funext fun z ↦ by
        rw [twoBarDynProgram_def, dynResponseProgram_def, responseProgram_ineqCon_inl,
          twoBarVolumeCon_eq]; ring]
    rw [(hasFDerivAt_twoBarAffine' (-1) (-(3 / 2)) 1 twoBarEslDesign).fderiv]
    simp [EuclideanSpace.proj, PiLp.proj_apply, hd0, hd1]; ring
  have hlow1_d : fderiv ℝ ((twoBarDynProgram twoBarDt 1 1).ineqCon (Sum.inr (Sum.inl 1)))
      twoBarEslDesign d = 1 / 2 := by
    have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 - twoBarXMin)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) twoBarEslDesign :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := twoBarEslDesign) |>.sub_const
        twoBarXMin
    rw [show (twoBarDynProgram twoBarDt 1 1).ineqCon (Sum.inr (Sum.inl 1)) =
        fun z ↦ z 1 - twoBarXMin from funext fun z ↦ by
        rw [twoBarDynProgram_def, dynResponseProgram_def, responseProgram_ineqCon_lower],
      hpi.fderiv]
    simp [EuclideanSpace.proj, PiLp.proj_apply, hd1]
  have hf_ge : 0 ≤ fderiv ℝ (twoBarDynProgram twoBarDt 1 1).obj twoBarEslDesign d := by
    simp only [Fintype.sum_empty, sub_zero, Fintype.sum_sum_type, Fintype.sum_unique,
      PUnit.default_eq_unit, Fin.sum_univ_two, hinact_x0, hinact_u0, hinact_u1, zero_smul,
      zero_add, add_zero, sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul,
      hvol_d, mul_zero, hlow1_d] at hstat
    linarith [hkkt.2.1 (Sum.inr (Sum.inl 1))]
  have hevt_pos : ∀ᶠ y in 𝓝 twoBarEslDesign, 0 < y 0 ∧ 0 < y 1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.eventually
      (Ioi_mem_nhds (by simp : (0 : ℝ) < twoBarEslDesign 0))).and
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.eventually
        (Ioi_mem_nhds (by simp : (0 : ℝ) < twoBarEslDesign 1)))
  have hevt_eq : (twoBarDynProgram twoBarDt 1 1).obj =ᶠ[𝓝 twoBarEslDesign]
      fun y ↦ (Real.sin (Real.pi / 10) ^ 2 / 5) *
        ((1 * y 0 + (2 / 3) * y 1 + 0) / (51 * y 0 + (227 / 3) * y 1 + 1) ^ 2) := by
    filter_upwards [hevt_pos] with y hy
    rw [twoBarDynProgram_obj_one_one hy.1 hy.2, twoBarStiffness_def]; ring
  have hD_esl : (51 * twoBarEslDesign 0 + (227 / 3) * twoBarEslDesign 1 + 1) ^ 2 ≠ 0 := by
    simp only [twoBarEslDesign_apply_zero, twoBarEslDesign_apply_one]; norm_num
  have hden2 : HasFDerivAt (fun y ↦ (51 * y 0 + (227 / 3) * y 1 + 1) ^ 2) _ twoBarEslDesign :=
    (hasFDerivAt_twoBarAffine' 51 (227 / 3) 1 twoBarEslDesign).pow 2
  have hq := (hasFDerivAt_twoBarLinearDiv (hasFDerivAt_twoBarAffine' 1 (2 / 3) 0 twoBarEslDesign)
    hden2 hD_esl).const_mul (Real.sin (Real.pi / 10) ^ 2 / 5)
  have hf_val : fderiv ℝ (twoBarDynProgram twoBarDt 1 1).obj twoBarEslDesign d =
      (Real.sin (Real.pi / 10) ^ 2 / 5) * (-((5 / 12) * (601 / 12)) / (623 / 12) ^ 3) := by
    rw [hevt_eq.fderiv_eq, hq.fderiv]
    simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      EuclideanSpace.proj, PiLp.proj_apply, twoBarEslDesign_apply_zero, twoBarEslDesign_apply_one,
      hd0, hd1]; norm_num
  have hS_pos : 0 < Real.sin (Real.pi / 10) ^ 2 / 5 :=
    div_pos (sq_pos_of_pos sin_pi_div_ten_pos) (by norm_num)
  linarith [mul_neg_of_pos_of_neg hS_pos
    (by norm_num : -((5 / 12 : ℝ) * (601 / 12)) / (623 / 12) ^ 3 < 0)]

/-- **Non-convexity of the reduced dynamic compliance on the 1-step window** (`s_t = 1, n_t = 1`),
witnessed by the midpoint `(0.475, 0.35)` of `twoBarOptDesign = (0.1, 0.6)` and
`twoBarEslDesign = (0.85, 0.1)`. -/
theorem not_convexOn_twoBarDynProgram_one_one :
    ¬ ConvexOn ℝ twoBarFeasibleSet (twoBarDynProgram twoBarDt 1 1).obj := by
  intro hconv
  have hineq := hconv.2 twoBarOptDesign_mem_feasibleSet twoBarEslDesign_mem_feasibleSet
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  let mid : EuclideanSpace ℝ (Fin 2) :=
    (1 / 2 : ℝ) • twoBarOptDesign + (1 / 2 : ℝ) • twoBarEslDesign
  have hmid0 : mid 0 = 19 / 40 := by dsimp only [mid]; simp; norm_num
  have hmid1 : mid 1 = 7 / 20 := by dsimp only [mid]; simp; norm_num
  have hopt_val : (twoBarDynProgram twoBarDt 1 1).obj twoBarOptDesign =
      (Real.sin (Real.pi / 10) ^ 2 / 5) * (2 / 10609) := by
    rw [twoBarDynProgram_obj_one_one (by simp) (by simp), twoBarStiffness_def]; simp; norm_num
  have hesl_val : (twoBarDynProgram twoBarDt 1 1).obj twoBarEslDesign =
      (Real.sin (Real.pi / 10) ^ 2 / 5) * (132 / 388129) := by
    rw [twoBarDynProgram_obj_one_one (by simp) (by simp), twoBarStiffness_def]; simp; norm_num
  have hmid_val : (twoBarDynProgram twoBarDt 1 1).obj mid =
      (Real.sin (Real.pi / 10) ^ 2 / 5) * (408 / 1540081) := by
    rw [twoBarDynProgram_obj_one_one (by rw [hmid0]; norm_num) (by rw [hmid1]; norm_num),
      twoBarStiffness_def, hmid0, hmid1]; norm_num
  change (twoBarDynProgram twoBarDt 1 1).obj mid ≤
    (1 / 2 : ℝ) * (twoBarDynProgram twoBarDt 1 1).obj twoBarOptDesign +
      (1 / 2 : ℝ) * (twoBarDynProgram twoBarDt 1 1).obj twoBarEslDesign at hineq
  rw [hmid_val, hopt_val, hesl_val] at hineq
  have hS_pos : 0 < Real.sin (Real.pi / 10) ^ 2 / 5 :=
    div_pos (sq_pos_of_pos sin_pi_div_ten_pos) (by norm_num)
  have hmul : (Real.sin (Real.pi / 10) ^ 2 / 5) * (408 / 1540081) ≤
      (Real.sin (Real.pi / 10) ^ 2 / 5) *
        ((1 / 2) * (2 / 10609) + (1 / 2) * (132 / 388129)) := by linarith
  have hrat := le_of_mul_le_mul_left hmul hS_pos; norm_num at hrat

end SingleStepSeparation

/-! ### 2. Multi-Step Window ($s_t = 1000, n_t = 1010$, $t \in [200, 202]$) Separation &
Non-Convexity -/

section MultiStepWindow

/-- Leading 3-term recurrence coefficient $D_+(x) = 100 m(x) + 1 + k(x)$ for
`averageAccelerationScheme twoBarDt`. -/
def twoBarRecDp (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  100 * twoBarMass x + 1 + twoBarStiffness x
theorem twoBarRecDp_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoBarRecDp x = 100 * twoBarMass x + 1 + twoBarStiffness x := by rfl

/-- Middle 3-term recurrence coefficient $D_0(x) = -200 m(x) + 2 k(x)$ for
`averageAccelerationScheme twoBarDt`. -/
def twoBarRecD0 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -200 * twoBarMass x + 2 * twoBarStiffness x
theorem twoBarRecD0_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoBarRecD0 x = -200 * twoBarMass x + 2 * twoBarStiffness x := by rfl

/-- Trailing 3-term recurrence coefficient $D_-(x) = 100 m(x) - 1 + k(x)$ for
`averageAccelerationScheme twoBarDt`. -/
def twoBarRecDm (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  100 * twoBarMass x - 1 + twoBarStiffness x
theorem twoBarRecDm_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoBarRecDm x = 100 * twoBarMass x - 1 + twoBarStiffness x := by rfl

private lemma twoBarNewmark_step_eq (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)} :
    twoBarNewmarkDispl twoBarDt (k + 1) x 0 = twoBarNewmarkDispl twoBarDt k x 0 +
        (1 / 5) * twoBarNewmarkVel twoBarDt k x 0 +
        (1 / 100) * (twoBarNewmarkAccel twoBarDt k x 0 +
          twoBarNewmarkAccel twoBarDt (k + 1) x 0) ∧
      twoBarNewmarkVel twoBarDt (k + 1) x 0 = twoBarNewmarkVel twoBarDt k x 0 +
        (1 / 10) * (twoBarNewmarkAccel twoBarDt k x 0 +
          twoBarNewmarkAccel twoBarDt (k + 1) x 0) := by
  let roll := newmarkRollout (averageAccelerationScheme twoBarDt) twoBarMassMat
    (fun _ ↦ twoBarDampingMat) twoBarStiffnessMat (fun m _ ↦ twoBarLoad twoBarDt m) 0
  have hstep : roll (k + 1) x = newmarkStep (averageAccelerationScheme twoBarDt) twoBarMassMat
      (fun _ ↦ twoBarDampingMat) twoBarStiffnessMat (fun _ ↦ twoBarLoad twoBarDt (k + 1)) x
      (roll k x) := newmarkRollout_succ _ _ _ _ _ _ _ _
  rw [newmarkStep_def] at hstep
  dsimp only at hstep
  have ha : (roll (k + 1) x).2.2 =
      ((averageAccelerationScheme twoBarDt).accelEffectiveMatrix (twoBarMassMat x)
        twoBarDampingMat (twoBarStiffnessMat x))⁻¹ *ᵥ
        (twoBarLoad twoBarDt (k + 1) -
          twoBarDampingMat *ᵥ (averageAccelerationScheme twoBarDt).velPred (roll k x).2.1
            (roll k x).2.2 -
          twoBarStiffnessMat x *ᵥ (averageAccelerationScheme twoBarDt).displPred (roll k x).1
            (roll k x).2.1 (roll k x).2.2) := congrArg (fun p ↦ p.2.2) hstep
  have hu := congrArg Prod.fst hstep
  have hv := congrArg (fun p ↦ p.2.1) hstep
  rw [← ha] at hu hv
  have hu0 := congrFun hu 0
  have hv0 := congrFun hv 0
  simp only [GeneralizedAlphaScheme.displUpdate_apply, GeneralizedAlphaScheme.velUpdate_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, averageAccelerationScheme_beta,
    averageAccelerationScheme_gamma, averageAccelerationScheme_dt, twoBarDt_def] at hu0 hv0
  simp only [twoBarNewmarkDispl_def, twoBarNewmarkVel_def, twoBarNewmarkAccel_def,
    newmarkDispl_def, newmarkVel_def, newmarkAccel_def]
  exact ⟨by linarith, by linarith⟩

private lemma twoBarNewmark_dynEq (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    twoBarMass x * twoBarNewmarkAccel twoBarDt k x 0 +
        (1 / 10) * twoBarNewmarkVel twoBarDt k x 0 +
        twoBarStiffness x * twoBarNewmarkDispl twoBarDt k x 0 =
      twoBarLoad twoBarDt k 0 := by
  cases k with
  | zero => simp
  | succ n =>
    have heq := isDynamicEquilibrium_twoBarNewmark twoBarDt_pos n hx₀ hx₁
    rw [isDynamicEquilibrium_iff] at heq
    have h0 := congrFun heq 0
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      twoBarMassMat_apply, twoBarDampingMat_apply, twoBarStiffnessMat_apply, twoBarDamping_def]
      at h0
    exact h0

/-- **Exact 3-term second-order difference equation** satisfied by `twoBarNewmarkDispl twoBarDt`:
$D_+(x)\,u_{k+2}(x) + D_0(x)\,u_{k+1}(x) + D_-(x)\,u_k(x) = r_{k+2} + 2 r_{k+1} + r_k$. -/
theorem twoBarNewmarkDispl_threeTerm (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    twoBarRecDp x * twoBarNewmarkDispl twoBarDt (k + 2) x 0 +
        twoBarRecD0 x * twoBarNewmarkDispl twoBarDt (k + 1) x 0 +
        twoBarRecDm x * twoBarNewmarkDispl twoBarDt k x 0 =
      twoBarLoad twoBarDt (k + 2) 0 + 2 * twoBarLoad twoBarDt (k + 1) 0 +
        twoBarLoad twoBarDt k 0 := by
  obtain ⟨hu0, hv0⟩ := twoBarNewmark_step_eq k (x := x)
  obtain ⟨hu1, hv1⟩ := twoBarNewmark_step_eq (k + 1) (x := x)
  have hd0 := twoBarNewmark_dynEq k hx₀ hx₁
  have hd1 := twoBarNewmark_dynEq (k + 1) hx₀ hx₁
  have hd2 := twoBarNewmark_dynEq (k + 2) hx₀ hx₁
  have hvs0 : twoBarNewmarkVel twoBarDt (k + 1) x 0 + twoBarNewmarkVel twoBarDt k x 0 =
      10 * (twoBarNewmarkDispl twoBarDt (k + 1) x 0 - twoBarNewmarkDispl twoBarDt k x 0) := by
    linarith
  have hvs1 : twoBarNewmarkVel twoBarDt (k + 2) x 0 + twoBarNewmarkVel twoBarDt (k + 1) x 0 =
      10 * (twoBarNewmarkDispl twoBarDt (k + 2) x 0 - twoBarNewmarkDispl twoBarDt (k + 1) x 0) := by
    linarith
  have has0 : twoBarNewmarkAccel twoBarDt (k + 1) x 0 + twoBarNewmarkAccel twoBarDt k x 0 =
      10 * (twoBarNewmarkVel twoBarDt (k + 1) x 0 - twoBarNewmarkVel twoBarDt k x 0) := by
    linarith
  have has1 : twoBarNewmarkAccel twoBarDt (k + 2) x 0 + twoBarNewmarkAccel twoBarDt (k + 1) x 0 =
      10 * (twoBarNewmarkVel twoBarDt (k + 2) x 0 - twoBarNewmarkVel twoBarDt (k + 1) x 0) := by
    linarith
  have hvel : twoBarNewmarkVel twoBarDt (k + 2) x 0 + 2 * twoBarNewmarkVel twoBarDt (k + 1) x 0 +
      twoBarNewmarkVel twoBarDt k x 0 =
      10 * (twoBarNewmarkDispl twoBarDt (k + 2) x 0 - twoBarNewmarkDispl twoBarDt k x 0) := by
    linarith
  have hacc : twoBarNewmarkAccel twoBarDt (k + 2) x 0 +
      2 * twoBarNewmarkAccel twoBarDt (k + 1) x 0 + twoBarNewmarkAccel twoBarDt k x 0 =
      100 * (twoBarNewmarkDispl twoBarDt (k + 2) x 0 -
        2 * twoBarNewmarkDispl twoBarDt (k + 1) x 0 + twoBarNewmarkDispl twoBarDt k x 0) := by
    linarith
  rw [twoBarRecDp_def, twoBarRecD0_def, twoBarRecDm_def]
  linear_combination hd2 + 2 * hd1 + hd0 - twoBarMass x * hacc - (1 / 10) * hvel

private def twoBarP (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (twoBarRecDp x + twoBarRecDm x) * Real.cos (Real.pi / 10) + twoBarRecD0 x
private def twoBarQ : ℝ := 2 * Real.sin (Real.pi / 10)
private def twoBarSteadyA (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(2 * (1 + Real.cos (Real.pi / 10)) * twoBarQ) / (twoBarP x ^ 2 + twoBarQ ^ 2)
private def twoBarSteadyB (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * (1 + Real.cos (Real.pi / 10)) * twoBarP x) / (twoBarP x ^ 2 + twoBarQ ^ 2)
private def twoBarSteadyDispl (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : ℝ :=
  twoBarSteadyA x * Real.cos (k * (Real.pi / 10)) +
    twoBarSteadyB x * Real.sin (k * (Real.pi / 10))

private lemma twoBarLoad_eq_sin (k : ℕ) :
    twoBarLoad twoBarDt k 0 = Real.sin (k * (Real.pi / 10)) := by
  rw [twoBarLoad_apply, twoBarLoadAmp_def, twoBarFreq_def, twoBarDt_def, one_mul]
  rw [show Real.pi / 2 * (↑k * (1 / 5)) = ↑k * (Real.pi / 10) by ring]

private lemma twoBarSteadyDispl_threeTerm (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    twoBarRecDp x * twoBarSteadyDispl x (k + 2) +
        twoBarRecD0 x * twoBarSteadyDispl x (k + 1) +
        twoBarRecDm x * twoBarSteadyDispl x k =
      twoBarLoad twoBarDt (k + 2) 0 + 2 * twoBarLoad twoBarDt (k + 1) 0 +
        twoBarLoad twoBarDt k 0 := by
  have hQ_pos : 0 < twoBarQ := mul_pos two_pos sin_pi_div_ten_pos
  have hden_ne : twoBarP x ^ 2 + twoBarQ ^ 2 ≠ 0 := by positivity
  have ha2 : ((k + 2 : ℕ) : ℝ) * (Real.pi / 10) =
      ((k + 1 : ℕ) : ℝ) * (Real.pi / 10) + Real.pi / 10 := by push_cast; ring
  have ha0 : (k : ℝ) * (Real.pi / 10) =
      ((k + 1 : ℕ) : ℝ) * (Real.pi / 10) - Real.pi / 10 := by push_cast; ring
  rw [twoBarLoad_eq_sin, twoBarLoad_eq_sin, twoBarLoad_eq_sin]
  simp only [twoBarSteadyDispl, ha2, ha0, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  have hP : twoBarRecD0 x =
      twoBarP x - (twoBarRecDp x + twoBarRecDm x) * Real.cos (Real.pi / 10) := by
    rw [twoBarP]; ring
  have hDp : twoBarRecDp x = twoBarRecDm x + 2 := by
    rw [twoBarRecDp_def, twoBarRecDm_def]; ring
  have hQ' : Real.sin (Real.pi / 10) = twoBarQ / 2 := by rw [twoBarQ]; ring
  rw [twoBarSteadyA, twoBarSteadyB, hP, hDp, hQ']
  field_simp [hden_ne]; ring

private def twoBarHomogEnergy (x : EuclideanSpace ℝ (Fin 2)) (u₁ u₀ : ℝ) : ℝ :=
  twoBarRecDp x * u₁ ^ 2 + twoBarRecD0 x * u₁ * u₀ + twoBarRecDm x * u₀ ^ 2

private lemma twoBarHomogEnergy_step {x : EuclideanSpace ℝ (Fin 2)} {e₂ e₁ e₀ : ℝ}
    (hrec : twoBarRecDp x * e₂ + twoBarRecD0 x * e₁ + twoBarRecDm x * e₀ = 0) :
    twoBarRecDp x * twoBarHomogEnergy x e₂ e₁ = twoBarRecDm x * twoBarHomogEnergy x e₁ e₀ := by
  have hfac : twoBarRecDp x * twoBarHomogEnergy x e₂ e₁ -
      twoBarRecDm x * twoBarHomogEnergy x e₁ e₀ =
      (twoBarRecDp x * e₂ + twoBarRecD0 x * e₁ + twoBarRecDm x * e₀) *
        (twoBarRecDp x * e₂ - twoBarRecDm x * e₀) := by
    rw [twoBarHomogEnergy, twoBarHomogEnergy]; ring
  rw [hrec, zero_mul] at hfac; linarith

private lemma twoBarHomogEnergy_coercive (x : EuclideanSpace ℝ (Fin 2)) (u₁ u₀ : ℝ) :
    4 * twoBarRecDm x * twoBarHomogEnergy x u₁ u₀ =
      (1600 * twoBarMass x * twoBarStiffness x - 4) * u₁ ^ 2 +
        (2 * twoBarRecDm x * u₀ + twoBarRecD0 x * u₁) ^ 2 := by
  rw [twoBarHomogEnergy, twoBarRecDp_def, twoBarRecD0_def, twoBarRecDm_def]; ring

private lemma twoBarError_bound {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x 0) (hx₁ : 0 < x 1)
    (hDm : 0 < twoBarRecDm x) (hdisc : 0 < 1600 * twoBarMass x * twoBarStiffness x - 4)
    (k : ℕ) (hk : 1000 ≤ k) (hDp_ge : twoBarRecDm x ≤ twoBarRecDp x) :
    (twoBarNewmarkDispl twoBarDt k x 0 - twoBarSteadyDispl x k) ^ 2 ≤
      (4 * twoBarRecDm x / (1600 * twoBarMass x * twoBarStiffness x - 4)) *
        (twoBarRecDm x / twoBarRecDp x) ^ 999 *
        twoBarHomogEnergy x
          (twoBarNewmarkDispl twoBarDt 1 x 0 - twoBarSteadyDispl x 1)
          (twoBarNewmarkDispl twoBarDt 0 x 0 - twoBarSteadyDispl x 0) := by
  let e : ℕ → ℝ := fun n ↦ twoBarNewmarkDispl twoBarDt n x 0 - twoBarSteadyDispl x n
  have hDp_pos : 0 < twoBarRecDp x := lt_of_lt_of_le hDm hDp_ge
  have hrec : ∀ n : ℕ, twoBarRecDp x * e (n + 2) + twoBarRecD0 x * e (n + 1) +
      twoBarRecDm x * e n = 0 := fun n ↦ by
    dsimp only [e]
    linarith [twoBarNewmarkDispl_threeTerm n hx₀ hx₁, twoBarSteadyDispl_threeTerm x n]
  have henergy : ∀ n : ℕ, twoBarHomogEnergy x (e (n + 1)) (e n) =
      (twoBarRecDm x / twoBarRecDp x) ^ n * twoBarHomogEnergy x (e 1) (e 0) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      have hst := twoBarHomogEnergy_step (hrec m)
      have hstep : twoBarHomogEnergy x (e (m + 2)) (e (m + 1)) =
          (twoBarRecDm x / twoBarRecDp x) * twoBarHomogEnergy x (e (m + 1)) (e m) := by
        field_simp [hDp_pos.ne']; linarith
      rw [hstep, ih, pow_succ']; ring
  have hE_nonneg : 0 ≤ twoBarHomogEnergy x (e 1) (e 0) := by
    have hco := twoBarHomogEnergy_coercive x (e 1) (e 0)
    exact nonneg_of_mul_nonneg_right (by rw [hco]; positivity) (by linarith)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 999 ≤ m := by omega
  have hpow : (twoBarRecDm x / twoBarRecDp x) ^ m ≤ (twoBarRecDm x / twoBarRecDp x) ^ 999 :=
    pow_le_pow_of_le_one (div_nonneg hDm.le hDp_pos.le) ((div_le_one hDp_pos).2 hDp_ge) hm
  have hco := twoBarHomogEnergy_coercive x (e (m + 1)) (e m)
  have hsq_le : (1600 * twoBarMass x * twoBarStiffness x - 4) * (e (m + 1)) ^ 2 ≤
      4 * twoBarRecDm x * twoBarHomogEnergy x (e (m + 1)) (e m) := by
    linarith [sq_nonneg (2 * twoBarRecDm x * e m + twoBarRecD0 x * e (m + 1))]
  have hmain : (e (m + 1)) ^ 2 ≤
      (4 * twoBarRecDm x / (1600 * twoBarMass x * twoBarStiffness x - 4)) *
        twoBarHomogEnergy x (e (m + 1)) (e m) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hdisc]; linarith
  rw [henergy m] at hmain
  have hcoef : 0 ≤ 4 * twoBarRecDm x / (1600 * twoBarMass x * twoBarStiffness x - 4) := by
    positivity
  calc (e (m + 1)) ^ 2
      ≤ (4 * twoBarRecDm x / (1600 * twoBarMass x * twoBarStiffness x - 4)) *
          ((twoBarRecDm x / twoBarRecDp x) ^ m * twoBarHomogEnergy x (e 1) (e 0)) := hmain
    _ ≤ (4 * twoBarRecDm x / (1600 * twoBarMass x * twoBarStiffness x - 4)) *
          ((twoBarRecDm x / twoBarRecDp x) ^ 999 * twoBarHomogEnergy x (e 1) (e 0)) := by gcongr
    _ = _ := by ring

private lemma geom_599_623_pow_500_lt : (599 / 623 : ℝ) ^ 500 < 1 / 1000000 := by
  have hbern : (1 : ℝ) + (25 : ℕ) * (24 / 599) ≤ (1 + (24 / 599 : ℝ)) ^ 25 :=
    one_add_mul_le_pow (by norm_num) 25
  have hpow_gt : (2 : ℝ) < (623 / 599 : ℝ) ^ 25 := by
    rw [show (1 : ℝ) + 24 / 599 = 623 / 599 by norm_num] at hbern; norm_num at hbern ⊢
  have hinv_lt : (599 / 623 : ℝ) ^ 25 < 1 / 2 := by
    have hmul : (623 / 599 : ℝ) ^ 25 * (599 / 623 : ℝ) ^ 25 = 1 := by
      rw [← mul_pow]; norm_num
    have hpos : (0 : ℝ) < (599 / 623 : ℝ) ^ 25 := by positivity
    nlinarith
  rw [show (599 / 623 : ℝ) ^ 500 = ((599 / 623 : ℝ) ^ 25) ^ 20 by rw [← pow_mul]]
  calc ((599 / 623 : ℝ) ^ 25) ^ 20
      < (1 / 2 : ℝ) ^ 20 := pow_lt_pow_left₀ hinv_lt (by positivity) (by norm_num)
    _ < 1 / 1000000 := by norm_num

private lemma r_pow_999_lt {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 599 / 623) :
    r ^ 999 < 2 / 10 ^ 12 := by
  have hr_pos : 0 < r := by linarith
  have hr500 : r ^ 500 < 1 / 1000000 :=
    lt_of_le_of_lt (pow_le_pow_left₀ hr_pos.le hr1 500) geom_599_623_pow_500_lt
  have hr1000 : r ^ 1000 < 1 / 10 ^ 12 := by
    rw [show r ^ 1000 = (r ^ 500) ^ 2 by rw [← pow_mul],
      show (1 / 10 ^ 12 : ℝ) = (1 / 1000000) ^ 2 by norm_num]
    exact sq_lt_sq' (by linarith [pow_pos hr_pos 500]) hr500
  have hmul : r * r ^ 999 = r ^ 1000 := by rw [← pow_succ']
  nlinarith

/-- Exact closed form $\sin(\pi / 10) = (\sqrt{5} - 1) / 4$. -/
theorem sin_pi_div_ten : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
  have hcos : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have h2 : Real.cos (Real.pi / 5) = 1 - 2 * Real.sin (Real.pi / 10) ^ 2 := by
    rw [show Real.pi / 5 = 2 * (Real.pi / 10) by ring, Real.cos_two_mul]
    linarith [Real.cos_sq_add_sin_sq (Real.pi / 10)]
  have hsq_s : (4 * Real.sin (Real.pi / 10)) ^ 2 = (Real.sqrt 5 - 1) ^ 2 := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); linarith
  have hs5_gt : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hpos_r : 0 ≤ Real.sqrt 5 - 1 := sub_nonneg.2 hs5_gt.le
  have hpos_l : 0 ≤ 4 * Real.sin (Real.pi / 10) := mul_nonneg (by norm_num) sin_pi_div_ten_pos.le
  have h4 : 4 * Real.sin (Real.pi / 10) = Real.sqrt 5 - 1 := by
    nlinarith [sq_nonneg (4 * Real.sin (Real.pi / 10) - (Real.sqrt 5 - 1))]
  linarith

private lemma trig_pi_div_ten_bounds :
    309 / 1000 < Real.sin (Real.pi / 10) ∧ Real.sin (Real.pi / 10) < 30925 / 100000 ∧
      951 / 1000 < Real.cos (Real.pi / 10) ∧ Real.cos (Real.pi / 10) < 9512 / 10000 := by
  have hs5_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs5_hi : Real.sqrt 5 < 2237 / 1000 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsin := sin_pi_div_ten
  have hs_lo : (309 / 1000 : ℝ) < Real.sin (Real.pi / 10) := by linarith
  have hs_hi : Real.sin (Real.pi / 10) < 30925 / 100000 := by linarith
  have hcos_pos : 0 < Real.cos (Real.pi / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_sq : Real.cos (Real.pi / 10) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    have h := Real.cos_pi_div_five
    rw [show Real.pi / 5 = 2 * (Real.pi / 10) by ring, Real.cos_two_mul] at h; linarith
  have hcsq_lo : (951 / 1000 : ℝ) ^ 2 < Real.cos (Real.pi / 10) ^ 2 := by linarith
  have hcsq_hi : Real.cos (Real.pi / 10) ^ 2 < (9512 / 10000 : ℝ) ^ 2 := by linarith
  exact ⟨hs_lo, hs_hi, by nlinarith only [hcos_pos, hcsq_lo],
    by nlinarith only [hcos_pos, hcsq_hi]⟩

private lemma sum_fin11 (f : ℕ → ℝ) :
    ∑ j : Fin 11, f j.1 =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd, add_zero]
  ring

/-- Exact discrete orthogonality on the 11-point half-period window (`j = 0, ..., 10`):
$\sum_{j=0}^{10} (A \cos(j\pi/10) + B \sin(j\pi/10))^2 = 6 A^2 + 5 B^2$. -/
theorem sum_fin11_trig_sq (A B : ℝ) :
    ∑ j : Fin 11, (A * Real.cos (j.1 * (Real.pi / 10)) +
      B * Real.sin (j.1 * (Real.pi / 10))) ^ 2 = 6 * A ^ 2 + 5 * B ^ 2 := by
  set θ := Real.pi / 10
  rw [sum_fin11 (fun m ↦ (A * Real.cos (m * θ) + B * Real.sin (m * θ)) ^ 2)]
  have h5 : (5 : ℝ) * θ = Real.pi / 2 := by dsimp only [θ]; ring
  have h10 : (10 : ℝ) * θ = Real.pi := by dsimp only [θ]; ring
  have h6 : (6 : ℝ) * θ = Real.pi - 4 * θ := by dsimp only [θ]; ring
  have h7 : (7 : ℝ) * θ = Real.pi - 3 * θ := by dsimp only [θ]; ring
  have h8 : (8 : ℝ) * θ = Real.pi - 2 * θ := by dsimp only [θ]; ring
  have h9 : (9 : ℝ) * θ = Real.pi - 1 * θ := by dsimp only [θ]; ring
  have h3 : (3 : ℝ) * θ = Real.pi / 2 - 2 * θ := by dsimp only [θ]; ring
  have h4 : (4 : ℝ) * θ = Real.pi / 2 - 1 * θ := by dsimp only [θ]; ring
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, h5, h10, h6, h7,
    h8, h9, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi, Real.sin_pi, Real.cos_pi_sub, Real.sin_pi_sub]
  simp only [h3, h4, one_mul, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  linear_combination (2 * A ^ 2 + 2 * B ^ 2) * Real.cos_sq_add_sin_sq θ +
    (2 * A ^ 2 + 2 * B ^ 2) * Real.cos_sq_add_sin_sq (2 * θ)

private lemma sum_twoBarWindow_1000_1010 (F : ℕ → ℝ) :
    ∑ k : TwoBarWindow 1000 1010, F k.1.1 = ∑ j : Fin 11, F (1000 + j.1) := by
  let e : TwoBarWindow 1000 1010 ≃ Fin 11 :=
    { toFun := fun k ↦ ⟨k.1.1 - 1000, by have h1 := k.1.isLt; omega⟩
      invFun := fun j ↦ ⟨⟨1000 + j.1, by have h1 := j.isLt; omega⟩, by dsimp; omega⟩
      left_inv := fun k ↦ Subtype.ext (Fin.ext (by
        change 1000 + (k.1.1 - 1000) = k.1.1; have h2 : 1000 ≤ k.1.1 := k.2; omega))
      right_inv := fun j ↦ Fin.ext (by simp) }
  refine Fintype.sum_equiv e _ (fun j ↦ F (1000 + j.1)) fun k ↦ ?_
  have h2 : 1000 ≤ k.1.1 := k.2
  dsimp only [e, Equiv.coe_fn_mk]
  rw [show 1000 + (k.1.1 - 1000) = k.1.1 by omega]

private lemma trig_shift_1000 (j : Fin 11) :
    Real.cos (((1000 + j.1 : ℕ) : ℝ) * (Real.pi / 10)) = Real.cos (j.1 * (Real.pi / 10)) ∧
      Real.sin (((1000 + j.1 : ℕ) : ℝ) * (Real.pi / 10)) = Real.sin (j.1 * (Real.pi / 10)) := by
  have heq : ((1000 + j.1 : ℕ) : ℝ) * (Real.pi / 10) =
      j.1 * (Real.pi / 10) + (50 : ℕ) * (2 * Real.pi) := by push_cast; ring
  rw [heq]; exact ⟨Real.cos_add_nat_mul_two_pi _ 50, Real.sin_add_nat_mul_two_pi _ 50⟩

private def twoBarPLo (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (twoBarRecDp x + twoBarRecDm x) * (951 / 1000) + twoBarRecD0 x
private def twoBarPHi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (twoBarRecDp x + twoBarRecDm x) * (9512 / 10000) + twoBarRecD0 x
private def twoBarDenLo (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (-twoBarPHi x) ^ 2 + (2 * (309 / 1000)) ^ 2
private def twoBarDenHi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (-twoBarPLo x) ^ 2 + (2 * (30925 / 100000)) ^ 2
private def twoBarAHi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * (1 + 9512 / 10000) * (2 * (30925 / 100000)) / twoBarDenLo x
private def twoBarBHi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * (1 + 9512 / 10000) * (-twoBarPLo x) / twoBarDenLo x
private def twoBarE1Hi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (30925 / 100000) / twoBarRecDp x + twoBarAHi x + twoBarBHi x
private def twoBarErrHi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 5) * twoBarStiffness x * 11 * (2 * (twoBarAHi x + twoBarBHi x) / 10000 + 1 / 10 ^ 8)
private def twoBarSsLo (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 5) * twoBarStiffness x * 4 * (1 + 951 / 1000) ^ 2 *
    (6 * (2 * (309 / 1000)) ^ 2 + 5 * (-twoBarPHi x) ^ 2) / twoBarDenHi x ^ 2
private def twoBarSsHi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 5) * twoBarStiffness x * 4 * (1 + 9512 / 10000) ^ 2 *
    (6 * (2 * (30925 / 100000)) ^ 2 + 5 * (-twoBarPLo x) ^ 2) / twoBarDenLo x ^ 2

private def TwoBarWindow1000Check (x : EuclideanSpace ℝ (Fin 2)) (lo hi : ℝ) : Prop :=
  0 < x 0 ∧ 0 < x 1 ∧ 0 < twoBarRecDm x ∧
    1 / 2 ≤ twoBarRecDm x / twoBarRecDp x ∧ twoBarRecDm x / twoBarRecDp x ≤ 599 / 623 ∧
    0 < 1600 * twoBarMass x * twoBarStiffness x - 4 ∧ twoBarPHi x < 0 ∧
    (4 * twoBarRecDm x / (1600 * twoBarMass x * twoBarStiffness x - 4)) * (2 / 10 ^ 12) *
      (twoBarRecDp x * twoBarE1Hi x ^ 2 + 2 * twoBarRecDp x * twoBarE1Hi x * twoBarAHi x +
        twoBarRecDm x * twoBarAHi x ^ 2) ≤ (1 / 10000) ^ 2 ∧
    lo ≤ twoBarSsLo x - twoBarErrHi x ∧ twoBarSsHi x + twoBarErrHi x ≤ hi

private lemma twoBarDynProgram_1000_1010_bounds {x : EuclideanSpace ℝ (Fin 2)} {lo hi : ℝ}
    (hc : TwoBarWindow1000Check x lo hi) :
    lo ≤ (twoBarDynProgram twoBarDt 1000 1010).obj x ∧
      (twoBarDynProgram twoBarDt 1000 1010).obj x ≤ hi := by
  obtain ⟨hx₀, hx₁, hDm, hr_lo, hr_hi, hdisc, hP_neg, hE_bd, hlo, hhi⟩ := hc
  obtain ⟨hs_lo, hs_hi, hc_lo, hc_hi⟩ := trig_pi_div_ten_bounds
  have hk_pos : 0 < twoBarStiffness x := twoBarStiffness_pos hx₀ hx₁
  have hm_pos : 0 < twoBarMass x := twoBarMass_pos hx₀ hx₁
  have hDp_pos : 0 < twoBarRecDp x := by rw [twoBarRecDp_def]; positivity
  have hDp_ge : twoBarRecDm x ≤ twoBarRecDp x := by
    rw [twoBarRecDp_def, twoBarRecDm_def]; linarith only []
  have hDpDm_pos : 0 < twoBarRecDp x + twoBarRecDm x := by linarith only [hDm, hDp_pos]
  have hQ_pos : 0 < twoBarQ := by rw [twoBarQ]; exact mul_pos two_pos sin_pi_div_ten_pos
  have hden_pos : 0 < twoBarP x ^ 2 + twoBarQ ^ 2 := by positivity
  have hP_bd : twoBarPLo x ≤ twoBarP x ∧ twoBarP x ≤ twoBarPHi x := by
    rw [twoBarPLo, twoBarPHi, twoBarP]
    exact ⟨by nlinarith only [hc_lo, hDpDm_pos], by nlinarith only [hc_hi, hDpDm_pos]⟩
  have habsP_lo : -twoBarPHi x ≤ -twoBarP x := by linarith only [hP_bd.2]
  have habsP_hi : -twoBarP x ≤ -twoBarPLo x := by linarith only [hP_bd.1]
  have hP_hi_pos : 0 < -twoBarPHi x := by linarith only [hP_neg]
  have hP_lo_pos : 0 < -twoBarPLo x := by linarith only [hP_bd.1, hP_bd.2, hP_neg]
  have hP_neg' : 0 < -twoBarP x := by linarith only [hP_bd.2, hP_neg]
  have hQ_bd : 2 * (309 / 1000) ≤ twoBarQ ∧ twoBarQ ≤ 2 * (30925 / 100000) := by
    rw [twoBarQ]; exact ⟨by linarith only [hs_lo], by linarith only [hs_hi]⟩
  have hQ_lo_pos : (0 : ℝ) < 2 * (309 / 1000) := by norm_num
  have hden_bd : twoBarDenLo x ≤ twoBarP x ^ 2 + twoBarQ ^ 2 ∧
      twoBarP x ^ 2 + twoBarQ ^ 2 ≤ twoBarDenHi x := by
    rw [twoBarDenLo, twoBarDenHi]
    have h1 : (-twoBarPHi x) ^ 2 ≤ (-twoBarP x) ^ 2 :=
      pow_le_pow_left₀ hP_hi_pos.le habsP_lo 2
    have h2 : (-twoBarP x) ^ 2 ≤ (-twoBarPLo x) ^ 2 :=
      pow_le_pow_left₀ hP_neg'.le habsP_hi 2
    have h3 : (2 * (309 / 1000)) ^ 2 ≤ twoBarQ ^ 2 :=
      pow_le_pow_left₀ hQ_lo_pos.le hQ_bd.1 2
    have h4 : twoBarQ ^ 2 ≤ (2 * (30925 / 100000)) ^ 2 :=
      pow_le_pow_left₀ hQ_pos.le hQ_bd.2 2
    rw [show twoBarP x ^ 2 = (-twoBarP x) ^ 2 by ring]
    exact ⟨by linarith only [h1, h3], by linarith only [h2, h4]⟩
  have hden_lo_pos : 0 < twoBarDenLo x := by rw [twoBarDenLo]; positivity
  have hden_hi_pos : 0 < twoBarDenHi x := by rw [twoBarDenHi]; positivity
  have hA_bd : |twoBarSteadyA x| ≤ twoBarAHi x := by
    rw [twoBarSteadyA, twoBarAHi, abs_div, abs_of_pos hden_pos, abs_neg,
      abs_of_pos (mul_pos (mul_pos two_pos (by linarith only [hc_lo])) hQ_pos)]
    exact div_le_div₀ (by positivity)
      (by nlinarith only [hc_hi, hQ_bd.2, hQ_pos, hc_lo]) hden_lo_pos hden_bd.1
  have hB_bd : |twoBarSteadyB x| ≤ twoBarBHi x := by
    rw [twoBarSteadyB, twoBarBHi, abs_div, abs_of_pos hden_pos]
    have hnum_neg : 2 * (1 + Real.cos (Real.pi / 10)) * twoBarP x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hc_lo]) (by linarith only [hP_bd.2, hP_neg])
    rw [abs_of_nonpos hnum_neg]
    calc -(2 * (1 + Real.cos (Real.pi / 10)) * twoBarP x) / (twoBarP x ^ 2 + twoBarQ ^ 2)
        = 2 * (1 + Real.cos (Real.pi / 10)) * (-twoBarP x) / (twoBarP x ^ 2 + twoBarQ ^ 2) := by
          ring
      _ ≤ 2 * (1 + 9512 / 10000) * (-twoBarPLo x) / twoBarDenLo x :=
          div_le_div₀ (by positivity)
            (by nlinarith only [hc_hi, habsP_hi, hP_neg', hc_lo]) hden_lo_pos hden_bd.1
  have hA_nonneg : 0 ≤ twoBarAHi x := le_trans (abs_nonneg _) hA_bd
  have hB_nonneg : 0 ≤ twoBarBHi x := le_trans (abs_nonneg _) hB_bd
  have he0_bd : |twoBarNewmarkDispl twoBarDt 0 x 0 - twoBarSteadyDispl x 0| ≤ twoBarAHi x := by
    simp only [twoBarNewmarkDispl_zero, Pi.zero_apply, twoBarSteadyDispl, Nat.cast_zero,
      zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_sub, abs_neg]
    exact hA_bd
  have hu1_val : twoBarNewmarkDispl twoBarDt 1 x 0 = Real.sin (Real.pi / 10) / twoBarRecDp x := by
    rw [twoBarNewmarkDispl_one hx₀ hx₁, twoBarRecDp_def, twoBarMass_def, twoBarStiffness_def]
    congr 1; ring
  have he1_bd : |twoBarNewmarkDispl twoBarDt 1 x 0 - twoBarSteadyDispl x 1| ≤ twoBarE1Hi x := by
    have h1 : |twoBarNewmarkDispl twoBarDt 1 x 0| ≤ (30925 / 100000) / twoBarRecDp x := by
      rw [hu1_val, abs_div, abs_of_pos hDp_pos, abs_of_pos sin_pi_div_ten_pos]
      exact div_le_div_of_nonneg_right hs_hi.le hDp_pos.le
    have h2 : |twoBarSteadyDispl x 1| ≤ twoBarAHi x + twoBarBHi x := by
      rw [twoBarSteadyDispl, Nat.cast_one]
      calc |twoBarSteadyA x * Real.cos (1 * (Real.pi / 10)) +
              twoBarSteadyB x * Real.sin (1 * (Real.pi / 10))|
          ≤ |twoBarSteadyA x| * |Real.cos _| + |twoBarSteadyB x| * |Real.sin _| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ twoBarAHi x * 1 + twoBarBHi x * 1 :=
            add_le_add (mul_le_mul hA_bd (Real.abs_cos_le_one _) (abs_nonneg _) hA_nonneg)
              (mul_le_mul hB_bd (Real.abs_sin_le_one _) (abs_nonneg _) hB_nonneg)
        _ = twoBarAHi x + twoBarBHi x := by ring
    rw [twoBarE1Hi]
    calc |twoBarNewmarkDispl twoBarDt 1 x 0 - twoBarSteadyDispl x 1|
        ≤ |twoBarNewmarkDispl twoBarDt 1 x 0| + |twoBarSteadyDispl x 1| := abs_sub _ _
      _ ≤ (30925 / 100000) / twoBarRecDp x + (twoBarAHi x + twoBarBHi x) := add_le_add h1 h2
      _ = (30925 / 100000) / twoBarRecDp x + twoBarAHi x + twoBarBHi x := by ring
  have hE1_bd : twoBarHomogEnergy x
      (twoBarNewmarkDispl twoBarDt 1 x 0 - twoBarSteadyDispl x 1)
      (twoBarNewmarkDispl twoBarDt 0 x 0 - twoBarSteadyDispl x 0) ≤
      twoBarRecDp x * twoBarE1Hi x ^ 2 + 2 * twoBarRecDp x * twoBarE1Hi x * twoBarAHi x +
        twoBarRecDm x * twoBarAHi x ^ 2 := by
    rw [twoBarHomogEnergy]
    have hD0_bd : |twoBarRecD0 x| ≤ 2 * twoBarRecDp x := by
      rw [twoBarRecD0_def, twoBarRecDp_def]
      exact abs_le.2 ⟨by linarith [twoBarMass_pos hx₀ hx₁, hk_pos],
        by linarith [twoBarMass_pos hx₀ hx₁, hk_pos]⟩
    have hE1_nonneg : 0 ≤ twoBarE1Hi x := le_trans (abs_nonneg _) he1_bd
    have hcross : twoBarRecD0 x *
        (twoBarNewmarkDispl twoBarDt 1 x 0 - twoBarSteadyDispl x 1) *
        (twoBarNewmarkDispl twoBarDt 0 x 0 - twoBarSteadyDispl x 0) ≤
        2 * twoBarRecDp x * twoBarE1Hi x * twoBarAHi x := by
      calc _ ≤ |twoBarRecD0 x * (twoBarNewmarkDispl twoBarDt 1 x 0 - twoBarSteadyDispl x 1) *
            (twoBarNewmarkDispl twoBarDt 0 x 0 - twoBarSteadyDispl x 0)| := le_abs_self _
        _ = |twoBarRecD0 x| * |twoBarNewmarkDispl twoBarDt 1 x 0 - twoBarSteadyDispl x 1| *
            |twoBarNewmarkDispl twoBarDt 0 x 0 - twoBarSteadyDispl x 0| := by rw [abs_mul, abs_mul]
        _ ≤ (2 * twoBarRecDp x) * twoBarE1Hi x * twoBarAHi x := by gcongr
        _ = 2 * twoBarRecDp x * twoBarE1Hi x * twoBarAHi x := by ring
    have hsq1 : (twoBarNewmarkDispl twoBarDt 1 x 0 - twoBarSteadyDispl x 1) ^ 2 ≤
        twoBarE1Hi x ^ 2 := by
      rw [← sq_abs (twoBarNewmarkDispl twoBarDt 1 x 0 - twoBarSteadyDispl x 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) he1_bd 2
    have hsq0 : (twoBarNewmarkDispl twoBarDt 0 x 0 - twoBarSteadyDispl x 0) ^ 2 ≤
        twoBarAHi x ^ 2 := by
      rw [← sq_abs (twoBarNewmarkDispl twoBarDt 0 x 0 - twoBarSteadyDispl x 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) he0_bd 2
    linarith [mul_le_mul_of_nonneg_left hsq1 hDp_pos.le,
      mul_le_mul_of_nonneg_left hsq0 hDm.le, hcross]
  have hr_pow : (twoBarRecDm x / twoBarRecDp x) ^ 999 < 2 / 10 ^ 12 := r_pow_999_lt hr_lo hr_hi
  have he_window : ∀ j : Fin 11,
      |twoBarNewmarkDispl twoBarDt (1000 + j.1) x 0 - twoBarSteadyDispl x (1000 + j.1)| ≤
        1 / 10000 := fun j ↦ by
    have hb1 := twoBarError_bound hx₀ hx₁ hDm hdisc (1000 + j.1) (by omega) hDp_ge
    have hfac_nonneg : 0 ≤ 4 * twoBarRecDm x / (1600 * twoBarMass x * twoBarStiffness x - 4) := by
      positivity
    have hE1_nonneg : 0 ≤ twoBarHomogEnergy x
        (twoBarNewmarkDispl twoBarDt 1 x 0 - twoBarSteadyDispl x 1)
        (twoBarNewmarkDispl twoBarDt 0 x 0 - twoBarSteadyDispl x 0) :=
      nonneg_of_mul_nonneg_right
        (by rw [twoBarHomogEnergy_coercive]; positivity) (by linarith)
    have hb2 : (twoBarNewmarkDispl twoBarDt (1000 + j.1) x 0 -
        twoBarSteadyDispl x (1000 + j.1)) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := by
      calc (twoBarNewmarkDispl twoBarDt (1000 + j.1) x 0 - twoBarSteadyDispl x (1000 + j.1)) ^ 2
          ≤ (4 * twoBarRecDm x / (1600 * twoBarMass x * twoBarStiffness x - 4)) *
              (twoBarRecDm x / twoBarRecDp x) ^ 999 *
              twoBarHomogEnergy x
                (twoBarNewmarkDispl twoBarDt 1 x 0 - twoBarSteadyDispl x 1)
                (twoBarNewmarkDispl twoBarDt 0 x 0 - twoBarSteadyDispl x 0) := hb1
        _ ≤ (4 * twoBarRecDm x / (1600 * twoBarMass x * twoBarStiffness x - 4)) *
              (2 / 10 ^ 12) *
              (twoBarRecDp x * twoBarE1Hi x ^ 2 +
                2 * twoBarRecDp x * twoBarE1Hi x * twoBarAHi x +
                twoBarRecDm x * twoBarAHi x ^ 2) := by gcongr
        _ ≤ (1 / 10000 : ℝ) ^ 2 := hE_bd
    exact abs_le.2 (abs_le_of_sq_le_sq' hb2 (by norm_num))
  have hobj_eq : (twoBarDynProgram twoBarDt 1000 1010).obj x =
      (1 / 5) * twoBarStiffness x *
        ∑ j : Fin 11, (twoBarNewmarkDispl twoBarDt (1000 + j.1) x 0) ^ 2 := by
    rw [twoBarDynProgram_def, dynResponseProgram_def, responseProgram_obj, twoBarComplianceObj_def]
    rw [sum_twoBarWindow_1000_1010
      (fun m ↦ twoBarStiffness x * (twoBarNewmarkDispl twoBarDt m x 0) ^ 2)]
    rw [twoBarDt_def, ← Finset.mul_sum]; ring
  set ss := (1 / 5) * twoBarStiffness x * (6 * twoBarSteadyA x ^ 2 + 5 * twoBarSteadyB x ^ 2)
  have hss_eq : ss = (1 / 5) * twoBarStiffness x *
      ∑ j : Fin 11, (twoBarSteadyDispl x (1000 + j.1)) ^ 2 := by
    have hsum : ∑ j : Fin 11, (twoBarSteadyDispl x (1000 + j.1)) ^ 2 =
        6 * twoBarSteadyA x ^ 2 + 5 * twoBarSteadyB x ^ 2 := by
      have hsh : ∀ j : Fin 11, twoBarSteadyDispl x (1000 + j.1) =
          twoBarSteadyA x * Real.cos (j.1 * (Real.pi / 10)) +
            twoBarSteadyB x * Real.sin (j.1 * (Real.pi / 10)) := fun j ↦ by
        rw [twoBarSteadyDispl, (trig_shift_1000 j).1, (trig_shift_1000 j).2]
      simp_rw [hsh]; exact sum_fin11_trig_sq _ _
    rw [hsum]
  have herr_bd : |(twoBarDynProgram twoBarDt 1000 1010).obj x - ss| ≤ twoBarErrHi x := by
    rw [hobj_eq, hss_eq, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / 5 * twoBarStiffness x), ← Finset.sum_sub_distrib,
      twoBarErrHi]
    have hterm : ∀ j : Fin 11,
        |(twoBarNewmarkDispl twoBarDt (1000 + j.1) x 0) ^ 2 -
            (twoBarSteadyDispl x (1000 + j.1)) ^ 2| ≤
          2 * (twoBarAHi x + twoBarBHi x) / 10000 + 1 / 10 ^ 8 := fun j ↦ by
      set a := twoBarSteadyDispl x (1000 + j.1)
      set e := twoBarNewmarkDispl twoBarDt (1000 + j.1) x 0 - twoBarSteadyDispl x (1000 + j.1)
      have ha_bd : |a| ≤ twoBarAHi x + twoBarBHi x := by
        dsimp only [a]; rw [twoBarSteadyDispl, (trig_shift_1000 j).1, (trig_shift_1000 j).2]
        calc |twoBarSteadyA x * Real.cos (j.1 * (Real.pi / 10)) +
                twoBarSteadyB x * Real.sin (j.1 * (Real.pi / 10))|
            ≤ |twoBarSteadyA x| * |Real.cos _| + |twoBarSteadyB x| * |Real.sin _| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ twoBarAHi x * 1 + twoBarBHi x * 1 :=
              add_le_add (mul_le_mul hA_bd (Real.abs_cos_le_one _) (abs_nonneg _) hA_nonneg)
                (mul_le_mul hB_bd (Real.abs_sin_le_one _) (abs_nonneg _) hB_nonneg)
          _ = twoBarAHi x + twoBarBHi x := by ring
      rw [show (twoBarNewmarkDispl twoBarDt (1000 + j.1) x 0) ^ 2 - a ^ 2 = 2 * a * e + e ^ 2
        from by dsimp only [e]; ring]
      calc |2 * a * e + e ^ 2|
          ≤ |2 * a * e| + |e ^ 2| := abs_add_le _ _
        _ = 2 * |a| * |e| + |e| ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_sq, ← sq_abs]
        _ ≤ 2 * (twoBarAHi x + twoBarBHi x) * (1 / 10000) + (1 / 10000) ^ 2 := by
            gcongr <;> exact he_window j
        _ = 2 * (twoBarAHi x + twoBarBHi x) / 10000 + 1 / 10 ^ 8 := by ring
    calc 1 / 5 * twoBarStiffness x *
          |∑ j : Fin 11, ((twoBarNewmarkDispl twoBarDt (1000 + j.1) x 0) ^ 2 -
            (twoBarSteadyDispl x (1000 + j.1)) ^ 2)|
        ≤ 1 / 5 * twoBarStiffness x *
            ∑ j : Fin 11, |(twoBarNewmarkDispl twoBarDt (1000 + j.1) x 0) ^ 2 -
              (twoBarSteadyDispl x (1000 + j.1)) ^ 2| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ 1 / 5 * twoBarStiffness x *
            ∑ _j : Fin 11, (2 * (twoBarAHi x + twoBarBHi x) / 10000 + 1 / 10 ^ 8) := by
          gcongr with j; exact hterm j
      _ = 1 / 5 * twoBarStiffness x * 11 * (2 * (twoBarAHi x + twoBarBHi x) / 10000 +
            1 / 10 ^ 8) := by simp; ring
  have hss_alg : ss = (1 / 5) * twoBarStiffness x * 4 * (1 + Real.cos (Real.pi / 10)) ^ 2 *
      (6 * twoBarQ ^ 2 + 5 * (-twoBarP x) ^ 2) / (twoBarP x ^ 2 + twoBarQ ^ 2) ^ 2 := by
    dsimp only [ss]; rw [twoBarSteadyA, twoBarSteadyB]
    field_simp [hden_pos.ne']; ring
  have hss_lo : twoBarSsLo x ≤ ss := by
    rw [twoBarSsLo, hss_alg]
    refine div_le_div₀ (by positivity) ?_ (pow_pos hden_pos 2)
      (pow_le_pow_left₀ hden_pos.le hden_bd.2 2)
    have h1 : (1 + 951 / 1000 : ℝ) ^ 2 ≤ (1 + Real.cos (Real.pi / 10)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h2 : 6 * (2 * (309 / 1000)) ^ 2 + 5 * (-twoBarPHi x) ^ 2 ≤
        6 * twoBarQ ^ 2 + 5 * (-twoBarP x) ^ 2 := by
      have hsqQ : (2 * (309 / 1000)) ^ 2 ≤ twoBarQ ^ 2 := pow_le_pow_left₀ (by norm_num) hQ_bd.1 2
      have hsqP : (-twoBarPHi x) ^ 2 ≤ (-twoBarP x) ^ 2 :=
        pow_le_pow_left₀ hP_hi_pos.le habsP_lo 2
      linarith
    gcongr
  have hss_hi : ss ≤ twoBarSsHi x := by
    rw [twoBarSsHi, hss_alg]
    refine div_le_div₀ (by positivity) ?_ (pow_pos hden_lo_pos 2)
      (pow_le_pow_left₀ hden_lo_pos.le hden_bd.1 2)
    have h1 : (1 + Real.cos (Real.pi / 10)) ^ 2 ≤ (1 + 9512 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : 6 * twoBarQ ^ 2 + 5 * (-twoBarP x) ^ 2 ≤
        6 * (2 * (30925 / 100000)) ^ 2 + 5 * (-twoBarPLo x) ^ 2 := by
      have hsqQ : twoBarQ ^ 2 ≤ (2 * (30925 / 100000)) ^ 2 :=
        pow_le_pow_left₀ hQ_pos.le hQ_bd.2 2
      have hsqP : (-twoBarP x) ^ 2 ≤ (-twoBarPLo x) ^ 2 :=
        pow_le_pow_left₀ hP_neg'.le habsP_hi 2
      linarith
    gcongr
  have h1 := (abs_sub_le_iff.1 herr_bd).1
  have h2 := (abs_sub_le_iff.1 herr_bd).2
  exact ⟨by linarith, by linarith⟩

private lemma twoBar_bounds_of_coords {x : EuclideanSpace ℝ (Fin 2)} {a b lo hi : ℝ}
    (hx0 : x 0 = a) (hx1 : x 1 = b)
    (hc : TwoBarWindow1000Check (WithLp.toLp 2 ![a, b]) lo hi) :
    lo ≤ (twoBarDynProgram twoBarDt 1000 1010).obj x ∧
      (twoBarDynProgram twoBarDt 1000 1010).obj x ≤ hi := by
  have heq : x = WithLp.toLp 2 ![a, b] := by
    ext i; fin_cases i
    · simp [hx0]
    · simp [hx1]
  rw [heq]; exact twoBarDynProgram_1000_1010_bounds hc

private lemma window1000_nonzero_of_obj_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < (twoBarDynProgram twoBarDt 1000 1010).obj x) :
    ∃ k : TwoBarWindow 1000 1010, twoBarNewmarkDispl twoBarDt k.1.1 x 0 ≠ 0 := by
  by_contra hnot; push Not at hnot
  have hzero : (twoBarDynProgram twoBarDt 1000 1010).obj x = 0 := by
    rw [twoBarDynProgram_def, dynResponseProgram_def, responseProgram_obj, twoBarComplianceObj_def]
    have hsum : ∑ k : TwoBarWindow 1000 1010,
        twoBarStiffness x * (twoBarNewmarkDispl twoBarDt k.1.1 x 0) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hnot k]; norm_num
    rw [hsum, mul_zero]
  linarith

private lemma twoBarInitDesign_obj1000_gt_3 :
    (3 : ℝ) ≤ (twoBarDynProgram twoBarDt 1000 1010).obj twoBarInitDesign := by
  refine (twoBar_bounds_of_coords (lo := 3) (hi := 4)
    twoBarInitDesign_apply_zero twoBarInitDesign_apply_one ?_).1
  simp only [TwoBarWindow1000Check, twoBarPLo, twoBarPHi, twoBarDenLo, twoBarDenHi, twoBarAHi,
    twoBarBHi, twoBarE1Hi, twoBarErrHi, twoBarSsLo, twoBarSsHi, twoBarRecDp_def, twoBarRecD0_def,
    twoBarRecDm_def, twoBarMass_def, twoBarStiffness_def]
  norm_num

private lemma twoBarOptDesign_obj1000_bounds :
    (8 / 10 : ℝ) ≤ (twoBarDynProgram twoBarDt 1000 1010).obj twoBarOptDesign ∧
      (twoBarDynProgram twoBarDt 1000 1010).obj twoBarOptDesign ≤ 9 / 10 := by
  refine twoBar_bounds_of_coords twoBarOptDesign_apply_zero twoBarOptDesign_apply_one ?_
  simp only [TwoBarWindow1000Check, twoBarPLo, twoBarPHi, twoBarDenLo, twoBarDenHi, twoBarAHi,
    twoBarBHi, twoBarE1Hi, twoBarErrHi, twoBarSsLo, twoBarSsHi, twoBarRecDp_def, twoBarRecD0_def,
    twoBarRecDm_def, twoBarMass_def, twoBarStiffness_def]
  norm_num

private lemma twoBarEslDesign_obj1000_bounds :
    (66 / 10 : ℝ) ≤ (twoBarDynProgram twoBarDt 1000 1010).obj twoBarEslDesign ∧
      (twoBarDynProgram twoBarDt 1000 1010).obj twoBarEslDesign ≤ 72 / 10 := by
  refine twoBar_bounds_of_coords twoBarEslDesign_apply_zero twoBarEslDesign_apply_one ?_
  simp only [TwoBarWindow1000Check, twoBarPLo, twoBarPHi, twoBarDenLo, twoBarDenHi, twoBarAHi,
    twoBarBHi, twoBarE1Hi, twoBarErrHi, twoBarSsLo, twoBarSsHi, twoBarRecDp_def, twoBarRecD0_def,
    twoBarRecDm_def, twoBarMass_def, twoBarStiffness_def]
  norm_num

/-- Nonzero dynamic response on the Section 5.1 window `s_t = 1000, n_t = 1010` at
`twoBarInitDesign`. -/
theorem exists_twoBarNewmarkDispl_ne_zero_window1000_initDesign :
    ∃ k : TwoBarWindow 1000 1010, twoBarNewmarkDispl twoBarDt k.1.1 twoBarInitDesign 0 ≠ 0 :=
  window1000_nonzero_of_obj_pos (by linarith [twoBarInitDesign_obj1000_gt_3])

/-- Nonzero dynamic response on the Section 5.1 window `s_t = 1000, n_t = 1010` at
`twoBarOptDesign`. -/
theorem exists_twoBarNewmarkDispl_ne_zero_window1000_optDesign :
    ∃ k : TwoBarWindow 1000 1010, twoBarNewmarkDispl twoBarDt k.1.1 twoBarOptDesign 0 ≠ 0 :=
  window1000_nonzero_of_obj_pos (by linarith [twoBarOptDesign_obj1000_bounds.1])

/-- Nonzero dynamic response on the Section 5.1 window `s_t = 1000, n_t = 1010` at
`twoBarEslDesign`. -/
theorem exists_twoBarNewmarkDispl_ne_zero_window1000_eslDesign :
    ∃ k : TwoBarWindow 1000 1010, twoBarNewmarkDispl twoBarDt k.1.1 twoBarEslDesign 0 ≠ 0 :=
  window1000_nonzero_of_obj_pos (by linarith [twoBarEslDesign_obj1000_bounds.1])

/-- **ESL collapse on the Section 5.1 window `s_t = 1000, n_t = 1010, dt = twoBarDt`**. -/
theorem twoBarEsl_outerIterSeq_collapse_window1000
    (step : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hstep : ∀ xW ∈ twoBarFeasibleSet,
      step xW ∈ twoBarFeasibleSet ∧
        IsMinOn (twoBarEslProgram twoBarDt 1000 1010 xW).obj twoBarFeasibleSet (step xW)) :
    outerIterSeq step twoBarOptDesign 1 = twoBarEslDesign ∧
      outerIterSeq step twoBarOptDesign 1 ≠ twoBarOptDesign ∧
      outerIterSeq step twoBarOptDesign 2 = twoBarEslDesign ∧
      ∀ ε : ℝ, 0 ≤ ε →
        IsWithinStoppingTol ε (outerIterSeq step twoBarOptDesign 2)
          (outerIterSeq step twoBarOptDesign 1) :=
  twoBarEsl_outerIterSeq_collapse twoBarDt_pos 1000 1010
    exists_twoBarNewmarkDispl_ne_zero_window1000_optDesign
    exists_twoBarNewmarkDispl_ne_zero_window1000_eslDesign step hstep

/-- **2-iteration ESL collapse from `twoBarInitDesign = (0.2, 0.2)` on the Section 5.1 window
`s_t = 1000, n_t = 1010, dt = twoBarDt`**: for any feasible global ESL step map `step`,
iterating from `twoBarInitDesign` jumps to `twoBarEslDesign = (0.85, 0.1)` at step 1, remains at
`twoBarEslDesign` at step 2, satisfies `IsWithinStoppingTol ε` for every `ε ≥ 0`, and certifies
`IsFirstRepairedStop ε step twoBarInitDesign 1` (`W = 1`) whenever
`0 ≤ ε < ‖twoBarEslDesign - twoBarInitDesign‖`. -/
theorem twoBarEsl_outerIterSeq_collapse_init_window1000
    (step : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hstep : ∀ xW ∈ twoBarFeasibleSet,
      step xW ∈ twoBarFeasibleSet ∧
        IsMinOn (twoBarEslProgram twoBarDt 1000 1010 xW).obj twoBarFeasibleSet (step xW)) :
    outerIterSeq step twoBarInitDesign 1 = twoBarEslDesign ∧
      outerIterSeq step twoBarInitDesign 1 ≠ twoBarInitDesign ∧
      outerIterSeq step twoBarInitDesign 2 = twoBarEslDesign ∧
      (∀ ε : ℝ, 0 ≤ ε →
        IsWithinStoppingTol ε (outerIterSeq step twoBarInitDesign 2)
          (outerIterSeq step twoBarInitDesign 1)) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε < ‖twoBarEslDesign - twoBarInitDesign‖ →
        IsFirstRepairedStop ε step twoBarInitDesign 1) :=
  twoBarEsl_outerIterSeq_collapse_from_init twoBarDt_pos 1000 1010
    exists_twoBarNewmarkDispl_ne_zero_window1000_initDesign
    exists_twoBarNewmarkDispl_ne_zero_window1000_eslDesign step hstep

/-- Unconditional witness of 2-iteration ESL collapse and `IsFirstRepairedStop ... 1` on the
Section 5.1 window `s_t = 1000, n_t = 1010, dt = twoBarDt` for the explicit solver map
`twoBarEslStep twoBarDt 1000 1010`, including the concrete tolerance `ε = 1 / 2`
(`0 ≤ 1 / 2 < ‖twoBarEslDesign - twoBarInitDesign‖`). -/
theorem twoBarEslStep_outerIterSeq_collapse_init_window1000 :
    outerIterSeq (twoBarEslStep twoBarDt 1000 1010) twoBarInitDesign 1 = twoBarEslDesign ∧
      outerIterSeq (twoBarEslStep twoBarDt 1000 1010) twoBarInitDesign 1 ≠ twoBarInitDesign ∧
      outerIterSeq (twoBarEslStep twoBarDt 1000 1010) twoBarInitDesign 2 = twoBarEslDesign ∧
      (∀ ε : ℝ, 0 ≤ ε →
        IsWithinStoppingTol ε
          (outerIterSeq (twoBarEslStep twoBarDt 1000 1010) twoBarInitDesign 2)
          (outerIterSeq (twoBarEslStep twoBarDt 1000 1010) twoBarInitDesign 1)) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε < ‖twoBarEslDesign - twoBarInitDesign‖ →
        IsFirstRepairedStop ε (twoBarEslStep twoBarDt 1000 1010) twoBarInitDesign 1) ∧
      IsFirstRepairedStop (1 / 2 : ℝ)
        (twoBarEslStep twoBarDt 1000 1010) twoBarInitDesign 1 := by
  have hcol := twoBarEsl_outerIterSeq_collapse_init_window1000
    (twoBarEslStep twoBarDt 1000 1010) (twoBarEslStep_spec twoBarDt_pos 1000 1010)
  refine ⟨hcol.1, hcol.2.1, hcol.2.2.1, hcol.2.2.2.1, hcol.2.2.2.2,
    hcol.2.2.2.2 (1 / 2) (by norm_num) ?_⟩
  have hdist_sq : (1 / 2 : ℝ) ^ 2 < ‖twoBarEslDesign - twoBarInitDesign‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      twoBarEslDesign_apply_zero, twoBarInitDesign_apply_zero,
      twoBarEslDesign_apply_one, twoBarInitDesign_apply_one]
    norm_num
  have hnorm_nonneg : 0 ≤ ‖twoBarEslDesign - twoBarInitDesign‖ := norm_nonneg _
  nlinarith

/-- **Failure of ESL to recognize `twoBarOptDesign` on the exact Section 5.1 window
`t ∈ [200, 202]` (`s_t = 1000, n_t = 1010, dt = twoBarDt`)**: `twoBarOptDesign = (0.1, 0.6)` admits
NO KKT multipliers for `twoBarEslProgram twoBarDt 1000 1010 twoBarOptDesign`. -/
theorem not_exists_kkt_twoBarEslProgram_1000_1010_optDesign :
    ¬ ∃ (μ : Empty → ℝ) (lam : Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ),
      (twoBarEslProgram twoBarDt 1000 1010 twoBarOptDesign).IsKKTPoint
        twoBarOptDesign μ lam := by
  rintro ⟨μ, lam, hkkt⟩
  have hmin := isMinOn_twoBarEslProgram_of_isKKTPoint twoBarDt_pos.le 1000 1010
    twoBarOptDesign hkkt
  have hlt := twoBarEslProgram_strictMin_twoBarEslDesign twoBarDt_pos 1000 1010
    (by simp) (by simp) exists_twoBarNewmarkDispl_ne_zero_window1000_optDesign
    twoBarOptDesign twoBarOptDesign_mem_feasibleSet twoBarEslDesign_ne_twoBarOptDesign.symm
  exact absurd (hmin twoBarEslDesign_mem_feasibleSet) (not_le.mpr hlt)

/-- **Strict objective superiority on the Section 5.1 window `t ∈ [200, 202]`**:
`twoBarOptDesign = (0.1, 0.6)` achieves strictly lower dynamic compliance (`≤ 0.9`) than
`twoBarEslDesign = (0.85, 0.1)` (`≥ 6.6`). -/
theorem twoBarDynProgram_1000_1010_opt_lt_esl :
    (twoBarDynProgram twoBarDt 1000 1010).obj twoBarOptDesign <
      (twoBarDynProgram twoBarDt 1000 1010).obj twoBarEslDesign := by
  linarith [twoBarOptDesign_obj1000_bounds.2, twoBarEslDesign_obj1000_bounds.1]

/-- **Non-convexity of the reduced dynamic compliance on the exact Section 5.1 window
`s_t = 1000, n_t = 1010, dt = twoBarDt` (`t ∈ [200, 202]`)**: witnessed by the feasible points
`(0.1, 0.1)` and `(0.85, 0.1)` and their midpoint `(0.475, 0.1)` in `twoBarFeasibleSet`. -/
theorem not_convexOn_twoBarDynProgram_1000_1010 :
    ¬ ConvexOn ℝ twoBarFeasibleSet (twoBarDynProgram twoBarDt 1000 1010).obj := by
  intro hconv
  let c1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 10, 1 / 10]
  have hc1_mem : c1 ∈ twoBarFeasibleSet := by
    rw [mem_twoBarFeasibleSet_iff, twoBarVolumeCon_eq]
    exact ⟨by norm_num [c1],
      fun i ↦ by fin_cases i <;> simp [c1, twoBarXMin_def, twoBarXMax_def] <;> norm_num⟩
  have hc1_0 : c1 0 = 1 / 10 := rfl
  have hc1_1 : c1 1 = 1 / 10 := rfl
  have hc1_bd : (twoBarDynProgram twoBarDt 1000 1010).obj c1 ≤ 41 / 10 := by
    refine (twoBar_bounds_of_coords hc1_0 hc1_1 (lo := 3) (hi := 41 / 10) ?_).2
    simp only [TwoBarWindow1000Check, twoBarPLo, twoBarPHi, twoBarDenLo, twoBarDenHi, twoBarAHi,
      twoBarBHi, twoBarE1Hi, twoBarErrHi, twoBarSsLo, twoBarSsHi, twoBarRecDp_def, twoBarRecD0_def,
      twoBarRecDm_def, twoBarMass_def, twoBarStiffness_def]
    norm_num
  let mid : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • c1 + (1 / 2 : ℝ) • twoBarEslDesign
  have hmid0 : mid 0 = 19 / 40 := by dsimp only [mid, c1]; simp; norm_num
  have hmid1 : mid 1 = 1 / 10 := by dsimp only [mid, c1]; simp; norm_num
  have hmid_bd : (66 / 10 : ℝ) ≤ (twoBarDynProgram twoBarDt 1000 1010).obj mid := by
    refine (twoBar_bounds_of_coords hmid0 hmid1 (lo := 66 / 10) (hi := 72 / 10) ?_).1
    simp only [TwoBarWindow1000Check, twoBarPLo, twoBarPHi, twoBarDenLo, twoBarDenHi, twoBarAHi,
      twoBarBHi, twoBarE1Hi, twoBarErrHi, twoBarSsLo, twoBarSsHi, twoBarRecDp_def, twoBarRecD0_def,
      twoBarRecDm_def, twoBarMass_def, twoBarStiffness_def]
    norm_num
  have hineq := hconv.2 hc1_mem twoBarEslDesign_mem_feasibleSet
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change (twoBarDynProgram twoBarDt 1000 1010).obj mid ≤
    (1 / 2 : ℝ) * (twoBarDynProgram twoBarDt 1000 1010).obj c1 +
      (1 / 2 : ℝ) * (twoBarDynProgram twoBarDt 1000 1010).obj twoBarEslDesign at hineq
  linarith [twoBarEslDesign_obj1000_bounds.2]

end MultiStepWindow

end

end Papers.arxiv_2508_07222
