module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzi Odani, "Repeated Eigenvalues Imply
   Nodes? A Problem of Planar Differential Equations", arXiv:2503.04109,
   https://arxiv.org/abs/2503.04109v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04109.Definitions
public import Papers.arxiv_2503_04109.NormalForms

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Puncture
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# The $C^1$ Repeated-Eigenvalue Focus Counterexample

Formalization of the planar $C^1$ nonlinear counterexample `\label{eqn:2}` from Section 1 and
Section 2 of Kenzi Odani's preprint *"Repeated Eigenvalues Imply Nodes? A Problem of Planar
Differential Equations"* (`arXiv:2503.04109v1`), showing that dropping the distinct-eigenvalue
hypothesis allows a $C^1$ system with repeated eigenvalues $\lambda_1 = \lambda_2 = -1$ whose
equilibrium at the origin is an attracting focus rather than a node. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_04109.odaniCounterexampleField`: the planar vector field
  $f_\varepsilon(x, y) = \begin{bmatrix} -1 & 0 \\ \varepsilon & -1 \end{bmatrix}
  \begin{bmatrix} x \\ y \end{bmatrix} - \frac{2}{\ln(x^2 + y^2)}
  \begin{bmatrix} -y \\ x \end{bmatrix}$ (extended by $0$ at the origin).
* `odaniCounterexampleField_zero`, `isEquilibrium_odaniCounterexampleField`,
  `odaniCounterexampleField_apply_ne`: evaluation at `0` and away from `0` in both the `ln ‖v‖`
  and `ln (v 0 ^ 2 + v 1 ^ 2)` forms.
* `odaniCounterexampleField_contDiffOn`, `hasFDerivAt_odaniCounterexampleField_zero`,
  `jacobianMatrix_odaniCounterexampleField`,
  `hasEigenvalues_jacobianMatrix_odaniCounterexampleField`: $C^1$ regularity on the open unit ball
  and repeated eigenvalues `-1, -1` of the Jacobian at the origin.
* `isAttractingEquilibrium_odaniCounterexampleField`, `isAttractingFocus_odaniCounterexampleField`,
  `isFocus_odaniCounterexampleField`, `not_isNode_odaniCounterexampleField`: proof that for
  `0 ≤ ε < 2`, `0` is an attracting focus (and not a node).
* `example_counterexample`: combined counterexample theorem.

## Source correspondence

- `main.tex` (`arXiv:2503.04109v1`):
  - Example `\label{eqn:2}` (lines 238–249) and Proof of Example (lines 283–326).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set Topology WithLp
open scoped intervalIntegral NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_04109

/-! ### 1. Definition and Coordinate Formulas -/

/-- The $C^1$ planar vector field on $\mathbb{R}^2$ given away from $0$ by
$v \mapsto \begin{bmatrix} -1 & 0 \\ \varepsilon & -1 \end{bmatrix} v -
\frac{2}{\ln(x^2 + y^2)} \begin{bmatrix} -y \\ x \end{bmatrix}$ and by $0$ at the origin. -/
noncomputable def odaniCounterexampleField (ε : ℝ) (v : E2) : E2 :=
  if v = 0 then 0
  else
    Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 0; ε, -1] v -
      (1 / Real.log ‖v‖) • rot90CLM v

/-- Defining equation for `odaniCounterexampleField`. -/
theorem odaniCounterexampleField_def (ε : ℝ) (v : E2) :
    odaniCounterexampleField ε v =
      if v = 0 then 0
      else
        Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 0; ε, -1] v -
          (1 / Real.log ‖v‖) • rot90CLM v := rfl

@[simp, grind =]
theorem odaniCounterexampleField_zero (ε : ℝ) : odaniCounterexampleField ε 0 = 0 := by
  simp [odaniCounterexampleField_def]

/-- The origin is an equilibrium of `odaniCounterexampleField ε` for every `ε : ℝ`. -/
theorem isEquilibrium_odaniCounterexampleField (ε : ℝ) :
    IsEquilibrium (odaniCounterexampleField ε) 0 := by
  rw [isEquilibrium_iff, odaniCounterexampleField_zero]

private lemma norm_sq_eq_sq_add_sq (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inv_log_norm_eq_two_div_log_norm_sq (v : E2) :
    1 / Real.log ‖v‖ = 2 / Real.log (‖v‖ ^ 2) := by
  rw [Real.log_pow, Nat.cast_two]
  by_cases h : Real.log ‖v‖ = 0
  · simp [h]
  · field_simp [h]

/-- Away from the origin, `odaniCounterexampleField ε v` coincides with both the `Real.log ‖v‖`
form and the explicit `2 / Real.log (v 0 ^ 2 + v 1 ^ 2)` coordinate form. -/
theorem odaniCounterexampleField_apply_ne {ε : ℝ} {v : E2} (hv : v ≠ 0) :
    odaniCounterexampleField ε v =
        Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 0; ε, -1] v -
          (1 / Real.log ‖v‖) • rot90CLM v ∧
      odaniCounterexampleField ε v =
        Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 0; ε, -1] v -
          (2 / Real.log (v 0 ^ 2 + v 1 ^ 2)) • rot90CLM v := by
  have h1 : odaniCounterexampleField ε v =
      Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 0; ε, -1] v -
        (1 / Real.log ‖v‖) • rot90CLM v := by
    rw [odaniCounterexampleField_def, ite_eq_right hv]
  refine ⟨h1, ?_⟩
  rw [h1, ← norm_sq_eq_sq_add_sq v, inv_log_norm_eq_two_div_log_norm_sq v]

/-- Coordinate `0` of `odaniCounterexampleField ε v` for `v ≠ 0`. -/
theorem odaniCounterexampleField_apply_zero_ne {ε : ℝ} {v : E2} (hv : v ≠ 0) :
    odaniCounterexampleField ε v 0 =
      -v 0 + (2 / Real.log (v 0 ^ 2 + v 1 ^ 2)) * v 1 := by
  rw [(odaniCounterexampleField_apply_ne hv).2]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rot90CLM_apply_zero,
    Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Coordinate `1` of `odaniCounterexampleField ε v` for `v ≠ 0`. -/
theorem odaniCounterexampleField_apply_one_ne {ε : ℝ} {v : E2} (hv : v ≠ 0) :
    odaniCounterexampleField ε v 1 =
      ε * v 0 - v 1 - (2 / Real.log (v 0 ^ 2 + v 1 ^ 2)) * v 0 := by
  rw [(odaniCounterexampleField_apply_ne hv).2]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rot90CLM_apply_one,
    Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-! ### 2. $C^1$ Regularity on the Open Unit Ball and Jacobian at `0` -/

private noncomputable def counterexampleNonlinAux (v : E2) : E2 :=
  (2 / Real.log (‖v‖ ^ 2)) • rot90CLM v

private noncomputable def counterexampleNonlin (v : E2) : E2 :=
  if v = 0 then 0 else counterexampleNonlinAux v

private lemma odaniCounterexampleField_eq_lin_sub (ε : ℝ) (v : E2) :
    odaniCounterexampleField ε v =
      Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 0; ε, -1] v - counterexampleNonlin v := by
  by_cases hv : v = 0
  · subst hv
    simp [counterexampleNonlin]
  · rw [(odaniCounterexampleField_apply_ne hv).1, inv_log_norm_eq_two_div_log_norm_sq v]
    simp [counterexampleNonlin, counterexampleNonlinAux, hv]

private lemma log_norm_sq_neg_of_mem_ball_punctured {v : E2}
    (hv : v ∈ Metric.ball (0 : E2) 1 \ {0}) :
    Real.log (‖v‖ ^ 2) < 0 := by
  have hv0 : v ≠ 0 := hv.2
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hv_lt : ‖v‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hv.1
  have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
  have hsq_lt : ‖v‖ ^ 2 < 1 := by nlinarith
  exact Real.log_neg hsq_pos hsq_lt

private lemma contDiffAt_counterexampleNonlinAux {v : E2}
    (hv : v ∈ Metric.ball (0 : E2) 1 \ {0}) :
    ContDiffAt ℝ 1 counterexampleNonlinAux v := by
  have hv0 : v ≠ 0 := hv.2
  have hsq_ne : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv0)).ne'
  have hlog_ne : Real.log (‖v‖ ^ 2) ≠ 0 := (log_norm_sq_neg_of_mem_ball_punctured hv).ne
  have hsq_cd : ContDiffAt ℝ 1 (fun w : E2 ↦ ‖w‖ ^ 2) v :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hlog_cd : ContDiffAt ℝ 1 (fun w : E2 ↦ Real.log (‖w‖ ^ 2)) v :=
    hsq_cd.log hsq_ne
  have hscalar_cd : ContDiffAt ℝ 1 (fun w : E2 ↦ 2 / Real.log (‖w‖ ^ 2)) v :=
    contDiffAt_const.div hlog_cd hlog_ne
  exact hscalar_cd.smul rot90CLM.contDiff.contDiffAt

private lemma contDiffAt_counterexampleNonlin_punctured {v : E2}
    (hv : v ∈ Metric.ball (0 : E2) 1 \ {0}) :
    ContDiffAt ℝ 1 counterexampleNonlin v := by
  refine (contDiffAt_counterexampleNonlinAux hv).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hv.2] with w hw
  simp [counterexampleNonlin, show w ≠ 0 from hw]

private lemma tendsto_log_norm_nhdsNE_zero :
    Filter.Tendsto (fun v : E2 ↦ Real.log ‖v‖) (𝓝[≠] 0) Filter.atBot := by
  have hnorm : Filter.Tendsto (norm : E2 → ℝ) (𝓝[≠] 0) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [norm_zero] using
        ((continuous_norm : Continuous (norm : E2 → ℝ)).continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun v hv ↦ norm_pos_iff.mpr hv
  exact Real.tendsto_log_nhdsGT_zero.comp hnorm

private lemma tendsto_abs_log_norm_nhdsNE_zero :
    Filter.Tendsto (fun v : E2 ↦ |Real.log ‖v‖|) (𝓝[≠] 0) Filter.atTop := by
  have hneg : Filter.Tendsto (fun v : E2 ↦ -Real.log ‖v‖) (𝓝[≠] 0) Filter.atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_norm_nhdsNE_zero
  refine hneg.congr' ?_
  filter_upwards [tendsto_log_norm_nhdsNE_zero.eventually (eventually_le_atBot 0)] with v hv
  exact (abs_of_nonpos hv).symm

private lemma hasFDerivAt_counterexampleNonlin_zero :
    HasFDerivAt counterexampleNonlin (0 : E2 →L[ℝ] E2) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hinv_tend :
      Filter.Tendsto (fun v : E2 ↦ 1 / |Real.log ‖v‖|) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_abs_log_norm_nhdsNE_zero
  have hev_ne : ∀ᶠ v : E2 in 𝓝[≠] 0, 1 / |Real.log ‖v‖| ≤ c :=
    (hinv_tend.eventually (gt_mem_nhds hc)).mono fun _ h ↦ h.le
  filter_upwards [eventually_nhdsWithin_iff.mp hev_ne] with v hv
  simp only [zero_add]
  by_cases hv0 : v = 0
  · subst hv0
    simp [counterexampleNonlin]
  · have hbound : 1 / |Real.log ‖v‖| ≤ c := hv hv0
    have hnorm : ‖counterexampleNonlin v - counterexampleNonlin 0 - (0 : E2 →L[ℝ] E2) v‖ =
        (1 / |Real.log ‖v‖|) * ‖v‖ := by
      simp only [counterexampleNonlin, ↓reduceIte, ite_eq_right hv0, sub_zero, zero_apply,
        counterexampleNonlinAux, ← inv_log_norm_eq_two_div_log_norm_sq v, norm_smul,
        norm_rot90CLM, Real.norm_eq_abs, abs_div, abs_one]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg v)

private noncomputable def counterexampleNonlinDeriv (v : E2) : E2 →L[ℝ] E2 :=
  (2 / Real.log (‖v‖ ^ 2)) • rot90CLM +
    ((-(4 / (Real.log (‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2))) • innerSL ℝ v).smulRight (rot90CLM v)

private lemma hasFDerivAt_counterexampleNonlinAux {v : E2}
    (hv : v ∈ Metric.ball (0 : E2) 1 \ {0}) :
    HasFDerivAt counterexampleNonlinAux (counterexampleNonlinDeriv v) v := by
  have hv0 : v ≠ 0 := hv.2
  have hsq_ne : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv0)).ne'
  have hlog_ne : Real.log (‖v‖ ^ 2) ≠ 0 := (log_norm_sq_neg_of_mem_ball_punctured hv).ne
  have hsq : HasFDerivAt (fun w : E2 ↦ ‖w‖ ^ 2) (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hlog : HasFDerivAt (fun w : E2 ↦ Real.log (‖w‖ ^ 2))
      ((‖v‖ ^ 2)⁻¹ • (2 • innerSL ℝ v)) v := hsq.log hsq_ne
  have hinv : HasFDerivAt (fun w : E2 ↦ (Real.log (‖w‖ ^ 2))⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(Real.log (‖v‖ ^ 2) ^ 2)⁻¹)).comp
        ((‖v‖ ^ 2)⁻¹ • (2 • innerSL ℝ v))) v :=
    (hasFDerivAt_inv hlog_ne).comp v hlog
  have h2 : HasFDerivAt (fun w : E2 ↦ 2 / Real.log (‖w‖ ^ 2))
      ((-(4 / (Real.log (‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2))) • innerSL ℝ v) v := by
    have hmul : HasFDerivAt (fun w : E2 ↦ 2 * (Real.log (‖w‖ ^ 2))⁻¹)
        ((2 : ℝ) • ((ContinuousLinearMap.toSpanSingleton ℝ
          (-(Real.log (‖v‖ ^ 2) ^ 2)⁻¹)).comp ((‖v‖ ^ 2)⁻¹ • (2 • innerSL ℝ v)))) v :=
      hinv.const_mul 2
    refine hmul.congr_fderiv ?_
    ext u
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hlog_ne, hsq_ne]
    ring
  convert h2.smul (rot90CLM.hasFDerivAt (x := v)) using 1 <;> rfl

private lemma norm_fderiv_counterexampleNonlin_le {v : E2}
    (hv : v ∈ Metric.ball (0 : E2) 1 \ {0}) :
    ‖fderiv ℝ counterexampleNonlin v‖ ≤
      1 / |Real.log ‖v‖| + 1 / Real.log ‖v‖ ^ 2 := by
  have heq : counterexampleNonlin =ᶠ[𝓝 v] counterexampleNonlinAux := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hv.2] with w hw
    simp [counterexampleNonlin, show w ≠ 0 from hw]
  rw [heq.fderiv_eq, (hasFDerivAt_counterexampleNonlinAux hv).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have h1 : ‖(2 / Real.log (‖v‖ ^ 2)) • rot90CLM u‖ = (1 / |Real.log ‖v‖|) * ‖u‖ := by
    rw [← inv_log_norm_eq_two_div_log_norm_sq v, norm_smul, norm_rot90CLM, Real.norm_eq_abs,
      abs_div, abs_one]
  have h2 : ‖((-(4 / (Real.log (‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2))) • innerSL ℝ v).smulRight
      (rot90CLM v) u‖ ≤ (1 / Real.log ‖v‖ ^ 2) * ‖u‖ := by
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, norm_smul, norm_rot90CLM, Real.norm_eq_abs]
    have hlog2 : Real.log (‖v‖ ^ 2) ^ 2 = 4 * Real.log ‖v‖ ^ 2 := by
      rw [Real.log_pow, Nat.cast_two]; ring
    have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv.2
    have hinner : |⟪v, u⟫| ≤ ‖v‖ * ‖u‖ := abs_real_inner_le_norm v u
    have hcoeff : |-(4 / (Real.log (‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2))| =
        4 / (Real.log (‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
    calc |-(4 / (Real.log (‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2)) * ⟪v, u⟫| * ‖v‖
        = (4 / (Real.log (‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2)) * |⟪v, u⟫| * ‖v‖ := by
          rw [abs_mul, hcoeff]
      _ ≤ (4 / (Real.log (‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2)) * (‖v‖ * ‖u‖) * ‖v‖ := by gcongr
      _ = (1 / Real.log ‖v‖ ^ 2) * ‖u‖ := by
          rw [hlog2]
          by_cases hl : Real.log ‖v‖ = 0
          · simp [hl]
          · field_simp [hl, hv_ne]
  calc ‖counterexampleNonlinDeriv v u‖
      ≤ ‖(2 / Real.log (‖v‖ ^ 2)) • rot90CLM u‖ +
          ‖((-(4 / (Real.log (‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2))) • innerSL ℝ v).smulRight
            (rot90CLM v) u‖ := norm_add_le _ _
    _ ≤ (1 / |Real.log ‖v‖|) * ‖u‖ + (1 / Real.log ‖v‖ ^ 2) * ‖u‖ := add_le_add h1.le h2
    _ = (1 / |Real.log ‖v‖| + 1 / Real.log ‖v‖ ^ 2) * ‖u‖ := by ring

private lemma tendsto_fderiv_counterexampleNonlin_zero :
    Filter.Tendsto (fderiv ℝ counterexampleNonlin) (𝓝[≠] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Filter.Tendsto (fun v : E2 ↦ 1 / |Real.log ‖v‖|) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_abs_log_norm_nhdsNE_zero
  have h2 : Filter.Tendsto (fun v : E2 ↦ 1 / Real.log ‖v‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hsq : Filter.Tendsto (fun v : E2 ↦ (1 / |Real.log ‖v‖|) ^ 2) (𝓝[≠] 0) (𝓝 (0 ^ 2)) :=
      h1.pow 2
    simpa [one_div, sq_abs] using hsq
  have hsum : Filter.Tendsto (fun v : E2 ↦ 1 / |Real.log ‖v‖| + 1 / Real.log ‖v‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  have hball_mem : Metric.ball (0 : E2) 1 \ {0} ∈ 𝓝[≠] (0 : E2) := by
    rw [Set.sdiff_eq, Set.inter_comm]
    exact inter_mem_nhdsWithin ({0}ᶜ : Set E2) (Metric.ball_mem_nhds (0 : E2) zero_lt_one)
  filter_upwards [hball_mem] with v hv
  exact norm_fderiv_counterexampleNonlin_le hv

private lemma contDiffOn_counterexampleNonlin :
    ContDiffOn ℝ 1 counterexampleNonlin (Metric.ball (0 : E2) 1) := by
  have hcont0 : ContDiffAt ℝ 1 counterexampleNonlin 0 := by
    refine TauCeti.contDiffAt_one_of_tendsto_fderiv ?_
      hasFDerivAt_counterexampleNonlin_zero tendsto_fderiv_counterexampleNonlin_zero
    have hball_mem : Metric.ball (0 : E2) 1 \ {0} ∈ 𝓝[≠] (0 : E2) := by
      rw [Set.sdiff_eq, Set.inter_comm]
      exact inter_mem_nhdsWithin ({0}ᶜ : Set E2) (Metric.ball_mem_nhds (0 : E2) zero_lt_one)
    filter_upwards [hball_mem] with v hv
    exact contDiffAt_counterexampleNonlin_punctured hv
  intro v hv
  by_cases hv0 : v = 0
  · subst hv0; exact hcont0.contDiffWithinAt
  · exact (contDiffAt_counterexampleNonlin_punctured ⟨hv, hv0⟩).contDiffWithinAt

/-- The counterexample vector field `odaniCounterexampleField ε` is `C¹` on the open unit ball
`Metric.ball (0 : E2) 1` for every `ε : ℝ`. -/
theorem odaniCounterexampleField_contDiffOn (ε : ℝ) :
    ContDiffOn ℝ 1 (odaniCounterexampleField ε) (Metric.ball (0 : E2) 1) := by
  have heq : odaniCounterexampleField ε =
      fun v ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 0; ε, -1] v - counterexampleNonlin v :=
    funext (odaniCounterexampleField_eq_lin_sub ε)
  rw [heq]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 0; ε, -1]).contDiff.contDiffOn.sub
    contDiffOn_counterexampleNonlin

/-- Fréchet derivative of `odaniCounterexampleField ε` at the origin. -/
theorem hasFDerivAt_odaniCounterexampleField_zero (ε : ℝ) :
    HasFDerivAt (odaniCounterexampleField ε)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 0; ε, -1]) 0 := by
  rw [← sub_zero (Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 0; ε, -1])]
  refine ((Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 0; ε, -1]).hasFDerivAt.sub
    hasFDerivAt_counterexampleNonlin_zero).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  ext i
  exact congrArg (fun z : E2 ↦ z i) (odaniCounterexampleField_eq_lin_sub ε v)

/-- The Jacobian matrix of `odaniCounterexampleField ε` at the origin equals `!![-1, 0; ε, -1]`.
-/
theorem jacobianMatrix_odaniCounterexampleField (ε : ℝ) :
    jacobianMatrix (odaniCounterexampleField ε) 0 = !![-1, 0; ε, -1] := by
  rw [jacobianMatrix_def, (hasFDerivAt_odaniCounterexampleField_zero ε).fderiv]
  simp

/-- The Jacobian matrix of `odaniCounterexampleField ε` at `0` has repeated eigenvalues `-1, -1`.
-/
theorem hasEigenvalues_jacobianMatrix_odaniCounterexampleField (ε : ℝ) :
    HasEigenvalues (jacobianMatrix (odaniCounterexampleField ε) 0) (-1) (-1) := by
  rw [jacobianMatrix_odaniCounterexampleField ε, hasEigenvalues_iff,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  constructor <;> norm_num

/-! ### 3. Radial Bounds, Global Existence, Stability, and Focus Behavior -/

private lemma inner_self_odaniCounterexampleField_eq (ε : ℝ) (v : E2) :
    ⟪v, odaniCounterexampleField ε v⟫ = -(‖v‖ ^ 2) + ε * (v 0 * v 1) := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [(odaniCounterexampleField_apply_ne hv).1, inner_sub_right, inner_smul_right,
      inner_self_rot90CLM, mul_zero, sub_zero, PiLp.inner_apply, Fin.sum_univ_two,
      norm_sq_eq_sq_add_sq]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring

private lemma inner_self_odaniCounterexampleField_bounds {ε : ℝ} (hε0 : 0 ≤ ε) (v : E2) :
    -(1 + ε / 2) * ‖v‖ ^ 2 ≤ ⟪v, odaniCounterexampleField ε v⟫ ∧
      ⟪v, odaniCounterexampleField ε v⟫ ≤ -(1 - ε / 2) * ‖v‖ ^ 2 := by
  rw [inner_self_odaniCounterexampleField_eq, norm_sq_eq_sq_add_sq]
  have h1 : -(v 0 ^ 2 + v 1 ^ 2) ≤ 2 * (v 0 * v 1) := by nlinarith [sq_nonneg (v 0 + v 1)]
  have h2 : 2 * (v 0 * v 1) ≤ v 0 ^ 2 + v 1 ^ 2 := by nlinarith [sq_nonneg (v 0 - v 1)]
  constructor <;> nlinarith

private lemma norm_le_exp_of_isLocalForwardODESol {ε : ℝ} (hε0 : 0 ≤ ε)
    {x₀ : E2} {T : ℝ} {x : ℝ → E2}
    (hx : ODE.IsLocalForwardODESol (odaniCounterexampleField ε) (Metric.ball 0 1) x₀ T x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖x t‖ ≤ ‖x₀‖ * Real.exp (-(1 - ε / 2) * t) := by
  let V : ℝ → ℝ := fun s ↦ ‖x s‖ ^ 2
  let V' : ℝ → ℝ := fun s ↦ 2 * ⟪x s, odaniCounterexampleField ε (x s)⟫
  have hV_cont : ContinuousOn V (Set.Icc 0 T) := hx.continuousOn.norm.pow 2
  have hVd : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    ODE.hasDerivWithinAt_norm_sq (hx.hasDerivWithinAt_Ici hs)
  have hle : ∀ s ∈ Set.Ico 0 T, V' s ≤ -(2 * (1 - ε / 2)) * V s := fun s _ ↦ by
    have hb := (inner_self_odaniCounterexampleField_bounds hε0 (x s)).2
    dsimp only [V', V]
    linarith
  have hsq := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hVd hle ht
  dsimp only [V] at hsq
  rw [sub_zero, hx.apply_zero] at hsq
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖x t‖ ^ 2 ≤ ‖x₀‖ ^ 2 * Real.exp (-(2 * (1 - ε / 2) * t)) := hsq
    _ = (‖x₀‖ * Real.exp (-(1 - ε / 2) * t)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2; ring

private lemma norm_exp_le_of_isGlobalForwardODESol {ε : ℝ} (hε0 : 0 ≤ ε)
    {x₀ : E2} {x : ℝ → E2}
    (hx : ODE.IsGlobalForwardODESol (odaniCounterexampleField ε) (Metric.ball 0 1) x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x₀‖ * Real.exp (-(1 + ε / 2) * t) ≤ ‖x t‖ ∧
      ‖x t‖ ≤ ‖x₀‖ * Real.exp (-(1 - ε / 2) * t) := by
  refine ⟨?_, norm_le_exp_of_isLocalForwardODESol hε0 (hx.restrict_Icc ht) ⟨ht, le_rfl⟩⟩
  let V : ℝ → ℝ := fun s ↦ ‖x s‖ ^ 2
  let V' : ℝ → ℝ := fun s ↦ 2 * ⟪x s, odaniCounterexampleField ε (x s)⟫
  let q : ℝ → ℝ := fun _ ↦ 2 * (1 + ε / 2)
  have hV_cont : ContinuousOn V (Set.Icc 0 t) :=
    (hx.continuousOn.mono Icc_subset_Ici_self).norm.pow 2
  have hVd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt V (V' s) s := fun s hs ↦
    (hx.hasDerivAt hs.1).norm_sq
  have hineq : ∀ s ∈ Set.Ioo 0 t, 0 ≤ V' s + q s * V s := fun s _ ↦ by
    have hb := (inner_self_odaniCounterexampleField_bounds hε0 (x s)).1
    dsimp only [V', q, V]
    linarith
  have hsq := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht hV_cont
    continuousOn_const intervalIntegrable_const hVd hineq
  simp only [V, intervalIntegral.integral_const, smul_eq_mul, sub_zero, hx.apply_zero] at hsq
  refine le_of_sq_le_sq ?_ (norm_nonneg (x t))
  calc (‖x₀‖ * Real.exp (-(1 + ε / 2) * t)) ^ 2
      = ‖x₀‖ ^ 2 * Real.exp (-(t * (2 * (1 + ε / 2)))) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
    _ ≤ ‖x t‖ ^ 2 := hsq

private lemma exists_globalForwardODESol_of_mem_ball {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε < 2)
    {x₀ : E2} (hx₀ : x₀ ∈ Metric.ball (0 : E2) 1) :
    ∃ x : ℝ → E2,
      ODE.IsGlobalForwardODESol (odaniCounterexampleField ε) (Metric.ball 0 1) x₀ x ∧
      Filter.Tendsto x Filter.atTop (𝓝 0) := by
  have hk2 : 0 < 1 - ε / 2 := by linarith
  have hloc_lip : LocallyLipschitzOn (Metric.ball (0 : E2) 1) (odaniCounterexampleField ε) :=
    (odaniCounterexampleField_contDiffOn ε).locallyLipschitzOn (convex_ball 0 1)
  have hx₀_norm : ‖x₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx₀
  have hK_sub : Metric.closedBall (0 : E2) ‖x₀‖ ⊆ Metric.ball (0 : E2) 1 := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have htrap : ∀ T ≥ 0, ∀ x : ℝ → E2,
      ODE.IsLocalForwardODESol (odaniCounterexampleField ε) (Metric.ball 0 1) x₀ T x →
      ∀ t ∈ Set.Icc 0 T, x t ∈ Metric.closedBall (0 : E2) ‖x₀‖ := fun T _ x hx t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hexp_le : Real.exp (-(1 - ε / 2) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk2.le) ht.1)
    calc ‖x t‖ ≤ ‖x₀‖ * Real.exp (-(1 - ε / 2) * t) :=
          norm_le_exp_of_isLocalForwardODESol hε0 hx ht
      _ ≤ ‖x₀‖ * 1 := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ = ‖x₀‖ := mul_one _
  have hx₀_memK : x₀ ∈ Metric.closedBall (0 : E2) ‖x₀‖ := by
    rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨x, hx, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap Metric.isOpen_ball
    hloc_lip (isCompact_closedBall 0 ‖x₀‖) hK_sub hx₀_memK htrap
  have hexp_tend : Filter.Tendsto (fun t ↦ ‖x₀‖ * Real.exp (-(1 - ε / 2) * t))
      Filter.atTop (𝓝 0) := by
    have hlin : Filter.Tendsto (fun t : ℝ ↦ -(1 - ε / 2) * t) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul ‖x₀‖
  have hx_tend : Filter.Tendsto x Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ (norm_exp_le_of_isGlobalForwardODESol hε0 hx ht).2⟩)
  exact ⟨x, hx, hx_tend⟩

/-- For `0 ≤ ε < 2`, the origin is an attracting equilibrium of `odaniCounterexampleField ε` on
`Metric.ball 0 1`. -/
theorem isAttractingEquilibrium_odaniCounterexampleField {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε < 2) :
    IsAttractingEquilibrium (odaniCounterexampleField ε) (Metric.ball 0 1) 0 := by
  have hk2 : 0 < 1 - ε / 2 := by linarith
  refine ⟨Metric.mem_ball_self zero_lt_one, odaniCounterexampleField_zero ε, fun η hη ↦ ?_,
    1, zero_lt_one, subset_rfl, fun x₀ hx₀ ↦ ?_⟩
  · refine ⟨η, hη, fun T _ x hx hx0 t ht ↦ ?_⟩
    have hnorm := norm_le_exp_of_isLocalForwardODESol hε0 hx ht
    have hexp_le : Real.exp (-(1 - ε / 2) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk2.le) ht.1)
    have hx0' : ‖x 0‖ < η := by simpa [sub_zero] using hx0
    calc ‖x t - 0‖ = ‖x t‖ := by rw [sub_zero]
      _ ≤ ‖x 0‖ * Real.exp (-(1 - ε / 2) * t) := hnorm
      _ ≤ ‖x 0‖ * 1 := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ < η := by simpa using hx0'
  · obtain ⟨x_sol, hx_sol, _⟩ := exists_globalForwardODESol_of_mem_ball hε0 hε2 hx₀
    refine ⟨⟨x_sol, hx_sol⟩, fun x hx ↦ ⟨?_, fun hx0_ne t ht ↦ ?_⟩⟩
    · have hexp_tend : Filter.Tendsto (fun t ↦ ‖x₀‖ * Real.exp (-(1 - ε / 2) * t))
          Filter.atTop (𝓝 0) := by
        have hlin : Filter.Tendsto (fun t : ℝ ↦ -(1 - ε / 2) * t) Filter.atTop Filter.atBot :=
          Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
        simpa only [Function.comp_def, mul_zero] using
          (Real.tendsto_exp_atBot.comp hlin).const_mul ‖x₀‖
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_atTop.mpr ⟨0, fun t ht ↦ (norm_exp_le_of_isGlobalForwardODESol hε0 hx ht).2⟩)
    · have hlow := (norm_exp_le_of_isGlobalForwardODESol hε0 hx ht).1
      have hpos : 0 < ‖x t‖ := lt_of_lt_of_le
        (mul_pos (norm_pos_iff.mpr hx0_ne) (Real.exp_pos _)) hlow
      have hxt_ne : x t ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
      refine ⟨hxt_ne, fun hf0 ↦ ?_⟩
      have hinner := (inner_self_odaniCounterexampleField_bounds hε0 (x t)).2
      rw [hf0, inner_zero_right] at hinner
      have hneg : -(1 - ε / 2) * ‖x t‖ ^ 2 < 0 :=
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk2) (sq_pos_of_pos hpos)
      linarith

private lemma tendsto_abs_angleLift_trajectory {ε : ℝ} (hε0 : 0 ≤ ε)
    {x₀ : E2} (hx₀ : x₀ ∈ Metric.ball (0 : E2) 1) (hx₀_ne : x₀ ≠ 0) {x : ℝ → E2}
    (hx : ODE.IsGlobalForwardODESol (odaniCounterexampleField ε) (Metric.ball 0 1) x₀ x) :
    ∃ φ : ℝ → ℝ, IsAngleLiftOn x φ (Set.Ici 0) ∧
      Filter.Tendsto (fun t ↦ |φ t|) Filter.atTop Filter.atTop := by
  classical
  have hne : ∀ t ∈ Set.Ici (0 : ℝ), x t ≠ 0 := fun t ht ↦ by
    have hlow := (norm_exp_le_of_isGlobalForwardODESol hε0 hx ht).1
    exact norm_ne_zero_iff.mp
      ((mul_pos (norm_pos_iff.mpr hx₀_ne) (Real.exp_pos _)).trans_le hlow).ne'
  obtain ⟨φ, hφ⟩ := exists_isAngleLiftOn_Ici hx.continuousOn hne
  refine ⟨φ, hφ, ?_⟩
  let k₁ : ℝ := 1 + ε / 2
  have hk₁ : 0 < k₁ := by dsimp [k₁]; linarith
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  have hx₀_lt : ‖x₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx₀
  have hneg_log0 : 0 < -Real.log ‖x₀‖ := neg_pos.mpr (Real.log_neg hx₀_pos hx₀_lt)
  let c : ℝ := -Real.log ‖x₀‖
  let ψ : ℝ → ℝ := fun t ↦ φ 0 + k₁⁻¹ * (Real.log (k₁ * t + c) - Real.log c)
  have hψ_arg_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < k₁ * t + c := fun t ht ↦ by
    have : 0 ≤ k₁ * t := mul_nonneg hk₁.le ht
    linarith
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) := by
    refine continuousOn_const.add (continuousOn_const.mul ((ContinuousOn.log ?_ ?_).sub
      continuousOn_const))
    · exact (continuousOn_const.mul continuousOn_id).add continuousOn_const
    · intro t ht; exact (hψ_arg_pos t ht).ne'
  have hψ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ (1 / (k₁ * t + c)) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ k₁ * s + c) k₁ t := by
      simpa using ((hasDerivAt_id' t).const_mul k₁).add_const c
    have hlog := hlin.log (hψ_arg_pos t ht.le).ne'
    have hsub := ((hlog.sub_const (Real.log c)).const_mul k₁⁻¹).const_add (φ 0)
    refine hsub.congr_deriv ?_
    field_simp [hk₁.ne']
  have hφ_deriv_ge : ∀ t ∈ Set.Ioi (0 : ℝ), ∃ d : ℝ,
      HasDerivAt φ d t ∧ 1 / (k₁ * t + c) ≤ d := fun t ht ↦ by
    have hd := hasDerivAt_isAngleLiftOn (γ' := fun s ↦ odaniCounterexampleField ε (x s))
      hφ ht (hx.hasDerivAt ht)
    have hxt_ne : x t ≠ 0 := hne t ht.le
    have hxt_pos : 0 < ‖x t‖ := norm_pos_iff.mpr hxt_ne
    have hxt_lt : ‖x t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx.mem_domain ht.le
    have hlog_neg : Real.log ‖x t‖ < 0 := Real.log_neg hxt_pos hxt_lt
    have hdeq :
        ((e2EquivComplex (x t)).re * (e2EquivComplex (odaniCounterexampleField ε (x t))).im -
          (e2EquivComplex (x t)).im * (e2EquivComplex (odaniCounterexampleField ε (x t))).re) /
            ‖x t‖ ^ 2 =
          ε * (x t 0) ^ 2 / ‖x t‖ ^ 2 - 1 / Real.log ‖x t‖ := by
      simp only [e2EquivComplex_apply_re, e2EquivComplex_apply_im,
        odaniCounterexampleField_apply_zero_ne hxt_ne,
        odaniCounterexampleField_apply_one_ne hxt_ne,
        ← norm_sq_eq_sq_add_sq (x t), ← inv_log_norm_eq_two_div_log_norm_sq (x t)]
      have hsq_ne : ‖x t‖ ^ 2 ≠ 0 := (sq_pos_of_pos hxt_pos).ne'
      have hsq_eq : x t 0 ^ 2 + x t 1 ^ 2 = ‖x t‖ ^ 2 := (norm_sq_eq_sq_add_sq (x t)).symm
      calc (x t 0 * (ε * x t 0 - x t 1 - 1 / Real.log ‖x t‖ * x t 0) -
              x t 1 * (-x t 0 + 1 / Real.log ‖x t‖ * x t 1)) / ‖x t‖ ^ 2
          = (ε * x t 0 ^ 2 - (x t 0 ^ 2 + x t 1 ^ 2) * (1 / Real.log ‖x t‖)) / ‖x t‖ ^ 2 := by
            ring
        _ = (ε * x t 0 ^ 2 - ‖x t‖ ^ 2 * (1 / Real.log ‖x t‖)) / ‖x t‖ ^ 2 := by rw [hsq_eq]
        _ = ε * x t 0 ^ 2 / ‖x t‖ ^ 2 - 1 / Real.log ‖x t‖ := by
            field_simp [hsq_ne]
    refine ⟨_, hd.congr_deriv hdeq, ?_⟩
    have hlow_norm := (norm_exp_le_of_isGlobalForwardODESol hε0 hx ht.le).1
    have hlog_ge : Real.log (‖x₀‖ * Real.exp (-k₁ * t)) ≤ Real.log ‖x t‖ :=
      Real.log_le_log (mul_pos hx₀_pos (Real.exp_pos _)) hlow_norm
    rw [Real.log_mul hx₀_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog_ge
    have hneg_log_le : -Real.log ‖x t‖ ≤ k₁ * t + c := by dsimp [c]; linarith
    have hinv_le : 1 / (k₁ * t + c) ≤ 1 / (-Real.log ‖x t‖) :=
      one_div_le_one_div_of_le (neg_pos.mpr hlog_neg) hneg_log_le
    have hterm_nn : 0 ≤ ε * (x t 0) ^ 2 / ‖x t‖ ^ 2 := by positivity
    calc 1 / (k₁ * t + c) ≤ 1 / (-Real.log ‖x t‖) := hinv_le
      _ = -(1 / Real.log ‖x t‖) := by ring
      _ ≤ ε * (x t 0) ^ 2 / ‖x t‖ ^ 2 - 1 / Real.log ‖x t‖ := by linarith
  have hex_d : ∀ t : ℝ, ∃ d : ℝ,
      t ∈ Set.Ioi (0 : ℝ) → HasDerivAt φ d t ∧ 1 / (k₁ * t + c) ≤ d := by
    intro t
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · obtain ⟨d, hd, hle⟩ := hφ_deriv_ge t ht
      exact ⟨d, fun _ ↦ ⟨hd, hle⟩⟩
    · exact ⟨0, fun h ↦ (ht h).elim⟩
  choose φ' hφ' using hex_d
  have hmono : MonotoneOn (fun t ↦ φ t - ψ t) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (hφ.continuousOn.sub hψ_cont) (f' := fun t ↦ φ' t - 1 / (k₁ * t + c)) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact ((hφ' t ht).1.sub (hψ_deriv t ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      linarith [(hφ' t ht).2]
  have hψ_le : ∀ t ∈ Set.Ici (0 : ℝ), ψ t ≤ φ t := fun t ht ↦ by
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    have hψ0 : ψ 0 = φ 0 := by simp [ψ]
    linarith [hψ0]
  have hψ_tend : Filter.Tendsto ψ Filter.atTop Filter.atTop := by
    have harg_tend : Filter.Tendsto (fun t : ℝ ↦ k₁ * t + c) Filter.atTop Filter.atTop :=
      (Filter.tendsto_id.const_mul_atTop hk₁).atTop_add tendsto_const_nhds
    have hlog_tend :
        Filter.Tendsto (fun t : ℝ ↦ Real.log (k₁ * t + c) - Real.log c)
          Filter.atTop Filter.atTop :=
      (Real.tendsto_log_atTop.comp harg_tend).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.add_atTop (hlog_tend.const_mul_atTop (inv_pos.mpr hk₁))
  have hφ_tend : Filter.Tendsto φ Filter.atTop Filter.atTop :=
    tendsto_atTop_mono' Filter.atTop (eventually_atTop.mpr ⟨0, hψ_le⟩) hψ_tend
  exact tendsto_abs_atTop_atTop.comp hφ_tend

private lemma norm_unitDir_sub_le {a b : E2} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖unitDir a - unitDir b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hsplit : unitDir a - unitDir b =
      ‖b‖⁻¹ • (a - b) + ((‖b‖ - ‖a‖) / (‖a‖ * ‖b‖)) • a := by
    simp only [unitDir_def, smul_sub]
    have hsc : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    rw [← hsc, sub_smul]
    abel
  have h1 : ‖‖b‖⁻¹ • (a - b)‖ = ‖a - b‖ / ‖b‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), inv_mul_eq_div]
  have h2 : ‖((‖b‖ - ‖a‖) / (‖a‖ * ‖b‖)) • a‖ ≤ ‖a - b‖ / ‖b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
    have habs : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le a b
    calc |‖b‖ - ‖a‖| / (‖a‖ * ‖b‖) * ‖a‖ = |‖b‖ - ‖a‖| / ‖b‖ := by field_simp [ha_pos.ne']
      _ ≤ ‖a - b‖ / ‖b‖ := div_le_div_of_nonneg_right habs hb_pos.le
  calc ‖unitDir a - unitDir b‖
      ≤ ‖‖b‖⁻¹ • (a - b)‖ + ‖((‖b‖ - ‖a‖) / (‖a‖ * ‖b‖)) • a‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖a - b‖ / ‖b‖ + ‖a - b‖ / ‖b‖ := add_le_add h1.le h2
    _ = 2 * ‖a - b‖ / ‖b‖ := by ring

/-- For `0 ≤ ε < 2`, the origin is an attracting focus of `odaniCounterexampleField ε` on
`Metric.ball 0 1`. -/
theorem isAttractingFocus_odaniCounterexampleField {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε < 2) :
    IsAttractingFocus (odaniCounterexampleField ε) (Metric.ball 0 1) 0 := by
  have hattr := isAttractingEquilibrium_odaniCounterexampleField hε0 hε2
  refine ⟨hattr, 1, zero_lt_one, subset_rfl, fun x₀ hx₀ hx₀_ne x hx ↦ ?_⟩
  obtain ⟨φ, hφ, hφ_tend⟩ := tendsto_abs_angleLift_trajectory hε0 hx₀ hx₀_ne hx
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; ε, -1]
  have hAdet : A.det ≠ 0 := by simp [A, Matrix.det_fin_two]
  let P : E2 ≃L[ℝ] E2 := Matrix.toEuclideanCLE A hAdet
  have hP_coe : ∀ v : E2, P v = Matrix.toEuclideanCLM (𝕜 := ℝ) A v := fun v ↦ by
    simp [P, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply]
  have hP_cont : ContinuousOn (fun t ↦ P (x t)) (Set.Ici 0) :=
    P.continuous.comp_continuousOn hx.continuousOn
  have hP_ne : ∀ t ∈ Set.Ici (0 : ℝ), P (x t) ≠ 0 := fun t ht h0 ↦
    hφ.ne_zero ht (P.map_eq_zero_iff.mp h0)
  obtain ⟨ψ, hψ⟩ := exists_isAngleLiftOn_Ici hP_cont hP_ne
  have hψ_tend : Filter.Tendsto (fun t ↦ |ψ t|) Filter.atTop Filter.atTop :=
    tendsto_abs_angleLift_comp_cle hφ hψ hφ_tend
  have hfx_cont : ContinuousOn (fun t ↦ odaniCounterexampleField ε (x t)) (Set.Ici 0) :=
    (odaniCounterexampleField_contDiffOn ε).continuousOn.comp hx.continuousOn
      fun t ht ↦ hx.mem_domain ht
  have hfx_ne : ∀ t ∈ Set.Ici (0 : ℝ), odaniCounterexampleField ε (x t) ≠ 0 := by
    intro t ht hf0
    have hinner := (inner_self_odaniCounterexampleField_bounds hε0 (x t)).2
    rw [hf0, inner_zero_right] at hinner
    have hpos : 0 < ‖x t‖ := norm_pos_iff.mpr (hφ.ne_zero ht)
    have hneg : -(1 - ε / 2) * ‖x t‖ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by linarith)) (sq_pos_of_pos hpos)
    linarith
  obtain ⟨θ, hθ⟩ := exists_isAngleLiftOn_Ici hfx_cont hfx_ne
  have hxt_tend : Filter.Tendsto x Filter.atTop (𝓝 0) := by
    have hk2 : 0 < 1 - ε / 2 := by linarith
    have hexp_tend : Filter.Tendsto (fun t ↦ ‖x₀‖ * Real.exp (-(1 - ε / 2) * t))
        Filter.atTop (𝓝 0) := by
      have hlin : Filter.Tendsto (fun t : ℝ ↦ -(1 - ε / 2) * t) Filter.atTop Filter.atBot :=
        Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp hlin).const_mul ‖x₀‖
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ (norm_exp_le_of_isGlobalForwardODESol hε0 hx ht).2⟩)
  have hdiff_tend :
      Filter.Tendsto (fun t ↦ ‖unitDir (odaniCounterexampleField ε (x t)) - unitDir (P (x t))‖)
        Filter.atTop (𝓝 0) := by
    let M : ℝ := ‖(P.symm : E2 →L[ℝ] E2)‖
    have hM_pos : 0 < M := by
      by_contra hle
      push Not at hle
      have hM0 : M = 0 := le_antisymm hle (norm_nonneg _)
      have h1 : (1 : ℝ) ≤ 0 := by
        calc (1 : ℝ) = ‖unitDir (x 0)‖ := (norm_unitDir (hφ.ne_zero le_rfl)).symm
          _ = ‖P.symm (P (unitDir (x 0)))‖ := by rw [P.symm_apply_apply]
          _ ≤ M * ‖P (unitDir (x 0))‖ := (P.symm : E2 →L[ℝ] E2).le_opNorm _
          _ = 0 := by rw [hM0, zero_mul]
      linarith
    have hPu_low : ∀ t ∈ Set.Ici (0 : ℝ), M⁻¹ ≤ ‖P (unitDir (x t))‖ := fun t ht ↦ by
      have h1 : (1 : ℝ) ≤ M * ‖P (unitDir (x t))‖ := by
        calc (1 : ℝ) = ‖unitDir (x t)‖ := (norm_unitDir (hφ.ne_zero ht)).symm
          _ = ‖P.symm (P (unitDir (x t)))‖ := by rw [P.symm_apply_apply]
          _ ≤ M * ‖P (unitDir (x t))‖ := (P.symm : E2 →L[ℝ] E2).le_opNorm _
      exact (inv_le_iff_one_le_mul₀' hM_pos).mpr h1
    have hbound : ∀ t ∈ Set.Ici (0 : ℝ),
        ‖unitDir (odaniCounterexampleField ε (x t)) - unitDir (P (x t))‖ ≤
          2 * M * (1 / |Real.log ‖x t‖|) := fun t ht ↦ by
      have hxt_ne : x t ≠ 0 := hφ.ne_zero ht
      have hxt_pos : 0 < ‖x t‖ := norm_pos_iff.mpr hxt_ne
      let a : E2 := (‖x t‖⁻¹) • odaniCounterexampleField ε (x t)
      let b : E2 := P (unitDir (x t))
      have ha_ne : a ≠ 0 := smul_ne_zero (inv_pos.mpr hxt_pos).ne' (hfx_ne t ht)
      have hb_ne : b ≠ 0 := fun h0 ↦ hφ.ne_zero ht <| by
        have hu : unitDir (x t) = 0 := P.map_eq_zero_iff.mp h0
        have hn := congrArg norm hu
        rw [norm_unitDir hxt_ne, norm_zero] at hn
        norm_num at hn
      have hua : unitDir (odaniCounterexampleField ε (x t)) = unitDir a :=
        (unitDir_smul_pos (inv_pos.mpr hxt_pos) _).symm
      have hub : unitDir (P (x t)) = unitDir b := by
        have hPb : P (x t) = ‖x t‖ • b := by
          dsimp [b]
          rw [unitDir_def, map_smul, smul_smul, mul_inv_cancel₀ hxt_pos.ne', one_smul]
        rw [hPb, unitDir_smul_pos hxt_pos]
      have hsub : a - b = -(1 / Real.log ‖x t‖) • rot90CLM (unitDir (x t)) := by
        dsimp only [a, b]
        rw [(odaniCounterexampleField_apply_ne hxt_ne).1, hP_coe, unitDir_def, map_smul,
          smul_sub, smul_smul, mul_comm (‖x t‖⁻¹), ← smul_smul, map_smul]
        dsimp only [A]
        module
      have hnorm_ab : ‖a - b‖ = 1 / |Real.log ‖x t‖| := by
        rw [hsub, norm_smul, norm_rot90CLM, norm_unitDir hxt_ne, mul_one,
          Real.norm_eq_abs, abs_neg, abs_div, abs_one]
      have hle_b := norm_unitDir_sub_le ha_ne hb_ne
      rw [← hua, ← hub, hnorm_ab] at hle_b
      have hb_ge := hPu_low t ht
      have hdiv : 2 * (1 / |Real.log ‖x t‖|) / ‖b‖ ≤ 2 * (1 / |Real.log ‖x t‖|) / M⁻¹ :=
        div_le_div_of_nonneg_left (by positivity) (inv_pos.mpr hM_pos) hb_ge
      refine hle_b.trans (hdiv.trans_eq ?_)
      rw [div_inv_eq_mul]
      ring
    have hinv_log_tend : Filter.Tendsto (fun t ↦ 1 / |Real.log ‖x t‖|) Filter.atTop (𝓝 0) := by
      have hx_ne_tend : Filter.Tendsto x Filter.atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨hxt_tend, eventually_atTop.mpr ⟨0, fun t ht ↦ hφ.ne_zero ht⟩⟩
      exact (tendsto_const_nhds.div_atTop tendsto_abs_log_norm_nhdsNE_zero).comp hx_ne_tend
    have hupper : Filter.Tendsto (fun t ↦ 2 * M * (1 / |Real.log ‖x t‖|)) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using hinv_log_tend.const_mul (2 * M)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨0, hbound⟩)
  exact ⟨θ, hθ, (tendsto_abs_angleLift_iff_of_tendsto_unitDir_sub hψ hθ hdiff_tend).mp hψ_tend⟩

/-- For `0 ≤ ε < 2`, the origin is a focus of `odaniCounterexampleField ε` on `Metric.ball 0 1`.
-/
theorem isFocus_odaniCounterexampleField {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε < 2) :
    IsFocus (odaniCounterexampleField ε) (Metric.ball 0 1) 0 :=
  Or.inl (isAttractingFocus_odaniCounterexampleField hε0 hε2)

/-! ### 4. Negation of Node Property and Combined Counterexample Theorem -/

private lemma norm_toLp_pair_zero {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖WithLp.toLp 2 ![ρ, (0 : ℝ)]‖ = ρ := by
  refine le_antisymm ?_ ?_ <;> apply le_of_sq_le_sq ?_ (by positivity)
  · rw [norm_sq_eq_sq_add_sq]
    simp
  · rw [norm_sq_eq_sq_add_sq]
    simp

private lemma not_isAttractingNode_odaniCounterexampleField {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε < 2) :
    ¬ IsAttractingNode (odaniCounterexampleField ε) (Metric.ball (0 : E2) 1) 0 := by
  rintro ⟨_, r₁, hr₁, _, hdir⟩
  obtain ⟨_, r₂, hr₂, _, hfocus_dir⟩ := isAttractingFocus_odaniCounterexampleField hε0 hε2
  let ρ : ℝ := min (min r₁ r₂) 1 / 2
  have hρ_pos : 0 < ρ := by positivity
  let x₀ : E2 := WithLp.toLp 2 ![ρ, 0]
  have hx₀_norm : ‖x₀‖ = ρ := norm_toLp_pair_zero hρ_pos.le
  have hx₀_r1 : x₀ ∈ Metric.ball (0 : E2) r₁ := by
    rw [Metric.mem_ball, dist_zero_right, hx₀_norm]
    have hle : ρ ≤ r₁ / 2 := div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    linarith [half_lt_self hr₁]
  have hx₀_r2 : x₀ ∈ Metric.ball (0 : E2) r₂ := by
    rw [Metric.mem_ball, dist_zero_right, hx₀_norm]
    have hle : ρ ≤ r₂ / 2 := div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    linarith [half_lt_self hr₂]
  have hx₀_1 : x₀ ∈ Metric.ball (0 : E2) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hx₀_norm]
    have hle : ρ ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  have hx₀_ne : x₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hx₀_norm]; exact hρ_pos.ne')
  obtain ⟨x, hx, _⟩ := exists_globalForwardODESol_of_mem_ball hε0 hε2 hx₀_1
  obtain ⟨u, hu_norm, hu_tend⟩ := hdir x₀ hx₀_r1 hx₀_ne x hx
  obtain ⟨θ, hθ, hθ_tend⟩ := hfocus_dir x₀ hx₀_r2 hx₀_ne x hx
  let α₀ : ℝ := Complex.arg (e2EquivComplex u)
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
  have hu_unit : unitDir u = u := by simp [unitDir_def, hu_norm]
  have hconst_lift : IsAngleLiftOn (fun _ : ℝ ↦ u) (fun _ : ℝ ↦ α₀) (Set.Ici 0) := by
    refine ⟨continuousOn_const, fun _ _ ↦ ⟨hu_ne, ?_⟩⟩
    rw [hu_unit]
    have harg := Complex.norm_mul_exp_arg_mul_I (e2EquivComplex u)
    rw [e2EquivComplex.norm_map, hu_norm, Complex.ofReal_one, one_mul] at harg
    exact harg.symm
  have hdiff_tend :
      Filter.Tendsto (fun t ↦ ‖unitDir (odaniCounterexampleField ε (x t)) - unitDir u‖)
        Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hu_tend ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := hu_tend δ hδ
    refine ⟨N, fun t ht ↦ ?_⟩
    have hdt := hN t ht
    rw [dist_eq_norm] at hdt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hu_unit]
    exact hdt
  have hconst_tend :
      Filter.Tendsto (fun _ : ℝ ↦ |α₀|) Filter.atTop Filter.atTop :=
    (tendsto_abs_angleLift_iff_of_tendsto_unitDir_sub hconst_lift hθ hdiff_tend).mpr hθ_tend
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds hconst_tend

private lemma not_isRepellingNode_odaniCounterexampleField {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε < 2) :
    ¬ IsRepellingNode (odaniCounterexampleField ε) (Metric.ball (0 : E2) 1) 0 := by
  rintro ⟨⟨_, _, hstab, _⟩, _⟩
  obtain ⟨δ, hδ, hδstab⟩ := hstab (1 / 4) (by norm_num)
  let x₀ : E2 := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hx₀_norm : ‖x₀‖ = 1 / 2 := norm_toLp_pair_zero (by norm_num)
  have hx₀_1 : x₀ ∈ Metric.ball (0 : E2) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hx₀_norm]; norm_num
  obtain ⟨x, hx, hx_tend⟩ := exists_globalForwardODESol_of_mem_ball hε0 hε2 hx₀_1
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hx_tend.eventually (Metric.ball_mem_nhds 0 hδ))
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right _ _
  have hxT_lt : ‖x T‖ < δ := by
    have hmem := hT₀ T (le_max_left _ _)
    simpa [Metric.mem_ball, dist_zero_right] using hmem
  let y : ℝ → E2 := fun s ↦ x (T - s)
  have hy_sol : ODE.IsLocalForwardODESol (-odaniCounterexampleField ε)
      (Metric.ball (0 : E2) 1) (y 0) T y := by
    refine ⟨hT_nonneg, rfl, fun s hs ↦ hx.mem_domain (sub_nonneg.mpr hs.2), fun s hs ↦ ?_⟩
    have hmaps : Set.MapsTo (fun u : ℝ ↦ T - u) (Set.Icc 0 T) (Set.Ici 0) :=
      fun u hu ↦ sub_nonneg.mpr hu.2
    have hdx := hx.hasDerivWithinAt (sub_nonneg.mpr hs.2)
    have hsub : HasDerivWithinAt (fun u : ℝ ↦ T - u) (-1 : ℝ) (Set.Icc 0 T) s :=
      ((hasDerivAt_id' s).const_sub T).hasDerivWithinAt
    have hcomp := hdx.scomp s hsub hmaps
    simpa only [Function.comp_def, neg_smul, one_smul, Pi.neg_apply] using hcomp
  have hbound := hδstab T hT_nonneg y hy_sol (by simpa [y, sub_zero] using hxT_lt) T
    ⟨hT_nonneg, le_rfl⟩
  have hyT : ‖y T - 0‖ = 1 / 2 := by
    simp [y, sub_self, hx.apply_zero, hx₀_norm]
  linarith

/-- For `0 ≤ ε < 2`, the origin is not a node of `odaniCounterexampleField ε` on
`Metric.ball 0 1`. -/
theorem not_isNode_odaniCounterexampleField {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε < 2) :
    ¬ IsNode (odaniCounterexampleField ε) (Metric.ball (0 : E2) 1) 0 := by
  rintro (hnode | hrep)
  · exact not_isAttractingNode_odaniCounterexampleField hε0 hε2 hnode
  · exact not_isRepellingNode_odaniCounterexampleField hε0 hε2 hrep

/-- **Main counterexample**: for every `0 ≤ ε < 2`, `odaniCounterexampleField ε` is `C¹` on
`Metric.ball 0 1`, has equilibrium `0` with repeated eigenvalues `-1, -1`, and makes `0` an
attracting focus (hence a focus) and not a node. -/
theorem example_counterexample {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε < 2) :
    ContDiffOn ℝ 1 (odaniCounterexampleField ε) (Metric.ball (0 : E2) 1) ∧
      IsEquilibrium (odaniCounterexampleField ε) 0 ∧
      HasEigenvalues (jacobianMatrix (odaniCounterexampleField ε) 0) (-1) (-1) ∧
      IsAttractingFocus (odaniCounterexampleField ε) (Metric.ball (0 : E2) 1) 0 ∧
      IsFocus (odaniCounterexampleField ε) (Metric.ball (0 : E2) 1) 0 ∧
      ¬ IsNode (odaniCounterexampleField ε) (Metric.ball (0 : E2) 1) 0 :=
  ⟨odaniCounterexampleField_contDiffOn ε,
    isEquilibrium_odaniCounterexampleField ε,
    hasEigenvalues_jacobianMatrix_odaniCounterexampleField ε,
    isAttractingFocus_odaniCounterexampleField hε0 hε2,
    isFocus_odaniCounterexampleField hε0 hε2,
    not_isNode_odaniCounterexampleField hε0 hε2⟩

end Papers.arxiv_2503_04109

end
