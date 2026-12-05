module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leszek Szczecinski, Jacob Benesty, Eduardo
   Vinicius Kuhn, "A Unified Bayesian Perspective for Conventional and Robust Adaptive Filters",
   arXiv:2502.18325 (v1), https://arxiv.org/abs/2502.18325v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18325.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Covariance Simplifications and Gaussian Sanity Check

Formalizes Sections 2.4–2.5 of Szczecinski, Benesty, and Kuhn (`arXiv:2502.18325v1`):
KL-optimal diagonal and isotropic covariance projections, derivation of the
simplified adaptive filters (`vKF`, `sKF`, `fKF`, `NLMS`, and `SG`,
`\eqref{variance.update}`–`\eqref{SG.algoritm.2}`), and specialization under Gaussian noise
(`LMS`, regularized `NLMS`, broadband Kalman filter, and diagonal-variance Kalman filter,
`\eqref{LMS.algorithm}`–`\eqref{w.t.vKF.Gaussian.case}`).

## Main declarations

- `gaussianKLObjective`, `gaussianKL_eq_sub_const`, `gaussianKLObjective_diagonal_ge`,
  `gaussianKLObjective_diagonal_eq_iff`, `gaussianKLObjective_scalar_ge`,
  `gaussianKLObjective_scalar_eq_iff`, `trace_div_eq_sum_diag_div`: KL projection objective and
  unique diagonal/isotropic minimizers (`\label{Lemma:1}`, `\eqref{vec_t.from.diagonal}`,
  `\eqref{v_t.from.avarage}`).
- `vkf_from_akf`, `skf_from_akf`, `fkf_from_akf`, `tendsto_fkfWeightUpdate_nlms`,
  `hasFDerivAt_quadMinorizer_compose`, `sgWeightUpdate_eq_grad`: derivation of `vKF`, `sKF`,
  `fKF`, `NLMS`, and `SG` from the approximate Kalman filter
  (`\eqref{variance.update}`–`\eqref{SG.algoritm.2}`).
- `sgWeightUpdate_gaussian`, `fkfWeightUpdate_gaussian`, `skfWeightUpdate_gaussian`,
  `vkfWeightUpdate_gaussian`, `vkf_const_eq_skf`: Gaussian noise specialization (`h_t = v_η⁻¹`)
  recovering LMS, regularized NLMS, broadband KF, and diagonal-variance KF
  (`\eqref{LMS.algorithm}`–`\eqref{w.t.vKF.Gaussian.case}`).

## Source correspondence

- `\label{Lemma:1}`, `\eqref{vec_t.from.diagonal}`, `\eqref{v_t.from.avarage}`
  (`main.tex`, `arXiv:2502.18325v1`): KL divergence minimization over
  diagonal and scalar covariance matrices.
- `\label{Sec:Simplification.covariance}`, `\eqref{variance.update}`–`\eqref{SG.algoritm.2}`:
  vector-variance, scalar-variance, fixed-variance, NLMS, and stochastic-gradient updates.
- `\label{Sec:Sanity.check.Gaussian.case}`, `\eqref{LMS.algorithm}`–`\eqref{w.t.vKF.Gaussian.case}`:
  conventional Gaussian-noise specializations and reduction from `vKF` to `sKF`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_18325

open Real Filter Topology
open scoped RealInnerProductSpace

section KLOptimalProjections

/-- Gaussian KL projection objective $\frac{1}{2}(\log \det D + \mathrm{Tr}(D^{-1} V))$
up to additive constants independent of $D$. -/
@[expose] def gaussianKLObjective {M : ℕ} (V D : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  (1 / 2) * (Real.log D.det + (D⁻¹ * V).trace)

/-- Definitional unfolding of `gaussianKLObjective`. -/
lemma gaussianKLObjective_def {M : ℕ} (V D : Matrix (Fin M) (Fin M) ℝ) :
    gaussianKLObjective V D = (1 / 2) * (Real.log D.det + (D⁻¹ * V).trace) := rfl

/-- Exact relation between the zero-mean multivariate Gaussian Kullback–Leibler divergence
$D_{\mathrm{KL}}(\mathcal{N}(0, V) \,\|\, \mathcal{N}(0, D)) =
\frac{1}{2}(\log\det D - \log\det V - M + \mathrm{Tr}(D^{-1} V))$ and
`gaussianKLObjective V D`: they differ only by the $D$-independent
constant $\frac{1}{2}(\log\det V + M)$. -/
theorem gaussianKL_eq_sub_const {M : ℕ} (V D : Matrix (Fin M) (Fin M) ℝ) :
    (1 / 2) * (Real.log D.det - Real.log V.det - M + (D⁻¹ * V).trace) =
      gaussianKLObjective V D - (1 / 2) * (Real.log V.det + M) := by
  rw [gaussianKLObjective_def]
  ring

private lemma log_add_div_ge_log_add_one {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Real.log a + a / a ≤ Real.log x + a / x := by
  have hlog : Real.log (a / x) ≤ a / x - 1 := Real.log_le_sub_one_of_pos (div_pos ha hx)
  rw [Real.log_div ha.ne' hx.ne'] at hlog
  rw [div_self ha.ne']
  linarith

private lemma log_add_div_eq_iff {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Real.log x + a / x = Real.log a + a / a ↔ x = a := by
  constructor
  · intro heq
    have hlog : Real.log (a / x) = a / x - 1 := by
      rw [Real.log_div ha.ne' hx.ne']
      rw [div_self ha.ne'] at heq
      linarith
    have h1 : a / x = 1 := by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos (div_pos ha hx) hne).ne hlog
    exact ((div_eq_one_iff_eq hx.ne').mp h1).symm
  · rintro rfl
    rfl

private lemma gaussianKLObjective_diagonal_eq {M : ℕ} (V : Matrix (Fin M) (Fin M) ℝ)
    {d : Fin M → ℝ} (hd : ∀ i, 0 < d i) :
    gaussianKLObjective V (Matrix.diagonal d) =
      (1 / 2) * ∑ i : Fin M, (Real.log (d i) + V i i / d i) := by
  rw [gaussianKLObjective_def, Matrix.det_diagonal,
    Real.log_prod fun i _ ↦ (hd i).ne']
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal d⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one
    exact mul_inv_cancel₀ (hd _).ne'
  have htr : ((Matrix.diagonal d)⁻¹ * V).trace = ∑ i : Fin M, V i i / d i := by
    rw [hinv]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, div_eq_mul_inv,
      mul_comm]
  rw [htr, Finset.sum_add_distrib]

private lemma smul_one_eq_diagonal_const {M : ℕ} (v : ℝ) :
    v • (1 : Matrix (Fin M) (Fin M) ℝ) = Matrix.diagonal (fun _ : Fin M ↦ v) := by
  ext i j
  simp [Matrix.diagonal, Matrix.one_apply]

private lemma trace_pos_of_posDef {M : ℕ} (hM : 0 < M) {V : Matrix (Fin M) (Fin M) ℝ}
    (hV : V.PosDef) : 0 < V.trace := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact Finset.sum_pos (fun i _ ↦ hV.diag_pos) Finset.univ_nonempty

private lemma gaussianKLObjective_scalar_eq {M : ℕ} (V : Matrix (Fin M) (Fin M) ℝ)
    {v : ℝ} (hv : 0 < v) :
    gaussianKLObjective V (v • (1 : Matrix (Fin M) (Fin M) ℝ)) =
      (1 / 2) * ((M : ℝ) * Real.log v + V.trace / v) := by
  rw [smul_one_eq_diagonal_const, gaussianKLObjective_diagonal_eq V (fun _ ↦ hv)]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_eq_mul_inv, ← Finset.sum_mul, Matrix.trace, Matrix.diag]

/-- Diagonal KL projection optimality (`\label{Lemma:1}`, `\eqref{vec_t.from.diagonal}`):
for positive definite $V$, $\mathrm{diag}(\mathrm{diag}(V))$ minimizes the Gaussian KL projection
objective among all positive diagonal matrices $\mathrm{diag}(d)$. -/
theorem gaussianKLObjective_diagonal_ge {M : ℕ} {V : Matrix (Fin M) (Fin M) ℝ}
    (hV : V.PosDef) {d : Fin M → ℝ} (hd : ∀ i, 0 < d i) :
    gaussianKLObjective V (Matrix.diagonal (Matrix.diag V)) ≤
      gaussianKLObjective V (Matrix.diagonal d) := by
  have hdiag : ∀ i : Fin M, 0 < Matrix.diag V i := fun _ ↦ hV.diag_pos
  rw [gaussianKLObjective_diagonal_eq V hdiag, gaussianKLObjective_diagonal_eq V hd]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
  exact log_add_div_ge_log_add_one (hdiag i) (hd i)

/-- Uniqueness of the diagonal KL projection (`\label{Lemma:1}`, `\eqref{vec_t.from.diagonal}`):
$\mathrm{diag}(d)$ attains the minimum of `gaussianKLObjective V` over positive diagonal matrices
if and only if $d = \mathrm{diag}(V)$. -/
theorem gaussianKLObjective_diagonal_eq_iff {M : ℕ} {V : Matrix (Fin M) (Fin M) ℝ}
    (hV : V.PosDef) {d : Fin M → ℝ} (hd : ∀ i, 0 < d i) :
    gaussianKLObjective V (Matrix.diagonal d) =
      gaussianKLObjective V (Matrix.diagonal (Matrix.diag V)) ↔
      d = Matrix.diag V := by
  have hdiag : ∀ i : Fin M, 0 < Matrix.diag V i := fun _ ↦ hV.diag_pos
  rw [gaussianKLObjective_diagonal_eq V hd, gaussianKLObjective_diagonal_eq V hdiag]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hdiag' : ∀ i : Fin M, 0 < V i i := hdiag
  simp only [Matrix.diag]
  rw [mul_right_inj' hhalf, eq_comm,
    Finset.sum_eq_sum_iff_of_le fun i _ ↦ log_add_div_ge_log_add_one (hdiag' i) (hd i)]
  simp only [Finset.mem_univ, forall_true_left, funext_iff]
  exact forall_congr' fun i ↦ eq_comm.trans (log_add_div_eq_iff (hdiag' i) (hd i))

/-- Isotropic KL projection optimality (`\label{Lemma:1}`, `\eqref{v_t.from.avarage}`):
for $0 < M$ and positive definite $V$, $(\mathrm{Tr}(V)/M)\,I_M$ minimizes the Gaussian KL
projection objective among all positive scalar matrices $v\,I_M$. -/
theorem gaussianKLObjective_scalar_ge {M : ℕ} (hM : 0 < M) {V : Matrix (Fin M) (Fin M) ℝ}
    (hV : V.PosDef) {v : ℝ} (hv : 0 < v) :
    gaussianKLObjective V ((V.trace / M) • (1 : Matrix (Fin M) (Fin M) ℝ)) ≤
      gaussianKLObjective V (v • (1 : Matrix (Fin M) (Fin M) ℝ)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hv_opt : 0 < V.trace / M := div_pos (trace_pos_of_posDef hM hV) hMpos
  rw [gaussianKLObjective_scalar_eq V hv_opt, gaussianKLObjective_scalar_eq V hv]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hstep := log_add_div_ge_log_add_one hv_opt hv
  have hmul := mul_le_mul_of_nonneg_left hstep hMpos.le
  have h1 : (M : ℝ) * (Real.log (V.trace / M) + (V.trace / M) / (V.trace / M)) =
      (M : ℝ) * Real.log (V.trace / M) + V.trace / (V.trace / M) := by
    field_simp [hMpos.ne', hv_opt.ne']
  have h2 : (M : ℝ) * (Real.log v + (V.trace / M) / v) =
      (M : ℝ) * Real.log v + V.trace / v := by
    field_simp [hMpos.ne', hv.ne']
  linarith

/-- Uniqueness of the isotropic KL projection (`\label{Lemma:1}`, `\eqref{v_t.from.avarage}`):
$v\,I_M$ attains the minimum of `gaussianKLObjective V` over positive scalar matrices if and only
if $v = \mathrm{Tr}(V)/M$. -/
theorem gaussianKLObjective_scalar_eq_iff {M : ℕ} (hM : 0 < M) {V : Matrix (Fin M) (Fin M) ℝ}
    (hV : V.PosDef) {v : ℝ} (hv : 0 < v) :
    gaussianKLObjective V (v • (1 : Matrix (Fin M) (Fin M) ℝ)) =
      gaussianKLObjective V ((V.trace / M) • (1 : Matrix (Fin M) (Fin M) ℝ)) ↔
      v = V.trace / M := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hv_opt : 0 < V.trace / M := div_pos (trace_pos_of_posDef hM hV) hMpos
  rw [gaussianKLObjective_scalar_eq V hv, gaussianKLObjective_scalar_eq V hv_opt]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [mul_right_inj' hhalf]
  have h1 : (M : ℝ) * Real.log v + V.trace / v =
      (M : ℝ) * (Real.log v + (V.trace / M) / v) := by
    field_simp [hMpos.ne', hv.ne']
  have h2 : (M : ℝ) * Real.log (V.trace / M) + V.trace / (V.trace / M) =
      (M : ℝ) * (Real.log (V.trace / M) + (V.trace / M) / (V.trace / M)) := by
    field_simp [hMpos.ne', hv_opt.ne']
  rw [h1, h2, mul_right_inj' hMpos.ne']
  exact log_add_div_eq_iff hv_opt hv

/-- Average of diagonal entries equals normalized trace:
$\mathrm{Tr}(V)/M = (\mathbf{1}^\top \mathrm{di}(V))/M$ (`\eqref{v_t.from.avarage}`). -/
theorem trace_div_eq_sum_diag_div {M : ℕ} (V : Matrix (Fin M) (Fin M) ℝ) :
    V.trace / M = (∑ i : Fin M, Matrix.diag V i) / M := by
  simp [Matrix.trace, Matrix.diag]

end KLOptimalProjections

section SimplifiedKalmanDerivations

/-- Predicted covariance of a diagonal covariance matrix is diagonal with entries
`vkfPredVar v_prev ε` (`\eqref{variance.update}`). -/
theorem predictedCovMatrix_diagonal {ι : Type*} [DecidableEq ι] (v_prev : ι → ℝ) (ε : ℝ) :
    predictedCovMatrix (Matrix.diagonal v_prev) ε = Matrix.diagonal (vkfPredVar v_prev ε) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.diagonal]
  · simp [Matrix.diagonal, hij]

/-- Preliminary Kalman gain for a diagonal covariance matrix equals `vkfPrelimGain v_bar x`
(`\eqref{variance.update}`). -/
theorem prelimKalmanGain_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (v_bar : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    prelimKalmanGain (Matrix.diagonal v_bar) x = vkfPrelimGain v_bar x := by
  ext i
  simp [Matrix.diagonal]

/-- Diagonal of the AKF covariance update for a diagonal prior covariance equals
`vkfVarUpdate v_bar x κ α_t` (`\eqref{variance.update}`). -/
theorem diag_akfCovUpdate_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (v_bar : ι → ℝ)
    (x κ : EuclideanSpace ℝ ι) (α_t : ℝ) :
    Matrix.diag (akfCovUpdate (Matrix.diagonal v_bar) x κ α_t) =
      vkfVarUpdate v_bar x κ α_t := by
  ext i
  simp only [Matrix.diag, akfCovUpdate_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.diagonal_apply,
    vkfVarUpdate_apply]
  rw [Finset.sum_eq_single i]
  · simp [-mul_eq_mul_left_iff]
    ring
  · intro b _ hbi
    simp [Ne.symm hbi]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Complete vector-variance Kalman filter (`vKF`) derivation from the approximate Kalman filter
equations when $V_{t-1} = \mathrm{diag}(v_{t-1})$ (`\eqref{variance.update}`). -/
theorem vkf_from_akf {ι : Type*} [Fintype ι] [DecidableEq ι] (v_prev : ι → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ ι) (α_t : ℝ) :
    let v_bar := vkfPredVar v_prev ε
    let κ := vkfPrelimGain v_bar x
    predictedCovMatrix (Matrix.diagonal v_prev) ε = Matrix.diagonal v_bar ∧
      prelimKalmanGain (Matrix.diagonal v_bar) x = κ ∧
      Matrix.diag (akfCovUpdate (Matrix.diagonal v_bar) x κ α_t) =
        vkfVarUpdate v_bar x κ α_t :=
  ⟨predictedCovMatrix_diagonal v_prev ε,
    prelimKalmanGain_diagonal (vkfPredVar v_prev ε) x,
    diag_akfCovUpdate_diagonal (vkfPredVar v_prev ε) x (vkfPrelimGain (vkfPredVar v_prev ε) x) α_t⟩

/-- Predicted covariance of a scalar covariance matrix $v_{t-1} I$ is $(v_{t-1} + \varepsilon) I$
(`\eqref{variance.update}`). -/
theorem predictedCovMatrix_scalar {ι : Type*} [DecidableEq ι] (v_prev ε : ℝ) :
    predictedCovMatrix (v_prev • (1 : Matrix ι ι ℝ)) ε =
      (skfPredVar v_prev ε) • (1 : Matrix ι ι ℝ) := by
  rw [predictedCovMatrix_def, skfPredVar_def, add_smul]

/-- Preliminary Kalman gain for an isotropic covariance matrix $\overline{v}_t I$ equals
`skfPrelimGain v_bar x` (`\eqref{variance.update}`). -/
theorem prelimKalmanGain_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] (v_bar : ℝ)
    (x : EuclideanSpace ℝ ι) :
    prelimKalmanGain (v_bar • (1 : Matrix ι ι ℝ)) x = skfPrelimGain v_bar x := by
  ext i
  simp [Matrix.one_apply]

/-- Predictor second moment for `sKF` preliminary gain equals
`skfSecondMoment v_bar x = v_bar * ‖x‖ ^ 2` (`\eqref{variance.update}`). -/
theorem predSecondMoment_skfPrelimGain {ι : Type*} [Fintype ι] (v_bar : ℝ)
    (x : EuclideanSpace ℝ ι) :
    predSecondMoment x (skfPrelimGain v_bar x) = skfSecondMoment v_bar x := by
  rw [predSecondMoment_def, PiLp.inner_apply, skfSecondMoment_def, EuclideanSpace.norm_sq_eq]
  simp only [skfPrelimGain_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Normalized trace of the AKF covariance update for an isotropic prior covariance
$\overline{v}_t I_M$ ($0 < M$) equals `skfVarUpdate` (`\eqref{variance.update}`). -/
theorem trace_div_akfCovUpdate_scalar {M : ℕ} (hM : 0 < M) (v_bar : ℝ)
    (x : EuclideanSpace ℝ (Fin M)) (α_t : ℝ) :
    (akfCovUpdate (v_bar • (1 : Matrix (Fin M) (Fin M) ℝ)) x
      (skfPrelimGain v_bar x) α_t).trace / M =
      skfVarUpdate v_bar (skfSecondMoment v_bar x) α_t M := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have htr : (akfCovUpdate (v_bar • (1 : Matrix (Fin M) (Fin M) ℝ)) x
      (skfPrelimGain v_bar x) α_t).trace =
      (M : ℝ) * v_bar - v_bar * (skfSecondMoment v_bar x * α_t) := by
    simp only [Matrix.trace, Matrix.diag, akfCovUpdate_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      skfPrelimGain_apply, skfSecondMoment_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
      sq_abs]
    have hdiag : ∀ i : Fin M,
        (∑ j : Fin M,
          (v_bar * if i = j then 1 else 0) *
            ((if j = i then 1 else 0) - α_t * (x j * (v_bar * x i)))) =
          v_bar - v_bar * (v_bar * x i ^ 2 * α_t) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
        ring
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [hdiag]
    simp [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [htr, skfVarUpdate_def]
  field_simp [hMne]

/-- Complete scalar-variance Kalman filter (`sKF`) derivation from the approximate Kalman filter
equations when $V_{t-1} = v_{t-1} I_M$ (`\eqref{variance.update}`). -/
theorem skf_from_akf {M : ℕ} (hM : 0 < M) (v_prev ε : ℝ) (x : EuclideanSpace ℝ (Fin M))
    (α_t : ℝ) :
    let v_bar := skfPredVar v_prev ε
    let κ := skfPrelimGain v_bar x
    let s_t := skfSecondMoment v_bar x
    predictedCovMatrix (v_prev • (1 : Matrix (Fin M) (Fin M) ℝ)) ε =
        v_bar • (1 : Matrix (Fin M) (Fin M) ℝ) ∧
      prelimKalmanGain (v_bar • (1 : Matrix (Fin M) (Fin M) ℝ)) x = κ ∧
      predSecondMoment x κ = s_t ∧
      (akfCovUpdate (v_bar • (1 : Matrix (Fin M) (Fin M) ℝ)) x κ α_t).trace / M =
        skfVarUpdate v_bar s_t α_t M :=
  ⟨predictedCovMatrix_scalar v_prev ε,
    prelimKalmanGain_scalar (skfPredVar v_prev ε) x,
    predSecondMoment_skfPrelimGain (skfPredVar v_prev ε) x,
    trace_div_akfCovUpdate_scalar hM (skfPredVar v_prev ε) x α_t⟩

/-- Fixed-variance Kalman filter (`fKF`) derivation from the approximate Kalman filter equations
with fixed isotropic covariance $\overline{V} = \overline{v} I$ (`\eqref{fixed.variance}`). -/
theorem fkf_from_akf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w_prev x : EuclideanSpace ℝ ι) (v_bar h_t e_t : ℝ) :
    let V_bar := v_bar • (1 : Matrix ι ι ℝ)
    let κ := prelimKalmanGain V_bar x
    let s_t := predSecondMoment x κ
    let α_t := gainMultiplier h_t s_t
    akfWeightUpdate w_prev κ α_t e_t = fkfWeightUpdate w_prev x v_bar h_t e_t := by
  dsimp only
  rw [prelimKalmanGain_scalar, predSecondMoment_skfPrelimGain, gainMultiplier_def,
    skfSecondMoment_def, akfWeightUpdate_def, fkfWeightUpdate_def]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, skfPrelimGain_apply]
  ring

/-- Large-variance limit of `fKF` (`\eqref{fixed.variance.large.v}`): as $\overline{v} \to \infty$,
for $h_t > 0$ and $x_t \neq 0$, the `fKF` weight update converges to the `NLMS` weight update. -/
theorem tendsto_fkfWeightUpdate_nlms {ι : Type*} [Fintype ι] (w_prev x : EuclideanSpace ℝ ι)
    {h_t : ℝ} (hh : 0 < h_t) (hx : x ≠ 0) (e_t : ℝ) :
    Tendsto (fun v_bar ↦ fkfWeightUpdate w_prev x v_bar h_t e_t) atTop
      (nhds (nlmsWeightUpdate w_prev x e_t)) := by
  have hx_sq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hc : 0 < h_t * ‖x‖ ^ 2 := mul_pos hh hx_sq
  have hprod : Tendsto (fun v_bar ↦ v_bar * (h_t * ‖x‖ ^ 2)) atTop atTop :=
    tendsto_id.atTop_mul_const hc
  have hinv : Tendsto (fun v_bar ↦ (v_bar * (h_t * ‖x‖ ^ 2))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hprod
  have hden : Tendsto (fun v_bar ↦ (v_bar * (h_t * ‖x‖ ^ 2))⁻¹ + 1) atTop (nhds 1) := by
    simpa using hinv.add tendsto_const_nhds
  have hscalar : Tendsto (fun v_bar ↦ v_bar * h_t * e_t / (1 + v_bar * h_t * ‖x‖ ^ 2)) atTop
      (nhds (e_t / ‖x‖ ^ 2)) := by
    have hlim : Tendsto (fun v_bar ↦ (e_t / ‖x‖ ^ 2) / ((v_bar * (h_t * ‖x‖ ^ 2))⁻¹ + 1)) atTop
        (nhds (e_t / ‖x‖ ^ 2)) := by
      convert (tendsto_const_nhds (x := e_t / ‖x‖ ^ 2)).mul (hden.inv₀ one_ne_zero) using 1
      · ext v_bar
        simp [div_eq_mul_inv]
      · simp
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v_bar hv
    have h1 : v_bar * (h_t * ‖x‖ ^ 2) ≠ 0 := (mul_pos hv hc).ne'
    have h2 : 1 + v_bar * h_t * ‖x‖ ^ 2 ≠ 0 := by
      have : 0 < v_bar * h_t * ‖x‖ ^ 2 := mul_pos (mul_pos hv hh) hx_sq
      linarith
    field_simp [hx_sq.ne', h1, h2]
  simpa only [fkfWeightUpdate_def, nlmsWeightUpdate_def] using
    tendsto_const_nhds.add (hscalar.smul_const x)

/-- Fréchet derivative of $\theta \mapsto q(y_t - x_t^\top \theta)$ at $w_{t-1}$
(`\eqref{SG.algoritm.2}`): the differential is
$d\theta \mapsto \langle h_t e_t x_t, d\theta\rangle$. -/
theorem hasFDerivAt_quadMinorizer_compose {ι : Type*} [Fintype ι] (h_t C_q y : ℝ)
    (x w_prev : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun θ ↦ quadMinorizer h_t C_q (y - ⟪x, θ⟫))
      (innerSL ℝ ((h_t * predError y x w_prev) • x)) w_prev := by
  have h_err : HasFDerivAt (fun θ ↦ y - ⟪x, θ⟫) (-innerSL ℝ x) w_prev := by
    convert (hasFDerivAt_const y w_prev).sub (innerSL ℝ x).hasFDerivAt using 1
    · ext
      simp
    · simp
  have h_quad :
      HasDerivAt (quadMinorizer h_t C_q) (-h_t * (y - ⟪x, w_prev⟫)) (y - ⟪x, w_prev⟫) := by
    have hpow : HasDerivAt (fun e : ℝ ↦ e ^ 2) (2 * (y - ⟪x, w_prev⟫)) (y - ⟪x, w_prev⟫) := by
      simpa using hasDerivAt_pow 2 (y - ⟪x, w_prev⟫)
    convert ((hpow.const_mul (-(1 / 2) * h_t)).add_const C_q) using 1
    · funext e
      rw [quadMinorizer_def]
    · ring
  convert h_quad.comp_hasFDerivAt w_prev h_err using 1
  · rfl
  · ext dθ
    simp only [smul_apply, neg_apply, innerSL_apply_apply,
      smul_eq_mul, inner_smul_left, RCLike.conj_to_real, predError_def]
    ring

/-- Pointwise evaluation of the Fréchet derivative of $\theta \mapsto q(y_t - x_t^\top \theta)$ at
$w_{t-1}$ (`\eqref{SG.algoritm.2}`). -/
theorem fderiv_quadMinorizer_compose_apply {ι : Type*} [Fintype ι] (h_t C_q y : ℝ)
    (x w_prev dθ : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun θ ↦ quadMinorizer h_t C_q (y - ⟪x, θ⟫)) w_prev dθ =
      ⟪(h_t * predError y x w_prev) • x, dθ⟫ := by
  rw [(hasFDerivAt_quadMinorizer_compose h_t C_q y x w_prev).fderiv, innerSL_apply_apply]

/-- Stochastic-gradient (`SG`) update matches gradient ascent on $q(y_t - x_t^\top \theta)$
with step size $\overline{v}$ (`\eqref{SG.algoritm}`, `\eqref{SG.algoritm.2}`): for any gradient
vector $g$ representing the Fréchet derivative at $w_{t-1}$, $w_t = w_{t-1} + \overline{v} g$. -/
theorem sgWeightUpdate_eq_grad {ι : Type*} [Fintype ι] (h_t C_q y v_bar : ℝ)
    (x w_prev g : EuclideanSpace ℝ ι)
    (hg : HasFDerivAt (fun θ ↦ quadMinorizer h_t C_q (y - ⟪x, θ⟫)) (innerSL ℝ g) w_prev) :
    sgWeightUpdate w_prev x v_bar h_t (predError y x w_prev) = w_prev + v_bar • g := by
  have huniq : innerSL ℝ g = innerSL ℝ ((h_t * predError y x w_prev) • x) :=
    hg.unique (hasFDerivAt_quadMinorizer_compose h_t C_q y x w_prev)
  have hg_eq : g = (h_t * predError y x w_prev) • x := innerSL_inj.mp huniq
  rw [hg_eq, sgWeightUpdate_def, smul_smul, mul_assoc]

end SimplifiedKalmanDerivations

section GaussianSanityCheck

/-- Gaussian specialization of `SG` (`\eqref{LMS.algorithm}`): with $h_t = v_\eta^{-1}$, `SG`
reduces to the LMS algorithm $w_t = w_{t-1} + \mu x_t e_t$ with step size
$\mu = \overline{v} / v_\eta$. -/
theorem sgWeightUpdate_gaussian {ι : Type*} (w_prev x : EuclideanSpace ℝ ι)
    (v_bar v_η e_t : ℝ) :
    let μ := v_bar / v_η
    sgWeightUpdate w_prev x v_bar v_η⁻¹ e_t = w_prev + (μ * e_t) • x := by
  dsimp only
  rw [sgWeightUpdate_def, div_eq_mul_inv]

/-- Gaussian specialization of `fKF` (`\eqref{Regularized.NLMS}`): with $h_t = v_\eta^{-1}$
($v_\eta > 0$, $\overline{v} > 0$), `fKF` reduces to the regularized NLMS algorithm
$w_t = w_{t-1} + x_t \frac{e_t}{v_\eta / \overline{v} + \|x_t\|^2}$. -/
theorem fkfWeightUpdate_gaussian {ι : Type*} [Fintype ι] (w_prev x : EuclideanSpace ℝ ι)
    {v_bar v_η : ℝ} (hv_bar : 0 < v_bar) (hv_η : 0 < v_η) (e_t : ℝ) :
    fkfWeightUpdate w_prev x v_bar v_η⁻¹ e_t =
      w_prev + (e_t / (v_η / v_bar + ‖x‖ ^ 2)) • x := by
  rw [fkfWeightUpdate_def]
  congr 2
  have hden1 : 1 + v_bar * v_η⁻¹ * ‖x‖ ^ 2 ≠ 0 := by
    have : 0 ≤ v_bar * v_η⁻¹ * ‖x‖ ^ 2 := by positivity
    linarith
  have hden2 : v_η / v_bar + ‖x‖ ^ 2 ≠ 0 := by
    have : 0 < v_η / v_bar := div_pos hv_η hv_bar
    have : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
    linarith
  field_simp [hv_bar.ne', hv_η.ne', hden1, hden2]

/-- Gaussian specialization of `sKF` (`\eqref{w.t.BKF}`): with $h_t = v_\eta^{-1}$
($v_\eta > 0$, $\overline{v}_t > 0$), `sKF` reduces to the broadband Kalman filter
$w_t = w_{t-1} + x_t \frac{e_t}{v_\eta / \overline{v}_t + \|x_t\|^2}$. -/
theorem skfWeightUpdate_gaussian {ι : Type*} [Fintype ι] (w_prev x : EuclideanSpace ℝ ι)
    {v_bar_t v_η : ℝ} (hv_bar : 0 < v_bar_t) (hv_η : 0 < v_η) (e_t : ℝ) :
    let κ := skfPrelimGain v_bar_t x
    let s_t := skfSecondMoment v_bar_t x
    let α_t := gainMultiplier v_η⁻¹ s_t
    akfWeightUpdate w_prev κ α_t e_t =
      w_prev + (e_t / (v_η / v_bar_t + ‖x‖ ^ 2)) • x := by
  dsimp only
  rw [akfWeightUpdate_def, gainMultiplier_def, skfSecondMoment_def]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, skfPrelimGain_apply]
  have hden1 : 1 + v_η⁻¹ * (v_bar_t * ‖x‖ ^ 2) ≠ 0 := by
    have : 0 ≤ v_η⁻¹ * (v_bar_t * ‖x‖ ^ 2) := by positivity
    linarith
  have hden2 : v_η / v_bar_t + ‖x‖ ^ 2 ≠ 0 := by
    have : 0 < v_η / v_bar_t := div_pos hv_η hv_bar
    have : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
    linarith
  have hscalar :
      v_η⁻¹ / (1 + v_η⁻¹ * (v_bar_t * ‖x‖ ^ 2)) * e_t * (v_bar_t * x i) =
        e_t / (v_η / v_bar_t + ‖x‖ ^ 2) * x i := by
    field_simp [hv_bar.ne', hv_η.ne', hden1, hden2]
  linarith

/-- Gaussian specialization of `vKF` (`\eqref{w.t.vKF.Gaussian.case}`): with $h_t = v_\eta^{-1}$
($v_\eta > 0$, $\overline{v}_{t,i} \ge 0$), `vKF` reduces to the diagonal-variance Kalman filter
$w_t = w_{t-1} + (\overline{v}_t \odot x_t)
\frac{e_t}{v_\eta + \sum_i \overline{v}_{t,i} x_{t,i}^2}$. -/
theorem vkfWeightUpdate_gaussian {ι : Type*} [Fintype ι] (w_prev x : EuclideanSpace ℝ ι)
    {v_bar : ι → ℝ} (hv_bar : ∀ i, 0 ≤ v_bar i) {v_η : ℝ} (hv_η : 0 < v_η) (e_t : ℝ) :
    let κ := vkfPrelimGain v_bar x
    let s_t := predSecondMoment x κ
    let α_t := gainMultiplier v_η⁻¹ s_t
    akfWeightUpdate w_prev κ α_t e_t =
      w_prev + (e_t / (v_η + ∑ i : ι, v_bar i * x i ^ 2)) • vkfPrelimGain v_bar x := by
  dsimp only
  have hs : predSecondMoment x (vkfPrelimGain v_bar x) = ∑ i : ι, v_bar i * x i ^ 2 := by
    rw [predSecondMoment_def, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [vkfPrelimGain_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [akfWeightUpdate_def, gainMultiplier_def, hs]
  congr 2
  have hsum_nonneg : 0 ≤ ∑ i : ι, v_bar i * x i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv_bar i) (sq_nonneg (x i))
  have hden1 : 1 + v_η⁻¹ * ∑ i : ι, v_bar i * x i ^ 2 ≠ 0 := by positivity
  have hden2 : v_η + ∑ i : ι, v_bar i * x i ^ 2 ≠ 0 := by linarith
  field_simp [hv_η.ne', hden1, hden2]

/-- Reduction of `vKF` with a constant variance vector $\overline{v}_t = \overline{v}_t \mathbf{1}$
to `sKF` (`\eqref{variance.update}`, `\eqref{w.t.BKF}`, `\eqref{w.t.vKF.Gaussian.case}`). -/
theorem vkf_const_eq_skf {M : ℕ} (hM : 0 < M) (v_prev ε α_t : ℝ)
    (x : EuclideanSpace ℝ (Fin M)) :
    let v_bar := skfPredVar v_prev ε
    let κ_v := vkfPrelimGain (fun _ : Fin M ↦ v_bar) x
    let κ_s := skfPrelimGain v_bar x
    vkfPredVar (fun _ : Fin M ↦ v_prev) ε = (fun _ : Fin M ↦ v_bar) ∧
      κ_v = κ_s ∧
      predSecondMoment x κ_v = skfSecondMoment v_bar x ∧
      (∑ i : Fin M, vkfVarUpdate (fun _ : Fin M ↦ v_bar) x κ_v α_t i) / M =
        skfVarUpdate v_bar (skfSecondMoment v_bar x) α_t M := by
  dsimp only
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hκ : vkfPrelimGain (fun _ : Fin M ↦ skfPredVar v_prev ε) x =
      skfPrelimGain (skfPredVar v_prev ε) x := by
    ext i
    simp
  have hs : predSecondMoment x (vkfPrelimGain (fun _ : Fin M ↦ skfPredVar v_prev ε) x) =
      skfSecondMoment (skfPredVar v_prev ε) x := by
    rw [hκ, predSecondMoment_skfPrelimGain]
  refine ⟨rfl, hκ, hs, ?_⟩
  rw [hκ]
  simp only [vkfVarUpdate_apply, skfPrelimGain_apply, skfVarUpdate_def, skfSecondMoment_def,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hsum : ∑ i : Fin M, skfPredVar v_prev ε * (1 - skfPredVar v_prev ε * x i * x i * α_t) =
      (M : ℝ) * skfPredVar v_prev ε -
        skfPredVar v_prev ε * (skfPredVar v_prev ε * (∑ i : Fin M, x i ^ 2) * α_t) := by
    calc
      ∑ i : Fin M, skfPredVar v_prev ε * (1 - skfPredVar v_prev ε * x i * x i * α_t)
        = ∑ i : Fin M, (skfPredVar v_prev ε -
            skfPredVar v_prev ε * (skfPredVar v_prev ε * x i ^ 2 * α_t)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
      _ = (M : ℝ) * skfPredVar v_prev ε -
            skfPredVar v_prev ε * (skfPredVar v_prev ε * (∑ i : Fin M, x i ^ 2) * α_t) := by
              simp [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [hsum]
  field_simp [hMne]

end GaussianSanityCheck

end Papers.arxiv_2502_18325
