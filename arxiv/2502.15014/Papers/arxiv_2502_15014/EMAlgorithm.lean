module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Geadah, Juncal Arbelaiz, Harrison
   Ritz, Nathaniel D. Daw, Jonathan D. Cohen, Jonathan W. Pillow, "Inferring System and Optimal
   Control Parameters of Closed-Loop Systems from Partial Observations", arXiv:2502.15014,
   https://arxiv.org/abs/2502.15014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Matrix.LogDet
import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Expectation-Maximization Algorithm, ELBO Monotonicity, and Appendix B M-Step Updates

This module formalizes the EM algorithm analysis of Geadah et al. (`arXiv:2502.15014`,
Section 2.3 and Appendix B, `CDC24.tex:348-356, 739-887`) under standard Lean axioms:

- **Section 2.3 (`em_elbo_monotonicity`, `em_eq10_counterexample`)**: general measure-theoretic
  EM ELBO monotonicity inequality `log Z_θ - log Z_{θ'} ≥ Q(θ | θ') - Q(θ' | θ')`, together with
  an explicit 1D Gaussian counterexample (`𝒩(0, 1/100)`) showing that the literal Eq. (10)
  inequality `log p_θ(y) ≥ Q(θ | θ')` (which omits the posterior differential entropy term
  `H(p(x | y, θ'))`) fails when the posterior differential entropy is negative.
- **Appendix B sufficient statistics (`suffM_sample`, `suffM_delta_sample`, `suffY_sample`,
  `suffY_tilde_sample`, pooled versions, and Model (b) block partitions)**: exact outer-product
  definitions and block-matrix identities matching Eqs. (19) and (21a)–(21b).
- **Appendix B Model (a) expected log-likelihood & M-step optimality (`emObjA`,
  `trace_quad_ge_minimizer`, `neg_logDet_sub_trace_inv_mul_le`, `mstep_F_maximizes_emObjA`,
  `mstep_C_maximizes_emObjA`, `mstep_W0_maximizes_emObjA`, `mstep_V_maximizes_emObjA`,
  `mstep_W_maximizes_emObjA`, `hasFDerivAt_emObjA_F`)**: global optimality and uniqueness of all
  five closed-form M-step updates in Eq. (20).
- **Closed-loop identification remark (`remark_closedLoop_derivatives_redundant`)**: vanishing of
  the Fréchet derivatives `∂_A Q_(a)`, `∂_B Q_(a)`, and `∂_K Q_(a)` whenever
  `A - B K = M_Δᵀ M_{(0,T-1)}⁻¹`.
- **Appendix B Model (b) with control observations (`emObjB`, `mstep_Vu_maximizes_emObjB`,
  `fderiv_emObjB_K_eq_zero_iff`, `mstep_K_eq_22b_when_matched_horizon`,
  `mstep_K_eq_22b_full_horizon`, `mstep_K_not_redundant_in_model_b`)**: global optimality of the
  Eq. (22a) update for `V_u`, first-order stationarity Eq. (22b) in `K` for both matched
  (`0..T-1`) and full (`0..T`) control horizons, and non-redundancy of `∂_K Q_(b) = 0`.
-/

public section

namespace Papers.arxiv_2502_15014

open Matrix MeasureTheory
open scoped Matrix BigOperators Matrix.Norms.Elementwise NNReal

/-! ### Section 2.3: EM ELBO Monotonicity and Eq. (10) Discrepancy (`CDC24.tex:348-356`) -/

section EMELBO

/-- General EM ELBO monotonicity inequality: for strictly positive integrable joint densities
`p` (at parameter `θ`) and `p'` (at parameter `θ'`) with positive marginals `Z = ∫ p` and
`Z' = ∫ p'` and posterior `q'(x) = p'(x) / Z'`,
`log Z - log Z' ≥ Q(θ | θ') - Q(θ' | θ')` (`CDC24.tex:348-356`). -/
theorem em_elbo_monotonicity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p p' : Ω → ℝ} (hp : ∀ x, 0 < p x) (hp' : ∀ x, 0 < p' x)
    (hint_p : Integrable p μ) (hint_p' : Integrable p' μ)
    (hZ : 0 < ∫ x, p x ∂μ) (hZ' : 0 < ∫ x, p' x ∂μ)
    (hint_log_p : Integrable (fun x ↦ (p' x / ∫ z, p' z ∂μ) * Real.log (p x)) μ)
    (hint_log_p' : Integrable (fun x ↦ (p' x / ∫ z, p' z ∂μ) * Real.log (p' x)) μ) :
    (∫ x, (p' x / ∫ z, p' z ∂μ) * Real.log (p x) ∂μ) -
      (∫ x, (p' x / ∫ z, p' z ∂μ) * Real.log (p' x) ∂μ) ≤
      Real.log (∫ x, p x ∂μ) - Real.log (∫ x, p' x ∂μ) := by
  set Z : ℝ := ∫ x, p x ∂μ
  set Z' : ℝ := ∫ x, p' x ∂μ
  set q' : Ω → ℝ := fun x ↦ p' x / Z'
  have hq'_pos : ∀ x, 0 < q' x := fun x ↦ div_pos (hp' x) hZ'
  have hint_q' : Integrable q' μ := hint_p'.div_const Z'
  have hint_pZ : Integrable (fun x ↦ p x / Z) μ := hint_p.div_const Z
  have h_int_q' : ∫ x, q' x ∂μ = 1 := by
    change ∫ x, p' x / Z' ∂μ = 1
    rw [integral_div, div_self hZ'.ne']
  have h_int_pZ : ∫ x, p x / Z ∂μ = 1 := by rw [integral_div, div_self hZ.ne']
  have hpt : ∀ x,
      (q' x * Real.log (p x) - q' x * Real.log (p' x)) -
        (Real.log Z - Real.log Z') * q' x ≤ p x / Z - q' x := by
    intro x
    have hr_pos : 0 < (p x / Z) / q' x := div_pos (div_pos (hp x) hZ) (hq'_pos x)
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr_pos) (hq'_pos x).le
    have hrhs : q' x * ((p x / Z) / q' x - 1) = p x / Z - q' x := by
      rw [mul_sub, mul_div_cancel₀ _ (hq'_pos x).ne', mul_one]
    have hlog_eq : Real.log ((p x / Z) / q' x) =
        Real.log (p x) - Real.log (p' x) - (Real.log Z - Real.log Z') := by
      rw [Real.log_div (div_pos (hp x) hZ).ne' (hq'_pos x).ne',
        Real.log_div (hp x).ne' hZ.ne', Real.log_div (hp' x).ne' hZ'.ne']
      ring
    rw [hlog_eq, hrhs] at hmul
    linarith
  have h_sub_log : Integrable (fun x ↦ q' x * Real.log (p x) - q' x * Real.log (p' x)) μ :=
    hint_log_p.sub hint_log_p'
  have h_const_q' : Integrable (fun x ↦ (Real.log Z - Real.log Z') * q' x) μ :=
    hint_q'.const_mul (Real.log Z - Real.log Z')
  have h_lhs_int : Integrable (fun x ↦
      (q' x * Real.log (p x) - q' x * Real.log (p' x)) -
        (Real.log Z - Real.log Z') * q' x) μ := h_sub_log.sub h_const_q'
  have h_rhs_int : Integrable (fun x ↦ p x / Z - q' x) μ := hint_pZ.sub hint_q'
  have h_int_le := integral_mono h_lhs_int h_rhs_int hpt
  rw [integral_sub h_sub_log h_const_q', integral_sub hint_log_p hint_log_p',
    integral_const_mul, h_int_q', mul_one,
    integral_sub hint_pZ hint_q', h_int_pZ, h_int_q', sub_self] at h_int_le
  linarith

/-- Explicit counterexample to the literal inequality `log p_θ(y) ≥ Q(θ | θ')` stated in Eq. (10)
(`CDC24.tex:349`): omitting the posterior differential entropy `H(p(x | y, θ'))` causes Eq. (10) to
fail for a 1D Gaussian `𝒩(0, 1/100)` where `Z_θ = 1`, `log Z_θ = 0`, and
`Q(θ | θ) = -(1/2) log(2 π e / 100) > 0`. -/
theorem em_eq10_counterexample :
    ∃ p : ℝ → ℝ, (∀ x, 0 < p x) ∧ Integrable p volume ∧
      Integrable (fun x ↦ (p x / ∫ z, p z) * Real.log (p x)) volume ∧
      Real.log (∫ x, p x) < ∫ x, (p x / ∫ z, p z) * Real.log (p x) := by
  let v : ℝ≥0 := ⟨(1 / 100 : ℝ), by positivity⟩
  have hv_val : (v : ℝ) = 1 / 100 := rfl
  have hv_pos : (0 : ℝ) < (v : ℝ) := by rw [hv_val]; positivity
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 : (v : ℝ) = 0 := by rw [h]; rfl
    linarith
  let p : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 v
  have hp_pos : ∀ x, 0 < p x := fun x ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v x hv_ne
  have hp_int : Integrable p volume := ProbabilityTheory.integrable_gaussianPDFReal 0 v
  have hp_one : ∫ z, p z = 1 := ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv_ne
  have h2pv_pos : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  have hlog_p : ∀ x, Real.log (p x) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) - x ^ 2 / (2 * (v : ℝ)) := by
    intro x
    change Real.log (ProbabilityTheory.gaussianPDFReal 0 v x) = _
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero]
    rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr h2pv_pos).ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt h2pv_pos.le, Real.log_exp]
    ring
  have hmem2 : MemLp (fun x : ℝ ↦ x) 2 (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  have hsq_int_g : Integrable (fun x : ℝ ↦ x ^ 2) (ProbabilityTheory.gaussianReal 0 v) :=
    hmem2.integrable_sq
  have hsq_eq_v : ∫ x, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 v) = (v : ℝ) := by
    have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := v)
    rw [ProbabilityTheory.variance_eq_integral hmem2.aestronglyMeasurable.aemeasurable] at hvar
    have hmean : ∫ x, x ∂(ProbabilityTheory.gaussianReal 0 v) = 0 :=
      ProbabilityTheory.integral_id_gaussianReal
    simpa only [hmean, sub_zero] using hvar
  have hf_int_g : Integrable (fun x : ℝ ↦ Real.log (p x)) (ProbabilityTheory.gaussianReal 0 v) := by
    have heq : (fun x : ℝ ↦ Real.log (p x)) =
        fun x ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) - x ^ 2 / (2 * (v : ℝ)) :=
      funext hlog_p
    rw [heq]
    exact (integrable_const _).sub (hsq_int_g.div_const _)
  have h_log_int_vol : Integrable (fun x ↦ (p x / ∫ z, p z) * Real.log (p x)) volume := by
    simp only [hp_one, div_one]
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv_ne] at hf_int_g
    have hiff := (integrable_withDensity_iff_integrable_smul₀'
      (ProbabilityTheory.measurable_gaussianPDF 0 v).aemeasurable
      (Filter.Eventually.of_forall (fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top))).mp hf_int_g
    refine hiff.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [ProbabilityTheory.toReal_gaussianPDF, smul_eq_mul, p]
  refine ⟨p, hp_pos, hp_int, h_log_int_vol, ?_⟩
  simp only [hp_one, Real.log_one, div_one]
  have h_int_eq : ∫ x, p x * Real.log (p x) =
      ∫ x, Real.log (p x) ∂(ProbabilityTheory.gaussianReal 0 v) := by
    simpa only [smul_eq_mul, p] using
      (ProbabilityTheory.integral_gaussianReal_eq_integral_smul
        (μ := (0 : ℝ)) (v := v) (f := fun x ↦ Real.log (p x)) hv_ne).symm
  rw [h_int_eq]
  have h_eval : ∫ x, Real.log (p x) ∂(ProbabilityTheory.gaussianReal 0 v) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ) * Real.exp 1) := by
    have heq : (fun x : ℝ ↦ Real.log (p x)) =
        fun x ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) - x ^ 2 / (2 * (v : ℝ)) :=
      funext hlog_p
    rw [heq, integral_sub (integrable_const _) (hsq_int_g.div_const _),
      integral_const, probReal_univ, one_smul, integral_div, hsq_eq_v,
      div_mul_cancel_right₀ hv_pos.ne' (2 : ℝ),
      Real.log_mul h2pv_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  rw [h_eval]
  have hprod_pos : 0 < 2 * Real.pi * (v : ℝ) * Real.exp 1 := by positivity
  have hprod_lt_one : 2 * Real.pi * (v : ℝ) * Real.exp 1 < 1 := by
    rw [hv_val]
    nlinarith [Real.pi_pos, Real.pi_lt_four, Real.exp_pos 1, Real.exp_one_lt_d9]
  linarith [Real.log_neg hprod_pos hprod_lt_one]

end EMELBO

/-! ### Appendix B: Sufficient Statistics and Model (b) Partitions (`CDC24.tex:782-794, 824-858`) -/

section SufficientStats

variable {n d d_x d_u : Type*}

/-- Per-sample state second-moment sufficient statistic
`M_{(t₁, t₂)}^{(i)} = ∑_{t = t₁}^{t₂} (m_t^{(i)} m_t^{(i)⊤} + Σ_t^{(i)})`
(Eq. (19a), `CDC24.tex:785`). -/
def suffM_sample {T : ℕ} (m : Fin (T + 1) → n → ℝ)
    (Sig : Fin (T + 1) → Matrix n n ℝ) (t₁ t₂ : ℕ) : Matrix n n ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ t₁ ≤ t.val ∧ t.val ≤ t₂),
    (vecMulVec (m t) (m t) + Sig t)

lemma suffM_sample_def {T : ℕ} (m : Fin (T + 1) → n → ℝ)
    (Sig : Fin (T + 1) → Matrix n n ℝ) (t₁ t₂ : ℕ) :
    suffM_sample m Sig t₁ t₂ =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ t₁ ≤ t.val ∧ t.val ≤ t₂),
        (vecMulVec (m t) (m t) + Sig t) := by rfl

/-- Per-sample lag-one cross-moment sufficient statistic
`M_Δ^{(i)} = ∑_{t = 1}^T (m_{t-1}^{(i)} m_t^{(i)⊤} + Σ_{t-1, t}^{(i)})`
(Eq. (19b), `CDC24.tex:786`). -/
def suffM_delta_sample {T : ℕ} (m : Fin (T + 1) → n → ℝ)
    (Sig_lag : Fin T → Matrix n n ℝ) : Matrix n n ℝ :=
  ∑ t : Fin T, (vecMulVec (m t.castSucc) (m t.succ) + Sig_lag t)

lemma suffM_delta_sample_def {T : ℕ} (m : Fin (T + 1) → n → ℝ)
    (Sig_lag : Fin T → Matrix n n ℝ) :
    suffM_delta_sample m Sig_lag =
      ∑ t : Fin T, (vecMulVec (m t.castSucc) (m t.succ) + Sig_lag t) := by rfl

/-- Per-sample observation second-moment sufficient statistic
`Y^{(i)} = ∑_{t = 0}^T y_t^{(i)} y_t^{(i)⊤}` (Eq. (19c), `CDC24.tex:787`). -/
def suffY_sample {T : ℕ} (y : Fin (T + 1) → d → ℝ) : Matrix d d ℝ :=
  ∑ t : Fin (T + 1), vecMulVec (y t) (y t)

lemma suffY_sample_def {T : ℕ} (y : Fin (T + 1) → d → ℝ) :
    suffY_sample y = ∑ t : Fin (T + 1), vecMulVec (y t) (y t) := by rfl

/-- Per-sample state-observation cross-moment sufficient statistic
`Ỹ^{(i)} = ∑_{t = 0}^T m_t^{(i)} y_t^{(i)⊤}` (Eq. (19c), `CDC24.tex:787`). -/
def suffY_tilde_sample {T : ℕ} (m : Fin (T + 1) → n → ℝ)
    (y : Fin (T + 1) → d → ℝ) : Matrix n d ℝ :=
  ∑ t : Fin (T + 1), vecMulVec (m t) (y t)

lemma suffY_tilde_sample_def {T : ℕ} (m : Fin (T + 1) → n → ℝ)
    (y : Fin (T + 1) → d → ℝ) :
    suffY_tilde_sample m y = ∑ t : Fin (T + 1), vecMulVec (m t) (y t) := by rfl

/-- Pooled state second-moment sufficient statistic `ℳ_{(t₁, t₂)} = ∑_i M_{(t₁, t₂)}^{(i)}`
(`CDC24.tex:793`). -/
def pooledM {N T : ℕ} (m : Fin N → Fin (T + 1) → n → ℝ)
    (Sig : Fin N → Fin (T + 1) → Matrix n n ℝ) (t₁ t₂ : ℕ) : Matrix n n ℝ :=
  ∑ i : Fin N, suffM_sample (m i) (Sig i) t₁ t₂

lemma pooledM_def {N T : ℕ} (m : Fin N → Fin (T + 1) → n → ℝ)
    (Sig : Fin N → Fin (T + 1) → Matrix n n ℝ) (t₁ t₂ : ℕ) :
    pooledM m Sig t₁ t₂ = ∑ i : Fin N, suffM_sample (m i) (Sig i) t₁ t₂ := by rfl

/-- Pooled lag-one cross-moment sufficient statistic `ℳ_Δ = ∑_i M_Δ^{(i)}` (`CDC24.tex:793`). -/
def pooledM_delta {N T : ℕ} (m : Fin N → Fin (T + 1) → n → ℝ)
    (Sig_lag : Fin N → Fin T → Matrix n n ℝ) : Matrix n n ℝ :=
  ∑ i : Fin N, suffM_delta_sample (m i) (Sig_lag i)

lemma pooledM_delta_def {N T : ℕ} (m : Fin N → Fin (T + 1) → n → ℝ)
    (Sig_lag : Fin N → Fin T → Matrix n n ℝ) :
    pooledM_delta m Sig_lag = ∑ i : Fin N, suffM_delta_sample (m i) (Sig_lag i) := by rfl

/-- Pooled observation second-moment sufficient statistic `𝒴 = ∑_i Y^{(i)}` (`CDC24.tex:793`). -/
def pooledY {N T : ℕ} (y : Fin N → Fin (T + 1) → d → ℝ) : Matrix d d ℝ :=
  ∑ i : Fin N, suffY_sample (y i)

lemma pooledY_def {N T : ℕ} (y : Fin N → Fin (T + 1) → d → ℝ) :
    pooledY y = ∑ i : Fin N, suffY_sample (y i) := by rfl

/-- Pooled state-observation cross-moment sufficient statistic `Ỹ = ∑_i Ỹ^{(i)}`
(`CDC24.tex:793`). -/
def pooledY_tilde {N T : ℕ} (m : Fin N → Fin (T + 1) → n → ℝ)
    (y : Fin N → Fin (T + 1) → d → ℝ) : Matrix n d ℝ :=
  ∑ i : Fin N, suffY_tilde_sample (m i) (y i)

lemma pooledY_tilde_def {N T : ℕ} (m : Fin N → Fin (T + 1) → n → ℝ)
    (y : Fin N → Fin (T + 1) → d → ℝ) :
    pooledY_tilde m y = ∑ i : Fin N, suffY_tilde_sample (m i) (y i) := by rfl

/-- Per-sample state-observation block `Y_{xx}^{(i)} = ∑_{t=0}^T y_{x,t}^{(i)} y_{x,t}^{(i)⊤}`
(Eq. (21a), `CDC24.tex:837-845`). -/
def suffY_xx_sample {T : ℕ} (yx : Fin (T + 1) → d_x → ℝ) : Matrix d_x d_x ℝ :=
  ∑ t : Fin (T + 1), vecMulVec (yx t) (yx t)

lemma suffY_xx_sample_def {T : ℕ} (yx : Fin (T + 1) → d_x → ℝ) :
    suffY_xx_sample yx = ∑ t : Fin (T + 1), vecMulVec (yx t) (yx t) := by rfl

/-- Per-sample state-control observation block
`Y_{xu}^{(i)} = ∑_{t=0}^T y_{x,t}^{(i)} y_{u,t}^{(i)⊤}` (Eq. (21a), `CDC24.tex:837-845`). -/
def suffY_xu_sample {T : ℕ} (yx : Fin (T + 1) → d_x → ℝ)
    (yu : Fin (T + 1) → d_u → ℝ) : Matrix d_x d_u ℝ :=
  ∑ t : Fin (T + 1), vecMulVec (yx t) (yu t)

/-- Per-sample control-observation block `Y_{uu}^{(i)} = ∑_{t=0}^T y_{u,t}^{(i)} y_{u,t}^{(i)⊤}`
(Eq. (21a), `CDC24.tex:837-845`). -/
def suffY_uu_sample {T : ℕ} (yu : Fin (T + 1) → d_u → ℝ) : Matrix d_u d_u ℝ :=
  ∑ t : Fin (T + 1), vecMulVec (yu t) (yu t)

lemma suffY_uu_sample_def {T : ℕ} (yu : Fin (T + 1) → d_u → ℝ) :
    suffY_uu_sample yu = ∑ t : Fin (T + 1), vecMulVec (yu t) (yu t) := by rfl

/-- Per-sample latent-state to state-observation block
`Ỹ_{xx}^{(i)} = ∑_{t=0}^T m_t^{(i)} y_{x,t}^{(i)⊤}` (Eq. (21b), `CDC24.tex:849-856`). -/
def suffY_tilde_xx_sample {T : ℕ} (m : Fin (T + 1) → n → ℝ)
    (yx : Fin (T + 1) → d_x → ℝ) : Matrix n d_x ℝ :=
  ∑ t : Fin (T + 1), vecMulVec (m t) (yx t)

lemma suffY_tilde_xx_sample_def {T : ℕ} (m : Fin (T + 1) → n → ℝ)
    (yx : Fin (T + 1) → d_x → ℝ) :
    suffY_tilde_xx_sample m yx = ∑ t : Fin (T + 1), vecMulVec (m t) (yx t) := by rfl

/-- Per-sample latent-state to control-observation block
`Ỹ_{xu}^{(i)} = ∑_{t=0}^T m_t^{(i)} y_{u,t}^{(i)⊤}` (Eq. (21b), `CDC24.tex:849-856`). -/
def suffY_tilde_xu_sample {T : ℕ} (m : Fin (T + 1) → n → ℝ)
    (yu : Fin (T + 1) → d_u → ℝ) : Matrix n d_u ℝ :=
  ∑ t : Fin (T + 1), vecMulVec (m t) (yu t)

lemma suffY_tilde_xu_sample_def {T : ℕ} (m : Fin (T + 1) → n → ℝ)
    (yu : Fin (T + 1) → d_u → ℝ) :
    suffY_tilde_xu_sample m yu = ∑ t : Fin (T + 1), vecMulVec (m t) (yu t) := by rfl

/-- Pooled block `𝒴_{xx} = ∑_i Y_{xx}^{(i)}` (`CDC24.tex:858`). -/
def pooledY_xx {N T : ℕ} (yx : Fin N → Fin (T + 1) → d_x → ℝ) : Matrix d_x d_x ℝ :=
  ∑ i : Fin N, suffY_xx_sample (yx i)

lemma pooledY_xx_def {N T : ℕ} (yx : Fin N → Fin (T + 1) → d_x → ℝ) :
    pooledY_xx yx = ∑ i : Fin N, suffY_xx_sample (yx i) := by rfl

/-- Pooled block `𝒴_{xu} = ∑_i Y_{xu}^{(i)}` (`CDC24.tex:858`). -/
def pooledY_xu {N T : ℕ} (yx : Fin N → Fin (T + 1) → d_x → ℝ)
    (yu : Fin N → Fin (T + 1) → d_u → ℝ) : Matrix d_x d_u ℝ :=
  ∑ i : Fin N, suffY_xu_sample (yx i) (yu i)

/-- Pooled block `𝒴_{uu} = ∑_i Y_{uu}^{(i)}` (`CDC24.tex:858`). -/
def pooledY_uu {N T : ℕ} (yu : Fin N → Fin (T + 1) → d_u → ℝ) : Matrix d_u d_u ℝ :=
  ∑ i : Fin N, suffY_uu_sample (yu i)

lemma pooledY_uu_def {N T : ℕ} (yu : Fin N → Fin (T + 1) → d_u → ℝ) :
    pooledY_uu yu = ∑ i : Fin N, suffY_uu_sample (yu i) := by rfl

/-- Pooled block `Ỹ_{xx} = ∑_i Ỹ_{xx}^{(i)}` (`CDC24.tex:858`). -/
def pooledY_tilde_xx {N T : ℕ} (m : Fin N → Fin (T + 1) → n → ℝ)
    (yx : Fin N → Fin (T + 1) → d_x → ℝ) : Matrix n d_x ℝ :=
  ∑ i : Fin N, suffY_tilde_xx_sample (m i) (yx i)

lemma pooledY_tilde_xx_def {N T : ℕ} (m : Fin N → Fin (T + 1) → n → ℝ)
    (yx : Fin N → Fin (T + 1) → d_x → ℝ) :
    pooledY_tilde_xx m yx = ∑ i : Fin N, suffY_tilde_xx_sample (m i) (yx i) := by rfl

/-- Pooled block `Ỹ_{xu} = ∑_i Ỹ_{xu}^{(i)}` (`CDC24.tex:858`). -/
def pooledY_tilde_xu {N T : ℕ} (m : Fin N → Fin (T + 1) → n → ℝ)
    (yu : Fin N → Fin (T + 1) → d_u → ℝ) : Matrix n d_u ℝ :=
  ∑ i : Fin N, suffY_tilde_xu_sample (m i) (yu i)

lemma pooledY_tilde_xu_def {N T : ℕ} (m : Fin N → Fin (T + 1) → n → ℝ)
    (yu : Fin N → Fin (T + 1) → d_u → ℝ) :
    pooledY_tilde_xu m yu = ∑ i : Fin N, suffY_tilde_xu_sample (m i) (yu i) := by rfl

/-- Block-matrix partition identity for `Y^{(i)}` under joint state-control observations
`y_t = [y_{x,t}; y_{u,t}]` (Eq. (21a), `CDC24.tex:837-845`). -/
theorem suffY_sample_sum_elim {T : ℕ} (yx : Fin (T + 1) → d_x → ℝ)
    (yu : Fin (T + 1) → d_u → ℝ) :
    suffY_sample (fun t ↦ Sum.elim (yx t) (yu t)) =
      Matrix.fromBlocks (suffY_xx_sample yx) (suffY_xu_sample yx yu)
        (suffY_xu_sample yx yu)ᵀ (suffY_uu_sample yu) := by
  ext r c
  cases r <;> cases c <;>
    simp [suffY_sample, suffY_xx_sample, suffY_xu_sample, suffY_uu_sample,
      Matrix.sum_apply, vecMulVec_apply, mul_comm]

/-- Pooled block-matrix partition identity for `𝒴` (Eq. (21a), `CDC24.tex:858`). -/
theorem pooledY_sum_elim {N T : ℕ} (yx : Fin N → Fin (T + 1) → d_x → ℝ)
    (yu : Fin N → Fin (T + 1) → d_u → ℝ) :
    pooledY (fun i t ↦ Sum.elim (yx i t) (yu i t)) =
      Matrix.fromBlocks (pooledY_xx yx) (pooledY_xu yx yu)
        (pooledY_xu yx yu)ᵀ (pooledY_uu yu) := by
  ext r c
  simp only [pooledY_def, Matrix.sum_apply, suffY_sample_sum_elim]
  cases r <;> cases c <;>
    simp [pooledY_xx, pooledY_xu, pooledY_uu, Matrix.sum_apply]

/-- Block partition identity for `Ỹ^{(i)} = [Ỹ_{xx}^{(i)}, Ỹ_{xu}^{(i)}]`
(Eq. (21b), `CDC24.tex:849-856`). -/
theorem suffY_tilde_sample_sum_elim {T : ℕ} (m : Fin (T + 1) → n → ℝ)
    (yx : Fin (T + 1) → d_x → ℝ) (yu : Fin (T + 1) → d_u → ℝ) :
    suffY_tilde_sample m (fun t ↦ Sum.elim (yx t) (yu t)) =
      Matrix.of (fun r ↦ Sum.elim (suffY_tilde_xx_sample m yx r)
        (suffY_tilde_xu_sample m yu r)) := by
  ext r c
  cases c <;>
    simp [suffY_tilde_sample, suffY_tilde_xx_sample, suffY_tilde_xu_sample,
      Matrix.sum_apply, vecMulVec_apply]

/-- Pooled block partition identity for `Ỹ = [Ỹ_{xx}, Ỹ_{xu}]`
(Eq. (21b), `CDC24.tex:858`). -/
theorem pooledY_tilde_sum_elim {N T : ℕ} (m : Fin N → Fin (T + 1) → n → ℝ)
    (yx : Fin N → Fin (T + 1) → d_x → ℝ) (yu : Fin N → Fin (T + 1) → d_u → ℝ) :
    pooledY_tilde m (fun i t ↦ Sum.elim (yx i t) (yu i t)) =
      Matrix.of (fun r ↦ Sum.elim (pooledY_tilde_xx m yx r)
        (pooledY_tilde_xu m yu r)) := by
  ext r c
  simp only [pooledY_tilde_def, Matrix.sum_apply, suffY_tilde_sample_sum_elim, Matrix.of_apply]
  cases c <;> simp [pooledY_tilde_xx, pooledY_tilde_xu, Matrix.sum_apply]

end SufficientStats

/-! ### Core Matrix Quadratic Completion and Gaussian Covariance MLE Lemmas -/

section MatrixOptimality

variable {p n : Type*} [Fintype p] [Fintype n]

private lemma posDef_mul_inv [DecidableEq n] {M : Matrix n n ℝ} (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

private lemma posDef_inv_mul [DecidableEq n] {M : Matrix n n ℝ} (hM : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

private lemma trace_mul_transpose_self_nonneg (A : Matrix p n ℝ) :
    0 ≤ (A * Aᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)

private lemma trace_mul_transpose_self_eq_zero_iff (A : Matrix p n ℝ) :
    (A * Aᵀ).trace = 0 ↔ A = 0 := by
  constructor
  · intro htr
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] at htr
    have hrow : ∀ i : p, ∑ j : n, A i j * A i j = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A k j))).mp htr i (Finset.mem_univ i)
    ext i j
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ mul_self_nonneg (A i k))).mp (hrow i) j (Finset.mem_univ j))
  · intro hA
    rw [hA, Matrix.zero_mul, Matrix.trace_zero]

private lemma trace_posDef_quad_nonneg
    {P : Matrix p p ℝ} {M : Matrix n n ℝ} (hP : P.PosDef) (hM : M.PosDef) (D : Matrix p n ℝ) :
    0 ≤ (P * (D * M * Dᵀ)).trace := by
  classical
  obtain ⟨CP, hCP⟩ := hP.exists_generalLinearGroup_mul_transpose_eq
  obtain ⟨CM, hCM⟩ := hM.exists_generalLinearGroup_mul_transpose_eq
  let A : Matrix p n ℝ := (CP : Matrix p p ℝ)ᵀ * D * (CM : Matrix n n ℝ)
  have htr : (P * (D * M * Dᵀ)).trace = (A * Aᵀ).trace := by
    have h2 : (P * (D * M * Dᵀ)).trace =
        ((CP : Matrix p p ℝ) * ((CP : Matrix p p ℝ)ᵀ * D * (CM : Matrix n n ℝ) *
          (CM : Matrix n n ℝ)ᵀ * Dᵀ)).trace := by
      rw [← hCP, ← hCM]
      simp only [Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_comm]
    congr 1
    simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr]
  exact trace_mul_transpose_self_nonneg A

private lemma trace_posDef_quad_eq_zero_iff
    {P : Matrix p p ℝ} {M : Matrix n n ℝ} (hP : P.PosDef) (hM : M.PosDef) (D : Matrix p n ℝ) :
    (P * (D * M * Dᵀ)).trace = 0 ↔ D = 0 := by
  classical
  obtain ⟨CP, hCP⟩ := hP.exists_generalLinearGroup_mul_transpose_eq
  obtain ⟨CM, hCM⟩ := hM.exists_generalLinearGroup_mul_transpose_eq
  let A : Matrix p n ℝ := (CP : Matrix p p ℝ)ᵀ * D * (CM : Matrix n n ℝ)
  have htr : (P * (D * M * Dᵀ)).trace = (A * Aᵀ).trace := by
    have h2 : (P * (D * M * Dᵀ)).trace =
        ((CP : Matrix p p ℝ) * ((CP : Matrix p p ℝ)ᵀ * D * (CM : Matrix n n ℝ) *
          (CM : Matrix n n ℝ)ᵀ * Dᵀ)).trace := by
      rw [← hCP, ← hCM]
      simp only [Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_comm]
    congr 1
    simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr, trace_mul_transpose_self_eq_zero_iff]
  constructor
  · intro hA
    have hCP_mul : (CP : Matrix p p ℝ) *
        ((CP⁻¹ : Matrix.GeneralLinearGroup p ℝ) : Matrix p p ℝ) = 1 := by
      simp
    have hCP_inv : ((CP⁻¹ : Matrix.GeneralLinearGroup p ℝ) : Matrix p p ℝ)ᵀ *
        (CP : Matrix p p ℝ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hCP_mul, Matrix.transpose_one]
    have hCM_inv : (CM : Matrix n n ℝ) *
        ((CM⁻¹ : Matrix.GeneralLinearGroup n ℝ) : Matrix n n ℝ) = 1 := by
      simp
    calc D = (1 : Matrix p p ℝ) * D * (1 : Matrix n n ℝ) := by simp
      _ = (((CP⁻¹ : Matrix.GeneralLinearGroup p ℝ) : Matrix p p ℝ)ᵀ * (CP : Matrix p p ℝ)ᵀ) *
          D * ((CM : Matrix n n ℝ) * ((CM⁻¹ : Matrix.GeneralLinearGroup n ℝ) : Matrix n n ℝ)) := by
            rw [hCP_inv, hCM_inv]
      _ = ((CP⁻¹ : Matrix.GeneralLinearGroup p ℝ) : Matrix p p ℝ)ᵀ * A *
          ((CM⁻¹ : Matrix.GeneralLinearGroup n ℝ) : Matrix n n ℝ) := by
            simp only [A, Matrix.mul_assoc]
      _ = 0 := by rw [hA, Matrix.mul_zero, Matrix.zero_mul]
  · intro hD
    simp [A, hD]

omit [Fintype p] in
private lemma quad_complete_square [DecidableEq n] {M : Matrix n n ℝ} (hM : M.PosDef)
    (M₁ : Matrix p p ℝ) (M_Δ : Matrix n p ℝ) (F : Matrix p n ℝ) :
    M₁ - M_Δᵀ * Fᵀ - F * M_Δ + F * M * Fᵀ =
      (M₁ - M_Δᵀ * (M_Δᵀ * M⁻¹)ᵀ - (M_Δᵀ * M⁻¹) * M_Δ +
        (M_Δᵀ * M⁻¹) * M * (M_Δᵀ * M⁻¹)ᵀ) +
      (F - M_Δᵀ * M⁻¹) * M * (F - M_Δᵀ * M⁻¹)ᵀ := by
  have hM_inv_M : M⁻¹ * M = 1 := posDef_inv_mul hM
  have hM_M_inv : M * M⁻¹ = 1 := posDef_mul_inv hM
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := hM.inv.isHermitian.eq
  have hleft : (M_Δᵀ * M⁻¹) * M = M_Δᵀ := by rw [Matrix.mul_assoc, hM_inv_M, Matrix.mul_one]
  have hright : M * (M_Δᵀ * M⁻¹)ᵀ = M_Δ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hMinvT, ← Matrix.mul_assoc, hM_M_inv,
      Matrix.one_mul]
  have hterm : M_Δᵀ * (M_Δᵀ * M⁻¹)ᵀ = M_Δᵀ * M⁻¹ * M_Δ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hMinvT, Matrix.mul_assoc]
  have hexp : (F - M_Δᵀ * M⁻¹) * M * (F - M_Δᵀ * M⁻¹)ᵀ =
      F * M * Fᵀ - F * M_Δ - M_Δᵀ * Fᵀ + M_Δᵀ * M⁻¹ * M_Δ := by
    rw [Matrix.sub_mul, hleft, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.sub_mul, Matrix.mul_assoc F M (M_Δᵀ * M⁻¹)ᵀ, hright, hterm]
    abel
  have hhat : M₁ - M_Δᵀ * (M_Δᵀ * M⁻¹)ᵀ - (M_Δᵀ * M⁻¹) * M_Δ +
      (M_Δᵀ * M⁻¹) * M * (M_Δᵀ * M⁻¹)ᵀ = M₁ - M_Δᵀ * M⁻¹ * M_Δ := by
    rw [hleft, hterm]
    abel
  rw [hhat, hexp]
  abel

/-- Matrix quadratic completion bound: for positive definite `P` and `M`, the quadratic form
`F ↦ Tr(P (M₁ - M_Δᵀ Fᵀ - F M_Δ + F M Fᵀ))` is globally minimized at `F_hat = M_Δᵀ M⁻¹`. -/
theorem trace_quad_ge_minimizer [DecidableEq n]
    {P : Matrix p p ℝ} {M : Matrix n n ℝ} (hP : P.PosDef) (hM : M.PosDef)
    (M₁ : Matrix p p ℝ) (M_Δ : Matrix n p ℝ) (F : Matrix p n ℝ) :
    (P * (M₁ - M_Δᵀ * (M_Δᵀ * M⁻¹)ᵀ - (M_Δᵀ * M⁻¹) * M_Δ +
      (M_Δᵀ * M⁻¹) * M * (M_Δᵀ * M⁻¹)ᵀ)).trace ≤
      (P * (M₁ - M_Δᵀ * Fᵀ - F * M_Δ + F * M * Fᵀ)).trace := by
  set Q₀ : Matrix p p ℝ :=
    M₁ - M_Δᵀ * (M_Δᵀ * M⁻¹)ᵀ - (M_Δᵀ * M⁻¹) * M_Δ + (M_Δᵀ * M⁻¹) * M * (M_Δᵀ * M⁻¹)ᵀ
  rw [quad_complete_square hM M₁ M_Δ F, Matrix.mul_add P Q₀, Matrix.trace_add]
  linarith [trace_posDef_quad_nonneg hP hM (F - M_Δᵀ * M⁻¹)]

/-- Uniqueness of the matrix quadratic minimizer: equality in `trace_quad_ge_minimizer` holds
if and only if `F = M_Δᵀ M⁻¹`. -/
theorem trace_quad_eq_minimizer_iff [DecidableEq n]
    {P : Matrix p p ℝ} {M : Matrix n n ℝ} (hP : P.PosDef) (hM : M.PosDef)
    (M₁ : Matrix p p ℝ) (M_Δ : Matrix n p ℝ) (F : Matrix p n ℝ) :
    (P * (M₁ - M_Δᵀ * Fᵀ - F * M_Δ + F * M * Fᵀ)).trace =
      (P * (M₁ - M_Δᵀ * (M_Δᵀ * M⁻¹)ᵀ - (M_Δᵀ * M⁻¹) * M_Δ +
        (M_Δᵀ * M⁻¹) * M * (M_Δᵀ * M⁻¹)ᵀ)).trace ↔ F = M_Δᵀ * M⁻¹ := by
  set Q₀ : Matrix p p ℝ :=
    M₁ - M_Δᵀ * (M_Δᵀ * M⁻¹)ᵀ - (M_Δᵀ * M⁻¹) * M_Δ + (M_Δᵀ * M⁻¹) * M * (M_Δᵀ * M⁻¹)ᵀ
  rw [quad_complete_square hM M₁ M_Δ F, Matrix.mul_add P Q₀, Matrix.trace_add]
  constructor
  · intro h
    have h0 : (P * ((F - M_Δᵀ * M⁻¹) * M * (F - M_Δᵀ * M⁻¹)ᵀ)).trace = 0 := by linarith
    exact sub_eq_zero.mp ((trace_posDef_quad_eq_zero_iff hP hM (F - M_Δᵀ * M⁻¹)).mp h0)
  · intro hF
    rw [hF, sub_self, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero,
      add_zero]

/-- Fundamental Gaussian covariance MLE inequality: for positive definite `S` and `S_hat`,
`-log det S - Tr(S⁻¹ S_hat) ≤ -log det S_hat - |p|`. -/
theorem neg_logDet_sub_trace_inv_mul_le [DecidableEq p] {S S_hat : Matrix p p ℝ}
    (hS : S.PosDef) (hS_hat : S_hat.PosDef) :
    -Real.log S.det - (S⁻¹ * S_hat).trace ≤ -Real.log S_hat.det - Fintype.card p := by
  have hle := Matrix.log_det_le_add_trace_mul_sub hS hS_hat
  have htr := Matrix.trace_inv_mul_sub_self hS.det_pos.ne' S_hat
  linarith

/-- Uniqueness of the Gaussian covariance MLE: equality in `neg_logDet_sub_trace_inv_mul_le`
holds if and only if `S = S_hat`. -/
theorem neg_logDet_sub_trace_inv_mul_eq_iff [DecidableEq p] {S S_hat : Matrix p p ℝ}
    (hS : S.PosDef) (hS_hat : S_hat.PosDef) :
    -Real.log S.det - (S⁻¹ * S_hat).trace = -Real.log S_hat.det - Fintype.card p ↔
      S = S_hat := by
  have hiff := Matrix.log_det_eq_add_trace_mul_sub_iff hS hS_hat
  have htr := Matrix.trace_inv_mul_sub_self hS.det_pos.ne' S_hat
  exact ⟨fun h ↦ hiff.mp (by linarith), fun h ↦ by linarith [hiff.mpr h]⟩

private lemma log_det_two_pi_smul [DecidableEq p] {S : Matrix p p ℝ} (hS : S.PosDef) :
    Real.log ((2 * Real.pi) • S).det =
      (Fintype.card p : ℝ) * Real.log (2 * Real.pi) + Real.log S.det := by
  rw [Matrix.det_smul, Real.log_mul (pow_pos (by positivity) _).ne' hS.det_pos.ne',
    Real.log_pow]

private lemma cov_mle_le [DecidableEq p] {c : ℝ} (hc : 0 < c) {S Q : Matrix p p ℝ}
    (hS : S.PosDef) (hQ : Q.PosDef) :
    -(c / 2) * Real.log ((2 * Real.pi) • S).det - (1 / 2) * (S⁻¹ * Q).trace ≤
      -(c / 2) * Real.log ((2 * Real.pi) • (c⁻¹ • Q)).det -
        (1 / 2) * ((c⁻¹ • Q)⁻¹ * Q).trace := by
  have hShat : (c⁻¹ • Q).PosDef := hQ.smul (inv_pos.mpr hc)
  have hle := neg_logDet_sub_trace_inv_mul_le hS hShat
  have htr1 : (S⁻¹ * (c⁻¹ • Q)).trace = c⁻¹ * (S⁻¹ * Q).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have htr2 : ((c⁻¹ • Q)⁻¹ * Q).trace = c * Fintype.card p := by
    have hmul : (c⁻¹ • Q)⁻¹ * Q = c • ((c⁻¹ • Q)⁻¹ * (c⁻¹ • Q)) := by
      rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    rw [hmul, posDef_inv_mul hShat, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  rw [log_det_two_pi_smul hS, log_det_two_pi_smul hShat, htr2]
  rw [htr1] at hle
  have hscaled := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ c / 2)
  have hc_cancel : c / 2 * (c⁻¹ * (S⁻¹ * Q).trace) = (1 / 2) * (S⁻¹ * Q).trace := by
    field_simp [hc.ne']
  linarith

private lemma cov_mle_eq_iff [DecidableEq p] {c : ℝ} (hc : 0 < c) {S Q : Matrix p p ℝ}
    (hS : S.PosDef) (hQ : Q.PosDef) :
    -(c / 2) * Real.log ((2 * Real.pi) • S).det - (1 / 2) * (S⁻¹ * Q).trace =
      -(c / 2) * Real.log ((2 * Real.pi) • (c⁻¹ • Q)).det -
        (1 / 2) * ((c⁻¹ • Q)⁻¹ * Q).trace ↔ S = c⁻¹ • Q := by
  have hShat : (c⁻¹ • Q).PosDef := hQ.smul (inv_pos.mpr hc)
  have hiff := neg_logDet_sub_trace_inv_mul_eq_iff hS hShat
  have htr1 : (S⁻¹ * (c⁻¹ • Q)).trace = c⁻¹ * (S⁻¹ * Q).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have htr2 : ((c⁻¹ • Q)⁻¹ * Q).trace = c * Fintype.card p := by
    have hmul : (c⁻¹ • Q)⁻¹ * Q = c • ((c⁻¹ • Q)⁻¹ * (c⁻¹ • Q)) := by
      rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    rw [hmul, posDef_inv_mul hShat, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  rw [log_det_two_pi_smul hS, log_det_two_pi_smul hShat, htr2]
  rw [htr1] at hiff
  constructor
  · intro heq
    apply hiff.mp
    have hc_cancel : c / 2 * (c⁻¹ * (S⁻¹ * Q).trace) = (1 / 2) * (S⁻¹ * Q).trace := by
      field_simp [hc.ne']
    have h0 : (c / 2) * (-Real.log S.det - c⁻¹ * (S⁻¹ * Q).trace -
        (-Real.log (c⁻¹ • Q).det - Fintype.card p)) = 0 := by linarith
    have hhalf : (c / 2 : ℝ) ≠ 0 := by positivity
    linarith [(mul_eq_zero.mp h0).resolve_left hhalf]
  · intro hS_eq
    rw [hS_eq]
    linarith

private lemma trace_mul_transpose_eq_zero_forall_iff (G : Matrix p n ℝ) :
    (∀ H : Matrix p n ℝ, (G * Hᵀ).trace = 0) ↔ G = 0 :=
  ⟨fun h ↦ (trace_mul_transpose_self_eq_zero_iff G).mp (h G),
   fun hG H ↦ by rw [hG, Matrix.zero_mul, Matrix.trace_zero]⟩

/-- Continuous linear map `H ↦ Tr(P (M_Δᵀ - F M) Hᵀ)` giving the Fréchet derivative of
`X ↦ -(1/2) Tr(P (M₁ - M_Δᵀ Xᵀ - X M_Δ + X M Xᵀ))` at `F`. -/
noncomputable def traceQuadFDeriv (P : Matrix p p ℝ) (M : Matrix n n ℝ)
    (M_Δ : Matrix n p ℝ) (F : Matrix p n ℝ) : Matrix p n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ (P * (M_Δᵀ - F * M) * Hᵀ).trace
      map_add' := fun H₁ H₂ ↦ by rw [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r H ↦ by
        rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }

@[simp]
lemma traceQuadFDeriv_apply (P : Matrix p p ℝ) (M : Matrix n n ℝ)
    (M_Δ : Matrix n p ℝ) (F H : Matrix p n ℝ) :
    traceQuadFDeriv P M M_Δ F H = (P * (M_Δᵀ - F * M) * Hᵀ).trace := by rfl

private lemma hasFDerivAt_neg_half_trace_quad
    {P : Matrix p p ℝ} {M : Matrix n n ℝ}
    (hP : P.IsHermitian) (hM : M.IsHermitian)
    (M₁ : Matrix p p ℝ) (M_Δ : Matrix n p ℝ) (F : Matrix p n ℝ) :
    HasFDerivAt
      (fun X : Matrix p n ℝ ↦
        -(1 / 2 : ℝ) * (P * (M₁ - M_Δᵀ * Xᵀ - X * M_Δ + X * M * Xᵀ)).trace)
      (traceQuadFDeriv P M M_Δ F) F := by
  have : IsNormableSpace ℝ (Matrix p n ℝ) := isNormableSpace_of_finiteDimensional
  let L₁ : Matrix p n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (P * (M_Δᵀ * Xᵀ)).trace
      map_add' := fun X₁ X₂ ↦ by
        rw [Matrix.transpose_add, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r X ↦ by
        rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
          RingHom.id_apply] }
  let L₂ : Matrix p n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (P * (X * M_Δ)).trace
      map_add' := fun X₁ X₂ ↦ by rw [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r X ↦ by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  let B_lin : Matrix p n ℝ →ₗ[ℝ] Matrix p n ℝ →L[ℝ] ℝ :=
    { toFun := fun X ↦ LinearMap.toContinuousLinearMap
        { toFun := fun Y ↦ (P * (X * M * Yᵀ)).trace
          map_add' := fun Y₁ Y₂ ↦ by
            rw [Matrix.transpose_add, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun r Y ↦ by
            rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
              RingHom.id_apply] }
      map_add' := fun X₁ X₂ ↦ by
        ext Y
        simp [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r X ↦ by
        ext Y
        simp [Matrix.smul_mul, Matrix.trace_smul] }
  let B : Matrix p n ℝ →L[ℝ] Matrix p n ℝ →L[ℝ] ℝ := B_lin.toContinuousLinearMap
  have hL₁_apply : ∀ X, L₁ X = (P * (M_Δᵀ * Xᵀ)).trace := fun _ ↦ rfl
  have hL₂_apply : ∀ X, L₂ X = (P * (X * M_Δ)).trace := fun _ ↦ rfl
  have hB_apply : ∀ X Y, B X Y = (P * (X * M * Yᵀ)).trace := fun _ _ ↦ rfl
  have hB : HasFDerivAt (fun X : Matrix p n ℝ ↦ (P * (X * M * Xᵀ)).trace)
      ((B F).comp (ContinuousLinearMap.id ℝ _) + B.flip F) F :=
    B.hasFDerivAt.clm_apply (hasFDerivAt_id F)
  have hfun : (fun X : Matrix p n ℝ ↦
      -(1 / 2 : ℝ) * (P * (M₁ - M_Δᵀ * Xᵀ - X * M_Δ + X * M * Xᵀ)).trace) =
      fun X ↦ -(1 / 2 : ℝ) * ((P * M₁).trace - L₁ X - L₂ X + (P * (X * M * Xᵀ)).trace) := by
    ext X
    rw [hL₁_apply, hL₂_apply, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_sub]
  rw [hfun]
  have hd : HasFDerivAt
      (fun X : Matrix p n ℝ ↦
        -(1 / 2 : ℝ) * ((P * M₁).trace - L₁ X - L₂ X + (P * (X * M * Xᵀ)).trace))
      ((-(1 / 2 : ℝ)) • ((((0 : Matrix p n ℝ →L[ℝ] ℝ) - L₁) - L₂) +
        ((B F).comp (ContinuousLinearMap.id ℝ _) + B.flip F))) F :=
    ((((hasFDerivAt_const (P * M₁).trace F).sub L₁.hasFDerivAt).sub L₂.hasFDerivAt).add
      hB).const_mul (-(1 / 2 : ℝ))
  convert hd using 1
  ext H
  have hPT : Pᵀ = P := hP.eq
  have hMT : Mᵀ = M := hM.eq
  have htr_L2 : (P * (H * M_Δ)).trace = (P * (M_Δᵀ * Hᵀ)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul, hPT,
      Matrix.trace_mul_comm]
  have htr_sym : (P * (H * M * Fᵀ)).trace = (P * (F * M * Hᵀ)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hPT, hMT, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [traceQuadFDeriv_apply, smul_apply, sub_apply, add_apply, zero_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
    smul_eq_mul, hL₁_apply, hL₂_apply, hB_apply]
  rw [htr_L2, htr_sym, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  simp only [Matrix.mul_assoc]
  ring

end MatrixOptimality

/-! ### Appendix B: Model (a) Expected Log-Likelihood and M-Step Optimality (Eq. (20)) -/

section ModelA

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n] [DecidableEq d]

/-- Expected complete-data log-likelihood `𝒬_{(a)}(F, C, W₀, V, W)` for observation Model (a)
as a function of parameters and pooled sufficient statistics (`CDC24.tex:752-760, 795-811`). -/
noncomputable def emObjA (N T : ℕ)
    (M00 M0Tm1 M1T M0T MΔ : Matrix n n ℝ) (Y : Matrix d d ℝ) (Ytilde : Matrix n d ℝ)
    (F : Matrix n n ℝ) (C : Matrix d n ℝ)
    (W₀ : Matrix n n ℝ) (V : Matrix d d ℝ) (W : Matrix n n ℝ) : ℝ :=
  -((N : ℝ) / 2) * Real.log ((2 * Real.pi) • W₀).det
  - ((N : ℝ) * ((T : ℝ) + 1) / 2) * Real.log ((2 * Real.pi) • V).det
  - ((N : ℝ) * (T : ℝ) / 2) * Real.log ((2 * Real.pi) • W).det
  - (1 / 2) * (W₀⁻¹ * M00).trace
  - (1 / 2) * (V⁻¹ * (Y - C * Ytilde - Ytildeᵀ * Cᵀ + C * M0T * Cᵀ)).trace
  - (1 / 2) * (W⁻¹ * (M1T - MΔᵀ * Fᵀ - F * MΔ + F * M0Tm1 * Fᵀ)).trace

lemma emObjA_def (N T : ℕ)
    (M00 M0Tm1 M1T M0T MΔ : Matrix n n ℝ) (Y : Matrix d d ℝ) (Ytilde : Matrix n d ℝ)
    (F : Matrix n n ℝ) (C : Matrix d n ℝ)
    (W₀ : Matrix n n ℝ) (V : Matrix d d ℝ) (W : Matrix n n ℝ) :
    emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V W =
      -((N : ℝ) / 2) * Real.log ((2 * Real.pi) • W₀).det
      - ((N : ℝ) * ((T : ℝ) + 1) / 2) * Real.log ((2 * Real.pi) • V).det
      - ((N : ℝ) * (T : ℝ) / 2) * Real.log ((2 * Real.pi) • W).det
      - (1 / 2) * (W₀⁻¹ * M00).trace
      - (1 / 2) * (V⁻¹ * (Y - C * Ytilde - Ytildeᵀ * Cᵀ + C * M0T * Cᵀ)).trace
      - (1 / 2) * (W⁻¹ * (M1T - MΔᵀ * Fᵀ - F * MΔ + F * M0Tm1 * Fᵀ)).trace := by rfl

/-- Exact global M-step optimality of `F_hat = M_Δᵀ M_{(0,T-1)}⁻¹` in Eq. (20)
(`CDC24.tex:800`), with uniqueness. -/
theorem mstep_F_maximizes_emObjA (N T : ℕ)
    (M00 M0Tm1 M1T M0T MΔ : Matrix n n ℝ) (Y : Matrix d d ℝ) (Ytilde : Matrix n d ℝ)
    (F : Matrix n n ℝ) (C : Matrix d n ℝ)
    (W₀ : Matrix n n ℝ) (V : Matrix d d ℝ) (W : Matrix n n ℝ)
    (hW : W.PosDef) (hM0Tm1 : M0Tm1.PosDef) :
    emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V W ≤
      emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde (MΔᵀ * M0Tm1⁻¹) C W₀ V W ∧
    (emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V W =
      emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde (MΔᵀ * M0Tm1⁻¹) C W₀ V W ↔
        F = MΔᵀ * M0Tm1⁻¹) := by
  have hle := trace_quad_ge_minimizer hW.inv hM0Tm1 M1T MΔ F
  have hiff := trace_quad_eq_minimizer_iff hW.inv hM0Tm1 M1T MΔ F
  simp only [emObjA_def]
  exact ⟨by linarith, ⟨fun h ↦ hiff.mp (by linarith), fun hF ↦ by rw [hF]⟩⟩

/-- Exact global M-step optimality of `C_hat = Ỹᵀ M_{(0,T)}⁻¹` in Eq. (20)
(`CDC24.tex:800`), with uniqueness. -/
theorem mstep_C_maximizes_emObjA (N T : ℕ)
    (M00 M0Tm1 M1T M0T MΔ : Matrix n n ℝ) (Y : Matrix d d ℝ) (Ytilde : Matrix n d ℝ)
    (F : Matrix n n ℝ) (C : Matrix d n ℝ)
    (W₀ : Matrix n n ℝ) (V : Matrix d d ℝ) (W : Matrix n n ℝ)
    (hV : V.PosDef) (hM0T : M0T.PosDef) :
    emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V W ≤
      emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F (Ytildeᵀ * M0T⁻¹) W₀ V W ∧
    (emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V W =
      emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F (Ytildeᵀ * M0T⁻¹) W₀ V W ↔
        C = Ytildeᵀ * M0T⁻¹) := by
  have hle := trace_quad_ge_minimizer hV.inv hM0T Y Ytilde C
  have hiff := trace_quad_eq_minimizer_iff hV.inv hM0T Y Ytilde C
  have hcomm : ∀ X : Matrix d n ℝ,
      Y - X * Ytilde - Ytildeᵀ * Xᵀ + X * M0T * Xᵀ =
        Y - Ytildeᵀ * Xᵀ - X * Ytilde + X * M0T * Xᵀ := fun _ ↦ by abel
  simp only [emObjA_def, hcomm]
  exact ⟨by linarith, ⟨fun h ↦ hiff.mp (by linarith), fun hC ↦ by rw [hC]⟩⟩

/-- Exact global M-step optimality of `W₀_hat = (1 / N) • M_{(0,0)}` in Eq. (20)
(`CDC24.tex:803`), with uniqueness. -/
theorem mstep_W0_maximizes_emObjA {N : ℕ} (hN : 0 < N) (T : ℕ)
    (M00 M0Tm1 M1T M0T MΔ : Matrix n n ℝ) (Y : Matrix d d ℝ) (Ytilde : Matrix n d ℝ)
    (F : Matrix n n ℝ) (C : Matrix d n ℝ)
    (W₀ : Matrix n n ℝ) (V : Matrix d d ℝ) (W : Matrix n n ℝ)
    (hW₀ : W₀.PosDef) (hM00 : M00.PosDef) :
    emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V W ≤
      emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C ((1 / (N : ℝ)) • M00) V W ∧
    (emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V W =
      emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C ((1 / (N : ℝ)) • M00) V W ↔
        W₀ = (1 / (N : ℝ)) • M00) := by
  have hc : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hle := cov_mle_le hc hW₀ hM00
  have hiff := cov_mle_eq_iff hc hW₀ hM00
  rw [one_div]
  simp only [emObjA_def]
  exact ⟨by linarith, ⟨fun h ↦ hiff.mp (by linarith), fun hW0 ↦ by rw [hW0]⟩⟩

/-- Exact global M-step optimality of
`V_hat = (1 / (N (T + 1))) • (Y - C Ỹ - Ỹᵀ Cᵀ + C M_{(0,T)} Cᵀ)` in Eq. (20) (`CDC24.tex:805`),
with uniqueness. -/
theorem mstep_V_maximizes_emObjA {N : ℕ} (hN : 0 < N) (T : ℕ)
    (M00 M0Tm1 M1T M0T MΔ : Matrix n n ℝ) (Y : Matrix d d ℝ) (Ytilde : Matrix n d ℝ)
    (F : Matrix n n ℝ) (C : Matrix d n ℝ)
    (W₀ : Matrix n n ℝ) (V : Matrix d d ℝ) (W : Matrix n n ℝ)
    (hV : V.PosDef) (hS_V : (Y - C * Ytilde - Ytildeᵀ * Cᵀ + C * M0T * Cᵀ).PosDef) :
    let V_hat : Matrix d d ℝ :=
      (1 / ((N : ℝ) * ((T : ℝ) + 1))) • (Y - C * Ytilde - Ytildeᵀ * Cᵀ + C * M0T * Cᵀ)
    emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V W ≤
      emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V_hat W ∧
    (emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V W =
      emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V_hat W ↔ V = V_hat) := by
  have hc : (0 : ℝ) < (N : ℝ) * ((T : ℝ) + 1) := by positivity
  have hle := cov_mle_le hc hV hS_V
  have hiff := cov_mle_eq_iff hc hV hS_V
  dsimp only
  rw [one_div]
  simp only [emObjA_def]
  exact ⟨by linarith, ⟨fun h ↦ hiff.mp (by linarith), fun hVeq ↦ by rw [hVeq]⟩⟩

/-- Exact global M-step optimality of
`W_hat = (1 / (N T)) • (M_{(1,T)} - M_Δᵀ Fᵀ - F M_Δ + F M_{(0,T-1)} Fᵀ)` in Eq. (20)
(`CDC24.tex:807-809`), with uniqueness. -/
theorem mstep_W_maximizes_emObjA {N T : ℕ} (hN : 0 < N) (hT : 0 < T)
    (M00 M0Tm1 M1T M0T MΔ : Matrix n n ℝ) (Y : Matrix d d ℝ) (Ytilde : Matrix n d ℝ)
    (F : Matrix n n ℝ) (C : Matrix d n ℝ)
    (W₀ : Matrix n n ℝ) (V : Matrix d d ℝ) (W : Matrix n n ℝ)
    (hW : W.PosDef) (hS_W : (M1T - MΔᵀ * Fᵀ - F * MΔ + F * M0Tm1 * Fᵀ).PosDef) :
    let W_hat : Matrix n n ℝ :=
      (1 / ((N : ℝ) * (T : ℝ))) • (M1T - MΔᵀ * Fᵀ - F * MΔ + F * M0Tm1 * Fᵀ)
    emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V W ≤
      emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V W_hat ∧
    (emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V W =
      emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V W_hat ↔ W = W_hat) := by
  have hc : (0 : ℝ) < (N : ℝ) * (T : ℝ) := by positivity
  have hle := cov_mle_le hc hW hS_W
  have hiff := cov_mle_eq_iff hc hW hS_W
  dsimp only
  rw [one_div]
  simp only [emObjA_def]
  exact ⟨by linarith, ⟨fun h ↦ hiff.mp (by linarith), fun hWeq ↦ by rw [hWeq]⟩⟩

/-- Fréchet derivative of `F ↦ 𝒬_{(a)}(F, C, W₀, V, W)`:
`D_F 𝒬_{(a)}(F)[H] = Tr(W⁻¹ (M_Δᵀ - F M_{(0,T-1)}) Hᵀ)`. -/
theorem hasFDerivAt_emObjA_F (N T : ℕ)
    (M00 M0Tm1 M1T M0T MΔ : Matrix n n ℝ) (Y : Matrix d d ℝ) (Ytilde : Matrix n d ℝ)
    (F : Matrix n n ℝ) (C : Matrix d n ℝ)
    (W₀ : Matrix n n ℝ) (V : Matrix d d ℝ) (W : Matrix n n ℝ)
    (hW : W.PosDef) (hM0Tm1 : M0Tm1.PosDef) :
    HasFDerivAt (fun F' : Matrix n n ℝ ↦ emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F' C W₀ V W)
      (traceQuadFDeriv W⁻¹ M0Tm1 MΔ F) F := by
  let c₀ : ℝ :=
    -((N : ℝ) / 2) * Real.log ((2 * Real.pi) • W₀).det
    - ((N : ℝ) * ((T : ℝ) + 1) / 2) * Real.log ((2 * Real.pi) • V).det
    - ((N : ℝ) * (T : ℝ) / 2) * Real.log ((2 * Real.pi) • W).det
    - (1 / 2) * (W₀⁻¹ * M00).trace
    - (1 / 2) * (V⁻¹ * (Y - C * Ytilde - Ytildeᵀ * Cᵀ + C * M0T * Cᵀ)).trace
  have hfun : (fun F' : Matrix n n ℝ ↦ emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F' C W₀ V W) =
      fun F' ↦ c₀ + -(1 / 2 : ℝ) *
        (W⁻¹ * (M1T - MΔᵀ * F'ᵀ - F' * MΔ + F' * M0Tm1 * F'ᵀ)).trace := by
    ext F'
    simp only [emObjA_def, c₀]
    ring
  rw [hfun]
  have hq := hasFDerivAt_neg_half_trace_quad hW.inv.isHermitian hM0Tm1.isHermitian M1T MΔ F
  have hsum : HasFDerivAt
      (fun F' : Matrix n n ℝ ↦ c₀ + -(1 / 2 : ℝ) *
        (W⁻¹ * (M1T - MΔᵀ * F'ᵀ - F' * MΔ + F' * M0Tm1 * F'ᵀ)).trace)
      (0 + traceQuadFDeriv W⁻¹ M0Tm1 MΔ F) F :=
    (hasFDerivAt_const c₀ F).add hq
  rwa [zero_add] at hsum

/-- Stationarity equivalence for `F`: `D_F 𝒬_{(a)}(F) = 0 ↔ F = M_Δᵀ M_{(0,T-1)}⁻¹`. -/
theorem fderiv_emObjA_F_eq_zero_iff (N T : ℕ)
    (M00 M0Tm1 M1T M0T MΔ : Matrix n n ℝ) (Y : Matrix d d ℝ) (Ytilde : Matrix n d ℝ)
    (F : Matrix n n ℝ) (C : Matrix d n ℝ)
    (W₀ : Matrix n n ℝ) (V : Matrix d d ℝ) (W : Matrix n n ℝ)
    (hW : W.PosDef) (hM0Tm1 : M0Tm1.PosDef) :
    fderiv ℝ (fun F' : Matrix n n ℝ ↦ emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F' C W₀ V W) F = 0 ↔
      F = MΔᵀ * M0Tm1⁻¹ := by
  rw [(hasFDerivAt_emObjA_F N T M00 M0Tm1 M1T M0T MΔ Y Ytilde F C W₀ V W hW hM0Tm1).fderiv]
  constructor
  · intro h0
    have htr : ∀ H : Matrix n n ℝ, (W⁻¹ * (MΔᵀ - F * M0Tm1) * Hᵀ).trace = 0 := fun H ↦ by
      simpa [traceQuadFDeriv_apply] using congrArg (fun L : Matrix n n ℝ →L[ℝ] ℝ ↦ L H) h0
    have hprod : W⁻¹ * (MΔᵀ - F * M0Tm1) = 0 :=
      (trace_mul_transpose_eq_zero_forall_iff _).mp htr
    have hdiff : MΔᵀ - F * M0Tm1 = 0 := by
      calc MΔᵀ - F * M0Tm1 = (W * W⁻¹) * (MΔᵀ - F * M0Tm1) := by
            rw [posDef_mul_inv hW, Matrix.one_mul]
        _ = W * (W⁻¹ * (MΔᵀ - F * M0Tm1)) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hprod, Matrix.mul_zero]
    calc F = F * (M0Tm1 * M0Tm1⁻¹) := by rw [posDef_mul_inv hM0Tm1, Matrix.mul_one]
      _ = (F * M0Tm1) * M0Tm1⁻¹ := by rw [Matrix.mul_assoc]
      _ = MΔᵀ * M0Tm1⁻¹ := by rw [(sub_eq_zero.mp hdiff).symm]
  · intro hF
    ext H
    simp only [traceQuadFDeriv_apply, zero_apply]
    rw [hF, Matrix.mul_assoc MΔᵀ, posDef_inv_mul hM0Tm1, Matrix.mul_one, sub_self,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]

/-! ### Remark: Closed-Loop Identification Redundancy in Model (a) (`CDC24.tex:816-818`) -/

/-- Remark (Closed-loop identification, `CDC24.tex:816-818`): under observation Model (a) with
closed-loop dynamics `F(A, B, K) = A - B K`, whenever `A - B K = M_Δᵀ M_{(0,T-1)}⁻¹`, the three
partial Fréchet derivatives `∂_A 𝒬_{(a)}`, `∂_B 𝒬_{(a)}`, and `∂_K 𝒬_{(a)}` vanish identically
(so they impose no additional constraints identifying `A`, `B`, or `K` individually). -/
theorem remark_closedLoop_derivatives_redundant {m : Type*} [Fintype m]
    (N T : ℕ)
    (M00 M0Tm1 M1T M0T MΔ : Matrix n n ℝ) (Y : Matrix d d ℝ) (Ytilde : Matrix n d ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (C : Matrix d n ℝ) (W₀ : Matrix n n ℝ) (V : Matrix d d ℝ) (W : Matrix n n ℝ)
    (hW : W.PosDef) (hM0Tm1 : M0Tm1.PosDef)
    (hF : A - B * K = MΔᵀ * M0Tm1⁻¹) :
    fderiv ℝ (fun A' : Matrix n n ℝ ↦
        emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde (A' - B * K) C W₀ V W) A = 0 ∧
    fderiv ℝ (fun B' : Matrix n m ℝ ↦
        emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde (A - B' * K) C W₀ V W) B = 0 ∧
    fderiv ℝ (fun K' : Matrix m n ℝ ↦
        emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde (A - B * K') C W₀ V W) K = 0 := by
  have hDF0 : traceQuadFDeriv W⁻¹ M0Tm1 MΔ (A - B * K) = 0 := by
    ext H
    simp only [traceQuadFDeriv_apply, zero_apply]
    rw [hF, Matrix.mul_assoc MΔᵀ, posDef_inv_mul hM0Tm1, Matrix.mul_one, sub_self,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  have hQ := hasFDerivAt_emObjA_F N T M00 M0Tm1 M1T M0T MΔ Y Ytilde (A - B * K) C W₀ V W hW hM0Tm1
  rw [hDF0] at hQ
  refine ⟨?_, ?_, ?_⟩
  · have hcomp := (hQ.comp A ((hasFDerivAt_id A).sub_const (B * K))).congr_of_eventuallyEq
      (f := fun A' : Matrix n n ℝ ↦
        emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde (A' - B * K) C W₀ V W)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hcomp.fderiv.trans (by ext H; rfl)
  · let LB : Matrix n m ℝ →L[ℝ] Matrix n n ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun B' ↦ -(B' * K)
        map_add' := fun B₁ B₂ ↦ by rw [Matrix.add_mul, neg_add]
        map_smul' := fun r B' ↦ by rw [Matrix.smul_mul, smul_neg, RingHom.id_apply] }
    have hLB : ∀ B', LB B' = -(B' * K) := fun _ ↦ rfl
    have hB : HasFDerivAt (fun B' : Matrix n m ℝ ↦ A - B' * K) LB B := by
      have h1 : HasFDerivAt (fun B' : Matrix n m ℝ ↦ A + LB B') (0 + LB) B :=
        (hasFDerivAt_const A B).add LB.hasFDerivAt
      rw [zero_add] at h1
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun B' ↦ by
        dsimp only; rw [hLB, sub_eq_add_neg])
    have hcomp := (hQ.comp B hB).congr_of_eventuallyEq
      (f := fun B' : Matrix n m ℝ ↦
        emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde (A - B' * K) C W₀ V W)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hcomp.fderiv.trans (by ext H; rfl)
  · let LK : Matrix m n ℝ →L[ℝ] Matrix n n ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun K' ↦ -(B * K')
        map_add' := fun K₁ K₂ ↦ by rw [Matrix.mul_add, neg_add]
        map_smul' := fun r K' ↦ by rw [Matrix.mul_smul, smul_neg, RingHom.id_apply] }
    have hLK : ∀ K', LK K' = -(B * K') := fun _ ↦ rfl
    have hK : HasFDerivAt (fun K' : Matrix m n ℝ ↦ A - B * K') LK K := by
      have h1 : HasFDerivAt (fun K' : Matrix m n ℝ ↦ A + LK K') (0 + LK) K :=
        (hasFDerivAt_const A K).add LK.hasFDerivAt
      rw [zero_add] at h1
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun K' ↦ by
        dsimp only; rw [hLK, sub_eq_add_neg])
    have hcomp := (hQ.comp K hK).congr_of_eventuallyEq
      (f := fun K' : Matrix m n ℝ ↦
        emObjA N T M00 M0Tm1 M1T M0T MΔ Y Ytilde (A - B * K') C W₀ V W)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hcomp.fderiv.trans (by ext H; rfl)

end ModelA

/-! ### Appendix B: Model (b) Partial State and Control Observations (Eqs. (21)–(22)) -/

section ModelB

variable {n m d_x : Type*} [Fintype n] [Fintype m] [Fintype d_x]
  [DecidableEq n] [DecidableEq m] [DecidableEq d_x]

/-- Expected complete-data log-likelihood `𝒬_{(b)}` for observation Model (b) with both state
observations `y_{x,t} = C_x x_t + ν_{x,t}` and control observations `y_{u,t} = -K x_t + ν_{u,t}`,
parameterized by the control-observation state second-moment matrix `M_ctrl` (`M_{(0,T)}` for
horizon `0..T` as in Eq. (21)/(22a), or `M_{(0,T-1)}` for horizon `0..T-1` as in Eq. (22b))
(`CDC24.tex:822-875`). -/
noncomputable def emObjB (N T : ℕ)
    (M00 M0Tm1 M1T M0T M_ctrl MΔ : Matrix n n ℝ)
    (Y_xx : Matrix d_x d_x ℝ) (Y_uu : Matrix m m ℝ)
    (Ytilde_xx : Matrix n d_x ℝ) (Ytilde_xu : Matrix n m ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (C_x : Matrix d_x n ℝ)
    (W₀ : Matrix n n ℝ) (V_x : Matrix d_x d_x ℝ) (V_u : Matrix m m ℝ) (W : Matrix n n ℝ) : ℝ :=
  -((N : ℝ) / 2) * Real.log ((2 * Real.pi) • W₀).det
  - ((N : ℝ) * ((T : ℝ) + 1) / 2) * Real.log ((2 * Real.pi) • V_x).det
  - ((N : ℝ) * ((T : ℝ) + 1) / 2) * Real.log ((2 * Real.pi) • V_u).det
  - ((N : ℝ) * (T : ℝ) / 2) * Real.log ((2 * Real.pi) • W).det
  - (1 / 2) * (W₀⁻¹ * M00).trace
  - (1 / 2) * (V_x⁻¹ * (Y_xx - C_x * Ytilde_xx - Ytilde_xxᵀ * C_xᵀ + C_x * M0T * C_xᵀ)).trace
  - (1 / 2) * (V_u⁻¹ * (K * Ytilde_xu + Ytilde_xuᵀ * Kᵀ + K * M_ctrl * Kᵀ + Y_uu)).trace
  - (1 / 2) * (W⁻¹ * (M1T - MΔᵀ * (A - B * K)ᵀ - (A - B * K) * MΔ +
      (A - B * K) * M0Tm1 * (A - B * K)ᵀ)).trace

lemma emObjB_def (N T : ℕ)
    (M00 M0Tm1 M1T M0T M_ctrl MΔ : Matrix n n ℝ)
    (Y_xx : Matrix d_x d_x ℝ) (Y_uu : Matrix m m ℝ)
    (Ytilde_xx : Matrix n d_x ℝ) (Ytilde_xu : Matrix n m ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (C_x : Matrix d_x n ℝ)
    (W₀ : Matrix n n ℝ) (V_x : Matrix d_x d_x ℝ) (V_u : Matrix m m ℝ) (W : Matrix n n ℝ) :
    emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu A B K C_x W₀ V_x V_u W =
      -((N : ℝ) / 2) * Real.log ((2 * Real.pi) • W₀).det
      - ((N : ℝ) * ((T : ℝ) + 1) / 2) * Real.log ((2 * Real.pi) • V_x).det
      - ((N : ℝ) * ((T : ℝ) + 1) / 2) * Real.log ((2 * Real.pi) • V_u).det
      - ((N : ℝ) * (T : ℝ) / 2) * Real.log ((2 * Real.pi) • W).det
      - (1 / 2) * (W₀⁻¹ * M00).trace
      - (1 / 2) * (V_x⁻¹ * (Y_xx - C_x * Ytilde_xx - Ytilde_xxᵀ * C_xᵀ + C_x * M0T * C_xᵀ)).trace
      - (1 / 2) * (V_u⁻¹ * (K * Ytilde_xu + Ytilde_xuᵀ * Kᵀ + K * M_ctrl * Kᵀ + Y_uu)).trace
      - (1 / 2) * (W⁻¹ * (M1T - MΔᵀ * (A - B * K)ᵀ - (A - B * K) * MΔ +
          (A - B * K) * M0Tm1 * (A - B * K)ᵀ)).trace := by rfl

/-- Exact global M-step optimality of Eq. (22a) (`CDC24.tex:865-866`):
`V_u_hat = (1 / (N (T + 1))) • (K Ỹ_xu + Ỹ_xuᵀ Kᵀ + K M_ctrl Kᵀ + Y_uu)` uniquely maximizes
`𝒬_{(b)}` over all positive definite `V_u`. -/
theorem mstep_Vu_maximizes_emObjB {N : ℕ} (hN : 0 < N) (T : ℕ)
    (M00 M0Tm1 M1T M0T M_ctrl MΔ : Matrix n n ℝ)
    (Y_xx : Matrix d_x d_x ℝ) (Y_uu : Matrix m m ℝ)
    (Ytilde_xx : Matrix n d_x ℝ) (Ytilde_xu : Matrix n m ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (C_x : Matrix d_x n ℝ)
    (W₀ : Matrix n n ℝ) (V_x : Matrix d_x d_x ℝ) (V_u : Matrix m m ℝ) (W : Matrix n n ℝ)
    (hVu : V_u.PosDef)
    (hS_Vu : (K * Ytilde_xu + Ytilde_xuᵀ * Kᵀ + K * M_ctrl * Kᵀ + Y_uu).PosDef) :
    let V_u_hat : Matrix m m ℝ :=
      (1 / ((N : ℝ) * ((T : ℝ) + 1))) • (K * Ytilde_xu + Ytilde_xuᵀ * Kᵀ + K * M_ctrl * Kᵀ + Y_uu)
    emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu A B K C_x W₀ V_x V_u W ≤
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu A B K C_x W₀ V_x
        V_u_hat W ∧
    (emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu A B K C_x W₀ V_x V_u W =
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu A B K C_x W₀ V_x
        V_u_hat W ↔ V_u = V_u_hat) := by
  have hc : (0 : ℝ) < (N : ℝ) * ((T : ℝ) + 1) := by positivity
  have hle := cov_mle_le hc hVu hS_Vu
  have hiff := cov_mle_eq_iff hc hVu hS_Vu
  dsimp only
  rw [one_div]
  simp only [emObjB_def]
  exact ⟨by linarith, ⟨fun h ↦ hiff.mp (by linarith), fun hVeq ↦ by rw [hVeq]⟩⟩

/-- Continuous linear map giving the Fréchet derivative of `K ↦ 𝒬_{(b)}(K)` at `K`:
`H ↦ Tr((Bᵀ W⁻¹ ((A - B K) M_{(0,T-1)} - M_Δᵀ) - V_u⁻¹ (Ỹ_xuᵀ + K M_ctrl)) Hᵀ)`. -/
noncomputable def emObjBKFDeriv
    (M0Tm1 M_ctrl MΔ : Matrix n n ℝ) (Ytilde_xu : Matrix n m ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (V_u : Matrix m m ℝ) (W : Matrix n n ℝ) : Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦
        ((Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) - V_u⁻¹ * (Ytilde_xuᵀ + K * M_ctrl)) * Hᵀ).trace
      map_add' := fun H₁ H₂ ↦ by rw [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r H ↦ by
        rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }

@[simp]
lemma emObjBKFDeriv_apply
    (M0Tm1 M_ctrl MΔ : Matrix n n ℝ) (Ytilde_xu : Matrix n m ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K H : Matrix m n ℝ)
    (V_u : Matrix m m ℝ) (W : Matrix n n ℝ) :
    emObjBKFDeriv M0Tm1 M_ctrl MΔ Ytilde_xu A B K V_u W H =
      ((Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) -
        V_u⁻¹ * (Ytilde_xuᵀ + K * M_ctrl)) * Hᵀ).trace := by rfl

/-- Fréchet derivative of `K ↦ 𝒬_{(b)}(..., K, ...)` (`CDC24.tex:868-872`). -/
theorem hasFDerivAt_emObjB_K (N T : ℕ)
    (M00 M0Tm1 M1T M0T M_ctrl MΔ : Matrix n n ℝ)
    (Y_xx : Matrix d_x d_x ℝ) (Y_uu : Matrix m m ℝ)
    (Ytilde_xx : Matrix n d_x ℝ) (Ytilde_xu : Matrix n m ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (C_x : Matrix d_x n ℝ)
    (W₀ : Matrix n n ℝ) (V_x : Matrix d_x d_x ℝ) (V_u : Matrix m m ℝ) (W : Matrix n n ℝ)
    (hVu : V_u.PosDef) (hW : W.PosDef) (hM0Tm1 : M0Tm1.PosDef) (hM_ctrl : M_ctrl.PosDef) :
    HasFDerivAt
      (fun K' : Matrix m n ℝ ↦
        emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
          A B K' C_x W₀ V_x V_u W)
      (emObjBKFDeriv M0Tm1 M_ctrl MΔ Ytilde_xu A B K V_u W) K := by
  let c₀ : ℝ :=
    -((N : ℝ) / 2) * Real.log ((2 * Real.pi) • W₀).det
    - ((N : ℝ) * ((T : ℝ) + 1) / 2) * Real.log ((2 * Real.pi) • V_x).det
    - ((N : ℝ) * ((T : ℝ) + 1) / 2) * Real.log ((2 * Real.pi) • V_u).det
    - ((N : ℝ) * (T : ℝ) / 2) * Real.log ((2 * Real.pi) • W).det
    - (1 / 2) * (W₀⁻¹ * M00).trace
    - (1 / 2) * (V_x⁻¹ * (Y_xx - C_x * Ytilde_xx - Ytilde_xxᵀ * C_xᵀ + C_x * M0T * C_xᵀ)).trace
  have hctrl_eq : ∀ K' : Matrix m n ℝ,
      K' * Ytilde_xu + Ytilde_xuᵀ * K'ᵀ + K' * M_ctrl * K'ᵀ + Y_uu =
        Y_uu - (-Ytilde_xu)ᵀ * K'ᵀ - K' * (-Ytilde_xu) + K' * M_ctrl * K'ᵀ := fun K' ↦ by
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, sub_neg_eq_add]
    abel
  have hfun : (fun K' : Matrix m n ℝ ↦
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K' C_x W₀ V_x V_u W) =
      fun K' ↦ c₀ +
        (-(1 / 2 : ℝ) * (V_u⁻¹ * (Y_uu - (-Ytilde_xu)ᵀ * K'ᵀ - K' * (-Ytilde_xu) +
          K' * M_ctrl * K'ᵀ)).trace) +
        (-(1 / 2 : ℝ) * (W⁻¹ * (M1T - MΔᵀ * (A - B * K')ᵀ - (A - B * K') * MΔ +
          (A - B * K') * M0Tm1 * (A - B * K')ᵀ)).trace) := by
    ext K'
    simp only [emObjB_def, c₀, hctrl_eq]
    ring
  rw [hfun]
  have hd_ctrl := hasFDerivAt_neg_half_trace_quad hVu.inv.isHermitian hM_ctrl.isHermitian
    Y_uu (-Ytilde_xu) K
  let LK : Matrix m n ℝ →L[ℝ] Matrix n n ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun K' ↦ -(B * K')
      map_add' := fun K₁ K₂ ↦ by rw [Matrix.mul_add, neg_add]
      map_smul' := fun r K' ↦ by rw [Matrix.mul_smul, smul_neg, RingHom.id_apply] }
  have hLK : ∀ K', LK K' = -(B * K') := fun _ ↦ rfl
  have haff : HasFDerivAt (fun K' : Matrix m n ℝ ↦ A - B * K') LK K := by
    have h1 : HasFDerivAt (fun K' : Matrix m n ℝ ↦ A + LK K') (0 + LK) K :=
      (hasFDerivAt_const A K).add LK.hasFDerivAt
    rw [zero_add] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun K' ↦ by
      dsimp only; rw [hLK, sub_eq_add_neg])
  have hd_dyn := (hasFDerivAt_neg_half_trace_quad hW.inv.isHermitian hM0Tm1.isHermitian
    M1T MΔ (A - B * K)).comp K haff
  have hd_sum := (((hasFDerivAt_const c₀ K).add hd_ctrl).add hd_dyn).congr_of_eventuallyEq
    (f := fun K' : Matrix m n ℝ ↦ c₀ +
      (-(1 / 2 : ℝ) * (V_u⁻¹ * (Y_uu - (-Ytilde_xu)ᵀ * K'ᵀ - K' * (-Ytilde_xu) +
        K' * M_ctrl * K'ᵀ)).trace) +
      (-(1 / 2 : ℝ) * (W⁻¹ * (M1T - MΔᵀ * (A - B * K')ᵀ - (A - B * K') * MΔ +
        (A - B * K') * M0Tm1 * (A - B * K')ᵀ)).trace))
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  suffices hder :
      (0 + traceQuadFDeriv V_u⁻¹ M_ctrl (-Ytilde_xu) K +
        (traceQuadFDeriv W⁻¹ M0Tm1 MΔ (A - B * K)).comp LK) =
      emObjBKFDeriv M0Tm1 M_ctrl MΔ Ytilde_xu A B K V_u W by
    exact hder ▸ hd_sum
  ext H
  simp only [emObjBKFDeriv_apply, add_apply, ContinuousLinearMap.comp_apply,
    traceQuadFDeriv_apply, hLK, zero_add]
  have h1 : (V_u⁻¹ * ((-Ytilde_xu)ᵀ - K * M_ctrl) * Hᵀ).trace =
      -(V_u⁻¹ * (Ytilde_xuᵀ + K * M_ctrl) * Hᵀ).trace := by
    rw [Matrix.transpose_neg]
    have hneg : -Ytilde_xuᵀ - K * M_ctrl = -(Ytilde_xuᵀ + K * M_ctrl) := by abel
    rw [hneg, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
  have h2 : (W⁻¹ * (MΔᵀ - (A - B * K) * M0Tm1) * (-(B * H))ᵀ).trace =
      (Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) * Hᵀ).trace := by
    rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc (W⁻¹ * (MΔᵀ - (A - B * K) * M0Tm1)),
      Matrix.trace_neg, Matrix.trace_mul_comm _ Bᵀ, ← Matrix.trace_neg]
    congr 1
    have hneg : -(MΔᵀ - (A - B * K) * M0Tm1) = (A - B * K) * M0Tm1 - MΔᵀ := by abel
    calc -(Bᵀ * (W⁻¹ * (MΔᵀ - (A - B * K) * M0Tm1) * Hᵀ))
        = Bᵀ * (W⁻¹ * (-(MΔᵀ - (A - B * K) * M0Tm1)) * Hᵀ) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul]
      _ = Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) * Hᵀ := by
            rw [hneg]; simp only [Matrix.mul_assoc]
  rw [h1, h2, Matrix.sub_mul (Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ)), Matrix.trace_sub]
  ring

/-- Exact first-order stationarity equivalence for `K` under Model (b) (`CDC24.tex:868-872`):
`∂_K 𝒬_{(b)} = 0 ↔ K M_ctrl = V_u Bᵀ W⁻¹ ((A - B K) M_{(0,T-1)} - M_Δᵀ) - Ỹ_xuᵀ`. -/
theorem fderiv_emObjB_K_eq_zero_iff (N T : ℕ)
    (M00 M0Tm1 M1T M0T M_ctrl MΔ : Matrix n n ℝ)
    (Y_xx : Matrix d_x d_x ℝ) (Y_uu : Matrix m m ℝ)
    (Ytilde_xx : Matrix n d_x ℝ) (Ytilde_xu : Matrix n m ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (C_x : Matrix d_x n ℝ)
    (W₀ : Matrix n n ℝ) (V_x : Matrix d_x d_x ℝ) (V_u : Matrix m m ℝ) (W : Matrix n n ℝ)
    (hVu : V_u.PosDef) (hW : W.PosDef) (hM0Tm1 : M0Tm1.PosDef) (hM_ctrl : M_ctrl.PosDef) :
    fderiv ℝ (fun K' : Matrix m n ℝ ↦
        emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
          A B K' C_x W₀ V_x V_u W) K = 0 ↔
      K * M_ctrl = V_u * Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) - Ytilde_xuᵀ := by
  rw [(hasFDerivAt_emObjB_K N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
    A B K C_x W₀ V_x V_u W hVu hW hM0Tm1 hM_ctrl).fderiv]
  have h0_iff : emObjBKFDeriv M0Tm1 M_ctrl MΔ Ytilde_xu A B K V_u W = 0 ↔
      Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) - V_u⁻¹ * (Ytilde_xuᵀ + K * M_ctrl) = 0 := by
    rw [← trace_mul_transpose_eq_zero_forall_iff]
    constructor
    · intro h H
      have hH := congrArg (fun L : Matrix m n ℝ →L[ℝ] ℝ ↦ L H) h
      simpa [emObjBKFDeriv_apply] using hH
    · intro h
      ext H
      simpa [emObjBKFDeriv_apply] using h H
  rw [h0_iff, sub_eq_zero]
  constructor
  · intro heq
    have hmul : V_u * (V_u⁻¹ * (Ytilde_xuᵀ + K * M_ctrl)) =
        V_u * (Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ)) :=
      congrArg (fun X : Matrix m n ℝ ↦ V_u * X) heq.symm
    rw [← Matrix.mul_assoc V_u V_u⁻¹, posDef_mul_inv hVu, Matrix.one_mul] at hmul
    have hsub : (Ytilde_xuᵀ + K * M_ctrl) - Ytilde_xuᵀ =
        V_u * (Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ)) - Ytilde_xuᵀ :=
      congrArg (fun X : Matrix m n ℝ ↦ X - Ytilde_xuᵀ) hmul
    rw [add_sub_cancel_left] at hsub
    simpa only [Matrix.mul_assoc] using hsub
  · intro hK
    have hadd : Ytilde_xuᵀ + K * M_ctrl = V_u * Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) := by
      rw [hK, add_sub_cancel]
    have hmul : V_u⁻¹ * (V_u * Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ)) =
        V_u⁻¹ * (Ytilde_xuᵀ + K * M_ctrl) :=
      congrArg (fun X : Matrix m n ℝ ↦ V_u⁻¹ * X) hadd.symm
    have hcancel : V_u⁻¹ * (V_u * Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ)) =
        Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) := by
      calc V_u⁻¹ * (V_u * Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ))
          = (V_u⁻¹ * V_u) * (Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ)) := by
              simp only [Matrix.mul_assoc]
        _ = Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) := by
              rw [posDef_inv_mul hVu, Matrix.one_mul]
    rwa [hcancel] at hmul

/-- Corollary (Eq. (22b), matched control horizon `0..T-1`, `CDC24.tex:868-869`): when
`M_ctrl = M_{(0,T-1)}`, `∂_K 𝒬_{(b)} = 0` yields verbatim Eq. (22b):
`K = V_u Bᵀ W⁻¹ ((A - B K) - M_Δᵀ M_{(0,T-1)}⁻¹) - Ỹ_xuᵀ M_{(0,T-1)}⁻¹`. -/
theorem mstep_K_eq_22b_when_matched_horizon (N T : ℕ)
    (M00 M0Tm1 M1T M0T MΔ : Matrix n n ℝ)
    (Y_xx : Matrix d_x d_x ℝ) (Y_uu : Matrix m m ℝ)
    (Ytilde_xx : Matrix n d_x ℝ) (Ytilde_xu : Matrix n m ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (C_x : Matrix d_x n ℝ)
    (W₀ : Matrix n n ℝ) (V_x : Matrix d_x d_x ℝ) (V_u : Matrix m m ℝ) (W : Matrix n n ℝ)
    (hVu : V_u.PosDef) (hW : W.PosDef) (hM0Tm1 : M0Tm1.PosDef) :
    fderiv ℝ (fun K' : Matrix m n ℝ ↦
        emObjB N T M00 M0Tm1 M1T M0T M0Tm1 MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
          A B K' C_x W₀ V_x V_u W) K = 0 ↔
      K = V_u * Bᵀ * W⁻¹ * ((A - B * K) - MΔᵀ * M0Tm1⁻¹) - Ytilde_xuᵀ * M0Tm1⁻¹ := by
  rw [fderiv_emObjB_K_eq_zero_iff N T M00 M0Tm1 M1T M0T M0Tm1 MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
    A B K C_x W₀ V_x V_u W hVu hW hM0Tm1 hM0Tm1]
  have hMinv : M0Tm1 * M0Tm1⁻¹ = 1 := posDef_mul_inv hM0Tm1
  have hinvM : M0Tm1⁻¹ * M0Tm1 = 1 := posDef_inv_mul hM0Tm1
  constructor
  · intro h
    calc K = (K * M0Tm1) * M0Tm1⁻¹ := by rw [Matrix.mul_assoc, hMinv, Matrix.mul_one]
      _ = (V_u * Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) - Ytilde_xuᵀ) * M0Tm1⁻¹ := by
            conv_lhs => rw [h]
      _ = V_u * Bᵀ * W⁻¹ * (((A - B * K) * M0Tm1 - MΔᵀ) * M0Tm1⁻¹) - Ytilde_xuᵀ * M0Tm1⁻¹ := by
            rw [Matrix.sub_mul, Matrix.mul_assoc (V_u * Bᵀ * W⁻¹)]
      _ = V_u * Bᵀ * W⁻¹ * ((A - B * K) - MΔᵀ * M0Tm1⁻¹) - Ytilde_xuᵀ * M0Tm1⁻¹ := by
            rw [Matrix.sub_mul, Matrix.mul_assoc (A - B * K), hMinv, Matrix.mul_one]
  · intro h
    calc K * M0Tm1
        = (V_u * Bᵀ * W⁻¹ * ((A - B * K) - MΔᵀ * M0Tm1⁻¹) - Ytilde_xuᵀ * M0Tm1⁻¹) * M0Tm1 := by
            conv_lhs => rw [h]
      _ = V_u * Bᵀ * W⁻¹ * (((A - B * K) - MΔᵀ * M0Tm1⁻¹) * M0Tm1) -
            Ytilde_xuᵀ * (M0Tm1⁻¹ * M0Tm1) := by
            rw [Matrix.sub_mul, Matrix.mul_assoc (V_u * Bᵀ * W⁻¹), Matrix.mul_assoc Ytilde_xuᵀ]
      _ = V_u * Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) - Ytilde_xuᵀ := by
            rw [Matrix.sub_mul, Matrix.mul_assoc MΔᵀ, hinvM, Matrix.mul_one, Matrix.mul_one]

/-- Corollary (full horizon `0..T` control observations, matching Eq. (21)/(22a)): when
`M_ctrl = M_{(0,T)}`, `∂_K 𝒬_{(b)} = 0` yields
`K = V_u Bᵀ W⁻¹ ((A - B K) M_{(0,T-1)} - M_Δᵀ) M_{(0,T)}⁻¹ - Ỹ_xuᵀ M_{(0,T)}⁻¹`. -/
theorem mstep_K_eq_22b_full_horizon (N T : ℕ)
    (M00 M0Tm1 M1T M0T MΔ : Matrix n n ℝ)
    (Y_xx : Matrix d_x d_x ℝ) (Y_uu : Matrix m m ℝ)
    (Ytilde_xx : Matrix n d_x ℝ) (Ytilde_xu : Matrix n m ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (C_x : Matrix d_x n ℝ)
    (W₀ : Matrix n n ℝ) (V_x : Matrix d_x d_x ℝ) (V_u : Matrix m m ℝ) (W : Matrix n n ℝ)
    (hVu : V_u.PosDef) (hW : W.PosDef) (hM0Tm1 : M0Tm1.PosDef) (hM0T : M0T.PosDef) :
    fderiv ℝ (fun K' : Matrix m n ℝ ↦
        emObjB N T M00 M0Tm1 M1T M0T M0T MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
          A B K' C_x W₀ V_x V_u W) K = 0 ↔
      K = V_u * Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) * M0T⁻¹ - Ytilde_xuᵀ * M0T⁻¹ := by
  rw [fderiv_emObjB_K_eq_zero_iff N T M00 M0Tm1 M1T M0T M0T MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
    A B K C_x W₀ V_x V_u W hVu hW hM0Tm1 hM0T]
  have hMinv : M0T * M0T⁻¹ = 1 := posDef_mul_inv hM0T
  have hinvM : M0T⁻¹ * M0T = 1 := posDef_inv_mul hM0T
  constructor
  · intro h
    calc K = (K * M0T) * M0T⁻¹ := by rw [Matrix.mul_assoc, hMinv, Matrix.mul_one]
      _ = (V_u * Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) - Ytilde_xuᵀ) * M0T⁻¹ := by
            conv_lhs => rw [h]
      _ = V_u * Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) * M0T⁻¹ - Ytilde_xuᵀ * M0T⁻¹ := by
            rw [Matrix.sub_mul]
  · intro h
    calc K * M0T
        = (V_u * Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) * M0T⁻¹ - Ytilde_xuᵀ * M0T⁻¹) * M0T := by
            conv_lhs => rw [h]
      _ = V_u * Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) * (M0T⁻¹ * M0T) -
            Ytilde_xuᵀ * (M0T⁻¹ * M0T) := by
            rw [Matrix.sub_mul, Matrix.mul_assoc _ M0T⁻¹, Matrix.mul_assoc Ytilde_xuᵀ]
      _ = V_u * Bᵀ * W⁻¹ * ((A - B * K) * M0Tm1 - MΔᵀ) - Ytilde_xuᵀ := by
            rw [hinvM, Matrix.mul_one, Matrix.mul_one]

/-- Non-redundancy of `∂_K 𝒬_{(b)} = 0` and recovery of `K` and `A` under Model (b)
(`CDC24.tex:876-887`): when `F = A - B K = M_Δᵀ M_{(0,T-1)}⁻¹`, the stationarity equation
`∂_K 𝒬_{(b)} = 0` is NOT redundant — it uniquely determines `K = -Ỹ_xuᵀ M_ctrl⁻¹`, and hence
when `B` is known it uniquely identifies `A = M_Δᵀ M_{(0,T-1)}⁻¹ + B K`. -/
theorem mstep_K_not_redundant_in_model_b (N T : ℕ)
    (M00 M0Tm1 M1T M0T M_ctrl MΔ : Matrix n n ℝ)
    (Y_xx : Matrix d_x d_x ℝ) (Y_uu : Matrix m m ℝ)
    (Ytilde_xx : Matrix n d_x ℝ) (Ytilde_xu : Matrix n m ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (C_x : Matrix d_x n ℝ)
    (W₀ : Matrix n n ℝ) (V_x : Matrix d_x d_x ℝ) (V_u : Matrix m m ℝ) (W : Matrix n n ℝ)
    (hVu : V_u.PosDef) (hW : W.PosDef) (hM0Tm1 : M0Tm1.PosDef) (hM_ctrl : M_ctrl.PosDef)
    (hF : A - B * K = MΔᵀ * M0Tm1⁻¹) :
    (fderiv ℝ (fun K' : Matrix m n ℝ ↦
        emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
          A B K' C_x W₀ V_x V_u W) K = 0 ↔
      K = -(Ytilde_xuᵀ * M_ctrl⁻¹)) ∧
    (fderiv ℝ (fun K' : Matrix m n ℝ ↦
        emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
          A B K' C_x W₀ V_x V_u W) K = 0 →
      A = MΔᵀ * M0Tm1⁻¹ + B * (-(Ytilde_xuᵀ * M_ctrl⁻¹))) := by
  have hiff : fderiv ℝ (fun K' : Matrix m n ℝ ↦
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K' C_x W₀ V_x V_u W) K = 0 ↔
      K = -(Ytilde_xuᵀ * M_ctrl⁻¹) := by
    rw [fderiv_emObjB_K_eq_zero_iff N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
      A B K C_x W₀ V_x V_u W hVu hW hM0Tm1 hM_ctrl]
    rw [hF, Matrix.mul_assoc MΔᵀ, posDef_inv_mul hM0Tm1, Matrix.mul_one, sub_self,
      Matrix.mul_zero, zero_sub]
    constructor
    · intro h
      calc K = (K * M_ctrl) * M_ctrl⁻¹ := by
            rw [Matrix.mul_assoc, posDef_mul_inv hM_ctrl, Matrix.mul_one]
        _ = (-Ytilde_xuᵀ) * M_ctrl⁻¹ := by rw [h]
        _ = -(Ytilde_xuᵀ * M_ctrl⁻¹) := by rw [Matrix.neg_mul]
    · intro h
      rw [h, Matrix.neg_mul, Matrix.mul_assoc, posDef_inv_mul hM_ctrl, Matrix.mul_one]
  refine ⟨hiff, fun h0 ↦ ?_⟩
  calc A = (A - B * K) + B * K := by abel
    _ = MΔᵀ * M0Tm1⁻¹ + B * (-(Ytilde_xuᵀ * M_ctrl⁻¹)) := by rw [hF, hiff.mp h0]

end ModelB

end Papers.arxiv_2502_15014
