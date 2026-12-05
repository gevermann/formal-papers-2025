module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.UntransformedRealSDE
public import Papers.arxiv_2511_13581.ExactPfQMCWickReal

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Discrete Untransformed-to-Boltzmann Girsanov Bridge (Proposition 5.1)

Formalizes the discrete-time bridge between the untransformed stochastic differential equations
(Section 5.2, Theorem 5.3(c, d)), the logarithmic Itô–Pfaffian expansion and Girsanov change of
variables (Section 5.3, Proposition 5.1, eqs. `3.48`, `3.57`, `3.60`, `3.62n`), and the
Boltzmann-weighted Main Theorem SDE representation (Section 2.3) of Detlef Lehmann,
*"Thermodynamics of the Fermi-Hubbard Model through Stochastic Calculus and Girsanov
Transformation"*, `arXiv:2511.13581v1`.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_13581

open Filter Finset MeasureTheory ProbabilityTheory Topology Matrix
open scoped ENNReal NNReal

local notation:max "CMat " Γ:arg => Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ

private lemma potentialV_eq {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (ε : Matrix Γ Γ ℝ)
    (μ r s u : ℝ) (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (G : CMat Γ) :
    potentialV ε μ r s u ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ G =
      (Complex.I / 4) * Matrix.trace (G * h0Matrix ε μ r s)
      + ((u : ℂ) / 16) * ∑ j : Γ,
          (Matrix.trace (G * chanD ν₁ ε₁ j * G * chanD ν₁ ε₁ j)
          + Matrix.trace (G * chanE ν₂ ε₂ j * G * chanE ν₂ ε₂ j)
          + Matrix.trace (G * chanF ν₃ ε₃ j * G * chanF ν₃ ε₃ j))
      - ((u : ℂ) / 32) * ∑ j : Γ,
          ((Matrix.trace (G * chanD ν₁ ε₁ j)) ^ 2
          + (Matrix.trace (G * chanE ν₂ ε₂ j)) ^ 2
          + (Matrix.trace (G * chanF ν₃ ε₃ j)) ^ 2) := rfl

/-! ### Section 4: Genuine Itô–Pfaffian Bridge & Girsanov Change of Variables -/

section Prop51Bridge

section Prop51AsymptoticsAndMoments
open scoped Matrix.Norms.Operator

/-- Local `ENormedAddCommMonoid` instance on matrices from the operator norm. -/
local instance instENormedAddCommMonoidGirsanovBridge {m n : Type*} [Fintype m] [Fintype n] :
    ENormedAddCommMonoid (Matrix m n ℂ) :=
  NormedAddCommGroup.toENormedAddCommMonoid

private lemma stepDB_sq_param {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ τ : ℝ) (st : HubbardStepNoise Γ) :
    stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st =
      ((|τ| : ℝ) : ℂ) • stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1 st := by
  ext x y; simp only [stepDB_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Real.sqrt_sq_eq_abs, Real.sqrt_one, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Second-order logarithmic Pfaffian step expansion up to `O(τ^3)` for skew-symmetric `G`. -/
theorem pfaffianStep_log_sub_itoLogZLinearQuad_isBigO {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ : ℝ)
    (st : HubbardStepNoise Γ) {G : CMat Γ} (hG : Gᵀ = -G) :
    let dh := fun τ : ℝ ↦ hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st.1 st.2.1 st.2.2
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ Complex.log (pfaffianStepFactor G (dh τ)) - itoLogZLinearQuad G (dh τ))
      (fun τ : ℝ ↦ τ ^ 3) := by
  intro dh
  let A : CMat Γ := Complex.I • h0Matrix ε μ r s
  let B : CMat Γ := Complex.I • (sqrtU • stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1 st)
  let dhC : ℂ → CMat Γ := fun z ↦ (z ^ 2) • A + ((‖z‖ : ℝ) : ℂ) • B
  have hdh_eq (τ : ℝ) : dh τ = ((τ : ℂ) ^ 2) • A + ((|τ| : ℝ) : ℂ) • B := by
    dsimp only [dh, A, B]; rw [hubbardStepDh_eq_h0_add_stepDB, stepDB_sq_param]
    refine congrArg₂ (· + ·) (by simp only [smul_smul, Complex.ofReal_pow, mul_comm]) ?_
    simp only [smul_smul]; congr 1; ring
  have hdhC_eq (τ : ℝ) : dhC (τ : ℂ) = dh τ := by
    rw [hdh_eq τ]; simp only [dhC, Complex.norm_real, Real.norm_eq_abs]
  have hdhC : dhC =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z) := by
    have h1 : (fun z : ℂ ↦ (z ^ 2) • A) =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z) := by
      refine Asymptotics.isBigO_iff.mpr ⟨‖A‖, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
      have hz1 : ‖z‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < 1).le
      rw [norm_smul, norm_pow, sq, mul_comm (‖z‖ * ‖z‖), ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg A) (norm_nonneg z)) hz1
    have h2 : (fun z : ℂ ↦ ((‖z‖ : ℝ) : ℂ) • B) =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z) :=
      Asymptotics.isBigO_iff.mpr ⟨‖B‖, .of_forall fun z ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), mul_comm]⟩
    exact h1.add h2
  have hlog_ito : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ Complex.log (1 + itoZDelta G (dh τ)) - itoLogZLinearQuad G (dh τ))
      (fun τ : ℝ ↦ τ ^ 3) := by
    have hc := (log_one_add_itoZDelta_isBigO_cube G hdhC).2.comp_tendsto
      Complex.continuous_ofReal.continuousAt.tendsto
    exact (hc.congr' (.of_forall fun τ ↦ by dsimp only [Function.comp_apply]; rw [hdhC_eq])
      Filter.EventuallyEq.rfl).trans (Asymptotics.isBigO_iff.mpr ⟨1, .of_forall fun τ ↦ by simp⟩)
  let f : ℝ → ℂ := fun τ ↦ pfaffianStepFactor G (dh τ)
  let g : ℝ → ℂ := fun τ ↦ 1 + itoZDelta G (dh τ)
  have hfg : (fun τ ↦ f τ - g τ) =O[𝓝 (0 : ℝ)] (fun τ ↦ τ ^ 3) :=
    (theorem_5_3_d_pfaffianStep_isBigO ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ st hG).congr'
      (.of_forall fun τ ↦ by simp only [f, g, itoZDelta_apply, dh]; ring) Filter.EventuallyEq.rfl
  have hg_cont : Continuous g := by
    have hdh_e (p q : MajoranaIdx Γ) : Continuous fun τ : ℝ ↦ dh τ p q := by
      simp_rw [hdh_eq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
    dsimp only [g]; simp only [itoZDelta_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    fun_prop
  have hg1 : Tendsto g (𝓝 (0 : ℝ)) (𝓝 (1 : ℂ)) :=
    hg_cont.tendsto' 0 1 (by simp [g, hdh_eq, itoZDelta_apply])
  have hf1 : Tendsto f (𝓝 (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa only [sub_add_cancel, zero_add] using (hfg.trans_tendsto
      ((continuous_pow 3 : Continuous fun τ : ℝ ↦ τ ^ 3).tendsto' 0 0 (by simp))).add hg1
  have hlog_fg : (fun τ ↦ Complex.log (f τ) - Complex.log (g τ)) =O[𝓝 (0 : ℝ)] (· ^ 3) := by
    have hderiv : ∀ w ∈ Metric.ball (1 : ℂ) (1 / 2),
        HasDerivWithinAt Complex.log w⁻¹ (Metric.ball (1 : ℂ) (1 / 2)) w ∧ ‖w⁻¹‖ ≤ (2 : ℝ) := by
      intro w hw; rw [Metric.mem_ball, Complex.dist_eq] at hw
      have hre : 0 < w.re := by
        have h1 : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm (w - 1)
        rw [Complex.sub_re, Complex.one_re, abs_le] at h1; linarith
      have hnw : (1 / 2 : ℝ) ≤ ‖w‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (1 - w)
        rw [norm_one, sub_sub_cancel, norm_sub_rev] at h1; linarith
      refine ⟨(Complex.hasDerivAt_log (Or.inl hre)).hasDerivWithinAt, ?_⟩
      rw [norm_inv]; exact (inv_anti₀ (by norm_num) hnw).trans (by norm_num)
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hfg
    refine Asymptotics.isBigO_iff.mpr ⟨2 * C, ?_⟩
    filter_upwards [hf1.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
      hg1.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)), hC]
      with τ hfτ hgτ hτ
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Complex.log)
      (f' := fun w ↦ w⁻¹) (C := 2) (s := Metric.ball (1 : ℂ) (1 / 2))
      (fun w hw ↦ (hderiv w hw).1) (fun w hw ↦ (hderiv w hw).2)
      (convex_ball 1 (1 / 2)) hgτ hfτ
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hτ (by norm_num)).trans (by rw [mul_assoc]))
  exact (hlog_fg.add hlog_ito).congr_left fun τ ↦ by dsimp only [f, g]; ring

private def traceLeftMulCLM {Γ : Type*} [Fintype Γ] (K : CMat Γ) : CMat Γ →L[ℝ] ℂ where
  toFun M := (K * M).trace
  map_add' M N := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c M := by simp [Matrix.mul_smul, Matrix.trace_smul]
  cont := by
    rw [show (fun M : CMat Γ ↦ (K * M).trace) = fun M ↦ ∑ i, ∑ j, K i j * M j i from
      funext fun M ↦ by simp [Matrix.trace, Matrix.mul_apply]]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_apply i).comp (continuous_apply j))

private lemma trace_one_cmat {Γ : Type*} [Fintype Γ] [DecidableEq Γ] :
    (1 : CMat Γ).trace = (4 * Fintype.card Γ : ℂ) := by
  change (1 : Matrix (Fin 2 × Spin × Γ) (Fin 2 × Spin × Γ) ℂ).trace = _
  simp [Matrix.trace_one, Fintype.card_prod]; ring

private lemma itoLogZLinearQuad_split {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (G : CMat Γ)
    (st : HubbardStepNoise Γ) :
    itoLogZLinearQuad G (hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st.1 st.2.1 st.2.2) =
      ((Complex.I / 4) * (G * h0Matrix ε μ r s).trace * (dt : ℂ) +
        ((dt : ℂ) ^ 2 / 16) * ((G * h0Matrix ε μ r s * G * h0Matrix ε μ r s).trace -
          (h0Matrix ε μ r s * h0Matrix ε μ r s).trace)) +
      traceLeftMulCLM (((1 / 4 : ℂ) * (Complex.I * sqrtU)) • G - ((1 / 8 : ℂ) *
        (Complex.I * sqrtU)) • (G * ((Complex.I * (dt : ℂ)) • h0Matrix ε μ r s) * G) +
        ((1 / 8 : ℂ) * (Complex.I * sqrtU)) • ((Complex.I * (dt : ℂ)) • h0Matrix ε μ r s))
        (stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st) -
      ((1 / 16 : ℂ) * (Complex.I * sqrtU) ^ 2) * traceLeftMulCLM G
        (stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st * G * stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st) +
      ((1 / 16 : ℂ) * (Complex.I * sqrtU) ^ 2) * traceLeftMulCLM 1
        (stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st * 1 * stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st) := by
  set h₀ := h0Matrix ε μ r s; set c := Complex.I * sqrtU
  set A := (Complex.I * (dt : ℂ)) • h₀; set B := stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st
  have hdh : hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st.1 st.2.1 st.2.2 = A + c • B := by
    rw [hubbardStepDh_eq_h0_add_stepDB, smul_smul, smul_smul]
  have hcomm1 : (G * B * G * A).trace = (G * A * G * B).trace := by
    rw [show G * B * G * A = (G * B) * (G * A) from Matrix.mul_assoc _ _ _,
      Matrix.trace_mul_comm, show G * A * (G * B) = G * A * G * B from by simp [Matrix.mul_assoc]]
  have hcomm2 : (B * A).trace = (A * B).trace := Matrix.trace_mul_comm B A
  rw [hdh, itoLogZLinearQuad_apply]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, traceLeftMulCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub]
  rw [hcomm1, hcomm2]
  simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.one_mul, Matrix.mul_assoc]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma itoLogZLinearQuad_pieces {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (hdt : 0 ≤ dt)
    (G : CMat Γ) :
    let h₀ := h0Matrix ε μ r s; let c := Complex.I * sqrtU
    let A := (Complex.I * (dt : ℂ)) • h₀
    let K_lin := ((1 / 4 : ℂ) * c) • G - ((1 / 8 : ℂ) * c) • (G * A * G) + ((1 / 8 : ℂ) * c) • A
    let C₀ := (Complex.I / 4) * (G * h₀).trace * (dt : ℂ) +
      ((dt : ℂ) ^ 2 / 16) * ((G * h₀ * G * h₀).trace - (h₀ * h₀).trace)
    let f1 : HubbardStepNoise Γ → ℂ := fun st ↦
      traceLeftMulCLM K_lin (stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st)
    let f2 : HubbardStepNoise Γ → ℂ := fun st ↦ ((1 / 16 : ℂ) * c ^ 2) *
      traceLeftMulCLM G (stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st * G * stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st)
    let f3 : HubbardStepNoise Γ → ℂ := fun st ↦ ((1 / 16 : ℂ) * c ^ 2) *
      traceLeftMulCLM (1 : CMat Γ)
        (stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st * 1 * stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st)
    (∀ st, itoLogZLinearQuad G (hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt
        st.1 st.2.1 st.2.2) = C₀ + f1 st - f2 st + f3 st) ∧
    Integrable (fun _ : HubbardStepNoise Γ ↦ C₀) (hubbardStepMeasure Γ) ∧
    Integrable f1 (hubbardStepMeasure Γ) ∧ Integrable f2 (hubbardStepMeasure Γ) ∧
    Integrable f3 (hubbardStepMeasure Γ) := by
  refine ⟨itoLogZLinearQuad_split ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt G, integrable_const _,
    ?_, ?_, ?_⟩
  · exact (traceLeftMulCLM _).integrable_comp
      (integrable_stepDB (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt)
  · exact ((traceLeftMulCLM G).integrable_comp
      (integrable_and_integral_stepDB_mul_mat_mul_stepDB (Γ := Γ)
        ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ hdt G).1).const_mul _
  · exact ((traceLeftMulCLM (1 : CMat Γ)).integrable_comp
      (integrable_and_integral_stepDB_mul_mat_mul_stepDB (Γ := Γ)
        ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ hdt (1 : CMat Γ)).1).const_mul _

/-- Integrability of `itoLogZLinearQuad G (dh st)` under `hubbardStepMeasure Γ` for `0 ≤ dt`. -/
theorem integrable_itoLogZLinearQuad {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (hdt : 0 ≤ dt)
    (G : CMat Γ) : Integrable (fun st : HubbardStepNoise Γ ↦ itoLogZLinearQuad G
      (hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st.1 st.2.1 st.2.2))
      (hubbardStepMeasure Γ) := by
  obtain ⟨heq, hf0, hf1, hf2, hf3⟩ :=
    itoLogZLinearQuad_pieces ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt hdt G
  rw [funext heq]; exact ((hf0.add hf1).sub hf2).add hf3

/-- Exact Gaussian expectation of `itoLogZLinearQuad G (dh st)` over `hubbardStepMeasure Γ`,
recovering the deterministic logarithmic drift plus the explicit `O(dt^2)` `h₀` term. -/
theorem integral_itoLogZLinearQuad_eq {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ dt : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (hdt : 0 ≤ dt) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ)) (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ))
    (G : CMat Γ) :
    ∫ st : HubbardStepNoise Γ,
        itoLogZLinearQuad G (hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st.1 st.2.1 st.2.2)
        ∂(hubbardStepMeasure Γ) =
      (Complex.I / 4) * (G * h0Matrix ε μ r s).trace * (dt : ℂ) +
        ((u * dt / 16 : ℝ) : ℂ) * ∑ j : Γ,
          ((G * chanD ν₁ (ε₁ : ℂ) j * G * chanD ν₁ (ε₁ : ℂ) j).trace +
           (G * chanE ν₂ (ε₂ : ℂ) j * G * chanE ν₂ (ε₂ : ℂ) j).trace +
           (G * chanF ν₃ (ε₃ : ℂ) j * G * chanF ν₃ (ε₃ : ℂ) j).trace) +
        ((dt * u / 4 : ℝ) : ℂ) * ((w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃ : ℝ) : ℂ) *
          (Fintype.card Γ : ℂ) +
        ((dt : ℂ) ^ 2 / 16) * ((G * h0Matrix ε μ r s * G * h0Matrix ε μ r s).trace -
          (h0Matrix ε μ r s * h0Matrix ε μ r s).trace) := by
  obtain ⟨heq, hf0, hf1, hf2, hf3⟩ :=
    itoLogZLinearQuad_pieces ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt hdt G
  have hB := integrable_stepDB (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt
  have hBG := integrable_and_integral_stepDB_mul_mat_mul_stepDB (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ hdt G
  have hB1 := integrable_and_integral_stepDB_mul_mat_mul_stepDB (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ hdt 1
  have hBself := integral_stepDB_mul_self (Γ := Γ) hdt h1 h2 h3 hν₁ hν₂ hν₃
  have hcsq : (Complex.I * sqrtU) ^ 2 = -(u : ℂ) := by rw [mul_pow, Complex.I_sq, hsqrtU]; ring
  have h01 : Integrable (fun st ↦ ((Complex.I / 4) * (G * h0Matrix ε μ r s).trace * (dt : ℂ) +
      ((dt : ℂ) ^ 2 / 16) * ((G * h0Matrix ε μ r s * G * h0Matrix ε μ r s).trace -
        (h0Matrix ε μ r s * h0Matrix ε μ r s).trace)) +
      traceLeftMulCLM (((1 / 4 : ℂ) * (Complex.I * sqrtU)) • G - ((1 / 8 : ℂ) *
        (Complex.I * sqrtU)) • (G * ((Complex.I * (dt : ℂ)) • h0Matrix ε μ r s) * G) +
        ((1 / 8 : ℂ) * (Complex.I * sqrtU)) • ((Complex.I * (dt : ℂ)) • h0Matrix ε μ r s))
        (stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st)) (hubbardStepMeasure Γ) := hf0.add hf1
  have h012 : Integrable (fun st ↦ ((Complex.I / 4) * (G * h0Matrix ε μ r s).trace * (dt : ℂ) +
      ((dt : ℂ) ^ 2 / 16) * ((G * h0Matrix ε μ r s * G * h0Matrix ε μ r s).trace -
        (h0Matrix ε μ r s * h0Matrix ε μ r s).trace)) +
      traceLeftMulCLM (((1 / 4 : ℂ) * (Complex.I * sqrtU)) • G - ((1 / 8 : ℂ) *
        (Complex.I * sqrtU)) • (G * ((Complex.I * (dt : ℂ)) • h0Matrix ε μ r s) * G) +
        ((1 / 8 : ℂ) * (Complex.I * sqrtU)) • ((Complex.I * (dt : ℂ)) • h0Matrix ε μ r s))
        (stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st) -
      ((1 / 16 : ℂ) * (Complex.I * sqrtU) ^ 2) * traceLeftMulCLM G
        (stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st * G * stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st))
      (hubbardStepMeasure Γ) := h01.sub hf2
  have hB_comm : ∫ a : HubbardStepNoise Γ,
    traceLeftMulCLM (((1 / 4 : ℂ) * (Complex.I * sqrtU)) • G -
      ((1 / 8 : ℂ) * (Complex.I * sqrtU)) • (G * ((Complex.I * (dt : ℂ)) • h0Matrix ε μ r s) * G) +
      ((1 / 8 : ℂ) * (Complex.I * sqrtU)) • ((Complex.I * (dt : ℂ)) • h0Matrix ε μ r s))
      (stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt a) ∂hubbardStepMeasure Γ =
      traceLeftMulCLM (((1 / 4 : ℂ) * (Complex.I * sqrtU)) • G -
      ((1 / 8 : ℂ) * (Complex.I * sqrtU)) • (G * ((Complex.I * (dt : ℂ)) • h0Matrix ε μ r s) * G) +
      ((1 / 8 : ℂ) * (Complex.I * sqrtU)) • ((Complex.I * (dt : ℂ)) • h0Matrix ε μ r s))
      (∫ a : HubbardStepNoise Γ, stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt a ∂hubbardStepMeasure Γ) :=
    (traceLeftMulCLM _).integral_comp_comm hB
  have hBG_comm : ∫ a : HubbardStepNoise Γ, traceLeftMulCLM G
      (stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt a * G * stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt a)
      ∂hubbardStepMeasure Γ = traceLeftMulCLM G (∫ a : HubbardStepNoise Γ,
      stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt a * G * stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt a
      ∂hubbardStepMeasure Γ) := (traceLeftMulCLM G).integral_comp_comm hBG.1
  have hB1_comm : ∫ a : HubbardStepNoise Γ, traceLeftMulCLM (1 : CMat Γ)
      (stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt a * 1 * stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt a)
      ∂hubbardStepMeasure Γ = traceLeftMulCLM (1 : CMat Γ) (∫ a : HubbardStepNoise Γ,
      stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt a * 1 * stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt a
      ∂hubbardStepMeasure Γ) := (traceLeftMulCLM 1).integral_comp_comm hB1.1
  rw [funext heq, integral_add h012 hf3, integral_sub h01 hf2, integral_add hf0 hf1,
    integral_const, probReal_univ, one_smul, hB_comm,
    integral_stepDB_eq_zero, map_zero, integral_const_mul, integral_const_mul,
    hBG_comm, hB1_comm,
    hBG.2, show ∫ st, stepDB (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st * 1 *
      stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st ∂hubbardStepMeasure Γ =
      -(((w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) * dt : ℝ) : ℂ) • 1 by simpa [Matrix.mul_one] using hBself,
    hcsq]
  simp only [traceLeftMulCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_smul, Matrix.mul_sum, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_sum,
    Matrix.trace_add, smul_eq_mul, Matrix.one_mul, trace_one_cmat, Matrix.mul_assoc]
  push_cast; ring

end Prop51AsymptoticsAndMoments

section WeightsAndBoltzmannBridge
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Logarithmic Itô–Pfaffian step increment `d log Z` evaluated at `G` and noise step `st`. -/
def prop51ItoStepLog (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ) (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ)
    (G : CMat Γ) (st : HubbardStepNoise Γ) : ℂ :=
  (Complex.I / 4) * (G * h0Matrix ε μ r s).trace * (dt : ℂ) +
    ((u * dt / 16 : ℝ) : ℂ) * ∑ j : Γ,
      ((G * chanD ν₁ ε₁ j * G * chanD ν₁ ε₁ j).trace +
       (G * chanE ν₂ ε₂ j * G * chanE ν₂ ε₂ j).trace +
       (G * chanF ν₃ ε₃ j * G * chanF ν₃ ε₃ j).trace) -
    ((u * dt / 16 : ℝ) : ℂ) * (∑ j : Γ,
      (chanD ν₁ ε₁ j * chanD ν₁ ε₁ j + chanE ν₂ ε₂ j * chanE ν₂ ε₂ j +
       chanF ν₃ ε₃ j * chanF ν₃ ε₃ j)).trace +
    (Complex.I / 4) * sqrtU * (G * mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st).trace
@[simp] theorem prop51ItoStepLog_apply (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (G : CMat Γ) (st : HubbardStepNoise Γ) :
    prop51ItoStepLog ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ G st =
      (Complex.I / 4) * (G * h0Matrix ε μ r s).trace * (dt : ℂ) +
        ((u * dt / 16 : ℝ) : ℂ) * ∑ j : Γ,
          ((G * chanD ν₁ ε₁ j * G * chanD ν₁ ε₁ j).trace +
           (G * chanE ν₂ ε₂ j * G * chanE ν₂ ε₂ j).trace +
           (G * chanF ν₃ ε₃ j * G * chanF ν₃ ε₃ j).trace) -
        ((u * dt / 16 : ℝ) : ℂ) * (∑ j : Γ,
          (chanD ν₁ ε₁ j * chanD ν₁ ε₁ j + chanE ν₂ ε₂ j * chanE ν₂ ε₂ j +
           chanF ν₃ ε₃ j * chanF ν₃ ε₃ j)).trace +
        (Complex.I / 4) * sqrtU * (G * mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st).trace := by
  unfold prop51ItoStepLog; rfl
theorem prop51ItoStepLog_def (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (G : CMat Γ) :
    prop51ItoStepLog ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ G = fun st ↦
      (Complex.I / 4) * (G * h0Matrix ε μ r s).trace * (dt : ℂ) +
        ((u * dt / 16 : ℝ) : ℂ) * ∑ j : Γ,
          ((G * chanD ν₁ ε₁ j * G * chanD ν₁ ε₁ j).trace +
           (G * chanE ν₂ ε₂ j * G * chanE ν₂ ε₂ j).trace +
           (G * chanF ν₃ ε₃ j * G * chanF ν₃ ε₃ j).trace) -
        ((u * dt / 16 : ℝ) : ℂ) * (∑ j : Γ,
          (chanD ν₁ ε₁ j * chanD ν₁ ε₁ j + chanE ν₂ ε₂ j * chanE ν₂ ε₂ j +
           chanF ν₃ ε₃ j * chanF ν₃ ε₃ j)).trace +
        (Complex.I / 4) * sqrtU * (G * mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st).trace :=
  funext (prop51ItoStepLog_apply ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ G)

/-- Normalized discrete Itô–Pfaffian partition weight along the causal untransformed SDE
trajectory `untransformedSDEPrefix` with `β = k * dt`. -/
def prop51ItoWeight (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ} (ω : HubbardPathNoise Γ k) : ℂ :=
  Complex.exp (-((((k : ℝ) * dt * (u / 4) : ℝ) : ℂ) *
      ((w₁ : ℂ) * ε₁ + (w₂ : ℂ) * ε₂ + (w₃ : ℂ) * ε₃) * (Fintype.card Γ : ℂ))) *
    ∏ ℓ : Fin k, Complex.exp (prop51ItoStepLog ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
      (-Complex.I • untransformedSDEPrefix ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ℓ.1
        (pathPrefix ω ℓ.1 ℓ.2.le))
      (ω ℓ))
@[simp] theorem prop51ItoWeight_apply (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    prop51ItoWeight ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω =
      Complex.exp (-((((k : ℝ) * dt * (u / 4) : ℝ) : ℂ) *
          ((w₁ : ℂ) * ε₁ + (w₂ : ℂ) * ε₂ + (w₃ : ℂ) * ε₃) * (Fintype.card Γ : ℂ))) *
        ∏ ℓ : Fin k, Complex.exp (prop51ItoStepLog ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
          (-Complex.I • untransformedSDEPrefix ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ℓ.1
            (pathPrefix ω ℓ.1 ℓ.2.le))
          (ω ℓ)) := by unfold prop51ItoWeight; rfl
theorem prop51ItoWeight_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ} :
    prop51ItoWeight (Γ := Γ) (k := k) ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ = fun ω ↦
      Complex.exp (-((((k : ℝ) * dt * (u / 4) : ℝ) : ℂ) *
          ((w₁ : ℂ) * ε₁ + (w₂ : ℂ) * ε₂ + (w₃ : ℂ) * ε₃) * (Fintype.card Γ : ℂ))) *
        ∏ ℓ : Fin k, Complex.exp (prop51ItoStepLog ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
          (-Complex.I • untransformedSDEPrefix ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ℓ.1
            (pathPrefix ω ℓ.1 ℓ.2.le))
          (ω ℓ)) :=
  funext (prop51ItoWeight_apply ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃)

/-- Boltzmann path weight `exp(- ∑ ℓ, dt * W(Gt_ℓ))` along `untransformedSDETraj`. -/
def untransformedBoltzmannWeight (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ} (ω : HubbardPathNoise Γ k) : ℂ :=
  Complex.exp (-∑ ℓ : Fin k, (dt : ℂ) *
    energyW ε μ r s u
      (untransformedSDETraj ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω ℓ.1))
@[simp] theorem untransformedBoltzmannWeight_apply (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    untransformedBoltzmannWeight ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω =
      Complex.exp (-∑ ℓ : Fin k, (dt : ℂ) *
        energyW ε μ r s u
          (untransformedSDETraj ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω ℓ.1)) := by
  unfold untransformedBoltzmannWeight; rfl
theorem untransformedBoltzmannWeight_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ} :
    untransformedBoltzmannWeight (Γ := Γ) (k := k) ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ =
      fun ω ↦ Complex.exp (-∑ ℓ : Fin k, (dt : ℂ) *
        energyW ε μ r s u
          (untransformedSDETraj ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω ℓ.1)) :=
  funext (untransformedBoltzmannWeight_apply ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃)

/-- Continuity of `untransformedBoltzmannWeight` in `ω`. -/
theorem continuous_untransformedBoltzmannWeight (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (k : ℕ) :
    Continuous (untransformedBoltzmannWeight (Γ := Γ) (k := k)
      ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃) := by
  have hprefix (ℓ : Fin k) :
      Continuous (fun ω : HubbardPathNoise Γ k ↦
        untransformedSDETraj ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω ℓ.1) := by
    simp_rw [← untransformedSDEPrefix_eq_untransformedSDETraj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ℓ.1 ℓ.2.le, pathPrefix_def]
    exact (continuous_untransformedSDEPrefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ℓ.1).comp
      (continuous_pi fun i ↦ continuous_apply (⟨i.1, lt_of_lt_of_le i.2 ℓ.2.le⟩ : Fin k))
  rw [untransformedBoltzmannWeight_def]
  exact Complex.continuous_exp.comp (continuous_finsetSum _ fun ℓ _ ↦
    continuous_const.mul ((continuous_energyW ε μ r s u).comp (hprefix ℓ))).neg

/-- Measurability of `untransformedBoltzmannWeight` on `HubbardPathNoise Γ k`. -/
theorem measurable_untransformedBoltzmannWeight (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (k : ℕ) :
    Measurable (untransformedBoltzmannWeight (Γ := Γ) (k := k)
      ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃) :=
  (continuous_untransformedBoltzmannWeight
    ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ k).measurable

/-- Exact identity between `prop51ItoWeight` and `untransformedBoltzmannWeight` times the
Doléans–Dade stochastic exponential `hubbardStochasticExp b_untr dt` in the real-drift regime. -/
theorem prop51ItoWeight_eq_untransformedBoltzmann_mul_stochasticExp {ε : Matrix Γ Γ ℝ}
    (hε : εᵀ = ε) (μ r s u w₁ w₂ εu dt : ℝ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (ε₃ : ℂ)
    {k : ℕ} (ω : HubbardPathNoise Γ k) :
    let b_untr := prop51RealDrift u w₁ w₂ εu
      (fun ℓ pref ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 pref)
    prop51ItoWeight ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
        (εu : ℂ) (εu : ℂ) ε₃ ω =
      untransformedBoltzmannWeight ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu)
          (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ ω *
        (hubbardStochasticExp b_untr dt ω : ℂ) := by
  intro b_untr
  set sqrtU := hsSqrtU u εu; set ν₁ := hsNu w₁ εu; set ν₂ := hsNu w₂ εu
  have hsu : sqrtU ^ 2 = (u : ℂ) := hsSqrtU_sq hεu hu
  have hεuC : (εu : ℂ) ^ 2 = 1 := by exact_mod_cast hεu
  have hν₁ : ν₁ ^ 2 = (w₁ : ℂ) * (εu : ℂ) := by simpa using hsNu_sq hw₁ hεu
  have hν₂ : ν₂ ^ 2 = (w₂ : ℂ) * (εu : ℂ) := by simpa using hsNu_sq hw₂ hεu
  have hchanF0 (e : ℂ) (j : Γ) : chanF (Γ := Γ) 0 e j = 0 := by simp [chanF_def]
  have hpart := partition_exp_factor_cancel (Γ := Γ) (u := u) (β := (k : ℝ) * dt) rfl hεuC hεuC
    (one_pow 2) hν₁ hν₂ (by simp : (0 : ℂ) ^ 2 = ((0 : ℝ) : ℂ) * 1)
  have hstep (ℓ : Fin k) :
      prop51ItoStepLog ε μ r s u dt sqrtU ν₁ ν₂ 0 (εu : ℂ) (εu : ℂ) ε₃
          (-Complex.I • untransformedSDEPrefix ε μ r s u w₁ w₂ 0 dt sqrtU ν₁ ν₂ 0
            (εu : ℂ) (εu : ℂ) ε₃ ℓ.1 (pathPrefix ω ℓ.1 ℓ.2.le)) (ω ℓ) =
        -((dt : ℂ) * energyW ε μ r s u
            (untransformedSDETraj ε μ r s u w₁ w₂ 0 dt sqrtU ν₁ ν₂ 0
              (εu : ℂ) (εu : ℂ) ε₃ ω ℓ.1)) +
          ((Real.sqrt dt * hubbardStepInner (b_untr ℓ (pathPrefix ω ℓ.1 ℓ.2.le)) (ω ℓ) -
            (1 / 2 : ℝ) * dt * hubbardStepInner (b_untr ℓ (pathPrefix ω ℓ.1 ℓ.2.le))
              (b_untr ℓ (pathPrefix ω ℓ.1 ℓ.2.le)) : ℝ) : ℂ) +
          (1 / 16 : ℂ) * (((u * dt : ℝ) : ℂ) * ((w₁ : ℂ) * (εu : ℂ) + (w₂ : ℂ) * (εu : ℂ) +
            (0 : ℂ) * 1) * (4 * Fintype.card Γ : ℂ)) := by
    set pref := pathPrefix ω ℓ.1 ℓ.2.le
    set Gt := untransformedSDEPrefix ε μ r s u w₁ w₂ 0 dt sqrtU ν₁ ν₂ 0 (εu : ℂ) (εu : ℂ) ε₃ ℓ.1
      pref
    have hTraj : Gt = untransformedSDETraj ε μ r s u w₁ w₂ 0 dt sqrtU ν₁ ν₂ 0
        (εu : ℂ) (εu : ℂ) ε₃ ω ℓ.1 :=
      untransformedSDEPrefix_eq_untransformedSDETraj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ω ℓ.1 ℓ.2.le
    have hGtT : Gtᵀ = -Gt :=
      hTraj ▸ untransformedSDETraj_transpose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ω ℓ.1
    obtain ⟨hb1, hb2⟩ := prop51RealDrift_untr_eq_shift ε μ r s u w₁ w₂ εu dt ε₃ ℓ pref
    have hb1' : ∀ j, ((b_untr ℓ pref).1 j : ℂ) =
        (1 / 4 : ℂ) * sqrtU * (Gt * chanD ν₁ (εu : ℂ) j).trace := hb1
    have hb2' : ∀ j, ((b_untr ℓ pref).2.1 j : ℂ) =
        (1 / 4 : ℂ) * sqrtU * (Gt * chanE ν₂ (εu : ℂ) j).trace := hb2
    have hb3 (j : Γ) : (b_untr ℓ pref).2.2 j = 0 := by simp [b_untr, prop51RealDrift_apply]
    have hImul (M : CMat Γ) : ((-Complex.I • Gt) * M).trace = -Complex.I * (Gt * M).trace := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hnoise : (Complex.I / 4) * sqrtU *
          ((-Complex.I • Gt) * mainStepDB ν₁ ν₂ 0 (εu : ℂ) (εu : ℂ) ε₃ dt (ω ℓ)).trace =
        ((Real.sqrt dt * hubbardStepInner (b_untr ℓ pref) (ω ℓ) : ℝ) : ℂ) := by
      rw [hImul, mainStepDB_apply, trace_mul_dBMatrix, Finset.mul_sum, Finset.mul_sum,
        hubbardStepInner_apply]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hb1' j, hb2' j, hb3 j, hchanF0 ε₃ j]
      simp only [Matrix.mul_zero, Matrix.trace_zero, zero_mul, add_zero, Complex.ofReal_zero]
      rw [show (Complex.I / 4) * sqrtU * (-Complex.I * ((Gt * chanD ν₁ (εu : ℂ) j).trace *
            ((Real.sqrt dt : ℂ) * ((ω ℓ).1 j : ℂ)) +
          (Gt * chanE ν₂ (εu : ℂ) j).trace * ((Real.sqrt dt : ℂ) * ((ω ℓ).2.1 j : ℂ)))) =
          -(Complex.I ^ 2) * ((Real.sqrt dt : ℂ) *
            (((1 / 4 : ℂ) * sqrtU * (Gt * chanD ν₁ (εu : ℂ) j).trace) * ((ω ℓ).1 j : ℂ) +
             ((1 / 4 : ℂ) * sqrtU * (Gt * chanE ν₂ (εu : ℂ) j).trace) * ((ω ℓ).2.1 j : ℂ)))
        by ring, Complex.I_sq]; ring
    have hbb : -(((1 / 2 : ℝ) * dt * hubbardStepInner (b_untr ℓ pref) (b_untr ℓ pref) : ℝ) : ℂ) =
        ((u * dt / 32 : ℝ) : ℂ) * ∑ j : Γ, (((-Complex.I • Gt) * chanD ν₁ (εu : ℂ) j).trace ^ 2 +
          ((-Complex.I • Gt) * chanE ν₂ (εu : ℂ) j).trace ^ 2 +
          ((-Complex.I • Gt) * chanF 0 1 j).trace ^ 2) := by
      rw [hubbardStepInner_apply]; push_cast
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hb1' j, hb2' j, hb3 j, hImul, hImul, hchanF0 1 j]
      simp only [Matrix.trace_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, Complex.ofReal_zero, mul_zero]
      rw [mul_pow, mul_pow, neg_sq, Complex.I_sq]
      rw [show -((1 / 2 : ℂ) * (dt : ℂ) * (((1 / 4 : ℂ) * sqrtU *
            (Gt * chanD ν₁ (εu : ℂ) j).trace) * ((1 / 4 : ℂ) * sqrtU *
              (Gt * chanD ν₁ (εu : ℂ) j).trace) +
            ((1 / 4 : ℂ) * sqrtU * (Gt * chanE ν₂ (εu : ℂ) j).trace) * ((1 / 4 : ℂ) * sqrtU *
              (Gt * chanE ν₂ (εu : ℂ) j).trace))) =
          -((dt : ℂ) * sqrtU ^ 2 / 32) * ((Gt * chanD ν₁ (εu : ℂ) j).trace ^ 2 +
            (Gt * chanE ν₂ (εu : ℂ) j).trace ^ 2) by ring, hsu]; ring
    have hpot : (Complex.I / 4) * ((-Complex.I • Gt) * h0Matrix ε μ r s).trace * (dt : ℂ) +
          ((u * dt / 16 : ℝ) : ℂ) * ∑ j : Γ,
            (((-Complex.I • Gt) * chanD ν₁ (εu : ℂ) j * (-Complex.I • Gt) * chanD ν₁
              (εu : ℂ) j).trace +
             ((-Complex.I • Gt) * chanE ν₂ (εu : ℂ) j * (-Complex.I • Gt) * chanE ν₂
              (εu : ℂ) j).trace +
             ((-Complex.I • Gt) * chanF 0 ε₃ j * (-Complex.I • Gt) * chanF 0 ε₃ j).trace) =
        -((dt : ℂ) * energyW ε μ r s u Gt) -
          (((1 / 2 : ℝ) * dt * hubbardStepInner (b_untr ℓ pref) (b_untr ℓ pref) : ℝ) : ℂ) := by
      have hV := energyW_eq_neg_potentialV hε μ r s u hεuC hεuC (one_pow 2) hν₁ hν₂
        (by simp : (0 : ℂ) ^ 2 = (0 : ℂ) * 1) (by rw [add_zero]; exact_mod_cast hw) hGtT
      rw [sub_eq_add_neg, hbb, hV, potentialV_eq]; push_cast
      simp only [hchanF0 ε₃, hchanF0 1, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero,
        add_zero]; ring
    have hch3 : ((u * dt / 16 : ℝ) : ℂ) * (∑ j : Γ, (chanD ν₁ (εu : ℂ) j * chanD ν₁ (εu : ℂ) j +
          chanE ν₂ (εu : ℂ) j * chanE ν₂ (εu : ℂ) j + chanF 0 ε₃ j * chanF 0 ε₃ j)).trace =
        -((1 / 16 : ℂ) * (((u * dt : ℝ) : ℂ) * ((w₁ : ℂ) * (εu : ℂ) + (w₂ : ℂ) * (εu : ℂ) +
          (0 : ℂ) * 1) * (4 * Fintype.card Γ : ℂ))) := by
      have hc1 := hpart.1; simp_rw [hchanF0 ε₃, hchanF0 1] at hc1 ⊢
      rw [hc1, Matrix.trace_smul, smul_eq_mul, trace_one_cmat]; push_cast; ring
    rw [prop51ItoStepLog_apply, hnoise, hpot, hch3, ← hTraj]; push_cast; ring
  rw [prop51ItoWeight_apply, untransformedBoltzmannWeight_apply, hubbardStochasticExp_apply]
  simp_rw [← Complex.exp_sum, hstep, Finset.sum_add_distrib, Complex.exp_add, Complex.ofReal_exp,
    Complex.ofReal_sum]
  rw [Finset.sum_neg_distrib]
  have hpre : Complex.exp (-((((k : ℝ) * dt * (u / 4) : ℝ) : ℂ) *
      ((w₁ : ℂ) * (εu : ℂ) + (w₂ : ℂ) * (εu : ℂ) + ((0 : ℝ) : ℂ) * ε₃) *
        (Fintype.card Γ : ℂ))) =
      Complex.exp (-((((k : ℝ) * dt * (u / 4) : ℝ) : ℂ) *
        ((w₁ : ℂ) * (εu : ℂ) + (w₂ : ℂ) * (εu : ℂ) + (0 : ℂ) * 1) * (Fintype.card Γ : ℂ))) := by
    simp
  have hcancel : Complex.exp (-((((k : ℝ) * dt * (u / 4) : ℝ) : ℂ) *
      ((w₁ : ℂ) * (εu : ℂ) + (w₂ : ℂ) * (εu : ℂ) + (0 : ℂ) * 1) * (Fintype.card Γ : ℂ))) *
      Complex.exp (∑ _ : Fin k, (1 / 16 : ℂ) * (((u * dt : ℝ) : ℂ) *
        ((w₁ : ℂ) * (εu : ℂ) + (w₂ : ℂ) * (εu : ℂ) + (0 : ℂ) * 1) *
        (4 * Fintype.card Γ : ℂ))) = 1 := by
    rw [mul_comm]; exact hpart.2.2
  rw [hpre, show ∀ a b c d : ℂ, a * (b * c * d) = (a * d) * (b * c) from fun _ _ _ _ ↦ by ring,
    hcancel, one_mul]

omit [DecidableEq Γ] in
private lemma integrable_hubbardGirsanov_iff {k : ℕ}
    {b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ}
    (hb : ∀ ℓ, Measurable (b ℓ)) {dt : ℝ} (hdt : 0 ≤ dt) (g : HubbardPathNoise Γ k → ℂ) :
    Integrable (fun ω ↦ g ω * (hubbardStochasticExp b dt ω : ℂ)) (hubbardQMCMeasure Γ k) ↔
      Integrable (fun ωt ↦ g (hubbardGirsanovInv b dt ωt)) (hubbardQMCMeasure Γ k) := by
  let e : HubbardPathNoise Γ k ≃ᵐ HubbardPathNoise Γ k :=
    { toFun := hubbardGirsanovMap b dt, invFun := hubbardGirsanovInv b dt
      left_inv := hubbardGirsanovInv_map b dt, right_inv := hubbardGirsanovMap_inv b dt
      measurable_toFun := measurable_hubbardGirsanovMap hb dt
      measurable_invFun := measurable_hubbardGirsanovInv hb dt }
  let w : HubbardPathNoise Γ k → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (hubbardStochasticExp b dt ω)
  have hm_exp : Measurable w :=
    ENNReal.measurable_ofReal.comp (measurable_hubbardStochasticExp hb dt)
  have hdens : Integrable g ((hubbardQMCMeasure Γ k).withDensity w) ↔
      Integrable (fun ω ↦ g ω * (hubbardStochasticExp b dt ω : ℂ)) (hubbardQMCMeasure Γ k) := by
    rw [integrable_withDensity_iff_integrable_smul' hm_exp
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integrable_congr (.of_forall fun ω ↦ ?_)
    dsimp only [w]
    rw [ENNReal.toReal_ofReal (by rw [hubbardStochasticExp_apply]; positivity),
      Complex.real_smul, mul_comm]
  have hmap : Integrable (fun ωt ↦ g (e.symm ωt)) (((hubbardQMCMeasure Γ k).withDensity w).map e) ↔
      Integrable g ((hubbardQMCMeasure Γ k).withDensity w) := by
    rw [e.measurableEmbedding.integrable_map_iff]; simp [Function.comp_def]
  rw [← hdens, ← hmap, show (e : HubbardPathNoise Γ k → HubbardPathNoise Γ k) =
    hubbardGirsanovMap b dt from rfl, hubbardGirsanov_map_withDensity hdt hb]; rfl

private lemma untransformedBoltzmann_girsanovInv {k : ℕ}
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hdt : 0 ≤ dt) (ε₃ : ℂ)
    (ωt : HubbardPathNoise Γ k) :
    let b_untr := prop51RealDrift u w₁ w₂ εu
      (fun ℓ pref ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 pref)
    untransformedBoltzmannWeight ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
        (εu : ℂ) (εu : ℂ) ε₃ (hubbardGirsanovInv b_untr dt ωt) =
      mainBoltzmannWeight ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
        (εu : ℂ) (εu : ℂ) ε₃ ωt := by
  intro b_untr; rw [untransformedBoltzmannWeight_apply, mainBoltzmannWeight_apply]
  congr 2; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [untransformedSDETraj_girsanovInv ε μ r s u w₁ w₂ εu dt hw₁ hw₂ hw hεu hu hdt ε₃ ωt ℓ.1
    ℓ.2.le]

/-- Conditional real-drift Girsanov identity equating `prop51ItoWeight` expectations to
single-shifted `mainBoltzmannWeight` expectations on `hubbardQMCMeasure Γ k`. -/
theorem proposition_5_1_real_boltzmann {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε)
    (μ r s u w₁ w₂ εu dt : ℝ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hdt : 0 ≤ dt) (ε₃ : ℂ) {k : ℕ}
    (F : HubbardPathNoise Γ k → ℂ)
    (hIntNum : Integrable (fun ωt : HubbardPathNoise Γ k ↦
      F (hubbardGirsanovInv (prop51RealDrift u w₁ w₂ εu
        (fun ℓ pref ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 pref)) dt ωt) *
        mainBoltzmannWeight ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
          (εu : ℂ) (εu : ℂ) ε₃ ωt) (hubbardQMCMeasure Γ k))
    (hIntDen : Integrable (mainBoltzmannWeight (Γ := Γ) (k := k) ε μ r s u dt
      (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃)
      (hubbardQMCMeasure Γ k))
    (hDenNe : ∫ ωt : HubbardPathNoise Γ k, mainBoltzmannWeight ε μ r s u dt
      (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ ωt
      ∂(hubbardQMCMeasure Γ k) ≠ 0) :
    let b_untr := prop51RealDrift u w₁ w₂ εu
      (fun ℓ pref ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 pref)
    let W_ito := prop51ItoWeight ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu)
      (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ (k := k)
    let W_boltz := mainBoltzmannWeight ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu)
      (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ (k := k)
    Integrable (fun ω ↦ F ω * W_ito ω) (hubbardQMCMeasure Γ k) ∧
    Integrable W_ito (hubbardQMCMeasure Γ k) ∧
    (∫ ω, W_ito ω ∂(hubbardQMCMeasure Γ k) ≠ 0) ∧
    (∫ ω, F ω * W_ito ω ∂(hubbardQMCMeasure Γ k) =
      ∫ ωt, F (hubbardGirsanovInv b_untr dt ωt) * W_boltz ωt ∂(hubbardQMCMeasure Γ k)) ∧
    (∫ ω, W_ito ω ∂(hubbardQMCMeasure Γ k) =
      ∫ ωt, W_boltz ωt ∂(hubbardQMCMeasure Γ k)) ∧
    ((∫ ω, F ω * W_ito ω ∂(hubbardQMCMeasure Γ k)) /
        (∫ ω, W_ito ω ∂(hubbardQMCMeasure Γ k)) =
      (∫ ωt, F (hubbardGirsanovInv b_untr dt ωt) * W_boltz ωt ∂(hubbardQMCMeasure Γ k)) /
        (∫ ωt, W_boltz ωt ∂(hubbardQMCMeasure Γ k))) := by
  intro b_untr W_ito W_boltz
  have hb := measurable_prop51RealDrift_untr (Γ := Γ) (k := k) ε μ r s u w₁ w₂ εu dt
  let W_u := untransformedBoltzmannWeight ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu)
    (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ (k := k)
  have hito (ω : HubbardPathNoise Γ k) : W_ito ω = W_u ω * (hubbardStochasticExp b_untr dt ω : ℂ) :=
    prop51ItoWeight_eq_untransformedBoltzmann_mul_stochasticExp hε μ r s u w₁ w₂ εu dt
      hw₁ hw₂ hw hεu hu ε₃ ω
  have hboltz (ωt : HubbardPathNoise Γ k) : W_u (hubbardGirsanovInv b_untr dt ωt) = W_boltz ωt :=
    untransformedBoltzmann_girsanovInv ε μ r s u w₁ w₂ εu dt hw₁ hw₂ hw hεu hu hdt ε₃ ωt
  have hI_num : Integrable (fun ω ↦ F ω * W_ito ω) (hubbardQMCMeasure Γ k) := by
    rw [show (fun ω ↦ F ω * W_ito ω) =
        fun ω ↦ (F ω * W_u ω) * (hubbardStochasticExp b_untr dt ω : ℂ) from
      funext fun ω ↦ by rw [hito, mul_assoc], integrable_hubbardGirsanov_iff hb hdt]
    exact hIntNum.congr (.of_forall fun ωt ↦ congrArg (F (hubbardGirsanovInv b_untr dt ωt) * ·)
      (hboltz ωt).symm)
  have hI_den : Integrable W_ito (hubbardQMCMeasure Γ k) := by
    rw [show W_ito = fun ω ↦ W_u ω * (hubbardStochasticExp b_untr dt ω : ℂ) from funext hito,
      integrable_hubbardGirsanov_iff hb hdt]
    exact hIntDen.congr (.of_forall fun ωt ↦ (hboltz ωt).symm)
  have hnum : ∫ ω, F ω * W_ito ω ∂(hubbardQMCMeasure Γ k) =
      ∫ ωt, F (hubbardGirsanovInv b_untr dt ωt) * W_boltz ωt ∂(hubbardQMCMeasure Γ k) := by
    rw [show (fun ω ↦ F ω * W_ito ω) =
        fun ω ↦ (F ω * W_u ω) * (hubbardStochasticExp b_untr dt ω : ℂ) from
      funext fun ω ↦ by rw [hito, mul_assoc], integral_hubbardGirsanov hb hdt]
    exact integral_congr_ae (.of_forall fun ωt ↦
      congrArg (F (hubbardGirsanovInv b_untr dt ωt) * ·) (hboltz ωt))
  have hden : ∫ ω, W_ito ω ∂(hubbardQMCMeasure Γ k) =
      ∫ ωt, W_boltz ωt ∂(hubbardQMCMeasure Γ k) := by
    rw [show W_ito = fun ω ↦ W_u ω * (hubbardStochasticExp b_untr dt ω : ℂ) from funext hito,
      integral_hubbardGirsanov hb hdt]
    exact integral_congr_ae (.of_forall fun ωt ↦ hboltz ωt)
  exact ⟨hI_num, hI_den, hden.symm ▸ hDenNe, hnum, hden, by rw [hnum, hden]⟩

private lemma mainBoltzmannWeight_eq_ofReal_exp (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (ε₃ : ℂ)
    {k : ℕ} (ωt : HubbardPathNoise Γ k) :
    mainBoltzmannWeight ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
        (εu : ℂ) (εu : ℂ) ε₃ ωt =
      ((Real.exp (-∑ ℓ : Fin k, dt * realEnergyW ε μ r s u
        (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 (pathPrefix ωt ℓ.1 ℓ.2.le)).rho
        (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 (pathPrefix ωt ℓ.1 ℓ.2.le)).fa
        (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 (pathPrefix ωt ℓ.1 ℓ.2.le)).fb) : ℝ) :
        ℂ) := by
  rw [mainBoltzmannWeight_apply, Complex.ofReal_exp]; congr 1
  push_cast; congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [mainSDETraj_eq_realPack ε μ r s u w₁ w₂ εu dt hw₁ hw₂ hεu hu ε₃ ωt ℓ.1 ℓ.2.le,
    energyW_realPack]

/-- Real-valuedness `(mainBoltzmannWeight ... ωt).im = 0` in the real-drift regime. -/
theorem mainBoltzmannWeight_im_eq_zero (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (ε₃ : ℂ)
    {k : ℕ} (ωt : HubbardPathNoise Γ k) :
    (mainBoltzmannWeight ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
      (εu : ℂ) (εu : ℂ) ε₃ ωt).im = 0 := by
  rw [mainBoltzmannWeight_eq_ofReal_exp ε μ r s u w₁ w₂ εu dt hw₁ hw₂ hεu hu ε₃ ωt,
    Complex.ofReal_im]

/-- Strict positivity `0 < (mainBoltzmannWeight ... ωt).re` everywhere in the real-drift regime.
-/
theorem mainBoltzmannWeight_re_pos (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (ε₃ : ℂ)
    {k : ℕ} (ωt : HubbardPathNoise Γ k) :
    0 < (mainBoltzmannWeight ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
      (εu : ℂ) (εu : ℂ) ε₃ ωt).re := by
  rw [mainBoltzmannWeight_eq_ofReal_exp ε μ r s u w₁ w₂ εu dt hw₁ hw₂ hεu hu ε₃ ωt,
    Complex.ofReal_re]
  exact Real.exp_pos _

omit [DecidableEq Γ] in
private lemma girsanov_box_bridge {k : ℕ}
    {b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ}
    (hb : ∀ ℓ, Measurable (b ℓ)) {dt : ℝ} (hdt : 0 ≤ dt)
    {box : Set (HubbardPathNoise Γ k)} (hbox : MeasurableSet box)
    (g₁ g₂ : HubbardPathNoise Γ k → ℂ)
    (hg : ∀ ωt, g₁ (hubbardGirsanovInv b dt ωt) = g₂ ωt)
    (hInt : IntegrableOn g₂ box (hubbardQMCMeasure Γ k)) :
    let boxSrc := hubbardGirsanovInv b dt '' box
    boxSrc = hubbardGirsanovMap b dt ⁻¹' box ∧
    IntegrableOn (fun ω ↦ g₁ ω * (hubbardStochasticExp b dt ω : ℂ)) boxSrc (hubbardQMCMeasure Γ k) ∧
    (∫ ω in boxSrc, g₁ ω * (hubbardStochasticExp b dt ω : ℂ) ∂(hubbardQMCMeasure Γ k) =
      ∫ ωt in box, g₂ ωt ∂(hubbardQMCMeasure Γ k)) := by
  intro boxSrc
  have hsrc : boxSrc = hubbardGirsanovMap b dt ⁻¹' box := by
    ext ω; refine ⟨?_, fun h ↦ ⟨hubbardGirsanovMap b dt ω, h, hubbardGirsanovInv_map _ _ _⟩⟩
    rintro ⟨ωt, hωt, rfl⟩; rwa [Set.mem_preimage, hubbardGirsanovMap_inv]
  have hsrc_m : MeasurableSet boxSrc := hsrc ▸ hbox.preimage (measurable_hubbardGirsanovMap hb dt)
  have hind (ωt : HubbardPathNoise Γ k) :
      boxSrc.indicator g₁ (hubbardGirsanovInv b dt ωt) = box.indicator g₂ ωt := by
    by_cases h : ωt ∈ box
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_image_of_mem _ h), hg]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by
        rw [hsrc, Set.mem_preimage, hubbardGirsanovMap_inv]; exact h)]
  have heq : boxSrc.indicator (fun ω ↦ g₁ ω * (hubbardStochasticExp b dt ω : ℂ)) = fun ω ↦
      boxSrc.indicator g₁ ω * (hubbardStochasticExp b dt ω : ℂ) := funext fun ω ↦ by
    by_cases h : ω ∈ boxSrc <;> simp [h]
  refine ⟨hsrc, ?_, ?_⟩
  · rw [← integrable_indicator_iff hsrc_m, heq, integrable_hubbardGirsanov_iff hb hdt]
    exact ((integrable_indicator_iff hbox).mpr hInt).congr (.of_forall fun ωt ↦ (hind ωt).symm)
  · rw [← integral_indicator hsrc_m, ← integral_indicator hbox, heq,
      integral_hubbardGirsanov hb hdt]
    exact integral_congr_ae (.of_forall hind)

/-- Unconditional Girsanov bridge restricted to the bounded path-noise hypercube
`hubbardPathBox Γ k R` for arbitrary `k : ℕ`, `R > 0`, and `F` continuous on the Girsanov image
of the box, proving integrability and strict positivity `0 < ∫ ωt ∈ box, Re(W_boltz)`. -/
theorem proposition_5_1_real_boltzmann_box {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε)
    (μ r s u w₁ w₂ εu dt : ℝ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hdt : 0 ≤ dt) (ε₃ : ℂ) (k : ℕ)
    {R : ℝ} (hR : 0 < R) (F : HubbardPathNoise Γ k → ℂ)
    (hF : ContinuousOn F (hubbardGirsanovInv (prop51RealDrift u w₁ w₂ εu
      (fun ℓ pref ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 pref)) dt ''
      hubbardPathBox Γ k R)) :
    let b_untr := prop51RealDrift u w₁ w₂ εu
      (fun ℓ pref ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 pref)
    let box := hubbardPathBox Γ k R
    let boxSrc := hubbardGirsanovInv b_untr dt '' box
    let W_ito := prop51ItoWeight ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu)
      (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ (k := k)
    let W_boltz := mainBoltzmannWeight ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu)
      (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ (k := k)
    boxSrc = hubbardGirsanovMap b_untr dt ⁻¹' box ∧
    IntegrableOn (fun ω ↦ F ω * W_ito ω) boxSrc (hubbardQMCMeasure Γ k) ∧
    IntegrableOn W_ito boxSrc (hubbardQMCMeasure Γ k) ∧
    IntegrableOn (fun ωt ↦ F (hubbardGirsanovInv b_untr dt ωt) * W_boltz ωt)
      box (hubbardQMCMeasure Γ k) ∧
    IntegrableOn W_boltz box (hubbardQMCMeasure Γ k) ∧
    (0 < ∫ ωt in box, (W_boltz ωt).re ∂(hubbardQMCMeasure Γ k)) ∧
    (∫ ωt in box, W_boltz ωt ∂(hubbardQMCMeasure Γ k) ≠ 0) ∧
    (∫ ω in boxSrc, W_ito ω ∂(hubbardQMCMeasure Γ k) ≠ 0) ∧
    (∫ ω in boxSrc, F ω * W_ito ω ∂(hubbardQMCMeasure Γ k) =
      ∫ ωt in box, F (hubbardGirsanovInv b_untr dt ωt) * W_boltz ωt
        ∂(hubbardQMCMeasure Γ k)) ∧
    (∫ ω in boxSrc, W_ito ω ∂(hubbardQMCMeasure Γ k) =
      ∫ ωt in box, W_boltz ωt ∂(hubbardQMCMeasure Γ k)) ∧
    ((∫ ω in boxSrc, F ω * W_ito ω ∂(hubbardQMCMeasure Γ k)) /
        (∫ ω in boxSrc, W_ito ω ∂(hubbardQMCMeasure Γ k)) =
      (∫ ωt in box, F (hubbardGirsanovInv b_untr dt ωt) * W_boltz ωt
          ∂(hubbardQMCMeasure Γ k)) /
        (∫ ωt in box, W_boltz ωt ∂(hubbardQMCMeasure Γ k))) := by
  intro b_untr box boxSrc W_ito W_boltz
  have hb_m := measurable_prop51RealDrift_untr (Γ := Γ) (k := k) ε μ r s u w₁ w₂ εu dt
  have hinv_c := continuous_hubbardGirsanovInv
    (fun ℓ ↦ continuous_prop51RealDrift_untr (Γ := Γ) (k := k) ε μ r s u w₁ w₂ εu dt ℓ) dt
  have hbox_m : MeasurableSet box := measurableSet_hubbardPathBox Γ k R
  have hW_c : Continuous W_boltz :=
    continuous_mainBoltzmannWeight ε μ r s u dt _ _ _ 0 (εu : ℂ) (εu : ℂ) ε₃ k
  have hIntNum_box : IntegrableOn (fun ωt ↦ F (hubbardGirsanovInv b_untr dt ωt) * W_boltz ωt)
      box (hubbardQMCMeasure Γ k) :=
    ((hF.comp hinv_c.continuousOn (Set.mapsTo_image _ _)).mul
      hW_c.continuousOn).integrableOn_compact (isCompact_hubbardPathBox Γ k R)
  have hIntDen_box : IntegrableOn W_boltz box (hubbardQMCMeasure Γ k) :=
    hW_c.continuousOn.integrableOn_compact (isCompact_hubbardPathBox Γ k R)
  let W_u := untransformedBoltzmannWeight ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu)
    (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ (k := k)
  have hito (ω : HubbardPathNoise Γ k) : W_ito ω = W_u ω * (hubbardStochasticExp b_untr dt ω : ℂ) :=
    prop51ItoWeight_eq_untransformedBoltzmann_mul_stochasticExp hε μ r s u w₁ w₂ εu dt
      hw₁ hw₂ hw hεu hu ε₃ ω
  have hboltz (ωt : HubbardPathNoise Γ k) : W_u (hubbardGirsanovInv b_untr dt ωt) = W_boltz ωt :=
    untransformedBoltzmann_girsanovInv ε μ r s u w₁ w₂ εu dt hw₁ hw₂ hw hεu hu hdt ε₃ ωt
  obtain ⟨hbox_src, hIntNum_src, hNum⟩ := girsanov_box_bridge hb_m hdt hbox_m (fun ω ↦ F ω * W_u ω)
    (fun ωt ↦ F (hubbardGirsanovInv b_untr dt ωt) * W_boltz ωt)
    (fun ωt ↦ congrArg (F (hubbardGirsanovInv b_untr dt ωt) * ·) (hboltz ωt)) hIntNum_box
  obtain ⟨_, hIntDen_src, hDen⟩ :=
    girsanov_box_bridge hb_m hdt hbox_m W_u W_boltz hboltz hIntDen_box
  have hboxSrc_m : MeasurableSet boxSrc := by
    dsimp only [boxSrc]; rw [hbox_src]
    exact hbox_m.preimage (measurable_hubbardGirsanovMap hb_m dt)
  have hIntNum_src' : IntegrableOn (fun ω ↦ F ω * W_ito ω) boxSrc (hubbardQMCMeasure Γ k) :=
    hIntNum_src.congr_fun (fun ω _ ↦ by dsimp only; rw [hito, mul_assoc]) hboxSrc_m
  have hIntDen_src' : IntegrableOn W_ito boxSrc (hubbardQMCMeasure Γ k) :=
    hIntDen_src.congr_fun (fun ω _ ↦ (hito ω).symm) hboxSrc_m
  have hNum' : ∫ ω in boxSrc, F ω * W_ito ω ∂(hubbardQMCMeasure Γ k) =
      ∫ ωt in box, F (hubbardGirsanovInv b_untr dt ωt) * W_boltz ωt ∂(hubbardQMCMeasure Γ k) :=
    (setIntegral_congr_fun hboxSrc_m fun ω _ ↦ by rw [hito, mul_assoc]).trans hNum
  have hDen' : ∫ ω in boxSrc, W_ito ω ∂(hubbardQMCMeasure Γ k) =
      ∫ ωt in box, W_boltz ωt ∂(hubbardQMCMeasure Γ k) :=
    (setIntegral_congr_fun hboxSrc_m fun ω _ ↦ hito ω).trans hDen
  have hPos_re : 0 < ∫ ωt in box, (W_boltz ωt).re ∂(hubbardQMCMeasure Γ k) := by
    have hre : ∀ ωt, 0 < (W_boltz ωt).re :=
      mainBoltzmannWeight_re_pos ε μ r s u w₁ w₂ εu dt hw₁ hw₂ hεu hu ε₃
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun ωt ↦ (hre ωt).le)
        (Complex.reCLM.integrable_comp hIntDen_box),
      show Function.support (fun ωt ↦ (W_boltz ωt).re) = Set.univ from
        Set.ext fun ωt ↦ ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ (hre ωt).ne'⟩, Set.univ_inter]
    exact hubbardQMCMeasure_pathBox_pos Γ k hR
  have hNe_box : ∫ ωt in box, W_boltz ωt ∂(hubbardQMCMeasure Γ k) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [show (∫ ωt in box, W_boltz ωt ∂(hubbardQMCMeasure Γ k)).re =
        ∫ ωt in box, (W_boltz ωt).re ∂(hubbardQMCMeasure Γ k) from
      (Complex.reCLM.integral_comp_comm hIntDen_box).symm, Complex.zero_re] at hre
    linarith
  exact ⟨hbox_src, hIntNum_src', hIntDen_src', hIntNum_box, hIntDen_box, hPos_re, hNe_box,
    hDen'.symm ▸ hNe_box, hNum', hDen', by rw [hNum', hDen']⟩

end WeightsAndBoltzmannBridge

section ExactGirsanovPFQMC

/-- Exact Girsanov-transformed weight `Z(Φ⁻¹(ωt)) / Z_DD(Φ⁻¹(ωt))` on `HubbardPathNoise Γ k`. -/
def exactGirsanovWeight {Γ : Type*} [Fintype Γ] {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ)
    (Z : HubbardPathNoise Γ k → ℂ) (ωt : HubbardPathNoise Γ k) : ℂ :=
  Z (hubbardGirsanovInv b dt ωt) / (hubbardStochasticExp b dt (hubbardGirsanovInv b dt ωt) : ℂ)
@[simp] theorem exactGirsanovWeight_apply {Γ : Type*} [Fintype Γ] {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ)
    (Z : HubbardPathNoise Γ k → ℂ) (ωt : HubbardPathNoise Γ k) :
    exactGirsanovWeight b dt Z ωt = Z (hubbardGirsanovInv b dt ωt) /
      (hubbardStochasticExp b dt (hubbardGirsanovInv b dt ωt) : ℂ) := by
  unfold exactGirsanovWeight; rfl
theorem exactGirsanovWeight_def {Γ : Type*} [Fintype Γ] {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ)
    (Z : HubbardPathNoise Γ k → ℂ) :
    exactGirsanovWeight b dt Z = fun ωt ↦ Z (hubbardGirsanovInv b dt ωt) /
      (hubbardStochasticExp b dt (hubbardGirsanovInv b dt ωt) : ℂ) :=
  funext (exactGirsanovWeight_apply b dt Z)

/-- Exact finite-`k` Girsanov identity for arbitrary complex weight `Z` and observable `F`. -/
theorem integral_exactGirsanovWeight {Γ : Type*} [Fintype Γ] {k : ℕ}
    {b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ}
    (hb : ∀ ℓ, Measurable (b ℓ)) {dt : ℝ} (hdt : 0 ≤ dt)
    (F Z : HubbardPathNoise Γ k → ℂ) :
    (Integrable (fun ω ↦ F ω * Z ω) (hubbardQMCMeasure Γ k) ↔
      Integrable (fun ωt ↦ F (hubbardGirsanovInv b dt ωt) * exactGirsanovWeight b dt Z ωt)
        (hubbardQMCMeasure Γ k)) ∧
    (∫ ω, F ω * Z ω ∂(hubbardQMCMeasure Γ k) =
      ∫ ωt, F (hubbardGirsanovInv b dt ωt) * exactGirsanovWeight b dt Z ωt
        ∂(hubbardQMCMeasure Γ k)) := by
  let g : HubbardPathNoise Γ k → ℂ := fun ω ↦ F ω * Z ω / (hubbardStochasticExp b dt ω : ℂ)
  have hne (ω : HubbardPathNoise Γ k) : (hubbardStochasticExp b dt ω : ℂ) ≠ 0 := by
    rw [hubbardStochasticExp_apply, Complex.ofReal_ne_zero]; exact Real.exp_ne_zero _
  have hmul : (fun ω ↦ g ω * (hubbardStochasticExp b dt ω : ℂ)) = fun ω ↦ F ω * Z ω :=
    funext fun ω ↦ div_mul_cancel₀ _ (hne ω)
  have hinv : (fun ωt ↦ g (hubbardGirsanovInv b dt ωt)) =
      fun ωt ↦ F (hubbardGirsanovInv b dt ωt) * exactGirsanovWeight b dt Z ωt :=
    funext fun ωt ↦ by simp [g, exactGirsanovWeight_apply, mul_div_assoc]
  refine ⟨?_, ?_⟩
  · rw [← hmul, integrable_hubbardGirsanov_iff hb hdt g, hinv]
  · rw [← hmul, integral_hubbardGirsanov hb hdt g, hinv]

private lemma integrable_hubbardCorrWeight_mul_partition {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (k : ℕ)
    (hβ : 0 ≤ β) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ)) (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ))
    (x y : MajoranaIdx Γ) :
    Integrable (fun ω ↦ hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω x y *
      hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω)
      (hubbardQMCMeasure Γ k) := by
  open scoped Matrix.Norms.Operator in
  let _ : ENormedAddCommMonoid (FockMat Γ) := NormedAddCommGroup.toENormedAddCommMonoid
  obtain ⟨hI, _⟩ := integrable_and_integral_hubbardFockEvolution ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β
    sqrtU ν₁ ν₂ ν₃ k hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃
  let δ : ℂ := if x = y then 1 else 0
  let A : FockMat Γ := majoranaOp x * majoranaOp y - δ • (1 : FockMat Γ)
  let T : FockMat Γ →L[ℝ] ℂ :=
    { toFun := fun M ↦ Matrix.trace (A * M)
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c M ↦ by simp [Matrix.trace_smul]
      cont := by
        rw [show (fun M : FockMat Γ ↦ Matrix.trace (A * M)) = fun M ↦ ∑ i, ∑ j, A i j * M j i from
          funext fun M ↦ by simp [Matrix.trace, Matrix.mul_apply]]
        exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          continuous_const.mul ((continuous_apply i).comp (continuous_apply j)) }
  refine (T.integrable_comp hI).congr ?_
  filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε μ r s sqrtU ν₁ ν₂ ν₃
    ε₁ ε₂ ε₃ (β / k) k] with ω hdet
  have hskew := hubbardMatrixList_skew ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
  have hZ : hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω ≠ 0 :=
    (fockPartition_ne_zero_iff_det_ne_zero hskew).mpr hdet
  have hGxy := congr_fun (congr_fun (theorem_5_1_corrMat hskew hZ hdet).1 x) y
  have hcorr : majoranaCorrMat (hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) x y =
      Matrix.trace (majoranaOp x * majoranaOp y *
        hubbardFockEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) /
        hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω - δ := by
    have h1xy : (1 : CMat Γ) x y = δ := Matrix.one_apply
    rw [← h1xy]; rfl
  have hrhs : hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω x y *
      hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω =
      Matrix.trace (majoranaOp x * majoranaOp y *
        hubbardFockEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) -
        δ * hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω := by
    change ((2 : ℂ) • (1 + thermoEvolution (hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃
      ε₁ ε₂ ε₃ (β / k) ω))⁻¹ - 1) x y *
      hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω = _
    rw [← hGxy, hcorr, sub_mul, div_mul_cancel₀ _ hZ]
  change Matrix.trace (A * hubbardFockEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) = _
  rw [hrhs]
  simp only [A, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul]; rfl

/-- Unconditional exact finite-`k` Girsanov transformation on `hubbardPartitionWeight`,
`hubbardCorrWeight`, and any integrable observable `F` for arbitrary adapted drift `b`. -/
theorem exactGirsanov_pfqmc_discrete {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (k : ℕ)
    (hβ : 0 ≤ β) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ)) (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ))
    {b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ}
    (hb : ∀ ℓ, Measurable (b ℓ)) :
    let Z := hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k)
    let G := hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k)
    let Zg := exactGirsanovWeight b (β / k) Z
    (Integrable Z (hubbardQMCMeasure Γ k) ∧ Integrable Zg (hubbardQMCMeasure Γ k) ∧
      ∫ ω, Z ω ∂(hubbardQMCMeasure Γ k) = ∫ ωt, Zg ωt ∂(hubbardQMCMeasure Γ k) ∧
      ∫ ωt, Zg ωt ∂(hubbardQMCMeasure Γ k) =
        Matrix.trace (hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k)) ∧
    (∀ x y : MajoranaIdx Γ,
      Integrable (fun ω ↦ G ω x y * Z ω) (hubbardQMCMeasure Γ k) ∧
      Integrable (fun ωt ↦ G (hubbardGirsanovInv b (β / k) ωt) x y * Zg ωt)
        (hubbardQMCMeasure Γ k) ∧
      ∫ ω, G ω x y * Z ω ∂(hubbardQMCMeasure Γ k) =
        ∫ ωt, G (hubbardGirsanovInv b (β / k) ωt) x y * Zg ωt ∂(hubbardQMCMeasure Γ k) ∧
      (∫ ω, G ω x y * Z ω ∂(hubbardQMCMeasure Γ k)) / (∫ ω, Z ω ∂(hubbardQMCMeasure Γ k)) =
        (∫ ωt, G (hubbardGirsanovInv b (β / k) ωt) x y * Zg ωt ∂(hubbardQMCMeasure Γ k)) /
          (∫ ωt, Zg ωt ∂(hubbardQMCMeasure Γ k))) ∧
    (∀ F : HubbardPathNoise Γ k → ℂ,
      Integrable (fun ω ↦ F ω * Z ω) (hubbardQMCMeasure Γ k) →
        Integrable (fun ωt ↦ F (hubbardGirsanovInv b (β / k) ωt) * Zg ωt)
          (hubbardQMCMeasure Γ k) ∧
        ∫ ω, F ω * Z ω ∂(hubbardQMCMeasure Γ k) =
          ∫ ωt, F (hubbardGirsanovInv b (β / k) ωt) * Zg ωt ∂(hubbardQMCMeasure Γ k) ∧
        (∫ ω, F ω * Z ω ∂(hubbardQMCMeasure Γ k)) / (∫ ω, Z ω ∂(hubbardQMCMeasure Γ k)) =
          (∫ ωt, F (hubbardGirsanovInv b (β / k) ωt) * Zg ωt ∂(hubbardQMCMeasure Γ k)) /
            (∫ ωt, Zg ωt ∂(hubbardQMCMeasure Γ k))) := by
  intro Z G Zg
  have hdt : 0 ≤ β / k := div_nonneg hβ (Nat.cast_nonneg k)
  have hZ_int := integrable_hubbardPartitionWeight ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β sqrtU ν₁ ν₂ ν₃
    k hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃
  have hZ1 := integral_exactGirsanovWeight hb hdt (fun _ ↦ 1) Z
  have hZg_int : Integrable Zg (hubbardQMCMeasure Γ k) := by
    simpa only [one_mul] using hZ1.1.mp (by simpa only [one_mul] using hZ_int)
  have hZ_eq : ∫ ω, Z ω ∂(hubbardQMCMeasure Γ k) = ∫ ωt, Zg ωt ∂(hubbardQMCMeasure Γ k) := by
    simpa only [one_mul] using hZ1.2
  have hZ_tr : ∫ ωt, Zg ωt ∂(hubbardQMCMeasure Γ k) =
      Matrix.trace (hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k) :=
    hZ_eq.symm.trans (theorem_5_2_partition_discrete ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β sqrtU ν₁ ν₂ ν₃
      k hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃)
  refine ⟨⟨hZ_int, hZg_int, hZ_eq, hZ_tr⟩, fun x y ↦ ?_, fun F hF ↦ ?_⟩
  · have hG_int := integrable_hubbardCorrWeight_mul_partition ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β sqrtU
      ν₁ ν₂ ν₃ k hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃ x y
    have hGx := integral_exactGirsanovWeight hb hdt (fun ω ↦ G ω x y) Z
    exact ⟨hG_int, hGx.1.mp hG_int, hGx.2, by rw [hGx.2, hZ_eq]⟩
  · have hFx := integral_exactGirsanovWeight hb hdt F Z
    exact ⟨hFx.1.mp hF, hFx.2, by rw [hFx.2, hZ_eq]⟩

end ExactGirsanovPFQMC

end Prop51Bridge

end Papers.arxiv_2511_13581
