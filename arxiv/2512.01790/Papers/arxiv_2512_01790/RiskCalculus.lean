module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Luis Fredes, Eméric
   Gbaguidi, "An hybrid stochastic Newton algorithm for logistic regression", arXiv:2512.01790
   (v1), https://arxiv.org/abs/2512.01790. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_01790.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Logistic Risk Calculus, Second-Order Taylor Remainder Bounds, and Local Coercivity

This module formalizes the differential calculus of the expected logistic regression risk
$G(h) = \mathbb{E}[\log(1 + \exp\langle h, \Phi\rangle) - \langle h, \Phi\rangle Y]$
(`main.tex`, Section 1, Equations (2)–(5),
`\label{general_grad_logistic}`–`\label{general_sigma_logistic}`) and the integral-remainder
Taylor expansions, Lipschitz bounds, and coercivity estimates used throughout Appendices A–D:

1. **Monotonicity and symmetry of `logisticVar`**:
   - Evenness $a(-x) = a(x)$ and monotonicity $0 \le u \le v \implies a(v) \le a(u)$
     (`logisticVar_neg`, `logisticVar_abs`, `logisticVar_antiOn_nonneg`).
2. **Taylor expansions with integral remainder and sharp derivative bounds**:
   - First-order Taylor expansion of $\nabla G(h_1) - \nabla G(h_0)$ (`gradG_sub_eq_integral`),
     sharp $\frac{d_\Phi^3}{6\sqrt{3}}$-Lipschitz bound for $\nabla^2 G$ (`norm_hessianG_sub_le`),
     and quadratic remainder bound $\|\nabla G(h) - \nabla^2 G(\theta)(h - \theta)\| \le
     \frac{d_\Phi^3}{12\sqrt{3}} \|h - \theta\|^2$ (`norm_gradG_sub_hessianG_theta_le`).
   - Second-order Taylor expansion of $G(h_1) - G(h_0)$ (`riskG_sub_eq_integral`), global
     smoothness inequality $G(h_1) - G(h_0) \le \langle \nabla G(h_0), h_1 - h_0\rangle +
     \frac{1}{8}\mathbb{E}[\|\Phi\|^2] \|h_1 - h_0\|^2$ (`riskG_sub_le_expected_norm_sq`,
     Equation (22), `\label{hsna_conv_ps_eq3}`), and cubic remainder bound around $\theta$
     (`abs_riskG_sub_quadratic_le`, Equation (119), `\label{hsna_th_qsl_eq14b}`).
3. **Stationarity, covariance identity, and coercivity around $\theta$**:
   - First-order optimality $\nabla G(\theta) = 0$ (`gradG_theta_eq_zero`), covariance identity
     $\Sigma(\theta) = \nabla^2 G(\theta)$ (`sigmaMatrix_eq_hessianG_theta`, Equation (5),
     `\label{general_sigma_logistic}`), global minimality $G(\theta) \le G(h)$ (`riskG_theta_le`),
     and uniform gradient coercivity `exists_gradG_coercive_const` implying $\widehat{\theta}_n
     \to \theta$ whenever $\nabla G(\widehat{\theta}_n) \to 0$.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

/-! ### 1. Symmetry, Monotonicity, and Line Taylor Calculus for Logistic Loss -/

section ScalarLogisticCalculus

theorem logisticVar_neg (x : ℝ) : logisticVar (-x) = logisticVar x := by
  simp only [logisticVar_def, Real.sigmoid_neg]
  ring

theorem logisticVar_abs (x : ℝ) : logisticVar |x| = logisticVar x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, logisticVar_neg]

private lemma sigmoid_mono_real {u v : ℝ} (huv : u ≤ v) : Real.sigmoid u ≤ Real.sigmoid v := by
  rw [Real.sigmoid_def, Real.sigmoid_def]
  have h1 : 0 < 1 + Real.exp (-v) := by positivity
  have h2 : 1 + Real.exp (-v) ≤ 1 + Real.exp (-u) := by
    linarith [Real.exp_le_exp.mpr (neg_le_neg huv)]
  exact inv_anti₀ h1 h2

theorem logisticVar_antiOn_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    logisticVar v ≤ logisticVar u := by
  have hp0 : (1 / 2 : ℝ) ≤ Real.sigmoid u := by
    have h0 : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_zero]; norm_num
    linarith [sigmoid_mono_real hu]
  have hp1 : Real.sigmoid u ≤ Real.sigmoid v := sigmoid_mono_real huv
  rw [logisticVar_def, logisticVar_def]
  have hid : Real.sigmoid u * (1 - Real.sigmoid u) - Real.sigmoid v * (1 - Real.sigmoid v) =
      (Real.sigmoid v - Real.sigmoid u) * (Real.sigmoid u + Real.sigmoid v - 1) := by ring
  have hnonneg : 0 ≤ (Real.sigmoid v - Real.sigmoid u) * (Real.sigmoid u + Real.sigmoid v - 1) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

theorem hasDerivAt_sampleLogisticLoss_scalar (y : ℝ) (t : ℝ) :
    HasDerivAt (fun x ↦ Real.log (1 + Real.exp x) - x * y) (Real.sigmoid t - y) t := by
  have hexp : HasDerivAt (fun x ↦ 1 + Real.exp x) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_add 1
  have hpos : 1 + Real.exp t ≠ 0 := by positivity
  have hlog : HasDerivAt (fun x ↦ Real.log (1 + Real.exp x)) (Real.exp t / (1 + Real.exp t)) t :=
    HasDerivAt.log hexp hpos
  have hlin : HasDerivAt (fun x ↦ x * y) y t := by
    simpa using (hasDerivAt_id t).mul_const y
  convert hlog.sub hlin using 1
  rw [Real.sigmoid_def, Real.exp_neg]
  have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  field_simp [he, hpos]
  ring

theorem sigmoid_sub_eq_integral {d : ℕ} (φ h₀ h₁ : EuclideanSpace ℝ (Fin d)) :
    Real.sigmoid ⟪h₁, φ⟫ - Real.sigmoid ⟪h₀, φ⟫ =
      ∫ s in (0 : ℝ)..1, logisticVar ⟪h₀ + s • (h₁ - h₀), φ⟫ * ⟪h₁ - h₀, φ⟫ := by
  let g : ℝ → ℝ := fun s ↦ ⟪h₀ + s • (h₁ - h₀), φ⟫
  have hg_eq : ∀ s : ℝ, g s = ⟪h₀, φ⟫ + s * ⟪h₁ - h₀, φ⟫ := fun s ↦ by
    simp only [g, inner_add_left, real_inner_smul_left]
  have hg_deriv : ∀ s : ℝ, HasDerivAt g ⟪h₁ - h₀, φ⟫ s := fun s ↦ by
    have h1 : HasDerivAt (fun x ↦ ⟪h₀, φ⟫ + x * ⟪h₁ - h₀, φ⟫) ⟪h₁ - h₀, φ⟫ s := by
      simpa using ((hasDerivAt_id s).mul_const ⟪h₁ - h₀, φ⟫).const_add ⟪h₀, φ⟫
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hg_eq)
  have hcomp : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ Real.sigmoid (g x))
        (logisticVar (g s) * ⟪h₁ - h₀, φ⟫) s := fun s _ ↦ by
    have hs := (Real.hasDerivAt_sigmoid (g s)).comp s (hg_deriv s)
    simpa only [Function.comp_def, logisticVar_def] using hs
  have hint : IntervalIntegrable
      (fun s ↦ logisticVar ⟪h₀ + s • (h₁ - h₀), φ⟫ * ⟪h₁ - h₀, φ⟫) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hcont_g : Continuous g := by
      have : g = fun s ↦ ⟪h₀, φ⟫ + s * ⟪h₁ - h₀, φ⟫ := funext hg_eq
      rw [this]
      fun_prop
    have hcont_lv : Continuous logisticVar := by
      rw [funext logisticVar_def]
      fun_prop
    exact (hcont_lv.comp hcont_g).mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint
  have hg0 : g 0 = ⟪h₀, φ⟫ := by simp [g]
  have hg1 : g 1 = ⟪h₁, φ⟫ := by simp [g]
  rw [hftc, hg1, hg0]

theorem sampleLogisticLoss_sub_eq_integral {d : ℕ} (φ : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (h₀ h₁ : EuclideanSpace ℝ (Fin d)) :
    sampleLogisticLoss φ y h₁ - sampleLogisticLoss φ y h₀ =
      (Real.sigmoid ⟪h₀, φ⟫ - y) * ⟪h₁ - h₀, φ⟫ +
        ∫ s in (0 : ℝ)..1,
          (1 - s) * logisticVar ⟪h₀ + s • (h₁ - h₀), φ⟫ * ⟪h₁ - h₀, φ⟫ ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ ⟪h₀ + s • (h₁ - h₀), φ⟫
  have hg_eq : ∀ s : ℝ, g s = ⟪h₀, φ⟫ + s * ⟪h₁ - h₀, φ⟫ := fun s ↦ by
    simp only [g, inner_add_left, real_inner_smul_left]
  have hg_deriv : ∀ s : ℝ, HasDerivAt g ⟪h₁ - h₀, φ⟫ s := fun s ↦ by
    have h1 : HasDerivAt (fun x ↦ ⟪h₀, φ⟫ + x * ⟪h₁ - h₀, φ⟫) ⟪h₁ - h₀, φ⟫ s := by
      simpa using ((hasDerivAt_id s).mul_const ⟪h₁ - h₀, φ⟫).const_add ⟪h₀, φ⟫
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hg_eq)
  let F : ℝ → ℝ := fun s ↦
    (Real.log (1 + Real.exp (g s)) - g s * y) +
      (1 - s) * (Real.sigmoid (g s) - y) * ⟪h₁ - h₀, φ⟫
  have hF_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - s) * logisticVar (g s) * ⟪h₁ - h₀, φ⟫ ^ 2) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun x ↦ Real.log (1 + Real.exp (g x)) - g x * y)
        ((Real.sigmoid (g s) - y) * ⟪h₁ - h₀, φ⟫) s :=
      (hasDerivAt_sampleLogisticLoss_scalar y (g s)).comp s (hg_deriv s)
    have hd_one_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have hd_sig : HasDerivAt (fun x ↦ Real.sigmoid (g x) - y)
        (logisticVar (g s) * ⟪h₁ - h₀, φ⟫) s := by
      have h0 : HasDerivAt (fun x ↦ Real.sigmoid (g x) - y)
          (Real.sigmoid (g s) * (1 - Real.sigmoid (g s)) * ⟪h₁ - h₀, φ⟫) s :=
        ((Real.hasDerivAt_sigmoid (g s)).comp s (hg_deriv s)).sub_const y
      simpa only [logisticVar_def] using h0
    have hd2 : HasDerivAt (fun x ↦ (1 - x) * (Real.sigmoid (g x) - y) * ⟪h₁ - h₀, φ⟫)
        (((-1) * (Real.sigmoid (g s) - y) +
          (1 - s) * (logisticVar (g s) * ⟪h₁ - h₀, φ⟫)) * ⟪h₁ - h₀, φ⟫) s :=
      (hd_one_sub.mul hd_sig).mul_const ⟪h₁ - h₀, φ⟫
    convert hd1.add hd2 using 1
    ring
  have hint : IntervalIntegrable
      (fun s ↦ (1 - s) * logisticVar (g s) * ⟪h₁ - h₀, φ⟫ ^ 2) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hcont_g : Continuous g := by
      have : g = fun s ↦ ⟪h₀, φ⟫ + s * ⟪h₁ - h₀, φ⟫ := funext hg_eq
      rw [this]
      fun_prop
    have hcont_lv : Continuous logisticVar := by
      rw [funext logisticVar_def]
      fun_prop
    exact ((continuous_const.sub continuous_id).mul (hcont_lv.comp hcont_g)).mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  have hg0 : g 0 = ⟪h₀, φ⟫ := by simp [g]
  have hg1 : g 1 = ⟪h₁, φ⟫ := by simp [g]
  have hF0 : F 0 = sampleLogisticLoss φ y h₀ + (Real.sigmoid ⟪h₀, φ⟫ - y) * ⟪h₁ - h₀, φ⟫ := by
    simp [F, sampleLogisticLoss_def, hg0]
  have hF1 : F 1 = sampleLogisticLoss φ y h₁ := by
    simp [F, sampleLogisticLoss_def, hg1]
  linarith [hftc, hF0, hF1]

private lemma intervalIntegral_id_zero_one : ∫ s in (0 : ℝ)..1, s = 1 / 2 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := fun s _ ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
      simpa using HasDerivAt.fun_pow (hasDerivAt_id s) 2
    convert hp.div_const 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
  norm_num

private lemma intervalIntegral_one_sub_zero_one : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun s : ℝ ↦ s)
    (continuous_const.intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1),
    intervalIntegral.integral_const, intervalIntegral_id_zero_one]
  norm_num

private lemma intervalIntegral_one_sub_mul_id_zero_one :
    ∫ s in (0 : ℝ)..1, ((1 - s) * s) = 1 / 6 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 3 / 3) ((1 - s) * s) s := fun s _ ↦ by
    have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
      simpa using HasDerivAt.fun_pow (hasDerivAt_id s) 2
    have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * s ^ 2) s := by
      simpa using HasDerivAt.fun_pow (hasDerivAt_id s) 3
    convert (hp2.div_const 2).sub (hp3.div_const 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.sub continuous_id).mul continuous_id).intervalIntegrable 0 1)]
  norm_num

private lemma continuous_toEuclideanLin_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.toEuclideanLin v) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ ?_)
  change Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ ∑ c : Fin d, A r c * v.ofLp c
  fun_prop

private def coordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun v ↦ v.ofLp i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

private theorem coordCLM_apply {d : ℕ} (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    coordCLM i v = v.ofLp i := rfl

private def matEntryCLM {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := (continuous_apply j).comp (continuous_apply i)

private theorem matEntryCLM_apply {d : ℕ} (i j : Fin d) (A : Matrix (Fin d) (Fin d) ℝ) :
    matEntryCLM i j A = A i j := rfl

private def quadFormCLM {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun A ↦ ⟪u, A.toEuclideanLin v⟫
      map_add' := fun A B ↦ by
        have hadd : (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
          ext r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        rw [hadd, inner_add_right]
      map_smul' := fun r A ↦ by
        have hsm : (r • A).toEuclideanLin v = r • A.toEuclideanLin v := by
          ext r'; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        rw [hsm, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  cont := continuous_const.inner (continuous_toEuclideanLin_apply v)

private theorem quadFormCLM_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    quadFormCLM u v A = ⟪u, A.toEuclideanLin v⟫ := rfl

private lemma abs_ofLp_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v.ofLp i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

end ScalarLogisticCalculus

/-! ### 2. Risk Functional $G$, Derivatives, Taylor Remainders, and Local Coercivity -/

namespace LogisticRegressionModel

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)

private lemma ae_prod_norm_Φ_le :
    ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod M.μ),
      ‖M.Φ 1 p.2‖ ≤ M.d_Φ := by
  rw [ae_iff]
  have hnull : M.μ {ω : Ω | ¬ ‖M.Φ 1 ω‖ ≤ M.d_Φ} = 0 := ae_iff.mp M.norm_Φ_le
  have hmeas_set : MeasurableSet ((Prod.snd : ℝ × Ω → Ω) ⁻¹' {ω : Ω | ¬ ‖M.Φ 1 ω‖ ≤ M.d_Φ}) :=
    ((measurableSet_le (M.measurable_Φ_ambient 0).norm measurable_const).compl).preimage
      measurable_snd
  change ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod M.μ)
    (Prod.snd ⁻¹' {ω : Ω | ¬ ‖M.Φ 1 ω‖ ≤ M.d_Φ}) = 0
  rw [Measure.prod_apply hmeas_set]
  trans ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))
  · exact lintegral_congr fun _ ↦ hnull
  · simp

theorem integrable_sampleLogisticLoss (h : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ sampleLogisticLoss (M.Φ 1 ω) (M.Y 1 ω) h) M.μ := by
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ sampleLogisticLoss (M.Φ 1 ω) (M.Y 1 ω) h) M.μ := by
    have h1 : StronglyMeasurable (fun ω ↦ ⟪h, M.Φ 1 ω⟫) :=
      stronglyMeasurable_const.inner (M.stronglyMeasurable_Φ_ambient 0)
    have hcont_log : Continuous (fun x : ℝ ↦ Real.log (1 + Real.exp x)) :=
      (Real.continuous_exp.const_add 1).log fun x ↦ by positivity
    have h2 : StronglyMeasurable (fun ω ↦ Real.log (1 + Real.exp ⟪h, M.Φ 1 ω⟫)) :=
      hcont_log.comp_stronglyMeasurable h1
    exact (h2.sub (h1.mul (M.stronglyMeasurable_Y_ambient 0))).aestronglyMeasurable
  refine Integrable.of_bound hmeas (Real.log 2 + 2 * (‖h‖ * M.d_Φ)) ?_
  filter_upwards [M.norm_Φ_le] with ω hω
  rw [Real.norm_eq_abs]
  have h1 := abs_sampleLogisticLoss_le (M.Φ 1 ω) (M.Y 1 ω) h
  have hy : 1 + |M.Y 1 ω| ≤ 2 := by linarith [M.abs_Y_le_one 0 ω]
  have hφ : ‖h‖ * ‖M.Φ 1 ω‖ ≤ ‖h‖ * M.d_Φ :=
    mul_le_mul_of_nonneg_left hω (norm_nonneg h)
  exact h1.trans (by
    calc Real.log 2 + (1 + |M.Y 1 ω|) * (‖h‖ * ‖M.Φ 1 ω‖)
        ≤ Real.log 2 + 2 * (‖h‖ * M.d_Φ) := by gcongr)

theorem integrable_gradG_integrand (h : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ (Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) • M.Φ 1 ω) M.μ := by
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ (Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) • M.Φ 1 ω) M.μ := by
    have h1 : StronglyMeasurable (fun ω ↦ ⟪h, M.Φ 1 ω⟫) :=
      stronglyMeasurable_const.inner (M.stronglyMeasurable_Φ_ambient 0)
    have h2 : StronglyMeasurable (fun ω ↦ Real.sigmoid ⟪h, M.Φ 1 ω⟫) :=
      (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable h1
    exact ((h2.sub (M.stronglyMeasurable_Y_ambient 0)).smul
      (M.stronglyMeasurable_Φ_ambient 0)).aestronglyMeasurable
  refine Integrable.of_bound hmeas (2 * M.d_Φ) ?_
  filter_upwards [M.norm_Φ_le] with ω hω
  rw [norm_smul, Real.norm_eq_abs]
  have hy := M.Y_mem_Icc 0 ω
  have habs : |Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.sigmoid_pos ⟪h, M.Φ 1 ω⟫,
      Real.sigmoid_lt_one ⟪h, M.Φ 1 ω⟫, hy.1, hy.2]
  exact mul_le_mul habs hω (norm_nonneg _) zero_le_two

theorem integrable_hessianG_integrand (h : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ logisticVar ⟪h, M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω)) M.μ := by
  have hcont_outer : Continuous
      (outerSelf : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
    continuous_matrix fun i j ↦
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ logisticVar ⟪h, M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω)) M.μ := by
    have h1 : StronglyMeasurable (fun ω ↦ ⟪h, M.Φ 1 ω⟫) :=
      stronglyMeasurable_const.inner (M.stronglyMeasurable_Φ_ambient 0)
    have hlv : Continuous logisticVar := by rw [funext logisticVar_def]; fun_prop
    exact ((hlv.comp_stronglyMeasurable h1).smul
      (hcont_outer.comp_stronglyMeasurable (M.stronglyMeasurable_Φ_ambient 0))).aestronglyMeasurable
  refine Integrable.of_bound hmeas ((1 / 4 : ℝ) * M.d_Φ ^ 2) ?_
  filter_upwards [M.norm_Φ_le] with ω hω
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (logisticVar_nonneg _)]
  exact mul_le_mul (logisticVar_le_quarter _)
    ((norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
    (norm_nonneg _) (by norm_num)

theorem integrable_expectedOuterΦ_integrand :
    Integrable (fun ω ↦ outerSelf (M.Φ 1 ω)) M.μ := by
  have hcont_outer : Continuous
      (outerSelf : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
    continuous_matrix fun i j ↦
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  refine Integrable.of_bound
    (hcont_outer.comp_stronglyMeasurable (M.stronglyMeasurable_Φ_ambient 0)).aestronglyMeasurable
    (M.d_Φ ^ 2) ?_
  filter_upwards [M.norm_Φ_le] with ω hω
  exact (norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2)

theorem integrable_norm_Φ_sq : Integrable (fun ω ↦ ‖M.Φ 1 ω‖ ^ 2) M.μ := by
  refine Integrable.of_bound
    ((M.stronglyMeasurable_Φ_ambient 0).norm.pow 2).aestronglyMeasurable
    (M.d_Φ ^ 2) ?_
  filter_upwards [M.norm_Φ_le] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hω 2

/-- **First-order optimality at the true parameter**: $\nabla G(\theta) = 0$
(`main.tex`, Section 1, p. 2, line 187). -/
theorem gradG_theta_eq_zero : M.gradG M.θ = 0 := by
  rw [gradG_def]
  ext i
  rw [← coordCLM_apply, ← (coordCLM i).integral_comp_comm (M.integrable_gradG_integrand M.θ)]
  simp only [coordCLM_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero,
    Pi.zero_apply]
  have h𝒢_le : (M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance) ≤ mΩ :=
    sup_le (M.ℱ.le 0) (M.measurable_Φ_ambient 0).comap_le
  have hΦ_meas : Measurable[M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] (M.Φ 1) :=
    (comap_measurable (M.Φ 1)).mono le_sup_right le_rfl
  have hcoord_sm :
      StronglyMeasurable[M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance]
        (fun ω ↦ (M.Φ 1 ω).ofLp i) :=
    (((continuous_apply i).comp
      (PiLp.continuous_ofLp 2 _)).measurable.comp hΦ_meas).stronglyMeasurable
  have hsig_sm :
      StronglyMeasurable[M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance]
        (fun ω ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) :=
    ((by fun_prop : Continuous Real.sigmoid).measurable.comp
      ((continuous_const.inner continuous_id :
        Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪M.θ, v⟫).measurable.comp
        hΦ_meas)).stronglyMeasurable
  have hY_int : Integrable (M.Y 1) M.μ :=
    Integrable.of_bound (M.stronglyMeasurable_Y_ambient 0).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact M.abs_Y_le_one 0 ω)
  have hsig_int : Integrable (fun ω ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) M.μ :=
    Integrable.of_bound (hsig_sm.mono h𝒢_le).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.sigmoid_pos _)]
        exact (Real.sigmoid_lt_one _).le)
  have hprod_Y : Integrable (fun ω ↦ (M.Φ 1 ω).ofLp i * M.Y 1 ω) M.μ :=
    hY_int.bdd_mul (hcoord_sm.mono h𝒢_le).aestronglyMeasurable (by
      filter_upwards [M.norm_Φ_le] with ω hω
      exact (abs_ofLp_le_norm (M.Φ 1 ω) i).trans hω)
  have hprod_sig : Integrable
      (fun ω ↦ (M.Φ 1 ω).ofLp i * Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) M.μ :=
    hsig_int.bdd_mul (hcoord_sm.mono h𝒢_le).aestronglyMeasurable (by
      filter_upwards [M.norm_Φ_le] with ω hω
      exact (abs_ofLp_le_norm (M.Φ 1 ω) i).trans hω)
  have hce := condExp_mul_of_stronglyMeasurable_left hcoord_sm hprod_Y hY_int
  have hce_sig := condExp_mul_of_stronglyMeasurable_left hcoord_sm hprod_sig hsig_int
  have hce_Y := M.condExp_Y 0
  have hint_eq : ∫ ω, (M.Φ 1 ω).ofLp i * M.Y 1 ω ∂M.μ =
      ∫ ω, (M.Φ 1 ω).ofLp i * Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ ∂M.μ := by
    have hL_ce := integral_condExp (μ := M.μ)
      (m := M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance) h𝒢_le
      (f := fun ω ↦ (M.Φ 1 ω).ofLp i * M.Y 1 ω)
    have hR_ce := integral_condExp (μ := M.μ)
      (m := M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance) h𝒢_le
      (f := fun ω ↦ (M.Φ 1 ω).ofLp i * Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫)
    rw [← hL_ce, ← hR_ce]
    refine integral_congr_ae ?_
    filter_upwards [hce, hce_sig, hce_Y] with ω h1 h2 h3
    simp only [zero_add] at h3
    change M.μ[(fun ω ↦ (M.Φ 1 ω).ofLp i) * M.Y 1 |
        M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] ω =
      M.μ[(fun ω ↦ (M.Φ 1 ω).ofLp i) * (fun ω ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) |
        M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] ω
    rw [h1, h2]
    simp only [Pi.mul_apply]
    rw [h3, condExp_of_stronglyMeasurable h𝒢_le hsig_sm hsig_int]
  have hcomm : (fun ω ↦ (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp i) =
      (fun ω ↦ (M.Φ 1 ω).ofLp i * Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) -
        fun ω ↦ (M.Φ 1 ω).ofLp i * M.Y 1 ω := by
    ext ω; simp only [Pi.sub_apply]; ring
  rw [hcomm]
  change ∫ ω, ((M.Φ 1 ω).ofLp i * Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ -
      (M.Φ 1 ω).ofLp i * M.Y 1 ω) ∂M.μ = 0
  rw [integral_sub hprod_sig hprod_Y, hint_eq, sub_self]

/-- **Gradient covariance identity**: $\Sigma(\theta) = \nabla^2 G(\theta)$
(`main.tex`, Section 1, Equation (5),
`\label{general_sigma_logistic}`). -/
theorem sigmaMatrix_eq_hessianG_theta : M.sigmaMatrix = M.hessianG M.θ := by
  rw [sigmaMatrix_def, hessianG_def]
  ext i j
  have hsig_int : Integrable
      (fun ω ↦ (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω) ^ 2 • outerSelf (M.Φ 1 ω)) M.μ := by
    have hcont_outer : Continuous
        (outerSelf : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
      continuous_matrix fun a b ↦
        ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).mul
          ((continuous_apply b).comp (PiLp.continuous_ofLp 2 _))
    have h1 : StronglyMeasurable (fun ω ↦ ⟪M.θ, M.Φ 1 ω⟫) :=
      stronglyMeasurable_const.inner (M.stronglyMeasurable_Φ_ambient 0)
    have h2 : StronglyMeasurable (fun ω ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) :=
      (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable h1
    refine Integrable.of_bound
      (((h2.sub (M.stronglyMeasurable_Y_ambient 0)).pow 2).smul
        (hcont_outer.comp_stronglyMeasurable
          (M.stronglyMeasurable_Φ_ambient 0))).aestronglyMeasurable
      (4 * M.d_Φ ^ 2) ?_
    filter_upwards [M.norm_Φ_le] with ω hω
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hy := M.Y_mem_Icc 0 ω
    have habs : |Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [Real.sigmoid_pos ⟪M.θ, M.Φ 1 ω⟫,
        Real.sigmoid_lt_one ⟪M.θ, M.Φ 1 ω⟫, hy.1, hy.2]
    have hsq4 : (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω) ^ 2 ≤ 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω)]
    exact mul_le_mul hsq4
      ((norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
      (norm_nonneg _) zero_le_four
  have hL := (matEntryCLM i j).integral_comp_comm hsig_int
  have hR := (matEntryCLM i j).integral_comp_comm (M.integrable_hessianG_integrand M.θ)
  change matEntryCLM i j (∫ ω, (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω) ^ 2 •
      outerSelf (M.Φ 1 ω) ∂M.μ) =
    matEntryCLM i j (∫ ω, logisticVar ⟪M.θ, M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω) ∂M.μ)
  rw [← hL, ← hR]
  simp only [matEntryCLM_apply, Matrix.smul_apply, smul_eq_mul, outerSelf_apply]
  have h𝒢_le : (M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance) ≤ mΩ :=
    sup_le (M.ℱ.le 0) (M.measurable_Φ_ambient 0).comap_le
  have hΦ_meas : Measurable[M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] (M.Φ 1) :=
    (comap_measurable (M.Φ 1)).mono le_sup_right le_rfl
  have hsig_meas :
      Measurable[M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance]
        (fun ω ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) :=
    (by fun_prop : Continuous Real.sigmoid).measurable.comp
      ((continuous_const.inner continuous_id :
        Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪M.θ, v⟫).measurable.comp hΦ_meas)
  let coeff : Ω → ℝ := fun ω ↦
    (1 - 2 * Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) * ((M.Φ 1 ω).ofLp i * (M.Φ 1 ω).ofLp j)
  have hcoeff_sm :
      StronglyMeasurable[M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] coeff := by
    have hci : Measurable[M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance]
        (fun ω ↦ (M.Φ 1 ω).ofLp i) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hΦ_meas
    have hcj : Measurable[M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance]
        (fun ω ↦ (M.Φ 1 ω).ofLp j) :=
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hΦ_meas
    exact ((measurable_const.sub (measurable_const.mul hsig_meas)).mul
      (hci.mul hcj)).stronglyMeasurable
  have hcoeff_bdd : ∀ᵐ ω ∂M.μ, ‖coeff ω‖ ≤ 3 * M.d_Φ ^ 2 := by
    filter_upwards [M.norm_Φ_le] with ω hω
    dsimp only [coeff]
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |1 - 2 * Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫| ≤ 3 := by
      rw [abs_le]
      constructor <;> linarith [Real.sigmoid_pos ⟪M.θ, M.Φ 1 ω⟫, Real.sigmoid_lt_one ⟪M.θ, M.Φ 1 ω⟫]
    have h2 : |(M.Φ 1 ω).ofLp i * (M.Φ 1 ω).ofLp j| ≤ M.d_Φ ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul ((abs_ofLp_le_norm (M.Φ 1 ω) i).trans hω)
        ((abs_ofLp_le_norm (M.Φ 1 ω) j).trans hω) (abs_nonneg _) M.d_Φ_pos.le
    exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_three
  have hY_int : Integrable (M.Y 1) M.μ :=
    Integrable.of_bound (M.stronglyMeasurable_Y_ambient 0).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact M.abs_Y_le_one 0 ω)
  have hsig_int' : Integrable (fun ω ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) M.μ :=
    Integrable.of_bound (hsig_meas.stronglyMeasurable.mono h𝒢_le).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.sigmoid_pos _)]
        exact (Real.sigmoid_lt_one _).le)
  have hpY : Integrable (fun ω ↦ coeff ω * M.Y 1 ω) M.μ :=
    hY_int.bdd_mul (hcoeff_sm.mono h𝒢_le).aestronglyMeasurable hcoeff_bdd
  have hps : Integrable (fun ω ↦ coeff ω * Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) M.μ :=
    hsig_int'.bdd_mul (hcoeff_sm.mono h𝒢_le).aestronglyMeasurable hcoeff_bdd
  have hcross_int : Integrable (fun ω ↦ coeff ω * (M.Y 1 ω - Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫)) M.μ := by
    have hdiff : (fun ω ↦ coeff ω * (M.Y 1 ω - Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫)) =
        (fun ω ↦ coeff ω * M.Y 1 ω) - fun ω ↦ coeff ω * Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ := by
      ext ω; simp only [Pi.sub_apply]; ring
    rw [hdiff]; exact hpY.sub hps
  have hcross_zero : ∫ ω, coeff ω * (M.Y 1 ω - Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) ∂M.μ = 0 := by
    have hdiff : (fun ω ↦ coeff ω * (M.Y 1 ω - Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫)) =
        (fun ω ↦ coeff ω * M.Y 1 ω) - fun ω ↦ coeff ω * Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ := by
      ext ω; simp only [Pi.sub_apply]; ring
    rw [hdiff]
    change ∫ ω, (coeff ω * M.Y 1 ω - coeff ω * Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) ∂M.μ = 0
    have hL_ce := integral_condExp (μ := M.μ)
      (m := M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance) h𝒢_le
      (f := fun ω ↦ coeff ω * M.Y 1 ω)
    have hR_ce := integral_condExp (μ := M.μ)
      (m := M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance) h𝒢_le
      (f := fun ω ↦ coeff ω * Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫)
    rw [integral_sub hpY hps, ← hL_ce, ← hR_ce]
    have h1 := condExp_mul_of_stronglyMeasurable_left hcoeff_sm hpY hY_int
    have h2 := condExp_mul_of_stronglyMeasurable_left hcoeff_sm hps hsig_int'
    have h3 := M.condExp_Y 0
    have heq : ∫ ω, M.μ[fun ω' ↦ coeff ω' * M.Y 1 ω' |
          M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] ω ∂M.μ =
        ∫ ω, M.μ[fun ω' ↦ coeff ω' * Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ |
          M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] ω ∂M.μ := by
      refine integral_congr_ae ?_
      filter_upwards [h1, h2, h3] with ω ha hb hc
      simp only [zero_add] at hc
      change M.μ[coeff * M.Y 1 | M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] ω =
        M.μ[coeff * (fun ω ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) |
          M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] ω
      rw [ha, hb]
      simp only [Pi.mul_apply]
      rw [hc, condExp_of_stronglyMeasurable h𝒢_le hsig_meas.stronglyMeasurable hsig_int']
    linarith
  have hlv_int : Integrable
      (fun ω ↦ logisticVar ⟪M.θ, M.Φ 1 ω⟫ * ((M.Φ 1 ω).ofLp i * (M.Φ 1 ω).ofLp j)) M.μ := by
    simpa only [matEntryCLM_apply, Matrix.smul_apply, smul_eq_mul, outerSelf_apply] using
      (matEntryCLM i j).integrable_comp (M.integrable_hessianG_integrand M.θ)
  have hdecomp : (fun ω ↦ (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω) ^ 2 *
        ((M.Φ 1 ω).ofLp i * (M.Φ 1 ω).ofLp j)) =
      (fun ω ↦ logisticVar ⟪M.θ, M.Φ 1 ω⟫ * ((M.Φ 1 ω).ofLp i * (M.Φ 1 ω).ofLp j)) +
        fun ω ↦ coeff ω * (M.Y 1 ω - Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) := by
    ext ω
    simp only [Pi.add_apply, coeff, logisticVar_def]
    have hid := sq_sub_eq_mul_one_sub_add_of_mem_pair (M.Y_binary 0 ω)
      (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫)
    calc (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω) ^ 2 * ((M.Φ 1 ω).ofLp i * (M.Φ 1 ω).ofLp j)
        = (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ * (1 - Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) +
            (1 - 2 * Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) *
              (M.Y 1 ω - Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫)) *
            ((M.Φ 1 ω).ofLp i * (M.Φ 1 ω).ofLp j) := by rw [hid]
      _ = _ := by ring
  rw [hdecomp]
  change ∫ ω, (logisticVar ⟪M.θ, M.Φ 1 ω⟫ * ((M.Φ 1 ω).ofLp i * (M.Φ 1 ω).ofLp j) +
      coeff ω * (M.Y 1 ω - Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫)) ∂M.μ = _
  rw [integral_add hlv_int hcross_int, hcross_zero, add_zero]

/-- **Sharp Lipschitz continuity of the Hessian $\nabla^2 G$**:
$\|\nabla^2 G(h_1) - \nabla^2 G(h_0)\| \le \frac{d_\Phi^3}{6\sqrt{3}} \|h_1 - h_0\|$. -/
theorem norm_hessianG_sub_le (h₁ h₀ : EuclideanSpace ℝ (Fin d)) :
    ‖M.hessianG h₁ - M.hessianG h₀‖ ≤ (M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖h₁ - h₀‖ := by
  rw [hessianG_def, hessianG_def, ← integral_sub (M.integrable_hessianG_integrand h₁)
    (M.integrable_hessianG_integrand h₀)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ᵐ ω ∂M.μ,
      ‖logisticVar ⟪h₁, M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω) -
        logisticVar ⟪h₀, M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω)‖ ≤
      (M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖h₁ - h₀‖ := by
    filter_upwards [M.norm_Φ_le] with ω hω
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hlv := abs_logisticVar_sub_le ⟪h₁, M.Φ 1 ω⟫ ⟪h₀, M.Φ 1 ω⟫
    rw [← inner_sub_left] at hlv
    have hinn : |⟪h₁ - h₀, M.Φ 1 ω⟫| ≤ ‖h₁ - h₀‖ * M.d_Φ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
    have houter : ‖outerSelf (M.Φ 1 ω)‖ ≤ M.d_Φ ^ 2 :=
      (norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2)
    have hc_nn : 0 ≤ (1 / (6 * Real.sqrt 3)) := by positivity
    calc |logisticVar ⟪h₁, M.Φ 1 ω⟫ - logisticVar ⟪h₀, M.Φ 1 ω⟫| * ‖outerSelf (M.Φ 1 ω)‖
        ≤ ((1 / (6 * Real.sqrt 3)) * (‖h₁ - h₀‖ * M.d_Φ)) * M.d_Φ ^ 2 :=
          mul_le_mul (hlv.trans (mul_le_mul_of_nonneg_left hinn hc_nn)) houter
            (norm_nonneg _) (mul_nonneg hc_nn (mul_nonneg (norm_nonneg _) M.d_Φ_pos.le))
      _ = (M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖h₁ - h₀‖ := by ring
  calc ∫ ω, ‖logisticVar ⟪h₁, M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω) -
          logisticVar ⟪h₀, M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω)‖ ∂M.μ
      ≤ ∫ _ : Ω, (M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖h₁ - h₀‖ ∂M.μ :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _) hpt
    _ = (M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖h₁ - h₀‖ := by
        simp [integral_const]

theorem continuous_hessianG_line (h₀ h₁ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s : ℝ ↦ M.hessianG (h₀ + s • (h₁ - h₀))) := by
  have hlip_nn : 0 ≤ M.d_Φ ^ 3 / (6 * Real.sqrt 3) * ‖h₁ - h₀‖ :=
    mul_nonneg (div_nonneg (pow_nonneg M.d_Φ_pos.le 3) (by positivity)) (norm_nonneg _)
  have hlip : LipschitzWith ⟨M.d_Φ ^ 3 / (6 * Real.sqrt 3) * ‖h₁ - h₀‖, hlip_nn⟩
      (fun s : ℝ ↦ M.hessianG (h₀ + s • (h₁ - h₀))) := by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hl := M.norm_hessianG_sub_le (h₀ + s₁ • (h₁ - h₀)) (h₀ + s₂ • (h₁ - h₀))
    have hv : (h₀ + s₁ • (h₁ - h₀)) - (h₀ + s₂ • (h₁ - h₀)) = (s₁ - s₂) • (h₁ - h₀) := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]
    rw [hv, norm_smul, Real.norm_eq_abs] at hl
    refine hl.trans (le_of_eq ?_)
    change M.d_Φ ^ 3 / (6 * Real.sqrt 3) * (|s₁ - s₂| * ‖h₁ - h₀‖) =
      (M.d_Φ ^ 3 / (6 * Real.sqrt 3) * ‖h₁ - h₀‖) * |s₁ - s₂|
    ring
  exact hlip.continuous

/-- **First-order Taylor expansion of $\nabla G$ with integral remainder**:
$\nabla G(h_1) - \nabla G(h_0) = \int_0^1 \nabla^2 G(h_0 + s(h_1 - h_0))(h_1 - h_0)\,ds$. -/
theorem gradG_sub_eq_integral (h₀ h₁ : EuclideanSpace ℝ (Fin d)) :
    M.gradG h₁ - M.gradG h₀ =
      ∫ s in (0 : ℝ)..1, (M.hessianG (h₀ + s • (h₁ - h₀))).toEuclideanLin (h₁ - h₀) := by
  ext i
  rw [gradG_def, gradG_def, ← integral_sub (M.integrable_gradG_integrand h₁)
    (M.integrable_gradG_integrand h₀)]
  have hcont_lin : Continuous
      (fun s : ℝ ↦ (M.hessianG (h₀ + s • (h₁ - h₀))).toEuclideanLin (h₁ - h₀)) :=
    (continuous_toEuclideanLin_apply (h₁ - h₀)).comp (M.continuous_hessianG_line h₀ h₁)
  have hL := (coordCLM i).integral_comp_comm
    ((M.integrable_gradG_integrand h₁).sub (M.integrable_gradG_integrand h₀))
  simp only [Pi.sub_apply] at hL
  have hR := (coordCLM i).intervalIntegral_comp_comm (μ := volume)
    (hcont_lin.intervalIntegrable 0 1)
  change coordCLM i (∫ ω, ((Real.sigmoid ⟪h₁, M.Φ 1 ω⟫ - M.Y 1 ω) • M.Φ 1 ω -
      (Real.sigmoid ⟪h₀, M.Φ 1 ω⟫ - M.Y 1 ω) • M.Φ 1 ω) ∂M.μ) =
    coordCLM i (∫ s in (0 : ℝ)..1, (M.hessianG (h₀ + s • (h₁ - h₀))).toEuclideanLin (h₁ - h₀))
  rw [← hL, ← hR]
  simp only [coordCLM_apply, Pi.sub_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, ← sub_mul]
  let f : ℝ → Ω → ℝ := fun s ω ↦
    (logisticVar ⟪h₀ + s • (h₁ - h₀), M.Φ 1 ω⟫ * ⟪h₁ - h₀, M.Φ 1 ω⟫) * (M.Φ 1 ω).ofLp i
  have hpt_int : ∀ ω : Ω,
      (Real.sigmoid ⟪h₁, M.Φ 1 ω⟫ - Real.sigmoid ⟪h₀, M.Φ 1 ω⟫) * (M.Φ 1 ω).ofLp i =
        ∫ s in (0 : ℝ)..1, f s ω := fun ω ↦ by
    rw [sigmoid_sub_eq_integral (M.Φ 1 ω) h₀ h₁, ← intervalIntegral.integral_mul_const]
  have hsub_y : (fun ω ↦ (Real.sigmoid ⟪h₁, M.Φ 1 ω⟫ - M.Y 1 ω -
        (Real.sigmoid ⟪h₀, M.Φ 1 ω⟫ - M.Y 1 ω)) * (M.Φ 1 ω).ofLp i) =
      fun ω ↦ (Real.sigmoid ⟪h₁, M.Φ 1 ω⟫ - Real.sigmoid ⟪h₀, M.Φ 1 ω⟫) *
        (M.Φ 1 ω).ofLp i := by
    ext ω; ring
  have hlhs_eq : ∫ ω, (Real.sigmoid ⟪h₁, M.Φ 1 ω⟫ - Real.sigmoid ⟪h₀, M.Φ 1 ω⟫) *
      (M.Φ 1 ω).ofLp i ∂M.μ = ∫ ω, (∫ s in (0 : ℝ)..1, f s ω) ∂M.μ :=
    integral_congr_ae (.of_forall hpt_int)
  change ∫ ω, (Real.sigmoid ⟪h₁, M.Φ 1 ω⟫ - M.Y 1 ω -
      (Real.sigmoid ⟪h₀, M.Φ 1 ω⟫ - M.Y 1 ω)) * (M.Φ 1 ω).ofLp i ∂M.μ = _
  rw [hsub_y, hlhs_eq]
  have hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod M.μ) := by
    have hcont_lv : Continuous logisticVar := by rw [funext logisticVar_def]; fun_prop
    have h1 : StronglyMeasurable
        (fun p : ℝ × Ω ↦ ⟪h₀ + p.1 • (h₁ - h₀), M.Φ 1 p.2⟫) := by
      have heq : (fun p : ℝ × Ω ↦ ⟪h₀ + p.1 • (h₁ - h₀), M.Φ 1 p.2⟫) =
          fun p ↦ ⟪h₀, M.Φ 1 p.2⟫ + p.1 * ⟪h₁ - h₀, M.Φ 1 p.2⟫ := by
        ext p; simp [inner_add_left, real_inner_smul_left]
      rw [heq]
      exact ((stronglyMeasurable_const (b := h₀)).inner
        ((M.stronglyMeasurable_Φ_ambient 0).comp_measurable measurable_snd)).add
        (measurable_fst.stronglyMeasurable.mul
          ((stronglyMeasurable_const (b := h₁ - h₀)).inner
            ((M.stronglyMeasurable_Φ_ambient 0).comp_measurable measurable_snd)))
    have hcoord : StronglyMeasurable (fun p : ℝ × Ω ↦ (M.Φ 1 p.2).ofLp i) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
        ((M.stronglyMeasurable_Φ_ambient 0).comp_measurable measurable_snd)
    exact (((hcont_lv.comp_stronglyMeasurable h1).mul
      ((stronglyMeasurable_const (b := h₁ - h₀)).inner
        ((M.stronglyMeasurable_Φ_ambient 0).comp_measurable measurable_snd))).mul
      hcoord).aestronglyMeasurable
  have hf_int : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod M.μ) := by
    refine Integrable.of_bound hf_meas ((1 / 4 : ℝ) * (‖h₁ - h₀‖ * M.d_Φ ^ 2)) ?_
    filter_upwards [M.ae_prod_norm_Φ_le] with p hω
    dsimp only [Function.uncurry, f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (logisticVar_nonneg _)]
    have hinn : |⟪h₁ - h₀, M.Φ 1 p.2⟫| ≤ ‖h₁ - h₀‖ * M.d_Φ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
    have hc : |(M.Φ 1 p.2).ofLp i| ≤ M.d_Φ :=
      (abs_ofLp_le_norm (M.Φ 1 p.2) i).trans hω
    calc logisticVar ⟪h₀ + p.1 • (h₁ - h₀), M.Φ 1 p.2⟫ * |⟪h₁ - h₀, M.Φ 1 p.2⟫| *
          |(M.Φ 1 p.2).ofLp i|
        ≤ ((1 / 4 : ℝ) * (‖h₁ - h₀‖ * M.d_Φ)) * M.d_Φ :=
          mul_le_mul (mul_le_mul (logisticVar_le_quarter _) hinn (abs_nonneg _) (by norm_num))
            hc (abs_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) M.d_Φ_pos.le))
      _ = (1 / 4 : ℝ) * (‖h₁ - h₀‖ * M.d_Φ ^ 2) := by ring
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [← integral_integral_swap hf_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  let matEv : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun A ↦ (A.toEuclideanLin (h₁ - h₀)).ofLp i
          map_add' := fun A B ↦ by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          map_smul' := fun r A ↦ by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply] }
      cont := ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
        (continuous_toEuclideanLin_apply (h₁ - h₀)) }
  have hmat := (matEv.integral_comp_comm
    (M.integrable_hessianG_integrand (h₀ + s • (h₁ - h₀)))).symm
  dsimp only [matEv] at hmat
  rw [hessianG_def]
  refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans hmat.symm
  simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    outerSelf_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, f]
  calc logisticVar ⟪h₀ + s • (h₁ - h₀), M.Φ 1 ω⟫ * ⟪h₁ - h₀, M.Φ 1 ω⟫ * (M.Φ 1 ω).ofLp i
      = ∑ c : Fin d,
          (logisticVar ⟪h₀ + s • (h₁ - h₀), M.Φ 1 ω⟫ * ((M.Φ 1 ω).ofLp i * (M.Φ 1 ω).ofLp c)) *
            (h₁ - h₀).ofLp c := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun (c : Fin d) _ ↦ by ring

/-- **Quadratic gradient Taylor remainder bound** (`\delta_n` in Equation (56),
`\label{hsna_th_rates_eq4}` and Equation (100), `\label{hsna_th_clt_eq4b}`):
$\|\nabla G(h) - \nabla^2 G(\theta)(h - \theta)\| \le
\frac{d_\Phi^3}{12\sqrt{3}} \|h - \theta\|^2$. -/
theorem norm_gradG_sub_hessianG_theta_le (h : EuclideanSpace ℝ (Fin d)) :
    ‖M.gradG h - (M.hessianG M.θ).toEuclideanLin (h - M.θ)‖ ≤
      (M.d_Φ ^ 3 / (12 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 2 := by
  have h1 : M.gradG h - (M.hessianG M.θ).toEuclideanLin (h - M.θ) =
      ∫ s in (0 : ℝ)..1,
        (M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ).toEuclideanLin (h - M.θ) := by
    have hdiff := M.gradG_sub_eq_integral M.θ h
    rw [M.gradG_theta_eq_zero, sub_zero] at hdiff
    rw [hdiff]
    have hconst : (M.hessianG M.θ).toEuclideanLin (h - M.θ) =
        ∫ _ in (0 : ℝ)..1, (M.hessianG M.θ).toEuclideanLin (h - M.θ) := by
      simp
    conv_lhs => rhs; rw [hconst]
    have hcont1 : Continuous
        (fun s : ℝ ↦ (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)) :=
      (continuous_toEuclideanLin_apply (h - M.θ)).comp (M.continuous_hessianG_line M.θ h)
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [h1]
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖(M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ).toEuclideanLin (h - M.θ)‖ ≤
        ((M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 2) * s := fun s hs ↦ by
    have hop : ‖(M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ).toEuclideanLin (h - M.θ)‖ ≤
        ‖M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ‖ * ‖h - M.θ‖ := by
      change ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ) (h - M.θ)‖ ≤ _
      exact ContinuousLinearMap.le_opNorm _ _
    have hlip := M.norm_hessianG_sub_le (M.θ + s • (h - M.θ)) M.θ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1] at hlip
    calc ‖(M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ).toEuclideanLin (h - M.θ)‖
        ≤ ((M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * (s * ‖h - M.θ‖)) * ‖h - M.θ‖ :=
          hop.trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
      _ = ((M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 2) * s := by ring
  calc ‖∫ s in (0 : ℝ)..1,
          (M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ).toEuclideanLin (h - M.θ)‖
      ≤ ∫ s in (0 : ℝ)..1,
          ((M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 2) * s :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Filter.Eventually.of_forall hbound)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    _ = ((M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 2) * ∫ s in (0 : ℝ)..1, s :=
        intervalIntegral.integral_const_mul _ _
    _ = (M.d_Φ ^ 3 / (12 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 2 := by
        rw [intervalIntegral_id_zero_one]
        ring

/-- **Second-order Taylor expansion of the expected risk $G$ with integral remainder**
(`main.tex`, Appendix A, Equation (21), `\label{hsna_conv_ps_eq2}`
and Appendix D, Equation (115), `\label{hsna_th_qsl_eq11b}`). -/
theorem riskG_sub_eq_integral (h₀ h₁ : EuclideanSpace ℝ (Fin d)) :
    M.riskG h₁ - M.riskG h₀ =
      ⟪M.gradG h₀, h₁ - h₀⟫ +
        ∫ s in (0 : ℝ)..1,
          (1 - s) * ⟪h₁ - h₀, (M.hessianG (h₀ + s • (h₁ - h₀))).toEuclideanLin (h₁ - h₀)⟫ := by
  rw [riskG_def, riskG_def, ← integral_sub (M.integrable_sampleLogisticLoss h₁)
    (M.integrable_sampleLogisticLoss h₀)]
  have hpt : ∀ ω : Ω,
      sampleLogisticLoss (M.Φ 1 ω) (M.Y 1 ω) h₁ - sampleLogisticLoss (M.Φ 1 ω) (M.Y 1 ω) h₀ =
        (Real.sigmoid ⟪h₀, M.Φ 1 ω⟫ - M.Y 1 ω) * ⟪h₁ - h₀, M.Φ 1 ω⟫ +
          ∫ s in (0 : ℝ)..1,
            (1 - s) * logisticVar ⟪h₀ + s • (h₁ - h₀), M.Φ 1 ω⟫ * ⟪h₁ - h₀, M.Φ 1 ω⟫ ^ 2 :=
    fun ω ↦ sampleLogisticLoss_sub_eq_integral (M.Φ 1 ω) (M.Y 1 ω) h₀ h₁
  simp only [hpt]
  let ev : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (h₁ - h₀)
  have hint1 : Integrable
      (fun ω ↦ (Real.sigmoid ⟪h₀, M.Φ 1 ω⟫ - M.Y 1 ω) * ⟪h₁ - h₀, M.Φ 1 ω⟫) M.μ := by
    have h1 := ev.integrable_comp (M.integrable_gradG_integrand h₀)
    have heq : (fun a : Ω ↦ ev ((Real.sigmoid ⟪h₀, M.Φ 1 a⟫ - M.Y 1 a) • M.Φ 1 a)) =
        fun ω ↦ (Real.sigmoid ⟪h₀, M.Φ 1 ω⟫ - M.Y 1 ω) * ⟪h₁ - h₀, M.Φ 1 ω⟫ := by
      ext ω
      dsimp only [ev]
      rw [innerSL_apply_apply, real_inner_smul_right, mul_comm]
    rwa [heq] at h1
  let f : ℝ → Ω → ℝ := fun s ω ↦
    (1 - s) * logisticVar ⟪h₀ + s • (h₁ - h₀), M.Φ 1 ω⟫ * ⟪h₁ - h₀, M.Φ 1 ω⟫ ^ 2
  have hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod M.μ) := by
    have hcont_lv : Continuous logisticVar := by rw [funext logisticVar_def]; fun_prop
    have h1 : StronglyMeasurable
        (fun p : ℝ × Ω ↦ ⟪h₀ + p.1 • (h₁ - h₀), M.Φ 1 p.2⟫) := by
      have heq : (fun p : ℝ × Ω ↦ ⟪h₀ + p.1 • (h₁ - h₀), M.Φ 1 p.2⟫) =
          fun p ↦ ⟪h₀, M.Φ 1 p.2⟫ + p.1 * ⟪h₁ - h₀, M.Φ 1 p.2⟫ := by
        ext p; simp [inner_add_left, real_inner_smul_left]
      rw [heq]
      exact ((stronglyMeasurable_const (b := h₀)).inner
        ((M.stronglyMeasurable_Φ_ambient 0).comp_measurable measurable_snd)).add
        (measurable_fst.stronglyMeasurable.mul
          ((stronglyMeasurable_const (b := h₁ - h₀)).inner
            ((M.stronglyMeasurable_Φ_ambient 0).comp_measurable measurable_snd)))
    have h2 : StronglyMeasurable (fun p : ℝ × Ω ↦ ⟪h₁ - h₀, M.Φ 1 p.2⟫ ^ 2) :=
      ((stronglyMeasurable_const (b := h₁ - h₀)).inner
        ((M.stronglyMeasurable_Φ_ambient 0).comp_measurable measurable_snd)).pow 2
    have h12 : StronglyMeasurable
        (fun p : ℝ × Ω ↦ (1 - p.1) * logisticVar ⟪h₀ + p.1 • (h₁ - h₀), M.Φ 1 p.2⟫) :=
      (stronglyMeasurable_const.sub measurable_fst.stronglyMeasurable).mul
        (hcont_lv.comp_stronglyMeasurable h1)
    exact (h12.mul h2).aestronglyMeasurable
  have hf_int : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod M.μ) := by
    refine Integrable.of_bound hf_meas ((1 / 4 : ℝ) * (‖h₁ - h₀‖ * M.d_Φ) ^ 2) ?_
    have hae_s : ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod M.μ),
        p.1 ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [ae_iff]
      change ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod M.μ)
        (Prod.fst ⁻¹' (Set.Ioc (0 : ℝ) 1)ᶜ) = 0
      rw [Measure.prod_apply (measurableSet_Ioc.compl.preimage measurable_fst)]
      refine setLIntegral_eq_zero measurableSet_Ioc fun x hx ↦ ?_
      have hpre : Prod.mk x ⁻¹' (Prod.fst ⁻¹' (Set.Ioc (0 : ℝ) 1)ᶜ) = (∅ : Set Ω) := by
        ext ω; simp [hx]
      change M.μ _ = 0
      rw [hpre, measure_empty]
    filter_upwards [hae_s, M.ae_prod_norm_Φ_le] with p hp hω
    dsimp only [Function.uncurry, f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2),
      abs_of_nonneg (logisticVar_nonneg _), abs_of_nonneg (sq_nonneg _)]
    have hinn : ⟪h₁ - h₀, M.Φ 1 p.2⟫ ^ 2 ≤ (‖h₁ - h₀‖ * M.d_Φ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))) 2
    calc (1 - p.1) * logisticVar ⟪h₀ + p.1 • (h₁ - h₀), M.Φ 1 p.2⟫ * ⟪h₁ - h₀, M.Φ 1 p.2⟫ ^ 2
        ≤ (1 * (1 / 4 : ℝ)) * (‖h₁ - h₀‖ * M.d_Φ) ^ 2 :=
          mul_le_mul (mul_le_mul (by linarith [hp.1]) (logisticVar_le_quarter _)
            (logisticVar_nonneg _) zero_le_one) hinn (sq_nonneg _) (by norm_num)
      _ = (1 / 4 : ℝ) * (‖h₁ - h₀‖ * M.d_Φ) ^ 2 := by ring
  have hint2 : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..1, f s ω) M.μ := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact hf_int.integral_prod_right
  rw [integral_add hint1 hint2]
  congr 1
  · have hlin := ev.integral_comp_comm (M.integrable_gradG_integrand h₀)
    dsimp only [ev] at hlin
    simp only [innerSL_apply_apply, real_inner_smul_right] at hlin
    rw [real_inner_comm]
    exact hlin
  · rw [intervalIntegral.integral_of_le zero_le_one]
    simp only [intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_integral_swap hf_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    let bilEv := quadFormCLM (h₁ - h₀) (h₁ - h₀)
    have hpt_bil : ∀ ω : Ω,
        f s ω = (1 - s) * bilEv (logisticVar ⟪h₀ + s • (h₁ - h₀), M.Φ 1 ω⟫ •
          outerSelf (M.Φ 1 ω)) := (fun ω ↦ by
      simp only [f, bilEv, quadFormCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.smul_apply, outerSelf_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial]
      calc (1 - s) * logisticVar ⟪h₀ + s • (h₁ - h₀), M.Φ 1 ω⟫ *
            (∑ c : Fin d, (M.Φ 1 ω).ofLp c * (h₁ - h₀).ofLp c) ^ 2
          = (1 - s) * ∑ r : Fin d,
              (∑ c : Fin d,
                logisticVar ⟪h₀ + s • (h₁ - h₀), M.Φ 1 ω⟫ *
                  ((M.Φ 1 ω).ofLp r * (M.Φ 1 ω).ofLp c) * (h₁ - h₀).ofLp c) *
                (h₁ - h₀).ofLp r := by
            rw [sq]
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun (r : Fin d) _ ↦ ?_
            refine Finset.sum_congr rfl fun (c : Fin d) _ ↦ by ring)
    have hint_bil : ∫ y, f s y ∂M.μ =
        ∫ y, (1 - s) * bilEv (logisticVar ⟪h₀ + s • (h₁ - h₀), M.Φ 1 y⟫ •
          outerSelf (M.Φ 1 y)) ∂M.μ :=
      integral_congr_ae (.of_forall hpt_bil)
    rw [hint_bil, integral_const_mul,
      bilEv.integral_comp_comm (M.integrable_hessianG_integrand (h₀ + s • (h₁ - h₀)))]
    rfl

/-- **Global quadratic upper bound on the expected risk $G$**
(`main.tex`, Appendix A, Equation (22), `\label{hsna_conv_ps_eq3}`):
$G(h_1) - G(h_0) \le \langle \nabla G(h_0), h_1 - h_0\rangle +
\frac{1}{8}\mathbb{E}[\|\Phi\|^2] \|h_1 - h_0\|^2$. -/
theorem riskG_sub_le_expected_norm_sq (h₀ h₁ : EuclideanSpace ℝ (Fin d)) :
    M.riskG h₁ - M.riskG h₀ ≤
      ⟪M.gradG h₀, h₁ - h₀⟫ +
        (1 / 8 : ℝ) * (∫ ω, ‖M.Φ 1 ω‖ ^ 2 ∂M.μ) * ‖h₁ - h₀‖ ^ 2 := by
  rw [M.riskG_sub_eq_integral h₀ h₁]
  gcongr
  have hpt_s : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 - s) * ⟪h₁ - h₀, (M.hessianG (h₀ + s • (h₁ - h₀))).toEuclideanLin (h₁ - h₀)⟫ ≤
        ((1 / 4 : ℝ) * (∫ ω, ‖M.Φ 1 ω‖ ^ 2 ∂M.μ) * ‖h₁ - h₀‖ ^ 2) * (1 - s) := fun s hs ↦ by
    have hquad : ⟪h₁ - h₀, (M.hessianG (h₀ + s • (h₁ - h₀))).toEuclideanLin (h₁ - h₀)⟫ ≤
        (1 / 4 : ℝ) * (∫ ω, ‖M.Φ 1 ω‖ ^ 2 ∂M.μ) * ‖h₁ - h₀‖ ^ 2 := by
      let bilEv := quadFormCLM (h₁ - h₀) (h₁ - h₀)
      have hbil := (bilEv.integral_comp_comm
        (M.integrable_hessianG_integrand (h₀ + s • (h₁ - h₀)))).symm
      change bilEv (M.hessianG (h₀ + s • (h₁ - h₀))) ≤ _
      rw [hessianG_def, hbil]
      have hdom : ∀ ω : Ω,
          bilEv (logisticVar ⟪h₀ + s • (h₁ - h₀), M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω)) ≤
            ((1 / 4 : ℝ) * ‖h₁ - h₀‖ ^ 2) * ‖M.Φ 1 ω‖ ^ 2 := fun ω ↦ by
        simp only [bilEv, quadFormCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
        have hsm : (logisticVar ⟪h₀ + s • (h₁ - h₀), M.Φ 1 ω⟫ •
              outerSelf (M.Φ 1 ω)).toEuclideanLin (h₁ - h₀) =
            logisticVar ⟪h₀ + s • (h₁ - h₀), M.Φ 1 ω⟫ •
              (outerSelf (M.Φ 1 ω)).toEuclideanLin (h₁ - h₀) := by
          ext r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        rw [hsm, real_inner_smul_right, inner_outerSelf_self]
        have hcs : ⟪h₁ - h₀, M.Φ 1 ω⟫ ^ 2 ≤ (‖h₁ - h₀‖ * ‖M.Φ 1 ω‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        calc logisticVar ⟪h₀ + s • (h₁ - h₀), M.Φ 1 ω⟫ * ⟪h₁ - h₀, M.Φ 1 ω⟫ ^ 2
            ≤ (1 / 4 : ℝ) * (‖h₁ - h₀‖ * ‖M.Φ 1 ω‖) ^ 2 :=
              mul_le_mul (logisticVar_le_quarter _) hcs (sq_nonneg _) (by norm_num)
          _ = ((1 / 4 : ℝ) * ‖h₁ - h₀‖ ^ 2) * ‖M.Φ 1 ω‖ ^ 2 := by ring
      calc ∫ ω, bilEv (logisticVar ⟪h₀ + s • (h₁ - h₀), M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω)) ∂M.μ
          ≤ ∫ ω, ((1 / 4 : ℝ) * ‖h₁ - h₀‖ ^ 2) * ‖M.Φ 1 ω‖ ^ 2 ∂M.μ :=
            integral_mono (bilEv.integrable_comp (M.integrable_hessianG_integrand _))
              (M.integrable_norm_Φ_sq.const_mul _) hdom
        _ = ((1 / 4 : ℝ) * ‖h₁ - h₀‖ ^ 2) * ∫ ω, ‖M.Φ 1 ω‖ ^ 2 ∂M.μ :=
            integral_const_mul _ _
        _ = (1 / 4 : ℝ) * (∫ ω, ‖M.Φ 1 ω‖ ^ 2 ∂M.μ) * ‖h₁ - h₀‖ ^ 2 := by ring
    nlinarith [sub_nonneg.mpr hs.2]
  have hcont_int : Continuous
      (fun s : ℝ ↦
        (1 - s) * ⟪h₁ - h₀, (M.hessianG (h₀ + s • (h₁ - h₀))).toEuclideanLin (h₁ - h₀)⟫) :=
    (continuous_const.sub continuous_id).mul
      (continuous_const.inner
        ((continuous_toEuclideanLin_apply (h₁ - h₀)).comp (M.continuous_hessianG_line h₀ h₁)))
  calc ∫ s in (0 : ℝ)..1,
          (1 - s) * ⟪h₁ - h₀, (M.hessianG (h₀ + s • (h₁ - h₀))).toEuclideanLin (h₁ - h₀)⟫
      ≤ ∫ s in (0 : ℝ)..1,
          ((1 / 4 : ℝ) * (∫ ω, ‖M.Φ 1 ω‖ ^ 2 ∂M.μ) * ‖h₁ - h₀‖ ^ 2) * (1 - s) :=
        intervalIntegral.integral_mono_on zero_le_one (hcont_int.intervalIntegrable 0 1)
          ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1)
          hpt_s
    _ = ((1 / 4 : ℝ) * (∫ ω, ‖M.Φ 1 ω‖ ^ 2 ∂M.μ) * ‖h₁ - h₀‖ ^ 2) *
          ∫ s in (0 : ℝ)..1, (1 - s) :=
        intervalIntegral.integral_const_mul _ _
    _ = (1 / 8 : ℝ) * (∫ ω, ‖M.Φ 1 ω‖ ^ 2 ∂M.μ) * ‖h₁ - h₀‖ ^ 2 := by
        rw [intervalIntegral_one_sub_zero_one]
        ring

theorem expected_norm_Φ_sq_le : ∫ ω, ‖M.Φ 1 ω‖ ^ 2 ∂M.μ ≤ M.d_Φ ^ 2 := by
  calc ∫ ω, ‖M.Φ 1 ω‖ ^ 2 ∂M.μ
      ≤ ∫ _ : Ω, M.d_Φ ^ 2 ∂M.μ := by
        refine integral_mono_ae M.integrable_norm_Φ_sq (integrable_const _) ?_
        filter_upwards [M.norm_Φ_le] with ω hω
        exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    _ = M.d_Φ ^ 2 := by simp [integral_const]

/-- **Cubic Taylor remainder bound for excess risk around $\theta$**
(`main.tex`, Appendix D, Equation (119),
`\label{hsna_th_qsl_eq14b}`):
$|G(h) - G(\theta) - \frac{1}{2}(h - \theta)^T \nabla^2 G(\theta)(h - \theta)| \le
\frac{d_\Phi^3}{36\sqrt{3}} \|h - \theta\|^3$. -/
theorem abs_riskG_sub_quadratic_le (h : EuclideanSpace ℝ (Fin d)) :
    |M.riskG h - M.riskG M.θ -
        (1 / 2 : ℝ) * ⟪h - M.θ, (M.hessianG M.θ).toEuclideanLin (h - M.θ)⟫| ≤
      (M.d_Φ ^ 3 / (36 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 3 := by
  have hdiff := M.riskG_sub_eq_integral M.θ h
  rw [M.gradG_theta_eq_zero, inner_zero_left, zero_add] at hdiff
  have hint_half : (1 / 2 : ℝ) * ⟪h - M.θ, (M.hessianG M.θ).toEuclideanLin (h - M.θ)⟫ =
      ∫ s in (0 : ℝ)..1, (1 - s) * ⟪h - M.θ, (M.hessianG M.θ).toEuclideanLin (h - M.θ)⟫ := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral_one_sub_zero_one, mul_comm]
  have hcont1 : Continuous
      (fun s : ℝ ↦
        (1 - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫) :=
    (continuous_const.sub continuous_id).mul
      (continuous_const.inner
        ((continuous_toEuclideanLin_apply (h - M.θ)).comp (M.continuous_hessianG_line M.θ h)))
  have hcont2 : Continuous
      (fun s : ℝ ↦ (1 - s) * ⟪h - M.θ, (M.hessianG M.θ).toEuclideanLin (h - M.θ)⟫) :=
    (continuous_const.sub continuous_id).mul continuous_const
  rw [hdiff, hint_half, ← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1)
    (hcont2.intervalIntegrable 0 1)]
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫ -
        (1 - s) * ⟪h - M.θ, (M.hessianG M.θ).toEuclideanLin (h - M.θ)⟫‖ ≤
        ((M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 3) * ((1 - s) * s) := fun s hs ↦ by
    have hlin_sub : (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ) -
        (M.hessianG M.θ).toEuclideanLin (h - M.θ) =
        (M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ).toEuclideanLin (h - M.θ) := by
      ext r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hid : (1 - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫ -
        (1 - s) * ⟪h - M.θ, (M.hessianG M.θ).toEuclideanLin (h - M.θ)⟫ =
        (1 - s) * ⟪h - M.θ,
          (M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ).toEuclideanLin (h - M.θ)⟫ := by
      rw [← mul_sub, ← inner_sub_right, hlin_sub]
    rw [hid, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    have hcs : |⟪h - M.θ,
        (M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ).toEuclideanLin (h - M.θ)⟫| ≤
        ‖h - M.θ‖ *
          ‖(M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ).toEuclideanLin (h - M.θ)‖ :=
      abs_real_inner_le_norm _ _
    have hop : ‖(M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ).toEuclideanLin (h - M.θ)‖ ≤
        ‖M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ‖ * ‖h - M.θ‖ := by
      change ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ) (h - M.θ)‖ ≤ _
      exact ContinuousLinearMap.le_opNorm _ _
    have hlip := M.norm_hessianG_sub_le (M.θ + s • (h - M.θ)) M.θ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1] at hlip
    calc (1 - s) * |⟪h - M.θ,
            (M.hessianG (M.θ + s • (h - M.θ)) - M.hessianG M.θ).toEuclideanLin (h - M.θ)⟫|
        ≤ (1 - s) * (‖h - M.θ‖ *
            (((M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * (s * ‖h - M.θ‖)) * ‖h - M.θ‖)) :=
          mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul_of_nonneg_left
              (hop.trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))) (norm_nonneg _)))
            (sub_nonneg.mpr hs.2)
      _ = ((M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 3) * ((1 - s) * s) := by ring
  rw [← Real.norm_eq_abs]
  calc ‖∫ s in (0 : ℝ)..1,
          ((1 - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫ -
            (1 - s) * ⟪h - M.θ, (M.hessianG M.θ).toEuclideanLin (h - M.θ)⟫)‖
      ≤ ∫ s in (0 : ℝ)..1,
          ((M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 3) * ((1 - s) * s) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Filter.Eventually.of_forall hbound)
          ((continuous_const.mul
            ((continuous_const.sub continuous_id).mul continuous_id)).intervalIntegrable 0 1)
    _ = ((M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 3) *
          ∫ s in (0 : ℝ)..1, ((1 - s) * s) :=
        intervalIntegral.integral_const_mul _ _
    _ = (M.d_Φ ^ 3 / (36 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 3 := by
        rw [intervalIntegral_one_sub_mul_id_zero_one]
        ring

theorem hessianG_posSemidef (h : EuclideanSpace ℝ (Fin d)) : (M.hessianG h).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ?_) fun x ↦ ?_
  · ext i j
    let ev : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun A ↦ A i j - A j i
            map_add' := fun _ _ ↦ by simp; ring
            map_smul' := fun _ _ ↦ by simp; ring }
        cont := (((continuous_apply j).comp (continuous_apply i) :
            Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i j)).sub
          (((continuous_apply i).comp (continuous_apply j) :
            Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ A j i)) }
    have h0 := (ev.integral_comp_comm (M.integrable_hessianG_integrand h)).symm
    dsimp only [ev] at h0
    simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.smul_apply, outerSelf_apply, smul_eq_mul] at h0
    have hint0 : ∫ ω, (logisticVar ⟪h, M.Φ 1 ω⟫ * ((M.Φ 1 ω).ofLp i * (M.Φ 1 ω).ofLp j) -
        logisticVar ⟪h, M.Φ 1 ω⟫ * ((M.Φ 1 ω).ofLp j * (M.Φ 1 ω).ofLp i)) ∂M.μ = 0 := by
      have : (fun ω ↦ logisticVar ⟪h, M.Φ 1 ω⟫ * ((M.Φ 1 ω).ofLp i * (M.Φ 1 ω).ofLp j) -
          logisticVar ⟪h, M.Φ 1 ω⟫ * ((M.Φ 1 ω).ofLp j * (M.Φ 1 ω).ofLp i)) =
          fun _ ↦ (0 : ℝ) := by
        ext ω; ring
      rw [this, integral_zero]
    rw [Matrix.transpose_apply, hessianG_def]
    exact (sub_eq_zero.mp (h0.trans hint0)).symm
  · let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    let bilEv := quadFormCLM v v
    have hbil := (bilEv.integral_comp_comm (M.integrable_hessianG_integrand h)).symm
    have hnn : 0 ≤ ∫ ω, bilEv (logisticVar ⟪h, M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω)) ∂M.μ := by
      refine integral_nonneg fun ω ↦ ?_
      simp only [bilEv, quadFormCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      have hsm : (logisticVar ⟪h, M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω)).toEuclideanLin v =
          logisticVar ⟪h, M.Φ 1 ω⟫ • (outerSelf (M.Φ 1 ω)).toEuclideanLin v := by
        ext r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hsm, real_inner_smul_right, inner_outerSelf_self]
      exact mul_nonneg (logisticVar_nonneg _) (sq_nonneg _)
    have hgoal : 0 ≤ bilEv (M.hessianG h) := by
      rw [hessianG_def, hbil]
      exact hnn
    simpa only [bilEv, quadFormCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.re_to_real, star_trivial,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm, v] using hgoal

/-- **Global optimality of $\theta$**: $G(\theta) \le G(h)$ for all $h \in \mathbb{R}^d$. -/
theorem riskG_theta_le (h : EuclideanSpace ℝ (Fin d)) : M.riskG M.θ ≤ M.riskG h := by
  have hdiff := M.riskG_sub_eq_integral M.θ h
  rw [M.gradG_theta_eq_zero, inner_zero_left, zero_add] at hdiff
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..1,
      (1 - s) * ⟪h - M.θ, (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)⟫ := by
    refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
    refine mul_nonneg (sub_nonneg.mpr hs.2) ?_
    have hq := (M.hessianG_posSemidef (M.θ + s • (h - M.θ))).re_dotProduct_nonneg (h - M.θ).ofLp
    simpa only [RCLike.re_to_real, star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hq
  linarith

/-- **Uniform gradient coercivity around $\theta$**: there exists $c > 0$ such that
$c \min(1, \|h - \theta\|) \le \|\nabla G(h)\|$ for all $h \in \mathbb{R}^d$, ensuring that
$\nabla G(\widehat{\theta}_n) \to 0$ implies $\widehat{\theta}_n \to \theta$
(`main.tex`, Appendix A, p. 11, line 534). -/
theorem exists_gradG_coercive_const :
    ∃ c : ℝ, 0 < c ∧ ∀ h : EuclideanSpace ℝ (Fin d), c * min 1 ‖h - M.θ‖ ≤ ‖M.gradG h‖ := by
  have hexists_eig : ∃ lamMin : ℝ, 0 < lamMin ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        lamMin * ‖v‖ ^ 2 ≤ ⟪v, M.expectedOuterΦ.toEuclideanLin v⟫ := by
    by_cases hs : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty
    · have hcont : Continuous
          (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, M.expectedOuterΦ.toEuclideanLin v⟫) :=
        continuous_id.inner
          (Matrix.toEuclideanCLM (𝕜 := ℝ) M.expectedOuterΦ).continuous
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hs hcont.continuousOn
      rw [mem_sphere_zero_iff_norm] at hv₀_mem
      have hv₀_ne : v₀.ofLp ≠ 0 := fun h0 ↦ by
        have : v₀ = 0 := WithLp.ofLp_injective 2 h0
        simp [this] at hv₀_mem
      have hpos := M.expectedOuterΦ_posDef.re_dotProduct_pos hv₀_ne
      simp only [expectedOuterΦ_def, RCLike.re_to_real, star_trivial] at hpos
      let lamMin := ⟪v₀, M.expectedOuterΦ.toEuclideanLin v₀⟫
      have hlam_pos : 0 < lamMin := by
        dsimp only [lamMin]; rw [expectedOuterΦ_def]
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hpos
      refine ⟨lamMin, hlam_pos, fun v ↦ ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
        have hu_mem : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)), inv_mul_cancel₀ hnv]
        have hmin := hv₀_min hu_mem
        rw [Set.mem_ofPred_eq] at hmin
        simp only [real_inner_smul_left, map_smul, real_inner_smul_right] at hmin
        have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
        have hmul : lamMin * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪v, M.expectedOuterΦ.toEuclideanLin v⟫)) *
            ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hmin hsq_pos.le
        have hsimp : (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪v, M.expectedOuterΦ.toEuclideanLin v⟫)) * ‖v‖ ^ 2 =
            ⟪v, M.expectedOuterΦ.toEuclideanLin v⟫ := by
          field_simp [hnv]
        rwa [hsimp] at hmul
    · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
      have hv0 : v = 0 := by
        by_contra hne
        exact hs ⟨‖v‖⁻¹ • v, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
      simp [hv0]
  obtain ⟨lamMin, hlam_pos, hlam_bound⟩ := hexists_eig
  let c₀ : ℝ := logisticVar ((‖M.θ‖ + 1) * M.d_Φ) * lamMin
  have hc₀_pos : 0 < c₀ := mul_pos (logisticVar_pos _) hlam_pos
  refine ⟨c₀, hc₀_pos, fun h ↦ ?_⟩
  set v : EuclideanSpace ℝ (Fin d) := h - M.θ
  have hlocal : ∀ s : ℝ, 0 ≤ s → s * ‖v‖ ≤ 1 →
      c₀ * ‖v‖ ^ 2 ≤ ⟪v, (M.hessianG (M.θ + s • v)).toEuclideanLin v⟫ := by
    intro s hs0 hsv
    let bilEv := quadFormCLM v v
    have hbil := (bilEv.integral_comp_comm
      (M.integrable_hessianG_integrand (M.θ + s • v))).symm
    have hbil_outer := (bilEv.integral_comp_comm M.integrable_expectedOuterΦ_integrand).symm
    have hpt : ∀ᵐ ω ∂M.μ,
        (logisticVar ((‖M.θ‖ + 1) * M.d_Φ) *
          bilEv (outerSelf (M.Φ 1 ω))) ≤
          bilEv (logisticVar ⟪M.θ + s • v, M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω)) := by
      filter_upwards [M.norm_Φ_le] with ω hω
      simp only [bilEv, quadFormCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      have hsm : (logisticVar ⟪M.θ + s • v, M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω)).toEuclideanLin v =
          logisticVar ⟪M.θ + s • v, M.Φ 1 ω⟫ • (outerSelf (M.Φ 1 ω)).toEuclideanLin v := by
        ext r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hsm, real_inner_smul_right, inner_outerSelf_self]
      have habs_le : |⟪M.θ + s • v, M.Φ 1 ω⟫| ≤ (‖M.θ‖ + 1) * M.d_Φ := by
        rw [inner_add_left, real_inner_smul_left]
        calc |⟪M.θ, M.Φ 1 ω⟫ + s * ⟪v, M.Φ 1 ω⟫|
            ≤ |⟪M.θ, M.Φ 1 ω⟫| + |s * ⟪v, M.Φ 1 ω⟫| := abs_add_le _ _
          _ = |⟪M.θ, M.Φ 1 ω⟫| + s * |⟪v, M.Φ 1 ω⟫| := by rw [abs_mul, abs_of_nonneg hs0]
          _ ≤ ‖M.θ‖ * M.d_Φ + s * (‖v‖ * M.d_Φ) :=
              add_le_add ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left hω (norm_nonneg _)))
                (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left hω (norm_nonneg _))) hs0)
          _ = (‖M.θ‖ + s * ‖v‖) * M.d_Φ := by ring
          _ ≤ (‖M.θ‖ + 1) * M.d_Φ :=
              mul_le_mul_of_nonneg_right (by linarith) M.d_Φ_pos.le
      have hlv_le : logisticVar ((‖M.θ‖ + 1) * M.d_Φ) ≤ logisticVar ⟪M.θ + s • v, M.Φ 1 ω⟫ := by
        rw [← logisticVar_abs ⟪M.θ + s • v, M.Φ 1 ω⟫]
        exact logisticVar_antiOn_nonneg (abs_nonneg _) habs_le
      exact mul_le_mul_of_nonneg_right hlv_le (sq_nonneg _)
    have hint_le : logisticVar ((‖M.θ‖ + 1) * M.d_Φ) *
        ⟪v, M.expectedOuterΦ.toEuclideanLin v⟫ ≤
        ⟪v, (M.hessianG (M.θ + s • v)).toEuclideanLin v⟫ := by
      change logisticVar ((‖M.θ‖ + 1) * M.d_Φ) * bilEv M.expectedOuterΦ ≤
        bilEv (M.hessianG (M.θ + s • v))
      rw [hessianG_def, hbil, expectedOuterΦ_def, hbil_outer, ← integral_const_mul]
      exact integral_mono_ae
        ((bilEv.integrable_comp M.integrable_expectedOuterΦ_integrand).const_mul _)
        (bilEv.integrable_comp (M.integrable_hessianG_integrand (M.θ + s • v))) hpt
    calc c₀ * ‖v‖ ^ 2
        = logisticVar ((‖M.θ‖ + 1) * M.d_Φ) * (lamMin * ‖v‖ ^ 2) := by dsimp only [c₀]; ring
      _ ≤ logisticVar ((‖M.θ‖ + 1) * M.d_Φ) * ⟪v, M.expectedOuterΦ.toEuclideanLin v⟫ :=
          mul_le_mul_of_nonneg_left (hlam_bound v) (logisticVar_nonneg _)
      _ ≤ ⟪v, (M.hessianG (M.θ + s • v)).toEuclideanLin v⟫ := hint_le
  have hgrad_inner : ⟪v, M.gradG h⟫ =
      ∫ s in (0 : ℝ)..1, ⟪v, (M.hessianG (M.θ + s • v)).toEuclideanLin v⟫ := by
    have hdiff := M.gradG_sub_eq_integral M.θ h
    rw [M.gradG_theta_eq_zero, sub_zero] at hdiff
    rw [hdiff]
    let ev := innerSL ℝ v
    have hcont : Continuous
        (fun s : ℝ ↦ (M.hessianG (M.θ + s • v)).toEuclideanLin v) :=
      (continuous_toEuclideanLin_apply v).comp (M.continuous_hessianG_line M.θ h)
    have hlin := ev.intervalIntegral_comp_comm (μ := volume) (hcont.intervalIntegrable 0 1)
    simpa only [ev, innerSL_apply_apply] using hlin.symm
  by_cases hv1 : ‖v‖ ≤ 1
  · rw [min_eq_right hv1]
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hcont : Continuous
          (fun s : ℝ ↦ ⟪v, (M.hessianG (M.θ + s • v)).toEuclideanLin v⟫) :=
        continuous_const.inner
          ((continuous_toEuclideanLin_apply v).comp (M.continuous_hessianG_line M.θ h))
      have hint_ge : c₀ * ‖v‖ ^ 2 ≤ ⟪v, M.gradG h⟫ := by
        rw [hgrad_inner]
        calc c₀ * ‖v‖ ^ 2 = ∫ _ in (0 : ℝ)..1, (c₀ * ‖v‖ ^ 2) := by simp
          _ ≤ ∫ s in (0 : ℝ)..1, ⟪v, (M.hessianG (M.θ + s • v)).toEuclideanLin v⟫ :=
              intervalIntegral.integral_mono_on zero_le_one
                (continuous_const.intervalIntegrable 0 1) (hcont.intervalIntegrable 0 1)
                fun s hs ↦ hlocal s hs.1 (by nlinarith [hs.2, norm_nonneg v])
      have hcs : ⟪v, M.gradG h⟫ ≤ ‖v‖ * ‖M.gradG h‖ := real_inner_le_norm v (M.gradG h)
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      exact le_of_mul_le_mul_left (by nlinarith) hnv
  · push Not at hv1
    rw [min_eq_left hv1.le, mul_one]
    have hnv : 0 < ‖v‖ := zero_lt_one.trans hv1
    let r : ℝ := ‖v‖⁻¹
    have hr0 : 0 ≤ r := inv_nonneg.mpr hnv.le
    have hr1 : r ≤ 1 := (inv_le_one₀ hnv).mpr hv1.le
    have hcont : Continuous
        (fun s : ℝ ↦ ⟪v, (M.hessianG (M.θ + s • v)).toEuclideanLin v⟫) :=
      continuous_const.inner
        ((continuous_toEuclideanLin_apply v).comp (M.continuous_hessianG_line M.θ h))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 r) (hcont.intervalIntegrable r 1)
    have hpart1 : c₀ * ‖v‖ ≤
        ∫ s in (0 : ℝ)..r, ⟪v, (M.hessianG (M.θ + s • v)).toEuclideanLin v⟫ := by
      calc c₀ * ‖v‖ = r * (c₀ * ‖v‖ ^ 2) := by
            dsimp only [r]; field_simp [hnv.ne']
        _ = ∫ _ in (0 : ℝ)..r, (c₀ * ‖v‖ ^ 2) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ ∫ s in (0 : ℝ)..r, ⟪v, (M.hessianG (M.θ + s • v)).toEuclideanLin v⟫ :=
            intervalIntegral.integral_mono_on hr0 (continuous_const.intervalIntegrable 0 r)
              (hcont.intervalIntegrable 0 r) fun s hs ↦
              hlocal s hs.1 (by
                calc s * ‖v‖ ≤ r * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 hnv.le
                  _ = 1 := inv_mul_cancel₀ hnv.ne')
    have hpart2 : 0 ≤
        ∫ s in r..1, ⟪v, (M.hessianG (M.θ + s • v)).toEuclideanLin v⟫ := by
      refine intervalIntegral.integral_nonneg hr1 fun s _ ↦ ?_
      have hq := (M.hessianG_posSemidef (M.θ + s • v)).re_dotProduct_nonneg v.ofLp
      simpa only [RCLike.re_to_real, star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hq
    have hcs : ⟪v, M.gradG h⟫ ≤ ‖v‖ * ‖M.gradG h‖ := real_inner_le_norm v (M.gradG h)
    rw [hgrad_inner, ← hsplit] at hcs
    exact le_of_mul_le_mul_left (by nlinarith) hnv

end LogisticRegressionModel

end Papers.arxiv_2512_01790

end
