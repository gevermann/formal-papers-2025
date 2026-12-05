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

public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import Papers.arxiv_2512_01790.RemainderRates
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Asymptotic Normality of HSNA and Excess-Risk Chi-Squared Limit (Theorem 3.3)

This module formalizes Theorem 3.3 (`\label{hsna_th_clt}`), its Appendix C proof, and the
Section 3 excess-risk limit (Equation (17), p. 6) from Bernard Bercu, Luis Fredes, and Eméric
Gbaguidi, *"An hybrid stochastic Newton algorithm for logistic regression"*
(`arXiv:2512.01790v1`):

1. **Martingale central limit theorem for $\frac{1}{\sqrt{n}} M_n$ (Appendix C, unnumbered
   display, line 927, `\label{hsna_th_clt_eq11}`)**:
   via conditional expectation disintegration for $\mathbb{E}[\varepsilon_{n+1}\varepsilon_{n+1}^T
   \mid \mathcal{F}_n] \to \nabla^2 G(\theta)$ a.s., the Cramér–Wold device, and the
   conditional Lindeberg martingale central limit theorem,
   $\frac{1}{\sqrt{n}} M_n \xrightarrow{\mathcal{L}} \mathcal{N}_d(0, (\nabla^2 G(\theta))^{-1})$.
2. **Theorem 3.3 (`hsna_th_clt`, `\label{hsna_th_clt_res1}`, Equation (16))**:
   for $\alpha \ge 0$, $\beta > 0$, and $\alpha + \beta = 1$,
   $$\sqrt{n}(\widehat{\theta}_n - \theta) \xrightarrow{\mathcal{L}}
   \mathcal{N}_d\big(0, (\nabla^2 G(\theta))^{-1}\big).$$
3. **Excess-risk asymptotic chi-squared limit (`hsna_excess_risk_clt`, Section 3,
   Equation (17), p. 6)**:
   $$n\big(G(\widehat{\theta}_n) - G(\theta)\big) \xrightarrow{\mathcal{L}} \frac{1}{2}\chi^2(d).$$
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

/-! ### 1. Conditional Covariance Limit and Martingale CLT for $\frac{1}{\sqrt{n}} M_n$ -/

section MartingaleCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)

private lemma symm_avgSInv (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    (avgSInv M α β θ₀ n ω)ᵀ = avgSInv M α β θ₀ n ω := by
  have hS_symm : ∀ m : ℕ, (matS M α β θ₀ m ω)ᵀ = matS M α β θ₀ m ω := fun m ↦ by
    induction m with
    | zero => simp [matS_zero]
    | succ k ih =>
      rw [matS_succ, Matrix.transpose_add, Matrix.transpose_smul, ih]
      congr 1
      ext i j
      simp [outerSelf_def, Matrix.vecMulVec_apply]
  have hInv_symm : (matSInv M α β θ₀ n ω)ᵀ = matSInv M α β θ₀ n ω := by
    induction n with
    | zero => simp [matSInv_zero]
    | succ k ih =>
      simp only [matSInv_succ, shermanMorrisonInv_def, shermanMorrisonGain_def,
        Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul]
      have ho : (outerSelf (M.Φ (k + 1) ω))ᵀ = outerSelf (M.Φ (k + 1) ω) := by
        ext i j; simp [outerSelf_def, Matrix.vecMulVec_apply]; ring
      rw [ho, ih, Matrix.mul_assoc]
  simp only [avgSInv_def, Matrix.transpose_smul, hInv_symm]

/-- Conditional covariance matrix entry of $(\pi(\langle h, \Phi_1\rangle) - Y_1)\Phi_1$ at
$h \in \mathbb{R}^d$ for coordinates $s, t \in \mathrm{Fin}\, d$. -/
def epsCondCovKernel (h : EuclideanSpace ℝ (Fin d)) (s t : Fin d) : ℝ :=
  ∫ ω, ((Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp s - (M.gradG h).ofLp s) *
    ((Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp t - (M.gradG h).ofLp t) ∂M.μ

lemma epsCondCovKernel_theta_eq (s t : Fin d) :
    epsCondCovKernel M M.θ s t = M.hessianG M.θ s t := by
  dsimp only [epsCondCovKernel]
  rw [M.gradG_theta_eq_zero, ← M.sigmaMatrix_eq_hessianG_theta]
  rw [LogisticRegressionModel.sigmaMatrix_def]
  let matEv : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun A ↦ A s t
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := (continuous_apply t : Continuous fun r : Fin d → ℝ ↦ r t).comp
        (continuous_apply s : Continuous fun A : Fin d → Fin d → ℝ ↦ A s) }
  have hint_mat : Integrable
      (fun ω ↦ (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω) ^ 2 • outerSelf (M.Φ 1 ω)) M.μ := by
    refine Integrable.of_bound ?_ (4 * M.d_Φ ^ 2) ?_
    · have hp : StronglyMeasurable (fun ω ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) :=
        (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
          (stronglyMeasurable_const.inner (M.stronglyMeasurable_Φ_ambient 0))
      have hcont_o : Continuous
          (outerSelf : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
        continuous_matrix fun r c ↦
          ((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).mul
            ((continuous_apply c).comp (PiLp.continuous_ofLp 2 _))
      exact (((hp.sub (M.stronglyMeasurable_Y_ambient 0)).pow 2).smul
        (hcont_o.comp_stronglyMeasurable (M.stronglyMeasurable_Φ_ambient 0))).aestronglyMeasurable
    · filter_upwards [M.norm_Φ_le] with ω hφ
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hy := M.Y_mem_Icc 0 ω
      have h1 : |Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [Real.sigmoid_pos ⟪M.θ, M.Φ 1 ω⟫,
          Real.sigmoid_lt_one ⟪M.θ, M.Φ 1 ω⟫, hy.1, hy.2]
      have hsq : (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω) ^ 2 ≤ 4 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω)]
      exact mul_le_mul hsq
        ((norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hφ 2))
        (norm_nonneg _) zero_le_four
  have hcomm :
      (∫ ω, (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω) ^ 2 • outerSelf (M.Φ 1 ω) ∂M.μ) s t =
        ∫ ω, ((Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω) ^ 2 • outerSelf (M.Φ 1 ω)) s t ∂M.μ :=
    (matEv.integral_comp_comm hint_mat).symm
  rw [hcomm]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [Matrix.smul_apply, outerSelf_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply,
    sub_zero]
  ring

private lemma abs_epsCondCovIntegrand_le (h : EuclideanSpace ℝ (Fin d)) (s t : Fin d) {ω : Ω}
    (hφ : ‖M.Φ 1 ω‖ ≤ M.d_Φ) :
    |((Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp s - (M.gradG h).ofLp s) *
      ((Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp t - (M.gradG h).ofLp t)| ≤
      16 * M.d_Φ ^ 2 := by
  rw [abs_mul]
  have hy := M.Y_mem_Icc 0 ω
  have h1 : |Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.sigmoid_pos ⟪h, M.Φ 1 ω⟫,
      Real.sigmoid_lt_one ⟪h, M.Φ 1 ω⟫, hy.1, hy.2]
  have hfs : |(M.Φ 1 ω).ofLp s| ≤ M.d_Φ := (PiLp.norm_apply_le (M.Φ 1 ω) s).trans hφ
  have hft : |(M.Φ 1 ω).ofLp t| ≤ M.d_Φ := (PiLp.norm_apply_le (M.Φ 1 ω) t).trans hφ
  have hgs : |(M.gradG h).ofLp s| ≤ 2 * M.d_Φ :=
    (PiLp.norm_apply_le (M.gradG h) s).trans (M.norm_gradG_le h)
  have hgt : |(M.gradG h).ofLp t| ≤ 2 * M.d_Φ :=
    (PiLp.norm_apply_le (M.gradG h) t).trans (M.norm_gradG_le h)
  have hb_s : |(Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp s - (M.gradG h).ofLp s| ≤
      4 * M.d_Φ := by
    calc |(Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp s - (M.gradG h).ofLp s|
        ≤ |(Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp s| + |(M.gradG h).ofLp s| :=
          abs_sub _ _
      _ = |Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω| * |(M.Φ 1 ω).ofLp s| + |(M.gradG h).ofLp s| :=
          by rw [abs_mul]
      _ ≤ 2 * M.d_Φ + 2 * M.d_Φ := add_le_add (mul_le_mul h1 hfs (abs_nonneg _) zero_le_two) hgs
      _ = 4 * M.d_Φ := by ring
  have hb_t : |(Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp t - (M.gradG h).ofLp t| ≤
      4 * M.d_Φ := by
    calc |(Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp t - (M.gradG h).ofLp t|
        ≤ |(Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp t| + |(M.gradG h).ofLp t| :=
          abs_sub _ _
      _ = |Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω| * |(M.Φ 1 ω).ofLp t| + |(M.gradG h).ofLp t| :=
          by rw [abs_mul]
      _ ≤ 2 * M.d_Φ + 2 * M.d_Φ := add_le_add (mul_le_mul h1 hft (abs_nonneg _) zero_le_two) hgt
      _ = 4 * M.d_Φ := by ring
  calc |(Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp s - (M.gradG h).ofLp s| *
        |(Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp t - (M.gradG h).ofLp t|
      ≤ (4 * M.d_Φ) * (4 * M.d_Φ) :=
        mul_le_mul hb_s hb_t (abs_nonneg _) (mul_nonneg (by norm_num) M.d_Φ_pos.le)
    _ = 16 * M.d_Φ ^ 2 := by ring

lemma continuous_epsCondCovKernel (s t : Fin d) :
    Continuous (fun h ↦ epsCondCovKernel M h s t) := by
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ 16 * M.d_Φ ^ 2) ?_ ?_
    (integrable_const _) ?_
  · intro h
    have hp : StronglyMeasurable (fun ω ↦ Real.sigmoid ⟪h, M.Φ 1 ω⟫) :=
      (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
        (stronglyMeasurable_const.inner (M.stronglyMeasurable_Φ_ambient 0))
    have hΦs : StronglyMeasurable (fun ω ↦ (M.Φ 1 ω).ofLp s) :=
      ((continuous_apply s).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
        (M.stronglyMeasurable_Φ_ambient 0)
    have hΦt : StronglyMeasurable (fun ω ↦ (M.Φ 1 ω).ofLp t) :=
      ((continuous_apply t).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
        (M.stronglyMeasurable_Φ_ambient 0)
    exact (((hp.sub (M.stronglyMeasurable_Y_ambient 0)).mul hΦs).sub stronglyMeasurable_const).mul
      (((hp.sub (M.stronglyMeasurable_Y_ambient 0)).mul hΦt).sub stronglyMeasurable_const)
      |>.aestronglyMeasurable
  · intro h
    filter_upwards [M.norm_Φ_le] with ω hφ
    rw [Real.norm_eq_abs]
    exact abs_epsCondCovIntegrand_le M h s t hφ
  · refine .of_forall fun ω ↦ ?_
    have hp : Continuous (fun h : EuclideanSpace ℝ (Fin d) ↦ Real.sigmoid ⟪h, M.Φ 1 ω⟫) :=
      (by fun_prop : Continuous Real.sigmoid).comp (continuous_id.inner continuous_const)
    have hg : Continuous (fun h : EuclideanSpace ℝ (Fin d) ↦ (M.gradG h).ofLp s) :=
      ((continuous_apply s).comp (PiLp.continuous_ofLp 2 _)).comp M.continuous_gradG
    have hgt : Continuous (fun h : EuclideanSpace ℝ (Fin d) ↦ (M.gradG h).ofLp t) :=
      ((continuous_apply t).comp (PiLp.continuous_ofLp 2 _)).comp M.continuous_gradG
    exact (((hp.sub continuous_const).mul continuous_const).sub hg).mul
      (((hp.sub continuous_const).mul continuous_const).sub hgt)

lemma abs_epsCondCovKernel_le (h : EuclideanSpace ℝ (Fin d)) (s t : Fin d) :
    |epsCondCovKernel M h s t| ≤ 16 * M.d_Φ ^ 2 := by
  dsimp only [epsCondCovKernel]
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ ω, |((Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp s - (M.gradG h).ofLp s) *
          ((Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) * (M.Φ 1 ω).ofLp t - (M.gradG h).ofLp t)|
        ∂M.μ
      ≤ ∫ _ : Ω, 16 * M.d_Φ ^ 2 ∂M.μ :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const _)
          (by filter_upwards [M.norm_Φ_le] with ω hφ; exact abs_epsCondCovIntegrand_le M h s t hφ)
    _ = 16 * M.d_Φ ^ 2 := by simp [integral_const]

lemma condExp_martingaleEps_mul_ae_eq (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (j : ℕ) (s t : Fin d) :
    M.μ[fun ω ↦ (martingaleEps M α β θ₀ j ω).ofLp s * (martingaleEps M α β θ₀ j ω).ofLp t |
      M.ℱ j] =ᵐ[M.μ] fun ω ↦ epsCondCovKernel M (thetaHat M α β θ₀ j ω) s t := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
    fun a φ y ↦
      ((Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)) *
        (if ‖φ‖ ≤ M.d_Φ then φ.ofLp s else 0) - (M.gradG a).ofLp s) *
      ((Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)) *
        (if ‖φ‖ ≤ M.d_Φ then φ.ofLp t else 0) - (M.gradG a).ofLp t)
  have hF_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦ F p.1 p.2.1 p.2.2) := by
    have h1 : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          Real.sigmoid ⟪p.1, p.2.1⟫ - max (-1) (min 1 p.2.2)) :=
      ((by fun_prop : Continuous Real.sigmoid).measurable.comp
        (continuous_fst.inner (continuous_fst.comp continuous_snd)).measurable).sub
        ((measurable_const :
            Measurable fun _ : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
              (-1 : ℝ)).max
          ((measurable_const :
              Measurable fun _ : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
                (1 : ℝ)).min (measurable_snd.comp measurable_snd)))
    have h2 : ∀ r : Fin d, Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          if ‖p.2.1‖ ≤ M.d_Φ then p.2.1.ofLp r else 0) := fun r ↦
      Measurable.ite (measurableSet_le
        (continuous_norm.comp (continuous_fst.comp continuous_snd)).measurable measurable_const)
        ((measurable_pi_apply r).comp
          (((PiLp.continuous_ofLp 2 _).measurable).comp (measurable_fst.comp measurable_snd)))
        measurable_const
    have h3 : ∀ r : Fin d, Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          (M.gradG p.1).ofLp r) := fun r ↦
      (((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).comp
        M.continuous_gradG).measurable.comp measurable_fst
    exact ((h1.mul (h2 s)).sub (h3 s)).mul ((h1.mul (h2 t)).sub (h3 t))
  have hF_bdd : ∀ a φ y, ‖F a φ y‖ ≤ 16 * M.d_Φ ^ 2 := fun a φ y ↦ by
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)| ≤ 2 := by
      rw [abs_le]
      constructor
      · linarith [Real.sigmoid_pos ⟪a, φ⟫,
          max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left (1 : ℝ) y)]
      · linarith [Real.sigmoid_lt_one ⟪a, φ⟫, le_max_left (-1 : ℝ) (min 1 y)]
    have h2 : ∀ r : Fin d, |if ‖φ‖ ≤ M.d_Φ then φ.ofLp r else 0| ≤ M.d_Φ := fun r ↦ by
      split_ifs with hφ
      · exact ((PiLp.norm_apply_le φ r).trans hφ)
      · simp [M.d_Φ_pos.le]
    have h3 : ∀ r : Fin d, |(M.gradG a).ofLp r| ≤ 2 * M.d_Φ := fun r ↦
      (PiLp.norm_apply_le (M.gradG a) r).trans (M.norm_gradG_le a)
    have hb : ∀ r : Fin d,
        |(Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)) *
          (if ‖φ‖ ≤ M.d_Φ then φ.ofLp r else 0) - (M.gradG a).ofLp r| ≤ 4 * M.d_Φ := fun r ↦ by
      calc |(Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)) *
              (if ‖φ‖ ≤ M.d_Φ then φ.ofLp r else 0) - (M.gradG a).ofLp r|
          ≤ |(Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)) *
              (if ‖φ‖ ≤ M.d_Φ then φ.ofLp r else 0)| + |(M.gradG a).ofLp r| := abs_sub _ _
        _ = |Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)| *
              |if ‖φ‖ ≤ M.d_Φ then φ.ofLp r else 0| + |(M.gradG a).ofLp r| := by rw [abs_mul]
        _ ≤ 2 * M.d_Φ + 2 * M.d_Φ := add_le_add (mul_le_mul h1 (h2 r) (abs_nonneg _) zero_le_two)
              (h3 r)
        _ = 4 * M.d_Φ := by ring
    calc _ ≤ (4 * M.d_Φ) * (4 * M.d_Φ) :=
          mul_le_mul (hb s) (hb t) (abs_nonneg _) (mul_nonneg (by norm_num) M.d_Φ_pos.le)
      _ = 16 * M.d_Φ ^ 2 := by ring
  have hclip : ∀ (m : ℕ) (a : EuclideanSpace ℝ (Fin d)), ∀ᵐ ω ∂M.μ,
      F a (M.Φ (m + 1) ω) (M.Y (m + 1) ω) =
        ((Real.sigmoid ⟪a, M.Φ (m + 1) ω⟫ - M.Y (m + 1) ω) * (M.Φ (m + 1) ω).ofLp s -
          (M.gradG a).ofLp s) *
        ((Real.sigmoid ⟪a, M.Φ (m + 1) ω⟫ - M.Y (m + 1) ω) * (M.Φ (m + 1) ω).ofLp t -
          (M.gradG a).ofLp t) := by
    intro m a
    filter_upwards [M.norm_Φ_le_at m] with ω hφ
    have hy := M.Y_mem_Icc m ω
    have hmy : max (-1 : ℝ) (min 1 (M.Y (m + 1) ω)) = M.Y (m + 1) ω := by
      rw [min_eq_right hy.2, max_eq_right (by linarith [hy.1])]
    simp [F, hmy, hφ]
  have hce := M.condExp_comp_indep_ae_eq j
    ((stronglyAdapted_iterates M θ₀ α β).1 j).measurable hF_meas hF_bdd
  have hclip_j : (fun ω ↦ (martingaleEps M α β θ₀ j ω).ofLp s *
      (martingaleEps M α β θ₀ j ω).ofLp t) =ᵐ[M.μ]
      fun ω ↦ F (thetaHat M α β θ₀ j ω) (M.Φ (j + 1) ω) (M.Y (j + 1) ω) := by
    filter_upwards [M.norm_Φ_le_at j] with ω hφ
    have hy := M.Y_mem_Icc j ω
    have hmy : max (-1 : ℝ) (min 1 (M.Y (j + 1) ω)) = M.Y (j + 1) ω := by
      rw [min_eq_right hy.2, max_eq_right (by linarith [hy.1])]
    simp [F, hmy, hφ, martingaleEps_def, stochGradZ_def]
  have hlhs : M.μ[fun ω ↦ (martingaleEps M α β θ₀ j ω).ofLp s *
      (martingaleEps M α β θ₀ j ω).ofLp t | M.ℱ j] =ᵐ[M.μ]
      M.μ[fun ω ↦ F (thetaHat M α β θ₀ j ω) (M.Φ (j + 1) ω) (M.Y (j + 1) ω) | M.ℱ j] :=
    condExp_congr_ae hclip_j
  filter_upwards [hlhs, hce] with ω h1 hω
  rw [h1, hω]
  dsimp only [epsCondCovKernel]
  exact integral_congr_ae (hclip 0 (thetaHat M α β θ₀ j ω))

private lemma stronglyMeasurable_martingaleM_aux {α β : ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    StronglyMeasurable (martingaleM M α β θ₀ n) := by
  have hM_eq : martingaleM M α β θ₀ n = fun ω ↦
      ∑ k ∈ Finset.range n,
        (avgSInv M α β θ₀ k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω) := by
    funext ω; rw [martingaleM_def]
  rw [hM_eq]
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_
  have hS_sm : StronglyMeasurable (avgSInv M α β θ₀ k) := by
    have hS_eq : avgSInv M α β θ₀ k = fun ω ↦ (k : ℝ) • matSInv M α β θ₀ k ω := by
      funext ω; rw [avgSInv_def]
    rw [hS_eq]
    exact (((stronglyAdapted_iterates M θ₀ α β).2.2.1 k).mono (M.ℱ.le k)).const_smul (k : ℝ)
  have heps_sm : StronglyMeasurable (martingaleEps M α β θ₀ k) := by
    have heps_eq : martingaleEps M α β θ₀ k = fun ω ↦
        stochGradZ M α β θ₀ k ω - M.gradG (thetaHat M α β θ₀ k ω) := by
      funext ω; rw [martingaleEps_def]
    rw [heps_eq]
    have hp : StronglyMeasurable
        (fun ω ↦ Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫) :=
      (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
        ((((stronglyAdapted_iterates M θ₀ α β).1 k).mono (M.ℱ.le k)).inner
          (M.stronglyMeasurable_Φ_ambient k))
    exact ((hp.sub (M.stronglyMeasurable_Y_ambient k)).smul
      (M.stronglyMeasurable_Φ_ambient k)).sub
      (M.continuous_gradG.comp_stronglyMeasurable
        (((stronglyAdapted_iterates M θ₀ α β).1 k).mono (M.ℱ.le k)))
  have heq : (fun ω ↦ (avgSInv M α β θ₀ k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)) =
      fun ω ↦ ∑ i : Fin d, (∑ j : Fin d, avgSInv M α β θ₀ k ω i j *
        (martingaleEps M α β θ₀ k ω).ofLp j) • EuclideanSpace.single i (1 : ℝ) := by
    ext ω i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply]
  suffices hfin : ∀ S : Finset (Fin d),
      StronglyMeasurable fun ω ↦ ∑ i ∈ S,
        (∑ j : Fin d, avgSInv M α β θ₀ k ω i j * (martingaleEps M α β θ₀ k ω).ofLp j) •
          EuclideanSpace.single i (1 : ℝ) by
    simpa [heq] using hfin Finset.univ
  intro S
  classical
  induction S using Finset.induction_on with
  | empty => simp [stronglyMeasurable_const]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    refine StronglyMeasurable.add ?_ ih
    have hcoeff : StronglyMeasurable fun ω ↦
        ∑ j : Fin d, avgSInv M α β θ₀ k ω i j * (martingaleEps M α β θ₀ k ω).ofLp j := by
      suffices hcoeff_s : ∀ T : Finset (Fin d), StronglyMeasurable fun ω ↦
          ∑ j ∈ T, avgSInv M α β θ₀ k ω i j * (martingaleEps M α β θ₀ k ω).ofLp j from
        hcoeff_s Finset.univ
      intro T
      induction T using Finset.induction_on with
      | empty => simp [stronglyMeasurable_const]
      | @insert j T hj ihT =>
        simp only [Finset.sum_insert hj]
        have hS_ij : StronglyMeasurable (fun ω ↦ avgSInv M α β θ₀ k ω i j) :=
          ((continuous_apply j : Continuous fun r : Fin d → ℝ ↦ r j).comp
            (continuous_apply i :
              Continuous fun A : Fin d → Fin d → ℝ ↦ A i)).comp_stronglyMeasurable
            (hS_sm : StronglyMeasurable (fun ω ↦ (avgSInv M α β θ₀ k ω : Fin d → Fin d → ℝ)))
        have he_j : StronglyMeasurable (fun ω ↦ (martingaleEps M α β θ₀ k ω).ofLp j) :=
          ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable heps_sm
        exact (hS_ij.mul he_j).add ihT
    exact hcoeff.smul
      (stronglyMeasurable_const : StronglyMeasurable fun _ : Ω ↦ EuclideanSpace.single i (1 : ℝ))

/-- **Asymptotic normality of the normalized innovation martingale $\frac{1}{\sqrt{n}} M_n$**
(`main.tex`, Appendix C, unnumbered display, line 927,
`\label{hsna_th_clt_eq11}`): when $\alpha \ge 0$, $\beta > 0$, and $\alpha + \beta = 1$,
$$\frac{1}{\sqrt{n}} M_n \xrightarrow{\mathcal{L}}
\mathcal{N}_d\big(0, (\nabla^2 G(\theta))^{-1}\big).$$ -/
theorem tendstoInDistribution_inv_sqrt_smul_martingaleM {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hab1 : α + β = 1) (θ₀ : EuclideanSpace ℝ (Fin d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (multivariateGaussian 0 (M.hessianG M.θ)⁻¹) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ • martingaleM M α β θ₀ n ω)
      atTop Z (fun _ ↦ M.μ) P' := by
  have hH_pd := M.hessianG_θ_posDef
  have hS_pd : (M.hessianG M.θ)⁻¹.PosDef := hH_pd.inv
  have hX_meas : ∀ n : ℕ,
      AEMeasurable (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ • martingaleM M α β θ₀ n ω) M.μ := fun n ↦
    ((stronglyMeasurable_martingaleM_aux M θ₀ n).const_smul (Real.sqrt (n : ℝ))⁻¹).aemeasurable
  rw [tendstoInDistribution_multivariateGaussian_iff hS_pd.posSemidef hX_meas hZ]
  intro u
  rw [inner_zero_left]
  let v : ℝ≥0 := ⟨u.ofLp ⬝ᵥ (M.hessianG M.θ)⁻¹.mulVec u.ofLp,
    hS_pd.posSemidef.dotProduct_mulVec_nonneg u.ofLp⟩
  let ξ : ℕ → ℕ → Ω → ℝ := fun n j ω ↦
    if n = 0 then 0 else
      (Real.sqrt (n : ℝ))⁻¹ *
        ⟪(avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω), u⟫
  have hSInv_sm : ∀ j : ℕ, StronglyMeasurable[M.ℱ j] (avgSInv M α β θ₀ j) := fun j ↦ by
    have hS_eq : avgSInv M α β θ₀ j = fun ω ↦ (j : ℝ) • matSInv M α β θ₀ j ω := by
      funext ω; rw [avgSInv_def]
    rw [hS_eq]
    exact ((stronglyAdapted_iterates M θ₀ α β).2.2.1 j).const_smul (j : ℝ)
  have hSInv_bdd : ∀ j ω, ‖avgSInv M α β θ₀ j ω‖ ≤ (j : ℝ) := fun j ω ↦ by
    rw [avgSInv_def]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg j)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg j)
      (norm_matSInv_le_one M θ₀ hα hβ.le j ω)
  have hξ_step_sm : ∀ n j : ℕ, StronglyMeasurable[M.ℱ (j + 1)] (ξ n j) := fun n j ↦ by
    dsimp only [ξ]
    split_ifs
    · exact stronglyMeasurable_const
    · have hS_fin : StronglyMeasurable[M.ℱ (j + 1)]
          (fun ω ↦ (avgSInv M α β θ₀ j ω : Fin d → Fin d → ℝ)) :=
        (hSInv_sm j).mono (M.ℱ.mono (Nat.le_succ j))
      have heps_sm : StronglyMeasurable[M.ℱ (j + 1)] (martingaleEps M α β θ₀ j) := by
        have heps_eq : martingaleEps M α β θ₀ j = fun ω ↦
            stochGradZ M α β θ₀ j ω - M.gradG (thetaHat M α β θ₀ j ω) := by
          funext ω; rw [martingaleEps_def]
        rw [heps_eq]
        have hp : StronglyMeasurable[M.ℱ (j + 1)]
            (fun ω ↦ Real.sigmoid ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫) :=
          (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
            ((((stronglyAdapted_iterates M θ₀ α β).1 j).mono (M.ℱ.mono (Nat.le_succ j))).inner
              (M.stronglyMeasurable_Φ j))
        exact ((hp.sub (M.stronglyMeasurable_Y j)).smul (M.stronglyMeasurable_Φ j)).sub
          ((M.continuous_gradG.comp_stronglyMeasurable
            ((stronglyAdapted_iterates M θ₀ α β).1 j)).mono (M.ℱ.mono (Nat.le_succ j)))
      have hinn_eq :
          (fun ω ↦ ⟪(avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω), u⟫) =
            fun ω ↦ ∑ r : Fin d, ∑ s : Fin d,
              (avgSInv M α β θ₀ j ω r s * (martingaleEps M α β θ₀ j ω).ofLp s) * u.ofLp r := by
        ext ω
        simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      have heq_goal :
          (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ *
            ⟪(avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω), u⟫) =
          fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ r : Fin d, ∑ s : Fin d,
            (avgSInv M α β θ₀ j ω r s * (martingaleEps M α β θ₀ j ω).ofLp s) * u.ofLp r := by
        funext ω; exact congrArg ((Real.sqrt (n : ℝ))⁻¹ * ·) (congrFun hinn_eq ω)
      change StronglyMeasurable[M.ℱ (j + 1)]
        (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ *
          ⟪(avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω), u⟫)
      rw [heq_goal]
      refine stronglyMeasurable_const.mul
        (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun r _ ↦
          Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun s _ ↦ ?_)
      have hS_rs : StronglyMeasurable[M.ℱ (j + 1)] (fun ω ↦ avgSInv M α β θ₀ j ω r s) :=
        ((continuous_apply s : Continuous fun row : Fin d → ℝ ↦ row s).comp
          (continuous_apply r : Continuous fun A : Fin d → Fin d → ℝ ↦ A r)).comp_stronglyMeasurable
          hS_fin
      have he_s : StronglyMeasurable[M.ℱ (j + 1)] (fun ω ↦ (martingaleEps M α β θ₀ j ω).ofLp s) :=
        ((continuous_apply s).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable heps_sm
      exact (hS_rs.mul he_s).mul stronglyMeasurable_const
  have hξ_bdd : ∀ n j : ℕ, ∀ᵐ ω ∂M.μ, |ξ n j ω| ≤ 4 * (j : ℝ) * M.d_Φ * ‖u‖ := fun n j ↦ by
    filter_upwards [M.norm_Φ_le_at j] with ω hφ
    dsimp only [ξ]
    split_ifs
    · rw [abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg j)) M.d_Φ_pos.le)
        (norm_nonneg u)
    · have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ‹n ≠ 0›)
      have hinv_le : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hsqrt_ge)
      have hop : ‖(avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)‖ ≤
          ‖avgSInv M α β θ₀ j ω‖ * ‖martingaleEps M α β θ₀ j ω‖ := by
        change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (avgSInv M α β θ₀ j ω)
          (martingaleEps M α β θ₀ j ω)‖ ≤ _
        exact ContinuousLinearMap.le_opNorm _ _
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hcs : |⟪(avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω), u⟫| ≤
          4 * (j : ℝ) * M.d_Φ * ‖u‖ := by
        calc |⟪(avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω), u⟫|
            ≤ ‖(avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)‖ * ‖u‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ((j : ℝ) * (4 * M.d_Φ)) * ‖u‖ :=
              mul_le_mul_of_nonneg_right
                (hop.trans (mul_le_mul (hSInv_bdd j ω) (norm_martingaleEps_le M α β θ₀ j ω hφ)
                  (norm_nonneg _) (Nat.cast_nonneg j))) (norm_nonneg u)
          _ = 4 * (j : ℝ) * M.d_Φ * ‖u‖ := by ring
      exact (mul_le_of_le_one_left (abs_nonneg _) hinv_le).trans hcs
  have hξ_mda : IsMartingaleDiffArray ξ (fun _ ↦ M.ℱ) id (fun _ ↦ M.μ) :=
    isMartingaleDiffArray_iff.mpr fun n j _ ↦ by
      have hmem : MemLp (ξ n j) 2 M.μ := by
        refine (memLp_two_iff_integrable_sq
          ((hξ_step_sm n j).mono (M.ℱ.le (j + 1))).aestronglyMeasurable).mpr ?_
        refine Integrable.of_bound
          ((((hξ_step_sm n j).mono (M.ℱ.le (j + 1))).pow 2).aestronglyMeasurable)
          ((4 * (j : ℝ) * M.d_Φ * ‖u‖) ^ 2) ?_
        filter_upwards [hξ_bdd n j] with ω hω_bdd
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hω_bdd 2
      refine ⟨hξ_step_sm n j, hmem, hmem.integrable one_le_two, ?_⟩
      dsimp only [ξ]
      split_ifs with hn
      · exact Filter.EventuallyEq.of_eq condExp_zero
      · let w : Fin d → Ω → ℝ := fun s ω ↦ ∑ r : Fin d, u.ofLp r * avgSInv M α β θ₀ j ω r s
        have hw_sm : ∀ s : Fin d, StronglyMeasurable[M.ℱ j] (w s) := fun s ↦
          Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦
            stronglyMeasurable_const.mul
              (((continuous_apply s : Continuous fun row : Fin d → ℝ ↦ row s).comp
                (continuous_apply r :
                  Continuous fun A : Fin d → Fin d → ℝ ↦ A r)).comp_stronglyMeasurable
                (hSInv_sm j : StronglyMeasurable[M.ℱ j]
                  (fun ω ↦ (avgSInv M α β θ₀ j ω : Fin d → Fin d → ℝ))))
        have hw_bdd : ∀ s ω, |w s ω| ≤ ‖u‖ * (d : ℝ) * (j : ℝ) := fun s ω ↦ by
          dsimp only [w]
          calc |∑ r : Fin d, u.ofLp r * avgSInv M α β θ₀ j ω r s|
              ≤ ∑ r : Fin d, |u.ofLp r * avgSInv M α β θ₀ j ω r s| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : Fin d, ‖u‖ * (j : ℝ) := Finset.sum_le_sum fun r _ ↦ by
                rw [abs_mul]
                exact mul_le_mul (PiLp.norm_apply_le u r)
                  ((abs_matrix_apply_le_opNorm (avgSInv M α β θ₀ j ω) r s).trans (hSInv_bdd j ω))
                  (abs_nonneg _) (norm_nonneg u)
            _ = ‖u‖ * (d : ℝ) * (j : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        have he_int : ∀ s : Fin d,
            Integrable (fun ω ↦ (martingaleEps M α β θ₀ j ω).ofLp s) M.μ := fun s ↦ by
          have heps_sm : StronglyMeasurable[M.ℱ (j + 1)] (martingaleEps M α β θ₀ j) := by
            have heps_eq : martingaleEps M α β θ₀ j = fun ω ↦
                stochGradZ M α β θ₀ j ω - M.gradG (thetaHat M α β θ₀ j ω) := by
              funext ω; rw [martingaleEps_def]
            rw [heps_eq]
            have hp : StronglyMeasurable[M.ℱ (j + 1)]
                (fun ω ↦ Real.sigmoid ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫) :=
              (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
                ((((stronglyAdapted_iterates M θ₀ α β).1 j).mono (M.ℱ.mono (Nat.le_succ j))).inner
                  (M.stronglyMeasurable_Φ j))
            exact ((hp.sub (M.stronglyMeasurable_Y j)).smul (M.stronglyMeasurable_Φ j)).sub
              ((M.continuous_gradG.comp_stronglyMeasurable
                ((stronglyAdapted_iterates M θ₀ α β).1 j)).mono (M.ℱ.mono (Nat.le_succ j)))
          refine Integrable.of_bound
            (((continuous_apply s).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
              (heps_sm.mono (M.ℱ.le (j + 1)))).aestronglyMeasurable
            (4 * M.d_Φ) ?_
          filter_upwards [M.norm_Φ_le_at j] with ω hφ
          exact (PiLp.norm_apply_le (martingaleEps M α β θ₀ j ω) s).trans
            (norm_martingaleEps_le M α β θ₀ j ω hφ)
        have heq_fn : (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ *
            ⟪(avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω), u⟫) =
            (Real.sqrt (n : ℝ))⁻¹ • ∑ s : Fin d,
              fun ω ↦ w s ω * (martingaleEps M α β θ₀ j ω).ofLp s := by
          ext ω
          simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, w, PiLp.inner_apply,
            Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            RCLike.inner_apply, conj_trivial]
          congr 1
          have h1 : (∑ x : Fin d, u.ofLp x *
              ∑ x_1 : Fin d, avgSInv M α β θ₀ j ω x x_1 *
                (martingaleEps M α β θ₀ j ω).ofLp x_1) =
              ∑ x : Fin d, ∑ x_1 : Fin d,
                u.ofLp x * (avgSInv M α β θ₀ j ω x x_1 *
                  (martingaleEps M α β θ₀ j ω).ofLp x_1) :=
            Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
          have h2 : (∑ s : Fin d, (∑ r : Fin d, u.ofLp r * avgSInv M α β θ₀ j ω r s) *
              (martingaleEps M α β θ₀ j ω).ofLp s) =
              ∑ s : Fin d, ∑ r : Fin d,
                u.ofLp r * (avgSInv M α β θ₀ j ω r s *
                  (martingaleEps M α β θ₀ j ω).ofLp s) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
          rw [h1, h2, Finset.sum_comm]
        rw [heq_fn]
        have hprod_int : ∀ s : Fin d,
            Integrable (fun ω ↦ w s ω * (martingaleEps M α β θ₀ j ω).ofLp s) M.μ := fun s ↦
          (he_int s).bdd_mul ((hw_sm s).mono (M.ℱ.le j)).aestronglyMeasurable
            (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hw_bdd s ω)
        suffices hsum0 : ∀ S : Finset (Fin d),
            Integrable (∑ s ∈ S, fun ω ↦ w s ω * (martingaleEps M α β θ₀ j ω).ofLp s) M.μ ∧
            M.μ[∑ s ∈ S, fun ω ↦ w s ω * (martingaleEps M α β θ₀ j ω).ofLp s | M.ℱ j] =ᵐ[M.μ] 0 by
          filter_upwards [condExp_smul (μ := M.μ) (Real.sqrt (n : ℝ))⁻¹
            (∑ s : Fin d, fun ω ↦ w s ω * (martingaleEps M α β θ₀ j ω).ofLp s) (M.ℱ j),
            (hsum0 Finset.univ).2] with ω hsm h0
          rw [hsm]
          simp [h0]
        intro S
        classical
        induction S using Finset.induction_on with
        | empty =>
          refine ⟨integrable_zero _ _ _, ?_⟩
          simp only [Finset.sum_empty, condExp_zero, EventuallyEq.rfl]
        | @insert a S ha ih =>
          simp only [Finset.sum_insert ha]
          refine ⟨(hprod_int a).add ih.1, ?_⟩
          have hp_ce := condExp_mul_of_stronglyMeasurable_left (hw_sm a) (hprod_int a) (he_int a)
          filter_upwards [condExp_add (hprod_int a) ih.1 (M.ℱ j), hp_ce,
            condExp_martingaleEps_coord_ae_eq M α β θ₀ j a, ih.2] with ω hadd hp hz hih
          change M.μ[(fun ω' ↦ w a ω' * (martingaleEps M α β θ₀ j ω').ofLp a) +
            (∑ s ∈ S, fun ω' ↦ w s ω' * (martingaleEps M α β θ₀ j ω').ofLp s) | M.ℱ j] ω = _
            at hadd
          have hp' : M.μ[fun ω ↦ w a ω * (martingaleEps M α β θ₀ j ω).ofLp a | M.ℱ j] ω =
              w a ω * M.μ[fun ω ↦ (martingaleEps M α β θ₀ j ω).ofLp a | M.ℱ j] ω := hp
          rw [hadd]
          simp only [Pi.add_apply, Pi.zero_apply]
          rw [hp', hz, hih]
          simp
  -- Step 1: Predictable quadratic variation converges to v a.s., hence in probability
  have hvar_step : ∀ n j : ℕ, 1 ≤ n →
      M.μ[fun ω' ↦ ξ n j ω' ^ 2 | M.ℱ j] =ᵐ[M.μ]
        fun ω' ↦ (n : ℝ)⁻¹ * ∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d, ∑ q : Fin d,
          u.ofLp r * avgSInv M α β θ₀ j ω' r s *
            epsCondCovKernel M (thetaHat M α β θ₀ j ω') s t *
            avgSInv M α β θ₀ j ω' t q * u.ofLp q := by
    intro n j hn1
    have hn0 : n ≠ 0 := by omega
    let w : Fin d → Ω → ℝ := fun s ω ↦ ∑ r : Fin d, u.ofLp r * avgSInv M α β θ₀ j ω r s
    have hw_sm : ∀ s : Fin d, StronglyMeasurable[M.ℱ j] (w s) := fun s ↦
      Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦
        stronglyMeasurable_const.mul
          (((continuous_apply s : Continuous fun row : Fin d → ℝ ↦ row s).comp
            (continuous_apply r : Continuous fun A : Fin d → Fin d → ℝ ↦ A r)
          ).comp_stronglyMeasurable
            (hSInv_sm j : StronglyMeasurable[M.ℱ j]
              (fun ω ↦ (avgSInv M α β θ₀ j ω : Fin d → Fin d → ℝ))))
    have hw_bdd : ∀ s ω, |w s ω| ≤ ‖u‖ * (d : ℝ) * (j : ℝ) := fun s ω ↦ by
      dsimp only [w]
      calc |∑ r : Fin d, u.ofLp r * avgSInv M α β θ₀ j ω r s|
          ≤ ∑ r : Fin d, |u.ofLp r * avgSInv M α β θ₀ j ω r s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin d, ‖u‖ * (j : ℝ) := Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (PiLp.norm_apply_le u r)
              ((abs_matrix_apply_le_opNorm (avgSInv M α β θ₀ j ω) r s).trans (hSInv_bdd j ω))
              (abs_nonneg _) (norm_nonneg u)
        _ = ‖u‖ * (d : ℝ) * (j : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have he2_int : ∀ s t : Fin d,
        Integrable (fun ω ↦ (martingaleEps M α β θ₀ j ω).ofLp s *
          (martingaleEps M α β θ₀ j ω).ofLp t) M.μ := fun s t ↦ by
      have heps_sm : StronglyMeasurable[M.ℱ (j + 1)] (martingaleEps M α β θ₀ j) := by
        have heps_eq : martingaleEps M α β θ₀ j = fun ω ↦
            stochGradZ M α β θ₀ j ω - M.gradG (thetaHat M α β θ₀ j ω) := by
          funext ω; rw [martingaleEps_def]
        rw [heps_eq]
        have hp : StronglyMeasurable[M.ℱ (j + 1)]
            (fun ω ↦ Real.sigmoid ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫) :=
          (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
            ((((stronglyAdapted_iterates M θ₀ α β).1 j).mono (M.ℱ.mono (Nat.le_succ j))).inner
              (M.stronglyMeasurable_Φ j))
        exact ((hp.sub (M.stronglyMeasurable_Y j)).smul (M.stronglyMeasurable_Φ j)).sub
          ((M.continuous_gradG.comp_stronglyMeasurable
            ((stronglyAdapted_iterates M θ₀ α β).1 j)).mono (M.ℱ.mono (Nat.le_succ j)))
      have he_s : StronglyMeasurable[M.ℱ (j + 1)] (fun ω ↦ (martingaleEps M α β θ₀ j ω).ofLp s) :=
        ((continuous_apply s).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable heps_sm
      have he_t : StronglyMeasurable[M.ℱ (j + 1)] (fun ω ↦ (martingaleEps M α β θ₀ j ω).ofLp t) :=
        ((continuous_apply t).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable heps_sm
      refine Integrable.of_bound
        ((he_s.mul he_t).mono (M.ℱ.le (j + 1))).aestronglyMeasurable
        (16 * M.d_Φ ^ 2) ?_
      filter_upwards [M.norm_Φ_le_at j] with ω hφ
      rw [Real.norm_eq_abs, abs_mul]
      calc |(martingaleEps M α β θ₀ j ω).ofLp s| * |(martingaleEps M α β θ₀ j ω).ofLp t|
          ≤ (4 * M.d_Φ) * (4 * M.d_Φ) := mul_le_mul
            ((PiLp.norm_apply_le (martingaleEps M α β θ₀ j ω) s).trans
              (norm_martingaleEps_le M α β θ₀ j ω hφ))
            ((PiLp.norm_apply_le (martingaleEps M α β θ₀ j ω) t).trans
              (norm_martingaleEps_le M α β θ₀ j ω hφ))
            (abs_nonneg _) (mul_nonneg (by norm_num) M.d_Φ_pos.le)
        _ = 16 * M.d_Φ ^ 2 := by ring
    have hsq_eq : (fun ω' ↦ ξ n j ω' ^ 2) =
        (n : ℝ)⁻¹ • ∑ p : Fin d × Fin d,
          fun ω' ↦ (w p.1 ω' * w p.2 ω') *
            ((martingaleEps M α β θ₀ j ω').ofLp p.1 * (martingaleEps M α β θ₀ j ω').ofLp p.2) := by
      ext ω'
      dsimp only [ξ]
      rw [ite_eq_right hn0]
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg n), Fintype.sum_prod_type]
      congr 1
      have hlin : ⟪(avgSInv M α β θ₀ j ω').toEuclideanLin (martingaleEps M α β θ₀ j ω'), u⟫ =
          ∑ s : Fin d, w s ω' * (martingaleEps M α β θ₀ j ω').ofLp s := by
        simp only [w, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, RCLike.inner_apply,
          conj_trivial]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hlin, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hsq_eq]
    have hterm_int : ∀ p : Fin d × Fin d,
        Integrable (fun ω' ↦ (w p.1 ω' * w p.2 ω') *
          ((martingaleEps M α β θ₀ j ω').ofLp p.1 *
            (martingaleEps M α β θ₀ j ω').ofLp p.2)) M.μ := fun p ↦
      (he2_int p.1 p.2).bdd_mul (((hw_sm p.1).mul (hw_sm p.2)).mono (M.ℱ.le j)).aestronglyMeasurable
        (.of_forall fun ω' ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hw_bdd p.1 ω') (hw_bdd p.2 ω') (abs_nonneg _) (by positivity))
    suffices hsum_ce : ∀ S : Finset (Fin d × Fin d),
        Integrable (∑ p ∈ S, fun ω' ↦ (w p.1 ω' * w p.2 ω') *
          ((martingaleEps M α β θ₀ j ω').ofLp p.1 *
            (martingaleEps M α β θ₀ j ω').ofLp p.2)) M.μ ∧
        M.μ[∑ p ∈ S, fun ω' ↦ (w p.1 ω' * w p.2 ω') *
          ((martingaleEps M α β θ₀ j ω').ofLp p.1 *
            (martingaleEps M α β θ₀ j ω').ofLp p.2) | M.ℱ j] =ᵐ[M.μ]
          fun ω' ↦ ∑ p ∈ S, (w p.1 ω' * w p.2 ω') *
            epsCondCovKernel M (thetaHat M α β θ₀ j ω') p.1 p.2 by
      filter_upwards [condExp_smul (μ := M.μ) (n : ℝ)⁻¹
        (∑ p : Fin d × Fin d, fun ω' ↦ (w p.1 ω' * w p.2 ω') *
          ((martingaleEps M α β θ₀ j ω').ofLp p.1 *
            (martingaleEps M α β θ₀ j ω').ofLp p.2)) (M.ℱ j),
        (hsum_ce Finset.univ).2] with ω' hsm hce_u
      rw [hsm]
      simp only [Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type] at hce_u ⊢
      rw [hce_u]
      congr 1
      have hprod_expand : ∀ s t : Fin d,
          w s ω' * w t ω' * epsCondCovKernel M (thetaHat M α β θ₀ j ω') s t =
          ∑ r : Fin d, ∑ q : Fin d,
            u.ofLp r * avgSInv M α β θ₀ j ω' r s *
              epsCondCovKernel M (thetaHat M α β θ₀ j ω') s t *
              avgSInv M α β θ₀ j ω' t q * u.ofLp q := by
        intro s t
        dsimp only [w]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hsym : avgSInv M α β θ₀ j ω' q t = avgSInv M α β θ₀ j ω' t q := by
          calc avgSInv M α β θ₀ j ω' q t
              = (avgSInv M α β θ₀ j ω')ᵀ q t := by rw [symm_avgSInv M α β θ₀ j ω']
            _ = avgSInv M α β θ₀ j ω' t q := Matrix.transpose_apply _ _ _
        rw [hsym]
        ring
      simp_rw [hprod_expand]
      have hswap1 : ∀ s : Fin d,
          (∑ t : Fin d, ∑ r : Fin d, ∑ q : Fin d,
            u.ofLp r * avgSInv M α β θ₀ j ω' r s *
              epsCondCovKernel M (thetaHat M α β θ₀ j ω') s t *
              avgSInv M α β θ₀ j ω' t q * u.ofLp q) =
          ∑ r : Fin d, ∑ t : Fin d, ∑ q : Fin d,
            u.ofLp r * avgSInv M α β θ₀ j ω' r s *
              epsCondCovKernel M (thetaHat M α β θ₀ j ω') s t *
              avgSInv M α β θ₀ j ω' t q * u.ofLp q := fun _ ↦ Finset.sum_comm
      simp_rw [hswap1]
      rw [Finset.sum_comm]
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨integrable_zero _ _ _, ?_⟩
      simp only [Finset.sum_empty, condExp_zero]
      rfl
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      refine ⟨(hterm_int a).add ih.1, ?_⟩
      have hp_ce := condExp_mul_of_stronglyMeasurable_left
        ((hw_sm a.1).mul (hw_sm a.2)) (hterm_int a) (he2_int a.1 a.2)
      filter_upwards [condExp_add (hterm_int a) ih.1 (M.ℱ j), hp_ce,
        condExp_martingaleEps_mul_ae_eq M α β θ₀ j a.1 a.2, ih.2] with ω' hadd hp hcov hih
      have hp' : M.μ[fun ω' ↦ w a.1 ω' * w a.2 ω' *
          ((martingaleEps M α β θ₀ j ω').ofLp a.1 *
            (martingaleEps M α β θ₀ j ω').ofLp a.2) | M.ℱ j] ω' =
          w a.1 ω' * w a.2 ω' *
            M.μ[fun ω' ↦ (martingaleEps M α β θ₀ j ω').ofLp a.1 *
              (martingaleEps M α β θ₀ j ω').ofLp a.2 | M.ℱ j] ω' := hp
      rw [hadd]
      simp only [Pi.add_apply]
      rw [hp', hcov, hih]
  have hV_ae : ∀ᵐ ω ∂M.μ,
      Tendsto (fun n ↦ rowPredictableQuadVar ξ (fun _ ↦ M.ℱ) id (fun _ ↦ M.μ) n ω)
        atTop (𝓝 (v : ℝ)) := by
    have hall_var : ∀ᵐ ω ∂M.μ, ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ,
        M.μ[fun ω' ↦ ξ n j ω' ^ 2 | M.ℱ j] ω =
          (n : ℝ)⁻¹ * ∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d, ∑ q : Fin d,
            u.ofLp r * avgSInv M α β θ₀ j ω r s *
              epsCondCovKernel M (thetaHat M α β θ₀ j ω) s t *
              avgSInv M α β θ₀ j ω t q * u.ofLp q := by
      rw [ae_all_iff]
      intro n
      by_cases hn1 : 1 ≤ n
      · have hfin := ae_all_iff.mpr fun j : ℕ ↦ hvar_step n j hn1
        exact hfin.mono fun ω hω _ j ↦ hω j
      · exact ae_of_all _ fun _ h ↦ absurd h hn1
    filter_upwards [hall_var, M.ae_tendsto_thetaHat hα hβ θ₀,
      M.ae_tendsto_avgSInv hα hβ θ₀] with ω hω_var hθ_lim hS_lim
    have hS_lim' : Tendsto (fun j ↦ avgSInv M α β θ₀ j ω) atTop (𝓝 (M.hessianG M.θ)⁻¹) := by
      simpa [hab1] using hS_lim
    let q_step : ℕ → ℝ := fun j ↦
      ∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d, ∑ q : Fin d,
        u.ofLp r * avgSInv M α β θ₀ j ω r s *
          epsCondCovKernel M (thetaHat M α β θ₀ j ω) s t *
          avgSInv M α β θ₀ j ω t q * u.ofLp q
    have hsum_tendsto : ∀ (s : Finset (Fin d)) (f : Fin d → ℕ → ℝ) (c : Fin d → ℝ),
        (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (c i))) →
        Tendsto (fun j ↦ ∑ i ∈ s, f i j) atTop (𝓝 (∑ i ∈ s, c i)) := by
      intro s f c hf
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hq_lim : Tendsto q_step atTop (𝓝 (v : ℝ)) := by
      have hterm_lim : ∀ (r s t q : Fin d),
          Tendsto (fun j ↦ u.ofLp r * avgSInv M α β θ₀ j ω r s *
            epsCondCovKernel M (thetaHat M α β θ₀ j ω) s t *
            avgSInv M α β θ₀ j ω t q * u.ofLp q) atTop
            (𝓝 (u.ofLp r * (M.hessianG M.θ)⁻¹ r s *
              M.hessianG M.θ s t * (M.hessianG M.θ)⁻¹ t q * u.ofLp q)) := by
        intro r s t q
        have hS1 : Tendsto (fun j ↦ avgSInv M α β θ₀ j ω r s) atTop
            (𝓝 ((M.hessianG M.θ)⁻¹ r s)) :=
          ((continuous_apply s : Continuous fun row : Fin d → ℝ ↦ row s).comp
            (continuous_apply r : Continuous fun A : Fin d → Fin d → ℝ ↦ A r)
              ).continuousAt.tendsto.comp hS_lim'
        have hS2 : Tendsto (fun j ↦ avgSInv M α β θ₀ j ω t q) atTop
            (𝓝 ((M.hessianG M.θ)⁻¹ t q)) :=
          ((continuous_apply q : Continuous fun row : Fin d → ℝ ↦ row q).comp
            (continuous_apply t : Continuous fun A : Fin d → Fin d → ℝ ↦ A t)
              ).continuousAt.tendsto.comp hS_lim'
        have hK : Tendsto (fun j ↦ epsCondCovKernel M (thetaHat M α β θ₀ j ω) s t) atTop
            (𝓝 (M.hessianG M.θ s t)) := by
          rw [← epsCondCovKernel_theta_eq M s t]
          exact (continuous_epsCondCovKernel M s t).continuousAt.tendsto.comp hθ_lim
        exact (((tendsto_const_nhds.mul hS1).mul hK).mul hS2).mul tendsto_const_nhds
      let term : Fin d → Fin d → Fin d → Fin d → ℕ → ℝ := fun r s t q j ↦
        u.ofLp r * avgSInv M α β θ₀ j ω r s *
          epsCondCovKernel M (thetaHat M α β θ₀ j ω) s t *
          avgSInv M α β θ₀ j ω t q * u.ofLp q
      let lim : Fin d → Fin d → Fin d → Fin d → ℝ := fun r s t q ↦
        u.ofLp r * (M.hessianG M.θ)⁻¹ r s *
          M.hessianG M.θ s t * (M.hessianG M.θ)⁻¹ t q * u.ofLp q
      have hsum_lim : Tendsto (fun j ↦ ∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d, ∑ q : Fin d,
          term r s t q j) atTop (𝓝 (∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d, ∑ q : Fin d,
          lim r s t q)) :=
        hsum_tendsto Finset.univ
          (fun r j ↦ ∑ s : Fin d, ∑ t : Fin d, ∑ q : Fin d, term r s t q j)
          (fun r ↦ ∑ s : Fin d, ∑ t : Fin d, ∑ q : Fin d, lim r s t q) fun r _ ↦
          hsum_tendsto Finset.univ
            (fun s j ↦ ∑ t : Fin d, ∑ q : Fin d, term r s t q j)
            (fun s ↦ ∑ t : Fin d, ∑ q : Fin d, lim r s t q) fun s _ ↦
            hsum_tendsto Finset.univ
              (fun t j ↦ ∑ q : Fin d, term r s t q j)
              (fun t ↦ ∑ q : Fin d, lim r s t q) fun t _ ↦
              hsum_tendsto Finset.univ (term r s t) (lim r s t) fun q _ ↦ hterm_lim r s t q
      have hv_id : (∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d, ∑ q : Fin d,
          u.ofLp r * (M.hessianG M.θ)⁻¹ r s *
            M.hessianG M.θ s t * (M.hessianG M.θ)⁻¹ t q * u.ofLp q) = (v : ℝ) := by
        have hmul_id : (M.hessianG M.θ)⁻¹ * M.hessianG M.θ * (M.hessianG M.θ)⁻¹ =
            (M.hessianG M.θ)⁻¹ := by
          rw [Matrix.nonsing_inv_mul (M.hessianG M.θ) (Ne.isUnit hH_pd.det_pos.ne'), Matrix.one_mul]
        have hv_coe : (v : ℝ) = u.ofLp ⬝ᵥ ((M.hessianG M.θ)⁻¹ * M.hessianG M.θ *
            (M.hessianG M.θ)⁻¹).mulVec u.ofLp := by
          rw [hmul_id]; rfl
        rw [hv_coe]
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have h1 : ∀ q : Fin d,
            (∑ t : Fin d, ∑ s : Fin d,
              u.ofLp r * ((M.hessianG M.θ)⁻¹ r s * M.hessianG M.θ s t *
                (M.hessianG M.θ)⁻¹ t q * u.ofLp q)) =
            ∑ s : Fin d, ∑ t : Fin d,
              u.ofLp r * ((M.hessianG M.θ)⁻¹ r s * M.hessianG M.θ s t *
                (M.hessianG M.θ)⁻¹ t q * u.ofLp q) := fun _ ↦ Finset.sum_comm
        simp_rw [h1]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rwa [hv_id] at hsum_lim
    have hdiff_lim : Tendsto (fun i : ℕ ↦ (if i = 0 then 0 else q_step (i - 1) - (v : ℝ)))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun j : ℕ ↦ q_step j - (v : ℝ)) atTop (𝓝 0) := by
        have h0 := hq_lim.sub (tendsto_const_nhds (x := (v : ℝ)))
        rwa [sub_self] at h0
      rw [← tendsto_add_atTop_iff_nat 1]
      exact hsub.congr fun j ↦ by simp
    have hces := Real.tendsto_inv_mul_sum_Icc_mul_zero_of_tendsto_zero_of_bdd
      (z := fun _ ↦ (1 : ℝ)) hdiff_lim ⟨1, fun _ ↦ by norm_num⟩
    have hlim0 : Tendsto (fun n : ℕ ↦
        (v : ℝ) + (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
          (if i = 0 then 0 else q_step (i - 1) - (v : ℝ)) * (1 : ℝ)) atTop (𝓝 ((v : ℝ) + 0)) :=
      tendsto_const_nhds.add hces
    rw [add_zero] at hlim0
    refine hlim0.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    change _ = rowPredictableQuadVar ξ (fun _ ↦ M.ℱ) id (fun _ ↦ M.μ) n ω
    rw [rowPredictableQuadVar_def]
    simp only [id_eq]
    have hsum_eq : ∑ j ∈ Finset.range n, M.μ[fun ω' ↦ ξ n j ω' ^ 2 | M.ℱ j] ω =
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, q_step j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hω_var n (by omega) j
    have hrange_Icc : ∑ i ∈ Finset.Icc 1 n,
        (if i = 0 then 0 else q_step (i - 1) - (v : ℝ)) * (1 : ℝ) =
        (∑ j ∈ Finset.range n, q_step j) - (n : ℝ) * (v : ℝ) := by
      have hbij : ∑ i ∈ Finset.Icc 1 n,
          (if i = 0 then 0 else q_step (i - 1) - (v : ℝ)) * (1 : ℝ) =
          ∑ j ∈ Finset.range n, (q_step j - (v : ℝ)) := by
        refine Finset.sum_bij (fun i _ ↦ i - 1)
          (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
          (fun j hj ↦ by
            simp only [Finset.mem_range] at hj
            exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun i hi ↦ by
            have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
            rw [ite_eq_right hi0, mul_one])
      rw [hbij, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum_eq, hrange_Icc]
    field_simp [hn_pos.ne']
    ring
  have hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ M.μ.real {ω | ε ≤ |rowPredictableQuadVar ξ (fun _ ↦ M.ℱ) id
        (fun _ ↦ M.μ) n ω - (v : ℝ)|}) atTop (𝓝 0) := fun ε hε ↦ by
    have hV_meas : ∀ n,
        AEMeasurable (rowPredictableQuadVar ξ (fun _ ↦ M.ℱ) id (fun _ ↦ M.μ) n) M.μ :=
      fun n ↦ (integrable_rowPredictableQuadVar ξ (fun _ ↦ M.ℱ) id (fun _ ↦ M.μ) n).aemeasurable
    simpa only [Real.dist_eq] using tendsto_measureReal_dist_ge_of_tendsto_ae hV_meas hV_ae hε
  -- Step 2: Conditional Lindeberg condition via F_j-measurability of avgSInv j
  have hξ_condL : IsCondLindebergArray ξ (fun _ ↦ M.ℱ) id (fun _ ↦ M.μ) :=
    isCondLindebergArray_iff.mpr fun ε hε δ hδ ↦ by
      rw [Metric.tendsto_nhds]
      intro η hη
      let F_bad : ℕ → Set Ω := fun m ↦ {ω | ¬ ∀ j : ℕ, ‖avgSInv M α β θ₀ j ω‖ ≤ (m : ℝ)}
      have hF_meas : ∀ m : ℕ, MeasurableSet (F_bad m) := fun m ↦ by
        have hgood : MeasurableSet {ω | ∀ j : ℕ, ‖avgSInv M α β θ₀ j ω‖ ≤ (m : ℝ)} := by
          rw [Set.ofPred_forall]
          refine MeasurableSet.iInter fun j ↦ ?_
          have hS_sm : StronglyMeasurable (avgSInv M α β θ₀ j) := by
            have hS_eq : avgSInv M α β θ₀ j = fun ω ↦ (j : ℝ) • matSInv M α β θ₀ j ω := by
              funext ω; rw [avgSInv_def]
            rw [hS_eq]
            exact (((stronglyAdapted_iterates M θ₀ α β).2.2.1 j).mono (M.ℱ.le j)).const_smul (j : ℝ)
          exact measurableSet_le hS_sm.norm.measurable measurable_const
        exact hgood.compl
      have hF_anti : Antitone F_bad := fun m₁ m₂ hm ω hω hgood ↦ hω fun j ↦
        (hgood j).trans (Nat.cast_le.mpr hm)
      have hF_inter_null : M.μ (⋂ m : ℕ, F_bad m) = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (M.exists_bound_avgSInv hα hβ θ₀))
        simp only [Set.mem_iInter, F_bad, Set.mem_ofPred_eq] at hω
        simp only [Set.mem_ofPred_eq, not_exists, not_and, not_forall]
        intro B _
        obtain ⟨m, hm⟩ := exists_nat_ge B
        obtain ⟨j, hj⟩ := not_forall.mp (hω m)
        exact ⟨j, fun hle ↦ hj (hle.trans hm)⟩
      have hF_lim : Tendsto (fun m : ℕ ↦ M.μ.real (F_bad m)) atTop (𝓝 0) := by
        have hlim_enn := tendsto_measure_iInter_atTop (fun m ↦ (hF_meas m).nullMeasurableSet)
          hF_anti ⟨0, measure_ne_top M.μ _⟩
        rw [hF_inter_null] at hlim_enn
        have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_enn
        simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using hreal
      obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hF_lim.eventually (gt_mem_nhds hη))
      let B : ℝ := (m₀ : ℝ)
      let N₀ : ℕ := Nat.ceil ((4 * B * M.d_Φ * ‖u‖ / ε) ^ 2) + 1
      filter_upwards [eventually_ge_atTop N₀] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      have hn0 : n ≠ 0 := by omega
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hrate_le : 4 * B * M.d_Φ * ‖u‖ ≤ ε * Real.sqrt (n : ℝ) := by
        have hB_nn : 0 ≤ B := Nat.cast_nonneg m₀
        have hd_nn : 0 ≤ M.d_Φ := M.d_Φ_pos.le
        have hq_nn : 0 ≤ 4 * B * M.d_Φ * ‖u‖ / ε := div_nonneg (by positivity) hε.le
        have h1 : (4 * B * M.d_Φ * ‖u‖ / ε) ^ 2 ≤ (n : ℝ) := by
          have hc : (4 * B * M.d_Φ * ‖u‖ / ε) ^ 2 ≤
              (Nat.ceil ((4 * B * M.d_Φ * ‖u‖ / ε) ^ 2) : ℝ) :=
            Nat.le_ceil _
          have hn_ge : (Nat.ceil ((4 * B * M.d_Φ * ‖u‖ / ε) ^ 2) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil ((4 * B * M.d_Φ * ‖u‖ / ε) ^ 2) ≤ n)
          exact hc.trans hn_ge
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq hq_nn] at h2
        exact ((div_le_iff₀ hε).mp h2).trans_eq (mul_comm _ _)
      have hstep_zero : ∀ j : ℕ, ∀ᵐ ω ∂M.μ, ‖avgSInv M α β θ₀ j ω‖ ≤ B →
          M.μ[fun ω' ↦ ξ n j ω' ^ 2 * Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω' | M.ℱ j]
            ω = 0 := by
        intro j
        let A_j : Set Ω := {ω | ‖avgSInv M α β θ₀ j ω‖ ≤ B}
        have hAj_meas : MeasurableSet[M.ℱ j] A_j :=
          measurableSet_le (hSInv_sm j).norm.measurable measurable_const
        let g_j : Ω → ℝ := fun ω' ↦ ξ n j ω' ^ 2 * Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω'
        have hg_int : Integrable g_j M.μ := by
          have hg_sm : StronglyMeasurable g_j := by
            have hset : MeasurableSet {ω'' | ε < |ξ n j ω''|} :=
              stronglyMeasurable_const.measurableSet_lt
                ((hξ_step_sm n j).mono (M.ℱ.le (j + 1))).norm
            exact (((hξ_step_sm n j).mono (M.ℱ.le (j + 1))).pow 2).mul
              (stronglyMeasurable_const.indicator hset)
          refine Integrable.of_bound hg_sm.aestronglyMeasurable
            ((4 * (j : ℝ) * M.d_Φ * ‖u‖) ^ 2) ?_
          filter_upwards [hξ_bdd n j] with ω' hω'_bdd
          dsimp only [g_j]
          have hind_nn : 0 ≤ Set.indicator {ω'' | ε < |ξ n j ω''|} (1 : Ω → ℝ) ω' :=
            Set.indicator_apply_nonneg fun _ ↦ zero_le_one
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hind_nn)]
          calc ξ n j ω' ^ 2 * Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω'
              ≤ ξ n j ω' ^ 2 * 1 := mul_le_mul_of_nonneg_left
                (Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)) (sq_nonneg _)
            _ = |ξ n j ω'| ^ 2 := by rw [mul_one, sq_abs]
            _ ≤ (4 * (j : ℝ) * M.d_Φ * ‖u‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hω'_bdd 2
        have hvanish_on_Aj : ∀ᵐ ω' ∂M.μ.restrict A_j, g_j ω' = 0 := by
          filter_upwards [ae_restrict_mem (M.ℱ.le j A_j hAj_meas),
            ae_restrict_of_ae (M.norm_Φ_le_at j)] with ω' hω' hφ
          dsimp only [g_j, ξ]
          rw [ite_eq_right hn0]
          have habs_le : |(Real.sqrt (n : ℝ))⁻¹ *
              ⟪(avgSInv M α β θ₀ j ω').toEuclideanLin (martingaleEps M α β θ₀ j ω'), u⟫| ≤ ε := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos)]
            have hop : ‖(avgSInv M α β θ₀ j ω').toEuclideanLin (martingaleEps M α β θ₀ j ω')‖ ≤
                ‖avgSInv M α β θ₀ j ω'‖ * ‖martingaleEps M α β θ₀ j ω'‖ := by
              change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (avgSInv M α β θ₀ j ω')
                (martingaleEps M α β θ₀ j ω')‖ ≤ _
              exact ContinuousLinearMap.le_opNorm _ _
            have hcs : |⟪(avgSInv M α β θ₀ j ω').toEuclideanLin (martingaleEps M α β θ₀ j ω'), u⟫| ≤
                4 * B * M.d_Φ * ‖u‖ := by
              calc |⟪(avgSInv M α β θ₀ j ω').toEuclideanLin (martingaleEps M α β θ₀ j ω'), u⟫|
                  ≤ ‖(avgSInv M α β θ₀ j ω').toEuclideanLin (martingaleEps M α β θ₀ j ω')‖ * ‖u‖ :=
                    abs_real_inner_le_norm _ _
                _ ≤ (B * (4 * M.d_Φ)) * ‖u‖ :=
                    mul_le_mul_of_nonneg_right
                      (hop.trans (mul_le_mul hω' (norm_martingaleEps_le M α β θ₀ j ω' hφ)
                        (norm_nonneg _) (Nat.cast_nonneg m₀))) (norm_nonneg u)
                _ = 4 * B * M.d_Φ * ‖u‖ := by ring
            calc (Real.sqrt (n : ℝ))⁻¹ *
                  |⟪(avgSInv M α β θ₀ j ω').toEuclideanLin (martingaleEps M α β θ₀ j ω'), u⟫|
                ≤ (Real.sqrt (n : ℝ))⁻¹ * (4 * B * M.d_Φ * ‖u‖) :=
                  mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hsqrt_pos.le)
              _ ≤ (Real.sqrt (n : ℝ))⁻¹ * (ε * Real.sqrt (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left hrate_le (inv_nonneg.mpr hsqrt_pos.le)
              _ = ε := by rw [mul_comm ε]; exact inv_mul_cancel_left₀ hsqrt_pos.ne' ε
          have hnot_mem : ω' ∉ {ω'' | ε < |if n = 0 then 0 else (Real.sqrt (n : ℝ))⁻¹ *
              ⟪(avgSInv M α β θ₀ j ω'').toEuclideanLin (martingaleEps M α β θ₀ j ω''), u⟫|} := by
            simp only [Set.mem_ofPred_eq, ite_eq_right hn0, not_lt]
            exact habs_le
          rw [Set.indicator_of_notMem hnot_mem, mul_zero]
        have hce_nn : (0 : Ω → ℝ) ≤ᵐ[M.μ] M.μ[g_j | M.ℱ j] :=
          condExp_nonneg (μ := M.μ) (m := M.ℱ j)
            (ae_of_all _ fun ω' ↦ mul_nonneg (sq_nonneg _)
              (Set.indicator_apply_nonneg fun _ ↦ zero_le_one))
        have hset_int : ∫ ω' in A_j, M.μ[g_j | M.ℱ j] ω' ∂M.μ = 0 := by
          rw [setIntegral_condExp (M.ℱ.le j) hg_int hAj_meas]
          exact MeasureTheory.integral_eq_zero_of_ae hvanish_on_Aj
        have hae_Aj : ∀ᵐ ω' ∂M.μ.restrict A_j, M.μ[g_j | M.ℱ j] ω' = 0 :=
          (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hce_nn)
            integrable_condExp.integrableOn).mp hset_int
        rwa [ae_restrict_iff' (M.ℱ.le j A_j hAj_meas)] at hae_Aj
      have hall_zero : ∀ᵐ ω ∂M.μ, ∀ j : ℕ, ‖avgSInv M α β θ₀ j ω‖ ≤ B →
          M.μ[fun ω' ↦ ξ n j ω' ^ 2 * Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω' | M.ℱ j] ω = 0 :=
        ae_all_iff.mpr hstep_zero
      have hsub_ae :
          {ω | δ ≤ ∑ j ∈ Finset.range (id n),
            M.μ[fun ω' ↦ ξ n j ω' ^ 2 * Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω' | M.ℱ j]
              ω} ≤ᵐ[M.μ]
            F_bad m₀ := by
        filter_upwards [hall_zero] with ω hω hδ_le
        by_contra hnot_bad
        simp only [F_bad, Set.mem_ofPred_eq, not_not] at hnot_bad
        have hsum0 : ∑ j ∈ Finset.range (id n),
            M.μ[fun ω' ↦ ξ n j ω' ^ 2 * Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω' | M.ℱ j] ω = 0 :=
          Finset.sum_eq_zero fun j _ ↦ hω j (hnot_bad j)
        linarith
      exact ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae))).trans_lt
        (hm₀ m₀ le_rfl)
  -- Step 3: Apply the conditional Lindeberg martingale CLT
  have hclt := hξ_mda.tendstoInDistribution_sum_of_condLindeberg hV_prob hξ_condL
    (HasLaw.id (μ := gaussianReal 0 v))
  have hsum_eq : (fun (n : ℕ) ω ↦ ∑ j ∈ Finset.range (id n), ξ n j ω) =
      fun (n : ℕ) ω ↦ ⟪(Real.sqrt (n : ℝ))⁻¹ • martingaleM M α β θ₀ n ω, u⟫ := by
    ext n ω
    by_cases hn : n = 0
    · subst hn; simp [ξ, martingaleM_def]
    · simp only [id_eq, ξ, ite_eq_right hn, martingaleM_def, inner_smul_left, RCLike.conj_to_real,
        sum_inner, Finset.mul_sum]
  exact hsum_eq ▸ hclt

end MartingaleCLT

/-! ### 4. Theorem 3.3: Asymptotic Normality and Excess-Risk Chi-Squared Limit -/

namespace LogisticRegressionModel

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)

private lemma stronglyMeasurable_martingaleM {α β : ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    StronglyMeasurable (martingaleM M α β θ₀ n) :=
  stronglyMeasurable_martingaleM_aux M θ₀ n

/-- **Theorem 3.3 (`\label{hsna_th_clt}`, `\label{hsna_th_clt_res1}`, Equation (16)):
asymptotic normality of the Hybrid Stochastic Newton Algorithm**:
under Assumptions 2.1 and 2.2, for any $\alpha \ge 0$, $\beta > 0$ with $\alpha + \beta = 1$
and any initial point $\theta_0 \in \mathbb{R}^d$,
$$\sqrt{n}(\widehat{\theta}_n - \theta) \xrightarrow{\mathcal{L}}
\mathcal{N}_d\big(0, (\nabla^2 G(\theta))^{-1}\big).$$ -/
theorem hsna_th_clt {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hab1 : α + β = 1)
    (θ₀ : EuclideanSpace ℝ (Fin d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (multivariateGaussian 0 (M.hessianG M.θ)⁻¹) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • (thetaHat M α β θ₀ n ω - M.θ))
      atTop Z (fun _ ↦ M.μ) P' := by
  have hS_pd : (M.hessianG M.θ)⁻¹.PosDef := M.hessianG_θ_posDef.inv
  have hM_clt := tendstoInDistribution_inv_sqrt_smul_martingaleM M hα hβ hab1 θ₀ hZ
  have hM_neg_meas : ∀ n : ℕ,
      AEMeasurable (fun ω ↦ -((Real.sqrt (n : ℝ))⁻¹ • martingaleM M α β θ₀ n ω)) M.μ := fun n ↦
    ((stronglyMeasurable_martingaleM M θ₀ n).const_smul (Real.sqrt (n : ℝ))⁻¹).neg.aemeasurable
  have hM_neg_clt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ -((Real.sqrt (n : ℝ))⁻¹ • martingaleM M α β θ₀ n ω))
      atTop Z (fun _ ↦ M.μ) P' := by
    rw [tendstoInDistribution_multivariateGaussian_iff hS_pd.posSemidef hM_neg_meas hZ]
    intro u
    have hpos := (tendstoInDistribution_multivariateGaussian_iff hS_pd.posSemidef
      hM_clt.forall_aemeasurable hZ).mp hM_clt (-u)
    have hproj_eq : (fun (n : ℕ) ω ↦ ⟪-((Real.sqrt (n : ℝ))⁻¹ • martingaleM M α β θ₀ n ω), u⟫) =
        fun (n : ℕ) ω ↦ ⟪(Real.sqrt (n : ℝ))⁻¹ • martingaleM M α β θ₀ n ω, -u⟫ := by
      funext n ω
      rw [inner_neg_left, inner_neg_right]
    rw [hproj_eq]
    convert hpos using 1
    congr 1
    · simp only [inner_zero_left]
    · apply Subtype.ext
      simp [WithLp.ofLp_neg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
  have hM_shift : TendstoInDistribution
      (fun (n : ℕ) ω ↦ -((Real.sqrt ((n : ℝ) + 1))⁻¹ • martingaleM M α β θ₀ (n + 1) ω))
      atTop Z (fun _ ↦ M.μ) P' := by
    have hcast_eq :
        (fun (n : ℕ) ω ↦ -((Real.sqrt ((n : ℝ) + 1))⁻¹ • martingaleM M α β θ₀ (n + 1) ω)) =
        fun (n : ℕ) ω ↦ -((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ • martingaleM M α β θ₀ (n + 1) ω) := by
      funext n ω; push_cast; rfl
    rw [hcast_eq]
    exact ⟨fun n ↦ hM_neg_meas (n + 1), hZ.aemeasurable,
      (tendsto_add_atTop_iff_nat 1).mpr hM_neg_clt.tendsto⟩
  have hsq_neg : ∀ n : ℕ, Real.sqrt ((n : ℝ) + 1) * (-(((n : ℝ) + 1)⁻¹)) =
      -((Real.sqrt ((n : ℝ) + 1))⁻¹) := fun n ↦ by
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsqrt_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
    have hsq : Real.sqrt ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹) = (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
      have hsq' : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
        Real.mul_self_sqrt hn1_pos.le
      field_simp [hsqrt_ne]
      nlinarith [hsq']
    rw [mul_neg, hsq]
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun n ω ↦ -(Real.sqrt ((n : ℝ) + 1) • remainderDelta M α β θ₀ n ω)
  have hW_meas : ∀ n : ℕ, AEMeasurable (W n) M.μ := fun n ↦ by
    have hθ_sm : StronglyMeasurable (thetaHat M α β θ₀ (n + 1)) :=
      ((stronglyAdapted_iterates M θ₀ α β).1 (n + 1)).mono (M.ℱ.le (n + 1))
    have hW_eq : W n = fun ω ↦ Real.sqrt ((n : ℝ) + 1) • (thetaHat M α β θ₀ (n + 1) ω - M.θ) +
        (Real.sqrt ((n : ℝ) + 1))⁻¹ • martingaleM M α β θ₀ (n + 1) ω := by
      funext ω
      dsimp only [W]
      rw [M.thetaHat_sub_eq_martingale_sub_delta hab1 θ₀ n ω, smul_sub, smul_smul, hsq_neg,
        neg_smul]
      abel_nf
    rw [hW_eq]
    exact (((hθ_sm.sub stronglyMeasurable_const).const_smul (Real.sqrt ((n : ℝ) + 1))).add
      ((stronglyMeasurable_martingaleM M θ₀ (n + 1)).const_smul
        (Real.sqrt ((n : ℝ) + 1))⁻¹)).aemeasurable
  have hW_ae : ∀ᵐ ω ∂M.μ, Tendsto (fun n ↦ ‖W n ω‖) atTop (𝓝 0) := by
    filter_upwards [M.ae_tendsto_sqrt_mul_remainderDelta_zero hα hβ hab1 θ₀] with ω hω
    refine hω.congr fun n ↦ ?_
    dsimp only [W]
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hW_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ M.μ.real {ω | ε ≤ ‖W n ω‖}) atTop (𝓝 0) := fun ε hε ↦ by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using
      tendsto_measureReal_dist_ge_of_tendsto_ae (fun n ↦ (hW_meas n).norm) hW_ae hε
  have hsucc_clt := hM_shift.add_of_tendstoInMeasure_zero hW_meas hW_prob
  have hsucc_eq : (fun (n : ℕ) ω ↦
      -((Real.sqrt ((n : ℝ) + 1))⁻¹ • martingaleM M α β θ₀ (n + 1) ω) + W n ω) =
      fun (n : ℕ) ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) • (thetaHat M α β θ₀ (n + 1) ω - M.θ) := by
    funext n ω
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    dsimp only [W]
    rw [hcast, M.thetaHat_sub_eq_martingale_sub_delta hab1 θ₀ n ω, smul_sub, smul_smul, hsq_neg,
      neg_smul]
    abel
  rw [hsucc_eq] at hsucc_clt
  refine ⟨fun n ↦ ?_, hZ.aemeasurable, (tendsto_add_atTop_iff_nat 1).mp hsucc_clt.tendsto⟩
  exact ((((stronglyAdapted_iterates M θ₀ α β).1 n).mono (M.ℱ.le n)).sub
    stronglyMeasurable_const).const_smul (Real.sqrt (n : ℝ)) |>.aemeasurable

/-- **Excess-risk asymptotic chi-squared limit**
(`main.tex`, Section 3, Equation (17), p. 6):
under Assumptions 2.1 and 2.2, for $\alpha \ge 0$, $\beta > 0$ with $\alpha + \beta = 1$,
$$n\big(G(\widehat{\theta}_n) - G(\theta)\big) \xrightarrow{\mathcal{L}} \frac{1}{2}\chi^2(d).$$ -/
theorem hsna_excess_risk_clt {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hab1 : α + β = 1)
    (θ₀ : EuclideanSpace ℝ (Fin d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ}
    (hW : HasLaw W ((TauCeti.Probability.chiSquaredMeasure (d : ℝ)).map ((1 / 2 : ℝ) * ·)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) * (M.riskG (thetaHat M α β θ₀ n ω) - M.riskG M.θ))
      atTop W (fun _ ↦ M.μ) P' := by
  have hH_pd := M.hessianG_θ_posDef
  have hS_pd : (M.hessianG M.θ)⁻¹.PosDef := hH_pd.inv
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    (1 / 2 : ℝ) * ⟪v, (M.hessianG M.θ).toEuclideanLin v⟫
  have hq_cont : Continuous q :=
    continuous_const.mul
      (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) (M.hessianG M.θ)).continuous)
  have hθ_clt := M.hsna_th_clt hα hβ hab1 θ₀
    (HasLaw.id (μ := multivariateGaussian 0 (M.hessianG M.θ)⁻¹))
  have hq_clt := hθ_clt.continuous_comp hq_cont
  have hq_law : HasLaw q
      ((TauCeti.Probability.chiSquaredMeasure (d : ℝ)).map ((1 / 2 : ℝ) * ·))
      (multivariateGaussian 0 (M.hessianG M.θ)⁻¹) := by
    refine ⟨hq_cont.measurable.aemeasurable, ?_⟩
    let hsqrt_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (M.hessianG M.θ)⁻¹)
    have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
      (PiLp.continuous_toLp 2 _).measurable
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
      ← ProbabilityTheory.map_pi_eq_stdGaussian,
      Measure.map_map hsqrt_clm.measurable htoLp_meas,
      Measure.map_map hq_cont.measurable (hsqrt_clm.measurable.comp htoLp_meas)]
    have hcomp : q ∘ hsqrt_clm ∘
        (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) =
        ((1 / 2 : ℝ) * ·) ∘ (fun y : Fin d → ℝ ↦ ∑ i : Fin d, y i ^ 2) := by
      ext y
      simp only [Function.comp_apply, q, hsqrt_clm, Matrix.toEuclideanCLM_apply]
      congr 1
      let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
      let v : EuclideanSpace ℝ (Fin d) := (CFC.sqrt (M.hessianG M.θ)⁻¹).toEuclideanLin w
      have hsqrt_inv : CFC.sqrt (M.hessianG M.θ)⁻¹ = (CFC.sqrt (M.hessianG M.θ))⁻¹ :=
        hH_pd.posSemidef.inv_sqrt.symm
      have hwhiten : (CFC.sqrt (M.hessianG M.θ))⁻¹ᵀ * M.hessianG M.θ *
          (CFC.sqrt (M.hessianG M.θ))⁻¹ = 1 := by
        rw [hH_pd.inv_cfc_sqrt_transpose]
        exact hH_pd.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt
      have hv_inner : ⟪v, (M.hessianG M.θ).toEuclideanLin v⟫ = ⟪w, w⟫ := by
        have hv_ofLp : v.ofLp = (CFC.sqrt (M.hessianG M.θ))⁻¹ *ᵥ w.ofLp := by
          simp [v, hsqrt_inv, Matrix.toLpLin_apply]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, hv_ofLp]
        have hdot1 : ((CFC.sqrt (M.hessianG M.θ))⁻¹ *ᵥ w.ofLp) ⬝ᵥ
            (M.hessianG M.θ *ᵥ ((CFC.sqrt (M.hessianG M.θ))⁻¹ *ᵥ w.ofLp)) =
            w.ofLp ⬝ᵥ (((CFC.sqrt (M.hessianG M.θ))⁻¹ᵀ * M.hessianG M.θ *
              (CFC.sqrt (M.hessianG M.θ))⁻¹) *ᵥ w.ofLp) := by
          calc ((CFC.sqrt (M.hessianG M.θ))⁻¹ *ᵥ w.ofLp) ⬝ᵥ
                (M.hessianG M.θ *ᵥ ((CFC.sqrt (M.hessianG M.θ))⁻¹ *ᵥ w.ofLp))
              = (w.ofLp ᵥ* (CFC.sqrt (M.hessianG M.θ))⁻¹ᵀ) ⬝ᵥ
                  (M.hessianG M.θ *ᵥ ((CFC.sqrt (M.hessianG M.θ))⁻¹ *ᵥ w.ofLp)) := by
                  rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
            _ = w.ofLp ⬝ᵥ ((CFC.sqrt (M.hessianG M.θ))⁻¹ᵀ *ᵥ
                  (M.hessianG M.θ *ᵥ ((CFC.sqrt (M.hessianG M.θ))⁻¹ *ᵥ w.ofLp))) :=
                  (Matrix.dotProduct_mulVec _ _ _).symm
            _ = w.ofLp ⬝ᵥ (((CFC.sqrt (M.hessianG M.θ))⁻¹ᵀ * M.hessianG M.θ *
                  (CFC.sqrt (M.hessianG M.θ))⁻¹) *ᵥ w.ofLp) := by
                  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simpa only [dotProduct, mul_comm, hwhiten, Matrix.one_mulVec] using hdot1
      rw [hv_inner, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      simp [w, Real.norm_eq_abs, sq]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      TauCeti.Probability.map_sum_sq_pi_gaussianReal 1]
    simp
  have hq_clt_W : TendstoInDistribution
      (fun (n : ℕ) ω ↦ q (Real.sqrt (n : ℝ) • (thetaHat M α β θ₀ n ω - M.θ)))
      atTop W (fun _ ↦ M.μ) P' := by
    refine ⟨hq_clt.forall_aemeasurable, hW.aemeasurable, ?_⟩
    have hpm : (⟨(multivariateGaussian 0 (M.hessianG M.θ)⁻¹).map q, inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨P'.map W, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (hq_law.map_eq.trans hW.map_eq.symm)
    exact hpm ▸ hq_clt.tendsto
  let R : ℕ → Ω → ℝ := fun n ω ↦
    (n : ℝ) * (M.riskG (thetaHat M α β θ₀ n ω) - M.riskG M.θ) -
      q (Real.sqrt (n : ℝ) • (thetaHat M α β θ₀ n ω - M.θ))
  have hR_meas : ∀ n : ℕ, AEMeasurable (R n) M.μ := fun n ↦ by
    have hθ_sm : StronglyMeasurable (thetaHat M α β θ₀ n) :=
      ((stronglyAdapted_iterates M θ₀ α β).1 n).mono (M.ℱ.le n)
    have h1 : StronglyMeasurable
        (fun ω ↦ (n : ℝ) * (M.riskG (thetaHat M α β θ₀ n ω) - M.riskG M.θ)) :=
      ((M.continuous_riskG.comp_stronglyMeasurable hθ_sm).sub stronglyMeasurable_const).const_mul _
    have h2 : StronglyMeasurable
        (fun ω ↦ q (Real.sqrt (n : ℝ) • (thetaHat M α β θ₀ n ω - M.θ))) :=
      hq_cont.comp_stronglyMeasurable
        ((hθ_sm.sub stronglyMeasurable_const).const_smul (Real.sqrt (n : ℝ)))
    exact (h1.sub h2).aemeasurable
  have hR_ae : ∀ᵐ ω ∂M.μ, Tendsto (fun n ↦ |R n ω|) atTop (𝓝 0) := by
    filter_upwards [M.hsna_th_rates_unit_sum hα hβ hab1 θ₀] with ω ⟨C, hC_pos, hrb⟩
    have hlim : Tendsto (fun n : ℕ ↦ ((M.d_Φ ^ 3 / (36 * Real.sqrt 3)) * C ^ (3 / 2 : ℝ)) *
        ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_log_rpow_three_halves_div_sqrt_atTop.const_mul
        ((M.d_Φ ^ 3 / (36 * Real.sqrt 3)) * C ^ (3 / 2 : ℝ))
    refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun n _ ↦ abs_nonneg _⟩)
      (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩) hlim
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hdiv_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hlog_pos.le hn_pos.le
    have hq_scale : q (Real.sqrt (n : ℝ) • (thetaHat M α β θ₀ n ω - M.θ)) =
        (n : ℝ) * ((1 / 2 : ℝ) * ⟪thetaHat M α β θ₀ n ω - M.θ,
          (M.hessianG M.θ).toEuclideanLin (thetaHat M α β θ₀ n ω - M.θ)⟫) := by
      dsimp only [q]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right,
        ← mul_assoc (Real.sqrt (n : ℝ)), Real.mul_self_sqrt hn_pos.le]
      ring
    have hR_eq : |R n ω| = (n : ℝ) * |M.riskG (thetaHat M α β θ₀ n ω) - M.riskG M.θ -
        (1 / 2 : ℝ) * ⟪thetaHat M α β θ₀ n ω - M.θ,
          (M.hessianG M.θ).toEuclideanLin (thetaHat M α β θ₀ n ω - M.θ)⟫| := by
      dsimp only [R]
      rw [hq_scale, ← mul_sub, abs_mul, abs_of_pos hn_pos]
    have hcube_le : ‖thetaHat M α β θ₀ n ω - M.θ‖ ^ 3 ≤
        C ^ (3 / 2 : ℝ) * ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
      have hsq := (hrb n hn).1
      have hrpow_eq : (‖thetaHat M α β θ₀ n ω - M.θ‖ ^ 2) ^ (3 / 2 : ℝ) =
          ‖thetaHat M α β θ₀ n ω - M.θ‖ ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      rw [← hrpow_eq]
      calc (‖thetaHat M α β θ₀ n ω - M.θ‖ ^ 2) ^ (3 / 2 : ℝ)
          ≤ (C * (Real.log (n : ℝ) / (n : ℝ))) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
        _ = C ^ (3 / 2 : ℝ) * ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := by
            rw [Real.mul_rpow hC_pos.le hdiv_nn, Real.div_rpow hlog_pos.le hn_pos.le]
        _ = C ^ (3 / 2 : ℝ) *
              ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
            congr 2
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos,
              Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hd_nn : 0 ≤ M.d_Φ := M.d_Φ_pos.le
    calc |R n ω|
        = (n : ℝ) * |M.riskG (thetaHat M α β θ₀ n ω) - M.riskG M.θ -
            (1 / 2 : ℝ) * ⟪thetaHat M α β θ₀ n ω - M.θ,
              (M.hessianG M.θ).toEuclideanLin (thetaHat M α β θ₀ n ω - M.θ)⟫| := hR_eq
      _ ≤ (n : ℝ) * ((M.d_Φ ^ 3 / (36 * Real.sqrt 3)) * ‖thetaHat M α β θ₀ n ω - M.θ‖ ^ 3) :=
          mul_le_mul_of_nonneg_left (M.abs_riskG_sub_quadratic_le _) hn_pos.le
      _ ≤ (n : ℝ) * ((M.d_Φ ^ 3 / (36 * Real.sqrt 3)) *
            (C ^ (3 / 2 : ℝ) *
              ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcube_le (by positivity)) hn_pos.le
      _ = ((M.d_Φ ^ 3 / (36 * Real.sqrt 3)) * C ^ (3 / 2 : ℝ)) *
            ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt (n : ℝ)) := by
          field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  have hR_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ M.μ.real {ω | ε ≤ ‖R n ω‖}) atTop (𝓝 0) :=
    fun ε hε ↦ by
      simpa only [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs] using
        tendsto_measureReal_dist_ge_of_tendsto_ae (fun n ↦ (hR_meas n).norm) hR_ae hε
  have htot := hq_clt_W.add_of_tendstoInMeasure_zero hR_meas hR_prob
  refine htot.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [R]
  ring

end LogisticRegressionModel

end Papers.arxiv_2512_01790

end
