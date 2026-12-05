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

public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2512_01790.RiskCalculus

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional Expectation Disintegration Given $\mathcal{F}_n$

This module develops the one-step conditional expectation disintegration tools used in
Appendices A–D of Bernard Bercu, Luis Fredes, and Eméric Gbaguidi, *"An hybrid stochastic Newton
algorithm for logistic regression"* (`arXiv:2512.01790v1`):

- `LogisticRegressionModel.condExp_comp_indep_ae_eq`: for any $\mathcal{F}_n$-measurable random
  element $X$ and bounded measurable kernel $F$,
  $\mathbb{E}[F(X, \Phi_{n+1}, Y_{n+1}) \mid \mathcal{F}_n](\omega) =
  \int F(X(\omega), \Phi_1(\omega'), Y_1(\omega'))\,d\mathbb{P}(\omega')$ a.s.
- `LogisticRegressionModel.condExp_stochGradZ_ae_eq`:
  $\mathbb{E}[Z_{n+1} \mid \mathcal{F}_n] = \nabla G(\widehat{\theta}_n)$ a.s.
  (`main.tex`, Appendix A, Equation (27),
  `\label{hsna_conv_ps_eq8}`).
- `LogisticRegressionModel.condExp_stepWeightA_outerSelf_ae_eq`:
  $\mathbb{E}[a_{n+1}\Phi_{n+1}\Phi_{n+1}^T \mid \mathcal{F}_n] =
  \nabla^2 G(\widehat{\theta}_n)$ a.s. (Appendix B, Equation (90), `\label{hsna_th_rates_eq19b}`).
- `LogisticRegressionModel.condExp_stepWeightB_outerSelf_ae_eq`:
  $\mathbb{E}[b_{n+1}\Phi_{n+1}\Phi_{n+1}^T \mid \mathcal{F}_n] = \nabla^2 G(\theta) +
  \int (\pi(\langle \widehat{\theta}_n, \Phi_1\rangle) - \pi(\langle \theta, \Phi_1\rangle))^2
  \Phi_1 \Phi_1^T\,d\mathbb{P}$ a.s. (Appendix B, Equations (64) and (89),
  `\label{hsna_th_rates_eq8b2}` and `\label{hsna_th_rates_eq19}`).
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

/-! ### 1. One-Step Conditional Expectation Disintegration Given $\mathcal{F}_n$ -/

namespace LogisticRegressionModel

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)

/-- **Conditional expectation disintegration for adapted-independent pairs**: if $X$ is
$\mathcal{F}_n$-measurable and $F : \alpha \times \mathbb{R}^d \times \mathbb{R} \to E$ is
measurable and uniformly bounded, then
$\mathbb{E}[F(X, \Phi_{n+1}, Y_{n+1}) \mid \mathcal{F}_n](\omega) =
\int F(X(\omega), \Phi_1(\omega'), Y_1(\omega'))\,d\mathbb{P}(\omega')$ a.s. -/
theorem condExp_comp_indep_ae_eq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (n : ℕ) {X : Ω → α} (hX : Measurable[M.ℱ n] X)
    {F : α → EuclideanSpace ℝ (Fin d) → ℝ → E}
    (hF_meas : Measurable (fun p : α × (EuclideanSpace ℝ (Fin d) × ℝ) ↦ F p.1 p.2.1 p.2.2))
    {C : ℝ} (hF_bdd : ∀ a φ y, ‖F a φ y‖ ≤ C) :
    M.μ[fun ω ↦ F (X ω) (M.Φ (n + 1) ω) (M.Y (n + 1) ω) | M.ℱ n] =ᵐ[M.μ]
      fun ω ↦ ∫ ω', F (X ω) (M.Φ 1 ω') (M.Y 1 ω') ∂M.μ := by
  let Yp : Ω → EuclideanSpace ℝ (Fin d) × ℝ := fun ω ↦ (M.Φ (n + 1) ω, M.Y (n + 1) ω)
  let Yp₁ : Ω → EuclideanSpace ℝ (Fin d) × ℝ := fun ω ↦ (M.Φ 1 ω, M.Y 1 ω)
  have hYp_meas : Measurable Yp := (M.measurable_Φ_ambient n).prodMk (M.measurable_Y_ambient n)
  have hYp₁_meas : Measurable Yp₁ := (M.measurable_Φ_ambient 0).prodMk (M.measurable_Y_ambient 0)
  let Φ_int : α → E := fun a ↦ ∫ y, F a y.1 y.2 ∂(M.μ.map Yp₁)
  have hΦ_int_sm : StronglyMeasurable Φ_int :=
    hF_meas.stronglyMeasurable.integral_prod_right'
  have hg_eq : ∀ ω : Ω, (∫ ω', F (X ω) (M.Φ 1 ω') (M.Y 1 ω') ∂M.μ) = Φ_int (X ω) := fun ω ↦ by
    dsimp only [Φ_int]
    have hF_y : Measurable (fun y : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (X ω) y.1 y.2) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    exact (integral_map hYp₁_meas.aemeasurable hF_y.aestronglyMeasurable).symm
  have hf_int : Integrable (fun ω ↦ F (X ω) (M.Φ (n + 1) ω) (M.Y (n + 1) ω)) M.μ := by
    refine Integrable.of_bound
      (hF_meas.comp ((hX.mono (M.ℱ.le n) le_rfl).prodMk hYp_meas)).aestronglyMeasurable
      C (.of_forall fun ω ↦ hF_bdd _ _ _)
  have hg_int : Integrable (fun ω ↦ ∫ ω', F (X ω) (M.Φ 1 ω') (M.Y 1 ω') ∂M.μ) M.μ := by
    simp only [hg_eq]
    refine Integrable.of_bound
      (hΦ_int_sm.comp_measurable (hX.mono (M.ℱ.le n) le_rfl)).aestronglyMeasurable
      (max C 0) (.of_forall fun ω ↦ ?_)
    dsimp only [Φ_int]
    calc ‖∫ y, F (X ω) y.1 y.2 ∂(M.μ.map Yp₁)‖
        ≤ ∫ _, max C 0 ∂(M.μ.map Yp₁) :=
          (norm_integral_le_integral_norm _).trans
            (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
              (.of_forall fun y ↦ (hF_bdd _ _ _).trans (le_max_left C 0)))
      _ = ∫ _, max C 0 ∂M.μ :=
          integral_map hYp₁_meas.aemeasurable aestronglyMeasurable_const
      _ = max C 0 := by simp [integral_const]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (M.ℱ.le n) hf_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) ?_).symm
  · let Z : Ω → ℝ × α := fun ω ↦ (s.indicator (fun _ ↦ (1 : ℝ)) ω, X ω)
    have hZ_meas : Measurable[M.ℱ n] Z :=
      (measurable_const.indicator hs).prodMk hX
    have hindep_ZY : IndepFun Z Yp M.μ :=
      indep_of_indep_of_le (M.indep_pair n).symm hZ_meas.comap_le le_rfl
    have hZ_amb : Measurable Z := hZ_meas.mono (M.ℱ.le n) le_rfl
    have hprod_map : M.μ.map (fun ω ↦ (Z ω, Yp ω)) = (M.μ.map Z).prod (M.μ.map Yp) :=
      (indepFun_iff_map_prod_eq_prod_map_map hZ_amb.aemeasurable hYp_meas.aemeasurable).mp hindep_ZY
    have hmap_eq : M.μ.map Yp = M.μ.map Yp₁ := (M.identDistrib_pair n).map_eq
    let G_prod : (ℝ × α) × (EuclideanSpace ℝ (Fin d) × ℝ) → E :=
      fun q ↦ q.1.1 • F q.1.2 q.2.1 q.2.2
    have hG_meas : Measurable G_prod :=
      measurable_fst.fst.smul (hF_meas.comp (measurable_fst.snd.prodMk measurable_snd))
    have hG_int : Integrable G_prod ((M.μ.map Z).prod (M.μ.map Yp₁)) := by
      have h_ind_int : Integrable (fun ω ↦ G_prod (Z ω, Yp ω)) M.μ := by
        have heq : (fun ω ↦ G_prod (Z ω, Yp ω)) =
            s.indicator (fun ω ↦ F (X ω) (M.Φ (n + 1) ω) (M.Y (n + 1) ω)) := by
          ext ω
          by_cases hω : ω ∈ s <;> simp [G_prod, Z, Yp, hω]
        rw [heq]
        exact hf_int.indicator (M.ℱ.le n s hs)
      rw [← hmap_eq, ← hprod_map]
      exact (integrable_map_measure hG_meas.aestronglyMeasurable
        (hZ_amb.prodMk hYp_meas).aemeasurable).mpr h_ind_int
    calc ∫ ω in s, (∫ ω', F (X ω) (M.Φ 1 ω') (M.Y 1 ω') ∂M.μ) ∂M.μ
        = ∫ ω, s.indicator (fun ω' ↦ ∫ ω'', F (X ω') (M.Φ 1 ω'') (M.Y 1 ω'') ∂M.μ) ω ∂M.μ :=
          (integral_indicator (M.ℱ.le n s hs)).symm
      _ = ∫ ω, (Z ω).1 • Φ_int (Z ω).2 ∂M.μ := by
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          by_cases hω : ω ∈ s <;> simp [Z, hg_eq, hω]
      _ = ∫ z, z.1 • Φ_int z.2 ∂(M.μ.map Z) :=
          (integral_map hZ_amb.aemeasurable
            ((measurable_fst.stronglyMeasurable).smul
              (hΦ_int_sm.comp_measurable measurable_snd)).aestronglyMeasurable).symm
      _ = ∫ z, (∫ y, G_prod (z, y) ∂(M.μ.map Yp₁)) ∂(M.μ.map Z) := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          dsimp only [G_prod, Φ_int]
          rw [integral_smul]
      _ = ∫ q, G_prod q ∂((M.μ.map Z).prod (M.μ.map Yp₁)) :=
          (integral_prod G_prod hG_int).symm
      _ = ∫ q, G_prod q ∂(M.μ.map (fun ω ↦ (Z ω, Yp ω))) := by
          rw [hprod_map, hmap_eq]
      _ = ∫ ω, G_prod (Z ω, Yp ω) ∂M.μ :=
          integral_map (hZ_amb.prodMk hYp_meas).aemeasurable hG_meas.aestronglyMeasurable
      _ = ∫ ω, s.indicator (fun ω' ↦ F (X ω') (M.Φ (n + 1) ω') (M.Y (n + 1) ω')) ω ∂M.μ := by
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          by_cases hω : ω ∈ s <;> simp [G_prod, Z, Yp, hω]
      _ = ∫ ω in s, F (X ω) (M.Φ (n + 1) ω) (M.Y (n + 1) ω) ∂M.μ :=
          integral_indicator (M.ℱ.le n s hs)
  · simp only [hg_eq]
    exact (hΦ_int_sm.comp_measurable hX).aestronglyMeasurable

private lemma measurable_clipped_residual {d : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      Real.sigmoid ⟪p.1, p.2.1⟫ - max (-1) (min 1 p.2.2)) :=
  ((by fun_prop : Continuous Real.sigmoid).measurable.comp
    (continuous_fst.inner (continuous_fst.comp continuous_snd)).measurable).sub
    ((measurable_const :
        Measurable fun _ : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          (-1 : ℝ)).max
      ((measurable_const :
          Measurable fun _ : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
            (1 : ℝ)).min (measurable_snd.comp measurable_snd)))

private lemma continuous_outerSelf {d : ℕ} :
    Continuous (outerSelf : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
  continuous_matrix fun i j ↦
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))

private lemma measurable_clipped_outerSelf {d : ℕ} (B : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      if ‖p.2.1‖ ≤ B then outerSelf p.2.1 else 0) :=
  Measurable.ite (measurableSet_le
    (continuous_norm.comp (continuous_fst.comp continuous_snd)).measurable measurable_const)
    (continuous_outerSelf.measurable.comp (measurable_fst.comp measurable_snd)) measurable_const

/-- **Conditional expectation of the stochastic gradient**
(`main.tex`, Appendix A, Equation (27), `\label{hsna_conv_ps_eq8}`):
$\mathbb{E}[Z_{n+1} \mid \mathcal{F}_n] = \nabla G(\widehat{\theta}_n)$ a.s. -/
theorem condExp_stochGradZ_ae_eq (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    M.μ[stochGradZ M α β θ₀ n | M.ℱ n] =ᵐ[M.μ]
      fun ω ↦ M.gradG (thetaHat M α β θ₀ n ω) := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d) :=
    fun a φ y ↦ (Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)) •
      if ‖φ‖ ≤ M.d_Φ then φ else 0
  have hF_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        F p.1 p.2.1 p.2.2) := by
    have h2 : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          if ‖p.2.1‖ ≤ M.d_Φ then p.2.1 else 0) :=
      Measurable.ite (measurableSet_le
        (continuous_norm.comp (continuous_fst.comp continuous_snd)).measurable measurable_const)
        (measurable_fst.comp measurable_snd) measurable_const
    exact measurable_clipped_residual.smul h2
  have hF_bdd : ∀ a φ y, ‖F a φ y‖ ≤ 2 * M.d_Φ := fun a φ y ↦ by
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)| ≤ 2 := by
      rw [abs_le]
      constructor
      · linarith [Real.sigmoid_pos ⟪a, φ⟫,
          max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left (1 : ℝ) y)]
      · linarith [Real.sigmoid_lt_one ⟪a, φ⟫, le_max_left (-1 : ℝ) (min 1 y)]
    have h2 : ‖if ‖φ‖ ≤ M.d_Φ then φ else 0‖ ≤ M.d_Φ := by
      split_ifs with hφ
      · exact hφ
      · simp [M.d_Φ_pos.le]
    exact mul_le_mul h1 h2 (norm_nonneg _) zero_le_two
  have hclip : ∀ (k : ℕ) (a : EuclideanSpace ℝ (Fin d)), ∀ᵐ ω ∂M.μ,
      F a (M.Φ (k + 1) ω) (M.Y (k + 1) ω) =
        (Real.sigmoid ⟪a, M.Φ (k + 1) ω⟫ - M.Y (k + 1) ω) • M.Φ (k + 1) ω := by
    intro k a
    filter_upwards [M.norm_Φ_le_at k] with ω hω
    have hy := M.Y_mem_Icc k ω
    have hmy : max (-1 : ℝ) (min 1 (M.Y (k + 1) ω)) = M.Y (k + 1) ω := by
      rw [min_eq_right hy.2, max_eq_right (by linarith [hy.1])]
    simp [F, hmy, hω]
  have hce := M.condExp_comp_indep_ae_eq n
    ((stronglyAdapted_iterates M θ₀ α β).1 n).measurable hF_meas hF_bdd
  have hlhs : stochGradZ M α β θ₀ n =ᵐ[M.μ]
      fun ω ↦ F (thetaHat M α β θ₀ n ω) (M.Φ (n + 1) ω) (M.Y (n + 1) ω) := by
    filter_upwards [M.norm_Φ_le_at n] with ω hω
    have hy := M.Y_mem_Icc n ω
    have hmy : max (-1 : ℝ) (min 1 (M.Y (n + 1) ω)) = M.Y (n + 1) ω := by
      rw [min_eq_right hy.2, max_eq_right (by linarith [hy.1])]
    simp [F, stochGradZ_def, hmy, hω]
  refine (condExp_congr_ae hlhs).trans ?_
  filter_upwards [hce] with ω hω
  rw [hω, gradG_def]
  exact integral_congr_ae (hclip 0 (thetaHat M α β θ₀ n ω))

/-- **Conditional expectation of the natural Hessian outer product**
(`main.tex`, Appendix B, Equation (90),
`\label{hsna_th_rates_eq19b}`):
$\mathbb{E}[a_{n+1}\Phi_{n+1}\Phi_{n+1}^T \mid \mathcal{F}_n] = \nabla^2 G(\widehat{\theta}_n)$ a.s.
-/
theorem condExp_stepWeightA_outerSelf_ae_eq (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    M.μ[fun ω ↦ stepWeightA M α β θ₀ n ω • outerSelf (M.Φ (n + 1) ω) | M.ℱ n] =ᵐ[M.μ]
      fun ω ↦ M.hessianG (thetaHat M α β θ₀ n ω) := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      Matrix (Fin d) (Fin d) ℝ :=
    fun a φ _ ↦ logisticVar ⟪a, φ⟫ • if ‖φ‖ ≤ M.d_Φ then outerSelf φ else 0
  have hlv : Continuous logisticVar := by
    have heq : logisticVar = fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x) :=
      funext logisticVar_def
    rw [heq]
    fun_prop
  have hF_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        F p.1 p.2.1 p.2.2) :=
    (hlv.measurable.comp
      (continuous_fst.inner (continuous_fst.comp continuous_snd)).measurable).smul
      (measurable_clipped_outerSelf M.d_Φ)
  have hF_bdd : ∀ a φ y, ‖F a φ y‖ ≤ (1 / 4 : ℝ) * M.d_Φ ^ 2 := fun a φ _ ↦ by
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (logisticVar_nonneg _)]
    have h2 : ‖if ‖φ‖ ≤ M.d_Φ then outerSelf φ else 0‖ ≤ M.d_Φ ^ 2 := by
      split_ifs with hφ
      · exact (norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hφ 2)
      · simp [sq_nonneg M.d_Φ]
    exact mul_le_mul (logisticVar_le_quarter _) h2 (norm_nonneg _) (by norm_num)
  have hclip : ∀ (k : ℕ) (a : EuclideanSpace ℝ (Fin d)), ∀ᵐ ω ∂M.μ,
      F a (M.Φ (k + 1) ω) (M.Y (k + 1) ω) =
        logisticVar ⟪a, M.Φ (k + 1) ω⟫ • outerSelf (M.Φ (k + 1) ω) := by
    intro k a
    filter_upwards [M.norm_Φ_le_at k] with ω hω
    simp [F, hω]
  have hce := M.condExp_comp_indep_ae_eq n
    ((stronglyAdapted_iterates M θ₀ α β).1 n).measurable hF_meas hF_bdd
  have hlhs : (fun ω ↦ stepWeightA M α β θ₀ n ω • outerSelf (M.Φ (n + 1) ω)) =ᵐ[M.μ]
      fun ω ↦ F (thetaHat M α β θ₀ n ω) (M.Φ (n + 1) ω) (M.Y (n + 1) ω) := by
    filter_upwards [M.norm_Φ_le_at n] with ω hω
    simp [F, stepWeightA_def, hω]
  refine (condExp_congr_ae hlhs).trans ?_
  filter_upwards [hce] with ω hω
  rw [hω, hessianG_def]
  exact integral_congr_ae (hclip 0 (thetaHat M α β θ₀ n ω))

/-- **Conditional expectation decomposition for the stochastic gradient outer product**
(`main.tex`, Appendix B, Equations (64) and (89),
`\label{hsna_th_rates_eq8b2}` and `\label{hsna_th_rates_eq19}`):
$\mathbb{E}[b_{n+1}\Phi_{n+1}\Phi_{n+1}^T \mid \mathcal{F}_n] = \nabla^2 G(\theta) +
\int (\pi(\langle \widehat{\theta}_n, \Phi_1\rangle) - \pi(\langle \theta, \Phi_1\rangle))^2
\Phi_1 \Phi_1^T\,d\mathbb{P}$ a.s. -/
theorem condExp_stepWeightB_outerSelf_ae_eq (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    M.μ[fun ω ↦ stepWeightB M α β θ₀ n ω • outerSelf (M.Φ (n + 1) ω) | M.ℱ n] =ᵐ[M.μ]
      fun ω ↦ M.hessianG M.θ +
        ∫ ω', (Real.sigmoid ⟪thetaHat M α β θ₀ n ω, M.Φ 1 ω'⟫ -
          Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 • outerSelf (M.Φ 1 ω') ∂M.μ := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      Matrix (Fin d) (Fin d) ℝ :=
    fun a φ y ↦ (Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)) ^ 2 •
      if ‖φ‖ ≤ M.d_Φ then outerSelf φ else 0
  have hF_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        F p.1 p.2.1 p.2.2) :=
    (measurable_clipped_residual.pow_const 2).smul (measurable_clipped_outerSelf M.d_Φ)
  have hF_bdd : ∀ a φ y, ‖F a φ y‖ ≤ 4 * M.d_Φ ^ 2 := fun a φ y ↦ by
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)| ≤ 2 := by
      rw [abs_le]
      constructor
      · linarith [Real.sigmoid_pos ⟪a, φ⟫,
          max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left (1 : ℝ) y)]
      · linarith [Real.sigmoid_lt_one ⟪a, φ⟫, le_max_left (-1 : ℝ) (min 1 y)]
    have hsq_le : (Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)) ^ 2 ≤ 4 := by
      rw [← sq_abs]
      exact (sq_le_sq' (by linarith [abs_nonneg (Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y))])
        habs).trans (by norm_num)
    have h2 : ‖if ‖φ‖ ≤ M.d_Φ then outerSelf φ else 0‖ ≤ M.d_Φ ^ 2 := by
      split_ifs with hφ
      · exact (norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hφ 2)
      · simp [sq_nonneg M.d_Φ]
    exact mul_le_mul hsq_le h2 (norm_nonneg _) zero_le_four
  have hclip : ∀ (k : ℕ) (a : EuclideanSpace ℝ (Fin d)), ∀ᵐ ω ∂M.μ,
      F a (M.Φ (k + 1) ω) (M.Y (k + 1) ω) =
        (Real.sigmoid ⟪a, M.Φ (k + 1) ω⟫ - M.Y (k + 1) ω) ^ 2 • outerSelf (M.Φ (k + 1) ω) := by
    intro k a
    filter_upwards [M.norm_Φ_le_at k] with ω hω
    have hy := M.Y_mem_Icc k ω
    have hmy : max (-1 : ℝ) (min 1 (M.Y (k + 1) ω)) = M.Y (k + 1) ω := by
      rw [min_eq_right hy.2, max_eq_right (by linarith [hy.1])]
    simp [F, hmy, hω]
  have hce := M.condExp_comp_indep_ae_eq n
    ((stronglyAdapted_iterates M θ₀ α β).1 n).measurable hF_meas hF_bdd
  have hlhs : (fun ω ↦ stepWeightB M α β θ₀ n ω • outerSelf (M.Φ (n + 1) ω)) =ᵐ[M.μ]
      fun ω ↦ F (thetaHat M α β θ₀ n ω) (M.Φ (n + 1) ω) (M.Y (n + 1) ω) := by
    filter_upwards [M.norm_Φ_le_at n] with ω hω
    have hy := M.Y_mem_Icc n ω
    have hmy : max (-1 : ℝ) (min 1 (M.Y (n + 1) ω)) = M.Y (n + 1) ω := by
      rw [min_eq_right hy.2, max_eq_right (by linarith [hy.1])]
    simp [F, stepWeightB_def, hmy, hω]
  refine (condExp_congr_ae hlhs).trans ?_
  filter_upwards [hce] with ω hω
  rw [hω, integral_congr_ae (hclip 0 (thetaHat M α β θ₀ n ω))]
  simp only [zero_add]
  let h := thetaHat M α β θ₀ n ω
  have hsig_θ_int : Integrable
      (fun ω' ↦ (Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω') ^ 2 • outerSelf (M.Φ 1 ω')) M.μ := by
    have h1 : StronglyMeasurable (fun ω' ↦ ⟪M.θ, M.Φ 1 ω'⟫) :=
      stronglyMeasurable_const.inner (M.stronglyMeasurable_Φ_ambient 0)
    have h2 : StronglyMeasurable (fun ω' ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) :=
      (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable h1
    refine Integrable.of_bound
      (((h2.sub (M.stronglyMeasurable_Y_ambient 0)).pow 2).smul
        (continuous_outerSelf.comp_stronglyMeasurable
          (M.stronglyMeasurable_Φ_ambient 0))).aestronglyMeasurable
      (4 * M.d_Φ ^ 2) ?_
    filter_upwards [M.norm_Φ_le] with ω' hω'
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hy := M.Y_mem_Icc 0 ω'
    have habs : |Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω'| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [Real.sigmoid_pos ⟪M.θ, M.Φ 1 ω'⟫,
        Real.sigmoid_lt_one ⟪M.θ, M.Φ 1 ω'⟫, hy.1, hy.2]
    have hsq_le : (Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω') ^ 2 ≤ 4 := by
      rw [← sq_abs]
      exact (sq_le_sq' (by linarith [abs_nonneg (Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω')])
        habs).trans (by norm_num)
    exact mul_le_mul hsq_le
      ((norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hω' 2))
      (norm_nonneg _) zero_le_four
  have hdiff_sq_int : Integrable
      (fun ω' ↦ (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 •
        outerSelf (M.Φ 1 ω')) M.μ := by
    have h1 : StronglyMeasurable (fun ω' ↦ ⟪h, M.Φ 1 ω'⟫) :=
      stronglyMeasurable_const.inner (M.stronglyMeasurable_Φ_ambient 0)
    have h2 : StronglyMeasurable (fun ω' ↦ ⟪M.θ, M.Φ 1 ω'⟫) :=
      stronglyMeasurable_const.inner (M.stronglyMeasurable_Φ_ambient 0)
    have hs1 : StronglyMeasurable (fun ω' ↦ Real.sigmoid ⟪h, M.Φ 1 ω'⟫) :=
      (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable h1
    have hs2 : StronglyMeasurable (fun ω' ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) :=
      (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable h2
    refine Integrable.of_bound
      (((hs1.sub hs2).pow 2).smul
        (continuous_outerSelf.comp_stronglyMeasurable
          (M.stronglyMeasurable_Φ_ambient 0))).aestronglyMeasurable
      (4 * M.d_Φ ^ 2) ?_
    filter_upwards [M.norm_Φ_le] with ω' hω'
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [Real.sigmoid_pos ⟪h, M.Φ 1 ω'⟫, Real.sigmoid_lt_one ⟪h, M.Φ 1 ω'⟫,
        Real.sigmoid_pos ⟪M.θ, M.Φ 1 ω'⟫, Real.sigmoid_lt_one ⟪M.θ, M.Φ 1 ω'⟫]
    have hsq_le : (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 ≤ 4 := by
      rw [← sq_abs]
      exact (sq_le_sq' (by linarith [abs_nonneg (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ -
        Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫)]) habs).trans (by norm_num)
    exact mul_le_mul hsq_le
      ((norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hω' 2))
      (norm_nonneg _) zero_le_four
  have hcross_int : Integrable
      (fun ω' ↦ (2 * (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) *
        (Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω')) • outerSelf (M.Φ 1 ω')) M.μ := by
    have h1 : StronglyMeasurable (fun ω' ↦ ⟪h, M.Φ 1 ω'⟫) :=
      stronglyMeasurable_const.inner (M.stronglyMeasurable_Φ_ambient 0)
    have h2 : StronglyMeasurable (fun ω' ↦ ⟪M.θ, M.Φ 1 ω'⟫) :=
      stronglyMeasurable_const.inner (M.stronglyMeasurable_Φ_ambient 0)
    have hs1 : StronglyMeasurable (fun ω' ↦ Real.sigmoid ⟪h, M.Φ 1 ω'⟫) :=
      (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable h1
    have hs2 : StronglyMeasurable (fun ω' ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) :=
      (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable h2
    refine Integrable.of_bound
      ((((hs1.sub hs2).const_mul 2).mul (hs2.sub (M.stronglyMeasurable_Y_ambient 0))).smul
        (continuous_outerSelf.comp_stronglyMeasurable
          (M.stronglyMeasurable_Φ_ambient 0))).aestronglyMeasurable
      (8 * M.d_Φ ^ 2) ?_
    filter_upwards [M.norm_Φ_le] with ω' hω'
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    have habs1 : |Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [Real.sigmoid_pos ⟪h, M.Φ 1 ω'⟫, Real.sigmoid_lt_one ⟪h, M.Φ 1 ω'⟫,
        Real.sigmoid_pos ⟪M.θ, M.Φ 1 ω'⟫, Real.sigmoid_lt_one ⟪M.θ, M.Φ 1 ω'⟫]
    have hy := M.Y_mem_Icc 0 ω'
    have habs2 : |Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω'| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [Real.sigmoid_pos ⟪M.θ, M.Φ 1 ω'⟫,
        Real.sigmoid_lt_one ⟪M.θ, M.Φ 1 ω'⟫, hy.1, hy.2]
    have h2_le : 2 * |Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫| *
        |Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω'| ≤ 8 := by
      nlinarith [abs_nonneg (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫),
        abs_nonneg (Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω')]
    exact mul_le_mul h2_le
      ((norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hω' 2))
      (norm_nonneg _) (by norm_num)
  have hcross_zero :
      ∫ ω', (2 * (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) *
        (Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω')) • outerSelf (M.Φ 1 ω') ∂M.μ = 0 := by
    ext i j
    let ev : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun A ↦ A i j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        cont := (continuous_apply j).comp (continuous_apply i) }
    have hcv := (ev.integral_comp_comm hcross_int).symm
    change ev (∫ ω', (2 * (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) *
        (Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω')) • outerSelf (M.Φ 1 ω') ∂M.μ) = 0
    rw [hcv]
    change ∫ ω', ((2 * (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) *
        (Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω')) • outerSelf (M.Φ 1 ω')) i j ∂M.μ = 0
    simp only [Matrix.smul_apply, outerSelf_apply, smul_eq_mul]
    have h𝒢_le : (M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance) ≤ ‹MeasurableSpace Ω› :=
      sup_le (M.ℱ.le 0) (M.measurable_Φ_ambient 0).comap_le
    have hΦ_meas : Measurable[M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] (M.Φ 1) :=
      Measurable.mono (comap_measurable (M.Φ 1)) le_sup_right le_rfl
    have hs1_meas : Measurable[M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance]
        (fun ω' ↦ Real.sigmoid ⟪h, M.Φ 1 ω'⟫) :=
      (by fun_prop : Continuous Real.sigmoid).measurable.comp
        ((continuous_const.inner continuous_id :
          Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪h, v⟫).measurable.comp hΦ_meas)
    have hs2_meas : Measurable[M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance]
        (fun ω' ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) :=
      (by fun_prop : Continuous Real.sigmoid).measurable.comp
        ((continuous_const.inner continuous_id :
          Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪M.θ, v⟫).measurable.comp hΦ_meas)
    let coeff : Ω → ℝ := fun ω' ↦
      2 * (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) *
        ((M.Φ 1 ω').ofLp i * (M.Φ 1 ω').ofLp j)
    have hcoeff_sm :
        StronglyMeasurable[M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] coeff := by
      have hci : Measurable[M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance]
          (fun ω' ↦ (M.Φ 1 ω').ofLp i) :=
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hΦ_meas
      have hcj : Measurable[M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance]
          (fun ω' ↦ (M.Φ 1 ω').ofLp j) :=
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hΦ_meas
      exact (((measurable_const.mul (hs1_meas.sub hs2_meas)).mul
        (hci.mul hcj))).stronglyMeasurable
    have hcoeff_bdd : ∀ᵐ ω' ∂M.μ, ‖coeff ω'‖ ≤ 4 * M.d_Φ ^ 2 := by
      filter_upwards [M.norm_Φ_le] with ω' hω'
      dsimp only [coeff]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
      have h1 : |Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [Real.sigmoid_pos ⟪h, M.Φ 1 ω'⟫, Real.sigmoid_lt_one ⟪h, M.Φ 1 ω'⟫,
          Real.sigmoid_pos ⟪M.θ, M.Φ 1 ω'⟫, Real.sigmoid_lt_one ⟪M.θ, M.Φ 1 ω'⟫]
      have hi_le : |(M.Φ 1 ω').ofLp i| ≤ M.d_Φ := by
        have h := PiLp.norm_apply_le (M.Φ 1 ω') i
        rw [Real.norm_eq_abs] at h
        exact h.trans hω'
      have hj_le : |(M.Φ 1 ω').ofLp j| ≤ M.d_Φ := by
        have h := PiLp.norm_apply_le (M.Φ 1 ω') j
        rw [Real.norm_eq_abs] at h
        exact h.trans hω'
      have h2 : |(M.Φ 1 ω').ofLp i * (M.Φ 1 ω').ofLp j| ≤ M.d_Φ ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul hi_le hj_le (abs_nonneg _) M.d_Φ_pos.le
      exact mul_le_mul (by linarith) h2 (abs_nonneg _) zero_le_four
    have hY_int : Integrable (M.Y 1) M.μ :=
      Integrable.of_bound (M.stronglyMeasurable_Y_ambient 0).aestronglyMeasurable 1
        (.of_forall fun ω' ↦ by rw [Real.norm_eq_abs]; exact M.abs_Y_le_one 0 ω')
    have hs2_int : Integrable (fun ω' ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) M.μ :=
      Integrable.of_bound (hs2_meas.stronglyMeasurable.mono h𝒢_le).aestronglyMeasurable 1
        (.of_forall fun ω' ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.sigmoid_pos _)]
          exact (Real.sigmoid_lt_one _).le)
    have hps : Integrable (fun ω' ↦ coeff ω' * Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) M.μ :=
      hs2_int.bdd_mul (hcoeff_sm.mono h𝒢_le).aestronglyMeasurable hcoeff_bdd
    have hpY : Integrable (fun ω' ↦ coeff ω' * M.Y 1 ω') M.μ :=
      hY_int.bdd_mul (hcoeff_sm.mono h𝒢_le).aestronglyMeasurable hcoeff_bdd
    have hdiff : (fun ω' ↦ 2 * (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) *
          (Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω') *
          ((M.Φ 1 ω').ofLp i * (M.Φ 1 ω').ofLp j)) =
        (fun ω' ↦ coeff ω' * Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) -
          fun ω' ↦ coeff ω' * M.Y 1 ω' := by
      ext ω'; simp only [Pi.sub_apply, coeff]; ring
    rw [hdiff]
    change ∫ ω', (coeff ω' * Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - coeff ω' * M.Y 1 ω') ∂M.μ = 0
    have hL_ce := integral_condExp (μ := M.μ)
      (m := M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance) h𝒢_le
      (f := fun ω' ↦ coeff ω' * Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫)
    have hR_ce := integral_condExp (μ := M.μ)
      (m := M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance) h𝒢_le
      (f := fun ω' ↦ coeff ω' * M.Y 1 ω')
    rw [integral_sub hps hpY, ← hL_ce, ← hR_ce]
    have h1 := condExp_mul_of_stronglyMeasurable_left hcoeff_sm hps hs2_int
    have h2 := condExp_mul_of_stronglyMeasurable_left hcoeff_sm hpY hY_int
    have h3 := M.condExp_Y 0
    have heq : ∫ ω', M.μ[fun ω'' ↦ coeff ω'' * Real.sigmoid ⟪M.θ, M.Φ 1 ω''⟫ |
          M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] ω' ∂M.μ =
        ∫ ω', M.μ[fun ω'' ↦ coeff ω'' * M.Y 1 ω'' |
          M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] ω' ∂M.μ := by
      refine integral_congr_ae ?_
      filter_upwards [h1, h2, h3] with ω' ha hb hc
      simp only [zero_add] at hc
      change M.μ[coeff * (fun ω'' ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω''⟫) |
          M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] ω' =
        M.μ[coeff * M.Y 1 |
          M.ℱ 0 ⊔ MeasurableSpace.comap (M.Φ 1) inferInstance] ω'
      rw [ha, hb]
      simp only [Pi.mul_apply]
      rw [hc, condExp_of_stronglyMeasurable h𝒢_le hs2_meas.stronglyMeasurable hs2_int]
    linarith
  have hsplit : ∀ ω', (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - M.Y 1 ω') ^ 2 • outerSelf (M.Φ 1 ω') =
      ((Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω') ^ 2 • outerSelf (M.Φ 1 ω') +
        (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 •
          outerSelf (M.Φ 1 ω')) +
      (2 * (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) *
        (Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω')) • outerSelf (M.Φ 1 ω') := by
    intro ω'
    simp only [← add_smul]
    congr 1
    dsimp only [h]
    ring
  change ∫ ω', (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - M.Y 1 ω') ^ 2 • outerSelf (M.Φ 1 ω') ∂M.μ =
    M.hessianG M.θ +
      ∫ ω', (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 •
        outerSelf (M.Φ 1 ω') ∂M.μ
  rw [integral_congr_ae (.of_forall hsplit),
    integral_add (f := fun ω' ↦
      (Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫ - M.Y 1 ω') ^ 2 • outerSelf (M.Φ 1 ω') +
        (Real.sigmoid ⟪h, M.Φ 1 ω'⟫ - Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 •
          outerSelf (M.Φ 1 ω')) (hsig_θ_int.add hdiff_sq_int) hcross_int,
    hcross_zero, add_zero, integral_add hsig_θ_int hdiff_sq_int,
    ← sigmaMatrix_def, M.sigmaMatrix_eq_hessianG_theta]

end LogisticRegressionModel

end Papers.arxiv_2512_01790

end
