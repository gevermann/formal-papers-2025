module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyang Zhao, Haoxian Chen, Ji Zhang, David
   D. Yao, Wenpin Tang, "Score as Action: Fine-Tuning Diffusion Generative Models by
   Continuous-time Reinforcement Learning", arXiv:2502.01819 (v1),
   https://arxiv.org/abs/2502.01819. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01819.PolicyOptimization

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Probability.StochasticCalculus.MultiGirsanov.Basic
import PaperLib.Probability.StochasticCalculus.MultiGirsanov.ExponentialMartingale
import PaperLib.Probability.StochasticCalculus.MultiIto
import Papers.arxiv_2502_01819.ScoreAsAction
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Intended-Domain Non-Vacuity Witnesses for Policy Gradient and Policy Optimization

This module constructs concrete, non-degenerate intended-domain witnesses on
`MultiWienerSpace (Fin 2)` ($d = 2$, $T = 1$) instantiating the continuous-time TRPO/PPO
performance-approximation difference bound from `Papers.arxiv_2502_01819.PolicyOptimization` and
the continuous-time policy gradient / gradient-matching theorems from
`Papers.arxiv_2502_01819.PolicyGradient`, derived from *Score as Action: Fine-Tuning Diffusion
Generative Models by Continuous-time Reinforcement Learning* (`arXiv:2502.01819v1`) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2502_01819.benchmarkReward2D`, `Papers.arxiv_2502_01819.benchmarkQValue2D`:
  Concrete bounded terminal reward and continuous-time $q$-value benchmark functions on
  $\mathbb{R}^2$.
* `Papers.arxiv_2502_01819.exists_nondegenerate_policyOptimization_witness_dim2`:
  Joint intended-domain non-vacuity witness on `MultiWienerSpace (Fin 2)` instantiating
  `abs_value_sub_localApprox_le_mul_sqrt_klDiv` with Girsanov-tilted path measure, distinct
  distributions, strictly positive bounded terminal KL, nonzero policy KL, and centered nonzero
  $q$-value.
* `Papers.arxiv_2502_01819.exists_nondegenerate_policyGradient_witness`:
  Joint non-degenerate intended-domain witness instantiating
  `hasDerivAt_policyPerformance_eq_policyGradient`,
  `hasDerivAt_localApproxObjective_eq_policyGradient`, and
  `hasDerivAt_localApproxObjective_eq_policyPerformance` with nonzero policy-performance
  derivative.

## Source correspondence

* Section 4.1 (`CRL4DM_arxiv.tex`, lines 577–635).
* Section 4.2 and Appendix B.3 (`CRL4DM_arxiv.tex`, lines 624–653,
  1073–1185).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Gradient Topology

namespace Papers.arxiv_2502_01819

/-! ### Joint Intended-Domain Non-Vacuity Witness on $\mathbb{R}^2$ -/

/-- Concrete bounded reward model $\mathrm{RM}(c, x) = (1 + \|x - c\|^2)^{-1}$ on
$\mathbb{R}^2$. -/
def benchmarkReward2D (c x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 + ‖x - c‖ ^ 2)⁻¹

theorem benchmarkReward2D_def (c x : EuclideanSpace ℝ (Fin 2)) :
    benchmarkReward2D c x = (1 + ‖x - c‖ ^ 2)⁻¹ := by rfl

@[simp, grind =]
theorem benchmarkReward2D_apply (c x : EuclideanSpace ℝ (Fin 2)) :
    benchmarkReward2D c x = (1 + ‖x - c‖ ^ 2)⁻¹ := by rfl

/-- Concrete bounded continuous-time $q$-value function
$q(t, x, a) = (1 + \|a\|^2)^{-1} \sin(\langle a, e_0\rangle)$ on $\mathbb{R}^2$, which is
non-constant, nonzero, and bounded in absolute value by $1$. -/
def benchmarkQValue2D (_t : ℝ) (_x a : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 + ‖a‖ ^ 2)⁻¹ * Real.sin ⟪a, EuclideanSpace.single 0 1⟫

theorem benchmarkQValue2D_def (t : ℝ) (x a : EuclideanSpace ℝ (Fin 2)) :
    benchmarkQValue2D t x a =
      (1 + ‖a‖ ^ 2)⁻¹ * Real.sin ⟪a, EuclideanSpace.single 0 1⟫ := by rfl

@[simp, grind =]
theorem benchmarkQValue2D_apply (t : ℝ) (x a : EuclideanSpace ℝ (Fin 2)) :
    benchmarkQValue2D t x a =
      (1 + ‖a‖ ^ 2)⁻¹ * Real.sin ⟪a, EuclideanSpace.single 0 1⟫ := by rfl

open scoped MatrixOrder in
private lemma map_toLp_of_map_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → Fin 2 → ℝ} (hY_meas : Measurable Y)
    (hY : P.map Y = Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
    (m : EuclideanSpace ℝ (Fin 2)) :
    P.map (fun ω ↦ m + WithLp.toLp 2 (Y ω)) =
      multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext x i; simp
  have hsqrt : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := CFC.sqrt_one
  have hcomp : (fun ω ↦ m + WithLp.toLp 2 (Y ω)) =
      (fun y : Fin 2 → ℝ ↦ m + WithLp.toLp 2 y) ∘ Y := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) hY_meas, hY,
    multivariateGaussian_eq_map_pi m (1 : Matrix (Fin 2) (Fin 2) ℝ), hsqrt, h1]
  rfl

private lemma measurable_multiWienerToLp (t : ℝ) :
    Measurable (fun ω : MultiWienerSpace (Fin 2) ↦
      WithLp.toLp 2 (fun k : Fin 2 ↦ multiWienerCoord k t.toNNReal ω)) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun k ↦
    (adapted_multiWienerCoord k t.toNNReal).stronglyMeasurable.measurable.mono
      ((multiWienerFiltration (Fin 2)).le _) le_rfl)

private lemma eq_of_withDensity_stdGaussian_eq {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (heq : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          (1 : Matrix (Fin 2) (Fin 2) ℝ)).withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          (1 : Matrix (Fin 2) (Fin 2) ℝ)).withDensity (fun x ↦ ENNReal.ofReal (g x))) : f = g := by
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hrn : (γ.withDensity fun x ↦ ENNReal.ofReal (f x)).rnDeriv γ =ᵐ[γ]
      (γ.withDensity fun x ↦ ENNReal.ofReal (g x)).rnDeriv γ := by rw [heq]
  have hf_rn := Measure.rnDeriv_withDensity γ (f := fun x ↦ ENNReal.ofReal (f x)) (by fun_prop)
  have hg_rn := Measure.rnDeriv_withDensity γ (f := fun x ↦ ENNReal.ofReal (g x)) (by fun_prop)
  have hae : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[γ] fun x ↦ ENNReal.ofReal (g x) :=
    hf_rn.symm.trans (hrn.trans hg_rn)
  have hγ :
      γ = volume.withDensity (fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal 0 1 x)) := by
    dsimp only [γ]
    rw [multivariateGaussian_eq_withDensity Matrix.PosDef.one 0, multivariateGaussianPDF_def]
  rw [Filter.EventuallyEq, hγ, ae_withDensity_iff (by fun_prop)] at hae
  have hvol : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume] fun x ↦ ENNReal.ofReal (g x) :=
    hae.mono fun x hx ↦ hx (ENNReal.ofReal_pos.mpr
      (multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 x)).ne'
  have hpt := (Continuous.ae_eq_iff_eq volume (ENNReal.continuous_ofReal.comp hf)
    (ENNReal.continuous_ofReal.comp hg)).mp hvol
  ext x; simpa [ENNReal.toReal_ofReal (hf0 x), ENNReal.toReal_ofReal (hg0 x)] using
    congrArg ENNReal.toReal (congrFun hpt x)

/-- Joint intended-domain non-vacuity witness for continuous-time score-as-action policy
optimization on `MultiWienerSpace (Fin 2)` ($d = 2, T = 1$): instantiates
`abs_value_sub_localApprox_le_mul_sqrt_klDiv` with Girsanov-tilted path measure `P_path` under
constant shift `(1/2, 0)`, distinct distributions `pTheta ≠ pHat`, `pHat ≠ pPre`, `pTheta ≠ pPre`,
strictly positive bounded terminal KL `0 < (klDiv pTheta pHat).toReal ≤ 1`, nonzero policy KL,
and centered nonzero $q$-value satisfying `HasBoundedRewardAndQ`. -/
theorem exists_nondegenerate_policyOptimization_witness_dim2 :
    let Q_path := multiWienerMeasure (Fin 2)
    let X : ℝ → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t ω ↦ WithLp.toLp 2 (fun k : Fin 2 ↦ multiWienerCoord k t.toNNReal ω)
    let μHat : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ 0
    let μ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ EuclideanSpace.single 0 (1 / 2 : ℝ)
    let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun _ ↦ 1
    let L_T : MultiWienerSpace (Fin 2) → ℝ := fun ω ↦ (1 / 2 : ℝ) * multiWienerCoord 0 1 ω
    let P_path := scoreGirsanovPathMeasure Q_path L_T g μ μHat 1 0 X
    let pHat := Q_path.map (X 1)
    let pTheta := P_path.map (X 1)
    let cNorm : ℝ := ∫ x, Real.exp (Real.sin (x 0)) ∂pHat
    let pPre := pHat.withDensity (fun x ↦ ENNReal.ofReal (cNorm⁻¹ * Real.exp (Real.sin (x 0))))
    let q : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ _ a ↦ (1 + ‖a - EuclideanSpace.single 0 (1 / 2 : ℝ)‖ ^ 2)⁻¹ *
        Real.sin ⟪a - EuclideanSpace.single 0 (1 / 2 : ℝ), EuclideanSpace.single 0 1⟫
    let π : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x a ↦ multivariateGaussianPDFReal (μ t x 0) (S t) a
    let πHat : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x a ↦ multivariateGaussianPDFReal (μHat t x 0) (S t) a
    HasBoundedRewardAndQ benchmarkReward2D q 1 ∧ benchmarkReward2D 0 0 = 1 ∧
      q 0 0 (EuclideanSpace.single 0 (1 / 2 + Real.pi / 2)) ≠ 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (∫ a, q t x a * π t x a) = 0) ∧
      pTheta ≠ pHat ∧ pHat ≠ pPre ∧ pTheta ≠ pPre ∧
      0 < (klDiv pTheta pHat).toReal ∧ (klDiv pTheta pHat).toReal ≤ 1 ∧
      0 < (∫ t in Set.Icc (0 : ℝ) 1, ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x 0)
        (exploratoryGaussianPolicy μHat S t x 0)).toReal ∂(P_path.map (X t))) ∧
      |terminalKLObjective benchmarkReward2D (1 / 2 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
          pHat pPre -
        localApproxObjective (terminalKLObjective benchmarkReward2D (1 / 2 : ℝ)
          (0 : EuclideanSpace ℝ (Fin 2)) pTheta pPre)
          πHat π q (fun t ↦ P_path.map (X t)) volume 1| ≤
        ((1 * Real.sqrt 2 + |(1 / 2 : ℝ)| * (1 + 2 * Real.sqrt 2)) * (1 * Real.sqrt 1) +
          1 * Real.sqrt (2 * 1)) *
          Real.sqrt (∫ t in Set.Icc (0 : ℝ) 1, ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x 0)
            (exploratoryGaussianPolicy μHat S t x 0)).toReal ∂(P_path.map (X t))) := by
  let Q_path := multiWienerMeasure (Fin 2)
  let X : ℝ → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t ω ↦ WithLp.toLp 2 (fun k : Fin 2 ↦ multiWienerCoord k t.toNNReal ω)
  let μHat : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ 0
  let μ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ EuclideanSpace.single 0 (1 / 2 : ℝ)
  let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let g : ℝ → ℝ := fun _ ↦ 1
  let L_T : MultiWienerSpace (Fin 2) → ℝ := fun ω ↦ (1 / 2 : ℝ) * multiWienerCoord 0 1 ω
  let L_tilde : MultiWienerSpace (Fin 2) → ℝ :=
    fun ω ↦ (1 / 2 : ℝ) * (multiWienerCoord 0 1 ω - (1 / 2 : ℝ))
  let P_path := scoreGirsanovPathMeasure Q_path L_T g μ μHat 1 0 X
  let m0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let q : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ _ a ↦ (1 + ‖a - m0‖ ^ 2)⁻¹ * Real.sin ⟪a - m0, EuclideanSpace.single 0 1⟫
  let cDrift : Fin 2 → ℝ := ![1 / 2, 0]
  let H : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun k _ _ ↦ cDrift k
  let ℱ := multiWienerFiltration (Fin 2)
  have hH_loc (k : Fin 2) : LocallyBrownianIntegrable ℱ Q_path (H k) :=
    ((brownianIntegrable_const_iff (P := Q_path)).mpr
      ⟨stronglyMeasurable_const, memLp_const (cDrift k)⟩).locallyBrownianIntegrable
  have hH_bdd (k : Fin 2) : ∀ s ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ ω, |H k s ω| ≤ (1 / 2 : ℝ) := by
    intro s _ _; fin_cases k <;> simp [H, cDrift]
  have hMG_prob : IsProbabilityMeasure (multiGirsanovMeasure H 1) :=
    isProbabilityMeasure_multiGirsanovMeasure hH_loc hH_bdd
  have h_norm_m0 : ‖m0‖ ^ 2 = (1 / 4 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [m0]; norm_num
  have h_lin_one (v : EuclideanSpace ℝ (Fin 2)) :
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := by
    ext i; simp [Matrix.toEuclideanLin]
  have h_energy_const (ω : MultiWienerSpace (Fin 2)) :
      (∫ t in Set.Icc (0 : ℝ) 1, ‖g (1 - t) • (μ t (X t ω) 0 - μHat t (X t ω) 0)‖ ^ 2) =
        (1 / 4 : ℝ) := by
    have hpt : ∀ t, ‖g (1 - t) • (μ t (X t ω) 0 - μHat t (X t ω) 0)‖ ^ 2 = (1 / 4 : ℝ) :=
      fun t ↦ by simp only [g, μ, μHat, one_smul, sub_zero]; exact h_norm_m0
    simp [hpt, Real.volume_real_Icc]
  have hP_eq_MG : P_path = multiGirsanovMeasure H 1 := by
    have h_ae : (fun ω ↦ ENNReal.ofReal (Real.exp (L_T ω - 2⁻¹ * ∫ t in Set.Icc (0 : ℝ) 1,
          ‖g (1 - t) • (μ t (X t ω) 0 - μHat t (X t ω) 0)‖ ^ 2))) =ᵐ[Q_path]
        fun ω ↦ ENNReal.ofReal (multiStochasticExp H 1 ω) := by
      filter_upwards [(multiStochasticExp_const_indist cDrift).ae_eq_eval 1] with ω hω
      rw [hω, h_energy_const ω]; congr 2
      simp only [Fin.sum_univ_two, cDrift, Matrix.cons_val_zero, Matrix.cons_val_one, L_T,
        NNReal.coe_one, mul_one]
      ring
    dsimp only [P_path]
    rw [scoreGirsanovPathMeasure_apply, withDensity_congr_ae h_ae, multiGirsanovMeasure_def,
      girsanovMeasure_def]
  have hP_prob : IsProbabilityMeasure P_path := hP_eq_MG ▸ hMG_prob
  have h_meas_log : AEMeasurable (fun ω ↦ L_T ω - 2⁻¹ * ∫ t in Set.Icc (0 : ℝ) 1,
      ‖g (1 - t) • (μ t (X t ω) 0 - μHat t (X t ω) 0)‖ ^ 2) Q_path := by
    simp_rw [h_energy_const]
    exact (((adapted_multiWienerCoord 0 1).stronglyMeasurable.measurable.mono
      (ℱ.le _) le_rfl).const_mul _).sub_const _ |>.aemeasurable
  have h_shift : ∀ᵐ ω ∂P_path, L_T ω = L_tilde ω + ∫ t in Set.Icc (0 : ℝ) 1,
      ‖g (1 - t) • (μ t (X t ω) 0 - μHat t (X t ω) 0)‖ ^ 2 :=
    ae_of_all _ fun ω ↦ by rw [h_energy_const ω]; dsimp only [L_T, L_tilde]; ring
  have hBM (k : Fin 2) := isFilteredPreBrownianReal_multiGirsanovDrift_of_bdd_on_Ioc hH_loc hH_bdd k
  have h_Ltilde_eq : L_tilde = fun ω ↦ (1 / 2 : ℝ) * multiGirsanovDrift H 1 0 1 ω := by
    ext ω; dsimp only [L_tilde]
    have hd := multiGirsanovDrift_const cDrift 1 0 1 ω
    simp only [cDrift, Matrix.cons_val_zero, min_self, NNReal.coe_one, mul_one] at hd; rw [hd]
  have h_law_drift0 : HasLaw (multiGirsanovDrift H 1 0 1) (gaussianReal 0 1) P_path := by
    rw [hP_eq_MG]; exact (hBM 0).1.toIsPreBrownianReal.hasLaw_eval 1
  have hL_tilde_int : Integrable L_tilde P_path := by
    rw [h_Ltilde_eq]
    exact ((h_law_drift0.memLp (memLp_id_gaussianReal 1)).integrable le_rfl).const_mul _
  have hL_tilde_zero : (∫ ω, L_tilde ω ∂P_path) = 0 := by
    rw [h_Ltilde_eq, integral_const_mul,
      ← integral_map h_law_drift0.aemeasurable aestronglyMeasurable_id (f := fun x : ℝ ↦ x),
      h_law_drift0.map_eq, integral_id_gaussianReal, mul_zero]
  have hE_int : Integrable (fun ω ↦ ∫ t in Set.Icc (0 : ℝ) 1,
      ‖g (1 - t) • (μ t (X t ω) 0 - μHat t (X t ω) 0)‖ ^ 2) P_path := by
    simp_rw [h_energy_const]; exact integrable_const _
  have hX_meas (t : ℝ) : Measurable (X t) := measurable_multiWienerToLp t
  have hpHat_eq : Q_path.map (X 1) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h_ind : iIndepFun (fun (k : Fin 2) ω ↦ multiWienerCoord k 1 ω) Q_path := by
      simpa [multiWienerCoord_zero] using iIndepFun_sub_multiWienerCoord (κ := Fin 2) (s := 0) (t :=
        1)
    have h_map_pi : Q_path.map (fun ω k ↦ multiWienerCoord k 1 ω) =
        Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := by
      rw [h_ind.map_fun_eq_pi_map fun k ↦
        ((adapted_multiWienerCoord k 1).stronglyMeasurable.measurable.mono
          (ℱ.le _) le_rfl).aemeasurable]
      congr 1; funext k
      have h_sub : (fun ω ↦ multiWienerCoord k 1 ω) =
          multiWienerCoord k 1 - multiWienerCoord k 0 := by
        ext ω; simp [multiWienerCoord_zero]
      change Q_path.map (fun ω ↦ multiWienerCoord k 1 ω) = _
      rw [h_sub]
      dsimp only [Q_path]
      simpa only [tsub_zero] using (hasLaw_sub_multiWienerCoord (κ := Fin 2) k zero_le_one).map_eq
    rw [show X 1 = fun ω ↦ (0 : EuclideanSpace ℝ (Fin 2)) +
        WithLp.toLp 2 (fun k ↦ multiWienerCoord k 1 ω) from by ext ω i; simp [X]]
    exact map_toLp_of_map_eq_pi (Measurable.of_eval fun k ↦
      (adapted_multiWienerCoord k 1).stronglyMeasurable.measurable.mono (ℱ.le _) le_rfl) h_map_pi 0
  have hpTheta_eq : P_path.map (X 1) = multivariateGaussian m0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h_ind : iIndepFun (fun (k : Fin 2) ω ↦ multiGirsanovDrift H 1 k 1 ω) P_path := by
      rw [hP_eq_MG]
      simpa [multiGirsanovDrift_zero] using
        iIndepFun_sub_multiGirsanovDrift_of_bdd_on_Ioc hH_loc hH_bdd zero_le_one
    have h_meas_d (k : Fin 2) : Measurable (fun ω ↦ multiGirsanovDrift H 1 k 1 ω) := by
      have h_eq : (fun ω ↦ multiGirsanovDrift H 1 k 1 ω) =
          fun ω ↦ multiWienerCoord k 1 ω - cDrift k := by
        ext ω; simpa [H] using multiGirsanovDrift_const cDrift 1 k 1 ω
      rw [h_eq]; exact ((adapted_multiWienerCoord k 1).stronglyMeasurable.measurable.mono
        (ℱ.le _) le_rfl).sub_const _
    have h_map_pi : P_path.map (fun ω k ↦ multiGirsanovDrift H 1 k 1 ω) =
        Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := by
      rw [h_ind.map_fun_eq_pi_map fun k ↦ (h_meas_d k).aemeasurable]
      congr 1; funext k; rw [hP_eq_MG]
      exact ((hBM k).1.toIsPreBrownianReal.hasLaw_eval 1).map_eq
    have hZ : X 1 = fun ω ↦ m0 + WithLp.toLp 2 (fun k ↦ multiGirsanovDrift H 1 k 1 ω) := by
      ext ω i
      have hd := multiGirsanovDrift_const cDrift 1 i 1 ω
      change multiGirsanovDrift H 1 i 1 ω =
        multiWienerCoord i 1 ω - cDrift i * (min 1 1 : ℝ≥0) at hd
      have hm0 : m0 i = cDrift i := by fin_cases i <;> simp [m0, cDrift]
      simp only [X, PiLp.add_apply, Real.toNNReal_one, hd, min_self, NNReal.coe_one, mul_one, hm0]
      ring
    rw [hZ]; exact map_toLp_of_map_eq_pi (Measurable.of_eval h_meas_d) h_map_pi m0
  let pHat := Q_path.map (X 1)
  let pTheta := P_path.map (X 1)
  let _ : IsProbabilityMeasure pHat :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 1).aemeasurable).mpr inferInstance
  let cNorm : ℝ := ∫ x, Real.exp (Real.sin (x 0)) ∂pHat
  let pPre := pHat.withDensity (fun x ↦ ENNReal.ofReal (cNorm⁻¹ * Real.exp (Real.sin (x 0))))
  have hc_pos : Real.exp (-1) ≤ cNorm ∧ cNorm ≤ Real.exp 1 := by
    have h_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (Real.sin (x 0))) pHat :=
      Integrable.of_bound (by fun_prop) (Real.exp 1) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (Real.sin_le_one _))
    refine ⟨?_, ?_⟩
    · simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (integrable_const (Real.exp (-1))) h_int
          fun x ↦ Real.exp_le_exp.mpr (Real.neg_one_le_sin _)
    · simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono h_int (integrable_const (Real.exp 1))
          fun x ↦ Real.exp_le_exp.mpr (Real.sin_le_one _)
  have hc_gt0 : 0 < cNorm := (Real.exp_pos (-1)).trans_le hc_pos.1
  have hpPre_prob : IsProbabilityMeasure pPre := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have h_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        cNorm⁻¹ * Real.exp (Real.sin (x 0))) pHat :=
      (Integrable.of_bound (by fun_prop) (Real.exp 1) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (Real.sin_le_one _))).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun _ ↦ by positivity),
      integral_const_mul, inv_mul_cancel₀ hc_gt0.ne', ENNReal.ofReal_one]⟩
  have hpHat_eq_wd : pHat = pPre.withDensity (fun x ↦ ENNReal.ofReal
      (Real.exp (Real.log cNorm - Real.sin (x 0)))) := by
    dsimp only [pPre]
    rw [← withDensity_mul pHat (by fun_prop) (by fun_prop)]
    have h_prod : ((fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (cNorm⁻¹ * Real.exp (Real.sin (x 0)))) *
          fun x ↦ ENNReal.ofReal (Real.exp (Real.log cNorm - Real.sin (x 0)))) = 1 := by
      ext x; dsimp only [Pi.mul_apply, Pi.one_apply]; rw [← ENNReal.ofReal_mul (by positivity)]
      rw [show (cNorm⁻¹ * Real.exp (Real.sin (x 0))) *
          Real.exp (Real.log cNorm - Real.sin (x 0)) = 1 by
        rw [Real.exp_sub, Real.exp_log hc_gt0]; field_simp [hc_gt0.ne'], ENNReal.ofReal_one]
    rw [h_prod, withDensity_one]
  have h_ac_pre : pHat ≪ pPre := by rw [hpHat_eq_wd]; exact withDensity_absolutelyContinuous _ _
  have h_llr_bdd : ∀ᵐ x ∂pPre, |llr pHat pPre x| ≤ 2 := by
    have h_llr_ae : llr pHat pPre =ᵐ[pPre] fun x ↦ Real.log cNorm - Real.sin (x 0) := by
      rw [hpHat_eq_wd]
      exact TauCeti.llr_withDensity_exp (f := fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.log cNorm - Real.sin (x 0)) (by fun_prop)
    filter_upwards [h_llr_ae] with x hx; rw [hx]
    have h_log : |Real.log cNorm| ≤ 1 := abs_le.mpr
      ⟨by simpa using Real.log_le_log (Real.exp_pos (-1)) hc_pos.1,
        by simpa using Real.log_le_log hc_gt0 hc_pos.2⟩
    have h_sin : |Real.sin (x 0)| ≤ 1 := Real.abs_sin_le_one (x 0)
    linarith [abs_sub (Real.log cNorm) (Real.sin (x 0))]
  have hRM_bdd (c x : EuclideanSpace ℝ (Fin 2)) : |benchmarkReward2D c x| ≤ 1 := by
    rw [benchmarkReward2D_apply, abs_of_pos (inv_pos.mpr (by linarith [sq_nonneg ‖x - c‖]))]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x - c‖])
  have hQ_bdd (t : ℝ) (x a : EuclideanSpace ℝ (Fin 2)) : |q t x a| ≤ 1 := by
    dsimp only [q]; rw [abs_mul]
    have h_inv : |(1 + ‖a - m0‖ ^ 2)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (by linarith [sq_nonneg ‖a - m0‖]))]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖a - m0‖])
    simpa using mul_le_mul h_inv (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
  have hBdd : HasBoundedRewardAndQ benchmarkReward2D q 1 :=
    (hasBoundedRewardAndQ_iff benchmarkReward2D q 1).mpr ⟨zero_lt_one, hRM_bdd, hQ_bdd⟩
  have hRM0 : benchmarkReward2D 0 0 = 1 := by simp [benchmarkReward2D_apply]
  have hQ_ne : q 0 0 (EuclideanSpace.single 0 (1 / 2 + Real.pi / 2)) ≠ 0 := by
    dsimp only [q]
    have hsub : (EuclideanSpace.single (0 : Fin 2) (1 / 2 + Real.pi / 2) - m0) =
        EuclideanSpace.single (0 : Fin 2) (Real.pi / 2) := by
      ext i; fin_cases i <;> simp [m0]
    rw [hsub, show ⟪EuclideanSpace.single (0 : Fin 2) (Real.pi / 2),
        EuclideanSpace.single (0 : Fin 2) 1⟫ = Real.pi / 2 by
      simp [EuclideanSpace.single, PiLp.inner_apply], Real.sin_pi_div_two, mul_one]
    exact inv_ne_zero (by positivity)
  have hq_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      (∫ a, q t x a * multivariateGaussianPDFReal (μ t x 0) (S t) a) = 0 := by
    intro t _ x
    have h_shift_int : (∫ a, q t x a * multivariateGaussianPDFReal m0 1 a) =
        ∫ u, q t x (u + m0) * multivariateGaussianPDFReal m0 1 (u + m0) :=
      (integral_add_right_eq_self (fun a ↦ q t x a * multivariateGaussianPDFReal m0 1 a) m0).symm
    have h_odd (u : EuclideanSpace ℝ (Fin 2)) :
        q t x (-u + m0) * multivariateGaussianPDFReal m0 1 (-u + m0) =
          -(q t x (u + m0) * multivariateGaussianPDFReal m0 1 (u + m0)) := by
      dsimp only [q]
      rw [add_sub_cancel_right, add_sub_cancel_right, norm_neg, inner_neg_left, Real.sin_neg,
        multivariateGaussianPDFReal_def]
      dsimp only
      rw [inv_one, h_lin_one, h_lin_one, add_sub_cancel_right, add_sub_cancel_right,
        inner_neg_left, inner_neg_right, neg_neg]
      ring
    have h_neg := integral_neg_eq_self
      (fun u ↦ q t x (u + m0) * multivariateGaussianPDFReal m0 1 (u + m0)) volume
    simp_rw [h_odd, integral_neg] at h_neg
    have hI0 : (∫ u, q t x (u + m0) * multivariateGaussianPDFReal m0 1 (u + m0)) = 0 := by linarith
    dsimp only [μ, S, m0] at h_shift_int hI0 ⊢
    exact h_shift_int.trans hI0
  have h_kl_term : (klDiv pTheta pHat).toReal = (1 / 8 : ℝ) := by
    rw [show pTheta = multivariateGaussian m0 1 from hpTheta_eq,
      show pHat = multivariateGaussian 0 1 from hpHat_eq,
      toReal_klDiv_multivariateGaussian_same_cov m0 0 Matrix.PosDef.one, zero_sub,
      inv_one, h_lin_one, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq, h_norm_m0]
    norm_num
  have h_kl_pos : 0 < (klDiv pTheta pHat).toReal := by rw [h_kl_term]; norm_num
  have h_kl_le_one : (klDiv pTheta pHat).toReal ≤ 1 := by rw [h_kl_term]; norm_num
  have h_policy_kl (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      (klDiv (exploratoryGaussianPolicy μ S t x 0)
        (exploratoryGaussianPolicy μHat S t x 0)).toReal = (1 / 8 : ℝ) := by
    rw [toReal_klDiv_exploratoryGaussianPolicy μ μHat S t x 0 Matrix.PosDef.one]
    simp only [μ, μHat, S, sub_zero, inv_one, h_lin_one, real_inner_self_eq_norm_sq]
    rw [h_norm_m0]; norm_num
  have hP_map_prob (t : ℝ) : IsProbabilityMeasure (P_path.map (X t)) :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas t).aemeasurable).mpr inferInstance
  have h_kl_int_val : (∫ t in Set.Icc (0 : ℝ) 1, ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x 0)
      (exploratoryGaussianPolicy μHat S t x 0)).toReal ∂(P_path.map (X t))) = (1 / 8 : ℝ) := by
    simp_rw [h_policy_kl, integral_const, probReal_univ, one_smul, setIntegral_const,
      Real.volume_real_Icc]
    norm_num
  have h_policy_kl_pos : 0 < (∫ t in Set.Icc (0 : ℝ) 1, ∫ x,
      (klDiv (exploratoryGaussianPolicy μ S t x 0)
        (exploratoryGaussianPolicy μHat S t x 0)).toReal ∂(P_path.map (X t))) := by
    rw [h_kl_int_val]; norm_num
  have h_ne1 : pTheta ≠ pHat := fun h ↦ by
    have h0 : (klDiv pTheta pHat).toReal = 0 := by rw [h, klDiv_self, ENNReal.toReal_zero]
    linarith
  have h_ne2 : pHat ≠ pPre := fun h ↦ by
    have h1 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).withDensity
          (fun _ ↦ ENNReal.ofReal 1) =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).withDensity
          (fun x ↦ ENNReal.ofReal (cNorm⁻¹ * Real.exp (Real.sin (x 0)))) := by
      dsimp only [pPre, pHat] at h; rw [hpHat_eq] at h
      simpa only [ENNReal.ofReal_one, show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ≥0∞)) = 1
        from rfl, withDensity_one] using h
    have hpt := eq_of_withDensity_stdGaussian_eq continuous_const (by fun_prop)
      (fun _ ↦ zero_le_one) (fun _ ↦ by positivity) h1
    have h0 : cNorm⁻¹ * Real.exp (Real.sin ((0 : EuclideanSpace ℝ (Fin 2)) 0)) = 1 :=
      (congrFun hpt 0).symm
    have h2 : cNorm⁻¹ * Real.exp (Real.sin ((EuclideanSpace.single (0 : Fin 2) (Real.pi / 2)) 0)) =
        1 := (congrFun hpt (EuclideanSpace.single 0 (Real.pi / 2))).symm
    rw [PiLp.zero_apply, Real.sin_zero, Real.exp_zero, mul_one] at h0
    rw [show (EuclideanSpace.single (0 : Fin 2) (Real.pi / 2)) 0 = Real.pi / 2 by
      simp [EuclideanSpace.single], Real.sin_pi_div_two, h0, one_mul] at h2
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  have h_ne3 : pTheta ≠ pPre := fun h ↦ by
    have hpTheta_wd : pTheta = pHat.withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (x 0 / 2 - 1 / 8))) := by
      have h_vt : pTheta = volume.withDensity
          (fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal m0 1 x)) := by
        dsimp only [pTheta]
        rw [hpTheta_eq, multivariateGaussian_eq_withDensity Matrix.PosDef.one m0,
          multivariateGaussianPDF_def]
      have h_vh : pHat = volume.withDensity
          (fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal 0 1 x)) := by
        dsimp only [pHat]
        rw [hpHat_eq, multivariateGaussian_eq_withDensity Matrix.PosDef.one 0,
          multivariateGaussianPDF_def]
      rw [h_vt, h_vh, ← withDensity_mul volume (by fun_prop) (by fun_prop)]
      congr 1; ext x; dsimp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _)]
      congr 1; rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
      simp only [inv_one, h_lin_one, sub_zero, Matrix.det_one, Real.one_rpow, mul_one]
      have h_ip : ⟪x - m0, x - m0⟫ = ⟪x, x⟫ - x 0 + 1 / 4 := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_sq_real, h_norm_m0,
          show ⟪x, m0⟫ = x 0 / 2 by simp [m0, EuclideanSpace.inner_single_right]; ring]; ring
      rw [h_ip, mul_assoc, ← Real.exp_add]; congr 2; ring
    have h_eq_wd :
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).withDensity
          (fun x ↦ ENNReal.ofReal (Real.exp (x 0 / 2 - 1 / 8))) =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).withDensity
          (fun x ↦ ENNReal.ofReal (cNorm⁻¹ * Real.exp (Real.sin (x 0)))) := by
      dsimp only [pPre, pHat] at h ⊢; rw [← hpHat_eq, ← hpTheta_wd]; exact h
    have hpt := eq_of_withDensity_stdGaussian_eq (f := fun x ↦ Real.exp (x 0 / 2 - 1 / 8))
      (g := fun x ↦ cNorm⁻¹ * Real.exp (Real.sin (x 0)))
      (by fun_prop) (by fun_prop) (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ by positivity) h_eq_wd
    have h0 := congrFun hpt 0
    have hpi := congrFun hpt (EuclideanSpace.single 0 Real.pi)
    simp [EuclideanSpace.single] at h0 hpi
    have h_inj := Real.exp_injective (h0.trans hpi.symm)
    linarith [Real.pi_pos]
  have hEnergy_prod : Integrable (Function.uncurry fun t ω ↦
      (g (1 - t)) ^ 2 / 2 * ‖μ t (X t ω) 0 - μHat t (X t ω) 0‖ ^ 2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod P_path) := by
    have h_eq : (Function.uncurry fun t (ω : MultiWienerSpace (Fin 2)) ↦
        (g (1 - t)) ^ 2 / 2 * ‖μ t (X t ω) 0 - μHat t (X t ω) 0‖ ^ 2) = fun _ ↦ (1 / 8 : ℝ) := by
      ext ⟨t, ω⟩; simp [g, μ, μHat]; norm_num
    rw [h_eq]; exact integrable_const _
  have h_fin_Icc : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
        exact ENNReal.ofReal_lt_top⟩
  have h_bound := abs_value_sub_localApprox_le_mul_sqrt_klDiv benchmarkReward2D (1 / 2 : ℝ)
    (0 : EuclideanSpace ℝ (Fin 2)) pPre Q_path L_T L_tilde g μ μHat S 1 X q
    (M := 1) (C₃ := 2) (lamMax := 1) (B_g := 1)
    hBdd (by unfold benchmarkReward2D; fun_prop) h_ac_pre h_llr_bdd hP_prob h_meas_log h_shift
    hL_tilde_int hL_tilde_zero hE_int (hX_meas 1) (fun t _ ↦ (hX_meas t).aemeasurable)
    (fun _ _ ↦ Matrix.PosDef.one) zero_le_one
    (fun _ _ v ↦ by dsimp only [S]; rw [inv_one, h_lin_one, real_inner_self_eq_norm_sq, one_mul])
    zero_le_one (fun _ _ ↦ by norm_num [g])
    hEnergy_prod h_kl_le_one zero_le_one (fun _ _ _ ↦ by dsimp only [q]; fun_prop) hq_zero
    (fun t _ ↦ by simp_rw [h_policy_kl]; exact integrable_const _)
    (fun t _ ↦ by simp_rw [h_policy_kl]; exact integrable_const _)
    (by simp_rw [h_policy_kl, integral_const, probReal_univ, one_smul]
        let _ := h_fin_Icc; exact integrable_const _)
    (by simp_rw [h_policy_kl, integral_const, probReal_univ, one_smul]
        let _ := h_fin_Icc; exact integrable_const _)
  exact ⟨hBdd, hRM0, hQ_ne, hq_zero, h_ne1, h_ne2, h_ne3, h_kl_pos, h_kl_le_one,
    h_policy_kl_pos, h_bound⟩

/-- Joint non-degenerate intended-domain witness for `PolicyGradient`: instantiates
`hasDerivAt_policyPerformance_eq_policyGradient`,
`hasDerivAt_localApproxObjective_eq_policyGradient`, and
`hasDerivAt_localApproxObjective_eq_policyPerformance` on `MultiWienerSpace (Fin 2)` ($d = 2,
T = 1$) with isotropic Gaussian action policy $\mathcal{N}(\theta e_0, I_2)$, linear drift
$b(t, x, a) = a$, $\sigma = 1$, $r = 0$, $h(x) = x_0$, and exact PDE solution
$V^\vartheta(t, x) = x_0 + (1 - t)\vartheta$, achieving nonzero derivative
$\partial_\theta V^\theta|_{\theta = 0} = 1 \neq 0$. -/
theorem exists_nondegenerate_policyGradient_witness :
    let P_traj := multiWienerMeasure (Fin 2)
    let X : ℝ → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t ω ↦ WithLp.toLp 2 (fun k : Fin 2 ↦ multiWienerCoord k t.toNNReal ω)
    let P : ℝ → Measure (EuclideanSpace ℝ (Fin 2)) := fun t ↦ P_traj.map (X t)
    let ρ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    let b : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ a ↦ a
    let σ : ℝ → ℝ := fun _ ↦ 1
    let r : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ _ ↦ 0
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let πParam : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ϑ _ _ a ↦ multivariateGaussianPDFReal (ϑ • EuclideanSpace.single 0 1) 1 a
    let V : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun ϑ t x ↦ x 0 + (1 - t) * ϑ
    (∀ ϑ ∈ Set.Ioo (-1 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      SatisfiesPolicyEvaluationPDE b σ r
        (fun v y ↦ volume.withDensity fun a ↦ ENNReal.ofReal (πParam ϑ v y a)) (V ϑ) u x) ∧
      (∀ ϑ ∈ Set.Ioo (-1 : ℝ) 1, ∀ x, V ϑ 1 x = h x) ∧
      (∀ ϑ, policyPerformance (V ϑ 0) ρ = ϑ) ∧
      deriv (fun ϑ ↦ policyPerformance (V ϑ 0) ρ) 0 = 1 ∧
      deriv (fun ϑ ↦ policyPerformance (V ϑ 0) ρ) 0 ≠ 0 ∧
      HasDerivAt (fun ϑ ↦ policyPerformance (V ϑ 0) ρ)
        (∫ u in Set.Icc (0 : ℝ) 1, ∫ x, (∫ a, deriv (fun v ↦ Real.log (πParam v u x a)) 0 *
          qValue b σ r (V 0) u x a * πParam 0 u x a) ∂(P u)) 0 ∧
      HasDerivAt (fun θHat ↦ localApproxObjective (policyPerformance (V 0 0) ρ)
          (πParam θHat) (πParam 0) (qValue b σ r (V 0)) P volume 1)
        (∫ t in Set.Icc (0 : ℝ) 1, ∫ x, (∫ a, deriv (fun u ↦ Real.log (πParam u t x a)) 0 *
          qValue b σ r (V 0) t x a * πParam 0 t x a) ∂(P t)) 0 ∧
      deriv (fun θHat ↦ localApproxObjective (policyPerformance (V 0 0) ρ)
          (πParam θHat) (πParam 0) (qValue b σ r (V 0)) P volume 1) 0 =
        deriv (fun ϑ ↦ policyPerformance (V ϑ 0) ρ) 0 := by
  let P_traj := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let B := multiWienerCoord (κ := Fin 2)
  let hB := isFilteredIndepPreBrownian_multiWiener (Fin 2)
  have hc : ∀ r, ∀ᵐ ω ∂P_traj, Continuous (fun s ↦ B r s ω) :=
    fun r ↦ ae_of_all _ (continuous_multiWienerCoord r)
  let X : ℝ → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t ω ↦ WithLp.toLp 2 (fun k : Fin 2 ↦ B k t.toNNReal ω)
  let P : ℝ → Measure (EuclideanSpace ℝ (Fin 2)) := fun t ↦ P_traj.map (X t)
  let ρ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  let b : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ a ↦ a
  let σ : ℝ → ℝ := fun _ ↦ 1
  let r : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ _ ↦ 0
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let πParam : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ϑ _ _ a ↦ multivariateGaussianPDFReal (ϑ • e₀) 1 a
  let V : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun ϑ t x ↦ x 0 + (1 - t) * ϑ
  let s : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have hs_open : IsOpen s := isOpen_Ioo
  have h0s : (0 : ℝ) ∈ s := by simp [s]
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := hs_open.mem_nhds h0s
  have h_lin_one (v : EuclideanSpace ℝ (Fin 2)) :
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := by
    ext i; simp [Matrix.toEuclideanLin]
  have h_proj_fderiv (ϑ u : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (V ϑ u) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.add_const ((1 - u) * ϑ)
  have hV_grad (ϑ u : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : gradient (V ϑ u) x = e₀ := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ((h_proj_fderiv ϑ u x).congr_fderiv ?_)).gradient
    ext v; simp [InnerProductSpace.toDual_apply_apply, e₀, EuclideanSpace.inner_single_left]
  have hV_hess (ϑ u : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
      hessianMatrix (V ϑ u) x i j = 0 := by
    have hfd : (fun y ↦ fderiv ℝ (V ϑ u) y (EuclideanSpace.single i 1)) =
        fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (EuclideanSpace.single i 1) := by
      ext y; rw [(h_proj_fderiv ϑ u y).fderiv]
    simp only [hessianMatrix_apply, hfd]
    simp
  have hV_time (ϑ u : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      HasDerivAt (fun v ↦ V ϑ v x) (-ϑ) u := by
    have hd : HasDerivAt (fun v : ℝ ↦ x 0 + (1 - v) * ϑ) (0 + (0 - 1) * ϑ) u :=
      (hasDerivAt_const u (x 0)).add (((hasDerivAt_const u 1).sub (hasDerivAt_id u)).mul_const ϑ)
    simpa [V] using hd
  have h_wd_eq (ϑ u : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
      volume.withDensity (fun a ↦ ENNReal.ofReal (πParam ϑ u y a)) =
        multivariateGaussian (ϑ • e₀) 1 := by
    dsimp only [πParam]
    rw [multivariateGaussian_eq_withDensity Matrix.PosDef.one (ϑ • e₀), multivariateGaussianPDF_def]
  have h_avg_drift (ϑ u : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
      policyAvgDrift b u y (volume.withDensity fun a ↦ ENNReal.ofReal (πParam ϑ u y a)) =
        ϑ • e₀ := by
    rw [policyAvgDrift_apply, h_wd_eq ϑ u y]
    exact integral_id_multivariateGaussian
  have h_e₀_sq : ⟪e₀, e₀⟫ = 1 := by simp [e₀]
  have hPDE : ∀ ϑ ∈ s, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      SatisfiesPolicyEvaluationPDE b σ r
        (fun v y ↦ volume.withDensity fun a ↦ ENNReal.ofReal (πParam ϑ v y a)) (V ϑ) u x := by
    intro ϑ _ u _ x
    rw [satisfiesPolicyEvaluationPDE_iff, (hV_time ϑ u x).deriv, h_avg_drift, hV_grad,
      inner_smul_left, RCLike.conj_to_real, h_e₀_sq, policyAvgReward_apply]
    simp_rw [hV_hess, r]
    simp
  have hTerm : ∀ ϑ ∈ s, ∀ x, V ϑ 1 x = h x := fun ϑ _ x ↦ by simp [V, h]
  have hPerf (ϑ : ℝ) : policyPerformance (V ϑ 0) ρ = ϑ := by
    simp [policyPerformance_apply, ρ, V]
  have hDeriv_perf : HasDerivAt (fun ϑ ↦ policyPerformance (V ϑ 0) ρ) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hPerf)
  have hX_meas (u : ℝ) : Measurable (X u) := measurable_multiWienerToLp u
  have hρ : P_traj.map (X 0) = ρ := by
    have hX0 : X 0 = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
      ext ω k; simp [X, B, multiWienerCoord_zero]
    rw [hX0, Measure.map_const, measure_univ, one_smul]
  have h_fin_Icc : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
        exact ENNReal.ofReal_lt_top⟩
  have hP_prob (u : ℝ) : IsProbabilityMeasure (P u) :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas u).aemeasurable).mpr inferInstance
  have hπ_pdf (ϑ : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
      multivariateGaussianPDFReal (ϑ • e₀) 1 a =
        (Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2)) *
          Real.exp (-2⁻¹ * ((a 0 - ϑ) ^ 2 + (a 1) ^ 2)) := by
    rw [multivariateGaussianPDFReal_def]
    dsimp only
    rw [inv_one, h_lin_one, Matrix.det_one, Real.one_rpow, mul_one,
      real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    have hsub0 : (a - ϑ • e₀) 0 = a 0 - ϑ := by simp [e₀]
    have hsub1 : (a - ϑ • e₀) 1 = a 1 := by simp [e₀]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hsub0, hsub1]
    rw [mul_comm (2 : ℝ) Real.pi]
    congr 2 <;> ring
  have hπ_hasDeriv (ϑ t : ℝ) (x a : EuclideanSpace ℝ (Fin 2)) :
      HasDerivAt (fun u ↦ πParam u t x a) ((a 0 - ϑ) * πParam ϑ t x a) ϑ := by
    let c0 : ℝ := (Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2))
    have h_eq (u : ℝ) : πParam u t x a = c0 * Real.exp (-2⁻¹ * ((a 0 - u) ^ 2 + (a 1) ^ 2)) :=
      hπ_pdf u a
    have h_arg : HasDerivAt (fun u : ℝ ↦ -2⁻¹ * ((a 0 - u) ^ 2 + (a 1) ^ 2)) (a 0 - ϑ) ϑ := by
      have h1 : HasDerivAt (fun u : ℝ ↦ a 0 - u) (-1) ϑ := by
        simpa using (hasDerivAt_id ϑ).const_sub (a 0)
      have h2 := ((h1.pow 2).add_const ((a 1) ^ 2)).const_mul (-2⁻¹ : ℝ)
      refine h2.congr_deriv (by ring)
    have h_exp : HasDerivAt (fun u ↦ c0 * Real.exp (-2⁻¹ * ((a 0 - u) ^ 2 + (a 1) ^ 2)))
        ((a 0 - ϑ) * πParam ϑ t x a) ϑ :=
      (h_arg.exp.const_mul c0).congr_deriv (by rw [h_eq ϑ]; ring)
    exact h_exp.congr_of_eventuallyEq (Eventually.of_forall h_eq)
  let S4 : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS4_pos : S4.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hS4_inv : S4⁻¹ = (4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show S4 = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, Matrix.smul_mul,
      Matrix.mul_smul, mul_one, smul_smul]
    norm_num
  let c4 : ℝ := (Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2)) *
    ((16 : ℝ) ^ (-1 / 2 : ℝ))
  have hc4_pos : 0 < c4 := by dsimp only [c4]; positivity
  have hg4_eq (a : EuclideanSpace ℝ (Fin 2)) :
      multivariateGaussianPDFReal 0 S4 a = c4 * Real.exp (-‖a‖ ^ 2 / 8) := by
    rw [multivariateGaussianPDFReal_def]
    dsimp only
    rw [sub_zero, hS4_inv, map_smul, LinearMap.smul_apply, h_lin_one, inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hdet : S4.det = 16 := by
      rw [show S4 = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, Matrix.det_smul,
        Fintype.card_fin, Matrix.det_one]
      norm_num
    rw [hdet, mul_comm (2 : ℝ) Real.pi]
    dsimp only [c4]
    congr 2 <;> ring
  have hg4_int : Integrable (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2)) S4)
      volume := by
    refine ⟨(measurable_multivariateGaussianPDFReal 0 S4).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have h1 : (∫⁻ a, ENNReal.ofReal ‖multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2))
        S4 a‖) = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S4) Set.univ := by
      rw [multivariateGaussian_eq_withDensity hS4_pos 0, withDensity_apply _ MeasurableSet.univ,
        setLIntegral_univ, multivariateGaussianPDF_def]
      refine lintegral_congr fun a ↦ ?_
      rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)]
    rw [h1, measure_univ]; exact ENNReal.one_lt_top
  let cPoly : ℝ := 18 * Real.exp (1 / 2) * c4⁻¹ *
    (Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2))
  let bound_a : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun a ↦ cPoly * multivariateGaussianPDFReal 0 S4 a
  have hbound_a_int : Integrable bound_a volume := hg4_int.const_mul cPoly
  have h_poly_gauss (a : EuclideanSpace ℝ (Fin 2)) {ϑ : ℝ} (hϑ : ϑ ∈ s) :
      (1 + ‖a‖) ^ 2 * πParam ϑ 0 0 a ≤ bound_a a := by
    have hϑ1 : |ϑ| < 1 := abs_lt.mpr hϑ
    have h_sq_ge : (a 0 - ϑ) ^ 2 ≥ (a 0) ^ 2 / 2 - 1 := by
      nlinarith [sq_nonneg (a 0 - 2 * ϑ), sq_abs ϑ, mul_self_lt_mul_self (abs_nonneg ϑ) hϑ1]
    have h_norm_ge : (a 0 - ϑ) ^ 2 + (a 1) ^ 2 ≥ ‖a‖ ^ 2 / 2 - 1 := by
      have hna : ‖a‖ ^ 2 = (a 0) ^ 2 + (a 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (a 1)]
    have h_exp1 : Real.exp (-2⁻¹ * ((a 0 - ϑ) ^ 2 + (a 1) ^ 2)) ≤
        Real.exp (1 / 2) * Real.exp (-‖a‖ ^ 2 / 4) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h_exp2 : (1 + ‖a‖) ^ 2 * Real.exp (-‖a‖ ^ 2 / 8) ≤ 18 := by
      have h_lin : ‖a‖ ^ 2 / 8 + 1 ≤ Real.exp (‖a‖ ^ 2 / 8) := Real.add_one_le_exp _
      have h_nexp : ‖a‖ ^ 2 * Real.exp (-‖a‖ ^ 2 / 8) ≤ 8 := by
        rw [show -‖a‖ ^ 2 / 8 = -(‖a‖ ^ 2 / 8) by ring, Real.exp_neg,
          mul_inv_le_iff₀ (Real.exp_pos _)]
        linarith
      have h_sq : (1 + ‖a‖) ^ 2 ≤ 2 + 2 * ‖a‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖a‖)]
      calc (1 + ‖a‖) ^ 2 * Real.exp (-‖a‖ ^ 2 / 8) ≤
            (2 + 2 * ‖a‖ ^ 2) * Real.exp (-‖a‖ ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right h_sq (Real.exp_pos _).le
        _ = 2 * Real.exp (-‖a‖ ^ 2 / 8) + 2 * (‖a‖ ^ 2 * Real.exp (-‖a‖ ^ 2 / 8)) := by ring
        _ ≤ 2 * 1 + 2 * 8 := by
          gcongr; exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖a‖])
        _ = 18 := by norm_num
    have h_exp3 : (1 + ‖a‖) ^ 2 * Real.exp (-‖a‖ ^ 2 / 4) ≤ 18 * Real.exp (-‖a‖ ^ 2 / 8) := by
      rw [show -‖a‖ ^ 2 / 4 = -‖a‖ ^ 2 / 8 + -‖a‖ ^ 2 / 8 by ring, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_exp2 (Real.exp_pos _).le
    rw [show πParam ϑ 0 0 a = (Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2)) *
        Real.exp (-2⁻¹ * ((a 0 - ϑ) ^ 2 + (a 1) ^ 2)) from hπ_pdf ϑ a]
    have hc0_nn : 0 ≤ (Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2)) := by positivity
    have h_step1 : (1 + ‖a‖) ^ 2 * ((Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2)) *
          Real.exp (-2⁻¹ * ((a 0 - ϑ) ^ 2 + (a 1) ^ 2))) ≤
        (Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2)) *
          (Real.exp (1 / 2) * ((1 + ‖a‖) ^ 2 * Real.exp (-‖a‖ ^ 2 / 4))) := by
      have h0 : (1 + ‖a‖) ^ 2 * ((Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2)) *
            Real.exp (-2⁻¹ * ((a 0 - ϑ) ^ 2 + (a 1) ^ 2))) =
          (Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2)) *
            ((1 + ‖a‖) ^ 2 * Real.exp (-2⁻¹ * ((a 0 - ϑ) ^ 2 + (a 1) ^ 2))) := by ring
      have h1 : (Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2)) *
            (Real.exp (1 / 2) * ((1 + ‖a‖) ^ 2 * Real.exp (-‖a‖ ^ 2 / 4))) =
          (Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2)) *
            ((1 + ‖a‖) ^ 2 * (Real.exp (1 / 2) * Real.exp (-‖a‖ ^ 2 / 4))) := by ring
      rw [h0, h1]; gcongr
    have h_step2 : (Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2)) *
          (Real.exp (1 / 2) * ((1 + ‖a‖) ^ 2 * Real.exp (-‖a‖ ^ 2 / 4))) ≤
        (Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2)) *
          (Real.exp (1 / 2) * (18 * Real.exp (-‖a‖ ^ 2 / 8))) := by gcongr
    have h_step3 := h_step1.trans h_step2
    rw [show bound_a a = (Real.pi * 2) ^ ((Fintype.card (Fin 2) : ℝ) * (-1 / 2)) *
        (Real.exp (1 / 2) * (18 * Real.exp (-‖a‖ ^ 2 / 8))) by
      dsimp only [bound_a, cPoly]; rw [hg4_eq a]; field_simp [hc4_pos.ne']]
    exact h_step3
  have ha0_le (a : EuclideanSpace ℝ (Fin 2)) : |a 0| ≤ ‖a‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a 0
  have ha_sub_le {ϑ : ℝ} (hϑ : ϑ ∈ s) (a : EuclideanSpace ℝ (Fin 2)) : |a 0 - ϑ| ≤ 1 + ‖a‖ := by
    have hϑ1 : |ϑ| < 1 := abs_lt.mpr hϑ
    have htri : |a 0 - ϑ| ≤ |a 0| + |ϑ| := by
      simpa [sub_zero, zero_sub, abs_neg] using abs_sub_le (a 0) 0 ϑ
    linarith [ha0_le a]
  have hπ_int_pt (ϑ : ℝ) : Integrable (fun a ↦ πParam ϑ 0 0 a) volume := by
    have h1 : (fun a ↦ πParam ϑ 0 0 a) = multivariateGaussianPDFReal (ϑ • e₀) 1 := rfl
    rw [h1]
    refine ⟨(measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have h_univ : (∫⁻ a, ENNReal.ofReal ‖multivariateGaussianPDFReal (ϑ • e₀) 1 a‖) =
        (multivariateGaussian (ϑ • e₀) 1) Set.univ := by
      rw [multivariateGaussian_eq_withDensity Matrix.PosDef.one (ϑ • e₀),
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, multivariateGaussianPDF_def]
      refine lintegral_congr fun a ↦ ?_
      rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)]
    rw [h_univ, measure_univ]; exact ENNReal.one_lt_top
  have hb_int_0 : Integrable (fun a ↦ πParam 0 0 0 a • a) volume := by
    refine hbound_a_int.mono'
      ((measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable.smul
        aestronglyMeasurable_id)
      (ae_of_all _ fun a ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)]
    calc πParam 0 0 0 a * ‖a‖ ≤ (1 + ‖a‖) ^ 2 * πParam 0 0 0 a := by
          have hnn : 0 ≤ πParam 0 0 0 a := multivariateGaussianPDFReal_nonneg _ _ a
          have h1 : ‖a‖ ≤ (1 + ‖a‖) ^ 2 := by nlinarith [norm_nonneg a]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right h1 hnn
      _ ≤ bound_a a := h_poly_gauss a h0s
  have hπ_pos (ϑ t : ℝ) (x a : EuclideanSpace ℝ (Fin 2)) : πParam ϑ t x a ≠ 0 :=
    (multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos (ϑ • e₀) a).ne'
  have hπ_nn (ϑ t : ℝ) (x a : EuclideanSpace ℝ (Fin 2)) : 0 ≤ πParam ϑ t x a :=
    multivariateGaussianPDFReal_nonneg _ _ a
  have hπ_deriv_eq (ϑ t : ℝ) (x a : EuclideanSpace ℝ (Fin 2)) :
      deriv (fun u ↦ πParam u t x a) ϑ = (a 0 - ϑ) * πParam ϑ 0 0 a :=
    (hπ_hasDeriv ϑ t x a).deriv
  have hπ_fderiv_eq (ϑ t : ℝ) (x a : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fun u ↦ πParam u t x a) ϑ =
        ((a 0 - ϑ) * πParam ϑ 0 0 a) • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [fderiv_eq_smul_deriv, hπ_deriv_eq ϑ t x a]
  have hπ_deriv_bound (ϑ t : ℝ) (hϑ : ϑ ∈ s) (x a : EuclideanSpace ℝ (Fin 2)) :
      ‖deriv (fun u ↦ πParam u t x a) ϑ‖ ≤ bound_a a := by
    rw [hπ_deriv_eq ϑ t x a, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ_nn ϑ 0 0 a)]
    have h1 := ha_sub_le hϑ a
    calc |a 0 - ϑ| * πParam ϑ 0 0 a ≤ (1 + ‖a‖) ^ 2 * πParam ϑ 0 0 a := by
          have : 0 ≤ πParam ϑ 0 0 a := hπ_nn ϑ 0 0 a
          have h2 : |a 0 - ϑ| ≤ (1 + ‖a‖) ^ 2 :=
            h1.trans (le_self_pow₀ (by linarith [norm_nonneg a]) two_ne_zero)
          gcongr
      _ ≤ bound_a a := h_poly_gauss a hϑ
  have hπ_deriv_b_bound (ϑ t : ℝ) (hϑ : ϑ ∈ s) (x a : EuclideanSpace ℝ (Fin 2)) :
      ‖deriv (fun u ↦ πParam u t x a) ϑ • b t x a‖ ≤ bound_a a := by
    rw [norm_smul, hπ_deriv_eq ϑ t x a, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ_nn ϑ 0 0 a)]
    have h1 := ha_sub_le hϑ a
    calc |a 0 - ϑ| * πParam ϑ 0 0 a * ‖b t x a‖ ≤ (1 + ‖a‖) ^ 2 * πParam ϑ 0 0 a := by
          dsimp only [b]
          have : 0 ≤ πParam ϑ 0 0 a := hπ_nn ϑ 0 0 a
          have hmul : |a 0 - ϑ| * ‖a‖ ≤ (1 + ‖a‖) ^ 2 := by
            rw [sq]
            exact mul_le_mul h1 (le_add_of_nonneg_left zero_le_one) (norm_nonneg a)
              (by linarith [norm_nonneg a])
          rw [mul_right_comm]; gcongr
      _ ≤ bound_a a := h_poly_gauss a hϑ
  have hDomπ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      HasDominatedPolicyDensity b r πParam volume s 0 u x := fun u _ x ↦ by
    have hπ_meas_d (ϑ : ℝ) : AEStronglyMeasurable (fun a ↦ deriv (fun v ↦ πParam v u x a) ϑ)
        volume := by
      simp_rw [hπ_deriv_eq ϑ u x]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.aestronglyMeasurable.sub
        aestronglyMeasurable_const).mul
        (measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable)
    have hπ_meas_db : AEStronglyMeasurable
        (fun a ↦ deriv (fun v ↦ πParam v u x a) 0 • b u x a) volume :=
      (hπ_meas_d 0).smul aestronglyMeasurable_id
    rw [hasDominatedPolicyDensity_iff]
    refine ⟨fun ϑ _ ↦ ae_of_all _ (hπ_nn ϑ u x), fun ϑ _ ↦ ?_, ae_of_all _ (hπ_pos 0 u x),
      ae_of_all _ fun a ϑ _ ↦ ((hπ_hasDeriv ϑ u x a).differentiableAt),
      fun ϑ _ ↦ (measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable, hπ_int_pt 0,
      hπ_meas_d 0, ⟨bound_a, hbound_a_int, ae_of_all _ fun a ϑ hϑ ↦ hπ_deriv_bound ϑ u hϑ x a⟩,
      fun ϑ _ ↦ (measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable.smul
        aestronglyMeasurable_id,
      hb_int_0, hπ_meas_db,
      ⟨bound_a, hbound_a_int, ae_of_all _ fun a ϑ hϑ ↦ hπ_deriv_b_bound ϑ u hϑ x a⟩,
      fun _ _ ↦ by simp only [r, mul_zero]; exact aestronglyMeasurable_const,
      by simp [r], by simp only [r, mul_zero]; exact aestronglyMeasurable_const,
      ⟨fun _ ↦ 0, integrable_zero _ _ _, ae_of_all _ fun _ _ _ ↦ by simp [r]⟩⟩
    · have h_lhs : (∫ a, (1 : ℝ) ∂(volume.withDensity fun a ↦ ENNReal.ofReal (πParam ϑ u x a))) =
          1 := by
        rw [h_wd_eq ϑ u x]; simp [integral_const, probReal_univ]
      rw [integral_withDensity_eq_integral_toReal_smul₀
        (measurable_multivariateGaussianPDFReal (ϑ • e₀) 1).ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h_lhs
      rw [← h_lhs]; refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (hπ_nn ϑ u x a), smul_eq_mul, mul_one]
  have hU_eq (u : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      deriv (fun ϑ ↦ V ϑ u x) 0 = 1 - u := by
    have hd : HasDerivAt (fun ϑ : ℝ ↦ x 0 + (1 - u) * ϑ) (1 - u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 - u)).const_add (x 0)
    exact hd.deriv
  have hU_C12 : IsSpaceTimeC12 (fun u x ↦ deriv (fun ϑ ↦ V ϑ u x) 0) := by
    simp_rw [hU_eq]
    rw [isSpaceTimeC12_iff]
    refine ⟨fun _ ↦ differentiable_const (1 : ℝ) |>.sub differentiable_id, ?_,
      fun _ ↦ contDiff_const, ?_, ?_⟩
    · have hd_eq : (Function.uncurry fun (u : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) ↦
          deriv (fun v ↦ 1 - v) u) = fun _ ↦ -1 := by
        ext ⟨u, x⟩
        exact ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring) |>.deriv
      rw [hd_eq]; exact continuous_const
    · have hfd : (Function.uncurry fun (u : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦
          fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 1 - u) x) = 0 := by
        ext ⟨u, x⟩ v; simp
      rw [hfd]; exact continuous_const
    · have hfd2 : (Function.uncurry fun (u : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦
          fderiv ℝ (fun y ↦ fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 1 - u) y) x) = 0 := by
        ext ⟨u, x⟩ v w; simp
      rw [hfd2]; exact continuous_const
  have hReg : HasPolicyGradientRegularity P_traj ℱ b σ r πParam V X volume s 0 0 1 := by
    rw [hasPolicyGradientRegularity_iff]
    refine ⟨hU_C12, hDomπ, ?_, ?_, ?_, ?_, ?_⟩
    · intro u _ x
      simpa [V] using ((hasDerivAt_id (0 : ℝ)).const_mul (1 - u)).const_add (x 0)
    · intro u _ x
      have hv (ϑ : ℝ) : deriv (fun v ↦ V ϑ v x) u = -ϑ := (hV_time ϑ u x).deriv
      simp_rw [hv, hU_eq]
      exact (hasDerivAt_id (0 : ℝ)).neg.congr_deriv (by simp)
    · intro u _ x
      have hg1 (ϑ : ℝ) : gradient (V ϑ u) x = e₀ := hV_grad ϑ u x
      have hg0 : gradient (fun y ↦ deriv (fun ϑ ↦ V ϑ u y) 0) x = 0 := by
        simp_rw [hU_eq]
        exact gradient_const _ _
      simp_rw [hg1, hg0]; exact hasDerivAt_const 0 e₀
    · intro u _ x
      have hl1 (ϑ : ℝ) : ∑ i : Fin 2, hessianMatrix (V ϑ u) x i i = 0 := by
        simp_rw [hV_hess]; simp
      have hl0 : ∑ i : Fin 2, hessianMatrix (fun y ↦ deriv (fun ϑ ↦ V ϑ u y) 0) x i i = 0 := by
        simp_rw [hU_eq, hessianMatrix_apply, fderiv_const_apply]; simp
      simp_rw [hl1, hl0]; exact hasDerivAt_const 0 0
    · intro j
      have h0_eq : (fun (u : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) ↦
          gradient (fun y ↦ deriv (fun ϑ ↦ V ϑ (u : ℝ) y) 0) (X (u : ℝ) ω) j * σ (u : ℝ)) =
          0 := by
        ext u ω; simp_rw [hU_eq]
        rw [show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 1 - (u : ℝ)) =
          Function.const _ (1 - (u : ℝ)) from rfl, gradient_const]
        simp
      rw [h0_eq]
      exact brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  have hInit : HasInitialValueLeibniz V ρ s 0 := by
    have hV0_meas (ϑ : ℝ) : AEStronglyMeasurable (fun x ↦ V ϑ 0 x) ρ :=
      ((EuclideanSpace.proj (𝕜 :=
        ℝ) (0 : Fin 2)).continuous.add continuous_const).aestronglyMeasurable
    have hV0_fd (x : EuclideanSpace ℝ (Fin 2)) (ϑ : ℝ) :
        HasFDerivAt (fun v ↦ V v 0 x) (ContinuousLinearMap.id ℝ ℝ) ϑ := by
      have hd : HasDerivAt (fun v : ℝ ↦ x 0 + (1 - 0) * v) 1 ϑ := by
        simpa using ((hasDerivAt_id ϑ).const_mul (1 - (0 : ℝ))).const_add (x 0)
      exact hd.hasFDerivAt.congr_fderiv (by ext; simp)
    have hfd_eq : (fun x ↦ fderiv ℝ (fun ϑ ↦ V ϑ 0 x) 0) = fun _ ↦ ContinuousLinearMap.id ℝ ℝ := by
      ext x; rw [(hV0_fd x 0).fderiv]
    rw [hasInitialValueLeibniz_iff]
    refine ⟨fun ϑ _ ↦ hV0_meas ϑ, ?_,
      by rw [hfd_eq]; exact aestronglyMeasurable_const,
      ae_of_all _ fun x ϑ _ ↦ (hV0_fd x ϑ).differentiableAt,
      ⟨fun _ ↦ 1, integrable_const _, ae_of_all _ fun x ϑ _ ↦ by
        rw [(hV0_fd x ϑ).fderiv]; simp⟩⟩
    dsimp only [ρ]
    exact integrable_dirac (by simp [V])
  have hSol : IsIsotropicSDESolution hB
      (fun u ω ↦ policyAvgDrift b u (X u ω)
        (volume.withDensity fun a ↦ ENNReal.ofReal (πParam 0 u (X u ω) a))) σ 1 X := by
    have h_base := isIsotropicSDESolution_const_drift hB (fun r ω ↦ continuous_multiWienerCoord r ω)
      (0 : EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) 1 1
    have h_drift0 : (fun u (ω : MultiWienerSpace (Fin 2)) ↦
        policyAvgDrift b u (X u ω)
          (volume.withDensity fun a ↦ ENNReal.ofReal (πParam 0 u (X u ω) a))) = fun _ _ ↦ 0 := by
      ext u ω; rw [h_avg_drift, zero_smul]
    have hX_eq : (fun t ω ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
        (0 : EuclideanSpace ℝ (Fin 2)) i + 1 * B i t.toNNReal ω +
          t * (0 : EuclideanSpace ℝ (Fin 2)) i)) = X := by
      ext t ω i; simp [X]
    rw [h_drift0]; convert h_base using 1
    exact hX_eq.symm
  have hq0 (t : ℝ) (x a : EuclideanSpace ℝ (Fin 2)) : qValue b σ r (V 0) t x a = a 0 := by
    rw [qValue_apply, (hV_time 0 t x).deriv, hamiltonFunction_apply, hV_grad]
    simp_rw [hV_hess]
    simp [b, r, e₀, EuclideanSpace.inner_single_right]
  have hq0_int (ϑ : ℝ) (hϑ : ϑ ∈ s) : Integrable (fun a ↦ a 0 * πParam ϑ 0 0 a) volume := by
    refine hbound_a_int.mono' ((EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin 2)).continuous.aestronglyMeasurable.mul
      (measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable) (ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ_nn ϑ 0 0 a)]
    calc |a 0| * πParam ϑ 0 0 a ≤ (1 + ‖a‖) ^ 2 * πParam ϑ 0 0 a := by
          have : 0 ≤ πParam ϑ 0 0 a := hπ_nn ϑ 0 0 a
          have hle := ha0_le a
          have hsq : |a 0| ≤ (1 + ‖a‖) ^ 2 := by nlinarith [norm_nonneg a]
          gcongr
      _ ≤ bound_a a := h_poly_gauss a hϑ
  have hDomL : HasDominatedTripleIntegral πParam (qValue b σ r (V 0)) P volume s 0 1 := by
    have hF_eq (ϑ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
        (fun a ↦ policyLikelihoodRatio (πParam ϑ) (πParam 0) t x a *
          qValue b σ r (V 0) t x a * πParam 0 t x a) = fun a ↦ a 0 * πParam ϑ 0 0 a := by
      ext a
      rw [policyLikelihoodRatio_apply, hq0, mul_right_comm, div_mul_cancel₀ _ (hπ_pos 0 t x a)]
      ring
    have hF'_eq (ϑ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
        (fun a ↦ ((qValue b σ r (V 0) t x a * πParam 0 t x a) / πParam 0 t x a) •
          fderiv ℝ (fun u ↦ πParam u t x a) ϑ) =
        fun a ↦ (a 0 * ((a 0 - ϑ) * πParam ϑ 0 0 a)) • ContinuousLinearMap.id ℝ ℝ := by
      ext a
      rw [hq0, mul_div_cancel_right₀ _ (hπ_pos 0 t x a), hπ_fderiv_eq ϑ t x a, smul_smul]
    have hF'_meas (ϑ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : AEStronglyMeasurable (fun a ↦
        ((qValue b σ r (V 0) t x a * πParam 0 t x a) / πParam 0 t x a) •
          fderiv ℝ (fun u ↦ πParam u t x a) ϑ) volume := by
      rw [hF'_eq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.aestronglyMeasurable.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.aestronglyMeasurable.sub
          aestronglyMeasurable_const).mul
          (measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable)).smul
        aestronglyMeasurable_const)
    have h_const_x (t : ℝ) (ϑ : ℝ) : (fun x ↦ ∫ a,
      policyLikelihoodRatio (πParam ϑ) (πParam 0) t x a *
        qValue b σ r (V 0) t x a * πParam 0 t x a) = fun _ ↦ ∫ a, a 0 * πParam ϑ 0 0 a := by
      ext x; rw [hF_eq]
    have h_const_x' (t : ℝ) (ϑ : ℝ) : (fun x ↦ ∫ a, ((qValue b σ r (V 0) t x a * πParam 0 t x a) /
        πParam 0 t x a) • fderiv ℝ (fun u ↦ πParam u t x a) ϑ) =
        fun _ ↦ ∫ a, (a 0 * ((a 0 - ϑ) * πParam ϑ 0 0 a)) • ContinuousLinearMap.id ℝ ℝ := by
      ext x; rw [hF'_eq]
    have h_const_t (ϑ : ℝ) : (fun t ↦ ∫ x, (∫ a, policyLikelihoodRatio (πParam ϑ) (πParam 0) t x a *
        qValue b σ r (V 0) t x a * πParam 0 t x a) ∂(P t)) =
        fun _ ↦ ∫ a, a 0 * πParam ϑ 0 0 a := by
      ext t; simp_rw [hF_eq, integral_const, probReal_univ, one_smul]
    have h_const_t' : (fun t ↦ ∫ x, (∫ a, ((qValue b σ r (V 0) t x a * πParam 0 t x a) /
        πParam 0 t x a) • fderiv ℝ (fun u ↦ πParam u t x a) 0) ∂(P t)) =
        fun _ ↦ ∫ a, (a 0 * ((a 0 - 0) * πParam 0 0 0 a)) • ContinuousLinearMap.id ℝ ℝ := by
      ext t; simp_rw [hF'_eq, integral_const, probReal_univ, one_smul]
    rw [hasDominatedTripleIntegral_iff]
    refine ⟨fun t _ x ↦ ae_of_all _ (hπ_pos 0 t x),
      fun t _ x ↦ ae_of_all _ fun a ϑ _ ↦ (hπ_hasDeriv ϑ t x a).differentiableAt,
      fun t _ x ϑ hϑ ↦ by rw [hF_eq]; exact (hq0_int ϑ hϑ).aestronglyMeasurable,
      fun t _ x ϑ hϑ ↦ by rw [hF_eq]; exact hq0_int ϑ hϑ,
      fun t _ x ϑ _ ↦ hF'_meas ϑ t x,
      fun t _ ϑ _ ↦ by rw [h_const_x]; exact aestronglyMeasurable_const,
      fun t _ ϑ _ ↦ by rw [h_const_x]; exact integrable_const _,
      fun t _ ϑ _ ↦ by rw [h_const_x']; exact aestronglyMeasurable_const,
      fun ϑ _ ↦ by rw [h_const_t]; exact aestronglyMeasurable_const,
      by rw [h_const_t]; exact integrableOn_const (hs := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne),
      by rw [h_const_t']; exact aestronglyMeasurable_const,
      ⟨fun _ _ a ↦ bound_a a, fun t _ x ↦ ae_of_all _ fun a ϑ hϑ ↦ ?_,
        fun _ _ _ ↦ hbound_a_int, fun _ _ ↦ integrable_const _,
        by simp_rw [integral_const, probReal_univ, one_smul]
           exact integrableOn_const (hs := by
             rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)⟩⟩
    · rw [hq0, hπ_fderiv_eq ϑ t x a, smul_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hπ_nn ϑ 0 0 a)]
      have h1 := ha_sub_le hϑ a
      have h0 : |a 0| ≤ 1 + ‖a‖ := (ha0_le a).trans (le_add_of_nonneg_left zero_le_one)
      calc |a 0| * (|a 0 - ϑ| * πParam ϑ 0 0 a) ≤ (1 + ‖a‖) ^ 2 * πParam ϑ 0 0 a := by
            have : 0 ≤ πParam ϑ 0 0 a := hπ_nn ϑ 0 0 a
            have hmul : |a 0| * |a 0 - ϑ| ≤ (1 + ‖a‖) ^ 2 := by
              nlinarith [abs_nonneg (a 0), abs_nonneg (a 0 - ϑ)]
            rw [← mul_assoc]; gcongr
        _ ≤ bound_a a := h_poly_gauss a hϑ
  have hScore_eq (u : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      (∫ a, deriv (fun v ↦ Real.log (πParam v u x a)) 0 *
        qValue b σ r (V 0) u x a * πParam 0 u x a) =
      ∫ a, (a 0 * a 0) * πParam 0 0 0 a := by
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    have hlog : deriv (fun v ↦ Real.log (πParam v u x a)) 0 = a 0 := by
      have hd := ((hπ_hasDeriv 0 u x a).log (hπ_pos 0 u x a)).deriv
      rw [sub_zero, mul_div_cancel_right₀ _ (hπ_pos 0 u x a)] at hd
      exact hd
    dsimp only; rw [hlog, hq0]
  have hPG := hasDerivAt_policyPerformance_eq_policyGradient P_traj hB hc b σ r h πParam V P ρ
    volume (1 : ℝ≥0) hs_nhds X hρ (fun _ _ ↦ rfl) (fun u _ ↦ (hX_meas u).aemeasurable)
    hTerm hReg hPDE hInit hSol
    (fun u _ ↦ by simp_rw [hScore_eq]; exact aestronglyMeasurable_const)
    (by simp_rw [hScore_eq]; exact let _ := h_fin_Icc; integrable_const _)
  have hLA := hasDerivAt_localApproxObjective_eq_policyGradient (policyPerformance (V 0 0) ρ)
    πParam (qValue b σ r (V 0)) P volume 1 hs_open h0s hDomL
  have hMatch := hasDerivAt_localApproxObjective_eq_policyPerformance P_traj hB hc b σ r h πParam V
    P ρ volume (1 : ℝ≥0) hs_open h0s X hρ (fun _ _ ↦ rfl) (fun u _ ↦ (hX_meas u).aemeasurable)
    hTerm hReg hPDE hInit hSol
    (fun u _ ↦ by simp_rw [hScore_eq]; exact aestronglyMeasurable_const)
    (by simp_rw [hScore_eq]; exact let _ := h_fin_Icc; integrable_const _) hDomL
  exact ⟨hPDE, hTerm, hPerf, hDeriv_perf.deriv, by rw [hDeriv_perf.deriv]; norm_num,
    by simpa only [NNReal.coe_one] using hPG, hLA, by simpa only [NNReal.coe_one] using hMatch⟩

end Papers.arxiv_2502_01819
