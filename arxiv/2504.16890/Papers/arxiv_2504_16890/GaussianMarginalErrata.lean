module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Franca Hoffmann, Ricardo
   Baptista, Eric Mazumdar, "Computing Optimal Transport Plans via Min-Max Gradient Flows",
   arXiv:2504.16890, https://arxiv.org/abs/2504.16890. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16890.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance

import all Papers.arxiv_2504_16890.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Gaussian-Marginal and Lipschitz Errata (Sections 3.2–3.3)

Positivity and `≤ 1` upper bounds on `normConstZ`, `normConstZ₁`, and `normConstZ₂`, together
with Case-2 refutations under standard Lean axioms for the marginal-factorization, derivative,
and Lipschitz claims in Sections 3.2–3.3 of `arXiv:2504.16890`.

## Main declarations

* `Papers.arxiv_2504_16890.normConstZ_pos`, `normConstZ_le_one`, `normConstZ₁_pos`,
  `normConstZ₁_le_one`, `normConstZ₂_pos`, `normConstZ₂_le_one`: partition-function bounds.
* `Papers.arxiv_2504_16890.stdQuadCost`, `stdGauss1D`, `diracZero1D`: 1D witnesses.
* `Papers.arxiv_2504_16890.stdQuadCost_stdGauss1D_admissible`,
  `stdQuadCost_stdGauss1D_convex`, `stdQuadCost_stdGauss1D_uniqueMinimizer`,
  `stdQuadCost_stdGauss1D_bestResponse`, `stdQuadCost_stdGauss1D_normConstZ_one`,
  `stdQuadCost_stdGauss1D_cov_one`: exact Gaussian diagonal witness values.
* `Papers.arxiv_2504_16890.lem_best_response_marginals_EL_false`,
  `lem_best_response_marginals_Z_lower_false`, `lem_best_response_marginals_Ed_eq_false`,
  `lem_best_response_marginal_mu_false`, `lem_best_response_marginal_nu_false`,
  `lem_dV_dLambda_formula_false`, `lem_dV_dLambda_deriv_false`: Section 3.2 refutations.
* `Papers.arxiv_2504_16890.stdQuadCost_diracZero1D_admissible`,
  `stdQuadCost_diracZero1D_uniqueMinimizer`, `stdQuadCost_diracZero1D_klResidual`,
  `stdQuadCost_diracZero1D_klResidual_tendsto_atTop`,
  `stdQuadCost_diracZero1D_klResidual_hasDerivAt`, `lem_V_Lip_unbounded_false`,
  `lem_V_Lip_false`: closed-form Gaussian-to-Dirac counterexample for `lem:V-Lip`.

## Source correspondence

* `\label{lem:best-response-marginals}` (`arxiv.tex:291-302`), `\eqref{eq:EL}` (`294-295`),
  `\eqref{eq:Z}` (`299`), line `320`, and `\eqref{eq:best-response-marginal-mu}`–
  `\eqref{eq:best-response-marginal-nu}` (`324-329`): `normConstZ_pos`, `normConstZ_le_one`,
  `lem_best_response_marginals_EL_false`, `lem_best_response_marginals_Z_lower_false`,
  `lem_best_response_marginals_Ed_eq_false`, `lem_best_response_marginal_mu_false`,
  `lem_best_response_marginal_nu_false`.
* `\label{lem:dV_dLambda}` (`arxiv.tex:437-443`): `lem_dV_dLambda_formula_false`,
  `lem_dV_dLambda_deriv_false`.
* `\label{lem:V-Lip}` (`arxiv.tex:454-459`): `lem_V_Lip_unbounded_false`, `lem_V_Lip_false`.

## Formalization Notes

* `\label{lem:best-response-marginals}` (`arxiv.tex:291-329`): for `c(x,y) = ‖x-y‖^2` and
  `μ = ν = N(0, I_1)` (satisfying Assumptions 3.1, 3.2 with `\tilde λ = 0, λ = 1`, and 3.3),
  `b[Λ] = \mathrm{diag}(μ)`, `c^* = 0`, `E_d(Λ) = 0`, whereas `Z[1] = 1/\sqrt{5} < 1` and
  `b_1[1] \otimes b_2[1] \neq \sigma[1]`.
* `\label{lem:dV_dLambda}` (`arxiv.tex:437-443`): on the same witness at `Λ = 1`, `V(1) = 0`
  and `V'(1) = 0`, whereas `-2 \log Z[1] + \mathbb{E}_{\sigma[1]}[\log(Z_1 Z_2)] =
  \log(5/3) - 2/5 > 0` and `\mathrm{Cov}_{\sigma[1]}(c, \log(Z_1 Z_2)) = -4/75 \neq 0`.
* `\label{lem:V-Lip}` (`arxiv.tex:454-459`): under Assumptions 3.1 and 3.3 (`μ = N(0, I_1)`,
  `ν = δ_0`, `c(x,y) = ‖x-y‖^2`), `V(Λ) = \frac{1}{2}(\frac{Λ}{Λ+2} - 1 - \log\frac{Λ}{Λ+2})
  \to +\infty` as `Λ \to 0^+`, with `V'(Λ) = -\frac{2}{Λ(Λ+2)^2}` unbounded on `(0, ∞)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_16890

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Positive bounds on partition functions `Z`, `Z₁`, `Z₂` -/

private lemma integral_exp_neg_div_le_one {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ}
    (hf : ∀ x, 0 ≤ f x) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, Real.exp (-f x / lam) ∂ρ ≤ 1 := by
  by_cases h_asm : AEStronglyMeasurable (fun x ↦ Real.exp (-f x / lam)) ρ
  · have hle : ∀ x, Real.exp (-f x / lam) ≤ 1 := fun x ↦
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf x)) hlam.le)
    have hint : Integrable (fun x ↦ Real.exp (-f x / lam)) ρ :=
      (integrable_const (1 : ℝ)).mono h_asm (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one]; exact hle x)
    exact (integral_mono hint (integrable_const 1) hle).trans_eq (by simp)
  · rw [integral_undef (mt Integrable.aestronglyMeasurable h_asm)]; exact zero_le_one

private lemma integral_exp_neg_div_pos {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_lsc : LowerSemicontinuous f) {lam : ℝ} (hlam : 0 < lam) :
    0 < ∫ x, Real.exp (-f x / lam) ∂ρ := by
  have hint : Integrable (fun x ↦ Real.exp (-f x / lam)) ρ :=
    (integrable_const (1 : ℝ)).mono ((hf_lsc.measurable.neg).div_const lam).exp.aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one]
        exact Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf_nonneg x)) hlam.le))
  rw [integral_pos_iff_support_of_nonneg_ae (.of_forall fun x ↦ (Real.exp_pos _).le) hint,
    show Function.support (fun x ↦ Real.exp (-f x / lam)) = Set.univ by
      ext x; simp [(Real.exp_pos _).ne']]
  simp

/-- For a nonnegative cost and probability measures, `Z[Λ] ≤ 1` for every `Λ > 0`. -/
theorem normConstZ_le_one {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hc : ∀ z, 0 ≤ c z) {lam : ℝ} (hlam : 0 < lam) : normConstZ c μ ν lam ≤ 1 :=
  normConstZ_def c μ ν lam ▸ integral_exp_neg_div_le_one hc hlam

/-- Under Assumption 3.1 (`AssumpAdmissible`), `0 < Z[Λ]` for every `Λ > 0`. -/
theorem normConstZ_pos {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hAdm : AssumpAdmissible c μ ν) {lam : ℝ} (hlam : 0 < lam) : 0 < normConstZ c μ ν lam :=
  have := hAdm.mu_prob; have := hAdm.nu_prob
  normConstZ_def c μ ν lam ▸ integral_exp_neg_div_pos hAdm.c_nonneg hAdm.c_lsc hlam

/-- For a nonnegative cost and a probability measure `ν`, `Z₁[Λ](x) ≤ 1` for `Λ > 0`. -/
theorem normConstZ₁_le_one {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_y))} [IsProbabilityMeasure ν]
    (hc : ∀ z, 0 ≤ c z) {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d_x)) :
    normConstZ₁ c ν lam x ≤ 1 :=
  normConstZ₁_def c ν lam x ▸ integral_exp_neg_div_le_one (fun y ↦ hc (x, y)) hlam

/-- Under Assumption 3.1 (`AssumpAdmissible`), `0 < Z₁[Λ](x)` for every `x` and `Λ > 0`. -/
theorem normConstZ₁_pos {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hAdm : AssumpAdmissible c μ ν) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d_x)) : 0 < normConstZ₁ c ν lam x :=
  have := hAdm.nu_prob
  normConstZ₁_def c ν lam x ▸ integral_exp_neg_div_pos (fun y ↦ hAdm.c_nonneg (x, y))
    (hAdm.c_lsc.comp (continuous_const.prodMk continuous_id)) hlam

/-- For a nonnegative cost and a probability measure `μ`, `Z₂[Λ](y) ≤ 1` for `Λ > 0`. -/
theorem normConstZ₂_le_one {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} [IsProbabilityMeasure μ]
    (hc : ∀ z, 0 ≤ c z) {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin d_y)) :
    normConstZ₂ c μ lam y ≤ 1 :=
  normConstZ₂_def c μ lam y ▸ integral_exp_neg_div_le_one (fun x ↦ hc (x, y)) hlam

/-- Under Assumption 3.1 (`AssumpAdmissible`), `0 < Z₂[Λ](y)` for every `y` and `Λ > 0`. -/
theorem normConstZ₂_pos {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hAdm : AssumpAdmissible c μ ν) {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin d_y)) : 0 < normConstZ₂ c μ lam y :=
  have := hAdm.mu_prob
  normConstZ₂_def c μ lam y ▸ integral_exp_neg_div_pos (fun x ↦ hAdm.c_nonneg (x, y))
    (hAdm.c_lsc.comp (continuous_id.prodMk continuous_const)) hlam

/-! ### 2. Concrete 1D Euclidean witnesses and coordinate bridges -/

/-- Standard 1D quadratic transport cost `c(x, y) = ‖x - y‖^2`. -/
def stdQuadCost : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z.1 - z.2‖ ^ 2

/-- Standard 1D Gaussian measure `N(0, I_1)` on `EuclideanSpace ℝ (Fin 1)`. -/
def stdGauss1D : Measure (EuclideanSpace ℝ (Fin 1)) := ProbabilityTheory.multivariateGaussian 0 1

/-- Dirac measure at `0` on `EuclideanSpace ℝ (Fin 1)`. -/
def diracZero1D : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0

theorem stdQuadCost_def :
    stdQuadCost = fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ ‖z.1 - z.2‖ ^ 2 :=
  (rfl)

theorem stdGauss1D_def :
    stdGauss1D = ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1 := (rfl)

theorem diracZero1D_def : diracZero1D = Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) := (rfl)

local instance instIsProbabilityMeasureStdGauss1D : IsProbabilityMeasure stdGauss1D := by
  rw [stdGauss1D_def]; infer_instance

local instance instIsProbabilityMeasureDiracZero1D : IsProbabilityMeasure diracZero1D := by
  rw [diracZero1D_def]; infer_instance

private lemma continuous_stdQuadCost : Continuous stdQuadCost := by rw [stdQuadCost_def]; fun_prop
private lemma measurable_stdQuadCost : Measurable stdQuadCost := continuous_stdQuadCost.measurable

private lemma measurable_stdQuadCost_ofLp :
    Measurable (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
      ENNReal.ofReal (stdQuadCost (WithLp.ofLp z))) :=
  (measurable_stdQuadCost.comp (MeasurableEquiv.toLp 2 _).symm.measurable).ennreal_ofReal

private lemma norm_sq_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

private lemma stdQuadCost_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    stdQuadCost (x, y) = (x 0 - y 0) ^ 2 := by
  rw [stdQuadCost_def]; simpa using norm_sq_fin_one (x - y)

private lemma jointProjLeft_comp_toLp :
    (⇑(jointProjLeft 1 1) ∘
      ⇑(MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) =
      Prod.fst := funext fun _ ↦ jointProjLeft_apply _

private lemma jointProjRight_comp_toLp :
    (⇑(jointProjRight 1 1) ∘
      ⇑(MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) =
      Prod.snd := funext fun _ ↦ jointProjRight_apply _

private def evalZero : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  left_inv x := by ext i; simp [Fin.eq_zero i]
  right_inv _ := rfl
  measurable_toFun := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  measurable_invFun :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_id)).measurable

private lemma evalZero_symm_apply (r : ℝ) (i : Fin 1) : (evalZero.symm r) i = r := rfl

private lemma measurePreserving_evalZero_scaled {v : ℝ} (hv : 0 ≤ v) :
    MeasurePreserving evalZero
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (gaussianReal 0 v.toNNReal) := by
  change MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) _ _
  simpa using measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 1))) (Matrix.PosSemidef.one.smul hv) (i := 0)

private lemma measurePreserving_evalZero :
    MeasurePreserving evalZero stdGauss1D (gaussianReal 0 1) := by
  simpa [stdGauss1D_def] using measurePreserving_evalZero_scaled zero_le_one

private lemma measurePreserving_evalZero_symm :
    MeasurePreserving evalZero.symm (gaussianReal 0 1) stdGauss1D := measurePreserving_evalZero.symm

private lemma measurePreserving_prod_evalZero_symm :
    MeasurePreserving (evalZero.symm.prodCongr evalZero.symm)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (stdGauss1D.prod stdGauss1D) :=
  measurePreserving_evalZero_symm.prod measurePreserving_evalZero_symm

private lemma integrable_norm_sq_stdGauss1D :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) stdGauss1D := by
  have hμ : MemLp id 2 stdGauss1D := by rw [stdGauss1D_def]; exact IsGaussian.memLp_two_id
  exact (memLp_two_iff_integrable_sq_norm hμ.aestronglyMeasurable).mp hμ

private lemma hasFiniteMoment_stdGauss1D : TauCeti.HasFiniteMoment 2 stdGauss1D := by
  have hμ : MemLp id 2 stdGauss1D := by rw [stdGauss1D_def]; exact IsGaussian.memLp_two_id
  rw [TauCeti.hasFiniteMoment_def]; exact ⟨0, by simpa [eDist_eq_eNorm_sub] using hμ.eNorm⟩

private lemma integrable_stdQuadCost_prod_of {ν : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure ν] (hν : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) ν) :
    Integrable stdQuadCost (stdGauss1D.prod ν) := by
  have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      2 * ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2) (stdGauss1D.prod ν) :=
    ((integrable_norm_sq_stdGauss1D.comp_fst ν).const_mul 2).add
      ((hν.comp_snd stdGauss1D).const_mul 2)
  refine hint1.mono measurable_stdQuadCost.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [stdQuadCost_def, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  have htr := TauCeti.norm_sub_sq_le_two_mul z.1 z.2 0; simp only [sub_zero] at htr; linarith

/-! ### 3. Standing assumptions & explicit evaluations on `(stdQuadCost, stdGauss1D, stdGauss1D)` -/

/-- `stdQuadCost` and `stdGauss1D` satisfy Assumption 3.1 (`AssumpAdmissible`). -/
theorem stdQuadCost_stdGauss1D_admissible :
    AssumpAdmissible stdQuadCost stdGauss1D stdGauss1D :=
  ⟨fun _ ↦ sq_nonneg _, continuous_stdQuadCost.lowerSemicontinuous, inferInstance, inferInstance,
    hasFiniteMoment_stdGauss1D, hasFiniteMoment_stdGauss1D,
    integrable_stdQuadCost_prod_of integrable_norm_sq_stdGauss1D⟩

/-- `stdQuadCost` and `stdGauss1D` satisfy Assumption 3.2 (`AssumpConvex 0 1`). -/
theorem stdQuadCost_stdGauss1D_convex :
    AssumpConvex stdQuadCost stdGauss1D stdGauss1D 0 1 := by
  let W := WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
  let diffL : W →L[ℝ] EuclideanSpace ℝ (Fin 1) := jointProjLeft 1 1 - jointProjRight 1 1
  have hc_eq : (fun z : W ↦ stdQuadCost (WithLp.ofLp z)) = fun z ↦ ‖diffL z‖ ^ 2 := by
    ext z; rw [stdQuadCost_def]; dsimp only [diffL]; rw [sub_apply, jointProjLeft_apply,
      jointProjRight_apply]
  have hc_cd : ContDiff ℝ 2 (fun z : W ↦ stdQuadCost (WithLp.ofLp z)) := by
    rw [hc_eq]; exact diffL.contDiff.norm_sq ℝ
  have hc_hess : ∀ z v, (0 : ℝ) * ‖v‖ ^ 2 ≤
      fderiv ℝ (fun w ↦ fderiv ℝ (fun u : W ↦ stdQuadCost (WithLp.ofLp u)) w) z v v := by
    intro z v; rw [zero_mul, hc_eq]
    let hessL : W →L[ℝ] (W →L[ℝ] ℝ) :=
      (2 : ℝ) • (((ContinuousLinearMap.compL ℝ W (EuclideanSpace ℝ (Fin 1)) ℝ).flip diffL).comp
        ((innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] _).comp diffL))
    have h1 : ∀ w, fderiv ℝ (fun u ↦ ‖diffL u‖ ^ 2) w = hessL w := fun w ↦ by
      have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2)
          ((2 : ℕ) • innerSL ℝ (diffL w - 0)) (diffL w) := by
        simpa only [sub_zero] using TauCeti.hasFDerivAt_norm_sq_sub (0 : _) (diffL w)
      refine (hd0.comp w diffL.hasFDerivAt).fderiv.trans ?_; ext u; simp [hessL, two_smul]
    simp_rw [h1]; rw [hessL.hasFDerivAt.fderiv]
    change 0 ≤ 2 * ⟪diffL v, diffL v⟫; rw [real_inner_self_eq_norm_sq]; positivity
  let logp : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    Real.log ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) - ‖x‖ ^ 2 / 2
  have hlogp_cd : ContDiff ℝ 2 logp := contDiff_const.sub ((contDiff_id.norm_sq ℝ).div_const 2)
  have hμ_dens : stdGauss1D = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (logp x))) := by
    rw [stdGauss1D_def, TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0]
    congr 1; ext x
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, Nat.cast_one, Matrix.det_one, Real.one_rpow, mul_one,
      sub_zero, inv_one, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
    dsimp only [logp]
    rw [Real.exp_sub, Real.exp_log (by positivity),
      show -‖x‖ ^ 2 / 2 = -(‖x‖ ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
  have hlogp_hess : ∀ x u, fderiv ℝ (fun w ↦ fderiv ℝ logp w) x u u ≤ -(1 : ℝ) * ‖u‖ ^ 2 := by
    intro x u
    let negI : EuclideanSpace ℝ (Fin 1) →L[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
      -(innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    have h1 : ∀ w, fderiv ℝ logp w = negI w := fun w ↦ by
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ w) w := by
        simpa only [sub_zero, two_smul] using TauCeti.hasFDerivAt_norm_sq_sub (0 : _) w
      have hd0 := (hasFDerivAt_const (Real.log ((2 * Real.pi) ^ (-(1 : ℝ) / 2))) w).sub
        (hsq.const_smul (2⁻¹ : ℝ))
      exact ((hd0.congr_of_eventuallyEq (.of_forall fun y ↦ by dsimp [logp]; ring)).congr_fderiv
        (by ext v; simp [negI]; rfl)).fderiv
    simp_rw [h1]; rw [negI.hasFDerivAt.fderiv]
    change -(⟪u, u⟫) ≤ -(1 : ℝ) * ‖u‖ ^ 2; rw [real_inner_self_eq_norm_sq]; linarith
  exact ⟨hc_cd, hc_hess, ⟨logp, hlogp_cd, hμ_dens, hlogp_hess⟩,
    ⟨logp, hlogp_cd, hμ_dens, hlogp_hess⟩⟩

private def stdGaussDiag :
    TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
  wassersteinOfCoupling stdGauss1D.diagonalCoupling
    (by simpa [stdGauss1D.isCoupling_diagonalCoupling.fst_eq] using hasFiniteMoment_stdGauss1D)
    (by simpa [stdGauss1D.isCoupling_diagonalCoupling.snd_eq] using hasFiniteMoment_stdGauss1D)

private lemma stdGaussDiag_fst :
    (marginalFst stdGaussDiag.toProbabilityMeasure).toMeasure = stdGauss1D := by
  rw [coe_marginalFst, stdGaussDiag, coe_wassersteinOfCoupling, jointOfCoupling_def,
    Measure.map_map (jointProjLeft 1 1).continuous.measurable (MeasurableEquiv.measurable _),
    jointProjLeft_comp_toLp]
  exact stdGauss1D.isCoupling_diagonalCoupling.fst_eq

private lemma stdGaussDiag_snd :
    (marginalSnd stdGaussDiag.toProbabilityMeasure).toMeasure = stdGauss1D := by
  rw [coe_marginalSnd, stdGaussDiag, coe_wassersteinOfCoupling, jointOfCoupling_def,
    Measure.map_map (jointProjRight 1 1).continuous.measurable (MeasurableEquiv.measurable _),
    jointProjRight_comp_toLp]
  exact stdGauss1D.isCoupling_diagonalCoupling.snd_eq

private lemma entropicEnergy_stdGaussDiag (lam : ℝ) :
    entropicEnergy stdQuadCost stdGauss1D stdGauss1D lam stdGaussDiag = 0 := by
  rw [entropicEnergy_def, entropicEnergyProb_def]
  have hc0 : ∫⁻ z, ENNReal.ofReal (stdQuadCost (WithLp.ofLp z)) ∂
      stdGaussDiag.toProbabilityMeasure.toMeasure = 0 := by
    rw [stdGaussDiag, coe_wassersteinOfCoupling, jointOfCoupling_def,
      lintegral_map measurable_stdQuadCost_ofLp (MeasurableEquiv.measurable _),
      ← stdGauss1D.measurePreserving_diagonal.map_eq]
    change ∫⁻ z, ENNReal.ofReal (stdQuadCost z) ∂stdGauss1D.map (fun x ↦ (x, x)) = 0
    rw [lintegral_map measurable_stdQuadCost.ennreal_ofReal (by fun_prop)]; simp [stdQuadCost_def]
  rw [hc0, klResidualOf_def, stdGaussDiag_fst, stdGaussDiag_snd, klDiv_self]; simp

/-- `stdQuadCost` and `stdGauss1D` satisfy Assumption 3.3 (`AssumpUniqueMinimizer`). -/
theorem stdQuadCost_stdGauss1D_uniqueMinimizer :
    AssumpUniqueMinimizer stdQuadCost stdGauss1D stdGauss1D := by
  rw [assumpUniqueMinimizer_def]; intro lam hlam
  refine ⟨stdGaussDiag, fun ρ _ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · change entropicEnergy stdQuadCost stdGauss1D stdGauss1D lam stdGaussDiag ≤
        entropicEnergy stdQuadCost stdGauss1D stdGauss1D lam ρ
    rw [entropicEnergy_stdGaussDiag]; exact bot_le
  · have hle : entropicEnergy stdQuadCost stdGauss1D stdGauss1D lam ρ ≤ 0 := by
      rw [← entropicEnergy_stdGaussDiag lam]; exact hρ (mem_univ stdGaussDiag)
    have heq0 : entropicEnergy stdQuadCost stdGauss1D stdGauss1D lam ρ = 0 := le_antisymm hle bot_le
    rw [entropicEnergy_def, entropicEnergyProb_def, add_eq_zero] at heq0
    obtain ⟨hc_zero, hkl_zero⟩ := heq0
    rw [mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.mpr hlam).ne', klResidualOf_def, add_eq_zero,
      klDiv_eq_zero_iff, klDiv_eq_zero_iff] at hkl_zero
    have hae : ∀ᵐ z ∂ρ.toProbabilityMeasure.toMeasure,
        ENNReal.ofReal (stdQuadCost (WithLp.ofLp z)) = 0 :=
      (lintegral_eq_zero_iff ((measurable_stdQuadCost.comp
        (MeasurableEquiv.toLp 2 _).symm.measurable).ennreal_ofReal)).mp hc_zero
    have hae_eq :
        ∀ᵐ z ∂ρ.toProbabilityMeasure.toMeasure, (WithLp.ofLp z).1 = (WithLp.ofLp z).2 := by
      filter_upwards [hae] with z hz
      rw [ENNReal.ofReal_eq_zero, stdQuadCost_def] at hz
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))))
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [stdGaussDiag, coe_wassersteinOfCoupling, jointOfCoupling_def,
      ← stdGauss1D.measurePreserving_diagonal.map_eq,
      Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
    have hmap_eq : (fun x ↦ MeasurableEquiv.toLp 2 _ (x, x)) ∘ jointProjLeft 1 1 =ᶠ[
        ae ρ.toProbabilityMeasure.toMeasure] id := by
      filter_upwards [hae_eq] with z hz
      exact congrArg (WithLp.toLp 2)
        (Prod.ext (jointProjLeft_apply z) ((jointProjLeft_apply z).trans hz))
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ MeasurableEquiv.toLp 2
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (x, x)) :=
      (MeasurableEquiv.measurable _).comp (measurable_id.prodMk measurable_id)
    rw [← Measure.map_id (μ := ρ.toProbabilityMeasure.toMeasure), Measure.map_congr hmap_eq.symm,
      ← Measure.map_map hmeas (jointProjLeft 1 1).continuous.measurable, ← coe_marginalFst,
      hkl_zero.1]; rfl

/-- For every `Λ > 0`, the best response on `(stdQuadCost, stdGauss1D, stdGauss1D)` has both
marginals equal to `stdGauss1D`, `V(Λ) = 0`, and `E_d(Λ) = 0`. -/
theorem stdQuadCost_stdGauss1D_bestResponse
    (huniq : AssumpUniqueMinimizer stdQuadCost stdGauss1D stdGauss1D)
    {lam : ℝ} (hlam : 0 < lam) :
    (bestResponse stdQuadCost stdGauss1D stdGauss1D huniq lam).toProbabilityMeasure.toMeasure =
      jointOfCoupling stdGauss1D.diagonalCoupling ∧
    (marginalFst (bestResponse stdQuadCost stdGauss1D stdGauss1D huniq lam).toProbabilityMeasure
      ).toMeasure = stdGauss1D ∧
    (marginalSnd (bestResponse stdQuadCost stdGauss1D stdGauss1D huniq lam).toProbabilityMeasure
      ).toMeasure = stdGauss1D ∧ klResidual stdQuadCost stdGauss1D stdGauss1D huniq lam = 0 ∧
    dualEnergy stdQuadCost stdGauss1D stdGauss1D lam = 0 := by
  have hdiag : bestResponse stdQuadCost stdGauss1D stdGauss1D huniq lam = stdGaussDiag := by
    refine (eq_bestResponse_of_isMinOn huniq hlam fun ρ _ ↦ ?_).symm
    change entropicEnergy stdQuadCost stdGauss1D stdGauss1D lam stdGaussDiag ≤
        entropicEnergy stdQuadCost stdGauss1D stdGauss1D lam ρ
    rw [entropicEnergy_stdGaussDiag]; exact bot_le
  have hmeas :
      (bestResponse stdQuadCost stdGauss1D stdGauss1D huniq lam).toProbabilityMeasure.toMeasure =
        jointOfCoupling stdGauss1D.diagonalCoupling := by
    rw [hdiag, stdGaussDiag, coe_wassersteinOfCoupling]
  have hk1 : (marginalFst (bestResponse stdQuadCost stdGauss1D stdGauss1D huniq lam
      ).toProbabilityMeasure).toMeasure = stdGauss1D := by rw [hdiag]; exact stdGaussDiag_fst
  have hk2 : (marginalSnd (bestResponse stdQuadCost stdGauss1D stdGauss1D huniq lam
      ).toProbabilityMeasure).toMeasure = stdGauss1D := by rw [hdiag]; exact stdGaussDiag_snd
  have hV : klResidual stdQuadCost stdGauss1D stdGauss1D huniq lam = 0 := by
    rw [klResidual_def, show klResidualENN stdQuadCost stdGauss1D stdGauss1D huniq lam =
        klResidualOf stdGauss1D stdGauss1D
          (bestResponse stdQuadCost stdGauss1D stdGauss1D huniq lam).toProbabilityMeasure from rfl,
      klResidualOf_def, hk1, hk2, klDiv_self, add_zero, ENNReal.toReal_zero]
  have hEd : dualEnergy stdQuadCost stdGauss1D stdGauss1D lam = 0 := by
    rw [show dualEnergy stdQuadCost stdGauss1D stdGauss1D lam =
        (dualEnergyENN stdQuadCost stdGauss1D stdGauss1D lam).toReal from rfl,
      dualEnergyENN_eq_bestResponse huniq hlam, hdiag, entropicEnergy_stdGaussDiag,
      ENNReal.toReal_zero]
  exact ⟨hmeas, hk1, hk2, hV, hEd⟩

/-- The Kantorovich optimal transport cost between `stdGauss1D` and itself under `stdQuadCost`
equals `0`. -/
theorem stdQuadCost_stdGauss1D_otCost : otCost stdQuadCost stdGauss1D stdGauss1D = 0 := by
  rw [otCost_def, otCostENN_def]
  have hle : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (stdQuadCost z))
      stdGauss1D stdGauss1D ≤ 0 := by
    calc TauCeti.transportCost (fun z ↦ ENNReal.ofReal (stdQuadCost z)) stdGauss1D stdGauss1D
        ≤ ∫⁻ z, ENNReal.ofReal (stdQuadCost z) ∂stdGauss1D.diagonalCoupling :=
          TauCeti.transportCost_le_lintegral stdGauss1D.isCoupling_diagonalCoupling _
      _ = 0 := by
          rw [← stdGauss1D.measurePreserving_diagonal.map_eq,
            lintegral_map (measurable_stdQuadCost.ennreal_ofReal) (by fun_prop)]
          simp [stdQuadCost_def]
  rw [le_antisymm hle bot_le, ENNReal.toReal_zero]

/-! ### 4. Exact Gaussian integrals for `Z`, `Z₁`, `Z₂`, and `Cov_{σ[1]}` -/

private lemma gaussianPDFReal_mul_exp_sub_sq (x y : ℝ) :
    gaussianPDFReal 0 1 y * Real.exp (-(x - y) ^ 2) =
      (Real.sqrt 3)⁻¹ * Real.exp (-x ^ 2 / 3) * gaussianPDFReal (2 * x / 3) (1 / 3 : ℝ≥0) y := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]; dsimp only
  have hsq : Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) =
      Real.sqrt 3 * Real.sqrt (2 * Real.pi * ((1 / 3 : ℝ≥0) : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; ring
  have hexp : Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) * Real.exp (-(x - y) ^ 2) =
      Real.exp (-x ^ 2 / 3) *
        Real.exp (-(y - 2 * x / 3) ^ 2 / (2 * ((1 / 3 : ℝ≥0) : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; ring
  rw [hsq, mul_inv, mul_assoc _ (Real.exp _), hexp]; ring

private lemma gaussianPDFReal_mul_exp_neg_sq_div_three (x : ℝ) :
    gaussianPDFReal 0 1 x * ((Real.sqrt 3)⁻¹ * Real.exp (-x ^ 2 / 3)) =
      (Real.sqrt 5)⁻¹ * gaussianPDFReal 0 (3 / 5 : ℝ≥0) x := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]; dsimp only
  have hpref : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * (Real.sqrt 3)⁻¹ =
      (Real.sqrt 5)⁻¹ * (Real.sqrt (2 * Real.pi * ((3 / 5 : ℝ≥0) : ℝ)))⁻¹ := by
    have h1 : Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) * Real.sqrt 3 =
        Real.sqrt (5 * (2 * Real.pi * ((3 / 5 : ℝ≥0) : ℝ))) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1
      simp only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat]; ring
    rw [← mul_inv, h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5), mul_inv]
  have hexp : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) * Real.exp (-x ^ 2 / 3) =
      Real.exp (-(x - 0) ^ 2 / (2 * ((3 / 5 : ℝ≥0) : ℝ))) := by
    rw [← Real.exp_add]; congr 1
    simp only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat]; ring
  have hreord : ((Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
        Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))) *
      ((Real.sqrt 3)⁻¹ * Real.exp (-x ^ 2 / 3)) =
      ((Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * (Real.sqrt 3)⁻¹) *
        (Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) * Real.exp (-x ^ 2 / 3)) := by ring
  rw [hreord, hpref, hexp]; ring

private lemma integral_exp_neg_sub_sq_mul (x : ℝ) (h : ℝ → ℝ) :
    ∫ y, Real.exp (-(x - y) ^ 2) * h y ∂gaussianReal 0 1 =
      (Real.sqrt 3)⁻¹ * Real.exp (-x ^ 2 / 3) *
        ∫ y, h y ∂gaussianReal (2 * x / 3) (1 / 3 : ℝ≥0) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 / 3 : ℝ≥0) ≠ 0), ← integral_const_mul]
  congr 1; ext y; simp only [smul_eq_mul]
  rw [← mul_assoc (gaussianPDFReal 0 1 y), gaussianPDFReal_mul_exp_sub_sq]; ring

private lemma integral_prod_exp_neg_sub_sq_mul {F : ℝ × ℝ → ℝ}
    (hF : Integrable (fun z : ℝ × ℝ ↦ Real.exp (-(z.1 - z.2) ^ 2) * F z)
      ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    ∫ z : ℝ × ℝ, Real.exp (-(z.1 - z.2) ^ 2) * F z
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (Real.sqrt 5)⁻¹ *
        ∫ x, (∫ y, F (x, y) ∂gaussianReal (2 * x / 3) (1 / 3 : ℝ≥0))
          ∂gaussianReal 0 (3 / 5 : ℝ≥0) := by
  rw [integral_prod _ hF]; simp_rw [integral_exp_neg_sub_sq_mul]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul (by norm_num : (3 / 5 : ℝ≥0) ≠ 0), ← integral_const_mul]
  congr 1; ext x; simp only [smul_eq_mul]
  rw [← mul_assoc (gaussianPDFReal 0 1 x), gaussianPDFReal_mul_exp_neg_sq_div_three]; ring

/-- Exact formula `Z₁[1](x) = (√3)⁻¹ exp(-(x 0)^2 / 3)` for `stdQuadCost` and `stdGauss1D`. -/
theorem stdQuadCost_stdGauss1D_normConstZ₁_one (x : EuclideanSpace ℝ (Fin 1)) :
    normConstZ₁ stdQuadCost stdGauss1D 1 x = (Real.sqrt 3)⁻¹ * Real.exp (-(x 0) ^ 2 / 3) := by
  rw [normConstZ₁_def, ← measurePreserving_evalZero_symm.integral_comp'
    (fun y ↦ Real.exp (-stdQuadCost (x, y) / 1)),
    show (fun u : ℝ ↦ Real.exp (-stdQuadCost (x, evalZero.symm u) / 1)) =
      fun u ↦ Real.exp (-(x 0 - u) ^ 2) * 1 from funext fun u ↦ by
        rw [stdQuadCost_apply, evalZero_symm_apply, div_one, mul_one],
    integral_exp_neg_sub_sq_mul]; simp

/-- Exact formula `Z₂[1](y) = (√3)⁻¹ exp(-(y 0)^2 / 3)` for `stdQuadCost` and `stdGauss1D`. -/
theorem stdQuadCost_stdGauss1D_normConstZ₂_one (y : EuclideanSpace ℝ (Fin 1)) :
    normConstZ₂ stdQuadCost stdGauss1D 1 y = (Real.sqrt 3)⁻¹ * Real.exp (-(y 0) ^ 2 / 3) := by
  rw [normConstZ₂_def, show (fun x ↦ Real.exp (-stdQuadCost (x, y) / 1)) =
      fun x ↦ Real.exp (-stdQuadCost (y, x) / 1) from funext fun x ↦ by
        rw [stdQuadCost_apply, stdQuadCost_apply, sub_sq_comm],
    ← normConstZ₁_def]; exact stdQuadCost_stdGauss1D_normConstZ₁_one y

/-- Exact formula `Z[1] = (√5)⁻¹` for `stdQuadCost` and `stdGauss1D`. -/
theorem stdQuadCost_stdGauss1D_normConstZ_one :
    normConstZ stdQuadCost stdGauss1D stdGauss1D 1 = (Real.sqrt 5)⁻¹ := by
  rw [normConstZ_def, ← measurePreserving_prod_evalZero_symm.integral_comp'
    (fun z ↦ Real.exp (-stdQuadCost z / 1))]
  have hF : Integrable (fun z : ℝ × ℝ ↦ Real.exp (-(z.1 - z.2) ^ 2) * (1 : ℝ))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_const (1 : ℝ)).mono (by fun_prop) (.of_forall fun z ↦ by
      rw [mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  rw [show (fun z : ℝ × ℝ ↦ Real.exp (-stdQuadCost (evalZero.symm.prodCongr evalZero.symm z) / 1))
      = fun z ↦ Real.exp (-(z.1 - z.2) ^ 2) * 1 from funext fun z ↦ by
        change Real.exp (-stdQuadCost (evalZero.symm z.1, evalZero.symm z.2) / 1) = _
        rw [stdQuadCost_apply, evalZero_symm_apply, evalZero_symm_apply, div_one, mul_one],
    integral_prod_exp_neg_sub_sq_mul hF]; simp

private lemma isProbabilityMeasure_boltzmann_one :
    IsProbabilityMeasure (boltzmannProductMeasure stdQuadCost stdGauss1D stdGauss1D 1) := by
  constructor
  rw [boltzmannProductMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hZ := stdQuadCost_stdGauss1D_normConstZ_one
  have hint : Integrable (fun z ↦ (normConstZ stdQuadCost stdGauss1D stdGauss1D 1)⁻¹ *
      Real.exp (-stdQuadCost z / 1)) (stdGauss1D.prod stdGauss1D) :=
    (integrable_const (Real.sqrt 5)).mono
      (measurable_const.mul ((measurable_stdQuadCost.neg.div_const 1).exp)).aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (by rw [hZ]; positivity),
          Real.norm_of_nonneg (Real.sqrt_nonneg _), hZ, inv_inv]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (stdQuadCost_stdGauss1D_admissible.c_nonneg z)) zero_le_one)))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun z ↦ by rw [hZ]; positivity),
    integral_const_mul, ← normConstZ_def,
    inv_mul_cancel₀ (normConstZ_pos stdQuadCost_stdGauss1D_admissible one_pos).ne',
    ENNReal.ofReal_one]

private lemma boltzmann_one_le_smul_prod :
    boltzmannProductMeasure stdQuadCost stdGauss1D stdGauss1D 1 ≤
      ENNReal.ofReal (Real.sqrt 5) • (stdGauss1D.prod stdGauss1D) := by
  rw [Measure.le_iff]; intro s hs
  rw [boltzmannProductMeasure_def, withDensity_apply _ hs, smul_apply, smul_eq_mul,
    ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun z _ ↦ ENNReal.ofReal_le_ofReal ?_
  rw [stdQuadCost_stdGauss1D_normConstZ_one, inv_inv]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (stdQuadCost_stdGauss1D_admissible.c_nonneg z)) zero_le_one))

private lemma memLp_prod_pow_gaussianReal (a b : ℕ) :
    MemLp (fun z : ℝ × ℝ ↦ z.1 ^ a * z.2 ^ b) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (by simpa using TauCeti.memLp_two_eval_gaussianReal 0 1 (Polynomial.X ^ a) :
    MemLp (fun x : ℝ ↦ x ^ a) 2 (gaussianReal 0 1)).mul_prod
    (by simpa using TauCeti.memLp_two_eval_gaussianReal 0 1 (Polynomial.X ^ b) :
      MemLp (fun x : ℝ ↦ x ^ b) 2 (gaussianReal 0 1))

private lemma memLp_coord_prod {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    MemLp (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ f (z.1 0, z.2 0))
      2 (stdGauss1D.prod stdGauss1D) := by
  rw [← measurePreserving_prod_evalZero_symm.map_eq]
  exact ((evalZero.symm.prodCongr evalZero.symm).memLp_map_measure_iff).mpr hf

private lemma integrable_exp_mul_of_memLp {F : ℝ × ℝ → ℝ}
    (hF : Integrable F ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    Integrable (fun z : ℝ × ℝ ↦ Real.exp (-(z.1 - z.2) ^ 2) * F z)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  hF.mono (by fun_prop) (.of_forall fun z ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))

private lemma integral_boltzmann_one_coord {f : ℝ × ℝ → ℝ}
    (hf : Integrable (fun z : ℝ × ℝ ↦ Real.exp (-(z.1 - z.2) ^ 2) * f z)
      ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    ∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), f (z.1 0, z.2 0)
        ∂boltzmannProductMeasure stdQuadCost stdGauss1D stdGauss1D 1 =
      ∫ x, (∫ y, f (x, y) ∂gaussianReal (2 * x / 3) (1 / 3 : ℝ≥0))
        ∂gaussianReal 0 (3 / 5 : ℝ≥0) := by
  have hZ := stdQuadCost_stdGauss1D_normConstZ_one
  have hdens : Measurable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal ((normConstZ stdQuadCost stdGauss1D stdGauss1D 1)⁻¹ *
        Real.exp (-stdQuadCost z / 1))) :=
    (measurable_const.mul (measurable_stdQuadCost.neg.div_const 1).exp).ennreal_ofReal
  rw [boltzmannProductMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hdens (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun z ↦ (ENNReal.ofReal ((normConstZ stdQuadCost stdGauss1D stdGauss1D 1)⁻¹ *
        Real.exp (-stdQuadCost z / 1))).toReal • f (z.1 0, z.2 0)) =
      fun z ↦ Real.sqrt 5 * (Real.exp (-stdQuadCost z / 1) * f (z.1 0, z.2 0)) from funext fun z ↦
        by rw [ENNReal.toReal_ofReal (by rw [hZ]; positivity), hZ, inv_inv, smul_eq_mul, mul_assoc],
    integral_const_mul, ← measurePreserving_prod_evalZero_symm.integral_comp'
      (fun z ↦ Real.exp (-stdQuadCost z / 1) * f (z.1 0, z.2 0)),
    show (fun z : ℝ × ℝ ↦ Real.exp (-stdQuadCost (evalZero.symm.prodCongr evalZero.symm z) / 1) *
        f ((evalZero.symm.prodCongr evalZero.symm z).1 0,
          (evalZero.symm.prodCongr evalZero.symm z).2 0)) =
      fun z ↦ Real.exp (-(z.1 - z.2) ^ 2) * f z from funext fun z ↦ by
        change Real.exp (-stdQuadCost (evalZero.symm z.1, evalZero.symm z.2) / 1) *
          f (evalZero.symm z.1 0, evalZero.symm z.2 0) = _
        rw [stdQuadCost_apply, evalZero_symm_apply, evalZero_symm_apply, div_one],
    integral_prod_exp_neg_sub_sq_mul hf, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', one_mul]

private lemma integral_odd_pow_gaussianReal_zero (v : ℝ≥0) (n : ℕ) :
    ∫ t : ℝ, t ^ (2 * n + 1) ∂gaussianReal 0 v = 0 := by
  have hmap : (gaussianReal 0 v).map (fun t : ℝ ↦ -t) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := 0) (v := v)
  have hcomp : ∫ t : ℝ, (-t) ^ (2 * n + 1) ∂gaussianReal 0 v =
      ∫ t : ℝ, t ^ (2 * n + 1) ∂gaussianReal 0 v := by
    conv_rhs => rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  have hodd : ∫ t : ℝ, (-t) ^ (2 * n + 1) ∂gaussianReal 0 v =
      -(∫ t : ℝ, t ^ (2 * n + 1) ∂gaussianReal 0 v) := by
    simp_rw [Odd.neg_pow (⟨n, rfl⟩ : Odd (2 * n + 1)), integral_neg]
  linarith

private lemma integral_shift_gaussianReal {m : ℝ} {v : ℝ≥0} {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂gaussianReal m v = ∫ t, f (t + m) ∂gaussianReal 0 v := by
  have hmap : (gaussianReal 0 v).map (fun t ↦ t + m) = gaussianReal m v := by
    simpa using gaussianReal_map_add_const (μ := (0 : ℝ)) (v := v) m
  rw [← hmap, integral_map (by fun_prop) hf.aestronglyMeasurable]

private lemma integral_quartic_gaussianReal_zero (v : ℝ≥0) (a0 a1 a2 a3 a4 : ℝ) :
    ∫ t : ℝ, (a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4) ∂gaussianReal 0 v =
      a0 + a2 * (v : ℝ) + a4 * (3 * (v : ℝ) ^ 2) := by
  have hi0 : Integrable (fun _ : ℝ ↦ a0) (gaussianReal 0 v) := integrable_const _
  have hi1 : Integrable (fun t : ℝ ↦ a1 * t) (gaussianReal 0 v) := by
    simpa using (TauCeti.integrable_pow_gaussianReal 0 v 1).const_mul a1
  have hi2 := (TauCeti.integrable_pow_gaussianReal 0 v 2).const_mul a2
  have hi3 := (TauCeti.integrable_pow_gaussianReal 0 v 3).const_mul a3
  have hi4 := (TauCeti.integrable_pow_gaussianReal 0 v 4).const_mul a4
  have hi01 : Integrable (fun t : ℝ ↦ a0 + a1 * t) (gaussianReal 0 v) := hi0.add hi1
  have hi012 : Integrable (fun t : ℝ ↦ a0 + a1 * t + a2 * t ^ 2) _ := hi01.add hi2
  have hi0123 : Integrable (fun t : ℝ ↦ a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) _ := hi012.add hi3
  rw [integral_add hi0123 hi4, integral_add hi012 hi3, integral_add hi01 hi2, integral_add hi0 hi1,
    integral_const, probReal_univ, one_smul, integral_const_mul a1, integral_const_mul a2,
    integral_const_mul a3, integral_const_mul a4]
  have ht1 : ∫ t : ℝ, t ∂gaussianReal 0 v = 0 := by
    simpa only [mul_zero, zero_add, pow_one] using integral_odd_pow_gaussianReal_zero v 0
  have ht2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v 1
  have ht3 : ∫ t : ℝ, t ^ 3 ∂gaussianReal 0 v = 0 := integral_odd_pow_gaussianReal_zero v 1
  have ht4 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
    have h4 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v 2
    norm_num [Nat.doubleFactorial] at h4; simpa [mul_comm, mul_assoc] using h4
  rw [ht1, ht2, ht3, ht4]; ring

private lemma integral_boltzmann_quartic {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ z : ℝ × ℝ, |f z| ≤ C * (1 + z.1 ^ 4 + z.2 ^ 4))
    (a0 a1 a2 a3 a4 : ℝ → ℝ)
    (hpoly : ∀ x t : ℝ, f (x, t + 2 * x / 3) =
      a0 x + a1 x * t + a2 x * t ^ 2 + a3 x * t ^ 3 + a4 x * t ^ 4)
    (b0 b1 b2 b3 b4 : ℝ)
    (hb : ∀ x : ℝ, a0 x + a2 x * (1 / 3 : ℝ) + a4 x * (3 * (1 / 3 : ℝ) ^ 2) =
      b0 + b1 * x + b2 * x ^ 2 + b3 * x ^ 3 + b4 * x ^ 4) :
    ∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), f (z.1 0, z.2 0)
        ∂boltzmannProductMeasure stdQuadCost stdGauss1D stdGauss1D 1 =
      b0 + b2 * (3 / 5 : ℝ) + b4 * (3 * (3 / 5 : ℝ) ^ 2) := by
  have hi : Integrable (fun z : ℝ × ℝ ↦ C * (1 + z.1 ^ 4 + z.2 ^ 4))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (((integrable_const (1 : ℝ)).add ((TauCeti.integrable_pow_gaussianReal 0 1 4).comp_fst _)).add
      ((TauCeti.integrable_pow_gaussianReal 0 1 4).comp_snd _)).const_mul C
  have hf_int : Integrable f ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hi.mono hf_cont.aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]; exact hC z)
  rw [integral_boltzmann_one_coord (integrable_exp_mul_of_memLp hf_int)]
  have hinner : ∀ x : ℝ, ∫ y, f (x, y) ∂gaussianReal (2 * x / 3) (1 / 3 : ℝ≥0) =
      b0 + b1 * x + b2 * x ^ 2 + b3 * x ^ 3 + b4 * x ^ 4 := fun x ↦ by
    have hfx : Continuous (fun y ↦ f (x, y)) := by fun_prop
    rw [integral_shift_gaussianReal hfx,
      show (fun t ↦ f (x, t + 2 * x / 3)) =
        fun t ↦ a0 x + a1 x * t + a2 x * t ^ 2 + a3 x * t ^ 3 + a4 x * t ^ 4 from funext (hpoly x),
      integral_quartic_gaussianReal_zero]
    simpa [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hb x
  simp_rw [hinner]
  simpa [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
    integral_quartic_gaussianReal_zero (3 / 5 : ℝ≥0) b0 b1 b2 b3 b4

private lemma integral_boltzmann_one_moments :
    let σ := boltzmannProductMeasure stdQuadCost stdGauss1D stdGauss1D 1
    (∫ z, stdQuadCost z ∂σ = 2 / 5) ∧
    (∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), (z.1 0) ^ 2 + (z.2 0) ^ 2 ∂σ =
      6 / 5) ∧
    (∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      stdQuadCost z * ((z.1 0) ^ 2 + (z.2 0) ^ 2) ∂σ = 16 / 25) := by
  intro σ
  have hc_eq : stdQuadCost = fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      (z.1 0 - z.2 0) ^ 2 := funext fun z ↦ stdQuadCost_apply z.1 z.2
  have h1 : ∫ z, stdQuadCost z ∂σ = 2 / 5 := by
    rw [hc_eq, integral_boltzmann_quartic (f := fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) (by fun_prop)
      (C := 2) (by norm_num) (fun z ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (z.1 + z.2), sq_nonneg (z.1 ^ 2 - 1), sq_nonneg (z.2 ^ 2 - 1)])
      (fun x ↦ x ^ 2 / 9) (fun x ↦ -2 * x / 3) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ by ring) (1 / 3) 0 (1 / 9) 0 0 (fun _ ↦ by ring)]; norm_num
  have h2 : ∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      (z.1 0) ^ 2 + (z.2 0) ^ 2 ∂σ = 6 / 5 := by
    rw [integral_boltzmann_quartic (f := fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) (by fun_prop)
      (C := 1) (by norm_num) (fun z ↦ by
        rw [abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg (z.1 ^ 2 - 1), sq_nonneg (z.2 ^ 2 - 1)])
      (fun x ↦ 13 * x ^ 2 / 9) (fun x ↦ 4 * x / 3) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ by ring) (1 / 3) 0 (13 / 9) 0 0 (fun _ ↦ by ring)]; norm_num
  have h3 : ∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      stdQuadCost z * ((z.1 0) ^ 2 + (z.2 0) ^ 2) ∂σ = 16 / 25 := by
    rw [hc_eq, integral_boltzmann_quartic
      (f := fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2 * (z.1 ^ 2 + z.2 ^ 2)) (by fun_prop) (C := 4)
      (by norm_num) (fun z ↦ by
        rw [abs_of_nonneg (by positivity)]
        have h1' : (z.1 - z.2) ^ 2 ≤ 2 * (z.1 ^ 2 + z.2 ^ 2) := by nlinarith [sq_nonneg (z.1 + z.2)]
        have h2' : (z.1 ^ 2 + z.2 ^ 2) ^ 2 ≤ 2 * (z.1 ^ 4 + z.2 ^ 4) := by
          nlinarith [sq_nonneg (z.1 ^ 2 - z.2 ^ 2)]
        nlinarith [sq_nonneg z.1, sq_nonneg z.2])
      (fun x ↦ 13 * x ^ 4 / 81) (fun x ↦ -22 * x ^ 3 / 27) (fun x ↦ 2 * x ^ 2 / 3)
      (fun x ↦ 2 * x / 3) (fun _ ↦ 1) (fun _ _ ↦ by ring) (1 / 3) 0 (2 / 9) 0 (13 / 81)
      (fun _ ↦ by ring)]; norm_num
  exact ⟨h1, h2, h3⟩

private lemma log_normConstZ_prod_one (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    Real.log (normConstZ₁ stdQuadCost stdGauss1D 1 z.1 *
      normConstZ₂ stdQuadCost stdGauss1D 1 z.2) =
      -Real.log 3 - ((z.1 0) ^ 2 + (z.2 0) ^ 2) / 3 := by
  rw [stdQuadCost_stdGauss1D_normConstZ₁_one, stdQuadCost_stdGauss1D_normConstZ₂_one]
  have hsq : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hmul : (Real.sqrt 3)⁻¹ * Real.exp (-(z.1 0) ^ 2 / 3) *
      ((Real.sqrt 3)⁻¹ * Real.exp (-(z.2 0) ^ 2 / 3)) =
      (3 : ℝ)⁻¹ * Real.exp (-(((z.1 0) ^ 2 + (z.2 0) ^ 2) / 3)) := by
    rw [show (Real.sqrt 3)⁻¹ * Real.exp (-(z.1 0) ^ 2 / 3) *
        ((Real.sqrt 3)⁻¹ * Real.exp (-(z.2 0) ^ 2 / 3)) = ((Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹) *
        (Real.exp (-(z.1 0) ^ 2 / 3) * Real.exp (-(z.2 0) ^ 2 / 3)) by ring, hsq, ← Real.exp_add]
    congr 2; ring
  rw [hmul, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring

/-- Exact values on the standard Gaussian diagonal witness at `Λ = 1`:
`-2 log Z[1] + E_{σ[1]}[log(Z₁ Z₂)] = log(5/3) - 2/5 > 0` and
`Cov_{σ[1]}(c, log(Z₁ Z₂)) = -4/75 < 0`. -/
theorem stdQuadCost_stdGauss1D_cov_one :
    let σ := boltzmannProductMeasure stdQuadCost stdGauss1D stdGauss1D 1
    let g := fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      Real.log (normConstZ₁ stdQuadCost stdGauss1D 1 z.1 *
        normConstZ₂ stdQuadCost stdGauss1D 1 z.2)
    (-2 * Real.log (normConstZ stdQuadCost stdGauss1D stdGauss1D 1) + ∫ z, g z ∂σ =
      Real.log (5 / 3) - 2 / 5) ∧
    (cov[stdQuadCost, g; σ] = -4 / 75) ∧
    (∫ z, stdQuadCost z * g z ∂σ - (∫ z, stdQuadCost z ∂σ) * (∫ z, g z ∂σ) = -4 / 75) := by
  intro σ g; have := isProbabilityMeasure_boltzmann_one
  have hg_eq : g = fun z ↦ -Real.log 3 - ((z.1 0) ^ 2 + (z.2 0) ^ 2) / 3 :=
    funext log_normConstZ_prod_one
  have hc_prod : MemLp stdQuadCost 2 (stdGauss1D.prod stdGauss1D) := by
    rw [show stdQuadCost = fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (z.1 0 - z.2 0) ^ 2 from funext fun z ↦ stdQuadCost_apply z.1 z.2]
    refine memLp_coord_prod (f := fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) ?_
    convert ((memLp_prod_pow_gaussianReal 2 0).add
      ((memLp_prod_pow_gaussianReal 1 1).const_mul (-2))).add
      (memLp_prod_pow_gaussianReal 0 2) using 1
    ext z; simp only [Pi.add_apply, pow_zero, pow_one, mul_one, one_mul]; ring
  have hsq_prod : MemLp (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      (z.1 0) ^ 2 + (z.2 0) ^ 2) 2 (stdGauss1D.prod stdGauss1D) :=
    memLp_coord_prod <| by
      simpa [pow_zero, mul_one, one_mul] using
        (memLp_prod_pow_gaussianReal 2 0).add (memLp_prod_pow_gaussianReal 0 2)
  have hc_mem :=
    (hc_prod.smul_measure ENNReal.ofReal_ne_top).mono_measure boltzmann_one_le_smul_prod
  have hsq_mem :=
    (hsq_prod.smul_measure ENNReal.ofReal_ne_top).mono_measure boltzmann_one_le_smul_prod
  have hg_mem : MemLp g 2 σ := by
    rw [hg_eq]
    exact (memLp_const (-Real.log 3)).sub (by simpa [div_eq_inv_mul] using hsq_mem.const_mul 3⁻¹)
  obtain ⟨hm_cost, hm_sq, hm_mul⟩ := integral_boltzmann_one_moments
  have hg_int : ∫ z, g z ∂σ = -Real.log 3 - 2 / 5 := by
    rw [hg_eq, integral_sub (integrable_const _) ((hsq_mem.integrable one_le_two).div_const 3),
      integral_const, probReal_univ, one_smul, integral_div, hm_sq]; norm_num
  have hformula : -2 * Real.log (normConstZ stdQuadCost stdGauss1D stdGauss1D 1) +
      ∫ z, g z ∂σ = Real.log (5 / 3) - 2 / 5 := by
    rw [stdQuadCost_stdGauss1D_normConstZ_one, hg_int, Real.log_inv, Real.sqrt_eq_rpow,
      Real.log_rpow (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
  have hmul_int : ∫ z, stdQuadCost z * g z ∂σ = -Real.log 3 * (2 / 5) - (16 / 25) / 3 := by
    have hpm : Integrable (fun z ↦ stdQuadCost z * ((z.1 0) ^ 2 + (z.2 0) ^ 2)) σ :=
      hc_mem.integrable_mul hsq_mem
    rw [show (fun z ↦ stdQuadCost z * g z) = fun z ↦ (-Real.log 3) * stdQuadCost z -
        (stdQuadCost z * ((z.1 0) ^ 2 + (z.2 0) ^ 2)) / 3 by ext z; rw [hg_eq]; ring,
      integral_sub ((hc_mem.integrable one_le_two).const_mul _) (hpm.div_const 3),
      integral_const_mul, integral_div, hm_cost, hm_mul]
  have hsub : ∫ z, stdQuadCost z * g z ∂σ - (∫ z, stdQuadCost z ∂σ) * (∫ z, g z ∂σ) = -4 / 75 := by
    rw [hmul_int, hm_cost, hg_int]; ring
  exact ⟨hformula, by rw [covariance_eq_sub hc_mem hg_mem]; simpa [Pi.mul_apply] using hsub, hsub⟩

/-! ### 5. Refutations of `lem:best-response-marginals` and `lem:dV_dLambda` -/

private lemma stdGauss1D_Icc_pos {a b : ℝ} (hab : a < b) :
    0 < stdGauss1D {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} := by
  have hpre : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} = evalZero ⁻¹' Set.Icc a b := rfl
  rw [hpre, measurePreserving_evalZero.measure_preimage measurableSet_Icc.nullMeasurableSet,
    pos_iff_ne_zero]; intro h0
  have hvol : volume (Set.Icc a b) = 0 := gaussianReal_absolutelyContinuous' (0 : ℝ) one_ne_zero h0
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos] at hvol; linarith

private lemma ne_withDensity_of_le_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set Ω} (hS : MeasurableSet S) (hS_pos : 0 < μ S) (hS_top : μ S ≠ ⊤)
    {f : Ω → ℝ} (hf_le : ∀ x ∈ S, f x ≤ 2⁻¹) :
    μ ≠ μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  have hdens_le : (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) S ≤ (2⁻¹ : ℝ≥0∞) * μ S := by
    rw [withDensity_apply _ hS, ← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun x hx ↦ ?_
    calc ENNReal.ofReal (f x) ≤ ENNReal.ofReal (2⁻¹ : ℝ) := ENNReal.ofReal_le_ofReal (hf_le x hx)
      _ = (2⁻¹ : ℝ≥0∞) := by rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  intro heq; rw [← heq, mul_comm (2⁻¹ : ℝ≥0∞)] at hdens_le
  have hmul_lt : μ S * (2⁻¹ : ℝ≥0∞) < μ S * 1 :=
    ENNReal.mul_lt_mul_right hS_pos.ne' hS_top (show (2⁻¹ : ℝ≥0∞) < 1 by norm_num)
  rw [mul_one] at hmul_lt; exact (lt_of_le_of_lt hdens_le hmul_lt).false

/-- Concrete disproof of `\eqref{eq:EL}` on `(stdQuadCost, stdGauss1D, stdGauss1D)` at `Λ = 1`. -/
theorem stdGauss_bestResponse_EL_ne
    (huniq : AssumpUniqueMinimizer stdQuadCost stdGauss1D stdGauss1D) :
    (marginalFst (bestResponse stdQuadCost stdGauss1D stdGauss1D huniq 1).toProbabilityMeasure
      ).toMeasure.prod
      (marginalSnd (bestResponse stdQuadCost stdGauss1D stdGauss1D huniq 1).toProbabilityMeasure
        ).toMeasure ≠ boltzmannProductMeasure stdQuadCost stdGauss1D stdGauss1D 1 := by
  obtain ⟨_, hk1, hk2, _, _⟩ := stdQuadCost_stdGauss1D_bestResponse huniq one_pos
  rw [hk1, hk2, boltzmannProductMeasure_def]
  let S : Set (EuclideanSpace ℝ (Fin 1)) := evalZero ⁻¹' Set.Icc (10 : ℝ) 11
  let T : Set (EuclideanSpace ℝ (Fin 1)) := evalZero ⁻¹' Set.Icc (0 : ℝ) 1
  have hST_pos : 0 < (stdGauss1D.prod stdGauss1D) (S ×ˢ T) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (stdGauss1D_Icc_pos (by norm_num : (10 : ℝ) < 11)).ne'
      (stdGauss1D_Icc_pos (by norm_num : (0 : ℝ) < 1)).ne'
  refine ne_withDensity_of_le_half ((measurableSet_Icc.preimage evalZero.measurable).prod
      (measurableSet_Icc.preimage evalZero.measurable)) hST_pos (measure_ne_top _ _) fun z hz ↦ ?_
  rw [stdQuadCost_stdGauss1D_normConstZ_one, inv_inv]
  have hx10 : (10 : ℝ) ≤ z.1 0 := hz.1.1
  have hy1 : z.2 0 ≤ 1 := hz.2.2
  have hsq : (81 : ℝ) ≤ stdQuadCost z := by rw [stdQuadCost_apply]; nlinarith
  have hexp : Real.exp (-stdQuadCost z / 1) ≤ (82 : ℝ)⁻¹ := by
    rw [div_one, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (stdQuadCost z)]
  have hsqrt5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact (mul_le_mul hsqrt5.le hexp (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

/-- Refutation of `\eqref{eq:EL}` (`lem:best-response-marginals`, `arxiv.tex:294-295`) under all
standing Assumptions 3.1, 3.2, and 3.3. -/
theorem lem_best_response_marginals_EL_false :
    ¬ ∀ (d_x d_y : ℕ) (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
      (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
      (lamTilde lamCvx : ℝ), AssumpAdmissible c μ ν → AssumpConvex c μ ν lamTilde lamCvx →
      0 ≤ lamTilde → 0 < lamCvx → ∀ (huniq : AssumpUniqueMinimizer c μ ν) (lam : ℝ), 0 < lam →
        (marginalFst (bestResponse c μ ν huniq lam).toProbabilityMeasure).toMeasure.prod
          (marginalSnd (bestResponse c μ ν huniq lam).toProbabilityMeasure).toMeasure =
          boltzmannProductMeasure c μ ν lam :=
  fun h ↦ stdGauss_bestResponse_EL_ne stdQuadCost_stdGauss1D_uniqueMinimizer
    (h 1 1 stdQuadCost stdGauss1D stdGauss1D 0 1 stdQuadCost_stdGauss1D_admissible
      stdQuadCost_stdGauss1D_convex le_rfl one_pos stdQuadCost_stdGauss1D_uniqueMinimizer 1 one_pos)

/-- Concrete disproof of the lower bound in `\eqref{eq:Z}` on `(stdQuadCost, stdGauss1D)` at
`Λ = 1`: `Z[1] = 1/√5 < 1 = exp(-c^*/1)`. -/
theorem stdGauss_bestResponse_Z_lower_lt :
    normConstZ stdQuadCost stdGauss1D stdGauss1D 1 <
      Real.exp (-otCost stdQuadCost stdGauss1D stdGauss1D / 1) := by
  rw [stdQuadCost_stdGauss1D_normConstZ_one, stdQuadCost_stdGauss1D_otCost]
  simp only [neg_zero, zero_div, Real.exp_zero, inv_lt_one_iff₀]
  right; rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- Refutation of the lower bound `exp(-c^*/Λ) ≤ Z[Λ]` in `\eqref{eq:Z}`
(`lem:best-response-marginals`, `arxiv.tex:299`) under all standing Assumptions 3.1–3.3. -/
theorem lem_best_response_marginals_Z_lower_false :
    ¬ ∀ (d_x d_y : ℕ) (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
      (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
      (lamTilde lamCvx : ℝ), AssumpAdmissible c μ ν → AssumpConvex c μ ν lamTilde lamCvx →
      0 ≤ lamTilde → 0 < lamCvx → AssumpUniqueMinimizer c μ ν → ∀ lam : ℝ, 0 < lam →
        Real.exp (-otCost c μ ν / lam) ≤ normConstZ c μ ν lam :=
  fun h ↦ (not_le_of_gt stdGauss_bestResponse_Z_lower_lt)
    (h 1 1 stdQuadCost stdGauss1D stdGauss1D 0 1 stdQuadCost_stdGauss1D_admissible
      stdQuadCost_stdGauss1D_convex le_rfl one_pos stdQuadCost_stdGauss1D_uniqueMinimizer 1 one_pos)

/-- Concrete disproof of `-Λ log Z[Λ] = E_d(Λ)` (`arxiv.tex:320`) on
`(stdQuadCost, stdGauss1D)` at `Λ = 1`. -/
theorem stdGauss_bestResponse_Ed_ne :
    -(1 : ℝ) * Real.log (normConstZ stdQuadCost stdGauss1D stdGauss1D 1) ≠
      dualEnergy stdQuadCost stdGauss1D stdGauss1D 1 := by
  rw [(stdQuadCost_stdGauss1D_bestResponse stdQuadCost_stdGauss1D_uniqueMinimizer one_pos).2.2.2.2,
    stdQuadCost_stdGauss1D_normConstZ_one, Real.log_inv]
  have hpos : 0 < Real.log (Real.sqrt 5) :=
    Real.log_pos (by rw [Real.lt_sqrt (by norm_num)]; norm_num); linarith

/-- Refutation of `-Λ log Z[Λ] = E_d(Λ)` (`lem:best-response-marginals`, `arxiv.tex:320`) under
all standing Assumptions 3.1–3.3. -/
theorem lem_best_response_marginals_Ed_eq_false :
    ¬ ∀ (d_x d_y : ℕ) (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
      (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
      (lamTilde lamCvx : ℝ), AssumpAdmissible c μ ν → AssumpConvex c μ ν lamTilde lamCvx →
      0 ≤ lamTilde → 0 < lamCvx → AssumpUniqueMinimizer c μ ν → ∀ lam : ℝ, 0 < lam →
        -lam * Real.log (normConstZ c μ ν lam) = dualEnergy c μ ν lam :=
  fun h ↦ stdGauss_bestResponse_Ed_ne
    (h 1 1 stdQuadCost stdGauss1D stdGauss1D 0 1 stdQuadCost_stdGauss1D_admissible
      stdQuadCost_stdGauss1D_convex le_rfl one_pos stdQuadCost_stdGauss1D_uniqueMinimizer 1 one_pos)

private lemma stdGauss_marginal_density_ne :
    stdGauss1D ≠ stdGauss1D.withDensity (fun x ↦ ENNReal.ofReal
      ((normConstZ stdQuadCost stdGauss1D stdGauss1D 1)⁻¹ *
        normConstZ₁ stdQuadCost stdGauss1D 1 x)) := by
  refine ne_withDensity_of_le_half (S := evalZero ⁻¹' Set.Icc (10 : ℝ) 11)
    (measurableSet_Icc.preimage evalZero.measurable)
    (stdGauss1D_Icc_pos (by norm_num : (10 : ℝ) < 11)) (measure_ne_top _ _) fun x hx ↦ ?_
  rw [stdQuadCost_stdGauss1D_normConstZ_one, stdQuadCost_stdGauss1D_normConstZ₁_one, inv_inv]
  have hx10 : (10 : ℝ) ≤ x 0 := hx.1
  have hexp : Real.exp (-(x 0) ^ 2 / 3) ≤ 3 / 103 := by
    rw [show -(x 0) ^ 2 / 3 = -((x 0) ^ 2 / 3) by ring, Real.exp_neg,
      show (3 / 103 : ℝ) = (103 / 3 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp ((x 0) ^ 2 / 3), show (100 : ℝ) / 3 ≤ (x 0) ^ 2 / 3 by nlinarith]
  have hcoeff : Real.sqrt 5 * (Real.sqrt 3)⁻¹ ≤ 3 :=
    (mul_le_mul (by rw [Real.sqrt_lt' (by norm_num)]; norm_num : Real.sqrt 5 < 3).le
      (inv_le_one_of_one_le₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num))
      (by positivity) (by norm_num)).trans_eq (mul_one 3)
  rw [← mul_assoc]
  exact (mul_le_mul hcoeff hexp (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

/-- Concrete disproof of `\eqref{eq:best-response-marginal-mu}` on `(stdQuadCost, stdGauss1D)` at
`Λ = 1`. -/
theorem stdGauss_bestResponse_marginal_mu_ne
    (huniq : AssumpUniqueMinimizer stdQuadCost stdGauss1D stdGauss1D) :
    (marginalFst (bestResponse stdQuadCost stdGauss1D stdGauss1D huniq 1).toProbabilityMeasure
      ).toMeasure ≠ stdGauss1D.withDensity (fun x ↦ ENNReal.ofReal
        ((normConstZ stdQuadCost stdGauss1D stdGauss1D 1)⁻¹ *
          normConstZ₁ stdQuadCost stdGauss1D 1 x)) := by
  rw [(stdQuadCost_stdGauss1D_bestResponse huniq one_pos).2.1]; exact stdGauss_marginal_density_ne

/-- Concrete disproof of `\eqref{eq:best-response-marginal-nu}` on `(stdQuadCost, stdGauss1D)` at
`Λ = 1`. -/
theorem stdGauss_bestResponse_marginal_nu_ne
    (huniq : AssumpUniqueMinimizer stdQuadCost stdGauss1D stdGauss1D) :
    (marginalSnd (bestResponse stdQuadCost stdGauss1D stdGauss1D huniq 1).toProbabilityMeasure
      ).toMeasure ≠ stdGauss1D.withDensity (fun y ↦ ENNReal.ofReal
        ((normConstZ stdQuadCost stdGauss1D stdGauss1D 1)⁻¹ *
          normConstZ₂ stdQuadCost stdGauss1D 1 y)) := by
  rw [(stdQuadCost_stdGauss1D_bestResponse huniq one_pos).2.2.1]
  have hZeq : (fun y ↦ normConstZ₂ stdQuadCost stdGauss1D 1 y) =
      fun x ↦ normConstZ₁ stdQuadCost stdGauss1D 1 x := funext fun y ↦ by
    rw [stdQuadCost_stdGauss1D_normConstZ₁_one, stdQuadCost_stdGauss1D_normConstZ₂_one]
  simpa only [hZeq] using stdGauss_marginal_density_ne

/-- Refutation of `\eqref{eq:best-response-marginal-mu}` (`arxiv.tex:324-326`) under all standing
Assumptions 3.1–3.3. -/
theorem lem_best_response_marginal_mu_false :
    ¬ ∀ (d_x d_y : ℕ) (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
      (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
      (lamTilde lamCvx : ℝ), AssumpAdmissible c μ ν → AssumpConvex c μ ν lamTilde lamCvx →
      0 ≤ lamTilde → 0 < lamCvx → ∀ (huniq : AssumpUniqueMinimizer c μ ν) (lam : ℝ), 0 < lam →
        (marginalFst (bestResponse c μ ν huniq lam).toProbabilityMeasure).toMeasure =
          μ.withDensity (fun x ↦ ENNReal.ofReal
            ((normConstZ c μ ν lam)⁻¹ * normConstZ₁ c ν lam x)) :=
  fun h ↦ stdGauss_bestResponse_marginal_mu_ne stdQuadCost_stdGauss1D_uniqueMinimizer
    (h 1 1 stdQuadCost stdGauss1D stdGauss1D 0 1 stdQuadCost_stdGauss1D_admissible
      stdQuadCost_stdGauss1D_convex le_rfl one_pos stdQuadCost_stdGauss1D_uniqueMinimizer 1 one_pos)

/-- Refutation of `\eqref{eq:best-response-marginal-nu}` (`arxiv.tex:327-329`) under all standing
Assumptions 3.1–3.3. -/
theorem lem_best_response_marginal_nu_false :
    ¬ ∀ (d_x d_y : ℕ) (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
      (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
      (lamTilde lamCvx : ℝ), AssumpAdmissible c μ ν → AssumpConvex c μ ν lamTilde lamCvx →
      0 ≤ lamTilde → 0 < lamCvx → ∀ (huniq : AssumpUniqueMinimizer c μ ν) (lam : ℝ), 0 < lam →
        (marginalSnd (bestResponse c μ ν huniq lam).toProbabilityMeasure).toMeasure =
          ν.withDensity (fun y ↦ ENNReal.ofReal
            ((normConstZ c μ ν lam)⁻¹ * normConstZ₂ c μ lam y)) :=
  fun h ↦ stdGauss_bestResponse_marginal_nu_ne stdQuadCost_stdGauss1D_uniqueMinimizer
    (h 1 1 stdQuadCost stdGauss1D stdGauss1D 0 1 stdQuadCost_stdGauss1D_admissible
      stdQuadCost_stdGauss1D_convex le_rfl one_pos stdQuadCost_stdGauss1D_uniqueMinimizer 1 one_pos)

/-- Concrete disproof of the formula `V = -2 log Z + E_σ[log(Z₁ Z₂)]` on
`(stdQuadCost, stdGauss1D)` at `Λ = 1`. -/
theorem stdGauss_dV_dLambda_formula_ne
    (huniq : AssumpUniqueMinimizer stdQuadCost stdGauss1D stdGauss1D) :
    klResidual stdQuadCost stdGauss1D stdGauss1D huniq 1 ≠
      -2 * Real.log (normConstZ stdQuadCost stdGauss1D stdGauss1D 1) +
        ∫ z, Real.log (normConstZ₁ stdQuadCost stdGauss1D 1 z.1 *
          normConstZ₂ stdQuadCost stdGauss1D 1 z.2)
          ∂(boltzmannProductMeasure stdQuadCost stdGauss1D stdGauss1D 1) := by
  rw [(stdQuadCost_stdGauss1D_bestResponse huniq one_pos).2.2.2.1,
    stdQuadCost_stdGauss1D_cov_one.1]
  have hlt := Real.add_one_lt_exp (by norm_num : (-(2 / 5 : ℝ)) ≠ 0)
  rw [Real.exp_neg] at hlt
  have hexp : Real.exp (2 / 5 : ℝ) < 5 / 3 := by
    rw [← inv_inv (Real.exp (2 / 5 : ℝ)), show (5 / 3 : ℝ) = (3 / 5 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (inv_pos.mpr (Real.exp_pos _)) (by norm_num)).mpr (by linarith)
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp; rw [Real.log_exp] at hlog; linarith

/-- Refutation of `V = -2 log Z + E_σ[log(Z₁ Z₂)]` (`lem:dV_dLambda`, `arxiv.tex:438`) under all
standing Assumptions 3.1–3.3. -/
theorem lem_dV_dLambda_formula_false :
    ¬ ∀ (d_x d_y : ℕ) (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
      (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
      (lamTilde lamCvx : ℝ), AssumpAdmissible c μ ν → AssumpConvex c μ ν lamTilde lamCvx →
      0 ≤ lamTilde → 0 < lamCvx → ∀ (huniq : AssumpUniqueMinimizer c μ ν) (lam : ℝ), 0 < lam →
        klResidual c μ ν huniq lam =
          -2 * Real.log (normConstZ c μ ν lam) +
            ∫ z, Real.log (normConstZ₁ c ν lam z.1 * normConstZ₂ c μ lam z.2)
              ∂(boltzmannProductMeasure c μ ν lam) :=
  fun h ↦ stdGauss_dV_dLambda_formula_ne stdQuadCost_stdGauss1D_uniqueMinimizer
    (h 1 1 stdQuadCost stdGauss1D stdGauss1D 0 1 stdQuadCost_stdGauss1D_admissible
      stdQuadCost_stdGauss1D_convex le_rfl one_pos stdQuadCost_stdGauss1D_uniqueMinimizer 1 one_pos)

/-- Concrete disproof of `dV/dΛ = Λ⁻² Cov_σ(c, log(Z₁ Z₂))` on `(stdQuadCost, stdGauss1D)` at
`Λ = 1`, where `V'(1) = 0` whereas the covariance equals `-4/75`. -/
theorem stdGauss_dV_dLambda_deriv_ne
    (huniq : AssumpUniqueMinimizer stdQuadCost stdGauss1D stdGauss1D) :
    let σ := boltzmannProductMeasure stdQuadCost stdGauss1D stdGauss1D 1
    let g := fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      Real.log (normConstZ₁ stdQuadCost stdGauss1D 1 z.1 *
        normConstZ₂ stdQuadCost stdGauss1D 1 z.2)
    deriv (klResidual stdQuadCost stdGauss1D stdGauss1D huniq) 1 ≠
      (1 ^ 2 : ℝ)⁻¹ * cov[stdQuadCost, g; σ] ∧
    deriv (klResidual stdQuadCost stdGauss1D stdGauss1D huniq) 1 ≠
      (1 ^ 2 : ℝ)⁻¹ *
        (∫ z, stdQuadCost z * g z ∂σ - (∫ z, stdQuadCost z ∂σ) * (∫ z, g z ∂σ)) := by
  intro σ g
  have hev : klResidual stdQuadCost stdGauss1D stdGauss1D huniq =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds one_pos] with lam hlam
    exact (stdQuadCost_stdGauss1D_bestResponse huniq hlam).2.2.2.1
  have hderiv : deriv (klResidual stdQuadCost stdGauss1D stdGauss1D huniq) 1 = 0 :=
    ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  rw [hderiv, stdQuadCost_stdGauss1D_cov_one.2.1, stdQuadCost_stdGauss1D_cov_one.2.2]
  constructor <;> norm_num

/-- Refutation of `dV/dΛ = Λ⁻² Cov_σ(c, log(Z₁ Z₂))` (`lem:dV_dLambda`, `arxiv.tex:440-442`)
under all standing Assumptions 3.1–3.3. -/
theorem lem_dV_dLambda_deriv_false :
    (¬ ∀ (d_x d_y : ℕ) (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
        (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
        (lamTilde lamCvx : ℝ), AssumpAdmissible c μ ν → AssumpConvex c μ ν lamTilde lamCvx →
        0 ≤ lamTilde → 0 < lamCvx → ∀ (huniq : AssumpUniqueMinimizer c μ ν) (lam : ℝ), 0 < lam →
          deriv (klResidual c μ ν huniq) lam =
            (lam ^ 2)⁻¹ * cov[c, fun z ↦ Real.log (normConstZ₁ c ν lam z.1 *
              normConstZ₂ c μ lam z.2); boltzmannProductMeasure c μ ν lam]) ∧
    (¬ ∀ (d_x d_y : ℕ) (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
        (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
        (lamTilde lamCvx : ℝ), AssumpAdmissible c μ ν → AssumpConvex c μ ν lamTilde lamCvx →
        0 ≤ lamTilde → 0 < lamCvx → ∀ (huniq : AssumpUniqueMinimizer c μ ν) (lam : ℝ), 0 < lam →
          deriv (klResidual c μ ν huniq) lam =
            (lam ^ 2)⁻¹ * (∫ z, c z * Real.log (normConstZ₁ c ν lam z.1 *
                normConstZ₂ c μ lam z.2) ∂boltzmannProductMeasure c μ ν lam -
              (∫ z, c z ∂boltzmannProductMeasure c μ ν lam) *
                ∫ z, Real.log (normConstZ₁ c ν lam z.1 * normConstZ₂ c μ lam z.2)
                  ∂boltzmannProductMeasure c μ ν lam)) :=
  let hne := stdGauss_dV_dLambda_deriv_ne stdQuadCost_stdGauss1D_uniqueMinimizer
  ⟨fun h ↦ hne.1 (h 1 1 stdQuadCost stdGauss1D stdGauss1D 0 1
      stdQuadCost_stdGauss1D_admissible stdQuadCost_stdGauss1D_convex le_rfl one_pos
      stdQuadCost_stdGauss1D_uniqueMinimizer 1 one_pos),
    fun h ↦ hne.2 (h 1 1 stdQuadCost stdGauss1D stdGauss1D 0 1
      stdQuadCost_stdGauss1D_admissible stdQuadCost_stdGauss1D_convex le_rfl one_pos
      stdQuadCost_stdGauss1D_uniqueMinimizer 1 one_pos)⟩

/-! ### 6. Closed-form Gaussian-to-Dirac counterexample for `lem:V-Lip` -/

/-- `(stdQuadCost, stdGauss1D, diracZero1D)` satisfies Assumption 3.1 (`AssumpAdmissible`). -/
theorem stdQuadCost_diracZero1D_admissible :
    AssumpAdmissible stdQuadCost stdGauss1D diracZero1D :=
  ⟨fun _ ↦ sq_nonneg _, continuous_stdQuadCost.lowerSemicontinuous, inferInstance, inferInstance,
    hasFiniteMoment_stdGauss1D,
    by rw [diracZero1D_def]; exact TauCeti.hasFiniteMoment_dirac 2 0,
    integrable_stdQuadCost_prod_of (by rw [diracZero1D_def]; exact integrable_dirac (by simp))⟩

private def tiltedGauss1D (lam : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ProbabilityTheory.multivariateGaussian 0 ((lam / (lam + 2) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))

private lemma tiltedCov_posDef {lam : ℝ} (hlam : 0 < lam) :
    ((lam / (lam + 2) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (by positivity)

private lemma integral_exp_neg_norm_sq_div {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : EuclideanSpace ℝ (Fin 1), Real.exp (-(‖x‖ ^ 2 / lam)) ∂stdGauss1D =
      Real.sqrt (lam / (lam + 2)) := by
  rw [← measurePreserving_evalZero_symm.integral_comp' (fun x ↦ Real.exp (-(‖x‖ ^ 2 / lam))),
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heq : (fun u : ℝ ↦ gaussianPDFReal 0 1 u • Real.exp (-(‖evalZero.symm u‖ ^ 2 / lam))) =
      fun u ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 + 1 / lam) * u ^ 2) := by
    ext u; rw [smul_eq_mul, gaussianPDFReal_def, norm_sq_fin_one, evalZero_symm_apply]
    simp only [NNReal.coe_one, mul_one, sub_zero]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [heq, integral_const_mul, integral_gaussian (1 / 2 + 1 / lam), inv_mul_eq_div,
    ← Real.sqrt_div (by positivity)]
  congr 1; field_simp [hlam.ne', (by positivity : 0 < lam + 2)]

private lemma stdGauss1D_tilted_eq {lam : ℝ} (hlam : 0 < lam) :
    stdGauss1D.tilted (fun x : EuclideanSpace ℝ (Fin 1) ↦ -(‖x‖ ^ 2 / lam)) =
      tiltedGauss1D lam := by
  ext s hs
  rw [tilted_apply' _ _ hs]; simp_rw [integral_exp_neg_norm_sq_div hlam]
  rw [stdGauss1D_def, TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) hs, tiltedGauss1D,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (tiltedCov_posDef hlam) 0,
    withDensity_apply _ hs]
  congr 1; ext x
  rw [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDF_def,
    ← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hdet : ((lam / (lam + 2) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = lam / (lam + 2) := by
    rw [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
  have hinv : ((lam / (lam + 2) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      ((lam + 2) / lam : ℝ) • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
      show ((lam + 2) / lam) * (lam / (lam + 2)) = 1 by field_simp [hlam.ne'], one_smul]
  simp only [Fintype.card_fin, Nat.cast_one, Matrix.det_one, Real.one_rpow, mul_one,
    sub_zero, inv_one, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [hdet, hinv, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
    inner_smul_right, real_inner_self_eq_norm_sq]
  have hpref : (Real.sqrt (lam / (lam + 2)))⁻¹ = (lam / (lam + 2)) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; norm_num
  have hexp : Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2 / lam)) =
      Real.exp (-((lam + 2) / lam * ‖x‖ ^ 2) / 2) := by
    rw [← Real.exp_add]; congr 1; field_simp [hlam.ne']; ring
  have hreord : ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) *
      (Real.exp (-(‖x‖ ^ 2 / lam)) / Real.sqrt (lam / (lam + 2))) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.sqrt (lam / (lam + 2)))⁻¹ *
        (Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2 / lam))) := by ring
  rw [hreord, hpref, hexp]

private lemma eq_dirac_of_ac_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {x₀ : X} (hac : ρ ≪ Measure.dirac x₀) :
    ρ = Measure.dirac x₀ := by
  have hc0 : ρ {x₀}ᶜ = 0 := hac (by simp)
  have hx1 : ρ {x₀} = 1 := by
    have hsum := measure_add_measure_compl (μ := ρ) (measurableSet_singleton x₀)
    rwa [hc0, add_zero, measure_univ] at hsum
  ext s hs
  by_cases hmem : x₀ ∈ s
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hmem, Pi.one_apply]
    exact le_antisymm prob_le_one
      (hx1.symm.trans_le (measure_mono (Set.singleton_subset_iff.mpr hmem)))
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hmem]
    exact le_antisymm (le_trans (measure_mono (show s ⊆ ({x₀} : Set X)ᶜ from
      fun x hx hx0 ↦ hmem (Set.mem_singleton_iff.mp hx0 ▸ hx))) hc0.le) bot_le

private def diracTargetOptimal (lam : ℝ) :
    TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
  have : IsProbabilityMeasure (tiltedGauss1D lam) := by rw [tiltedGauss1D]; infer_instance
  have h1 : TauCeti.HasFiniteMoment 2 ((tiltedGauss1D lam).prod diracZero1D).fst := by
    have hmem : MemLp id 2 (tiltedGauss1D lam) := by
      rw [tiltedGauss1D]; exact IsGaussian.memLp_two_id
    rw [Measure.fst_prod, TauCeti.hasFiniteMoment_def]
    exact ⟨0, by simpa [eDist_eq_eNorm_sub] using hmem.eNorm⟩
  have h2 : TauCeti.HasFiniteMoment 2 ((tiltedGauss1D lam).prod diracZero1D).snd := by
    rw [Measure.snd_prod, diracZero1D_def]; exact TauCeti.hasFiniteMoment_dirac 2 0
  wassersteinOfCoupling ((tiltedGauss1D lam).prod diracZero1D) h1 h2

private lemma diracTargetOptimal_fst (lam : ℝ) :
    (marginalFst (diracTargetOptimal lam).toProbabilityMeasure).toMeasure = tiltedGauss1D lam := by
  have : IsProbabilityMeasure (tiltedGauss1D lam) := by rw [tiltedGauss1D]; infer_instance
  rw [diracTargetOptimal, coe_marginalFst, coe_wassersteinOfCoupling, jointOfCoupling_def,
    Measure.map_map (jointProjLeft 1 1).continuous.measurable (MeasurableEquiv.measurable _),
    jointProjLeft_comp_toLp]; exact Measure.fst_prod

private lemma diracTargetOptimal_snd (lam : ℝ) :
    (marginalSnd (diracTargetOptimal lam).toProbabilityMeasure).toMeasure = diracZero1D := by
  have : IsProbabilityMeasure (tiltedGauss1D lam) := by rw [tiltedGauss1D]; infer_instance
  rw [diracTargetOptimal, coe_marginalSnd, coe_wassersteinOfCoupling, jointOfCoupling_def,
    Measure.map_map (jointProjRight 1 1).continuous.measurable (MeasurableEquiv.measurable _),
    jointProjRight_comp_toLp]; exact Measure.snd_prod

private lemma couplingOfJoint_eq_prod_diracZero1D
    (ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
    (hsnd : (marginalSnd ρ.toProbabilityMeasure).toMeasure = diracZero1D) :
    couplingOfJoint ρ.toProbabilityMeasure.toMeasure =
      (marginalFst ρ.toProbabilityMeasure).toMeasure.prod diracZero1D := by
  let ρ₁ := (marginalFst ρ.toProbabilityMeasure).toMeasure
  have hcoup : TauCeti.IsCoupling (couplingOfJoint ρ.toProbabilityMeasure.toMeasure) ρ₁
      diracZero1D := ⟨couplingOfJoint_fst _, by rw [couplingOfJoint_snd, hsnd]⟩
  have hswap : (couplingOfJoint ρ.toProbabilityMeasure.toMeasure).map Prod.swap =
      ρ₁.map (Prod.mk (0 : EuclideanSpace ℝ (Fin 1))) := by
    have hs := hcoup.swap; rw [diracZero1D_def] at hs; exact hs.eq_map_prodMk
  calc couplingOfJoint ρ.toProbabilityMeasure.toMeasure
      = ((couplingOfJoint ρ.toProbabilityMeasure.toMeasure).map Prod.swap).map Prod.swap := by
        rw [Measure.map_map measurable_swap measurable_swap]; simp
    _ = ρ₁.prod diracZero1D := by
        rw [hswap, Measure.map_map measurable_swap (by fun_prop), diracZero1D_def,
          Measure.prod_dirac]; rfl

private lemma entropicEnergy_diracTarget_eq {lam : ℝ} (hlam : 0 < lam)
    {ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))}
    (hsnd : (marginalSnd ρ.toProbabilityMeasure).toMeasure = diracZero1D) :
    entropicEnergy stdQuadCost stdGauss1D diracZero1D lam ρ =
      ENNReal.ofReal lam * klDiv (marginalFst ρ.toProbabilityMeasure).toMeasure
        (tiltedGauss1D lam) +
      ENNReal.ofReal (lam * (-Real.log (Real.sqrt (lam / (lam + 2))))) := by
  let ρ₁ := (marginalFst ρ.toProbabilityMeasure).toMeasure
  have hρ₁_prob : IsProbabilityMeasure ρ₁ := (marginalFst ρ.toProbabilityMeasure).prop
  have hρ_eq : ρ.toProbabilityMeasure.toMeasure = jointOfCoupling (ρ₁.prod diracZero1D) := by
    rw [← couplingOfJoint_eq_prod_diracZero1D ρ hsnd, jointOfCoupling_couplingOfJoint]
  have hcost :
      ∫⁻ z, ENNReal.ofReal (stdQuadCost (WithLp.ofLp z)) ∂ρ.toProbabilityMeasure.toMeasure =
      ENNReal.ofReal lam * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 / lam) ∂ρ₁ := by
    rw [hρ_eq, jointOfCoupling_def,
      lintegral_map measurable_stdQuadCost_ofLp (MeasurableEquiv.measurable _),
      diracZero1D_def, Measure.prod_dirac]
    change ∫⁻ z, ENNReal.ofReal (stdQuadCost z) ∂ρ₁.map (fun x ↦ (x, 0)) = _
    rw [lintegral_map measurable_stdQuadCost.ennreal_ofReal (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    congr 1; ext x
    simp only [stdQuadCost_def, sub_zero, ← ENNReal.ofReal_mul hlam.le, mul_div_cancel₀ _ hlam.ne']
  have htilt := congrArg (ENNReal.ofReal lam * ·)
    (TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := ρ₁) (ν := stdGauss1D)
      (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / lam)
      (by fun_prop) (.of_forall fun _ ↦ by positivity))
  simp only [mul_add, ← ENNReal.ofReal_mul hlam.le] at htilt
  rw [stdGauss1D_tilted_eq hlam] at htilt
  rw [entropicEnergy_def, entropicEnergyProb_def, klResidualOf_def, hsnd, klDiv_self, add_zero,
    hcost]
  change (ENNReal.ofReal lam * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 / lam) ∂ρ₁) +
      ENNReal.ofReal lam * klDiv ρ₁ stdGauss1D = _
  rw [← htilt, ← integral_exp_neg_norm_sq_div hlam]

private lemma entropicEnergy_diracTarget_eq_top {lam : ℝ} (hlam : 0 < lam)
    {ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))}
    (hsnd : (marginalSnd ρ.toProbabilityMeasure).toMeasure ≠ diracZero1D) :
    entropicEnergy stdQuadCost stdGauss1D diracZero1D lam ρ = ⊤ := by
  have hnotac : ¬ (marginalSnd ρ.toProbabilityMeasure).toMeasure ≪ diracZero1D := fun hac ↦ by
    have : IsProbabilityMeasure (marginalSnd ρ.toProbabilityMeasure).toMeasure :=
      (marginalSnd ρ.toProbabilityMeasure).prop
    rw [diracZero1D_def] at hac hsnd; exact hsnd (eq_dirac_of_ac_dirac hac)
  rw [entropicEnergy_def, entropicEnergyProb_def, klResidualOf_def, klDiv_of_not_ac hnotac,
    add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam).ne', add_top]

private lemma isMinOn_diracTargetOptimal {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (entropicEnergy stdQuadCost stdGauss1D diracZero1D lam) Set.univ
      (diracTargetOptimal lam) := by
  have : IsProbabilityMeasure (tiltedGauss1D lam) := by rw [tiltedGauss1D]; infer_instance
  intro ρ _
  change entropicEnergy stdQuadCost stdGauss1D diracZero1D lam (diracTargetOptimal lam) ≤
      entropicEnergy stdQuadCost stdGauss1D diracZero1D lam ρ
  by_cases hsnd : (marginalSnd ρ.toProbabilityMeasure).toMeasure = diracZero1D
  · rw [entropicEnergy_diracTarget_eq hlam (diracTargetOptimal_snd lam), diracTargetOptimal_fst,
      klDiv_self, mul_zero, zero_add, entropicEnergy_diracTarget_eq hlam hsnd]
    exact le_add_self
  · rw [entropicEnergy_diracTarget_eq_top hlam hsnd]; exact le_top

/-- `(stdQuadCost, stdGauss1D, diracZero1D)` satisfies Assumption 3.3 (`AssumpUniqueMinimizer`). -/
theorem stdQuadCost_diracZero1D_uniqueMinimizer :
    AssumpUniqueMinimizer stdQuadCost stdGauss1D diracZero1D := by
  rw [assumpUniqueMinimizer_def]; intro lam hlam
  have : IsProbabilityMeasure (tiltedGauss1D lam) := by rw [tiltedGauss1D]; infer_instance
  refine ⟨diracTargetOptimal lam, isMinOn_diracTargetOptimal hlam, fun ρ hρ ↦ ?_⟩
  have hmin_val : entropicEnergy stdQuadCost stdGauss1D diracZero1D lam (diracTargetOptimal lam) =
      ENNReal.ofReal (lam * (-Real.log (Real.sqrt (lam / (lam + 2))))) := by
    rw [entropicEnergy_diracTarget_eq hlam (diracTargetOptimal_snd lam), diracTargetOptimal_fst,
      klDiv_self, mul_zero, zero_add]
  have hle : entropicEnergy stdQuadCost stdGauss1D diracZero1D lam ρ ≤
      ENNReal.ofReal (lam * (-Real.log (Real.sqrt (lam / (lam + 2))))) :=
    hmin_val ▸ hρ (mem_univ _)
  have hsnd : (marginalSnd ρ.toProbabilityMeasure).toMeasure = diracZero1D := by
    by_contra hne; rw [entropicEnergy_diracTarget_eq_top hlam hne] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
  rw [entropicEnergy_diracTarget_eq hlam hsnd] at hle
  have hkl : ENNReal.ofReal lam *
      klDiv (marginalFst ρ.toProbabilityMeasure).toMeasure (tiltedGauss1D lam) = 0 := by
    have hle' := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hle
    rwa [tsub_self, nonpos_iff_eq_zero] at hle'
  rw [mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.mpr hlam).ne', klDiv_eq_zero_iff] at hkl
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [← jointOfCoupling_couplingOfJoint ρ.toProbabilityMeasure.toMeasure,
    couplingOfJoint_eq_prod_diracZero1D ρ hsnd, hkl, diracTargetOptimal, coe_wassersteinOfCoupling]

/-- Closed-form expression for `V(Λ)` on the Gaussian-to-Dirac witness `(stdQuadCost, stdGauss1D,
diracZero1D)` for all `Λ > 0`: `V(Λ) = (1/2) * (Λ/(Λ+2) - 1 - log(Λ/(Λ+2)))`. -/
theorem stdQuadCost_diracZero1D_klResidual
    (huniq : AssumpUniqueMinimizer stdQuadCost stdGauss1D diracZero1D)
    {lam : ℝ} (hlam : 0 < lam) :
    klResidual stdQuadCost stdGauss1D diracZero1D huniq lam =
      2⁻¹ * (lam / (lam + 2) - 1 - Real.log (lam / (lam + 2))) := by
  have : IsProbabilityMeasure (tiltedGauss1D lam) := by rw [tiltedGauss1D]; infer_instance
  have hbest := (eq_bestResponse_of_isMinOn huniq hlam (isMinOn_diracTargetOptimal hlam)).symm
  have hfst : (marginalFst (bestResponse stdQuadCost stdGauss1D diracZero1D huniq lam
      ).toProbabilityMeasure).toMeasure = tiltedGauss1D lam := hbest ▸ diracTargetOptimal_fst lam
  have hsnd : (marginalSnd (bestResponse stdQuadCost stdGauss1D diracZero1D huniq lam
      ).toProbabilityMeasure).toMeasure = diracZero1D := hbest ▸ diracTargetOptimal_snd lam
  have htilt := TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := tiltedGauss1D lam)
    (ν := stdGauss1D) (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / lam)
    (by fun_prop) (.of_forall fun _ ↦ by positivity)
  change klDiv (tiltedGauss1D lam) (stdGauss1D.tilted _) + _ = _ at htilt
  rw [stdGauss1D_tilted_eq hlam, klDiv_self, zero_add] at htilt
  change ENNReal.ofReal (-Real.log (∫ x, Real.exp (-(‖x‖ ^ 2 / lam)) ∂stdGauss1D)) =
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 / lam) ∂tiltedGauss1D lam) +
        klDiv (tiltedGauss1D lam) stdGauss1D at htilt
  rw [integral_exp_neg_norm_sq_div hlam] at htilt
  have hmem : MemLp id 2 (tiltedGauss1D lam) := by rw [tiltedGauss1D]; exact IsGaussian.memLp_two_id
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / lam)
      (tiltedGauss1D lam) :=
    ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem).div_const lam
  have hint_val : ∫ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2 / lam ∂tiltedGauss1D lam =
      1 / (lam + 2) := by
    rw [tiltedGauss1D, ← (measurePreserving_evalZero_scaled (by positivity)).symm.integral_comp'
        (fun x ↦ ‖x‖ ^ 2 / lam),
      show (fun u : ℝ ↦ ‖evalZero.symm u‖ ^ 2 / lam) = fun u ↦ u ^ 2 / lam by
        ext u; rw [norm_sq_fin_one, evalZero_symm_apply],
      integral_div, TauCeti.Probability.integral_sq_gaussianReal,
      Real.coe_toNNReal _ (by positivity), zero_pow two_ne_zero, add_zero]
    field_simp [hlam.ne', (by positivity : 0 < lam + 2)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ by positivity),
    hint_val] at htilt
  have hkl_ne_top : klDiv (tiltedGauss1D lam) stdGauss1D ≠ ⊤ := fun htop ↦ by
    rw [htop, add_top] at htilt; exact ENNReal.ofReal_ne_top htilt
  have htoReal := congrArg ENNReal.toReal htilt
  have hneg_log : 0 ≤ -Real.log (Real.sqrt (lam / (lam + 2))) :=
    neg_nonneg.mpr <| Real.log_nonpos (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.mpr <| (div_le_one (by positivity)).mpr (by linarith))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hkl_ne_top,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one (by linarith)),
    ENNReal.toReal_ofReal hneg_log] at htoReal
  rw [klResidual_def, show klResidualENN stdQuadCost stdGauss1D diracZero1D huniq lam =
      klResidualOf stdGauss1D diracZero1D
        (bestResponse stdQuadCost stdGauss1D diracZero1D huniq lam).toProbabilityMeasure from rfl,
    klResidualOf_def, hfst, hsnd, klDiv_self, add_zero,
    show (klDiv (tiltedGauss1D lam) stdGauss1D).toReal =
      -Real.log (Real.sqrt (lam / (lam + 2))) - 1 / (lam + 2) by linarith,
    Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
  field_simp [hlam.ne', (by positivity : 0 < lam + 2)]; ring

/-- `V(Λ) → +∞` as `Λ → 0⁺` on `(stdQuadCost, stdGauss1D, diracZero1D)`. -/
theorem stdQuadCost_diracZero1D_klResidual_tendsto_atTop
    (huniq : AssumpUniqueMinimizer stdQuadCost stdGauss1D diracZero1D) :
    Tendsto (klResidual stdQuadCost stdGauss1D diracZero1D huniq) (𝓝[>] 0) atTop := by
  have hdiv : Tendsto (fun lam : ℝ ↦ lam / (lam + 2)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : ContinuousAt (fun lam : ℝ ↦ lam / (lam + 2)) 0 := by fun_prop (disch := norm_num)
        exact (by simpa using hc.tendsto :
          Tendsto (fun lam : ℝ ↦ lam / (lam + 2)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
      (by
        filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
        exact div_pos hlam (by linarith))
  have hlog := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hdiv)
  rw [Filter.tendsto_atTop]; intro B
  filter_upwards [hlog.eventually (eventually_ge_atTop (2 * B + 1)),
    self_mem_nhdsWithin] with lam hl (hlam : 0 < lam)
  dsimp only [Function.comp_apply] at hl; rw [stdQuadCost_diracZero1D_klResidual huniq hlam]
  have hfrac : 0 ≤ lam / (lam + 2) := div_nonneg hlam.le (by linarith); linarith

/-- Exact derivative `V'(Λ) = -2 / (Λ(Λ + 2)^2)` for `Λ > 0` on `(stdQuadCost, stdGauss1D,
diracZero1D)`. -/
theorem stdQuadCost_diracZero1D_klResidual_hasDerivAt
    (huniq : AssumpUniqueMinimizer stdQuadCost stdGauss1D diracZero1D)
    {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (klResidual stdQuadCost stdGauss1D diracZero1D huniq)
      (-2 / (lam * (lam + 2) ^ 2)) lam := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / (t + 2))
      ((1 * (lam + 2) - lam * 1) / (lam + 2) ^ 2) lam :=
    (hasDerivAt_id lam).div ((hasDerivAt_id lam).add_const (2 : ℝ)) (by linarith)
  have hsub := ((hdiv.sub_const (1 : ℝ)).sub (hdiv.log (div_pos hlam (by linarith)).ne')).const_mul
    (2⁻¹ : ℝ)
  refine (hsub.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0,
    Ioi_mem_nhds hlam, fun t ht ↦ ?_⟩)).congr_deriv ?_
  · dsimp only [Pi.sub_apply]; exact stdQuadCost_diracZero1D_klResidual huniq ht
  · field_simp [hlam.ne', (by linarith : lam + 2 ≠ 0)]; ring

/-- Concrete unboundedness of `V` on `(0, ∞)` for `(stdQuadCost, stdGauss1D, diracZero1D)`. -/
theorem stdQuadCost_diracZero1D_klResidual_unbounded
    (huniq : AssumpUniqueMinimizer stdQuadCost stdGauss1D diracZero1D) :
    ¬ ∃ C : ℝ, ∀ lam : ℝ, 0 < lam →
      klResidual stdQuadCost stdGauss1D diracZero1D huniq lam ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨lam, hgt, hpos⟩ := ((stdQuadCost_diracZero1D_klResidual_tendsto_atTop huniq).eventually
    (eventually_gt_atTop C) |>.and self_mem_nhdsWithin).exists
  exact (not_le_of_gt hgt) (hC lam hpos)

/-- Refutation of uniform boundedness of `V` on `(0, ∞)` under Assumptions 3.1 and 3.3. -/
theorem lem_V_Lip_unbounded_false :
    ¬ ∀ (d_x d_y : ℕ) (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
      (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y))),
      AssumpAdmissible c μ ν → ∀ huniq : AssumpUniqueMinimizer c μ ν,
        ∃ C : ℝ, ∀ lam : ℝ, 0 < lam → klResidual c μ ν huniq lam ≤ C :=
  fun h ↦ stdQuadCost_diracZero1D_klResidual_unbounded stdQuadCost_diracZero1D_uniqueMinimizer
    (h 1 1 stdQuadCost stdGauss1D diracZero1D stdQuadCost_diracZero1D_admissible
      stdQuadCost_diracZero1D_uniqueMinimizer)

/-- Concrete refutation of `lem:V-Lip` (`arxiv.tex:454-459`) on `(stdQuadCost, stdGauss1D,
diracZero1D)`: both `|V'(Λ)|` and global Lipschitz constants fail to be bounded on `(0, ∞)`. -/
theorem stdQuadCost_diracZero1D_V_Lip_false
    (huniq : AssumpUniqueMinimizer stdQuadCost stdGauss1D diracZero1D) :
    (¬ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ lam : ℝ, 0 < lam →
      |deriv (klResidual stdQuadCost stdGauss1D diracZero1D huniq) lam| < c₀) ∧
    (¬ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ lam₁ : ℝ, 0 < lam₁ → ∀ lam₂ : ℝ, 0 < lam₂ →
      |klResidual stdQuadCost stdGauss1D diracZero1D huniq lam₁ -
        klResidual stdQuadCost stdGauss1D diracZero1D huniq lam₂| ≤ c₀ * |lam₁ - lam₂|) := by
  constructor
  · rintro ⟨c₀, hc₀, hc_bound⟩
    let lam : ℝ := min 1 (1 / (10 * c₀))
    have hlam_pos : 0 < lam := lt_min one_pos (by positivity)
    have hlam_le1 : lam ≤ 1 := min_le_left _ _
    have hlam_le2 : lam ≤ 1 / (10 * c₀) := min_le_right _ _
    have hlt := hc_bound lam hlam_pos
    rw [(stdQuadCost_diracZero1D_klResidual_hasDerivAt huniq hlam_pos).deriv,
      abs_div, abs_neg, abs_two, abs_of_pos (by positivity)] at hlt
    have hsq : (lam + 2) ^ 2 ≤ 9 := by nlinarith
    have hlam_mul : lam * (10 * c₀) ≤ 1 := (le_div_iff₀ (by positivity)).mp hlam_le2
    have h2 : 2 < c₀ * (9 * lam) := (div_lt_iff₀ (by positivity)).mp <| lt_of_le_of_lt
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)) hlt
    nlinarith
  · rintro ⟨c₀, hc₀, hLip⟩
    obtain ⟨lam₁, hlam₁_gt, hlam₁_pos, hlam₁_lt1⟩ :=
      ((stdQuadCost_diracZero1D_klResidual_tendsto_atTop huniq).eventually
        (eventually_gt_atTop (klResidual stdQuadCost stdGauss1D diracZero1D huniq 1 + c₀)) |>.and
        (Ioo_mem_nhdsGT one_pos)).exists
    have hbound := hLip lam₁ hlam₁_pos 1 one_pos
    have hdiff_gt : c₀ < |klResidual stdQuadCost stdGauss1D diracZero1D huniq lam₁ -
        klResidual stdQuadCost stdGauss1D diracZero1D huniq 1| :=
      lt_of_lt_of_le (by linarith) (le_abs_self _)
    have hrhs : c₀ * |lam₁ - 1| < c₀ :=
      mul_lt_of_lt_one_right hc₀ (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)
    linarith

/-- Refutation of `lem:V-Lip` (`arxiv.tex:454-459`) under Subsection 3.3's standing assumptions
(Assumptions 3.1 and 3.3): neither a uniform bound on `|V'(Λ)|` nor global Lipschitz continuity of
`V` on `(0, ∞)` holds in general. -/
theorem lem_V_Lip_false :
    (¬ ∀ (d_x d_y : ℕ) (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
        (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y))),
        AssumpAdmissible c μ ν → ∀ huniq : AssumpUniqueMinimizer c μ ν,
          ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ lam : ℝ, 0 < lam → |deriv (klResidual c μ ν huniq) lam| < c₀) ∧
    (¬ ∀ (d_x d_y : ℕ) (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
        (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y))),
        AssumpAdmissible c μ ν → ∀ huniq : AssumpUniqueMinimizer c μ ν,
          ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ lam₁ : ℝ, 0 < lam₁ → ∀ lam₂ : ℝ, 0 < lam₂ →
            |klResidual c μ ν huniq lam₁ - klResidual c μ ν huniq lam₂| ≤ c₀ * |lam₁ - lam₂|) :=
  let h := stdQuadCost_diracZero1D_V_Lip_false stdQuadCost_diracZero1D_uniqueMinimizer
  ⟨fun hf ↦ h.1 (hf 1 1 stdQuadCost stdGauss1D diracZero1D stdQuadCost_diracZero1D_admissible
      stdQuadCost_diracZero1D_uniqueMinimizer),
    fun hf ↦ h.2 (hf 1 1 stdQuadCost stdGauss1D diracZero1D stdQuadCost_diracZero1D_admissible
      stdQuadCost_diracZero1D_uniqueMinimizer)⟩

end Papers.arxiv_2504_16890

end
