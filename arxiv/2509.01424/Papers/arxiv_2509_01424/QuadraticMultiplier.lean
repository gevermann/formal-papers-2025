module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir R. Asadi, "Hierarchical Maximum
   Entropy via the Renormalization Group", arXiv:2509.01424 (v1),
   https://arxiv.org/abs/2509.01424. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01424.ParetoScalarization
public import Papers.arxiv_2509_01424.QuadraticModular
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import PaperLib.InformationTheory.Entropy.MultivariateGaussian
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Backward Gaussian Disintegration and Optimal Multiplier for Quadratic Modular Loss

This module completes the formalization of Section 5.1 ("Quadratic Modular Loss Function") of
Amir R. Asadi, "Hierarchical Maximum Entropy via the Renormalization Group" (`arXiv:2509.01424v1`,
lines 511–544), proving that the backward-disintegrated optimal distribution is a nondegenerate
centered multivariate Gaussian, establishing finite hierarchical entropy and loss integrability,
differentiating the weighted log-partition function, deriving the sharp optimal Lagrange multiplier
formula (Corollary 12) together with a counterexample to the unweighted formula in the paper, and
proving end-to-end constrained scalarization maximization, Geoffrion proper efficiency, and Pareto
optimality for quadratic modular hierarchies. In Theorem 11 (lines 504–506), the unnormalized
Gaussian density is written as `\exp(-X^\top Q_i X)` without a `1/2` factor (corresponding to
covariance `(2 Q_i)^{-1}`, formalized via `ProbabilityTheory.multivariateGaussian 0 (2 • Q_i)⁻¹`),
whereas the proof of Corollary 12 (line 529) writes the normalized density with `1/2` in the
exponent (`\exp(-\frac{1}{2} x^\top Q'_i x)`), absorbing the factor of `2` into `Q'_i = 2 Q_{i+1}`
while leaving `Z_{i+1}` unchanged.

## Main declarations

- **Backward Gaussian disintegration and regularity**:
  `exists_cov_backwardFrom_eq_multivariateGaussian`,
  `exists_cov_backwardDisintegratedLaw_eq_multivariateGaussian`,
  `hasFiniteHierEntropy_backwardDisintegratedLaw_quadratic_modular`,
  `integrable_loss_backwardDisintegratedLaw_quadratic_modular`.
- **Log-partition derivative and optimal Lagrange multiplier**:
  `quadratic_modular_log_partition_deriv`,
  `quadratic_modular_backward_expect`,
  `quadratic_modular_optimal_lambda`,
  `exists_quadratic_modular_cor12_paper_false`.
- **Constrained scalarization, Geoffrion proper efficiency, and Pareto optimality**:
  `mem_meanConstraintSet_quadratic_modular`,
  `isMaxOn_hierEntropyReal_quadratic_modular`,
  `isGeoffrionProperlyEfficientHier_quadratic_modular`,
  `isParetoOptimalHier_quadratic_modular`,
  `quadratic_modular_two_one_pareto_nonvacuous`.

## Source correspondence

- `\label{Self-similarity for multivariate Gaussians}`
  (`Hierarchical_Maximum_Entropy.tex`, Section 5.1, lines 423–424):
  `exists_cov_backwardFrom_eq_multivariateGaussian`,
  `exists_cov_backwardDisintegratedLaw_eq_multivariateGaussian`,
  `hasFiniteHierEntropy_backwardDisintegratedLaw_quadratic_modular`,
  `integrable_loss_backwardDisintegratedLaw_quadratic_modular`.
- Corollary 12 (Optimal Lagrange multiplier, lines 511–544, together with
  `\label{eq: linear scalarization problem}` and `\label{eq: original vector opt problem}`):
  `quadratic_modular_log_partition_deriv`, `quadratic_modular_backward_expect`,
  `quadratic_modular_optimal_lambda`, `exists_quadratic_modular_cor12_paper_false`,
  `mem_meanConstraintSet_quadratic_modular`, `isMaxOn_hierEntropyReal_quadratic_modular`,
  `isGeoffrionProperlyEfficientHier_quadratic_modular`, `isParetoOptimalHier_quadratic_modular`,
  `quadratic_modular_two_one_pareto_nonvacuous`.

## Formalization Notes

- **Corollary 12 (lines 511–544)**: The stated closed-form optimal Lagrange multiplier
  `\lambda^* = \frac{1}{\mu} \sum_{i=0}^{d-1} \frac{k(d - i)\sigma_{i+1}}{2\bar{\sigma}_{i+1}}`
  retains `\bar{\sigma}_{i+1}` in the denominator because line 543 invokes the unweighted
  log-partition stationarity equation `\frac{d}{d\lambda}\sum_{i=1}^d \log Z_i = -\mu` rather
  than the weighted stationarity equation `\frac{d}{d\lambda}\sum_{i=1}^d \bar{\sigma}_i \log Z_i
  = -\mu` (see Section 4 errata). Multiplying each `\frac{d}{d\lambda}\log Z_{i+1}` by
  `\bar{\sigma}_{i+1}` cancels `\bar{\sigma}_{i+1}` in the denominator, yielding the exact
  optimal multiplier `\lambda^* = \frac{k}{2\mu} \sum_{i=0}^{d-1} (d - i)\sigma_{i+1}`
  (`quadratic_modular_optimal_lambda`). For `d = 1`, `k = 1`, `A = 1`, `B = 0`, `\sigma = 2`,
  and `\mu = 1`, the paper's formula evaluates to `1/2` (at which the expected quadratic loss is
  `2 \ne 1`), whereas `\lambda^* = 1` achieves expected loss `1`
  (`exists_quadratic_modular_cor12_paper_false`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2509_01424

/-! ### 1. Backward disintegration, log-partition derivative, and optimal multiplier -/

section OptimalMultiplier

private lemma toEuclideanLin_smul_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (P : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (c • P).toEuclideanLin x = c • P.toEuclideanLin x := by
  ext j
  simp only [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma compProd_eq_map_prod {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [IsFiniteMeasure μ] (K : Kernel X Y) [IsMarkovKernel K]
    (K' : Kernel X Z) [IsMarkovKernel K'] (g : X → Y → Z)
    (hg : Measurable fun p : X × Y ↦ g p.1 p.2)
    (hK' : ∀ x, K' x = (K x).map (g x)) :
    μ ⊗ₘ K' = (μ ⊗ₘ K).map (fun p : X × Y ↦ (p.1, g p.1 p.2)) := by
  have hΦ : Measurable (fun p : X × Y ↦ (p.1, g p.1 p.2)) := measurable_fst.prodMk hg
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hΦ (hs.prod ht), Measure.compProd_apply (hΦ (hs.prod ht)),
    Measure.compProd_apply_prod hs ht, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, hK' x, Measure.map_apply (by fun_prop) ht]
    congr 1; ext y; simp [hx]
  · rw [Set.indicator_of_notMem hx]
    have hemp : Prod.mk x ⁻¹' ((fun p : X × Y ↦ (p.1, g p.1 p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
      ext y; simp [hx]
    rw [hemp, measure_empty]

private lemma prod_multivariateGaussian_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {B : Matrix κ κ ℝ} (hB : B.PosSemidef) :
    (ProbabilityTheory.multivariateGaussian 0 A).prod (ProbabilityTheory.multivariateGaussian 0 B) =
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ κ))
        (Matrix.fromBlocks A 0 0 B)).map EuclideanSpace.sumEquivProd := by
  let blk := Matrix.fromBlocks A 0 0 B
  have hblk : blk.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.fromBlocks hA.1 (by simp) hB.1, fun x ↦ ?_⟩
    simp only [star_trivial, blk, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    rw [← Sum.elim_comp_inl_inr x]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)
  let γ := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ κ)) blk
  have hfst : γ.map (fun z ↦ (EuclideanSpace.sumEquivProd z).1) =
      ProbabilityTheory.multivariateGaussian 0 A := by
    have h0 : WithLp.toLp 2 (fun p : ι ↦ (0 : EuclideanSpace ℝ (ι ⊕ κ)) (Sum.inl p)) = 0 := by
      ext p; rfl
    change Measure.map (fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (Sum.inl k))
      (ProbabilityTheory.multivariateGaussian 0 blk) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian 0 hblk Sum.inl, h0]; rfl
  have hsnd : γ.map (fun z ↦ (EuclideanSpace.sumEquivProd z).2) =
      ProbabilityTheory.multivariateGaussian 0 B := by
    have h0 : WithLp.toLp 2 (fun q : κ ↦ (0 : EuclideanSpace ℝ (ι ⊕ κ)) (Sum.inr q)) = 0 := by
      ext q; rfl
    change Measure.map (fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (Sum.inr k))
      (ProbabilityTheory.multivariateGaussian 0 blk) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian 0 hblk Sum.inr, h0]; rfl
  have hindep : IndepFun (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
      (fun z ↦ (EuclideanSpace.sumEquivProd z).2) γ :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hblk).mpr
      (by ext p q; rfl)
  have hη : (⇑(EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ))) =
      fun z ↦ ((EuclideanSpace.sumEquivProd z).1, (EuclideanSpace.sumEquivProd z).2) :=
    funext fun z ↦ Prod.mk.eta.symm
  rw [← hfst, ← hsnd, hη]
  exact ((ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (by fun_prop) (by fun_prop)).mp hindep).symm

private lemma backwardStep_multivariateGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {α : Type*} [Fintype α] [DecidableEq α] (e_sum : ι ⊕ κ ≃ α)
    (reidx : EuclideanSpace ℝ α ≃ᵐ EuclideanSpace ℝ (ι ⊕ κ))
    (hreidx : ∀ x, reidx x = WithLp.toLp 2 (fun u ↦ x (e_sum u)))
    (hreidx_symm : ∀ y, reidx.symm y = WithLp.toLp 2 (fun q ↦ y (e_sum.symm q)))
    (T : EuclideanSpace ℝ α → EuclideanSpace ℝ κ)
    (hT : ∀ x, T x = (EuclideanSpace.sumEquivProd (reidx x)).2)
    {Cov_curr : Matrix α α ℝ} (hCov_curr : Cov_curr.PosDef)
    {Cov_next : Matrix κ κ ℝ} (hCov_next : Cov_next.PosDef) :
    ∃ Cov_new : Matrix α α ℝ, Cov_new.PosDef ∧
      ((ProbabilityTheory.multivariateGaussian 0 Cov_next) ⊗ₘ
        (graphMeasure T (ProbabilityTheory.multivariateGaussian 0 Cov_curr)).condKernel).snd =
        ProbabilityTheory.multivariateGaussian 0 Cov_new := by
  classical
  have hT_meas : Measurable T := by
    have hfun : T = fun x ↦ (EuclideanSpace.sumEquivProd (reidx x)).2 := funext hT
    rw [hfun]
    exact measurable_snd.comp
      ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).continuous.measurable.comp
        reidx.measurable)
  let S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Cov_curr.submatrix e_sum e_sum
  have hS : S.PosDef := hCov_curr.submatrix e_sum.injective
  have hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef := hS.submatrix Sum.inr_injective
  let μ₂ : Measure (EuclideanSpace ℝ κ) :=
    ProbabilityTheory.multivariateGaussian 0 (S.submatrix Sum.inr Sum.inr)
  let K : Kernel (EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι) :=
    (0 : EuclideanSpace ℝ (ι ⊕ κ)).gaussianCondKernel S
  let A_reg : Matrix ι κ ℝ :=
    S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse
  let C : Matrix ι ι ℝ := S.gaussianCondCov
  have hC : C.PosDef := Matrix.PosDef.gaussianCondCov hS
  let ι₁ : Matrix (ι ⊕ κ) ι ℝ := Matrix.fromRows 1 0
  let ι₂ : Matrix (ι ⊕ κ) κ ℝ := Matrix.fromRows 0 1
  have hsum_eq : ∀ (z₁ : EuclideanSpace ℝ ι) (z₂ : EuclideanSpace ℝ κ),
      EuclideanSpace.sumEquivProd.symm (z₁, z₂) =
        ι₁.toEuclideanLin z₁ + ι₂.toEuclideanLin z₂ := by
    intro z₁ z₂; ext (c | p)
    · change z₁ c = (ι₁.toEuclideanLin z₁) (Sum.inl c) + (ι₂.toEuclideanLin z₂) (Sum.inl c)
      simp [ι₁, ι₂, Matrix.toLpLin_apply]
    · change z₂ p = (ι₁.toEuclideanLin z₁) (Sum.inr p) + (ι₂.toEuclideanLin z₂) (Sum.inr p)
      simp [ι₁, ι₂, Matrix.toLpLin_apply]
  let M_reg : Matrix (ι ⊕ κ) κ ℝ := Matrix.fromRows A_reg 1
  let C_sum : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks C 0 0 0
  have hC_sum_eq : C_sum = ι₁ * C * ι₁ᵀ := by
    ext (c₁ | p₁) (c₂ | p₂) <;> simp [C_sum, ι₁, Matrix.mul_apply, Matrix.one_apply]
  have hC_sum_psd : C_sum.PosSemidef := by
    rw [hC_sum_eq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC.posSemidef.mul_mul_conjTranspose_same ι₁
  let K_sumFun : EuclideanSpace ℝ κ → Measure (EuclideanSpace ℝ (ι ⊕ κ)) :=
    fun z₂ ↦ ProbabilityTheory.multivariateGaussian (M_reg.toEuclideanLin z₂) C_sum
  have hK_sum_eq : ∀ z₂ : EuclideanSpace ℝ κ,
      K_sumFun z₂ = (K z₂).map (fun z₁ ↦ EuclideanSpace.sumEquivProd.symm (z₁, z₂)) := by
    intro z₂
    have hK_eq : K z₂ = ProbabilityTheory.multivariateGaussian (A_reg.toEuclideanLin z₂) C := by
      rw [EuclideanSpace.gaussianCondKernel_apply, EuclideanSpace.gaussianCondMean_def]
      simp only [map_zero, Prod.fst_zero, Prod.snd_zero, sub_zero, zero_add]; rfl
    rw [hK_eq]
    have hfun : (fun z₁ : EuclideanSpace ℝ ι ↦ EuclideanSpace.sumEquivProd.symm (z₁, z₂)) =
        fun z₁ ↦ ι₁.toEuclideanLin z₁ + ι₂.toEuclideanLin z₂ := funext fun z₁ ↦ hsum_eq z₁ z₂
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian _ hC.posSemidef ι₁]
    refine congrArg₂ ProbabilityTheory.multivariateGaussian ?_ hC_sum_eq
    refine PiLp.ext fun u ↦ ?_
    rcases u with c | p <;> simp [M_reg, ι₁, ι₂, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  let K_sum : Kernel (EuclideanSpace ℝ κ) (EuclideanSpace ℝ (ι ⊕ κ)) :=
    ⟨K_sumFun, measurable_multivariateGaussian.comp
      ((M_reg.toEuclideanLin.toContinuousLinearMap.measurable).prodMk measurable_const)⟩
  have hK_sum_markov : IsMarkovKernel K_sum := ⟨fun z₂ ↦ by
    change IsProbabilityMeasure (K_sumFun z₂); infer_instance⟩
  let K' : Kernel (EuclideanSpace ℝ κ) (EuclideanSpace ℝ α) :=
    ⟨fun z₂ ↦ (K_sum z₂).map reidx.symm, by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      simp_rw [Measure.map_apply reidx.symm.measurable hs]
      exact Kernel.measurable_coe K_sum (reidx.symm.measurable hs)⟩
  have hK'_markov : IsMarkovKernel K' := ⟨fun z₂ ↦ by
    change IsProbabilityMeasure ((K_sum z₂).map reidx.symm); infer_instance⟩
  have hgraph_eq : graphMeasure T (ProbabilityTheory.multivariateGaussian 0 Cov_curr) =
      μ₂ ⊗ₘ K' := by
    have hreidx_law : (ProbabilityTheory.multivariateGaussian 0 Cov_curr).map reidx =
        ProbabilityTheory.multivariateGaussian 0 S := by
      have hfun : (reidx : EuclideanSpace ℝ α → EuclideanSpace ℝ (ι ⊕ κ)) =
          fun x ↦ WithLp.toLp 2 (fun u ↦ x (e_sum u)) := funext hreidx
      have h0 : (WithLp.toLp 2 fun k ↦ (0 : EuclideanSpace ℝ α).ofLp (e_sum k)) =
          (0 : EuclideanSpace ℝ (ι ⊕ κ)) := by ext u; rfl
      rw [hfun, TauCeti.Probability.map_comp_multivariateGaussian
        (0 : EuclideanSpace ℝ α) hCov_curr.posSemidef e_sum, h0]
    have hjoint := EuclideanSpace.map_snd_fst_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι ⊕ κ)) hS.posSemidef
    have hm0 : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (ι ⊕ κ))).2 = 0 := by ext p; rfl
    rw [hm0] at hjoint
    have hse_meas : Measurable
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).symm :=
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).symm.continuous.measurable
    let g_all : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ α :=
      fun z₂ z₁ ↦ reidx.symm (EuclideanSpace.sumEquivProd.symm (z₁, z₂))
    have hg_meas : Measurable fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦ g_all p.1 p.2 :=
      reidx.symm.measurable.comp (hse_meas.comp (measurable_snd.prodMk measurable_fst))
    have hK'_map : ∀ z₂, K' z₂ = (K z₂).map (g_all z₂) := by
      intro z₂; change (K_sumFun z₂).map reidx.symm = _
      rw [hK_sum_eq z₂, Measure.map_map reidx.symm.measurable (by fun_prop)]; rfl
    have hcomp_all : (μ₂ ⊗ₘ K).map (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
        (p.1, g_all p.1 p.2)) = μ₂ ⊗ₘ K' :=
      (compProd_eq_map_prod μ₂ K K' g_all hg_meas hK'_map).symm
    rw [graphMeasure_def, ← hcomp_all, ← hjoint, ← hreidx_law,
      Measure.map_map (measurable_fst.prodMk hg_meas) (by fun_prop),
      Measure.map_map ((measurable_fst.prodMk hg_meas).comp (by fun_prop)) reidx.measurable]
    refine congrArg (fun f ↦ Measure.map f _) ?_
    refine funext fun x ↦ Prod.ext (hT x) ?_
    dsimp only [Function.comp_apply, g_all]
    rw [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply, MeasurableEquiv.symm_apply_apply]
  have hgraph_prob : IsProbabilityMeasure
      (graphMeasure T (ProbabilityTheory.multivariateGaussian 0 Cov_curr)) := by
    rw [graphMeasure_def]; infer_instance
  have hfst_eq : (graphMeasure T (ProbabilityTheory.multivariateGaussian 0 Cov_curr)).fst = μ₂ := by
    rw [hgraph_eq, Measure.fst_compProd]
  have hck_ae_ν : K' =ᵐ[ProbabilityTheory.multivariateGaussian 0 Cov_next]
      (graphMeasure T (ProbabilityTheory.multivariateGaussian 0 Cov_curr)).condKernel := by
    have hμ₂ := eq_condKernel_of_measure_eq_compProd K' (hfst_eq ▸ hgraph_eq)
    rw [hfst_eq] at hμ₂
    exact ((InformationTheory.multivariateGaussian_absolutelyContinuous_volume 0 hCov_next).trans
      (InformationTheory.volume_absolutelyContinuous_multivariateGaussian 0 hS₂₂)).ae_eq hμ₂
  let blkCov : Matrix (κ ⊕ (ι ⊕ κ)) (κ ⊕ (ι ⊕ κ)) ℝ := Matrix.fromBlocks Cov_next 0 0 C_sum
  let L_step : Matrix (ι ⊕ κ) (κ ⊕ (ι ⊕ κ)) ℝ := Matrix.fromCols M_reg 1
  let Cov_sum : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := L_step * blkCov * L_stepᵀ
  have hCov_sum_eq : Cov_sum =
      Matrix.fromBlocks (C + A_reg * Cov_next * A_regᵀ) (A_reg * Cov_next)
        (A_reg * Cov_next)ᵀ Cov_next := by
    have hsymm : Cov_nextᵀ = Cov_next := Matrix.isHermitian_iff_isSymm.mp hCov_next.1
    ext (c₁ | p₁) (c₂ | p₂) <;>
      simp [Cov_sum, L_step, blkCov, M_reg, C_sum, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply, hsymm, add_comm]
  have hCov_sum_pos : Cov_sum.PosDef := by
    rw [hCov_sum_eq]
    refine (posDef_fromBlocks₂₂_iff _ _ hCov_next).mpr ?_
    let _ : Invertible Cov_next := hCov_next.isUnit.invertible
    have hsymm : Cov_nextᵀ = Cov_next := Matrix.isHermitian_iff_isSymm.mp hCov_next.1
    have hcancel : (A_reg * Cov_next) * Cov_next⁻¹ * (A_reg * Cov_next)ᵀ =
        A_reg * Cov_next * A_regᵀ := by
      rw [Matrix.transpose_mul, hsymm, Matrix.mul_assoc A_reg Cov_next,
        Matrix.mul_inv_of_invertible, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [hcancel, add_sub_cancel_right]; exact hC
  have hsnd_sum : ((ProbabilityTheory.multivariateGaussian 0 Cov_next) ⊗ₘ K_sum).snd =
      ProbabilityTheory.multivariateGaussian 0 Cov_sum := by
    have hcomp_prod₃ : (ProbabilityTheory.multivariateGaussian 0 Cov_next) ⊗ₘ K_sum =
        ((ProbabilityTheory.multivariateGaussian 0 Cov_next).prod
          (ProbabilityTheory.multivariateGaussian 0 C_sum)).map
          (fun p ↦ (p.1, p.2 + M_reg.toEuclideanLin p.1)) := by
      rw [← Measure.compProd_const]
      refine compProd_eq_map_prod _ (Kernel.const _ _) K_sum
        (fun z₂ w ↦ w + M_reg.toEuclideanLin z₂) (by fun_prop) fun z₂ ↦ ?_
      have haff := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (ι ⊕ κ)) hC_sum_psd (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
        (M_reg.toEuclideanLin z₂)
      simp only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, map_zero, zero_add,
        Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at haff
      change K_sumFun z₂ = _; dsimp only [K_sumFun]; rw [Kernel.const_apply, ← haff]
    rw [hcomp_prod₃, prod_multivariateGaussian_zero hCov_next.posSemidef hC_sum_psd,
      Measure.snd, Measure.map_map measurable_snd (by fun_prop),
      Measure.map_map (measurable_snd.comp (by fun_prop))
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := κ) (κ := ι ⊕ κ)).continuous.measurable]
    change Measure.map ((Prod.snd ∘ fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ (ι ⊕ κ) ↦
        (p.1, p.2 + M_reg.toEuclideanLin p.1)) ∘ EuclideanSpace.sumEquivProd) _ = _
    have hfun : ((Prod.snd ∘ fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ (ι ⊕ κ) ↦
        (p.1, p.2 + M_reg.toEuclideanLin p.1)) ∘ EuclideanSpace.sumEquivProd) =
        fun z : EuclideanSpace ℝ (κ ⊕ (ι ⊕ κ)) ↦ L_step.toEuclideanLin z + 0 := by
      refine funext fun z ↦ PiLp.ext fun u ↦ ?_
      simp only [Function.comp_apply, add_zero, L_step, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.one_apply, PiLp.add_apply]
      rw [add_comm]; congr 1; rcases u with c | p <;> simp
    rw [hfun]
    have hblk_psd : blkCov.PosSemidef := by
      let _ : Invertible Cov_next := hCov_next.isUnit.invertible
      simpa [blkCov, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_zero] using
        (Matrix.PosDef.fromBlocks₁₁ (0 : Matrix κ (ι ⊕ κ) ℝ) C_sum hCov_next).mpr
          (by simpa [Matrix.conjTranspose_zero] using hC_sum_psd)
    simpa [Cov_sum] using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (κ ⊕ (ι ⊕ κ))) hblk_psd L_step 0
  have hsnd_K' : ((ProbabilityTheory.multivariateGaussian 0 Cov_next) ⊗ₘ K').snd =
      ((ProbabilityTheory.multivariateGaussian 0 Cov_next) ⊗ₘ K_sum).snd.map reidx.symm := by
    have hcomp_prod₄ := compProd_eq_map_prod (ProbabilityTheory.multivariateGaussian 0 Cov_next)
      K_sum K' (fun _ y ↦ reidx.symm y) (reidx.symm.measurable.comp measurable_snd)
      (fun _ ↦ rfl)
    rw [hcomp_prod₄, Measure.snd, Measure.snd,
      Measure.map_map measurable_snd (by fun_prop),
      Measure.map_map reidx.symm.measurable measurable_snd]; rfl
  let Cov_new : Matrix α α ℝ := Cov_sum.submatrix e_sum.symm e_sum.symm
  refine ⟨Cov_new, hCov_sum_pos.submatrix e_sum.symm.injective, ?_⟩
  rw [Measure.compProd_congr hck_ae_ν.symm, hsnd_K', hsnd_sum]
  have hfun : (reidx.symm : EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ α) =
      fun y ↦ WithLp.toLp 2 (fun q ↦ y (e_sum.symm q)) := funext hreidx_symm
  have h0 : (WithLp.toLp 2 fun k ↦ (0 : EuclideanSpace ℝ (ι ⊕ κ)).ofLp (e_sum.symm k)) =
      (0 : EuclideanSpace ℝ α) := by ext q; rfl
  rw [hfun, TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (ι ⊕ κ)) hCov_sum_pos.posSemidef e_sum.symm, h0]

/-- At every level `i < d`, the backward-disintegrated distribution `backwardFrom` for the
quadratic modular loss is a centered nondegenerate multivariate Gaussian
`multivariateGaussian 0 Cov` with `Cov.PosDef`. -/
theorem exists_cov_backwardFrom_eq_multivariateGaussian (d k : ℕ) [NeZero d]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {lam : ℝ} (hlam : 0 < lam) :
    ∀ (n i : ℕ) (hi : i < d), d - 1 - i = n →
      ∃ Cov : Matrix (Fin (d - i) × Fin k) (Fin (d - i) × Fin k) ℝ, Cov.PosDef ∧
        backwardFrom (quadraticModularHierarchy d k)
          (quadraticModularLoss d k A B) σ lam i hi =
          ProbabilityTheory.multivariateGaussian 0 Cov
  | 0, i, hi, hn => by
    have hnot : ¬ i + 1 < d := by omega
    rw [backwardFrom_of_not_lt (quadraticModularHierarchy d k)
        (quadraticModularLoss d k A B) σ lam i hi hnot,
      quadratic_modular_parameter_flow d k hQ hσ hlam i hi]
    have hMi : (modularMatrix (d - i) k (schurBlocks A B i).1 (schurBlocks A B i).2).PosDef :=
      posDef_modularMatrix_schurBlocks hQ i hi
    exact ⟨_, ((hMi.smul (div_pos hlam (accumWeight_pos hσ i hi))).smul two_pos).inv, rfl⟩
  | n + 1, i, hi, hn => by
    have hlt : i + 1 < d := by omega
    obtain ⟨Cov_next, hCov_next, hbw_next⟩ :=
      exists_cov_backwardFrom_eq_multivariateGaussian d k hQ hσ hlam n (i + 1) hlt (by omega)
    let Cov_curr : Matrix (Fin (d - i) × Fin k) (Fin (d - i) × Fin k) ℝ :=
      (2 • ((lam / accumWeight σ i hi) •
        modularMatrix (d - i) k (schurBlocks A B i).1 (schurBlocks A B i).2))⁻¹
    have hCov_curr : Cov_curr.PosDef :=
      (((posDef_modularMatrix_schurBlocks hQ i hi).smul
        (div_pos hlam (accumWeight_pos hσ i hi))).smul two_pos).inv
    have hfw_curr : forwardDist (quadraticModularHierarchy d k)
        (quadraticModularLoss d k A B) σ lam i hi =
        ProbabilityTheory.multivariateGaussian 0 Cov_curr :=
      quadratic_modular_parameter_flow d k hQ hσ hlam i hi
    let m := d - (i + 1)
    have h_eq : d - i = m + 1 := by omega
    let e_fin : Fin (m + 1) ≃ Fin (d - i) := finCongr h_eq.symm
    let e_sum : Fin k ⊕ (Fin m × Fin k) ≃ Fin (d - i) × Fin k :=
      (Equiv.sumComm (Fin k) (Fin m × Fin k)).trans
        ((blockSuccEquiv m k).trans (Equiv.prodCongr e_fin (Equiv.refl (Fin k))))
    let reidx : EuclideanSpace ℝ (Fin (d - i) × Fin k) ≃ᵐ
        EuclideanSpace ℝ (Fin k ⊕ (Fin m × Fin k)) :=
      { toFun := fun x ↦ WithLp.toLp 2 (fun u ↦ x (e_sum u))
        invFun := fun y ↦ WithLp.toLp 2 (fun q ↦ y (e_sum.symm q))
        left_inv := fun x ↦ by ext q; simp
        right_inv := fun y ↦ by ext u; simp
        measurable_toFun := (by fun_prop : Continuous fun x :
          EuclideanSpace ℝ (Fin (d - i) × Fin k) ↦ WithLp.toLp 2 (fun u ↦ x (e_sum u))).measurable
        measurable_invFun := (by fun_prop : Continuous fun y :
          EuclideanSpace ℝ (Fin k ⊕ (Fin m × Fin k)) ↦
          WithLp.toLp 2 (fun q ↦ y (e_sum.symm q))).measurable }
    have hT : ∀ x : EuclideanSpace ℝ (Fin (d - i) × Fin k),
        (quadraticModularHierarchy d k).map i hlt x =
          (EuclideanSpace.sumEquivProd (reidx x)).2 := by
      intro x
      refine PiLp.ext fun (p : Fin m × Fin k) ↦ ?_
      have he_p : e_sum (Sum.inr p) = (⟨p.1.1, by have := p.1.2; omega⟩, p.2) := by ext <;> rfl
      change x (⟨p.1.1, _⟩, p.2) = (reidx x) (Sum.inr p)
      simp [reidx, he_p]
    obtain ⟨Cov_new, hCov_new, hstep⟩ := backwardStep_multivariateGaussian e_sum reidx
      (fun _ ↦ rfl) (fun _ ↦ rfl) ((quadraticModularHierarchy d k).map i hlt) hT
      hCov_curr hCov_next
    refine ⟨Cov_new, hCov_new, ?_⟩
    rw [backwardFrom_of_lt (quadraticModularHierarchy d k)
        (quadraticModularLoss d k A B) σ lam i hlt,
      backwardStep_def, hbw_next]
    have hstep_congr : ∀ (μ : Measure ((quadraticModularHierarchy d k).space
          ⟨i, Nat.lt_of_succ_lt hlt⟩)) [IsFiniteMeasure μ],
        μ = ProbabilityTheory.multivariateGaussian 0 Cov_curr →
        (ProbabilityTheory.multivariateGaussian 0 Cov_next ⊗ₘ
          (graphMeasure ((quadraticModularHierarchy d k).map i hlt) μ).condKernel).snd =
        (ProbabilityTheory.multivariateGaussian 0 Cov_next ⊗ₘ
          (graphMeasure ((quadraticModularHierarchy d k).map i hlt)
            (ProbabilityTheory.multivariateGaussian 0 Cov_curr)).condKernel).snd := by
      rintro _ _ rfl; rfl
    have hfin_fw : IsFiniteMeasure (forwardDist (quadraticModularHierarchy d k)
        (quadraticModularLoss d k A B) σ lam i (Nat.lt_of_succ_lt hlt)) :=
      instIsFiniteMeasureForwardDist (quadraticModularHierarchy d k)
        (quadraticModularLoss d k A B) σ lam i (Nat.lt_of_succ_lt hlt)
    rw [@hstep_congr _ hfin_fw hfw_curr]
    exact hstep

/-- For `lam > 0`, the backward-disintegrated solution `backwardDisintegratedLaw` for the
quadratic modular loss is a centered nondegenerate multivariate Gaussian
`multivariateGaussian 0 Cov` with `Cov.PosDef`. -/
theorem exists_cov_backwardDisintegratedLaw_eq_multivariateGaussian (d k : ℕ) [NeZero d]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {lam : ℝ} (hlam : 0 < lam) :
    ∃ Cov : Matrix (Fin (d - 0) × Fin k) (Fin (d - 0) × Fin k) ℝ, Cov.PosDef ∧
      backwardDisintegratedLaw (quadraticModularHierarchy d k)
        (quadraticModularLoss d k A B) σ lam =
        ProbabilityTheory.multivariateGaussian 0 Cov := by
  rw [backwardDisintegratedLaw_def]
  exact exists_cov_backwardFrom_eq_multivariateGaussian d k hQ hσ hlam
    (d - 1 - 0) 0 (NeZero.pos d) rfl

private lemma truncProd_injective (m n k : ℕ) (hmn : m ≤ n) :
    Function.Injective
      (fun p : Fin m × Fin k ↦ ((⟨p.1.1, lt_of_lt_of_le p.1.2 hmn⟩, p.2) : Fin n × Fin k)) := by
  intro ⟨⟨p1, hp1⟩, p2⟩ ⟨⟨q1, hq1⟩, q2⟩ h
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) h.2

private lemma levelLaw_quadraticModularHierarchy_multivariateGaussian (d k : ℕ)
    [NeZero d] {Cov : Matrix (Fin (d - 0) × Fin k) (Fin (d - 0) × Fin k) ℝ}
    (hCov : Cov.PosDef) (P₀ : Measure ((quadraticModularHierarchy d k).space ⟨0, NeZero.pos d⟩))
    (hP₀ : P₀ = ProbabilityTheory.multivariateGaussian 0 Cov) :
    ∀ (n : ℕ) (hn : n < d),
      (quadraticModularHierarchy d k).levelLaw P₀ n hn =
        ProbabilityTheory.multivariateGaussian 0
          (Cov.submatrix (fun p : Fin (d - n) × Fin k ↦ (⟨p.1.1, by omega⟩, p.2))
            (fun p : Fin (d - n) × Fin k ↦ (⟨p.1.1, by omega⟩, p.2)))
  | 0, h0 => by
    rw [HierarchicalSystem.levelLaw_zero]
    change P₀ = _; rw [hP₀]
    congr 1
  | n + 1, hn => by
    have hn' : n < d := Nat.lt_of_succ_lt hn
    have hCov_n : (Cov.submatrix (fun p : Fin (d - n) × Fin k ↦ (⟨p.1.1, by omega⟩, p.2))
        (fun p : Fin (d - n) × Fin k ↦ (⟨p.1.1, by omega⟩, p.2))).PosDef :=
      hCov.submatrix (truncProd_injective (d - n) (d - 0) k (by omega))
    rw [HierarchicalSystem.levelLaw_succ,
      levelLaw_quadraticModularHierarchy_multivariateGaussian d k hCov P₀ hP₀ n hn']
    change Measure.map (fun x : EuclideanSpace ℝ (Fin (d - n) × Fin k) ↦
      WithLp.toLp 2 (fun p : Fin (d - (n + 1)) × Fin k ↦ x (⟨p.1.1, by omega⟩, p.2)))
      (ProbabilityTheory.multivariateGaussian 0
        (Cov.submatrix (fun p : Fin (d - n) × Fin k ↦ (⟨p.1.1, by omega⟩, p.2))
          (fun p : Fin (d - n) × Fin k ↦ (⟨p.1.1, by omega⟩, p.2)))) = _
    have hmap := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin (d - n) × Fin k)) hCov_n.posSemidef
      (fun p : Fin (d - (n + 1)) × Fin k ↦ (⟨p.1.1, by omega⟩, p.2))
    have h0 : WithLp.toLp 2 (fun p : Fin (d - (n + 1)) × Fin k ↦
        (0 : EuclideanSpace ℝ (Fin (d - n) × Fin k)) (⟨p.1.1, by omega⟩, p.2)) = 0 := by
      ext p; rfl
    rw [hmap, h0]; rfl

/-- For `lam > 0`, `backwardDisintegratedLaw` has finite hierarchical entropy at every level of
`quadraticModularHierarchy d k`. -/
theorem hasFiniteHierEntropy_backwardDisintegratedLaw_quadratic_modular (d k : ℕ)
    [NeZero d] {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {lam : ℝ} (hlam : 0 < lam) :
    HasFiniteHierEntropy (quadraticModularHierarchy d k)
      (backwardDisintegratedLaw (quadraticModularHierarchy d k)
        (quadraticModularLoss d k A B) σ lam) := by
  obtain ⟨Cov, hCov, hbw⟩ :=
    exists_cov_backwardDisintegratedLaw_eq_multivariateGaussian d k hQ hσ hlam
  rw [hasFiniteHierEntropy_iff]
  intro j
  rw [levelLaw_quadraticModularHierarchy_multivariateGaussian d k hCov _ hbw j.1 j.2]
  let emb : Fin (d - j.1) × Fin k → Fin (d - 0) × Fin k := fun p ↦ (⟨p.1.1, by omega⟩, p.2)
  have hCov_j : (Cov.submatrix emb emb).PosDef :=
    hCov.submatrix (truncProd_injective (d - j.1) (d - 0) k (by omega))
  change HasFiniteEntropy (volume : Measure (EuclideanSpace ℝ (Fin (d - j.1) × Fin k)))
    (ProbabilityTheory.multivariateGaussian 0 (Cov.submatrix emb emb))
  rw [hasFiniteEntropy_iff_relDiffEntropy_ne_top_and_ne_bot]
  have hent := InformationTheory.multivariateDiffEntropy_multivariateGaussian 0 hCov_j
  rw [InformationTheory.multivariateDiffEntropy_def] at hent; rw [hent]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- For `lam > 0`, `quadraticModularLoss d k A B` is integrable under `backwardDisintegratedLaw`.
-/
theorem integrable_loss_backwardDisintegratedLaw_quadratic_modular (d k : ℕ)
    [NeZero d] {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (quadraticModularLoss d k A B)
      (backwardDisintegratedLaw (quadraticModularHierarchy d k)
        (quadraticModularLoss d k A B) σ lam) := by
  obtain ⟨Cov, _, hbw⟩ :=
    exists_cov_backwardDisintegratedLaw_eq_multivariateGaussian d k hQ hσ hlam
  rw [hbw]
  change Integrable (fun x : EuclideanSpace ℝ (Fin (d - 0) × Fin k) ↦
    ⟪x, (modularMatrix d k A B).toEuclideanLin x⟫) (ProbabilityTheory.multivariateGaussian 0 Cov)
  have hint := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
    (P := ProbabilityTheory.multivariateGaussian 0 Cov) IsGaussian.memLp_two_id
    (modularMatrix d k A B) 0
  simpa only [sub_zero] using hint

/-- **Log-partition derivative for quadratic modular loss**: for `lam > 0`,
`d/dλ ∑_{i=0}^{d-1} \bar{\sigma}_i \log Z_i(λ) = -(k / (2λ)) ∑_{i=0}^{d-1} (d - i) \sigma_i`. -/
theorem quadratic_modular_log_partition_deriv (d k : ℕ) [NeZero d]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt
      (fun t ↦ ∑ i : Fin d, accumWeight σ i.1 i.2 *
        Real.log (forwardZ (quadraticModularHierarchy d k)
          (quadraticModularLoss d k A B) σ t i.1 i.2))
      (-((k : ℝ) / (2 * lam)) * ∑ i : Fin d, ((d - i.1 : ℝ) * σ i)) lam := by
  have hterm : ∀ j : Fin d, ∃ c : ℝ, ∀ t : ℝ, 0 < t →
      accumWeight σ j.1 j.2 *
        Real.log (forwardZ (quadraticModularHierarchy d k)
          (quadraticModularLoss d k A B) σ t j.1 j.2) =
        c - (((d - j.1 : ℝ) * (k : ℝ) * σ j) / 2) * Real.log t := by
    intro j; rcases j with ⟨m, hm⟩; cases m with
    | zero =>
      let n : ℕ := Fintype.card (Fin (d - 0) × Fin k)
      have hn_eq : (n : ℝ) = (d : ℝ) * (k : ℝ) := by simp [n, Fintype.card_prod]
      let C₀ : ℝ := Real.pi ^ ((n : ℝ) / 2) *
        ((σ ⟨0, hm⟩) ^ n) ^ ((1 : ℝ) / 2) * (modularMatrix d k A B).det ^ (-(1 : ℝ) / 2)
      have hdetQ : 0 < (modularMatrix d k A B).det := hQ.det_pos
      have hσ0 : 0 < σ ⟨0, hm⟩ := hσ ⟨0, hm⟩
      have hC₀_pos : 0 < C₀ := by positivity
      refine ⟨σ ⟨0, hm⟩ * Real.log C₀, fun t ht ↦ ?_⟩
      have hquad : (fun x : EuclideanSpace ℝ (Fin (d - 0) × Fin k) ↦
          -(t / σ ⟨0, hm⟩) * quadraticModularLoss d k A B x) =
          fun x ↦ -⟪x, ((t / σ ⟨0, hm⟩) • modularMatrix d k A B).toEuclideanLin x⟫ := by
        ext x; rw [quadraticModularLoss_apply, toEuclideanLin_smul_aux, inner_smul_right]; ring
      have hexp : (fun x : EuclideanSpace ℝ (Fin (d - 0) × Fin k) ↦
          Real.exp (-(t / σ ⟨0, hm⟩) * quadraticModularLoss d k A B x)) =
          fun x ↦ Real.exp (-⟪x, ((t / σ ⟨0, hm⟩) • modularMatrix d k A B).toEuclideanLin x⟫) :=
        funext fun x ↦ congrArg Real.exp (congrFun hquad x)
      have hZ_eq : forwardZ (quadraticModularHierarchy d k)
          (quadraticModularLoss d k A B) σ t 0 hm = C₀ * t ^ (-(n : ℝ) / 2) := by
        rw [forwardZ_zero]
        change ∫ x : EuclideanSpace ℝ (Fin (d - 0) × Fin k),
          Real.exp (-(t / σ ⟨0, hm⟩) * quadraticModularLoss d k A B x) ∂volume = _
        rw [hexp, integral_exp_neg_inner_toEuclideanLin (hQ.smul (div_pos ht hσ0))]
        change Real.pi ^ ((n : ℝ) / 2) *
          ((t / σ ⟨0, hm⟩) • modularMatrix d k A B).det ^ (-(1 : ℝ) / 2) = _
        have hdet_t : ((t / σ ⟨0, hm⟩) • modularMatrix d k A B).det =
            t ^ n * ((modularMatrix d k A B).det / (σ ⟨0, hm⟩) ^ n) := by
          dsimp only [n]
          simp only [Nat.sub_zero]
          rw [Matrix.det_smul, div_pow]
          ring
        rw [hdet_t, Real.mul_rpow (pow_nonneg ht.le n)
            (div_nonneg hdetQ.le (pow_nonneg hσ0.le n)),
          Real.div_rpow hdetQ.le (pow_nonneg hσ0.le n),
          div_eq_mul_inv ((modularMatrix d k A B).det ^ (-(1 : ℝ) / 2)),
          ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
          ← Real.rpow_neg (pow_nonneg hσ0.le n)]
        have hexp1 : (n : ℝ) * (-(1 : ℝ) / 2) = -(n : ℝ) / 2 := by ring
        have hexp_σ : -(-(1 : ℝ) / 2) = (1 : ℝ) / 2 := by ring
        rw [hexp1, hexp_σ]; dsimp only [C₀]; ring
      rw [accumWeight_zero, hZ_eq,
        Real.log_mul hC₀_pos.ne' (Real.rpow_pos_of_pos ht _).ne', Real.log_rpow ht]
      simp only [Nat.cast_zero, sub_zero, hn_eq]; ring
    | succ i =>
      have hi : i + 1 < d := hm
      have hi' : i < d := Nat.lt_of_succ_lt hi
      let n : ℕ := Fintype.card (Fin (d - (i + 1)) × Fin k)
      have hn_eq : (n : ℝ) = ((d : ℝ) - ((i + 1 : ℕ) : ℝ)) * (k : ℝ) := by
        simp only [n, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub hi.le]
      let r : ℝ := accumWeight σ i hi' / accumWeight σ (i + 1) hi
      have hr_pos : 0 < r :=
        div_pos (accumWeight_pos hσ i hi') (accumWeight_pos hσ (i + 1) hi)
      let Mi1 := modularMatrix (d - (i + 1)) k
        (schurBlocks A B (i + 1)).1 (schurBlocks A B (i + 1)).2
      have hMi1 : Mi1.PosDef := posDef_modularMatrix_schurBlocks hQ (i + 1) hi
      have hdetM : 0 < Mi1.det := hMi1.det_pos
      have hacc_i : 0 < accumWeight σ i hi' := accumWeight_pos hσ i hi'
      let C₁ : ℝ := Real.pi ^ ((n : ℝ) * (1 - r) / 2) * r ^ (-(n : ℝ) / 2) *
        (Mi1.det / (accumWeight σ i hi') ^ n) ^ ((r - 1) / 2)
      have hC₁_pos : 0 < C₁ := by positivity
      refine ⟨accumWeight σ (i + 1) hi * Real.log C₁, fun t ht ↦ ?_⟩
      have hci_pos : 0 < t / accumWeight σ i hi' := div_pos ht hacc_i
      have hZ_eq : forwardZ (quadraticModularHierarchy d k)
          (quadraticModularLoss d k A B) σ t (i + 1) hi = C₁ * t ^ ((n : ℝ) * ((r - 1) / 2)) := by
        rw [forwardZ_succ, quadratic_modular_forwardPushforward d k hQ hσ ht i hi]
        change renormalizeZ (volume : Measure (EuclideanSpace ℝ (Fin (d - (i + 1)) × Fin k)))
          (ProbabilityTheory.multivariateGaussian 0 (2 • ((t / accumWeight σ i hi') • Mi1))⁻¹)
          r = _
        rw [renormalizeZ_volume_multivariateGaussian (hMi1.smul hci_pos) hr_pos]
        change Real.pi ^ ((n : ℝ) * (1 - r) / 2) * r ^ (-(n : ℝ) / 2) *
          ((t / accumWeight σ i hi') • Mi1).det ^ ((r - 1) / 2) = _
        have hdet_eq : ((t / accumWeight σ i hi') • Mi1).det =
            t ^ n * (Mi1.det / (accumWeight σ i hi') ^ n) := by
          dsimp only [n]; rw [Matrix.det_smul, div_pow]; ring
        rw [hdet_eq, Real.mul_rpow (pow_nonneg ht.le n)
            (div_nonneg hdetM.le (pow_nonneg hacc_i.le n)),
          ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
        dsimp only [C₁]; ring
      have hweight_rel : accumWeight σ (i + 1) hi * ((n : ℝ) * ((r - 1) / 2)) =
          -((((d : ℝ) - ((i + 1 : ℕ) : ℝ)) * (k : ℝ) * σ ⟨i + 1, hi⟩) / 2) := by
        have hacc1_ne : accumWeight σ (i + 1) hi ≠ 0 := (accumWeight_pos hσ (i + 1) hi).ne'
        have hr_sub : accumWeight σ (i + 1) hi * (r - 1) = -σ ⟨i + 1, hi⟩ := by
          dsimp only [r]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hacc1_ne, accumWeight_succ]; ring
        calc accumWeight σ (i + 1) hi * ((n : ℝ) * ((r - 1) / 2))
            = (n : ℝ) * ((accumWeight σ (i + 1) hi * (r - 1)) / 2) := by ring
          _ = (n : ℝ) * (-σ ⟨i + 1, hi⟩ / 2) := by rw [hr_sub]
          _ = -((((d : ℝ) - ((i + 1 : ℕ) : ℝ)) * (k : ℝ) * σ ⟨i + 1, hi⟩) / 2) := by
              rw [hn_eq]; ring
      rw [hZ_eq, Real.log_mul hC₁_pos.ne' (Real.rpow_pos_of_pos ht _).ne',
        Real.log_rpow ht, mul_add, ← mul_assoc, hweight_rel]; ring
  choose c hc using hterm
  let C_tot : ℝ := ∑ i : Fin d, c i
  let K_tot : ℝ := ∑ i : Fin d, ((d - i.1 : ℝ) * (k : ℝ) * σ i) / 2
  have hev : (fun t : ℝ ↦ ∑ i : Fin d, accumWeight σ i.1 i.2 *
      Real.log (forwardZ (quadraticModularHierarchy d k)
        (quadraticModularLoss d k A B) σ t i.1 i.2)) =ᶠ[𝓝 lam]
      fun t : ℝ ↦ C_tot - K_tot * Real.log t := by
    filter_upwards [Ioi_mem_nhds hlam] with t ht
    dsimp only [C_tot, K_tot]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hc i t ht
  have hd_model : HasDerivAt (fun t : ℝ ↦ C_tot - K_tot * Real.log t)
      (-((k : ℝ) / (2 * lam)) * ∑ i : Fin d, ((d - i.1 : ℝ) * σ i)) lam := by
    have h1 := ((Real.hasDerivAt_log hlam.ne').const_mul K_tot).const_sub C_tot
    convert h1 using 1
    dsimp only [K_tot]; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlam_ne : lam ≠ 0 := hlam.ne'; field_simp [hlam_ne]
  exact hd_model.congr_of_eventuallyEq hev

/-- **Expected quadratic loss at the backward-disintegrated solution**: for `lam > 0`,
`∫ L d\tilde{P}^{[λ]}_X = (k / (2λ)) ∑_{i=0}^{d-1} (d - i) \sigma_i`. -/
theorem quadratic_modular_backward_expect (d k : ℕ) [NeZero d]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, quadraticModularLoss d k A B x
      ∂(backwardDisintegratedLaw (quadraticModularHierarchy d k)
        (quadraticModularLoss d k A B) σ lam) =
      ((k : ℝ) / (2 * lam)) * ∑ i : Fin d, ((d - i.1 : ℝ) * σ i) := by
  let L := quadraticModularLoss d k A B
  let P_star := backwardDisintegratedLaw (quadraticModularHierarchy d k) L σ lam
  let μ_L : ℝ := ∫ x, L x ∂P_star
  let Φ : ℝ → ℝ := fun t ↦
    ∑ i : Fin d, accumWeight σ i.1 i.2 *
      Real.log (forwardZ (quadraticModularHierarchy d k) L σ t i.1 i.2)
  have hprob : IsProbabilityMeasure P_star :=
    isProbabilityMeasure_backwardDisintegratedLaw (quadraticModularHierarchy d k) L hσ lam
      (quadratic_modular_valid_schedule d k hQ hσ hlam)
  have hfin : HasFiniteHierEntropy (quadraticModularHierarchy d k) P_star :=
    hasFiniteHierEntropy_backwardDisintegratedLaw_quadratic_modular d k hQ hσ hlam
  have hint : Integrable L P_star :=
    integrable_loss_backwardDisintegratedLaw_quadratic_modular d k hQ hσ hlam
  have hval_lam : hierEntropyReal (quadraticModularHierarchy d k) σ P_star - lam * μ_L = Φ lam :=
    (hierEntropyReal_sub_expect_eq_iff (quadraticModularHierarchy d k) L hσ lam
      (quadratic_modular_valid_schedule d k hQ hσ hlam) P_star hfin hint).mpr rfl
  have hmin : IsLocalMin (fun t ↦ Φ t + t * μ_L) lam := by
    filter_upwards [Ioi_mem_nhds hlam] with t ht
    have hle := hierEntropyReal_sub_expect_le (quadraticModularHierarchy d k) L hσ t
      (quadratic_modular_valid_schedule d k hQ hσ ht) P_star hfin hint
    linarith
  have hd : HasDerivAt (fun t ↦ Φ t + t * μ_L)
      (-((k : ℝ) / (2 * lam)) * ∑ i : Fin d, ((d - i.1 : ℝ) * σ i) + 1 * μ_L) lam :=
    (quadratic_modular_log_partition_deriv d k hQ hσ hlam).add ((hasDerivAt_id lam).mul_const μ_L)
  have hzero := hmin.hasDerivAt_eq_zero hd
  change μ_L = _; linarith

/-- **Optimal Lagrange multiplier for quadratic modular loss**: for `μ > 0` and `lam > 0`, the
backward-disintegrated solution satisfies the expected loss constraint
`∫ L d\tilde{P}^{[λ]}_X = μ` if and only if `λ = (k / (2μ)) ∑_{i=0}^{d-1} (d - i) \sigma_i`. -/
theorem quadratic_modular_optimal_lambda (d k : ℕ) [NeZero d] [NeZero k]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    (∫ x, quadraticModularLoss d k A B x
      ∂(backwardDisintegratedLaw (quadraticModularHierarchy d k)
        (quadraticModularLoss d k A B) σ lam) = μ) ↔
      lam = ((k : ℝ) / (2 * μ)) * ∑ i : Fin d, ((d - i.1 : ℝ) * σ i) := by
  rw [quadratic_modular_backward_expect d k hQ hσ hlam]
  let S_w : ℝ := ∑ i : Fin d, ((d - i.1 : ℝ) * σ i)
  change ((k : ℝ) / (2 * lam)) * S_w = μ ↔ lam = ((k : ℝ) / (2 * μ)) * S_w
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hSw_pos : 0 < S_w := by
    dsimp only [S_w]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr i.2.le)) (hσ i).le
    · simp only [Nat.cast_zero, sub_zero]
      exact mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) (hσ ⟨0, NeZero.pos d⟩)
  have hlam_ne : lam ≠ 0 := hlam.ne'; have hμ_ne : μ ≠ 0 := hμ.ne'
  constructor
  · intro h
    have hmul : lam * μ = ((k : ℝ) * S_w) / 2 := by
      calc lam * μ = lam * (((k : ℝ) / (2 * lam)) * S_w) := by rw [h]
        _ = ((k : ℝ) * S_w) / 2 := by field_simp [hlam_ne]
    calc lam = (lam * μ) / μ := by field_simp [hμ_ne]
      _ = (((k : ℝ) * S_w) / 2) / μ := by rw [hmul]
      _ = ((k : ℝ) / (2 * μ)) * S_w := by ring
  · intro h; rw [h]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'; have hSw_ne : S_w ≠ 0 := hSw_pos.ne'
    field_simp [hk_ne, hSw_ne, hμ_ne]

/-- **Counterexample to the unweighted optimal multiplier formula**: for `d = 1`, `k = 1`,
`A = 1`, `B = 0`, `σ = fun _ ↦ 2`, and `μ = 1`, the unweighted formula
`(1 / μ) * ∑ i : Fin d, ((k * (d - i.1) : ℝ) * σ i) / (2 * accumWeight σ i.1 i.2)` evaluates to
`1 / 2`, at which the expected quadratic loss is `2 ≠ 1`, whereas the sharp formula gives
`lam = 1`, achieving expected quadratic loss `1 = μ`. -/
theorem exists_quadratic_modular_cor12_paper_false :
    ∃ (d k : ℕ) (_ : NeZero d) (_ : NeZero k)
      (A B : Matrix (Fin k) (Fin k) ℝ) (σ : Fin d → ℝ) (μ : ℝ),
      (modularMatrix d k A B).PosDef ∧ (∀ j, 0 < σ j) ∧ 0 < μ ∧
      let L := quadraticModularLoss d k A B
      let lamPaper := (1 / μ) *
        ∑ i : Fin d, ((k * (d - i.1) : ℝ) * σ i) / (2 * accumWeight σ i.1 i.2)
      let lamOpt := ((k : ℝ) / (2 * μ)) * ∑ i : Fin d, ((d - i.1 : ℝ) * σ i)
      0 < lamPaper ∧ 0 < lamOpt ∧
      lamPaper = 1 / 2 ∧
      (∫ x, L x ∂(backwardDisintegratedLaw (quadraticModularHierarchy d k) L σ lamPaper)) ≠ μ ∧
      (∫ x, L x ∂(backwardDisintegratedLaw (quadraticModularHierarchy d k) L σ lamOpt)) = μ := by
  refine ⟨1, 1, inferInstance, inferInstance, 1, 0, fun _ ↦ 2, 1, ?_, fun _ ↦ by norm_num,
    zero_lt_one, ?_⟩
  · rw [modularMatrix_one]; exact Matrix.PosDef.one
  · dsimp only
    have hQ : (modularMatrix 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0).PosDef := by
      rw [modularMatrix_one]; exact Matrix.PosDef.one
    have hσ : ∀ j : Fin 1, (0 : ℝ) < (fun _ ↦ 2) j := fun _ ↦ by norm_num
    have hpaper : (1 / (1 : ℝ)) *
        ∑ i : Fin 1, (((1 : ℕ) * ((1 : ℕ) - i.1) : ℝ) * (2 : ℝ)) /
          (2 * accumWeight (fun _ : Fin 1 ↦ (2 : ℝ)) i.1 i.2) = 1 / 2 := by
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, Nat.cast_one, Nat.cast_zero, sub_zero, accumWeight_zero]; norm_num
    have hopt : ((1 : ℝ) / (2 * (1 : ℝ))) *
        ∑ i : Fin 1, (((1 : ℕ) - i.1 : ℝ) * (2 : ℝ)) = 1 := by
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, Nat.cast_one, Nat.cast_zero, sub_zero]; norm_num
    refine ⟨by linarith, by linarith, hpaper, ?_, ?_⟩
    · rw [hpaper, quadratic_modular_backward_expect 1 1 hQ hσ (by norm_num : (0 : ℝ) < 1 / 2),
        Fin.sum_univ_one]
      simp only [Fin.val_zero, Nat.cast_one, Nat.cast_zero, sub_zero]
      norm_num
    · rw [quadratic_modular_optimal_lambda 1 1 hQ hσ zero_lt_one (by linarith)]

end OptimalMultiplier

/-! ### 2. Constrained scalarization and Pareto optimality for quadratic modular loss -/

section QuadraticParetoOptimality

private lemma quadratic_modular_lamStar_pos (d k : ℕ) [NeZero d] [NeZero k]
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {μ : ℝ} (hμ : 0 < μ) :
    0 < ((k : ℝ) / (2 * μ)) * ∑ i : Fin d, ((d - i.1 : ℝ) * σ i) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hSw_pos : 0 < ∑ i : Fin d, ((d - i.1 : ℝ) * σ i) := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr i.2.le)) (hσ i).le
    · simp only [Nat.cast_zero, sub_zero]
      exact mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) (hσ ⟨0, NeZero.pos d⟩)
  exact mul_pos (div_pos hk_pos (mul_pos two_pos hμ)) hSw_pos

private lemma quadratic_modular_lamStar_feasibility (d k : ℕ) [NeZero d] [NeZero k]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {μ : ℝ} (hμ : 0 < μ) :
    let lamStar := ((k : ℝ) / (2 * μ)) * ∑ i : Fin d, ((d - i.1 : ℝ) * σ i)
    let H := quadraticModularHierarchy d k
    let L := quadraticModularLoss d k A B
    ValidRenormSchedule H L σ lamStar ∧
      HasFiniteHierEntropy H (backwardDisintegratedLaw H L σ lamStar) ∧
      Integrable L (backwardDisintegratedLaw H L σ lamStar) ∧
      ∫ x, L x ∂(backwardDisintegratedLaw H L σ lamStar) = μ := by
  intro lamStar H L
  have hlam : 0 < lamStar := quadratic_modular_lamStar_pos d k hσ hμ
  exact ⟨quadratic_modular_valid_schedule d k hQ hσ hlam,
    hasFiniteHierEntropy_backwardDisintegratedLaw_quadratic_modular d k hQ hσ hlam,
    integrable_loss_backwardDisintegratedLaw_quadratic_modular d k hQ hσ hlam,
    (quadratic_modular_optimal_lambda d k hQ hσ hμ hlam).mpr rfl⟩

/-- At the optimal Lagrange multiplier `lamStar = (k / (2μ)) ∑_{i=0}^{d-1} (d - i) σ_i`, the
backward-disintegrated law for `quadraticModularLoss d k A B` belongs to `meanConstraintSet` at
expected loss `μ > 0`. -/
theorem mem_meanConstraintSet_quadratic_modular (d k : ℕ) [NeZero d] [NeZero k]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {μ : ℝ} (hμ : 0 < μ) :
    let lamStar := ((k : ℝ) / (2 * μ)) * ∑ i : Fin d, ((d - i.1 : ℝ) * σ i)
    backwardDisintegratedLaw (quadraticModularHierarchy d k)
      (quadraticModularLoss d k A B) σ lamStar ∈
      meanConstraintSet (quadraticModularHierarchy d k) (quadraticModularLoss d k A B) μ := by
  obtain ⟨hsched, hfin, hint, hmean⟩ := quadratic_modular_lamStar_feasibility d k hQ hσ hμ
  exact mem_meanConstraintSet_backwardDisintegratedLaw _ _ hσ hsched hfin hint hmean

/-- At `lamStar = (k / (2μ)) ∑_{i=0}^{d-1} (d - i) σ_i`, the backward-disintegrated law for
`quadraticModularLoss d k A B` maximizes `hierEntropyReal` over `meanConstraintSet` at mean `μ`. -/
theorem isMaxOn_hierEntropyReal_quadratic_modular (d k : ℕ) [NeZero d] [NeZero k]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {μ : ℝ} (hμ : 0 < μ) :
    let lamStar := ((k : ℝ) / (2 * μ)) * ∑ i : Fin d, ((d - i.1 : ℝ) * σ i)
    IsMaxOn (hierEntropyReal (quadraticModularHierarchy d k) σ)
      (meanConstraintSet (quadraticModularHierarchy d k) (quadraticModularLoss d k A B) μ)
      (backwardDisintegratedLaw (quadraticModularHierarchy d k)
        (quadraticModularLoss d k A B) σ lamStar) := by
  obtain ⟨hsched, hfin, hint, hmean⟩ := quadratic_modular_lamStar_feasibility d k hQ hσ hμ
  exact isMaxOn_hierEntropyReal_meanConstraintSet _ _ hσ hsched hfin hint hmean

/-- At `lamStar = (k / (2μ)) ∑_{i=0}^{d-1} (d - i) σ_i`, the backward-disintegrated law for
`quadraticModularLoss d k A B` is Geoffrion properly efficient for `quadraticModularHierarchy d k`
under expected loss `μ > 0`. -/
theorem isGeoffrionProperlyEfficientHier_quadratic_modular (d k : ℕ) [NeZero d] [NeZero k]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {μ : ℝ} (hμ : 0 < μ) :
    let lamStar := ((k : ℝ) / (2 * μ)) * ∑ i : Fin d, ((d - i.1 : ℝ) * σ i)
    IsGeoffrionProperlyEfficientHier (quadraticModularHierarchy d k)
      (quadraticModularLoss d k A B) μ
      (backwardDisintegratedLaw (quadraticModularHierarchy d k)
        (quadraticModularLoss d k A B) σ lamStar) :=
  geoffrionProperlyEfficientHier_of_isMaxOn_hierEntropyReal
    (mem_meanConstraintSet_quadratic_modular d k hQ hσ hμ) hσ
    (isMaxOn_hierEntropyReal_quadratic_modular d k hQ hσ hμ)

/-- At `lamStar = (k / (2μ)) ∑_{i=0}^{d-1} (d - i) σ_i`, the backward-disintegrated law for
`quadraticModularLoss d k A B` is Pareto optimal for `quadraticModularHierarchy d k` under
expected loss `μ > 0`. -/
theorem isParetoOptimalHier_quadratic_modular (d k : ℕ) [NeZero d] [NeZero k]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {μ : ℝ} (hμ : 0 < μ) :
    let lamStar := ((k : ℝ) / (2 * μ)) * ∑ i : Fin d, ((d - i.1 : ℝ) * σ i)
    IsParetoOptimalHier (quadraticModularHierarchy d k)
      (quadraticModularLoss d k A B) μ
      (backwardDisintegratedLaw (quadraticModularHierarchy d k)
        (quadraticModularLoss d k A B) σ lamStar) :=
  (isGeoffrionProperlyEfficientHier_quadratic_modular d k hQ hσ hμ).isParetoOptimalHier

/-- Non-vacuity witness on a genuinely correlated two-level continuous Gaussian hierarchy
(`d = 2`, `k = 1`, `A = 2`, `B = 1`, `σ = 1`, `μ = 1`): at the optimal multiplier
`lamStar = 3 / 2`, the backward-disintegrated law is a nondegenerate centered multivariate
Gaussian belonging to `meanConstraintSet`, maximizing `hierEntropyReal`, and achieving both
Geoffrion proper efficiency and Pareto optimality. -/
theorem quadratic_modular_two_one_pareto_nonvacuous :
    let H := quadraticModularHierarchy 2 1
    let L := quadraticModularLoss 2 1 (2 : Matrix (Fin 1) (Fin 1) ℝ) 1
    let σ : Fin 2 → ℝ := fun _ ↦ 1
    let PStar := backwardDisintegratedLaw H L σ (3 / 2)
    (∃ Cov : Matrix (Fin (2 - 0) × Fin 1) (Fin (2 - 0) × Fin 1) ℝ,
      Cov.PosDef ∧ PStar = ProbabilityTheory.multivariateGaussian 0 Cov) ∧
      PStar ∈ meanConstraintSet H L 1 ∧
      IsMaxOn (hierEntropyReal H σ) (meanConstraintSet H L 1) PStar ∧
      IsGeoffrionProperlyEfficientHier H L 1 PStar ∧
      IsParetoOptimalHier H L 1 PStar := by
  intro H L σ PStar
  have hQ : (modularMatrix 2 1 (2 : Matrix (Fin 1) (Fin 1) ℝ) 1).PosDef :=
    modularMatrix_two_one_benchmark.1
  have hσ : ∀ j : Fin 2, 0 < σ j := fun _ ↦ zero_lt_one
  have hlam_eq :
      (((1 : ℕ) : ℝ) / (2 * (1 : ℝ))) * ∑ i : Fin 2, (((2 : ℕ) - i.1 : ℝ) * σ i) = 3 / 2 := by
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, σ]
    norm_num
  have hmem := mem_meanConstraintSet_quadratic_modular 2 1 hQ hσ zero_lt_one
  have hmax := isMaxOn_hierEntropyReal_quadratic_modular 2 1 hQ hσ zero_lt_one
  have hgeof := isGeoffrionProperlyEfficientHier_quadratic_modular 2 1 hQ hσ zero_lt_one
  dsimp only at hmem hmax hgeof
  rw [hlam_eq] at hmem hmax hgeof
  exact ⟨exists_cov_backwardDisintegratedLaw_eq_multivariateGaussian 2 1 hQ hσ (by norm_num),
    hmem, hmax, hgeof, hgeof.isParetoOptimalHier⟩

end QuadraticParetoOptimality

end Papers.arxiv_2509_01424

end
