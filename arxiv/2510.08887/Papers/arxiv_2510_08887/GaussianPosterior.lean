/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Mingyao Cui, "Observation
   Matrix Design for Densifying MIMO Channel Estimation via 2D Ice Filling", arXiv:2510.08887
   (v1), https://arxiv.org/abs/2510.08887v1, DOI: https://doi.org/10.1109/TSP.2026.3657342. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_08887/README.md.
-/

public import Papers.arxiv_2510_08887.Defs
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Independence.Map

/-!
# Joint Complex Gaussian Law, LMMSE Posterior & Channel Mutual Information

Formalization of the joint complex Gaussian channel-observation law, LMMSE posterior distribution
and MMSE optimality, and Shannon mutual information / differential entropy in Sections II.B–C of
Zhang and Cui, *Observation Matrix Design for Densifying MIMO Channel Estimation via 2D Ice
Filling*, `arXiv:2510.08887v1` (DOI `10.1109/TSP.2026.3657342`), under standard Lean axioms.

## Main results

- **Joint proper complex Gaussian law**: `hasLaw_jointChannelObs`.
- **LMMSE posterior distribution, residual independence & MMSE optimality (`eq:postmean`)**:
  `lmmsePosteriorCov_posSemidef`, `lmmsePosteriorCov_posDef`, `lmmsePosteriorKernel`,
  `condDistrib_channel_given_obs`, `indepFun_lmmseResidual_obs`, `hasLaw_lmmseResidual`,
  `lmmsePosteriorMean_mse_eq_add`, `lmmsePosteriorMean_mse_le`.
- **Shannon mutual information & differential entropy (`eq:Entropy`)**:
  `channelMutualInfoNats_nonneg`, `channelMutualInfoBits_nonneg`,
  `mutualInfoRV_channel_obs_eq`, `toReal_mutualInfoRV_channel_obs_eq_bits`,
  `multivariateDiffEntropy_obs_sub_noise_eq`.

## Formalization Notes

None in the results formalized here.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2510_08887

section JointLMMSEAndMI

private lemma mul_nonsing_inv_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma nonsing_inv_mul_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma isUnit_vecMul_injective {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : Function.Injective A.vecMul := by
  intro x y hxy
  have h1 := congrArg (fun v ↦ v ᵥ* A⁻¹) hxy
  simpa [Matrix.vecMul_vecMul, mul_nonsing_inv_of_isUnit hA] using h1

private def sumSumEquiv (α β : Type*) : (α ⊕ α) ⊕ (β ⊕ β) ≃ (α ⊕ β) ⊕ (α ⊕ β) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr a) => Sum.inr (Sum.inl a)
    | Sum.inr (Sum.inl b) => Sum.inl (Sum.inr b)
    | Sum.inr (Sum.inr b) => Sum.inr (Sum.inr b)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr b) => Sum.inr (Sum.inl b)
    | Sum.inr (Sum.inl a) => Sum.inl (Sum.inr a)
    | Sum.inr (Sum.inr b) => Sum.inr (Sum.inr b)
  left_inv x := by rcases x with (a | a) | (b | b) <;> rfl
  right_inv x := by rcases x with (a | b) | (a | b) <;> rfl

private lemma obsCov_posDef {α β : Type*} [Fintype α] [Finite β]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) : (Xᴴ * SigmaH * X + Xi).PosDef := by
  rw [add_comm]
  exact hXi.add_posSemidef
    (by simpa [Matrix.mul_assoc] using hSigmaH.conjTranspose_mul_mul_same X)

private lemma inv_complexGaussianRealCovariance {β : Type*} [Fintype β] [DecidableEq β]
    {M : Matrix β β ℂ} (hM : M.PosDef) :
    (complexGaussianRealCovariance M)⁻¹ = (2 : ℝ) • (M⁻¹).realify := by
  rw [complexGaussianRealCovariance_def]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul,
    ← Matrix.realify_mul, mul_nonsing_inv_of_isUnit hM.isUnit, Matrix.realify_one]

private lemma fromBlocks_posSemidef_zero {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) {B : Matrix β β ℂ} (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext (i | i) (j | j) <;> simp [Matrix.conjTranspose_apply, hA.isHermitian.apply,
      hB.isHermitian.apply]
  · have hq : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 B) *ᵥ x =
        star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) +
        star (x ∘ Sum.inr) ⬝ᵥ B *ᵥ (x ∘ Sum.inr) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, mul_add]
    rw [hq]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

private lemma jointChannelObsCov_eq_conj {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) :
    let A : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
      Matrix.fromBlocks (1 : Matrix α α ℂ) 0 Xᴴ (1 : Matrix β β ℂ)
    jointChannelObsCov SigmaH X Xi = A * Matrix.fromBlocks SigmaH 0 0 Xi * Aᴴ := by
  intro A
  have hAconj : Aᴴ = Matrix.fromBlocks (1 : Matrix α α ℂ) X 0 (1 : Matrix β β ℂ) := by
    ext (i | i) (j | j) <;> simp [A, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  rw [hAconj, jointChannelObsCov_def]
  simp only [A, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc]

private lemma jointChannelObsCov_posSemidef {α β : Type*} [Fintype α] [Finite β]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosSemidef) :
    (jointChannelObsCov SigmaH X Xi).PosSemidef := by
  classical
  cases nonempty_fintype β
  rw [jointChannelObsCov_eq_conj]
  exact (fromBlocks_posSemidef_zero hSigmaH hXi).mul_mul_conjTranspose_same _

private lemma joint_realCov_submatrix {α β : Type*} [Fintype α]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) :
    let S := (complexGaussianRealCovariance (jointChannelObsCov SigmaH X Xi)).submatrix
      (sumSumEquiv α β) (sumSumEquiv α β)
    S.submatrix Sum.inl Sum.inl = complexGaussianRealCovariance SigmaH ∧
    S.submatrix Sum.inl Sum.inr = (2⁻¹ : ℝ) • (SigmaH * X).realify ∧
    S.submatrix Sum.inr Sum.inl = (2⁻¹ : ℝ) • (Xᴴ * SigmaH).realify ∧
    S.submatrix Sum.inr Sum.inr = complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext (i | i) (j | j) <;>
    simp only [sumSumEquiv, Equiv.coe_fn_mk, jointChannelObsCov_def,
      complexGaussianRealCovariance_def, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
      Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

private noncomputable def toRealPair (α β : Type*) [Fintype α] [Fintype β] :
    (α ⊕ β → ℂ) → EuclideanSpace ℝ ((α ⊕ α) ⊕ (β ⊕ β)) := fun w ↦
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α ⊕ α) (κ := β ⊕ β)).symm
    (complexToRealEuclidean α (w ∘ Sum.inl), complexToRealEuclidean β (w ∘ Sum.inr))

private lemma measurable_toRealPair (α β : Type*) [Fintype α] [Fintype β] :
    Measurable (toRealPair α β) := by
  unfold toRealPair; fun_prop

private lemma map_real_sumSumEquiv_properComplex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (C : Matrix (α ⊕ β) (α ⊕ β) ℂ) (hC : C.PosSemidef) :
    (properComplexGaussianMeasure (0 : α ⊕ β → ℂ) C).map (toRealPair α β) =
      multivariateGaussian 0
        ((complexGaussianRealCovariance C).submatrix (sumSumEquiv α β) (sumSumEquiv α β)) := by
  let perm : EuclideanSpace ℝ ((α ⊕ β) ⊕ (α ⊕ β)) → EuclideanSpace ℝ ((α ⊕ α) ⊕ (β ⊕ β)) :=
    fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (sumSumEquiv α β k)
  have hperm_meas : Measurable perm :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun k ↦
      (measurable_pi_apply (sumSumEquiv α β k)).comp (WithLp.measurable_ofLp 2 _))
  have hcomp : toRealPair α β = perm ∘ complexToRealEuclidean (α ⊕ β) := by
    funext w; ext k
    rcases k with (a | a) | (b | b) <;>
      simp [toRealPair, perm, EuclideanSpace.sumEquivProd, complexToRealEuclidean_apply,
        sumSumEquiv]
  have hreal := map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ ((α ⊕ β) ⊕ (α ⊕ β)))
    ((posSemidef_complexGaussianRealCovariance_iff C).2 hC) (sumSumEquiv α β)
  rw [hcomp, ← Measure.map_map hperm_meas (by fun_prop),
    map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
  exact hreal

/-- Joint proper complex Gaussian law of `(h, y)` when `h ~ CN(0, Σ_h)`, `z ~ CN(0, Ξ)`
independent of `h`, and `y = Xᴴ *ᵥ h + z`. -/
theorem hasLaw_jointChannelObs {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) {h : Ω → α → ℂ} {z : Ω → β → ℂ}
    (hh : HasLaw h (properComplexGaussianMeasure 0 SigmaH) P)
    (hz : HasLaw z (properComplexGaussianMeasure 0 Xi) P) (hind : h ⟂ᵢ[P] z) :
    HasLaw (fun ω ↦ Sum.elim (h ω) (Xᴴ *ᵥ h ω + z ω))
      (properComplexGaussianMeasure 0 (jointChannelObsCov SigmaH X Xi)) P := by
  let C₀ : Matrix (α ⊕ β) (α ⊕ β) ℂ := Matrix.fromBlocks SigmaH 0 0 Xi
  have hC₀ : C₀.PosSemidef := fromBlocks_posSemidef_zero hSigmaH hXi.posSemidef
  let ν := properComplexGaussianMeasure (0 : α ⊕ β → ℂ) C₀
  have hν_inl : ν.map (fun w ↦ w ∘ Sum.inl) = properComplexGaussianMeasure 0 SigmaH := by
    have hsub : C₀.submatrix Sum.inl Sum.inl = SigmaH := by ext i j; rfl
    simpa [ν, hsub] using map_comp_properComplexGaussianMeasure (0 : α ⊕ β → ℂ) hC₀ Sum.inl
  have hν_inr : ν.map (fun w ↦ w ∘ Sum.inr) = properComplexGaussianMeasure 0 Xi := by
    have hsub : C₀.submatrix Sum.inr Sum.inr = Xi := by ext i j; rfl
    simpa [ν, hsub] using map_comp_properComplexGaussianMeasure (0 : α ⊕ β → ℂ) hC₀ Sum.inr
  have hν_ind : IndepFun (fun w : α ⊕ β → ℂ ↦ w ∘ Sum.inl)
      (fun w : α ⊕ β → ℂ ↦ w ∘ Sum.inr) ν := by
    let S₀ := (complexGaussianRealCovariance C₀).submatrix (sumSumEquiv α β) (sumSumEquiv α β)
    have hS₀ : S₀.PosSemidef :=
      ((posSemidef_complexGaussianRealCovariance_iff C₀).2 hC₀).submatrix (sumSumEquiv α β)
    have hzero : S₀.submatrix Sum.inl Sum.inr = 0 := by
      ext (i | i) (j | j) <;>
        simp [S₀, sumSumEquiv, C₀, complexGaussianRealCovariance_def,
          Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
          Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr]
    have hindReal := (indepFun_sumEquivProd_multivariateGaussian_iff (0 : EuclideanSpace ℝ
      ((α ⊕ α) ⊕ (β ⊕ β))) hS₀).mpr hzero
    rw [← map_real_sumSumEquiv_properComplex C₀ hC₀] at hindReal
    have hindPush := hindReal.comp
      (complexToRealEuclidean α).symm.continuous.measurable
      (complexToRealEuclidean β).symm.continuous.measurable
    have hindComp := (indepFun_map_iff_comp (measurable_toRealPair α β).aemeasurable
      ((complexToRealEuclidean α).symm.continuous.measurable.comp
        (measurable_fst.comp EuclideanSpace.sumEquivProd.continuous.measurable)).aemeasurable
      ((complexToRealEuclidean β).symm.continuous.measurable.comp
        (measurable_snd.comp EuclideanSpace.sumEquivProd.continuous.measurable)).aemeasurable).mp
        hindPush
    have h1 : ((⇑(complexToRealEuclidean α).symm ∘ Prod.fst ∘ ⇑EuclideanSpace.sumEquivProd) ∘
        toRealPair α β) = fun w : α ⊕ β → ℂ ↦ w ∘ Sum.inl := by
      funext w
      simp only [toRealPair, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    have h2 : ((⇑(complexToRealEuclidean β).symm ∘ Prod.snd ∘ ⇑EuclideanSpace.sumEquivProd) ∘
        toRealPair α β) = fun w : α ⊕ β → ℂ ↦ w ∘ Sum.inr := by
      funext w
      simp only [toRealPair, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    rwa [h1, h2] at hindComp
  have hinl_meas : Measurable (fun w : α ⊕ β → ℂ ↦ w ∘ Sum.inl) :=
    Measurable.of_eval fun a ↦ measurable_pi_apply (Sum.inl a)
  have hinr_meas : Measurable (fun w : α ⊕ β → ℂ ↦ w ∘ Sum.inr) :=
    Measurable.of_eval fun b ↦ measurable_pi_apply (Sum.inr b)
  have hpairν : ν.map (fun w ↦ (w ∘ Sum.inl, w ∘ Sum.inr)) =
      (properComplexGaussianMeasure 0 SigmaH).prod (properComplexGaussianMeasure 0 Xi) := by
    rw [← hν_inl, ← hν_inr]
    exact (indepFun_iff_map_prod_eq_prod_map_map hinl_meas.aemeasurable hinr_meas.aemeasurable).mp
      hν_ind
  have hpairP : P.map (fun ω ↦ (h ω, z ω)) =
      (properComplexGaussianMeasure 0 SigmaH).prod (properComplexGaussianMeasure 0 Xi) := by
    rw [← hh.map_eq, ← hz.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hh.aemeasurable hz.aemeasurable).mp hind
  let glue : (α → ℂ) × (β → ℂ) → (α ⊕ β → ℂ) := fun p ↦ Sum.elim p.1 p.2
  have hglue_meas : Measurable glue := Measurable.of_eval fun x ↦ by
    rcases x with a | b
    · exact (measurable_pi_apply a).comp measurable_fst
    · exact (measurable_pi_apply b).comp measurable_snd
  have hhz : HasLaw (fun ω ↦ Sum.elim (h ω) (z ω)) ν P := by
    refine ⟨hglue_meas.aemeasurable.comp_aemeasurable (hh.aemeasurable.prodMk hz.aemeasurable), ?_⟩
    have hcompν : (glue ∘ fun w : α ⊕ β → ℂ ↦ (w ∘ Sum.inl, w ∘ Sum.inr)) = id := by
      funext w x; rcases x with a | b <;> rfl
    change P.map (glue ∘ fun ω ↦ (h ω, z ω)) = ν
    rw [← AEMeasurable.map_map_of_aemeasurable hglue_meas.aemeasurable
      (hh.aemeasurable.prodMk hz.aemeasurable), hpairP, ← hpairν,
      Measure.map_map hglue_meas (by fun_prop), hcompν, Measure.map_id]
  let A : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
    Matrix.fromBlocks (1 : Matrix α α ℂ) 0 Xᴴ (1 : Matrix β β ℂ)
  have hA_mul : ∀ u v, A *ᵥ Sum.elim u v = Sum.elim u (Xᴴ *ᵥ u + v) := fun u v ↦ by
    ext (a | b) <;> simp [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hcov_eq := jointChannelObsCov_eq_conj SigmaH X Xi
  dsimp only at hcov_eq
  rw [hcov_eq]
  simpa only [hA_mul, Matrix.mulVec_zero, add_zero] using
    hhz.affine_properComplexGaussianMeasure hC₀ A 0

private lemma hasLaw_obsMarginal {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) {h : Ω → α → ℂ} {z : Ω → β → ℂ}
    (hh : HasLaw h (properComplexGaussianMeasure 0 SigmaH) P)
    (hz : HasLaw z (properComplexGaussianMeasure 0 Xi) P) (hind : h ⟂ᵢ[P] z) :
    HasLaw (fun ω ↦ Xᴴ *ᵥ h ω + z ω)
      (properComplexGaussianMeasure 0 (Xᴴ * SigmaH * X + Xi)) P := by
  have hsub : (jointChannelObsCov SigmaH X Xi).submatrix Sum.inr Sum.inr =
      Xᴴ * SigmaH * X + Xi := by ext i j; rfl
  have hcomp := (hasLaw_jointChannelObs hSigmaH X hXi hh hz hind).comp_properComplexGaussianMeasure
    (jointChannelObsCov_posSemidef hSigmaH X hXi.posSemidef) Sum.inr
  have h0 : ((0 : α ⊕ β → ℂ) ∘ Sum.inr) = 0 := rfl
  simpa only [hsub, h0, Sum.elim_comp_inr] using hcomp

private lemma joint_real_condMean_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hS22_c : (Xᴴ * SigmaH * X + Xi).PosDef) (y₀ : β → ℂ) :
    let S := (complexGaussianRealCovariance (jointChannelObsCov SigmaH X Xi)).submatrix
      (sumSumEquiv α β) (sumSumEquiv α β)
    (0 : EuclideanSpace ℝ ((α ⊕ α) ⊕ (β ⊕ β))).gaussianCondMean S (complexToRealEuclidean β y₀) =
      complexToRealEuclidean α (lmmsePosteriorMean SigmaH X Xi y₀) := by
  intro S
  obtain ⟨_, h12, _, h22⟩ := joint_realCov_submatrix SigmaH X Xi
  have hS22 : (S.submatrix Sum.inr Sum.inr).PosDef := by
    rw [h22]; exact (posDef_complexGaussianRealCovariance_iff _).2 hS22_c
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS22, h12, h22,
    inv_complexGaussianRealCovariance hS22_c, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul, ← Matrix.realify_mul]
  simp only [EuclideanSpace.sumEquivProd, map_zero, Prod.fst_zero, Prod.snd_zero, sub_zero,
    zero_add]
  rw [← complexToRealEuclidean_mulVec, lmmsePosteriorMean_def, Matrix.mul_assoc]

private lemma joint_real_condCov_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hS22_c : (Xᴴ * SigmaH * X + Xi).PosDef) :
    let S := (complexGaussianRealCovariance (jointChannelObsCov SigmaH X Xi)).submatrix
      (sumSumEquiv α β) (sumSumEquiv α β)
    S.gaussianCondCov = complexGaussianRealCovariance (lmmsePosteriorCov SigmaH X Xi) := by
  intro S
  obtain ⟨h11, h12, h21, h22⟩ := joint_realCov_submatrix SigmaH X Xi
  have hS22 : (S.submatrix Sum.inr Sum.inr).PosDef := by
    rw [h22]; exact (posDef_complexGaussianRealCovariance_iff _).2 hS22_c
  rw [Matrix.gaussianCondCov_of_posDef hS22, h11, h12, h21, h22,
    inv_complexGaussianRealCovariance hS22_c]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hnum : (2⁻¹ : ℝ) * (2 * 2⁻¹) = 2⁻¹ := by norm_num
  simp only [hnum, ← Matrix.realify_mul, complexGaussianRealCovariance_def, lmmsePosteriorCov_def,
    sub_eq_add_neg, Matrix.realify_add, Matrix.realify_neg, smul_add, smul_neg, Matrix.mul_assoc]

/-- Posterior covariance `lmmsePosteriorCov SigmaH X Xi` is positive semidefinite whenever
`SigmaH.PosSemidef` and `Xi.PosDef`. -/
theorem lmmsePosteriorCov_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) :
    (lmmsePosteriorCov SigmaH X Xi).PosSemidef := by
  let S := (complexGaussianRealCovariance (jointChannelObsCov SigmaH X Xi)).submatrix
    (sumSumEquiv α β) (sumSumEquiv α β)
  have hS : S.PosSemidef :=
    ((posSemidef_complexGaussianRealCovariance_iff _).2
      (jointChannelObsCov_posSemidef hSigmaH X hXi.posSemidef)).submatrix (sumSumEquiv α β)
  rw [← posSemidef_complexGaussianRealCovariance_iff,
    ← joint_real_condCov_eq SigmaH X (obsCov_posDef hSigmaH X hXi)]
  exact hS.gaussianCondCov

/-- Posterior covariance `lmmsePosteriorCov SigmaH X Xi` is positive definite when `SigmaH.PosDef`
and `Xi.PosDef`. -/
theorem lmmsePosteriorCov_posDef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosDef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) :
    (lmmsePosteriorCov SigmaH X Xi).PosDef := by
  classical
  let A : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
    Matrix.fromBlocks (1 : Matrix α α ℂ) 0 Xᴴ (1 : Matrix β β ℂ)
  have hAinv : IsUnit A :=
    isUnit_iff_exists_inv.mpr ⟨Matrix.fromBlocks (1 : Matrix α α ℂ) 0 (-Xᴴ) (1 : Matrix β β ℂ),
      by simp [A, Matrix.fromBlocks_multiply]⟩
  have hblk_unit : IsUnit (Matrix.fromBlocks SigmaH 0 0 Xi) :=
    isUnit_iff_exists_inv.mpr ⟨Matrix.fromBlocks SigmaH⁻¹ 0 0 Xi⁻¹, by
      simp [Matrix.fromBlocks_multiply, mul_nonsing_inv_of_isUnit hSigmaH.isUnit,
        mul_nonsing_inv_of_isUnit hXi.isUnit]⟩
  have hblk : (Matrix.fromBlocks SigmaH 0 0 Xi).PosDef :=
    (fromBlocks_posSemidef_zero hSigmaH.posSemidef hXi.posSemidef).posDef_iff_isUnit.mpr hblk_unit
  have hjoint_pd : (jointChannelObsCov SigmaH X Xi).PosDef := by
    rw [jointChannelObsCov_eq_conj]
    exact hblk.mul_mul_conjTranspose_same (isUnit_vecMul_injective hAinv)
  let S := (complexGaussianRealCovariance (jointChannelObsCov SigmaH X Xi)).submatrix
    (sumSumEquiv α β) (sumSumEquiv α β)
  have hS : S.PosDef :=
    ((posDef_complexGaussianRealCovariance_iff _).2 hjoint_pd).submatrix
      (sumSumEquiv α β).injective
  rw [← posDef_complexGaussianRealCovariance_iff,
    ← joint_real_condCov_eq SigmaH X (obsCov_posDef hSigmaH.posSemidef X hXi)]
  exact hS.gaussianCondCov

/-- LMMSE posterior Markov kernel `y₀ ↦ CN(μ_{h|y}(y₀), Σ_{h|y})`. -/
noncomputable def lmmsePosteriorKernel {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ)
    (Xi : Matrix β β ℂ) : Kernel (β → ℂ) (α → ℂ) where
  toFun y₀ :=
    properComplexGaussianMeasure (lmmsePosteriorMean SigmaH X Xi y₀)
      (lmmsePosteriorCov SigmaH X Xi)
  measurable' := by
    refine measurable_properComplexGaussianMeasure.comp (Measurable.prodMk ?_ measurable_const)
    exact Measurable.of_eval fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

/-- Unapplied characterization of `lmmsePosteriorKernel`. -/
theorem lmmsePosteriorKernel_def {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) :
    ⇑(lmmsePosteriorKernel SigmaH X Xi) = fun y₀ ↦
      properComplexGaussianMeasure (lmmsePosteriorMean SigmaH X Xi y₀)
        (lmmsePosteriorCov SigmaH X Xi) := by rfl

/-- Evaluation of `lmmsePosteriorKernel` at an observation vector `y₀`. -/
@[simp, grind =]
theorem lmmsePosteriorKernel_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) (y₀ : β → ℂ) :
    lmmsePosteriorKernel SigmaH X Xi y₀ =
      properComplexGaussianMeasure (lmmsePosteriorMean SigmaH X Xi y₀)
        (lmmsePosteriorCov SigmaH X Xi) := by rfl

instance instIsMarkovKernelLmmsePosteriorKernel {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) :
    IsMarkovKernel (lmmsePosteriorKernel SigmaH X Xi) where
  isProbabilityMeasure _ := by
    rw [lmmsePosteriorKernel_apply, properComplexGaussianMeasure_def]
    infer_instance

/-- **Posterior complex Gaussian distribution**: via
`EuclideanSpace.map_snd_fst_multivariateGaussian` and
`TauCeti.Probability.condDistrib_multivariateGaussian` lifting,
the regular conditional distribution of channel `h` given observation `y` agrees `P.map y`-a.e.
with `CN(lmmsePosteriorMean SigmaH X Xi y₀, lmmsePosteriorCov SigmaH X Xi)`. -/
theorem condDistrib_channel_given_obs {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) {h : Ω → α → ℂ} {z : Ω → β → ℂ}
    (hh : HasLaw h (properComplexGaussianMeasure 0 SigmaH) P)
    (hz : HasLaw z (properComplexGaussianMeasure 0 Xi) P) (hind : h ⟂ᵢ[P] z) :
    condDistrib h (fun ω ↦ Xᴴ *ᵥ h ω + z ω) P =ᵐ[P.map (fun ω ↦ Xᴴ *ᵥ h ω + z ω)]
      lmmsePosteriorKernel SigmaH X Xi := by
  let y : Ω → β → ℂ := fun ω ↦ Xᴴ *ᵥ h ω + z ω
  have hy_meas : AEMeasurable y P :=
    (hasLaw_obsMarginal hSigmaH X hXi hh hz hind).aemeasurable
  have hY := obsCov_posDef hSigmaH X hXi
  let S := (complexGaussianRealCovariance (jointChannelObsCov SigmaH X Xi)).submatrix
    (sumSumEquiv α β) (sumSumEquiv α β)
  have hS : S.PosSemidef :=
    ((posSemidef_complexGaussianRealCovariance_iff _).2
      (jointChannelObsCov_posSemidef hSigmaH X hXi.posSemidef)).submatrix (sumSumEquiv α β)
  have hjoint := hasLaw_jointChannelObs hSigmaH X hXi hh hz hind
  have hmap_real : P.map (toRealPair α β ∘ fun ω ↦ Sum.elim (h ω) (y ω)) =
      multivariateGaussian 0 S := by
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_toRealPair α β).aemeasurable
      hjoint.aemeasurable, hjoint.map_eq]
    exact map_real_sumSumEquiv_properComplex (jointChannelObsCov SigmaH X Xi)
      (jointChannelObsCov_posSemidef hSigmaH X hXi.posSemidef)
  have hfst_snd := (0 : EuclideanSpace ℝ ((α ⊕ α) ⊕ (β ⊕ β))).map_snd_fst_multivariateGaussian hS
  have hsep_meas : Measurable (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α ⊕ α) (κ := β ⊕ β)) :=
    EuclideanSpace.sumEquivProd.continuous.measurable
  have hcomp_real : (fun x : EuclideanSpace ℝ ((α ⊕ α) ⊕ (β ⊕ β)) ↦
      ((complexToRealEuclidean β).symm (EuclideanSpace.sumEquivProd x).2,
        (complexToRealEuclidean α).symm (EuclideanSpace.sumEquivProd x).1)) ∘
      (toRealPair α β ∘ fun ω ↦ Sum.elim (h ω) (y ω)) = fun ω ↦ (y ω, h ω) := by
    funext ω
    simp only [Function.comp_apply, toRealPair, ContinuousLinearEquiv.apply_symm_apply,
      Sum.elim_comp_inl, Sum.elim_comp_inr, ContinuousLinearEquiv.symm_apply_apply]
  let νy := multivariateGaussian
    (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ ((α ⊕ α) ⊕ (β ⊕ β)))).2
    (S.submatrix Sum.inr Sum.inr)
  let κreal := (0 : EuclideanSpace ℝ ((α ⊕ α) ⊕ (β ⊕ β))).gaussianCondKernel S
  have hmap_yh : P.map (fun ω ↦ (y ω, h ω)) =
      (νy ⊗ₘ κreal).map
        (Prod.map (complexToRealEuclidean β).symm (complexToRealEuclidean α).symm) := by
    rw [← hcomp_real, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      ((measurable_toRealPair α β).aemeasurable.comp_aemeasurable hjoint.aemeasurable),
      hmap_real, ← hfst_snd, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hmarg_y : P.map y = νy.map (complexToRealEuclidean β).symm := by
    let proj₂ : EuclideanSpace ℝ ((α ⊕ α) ⊕ (β ⊕ β)) → EuclideanSpace ℝ (β ⊕ β) :=
      Prod.snd ∘ ⇑(EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α ⊕ α) (κ := β ⊕ β))
    let g₂ := proj₂ ∘ toRealPair α β
    have hcomp_y : y = ⇑(complexToRealEuclidean β).symm ∘
        (g₂ ∘ (fun ω ↦ Sum.elim (h ω) (y ω))) := by
      funext ω
      simp only [Function.comp_apply, g₂, proj₂, toRealPair,
        ContinuousLinearEquiv.apply_symm_apply, Sum.elim_comp_inr,
        ContinuousLinearEquiv.symm_apply_apply]
    have hfst : (multivariateGaussian 0 S).map proj₂ = νy := by
      have h1 := congrArg Measure.fst hfst_snd
      rw [Measure.fst_compProd] at h1
      have hmap_fst : Measure.map Prod.fst
          (Measure.map (fun x : EuclideanSpace ℝ ((α ⊕ α) ⊕ (β ⊕ β)) ↦
            ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1))
            (multivariateGaussian 0 S)) =
          (multivariateGaussian 0 S).map proj₂ :=
        Measure.map_map measurable_fst ((measurable_snd.comp hsep_meas).prodMk
          (measurable_fst.comp hsep_meas))
      exact hmap_fst.symm.trans h1
    have hproj₂ : Measurable proj₂ := measurable_snd.comp hsep_meas
    have hgp : Measurable g₂ := hproj₂.comp (measurable_toRealPair α β)
    have hg_assoc : g₂ ∘ (fun ω ↦ Sum.elim (h ω) (y ω)) =
        proj₂ ∘ (toRealPair α β ∘ fun ω ↦ Sum.elim (h ω) (y ω)) := rfl
    rw [hcomp_y, ← AEMeasurable.map_map_of_aemeasurable
      (complexToRealEuclidean β).symm.continuous.measurable.aemeasurable
      (hgp.aemeasurable.comp_aemeasurable hjoint.aemeasurable)]
    congr 1
    rw [hg_assoc, ← AEMeasurable.map_map_of_aemeasurable hproj₂.aemeasurable
      ((measurable_toRealPair α β).aemeasurable.comp_aemeasurable hjoint.aemeasurable),
      hmap_real, hfst]
  have hker_push : ∀ x₂ : EuclideanSpace ℝ (β ⊕ β),
      (κreal x₂).map (complexToRealEuclidean α).symm =
        lmmsePosteriorKernel SigmaH X Xi ((complexToRealEuclidean β).symm x₂) := fun x₂ ↦ by
    have hx₂ : x₂ = complexToRealEuclidean β ((complexToRealEuclidean β).symm x₂) :=
      ((complexToRealEuclidean β).apply_symm_apply x₂).symm
    rw [lmmsePosteriorKernel_apply, properComplexGaussianMeasure_def]
    dsimp only [κreal]
    rw [EuclideanSpace.gaussianCondKernel_apply, hx₂, joint_real_condMean_eq SigmaH X hY,
      joint_real_condCov_eq SigmaH X hY, ← hx₂]
  let gprod := Prod.map ⇑(complexToRealEuclidean β).symm ⇑(complexToRealEuclidean α).symm
  have hgprod : Measurable gprod :=
    (complexToRealEuclidean β).symm.continuous.measurable.prodMap
      (complexToRealEuclidean α).symm.continuous.measurable
  have hcompProd_eq : P.map (fun ω ↦ (y ω, h ω)) =
      P.map y ⊗ₘ lmmsePosteriorKernel SigmaH X Xi := by
    rw [hmap_yh, hmarg_y]
    ext s hs
    change (Measure.map gprod (νy ⊗ₘ κreal)) s =
      (Measure.map (⇑(complexToRealEuclidean β).symm) νy ⊗ₘ lmmsePosteriorKernel SigmaH X Xi) s
    rw [Measure.map_apply hgprod hs, Measure.compProd_apply (hs.preimage hgprod),
      Measure.compProd_apply hs,
      lintegral_map ((lmmsePosteriorKernel SigmaH X Xi).measurable_kernel_prodMk_left hs)
        (complexToRealEuclidean β).symm.continuous.measurable]
    refine lintegral_congr_ae (ae_of_all _ fun x₂ ↦ ?_)
    dsimp only
    rw [← hker_push x₂, Measure.map_apply (complexToRealEuclidean α).symm.continuous.measurable
      (measurable_prodMk_left hs)]
    rfl
  exact condDistrib_ae_eq_of_measure_eq_compProd hy_meas hh.aemeasurable hcompProd_eq

/-- Residual independence via `ProbabilityTheory.HasLaw.indepFun_gaussianResidual`:
`e = h - lmmsePosteriorMean SigmaH X Xi y` is independent of `y`. -/
theorem indepFun_lmmseResidual_obs {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) {h : Ω → α → ℂ} {z : Ω → β → ℂ}
    (hh : HasLaw h (properComplexGaussianMeasure 0 SigmaH) P)
    (hz : HasLaw z (properComplexGaussianMeasure 0 Xi) P) (hind : h ⟂ᵢ[P] z) :
    IndepFun (fun ω ↦ h ω - lmmsePosteriorMean SigmaH X Xi (Xᴴ *ᵥ h ω + z ω))
      (fun ω ↦ Xᴴ *ᵥ h ω + z ω) P := by
  let y : Ω → β → ℂ := fun ω ↦ Xᴴ *ᵥ h ω + z ω
  have hY := obsCov_posDef hSigmaH X hXi
  let S := (complexGaussianRealCovariance (jointChannelObsCov SigmaH X Xi)).submatrix
    (sumSumEquiv α β) (sumSumEquiv α β)
  let X_real : Ω → EuclideanSpace ℝ ((α ⊕ α) ⊕ (β ⊕ β)) :=
    toRealPair α β ∘ fun ω ↦ Sum.elim (h ω) (y ω)
  have hjoint := hasLaw_jointChannelObs hSigmaH X hXi hh hz hind
  have hX_real : HasLaw X_real (multivariateGaussian 0 S) P := by
    refine ⟨(measurable_toRealPair α β).aemeasurable.comp_aemeasurable hjoint.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_toRealPair α β).aemeasurable
      hjoint.aemeasurable, hjoint.map_eq]
    exact map_real_sumSumEquiv_properComplex (jointChannelObsCov SigmaH X Xi)
      (jointChannelObsCov_posSemidef hSigmaH X hXi.posSemidef)
  obtain ⟨_, h12, _, h22⟩ := joint_realCov_submatrix SigmaH X Xi
  have hS22 : (S.submatrix Sum.inr Sum.inr).PosDef := by
    rw [h22]; exact (posDef_complexGaussianRealCovariance_iff _).2 hY
  have hreg : S.submatrix Sum.inl Sum.inr *
      (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse =
      (SigmaH * X * (Xᴴ * SigmaH * X + Xi)⁻¹).realify := by
    rw [Matrix.covariancePseudoInverse_of_posDef hS22, h12, h22,
      inv_complexGaussianRealCovariance hY, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul, ← Matrix.realify_mul, Matrix.mul_assoc]
  have hindPush := hX_real.indepFun_gaussianResidual.comp
    (by fun_prop : Measurable (complexToRealEuclidean α).symm)
    (by fun_prop : Measurable (complexToRealEuclidean β).symm)
  convert hindPush using 1
  · funext ω
    simp only [Function.comp_apply, X_real, toRealPair, ContinuousLinearEquiv.apply_symm_apply,
      Sum.elim_comp_inl, Sum.elim_comp_inr, EuclideanSpace.sumEquivProd, map_zero, Prod.fst_zero,
      Prod.snd_zero, sub_zero, hreg, lmmsePosteriorMean_def]
    rw [← complexToRealEuclidean_mulVec (SigmaH * X * (Xᴴ * SigmaH * X + Xi)⁻¹) (y ω), ← map_sub]
    exact (ContinuousLinearEquiv.symm_apply_apply (complexToRealEuclidean α) _).symm
  · funext ω
    simp only [Function.comp_apply, X_real, toRealPair, ContinuousLinearEquiv.apply_symm_apply,
      Sum.elim_comp_inr]
    exact (ContinuousLinearEquiv.symm_apply_apply (complexToRealEuclidean β) _).symm

/-- Law of the LMMSE estimation residual `e = h - lmmsePosteriorMean SigmaH X Xi y`:
`e ~ CN(0, lmmsePosteriorCov SigmaH X Xi)`. -/
theorem hasLaw_lmmseResidual {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) {h : Ω → α → ℂ} {z : Ω → β → ℂ}
    (hh : HasLaw h (properComplexGaussianMeasure 0 SigmaH) P)
    (hz : HasLaw z (properComplexGaussianMeasure 0 Xi) P) (hind : h ⟂ᵢ[P] z) :
    HasLaw (fun ω ↦ h ω - lmmsePosteriorMean SigmaH X Xi (Xᴴ *ᵥ h ω + z ω))
      (properComplexGaussianMeasure 0 (lmmsePosteriorCov SigmaH X Xi)) P := by
  let Sinv := (Xᴴ * SigmaH * X + Xi)⁻¹
  let K := SigmaH * X * Sinv
  have hY := obsCov_posDef hSigmaH X hXi
  let L₁ : Matrix α (α ⊕ β) ℂ := Matrix.fromCols (1 : Matrix α α ℂ) (-K)
  have hL₁_mul : ∀ ω, L₁ *ᵥ Sum.elim (h ω) (Xᴴ *ᵥ h ω + z ω) =
      h ω - lmmsePosteriorMean SigmaH X Xi (Xᴴ *ᵥ h ω + z ω) := fun ω ↦ by
    ext a
    simp [L₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
      lmmsePosteriorMean_def, K, Sinv, sub_eq_add_neg]
  have hjoint := hasLaw_jointChannelObs hSigmaH X hXi hh hz hind
  have hLcov : L₁ * jointChannelObsCov SigmaH X Xi * L₁ᴴ = lmmsePosteriorCov SigmaH X Xi := by
    have hL₁H : L₁ᴴ = Matrix.fromRows (1 : Matrix α α ℂ) (-Kᴴ) := by
      ext (a | b) a' <;> simp [L₁, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
    have hK_herm : K * (Xᴴ * SigmaH * X + Xi) = SigmaH * X := by
      have hm := nonsing_inv_mul_of_isUnit hY.isUnit
      simpa [K, Sinv, Matrix.mul_assoc] using congrArg (fun M ↦ SigmaH * X * M) hm
    rw [hL₁H, jointChannelObsCov_def]
    simp only [L₁, Matrix.fromCols_mul_fromBlocks, Matrix.one_mul, Matrix.neg_mul,
      Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_neg]
    rw [hK_herm, add_neg_cancel, Matrix.zero_mul, neg_zero, add_zero, lmmsePosteriorCov_def]
    simp [K, Sinv, Matrix.mul_assoc, sub_eq_add_neg]
  simpa only [hL₁_mul, Matrix.mulVec_zero, add_zero, hLcov] using
    hjoint.affine_properComplexGaussianMeasure
      (jointChannelObsCov_posSemidef hSigmaH X hXi.posSemidef) L₁ 0

/-- **LMMSE Pythagorean MSE decomposition**: for any measurable estimator
`g : (β → ℂ) → (α → ℂ)` with square-integrable output components,
`𝔼[‖h - g(y)‖²] = Re(Tr(Σ_{h|y})) + 𝔼[‖μ_{h|y}(y) - g(y)‖²]`. -/
theorem lmmsePosteriorMean_mse_eq_add {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) {h : Ω → α → ℂ} {z : Ω → β → ℂ}
    (hh : HasLaw h (properComplexGaussianMeasure 0 SigmaH) P)
    (hz : HasLaw z (properComplexGaussianMeasure 0 Xi) P) (hind : h ⟂ᵢ[P] z)
    {g : (β → ℂ) → (α → ℂ)} (hg_meas : Measurable g)
    (hg_lp : ∀ i, MemLp (fun ω ↦ g (Xᴴ *ᵥ h ω + z ω) i) 2 P) :
    ∫ ω, ∑ i : α, ‖h ω i - g (Xᴴ *ᵥ h ω + z ω) i‖ ^ 2 ∂P =
      (lmmsePosteriorCov SigmaH X Xi).trace.re +
        ∫ ω, ∑ i : α, ‖lmmsePosteriorMean SigmaH X Xi (Xᴴ *ᵥ h ω + z ω) i -
          g (Xᴴ *ᵥ h ω + z ω) i‖ ^ 2 ∂P := by
  let y : Ω → β → ℂ := fun ω ↦ Xᴴ *ᵥ h ω + z ω
  let e : Ω → α → ℂ := fun ω ↦ h ω - lmmsePosteriorMean SigmaH X Xi (y ω)
  let δ : Ω → α → ℂ := fun ω ↦ lmmsePosteriorMean SigmaH X Xi (y ω) - g (y ω)
  have he_law := hasLaw_lmmseResidual hSigmaH X hXi hh hz hind
  have he_ind := indepFun_lmmseResidual_obs hSigmaH X hXi hh hz hind
  have hPostCov := lmmsePosteriorCov_posSemidef hSigmaH X hXi
  have he_lp : ∀ i, MemLp (fun ω ↦ e ω i) 2 P := fun i ↦ by
    have hm := memLp_apply_properComplexGaussianMeasure (0 : α → ℂ)
      (lmmsePosteriorCov SigmaH X Xi) i 2 (by simp)
    rw [← he_law.map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable he_law.aemeasurable).mp hm
  have hlmmse_lp : ∀ i, MemLp (fun ω ↦ lmmsePosteriorMean SigmaH X Xi (y ω) i) 2 P := fun i ↦ by
    have hsum : (fun ω ↦ lmmsePosteriorMean SigmaH X Xi (y ω) i) =
        fun ω ↦ h ω i - e ω i := funext fun ω ↦ by simp [e]
    rw [hsum]
    have hh_lp : MemLp (fun ω ↦ h ω i) 2 P := by
      have hm := memLp_apply_properComplexGaussianMeasure (0 : α → ℂ) SigmaH i 2 (by simp)
      rw [← hh.map_eq] at hm
      exact (memLp_map_measure_iff hm.aestronglyMeasurable hh.aemeasurable).mp hm
    exact hh_lp.sub (he_lp i)
  have hδ_lp : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P := fun i ↦ (hlmmse_lp i).sub (hg_lp i)
  have he_mean : ∀ i, ∫ ω, e ω i ∂P = 0 := fun i ↦ by
    have h1 := integral_map he_law.aemeasurable
      (continuous_apply i : Continuous fun w : α → ℂ ↦ w i).aestronglyMeasurable
    have h2 : ∫ w : α → ℂ, w i ∂properComplexGaussianMeasure (0 : α → ℂ)
        (lmmsePosteriorCov SigmaH X Xi) = 0 := by
      simpa using (ContinuousLinearMap.proj i : (α → ℂ) →L[ℝ] ℂ).integral_comp_comm
        (IsGaussian.integrable_id (μ := properComplexGaussianMeasure (0 : α → ℂ)
          (lmmsePosteriorCov SigmaH X Xi)))
    rw [he_law.map_eq] at h1
    exact h1.symm.trans h2
  have he_var : ∀ i, ∫ ω, ‖e ω i‖ ^ 2 ∂P = (lmmsePosteriorCov SigmaH X Xi i i).re := fun i ↦ by
    have hcont : Continuous (fun w : α → ℂ ↦ ‖w i‖ ^ 2) := (continuous_apply i).norm.pow 2
    have h1 := integral_map he_law.aemeasurable hcont.aestronglyMeasurable
    rw [he_law.map_eq] at h1
    have h2 : ∫ w : α → ℂ, ‖w i‖ ^ 2 ∂properComplexGaussianMeasure (0 : α → ℂ)
        (lmmsePosteriorCov SigmaH X Xi) = (lmmsePosteriorCov SigmaH X Xi i i).re := by
      simpa only [Pi.zero_apply, sub_zero] using
        integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : α → ℂ) hPostCov i
    exact h1.symm.trans h2
  have hcross : ∀ i, ∫ ω, (e ω i * star (δ ω i)).re ∂P = 0 := fun i ↦ by
    have hmeas_lmmse : Measurable (fun y₀ : β → ℂ ↦ lmmsePosteriorMean SigmaH X Xi y₀ i) := by
      simp only [lmmsePosteriorMean_def, Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (measurable_pi_apply j)
    have hind_i : (fun ω ↦ e ω i) ⟂ᵢ[P] (fun ω ↦ star (δ ω i)) :=
      he_ind.comp (measurable_pi_apply i)
        (continuous_star.measurable.comp
          (hmeas_lmmse.sub ((measurable_pi_apply i).comp hg_meas)))
    have hint_prod : Integrable (fun ω ↦ e ω i * star (δ ω i)) P :=
      (he_lp i).integrable_mul (hδ_lp i).star
    have hmul_eq := hind_i.integral_mul_eq_mul_integral
      (he_lp i).aestronglyMeasurable (hδ_lp i).star.aestronglyMeasurable
    have hzero_c : ∫ ω, e ω i * star (δ ω i) ∂P = 0 := by
      change P[(fun ω ↦ e ω i) * (fun ω ↦ star (δ ω i))] = 0
      rw [hmul_eq]
      change (∫ ω, e ω i ∂P) * (∫ ω, star (δ ω i) ∂P) = 0
      rw [he_mean i, zero_mul]
    simpa only [Complex.reCLM_apply, hzero_c, Complex.zero_re] using
      Complex.reCLM.integral_comp_comm hint_prod
  have hpoint : ∀ ω, ∑ i : α, ‖h ω i - g (y ω) i‖ ^ 2 =
      (∑ i : α, ‖e ω i‖ ^ 2) + (∑ i : α, ‖δ ω i‖ ^ 2) +
        ∑ i : α, 2 * (e ω i * star (δ ω i)).re := fun ω ↦ by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : h ω i - g (y ω) i = e ω i + δ ω i := by simp [e, δ]
    rw [hsub, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.star_def]
  have hint_sum : ∀ {f : α → Ω → ℝ}, (∀ i, Integrable (f i) P) →
      Integrable (fun ω ↦ ∑ i : α, f i ω) P ∧
        ∫ ω, ∑ i : α, f i ω ∂P = ∑ i : α, ∫ ω, f i ω ∂P := by
    intro f hf
    induction (Finset.univ : Finset α) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h_eq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        funext ω; exact Finset.sum_insert ha
      rw [h_eq]
      refine ⟨(hf a).add ih.1, ?_⟩
      rw [integral_add (hf a) ih.1, ih.2, Finset.sum_insert ha]
  have hint_e := (hint_sum fun i ↦ (he_lp i).norm.integrable_sq).1
  have hint_δ := (hint_sum fun i ↦ (hδ_lp i).norm.integrable_sq).1
  have hint_c := hint_sum (f := fun i ω ↦ 2 * (e ω i * star (δ ω i)).re) fun i ↦
    (((he_lp i).integrable_mul (hδ_lp i).star).re).const_mul 2
  have hint_ed : Integrable (fun ω ↦ (∑ i : α, ‖e ω i‖ ^ 2) + (∑ i : α, ‖δ ω i‖ ^ 2)) P :=
    hint_e.add hint_δ
  calc ∫ ω, ∑ i : α, ‖h ω i - g (y ω) i‖ ^ 2 ∂P
      = ∫ ω, ((∑ i : α, ‖e ω i‖ ^ 2) + (∑ i : α, ‖δ ω i‖ ^ 2)) +
          ∑ i : α, 2 * (e ω i * star (δ ω i)).re ∂P :=
        integral_congr_ae (ae_of_all _ hpoint)
    _ = (∫ ω, ∑ i : α, ‖e ω i‖ ^ 2 ∂P) + (∫ ω, ∑ i : α, ‖δ ω i‖ ^ 2 ∂P) +
          ∫ ω, ∑ i : α, 2 * (e ω i * star (δ ω i)).re ∂P := by
        rw [integral_add hint_ed hint_c.1, integral_add hint_e hint_δ]
    _ = (lmmsePosteriorCov SigmaH X Xi).trace.re + ∫ ω, ∑ i : α, ‖δ ω i‖ ^ 2 ∂P := by
        rw [(hint_sum fun i ↦ (he_lp i).norm.integrable_sq).2, hint_c.2]
        have hzero_sum : (∑ i : α, ∫ ω, 2 * (e ω i * star (δ ω i)).re ∂P) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hcross i, mul_zero]
        rw [hzero_sum, add_zero]
        simp [he_var, Matrix.trace, Complex.re_sum]

private lemma memLp_finset_sum_two {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h_eq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **LMMSE / MMSE optimality**: `lmmsePosteriorMean` minimizes MSE among all measurable
square-integrable estimators (and in particular among all affine/linear estimators
`K *ᵥ y + c`). -/
theorem lmmsePosteriorMean_mse_le {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) {h : Ω → α → ℂ} {z : Ω → β → ℂ}
    (hh : HasLaw h (properComplexGaussianMeasure 0 SigmaH) P)
    (hz : HasLaw z (properComplexGaussianMeasure 0 Xi) P) (hind : h ⟂ᵢ[P] z)
    (K : Matrix α β ℂ) (c : α → ℂ) :
    ∫ ω, ∑ i : α, ‖h ω i - lmmsePosteriorMean SigmaH X Xi (Xᴴ *ᵥ h ω + z ω) i‖ ^ 2 ∂P ≤
      ∫ ω, ∑ i : α, ‖h ω i - (K *ᵥ (Xᴴ *ᵥ h ω + z ω) + c) i‖ ^ 2 ∂P := by
  let g_aff : (β → ℂ) → (α → ℂ) := fun y₀ ↦ K *ᵥ y₀ + c
  have hg_meas : Measurable g_aff := Measurable.of_eval fun i ↦ by
    simp only [g_aff, Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)).add measurable_const
  have hy_law := hasLaw_obsMarginal hSigmaH X hXi hh hz hind
  have hy_lp : ∀ j, MemLp (fun ω ↦ (Xᴴ *ᵥ h ω + z ω) j) 2 P := fun j ↦ by
    have hm := memLp_apply_properComplexGaussianMeasure (0 : β → ℂ)
      (Xᴴ * SigmaH * X + Xi) j 2 (by simp)
    rw [← hy_law.map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable hy_law.aemeasurable).mp hm
  have hg_lp : ∀ i, MemLp (fun ω ↦ g_aff (Xᴴ *ᵥ h ω + z ω) i) 2 P := fun i ↦ by
    simp only [g_aff, Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (memLp_finset_sum_two Finset.univ fun j _ ↦ (hy_lp j).const_mul (K i j)).add
      (memLp_const (c i))
  have hlmmse_meas : Measurable (lmmsePosteriorMean SigmaH X Xi) := Measurable.of_eval fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hlmmse_lp : ∀ i, MemLp (fun ω ↦ lmmsePosteriorMean SigmaH X Xi (Xᴴ *ᵥ h ω + z ω) i) 2 P :=
    fun i ↦ by
      simp only [lmmsePosteriorMean_def, Matrix.mulVec, dotProduct]
      exact memLp_finset_sum_two Finset.univ fun j _ ↦ (hy_lp j).const_mul _
  have h1 := lmmsePosteriorMean_mse_eq_add hSigmaH X hXi hh hz hind hlmmse_meas hlmmse_lp
  have h2 := lmmsePosteriorMean_mse_eq_add hSigmaH X hXi hh hz hind hg_meas hg_lp
  simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero,
    integral_zero, add_zero] at h1
  rw [h1, h2]
  exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

private lemma posDef_det_eq_ofReal {β : Type*} [Fintype β] [DecidableEq β]
    {A : Matrix β β ℂ} (hA : A.PosDef) :
    A.det = ((A.det.re : ℝ) : ℂ) ∧ 0 < A.det.re := by
  have hprod : A.det = ((∏ i : β, hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    simp [Complex.ofReal_prod]
  have hpos : 0 < ∏ i : β, hA.isHermitian.eigenvalues i :=
    Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i
  have hre : A.det.re = ∏ i : β, hA.isHermitian.eigenvalues i := by rw [hprod, Complex.ofReal_re]
  exact ⟨by rw [← hre] at hprod; exact hprod, hre ▸ hpos⟩

private lemma half_log_det_realCov_ratio {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (SigmaH : Matrix α α ℂ) (X : Matrix α β ℂ) {Xi : Matrix β β ℂ} (hXi : Xi.PosDef)
    (hSigmaY : (Xᴴ * SigmaH * X + Xi).PosDef) :
    2⁻¹ * Real.log ((complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi)).det /
      (complexGaussianRealCovariance Xi).det) = channelMutualInfoNats SigmaH X Xi := by
  let SigmaY := Xᴴ * SigmaH * X + Xi
  obtain ⟨hY_eq, _⟩ := posDef_det_eq_ofReal hSigmaY
  obtain ⟨hXi_eq, hXi_pos⟩ := posDef_det_eq_ofReal hXi
  have hdet_S : (complexGaussianRealCovariance SigmaY).det /
      (complexGaussianRealCovariance Xi).det = (SigmaY.det.re / Xi.det.re) ^ 2 := by
    simp only [complexGaussianRealCovariance_def, Matrix.det_smul, Matrix.det_realify]
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num)), hY_eq, hXi_eq]
    simp [Complex.normSq_ofReal, sq, div_mul_div_comm]
  have hdet_fac : ((1 + Xi⁻¹ * Xᴴ * SigmaH * X).det).re = SigmaY.det.re / Xi.det.re := by
    have hfac : Xi * (1 + Xi⁻¹ * Xᴴ * SigmaH * X) = SigmaY := by
      simp only [SigmaY, mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
        mul_nonsing_inv_of_isUnit hXi.isUnit, Matrix.one_mul]
      rw [add_comm]
    have hdet_c : SigmaY.det = Xi.det * (1 + Xi⁻¹ * Xᴴ * SigmaH * X).det := by
      rw [← hfac, Matrix.det_mul]
    rw [hY_eq, hXi_eq] at hdet_c
    have hre := congrArg Complex.re hdet_c
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    field_simp [hXi_pos.ne']
    linarith
  rw [hdet_S, Real.log_pow, ← hdet_fac, channelMutualInfoNats_def]
  push_cast
  ring

private lemma channelMutualInfo_one_le_det {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) :
    1 ≤ ((1 + Xi⁻¹ * Xᴴ * SigmaH * X).det).re := by
  have hsqrtH : (CFC.sqrt Xi⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Xi⁻¹)).isHermitian
  let B : Matrix β β ℂ := CFC.sqrt Xi⁻¹ * (Xᴴ * SigmaH * X) * CFC.sqrt Xi⁻¹
  have hB : B.PosSemidef := by
    have hmid : (Xᴴ * SigmaH * X).PosSemidef := by
      simpa [Matrix.mul_assoc] using hSigmaH.conjTranspose_mul_mul_same X
    simpa only [B, hsqrtH.eq] using hmid.mul_mul_conjTranspose_same (CFC.sqrt Xi⁻¹)
  have hdet_eq : (1 + B).det = (1 + Xi⁻¹ * Xᴴ * SigmaH * X).det := by
    have h := hXi.inv.posSemidef.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul
      (Xᴴ * SigmaH * X) (-1)
    rw [show 1 - (-1 : ℂ) • B = 1 + B by simp,
      show 1 - (-1 : ℂ) • (Xᴴ * SigmaH * X * Xi⁻¹) = 1 + (Xᴴ * SigmaH * X) * Xi⁻¹ by simp] at h
    rw [h, Matrix.det_one_add_mul_comm]
    simp [Matrix.mul_assoc]
  have h1le := hB.one_le_det_one_add
  rw [hdet_eq, Complex.le_def] at h1le
  simpa using h1le.1

/-- Nonnegativity of `channelMutualInfoNats SigmaH X Xi`. -/
theorem channelMutualInfoNats_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) :
    0 ≤ channelMutualInfoNats SigmaH X Xi := by
  rw [channelMutualInfoNats_def]
  exact Real.log_nonneg (channelMutualInfo_one_le_det hSigmaH X hXi)

/-- Nonnegativity of `channelMutualInfoBits SigmaH X Xi`. -/
theorem channelMutualInfoBits_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) :
    0 ≤ channelMutualInfoBits SigmaH X Xi := by
  rw [channelMutualInfoBits_def]
  exact Real.logb_nonneg (by norm_num) (channelMutualInfo_one_le_det hSigmaH X hXi)

private noncomputable def condObsKernel {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) :
    Kernel (α → ℂ) (β → ℂ) where
  toFun h₀ := properComplexGaussianMeasure (Xᴴ *ᵥ h₀) Xi
  measurable' := by
    refine measurable_properComplexGaussianMeasure.comp (Measurable.prodMk ?_ measurable_const)
    exact Measurable.of_eval fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

private instance instIsMarkovKernelCondObsKernel {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β]
    (X : Matrix α β ℂ) (Xi : Matrix β β ℂ) : IsMarkovKernel (condObsKernel X Xi) where
  isProbabilityMeasure h₀ := by
    change IsProbabilityMeasure (properComplexGaussianMeasure (Xᴴ *ᵥ h₀) Xi)
    rw [properComplexGaussianMeasure_def]
    infer_instance

private lemma klDiv_condChannelObs_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef)
    {SigmaY : Matrix β β ℂ} (hSigmaY : SigmaY.PosDef) (h₀ : α → ℂ) :
    let S_xi := complexGaussianRealCovariance Xi
    let S_y := complexGaussianRealCovariance SigmaY
    let B := ((Xᴴ).realify)ᵀ * S_y⁻¹ * (Xᴴ).realify
    klDiv (properComplexGaussianMeasure (Xᴴ *ᵥ h₀) Xi) (properComplexGaussianMeasure 0 SigmaY) =
      ENNReal.ofReal (2⁻¹ * (Real.log (S_y.det / S_xi.det) -
        (Fintype.card (β ⊕ β) : ℝ) + (S_y⁻¹ * S_xi).trace +
        ⟪complexToRealEuclidean α h₀, B.toEuclideanLin (complexToRealEuclidean α h₀)⟫)) := by
  intro S_xi S_y B
  have hS_xi : S_xi.PosDef := (posDef_complexGaussianRealCovariance_iff Xi).2 hXi
  have hS_y : S_y.PosDef := (posDef_complexGaussianRealCovariance_iff SigmaY).2 hSigmaY
  have hinner : ⟪0 - complexToRealEuclidean β (Xᴴ *ᵥ h₀),
      S_y⁻¹.toEuclideanLin (0 - complexToRealEuclidean β (Xᴴ *ᵥ h₀))⟫ =
      ⟪complexToRealEuclidean α h₀, B.toEuclideanLin (complexToRealEuclidean α h₀)⟫ := by
    rw [zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg,
      complexToRealEuclidean_mulVec,
      Matrix.inner_toEuclideanLin_toEuclideanLin (Xᴴ).realify S_y⁻¹ (complexToRealEuclidean α h₀),
      Matrix.conjTranspose_eq_transpose_of_trivial]
  let e := (complexToRealEuclidean β).toHomeomorph.toMeasurableEquiv
  have heq1 : klDiv (properComplexGaussianMeasure (Xᴴ *ᵥ h₀) Xi)
      (properComplexGaussianMeasure 0 SigmaY) =
      klDiv ((properComplexGaussianMeasure (Xᴴ *ᵥ h₀) Xi).map (complexToRealEuclidean β))
        ((properComplexGaussianMeasure 0 SigmaY).map (complexToRealEuclidean β)) := by
    refine le_antisymm ?_ (klDiv_map_le _ _ e.measurable)
    have h := klDiv_map_le
      ((properComplexGaussianMeasure (Xᴴ *ᵥ h₀) Xi).map (complexToRealEuclidean β))
      ((properComplexGaussianMeasure 0 SigmaY).map (complexToRealEuclidean β)) e.symm.measurable
    have hid : (⇑e.symm ∘ ⇑e) = id := funext e.symm_apply_apply
    have h1 : ((properComplexGaussianMeasure (Xᴴ *ᵥ h₀) Xi).map (complexToRealEuclidean β)).map
        e.symm = properComplexGaussianMeasure (Xᴴ *ᵥ h₀) Xi := by
      change ((properComplexGaussianMeasure (Xᴴ *ᵥ h₀) Xi).map e).map e.symm = _
      rw [Measure.map_map e.symm.measurable e.measurable, hid, Measure.map_id]
    have h2 : ((properComplexGaussianMeasure 0 SigmaY).map (complexToRealEuclidean β)).map
        e.symm = properComplexGaussianMeasure 0 SigmaY := by
      change ((properComplexGaussianMeasure 0 SigmaY).map e).map e.symm = _
      rw [Measure.map_map e.symm.measurable e.measurable, hid, Measure.map_id]
    rwa [h1, h2] at h
  rw [heq1, map_complexToRealEuclidean_properComplexGaussianMeasure,
    map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero,
    klDiv_multivariateGaussian (complexToRealEuclidean β (Xᴴ *ᵥ h₀)) 0 hS_xi hS_y, hinner]

private lemma mutualInfoRV_channel_obs_eq_lintegral_kl {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) {h : Ω → α → ℂ} {z : Ω → β → ℂ}
    (hh : HasLaw h (properComplexGaussianMeasure 0 SigmaH) P)
    (hz : HasLaw z (properComplexGaussianMeasure 0 Xi) P) (hind : h ⟂ᵢ[P] z) :
    mutualInfoRV (fun ω ↦ Xᴴ *ᵥ h ω + z ω) h P =
      ∫⁻ h₀, klDiv (properComplexGaussianMeasure (Xᴴ *ᵥ h₀) Xi)
        (properComplexGaussianMeasure 0 (Xᴴ * SigmaH * X + Xi))
        ∂properComplexGaussianMeasure 0 SigmaH := by
  let y : Ω → β → ℂ := fun ω ↦ Xᴴ *ᵥ h ω + z ω
  have hy_law := hasLaw_obsMarginal hSigmaH X hXi hh hz hind
  have hshift_meas : Measurable fun p : (α → ℂ) × (β → ℂ) ↦ (p.1, Xᴴ *ᵥ p.1 + p.2) := by
    refine measurable_fst.prodMk (Measurable.of_eval fun i ↦ ?_)
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd)
  have hcompProd : P.map (fun ω ↦ (h ω, y ω)) =
      (properComplexGaussianMeasure 0 SigmaH) ⊗ₘ condObsKernel X Xi := by
    have hpairP : P.map (fun ω ↦ (h ω, z ω)) = (P.map h).prod (P.map z) :=
      (indepFun_iff_map_prod_eq_prod_map_map hh.aemeasurable hz.aemeasurable).mp hind
    have hmap_hy : P.map (fun ω ↦ (h ω, y ω)) =
        ((P.map h).prod (P.map z)).map (fun p : (α → ℂ) × (β → ℂ) ↦ (p.1, Xᴴ *ᵥ p.1 + p.2)) := by
      rw [← hpairP, AEMeasurable.map_map_of_aemeasurable hshift_meas.aemeasurable
        (hh.aemeasurable.prodMk hz.aemeasurable)]
      rfl
    rw [hmap_hy, hh.map_eq]
    ext s hs
    rw [Measure.map_apply hshift_meas hs, Measure.prod_apply (hs.preimage hshift_meas),
      Measure.compProd_apply hs]
    refine lintegral_congr_ae (ae_of_all _ fun h₀ ↦ ?_)
    have haff : (P.map z).map (fun z₀ : β → ℂ ↦ Xᴴ *ᵥ h₀ + z₀) =
        properComplexGaussianMeasure (Xᴴ *ᵥ h₀) Xi := by
      rw [hz.map_eq]
      simpa [add_comm] using map_affine_properComplexGaussianMeasure (0 : β → ℂ)
        hXi.posSemidef 1 (Xᴴ *ᵥ h₀)
    have hadd_meas : Measurable (fun z₀ : β → ℂ ↦ Xᴴ *ᵥ h₀ + z₀) :=
      Measurable.of_eval fun i ↦ measurable_const.add (measurable_pi_apply i)
    change (P.map z) (Prod.mk h₀ ⁻¹' ((fun p : (α → ℂ) × (β → ℂ) ↦ (p.1, Xᴴ *ᵥ p.1 + p.2)) ⁻¹' s)) =
      properComplexGaussianMeasure (Xᴴ *ᵥ h₀) Xi (Prod.mk h₀ ⁻¹' s)
    rw [← haff, Measure.map_apply hadd_meas (measurable_prodMk_left hs)]
    rfl
  rw [mutualInfoRV_comm hy_law.aemeasurable hh.aemeasurable, mutualInfoRV_def,
    mutualInfo_def, Measure.fst_map_prodMk₀ hh.aemeasurable hy_law.aemeasurable,
    Measure.snd_map_prodMk₀ hh.aemeasurable hy_law.aemeasurable, hcompProd,
    hh.map_eq, hy_law.map_eq, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
  rfl

private lemma integrable_and_integral_quad_properComplexGaussianMeasure {α : Type*} [Fintype α]
    [DecidableEq α] {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef)
    {B : Matrix (α ⊕ α) (α ⊕ α) ℝ} (hB_herm : B.IsHermitian) :
    Integrable (fun h₀ : α → ℂ ↦
        ⟪complexToRealEuclidean α h₀, B.toEuclideanLin (complexToRealEuclidean α h₀)⟫)
      (properComplexGaussianMeasure 0 SigmaH) ∧
    ∫ h₀ : α → ℂ,
        ⟪complexToRealEuclidean α h₀, B.toEuclideanLin (complexToRealEuclidean α h₀)⟫
      ∂properComplexGaussianMeasure 0 SigmaH =
      (B * complexGaussianRealCovariance SigmaH).trace := by
  let S_h := complexGaussianRealCovariance SigmaH
  have ha_meas : Measurable (complexToRealEuclidean α) :=
    (complexToRealEuclidean α).continuous.measurable
  have hcont : Continuous fun u : EuclideanSpace ℝ (α ⊕ α) ↦ ⟪u, B.toEuclideanLin u⟫ :=
    continuous_id.inner B.toEuclideanLin.continuous_of_finiteDimensional
  have hB_int : Integrable (fun u : EuclideanSpace ℝ (α ⊕ α) ↦ ⟪u, B.toEuclideanLin u⟫)
      (multivariateGaussian 0 S_h) := by
    simpa only [sub_zero] using
      integrable_inner_toEuclideanLin_sub_of_memLp_two
        (P := multivariateGaussian 0 S_h) ProbabilityTheory.IsGaussian.memLp_two_id B 0
  have hq_int : Integrable (fun h₀ : α → ℂ ↦
      ⟪complexToRealEuclidean α h₀, B.toEuclideanLin (complexToRealEuclidean α h₀)⟫)
      (properComplexGaussianMeasure 0 SigmaH) := by
    refine (integrable_map_measure hcont.aestronglyMeasurable ha_meas.aemeasurable).mp ?_
    rwa [map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
  refine ⟨hq_int, ?_⟩
  have h1 : ∫ h₀ : α → ℂ,
      ⟪complexToRealEuclidean α h₀, B.toEuclideanLin (complexToRealEuclidean α h₀)⟫
      ∂properComplexGaussianMeasure 0 SigmaH =
      ∫ u : EuclideanSpace ℝ (α ⊕ α), ⟪u - 0, B.toEuclideanLin (u - 0)⟫
      ∂multivariateGaussian 0 S_h := by
    have hmap := integral_map ha_meas.aemeasurable hcont.aestronglyMeasurable
      (μ := properComplexGaussianMeasure 0 SigmaH)
    rw [map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero] at hmap
    simpa only [sub_zero] using hmap.symm
  rw [h1, integral_inner_toEuclideanLin_sub_eq_trace_add
      ProbabilityTheory.IsGaussian.memLp_two_id hB_herm 0,
    integral_id_multivariateGaussian, covMatrix_multivariateGaussian _
      ((posSemidef_complexGaussianRealCovariance_iff SigmaH).2 hSigmaH)]
  simp

private lemma trace_obsCov_inv_identity {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) :
    let SigmaY := Xᴴ * SigmaH * X + Xi
    let S_xi := complexGaussianRealCovariance Xi
    let S_y := complexGaussianRealCovariance SigmaY
    let S_h := complexGaussianRealCovariance SigmaH
    let B := ((Xᴴ).realify)ᵀ * S_y⁻¹ * (Xᴴ).realify
    (S_y⁻¹ * S_xi).trace + (B * S_h).trace = (Fintype.card (β ⊕ β) : ℝ) := by
  intro SigmaY S_xi S_y S_h B
  have hS_y : S_y.PosDef :=
    (posDef_complexGaussianRealCovariance_iff SigmaY).2 (obsCov_posDef hSigmaH X hXi)
  have hB_tr : (B * S_h).trace = (S_y⁻¹ * ((Xᴴ).realify * S_h * X.realify)).trace := by
    have hXT : (Xᴴ).realifyᵀ = X.realify := by
      rw [Matrix.realify_conjTranspose, Matrix.transpose_transpose]
    calc (B * S_h).trace
        = (X.realify * (S_y⁻¹ * ((Xᴴ).realify * S_h))).trace := by
          simp only [B, hXT, Matrix.mul_assoc]
      _ = ((S_y⁻¹ * ((Xᴴ).realify * S_h)) * X.realify).trace := Matrix.trace_mul_comm _ _
      _ = (S_y⁻¹ * ((Xᴴ).realify * S_h * X.realify)).trace := by simp only [Matrix.mul_assoc]
  have hsum_cov : S_xi + (Xᴴ).realify * S_h * X.realify = S_y := by
    simp only [S_xi, S_h, S_y, complexGaussianRealCovariance_def, Matrix.mul_smul,
      Matrix.smul_mul, ← smul_add, ← Matrix.realify_mul, ← Matrix.realify_add]
    rw [show Xi + Xᴴ * SigmaH * X = SigmaY from add_comm _ _]
  rw [hB_tr, ← Matrix.trace_add, ← Matrix.mul_add, hsum_cov,
    nonsing_inv_mul_of_isUnit hS_y.isUnit, Matrix.trace_one]

/-- **Mutual information in nats**:
`mutualInfoRV (fun ω ↦ Xᴴ *ᵥ h ω + z ω) h P = ENNReal.ofReal (channelMutualInfoNats SigmaH X Xi)`.
-/
theorem mutualInfoRV_channel_obs_eq {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) {h : Ω → α → ℂ} {z : Ω → β → ℂ}
    (hh : HasLaw h (properComplexGaussianMeasure 0 SigmaH) P)
    (hz : HasLaw z (properComplexGaussianMeasure 0 Xi) P) (hind : h ⟂ᵢ[P] z) :
    mutualInfoRV (fun ω ↦ Xᴴ *ᵥ h ω + z ω) h P =
      ENNReal.ofReal (channelMutualInfoNats SigmaH X Xi) := by
  rw [mutualInfoRV_channel_obs_eq_lintegral_kl hSigmaH X hXi hh hz hind]
  have hSigmaY : (Xᴴ * SigmaH * X + Xi).PosDef := obsCov_posDef hSigmaH X hXi
  have hS_y : (complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi)).PosDef :=
    (posDef_complexGaussianRealCovariance_iff _).2 hSigmaY
  have hB_herm : (((Xᴴ).realify)ᵀ * (complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi))⁻¹ *
      (Xᴴ).realify).IsHermitian := by
    have hSyT : (complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi))⁻¹ᵀ =
        (complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi))⁻¹ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_y.inv.isHermitian.eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hSyT, ← Matrix.mul_assoc]
  obtain ⟨hq_int, hint_quad⟩ :=
    integrable_and_integral_quad_properComplexGaussianMeasure hSigmaH hB_herm
  have hg_nn : ∀ h₀ : α → ℂ, 0 ≤ 2⁻¹ * (Real.log
      ((complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi)).det /
        (complexGaussianRealCovariance Xi).det) -
      (Fintype.card (β ⊕ β) : ℝ) +
      ((complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi))⁻¹ *
        complexGaussianRealCovariance Xi).trace +
      ⟪complexToRealEuclidean α h₀,
        (((Xᴴ).realify)ᵀ * (complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi))⁻¹ *
          (Xᴴ).realify).toEuclideanLin (complexToRealEuclidean α h₀)⟫) := by
    intro h₀
    by_contra hlt
    push Not at hlt
    have h0 : ENNReal.ofReal _ = 0 := ENNReal.ofReal_of_nonpos hlt.le
    rw [← klDiv_condChannelObs_eq X hXi hSigmaY h₀, klDiv_eq_zero_iff] at h0
    have hm : Xᴴ *ᵥ h₀ = 0 := by
      simpa [integral_id_properComplexGaussianMeasure] using
        congrArg (fun μ : Measure (β → ℂ) ↦ ∫ z, z ∂μ) h0
    have hcov_eq : Xi = Xᴴ * SigmaH * X + Xi := by
      ext i j
      have hc := congrArg (fun μ : Measure (β → ℂ) ↦ ∫ z, z i * star (z j) ∂μ) h0
      rw [hm] at hc
      have h1 := integral_mul_conj_sub_properComplexGaussianMeasure (0 : β → ℂ)
        hXi.posSemidef i j
      have h2 := integral_mul_conj_sub_properComplexGaussianMeasure (0 : β → ℂ)
        hSigmaY.posSemidef i j
      simp only [Pi.zero_apply, sub_zero] at h1 h2
      exact h1.symm.trans (hc.trans h2)
    have hS_eq : complexGaussianRealCovariance Xi =
        complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi) := by rw [← hcov_eq]
    have hq0 : ⟪complexToRealEuclidean α h₀,
        (((Xᴴ).realify)ᵀ * (complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi))⁻¹ *
          (Xᴴ).realify).toEuclideanLin (complexToRealEuclidean α h₀)⟫ = 0 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial (A := (Xᴴ).realify),
        ← Matrix.inner_toEuclideanLin_toEuclideanLin (Xᴴ).realify
          (complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi))⁻¹
          (complexToRealEuclidean α h₀),
        ← complexToRealEuclidean_mulVec, hm, map_zero, map_zero, inner_zero_left]
    rw [hq0, add_zero, hS_eq, div_self hS_y.det_pos.ne', Real.log_one,
      nonsing_inv_mul_of_isUnit hS_y.isUnit, Matrix.trace_one] at hlt
    linarith
  have hg_int : Integrable (fun h₀ : α → ℂ ↦ 2⁻¹ * (Real.log
      ((complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi)).det /
        (complexGaussianRealCovariance Xi).det) -
      (Fintype.card (β ⊕ β) : ℝ) +
      ((complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi))⁻¹ *
        complexGaussianRealCovariance Xi).trace +
      ⟪complexToRealEuclidean α h₀,
        (((Xᴴ).realify)ᵀ * (complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi))⁻¹ *
          (Xᴴ).realify).toEuclideanLin (complexToRealEuclidean α h₀)⟫))
      (properComplexGaussianMeasure 0 SigmaH) :=
    ((integrable_const _).add hq_int).const_mul _
  simp_rw [klDiv_condChannelObs_eq X hXi hSigmaY]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
  congr 1
  rw [integral_const_mul, integral_add (integrable_const _) hq_int, integral_const,
    probReal_univ, one_smul, hint_quad,
    add_assoc (Real.log ((complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi)).det /
      (complexGaussianRealCovariance Xi).det) - _),
    trace_obsCov_inv_identity hSigmaH X hXi, sub_add_cancel]
  exact half_log_det_realCov_ratio SigmaH X hXi hSigmaY

/-- Base-2 mutual information in bits:
`(mutualInfoRV y h P).toReal / Real.log 2 = channelMutualInfoBits SigmaH X Xi`. -/
theorem toReal_mutualInfoRV_channel_obs_eq_bits {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) {h : Ω → α → ℂ} {z : Ω → β → ℂ}
    (hh : HasLaw h (properComplexGaussianMeasure 0 SigmaH) P)
    (hz : HasLaw z (properComplexGaussianMeasure 0 Xi) P) (hind : h ⟂ᵢ[P] z) :
    (mutualInfoRV (fun ω ↦ Xᴴ *ᵥ h ω + z ω) h P).toReal / Real.log 2 =
      channelMutualInfoBits SigmaH X Xi := by
  rw [mutualInfoRV_channel_obs_eq hSigmaH X hXi hh hz hind,
    ENNReal.toReal_ofReal (channelMutualInfoNats_nonneg hSigmaH X hXi),
    channelMutualInfoNats_def, channelMutualInfoBits_def, Real.log_div_log]

/-- Differential-entropy characterization `I(y; h) = h(y) - h(y | h) = h(y) - h(z)` via
`InformationTheory.multivariateDiffEntropy_multivariateGaussian`. -/
theorem multivariateDiffEntropy_obs_sub_noise_eq {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {SigmaH : Matrix α α ℂ} (hSigmaH : SigmaH.PosSemidef) (X : Matrix α β ℂ)
    {Xi : Matrix β β ℂ} (hXi : Xi.PosDef) {h : Ω → α → ℂ} {z : Ω → β → ℂ}
    (hh : HasLaw h (properComplexGaussianMeasure 0 SigmaH) P)
    (hz : HasLaw z (properComplexGaussianMeasure 0 Xi) P) (hind : h ⟂ᵢ[P] z) :
    (multivariateDiffEntropy (P.map (fun ω ↦ complexToRealEuclidean β (Xᴴ *ᵥ h ω + z ω))) -
      multivariateDiffEntropy (P.map (fun ω ↦ complexToRealEuclidean β (z ω)))).toReal =
      channelMutualInfoNats SigmaH X Xi := by
  have hy_law := (hasLaw_obsMarginal hSigmaH X hXi hh hz
    hind).complexToRealEuclidean_properComplexGaussianMeasure
  have hz_law := hz.complexToRealEuclidean_properComplexGaussianMeasure
  have hSigmaY := obsCov_posDef hSigmaH X hXi
  have hS_y : (complexGaussianRealCovariance (Xᴴ * SigmaH * X + Xi)).PosDef :=
    (posDef_complexGaussianRealCovariance_iff _).2 hSigmaY
  have hS_xi : (complexGaussianRealCovariance Xi).PosDef :=
    (posDef_complexGaussianRealCovariance_iff Xi).2 hXi
  rw [hy_law.map_eq, hz_law.map_eq,
    multivariateDiffEntropy_multivariateGaussian _ hS_y,
    multivariateDiffEntropy_multivariateGaussian _ hS_xi,
    ← EReal.coe_sub, EReal.toReal_coe, add_sub_add_left_eq_sub, ← mul_sub,
    ← Real.log_div hS_y.det_pos.ne' hS_xi.det_pos.ne']
  exact half_log_det_realCov_ratio SigmaH X hXi hSigmaY

end JointLMMSEAndMI


end Papers.arxiv_2510_08887
