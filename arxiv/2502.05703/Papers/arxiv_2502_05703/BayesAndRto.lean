module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse
   Problems", arXiv:2502.05703, https://arxiv.org/abs/2502.05703. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05703.PosteriorMap
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Measure-Theoretic Bayes Theorem, MAP Optimality, Direct Sampling, and RTO

This module formalizes measure-theoretic Bayesian conditioning (`condDistrib`), global MAP
optimality and uniqueness, symmetric-factor direct sampling, and the Randomize-Then-Optimize
(RTO) sampling framework from Sections 1 and 2 (through the posterior uncertainty decomposition)
of Calvetti and Somersalo, *Subspace Splitting Fast Sampling from Gaussian Posterior Distributions
of Linear Inverse Problems* (`arXiv:2502.05703v1`, 2025).

## Main declarations

* `Papers.«arxiv-2502.05703».condDistrib_linear_gaussian`,
  `Papers.«arxiv-2502.05703».isLeast_mapObjective`,
  `Papers.«arxiv-2502.05703».mapObjective_eq_iff`,
  `Papers.«arxiv-2502.05703».existsUnique_isMin_mapObjective`: measure-theoretic Bayes theorem
  via `condDistrib` and global MAP optimality and uniqueness.
* `Papers.«arxiv-2502.05703».hasLaw_factor_mul_transpose`,
  `Papers.«arxiv-2502.05703».hasLaw_cholesky_transpose_mul`,
  `Papers.«arxiv-2502.05703».cov_eq_inv_mul_inv_transpose_of_inv_eq_transpose_mul`,
  `Papers.«arxiv-2502.05703».hasLaw_precision_factor_inv`: direct posterior sampling from
  symmetric factorizations of the posterior covariance or precision.
* `Papers.«arxiv-2502.05703».posteriorMean_add_sub_posteriorMean`,
  `Papers.«arxiv-2502.05703».isLeast_mapObjective_rto`,
  `Papers.«arxiv-2502.05703».mapObjective_rto_eq_iff`,
  `Papers.«arxiv-2502.05703».hasLaw_rtoSample`,
  `Papers.«arxiv-2502.05703».integral_rtoSample`,
  `Papers.«arxiv-2502.05703».covMatrix_map_rtoSample`,
  `Papers.«arxiv-2502.05703».iIndepFun_rtoSample_and_hasLaw`: Randomize-Then-Optimize (RTO)
  perturbation decomposition, posterior law, mean, covariance matrix, and mutual independence for
  i.i.d. perturbation sequences.

## Source correspondence

Corresponds to Sections 1–2 (through `\label{post uncertainty}`) of
`FastGaussianSampler.tex` (`arXiv:2502.05703v1`):
* `\label{linsys}`, `\label{standard normal}`, `\label{post x}`, `\label{posterior_cov}`:
  `condDistrib_linear_gaussian`.
* `\label{MAP}`: `isLeast_mapObjective`, `mapObjective_eq_iff`, `existsUnique_isMin_mapObjective`.
* Lines 190–211 (symmetric-factor sampling): `hasLaw_factor_mul_transpose`,
  `hasLaw_cholesky_transpose_mul`, `cov_eq_inv_mul_inv_transpose_of_inv_eq_transpose_mul`,
  `hasLaw_precision_factor_inv`.
* `\label{th:get xj}`, `\label{get xj}`, `\label{post uncertainty}`:
  `posteriorMean_add_sub_posteriorMean`, `isLeast_mapObjective_rto`, `mapObjective_rto_eq_iff`,
  `hasLaw_rtoSample`, `integral_rtoSample`, `covMatrix_map_rtoSample`,
  `iIndepFun_rtoSample_and_hasLaw`.
-/

@[expose] public section

namespace Papers.arxiv_2502_05703

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace Real

/-! ### 1. Measure-theoretic Bayes' theorem and MAP optimality -/

section BayesAndMAP

variable {m n : ℕ}

private lemma hasLaw_sumEquivProd_symm_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → EuclideanSpace ℝ (Fin n)} {ε : Ω → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {Γ : Matrix (Fin n) (Fin n) ℝ}
    {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hind : IndepFun x ε P)
    (hx : HasLaw x (multivariateGaussian x₀ Γ) P)
    (hε : HasLaw ε (multivariateGaussian 0 Sₘ) P)
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (x ω, ε ω))
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (x₀, 0))
        (Matrix.fromBlocks Γ 0 0 Sₘ)) P := by
  let S₀ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := Matrix.fromBlocks Γ 0 0 Sₘ
  let m₀ : EuclideanSpace ℝ (Fin n ⊕ Fin m) := EuclideanSpace.sumEquivProd.symm (x₀, 0)
  have hS₀ : S₀.PosSemidef := by
    let _ := hΓ.isUnit.invertible
    refine (Matrix.PosDef.fromBlocks₁₁ (0 : Matrix (Fin n) (Fin m) ℝ) Sₘ hΓ).mpr ?_
    simpa using hS.posSemidef
  let L₁ : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ := Matrix.fromCols 1 0
  let L₂ : Matrix (Fin m) (Fin n ⊕ Fin m) ℝ := Matrix.fromCols 0 1
  have hL₁_apply (z : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
      L₁.toEuclideanLin z = (EuclideanSpace.sumEquivProd z).1 := by
    ext i
    have happly : (L₁.toEuclideanLin z).ofLp = L₁ *ᵥ z.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) L₁ z
    change (L₁.toEuclideanLin z).ofLp i = _
    rw [happly]; simp [L₁, Matrix.fromCols_mulVec]
  have hL₂_apply (z : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
      L₂.toEuclideanLin z = (EuclideanSpace.sumEquivProd z).2 := by
    ext i
    have happly : (L₂.toEuclideanLin z).ofLp = L₂ *ᵥ z.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) L₂ z
    change (L₂.toEuclideanLin z).ofLp i = _
    rw [happly]; simp [L₂, Matrix.fromCols_mulVec]
  have hm₁ : (multivariateGaussian m₀ S₀).map (fun z ↦ (EuclideanSpace.sumEquivProd z).1) =
      multivariateGaussian x₀ Γ := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian m₀ hS₀ L₁ 0
    have hcov : L₁ * S₀ * L₁ᵀ = Γ := by
      simp [L₁, S₀, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
        Matrix.fromCols_mul_fromRows]
    simpa [hL₁_apply, hcov, m₀] using hmap
  have hm₂ : (multivariateGaussian m₀ S₀).map (fun z ↦ (EuclideanSpace.sumEquivProd z).2) =
      multivariateGaussian 0 Sₘ := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian m₀ hS₀ L₂ 0
    have hcov : L₂ * S₀ * L₂ᵀ = Sₘ := by
      simp [L₂, S₀, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
        Matrix.fromCols_mul_fromRows]
    simpa [hL₂_apply, hcov, m₀] using hmap
  have hind₀ : IndepFun (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦
        (EuclideanSpace.sumEquivProd z).1)
      (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian m₀ S₀) :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff m₀ hS₀).mpr
      (by ext i j; rfl)
  have hprod_eq : (multivariateGaussian m₀ S₀).map EuclideanSpace.sumEquivProd =
      (multivariateGaussian x₀ Γ).prod (multivariateGaussian 0 Sₘ) := by
    have hmp := hind₀.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)
    rw [hm₁, hm₂] at hmp
    exact hmp
  have hpair_law : HasLaw (fun ω ↦ (x ω, ε ω))
      ((multivariateGaussian x₀ Γ).prod (multivariateGaussian 0 Sₘ)) P :=
    hind.hasLaw_prod hx hε
  refine ⟨by fun_prop, ?_⟩
  have hfun : (fun ω ↦ EuclideanSpace.sumEquivProd.symm (x ω, ε ω)) =
      EuclideanSpace.sumEquivProd.symm ∘ (fun ω ↦ (x ω, ε ω)) := rfl
  have hcomp : (EuclideanSpace.sumEquivProd.symm ∘ EuclideanSpace.sumEquivProd :
      EuclideanSpace ℝ (Fin n ⊕ Fin m) → EuclideanSpace ℝ (Fin n ⊕ Fin m)) = id :=
    funext fun z ↦ EuclideanSpace.sumEquivProd.symm_apply_apply z
  rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hpair_law.aemeasurable,
    hpair_law.map_eq, ← hprod_eq, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    Measure.map_id]

/-- **Measure-theoretic Bayes' theorem for linear Gaussian inverse problems**:
for independent `x ~ N(x₀, Γ)` and `ε ~ N(0, Sₘ)` with `Γ, Sₘ > 0` and `b = A x + ε`, the regular
conditional distribution of `x` given `b` is `N(posteriorMean A Γ Sₘ x₀ b, posteriorCov A Γ Sₘ)`
almost everywhere with respect to the marginal law of `b`. -/
theorem condDistrib_linear_gaussian (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef) (x₀ : EuclideanSpace ℝ (Fin n))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → EuclideanSpace ℝ (Fin n)} {ε : Ω → EuclideanSpace ℝ (Fin m)}
    (hind : IndepFun x ε P) (hx : HasLaw x (multivariateGaussian x₀ Γ) P)
    (hε : HasLaw ε (multivariateGaussian 0 Sₘ) P) :
    condDistrib x (fun ω ↦ A.toEuclideanLin (x ω) + ε ω) P =ᵐ[
      P.map (fun ω ↦ A.toEuclideanLin (x ω) + ε ω)]
      fun b₀ ↦ multivariateGaussian (posteriorMean A Γ Sₘ x₀ b₀) (posteriorCov A Γ Sₘ) := by
  let S₀ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := Matrix.fromBlocks Γ 0 0 Sₘ
  have hS₀ : S₀.PosSemidef := by
    let _ := hΓ.isUnit.invertible
    refine (Matrix.PosDef.fromBlocks₁₁ (0 : Matrix (Fin n) (Fin m) ℝ) Sₘ hΓ).mpr ?_
    simpa using hS.posSemidef
  let L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := Matrix.fromBlocks 1 0 A 1
  let Z₀ : Ω → EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
    fun ω ↦ EuclideanSpace.sumEquivProd.symm (x ω, ε ω)
  let Z : Ω → EuclideanSpace ℝ (Fin n ⊕ Fin m) := fun ω ↦ L.toEuclideanLin (Z₀ ω)
  have hL_apply (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
      L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (u, v)) =
        EuclideanSpace.sumEquivProd.symm (u, A.toEuclideanLin u + v) := by
    apply EuclideanSpace.sumEquivProd.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    ext i
    · have h1 : (L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (u, v))).ofLp =
          L *ᵥ (EuclideanSpace.sumEquivProd.symm (u, v)).ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) L _
      change (L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (u, v))).ofLp (Sum.inl i) = u i
      rw [h1]; simp [L, Matrix.fromBlocks_mulVec]
    · have h2 : (L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (u, v))).ofLp =
          L *ᵥ (EuclideanSpace.sumEquivProd.symm (u, v)).ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) L _
      have hinl : (EuclideanSpace.sumEquivProd.symm (u, v)).ofLp ∘ Sum.inl = u.ofLp := rfl
      have hinr : (EuclideanSpace.sumEquivProd.symm (u, v)).ofLp ∘ Sum.inr = v.ofLp := rfl
      change (L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (u, v))).ofLp (Sum.inr i) =
        (A.toEuclideanLin u + v) i
      rw [h2]
      dsimp only [L]
      rw [Matrix.fromBlocks_mulVec, hinl, hinr]
      simp [Matrix.ofLp_toLpLin]
  have hZ_eq (ω : Ω) :
      Z ω = EuclideanSpace.sumEquivProd.symm (x ω, A.toEuclideanLin (x ω) + ε ω) := by
    simp only [Z, Z₀]; exact hL_apply (x ω) (ε ω)
  let mJoint : EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
    EuclideanSpace.sumEquivProd.symm (x₀, A.toEuclideanLin x₀)
  let SJoint : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks Γ (Γ * Aᵀ) (A * Γ) (A * Γ * Aᵀ + Sₘ)
  have hSJoint_eq : L * S₀ * Lᵀ = SJoint := by
    simp [L, S₀, SJoint, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.mul_assoc]
  have hSJoint : SJoint.PosSemidef := by
    rw [← hSJoint_eq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS₀.mul_mul_conjTranspose_same L
  have hmJoint_eq : L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (x₀, 0)) = mJoint := by
    simpa [mJoint] using hL_apply x₀ 0
  have hZ₀ : HasLaw Z₀ (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (x₀, 0)) S₀) P :=
    hasLaw_sumEquivProd_symm_of_indepFun hind hx hε hΓ hS
  have hZ : HasLaw Z (multivariateGaussian mJoint SJoint) P := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (EuclideanSpace.sumEquivProd.symm (x₀, 0)) hS₀ L 0
    rw [add_zero, hmJoint_eq, hSJoint_eq] at hmap
    have hLlaw : HasLaw (fun z ↦ L.toEuclideanLin z) (multivariateGaussian mJoint SJoint)
        (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (x₀, 0)) S₀) :=
      ⟨by fun_prop, by simpa using hmap⟩
    exact hLlaw.fun_comp hZ₀
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian Z mJoint hZ hSJoint
  have hfst : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1) = x := by
    funext ω; rw [hZ_eq, ContinuousLinearEquiv.apply_symm_apply]
  have hsnd : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) =
      fun ω ↦ A.toEuclideanLin (x ω) + ε ω := by
    funext ω; rw [hZ_eq, ContinuousLinearEquiv.apply_symm_apply]
  rw [hfst, hsnd] at hcond
  have h22 : SJoint.submatrix Sum.inr Sum.inr = A * Γ * Aᵀ + Sₘ := by ext i j; rfl
  have hS₂₂ : (SJoint.submatrix Sum.inr Sum.inr).PosDef := h22 ▸ posDef_dataCov A hΓ hS
  filter_upwards [hcond] with b₀ hb₀
  rw [hb₀, EuclideanSpace.gaussianCondKernel_apply,
    EuclideanSpace.gaussianCondMean_of_posDef mJoint hS₂₂ b₀,
    Matrix.gaussianCondCov_of_posDef hS₂₂]
  have hm₁ : (EuclideanSpace.sumEquivProd mJoint).1 = x₀ := by simp [mJoint]
  have hm₂ : (EuclideanSpace.sumEquivProd mJoint).2 = A.toEuclideanLin x₀ := by simp [mJoint]
  have h11 : SJoint.submatrix Sum.inl Sum.inl = Γ := by ext i j; rfl
  have h12 : SJoint.submatrix Sum.inl Sum.inr = Γ * Aᵀ := by ext i j; rfl
  have h21 : SJoint.submatrix Sum.inr Sum.inl = A * Γ := by ext i j; rfl
  rw [hm₁, hm₂, h11, h12, h21, h22]
  simp only [← Matrix.mul_assoc]
  rw [← posteriorMean_eq_woodbury A hΓ hS x₀ b₀, ← posteriorCov_eq_woodbury A hΓ hS]

/-- For positive-definite `Γ` and `Sₘ`, `posteriorMean A Γ Sₘ x₀ b` is a global minimizer of
`mapObjective A Γ Sₘ x₀ b`. -/
theorem isLeast_mapObjective (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    IsLeast (Set.range (mapObjective A Γ Sₘ x₀ b))
      (mapObjective A Γ Sₘ x₀ b (posteriorMean A Γ Sₘ x₀ b)) := by
  refine ⟨⟨posteriorMean A Γ Sₘ x₀ b, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [mapObjective_eq_inner_posteriorPrecision_add A hΓ hS x₀ b x,
    mapObjective_eq_inner_posteriorPrecision_add A hΓ hS x₀ b (posteriorMean A Γ Sₘ x₀ b),
    sub_self, map_zero, inner_zero_right, zero_add, le_add_iff_nonneg_left,
    inner_toEuclideanLin_eq_dotProduct]
  simpa only [star_trivial] using
    (posDef_posteriorPrecision A hΓ hS).posSemidef.dotProduct_mulVec_nonneg
      (x - posteriorMean A Γ Sₘ x₀ b).ofLp

/-- **Unique global minimization of the MAP objective**: `x` attains the global minimum of
`mapObjective A Γ Sₘ x₀ b` if and only if `x = posteriorMean A Γ Sₘ x₀ b`. -/
theorem mapObjective_eq_iff (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    mapObjective A Γ Sₘ x₀ b x = mapObjective A Γ Sₘ x₀ b (posteriorMean A Γ Sₘ x₀ b) ↔
      x = posteriorMean A Γ Sₘ x₀ b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg (mapObjective A Γ Sₘ x₀ b) h⟩
  rw [mapObjective_eq_inner_posteriorPrecision_add A hΓ hS x₀ b x,
    mapObjective_eq_inner_posteriorPrecision_add A hΓ hS x₀ b (posteriorMean A Γ Sₘ x₀ b),
    sub_self, map_zero, inner_zero_right, zero_add] at heq
  have hzero : ⟪x - posteriorMean A Γ Sₘ x₀ b,
      (posteriorPrecision A Γ Sₘ).toEuclideanLin (x - posteriorMean A Γ Sₘ x₀ b)⟫ = 0 := by
    linarith
  by_contra hne
  have hne' : (x - posteriorMean A Γ Sₘ x₀ b).ofLp ≠ 0 :=
    fun h ↦ hne (sub_eq_zero.mp ((WithLp.ofLp_injective 2) h))
  rw [inner_toEuclideanLin_eq_dotProduct] at hzero
  have hpos := (posDef_posteriorPrecision A hΓ hS).dotProduct_mulVec_pos hne'
  simp only [star_trivial] at hpos
  linarith

/-- There exists a unique global minimizer of `mapObjective A Γ Sₘ x₀ b`, namely
`posteriorMean A Γ Sₘ x₀ b`. -/
theorem existsUnique_isMin_mapObjective (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    ∃! x : EuclideanSpace ℝ (Fin n),
      ∀ y : EuclideanSpace ℝ (Fin n),
        mapObjective A Γ Sₘ x₀ b x ≤ mapObjective A Γ Sₘ x₀ b y := by
  refine ⟨posteriorMean A Γ Sₘ x₀ b,
    fun y ↦ (isLeast_mapObjective A hΓ hS x₀ b).2 ⟨y, rfl⟩, fun x hx ↦ ?_⟩
  exact (mapObjective_eq_iff A hΓ hS x₀ b x).mp
    (le_antisymm (hx (posteriorMean A Γ Sₘ x₀ b)) ((isLeast_mapObjective A hΓ hS x₀ b).2 ⟨x, rfl⟩))

end BayesAndMAP

/-! ### 2. Symmetric-factor direct sampling -/

section DirectSampling

variable {n : ℕ}

/-- **Direct sampling from a general symmetric covariance factor** `C = S * Sᵀ`: if
`w ~ N(0, I_n)`, then `S w + μ ~ N(μ, C)`. -/
theorem hasLaw_factor_mul_transpose
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → EuclideanSpace ℝ (Fin n)} (hw : HasLaw w (multivariateGaussian 0 1) P)
    (C S : Matrix (Fin n) (Fin n) ℝ) (μ : EuclideanSpace ℝ (Fin n)) (hC : C = S * Sᵀ) :
    HasLaw (fun ω ↦ S.toEuclideanLin (w ω) + μ) (multivariateGaussian μ C) P := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one S μ
  rw [map_zero, zero_add, Matrix.mul_one, ← hC] at hmap
  exact (⟨by fun_prop, hmap⟩ :
    HasLaw (fun x ↦ S.toEuclideanLin x + μ) (multivariateGaussian μ C)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)).fun_comp hw

/-- **Direct sampling from a Cholesky/symmetric factor** `C = Rᵀ * R`: if `w ~ N(0, I_n)`, then
`Rᵀ w + μ ~ N(μ, C)`. -/
theorem hasLaw_cholesky_transpose_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → EuclideanSpace ℝ (Fin n)} (hw : HasLaw w (multivariateGaussian 0 1) P)
    (C R : Matrix (Fin n) (Fin n) ℝ) (μ : EuclideanSpace ℝ (Fin n)) (hC : C = Rᵀ * R) :
    HasLaw (fun ω ↦ Rᵀ.toEuclideanLin (w ω) + μ) (multivariateGaussian μ C) P :=
  hasLaw_factor_mul_transpose hw C Rᵀ μ (by simpa [Matrix.transpose_transpose] using hC)

/-- If `C` is positive definite and `C⁻¹ = Gᵀ * G`, then `G` is invertible and
`C = G⁻¹ * (G⁻¹)ᵀ`. -/
theorem cov_eq_inv_mul_inv_transpose_of_inv_eq_transpose_mul
    {C G : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) (hP : C⁻¹ = Gᵀ * G) :
    IsUnit G ∧ C = G⁻¹ * (G⁻¹)ᵀ := by
  have hdetCinv : C⁻¹.det ≠ 0 := hC.inv.det_pos.ne'
  have hdetG2 : G.det * G.det ≠ 0 := by
    simpa [hP, Matrix.det_mul, Matrix.det_transpose] using hdetCinv
  have hdetG : G.det ≠ 0 := left_ne_zero_of_mul hdetG2
  have hG : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hdetG)
  have hGt : IsUnit Gᵀ := (Matrix.isUnit_iff_isUnit_det Gᵀ).mpr
    (by simpa [Matrix.det_transpose] using isUnit_iff_ne_zero.mpr hdetG)
  have hdetGt : IsUnit Gᵀ.det := (Matrix.isUnit_iff_isUnit_det _).mp hGt
  have hC_inv_inv : (C⁻¹)⁻¹ = C :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)
  have hprod : (G⁻¹ * (G⁻¹)ᵀ) * (Gᵀ * G) = 1 := by
    calc
      (G⁻¹ * (G⁻¹)ᵀ) * (Gᵀ * G) = G⁻¹ * (Gᵀ⁻¹ * Gᵀ) * G := by
          rw [Matrix.transpose_nonsing_inv]; simp only [Matrix.mul_assoc]
      _ = G⁻¹ * G := by rw [Matrix.nonsing_inv_mul Gᵀ hdetGt, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hdetG)
  refine ⟨hG, ?_⟩
  rw [← hC_inv_inv, hP]
  exact Matrix.inv_eq_left_inv hprod

/-- **Direct sampling from a precision factor** `C⁻¹ = Gᵀ * G` with `C.PosDef`: if
`w ~ N(0, I_n)`, then `G⁻¹ w + μ ~ N(μ, C)`. -/
theorem hasLaw_precision_factor_inv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → EuclideanSpace ℝ (Fin n)} (hw : HasLaw w (multivariateGaussian 0 1) P)
    {C G : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) (μ : EuclideanSpace ℝ (Fin n))
    (hP : C⁻¹ = Gᵀ * G) :
    HasLaw (fun ω ↦ G⁻¹.toEuclideanLin (w ω) + μ) (multivariateGaussian μ C) P :=
  hasLaw_factor_mul_transpose hw C G⁻¹ μ
    (cov_eq_inv_mul_inv_transpose_of_inv_eq_transpose_mul hC hP).2

end DirectSampling

/-! ### 3. Randomize-Then-Optimize (RTO) theorem -/

section RTO

variable {m n : ℕ}

/-- Centered perturbation error for the RTO estimator:
`posteriorMean A Γ Sₘ (x₀ + ν) (b + η) - μ = C (Aᵀ Sₘ⁻¹ η + Γ⁻¹ ν)`. -/
theorem posteriorMean_add_sub_posteriorMean (A : Matrix (Fin m) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (Sₘ : Matrix (Fin m) (Fin m) ℝ)
    (x₀ ν : EuclideanSpace ℝ (Fin n)) (b η : EuclideanSpace ℝ (Fin m)) :
    posteriorMean A Γ Sₘ (x₀ + ν) (b + η) - posteriorMean A Γ Sₘ x₀ b =
      (posteriorCov A Γ Sₘ).toEuclideanLin
        (Aᵀ.toEuclideanLin (Sₘ⁻¹.toEuclideanLin η) + Γ⁻¹.toEuclideanLin ν) := by
  rw [posteriorMean_add, add_sub_cancel_left, posteriorMean_def]

/-- For every realization `(η ω, ν ω)`, `posteriorMean A Γ Sₘ (x₀ + ν ω) (b + η ω)` is a
global minimizer of the perturbed MAP objective. -/
theorem isLeast_mapObjective_rto (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef)
    (x₀ ν : EuclideanSpace ℝ (Fin n)) (b η : EuclideanSpace ℝ (Fin m)) :
    IsLeast (Set.range (mapObjective A Γ Sₘ (x₀ + ν) (b + η)))
      (mapObjective A Γ Sₘ (x₀ + ν) (b + η) (posteriorMean A Γ Sₘ (x₀ + ν) (b + η))) :=
  isLeast_mapObjective A hΓ hS (x₀ + ν) (b + η)

/-- A vector `x` attains the global minimum of the perturbed MAP objective if and only if
`x = posteriorMean A Γ Sₘ (x₀ + ν) (b + η)`. -/
theorem mapObjective_rto_eq_iff (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef)
    (x₀ ν : EuclideanSpace ℝ (Fin n)) (b η : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    mapObjective A Γ Sₘ (x₀ + ν) (b + η) x =
        mapObjective A Γ Sₘ (x₀ + ν) (b + η) (posteriorMean A Γ Sₘ (x₀ + ν) (b + η)) ↔
      x = posteriorMean A Γ Sₘ (x₀ + ν) (b + η) :=
  mapObjective_eq_iff A hΓ hS (x₀ + ν) (b + η) x

/-- **Single-draw Randomize-Then-Optimize (RTO) posterior law**: for independent
`η ~ N(0, Sₘ)` and `ν ~ N(0, Γ)` with `Γ, Sₘ > 0`, the perturbed MAP minimizer
`posteriorMean A Γ Sₘ (x₀ + ν) (b + η)` is distributed according to the posterior
`N(posteriorMean A Γ Sₘ x₀ b, posteriorCov A Γ Sₘ)`. -/
theorem hasLaw_rtoSample (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (Fin m)} {ν : Ω → EuclideanSpace ℝ (Fin n)}
    (hην : IndepFun η ν P)
    (hη : HasLaw η (multivariateGaussian 0 Sₘ) P)
    (hν : HasLaw ν (multivariateGaussian 0 Γ) P) :
    HasLaw (fun ω ↦ posteriorMean A Γ Sₘ (x₀ + ν ω) (b + η ω))
      (multivariateGaussian (posteriorMean A Γ Sₘ x₀ b) (posteriorCov A Γ Sₘ)) P := by
  let _ : IsProbabilityMeasure P := hη.isProbabilityMeasure
  let C := posteriorCov A Γ Sₘ
  let P_post := posteriorPrecision A Γ Sₘ
  let μ := posteriorMean A Γ Sₘ x₀ b
  let L₁ : Matrix (Fin n) (Fin m) ℝ := C * Aᵀ * Sₘ⁻¹
  let L₂ : Matrix (Fin n) (Fin n) ℝ := C * Γ⁻¹
  let X₁ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ L₁.toEuclideanLin (η ω)
  let X₂ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ L₂.toEuclideanLin (ν ω)
  have hC : C.PosDef := posDef_posteriorCov A hΓ hS
  have hX₁_law : HasLaw X₁ (multivariateGaussian 0 (L₁ * Sₘ * L₁ᵀ)) P := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin m)) hS.posSemidef L₁ 0
    rw [map_zero, zero_add] at hmap
    exact (⟨by fun_prop, by simpa only [add_zero] using hmap⟩ :
      HasLaw (fun z ↦ L₁.toEuclideanLin z) (multivariateGaussian 0 (L₁ * Sₘ * L₁ᵀ))
        (multivariateGaussian 0 Sₘ)).fun_comp hη
  have hX₂_law : HasLaw X₂ (multivariateGaussian 0 (L₂ * Γ * L₂ᵀ)) P := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) hΓ.posSemidef L₂ 0
    rw [map_zero, zero_add] at hmap
    exact (⟨by fun_prop, by simpa only [add_zero] using hmap⟩ :
      HasLaw (fun z ↦ L₂.toEuclideanLin z) (multivariateGaussian 0 (L₂ * Γ * L₂ᵀ))
        (multivariateGaussian 0 Γ)).fun_comp hν
  have hX_ind : IndepFun X₁ X₂ P := hην.comp (by fun_prop) (by fun_prop)
  have hS₁ : (L₁ * Sₘ * L₁ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.posSemidef.mul_mul_conjTranspose_same L₁
  have hS₂ : (L₂ * Γ * L₂ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓ.posSemidef.mul_mul_conjTranspose_same L₂
  have hsum_cov : L₁ * Sₘ * L₁ᵀ + L₂ * Γ * L₂ᵀ = C := by
    have hCt : Cᵀ = C := hC.isHermitian.eq
    have hSit : (Sₘ⁻¹)ᵀ = Sₘ⁻¹ := hS.inv.isHermitian.eq
    have hΓit : (Γ⁻¹)ᵀ = Γ⁻¹ := hΓ.inv.isHermitian.eq
    have hL₁t : L₁ᵀ = Sₘ⁻¹ * A * C := by
      simp only [L₁, Matrix.transpose_mul, Matrix.transpose_transpose, hSit, hCt, Matrix.mul_assoc]
    have hL₂t : L₂ᵀ = Γ⁻¹ * C := by simp only [L₂, Matrix.transpose_mul, hΓit, hCt]
    have h1 : L₁ * Sₘ * L₁ᵀ = C * (Aᵀ * Sₘ⁻¹ * A) * C := by
      rw [hL₁t]
      calc
        (C * Aᵀ * Sₘ⁻¹) * Sₘ * (Sₘ⁻¹ * A * C)
            = C * Aᵀ * (Sₘ⁻¹ * Sₘ) * Sₘ⁻¹ * A * C := by simp only [Matrix.mul_assoc]
        _ = C * (Aᵀ * Sₘ⁻¹ * A) * C := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit),
              Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    have h2 : L₂ * Γ * L₂ᵀ = C * Γ⁻¹ * C := by
      rw [hL₂t]
      calc
        (C * Γ⁻¹) * Γ * (Γ⁻¹ * C) = C * (Γ⁻¹ * Γ) * Γ⁻¹ * C := by simp only [Matrix.mul_assoc]
        _ = C * Γ⁻¹ * C := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hΓ.isUnit),
              Matrix.mul_one]
    rw [h1, h2]
    calc
      C * (Aᵀ * Sₘ⁻¹ * A) * C + C * Γ⁻¹ * C
          = C * (Aᵀ * Sₘ⁻¹ * A + Γ⁻¹) * C := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = (C * P_post) * C := by rfl
      _ = C := by rw [posteriorCov_mul_posteriorPrecision A hΓ hS, Matrix.one_mul]
  have hsum_law : HasLaw (fun ω ↦ X₁ ω + X₂ ω) (multivariateGaussian 0 C) P := by
    have hconv := hX_ind.hasLaw_add hX₁_law hX₂_law
    rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hS₁ hS₂,
      zero_add, hsum_cov] at hconv
    exact hconv
  have hshift : HasLaw (fun ω ↦ μ + (X₁ ω + X₂ ω)) (multivariateGaussian μ C) P := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) hC.posSemidef (1 : Matrix (Fin n) (Fin n) ℝ) μ
    simp only [map_zero, zero_add, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      Matrix.toLpLin_one, LinearMap.id_apply] at hmap
    have hadd : HasLaw (fun x ↦ x + μ) (multivariateGaussian μ C) (multivariateGaussian 0 C) :=
      ⟨by fun_prop, hmap⟩
    simpa only [add_comm _ μ] using hadd.fun_comp hsum_law
  have hfun : (fun ω ↦ posteriorMean A Γ Sₘ (x₀ + ν ω) (b + η ω)) =
      fun ω ↦ μ + (X₁ ω + X₂ ω) := by
    funext ω
    have herr := posteriorMean_add_sub_posteriorMean A Γ Sₘ x₀ (ν ω) b (η ω)
    have hX : X₁ ω + X₂ ω = C.toEuclideanLin
        (Aᵀ.toEuclideanLin (Sₘ⁻¹.toEuclideanLin (η ω)) + Γ⁻¹.toEuclideanLin (ν ω)) := by
      simp only [X₁, X₂, L₁, L₂, map_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.mul_assoc]
    rw [hX, ← herr]
    abel
  rwa [hfun]

/-- The expectation of a single RTO draw equals the posterior mean. -/
theorem integral_rtoSample (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (Fin m)} {ν : Ω → EuclideanSpace ℝ (Fin n)}
    (hην : IndepFun η ν P)
    (hη : HasLaw η (multivariateGaussian 0 Sₘ) P)
    (hν : HasLaw ν (multivariateGaussian 0 Γ) P) :
    ∫ ω, posteriorMean A Γ Sₘ (x₀ + ν ω) (b + η ω) ∂P = posteriorMean A Γ Sₘ x₀ b :=
  TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
    (hasLaw_rtoSample A hΓ hS x₀ b hην hη hν)

/-- The covariance matrix of the law of a single RTO draw equals the posterior covariance. -/
theorem covMatrix_map_rtoSample (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (Fin m)} {ν : Ω → EuclideanSpace ℝ (Fin n)}
    (hην : IndepFun η ν P)
    (hη : HasLaw η (multivariateGaussian 0 Sₘ) P)
    (hν : HasLaw ν (multivariateGaussian 0 Γ) P) :
    TauCeti.covMatrix (P.map fun ω ↦ posteriorMean A Γ Sₘ (x₀ + ν ω) (b + η ω)) =
      posteriorCov A Γ Sₘ := by
  rw [(hasLaw_rtoSample A hΓ hS x₀ b hην hη hν).map_eq,
    TauCeti.Probability.covMatrix_multivariateGaussian _
      (posDef_posteriorCov A hΓ hS).posSemidef]

/-- **Randomize-Then-Optimize (RTO) for a mutually independent sample sequence**:
if the pairs `(η j, ν j)` are mutually independent across `j`, with `η j` and `ν j` independent
Gaussian perturbations `N(0, Sₘ)` and `N(0, Γ)` for each `j`, then the perturbed MAP minimizers
`posteriorMean A Γ Sₘ (x₀ + ν j) (b + η j)` are mutually independent and identically distributed
according to the posterior `N(posteriorMean A Γ Sₘ x₀ b, posteriorCov A Γ Sₘ)`. -/
theorem iIndepFun_rtoSample_and_hasLaw {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ι → Ω → EuclideanSpace ℝ (Fin m)) (ν : ι → Ω → EuclideanSpace ℝ (Fin n))
    (hind : iIndepFun (fun j ω ↦ (η j ω, ν j ω)) P)
    (hην : ∀ j, IndepFun (η j) (ν j) P)
    (hη : ∀ j, HasLaw (η j) (multivariateGaussian 0 Sₘ) P)
    (hν : ∀ j, HasLaw (ν j) (multivariateGaussian 0 Γ) P) :
    iIndepFun (fun j ω ↦ posteriorMean A Γ Sₘ (x₀ + ν j ω) (b + η j ω)) P ∧
      ∀ j, HasLaw (fun ω ↦ posteriorMean A Γ Sₘ (x₀ + ν j ω) (b + η j ω))
        (multivariateGaussian (posteriorMean A Γ Sₘ x₀ b) (posteriorCov A Γ Sₘ)) P := by
  refine ⟨?_, fun j ↦ hasLaw_rtoSample A hΓ hS x₀ b (hην j) (hη j) (hν j)⟩
  let f : ι → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) :=
    fun _ p ↦ posteriorMean A Γ Sₘ (x₀ + p.2) (b + p.1)
  have hf : ∀ j, Measurable (f j) := fun j ↦ by
    simp only [f]
    refine Continuous.measurable ?_
    have hlin : Continuous (posteriorCov A Γ Sₘ).toEuclideanLin :=
      LinearMap.continuous_of_finiteDimensional _
    have hA : Continuous Aᵀ.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    have hSi : Continuous Sₘ⁻¹.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    have hΓi : Continuous Γ⁻¹.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    simp only [posteriorMean_def]
    exact hlin.comp ((hA.comp (hSi.comp (continuous_const.add continuous_fst))).add
      (hΓi.comp (continuous_const.add continuous_snd)))
  simpa only [f, Function.comp_def] using hind.comp f hf

end RTO

end

end Papers.arxiv_2502_05703
