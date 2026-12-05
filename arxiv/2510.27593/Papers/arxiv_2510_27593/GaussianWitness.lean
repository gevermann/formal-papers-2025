module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derik T. Boonstra, Rakheon Kim, Dean M.
   Young, "Subspace Ordering for Maximum Response Preservation in Sufficient Dimension
   Reduction", arXiv:2510.27593 (v2), https://arxiv.org/abs/2510.27593. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27593.BayesOptimality
import Papers.arxiv_2510_27593.DiscriminantSubspace
import Papers.arxiv_2510_27593.MulticlassAndF

/-!
# Finite-Dimensional Gaussian Intended-Domain Witnesses (`arXiv:2510.27593v2`)

Constructs concrete non-degenerate $\mathbb{R}^3$ Gaussian intended-domain witnesses jointly
instantiating the hypotheses and conclusions of Lemma 1, Lemma 2, Lemma 3, Theorem 1, Theorem 2,
Corollary 1, and Theorem 4 Part 2 from Boonstra, Kim, and Young (`arXiv:2510.27593v2`):

- `Papers.arxiv_2510_27593.exists_intended_domain_sdr_witness`: homoscedastic
  $\boldsymbol{\Sigma}_1 = \boldsymbol{\Sigma}_2 = \mathrm{diag}(3, 2, 1)$ witness.
- `Papers.arxiv_2510_27593.exists_intended_domain_heteroscedastic_sdr_witness`: heteroscedastic
  $\boldsymbol{\Sigma}_0 = \mathrm{diag}(1, 1, 2)$, $\boldsymbol{\Sigma}_1 = \mathrm{diag}(2, 2, 3)$
  witness jointly satisfying `hUnique` and equal projected variances across both populations.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27593

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

section NonVacuityWitness

private lemma ofLp_toEuclideanLin_gw {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    (A.toEuclideanLin v).ofLp i = ∑ j : ι, A i j * v.ofLp j :=
  rfl

private lemma posDef_quadForm_pos_gw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    0 < ⟪v, A.toEuclideanLin v⟫ := by
  have hv_lp : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective _ h)
  have hpos := hA.re_dotProduct_pos hv_lp
  simpa [PiLp.inner_apply, ofLp_toEuclideanLin_gw, Matrix.mulVec, dotProduct, mul_comm] using hpos

/-- Concrete non-degenerate intended-domain witness in $\mathbb{R}^3$ ($p = 3$, $H = 2$,
$\boldsymbol{\Sigma}_1 = \boldsymbol{\Sigma}_2 = \mathrm{diag}(3, 2, 1)$,
$\boldsymbol{\mu}_1 = (0, 1, 2)^\top$, $\boldsymbol{\mu}_2 = \mathbf{0}$) jointly satisfying all
hypotheses of Lemma 1, Lemma 2, Lemma 3, Theorem 1, Theorem 2, Corollary 1, and Theorem 4. -/
theorem exists_intended_domain_sdr_witness :
    ∃ (pi : Fin 2 → ℝ) (μ : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (Sigma : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ h, 0 < pi h) ∧ (∑ h : Fin 2, pi h = 1) ∧
      (∀ h, (Sigma h).PosDef) ∧
      (∀ h : Fin 2, ∃ x₀ : EuclideanSpace ℝ (Fin 3),
        ∀ k : Fin 2, k ≠ h →
          pi k * normalPopDensities μ Sigma k x₀ < pi h * normalPopDensities μ Sigma h x₀) ∧
      projectedSNR pi μ Sigma (illExampleDir 0) < projectedSNR pi μ Sigma (illExampleDir 1) ∧
      projectedSNR pi μ Sigma (illExampleDir 1) < projectedSNR pi μ Sigma (illExampleDir 2) ∧
      oneDimBayesOER ⟪illExampleDir 2, μ 0⟫ ⟪illExampleDir 2, μ 1⟫
        ⟪illExampleDir 2, (Sigma 0).toEuclideanLin (illExampleDir 2)⟫
        ⟪illExampleDir 2, (Sigma 1).toEuclideanLin (illExampleDir 2)⟫ <
      oneDimBayesOER ⟪illExampleDir 1, μ 0⟫ ⟪illExampleDir 1, μ 1⟫
        ⟪illExampleDir 1, (Sigma 0).toEuclideanLin (illExampleDir 1)⟫
        ⟪illExampleDir 1, (Sigma 1).toEuclideanLin (illExampleDir 1)⟫ ∧
      projectedF pi μ Sigma (illExampleDir 2) =
        (1 / 4 : ℝ) * (projectedSNR pi μ Sigma (illExampleDir 2)) ^ 2 := by
  refine ⟨fun _ ↦ 1 / 2, ![illExampleMean1 1 2, illExampleMean2], fun _ ↦ illExampleCov, ?_⟩
  have hpi : ∀ h : Fin 2, 0 < (1 / 2 : ℝ) := fun _ ↦ by norm_num
  have hpi_sum : ∑ _ : Fin 2, (1 / 2 : ℝ) = 1 := by simp
  have hSigma : ∀ _ : Fin 2, illExampleCov.PosDef := fun _ ↦ illExampleCov_posDef
  have hUnique : ∀ h : Fin 2, ∃ x₀ : EuclideanSpace ℝ (Fin 3),
      ∀ k : Fin 2, k ≠ h →
        (1 / 2 : ℝ) * normalPopDensities ![illExampleMean1 1 2, illExampleMean2]
          (fun _ ↦ illExampleCov) k x₀ <
        (1 / 2 : ℝ) * normalPopDensities ![illExampleMean1 1 2, illExampleMean2]
          (fun _ ↦ illExampleCov) h x₀ := by
    intro h
    fin_cases h
    · refine ⟨illExampleMean1 1 2, fun k hk ↦ ?_⟩
      fin_cases k
      · exact absurd rfl hk
      · apply mul_lt_mul_of_pos_left _ (by norm_num)
        rw [normalPopDensities_apply, normalPopDensities_apply,
          TauCeti.Probability.multivariateGaussianPDFReal_def,
          TauCeti.Probability.multivariateGaussianPDFReal_def]
        dsimp only
        refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
          (mul_pos (by positivity) (Real.rpow_pos_of_pos illExampleCov_posDef.det_pos _))
        have hself : ⟪illExampleMean1 1 2 - illExampleMean1 1 2,
            illExampleCov⁻¹.toEuclideanLin (illExampleMean1 1 2 - illExampleMean1 1 2)⟫ = 0 := by
          simp
        have hpos_quad : 0 < ⟪illExampleMean1 1 2 - illExampleMean2,
            illExampleCov⁻¹.toEuclideanLin (illExampleMean1 1 2 - illExampleMean2)⟫ := by
          have hne : illExampleMean1 1 2 - illExampleMean2 ≠ 0 := by
            intro h0
            have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 2) h0
            simp [illExampleMean1_def, illExampleMean2_def] at h2
          have hv_lp : (illExampleMean1 1 2 - illExampleMean2).ofLp ≠ 0 :=
            fun h0 ↦ hne (WithLp.ofLp_injective _ h0)
          have hp := illExampleCov_posDef.inv.re_dotProduct_pos hv_lp
          simpa only [PiLp.inner_apply, ofLp_toEuclideanLin_gw, PiLp.sub_apply,
            RCLike.inner_apply, conj_trivial, RCLike.re_to_real, star_trivial,
            Matrix.mulVec, dotProduct, mul_comm] using hp
        change -⟪illExampleMean1 1 2 - illExampleMean2,
              illExampleCov⁻¹.toEuclideanLin (illExampleMean1 1 2 - illExampleMean2)⟫ / 2 <
            -⟪illExampleMean1 1 2 - illExampleMean1 1 2,
              illExampleCov⁻¹.toEuclideanLin (illExampleMean1 1 2 - illExampleMean1 1 2)⟫ / 2
        linarith
    · refine ⟨illExampleMean2, fun k hk ↦ ?_⟩
      fin_cases k
      · apply mul_lt_mul_of_pos_left _ (by norm_num)
        rw [normalPopDensities_apply, normalPopDensities_apply,
          TauCeti.Probability.multivariateGaussianPDFReal_def,
          TauCeti.Probability.multivariateGaussianPDFReal_def]
        dsimp only
        refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
          (mul_pos (by positivity) (Real.rpow_pos_of_pos illExampleCov_posDef.det_pos _))
        have hself : ⟪illExampleMean2 - illExampleMean2,
            illExampleCov⁻¹.toEuclideanLin (illExampleMean2 - illExampleMean2)⟫ = 0 := by
          simp
        have hpos_quad : 0 < ⟪illExampleMean2 - illExampleMean1 1 2,
            illExampleCov⁻¹.toEuclideanLin (illExampleMean2 - illExampleMean1 1 2)⟫ := by
          have hne : illExampleMean2 - illExampleMean1 1 2 ≠ 0 := by
            intro h0
            have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 2) h0
            simp [illExampleMean1_def, illExampleMean2_def] at h2
          have hv_lp : (illExampleMean2 - illExampleMean1 1 2).ofLp ≠ 0 :=
            fun h0 ↦ hne (WithLp.ofLp_injective _ h0)
          have hp := illExampleCov_posDef.inv.re_dotProduct_pos hv_lp
          simpa only [PiLp.inner_apply, ofLp_toEuclideanLin_gw, PiLp.sub_apply,
            RCLike.inner_apply, conj_trivial, RCLike.re_to_real, star_trivial,
            Matrix.mulVec, dotProduct, mul_comm] using hp
        change -⟪illExampleMean2 - illExampleMean1 1 2,
              illExampleCov⁻¹.toEuclideanLin (illExampleMean2 - illExampleMean1 1 2)⟫ / 2 <
            -⟪illExampleMean2 - illExampleMean2,
              illExampleCov⁻¹.toEuclideanLin (illExampleMean2 - illExampleMean2)⟫ / 2
        linarith
      · exact absurd rfl hk
  have hord := illExample_strict_order (eps := 1) (alpha := 2) (by norm_num)
    (by
      rw [abs_of_pos zero_lt_one, abs_of_pos zero_lt_two]
      have h1 : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
      linarith)
  have hbayes := (projectedSNR_gt_iff_oneDimBayesOER_lt_of_eq_cov
    (pi := fun _ ↦ 1 / 2) rfl rfl ![illExampleMean1 1 2, illExampleMean2]
    illExampleCov_posDef rfl
    (vⱼ := illExampleDir 2) (vₗ := illExampleDir 1)
    ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero 2)
    ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero 1)).mp hord.2
  have hF := projectedF_eq_mul_sq_projectedSNR
    (pi := fun _ ↦ 1 / 2) (by norm_num) ![illExampleMean1 1 2, illExampleMean2]
    (Sigma := fun _ ↦ illExampleCov) (v := illExampleDir 2)
    (by
      have hp : 0 < ⟪illExampleDir 2, illExampleCov.toEuclideanLin (illExampleDir 2)⟫ :=
        posDef_quadForm_pos_gw illExampleCov_posDef
          ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero 2)
      linarith)
  refine ⟨hpi, hpi_sum, hSigma, hUnique, hord.1, hord.2, hbayes, ?_⟩
  linarith

/-- Concrete non-degenerate heteroscedastic intended-domain witness in $\mathbb{R}^3$ ($p = 3$,
$H = 2$, $\pi_0 = \pi_1 = 1/2$, $\boldsymbol{\mu}_0 = \mathbf{0}$,
$\boldsymbol{\mu}_1 = (1, 2, 0)^\top$, $\boldsymbol{\Sigma}_0 = \mathrm{diag}(1, 1, 2)$,
$\boldsymbol{\Sigma}_1 = \mathrm{diag}(2, 2, 3)$, $\mathbf{v}_0 = \mathbf{e}_0$,
$\mathbf{v}_1 = \mathbf{e}_1$) jointly instantiating Lemma 1, Lemma 3, Theorem 1, Theorem 2 Part 2
(equal projected variances $\mathbf{v}_0^\top \boldsymbol{\Sigma}_h \mathbf{v}_0 =
\mathbf{v}_1^\top \boldsymbol{\Sigma}_h \mathbf{v}_1$ across both populations), Corollary 1,
and Theorem 4 Part 2. -/
theorem exists_intended_domain_heteroscedastic_sdr_witness :
    ∃ (pi : Fin 2 → ℝ) (μ : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (Sigma : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (v₀ v₁ : EuclideanSpace ℝ (Fin 3)),
      pi 0 = 1 / 2 ∧ pi 1 = 1 / 2 ∧
      (∀ h, 0 < pi h) ∧ (∑ h : Fin 2, pi h = 1) ∧
      (∀ h, (Sigma h).PosDef) ∧ Sigma 0 ≠ Sigma 1 ∧ v₀ ≠ 0 ∧ v₁ ≠ 0 ∧ v₀ ≠ v₁ ∧
      ⟪v₀, (Sigma 0).toEuclideanLin v₀⟫ = ⟪v₁, (Sigma 0).toEuclideanLin v₁⟫ ∧
      ⟪v₀, (Sigma 1).toEuclideanLin v₀⟫ = ⟪v₁, (Sigma 1).toEuclideanLin v₁⟫ ∧
      (∀ h : Fin 2, ∃ x₀ : EuclideanSpace ℝ (Fin 3),
        ∀ k : Fin 2, k ≠ h →
          pi k * normalPopDensities μ Sigma k x₀ < pi h * normalPopDensities μ Sigma h x₀) ∧
      centralDiscriminantSubspace pi (normalPopDensities μ Sigma) =
        qdaLinearSubspace μ Sigma ⊔ qdaQuadSubspace Sigma ∧
      centralDiscriminantSubspace pi (normalPopDensities μ Sigma) =
        ldaSubspace (pooledCov pi Sigma) μ ⊔ qdaQuadSubspace Sigma ∧
      projectedSNR pi μ Sigma v₀ < projectedSNR pi μ Sigma v₁ ∧
      oneDimBayesOER ⟪v₁, μ 0⟫ ⟪v₁, μ 1⟫ ⟪v₁, (Sigma 0).toEuclideanLin v₁⟫
          ⟪v₁, (Sigma 1).toEuclideanLin v₁⟫ <
        oneDimBayesOER ⟪v₀, μ 0⟫ ⟪v₀, μ 1⟫ ⟪v₀, (Sigma 0).toEuclideanLin v₀⟫
          ⟪v₀, (Sigma 1).toEuclideanLin v₀⟫ ∧
      projectedF pi μ Sigma v₁ = (1 / 4 : ℝ) * (projectedSNR pi μ Sigma v₁) ^ 2 ∧
      projectedSNR pi μ Sigma v₁ ≠ 0 ∧
      ¬ (∀ u ∈ centralDiscriminantSubspace pi (normalPopDensities μ Sigma),
          ⟪(pooledCov pi Sigma).toEuclideanLin v₁, u⟫ = 0) ∧
      projectedF pi μ Sigma v₁ ≠ 0 ∧
      ¬ (∀ u ∈ centralDiscriminantSubspace pi (normalPopDensities μ Sigma),
          ⟪(pooledCov pi Sigma).toEuclideanLin v₁, u⟫ = 0) := by
  let pi : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let μ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, WithLp.toLp 2 ![1, 2, 0]]
  let Sigma : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
    ![Matrix.diagonal ![1, 1, 2], Matrix.diagonal ![2, 2, 3]]
  let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let v₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 1
  refine ⟨pi, μ, Sigma, v₀, v₁, ?_⟩
  have hpi0 : pi 0 = 1 / 2 := rfl
  have hpi1 : pi 1 = 1 / 2 := rfl
  have hpi : ∀ h : Fin 2, 0 < pi h := fun _ ↦ by norm_num [pi]
  have hpi_sum : ∑ h : Fin 2, pi h = 1 := by simp [pi]
  have hSigma : ∀ h : Fin 2, (Sigma h).PosDef := by
    intro h
    fin_cases h <;> dsimp [Sigma] <;> rw [Matrix.posDef_diagonal_iff] <;> intro i <;>
      fin_cases i <;> norm_num
  have hSigma_ne : Sigma 0 ≠ Sigma 1 := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) heq
    simp [Sigma] at h00
  have hv₀_ne : v₀ ≠ 0 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero 0
  have hv₁_ne : v₁ ≠ 0 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero 1
  have hv_ne : v₀ ≠ v₁ := by
    intro heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) heq
    simp [v₀, v₁] at h0
  have hv₀_var0 : ⟪v₀, (Sigma 0).toEuclideanLin v₀⟫ = 1 := by
    simp [v₀, Sigma, PiLp.inner_apply, ofLp_toEuclideanLin_gw]
  have hv₁_var0 : ⟪v₁, (Sigma 0).toEuclideanLin v₁⟫ = 1 := by
    simp [v₁, Sigma, PiLp.inner_apply, ofLp_toEuclideanLin_gw]
  have hv₀_var1 : ⟪v₀, (Sigma 1).toEuclideanLin v₀⟫ = 2 := by
    simp [v₀, Sigma, PiLp.inner_apply, ofLp_toEuclideanLin_gw]
  have hv₁_var1 : ⟪v₁, (Sigma 1).toEuclideanLin v₁⟫ = 2 := by
    simp [v₁, Sigma, PiLp.inner_apply, ofLp_toEuclideanLin_gw]
  have hvar0 : ⟪v₀, (Sigma 0).toEuclideanLin v₀⟫ = ⟪v₁, (Sigma 0).toEuclideanLin v₁⟫ := by
    rw [hv₀_var0, hv₁_var0]
  have hvar1 : ⟪v₀, (Sigma 1).toEuclideanLin v₀⟫ = ⟪v₁, (Sigma 1).toEuclideanLin v₁⟫ := by
    rw [hv₀_var1, hv₁_var1]
  have hdet0 : (Sigma 0).det = 2 := by
    simp [Sigma, Matrix.det_diagonal, Fin.prod_univ_three]
  have hdet1 : (Sigma 1).det = 12 := by
    simp [Sigma, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  have hinv0 : (Sigma 0)⁻¹ = Matrix.diagonal ![1, 1, 1 / 2] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Sigma, Matrix.mul_apply, Fin.sum_univ_three]
  have hinv1 : (Sigma 1)⁻¹ = Matrix.diagonal ![1 / 2, 1 / 2, 1 / 3] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Sigma, Matrix.mul_apply, Fin.sum_univ_three]
  have hUnique : ∀ h : Fin 2, ∃ x₀ : EuclideanSpace ℝ (Fin 3),
      ∀ k : Fin 2, k ≠ h →
        pi k * normalPopDensities μ Sigma k x₀ < pi h * normalPopDensities μ Sigma h x₀ := by
    have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦ by fin_cases z <;> simp
    intro h
    rcases hfin2 h with rfl | rfl
    · refine ⟨μ 0, fun k hk ↦ ?_⟩
      rcases hfin2 k with rfl | rfl
      · exact absurd rfl hk
      · refine mul_lt_mul_of_pos_left ?_ (by norm_num)
        rw [normalPopDensities_apply, normalPopDensities_apply,
          TauCeti.Probability.multivariateGaussianPDFReal_def,
          TauCeti.Probability.multivariateGaussianPDFReal_def]
        dsimp only
        rw [mul_assoc, mul_assoc]
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        rw [hdet0, hdet1, sub_self, map_zero, inner_zero_left, neg_zero, zero_div, Real.exp_zero,
          mul_one]
        have hquad1 :
            ⟪μ 0 - μ 1, (Sigma 1)⁻¹.toEuclideanLin (μ 0 - μ 1)⟫ = 5 / 2 := by
          simp [μ, hinv1, PiLp.inner_apply, Fin.sum_univ_three, Matrix.mulVec_diagonal]
          norm_num
        rw [hquad1]
        have hexp_lt : Real.exp (-(5 / 2 : ℝ) / 2) < 1 :=
          Real.exp_lt_one_iff.mpr (by norm_num)
        have hrpow_lt : (12 : ℝ) ^ (-(1 : ℝ) / 2) < (2 : ℝ) ^ (-(1 : ℝ) / 2) :=
          Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num)
        have hrpow_pos : 0 < (12 : ℝ) ^ (-(1 : ℝ) / 2) := by positivity
        calc (12 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-(5 / 2 : ℝ) / 2)
          _ < (12 : ℝ) ^ (-(1 : ℝ) / 2) * 1 := mul_lt_mul_of_pos_left hexp_lt hrpow_pos
          _ = (12 : ℝ) ^ (-(1 : ℝ) / 2) := mul_one _
          _ < (2 : ℝ) ^ (-(1 : ℝ) / 2) := hrpow_lt
    · refine ⟨μ 1, fun k hk ↦ ?_⟩
      rcases hfin2 k with rfl | rfl
      · refine mul_lt_mul_of_pos_left ?_ (by norm_num)
        rw [normalPopDensities_apply, normalPopDensities_apply,
          TauCeti.Probability.multivariateGaussianPDFReal_def,
          TauCeti.Probability.multivariateGaussianPDFReal_def]
        dsimp only
        rw [mul_assoc, mul_assoc]
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        rw [hdet0, hdet1, sub_self, map_zero, inner_zero_left, neg_zero, zero_div, Real.exp_zero,
          mul_one]
        have hquad0 : ⟪μ 1 - μ 0, (Sigma 0)⁻¹.toEuclideanLin (μ 1 - μ 0)⟫ = 5 := by
          simp [μ, hinv0, PiLp.inner_apply, Fin.sum_univ_three, Matrix.mulVec_diagonal]
          norm_num
        rw [hquad0]
        refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        have hsq_lhs :
            ((2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-(5 : ℝ) / 2)) ^ 2 =
              (1 / 2 : ℝ) * (Real.exp 5)⁻¹ := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.exp_nat_mul]
          norm_num [Real.rpow_neg_one, Real.exp_neg]
        have hsq_rhs : ((12 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = 1 / 12 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
          norm_num [Real.rpow_neg_one]
        rw [hsq_lhs, hsq_rhs]
        have hexp5 : (6 : ℝ) < Real.exp 5 := by
          linarith [Real.add_one_lt_exp (by norm_num : (5 : ℝ) ≠ 0)]
        have hexp5_inv : (Real.exp 5)⁻¹ < 1 / 6 := by
          rw [inv_eq_one_div]
          exact div_lt_div_of_pos_left zero_lt_one (by norm_num) hexp5
        linarith
      · exact absurd rfl hk
  have hCDS_L1 :
      centralDiscriminantSubspace pi (normalPopDensities μ Sigma) =
        qdaLinearSubspace μ Sigma ⊔ qdaQuadSubspace Sigma :=
    qda_centralDiscriminantSubspace_eq hpi hSigma hUnique
  have hCDS_L13 :
      centralDiscriminantSubspace pi (normalPopDensities μ Sigma) =
        ldaSubspace (pooledCov pi Sigma) μ ⊔ qdaQuadSubspace Sigma :=
    qda_centralDiscriminantSubspace_eq_lda_sup_quad hpi hpi_sum hSigma hUnique
  have hSNR_v0 : projectedSNR pi μ Sigma v₀ = 1 / Real.sqrt (3 / 2) := by
    have hm : |⟪v₀, μ 1 - μ 0⟫| = 1 := by
      simp [v₀, μ, PiLp.inner_apply]
    rw [projectedSNR_def, hm, hv₀_var0, hv₀_var1]
    norm_num [pi]
  have hSNR_v1 : projectedSNR pi μ Sigma v₁ = 2 / Real.sqrt (3 / 2) := by
    have hm : |⟪v₁, μ 1 - μ 0⟫| = 2 := by
      simp [v₁, μ, PiLp.inner_apply]
    rw [projectedSNR_def, hm, hv₁_var0, hv₁_var1]
    norm_num [pi]
  have hSNR_lt : projectedSNR pi μ Sigma v₀ < projectedSNR pi μ Sigma v₁ := by
    rw [hSNR_v0, hSNR_v1]
    exact div_lt_div_of_pos_right (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hBayes_lt :
      oneDimBayesOER ⟪v₁, μ 0⟫ ⟪v₁, μ 1⟫ ⟪v₁, (Sigma 0).toEuclideanLin v₁⟫
          ⟪v₁, (Sigma 1).toEuclideanLin v₁⟫ <
        oneDimBayesOER ⟪v₀, μ 0⟫ ⟪v₀, μ 1⟫ ⟪v₀, (Sigma 0).toEuclideanLin v₀⟫
          ⟪v₀, (Sigma 1).toEuclideanLin v₀⟫ :=
    (projectedSNR_gt_iff_oneDimBayesOER_lt_of_eq_proj_var
      hpi0 hpi1 μ hSigma hv₁_ne hv₀_ne hvar0.symm hvar1.symm).mp hSNR_lt
  have hF_eq : projectedF pi μ Sigma v₁ = (1 / 4 : ℝ) * (projectedSNR pi μ Sigma v₁) ^ 2 := by
    have hF := projectedF_eq_mul_sq_projectedSNR (pi := pi) (by norm_num [pi]) μ
      (Sigma := Sigma) (v := v₁) (by rw [hv₁_var0, hv₁_var1]; norm_num [pi])
    rw [hF]
    norm_num [pi]
  have hSNR_ne : projectedSNR pi μ Sigma v₁ ≠ 0 := by
    rw [hSNR_v1]
    positivity
  have hSNR_not_ortho := projectedSNR_ne_zero_not_ortho_cds hpi hpi_sum hSigma hUnique hSNR_ne
  have hF_ne : projectedF pi μ Sigma v₁ ≠ 0 := by
    rw [hF_eq]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hSNR_ne)
  have hF_not_ortho := projectedF_ne_zero_not_ortho_cds hpi hpi_sum hSigma hUnique hF_ne
  exact ⟨hpi0, hpi1, hpi, hpi_sum, hSigma, hSigma_ne, hv₀_ne, hv₁_ne, hv_ne, hvar0, hvar1,
    hUnique, hCDS_L1, hCDS_L13, hSNR_lt, hBayes_lt, hF_eq, hSNR_ne, hSNR_not_ortho, hF_ne,
    hF_not_ortho⟩

end NonVacuityWitness

end Papers.arxiv_2510_27593
