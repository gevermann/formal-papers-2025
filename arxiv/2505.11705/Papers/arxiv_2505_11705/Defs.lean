module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elías Moreno, J. J. Serrano-Pérez, F.
   Torres-Ruiz, "Consistency of Bayes factors for linear models", arXiv:2505.11705 (v1),
   https://arxiv.org/abs/2505.11705, DOI: https://doi.org/10.1007/s13398-024-01685-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine

import PaperLib.Statistics.LinearModel.GaussianProjection

/-!
# Linear-Model Bayes Factors, $g$-Prior Mixtures, and Consistency Foundations

Foundational linear-algebraic, probabilistic, and analytic definitions and bridge APIs (proved
under standard Lean axioms) for `arXiv:2505.11705v1`, comparing a full-rank normal linear
regression model $M_p$ against the intercept-only null model $M_0$ via intrinsic priors and
mixtures of Zellner's $g$-prior.

## Main declarations

- **Subspaces, projectors, residual ratio, and Gaussian sampling laws**:
  `onesVec`, `interceptSubspace`, `designSubspace`, `hatMatrix`, `interceptProjMatrix`,
  `residualRatioStat`, `linearModelLaw`, `nullModelLaw`, orthogonal-projection quadratic-form
  identities, residual-ratio bounds, and measurability.
- **Zellner $g$-priors and all nine Bayes factors**:
  `gPriorKernel`, `gPriorZS`, `gPriorLiangUnscaled`, `gPriorLiang`, `gPriorCG`, `gPriorBayarri`,
  `gPriorRobust`, `bayesFactorIP`, `bayesFactorIPH`, `bayesFactorZS`, `bayesFactorFS`,
  `bayesFactorLiangUnscaled`, `bayesFactorLiang`, `bayesFactorCG`, `bayesFactorBayarri`,
  `bayesFactorRobust`, `intervalIntegrable_bayesFactorIP`, normalizations, and measurability.
- **Pseudo-distances, asymptotic formulas, consistency, and inconsistency regions**:
  `paperPseudoDistance`, `noncentralityPseudoDistance`, `liangLowerBoundFormula`,
  `bayarriApproxFormula`, `posteriorProbNull`, `TendstoInProbToInfty`, `IsConsistentUnderNull`,
  `IsConsistentUnderAlt`, `paperInconsistencySetIP`, `paperInconsistencySetIPH`,
  `paperInconsistencySetZS`, `paperInconsistencySetBayarri`, `boundaryIP`, `boundaryIPH`,
  `paperBoundaryZS`, `trueBoundaryBayarri`, `laplaceExpZS`, `trueBoundaryZS`,
  `inconsistencySetIP`, `inconsistencySetIPH`, `trueInconsistencySetZS`,
  `trueInconsistencySetBayarri`.

## Source correspondence

From `Consistency_of_Bayes_factors_for_linear_models.tex`
(`arXiv:2505.11705v1`): Section 2 (`\label{mod}`), Section 3 (`\label{priorsBF}`, `\label{IPBF}`,
`\label{ZSBF}`, `\label{LBF}`, `\label{CGBF}`, `\label{BBF}`, `\label{RBF}`), Section 4
(`\label{AdistrBp0}`, `\label{LBnLarge}`, `\label{asymptoticLRM0b0}`, `\label{asymptoticb1}`),
Section 5 (`\label{pprob}`), and Section 6 (`\label{conc}`).

## Formalization notes

Both literal source expressions (`paperPseudoDistance`, `paperInconsistencySet*`,
`paperBoundaryZS`) and repaired mathematical quantities (`noncentralityPseudoDistance`,
`inconsistencySet*`, `trueBoundaryZS`, `trueBoundaryBayarri`, `trueInconsistencySet*`) are
formalized; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2505_11705

/-! ### Section 2 & 3: Subspaces, Projectors, OLS Bridges, and Sampling Laws -/

section ExplicitIndexDefs

/-- The all-ones vector $\mathbf{1}_\iota \in \mathbb{R}^\iota$ in Euclidean $L^2$ space. -/
def onesVec (ι : Type*) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))
lemma onesVec_def (ι : Type*) : onesVec ι = WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)) := by rfl
@[simp, grind =] lemma onesVec_apply (ι : Type*) (i : ι) : onesVec ι i = 1 := by rfl

/-- The squared Euclidean norm of `onesVec ι` equals `Fintype.card ι`. -/
theorem norm_sq_onesVec (ι : Type*) [Fintype ι] : ‖onesVec ι‖ ^ 2 = Fintype.card ι := by
  rw [EuclideanSpace.norm_sq_eq]; simp

/-- On a nonempty index type, `onesVec ι` is nonzero. -/
theorem onesVec_ne_zero {ι : Type*} [Nonempty ι] : onesVec ι ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro h
  have hi : onesVec ι i = (0 : EuclideanSpace ℝ ι) i := congrArg (fun v ↦ v i) h
  simp at hi

/-- One-dimensional intercept subspace $\mathrm{span}(\mathbf{1}_\iota)$. -/
def interceptSubspace (ι : Type*) : Submodule ℝ (EuclideanSpace ℝ ι) := ℝ ∙ onesVec ι
lemma interceptSubspace_def (ι : Type*) : interceptSubspace ι = ℝ ∙ onesVec ι := by rfl

@[simp, grind =] lemma mem_interceptSubspace_iff {ι : Type*} (y : EuclideanSpace ℝ ι) :
    y ∈ interceptSubspace ι ↔ ∃ c : ℝ, c • onesVec ι = y := by
  exact Submodule.mem_span_singleton

/-- On a nonempty index type, `interceptSubspace ι` has dimension `1`. -/
theorem finrank_interceptSubspace {ι : Type*} [Nonempty ι] :
    Module.finrank ℝ ↥(interceptSubspace ι) = 1 := by
  exact finrank_span_singleton onesVec_ne_zero

/-- Equal-weights rank-one intercept projection matrix
$\frac{1}{|\iota|} \mathbf{1}_\iota \mathbf{1}_\iota^{\mathsf{T}}$. -/
def interceptProjMatrix (ι : Type*) [Fintype ι] : Matrix ι ι ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ : ι ↦ (1 : ℝ))
lemma interceptProjMatrix_def (ι : Type*) [Fintype ι] :
    interceptProjMatrix ι = (Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) := by rfl

/-- Intercept-only null Gaussian law $M_0 : \mathcal{N}_\iota(\alpha_0 \mathbf{1}_\iota,
\sigma_0^2 I_\iota)$. -/
def nullModelLaw (ι : Type*) [Fintype ι] [DecidableEq ι] (α₀ σ₀ : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (α₀ • onesVec ι) (σ₀ ^ 2 • (1 : Matrix ι ι ℝ))
lemma nullModelLaw_def (ι : Type*) [Fintype ι] [DecidableEq ι] (α₀ σ₀ : ℝ) :
    nullModelLaw ι α₀ σ₀ =
      multivariateGaussian (α₀ • onesVec ι) (σ₀ ^ 2 • (1 : Matrix ι ι ℝ)) := by rfl

end ExplicitIndexDefs

section DesignSubspaceNoFintypeIota

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Column-space submodule $\mathrm{range}(X) \subseteq \mathbb{R}^\iota$ of `X : Matrix ι κ ℝ`. -/
def designSubspace (X : Matrix ι κ ℝ) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  LinearMap.range X.toEuclideanLin
lemma designSubspace_def (X : Matrix ι κ ℝ) :
    designSubspace X = LinearMap.range X.toEuclideanLin := by rfl
@[simp, grind =] lemma mem_designSubspace_iff (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) :
    y ∈ designSubspace X ↔ ∃ u : EuclideanSpace ℝ κ, X.toEuclideanLin u = y := by
  exact LinearMap.mem_range

/-- If `X` has a column identically equal to `1`, then `onesVec ι ∈ designSubspace X`. -/
theorem onesVec_mem_designSubspace_of_intercept_col {X : Matrix ι κ ℝ}
    (hcol : ∃ j₀ : κ, ∀ i : ι, X i j₀ = 1) : onesVec ι ∈ designSubspace X := by
  obtain ⟨j₀, hj₀⟩ := hcol
  rw [mem_designSubspace_iff]
  refine ⟨EuclideanSpace.single j₀ 1, WithLp.ofLp_injective 2 ?_⟩
  ext i
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, PiLp.ofLp_single]
  simp [Pi.single_apply, hj₀ i]

/-- Under full column rank (`Function.Injective X.mulVec`), `designSubspace X` has dimension
`Fintype.card κ`. -/
theorem finrank_designSubspace {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) :
    Module.finrank ℝ ↥(designSubspace X) = Fintype.card κ := by
  have hinj : Function.Injective X.toEuclideanLin := fun u v huv ↦ by
    have hmul : X *ᵥ u.ofLp = X *ᵥ v.ofLp := by
      simpa only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply] using congrArg WithLp.ofLp huv
    exact WithLp.ofLp_injective 2 (hX hmul)
  rw [designSubspace_def, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace]

/-- If `Nonempty ι` and `onesVec ι ∈ designSubspace X`, then `1 ≤ Fintype.card κ`. -/
theorem one_le_card_of_onesVec_mem_designSubspace [Nonempty ι] {X : Matrix ι κ ℝ}
    (h1 : onesVec ι ∈ designSubspace X) : 1 ≤ Fintype.card κ := by
  by_contra hlt
  have hempty : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by omega)
  obtain ⟨u, hu⟩ := (mem_designSubspace_iff X (onesVec ι)).mp h1
  rw [Subsingleton.elim u 0, map_zero] at hu
  exact onesVec_ne_zero hu.symm

/-- Membership `onesVec ι ∈ designSubspace X` yields `interceptSubspace ι ≤ designSubspace X`. -/
theorem interceptSubspace_le_designSubspace {X : Matrix ι κ ℝ}
    (h1 : onesVec ι ∈ designSubspace X) : interceptSubspace ι ≤ designSubspace X := by
  rwa [interceptSubspace_def, Submodule.span_singleton_le_iff_mem]

end DesignSubspaceNoFintypeIota

section SubspacesAndProjectors

variable {ι κ : Type*} [Fintype ι]

@[simp, grind =] lemma interceptProjMatrix_apply (i j : ι) :
    interceptProjMatrix ι i j = (Fintype.card ι : ℝ)⁻¹ := by simp [interceptProjMatrix_def]
@[simp, grind =] lemma interceptProjMatrix_transpose :
    (interceptProjMatrix ι)ᵀ = interceptProjMatrix ι := by ext i j; simp

private lemma inner_starProjection_eq_norm_sq (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (y : EuclideanSpace ℝ ι) : ⟪y, W.starProjection y⟫ = ‖W.starProjection y‖ ^ 2 := by
  have h := W.re_inner_starProjection_eq_normSq y
  simp only [RCLike.re_to_real, Submodule.starProjection_apply] at h
  rw [real_inner_comm] at h
  simpa only [Submodule.starProjection_apply, Submodule.norm_coe] using h

private lemma toEuclideanLin_one [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).toEuclideanLin = LinearMap.id := by
  ext y i
  have h := congrFun (Matrix.ofLp_toLpLin 2 2 (1 : Matrix ι ι ℝ) y) i
  simp at h ⊢

/-- On a nonempty index type, `interceptProjMatrix ι` acts as the orthogonal projector onto
`interceptSubspace ι`. -/
theorem toEuclideanLin_interceptProjMatrix_apply [DecidableEq ι] [Nonempty ι]
    (y : EuclideanSpace ℝ ι) :
    (interceptProjMatrix ι).toEuclideanLin y = (interceptSubspace ι).starProjection y := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set m : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, y j
  have hact : (interceptProjMatrix ι).toEuclideanLin y = m • onesVec ι := by
    apply WithLp.ofLp_injective 2; ext i
    rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    simp [m, Finset.mul_sum]
  refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
  · rw [mem_interceptSubspace_iff]; exact ⟨m, hact.symm⟩
  · rw [Submodule.mem_orthogonal]
    intro z hz
    obtain ⟨c, rfl⟩ := (mem_interceptSubspace_iff z).mp hz
    rw [hact, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, onesVec_apply,
      smul_eq_mul, mul_one, mul_comm _ c, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcancel : (Fintype.card ι : ℝ) * m = ∑ j : ι, y j := by
      dsimp [m]; rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
    rw [hcancel, sub_self, mul_zero]

/-- On a nonempty index type, `⟪y, (1 - interceptProjMatrix ι).toEuclideanLin y⟫` equals
`‖(interceptSubspace ι)ᗮ.starProjection y‖ ^ 2`. -/
theorem inner_one_sub_interceptProjMatrix_eq_norm_sq [DecidableEq ι] [Nonempty ι]
    (y : EuclideanSpace ℝ ι) :
    ⟪y, (1 - interceptProjMatrix ι).toEuclideanLin y⟫ =
      ‖(interceptSubspace ι)ᗮ.starProjection y‖ ^ 2 := by
  have hlin : (1 - interceptProjMatrix ι).toEuclideanLin y =
      (interceptSubspace ι)ᗮ.starProjection y := by
    rw [map_sub, toEuclideanLin_one, LinearMap.sub_apply, LinearMap.id_apply,
      toEuclideanLin_interceptProjMatrix_apply, ← Submodule.starProjection_orthogonal_val]
  rw [hlin, inner_starProjection_eq_norm_sq]

section HatAndProjections

variable [Fintype κ] [DecidableEq κ]

/-- Ordinary least-squares hat matrix $H = X (X^{\mathsf{T}} X)^{-1} X^{\mathsf{T}}$. -/
def hatMatrix (X : Matrix ι κ ℝ) : Matrix ι ι ℝ := X * (gramMatrix X)⁻¹ * Xᵀ
lemma hatMatrix_def (X : Matrix ι κ ℝ) : hatMatrix X = X * (gramMatrix X)⁻¹ * Xᵀ := by rfl

@[simp, grind =] lemma hatMatrix_transpose (X : Matrix ι κ ℝ) : (hatMatrix X)ᵀ = hatMatrix X := by
  rw [hatMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, gramMatrix_transpose, Matrix.mul_assoc]

private lemma hatMatrix_mulVec_eq (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    hatMatrix X *ᵥ y = X *ᵥ multipleOlsEstimate X y := by
  rw [hatMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← multipleOlsEstimate_def]

/-- Under full column rank, `(designSubspace X)ᗮ` has dimension
`Fintype.card ι - Fintype.card κ`. -/
theorem finrank_designSubspace_orthogonal {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) :
    Module.finrank ℝ ↥((designSubspace X)ᗮ) = Fintype.card ι - Fintype.card κ := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (designSubspace X)
  rw [finrank_designSubspace hX, finrank_euclideanSpace] at hsum; omega

/-- Under `[Nonempty ι]`, full column rank, and `onesVec ι ∈ designSubspace X`,
`designSubspace X ⊓ (interceptSubspace ι)ᗮ` has dimension `Fintype.card κ - 1`. -/
theorem finrank_designSubspace_inf_interceptSubspace_orthogonal [Nonempty ι] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X) :
    Module.finrank ℝ ↥(designSubspace X ⊓ (interceptSubspace ι)ᗮ) = Fintype.card κ - 1 := by
  have hle := interceptSubspace_le_designSubspace h1
  have hsup : interceptSubspace ι ⊔ (designSubspace X ⊓ (interceptSubspace ι)ᗮ) =
      designSubspace X := by
    refine le_antisymm (sup_le hle inf_le_left) fun y hy ↦ ?_
    have hm1 := Submodule.starProjection_apply_mem (interceptSubspace ι) y
    have hm2 : (interceptSubspace ι)ᗮ.starProjection y ∈
        designSubspace X ⊓ (interceptSubspace ι)ᗮ := by
      refine ⟨?_, Submodule.starProjection_apply_mem _ y⟩
      rw [Submodule.starProjection_orthogonal_val]
      exact sub_mem hy (hle hm1)
    rw [← (interceptSubspace ι).starProjection_add_starProjection_orthogonal y]
    exact add_mem (Submodule.mem_sup_left hm1) (Submodule.mem_sup_right hm2)
  have hinf : interceptSubspace ι ⊓ (designSubspace X ⊓ (interceptSubspace ι)ᗮ) = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    have horth : y ∈ interceptSubspace ι ⊓ (interceptSubspace ι)ᗮ := ⟨hy.1, hy.2.2⟩
    rwa [Submodule.inf_orthogonal_eq_bot] at horth
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (interceptSubspace ι)
    (designSubspace X ⊓ (interceptSubspace ι)ᗮ)
  rw [hsup, hinf, finrank_bot, add_zero, finrank_interceptSubspace,
    finrank_designSubspace hX] at hdim
  omega

section WithDecidableIota

variable [DecidableEq ι]

/-- Under full column rank, `hatMatrix X` acts on `EuclideanSpace ℝ ι` as the orthogonal projector
onto `designSubspace X`. -/
theorem toEuclideanLin_hatMatrix_apply {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (y : EuclideanSpace ℝ ι) :
    (hatMatrix X).toEuclideanLin y = (designSubspace X).starProjection y := by
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hfit : (hatMatrix X).toEuclideanLin y =
      X.toEuclideanLin (WithLp.toLp 2 (multipleOlsEstimate X y.ofLp)) := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toLpLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.toLin'_apply,
      WithLp.ofLp_toLp, hatMatrix_mulVec_eq]
  refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
  · rw [mem_designSubspace_iff]
    exact ⟨WithLp.toLp 2 (multipleOlsEstimate X y.ofLp), hfit.symm⟩
  · rw [Submodule.mem_orthogonal]
    intro z hz
    obtain ⟨u, rfl⟩ := (mem_designSubspace_iff X z).mp hz
    have hres : (y - (hatMatrix X).toEuclideanLin y).ofLp = multipleOlsResidual X y.ofLp := by
      ext i
      have hi := congrFun (Matrix.ofLp_toLpLin 2 2 (hatMatrix X) y) i
      simp only [WithLp.ofLp_sub, Pi.sub_apply, multipleOlsResidual_apply,
        Matrix.toLin'_apply] at hi ⊢
      rw [hi, hatMatrix_mulVec_eq]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply, hres, ← Matrix.vecMul_transpose,
      ← Matrix.dotProduct_mulVec, transpose_mulVec_multipleOlsResidual hunit y.ofLp,
      dotProduct_zero]

/-- Residual sum-of-squares ratio statistic
$\mathcal{B}_{p0}(y, X) = \langle y, (I - H) y \rangle /
  \langle y, (I - n^{-1} \mathbf{1}\mathbf{1}^{\mathsf{T}}) y \rangle$. -/
def residualRatioStat (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  ⟪y, (1 - hatMatrix X).toEuclideanLin y⟫ / ⟪y, (1 - interceptProjMatrix ι).toEuclideanLin y⟫
lemma residualRatioStat_def (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) :
    residualRatioStat X y =
      ⟪y, (1 - hatMatrix X).toEuclideanLin y⟫ /
        ⟪y, (1 - interceptProjMatrix ι).toEuclideanLin y⟫ := by rfl

/-- Borel measurability of `residualRatioStat X` on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem measurable_residualRatioStat (X : Matrix ι κ ℝ) : Measurable (residualRatioStat X) := by
  have hc1 := Continuous.inner (𝕜 := ℝ) continuous_id
    (1 - hatMatrix X).toEuclideanLin.continuous_of_finiteDimensional
  have hc2 := Continuous.inner (𝕜 := ℝ) continuous_id
    (1 - interceptProjMatrix ι).toEuclideanLin.continuous_of_finiteDimensional
  rw [funext (residualRatioStat_def X)]
  exact hc1.measurable.div hc2.measurable

/-- Under full column rank, `⟪y, (1 - hatMatrix X).toEuclideanLin y⟫` equals
`‖(designSubspace X)ᗮ.starProjection y‖ ^ 2`. -/
theorem inner_one_sub_hatMatrix_eq_norm_sq {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (y : EuclideanSpace ℝ ι) :
    ⟪y, (1 - hatMatrix X).toEuclideanLin y⟫ = ‖(designSubspace X)ᗮ.starProjection y‖ ^ 2 := by
  have hlin : (1 - hatMatrix X).toEuclideanLin y = (designSubspace X)ᗮ.starProjection y := by
    rw [map_sub, toEuclideanLin_one, LinearMap.sub_apply, LinearMap.id_apply,
      toEuclideanLin_hatMatrix_apply hX, ← Submodule.starProjection_orthogonal_val]
  rw [hlin, inner_starProjection_eq_norm_sq]

/-- Under full column rank, `⟪y, (1 - hatMatrix X).toEuclideanLin y⟫` coincides with the minimized
OLS objective `olsObjective X y.ofLp (multipleOlsEstimate X y.ofLp)`. -/
theorem inner_one_sub_hatMatrix_eq_olsObjective {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (y : EuclideanSpace ℝ ι) :
    ⟪y, (1 - hatMatrix X).toEuclideanLin y⟫ =
      olsObjective X y.ofLp (multipleOlsEstimate X y.ofLp) := by
  rw [inner_one_sub_hatMatrix_eq_norm_sq hX, Submodule.starProjection_orthogonal_val,
    ← toEuclideanLin_hatMatrix_apply hX, EuclideanSpace.norm_sq_eq, olsObjective_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := congrFun (Matrix.ofLp_toLpLin 2 2 (hatMatrix X) y) i
  rw [Real.norm_eq_abs, sq_abs]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.toLin'_apply] at hi ⊢
  rw [hi, hatMatrix_mulVec_eq]

/-- Under full column rank and `onesVec ι ∈ designSubspace X`, the quadratic form of
`hatMatrix X - interceptProjMatrix ι` equals
`‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection y‖ ^ 2`. -/
theorem inner_hatMatrix_sub_interceptProjMatrix_eq_norm_sq {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X)
    (y : EuclideanSpace ℝ ι) :
    ⟪y, (hatMatrix X - interceptProjMatrix ι).toEuclideanLin y⟫ =
      ‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection y‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · simp [Subsingleton.elim y 0]
  · have hsplit := Submodule.starProjection_eq_add_inf_orthogonal
      (interceptSubspace_le_designSubspace h1)
    have hproj : (hatMatrix X - interceptProjMatrix ι).toEuclideanLin y =
        (designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection y := by
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin_hatMatrix_apply hX,
        toEuclideanLin_interceptProjMatrix_apply, hsplit, add_apply, add_sub_cancel_left]
    rw [hproj, inner_starProjection_eq_norm_sq]

/-- Orthogonal-projection norm ratio representation of `residualRatioStat X y`. -/
theorem residualRatioStat_eq_proj_ratio {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X)
    (y : EuclideanSpace ℝ ι) :
    residualRatioStat X y =
      ‖(designSubspace X)ᗮ.starProjection y‖ ^ 2 /
        (‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection y‖ ^ 2 +
          ‖(designSubspace X)ᗮ.starProjection y‖ ^ 2) := by
  have hmat : (1 : Matrix ι ι ℝ) - interceptProjMatrix ι =
      (hatMatrix X - interceptProjMatrix ι) + (1 - hatMatrix X) := by abel
  rw [residualRatioStat_def, inner_one_sub_hatMatrix_eq_norm_sq hX, hmat, map_add,
    LinearMap.add_apply, inner_add_right,
    inner_hatMatrix_sub_interceptProjMatrix_eq_norm_sq hX h1,
    inner_one_sub_hatMatrix_eq_norm_sq hX]

/-- Nonnegativity `0 ≤ residualRatioStat X y` under full column rank and intercept inclusion. -/
theorem residualRatioStat_nonneg {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X)
    (y : EuclideanSpace ℝ ι) : 0 ≤ residualRatioStat X y := by
  rw [residualRatioStat_eq_proj_ratio hX h1]; positivity

/-- Upper bound `residualRatioStat X y ≤ 1` under full column rank and intercept inclusion. -/
theorem residualRatioStat_le_one {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X)
    (y : EuclideanSpace ℝ ι) : residualRatioStat X y ≤ 1 := by
  rw [residualRatioStat_eq_proj_ratio hX h1]
  set a := ‖(designSubspace X)ᗮ.starProjection y‖ ^ 2
  set b := ‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection y‖ ^ 2
  rcases eq_or_ne (b + a) 0 with h0 | hne
  · rw [h0, div_zero]; exact zero_le_one
  · rw [div_le_one (lt_of_le_of_ne (by positivity) hne.symm)]
    linarith [sq_nonneg ‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection y‖]

/-- Strict positivity `0 < residualRatioStat X y` when residual projection is nonzero. -/
theorem residualRatioStat_pos {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X)
    {y : EuclideanSpace ℝ ι} (hy : (designSubspace X)ᗮ.starProjection y ≠ 0) :
    0 < residualRatioStat X y := by
  rw [residualRatioStat_eq_proj_ratio hX h1]
  have ha : 0 < ‖(designSubspace X)ᗮ.starProjection y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  exact div_pos ha
    (by linarith [sq_nonneg ‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection y‖])

/-- Strict upper bound `residualRatioStat X y < 1` when
`(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection y ≠ 0`. -/
theorem residualRatioStat_lt_one {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X)
    {y : EuclideanSpace ℝ ι}
    (hy : (designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection y ≠ 0) :
    residualRatioStat X y < 1 := by
  rw [residualRatioStat_eq_proj_ratio hX h1]
  have hb : 0 < ‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection y‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hy)
  have ha : 0 ≤ ‖(designSubspace X)ᗮ.starProjection y‖ ^ 2 := sq_nonneg _
  rw [div_lt_one (by linarith)]; linarith

end WithDecidableIota

end HatAndProjections

end SubspacesAndProjectors

section SamplingLaws

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Normal linear regression sampling law $M_p : \mathcal{N}_\iota(X \beta, \sigma^2 I_\iota)$. -/
def linearModelLaw [Fintype κ] (X : Matrix ι κ ℝ) (β : κ → ℝ) (σ : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ ^ 2 • (1 : Matrix ι ι ℝ))
lemma linearModelLaw_def [Fintype κ] (X : Matrix ι κ ℝ) (β : κ → ℝ) (σ : ℝ) :
    linearModelLaw X β σ =
      multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ ^ 2 • (1 : Matrix ι ι ℝ)) := by rfl

/-- `linearModelLaw X β σ` is a probability measure for every `X`, `β`, and `σ`. -/
instance instIsProbabilityMeasureLinearModelLaw [Fintype κ]
    (X : Matrix ι κ ℝ) (β : κ → ℝ) (σ : ℝ) : IsProbabilityMeasure (linearModelLaw X β σ) := by
  rw [linearModelLaw_def]; infer_instance

/-- Affine pushforward representation of `linearModelLaw X β σ` from `stdGaussian`. -/
theorem linearModelLaw_eq_map_stdGaussian [Fintype κ]
    (X : Matrix ι κ ℝ) (β : κ → ℝ) (σ : ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ WithLp.toLp 2 (X *ᵥ β) + σ • z) =
      linearModelLaw X β σ := by
  simpa [linearModelLaw_def] using map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι)
    (Matrix.PosSemidef.one (n := ι) (R := ℝ)) (WithLp.toLp 2 (X *ᵥ β)) σ

/-- `nullModelLaw ι α₀ σ₀` is a probability measure for every `α₀` and `σ₀`. -/
instance instIsProbabilityMeasureNullModelLaw (α₀ σ₀ : ℝ) :
    IsProbabilityMeasure (nullModelLaw ι α₀ σ₀) := by
  rw [nullModelLaw_def]; infer_instance

/-- Affine pushforward representation of `nullModelLaw ι α₀ σ₀` from `stdGaussian`. -/
theorem nullModelLaw_eq_map_stdGaussian (α₀ σ₀ : ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ α₀ • onesVec ι + σ₀ • z) =
      nullModelLaw ι α₀ σ₀ := by
  simpa [nullModelLaw_def] using map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι)
    (Matrix.PosSemidef.one (n := ι) (R := ℝ)) (α₀ • onesVec ι) σ₀

/-- When `X *ᵥ β` is constant `α₀`, `linearModelLaw X β σ` equals `nullModelLaw ι α₀ σ`. -/
theorem nullModelLaw_eq_linearModelLaw [Fintype κ] {X : Matrix ι κ ℝ} {β : κ → ℝ} {α₀ : ℝ}
    (hβ : X *ᵥ β = fun _ ↦ α₀) (σ : ℝ) : nullModelLaw ι α₀ σ = linearModelLaw X β σ := by
  rw [nullModelLaw_def, linearModelLaw_def]; congr 1; ext i; simp [congrFun hβ i]

end SamplingLaws

/-! ### Section 3: Zellner $g$-Prior Kernel, Prior Densities, and Bayes Factors -/

section GPriorKernel

/-- Shared marginal-likelihood ratio kernel $(1 + g)^{(n - p - 1)/2} / (1 + g b)^{(n - 1)/2}$. -/
def gPriorKernel (n p : ℕ) (b g : ℝ) : ℝ :=
  (1 + g) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) / (1 + g * b) ^ (((n : ℝ) - 1) / 2)
lemma gPriorKernel_def (n p : ℕ) (b g : ℝ) :
    gPriorKernel n p b g =
      (1 + g) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) / (1 + g * b) ^ (((n : ℝ) - 1) / 2) := by rfl
@[simp, grind =] lemma gPriorKernel_zero_right (n p : ℕ) (b : ℝ) : gPriorKernel n p b 0 = 1 := by
  simp [gPriorKernel_def]

/-- Strict positivity of `gPriorKernel n p b g` for `0 < b` and `0 ≤ g`. -/
theorem gPriorKernel_pos {n p : ℕ} {b g : ℝ} (hb : 0 < b) (hg : 0 ≤ g) :
    0 < gPriorKernel n p b g := by
  rw [gPriorKernel_def]
  exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by nlinarith) _)

/-- Uniform upper bound on `gPriorKernel n p b g` for `1 ≤ n`, `0 < b`, and `0 ≤ g`. -/
theorem gPriorKernel_le_min_rpow {n p : ℕ} {b g : ℝ} (hn : 1 ≤ n) (hb : 0 < b) (hg : 0 ≤ g) :
    gPriorKernel n p b g ≤
      (min b 1) ^ (-(((n : ℝ) - 1) / 2)) * (1 + g) ^ (-((p : ℝ) / 2)) := by
  set c : ℝ := min b 1
  have hc_pos : 0 < c := lt_min hb zero_lt_one
  have h1g : 0 < 1 + g := by linarith
  have hexp : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
  have hrpow_le : (c * (1 + g)) ^ (((n : ℝ) - 1) / 2) ≤ (1 + g * b) ^ (((n : ℝ) - 1) / 2) :=
    Real.rpow_le_rpow (mul_pos hc_pos h1g).le
      (by nlinarith [min_le_right b 1, min_le_left b 1]) hexp
  rw [gPriorKernel_def]
  calc
    (1 + g) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) / (1 + g * b) ^ (((n : ℝ) - 1) / 2)
        ≤ (1 + g) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) / (c * (1 + g)) ^ (((n : ℝ) - 1) / 2) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg h1g.le _)
            (Real.rpow_pos_of_pos (mul_pos hc_pos h1g) _) hrpow_le
    _ = c ^ (-(((n : ℝ) - 1) / 2)) * (1 + g) ^ (-((p : ℝ) / 2)) := by
          rw [Real.mul_rpow hc_pos.le h1g.le, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv,
            ← Real.rpow_neg hc_pos.le, ← Real.rpow_neg h1g.le, mul_comm _ (c ^ _), mul_assoc,
            ← Real.rpow_add h1g]
          congr 2; ring

/-- Upper bound `gPriorKernel n p b g ≤ b ^ (-((n - 1) / 2)) * (1 + g) ^ (-p / 2)` for `1 ≤ n`,
`0 < b ≤ 1`, and `0 ≤ g`. -/
theorem gPriorKernel_le_rpow_inv {n p : ℕ} {b g : ℝ} (hn : 1 ≤ n) (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    (hg : 0 ≤ g) :
    gPriorKernel n p b g ≤ b ^ (-(((n : ℝ) - 1) / 2)) * (1 + g) ^ (-((p : ℝ) / 2)) := by
  simpa only [min_eq_left hb₁] using gPriorKernel_le_min_rpow hn hb₀ hg

/-- Lower bound `(1 + g) ^ (-p / 2) ≤ gPriorKernel n p b g` for `1 ≤ n`, `0 < b ≤ 1`, `0 ≤ g`. -/
theorem gPriorKernel_ge_rpow {n p : ℕ} {b g : ℝ} (hn : 1 ≤ n) (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    (hg : 0 ≤ g) : (1 + g) ^ (-((p : ℝ) / 2)) ≤ gPriorKernel n p b g := by
  have h1g : 0 < 1 + g := by linarith
  have h1gb : 0 < 1 + g * b := by nlinarith
  have hexp : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
  rw [gPriorKernel_def]
  calc
    (1 + g) ^ (-((p : ℝ) / 2))
        = (1 + g) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) / (1 + g) ^ (((n : ℝ) - 1) / 2) := by
          rw [← Real.rpow_sub h1g]; congr 1; ring
    _ ≤ (1 + g) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) / (1 + g * b) ^ (((n : ℝ) - 1) / 2) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg h1g.le _) (Real.rpow_pos_of_pos h1gb _)
            (Real.rpow_le_rpow h1gb.le (by nlinarith) hexp)

end GPriorKernel

section PriorDensities

/-- Zellner--Siow inverse-gamma prior density on `(0, ∞)`. -/
def gPriorZS (n : ℕ) (g : ℝ) : ℝ :=
  if 0 < g then
    ((n : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
      g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g))
  else 0
lemma gPriorZS_def (n : ℕ) (g : ℝ) :
    gPriorZS n g =
      if 0 < g then
        ((n : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
          g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g))
      else 0 := by rfl

/-- Unscaled Liang hyper-$g$ prior density $\frac{1}{2}(1 + g)^{-3/2}$ on $(0, \infty)$. -/
def gPriorLiangUnscaled (g : ℝ) : ℝ := if 0 < g then (1 / 2 : ℝ) * (1 + g) ^ (-3 / 2 : ℝ) else 0
lemma gPriorLiangUnscaled_def (g : ℝ) :
    gPriorLiangUnscaled g = if 0 < g then (1 / 2 : ℝ) * (1 + g) ^ (-3 / 2 : ℝ) else 0 := by rfl

/-- Scaled Liang hyper-$g/n$ prior density $\frac{1}{2n}(1 + g/n)^{-3/2}$ on $(0, \infty)$. -/
def gPriorLiang (n : ℕ) (g : ℝ) : ℝ :=
  if 0 < g then (1 / (2 * (n : ℝ))) * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) else 0
lemma gPriorLiang_def (n : ℕ) (g : ℝ) :
    gPriorLiang n g =
      if 0 < g then (1 / (2 * (n : ℝ))) * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) else 0 := by rfl

/-- Cui--George prior density $(1 + g)^{-2}$ on $(0, \infty)$. -/
def gPriorCG (g : ℝ) : ℝ := if 0 < g then (1 + g) ^ (-2 : ℝ) else 0
lemma gPriorCG_def (g : ℝ) : gPriorCG g = if 0 < g then (1 + g) ^ (-2 : ℝ) else 0 := by rfl

/-- Bayarri et al. truncated prior density on `((1 + n) / (1 + p) - 1, ∞)`. -/
def gPriorBayarri (n p : ℕ) (g : ℝ) : ℝ :=
  if (1 + (n : ℝ)) / (1 + (p : ℝ)) - 1 < g then
    (1 / 2 : ℝ) * ((1 + (n : ℝ)) / (1 + (p : ℝ))) ^ (1 / 2 : ℝ) * (1 + g) ^ (-3 / 2 : ℝ)
  else 0
lemma gPriorBayarri_def (n p : ℕ) (g : ℝ) :
    gPriorBayarri n p g =
      if (1 + (n : ℝ)) / (1 + (p : ℝ)) - 1 < g then
        (1 / 2 : ℝ) * ((1 + (n : ℝ)) / (1 + (p : ℝ))) ^ (1 / 2 : ℝ) * (1 + g) ^ (-3 / 2 : ℝ)
      else 0 := by rfl

/-- Bayarri et al. robust $g$-prior density on `(ρ * (d + n) - d, ∞)`. -/
def gPriorRobust (a d ρ : ℝ) (n : ℕ) (g : ℝ) : ℝ :=
  if ρ * (d + (n : ℝ)) - d < g then a * (ρ * (d + (n : ℝ))) ^ a * (g + d) ^ (-(a + 1)) else 0
lemma gPriorRobust_def (a d ρ : ℝ) (n : ℕ) (g : ℝ) :
    gPriorRobust a d ρ n g =
      if ρ * (d + (n : ℝ)) - d < g then
        a * (ρ * (d + (n : ℝ))) ^ a * (g + d) ^ (-(a + 1))
      else 0 := by rfl

private lemma gPriorRobust_eq_gPriorLiangUnscaled (n : ℕ) (g : ℝ) :
    gPriorRobust (1 / 2) 1 (1 / (1 + (n : ℝ))) n g = gPriorLiangUnscaled g := by
  rw [gPriorRobust_def, gPriorLiangUnscaled_def, one_div_mul_cancel (by positivity), sub_self,
    Real.one_rpow, mul_one, add_comm g 1]
  norm_num

private lemma gPriorRobust_eq_gPriorCG (n : ℕ) (g : ℝ) :
    gPriorRobust 1 1 (1 / (1 + (n : ℝ))) n g = gPriorCG g := by
  rw [gPriorRobust_def, gPriorCG_def, one_div_mul_cancel (by positivity), sub_self, Real.one_rpow,
    mul_one, one_mul, add_comm g 1]
  norm_num

private lemma gPriorRobust_eq_gPriorBayarri (n p : ℕ) (g : ℝ) :
    gPriorRobust (1 / 2) 1 (1 / (1 + (p : ℝ))) n g = gPriorBayarri n p g := by
  rw [gPriorRobust_def, gPriorBayarri_def, one_div_mul_eq_div, add_comm g 1]; norm_num

private lemma liang_rpow_eq {n : ℕ} (hn : 1 ≤ n) {g : ℝ} (hg : 0 < g) :
    (g + (n : ℝ)) ^ (-((1 / 2 : ℝ) + 1)) =
      (n : ℝ) ^ (-3 / 2 : ℝ) * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgn : g + (n : ℝ) = (n : ℝ) * (1 + g / (n : ℝ)) := by field_simp [hn_pos.ne']; ring
  rw [hgn, show -((1 / 2 : ℝ) + 1) = (-3 / 2 : ℝ) by norm_num,
    Real.mul_rpow hn_pos.le (by positivity)]

private lemma gPriorRobust_eq_gPriorLiang {n : ℕ} (hn : 1 ≤ n) (g : ℝ) :
    gPriorRobust (1 / 2) (n : ℝ) (1 / 2) n g = gPriorLiang n g := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [gPriorRobust_def, gPriorLiang_def, show (1 / 2 : ℝ) * ((n : ℝ) + (n : ℝ)) = (n : ℝ) by ring,
    sub_self]
  split_ifs with hg
  · rw [liang_rpow_eq hn hg, ← mul_assoc, mul_assoc (1 / 2 : ℝ), ← Real.rpow_add hn_pos,
      show (1 / 2 : ℝ) + (-3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    ring
  · rfl

private lemma integral_Ioi_rpow_add_neg {a c d : ℝ} (ha : 0 < a) (hcd : 0 < c + d) :
    ∫ g in Set.Ioi c, a * (g + d) ^ (-(a + 1)) = (c + d) ^ (-a) := by
  have hderiv : ∀ x ∈ Set.Ici c,
      HasDerivAt (fun t : ℝ ↦ -((t + d) ^ (-a))) (a * (x + d) ^ (-(a + 1))) x := fun x hx ↦ by
    have hxd : 0 < x + d := by linarith [mem_Ici.mp hx]
    refine (((hasDerivAt_id' x).add_const d).rpow_const (p := -a) (Or.inl hxd.ne')).neg.congr_deriv
      ?_
    rw [show -a - 1 = -(a + 1) by ring]; ring
  have h0 : Tendsto (fun t : ℝ ↦ (t + d) ^ (-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp (tendsto_atTop_add_const_right atTop d tendsto_id)
  have hlim : Tendsto (fun t : ℝ ↦ -((t + d) ^ (-a))) atTop (𝓝 0) := by simpa using h0.neg
  have hpos : ∀ x ∈ Set.Ioi c, 0 ≤ a * (x + d) ^ (-(a + 1)) := fun x hx ↦
    mul_nonneg ha.le (Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim, zero_sub, neg_neg]

/-- Unit-mass normalization of `gPriorRobust` on `(0, ∞)` when `0 < a`, `0 < d`, and
`d / (d + n) ≤ ρ`. -/
theorem integral_gPriorRobust {a d ρ : ℝ} {n : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hρ : d / (d + (n : ℝ)) ≤ ρ) : ∫ g in Set.Ioi (0 : ℝ), gPriorRobust a d ρ n g = 1 := by
  have hd_le : d ≤ ρ * (d + (n : ℝ)) := (div_le_iff₀ (by positivity)).mp hρ
  set c : ℝ := ρ * (d + (n : ℝ)) - d
  have hind : EqOn (gPriorRobust a d ρ n)
      ((Set.Ioi c).indicator fun g ↦ a * (ρ * (d + (n : ℝ))) ^ a * (g + d) ^ (-(a + 1)))
      (Set.Ioi 0) := fun g _ ↦ by simp only [gPriorRobust_def, indicator_apply, mem_Ioi, c]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by dsimp [c]; linarith)),
    show (fun g : ℝ ↦ a * (ρ * (d + (n : ℝ))) ^ a * (g + d) ^ (-(a + 1))) =
      fun g ↦ (ρ * (d + (n : ℝ))) ^ a * (a * (g + d) ^ (-(a + 1))) from funext fun _ ↦ by ring,
    integral_const_mul, integral_Ioi_rpow_add_neg ha (by dsimp [c]; linarith),
    show c + d = ρ * (d + (n : ℝ)) from sub_add_cancel _ _,
    ← Real.rpow_add (by linarith : 0 < ρ * (d + (n : ℝ))), add_neg_cancel, Real.rpow_zero]

/-- Unit-mass normalization of `gPriorLiangUnscaled` on `(0, ∞)`. -/
theorem integral_gPriorLiangUnscaled : ∫ g in Set.Ioi (0 : ℝ), gPriorLiangUnscaled g = 1 := by
  simp_rw [← gPriorRobust_eq_gPriorLiangUnscaled 0]
  exact integral_gPriorRobust (by norm_num) zero_lt_one (by simp)

/-- Unit-mass normalization of `gPriorCG` on `(0, ∞)`. -/
theorem integral_gPriorCG : ∫ g in Set.Ioi (0 : ℝ), gPriorCG g = 1 := by
  simp_rw [← gPriorRobust_eq_gPriorCG 0]
  exact integral_gPriorRobust zero_lt_one zero_lt_one (by simp)

/-- Unit-mass normalization of `gPriorBayarri n p` on `(0, ∞)` when `p ≤ n`. -/
theorem integral_gPriorBayarri {n p : ℕ} (hpn : p ≤ n) :
    ∫ g in Set.Ioi (0 : ℝ), gPriorBayarri n p g = 1 := by
  simp_rw [← gPriorRobust_eq_gPriorBayarri n p]
  exact integral_gPriorRobust (by norm_num) zero_lt_one
    (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.add_le_add_left hpn 1))

/-- Unit-mass normalization of `gPriorLiang n` on `(0, ∞)` when `1 ≤ n`. -/
theorem integral_gPriorLiang {n : ℕ} (hn : 1 ≤ n) :
    ∫ g in Set.Ioi (0 : ℝ), gPriorLiang n g = 1 := by
  simp_rw [← gPriorRobust_eq_gPriorLiang hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact integral_gPriorRobust (by norm_num) hn_pos
    (show (n : ℝ) / ((n : ℝ) + (n : ℝ)) = 1 / 2 by field_simp [hn_pos.ne']; ring).le

private lemma zsWeight_inv_eq {n : ℕ} {g : ℝ} (hg : 0 < g) :
    g ^ (-1 - 1 : ℝ) *
        ((g ^ (-1 : ℝ)) ^ (-1 / 2 : ℝ) * Real.exp (-((n : ℝ) / 2) * g ^ (-1 : ℝ))) =
      g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) := by
  rw [← Real.rpow_mul hg.le, ← mul_assoc, ← Real.rpow_add hg, Real.rpow_neg_one]
  congr 1
  · congr 1; norm_num
  · congr 1; field_simp [hg.ne']

private lemma integrableOn_zsWeight {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun g : ℝ ↦ g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g))) (Set.Ioi 0) := by
  set α : ℝ := (n : ℝ) / 2
  have hα : 0 < α := by dsimp [α]; positivity
  have hgamma : IntegrableOn (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) (Set.Ioi 0) :=
    (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
      (fun t _ ↦ mul_comm _ _) measurableSet_Ioi
  have hscaled : IntegrableOn
      (fun u : ℝ ↦ (α * u) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(α * u))) (Set.Ioi 0) := by
    rwa [integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) 0 hα, mul_zero]
  set f : ℝ → ℝ := fun u ↦ u ^ (-1 / 2 : ℝ) * Real.exp (-α * u)
  have hf_int : IntegrableOn f (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hscaled.const_mul (α ^ (1 / 2 : ℝ))) (fun u hu ↦ by
      dsimp only [f]
      rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, Real.mul_rpow hα.le (mem_Ioi.mp hu).le,
        ← mul_assoc, ← mul_assoc, ← Real.rpow_add hα, show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num,
        Real.rpow_zero, one_mul, neg_mul]) measurableSet_Ioi
  exact IntegrableOn.congr_fun
    ((integrableOn_Ioi_comp_rpow_iff' f (p := -1) (by norm_num)).mpr hf_int)
    (fun g hg ↦ zsWeight_inv_eq hg) measurableSet_Ioi

/-- Unit-mass normalization of `gPriorZS n` on `(0, ∞)` when `1 ≤ n`. -/
theorem integral_gPriorZS {n : ℕ} (hn : 1 ≤ n) : ∫ g in Set.Ioi (0 : ℝ), gPriorZS n g = 1 := by
  set α : ℝ := (n : ℝ) / 2
  have hα : 0 < α := by dsimp [α]; positivity
  set f : ℝ → ℝ := fun u ↦ u ^ (-1 / 2 : ℝ) * Real.exp (-α * u)
  have hcongr_inv :
      ∫ g in Set.Ioi (0 : ℝ), g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) =
        ∫ u in Set.Ioi (0 : ℝ), f u := by
    rw [← integral_comp_rpow_Ioi f (p := -1) (by norm_num)]
    exact setIntegral_congr_fun measurableSet_Ioi fun g hg ↦ by
      simpa only [abs_neg, abs_one, one_mul, smul_eq_mul, f] using (zsWeight_inv_eq hg).symm
  have hf_val : ∫ u in Set.Ioi (0 : ℝ), f u = α ^ (-1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    have hmul := integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) 0 hα
    have hG : ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t) =
        Real.Gamma (1 / 2) := by
      rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
    rw [mul_zero, smul_eq_mul, hG] at hmul
    have hrew : ∫ u in Set.Ioi (0 : ℝ), (α * u) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(α * u)) =
        α ^ (-1 / 2 : ℝ) * ∫ u in Set.Ioi (0 : ℝ), f u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      dsimp only [f]
      rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, Real.mul_rpow hα.le (mem_Ioi.mp hu).le,
        mul_assoc, neg_mul]
    rw [hrew] at hmul
    calc
      ∫ u in Set.Ioi (0 : ℝ), f u
          = α ^ (1 / 2 : ℝ) * (α ^ (-1 / 2 : ℝ) * ∫ u in Set.Ioi (0 : ℝ), f u) := by
            rw [← mul_assoc, ← Real.rpow_add hα, show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num,
              Real.rpow_zero, one_mul]
      _ = α ^ (1 / 2 : ℝ) * (α⁻¹ * Real.Gamma (1 / 2)) := by rw [hmul]
      _ = α ^ (-1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
            rw [← mul_assoc, ← Real.rpow_neg_one α, ← Real.rpow_add hα]; norm_num
  have hpos : EqOn (gPriorZS n)
      (fun g ↦ (α ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) *
        (g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)))) (Set.Ioi 0) := fun g hg ↦ by
    dsimp only [α]; rw [gPriorZS_def, ite_eq_left (mem_Ioi.mp hg)]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpos, integral_const_mul, hcongr_inv, hf_val]
  have hG_ne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hG_ne]; rw [← Real.rpow_add hα]; norm_num

/-! #### Nine Bayes Factors and Robust Specializations -/

/-- Heteroscedastic intrinsic-prior Bayes factor $B_{p0}^{\mathrm{IP}}(b)$. -/
def bayesFactorIP (n p : ℕ) (b : ℝ) : ℝ :=
  ((p : ℝ) + 2) ^ ((p : ℝ) / 2) / (Real.pi / 2) *
    ∫ φ in (0 : ℝ)..(Real.pi / 2),
      Real.sin φ ^ p *
        ((n : ℝ) + ((p : ℝ) + 2) * Real.sin φ ^ 2) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) /
        (((p : ℝ) + 2) * Real.sin φ ^ 2 + (n : ℝ) * b) ^ (((n : ℝ) - 1) / 2)
lemma bayesFactorIP_def (n p : ℕ) (b : ℝ) :
    bayesFactorIP n p b =
      ((p : ℝ) + 2) ^ ((p : ℝ) / 2) / (Real.pi / 2) *
        ∫ φ in (0 : ℝ)..(Real.pi / 2),
          Real.sin φ ^ p *
            ((n : ℝ) + ((p : ℝ) + 2) * Real.sin φ ^ 2) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) /
            (((p : ℝ) + 2) * Real.sin φ ^ 2 + (n : ℝ) * b) ^ (((n : ℝ) - 1) / 2) := by rfl

/-- Homoscedastic intrinsic-prior Bayes factor $B_{p0}^{\mathrm{IPH}}(b)$. -/
def bayesFactorIPH (n p : ℕ) (b : ℝ) : ℝ :=
  (1 + 2 * (n : ℝ) / ((p : ℝ) + 1)) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) /
    (1 + 2 * (n : ℝ) / ((p : ℝ) + 1) * b) ^ (((n : ℝ) - 1) / 2)
lemma bayesFactorIPH_def (n p : ℕ) (b : ℝ) :
    bayesFactorIPH n p b =
      (1 + 2 * (n : ℝ) / ((p : ℝ) + 1)) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) /
        (1 + 2 * (n : ℝ) / ((p : ℝ) + 1) * b) ^ (((n : ℝ) - 1) / 2) := by rfl
/-- `bayesFactorIPH` equals `gPriorKernel` at `g = 2 n / (p + 1)`. -/
theorem bayesFactorIPH_eq_gPriorKernel (n p : ℕ) (b : ℝ) :
    bayesFactorIPH n p b = gPriorKernel n p b (2 * (n : ℝ) / ((p : ℝ) + 1)) := by rfl

/-- Zellner--Siow mixture Bayes factor $B_{p0}^{\mathrm{ZS}}(b)$ over `(0, ∞)`. -/
def bayesFactorZS (n p : ℕ) (b : ℝ) : ℝ :=
  ((n : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
    ∫ g in Set.Ioi (0 : ℝ),
      gPriorKernel n p b g * g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g))
lemma bayesFactorZS_def (n p : ℕ) (b : ℝ) :
    bayesFactorZS n p b =
      ((n : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
        ∫ g in Set.Ioi (0 : ℝ),
          gPriorKernel n p b g * g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) := by rfl

/-- Fernandez--Ley--Steel unit-information Bayes factor $B_{p0}^{\mathrm{FS}}(b)$. -/
def bayesFactorFS (n p : ℕ) (b : ℝ) : ℝ :=
  (1 + (n : ℝ)) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) / (1 + (n : ℝ) * b) ^ (((n : ℝ) - 1) / 2)
lemma bayesFactorFS_def (n p : ℕ) (b : ℝ) :
    bayesFactorFS n p b =
      (1 + (n : ℝ)) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) /
        (1 + (n : ℝ) * b) ^ (((n : ℝ) - 1) / 2) := by rfl
/-- `bayesFactorFS` equals `gPriorKernel` at `g = n`. -/
theorem bayesFactorFS_eq_gPriorKernel (n p : ℕ) (b : ℝ) :
    bayesFactorFS n p b = gPriorKernel n p b (n : ℝ) := by rfl

/-- Unscaled Liang hyper-$g$ Bayes factor $B_{p0}^{\pi^{\mathrm{L}}(g)}(b)$ over `(0, ∞)`. -/
def bayesFactorLiangUnscaled (n p : ℕ) (b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ g in Set.Ioi (0 : ℝ), gPriorKernel n p b g * (1 + g) ^ (-3 / 2 : ℝ)
lemma bayesFactorLiangUnscaled_def (n p : ℕ) (b : ℝ) :
    bayesFactorLiangUnscaled n p b =
      (1 / 2 : ℝ) * ∫ g in Set.Ioi (0 : ℝ), gPriorKernel n p b g * (1 + g) ^ (-3 / 2 : ℝ) := by rfl

/-- Liang et al. hyper-$g/n$ Bayes factor $B_{p0}^{\mathrm{L}}(b)$ over `(0, ∞)`. -/
def bayesFactorLiang (n p : ℕ) (b : ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) *
    ∫ g in Set.Ioi (0 : ℝ), gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ)
lemma bayesFactorLiang_def (n p : ℕ) (b : ℝ) :
    bayesFactorLiang n p b =
      (1 / (2 * (n : ℝ))) *
        ∫ g in Set.Ioi (0 : ℝ), gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) := by rfl

/-- Cui--George Bayes factor $B_{p0}^{\mathrm{CG}}(b)$ over `(0, ∞)`. -/
def bayesFactorCG (n p : ℕ) (b : ℝ) : ℝ :=
  ∫ g in Set.Ioi (0 : ℝ), gPriorKernel n p b g * (1 + g) ^ (-2 : ℝ)
lemma bayesFactorCG_def (n p : ℕ) (b : ℝ) :
    bayesFactorCG n p b = ∫ g in Set.Ioi (0 : ℝ), gPriorKernel n p b g * (1 + g) ^ (-2 : ℝ) :=
  by rfl

/-- Bayarri et al. truncated Bayes factor $B_{p0}^{\mathrm{B}}(b)$ over
`((1 + n) / (1 + p) - 1, ∞)`. -/
def bayesFactorBayarri (n p : ℕ) (b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((1 + (n : ℝ)) / (1 + (p : ℝ))) ^ (1 / 2 : ℝ) *
    ∫ g in Set.Ioi ((1 + (n : ℝ)) / (1 + (p : ℝ)) - 1),
      gPriorKernel n p b g * (1 + g) ^ (-3 / 2 : ℝ)
lemma bayesFactorBayarri_def (n p : ℕ) (b : ℝ) :
    bayesFactorBayarri n p b =
      (1 / 2 : ℝ) * ((1 + (n : ℝ)) / (1 + (p : ℝ))) ^ (1 / 2 : ℝ) *
        ∫ g in Set.Ioi ((1 + (n : ℝ)) / (1 + (p : ℝ)) - 1),
          gPriorKernel n p b g * (1 + g) ^ (-3 / 2 : ℝ) := by rfl

/-- Bayarri et al. robust-prior Bayes factor $B_{p0}^{\mathrm{R}}(b)$ for `(a, d, ρ)`. -/
def bayesFactorRobust (a d ρ : ℝ) (n p : ℕ) (b : ℝ) : ℝ :=
  a * (ρ * (d + (n : ℝ))) ^ a *
    ∫ g in Set.Ioi (ρ * (d + (n : ℝ)) - d), gPriorKernel n p b g * (g + d) ^ (-(a + 1))
lemma bayesFactorRobust_def (a d ρ : ℝ) (n p : ℕ) (b : ℝ) :
    bayesFactorRobust a d ρ n p b =
      a * (ρ * (d + (n : ℝ))) ^ a *
        ∫ g in Set.Ioi (ρ * (d + (n : ℝ)) - d), gPriorKernel n p b g * (g + d) ^ (-(a + 1)) :=
  by rfl

/-- Specializing `bayesFactorRobust` at `(1 / 2, 1, 1 / (1 + n))` recovers
`bayesFactorLiangUnscaled`. -/
theorem bayesFactorRobust_eq_bayesFactorLiangUnscaled (n p : ℕ) (b : ℝ) :
    bayesFactorRobust (1 / 2) 1 (1 / (1 + (n : ℝ))) n p b = bayesFactorLiangUnscaled n p b := by
  rw [bayesFactorRobust_def, bayesFactorLiangUnscaled_def, one_div_mul_cancel (by positivity),
    sub_self, Real.one_rpow, mul_one]
  congr 1; congr 1; ext g; rw [add_comm g 1]; norm_num

/-- Specializing `bayesFactorRobust` at `(1, 1, 1 / (1 + n))` recovers `bayesFactorCG`. -/
theorem bayesFactorRobust_eq_bayesFactorCG (n p : ℕ) (b : ℝ) :
    bayesFactorRobust 1 1 (1 / (1 + (n : ℝ))) n p b = bayesFactorCG n p b := by
  rw [bayesFactorRobust_def, bayesFactorCG_def, one_div_mul_cancel (by positivity), sub_self,
    Real.one_rpow, mul_one, one_mul]
  congr 1; ext g; rw [add_comm g 1]; norm_num

/-- Specializing `bayesFactorRobust` at `(1 / 2, 1, 1 / (1 + p))` recovers `bayesFactorBayarri`. -/
theorem bayesFactorRobust_eq_bayesFactorBayarri (n p : ℕ) (b : ℝ) :
    bayesFactorRobust (1 / 2) 1 (1 / (1 + (p : ℝ))) n p b = bayesFactorBayarri n p b := by
  rw [bayesFactorRobust_def, bayesFactorBayarri_def]; simp_rw [one_div_mul_eq_div]
  congr 1; congr 1; ext g; rw [add_comm g 1]; norm_num

/-- Specializing `bayesFactorRobust` at `(1 / 2, n, 1 / 2)` (`1 ≤ n`) recovers
`bayesFactorLiang`. -/
theorem bayesFactorRobust_eq_bayesFactorLiang {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (b : ℝ) :
    bayesFactorRobust (1 / 2) (n : ℝ) (1 / 2) n p b = bayesFactorLiang n p b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [bayesFactorRobust_def, bayesFactorLiang_def,
    show (1 / 2 : ℝ) * ((n : ℝ) + (n : ℝ)) = (n : ℝ) by ring, sub_self]
  have hcongr : EqOn
      (fun g : ℝ ↦ gPriorKernel n p b g * (g + (n : ℝ)) ^ (-((1 / 2 : ℝ) + 1)))
      (fun g : ℝ ↦ (n : ℝ) ^ (-3 / 2 : ℝ) *
        (gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ))) (Set.Ioi 0) := fun g hg ↦ by
    dsimp only; rw [liang_rpow_eq hn hg]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, ← mul_assoc,
    mul_assoc (1 / 2 : ℝ), ← Real.rpow_add hn_pos,
    show (1 / 2 : ℝ) + (-3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  congr 1; ring

private lemma integrableOn_gPriorKernel_mul {n p : ℕ} {b c : ℝ} {w : ℝ → ℝ}
    (hn : 1 ≤ n) (hb : 0 < b) (hc : 0 ≤ c) (hw : IntegrableOn w (Set.Ioi c)) :
    IntegrableOn (fun g : ℝ ↦ gPriorKernel n p b g * w g) (Set.Ioi c) := by
  have hcont : ContinuousOn (gPriorKernel n p b) (Set.Ioi c) := fun g hg ↦ by
    have hg0 : 0 ≤ g := hc.trans (mem_Ioi.mp hg).le
    have h1g : 1 + g ≠ 0 := by linarith
    have h1gb : 1 + g * b ≠ 0 := by nlinarith
    have hnum : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ (((n : ℝ) - (p : ℝ) - 1) / 2)) g :=
      ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id).rpow_const (Or.inl h1g)
    have hden : ContinuousAt (fun t : ℝ ↦ (1 + t * b) ^ (((n : ℝ) - 1) / 2)) g :=
      ((continuousAt_const (y := (1 : ℝ))).add
        (continuousAt_id.mul (continuousAt_const (y := b)))).rpow_const (Or.inl h1gb)
    exact (hnum.div hden (Real.rpow_pos_of_pos (by nlinarith) _).ne').continuousWithinAt
  set M : ℝ := (min b 1) ^ (-(((n : ℝ) - 1) / 2))
  refine (hw.norm.const_mul M).mono'
    ((hcont.aestronglyMeasurable measurableSet_Ioi).mul hw.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
  have hg0 : 0 ≤ g := hc.trans (mem_Ioi.mp hg).le
  have hk_pos : 0 < gPriorKernel n p b g := gPriorKernel_pos hb hg0
  have hr_le : (1 + g) ^ (-((p : ℝ) / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (by positivity))
  have hk_le : gPriorKernel n p b g ≤ M :=
    (gPriorKernel_le_min_rpow hn hb hg0).trans
      ((mul_le_mul_of_nonneg_left hr_le (by positivity)).trans_eq (mul_one M))
  rw [norm_mul, Real.norm_of_nonneg hk_pos.le]
  exact mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)

private lemma setIntegral_Ioi_pos_of_pos {c : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi c)) (hpos : ∀ g ∈ Set.Ioi c, 0 < f g) :
    0 < ∫ g in Set.Ioi c, f g := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi c)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg using (hpos g hg).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hf,
    Set.inter_eq_right.mpr fun g hg ↦ (hpos g hg).ne', Real.volume_Ioi]
  simp

private lemma continuous_integrand_bayesFactorIP {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hb : 0 < b) :
    Continuous fun φ : ℝ ↦
      Real.sin φ ^ p *
        ((n : ℝ) + ((p : ℝ) + 2) * Real.sin φ ^ 2) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) /
        (((p : ℝ) + 2) * Real.sin φ ^ 2 + (n : ℝ) * b) ^ (((n : ℝ) - 1) / 2) := by
  have hnb : 0 < (n : ℝ) * b := mul_pos (Nat.cast_pos.mpr (by omega)) hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum : Continuous fun φ : ℝ ↦
      ((n : ℝ) + ((p : ℝ) + 2) * Real.sin φ ^ 2) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) :=
    Continuous.rpow_const (by fun_prop) fun φ ↦
      Or.inl (by linarith [show 0 ≤ ((p : ℝ) + 2) * Real.sin φ ^ 2 by positivity])
  have hden : Continuous fun φ : ℝ ↦
      (((p : ℝ) + 2) * Real.sin φ ^ 2 + (n : ℝ) * b) ^ (((n : ℝ) - 1) / 2) :=
    Continuous.rpow_const (by fun_prop) fun φ ↦
      Or.inl (by linarith [show 0 ≤ ((p : ℝ) + 2) * Real.sin φ ^ 2 by positivity])
  exact ((Real.continuous_sin.pow p).mul hnum).div hden fun φ ↦ (Real.rpow_pos_of_pos
    (by linarith [show 0 ≤ ((p : ℝ) + 2) * Real.sin φ ^ 2 by positivity]) _).ne'

/-- Interval integrability of `bayesFactorIP` on `0..(π / 2)` for `1 ≤ n` and `0 < b`. -/
theorem intervalIntegrable_bayesFactorIP {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hb : 0 < b) :
    IntervalIntegrable
      (fun φ : ℝ ↦
        Real.sin φ ^ p *
          ((n : ℝ) + ((p : ℝ) + 2) * Real.sin φ ^ 2) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) /
          (((p : ℝ) + 2) * Real.sin φ ^ 2 + (n : ℝ) * b) ^ (((n : ℝ) - 1) / 2))
      volume 0 (Real.pi / 2) := by
  exact (continuous_integrand_bayesFactorIP hn hb).intervalIntegrable 0 (Real.pi / 2)

/-- Strict positivity `0 < bayesFactorIP n p b` for `1 ≤ n` and `0 < b`. -/
theorem bayesFactorIP_pos {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hb : 0 < b) :
    0 < bayesFactorIP n p b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnb : 0 < (n : ℝ) * b := mul_pos hn_pos hb
  rw [bayesFactorIP_def]
  refine mul_pos (div_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity))
    (intervalIntegral.integral_pos (by positivity)
      (continuous_integrand_bayesFactorIP hn hb).continuousOn (fun φ hφ ↦ ?_) ?_)
  · have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le (by linarith [hφ.2, Real.pi_pos])
    have hsq : 0 ≤ ((p : ℝ) + 2) * Real.sin φ ^ 2 := by positivity
    exact div_nonneg (mul_nonneg (pow_nonneg hsin p) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg (by linarith) _)
  · refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
    have hsq : 0 ≤ ((p : ℝ) + 2) * Real.sin (Real.pi / 4) ^ 2 := by positivity
    exact div_pos (mul_pos (pow_pos hsin p) (Real.rpow_pos_of_pos (by linarith) _))
      (Real.rpow_pos_of_pos (by linarith) _)

/-- Strict positivity `0 < bayesFactorIPH n p b` for `0 < b`. -/
theorem bayesFactorIPH_pos {n p : ℕ} {b : ℝ} (hb : 0 < b) : 0 < bayesFactorIPH n p b := by
  rw [bayesFactorIPH_eq_gPriorKernel]; exact gPriorKernel_pos hb (by positivity)

/-- Strict positivity `0 < bayesFactorFS n p b` for `0 < b`. -/
theorem bayesFactorFS_pos {n p : ℕ} {b : ℝ} (hb : 0 < b) : 0 < bayesFactorFS n p b := by
  rw [bayesFactorFS_eq_gPriorKernel]; exact gPriorKernel_pos hb (Nat.cast_nonneg n)

/-- Integrability of the `bayesFactorZS` integrand on `(0, ∞)` for `1 ≤ n` and `0 < b`. -/
theorem integrableOn_bayesFactorZS {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hb : 0 < b) :
    IntegrableOn
      (fun g : ℝ ↦ gPriorKernel n p b g * g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)))
      (Set.Ioi 0) := by
  simpa only [mul_assoc] using integrableOn_gPriorKernel_mul hn hb le_rfl (integrableOn_zsWeight hn)

/-- Strict positivity `0 < bayesFactorZS n p b` for `1 ≤ n` and `0 < b`. -/
theorem bayesFactorZS_pos {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hb : 0 < b) :
    0 < bayesFactorZS n p b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [bayesFactorZS_def]
  exact mul_pos
    (div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by norm_num)))
    (setIntegral_Ioi_pos_of_pos (integrableOn_bayesFactorZS hn hb) fun g hg ↦
      mul_pos (mul_pos (gPriorKernel_pos hb (mem_Ioi.mp hg).le) (Real.rpow_pos_of_pos hg _))
        (Real.exp_pos _))

/-- Integrability of `bayesFactorRobust` on `(ρ * (d + n) - d, ∞)`. -/
theorem integrableOn_bayesFactorRobust {a d ρ : ℝ} {n p : ℕ} {b : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hρ : d / (d + (n : ℝ)) ≤ ρ) (hn : 1 ≤ n) (hb : 0 < b) :
    IntegrableOn (fun g : ℝ ↦ gPriorKernel n p b g * (g + d) ^ (-(a + 1)))
      (Set.Ioi (ρ * (d + (n : ℝ)) - d)) := by
  have hd_le : d ≤ ρ * (d + (n : ℝ)) := (div_le_iff₀ (by positivity)).mp hρ
  exact integrableOn_gPriorKernel_mul hn hb (by linarith)
    (integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith))

/-- Strict positivity `0 < bayesFactorRobust a d ρ n p b`. -/
theorem bayesFactorRobust_pos {a d ρ : ℝ} {n p : ℕ} {b : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hρ : d / (d + (n : ℝ)) ≤ ρ) (hn : 1 ≤ n) (hb : 0 < b) :
    0 < bayesFactorRobust a d ρ n p b := by
  have hd_le : d ≤ ρ * (d + (n : ℝ)) := (div_le_iff₀ (by positivity)).mp hρ
  have hρdn_pos : 0 < ρ * (d + (n : ℝ)) := lt_of_lt_of_le hd hd_le
  have hc_nonneg : 0 ≤ ρ * (d + (n : ℝ)) - d := by linarith
  rw [bayesFactorRobust_def]
  exact mul_pos (mul_pos ha (Real.rpow_pos_of_pos hρdn_pos a))
    (setIntegral_Ioi_pos_of_pos (integrableOn_bayesFactorRobust ha hd hρ hn hb) fun g hg ↦
      mul_pos (gPriorKernel_pos hb (lt_of_le_of_lt hc_nonneg hg).le)
        (Real.rpow_pos_of_pos (by linarith [mem_Ioi.mp hg]) _))

/-- Integrability of `bayesFactorLiangUnscaled` on `(0, ∞)` for `1 ≤ n` and `0 < b`. -/
theorem integrableOn_bayesFactorLiangUnscaled {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hb : 0 < b) :
    IntegrableOn (fun g : ℝ ↦ gPriorKernel n p b g * (1 + g) ^ (-3 / 2 : ℝ)) (Set.Ioi 0) := by
  have h := integrableOn_bayesFactorRobust (n := n) (p := p) (a := 1 / 2) (d := 1)
    (ρ := 1 / (1 + (n : ℝ))) (by norm_num) zero_lt_one le_rfl hn hb
  rw [one_div_mul_cancel (by positivity), sub_self] at h
  exact h.congr_fun (fun g _ ↦ by dsimp only; rw [add_comm g 1]; norm_num) measurableSet_Ioi

/-- Strict positivity `0 < bayesFactorLiangUnscaled n p b` for `1 ≤ n` and `0 < b`. -/
theorem bayesFactorLiangUnscaled_pos {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hb : 0 < b) :
    0 < bayesFactorLiangUnscaled n p b := by
  rw [← bayesFactorRobust_eq_bayesFactorLiangUnscaled]
  exact bayesFactorRobust_pos (by norm_num) zero_lt_one le_rfl hn hb

/-- Integrability of `bayesFactorCG` on `(0, ∞)` for `1 ≤ n` and `0 < b`. -/
theorem integrableOn_bayesFactorCG {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hb : 0 < b) :
    IntegrableOn (fun g : ℝ ↦ gPriorKernel n p b g * (1 + g) ^ (-2 : ℝ)) (Set.Ioi 0) := by
  have h := integrableOn_bayesFactorRobust (n := n) (p := p) (a := 1) (d := 1)
    (ρ := 1 / (1 + (n : ℝ))) zero_lt_one zero_lt_one le_rfl hn hb
  rw [one_div_mul_cancel (by positivity), sub_self] at h
  exact h.congr_fun (fun g _ ↦ by dsimp only; rw [add_comm g 1]; norm_num) measurableSet_Ioi

/-- Strict positivity `0 < bayesFactorCG n p b` for `1 ≤ n` and `0 < b`. -/
theorem bayesFactorCG_pos {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hb : 0 < b) :
    0 < bayesFactorCG n p b := by
  rw [← bayesFactorRobust_eq_bayesFactorCG]
  exact bayesFactorRobust_pos zero_lt_one zero_lt_one le_rfl hn hb

/-- Integrability of `bayesFactorBayarri` on `((1 + n) / (1 + p) - 1, ∞)`. -/
theorem integrableOn_bayesFactorBayarri {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hpn : p ≤ n)
    (hb : 0 < b) :
    IntegrableOn (fun g : ℝ ↦ gPriorKernel n p b g * (1 + g) ^ (-3 / 2 : ℝ))
      (Set.Ioi ((1 + (n : ℝ)) / (1 + (p : ℝ)) - 1)) := by
  have h := integrableOn_bayesFactorRobust (n := n) (p := p) (a := 1 / 2) (d := 1)
    (ρ := 1 / (1 + (p : ℝ))) (by norm_num) zero_lt_one
    (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.add_le_add_left hpn 1)) hn hb
  rw [one_div_mul_eq_div] at h
  exact h.congr_fun (fun g _ ↦ by dsimp only; rw [add_comm g 1]; norm_num) measurableSet_Ioi

/-- Strict positivity `0 < bayesFactorBayarri n p b` for `1 ≤ n`, `p ≤ n`, and `0 < b`. -/
theorem bayesFactorBayarri_pos {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hpn : p ≤ n) (hb : 0 < b) :
    0 < bayesFactorBayarri n p b := by
  rw [← bayesFactorRobust_eq_bayesFactorBayarri]
  exact bayesFactorRobust_pos (by norm_num) zero_lt_one
    (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.add_le_add_left hpn 1)) hn hb

/-- Integrability of `bayesFactorLiang` on `(0, ∞)` for `1 ≤ n` and `0 < b`. -/
theorem integrableOn_bayesFactorLiang {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hb : 0 < b) :
    IntegrableOn (fun g : ℝ ↦ gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ))
      (Set.Ioi 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := integrableOn_bayesFactorRobust (n := n) (p := p) (a := 1 / 2) (d := (n : ℝ))
    (ρ := 1 / 2) (by norm_num) hn_pos
    (show (n : ℝ) / ((n : ℝ) + (n : ℝ)) = 1 / 2 by field_simp [hn_pos.ne']; ring).le hn hb
  rw [show (1 / 2 : ℝ) * ((n : ℝ) + (n : ℝ)) - (n : ℝ) = 0 by ring] at h
  refine IntegrableOn.congr_fun (h.const_mul ((n : ℝ) ^ (3 / 2 : ℝ))) (fun g hg ↦ ?_)
    measurableSet_Ioi
  rw [liang_rpow_eq hn hg,
    show (n : ℝ) ^ (3 / 2 : ℝ) *
        (gPriorKernel n p b g * ((n : ℝ) ^ (-3 / 2 : ℝ) * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ))) =
      ((n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ)) *
        (gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ)) by ring,
    ← Real.rpow_add hn_pos, show (3 / 2 : ℝ) + (-3 / 2) = 0 by norm_num, Real.rpow_zero, one_mul]

/-- Strict positivity `0 < bayesFactorLiang n p b` for `1 ≤ n` and `0 < b`. -/
theorem bayesFactorLiang_pos {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hb : 0 < b) :
    0 < bayesFactorLiang n p b := by
  rw [← bayesFactorRobust_eq_bayesFactorLiang hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact bayesFactorRobust_pos (by norm_num) hn_pos
    (show (n : ℝ) / ((n : ℝ) + (n : ℝ)) = 1 / 2 by field_simp [hn_pos.ne']; ring).le hn hb

@[fun_prop]
private lemma measurable_gPriorKernel_uncurry (n p : ℕ) :
    Measurable fun q : ℝ × ℝ ↦ gPriorKernel n p q.1 q.2 := by
  simp only [gPriorKernel_def]; fun_prop

/-- Borel measurability of `bayesFactorIP n p` in `b : ℝ`. -/
@[fun_prop]
theorem measurable_bayesFactorIP (n p : ℕ) : Measurable (bayesFactorIP n p) := by
  let F : ℝ × ℝ → ℝ := fun q ↦
    Real.sin q.2 ^ p *
      ((n : ℝ) + ((p : ℝ) + 2) * Real.sin q.2 ^ 2) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) /
      (((p : ℝ) + 2) * Real.sin q.2 ^ 2 + (n : ℝ) * q.1) ^ (((n : ℝ) - 1) / 2)
  have heq : bayesFactorIP n p = fun b : ℝ ↦
      ((p : ℝ) + 2) ^ ((p : ℝ) / 2) / (Real.pi / 2) * ∫ φ in Set.Ioc 0 (Real.pi / 2), F (b, φ) :=
    funext fun b ↦ by rw [bayesFactorIP_def, intervalIntegral.integral_of_le (by positivity)]
  have hF : Measurable F := by fun_prop
  rw [heq]
  exact measurable_const.mul hF.stronglyMeasurable.integral_prod_right'.measurable

/-- Borel measurability of `bayesFactorIPH n p` in `b : ℝ`. -/
@[fun_prop]
theorem measurable_bayesFactorIPH (n p : ℕ) : Measurable (bayesFactorIPH n p) := by
  rw [funext (bayesFactorIPH_def n p)]; fun_prop

/-- Borel measurability of `bayesFactorZS n p` in `b : ℝ`. -/
@[fun_prop]
theorem measurable_bayesFactorZS (n p : ℕ) : Measurable (bayesFactorZS n p) := by
  rw [funext (bayesFactorZS_def n p)]
  have hF : Measurable fun q : ℝ × ℝ ↦
      gPriorKernel n p q.1 q.2 * q.2 ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * q.2)) := by
    fun_prop
  exact measurable_const.mul hF.stronglyMeasurable.integral_prod_right'.measurable

/-- Borel measurability of `bayesFactorFS n p` in `b : ℝ`. -/
@[fun_prop]
theorem measurable_bayesFactorFS (n p : ℕ) : Measurable (bayesFactorFS n p) := by
  rw [funext (bayesFactorFS_def n p)]; fun_prop

/-- Borel measurability of `bayesFactorRobust a d ρ n p` in `b : ℝ`. -/
@[fun_prop]
theorem measurable_bayesFactorRobust (a d ρ : ℝ) (n p : ℕ) :
    Measurable (bayesFactorRobust a d ρ n p) := by
  rw [funext (bayesFactorRobust_def a d ρ n p)]
  have hF : Measurable fun q : ℝ × ℝ ↦
      gPriorKernel n p q.1 q.2 * (q.2 + d) ^ (-(a + 1)) := by fun_prop
  exact measurable_const.mul hF.stronglyMeasurable.integral_prod_right'.measurable

/-- Borel measurability of `bayesFactorLiangUnscaled n p` in `b : ℝ`. -/
@[fun_prop]
theorem measurable_bayesFactorLiangUnscaled (n p : ℕ) :
    Measurable (bayesFactorLiangUnscaled n p) := by
  rw [← funext (bayesFactorRobust_eq_bayesFactorLiangUnscaled n p)]
  exact measurable_bayesFactorRobust _ _ _ n p

/-- Borel measurability of `bayesFactorCG n p` in `b : ℝ`. -/
@[fun_prop]
theorem measurable_bayesFactorCG (n p : ℕ) : Measurable (bayesFactorCG n p) := by
  rw [← funext (bayesFactorRobust_eq_bayesFactorCG n p)]
  exact measurable_bayesFactorRobust _ _ _ n p

/-- Borel measurability of `bayesFactorBayarri n p` in `b : ℝ`. -/
@[fun_prop]
theorem measurable_bayesFactorBayarri (n p : ℕ) : Measurable (bayesFactorBayarri n p) := by
  rw [← funext (bayesFactorRobust_eq_bayesFactorBayarri n p)]
  exact measurable_bayesFactorRobust _ _ _ n p

/-- Borel measurability of `bayesFactorLiang n p` in `b : ℝ`. -/
@[fun_prop]
theorem measurable_bayesFactorLiang (n p : ℕ) : Measurable (bayesFactorLiang n p) := by
  rw [funext (bayesFactorLiang_def n p)]
  have hF : Measurable fun q : ℝ × ℝ ↦
      gPriorKernel n p q.1 q.2 * (1 + q.2 / (n : ℝ)) ^ (-3 / 2 : ℝ) := by fun_prop
  exact measurable_const.mul hF.stronglyMeasurable.integral_prod_right'.measurable

end PriorDensities

/-! ### Sections 4, 5 & 6: Pseudo-Distances, Asymptotic Formulas, Consistency, and Boundaries -/

section PseudoDistances

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Literal source pseudo-distance between $M_p$ and $M_0$ (with factor `1 / (2 * σ ^ 2)`). -/
def paperPseudoDistance (X : Matrix ι κ ℝ) (β : κ → ℝ) (σ : ℝ) : ℝ :=
  1 / (2 * σ ^ 2) *
    (⟪WithLp.toLp 2 (X *ᵥ β),
        (hatMatrix X - interceptProjMatrix ι).toEuclideanLin (WithLp.toLp 2 (X *ᵥ β))⟫ /
      (Fintype.card ι : ℝ))
lemma paperPseudoDistance_def (X : Matrix ι κ ℝ) (β : κ → ℝ) (σ : ℝ) :
    paperPseudoDistance X β σ =
      1 / (2 * σ ^ 2) *
        (⟪WithLp.toLp 2 (X *ᵥ β),
            (hatMatrix X - interceptProjMatrix ι).toEuclideanLin (WithLp.toLp 2 (X *ᵥ β))⟫ /
          (Fintype.card ι : ℝ)) := by rfl

/-- True noncentrality-per-observation pseudo-distance (with factor `1 / σ ^ 2`). -/
def noncentralityPseudoDistance (X : Matrix ι κ ℝ) (β : κ → ℝ) (σ : ℝ) : ℝ :=
  1 / σ ^ 2 *
    (⟪WithLp.toLp 2 (X *ᵥ β),
        (hatMatrix X - interceptProjMatrix ι).toEuclideanLin (WithLp.toLp 2 (X *ᵥ β))⟫ /
      (Fintype.card ι : ℝ))
lemma noncentralityPseudoDistance_def (X : Matrix ι κ ℝ) (β : κ → ℝ) (σ : ℝ) :
    noncentralityPseudoDistance X β σ =
      1 / σ ^ 2 *
        (⟪WithLp.toLp 2 (X *ᵥ β),
            (hatMatrix X - interceptProjMatrix ι).toEuclideanLin (WithLp.toLp 2 (X *ᵥ β))⟫ /
          (Fintype.card ι : ℝ)) := by rfl

/-- `noncentralityPseudoDistance` equals twice `paperPseudoDistance` for all `X`, `β`, and `σ`. -/
theorem noncentralityPseudoDistance_eq_two_mul_paperPseudoDistance
    (X : Matrix ι κ ℝ) (β : κ → ℝ) (σ : ℝ) :
    noncentralityPseudoDistance X β σ = 2 * paperPseudoDistance X β σ := by
  rw [noncentralityPseudoDistance_def, paperPseudoDistance_def]
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · field_simp [hσ]

/-- Squared-projection-norm identity for `noncentralityPseudoDistance`. -/
theorem noncentralityPseudoDistance_eq_proj_norm_sq {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X)
    (β : κ → ℝ) (σ : ℝ) :
    noncentralityPseudoDistance X β σ =
      1 / σ ^ 2 *
        (‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
            (WithLp.toLp 2 (X *ᵥ β))‖ ^ 2 / (Fintype.card ι : ℝ)) := by
  rw [noncentralityPseudoDistance_def, inner_hatMatrix_sub_interceptProjMatrix_eq_norm_sq hX h1]

/-- Squared-projection-norm identity for `paperPseudoDistance`. -/
theorem paperPseudoDistance_eq_proj_norm_sq {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X)
    (β : κ → ℝ) (σ : ℝ) :
    paperPseudoDistance X β σ =
      1 / (2 * σ ^ 2) *
        (‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
            (WithLp.toLp 2 (X *ᵥ β))‖ ^ 2 / (Fintype.card ι : ℝ)) := by
  rw [paperPseudoDistance_def, inner_hatMatrix_sub_interceptProjMatrix_eq_norm_sq hX h1]

/-- Nonnegativity of `noncentralityPseudoDistance` under full column rank and intercept
inclusion. -/
theorem noncentralityPseudoDistance_nonneg {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X)
    (β : κ → ℝ) (σ : ℝ) : 0 ≤ noncentralityPseudoDistance X β σ := by
  rw [noncentralityPseudoDistance_eq_proj_norm_sq hX h1]; positivity

/-- Nonnegativity of `paperPseudoDistance` under full column rank and intercept inclusion. -/
theorem paperPseudoDistance_nonneg {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X)
    (β : κ → ℝ) (σ : ℝ) : 0 ≤ paperPseudoDistance X β σ := by
  rw [paperPseudoDistance_eq_proj_norm_sq hX h1]; positivity

end PseudoDistances

section ApproxFormulas

/-- Closed-form Gamma lower-bound expression for the large-$n$ behavior of $B_{p0}^{\mathrm{L}}$. -/
def liangLowerBoundFormula (n p : ℕ) (b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (n : ℝ) ^ (-(((p : ℝ) + 3) / 2)) * b ^ (-(((n : ℝ) - 1) / 2)) *
    ((1 - b) / (2 * b)) ^ (-(((p : ℝ) + 1) / 2)) * Real.Gamma (((p : ℝ) + 1) / 2)
lemma liangLowerBoundFormula_def (n p : ℕ) (b : ℝ) :
    liangLowerBoundFormula n p b =
      (1 / 2 : ℝ) * (n : ℝ) ^ (-(((p : ℝ) + 3) / 2)) * b ^ (-(((n : ℝ) - 1) / 2)) *
        ((1 - b) / (2 * b)) ^ (-(((p : ℝ) + 1) / 2)) * Real.Gamma (((p : ℝ) + 1) / 2) := by rfl

/-- Strict positivity of `liangLowerBoundFormula n p b` for `1 ≤ n` and `0 < b < 1`. -/
theorem liangLowerBoundFormula_pos {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hb₀ : 0 < b) (hb₁ : b < 1) :
    0 < liangLowerBoundFormula n p b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1b : 0 < (1 - b) / (2 * b) := div_pos (by linarith) (by positivity)
  rw [liangLowerBoundFormula_def]
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_pos _))
    (Real.rpow_pos_of_pos hb₀ _)) (Real.rpow_pos_of_pos h1b _))
    (Real.Gamma_pos_of_pos (by positivity))

/-- Borel measurability of `liangLowerBoundFormula n p` in `b : ℝ`. -/
@[fun_prop]
theorem measurable_liangLowerBoundFormula (n p : ℕ) : Measurable (liangLowerBoundFormula n p) := by
  rw [funext (liangLowerBoundFormula_def n p)]; fun_prop

/-- Closed-form lower-incomplete-gamma approximation for $B_{p0}^{\mathrm{B}}(b)$. -/
def bayarriApproxFormula (n p : ℕ) (b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((n : ℝ) ^ (-((p : ℝ) / 2)) / ((p : ℝ) + 1) ^ (1 / 2 : ℝ)) *
    b ^ (-(((n : ℝ) - 1) / 2)) * ((1 - b) / (2 * b)) ^ (-(((p : ℝ) + 1) / 2)) *
    TauCeti.lowerIncompleteGamma (((p : ℝ) + 1) / 2) ((1 - b) / b * (((p : ℝ) + 1) / 2))
lemma bayarriApproxFormula_def (n p : ℕ) (b : ℝ) :
    bayarriApproxFormula n p b =
      (1 / 2 : ℝ) * ((n : ℝ) ^ (-((p : ℝ) / 2)) / ((p : ℝ) + 1) ^ (1 / 2 : ℝ)) *
        b ^ (-(((n : ℝ) - 1) / 2)) * ((1 - b) / (2 * b)) ^ (-(((p : ℝ) + 1) / 2)) *
        TauCeti.lowerIncompleteGamma (((p : ℝ) + 1) / 2)
          ((1 - b) / b * (((p : ℝ) + 1) / 2)) := by rfl

/-- Strict positivity of `bayarriApproxFormula n p b` for `1 ≤ n` and `0 < b < 1`. -/
theorem bayarriApproxFormula_pos {n p : ℕ} {b : ℝ} (hn : 1 ≤ n) (hb₀ : 0 < b) (hb₁ : b < 1) :
    0 < bayarriApproxFormula n p b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1b : 0 < (1 - b) / (2 * b) := div_pos (by linarith) (by positivity)
  have hs : (0 : ℝ) < ((p : ℝ) + 1) / 2 := by positivity
  have hx : 0 < (1 - b) / b * (((p : ℝ) + 1) / 2) := mul_pos (div_pos (by linarith) hb₀) hs
  have hgam : 0 < TauCeti.lowerIncompleteGamma (((p : ℝ) + 1) / 2)
      ((1 - b) / b * (((p : ℝ) + 1) / 2)) := by
    simpa using TauCeti.strictMonoOn_lowerIncompleteGamma hs (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr hx.le) hx
  rw [bayarriApproxFormula_def]
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
    (div_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos (by positivity) _)))
    (Real.rpow_pos_of_pos hb₀ _)) (Real.rpow_pos_of_pos h1b _)) hgam

/-- Borel measurability of `bayarriApproxFormula n p` in `b : ℝ`. -/
@[fun_prop]
theorem measurable_bayarriApproxFormula (n p : ℕ) : Measurable (bayarriApproxFormula n p) := by
  rw [funext (bayarriApproxFormula_def n p)]; fun_prop

end ApproxFormulas

section PosteriorAndConsistency

/-- Equal-prior posterior probability $P(M_0 \mid \mathcal{B}_{p0}) = (1 + B_{p0})^{-1}$. -/
def posteriorProbNull (bf : ℝ) : ℝ := (1 + bf)⁻¹
lemma posteriorProbNull_def (bf : ℝ) : posteriorProbNull bf = (1 + bf)⁻¹ := by rfl
@[simp, grind =] lemma posteriorProbNull_apply (bf : ℝ) : posteriorProbNull bf = (1 + bf)⁻¹ :=
  by rfl

/-- Divergence in probability to $+\infty$ along a filter `l` with respect to measure `P`. -/
def TendstoInProbToInfty {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ι → Ω → ℝ) (l : Filter ι) : Prop :=
  ∀ M : ℝ, Tendsto (fun k ↦ P {ω | Z k ω ≤ M}) l (𝓝 0)
lemma tendstoInProbToInfty_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ι → Ω → ℝ) (l : Filter ι) :
    TendstoInProbToInfty P Z l = ∀ M : ℝ, Tendsto (fun k ↦ P {ω | Z k ω ≤ M}) l (𝓝 0) := by rfl
@[simp, grind =] lemma tendstoInProbToInfty_iff {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ι → Ω → ℝ) (l : Filter ι) :
    TendstoInProbToInfty P Z l ↔ ∀ M : ℝ, Tendsto (fun k ↦ P {ω | Z k ω ≤ M}) l (𝓝 0) := by rfl

/-- Upward a.e. comparison principle for `TendstoInProbToInfty`. -/
theorem TendstoInProbToInfty.mono {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : ι → Ω → ℝ} {l : Filter ι}
    (hZ₁ : TendstoInProbToInfty P Z₁ l) (hle : ∀ᶠ k in l, ∀ᵐ ω ∂P, Z₁ k ω ≤ Z₂ k ω) :
    TendstoInProbToInfty P Z₂ l := fun M ↦ by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hZ₁ M)
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hle] with k hk
  exact measure_mono_ae (hk.mono fun ω hω hM ↦ hω.trans hM)

/-- Consistency of a sequence of Bayes factors `BF` under the null model. -/
def IsConsistentUnderNull {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (BF : ℕ → Ω → ℝ) : Prop := TendstoInMeasure P BF atTop 0
lemma isConsistentUnderNull_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (BF : ℕ → Ω → ℝ) : IsConsistentUnderNull P BF = TendstoInMeasure P BF atTop 0 := by rfl
@[simp] lemma isConsistentUnderNull_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (BF : ℕ → Ω → ℝ) : IsConsistentUnderNull P BF ↔ TendstoInMeasure P BF atTop 0 := by rfl

/-- Consistency of a sequence of Bayes factors `BF` under the alternative model. -/
def IsConsistentUnderAlt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (BF : ℕ → Ω → ℝ) : Prop := TendstoInProbToInfty P BF atTop
lemma isConsistentUnderAlt_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (BF : ℕ → Ω → ℝ) : IsConsistentUnderAlt P BF = TendstoInProbToInfty P BF atTop := by rfl
@[simp] lemma isConsistentUnderAlt_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (BF : ℕ → Ω → ℝ) : IsConsistentUnderAlt P BF ↔ TendstoInProbToInfty P BF atTop := by rfl

end PosteriorAndConsistency

section InconsistencySetsAndBoundaries

/-- Literal source inconsistency region $S^{\mathrm{IP}}$ for `(r, δ) : ℝ × ℝ`. -/
def paperInconsistencySetIP : Set (ℝ × ℝ) :=
  {q | 1 < q.1 ∧ 0 ≤ q.2 ∧ (1 + q.1) ^ (q.1 - 1) * (1 + (q.1 - 1) / (1 + q.2)) ^ (-q.1) ≤ 1}
lemma paperInconsistencySetIP_def :
    paperInconsistencySetIP =
      {q | 1 < q.1 ∧ 0 ≤ q.2 ∧
        (1 + q.1) ^ (q.1 - 1) * (1 + (q.1 - 1) / (1 + q.2)) ^ (-q.1) ≤ 1} := by rfl
@[simp, grind =] lemma mem_paperInconsistencySetIP_iff (q : ℝ × ℝ) :
    q ∈ paperInconsistencySetIP ↔
      1 < q.1 ∧ 0 ≤ q.2 ∧
        (1 + q.1) ^ (q.1 - 1) * (1 + (q.1 - 1) / (1 + q.2)) ^ (-q.1) ≤ 1 := by rfl

/-- Literal source inconsistency region $S^{\mathrm{IPho}}$ for `(r, δ) : ℝ × ℝ`. -/
def paperInconsistencySetIPH : Set (ℝ × ℝ) :=
  {q | 1 < q.1 ∧ 0 ≤ q.2 ∧
    (1 + 2 * q.1) ^ (q.1 - 1) * (1 + 2 * (q.1 - 1) / (1 + q.2)) ^ (-q.1) ≤ 1}
lemma paperInconsistencySetIPH_def :
    paperInconsistencySetIPH =
      {q | 1 < q.1 ∧ 0 ≤ q.2 ∧
        (1 + 2 * q.1) ^ (q.1 - 1) * (1 + 2 * (q.1 - 1) / (1 + q.2)) ^ (-q.1) ≤ 1} := by rfl
@[simp, grind =] lemma mem_paperInconsistencySetIPH_iff (q : ℝ × ℝ) :
    q ∈ paperInconsistencySetIPH ↔
      1 < q.1 ∧ 0 ≤ q.2 ∧
        (1 + 2 * q.1) ^ (q.1 - 1) * (1 + 2 * (q.1 - 1) / (1 + q.2)) ^ (-q.1) ≤ 1 := by rfl

/-- Literal source inconsistency region $S^{\mathrm{ZS}}$ for `(r, δ) : ℝ × ℝ`. -/
def paperInconsistencySetZS : Set (ℝ × ℝ) :=
  {q | 1 < q.1 ∧ 0 ≤ q.2 ∧ 1 / (q.1 * Real.exp 1) * ((1 + q.2) / (1 - 1 / q.1)) ^ (q.1 - 1) ≤ 1}
lemma paperInconsistencySetZS_def :
    paperInconsistencySetZS =
      {q | 1 < q.1 ∧ 0 ≤ q.2 ∧
        1 / (q.1 * Real.exp 1) * ((1 + q.2) / (1 - 1 / q.1)) ^ (q.1 - 1) ≤ 1} := by rfl
@[simp, grind =] lemma mem_paperInconsistencySetZS_iff (q : ℝ × ℝ) :
    q ∈ paperInconsistencySetZS ↔
      1 < q.1 ∧ 0 ≤ q.2 ∧
        1 / (q.1 * Real.exp 1) * ((1 + q.2) / (1 - 1 / q.1)) ^ (q.1 - 1) ≤ 1 := by rfl

/-- Literal source inconsistency region $S^{\mathrm{B}}$ for `(r, δ) : ℝ × ℝ`. -/
def paperInconsistencySetBayarri : Set (ℝ × ℝ) :=
  {q | 1 < q.1 ∧ 0 ≤ q.2 ∧
    (q.1 / (q.1 - 1)) ^ (q.1 - 1) * ((1 + q.2) ^ q.1 / (1 + q.2 * q.1)) * Real.exp (-1) ≤ 1}
lemma paperInconsistencySetBayarri_def :
    paperInconsistencySetBayarri =
      {q | 1 < q.1 ∧ 0 ≤ q.2 ∧
        (q.1 / (q.1 - 1)) ^ (q.1 - 1) * ((1 + q.2) ^ q.1 / (1 + q.2 * q.1)) *
          Real.exp (-1) ≤ 1} := by rfl
@[simp, grind =] lemma mem_paperInconsistencySetBayarri_iff (q : ℝ × ℝ) :
    q ∈ paperInconsistencySetBayarri ↔
      1 < q.1 ∧ 0 ≤ q.2 ∧
        (q.1 / (q.1 - 1)) ^ (q.1 - 1) * ((1 + q.2) ^ q.1 / (1 + q.2 * q.1)) *
          Real.exp (-1) ≤ 1 := by rfl

/-- Inconsistency threshold $\delta^{\mathrm{IP}}(r)$ for `bayesFactorIP`. -/
def boundaryIP (r : ℝ) : ℝ := (r - 1) / ((1 + r) ^ ((r - 1) / r) - 1) - 1
lemma boundaryIP_def (r : ℝ) : boundaryIP r = (r - 1) / ((1 + r) ^ ((r - 1) / r) - 1) - 1 := by rfl

/-- Inconsistency threshold $\delta^{\mathrm{IPH}}(r)$ for `bayesFactorIPH`. -/
def boundaryIPH (r : ℝ) : ℝ := 2 * (r - 1) / ((1 + 2 * r) ^ ((r - 1) / r) - 1) - 1
lemma boundaryIPH_def (r : ℝ) :
    boundaryIPH r = 2 * (r - 1) / ((1 + 2 * r) ^ ((r - 1) / r) - 1) - 1 := by rfl

/-- Literal source threshold $\delta^{\mathrm{ZS}}_{\mathrm{paper}}(r)$ for `bayesFactorZS`. -/
def paperBoundaryZS (r : ℝ) : ℝ := (r * Real.exp 1) ^ (1 / (r - 1)) * (1 - 1 / r) - 1
lemma paperBoundaryZS_def (r : ℝ) :
    paperBoundaryZS r = (r * Real.exp 1) ^ (1 / (r - 1)) * (1 - 1 / r) - 1 := by rfl

/-- Exact inconsistency threshold $\delta^{\mathrm{B}}_{\mathrm{true}}(r)$ for
`bayesFactorBayarri`. -/
def trueBoundaryBayarri (r : ℝ) : ℝ := (r - 1) ^ 2 / (r * (r ^ ((r - 1) / r) - 1)) - 1
lemma trueBoundaryBayarri_def (r : ℝ) :
    trueBoundaryBayarri r = (r - 1) ^ 2 / (r * (r ^ ((r - 1) / r) - 1)) - 1 := by rfl

/-- Laplace exponent governing `bayesFactorZS` at $g = \Theta(1)$ when $n / p \to r$. -/
def laplaceExpZS (r δ g : ℝ) : ℝ :=
  (r - 1) * Real.log (1 + g) - r * Real.log (1 + g * ((r - 1) / (r * (1 + δ)))) - r / g
lemma laplaceExpZS_def (r δ g : ℝ) :
    laplaceExpZS r δ g =
      (r - 1) * Real.log (1 + g) - r * Real.log (1 + g * ((r - 1) / (r * (1 + δ)))) - r / g :=
  by rfl

/-- Exact variational inconsistency threshold $\delta^{\mathrm{ZS}}_{\mathrm{true}}(r)$ for
`bayesFactorZS`. -/
def trueBoundaryZS (r : ℝ) : ℝ := sInf {δ : ℝ | 0 ≤ δ ∧ ∃ g > 0, 0 ≤ laplaceExpZS r δ g}
lemma trueBoundaryZS_def (r : ℝ) :
    trueBoundaryZS r = sInf {δ : ℝ | 0 ≤ δ ∧ ∃ g > 0, 0 ≤ laplaceExpZS r δ g} := by rfl

/-- Strict-interior inconsistency set for `bayesFactorIP`. -/
def inconsistencySetIP : Set (ℝ × ℝ) := {q | 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 < boundaryIP q.1}
lemma inconsistencySetIP_def :
    inconsistencySetIP = {q | 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 < boundaryIP q.1} := by rfl
@[simp, grind =] lemma mem_inconsistencySetIP_iff (q : ℝ × ℝ) :
    q ∈ inconsistencySetIP ↔ 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 < boundaryIP q.1 := by rfl

/-- Strict-interior inconsistency set for `bayesFactorIPH`. -/
def inconsistencySetIPH : Set (ℝ × ℝ) := {q | 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 < boundaryIPH q.1}
lemma inconsistencySetIPH_def :
    inconsistencySetIPH = {q | 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 < boundaryIPH q.1} := by rfl
@[simp, grind =] lemma mem_inconsistencySetIPH_iff (q : ℝ × ℝ) :
    q ∈ inconsistencySetIPH ↔ 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 < boundaryIPH q.1 := by rfl

/-- Strict-interior exact inconsistency set for `bayesFactorZS`. -/
def trueInconsistencySetZS : Set (ℝ × ℝ) := {q | 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 < trueBoundaryZS q.1}
lemma trueInconsistencySetZS_def :
    trueInconsistencySetZS = {q | 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 < trueBoundaryZS q.1} := by rfl
@[simp, grind =] lemma mem_trueInconsistencySetZS_iff (q : ℝ × ℝ) :
    q ∈ trueInconsistencySetZS ↔ 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 < trueBoundaryZS q.1 := by rfl

/-- Strict-interior exact inconsistency set for `bayesFactorBayarri`. -/
def trueInconsistencySetBayarri : Set (ℝ × ℝ) :=
  {q | 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 < trueBoundaryBayarri q.1}
lemma trueInconsistencySetBayarri_def :
    trueInconsistencySetBayarri = {q | 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 < trueBoundaryBayarri q.1} := by rfl
@[simp, grind =] lemma mem_trueInconsistencySetBayarri_iff (q : ℝ × ℝ) :
    q ∈ trueInconsistencySetBayarri ↔ 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 < trueBoundaryBayarri q.1 := by rfl

end InconsistencySetsAndBoundaries

end Papers.arxiv_2505_11705

end
