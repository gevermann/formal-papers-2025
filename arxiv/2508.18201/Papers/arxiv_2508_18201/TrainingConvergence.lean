module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braghadeesh Lakshminarayanan, Cristian R.
   Rojas, "On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter
   Estimation", arXiv:2508.18201 (v1), https://arxiv.org/abs/2508.18201. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2508_18201.SecondStageOls

import Mathlib.Probability.StrongLaw

/-!
# Population Limit Coefficient and Iterated Training-Phase Convergence

This module formalizes the population normal-equation limit $\bar{\boldsymbol{\beta}}$ and the
iterated training-phase convergence theorem (`\label{thm: Convergence of TS}`, Appendix A.2) of
Braghadeesh Lakshminarayanan and Cristian R. Rojas, *"On Asymptotic Analysis of the Two-Stage
Approach: Towards Data-Driven Parameter Estimation"* (`arXiv:2508.18201v1`), under standard Lean
axioms:

1. **Population Gram Matrix and Limit Coefficient**: `tsPopulationGramMatrix`,
   `tsPopulationCrossVec`, `tsLimitBeta`, `tsMultivariatePopulationCrossMatrix`, and
   `tsMultivariateLimitBeta`.
2. **Inner ($N \to \infty$) and Outer ($m \to \infty$) Almost-Sure Limits**:
   `tendsto_tsBetaHat_inner_limit_ae`, `tendsto_tsEmpiricalGramMatrix_ae`,
   `tendsto_tsEmpiricalCrossVec_ae`, `eventually_isUnit_tsSumGramMatrix_ae_of_pairwise_indepFun`,
   and `tendsto_tsBetaHat_outer_limit_ae` (note that in the iterated limit $\lim_{m \to \infty}
   \lim_{N \to \infty} \hat{\boldsymbol{\beta}}_{m, N}$, the idealized $m$-sample Gram matrix
   is almost surely invertible for eventually all $m$ via `HasInvertibleFeatureGram`).
3. **Conditional i.i.d. Disintegration and Unconditional Iterated Convergence**:
   `tendsto_firstStageCompression_ae_of_condDistrib`, `tendsto_iterated_tsBetaHat_ae_of_firstStage`,
   and `tendsto_iterated_tsBetaHat_ae`.

## Main declarations

- `Papers.«arxiv-2508.18201».tsPopulationGramMatrix`,
  `Papers.«arxiv-2508.18201».tsPopulationCrossVec`, `Papers.«arxiv-2508.18201».tsLimitBeta`,
  `Papers.«arxiv-2508.18201».tsMultivariateLimitBeta`
- `Papers.«arxiv-2508.18201».tendsto_tsBetaHat_inner_limit_ae`,
  `Papers.«arxiv-2508.18201».tendsto_tsEmpiricalGramMatrix_ae`,
  `Papers.«arxiv-2508.18201».tendsto_tsEmpiricalCrossVec_ae`,
  `Papers.«arxiv-2508.18201».tendsto_tsBetaHat_outer_limit_ae`
- `Papers.«arxiv-2508.18201».tendsto_firstStageCompression_ae_of_condDistrib`,
  `Papers.«arxiv-2508.18201».tendsto_iterated_tsBetaHat_ae_of_firstStage`,
  `Papers.«arxiv-2508.18201».tendsto_iterated_tsBetaHat_ae`

## Source correspondence

- Section 3.2.2 (`\label{eq: bar_beta}`, `\label{thm: Convergence of TS}`) and Appendix A.2
  (`\label{appendix: proof_thm_1}`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_18201

/-! ### Section 3.2.2 & Appendix A.2: Population Limit Coefficient and Theorem 1
(`\label{eq: bar_beta}`, `\label{thm: Convergence of TS}`, `\label{appendix: proof_thm_1}`) -/

/-- Population feature Gram matrix
$\mathbb{E}_{\boldsymbol{\theta} \sim \pi}[\boldsymbol{J}(\boldsymbol{h}^{(\boldsymbol{\theta})}
(\boldsymbol{\gamma}_n)) \boldsymbol{J}(\boldsymbol{h}^{(\boldsymbol{\theta})}
(\boldsymbol{\gamma}_n))^{\top}] \in \mathbb{R}^{p \times p}$. -/
def tsPopulationGramMatrix {Θ : Type*} [MeasurableSpace Θ] {n p : ℕ} (π : Measure Θ)
    (P_model : Θ → Measure ℝ) (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ := Matrix.of fun r s ↦
  ∫ θ, J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s ∂π
/-- Unfolding of `tsPopulationGramMatrix`. -/
theorem tsPopulationGramMatrix_def {Θ : Type*} [MeasurableSpace Θ] {n p : ℕ} (π : Measure Θ)
    (P_model : Θ → Measure ℝ) (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) :
    tsPopulationGramMatrix π P_model J = Matrix.of fun r s ↦
      ∫ θ, J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s ∂π := rfl
@[simp, grind =] theorem tsPopulationGramMatrix_apply {Θ : Type*} [MeasurableSpace Θ] {n p : ℕ}
    (π : Measure Θ) (P_model : Θ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (r s : Fin p) :
    tsPopulationGramMatrix π P_model J r s =
      ∫ θ, J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s ∂π := rfl

/-- `tsPopulationGramMatrix π P_model J` is symmetric. -/
theorem tsPopulationGramMatrix_isSymm {Θ : Type*} [MeasurableSpace Θ] {n p : ℕ} (π : Measure Θ)
    (P_model : Θ → Measure ℝ) (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) :
    (tsPopulationGramMatrix π P_model J).IsSymm := by
  ext r s; simp only [transpose_apply, tsPopulationGramMatrix_apply]
  exact integral_congr_ae (ae_of_all π fun _ ↦ mul_comm _ _)

/-- `HasInvertibleFeatureGram π P_model J` is equivalent to
`IsUnit (tsPopulationGramMatrix π P_model J)`. -/
theorem hasInvertibleFeatureGram_iff_isUnit_tsPopulationGramMatrix {Θ : Type*} [MeasurableSpace Θ]
    {n p : ℕ} (π : Measure Θ) (P_model : Θ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) :
    HasInvertibleFeatureGram π P_model J ↔ IsUnit (tsPopulationGramMatrix π P_model J) := Iff.rfl

/-- `HasInvertibleFeatureGram π P_model J` is equivalent to
`IsUnit (tsPopulationGramMatrix π P_model J).det`. -/
theorem hasInvertibleFeatureGram_iff_isUnit_det {Θ : Type*} [MeasurableSpace Θ] {n p : ℕ}
    (π : Measure Θ) (P_model : Θ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) :
    HasInvertibleFeatureGram π P_model J ↔ IsUnit (tsPopulationGramMatrix π P_model J).det := by
  rw [hasInvertibleFeatureGram_iff_isUnit_tsPopulationGramMatrix, Matrix.isUnit_iff_isUnit_det]

/-- Population feature-parameter cross-moment vector
$\mathbb{E}_{\theta \sim \pi}[\theta \, \boldsymbol{J}(\boldsymbol{h}^{(\theta)}
(\boldsymbol{\gamma}_n))] \in \mathbb{R}^p$. -/
def tsPopulationCrossVec {n p : ℕ} (π : Measure ℝ) (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) : Fin p → ℝ :=
  fun r ↦ ∫ θ, θ * J (targetQuantileVec n (P_model θ)) r ∂π
/-- Unfolding of `tsPopulationCrossVec`. -/
theorem tsPopulationCrossVec_def {n p : ℕ} (π : Measure ℝ) (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) :
    tsPopulationCrossVec π P_model J =
      fun r ↦ ∫ θ, θ * J (targetQuantileVec n (P_model θ)) r ∂π := rfl
@[simp, grind =] theorem tsPopulationCrossVec_apply {n p : ℕ} (π : Measure ℝ)
    (P_model : ℝ → Measure ℝ) (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (r : Fin p) : tsPopulationCrossVec π P_model J r =
      ∫ θ, θ * J (targetQuantileVec n (P_model θ)) r ∂π := rfl

/-- **Population limit coefficient vector** $\bar{\boldsymbol{\beta}} \in \mathbb{R}^p$, defined as
the inverse population Gram matrix applied to `tsPopulationCrossVec π P_model J`. -/
def tsLimitBeta {n p : ℕ} (π : Measure ℝ) (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 ((tsPopulationGramMatrix π P_model J)⁻¹ *ᵥ tsPopulationCrossVec π P_model J)
/-- Unfolding of `tsLimitBeta`. -/
theorem tsLimitBeta_def {n p : ℕ} (π : Measure ℝ) (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) : tsLimitBeta π P_model J =
      WithLp.toLp 2 ((tsPopulationGramMatrix π P_model J)⁻¹ *ᵥ tsPopulationCrossVec π P_model J) :=
  rfl
@[simp, grind =] theorem tsLimitBeta_apply {n p : ℕ} (π : Measure ℝ) (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (r : Fin p) :
    tsLimitBeta π P_model J r =
      ((tsPopulationGramMatrix π P_model J)⁻¹ *ᵥ tsPopulationCrossVec π P_model J) r := rfl

/-- Multivariate population cross-moment matrix
$\mathbb{E}_{\boldsymbol{\theta} \sim \pi}[\boldsymbol{J}(\boldsymbol{h}^{(\boldsymbol{\theta})}
(\boldsymbol{\gamma}_n)) \boldsymbol{\theta}^{\top}] \in \mathbb{R}^{p \times d}$. -/
def tsMultivariatePopulationCrossMatrix {n p d : ℕ} (π : Measure (EuclideanSpace ℝ (Fin d)))
    (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin d) ℝ :=
  Matrix.of fun r l ↦ ∫ θ, θ l * J (targetQuantileVec n (P_model θ)) r ∂π
/-- Unfolding of `tsMultivariatePopulationCrossMatrix`. -/
theorem tsMultivariatePopulationCrossMatrix_def {n p d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d))) (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) :
    tsMultivariatePopulationCrossMatrix π P_model J =
      Matrix.of fun r l ↦ ∫ θ, θ l * J (targetQuantileVec n (P_model θ)) r ∂π := rfl
@[simp, grind =] theorem tsMultivariatePopulationCrossMatrix_apply {n p d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d))) (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (r : Fin p) (l : Fin d) :
    tsMultivariatePopulationCrossMatrix π P_model J r l =
      ∫ θ, θ l * J (targetQuantileVec n (P_model θ)) r ∂π := rfl

/-- **Multivariate population limit coefficient matrix** $\bar{\boldsymbol{B}} \in
\mathbb{R}^{p \times d}$, `(tsPopulationGramMatrix π P_model J)⁻¹ *
tsMultivariatePopulationCrossMatrix π P_model J`. -/
def tsMultivariateLimitBeta {n p d : ℕ} (π : Measure (EuclideanSpace ℝ (Fin d)))
    (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin d) ℝ :=
  (tsPopulationGramMatrix π P_model J)⁻¹ * tsMultivariatePopulationCrossMatrix π P_model J
/-- Unfolding of `tsMultivariateLimitBeta`. -/
theorem tsMultivariateLimitBeta_def {n p d : ℕ} (π : Measure (EuclideanSpace ℝ (Fin d)))
    (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) :
    tsMultivariateLimitBeta π P_model J =
      (tsPopulationGramMatrix π P_model J)⁻¹ * tsMultivariatePopulationCrossMatrix π P_model J :=
  rfl
@[simp, grind =] theorem tsMultivariateLimitBeta_apply {n p d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d))) (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (r : Fin p) (l : Fin d) :
    tsMultivariateLimitBeta π P_model J r l = ((tsPopulationGramMatrix π P_model J)⁻¹ *
      tsMultivariatePopulationCrossMatrix π P_model J) r l := rfl

/-- If `A k → A_lim` along `l` with `IsUnit A_lim`, then `(A k)⁻¹ → A_lim⁻¹` along `l`. -/
theorem tendsto_matrix_inv {α : Type*} {p : ℕ} {l : Filter α} {A : α → Matrix (Fin p) (Fin p) ℝ}
    {A_lim : Matrix (Fin p) (Fin p) ℝ} (h_tend : Tendsto A l (𝓝 A_lim)) (h_unit : IsUnit A_lim) :
    Tendsto (fun k ↦ (A k)⁻¹) l (𝓝 A_lim⁻¹) := by
  have h_det_ne : A_lim.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A_lim).mp h_unit)
  have h_inv_det : Tendsto (fun k ↦ Ring.inverse (A k).det) l (𝓝 (Ring.inverse A_lim.det)) := by
    simp_rw [Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det.tendsto A_lim).comp h_tend).inv₀ h_det_ne
  simpa only [← Matrix.inv_def, Function.comp_apply, id_eq] using
    h_inv_det.smul ((continuous_id.matrix_adjugate.tendsto A_lim).comp h_tend)

/-- If `A k → A_lim` along `l` with `IsUnit A_lim`, then `IsUnit (A k)` holds eventually. -/
theorem eventually_isUnit_matrix {α : Type*} {p : ℕ} {l : Filter α}
    {A : α → Matrix (Fin p) (Fin p) ℝ} {A_lim : Matrix (Fin p) (Fin p) ℝ}
    (h_tend : Tendsto A l (𝓝 A_lim)) (h_unit : IsUnit A_lim) : ∀ᶠ k in l, IsUnit (A k) := by
  have h_det_ne : A_lim.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A_lim).mp h_unit)
  filter_upwards [((continuous_id.matrix_det.tendsto A_lim).comp h_tend).eventually_ne h_det_ne]
    with k hk using (Matrix.isUnit_iff_isUnit_det (A k)).mpr (isUnit_iff_ne_zero.mpr hk)

/-- If `A k → A_lim` and `v k → v_lim` along `l`, then `A k *ᵥ v k → A_lim *ᵥ v_lim` along `l`. -/
theorem tendsto_matrix_mulVec {α : Type*} {p q : ℕ} {l : Filter α}
    {A : α → Matrix (Fin p) (Fin q) ℝ} {A_lim : Matrix (Fin p) (Fin q) ℝ} {v : α → Fin q → ℝ}
    {v_lim : Fin q → ℝ} (hA : Tendsto A l (𝓝 A_lim)) (hv : Tendsto v l (𝓝 v_lim)) :
    Tendsto (fun k ↦ A k *ᵥ v k) l (𝓝 (A_lim *ᵥ v_lim)) := by
  refine tendsto_pi_nhds.mpr fun r ↦ ?_; simp only [mulVec, dotProduct]
  exact tendsto_finsetSum _ fun s _ ↦
    ((((continuous_apply s).comp (continuous_apply r)).tendsto A_lim).comp hA).mul
      (((continuous_apply s).tendsto v_lim).comp hv)

/-- If `Φ N i → Φ_star i` along `l` for every `i`, then `tsSumGramMatrix (Φ N)` converges to
`tsSumGramMatrix Φ_star`. -/
theorem tendsto_tsSumGramMatrix {α : Type*} {m p : ℕ} {l : Filter α}
    {Φ : α → Fin m → EuclideanSpace ℝ (Fin p)} {Φ_star : Fin m → EuclideanSpace ℝ (Fin p)}
    (hΦ : ∀ i : Fin m, Tendsto (fun N ↦ Φ N i) l (𝓝 (Φ_star i))) :
    Tendsto (fun N ↦ tsSumGramMatrix (Φ N)) l (𝓝 (tsSumGramMatrix Φ_star)) := by
  refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ ?_
  simp only [tsSumGramMatrix_apply]
  exact tendsto_finsetSum _ fun i _ ↦
    (((EuclideanSpace.proj r).continuous.tendsto (Φ_star i)).comp (hΦ i)).mul
      (((EuclideanSpace.proj s).continuous.tendsto (Φ_star i)).comp (hΦ i))

/-- If `Φ N i → Φ_star i` along `l` for every `i`, then `tsSumCrossVec (Φ N) θ_tr` converges to
`tsSumCrossVec Φ_star θ_tr`. -/
theorem tendsto_tsSumCrossVec {α : Type*} {m p : ℕ} {l : Filter α}
    {Φ : α → Fin m → EuclideanSpace ℝ (Fin p)} {Φ_star : Fin m → EuclideanSpace ℝ (Fin p)}
    (θ_tr : Fin m → ℝ) (hΦ : ∀ i : Fin m, Tendsto (fun N ↦ Φ N i) l (𝓝 (Φ_star i))) :
    Tendsto (fun N ↦ tsSumCrossVec (Φ N) θ_tr) l (𝓝 (tsSumCrossVec Φ_star θ_tr)) := by
  refine tendsto_pi_nhds.mpr fun r ↦ ?_; simp only [tsSumCrossVec_apply]
  exact tendsto_finsetSum _ fun i _ ↦
    tendsto_const_nhds.mul (((EuclideanSpace.proj r).continuous.tendsto (Φ_star i)).comp (hΦ i))

/-- If `Φ N i → Φ_star i` for each `i` and `tsSumGramMatrix Φ_star` is invertible, then
`tsBetaHat (Φ N) θ_tr → tsBetaHat Φ_star θ_tr`. -/
theorem tendsto_tsBetaHat_of_tendsto {α : Type*} {m p : ℕ} {l : Filter α}
    {Φ : α → Fin m → EuclideanSpace ℝ (Fin p)} {Φ_star : Fin m → EuclideanSpace ℝ (Fin p)}
    (θ_tr : Fin m → ℝ) (hΦ : ∀ i : Fin m, Tendsto (fun N ↦ Φ N i) l (𝓝 (Φ_star i)))
    (h_unit : IsUnit (tsSumGramMatrix Φ_star)) :
    Tendsto (fun N ↦ tsBetaHat (Φ N) θ_tr) l (𝓝 (tsBetaHat Φ_star θ_tr)) :=
  ((EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.tendsto _).comp
    (tendsto_matrix_mulVec (tendsto_matrix_inv (tendsto_tsSumGramMatrix hΦ) h_unit)
      (tendsto_tsSumCrossVec θ_tr hΦ))

/-- **Almost-sure inner limit $N \to \infty$ of `tsBetaHat` at fixed training size $m$.** If each
`Φ N i ω` converges almost surely to `Φ_star i ω` and `tsSumGramMatrix (fun i ↦ Φ_star i ω)` is
almost surely invertible, `tsBetaHat` converges almost surely to its idealized `m`-sample value. -/
theorem tendsto_tsBetaHat_inner_limit_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m p : ℕ}
    {Φ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin p)} {Φ_star : Fin m → Ω → EuclideanSpace ℝ (Fin p)}
    (θ_tr : Fin m → Ω → ℝ)
    (hΦ : ∀ i : Fin m, ∀ᵐ ω ∂P, Tendsto (fun N ↦ Φ N i ω) atTop (𝓝 (Φ_star i ω)))
    (h_unit : ∀ᵐ ω ∂P, IsUnit (tsSumGramMatrix (fun i ↦ Φ_star i ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ tsBetaHat (fun i ↦ Φ N i ω) (fun i ↦ θ_tr i ω)) atTop
      (𝓝 (tsBetaHat (fun i ↦ Φ_star i ω) (fun i ↦ θ_tr i ω))) := by
  filter_upwards [ae_all_iff.mpr hΦ, h_unit] with ω hΦω h_unitω
  exact tendsto_tsBetaHat_of_tendsto (fun i ↦ θ_tr i ω) hΦω h_unitω

private theorem tendsto_empirical_mean_ae_of_pairwise_indepFun
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] (P : Measure Ω) {θ_tilde : ℕ → Ω → Θ}
    (h_indep : Pairwise (fun i j ↦ θ_tilde i ⟂ᵢ[P] θ_tilde j))
    (h_ident : ∀ i, IdentDistrib (θ_tilde i) (θ_tilde 0) P P) {g : Θ → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable g (P.map (θ_tilde 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, g (θ_tilde i ω)) atTop
      (𝓝 (∫ θ, g θ ∂(P.map (θ_tilde 0)))) := by
  let Z : ℕ → Ω → ℝ := fun i ω ↦ g (θ_tilde i ω)
  have hθ0 : AEMeasurable (θ_tilde 0) P := (h_ident 0).aemeasurable_fst
  have hZ0 : Integrable (Z 0) P :=
    (integrable_map_measure hg_int.aestronglyMeasurable hθ0).mp hg_int
  have h_mean : P[Z 0] = ∫ θ, g θ ∂(P.map (θ_tilde 0)) :=
    (integral_map hθ0 hg_int.aestronglyMeasurable).symm
  filter_upwards [strong_law_ae_real Z hZ0 (fun i j hij ↦ (h_indep hij).comp hg_meas hg_meas)
    (fun i ↦ (h_ident i).comp hg_meas)] with ω hω
  rw [← h_mean]; exact hω.congr fun m ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω) m, div_eq_inv_mul]

/-- **Strong Law of Large Numbers for `tsEmpiricalGramMatrix` under pairwise independence.** For
pairwise independent, identically distributed draws `θ_tilde` with integrable feature products,
`tsEmpiricalGramMatrix` converges almost surely to `tsPopulationGramMatrix` as `m → ∞`. -/
theorem tendsto_tsEmpiricalGramMatrix_ae_of_pairwise_indepFun
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] (P : Measure Ω) {n p : ℕ}
    (P_model : Θ → Measure ℝ) (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    {θ_tilde : ℕ → Ω → Θ} (h_indep : Pairwise (fun i j ↦ θ_tilde i ⟂ᵢ[P] θ_tilde j))
    (h_ident : ∀ i, IdentDistrib (θ_tilde i) (θ_tilde 0) P P)
    (h_meas : ∀ r : Fin p, Measurable (fun θ : Θ ↦ J (targetQuantileVec n (P_model θ)) r))
    (h_int : ∀ r s : Fin p, Integrable (fun θ : Θ ↦
      J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s)
      (P.map (θ_tilde 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦
      tsEmpiricalGramMatrix (fun i : Fin m ↦ J (targetQuantileVec n (P_model (θ_tilde i ω)))))
      atTop (𝓝 (tsPopulationGramMatrix (P.map (θ_tilde 0)) P_model J)) := by
  have h_entry : ∀ r s : Fin p, ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦
      tsEmpiricalGramMatrix (fun i : Fin m ↦ J (targetQuantileVec n (P_model (θ_tilde i ω)))) r s)
      atTop (𝓝 (tsPopulationGramMatrix (P.map (θ_tilde 0)) P_model J r s)) := fun r s ↦
    tendsto_empirical_mean_ae_of_pairwise_indepFun P h_indep h_ident
      ((h_meas r).mul (h_meas s)) (h_int r s)
  filter_upwards [ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun s ↦ h_entry r s] with ω hω
  exact tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ hω r s

/-- **Strong Law of Large Numbers for `tsEmpiricalGramMatrix` for i.i.d. parameter draws.** For
i.i.d. draws `θ_tilde` with integrable feature products, `tsEmpiricalGramMatrix` converges almost
surely to `tsPopulationGramMatrix (P.map (θ_tilde 0)) P_model J` as `m → ∞`. -/
theorem tendsto_tsEmpiricalGramMatrix_ae {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (P : Measure Ω) {n p : ℕ} (P_model : Θ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) {θ_tilde : ℕ → Ω → Θ}
    (h_indep : iIndepFun θ_tilde P) (h_ident : ∀ i, IdentDistrib (θ_tilde i) (θ_tilde 0) P P)
    (h_meas : ∀ r : Fin p, Measurable (fun θ : Θ ↦ J (targetQuantileVec n (P_model θ)) r))
    (h_int : ∀ r s : Fin p, Integrable (fun θ : Θ ↦
      J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s)
      (P.map (θ_tilde 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦
      tsEmpiricalGramMatrix (fun i : Fin m ↦ J (targetQuantileVec n (P_model (θ_tilde i ω)))))
      atTop (𝓝 (tsPopulationGramMatrix (P.map (θ_tilde 0)) P_model J)) :=
  tendsto_tsEmpiricalGramMatrix_ae_of_pairwise_indepFun P P_model J
    (fun _ _ hij ↦ h_indep.indepFun hij) h_ident h_meas h_int

/-- **Strong Law of Large Numbers for `tsEmpiricalCrossVec` under pairwise independence.** For
pairwise independent, identically distributed scalar draws `θ_tilde` with integrable cross-moments,
`tsEmpiricalCrossVec` converges almost surely to `tsPopulationCrossVec` as `m → ∞`. -/
theorem tendsto_tsEmpiricalCrossVec_ae_of_pairwise_indepFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n p : ℕ} (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) {θ_tilde : ℕ → Ω → ℝ}
    (h_indep : Pairwise (fun i j ↦ θ_tilde i ⟂ᵢ[P] θ_tilde j))
    (h_ident : ∀ i, IdentDistrib (θ_tilde i) (θ_tilde 0) P P)
    (h_meas : ∀ r : Fin p, Measurable (fun θ : ℝ ↦ J (targetQuantileVec n (P_model θ)) r))
    (h_int : ∀ r : Fin p, Integrable
      (fun θ : ℝ ↦ θ * J (targetQuantileVec n (P_model θ)) r) (P.map (θ_tilde 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ tsEmpiricalCrossVec
      (fun i : Fin m ↦ J (targetQuantileVec n (P_model (θ_tilde i ω))))
      (fun i : Fin m ↦ θ_tilde i ω))
      atTop (𝓝 (tsPopulationCrossVec (P.map (θ_tilde 0)) P_model J)) := by
  have h_entry : ∀ r : Fin p, ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ tsEmpiricalCrossVec
      (fun i : Fin m ↦ J (targetQuantileVec n (P_model (θ_tilde i ω))))
      (fun i : Fin m ↦ θ_tilde i ω) r)
      atTop (𝓝 (tsPopulationCrossVec (P.map (θ_tilde 0)) P_model J r)) := fun r ↦
    tendsto_empirical_mean_ae_of_pairwise_indepFun P h_indep h_ident
      (measurable_id.mul (h_meas r)) (h_int r)
  filter_upwards [ae_all_iff.mpr h_entry] with ω hω using tendsto_pi_nhds.mpr hω

/-- **Strong Law of Large Numbers for `tsEmpiricalCrossVec` for i.i.d. parameter draws.** For
i.i.d. scalar draws `θ_tilde` with integrable cross-moments, `tsEmpiricalCrossVec` converges almost
surely to `tsPopulationCrossVec (P.map (θ_tilde 0)) P_model J` as `m → ∞`. -/
theorem tendsto_tsEmpiricalCrossVec_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (P_model : ℝ → Measure ℝ) (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    {θ_tilde : ℕ → Ω → ℝ} (h_indep : iIndepFun θ_tilde P)
    (h_ident : ∀ i, IdentDistrib (θ_tilde i) (θ_tilde 0) P P)
    (h_meas : ∀ r : Fin p, Measurable (fun θ : ℝ ↦ J (targetQuantileVec n (P_model θ)) r))
    (h_int : ∀ r : Fin p, Integrable
      (fun θ : ℝ ↦ θ * J (targetQuantileVec n (P_model θ)) r) (P.map (θ_tilde 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦
      tsEmpiricalCrossVec (fun i : Fin m ↦ J (targetQuantileVec n (P_model (θ_tilde i ω))))
        (fun i : Fin m ↦ θ_tilde i ω))
      atTop (𝓝 (tsPopulationCrossVec (P.map (θ_tilde 0)) P_model J)) :=
  tendsto_tsEmpiricalCrossVec_ae_of_pairwise_indepFun P P_model J
    (fun _ _ hij ↦ h_indep.indepFun hij) h_ident h_meas h_int

/-- Under pairwise independent, identically distributed draws `θ_tilde` and
`HasInvertibleFeatureGram`, the idealized `m`-sample Gram matrix is almost surely invertible for all
sufficiently large `m`. -/
theorem eventually_isUnit_tsSumGramMatrix_ae_of_pairwise_indepFun
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] (P : Measure Ω) {n p : ℕ}
    (P_model : Θ → Measure ℝ) (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    {θ_tilde : ℕ → Ω → Θ} (h_indep : Pairwise (fun i j ↦ θ_tilde i ⟂ᵢ[P] θ_tilde j))
    (h_ident : ∀ i, IdentDistrib (θ_tilde i) (θ_tilde 0) P P)
    (h_meas : ∀ r : Fin p, Measurable (fun θ : Θ ↦ J (targetQuantileVec n (P_model θ)) r))
    (h_int : ∀ r s : Fin p, Integrable (fun θ : Θ ↦
      J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s)
      (P.map (θ_tilde 0)))
    (h_gram : HasInvertibleFeatureGram (P.map (θ_tilde 0)) P_model J) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      IsUnit (tsSumGramMatrix
        (fun i : Fin m ↦ J (targetQuantileVec n (P_model (θ_tilde i ω))))) := by
  filter_upwards [tendsto_tsEmpiricalGramMatrix_ae_of_pairwise_indepFun P P_model J
    h_indep h_ident h_meas h_int] with ω h_tend
  filter_upwards [eventually_isUnit_matrix h_tend h_gram, eventually_gt_atTop 0] with m hm_u hm_p
  exact (isUnit_tsSumGramMatrix_iff_isUnit_tsEmpiricalGramMatrix hm_p _).mpr hm_u

/-- **Almost-sure outer limit $m \to \infty$ of the idealized OLS estimator under pairwise
independence.** Under integrable Gram and cross moments and `HasInvertibleFeatureGram`, `tsBetaHat`
on population target quantiles converges almost surely to `tsLimitBeta` as `m → ∞`. -/
theorem tendsto_tsBetaHat_outer_limit_ae_of_pairwise_indepFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n p : ℕ} (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) {θ_tilde : ℕ → Ω → ℝ}
    (h_indep : Pairwise (fun i j ↦ θ_tilde i ⟂ᵢ[P] θ_tilde j))
    (h_ident : ∀ i, IdentDistrib (θ_tilde i) (θ_tilde 0) P P)
    (h_meas : ∀ r : Fin p, Measurable (fun θ : ℝ ↦ J (targetQuantileVec n (P_model θ)) r))
    (h_int_gram : ∀ r s : Fin p, Integrable (fun θ : ℝ ↦
      J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s)
      (P.map (θ_tilde 0)))
    (h_int_cross : ∀ r : Fin p, Integrable
      (fun θ : ℝ ↦ θ * J (targetQuantileVec n (P_model θ)) r) (P.map (θ_tilde 0)))
    (h_gram : HasInvertibleFeatureGram (P.map (θ_tilde 0)) P_model J) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦
      tsBetaHat (fun i : Fin m ↦ J (targetQuantileVec n (P_model (θ_tilde i ω))))
        (fun i : Fin m ↦ θ_tilde i ω))
      atTop (𝓝 (tsLimitBeta (P.map (θ_tilde 0)) P_model J)) := by
  filter_upwards [tendsto_tsEmpiricalGramMatrix_ae_of_pairwise_indepFun P P_model J h_indep h_ident
    h_meas h_int_gram, tendsto_tsEmpiricalCrossVec_ae_of_pairwise_indepFun P P_model J h_indep
    h_ident h_meas h_int_cross] with ω hGω hCω
  refine (((EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.tendsto _).comp
    (tendsto_matrix_mulVec (tendsto_matrix_inv hGω h_gram) hCω)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (tsBetaHat_eq_empirical_inv_mulVec hm _ _).symm

/-- **Almost-sure outer limit $m \to \infty$ of the idealized OLS estimator for i.i.d. draws.** For
i.i.d. scalar draws `θ_tilde` with integrable Gram and cross moments and `HasInvertibleFeatureGram`,
`tsBetaHat` on population target quantiles converges almost surely to `tsLimitBeta` as `m → ∞`. -/
theorem tendsto_tsBetaHat_outer_limit_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (P_model : ℝ → Measure ℝ) (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    {θ_tilde : ℕ → Ω → ℝ} (h_indep : iIndepFun θ_tilde P)
    (h_ident : ∀ i, IdentDistrib (θ_tilde i) (θ_tilde 0) P P)
    (h_meas : ∀ r : Fin p, Measurable (fun θ : ℝ ↦ J (targetQuantileVec n (P_model θ)) r))
    (h_int_gram : ∀ r s : Fin p, Integrable (fun θ : ℝ ↦
      J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s)
      (P.map (θ_tilde 0)))
    (h_int_cross : ∀ r : Fin p, Integrable
      (fun θ : ℝ ↦ θ * J (targetQuantileVec n (P_model θ)) r) (P.map (θ_tilde 0)))
    (h_gram : HasInvertibleFeatureGram (P.map (θ_tilde 0)) P_model J) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦
      tsBetaHat (fun i : Fin m ↦ J (targetQuantileVec n (P_model (θ_tilde i ω))))
        (fun i : Fin m ↦ θ_tilde i ω))
      atTop (𝓝 (tsLimitBeta (P.map (θ_tilde 0)) P_model J)) :=
  tendsto_tsBetaHat_outer_limit_ae_of_pairwise_indepFun P P_model J
    (fun _ _ hij ↦ h_indep.indepFun hij) h_ident h_meas h_int_gram h_int_cross h_gram

/-- **Conditional i.i.d. almost-sure convergence of the first-stage quantile compression vector.**
If conditional on `θ_tilde : Ω → Θ`, `Y` has regular conditional distribution
`Measure.infinitePi (fun _ ↦ P_model θ)` for `(P.map θ_tilde)`-almost every `θ`, `P_model θ` has
connected support on `S` (`(P.map θ_tilde) Sᶜ = 0`), and `θ ↦ targetQuantileVec n (P_model θ)` is
measurable, then `firstStageCompression n` converges almost surely to `targetQuantileVec n`. -/
theorem tendsto_firstStageCompression_ae_of_condDistrib
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) {S : Set Θ} (P_model : Θ → Measure ℝ) [∀ θ, IsProbabilityMeasure (P_model θ)]
    {θ_tilde : Ω → Θ} {Y : ℕ → Ω → ℝ}
    (hθ_meas : AEMeasurable θ_tilde P) (hY_meas : ∀ j, AEMeasurable (Y j) P)
    (h_cond : ∀ᵐ θ ∂(P.map θ_tilde),
      ProbabilityTheory.condDistrib (fun ω (j : ℕ) ↦ Y j ω) θ_tilde P θ =
        Measure.infinitePi (fun _ : ℕ ↦ P_model θ))
    (h_supp : (P.map θ_tilde) Sᶜ = 0)
    (h_conn : ∀ θ ∈ S, IsConnected (Measure.support (P_model θ)))
    (h_q_meas : Measurable (fun θ : Θ ↦ targetQuantileVec n (P_model θ))) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ firstStageCompression n (fun j : Fin N ↦ Y j ω)) atTop
      (𝓝 (targetQuantileVec n (P_model (θ_tilde ω)))) := by
  let E : Θ × (ℕ → ℝ) → Prop := fun p ↦ Tendsto
    (fun N ↦ firstStageCompression n (fun j : Fin N ↦ p.2 j)) atTop
    (𝓝 (targetQuantileVec n (P_model p.1)))
  have hE_eq : {p : Θ × (ℕ → ℝ) | E p} = ⋂ k : ℕ, ⋃ N₀ : ℕ, ⋂ (N : ℕ) (_ : N₀ ≤ N),
      {p | dist (firstStageCompression n (fun j : Fin N ↦ p.2 j))
        (targetQuantileVec n (P_model p.1)) < ((k : ℝ) + 1)⁻¹} := by
    ext p; simp only [E, Metric.tendsto_atTop, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    refine ⟨fun h k ↦ h _ (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε); obtain ⟨N₀, hN₀⟩ := h k
    have hk_inv : ((k : ℝ) + 1)⁻¹ < ε := by
      rw [inv_lt_comm₀ (by positivity) hε, ← one_div]; linarith
    exact ⟨N₀, fun N hN ↦ (hN₀ N hN).trans hk_inv⟩
  have hE_meas : MeasurableSet {p : Θ × (ℕ → ℝ) | E p} := by
    rw [hE_eq]; refine .iInter fun k ↦ .iUnion fun N₀ ↦ .iInter fun N ↦ .iInter fun _ ↦ ?_
    exact measurableSet_lt (((measurable_firstStageCompression n).comp
      ((measurable_pi_iff.mpr fun j : Fin N ↦ measurable_pi_apply j.1).comp measurable_snd)).dist
      (h_q_meas.comp measurable_fst)) measurable_const
  have h_ae_pi : ∀ θ ∈ S, ∀ᵐ y ∂(Measure.infinitePi (fun _ : ℕ ↦ P_model θ)), E (θ, y) := by
    intro θ hθ
    let μ_pi := Measure.infinitePi (fun _ : ℕ ↦ P_model θ)
    let coord : ℕ → (ℕ → ℝ) → ℝ := fun j y ↦ y j
    have h_map : ∀ j : ℕ, μ_pi.map (coord j) = P_model θ :=
      fun j ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ P_model θ) j
    have h_indep : iIndepFun coord μ_pi :=
      ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ P_model θ)
        (X := fun _ u ↦ u) (fun _ ↦ measurable_id)
    have h_ident : ∀ j : ℕ, IdentDistrib (coord j) (coord 0) μ_pi μ_pi := fun j ↦
      ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        by rw [h_map j, h_map 0]⟩
    simpa only [E, coord, h_map 0] using tendsto_firstStageCompression_ae_of_isConnected_support
      μ_pi n h_indep h_ident (by rw [h_map 0]; exact h_conn θ hθ)
  have h_ae_ae : ∀ᵐ θ ∂(P.map θ_tilde),
      ∀ᵐ y ∂(ProbabilityTheory.condDistrib (fun ω (j : ℕ) ↦ Y j ω) θ_tilde P θ), E (θ, y) := by
    filter_upwards [h_cond, ae_iff.mpr h_supp] with θ hθ_c hθ_m; rw [hθ_c]; exact h_ae_pi θ hθ_m
  have h_comp := Measure.ae_compProd_of_ae_ae hE_meas h_ae_ae
  rw [ProbabilityTheory.compProd_map_condDistrib hθ_meas
    (aemeasurable_pi_iff.mpr hY_meas)] at h_comp
  exact (ae_map_iff (by fun_prop) hE_meas).mp h_comp

/-- **Iterated almost-sure convergence of `tsBetaHat` from general first-stage convergence.** For
i.i.d. training draws `θ_tilde`, if each training sample's first-stage compression converges almost
surely to `targetQuantileVec n (P_model (θ_tilde i ω))`, `J` is continuous, and moments are
integrable with `HasInvertibleFeatureGram`, then almost surely `tsBetaHat` converges as `N → ∞`
(for eventually all `m`) to its idealized `m`-sample value and then as `m → ∞` to `tsLimitBeta`. -/
theorem tendsto_iterated_tsBetaHat_ae_of_firstStage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n p : ℕ} (P_model : ℝ → Measure ℝ) (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    {θ_tilde : ℕ → Ω → ℝ} {Y_tr : ℕ → ℕ → Ω → ℝ}
    (h_indep : iIndepFun θ_tilde P) (h_ident : ∀ i, IdentDistrib (θ_tilde i) (θ_tilde 0) P P)
    (h_comp : ∀ i : ℕ, ∀ᵐ ω ∂P, Tendsto (fun N ↦ firstStageCompression n
      (fun j : Fin N ↦ Y_tr i j ω)) atTop (𝓝 (targetQuantileVec n (P_model (θ_tilde i ω)))))
    (hJ : Continuous J)
    (h_meas : ∀ r : Fin p, Measurable (fun θ : ℝ ↦ J (targetQuantileVec n (P_model θ)) r))
    (h_int_gram : ∀ r s : Fin p, Integrable (fun θ : ℝ ↦
      J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s)
      (P.map (θ_tilde 0)))
    (h_int_cross : ∀ r : Fin p, Integrable
      (fun θ : ℝ ↦ θ * J (targetQuantileVec n (P_model θ)) r) (P.map (θ_tilde 0)))
    (h_gram : HasInvertibleFeatureGram (P.map (θ_tilde 0)) P_model J) :
    ∀ᵐ ω ∂P, (∀ᶠ m : ℕ in atTop, Tendsto (fun N ↦ tsBetaHat
        (fun i : Fin m ↦ J (firstStageCompression n (fun j : Fin N ↦ Y_tr i j ω)))
        (fun i : Fin m ↦ θ_tilde i ω)) atTop
      (𝓝 (tsBetaHat (fun i : Fin m ↦ J (targetQuantileVec n (P_model (θ_tilde i ω))))
        (fun i : Fin m ↦ θ_tilde i ω)))) ∧
      Tendsto (fun m : ℕ ↦ tsBetaHat
        (fun i : Fin m ↦ J (targetQuantileVec n (P_model (θ_tilde i ω))))
        (fun i : Fin m ↦ θ_tilde i ω)) atTop (𝓝 (tsLimitBeta (P.map (θ_tilde 0)) P_model J)) := by
  filter_upwards [ae_all_iff.mpr fun i ↦ tendsto_comp_ae_of_continuous P hJ (h_comp i),
    eventually_isUnit_tsSumGramMatrix_ae_of_pairwise_indepFun P P_model J
      (fun _ _ hij ↦ h_indep.indepFun hij) h_ident h_meas h_int_gram h_gram,
    tendsto_tsBetaHat_outer_limit_ae P P_model J h_indep h_ident h_meas h_int_gram h_int_cross
      h_gram] with ω h_featω h_unitω h_outerω
  refine ⟨?_, h_outerω⟩; filter_upwards [h_unitω] with m hm_unit
  exact tendsto_tsBetaHat_of_tendsto (fun i : Fin m ↦ θ_tilde i ω)
    (fun i : Fin m ↦ h_featω i.1) hm_unit

/-- **Iterated almost-sure convergence of the second-stage OLS estimator $\hat{\boldsymbol{\beta}}$
to $\bar{\boldsymbol{\beta}}$.** Under i.i.d. prior draws `θ_tilde` supported on `Θ`, conditional
i.i.d. synthetic observations `Y_tr i` with conditional law `Measure.infinitePi (fun _ ↦ P_model θ)`
whose marginal `P_model θ` has connected support on `Θ`, measurable target quantile vector,
continuous `J`, and integrable moments with `HasInvertibleFeatureGram`, almost surely
$\lim_{m \to \infty} \lim_{N \to \infty} \hat{\boldsymbol{\beta}}_{m, N} =
\bar{\boldsymbol{\beta}}$. -/
theorem tendsto_iterated_tsBetaHat_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n p : ℕ} {Θ : Set ℝ} (P_model : ℝ → Measure ℝ)
    [∀ θ, IsProbabilityMeasure (P_model θ)]
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    {θ_tilde : ℕ → Ω → ℝ} {Y_tr : ℕ → ℕ → Ω → ℝ}
    (h_indep : iIndepFun θ_tilde P) (h_ident : ∀ i, IdentDistrib (θ_tilde i) (θ_tilde 0) P P)
    (hY_meas : ∀ i j, AEMeasurable (Y_tr i j) P)
    (h_cond : ∀ i : ℕ, ∀ᵐ θ ∂(P.map (θ_tilde i)),
      ProbabilityTheory.condDistrib (fun ω (j : ℕ) ↦ Y_tr i j ω) (θ_tilde i) P θ =
        Measure.infinitePi (fun _ : ℕ ↦ P_model θ))
    (h_supp : (P.map (θ_tilde 0)) Θᶜ = 0)
    (h_conn : ∀ θ ∈ Θ, IsConnected (Measure.support (P_model θ)))
    (h_q_meas : Measurable (fun θ : ℝ ↦ targetQuantileVec n (P_model θ))) (hJ : Continuous J)
    (h_int_gram : ∀ r s : Fin p, Integrable (fun θ : ℝ ↦
      J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s)
      (P.map (θ_tilde 0)))
    (h_int_cross : ∀ r : Fin p, Integrable
      (fun θ : ℝ ↦ θ * J (targetQuantileVec n (P_model θ)) r) (P.map (θ_tilde 0)))
    (h_gram : HasInvertibleFeatureGram (P.map (θ_tilde 0)) P_model J) :
    ∀ᵐ ω ∂P, (∀ᶠ m : ℕ in atTop, Tendsto (fun N ↦ tsBetaHat
        (fun i : Fin m ↦ J (firstStageCompression n (fun j : Fin N ↦ Y_tr i j ω)))
        (fun i : Fin m ↦ θ_tilde i ω)) atTop
      (𝓝 (tsBetaHat (fun i : Fin m ↦ J (targetQuantileVec n (P_model (θ_tilde i ω))))
        (fun i : Fin m ↦ θ_tilde i ω)))) ∧
      Tendsto (fun m : ℕ ↦ tsBetaHat
        (fun i : Fin m ↦ J (targetQuantileVec n (P_model (θ_tilde i ω))))
        (fun i : Fin m ↦ θ_tilde i ω)) atTop (𝓝 (tsLimitBeta (P.map (θ_tilde 0)) P_model J)) :=
  tendsto_iterated_tsBetaHat_ae_of_firstStage P P_model J h_indep h_ident
    (fun i ↦ tendsto_firstStageCompression_ae_of_condDistrib P n P_model
      (h_ident i).aemeasurable_fst (hY_meas i) (h_cond i)
      (by rwa [(h_ident i).map_eq]) h_conn h_q_meas)
    hJ (fun r ↦ ((EuclideanSpace.proj r).continuous.measurable.comp hJ.measurable).comp h_q_meas)
    h_int_gram h_int_cross h_gram


end Papers.arxiv_2508_18201

end
