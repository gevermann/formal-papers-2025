module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Zhang, Sara Algeri, "A New Class of
   Asymptotically Distribution-Free Smooth Tests", arXiv:2508.01973,
   https://arxiv.org/abs/2508.01973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Papers.arxiv_2508_01973.ScoreSelection

/-!
# Khmaladze Projection and Projected Bootstrap Asymptotic Equivalence

Oblique Khmaladze projection operator $\Pi$, $L^2$ weak law of large numbers, differentiation under
the integral sign, and asymptotic equivalence of estimated-parameter and projected empirical
processes (Section 3, Propositions 1 and 2 of Xiangyu Zhang and Sara Algeri, *A New Class of
Asymptotically Distribution-Free Smooth Tests*, `arXiv:2508.01973`).

## Main declarations

- `Papers.arxiv_2508_01973.crossGramL2`, `Papers.arxiv_2508_01973.obliqueScoreProj`,
  `Papers.arxiv_2508_01973.obliqueScoreProj_estimating_eq_zero`,
  `Papers.arxiv_2508_01973.integral_score_mul_obliqueScoreProj_eq_zero`,
  `Papers.arxiv_2508_01973.obliqueScoreProj_idem`,
  `Papers.arxiv_2508_01973.obliqueScoreProj_scoreResidualFun`: oblique Khmaladze projection
  $\Pi$, annihilation of estimating equations, score orthogonality, idempotence, self-adjointness
  under maximum likelihood, and invariance of score residuals.
- `Papers.arxiv_2508_01973.tendstoInMeasure_sampleMean_sub_integral`,
  `Papers.arxiv_2508_01973.integral_fderiv_mul_eq_neg_inner_score`,
  `Papers.arxiv_2508_01973.tendstoInMeasure_scaled_grad_funcEmpiricalProcess`: weak law of large
  numbers and gradient convergence under Assumption `(A2)`.
- `Papers.arxiv_2508_01973.khmaladze_projection_process_equiv`,
  `Papers.arxiv_2508_01973.scoreResidual_process_equiv`,
  `Papers.arxiv_2508_01973.scoreResidual_tendstoInDistribution_of_est`: Propositions 1 and 2
  (`prop:process_equiv` and `prop3`) establishing $v_{\widehat{\beta}_n, n}(h_{\widehat{\beta}_n}) =
  v_{\beta_0, n}(\Pi h_{\beta_0}) + o_P(1)$ and $v_{\widehat{\beta}_n, n}(\widetilde{h}_{j,
  \widehat{\beta}_n}) = v_{\beta_0, n}(\widetilde{h}_{j, \beta_0}) + o_P(1)$.

## Source correspondence

Source: `main.tex` (`arXiv:2508.01973`):

- `\label{sec:3}`, `\eqref{eqn:pi}`: `crossGramL2`, `crossGramL2_def`, `crossGramL2_apply`,
  `obliqueScoreProj`, `obliqueScoreProj_def`, `obliqueScoreProj_add`, `obliqueScoreProj_sub`,
  `obliqueScoreProj_const_mul`, `obliqueScoreProj_estimating_eq_zero`,
  `integral_score_mul_obliqueScoreProj_eq_zero`, `obliqueScoreProj_idem`,
  `integral_psi_mul_obliqueScoreProj_self_eq_zero`, `integral_obliqueScoreProj_self_symm`,
  `obliqueScoreProj_scoreResidualFun`, `funcEmpiricalProcess_obliqueScoreProj`.
- `\label{A1}`, `\eqref{ref:estimation}`, `\eqref{eqn:Taylor}`, `\eqref{eqn:gred}`,
  `\eqref{eqn:process_equiv}`:
  `tendstoInMeasure_sampleMean_sub_integral`, `integral_fderiv_mul_eq_neg_inner_score`,
  `tendstoInMeasure_scaled_grad_funcEmpiricalProcess`, `khmaladze_projection_process_equiv`.
- `\label{prop3}`, `\eqref{prop:3_result}`: `scoreResidual_process_equiv`,
  `scoreResidual_tendstoInDistribution_of_est`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_01973

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### Section 3: Oblique Khmaladze Projection Operator $\Pi$ -/

section ObliqueProjection
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}

/-- Cross-Gram matrix $A_{ij} = \int_{\mathcal{X}} u_i(x)\,\psi_j(x)\,\mathrm{d}\mu(x)$
corresponding to $\langle \boldsymbol{u}_{\boldsymbol{\beta}},
\boldsymbol{\psi}_{\boldsymbol{\beta}}^\top \rangle_{G_{\boldsymbol{\beta}}}$. -/
noncomputable def crossGramL2 {ι κ : Type*} (μ : Measure 𝒳) (u : ι → 𝒳 → ℝ) (ψ : κ → 𝒳 → ℝ) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ∫ x, u i x * ψ j x ∂μ

lemma crossGramL2_def {ι κ : Type*} (μ : Measure 𝒳) (u : ι → 𝒳 → ℝ) (ψ : κ → 𝒳 → ℝ) :
    crossGramL2 μ u ψ = Matrix.of fun i j ↦ ∫ x, u i x * ψ j x ∂μ := rfl

@[simp, grind =] theorem crossGramL2_apply {ι κ : Type*} (μ : Measure 𝒳)
    (u : ι → 𝒳 → ℝ) (ψ : κ → 𝒳 → ℝ) (i : ι) (j : κ) :
    crossGramL2 μ u ψ i j = ∫ x, u i x * ψ j x ∂μ := rfl

/-- Oblique Khmaladze projection operator
$\Pi h = h - \boldsymbol{\psi}^\top \langle \boldsymbol{u}, \boldsymbol{\psi}^\top
\rangle_\mu^{-1} \langle \boldsymbol{u}, h \rangle_\mu$. -/
noncomputable def obliqueScoreProj (μ : Measure 𝒳) (u ψ : Fin p → 𝒳 → ℝ) (h : 𝒳 → ℝ) (x : 𝒳) :
    ℝ :=
  h x - ∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h z ∂μ

lemma obliqueScoreProj_def (μ : Measure 𝒳) (u ψ : Fin p → 𝒳 → ℝ) (h : 𝒳 → ℝ) (x : 𝒳) :
    obliqueScoreProj μ u ψ h x =
      h x - ∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h z ∂μ :=
  rfl

/-- Additivity of `obliqueScoreProj` on functions whose products with $u_l$ are $\mu$-integrable. -/
theorem obliqueScoreProj_add {μ : Measure 𝒳} {u ψ : Fin p → 𝒳 → ℝ} {h₁ h₂ : 𝒳 → ℝ}
    (hh₁ : ∀ l, Integrable (fun z ↦ u l z * h₁ z) μ)
    (hh₂ : ∀ l, Integrable (fun z ↦ u l z * h₂ z) μ) (x : 𝒳) :
    obliqueScoreProj μ u ψ (fun z ↦ h₁ z + h₂ z) x =
      obliqueScoreProj μ u ψ h₁ x + obliqueScoreProj μ u ψ h₂ x := by
  rw [obliqueScoreProj_def, obliqueScoreProj_def, obliqueScoreProj_def]
  have hint (l : Fin p) : ∫ z, u l z * (h₁ z + h₂ z) ∂μ =
      (∫ z, u l z * h₁ z ∂μ) + (∫ z, u l z * h₂ z ∂μ) := by
    have hmul : (fun z ↦ u l z * (h₁ z + h₂ z)) = fun z ↦ u l z * h₁ z + u l z * h₂ z := by
      ext z; ring
    rw [hmul, integral_add (hh₁ l) (hh₂ l)]
  have hsum : (∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l *
      ∫ z, u l z * (h₁ z + h₂ z) ∂μ) =
      (∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h₁ z ∂μ) +
      (∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h₂ z ∂μ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : (∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * (h₁ z + h₂ z) ∂μ) =
        (∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h₁ z ∂μ) +
        (∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h₂ z ∂μ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [hint l, mul_add]
    rw [hinner, mul_add]
  rw [hsum]
  set S₁ := ∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h₁ z ∂μ
  set S₂ := ∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h₂ z ∂μ
  ring

/-- Subtractivity of `obliqueScoreProj`. -/
theorem obliqueScoreProj_sub {μ : Measure 𝒳} {u ψ : Fin p → 𝒳 → ℝ} {h₁ h₂ : 𝒳 → ℝ}
    (hh₁ : ∀ l, Integrable (fun z ↦ u l z * h₁ z) μ)
    (hh₂ : ∀ l, Integrable (fun z ↦ u l z * h₂ z) μ) (x : 𝒳) :
    obliqueScoreProj μ u ψ (fun z ↦ h₁ z - h₂ z) x =
      obliqueScoreProj μ u ψ h₁ x - obliqueScoreProj μ u ψ h₂ x := by
  rw [obliqueScoreProj_def, obliqueScoreProj_def, obliqueScoreProj_def]
  have hint (l : Fin p) : ∫ z, u l z * (h₁ z - h₂ z) ∂μ =
      (∫ z, u l z * h₁ z ∂μ) - (∫ z, u l z * h₂ z ∂μ) := by
    have hmul : (fun z ↦ u l z * (h₁ z - h₂ z)) = fun z ↦ u l z * h₁ z - u l z * h₂ z := by
      ext z; ring
    rw [hmul, integral_sub (hh₁ l) (hh₂ l)]
  have hsum : (∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l *
      ∫ z, u l z * (h₁ z - h₂ z) ∂μ) =
      (∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h₁ z ∂μ) -
      (∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h₂ z ∂μ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : (∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * (h₁ z - h₂ z) ∂μ) =
        (∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h₁ z ∂μ) -
        (∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h₂ z ∂μ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [hint l, mul_sub]
    rw [hinner, mul_sub]
  rw [hsum]
  set S₁ := ∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h₁ z ∂μ
  set S₂ := ∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h₂ z ∂μ
  ring

/-- Scalar homogeneity of `obliqueScoreProj`. -/
theorem obliqueScoreProj_const_mul (μ : Measure 𝒳) (u ψ : Fin p → 𝒳 → ℝ) (c : ℝ)
    (h : 𝒳 → ℝ) (x : 𝒳) :
    obliqueScoreProj μ u ψ (fun z ↦ c * h z) x = c * obliqueScoreProj μ u ψ h x := by
  rw [obliqueScoreProj_def, obliqueScoreProj_def]
  have hint (l : Fin p) : ∫ z, u l z * (c * h z) ∂μ = c * ∫ z, u l z * h z ∂μ := by
    have hmul : (fun z ↦ u l z * (c * h z)) = fun z ↦ c * (u l z * h z) := by ext z; ring
    rw [hmul, integral_const_mul]
  have hsum : (∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l *
      ∫ z, u l z * (c * h z) ∂μ) =
      c * ∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h z ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : (∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * (c * h z) ∂μ) =
        c * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h z ∂μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [hint l]; ring
    rw [hinner]; ring
  rw [hsum]; ring

/-- Annihilation of estimating-equation components: $\Pi \psi_j = 0$ when
`crossGramL2 μ u ψ` is invertible. -/
theorem obliqueScoreProj_estimating_eq_zero {μ : Measure 𝒳} {u ψ : Fin p → 𝒳 → ℝ}
    (hA : IsUnit (crossGramL2 μ u ψ).det) (j : Fin p) (x : 𝒳) :
    obliqueScoreProj μ u ψ (ψ j) x = 0 := by
  set A := crossGramL2 μ u ψ
  rw [obliqueScoreProj_def]
  have hinner (k : Fin p) : (∑ l : Fin p, A⁻¹ k l * ∫ z, u l z * ψ j z ∂μ) = (A⁻¹ * A) k j := by
    simp only [Matrix.mul_apply, A, crossGramL2_apply]
  have hsum : (∑ k : Fin p, ψ k x * ∑ l : Fin p, A⁻¹ k l * ∫ z, u l z * ψ j z ∂μ) =
      ∑ k : Fin p, ψ k x * (1 : Matrix (Fin p) (Fin p) ℝ) k j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hinner k, Matrix.nonsing_inv_mul A hA]
  rw [hsum]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, sub_self]

/-- Score orthogonality $\langle u_i, \Pi h \rangle_\mu = 0$ when `crossGramL2 μ u ψ` is
invertible and $u_i h, u_i \psi_k \in L^1(\mu)$. -/
theorem integral_score_mul_obliqueScoreProj_eq_zero {μ : Measure 𝒳} {u ψ : Fin p → 𝒳 → ℝ}
    (hA : IsUnit (crossGramL2 μ u ψ).det)
    (huψ : ∀ i k, Integrable (fun x ↦ u i x * ψ k x) μ)
    {h : 𝒳 → ℝ} (huh : ∀ i, Integrable (fun x ↦ u i x * h x) μ) (i : Fin p) :
    ∫ x, u i x * obliqueScoreProj μ u ψ h x ∂μ = 0 := by
  set A := crossGramL2 μ u ψ
  set c : Fin p → ℝ := fun k ↦ ∑ l : Fin p, A⁻¹ k l * ∫ z, u l z * h z ∂μ
  have hexp : (fun x ↦ u i x * obliqueScoreProj μ u ψ h x) =
      fun x ↦ u i x * h x - ∑ k : Fin p, c k * (u i x * ψ k x) := by
    ext x; rw [obliqueScoreProj_def, mul_sub, Finset.mul_sum]
    refine congrArg (u i x * h x - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    dsimp only [c]; ring
  rw [hexp, integral_sub (huh i) (integrable_finsetSum Finset.univ fun k _ ↦ (huψ i k).const_mul _),
    integral_finsetSum Finset.univ fun k _ ↦ (huψ i k).const_mul _]
  simp_rw [integral_const_mul]
  have hsum : (∑ k : Fin p, c k * ∫ x, u i x * ψ k x ∂μ) =
      ∑ l : Fin p, (A * A⁻¹) i l * ∫ z, u l z * h z ∂μ := by
    dsimp only [c, A]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [crossGramL2_apply]; ring
  rw [hsum, Matrix.mul_nonsing_inv A hA]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, sub_self]

/-- Idempotence $\Pi(\Pi h) = \Pi h$ of the oblique Khmaladze projection operator. -/
theorem obliqueScoreProj_idem {μ : Measure 𝒳} {u ψ : Fin p → 𝒳 → ℝ}
    (hA : IsUnit (crossGramL2 μ u ψ).det)
    (huψ : ∀ i k, Integrable (fun x ↦ u i x * ψ k x) μ)
    {h : 𝒳 → ℝ} (huh : ∀ i, Integrable (fun x ↦ u i x * h x) μ) (x : 𝒳) :
    obliqueScoreProj μ u ψ (obliqueScoreProj μ u ψ h) x = obliqueScoreProj μ u ψ h x := by
  rw [obliqueScoreProj_def]
  have hsum : (∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l *
      ∫ z, u l z * obliqueScoreProj μ u ψ h z ∂μ) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hinner : (∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l *
        ∫ z, u l z * obliqueScoreProj μ u ψ h z ∂μ) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        rw [integral_score_mul_obliqueScoreProj_eq_zero hA huψ huh l, mul_zero]
    rw [hinner, mul_zero]
  rw [hsum, sub_zero]

/-- In the maximum-likelihood case $\psi = u$, $\Pi$ is orthogonal to $\psi_i = u_i$. -/
theorem integral_psi_mul_obliqueScoreProj_self_eq_zero {μ : Measure 𝒳} {u : Fin p → 𝒳 → ℝ}
    (hΓ : IsUnit (gramMatrixL2 μ u).det)
    (huu : ∀ i k, Integrable (fun x ↦ u i x * u k x) μ)
    {h : 𝒳 → ℝ} (huh : ∀ i, Integrable (fun x ↦ u i x * h x) μ) (i : Fin p) :
    ∫ x, u i x * obliqueScoreProj μ u u h x ∂μ = 0 :=
  integral_score_mul_obliqueScoreProj_eq_zero hΓ huu huh i

/-- In the maximum-likelihood case $\psi = u$, $\Pi$ is symmetric in $L^2(\mu)$:
$\langle \Pi h_1, h_2 \rangle_\mu = \langle h_1, \Pi h_2 \rangle_\mu$. -/
theorem integral_obliqueScoreProj_self_symm {μ : Measure 𝒳} {u : Fin p → 𝒳 → ℝ}
    {h₁ h₂ : 𝒳 → ℝ} (hh₁₂ : Integrable (fun x ↦ h₁ x * h₂ x) μ)
    (huh₁ : ∀ i, Integrable (fun x ↦ u i x * h₁ x) μ)
    (huh₂ : ∀ i, Integrable (fun x ↦ u i x * h₂ x) μ) :
    ∫ x, obliqueScoreProj μ u u h₁ x * h₂ x ∂μ =
      ∫ x, h₁ x * obliqueScoreProj μ u u h₂ x ∂μ := by
  set Γ := gramMatrixL2 μ u
  have hΓ_eq : crossGramL2 μ u u = Γ := rfl
  have hΓ_symm : Γ.IsSymm := isSymm_gramMatrixL2 μ u
  have hinv_symm : Γ⁻¹.IsSymm := hΓ_symm.inv
  have hsplit₁ : (fun x ↦ obliqueScoreProj μ u u h₁ x * h₂ x) =
      fun x ↦ h₁ x * h₂ x - ∑ k : Fin p,
        (∑ l : Fin p, Γ⁻¹ k l * ∫ z, u l z * h₁ z ∂μ) * (u k x * h₂ x) := by
    ext x; rw [obliqueScoreProj_def, hΓ_eq, sub_mul, Finset.sum_mul]
    refine congrArg (h₁ x * h₂ x - ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hsplit₂ : (fun x ↦ h₁ x * obliqueScoreProj μ u u h₂ x) =
      fun x ↦ h₁ x * h₂ x - ∑ k : Fin p,
        (∑ l : Fin p, Γ⁻¹ k l * ∫ z, u l z * h₂ z ∂μ) * (u k x * h₁ x) := by
    ext x; rw [obliqueScoreProj_def, hΓ_eq, mul_sub, Finset.mul_sum]
    refine congrArg (h₁ x * h₂ x - ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hint₁ (k : Fin p) : Integrable
      (fun x ↦ (∑ l : Fin p, Γ⁻¹ k l * ∫ z, u l z * h₁ z ∂μ) * (u k x * h₂ x)) μ :=
    (huh₂ k).const_mul _
  have hint₂ (k : Fin p) : Integrable
      (fun x ↦ (∑ l : Fin p, Γ⁻¹ k l * ∫ z, u l z * h₂ z ∂μ) * (u k x * h₁ x)) μ :=
    (huh₁ k).const_mul _
  rw [hsplit₁, hsplit₂, integral_sub hh₁₂ (integrable_finsetSum Finset.univ fun k _ ↦ hint₁ k),
    integral_sub hh₁₂ (integrable_finsetSum Finset.univ fun k _ ↦ hint₂ k),
    integral_finsetSum Finset.univ fun k _ ↦ hint₁ k,
    integral_finsetSum Finset.univ fun k _ ↦ hint₂ k]
  simp_rw [integral_const_mul, Finset.sum_mul, mul_assoc]
  refine congrArg ((∫ x, h₁ x * h₂ x ∂μ) - ·) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hkl : Γ⁻¹ k l = Γ⁻¹ l k := Matrix.IsSymm.apply hinv_symm l k
  rw [hkl]; ring

/-- Invariance of score residuals under $\Pi$: when $\Gamma = \langle u, u^\top \rangle_\mu$ is
positive definite and $b = \Gamma^{-1/2} u$, $\Pi \widetilde{h} = \widetilde{h}$. -/
theorem obliqueScoreProj_scoreResidualFun {μ : Measure 𝒳} {u ψ : Fin p → 𝒳 → ℝ}
    (hpos : (gramMatrixL2 μ u).PosDef) (hu : ∀ k, MemLp (u k) 2 μ)
    {h : 𝒳 → ℝ} (hh : MemLp h 2 μ) (x : 𝒳) :
    obliqueScoreProj μ u ψ (scoreResidualFun μ (orthonormalizeVec μ u) h) x =
      scoreResidualFun μ (orthonormalizeVec μ u) h x := by
  rw [obliqueScoreProj_def]
  have horth (l : Fin p) :
      ∫ z, u l z * scoreResidualFun μ (orthonormalizeVec μ u) h z ∂μ = 0 := by
    simpa only [mul_comm] using integral_scoreResidualFun_orthonormalizeVec_mul_score hpos hu hh l
  have hsum : (∑ k : Fin p, ψ k x * ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l *
      ∫ z, u l z * scoreResidualFun μ (orthonormalizeVec μ u) h z ∂μ) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hinner : (∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l *
        ∫ z, u l z * scoreResidualFun μ (orthonormalizeVec μ u) h z ∂μ) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [horth l, mul_zero]
    rw [hinner, mul_zero]
  rw [hsum, sub_zero]

/-- Empirical process expansion of `obliqueScoreProj` by linearity of `funcEmpiricalProcess`. -/
theorem funcEmpiricalProcess_obliqueScoreProj {Ω : Type*} (X : ℕ → Ω → 𝒳) {μ : Measure 𝒳}
    (u ψ : Fin p → 𝒳 → ℝ) {h : 𝒳 → ℝ} (hh : Integrable h μ)
    (hψ : ∀ k, Integrable (ψ k) μ) (n : ℕ) (ω : Ω) :
    funcEmpiricalProcess X μ n (obliqueScoreProj μ u ψ h) ω =
      funcEmpiricalProcess X μ n h ω - ∑ k : Fin p, funcEmpiricalProcess X μ n (ψ k) ω *
        ∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h z ∂μ := by
  have hfn : obliqueScoreProj μ u ψ h =
      fun x ↦ h x - ∑ k : Fin p, (∑ l : Fin p, (crossGramL2 μ u ψ)⁻¹ k l * ∫ z, u l z * h z ∂μ) *
        ψ k x := by
    ext x; rw [obliqueScoreProj_def]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfn, funcEmpiricalProcess_sub X n hh
      (integrable_finsetSum Finset.univ fun k _ ↦ (hψ k).const_mul _) ω,
    funcEmpiricalProcess_sum X n Finset.univ (fun k _ ↦ (hψ k).const_mul _) ω]
  refine congrArg (funcEmpiricalProcess X μ n h ω - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [funcEmpiricalProcess_const_mul]; ring

end ObliqueProjection

/-! ### Section 3: Weak Law of Large Numbers, Gradient Expansion, and Propositions 1–2 -/

section ProjectedBootstrapAsymptotics

/-- $L^2$ Weak Law of Large Numbers: for pairwise independent identically distributed observations
$X_i \sim \mu$ under $P$ and $f \in L^2(\mu)$, the sample average converges in $P$-probability to
$\int f\,\mathrm{d}\mu$. -/
theorem tendstoInMeasure_sampleMean_sub_integral {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, HasLaw (X i) μ P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    {f : 𝒳 → ℝ} (hf : MemLp f 2 μ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i ω) - ∫ x, f x ∂μ) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let v : ℝ := (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2
  have hv_nn : 0 ≤ v := by
    have h1 := integral_mul_funcEmpiricalProcess hX hindep (n := 1) le_rfl hf hf
    have hsq : ∫ ω, funcEmpiricalProcess X μ 1 f ω * funcEmpiricalProcess X μ 1 f ω ∂P =
        ∫ ω, (funcEmpiricalProcess X μ 1 f ω) ^ 2 ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ (sq _).symm)
    rw [hsq] at h1
    have h2 : (∫ x, f x * f x ∂μ) - (∫ x, f x ∂μ) * (∫ x, f x ∂μ) = v := by
      dsimp only [v]; simp_rw [← sq]
    rw [h2] at h1
    exact h1 ▸ integral_nonneg fun ω ↦ sq_nonneg _
  have htend_zero : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((v / ε ^ 2) / (n : ℝ))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_zero
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let Y : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i ω) - ∫ x, f x ∂μ
  have hY_sq : ∀ ω, Y ω ^ 2 = (n : ℝ)⁻¹ * (funcEmpiricalProcess X μ n f ω ^ 2) := by
    intro ω
    dsimp only [Y]
    rw [funcEmpiricalProcess_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have hY_int : Integrable (fun ω ↦ Y ω ^ 2) P := by
    have hsum_lp : MemLp (fun ω ↦ ∑ i ∈ Finset.range n, (f (X i ω) - ∫ x, f x ∂μ)) 2 P :=
      memLp_finsetSum (Finset.range n) fun i _ ↦
        ((memLp_map_measure_iff (by rw [(hX i).map_eq]; exact hf.aestronglyMeasurable)
          (hX i).aemeasurable).mp (by rw [(hX i).map_eq]; exact hf)).sub (memLp_const _)
    have heq : (fun ω ↦ Y ω ^ 2) =
        fun ω ↦ (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ *
          (∑ i ∈ Finset.range n, (f (X i ω) - ∫ x, f x ∂μ)) ^ 2) := by
      ext ω; rw [hY_sq ω, funcEmpiricalProcess_def, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
    rw [heq]
    exact (hsum_lp.integrable_sq.const_mul (n : ℝ)⁻¹).const_mul (n : ℝ)⁻¹
  have hY_int_val : ∫ ω, Y ω ^ 2 ∂P = v / (n : ℝ) := by
    simp_rw [hY_sq, integral_const_mul]
    have h1 := integral_mul_funcEmpiricalProcess hX hindep hn hf hf
    have hsq : ∫ ω, funcEmpiricalProcess X μ n f ω * funcEmpiricalProcess X μ n f ω ∂P =
        ∫ ω, funcEmpiricalProcess X μ n f ω ^ 2 ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ (sq _).symm)
    rw [hsq] at h1
    rw [h1, div_eq_inv_mul]
    dsimp only [v]; simp_rw [← sq]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hY_int
    (ε ^ 2)
  have hset_eq : {ω | ε ^ 2 ≤ Y ω ^ 2} = {ω | ε ≤ ‖Y ω - (0 : ℕ → Ω → ℝ) n ω‖} := by
    ext ω; simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs]
    constructor
    · intro hle
      by_contra hlt; push Not at hlt
      have hsq_lt : Y ω ^ 2 < ε ^ 2 := by nlinarith [abs_nonneg (Y ω), sq_abs (Y ω)]
      linarith
    · intro hle
      rw [← sq_abs (Y ω)]
      exact pow_le_pow_left₀ hε.le hle 2
  rw [hset_eq, hY_int_val, Measure.real_def] at hmarkov
  have hε_pos : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
  have hle_real : (P {ω | ε ≤ ‖Y ω - (0 : ℕ → Ω → ℝ) n ω‖}).toReal ≤ (v / ε ^ 2) / (n : ℝ) := by
    have hmul_n := mul_le_mul_of_nonneg_right hmarkov hn_pos.le
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul_n
    rw [le_div_iff₀ hn_pos, le_div_iff₀ hε_pos]
    nlinarith [mul_comm (ε ^ 2) ((P {ω | ε ≤ ‖Y ω - (0 : ℕ → Ω → ℝ) n ω‖}).toReal)]
  have hfin : P {x | ε ≤ ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i x) -
      ∫ (x : 𝒳), f x ∂μ - (0 : Ω → ℝ) x‖} ≠ ⊤ := measure_ne_top P _
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- Differentiation under the integral sign (Assumption `(A2)`): if
$\int h_\beta g_\beta\,\mathrm{d}\nu = 0$ for all $\beta$ in a neighborhood of $\beta_0$,
$\nabla_\beta \int h_\beta g_\beta\,\mathrm{d}\nu$ commutes with the integral at $\beta_0$, and
$\nabla_\beta g_\beta(x)|_{\beta_0} = g_{\beta_0}(x) u_{\beta_0}(x)$, then
$\int \partial_{\beta_k} h_\beta(x)|_{\beta_0}\, g_{\beta_0}(x)\,\mathrm{d}\nu(x) =
-\int u_{\beta_0, k}(x) h_{\beta_0}(x) g_{\beta_0}(x)\,\mathrm{d}\nu(x)$. -/
theorem integral_fderiv_mul_eq_neg_inner_score {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}
    {ν : Measure 𝒳} {β₀ : EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ} {h : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ}
    {u : 𝒳 → EuclideanSpace ℝ (Fin p)}
    (hmean_zero : ∀ᶠ β in 𝓝 β₀, ∫ x, h β x * g β x ∂ν = 0)
    (hdiff_h : ∀ x, DifferentiableAt ℝ (fun β ↦ h β x) β₀)
    (hdiff_g : ∀ x, DifferentiableAt ℝ (fun β ↦ g β x) β₀)
    (hscore : ∀ x, fderiv ℝ (fun β ↦ g β x) β₀ = g β₀ x • fderiv ℝ (fun β ↦ Real.log (g β x)) β₀)
    (hu_eq : ∀ x k, u x k = fderiv ℝ (fun β ↦ Real.log (g β x)) β₀ (EuclideanSpace.single k 1))
    (hA2 : fderiv ℝ (fun β ↦ ∫ x, h β x * g β x ∂ν) β₀ =
      ∫ x, fderiv ℝ (fun β ↦ h β x * g β x) β₀ ∂ν)
    (hint₁ : Integrable (fun x ↦ g β₀ x • fderiv ℝ (fun β ↦ h β x) β₀) ν)
    (hint₂ : Integrable (fun x ↦ h β₀ x • fderiv ℝ (fun β ↦ g β x) β₀) ν)
    (k : Fin p) :
    ∫ x, fderiv ℝ (fun β ↦ h β x) β₀ (EuclideanSpace.single k 1) * g β₀ x ∂ν =
      -∫ x, u x k * h β₀ x * g β₀ x ∂ν := by
  have hfderiv_zero : fderiv ℝ (fun β ↦ ∫ x, h β x * g β x ∂ν) β₀ = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hmean_zero]; simp
  rw [hfderiv_zero] at hA2
  have hprod : (fun x ↦ fderiv ℝ (fun β ↦ h β x * g β x) β₀) =
      fun x ↦ g β₀ x • fderiv ℝ (fun β ↦ h β x) β₀ + h β₀ x • fderiv ℝ (fun β ↦ g β x) β₀ := by
    ext x
    have hd : fderiv ℝ (fun β ↦ h β x * g β x) β₀ =
        h β₀ x • fderiv ℝ (fun β ↦ g β x) β₀ + g β₀ x • fderiv ℝ (fun β ↦ h β x) β₀ :=
      ((hdiff_h x).hasFDerivAt.mul (hdiff_g x).hasFDerivAt).fderiv
    rw [hd, add_comm]
  rw [hprod, integral_add hint₁ hint₂] at hA2
  have heval := congrArg (fun L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single k 1)) hA2
  simp only [zero_apply, add_apply] at heval
  have hswap₁ : (∫ x, g β₀ x • fderiv ℝ (fun β ↦ h β x) β₀ ∂ν) (EuclideanSpace.single k 1) =
      ∫ x, fderiv ℝ (fun β ↦ h β x) β₀ (EuclideanSpace.single k 1) * g β₀ x ∂ν := by
    rw [ContinuousLinearMap.integral_apply hint₁]
    refine integral_congr_ae (ae_of_all ν fun x ↦ ?_)
    simp [mul_comm]
  have hswap₂ : (∫ x, h β₀ x • fderiv ℝ (fun β ↦ g β x) β₀ ∂ν) (EuclideanSpace.single k 1) =
      ∫ x, u x k * h β₀ x * g β₀ x ∂ν := by
    rw [ContinuousLinearMap.integral_apply hint₂]
    refine integral_congr_ae (ae_of_all ν fun x ↦ ?_)
    simp [hscore x, hu_eq x k]; ring
  rw [hswap₁, hswap₂] at heval
  linarith

/-- Scaled gradient asymptotic limit (`\eqref{eqn:gred}`): under `(A2)` and the weak law of large
numbers, $n^{-1/2} \partial_{\beta_k} v_{\beta, n}(h_\beta)|_{\beta_0} \to
-\langle u_{\beta_0, k}, h_{\beta_0} \rangle_{G_{\beta_0}}$ in $P$-probability. -/
theorem tendstoInMeasure_scaled_grad_funcEmpiricalProcess {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {ν : Measure 𝒳} {β₀ : EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ} {h : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ}
    {u : 𝒳 → EuclideanSpace ℝ (Fin p)}
    (hg_meas : AEMeasurable (g β₀) ν) (hg_nn : 0 ≤ᵐ[ν] g β₀)
    {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, HasLaw (X i) (ν.withDensity (ENNReal.ofReal ∘ g β₀)) P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hmean_zero : ∀ᶠ β in 𝓝 β₀, ∫ x, h β x * g β x ∂ν = 0)
    (hdiff_h : ∀ x, DifferentiableAt ℝ (fun β ↦ h β x) β₀)
    (hdiff_g : ∀ x, DifferentiableAt ℝ (fun β ↦ g β x) β₀)
    (hscore : ∀ x, fderiv ℝ (fun β ↦ g β x) β₀ = g β₀ x • fderiv ℝ (fun β ↦ Real.log (g β x)) β₀)
    (hu_eq : ∀ x k, u x k = fderiv ℝ (fun β ↦ Real.log (g β x)) β₀ (EuclideanSpace.single k 1))
    (hA2 : fderiv ℝ (fun β ↦ ∫ x, h β x * g β x ∂ν) β₀ =
      ∫ x, fderiv ℝ (fun β ↦ h β x * g β x) β₀ ∂ν)
    (hint₁ : Integrable (fun x ↦ g β₀ x • fderiv ℝ (fun β ↦ h β x) β₀) ν)
    (hint₂ : Integrable (fun x ↦ h β₀ x • fderiv ℝ (fun β ↦ g β x) β₀) ν)
    (k : Fin p)
    (hdh_lp : MemLp (fun x ↦ fderiv ℝ (fun β ↦ h β x) β₀ (EuclideanSpace.single k 1)) 2
      (ν.withDensity (ENNReal.ofReal ∘ g β₀))) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        fderiv ℝ (fun β ↦ h β (X i ω)) β₀ (EuclideanSpace.single k 1) -
        fderiv ℝ (fun β ↦ ∫ x, h β x * g β x ∂ν) β₀ (EuclideanSpace.single k 1))
      atTop
      (fun _ ↦ -∫ x, u x k * h β₀ x ∂(ν.withDensity (ENNReal.ofReal ∘ g β₀))) := by
  let G₀ := ν.withDensity (ENNReal.ofReal ∘ g β₀)
  have hfderiv_zero : fderiv ℝ (fun β ↦ ∫ x, h β x * g β x ∂ν) β₀ = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hmean_zero]; simp
  have hint_G₀ : ∫ x, fderiv ℝ (fun β ↦ h β x) β₀ (EuclideanSpace.single k 1) ∂G₀ =
      -∫ x, u x k * h β₀ x ∂G₀ := by
    dsimp only [G₀]
    rw [integral_withDensity_eq_integral_toReal_smul₀
        (ENNReal.measurable_ofReal.comp_aemeasurable hg_meas)
        (ae_of_all ν fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀
        (ENNReal.measurable_ofReal.comp_aemeasurable hg_meas)
        (ae_of_all ν fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [Function.comp_apply]
    have hae₁ : (fun x ↦ (ENNReal.ofReal (g β₀ x)).toReal •
        fderiv ℝ (fun β ↦ h β x) β₀ (EuclideanSpace.single k 1)) =ᵐ[ν]
        fun x ↦ fderiv ℝ (fun β ↦ h β x) β₀ (EuclideanSpace.single k 1) * g β₀ x := by
      filter_upwards [hg_nn] with x hgx
      have hx' : 0 ≤ g β₀ x := hgx
      simp [ENNReal.toReal_ofReal hx', mul_comm]
    have hae₂ : (fun x ↦ (ENNReal.ofReal (g β₀ x)).toReal • (u x k * h β₀ x)) =ᵐ[ν]
        fun x ↦ u x k * h β₀ x * g β₀ x := by
      filter_upwards [hg_nn] with x hgx
      have hx' : 0 ≤ g β₀ x := hgx
      simp [ENNReal.toReal_ofReal hx', mul_comm]
    rw [integral_congr_ae hae₁, integral_congr_ae hae₂]
    exact integral_fderiv_mul_eq_neg_inner_score hmean_zero hdiff_h hdiff_g hscore hu_eq hA2
      hint₁ hint₂ k
  have hwlln := tendstoInMeasure_sampleMean_sub_integral hX hindep hdh_lp
  rw [tendstoInMeasure_iff_norm] at hwlln ⊢
  intro ε hε
  convert hwlln ε hε using 4
  ext ω
  rw [hfderiv_zero, zero_apply, sub_zero, hint_G₀, Pi.zero_apply, sub_zero]

private lemma tendstoInMeasure_mul_of_uniformTight_of_tendstoInMeasure_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {U W : ℕ → Ω → ℝ}
    (hU : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop, P {ω | K ≤ ‖U n ω‖} < ENNReal.ofReal η)
    (hW : TendstoInMeasure P W atTop 0) :
    TendstoInMeasure P (fun n ω ↦ U n ω * W n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hW ⊢
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  rcases eq_top_or_lt_top δ with rfl | hδ_top
  · exact ⟨0, fun _ _ ↦ le_top⟩
  have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ_top.ne
  obtain ⟨K, hK_pos, hK_ev⟩ := hU (δ.toReal / 2) (half_pos hδ_pos)
  have hW_ev := (ENNReal.tendsto_atTop_zero.mp (hW (ε / K) (div_pos hε hK_pos)))
    (ENNReal.ofReal (δ.toReal / 2)) (ENNReal.ofReal_pos.mpr (half_pos hδ_pos))
  rw [Filter.eventually_atTop] at hK_ev
  obtain ⟨N₁, hN₁⟩ := hK_ev
  obtain ⟨N₂, hN₂⟩ := hW_ev
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hKn := hN₁ n (le_of_max_le_left hn)
  have hWn := hN₂ n (le_of_max_le_right hn)
  have hsub : {ω | ε ≤ ‖U n ω * W n ω - (0 : ℕ → Ω → ℝ) n ω‖} ⊆
      {ω | K ≤ ‖U n ω‖} ∪ {ω | ε / K ≤ ‖W n ω - (0 : ℕ → Ω → ℝ) n ω‖} := by
    intro ω hω
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, norm_mul] at hω ⊢
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
    by_cases hUω : K ≤ ‖U n ω‖
    · exact Or.inl hUω
    · push Not at hUω
      right
      rw [div_le_iff₀' hK_pos]
      calc ε ≤ ‖U n ω‖ * ‖W n ω‖ := hω
        _ ≤ K * ‖W n ω‖ := mul_le_mul_of_nonneg_right hUω.le (norm_nonneg _)
  calc P {ω | ε ≤ ‖U n ω * W n ω - (0 : ℕ → Ω → ℝ) n ω‖}
    _ ≤ P ({ω | K ≤ ‖U n ω‖} ∪ {ω | ε / K ≤ ‖W n ω - (0 : ℕ → Ω → ℝ) n ω‖}) := measure_mono hsub
    _ ≤ P {ω | K ≤ ‖U n ω‖} + P {ω | ε / K ≤ ‖W n ω - (0 : ℕ → Ω → ℝ) n ω‖} :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ.toReal / 2) + ENNReal.ofReal (δ.toReal / 2) :=
      add_le_add hKn.le hWn
    _ = δ := by
      rw [← ENNReal.ofReal_add (half_pos hδ_pos).le (half_pos hδ_pos).le, add_halves,
        ENNReal.ofReal_toReal hδ_top.ne]

private lemma tendstoInMeasure_add_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : ℕ → Ω → ℝ}
    (hA : TendstoInMeasure P A atTop 0) (hB : TendstoInMeasure P B atTop 0) :
    TendstoInMeasure P (fun n ω ↦ A n ω + B n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hA hB ⊢
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hsum : Tendsto
      (fun n ↦ P {ω | ε / 2 ≤ ‖A n ω - (0 : Ω → ℝ) ω‖} + P {ω | ε / 2 ≤ ‖B n ω - (0 : Ω → ℝ) ω‖})
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hA (ε / 2) hhalf).add (hB (ε / 2) hhalf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hsub : {ω | ε ≤ ‖A n ω + B n ω - (0 : Ω → ℝ) ω‖} ⊆
      {ω | ε / 2 ≤ ‖A n ω - (0 : Ω → ℝ) ω‖} ∪ {ω | ε / 2 ≤ ‖B n ω - (0 : Ω → ℝ) ω‖} := by
    intro ω hω
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
    by_contra hall
    rw [not_or] at hall; push Not at hall
    have htri : ‖A n ω + B n ω‖ ≤ ‖A n ω‖ + ‖B n ω‖ := norm_add_le _ _
    linarith
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma tendstoInMeasure_sub_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : ℕ → Ω → ℝ}
    (hA : TendstoInMeasure P A atTop 0) (hB : TendstoInMeasure P B atTop 0) :
    TendstoInMeasure P (fun n ω ↦ A n ω - B n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hA hB ⊢
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hsum : Tendsto
      (fun n ↦ P {ω | ε / 2 ≤ ‖A n ω - (0 : Ω → ℝ) ω‖} + P {ω | ε / 2 ≤ ‖B n ω - (0 : Ω → ℝ) ω‖})
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hA (ε / 2) hhalf).add (hB (ε / 2) hhalf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hsub : {ω | ε ≤ ‖A n ω - B n ω - (0 : Ω → ℝ) ω‖} ⊆
      {ω | ε / 2 ≤ ‖A n ω - (0 : Ω → ℝ) ω‖} ∪ {ω | ε / 2 ≤ ‖B n ω - (0 : Ω → ℝ) ω‖} := by
    intro ω hω
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
    by_contra hall
    rw [not_or] at hall; push Not at hall
    have htri : ‖A n ω - B n ω‖ ≤ ‖A n ω‖ + ‖B n ω‖ := norm_sub_le _ _
    linarith
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma tendstoInMeasure_const_mul_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : ℝ) {A : ℕ → Ω → ℝ} (hA : TendstoInMeasure P A atTop 0) :
    TendstoInMeasure P (fun n ω ↦ c * A n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hA ⊢
  intro ε hε
  by_cases hc : c = 0
  · subst hc; simp [hε.not_ge]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  convert hA (ε / ‖c‖) (div_pos hε hc_pos) using 3
  ext ω
  simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, norm_mul, div_le_iff₀' hc_pos]

private lemma tendstoInMeasure_finset_sum_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {A : ι → ℕ → Ω → ℝ}
    (hA : ∀ i ∈ s, TendstoInMeasure P (A i) atTop 0) :
    TendstoInMeasure P (fun n ω ↦ ∑ i ∈ s, A i n ω) atTop 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [tendstoInMeasure_iff_norm]; intro ε hε
    simp [hε.not_ge]
  | insert a s ha ih =>
    have h1 := hA a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hfn : (fun n ω ↦ ∑ i ∈ insert a s, A i n ω) = fun n ω ↦ A a n ω + ∑ i ∈ s, A i n ω := by
      ext n ω; exact Finset.sum_insert ha
    rw [hfn]; exact tendstoInMeasure_add_zero h1 h2

/-- Proposition 1 (`\label{prop:process_equiv}`, `\eqref{eqn:process_equiv}`): under `(A1)` and
`(A2)`, when $\widehat{\beta}_n$ solves $v_{\widehat{\beta}_n, n}(\psi_{\widehat{\beta}_n}) = 0$
with $\sqrt{n}(\widehat{\beta}_n - \beta_0) = O_P(1)$ and invertible $A = \langle u_{\beta_0},
\psi_{\beta_0}^T \rangle_{G_{\beta_0}}$, both the Bahadur linear expansion
$\sqrt{n}(\widehat{\beta}_n - \beta_0) = A^{-1} v_{\beta_0, n}(\psi_{\beta_0}) + o_P(1)$ and the
Khmaladze projection equivalence $v_{\widehat{\beta}_n, n}(h_{\widehat{\beta}_n}) =
v_{\beta_0, n}(\Pi h_{\beta_0}) + o_P(1)$ hold in $P$-probability. -/
theorem khmaladze_projection_process_equiv {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} {p : ℕ}
    {G : EuclideanSpace ℝ (Fin p) → Measure 𝒳} {β₀ : EuclideanSpace ℝ (Fin p)}
    {X : ℕ → Ω → 𝒳} {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {u ψ : EuclideanSpace ℝ (Fin p) → Fin p → 𝒳 → ℝ}
    {h : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ}
    {gradV_h : ℕ → Ω → Fin p → ℝ} {gradV_ψ : Fin p → ℕ → Ω → Fin p → ℝ}
    (hA : IsUnit (crossGramL2 (G β₀) (u β₀) (ψ β₀)).det)
    (hh_int : Integrable (h β₀) (G β₀))
    (hψ_int : ∀ k, Integrable (ψ β₀ k) (G β₀))
    (hTight : ∀ k : Fin p, ∀ η > 0, ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      P {ω | K ≤ ‖Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)‖} < ENNReal.ofReal η)
    (hEst : ∀ (n : ℕ) ω (k : Fin p), funcEmpiricalProcess X (G (βHat n ω)) n (ψ (βHat n ω) k) ω = 0)
    (hTaylor_h : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ funcEmpiricalProcess X (G (βHat n ω)) n (h (βHat n ω)) ω -
        (funcEmpiricalProcess X (G β₀) n (h β₀) ω +
          ∑ k : Fin p, (βHat n ω k - β₀ k) * gradV_h n ω k)) atTop 0)
    (hTaylor_ψ : ∀ j : Fin p, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ funcEmpiricalProcess X (G (βHat n ω)) n (ψ (βHat n ω) j) ω -
        (funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω +
          ∑ k : Fin p, (βHat n ω k - β₀ k) * gradV_ψ j n ω k)) atTop 0)
    (hGrad_h : ∀ k : Fin p, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * gradV_h n ω k -
        (-∫ x, u β₀ k x * h β₀ x ∂(G β₀))) atTop 0)
    (hGrad_ψ : ∀ j k : Fin p, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * gradV_ψ j n ω k -
        (-∫ x, u β₀ k x * ψ β₀ j x ∂(G β₀))) atTop 0) :
    (∀ l : Fin p, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (βHat n ω l - β₀ l) -
        ∑ j : Fin p, (crossGramL2 (G β₀) (u β₀) (ψ β₀))⁻¹ j l *
          funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω) atTop 0) ∧
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ funcEmpiricalProcess X (G (βHat n ω)) n (h (βHat n ω)) ω -
        funcEmpiricalProcess X (G β₀) n (obliqueScoreProj (G β₀) (u β₀) (ψ β₀) (h β₀)) ω)
      atTop 0 := by
  set A := crossGramL2 (G β₀) (u β₀) (ψ β₀)
  have hlin_h : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ funcEmpiricalProcess X (G (βHat n ω)) n (h (βHat n ω)) ω -
        (funcEmpiricalProcess X (G β₀) n (h β₀) ω -
          ∑ k : Fin p, (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) *
            ∫ x, u β₀ k x * h β₀ x ∂(G β₀))) atTop 0 := by
    have hprod : TendstoInMeasure P
        (fun (n : ℕ) ω ↦ ∑ k : Fin p, (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) *
          ((Real.sqrt (n : ℝ))⁻¹ * gradV_h n ω k - (-∫ x, u β₀ k x * h β₀ x ∂(G β₀))))
        atTop 0 :=
      tendstoInMeasure_finset_sum_zero Finset.univ fun k _ ↦
        tendstoInMeasure_mul_of_uniformTight_of_tendstoInMeasure_zero (hTight k) (hGrad_h k)
    have hcomb := tendstoInMeasure_add_zero hTaylor_h hprod
    refine hcomb.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ae_of_all P fun ω ↦ ?_
    dsimp only
    have hs : Real.sqrt (n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    have hsum_id : (∑ k : Fin p, (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) *
        ((Real.sqrt (n : ℝ))⁻¹ * gradV_h n ω k - (-∫ x, u β₀ k x * h β₀ x ∂(G β₀)))) =
      (∑ k : Fin p, (βHat n ω k - β₀ k) * gradV_h n ω k) +
        ∑ k : Fin p, (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) *
          ∫ x, u β₀ k x * h β₀ x ∂(G β₀) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k) * ((Real.sqrt (n : ℝ))⁻¹ * gradV_h n ω k) =
          (βHat n ω k - β₀ k) * gradV_h n ω k := by
        calc Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k) * ((Real.sqrt (n : ℝ))⁻¹ * gradV_h n ω k)
          _ = (Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) *
                ((βHat n ω k - β₀ k) * gradV_h n ω k) := by ring
          _ = (βHat n ω k - β₀ k) * gradV_h n ω k := by rw [mul_inv_cancel₀ hs, one_mul]
      calc (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) *
            ((Real.sqrt (n : ℝ))⁻¹ * gradV_h n ω k - (-∫ x, u β₀ k x * h β₀ x ∂(G β₀)))
        _ = Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k) * ((Real.sqrt (n : ℝ))⁻¹ * gradV_h n ω k) +
              (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) * ∫ x, u β₀ k x * h β₀ x ∂(G β₀) := by
          ring
        _ = (βHat n ω k - β₀ k) * gradV_h n ω k +
              (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) * ∫ x, u β₀ k x * h β₀ x ∂(G β₀) := by
          rw [h1]
    rw [hsum_id]; ring
  have hlin_ψ (j : Fin p) : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (∑ k : Fin p, A k j * (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k))) -
        funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω) atTop 0 := by
    have hprod : TendstoInMeasure P
        (fun (n : ℕ) ω ↦ ∑ k : Fin p, (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) *
          ((Real.sqrt (n : ℝ))⁻¹ * gradV_ψ j n ω k - (-∫ x, u β₀ k x * ψ β₀ j x ∂(G β₀))))
        atTop 0 :=
      tendstoInMeasure_finset_sum_zero Finset.univ fun k _ ↦
        tendstoInMeasure_mul_of_uniformTight_of_tendstoInMeasure_zero (hTight k) (hGrad_ψ j k)
    have hcomb := tendstoInMeasure_add_zero (hTaylor_ψ j) hprod
    refine hcomb.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ae_of_all P fun ω ↦ ?_
    dsimp only
    rw [hEst n ω j]
    have hs : Real.sqrt (n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    have hsum_id : (∑ k : Fin p, (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) *
        ((Real.sqrt (n : ℝ))⁻¹ * gradV_ψ j n ω k - (-∫ x, u β₀ k x * ψ β₀ j x ∂(G β₀)))) =
      (∑ k : Fin p, (βHat n ω k - β₀ k) * gradV_ψ j n ω k) +
        ∑ k : Fin p, A k j * (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k) *
          ((Real.sqrt (n : ℝ))⁻¹ * gradV_ψ j n ω k) =
          (βHat n ω k - β₀ k) * gradV_ψ j n ω k := by
        calc Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k) *
              ((Real.sqrt (n : ℝ))⁻¹ * gradV_ψ j n ω k)
          _ = (Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) *
                ((βHat n ω k - β₀ k) * gradV_ψ j n ω k) := by ring
          _ = (βHat n ω k - β₀ k) * gradV_ψ j n ω k := by rw [mul_inv_cancel₀ hs, one_mul]
      dsimp only [A]; rw [crossGramL2_apply]
      calc (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) *
            ((Real.sqrt (n : ℝ))⁻¹ * gradV_ψ j n ω k - (-∫ x, u β₀ k x * ψ β₀ j x ∂(G β₀)))
        _ = Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k) *
              ((Real.sqrt (n : ℝ))⁻¹ * gradV_ψ j n ω k) +
              (∫ x, u β₀ k x * ψ β₀ j x ∂(G β₀)) *
                (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) := by ring
        _ = (βHat n ω k - β₀ k) * gradV_ψ j n ω k +
              (∫ x, u β₀ k x * ψ β₀ j x ∂(G β₀)) *
                (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) := by rw [h1]
    rw [hsum_id]; ring
  have hbahadur (l : Fin p) : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (βHat n ω l - β₀ l) -
        ∑ j : Fin p, A⁻¹ j l * funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω) atTop 0 := by
    have hsum := tendstoInMeasure_finset_sum_zero Finset.univ fun j _ ↦
      tendstoInMeasure_const_mul_zero (A⁻¹ j l) (hlin_ψ j)
    have heq : (fun (n : ℕ) ω ↦ ∑ j : Fin p, A⁻¹ j l *
          ((∑ k : Fin p, A k j * (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k))) -
            funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω)) =
        fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (βHat n ω l - β₀ l) -
          ∑ j : Fin p, A⁻¹ j l * funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω := by
      ext n ω
      have hsplit : (∑ j : Fin p, A⁻¹ j l *
            ((∑ k : Fin p, A k j * (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k))) -
              funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω)) =
          (∑ j : Fin p, A⁻¹ j l *
            ∑ k : Fin p, A k j * (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k))) -
          ∑ j : Fin p, A⁻¹ j l * funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ mul_sub _ _ _
      rw [hsplit]
      congr 1
      have hdist : (∑ j : Fin p, A⁻¹ j l *
            ∑ k : Fin p, A k j * (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k))) =
          ∑ j : Fin p, ∑ k : Fin p,
            A⁻¹ j l * (A k j * (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k))) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      rw [hdist, Finset.sum_comm]
      have hinv (k : Fin p) : (∑ j : Fin p, A⁻¹ j l *
          (A k j * (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)))) =
          (A * A⁻¹) k l * (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hinv, Matrix.mul_nonsing_inv A hA]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rwa [heq] at hsum
  refine ⟨hbahadur, ?_⟩
  have hsub_term := tendstoInMeasure_finset_sum_zero Finset.univ fun k _ ↦
    tendstoInMeasure_const_mul_zero (∫ x, u β₀ k x * h β₀ x ∂(G β₀)) (hbahadur k)
  have hfinal := tendstoInMeasure_sub_zero hlin_h hsub_term
  have heq_final : (fun (n : ℕ) ω ↦ (funcEmpiricalProcess X (G (βHat n ω)) n (h (βHat n ω)) ω -
        (funcEmpiricalProcess X (G β₀) n (h β₀) ω -
          ∑ k : Fin p, (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) *
            ∫ x, u β₀ k x * h β₀ x ∂(G β₀))) -
      ∑ k : Fin p, (∫ x, u β₀ k x * h β₀ x ∂(G β₀)) *
        (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k) -
          ∑ j : Fin p, A⁻¹ j k * funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω)) =
    fun (n : ℕ) ω ↦ funcEmpiricalProcess X (G (βHat n ω)) n (h (βHat n ω)) ω -
      funcEmpiricalProcess X (G β₀) n (obliqueScoreProj (G β₀) (u β₀) (ψ β₀) (h β₀)) ω := by
    ext n ω
    rw [funcEmpiricalProcess_obliqueScoreProj X (u β₀) (ψ β₀) hh_int hψ_int n ω]
    have hrearr : (∑ k : Fin p, (∫ x, u β₀ k x * h β₀ x ∂(G β₀)) *
          ∑ j : Fin p, A⁻¹ j k * funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω) =
        ∑ k : Fin p, funcEmpiricalProcess X (G β₀) n (ψ β₀ k) ω *
          ∑ l : Fin p, A⁻¹ k l * ∫ z, u β₀ l z * h β₀ z ∂(G β₀) := by
      have hdist₁ : (∑ k : Fin p, (∫ x, u β₀ k x * h β₀ x ∂(G β₀)) *
            ∑ j : Fin p, A⁻¹ j k * funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω) =
          ∑ k : Fin p, ∑ j : Fin p, (∫ x, u β₀ k x * h β₀ x ∂(G β₀)) *
            (A⁻¹ j k * funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      have hdist₂ : (∑ k : Fin p, funcEmpiricalProcess X (G β₀) n (ψ β₀ k) ω *
            ∑ l : Fin p, A⁻¹ k l * ∫ z, u β₀ l z * h β₀ z ∂(G β₀)) =
          ∑ k : Fin p, ∑ l : Fin p, funcEmpiricalProcess X (G β₀) n (ψ β₀ k) ω *
            (A⁻¹ k l * ∫ z, u β₀ l z * h β₀ z ∂(G β₀)) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      rw [hdist₁, hdist₂, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hsub_split : (∑ k : Fin p, (∫ x, u β₀ k x * h β₀ x ∂(G β₀)) *
          (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k) -
            ∑ j : Fin p, A⁻¹ j k * funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω)) =
        (∑ k : Fin p, (Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)) *
          ∫ x, u β₀ k x * h β₀ x ∂(G β₀)) -
        ∑ k : Fin p, (∫ x, u β₀ k x * h β₀ x ∂(G β₀)) *
          ∑ j : Fin p, A⁻¹ j k * funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsub_split, hrearr]
    abel
  rwa [heq_final] at hfinal

/-- Proposition 2 (`\label{prop3}`, `\eqref{prop:3_result}`): for score-projected residuals
$\widetilde{h}_{j, \beta} = \mathrm{scoreResidualFun}\,(G_\beta)\,(\Gamma_\beta^{-1/2} u_\beta)\,
(h_{j, \beta})$, $\Pi \widetilde{h}_{j, \beta_0} = \widetilde{h}_{j, \beta_0}$ and
$v_{\widehat{\beta}_n, n}(\widetilde{h}_{j, \widehat{\beta}_n}) -
v_{\beta_0, n}(\widetilde{h}_{j, \beta_0}) \to 0$ in $P$-probability. -/
theorem scoreResidual_process_equiv {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} {p : ℕ}
    {G : EuclideanSpace ℝ (Fin p) → Measure 𝒳} {β₀ : EuclideanSpace ℝ (Fin p)}
    [IsFiniteMeasure (G β₀)]
    {X : ℕ → Ω → 𝒳} {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {u ψ : EuclideanSpace ℝ (Fin p) → Fin p → 𝒳 → ℝ}
    {h : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ}
    {gradV_ht : ℕ → Ω → Fin p → ℝ} {gradV_ψ : Fin p → ℕ → Ω → Fin p → ℝ}
    (hpos : (gramMatrixL2 (G β₀) (u β₀)).PosDef)
    (hu : ∀ k, MemLp (u β₀ k) 2 (G β₀))
    (hh : MemLp (h β₀) 2 (G β₀))
    (hA : IsUnit (crossGramL2 (G β₀) (u β₀) (ψ β₀)).det)
    (hψ_int : ∀ k, Integrable (ψ β₀ k) (G β₀))
    (hTight : ∀ k : Fin p, ∀ η > 0, ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      P {ω | K ≤ ‖Real.sqrt (n : ℝ) * (βHat n ω k - β₀ k)‖} < ENNReal.ofReal η)
    (hEst : ∀ (n : ℕ) ω (k : Fin p), funcEmpiricalProcess X (G (βHat n ω)) n (ψ (βHat n ω) k) ω = 0)
    (hTaylor_ht : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ funcEmpiricalProcess X (G (βHat n ω)) n
          (scoreResidualFun (G (βHat n ω)) (orthonormalizeVec (G (βHat n ω)) (u (βHat n ω)))
            (h (βHat n ω))) ω -
        (funcEmpiricalProcess X (G β₀) n
            (scoreResidualFun (G β₀) (orthonormalizeVec (G β₀) (u β₀)) (h β₀)) ω +
          ∑ k : Fin p, (βHat n ω k - β₀ k) * gradV_ht n ω k)) atTop 0)
    (hTaylor_ψ : ∀ j : Fin p, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ funcEmpiricalProcess X (G (βHat n ω)) n (ψ (βHat n ω) j) ω -
        (funcEmpiricalProcess X (G β₀) n (ψ β₀ j) ω +
          ∑ k : Fin p, (βHat n ω k - β₀ k) * gradV_ψ j n ω k)) atTop 0)
    (hGrad_ht : ∀ k : Fin p, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * gradV_ht n ω k -
        (-∫ x, u β₀ k x *
          scoreResidualFun (G β₀) (orthonormalizeVec (G β₀) (u β₀)) (h β₀) x ∂(G β₀))) atTop 0)
    (hGrad_ψ : ∀ j k : Fin p, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * gradV_ψ j n ω k -
        (-∫ x, u β₀ k x * ψ β₀ j x ∂(G β₀))) atTop 0) :
    (obliqueScoreProj (G β₀) (u β₀) (ψ β₀)
        (scoreResidualFun (G β₀) (orthonormalizeVec (G β₀) (u β₀)) (h β₀)) =
      scoreResidualFun (G β₀) (orthonormalizeVec (G β₀) (u β₀)) (h β₀)) ∧
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ funcEmpiricalProcess X (G (βHat n ω)) n
          (scoreResidualFun (G (βHat n ω)) (orthonormalizeVec (G (βHat n ω)) (u (βHat n ω)))
            (h (βHat n ω))) ω -
        funcEmpiricalProcess X (G β₀) n
          (scoreResidualFun (G β₀) (orthonormalizeVec (G β₀) (u β₀)) (h β₀)) ω) atTop 0 := by
  let ht : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ := fun β ↦
    scoreResidualFun (G β) (orthonormalizeVec (G β) (u β)) (h β)
  have hpi : obliqueScoreProj (G β₀) (u β₀) (ψ β₀) (ht β₀) = ht β₀ :=
    funext fun x ↦ obliqueScoreProj_scoreResidualFun hpos hu hh x
  have hht_int : Integrable (ht β₀) (G β₀) :=
    (memLp_scoreResidualFun (memLp_orthonormalizeVec hu) hh).integrable one_le_two
  obtain ⟨_, hequiv⟩ := khmaladze_projection_process_equiv (h := ht) hA hht_int hψ_int hTight
    hEst hTaylor_ht hTaylor_ψ hGrad_ht hGrad_ψ
  rw [hpi] at hequiv
  exact ⟨hpi, hequiv⟩

/-- Distributional invariance of the $M$-dimensional score-residual empirical process vector under
parameter estimation: if each coordinate satisfies `TendstoInMeasure` equivalence and the
true-$\beta_0$ vector converges in distribution to $Z$, then the estimated-$\widehat{\beta}_n$
vector converges in distribution to $Z$. -/
theorem scoreResidual_tendstoInDistribution_of_est {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {M : ℕ}
    {VEst VTrue : ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    {Z : Ω' → EuclideanSpace ℝ (Fin M)}
    (hEstMeas : ∀ n, AEMeasurable (VEst n) P)
    (hCoord : ∀ j : Fin M, TendstoInMeasure P (fun n ω ↦ VEst n ω j - VTrue n ω j) atTop 0)
    (hTrue : TendstoInDistribution VTrue atTop Z (fun _ ↦ P) P') :
    TendstoInDistribution VEst atTop Z (fun _ ↦ P) P' := by
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hTrue hEstMeas ?_
  intro ε hε
  by_cases hM : M = 0
  · subst hM
    have hzero : ∀ n ω, dist (VEst n ω) (VTrue n ω) = 0 := by
      intro n ω; rw [dist_eq_norm, Subsingleton.elim (VEst n ω - VTrue n ω) 0, norm_zero]
    have hemp : ∀ n, {ω | ε ≤ dist (VEst n ω) (VTrue n ω)} = ∅ := fun n ↦ by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      rw [hzero]
      exact hε
    simp only [hemp, Measure.real_def, measure_empty, ENNReal.toReal_zero, tendsto_const_nhds]
  have hM_pos : (0 : ℝ) < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsub (n : ℕ) : {ω | ε ≤ dist (VEst n ω) (VTrue n ω)} ⊆
      ⋃ j : Fin M,
        {ω | ε / Real.sqrt (M : ℝ) ≤ ‖(VEst n ω j - VTrue n ω j) - (0 : Ω → ℝ) ω‖} := by
    intro ω hω
    rw [mem_ofPred_eq, dist_eq_norm, EuclideanSpace.norm_eq] at hω
    simp only [PiLp.sub_apply] at hω
    by_contra hall
    rw [mem_iUnion] at hall; push Not at hall
    have hsum_lt : ∑ j : Fin M, ‖VEst n ω j - VTrue n ω j‖ ^ 2 < ε ^ 2 := by
      calc ∑ j : Fin M, ‖VEst n ω j - VTrue n ω j‖ ^ 2
        _ < ∑ _j : Fin M, (ε / Real.sqrt (M : ℝ)) ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty
            ⟨⟨0, Nat.pos_of_ne_zero hM⟩, Finset.mem_univ _⟩ fun j _ ↦ ?_
          have hj := hall j
          rw [mem_ofPred_eq] at hj
          simp only [Pi.zero_apply, sub_zero] at hj
          push Not at hj
          have hnn : 0 ≤ ‖VEst n ω j - VTrue n ω j‖ := norm_nonneg _
          have hdpos : 0 < ε / Real.sqrt (M : ℝ) := div_pos hε hM_pos
          exact sq_lt_sq' (by linarith) hj
        _ = (M : ℝ) * (ε / Real.sqrt (M : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ε ^ 2 := by
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
          field_simp [(Nat.cast_ne_zero.mpr hM)]
    have hnorm_lt : Real.sqrt (∑ j : Fin M, ‖VEst n ω j - VTrue n ω j‖ ^ 2) < ε := by
      rw [← Real.sqrt_sq hε.le]
      exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt
    linarith
  have hsum_tend : Tendsto
      (fun n ↦ ∑ j : Fin M,
        P {ω | ε / Real.sqrt (M : ℝ) ≤ ‖(VEst n ω j - VTrue n ω j) - (0 : Ω → ℝ) ω‖})
      atTop (𝓝 0) := by
    have hgen (s : Finset (Fin M)) : Tendsto
        (fun n ↦ ∑ j ∈ s,
          P {ω | ε / Real.sqrt (M : ℝ) ≤ ‖(VEst n ω j - VTrue n ω j) - (0 : Ω → ℝ) ω‖})
        atTop (𝓝 0) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, tendsto_const_nhds]
      | insert a s ha ih =>
        have ha_tend := (tendstoInMeasure_iff_norm.mp (hCoord a))
          (ε / Real.sqrt (M : ℝ)) (div_pos hε hM_pos)
        simpa only [Finset.sum_insert ha, add_zero] using ha_tend.add ih
    exact hgen Finset.univ
  have henn_tend : Tendsto (fun n ↦ P {ω | ε ≤ dist (VEst n ω) (VTrue n ω)}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
      (fun _ ↦ zero_le)
      (fun n ↦ (measure_mono (hsub n)).trans (measure_iUnion_fintype_le (μ := P) _))
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp henn_tend
  rw [ENNReal.toReal_zero] at hreal
  exact hreal

end ProjectedBootstrapAsymptotics

end Papers.arxiv_2508_01973
