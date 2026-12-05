module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03347.Reversibility

/-!
# Covariant Formulation of Itô SDEs (Graham–Diósi Section 3.2)

This module formalizes Section 3.2 of Ayala, Dirr, Pavliotis, and Zimmer (`arXiv:2511.03347v1`)
under standard Lean axioms, proving the repaired Graham–Diósi equivalence together with explicit
counterexamples refuting the inverted-density formula in the source text:

1. **Repaired covariant Graham drift correction**:
   `grahamCovariantDriftCorr σ x μ := (riemannianVolDensity σ x)⁻¹ * ∑ α, ∂_α (√ω_M · M^{α μ})`
   equals `rowCovDiv σ (diffusionMatrix σ) x μ` unconditionally
   (`grahamCovariantDriftCorr_eq_rowCovDiv`).
2. **Repaired Diósi equivalence**: under the weaker geometric incompressibility condition
   $\sigma\,(\nabla^c \cdot \sigma^\top) = 0$ (and in particular under $\nabla^c \cdot \sigma^\top
   = 0$, or unconditionally in $d = m = 1$), `noiseDriftCorrection σ x` equals
   `grahamCovariantDriftCorr σ x`, so the Stratonovich SDE with drift $B -
   \mathrm{grahamCovariantDriftCorr}\,\sigma$ agrees with the Itô SDE with drift $B$
   (`diosi_noiseDriftCorrection_eq_grahamCovariantDriftCorr`,
   `diosi_stratonovich_eq_ito_of_repaired_graham`).
3. **Counterexamples to the literal source expressions (`main.tex:661, 673, 693, 703-705`)**:
   defining `paperGrahamWrongCorr` and `paperDiosiSingleTerm` with the paper's inverted factors
   $\sqrt{\omega_M}\,\partial_\alpha(M^{\alpha\mu}/\sqrt{\omega_M})$, we prove that it flips the
   sign of the Christoffel trace term (`paperGrahamWrongCorr_eq_euclideanRowDiv_sub_christoffel`)
   and refute `main.tex:703-705`, `main.tex:693`, and `main.tex:661, 673` vs `682` on the smooth
   uniformly elliptic divergence-free 1D witness `sinPerturbedVol1D` ($6 \neq 2$).

## Main declarations

* `Papers.arxiv_2511_03347.grahamCovariantDriftCorr`
* `Papers.arxiv_2511_03347.grahamCovariantDriftCorr_eq_rowCovDiv`
* `Papers.arxiv_2511_03347.diosi_noiseDriftCorrection_eq_grahamCovariantDriftCorr`
* `Papers.arxiv_2511_03347.diosi_stratonovich_eq_ito_of_repaired_graham`
* `Papers.arxiv_2511_03347.paperGrahamWrongCorr`,
  `Papers.arxiv_2511_03347.paperDiosiSingleTerm`,
  `Papers.arxiv_2511_03347.paperGrahamWrongCorr_eq_euclideanRowDiv_sub_christoffel`
* `Papers.arxiv_2511_03347.not_paperGrahamWrongCorr_eq_rowCovDiv`,
  `Papers.arxiv_2511_03347.not_paperGrahamWrongCorr_eq_noiseDriftCorrection`,
  `Papers.arxiv_2511_03347.not_paperGraham_drift_eq_stratonovich_to_ito`

## Source correspondence

Corresponds to `main.tex`, Section 3.2 (`main.tex:652-713`).

## Formalization Notes

* `main.tex:661, 673, 693, 703-705`: places $\sqrt{\omega_M}$ outside and $1/\sqrt{\omega_M}$
  inside the derivative (giving $-\Gamma^k_{k\alpha}$ instead of $+\Gamma^k_{k\alpha}$), and
  `main.tex:693, 703-705` omits summation over the contracted index; refuted on
  `sinPerturbedVol1D` ($6 \neq 2$) by `not_paperGrahamWrongCorr_eq_rowCovDiv`,
  `not_paperGrahamWrongCorr_eq_noiseDriftCorrection`, and
  `not_paperGraham_drift_eq_stratonovich_to_ito`.
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Matrix Set ProbabilityTheory
open scoped ContDiff

/-! ### Private derivative and matrix helpers -/

private lemma coordPartial_mul_at_gd {d : ℕ} (i : Fin d) {F G : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    coordPartial i (fun y ↦ F y * G y) x =
      coordPartial i F x * G x + F x * coordPartial i G x := by
  simpa [coordPartial_apply, vecFieldAct_apply] using
    vecFieldAct_mul (fun _ ↦ Pi.single i (1 : ℝ)) hF hG

private lemma isSymm_diffusionMatrix_entry_gd {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) (i j : Fin d) :
    diffusionMatrix σ x i j = diffusionMatrix σ x j i := by
  simpa [Matrix.transpose_apply] using congrFun (congrFun (diffusionMatrix_isSymm σ x).eq j) i

private lemma differentiableAt_diffusionMatrix_entry_gd {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x) (i j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ diffusionMatrix σ y i j) x := by
  simp_rw [diffusionMatrix_entry]
  exact DifferentiableAt.fun_sum fun ℓ _ ↦ (hσ i ℓ).mul (hσ j ℓ)

private lemma coordPartial_inv_riemannianVolDensity {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) (α : Fin d) :
    coordPartial α (fun y ↦ (riemannianVolDensity σ y)⁻¹) x =
      -(coordPartial α (riemannianVolDensity σ) x / riemannianVolDensity σ x ^ 2) := by
  have hρ_pos := riemannianVolDensity_pos hpos
  have hρ_diff := differentiableAt_riemannianVolDensity hσ hpos
  let r : ℝ → ℝ := fun t ↦ riemannianVolDensity σ (Function.update x α t)
  have hr_diff : DifferentiableAt ℝ r (x α) :=
    (by simpa only [Function.update_eq_self] using hρ_diff :
      DifferentiableAt ℝ (riemannianVolDensity σ) (Function.update x α (x α))).comp (x α)
      (differentiable_update_coord x α).differentiableAt
  have hr_deriv : HasDerivAt r (coordPartial α (riemannianVolDensity σ) x) (x α) := by
    rw [coordPartial_eq_deriv_update]
    exact hr_diff.hasDerivAt
  have hr0 : r (x α) = riemannianVolDensity σ x := by simp [r]
  have hinv : HasDerivAt (fun t ↦ (r t)⁻¹)
      (-coordPartial α (riemannianVolDensity σ) x / r (x α) ^ 2) (x α) :=
    hr_deriv.fun_inv (by rw [hr0]; exact hρ_pos.ne')
  rw [coordPartial_eq_deriv_update]
  change deriv (fun t ↦ (r t)⁻¹) (x α) = _
  rw [hinv.deriv, hr0, neg_div]

/-! ### Repaired Graham covariant drift correction and Diósi theorem -/

/-- Repaired covariant Graham drift correction
$\frac{1}{\sqrt{\omega_M(x)}} \sum_{\alpha=1}^d \partial_\alpha \bigl(\sqrt{\omega_M(x)}\,
M^{\alpha\mu}(x)\bigr)$. -/
noncomputable def grahamCovariantDriftCorr {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) (μ : Fin d) : ℝ :=
  (riemannianVolDensity σ x)⁻¹ *
    ∑ α : Fin d, coordPartial α (fun y ↦ riemannianVolDensity σ y * diffusionMatrix σ y α μ) x

/-- Definitional function equality for `grahamCovariantDriftCorr`. -/
theorem grahamCovariantDriftCorr_def {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    grahamCovariantDriftCorr σ = fun x μ ↦ (riemannianVolDensity σ x)⁻¹ * ∑ α : Fin d,
      coordPartial α (fun y ↦ riemannianVolDensity σ y * diffusionMatrix σ y α μ) x := by rfl

/-- Pointwise evaluation of `grahamCovariantDriftCorr`. -/
@[simp, grind =] theorem grahamCovariantDriftCorr_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) (μ : Fin d) :
    grahamCovariantDriftCorr σ x μ = (riemannianVolDensity σ x)⁻¹ *
      ∑ α : Fin d, coordPartial α (fun y ↦ riemannianVolDensity σ y * diffusionMatrix σ y α μ) x :=
  by rfl

/-- Unconditional identity (`RHSofdiosimatching` repaired): `grahamCovariantDriftCorr` equals the
row covariant divergence `rowCovDiv σ (diffusionMatrix σ)`. -/
theorem grahamCovariantDriftCorr_eq_rowCovDiv {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) :
    grahamCovariantDriftCorr σ x = rowCovDiv σ (diffusionMatrix σ) x := by
  have hρ_pos := riemannianVolDensity_pos hpos
  have hρ_diff := differentiableAt_riemannianVolDensity hσ hpos
  have hM_diff := differentiableAt_diffusionMatrix_entry_gd hσ
  ext μ
  rw [grahamCovariantDriftCorr_apply, Finset.mul_sum]
  have hterm : ∀ α : Fin d,
      (riemannianVolDensity σ x)⁻¹ *
          coordPartial α (fun y ↦ riemannianVolDensity σ y * diffusionMatrix σ y α μ) x =
        coordPartial α (fun y ↦ diffusionMatrix σ y μ α) x +
          (∑ i : Fin d, christoffelCoord σ x i α i) * diffusionMatrix σ x μ α := fun α ↦ by
    rw [coordPartial_mul_at_gd α hρ_diff (hM_diff α μ), mul_add, ← mul_assoc,
      ← christoffelCoord_trace_eq_inv_sqrt_mul_coordPartial hσ hpos α, ← mul_assoc,
      inv_mul_cancel₀ hρ_pos.ne', one_mul, isSymm_diffusionMatrix_entry_gd σ x α μ,
      show (fun y ↦ diffusionMatrix σ y α μ) = fun y ↦ diffusionMatrix σ y μ α from
        funext fun y ↦ isSymm_diffusionMatrix_entry_gd σ y α μ, add_comm]
  simp_rw [hterm, Finset.sum_add_distrib, rowCovDiv_apply, euclideanRowDiv_apply]

/-- Repaired Diósi matching identity (`eq: SDE diosi with Graham`, `StratoSDEcondGeo`): under
$\sigma(x)\,(\nabla^c \cdot \sigma^\top)(x) = 0$, the Stratonovich-to-Itô correction equals
`grahamCovariantDriftCorr σ x`. -/
theorem diosi_noiseDriftCorrection_eq_grahamCovariantDriftCorr {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef)
    (hcond : σ x *ᵥ rowCovDiv σ (fun y ↦ (σ y).transpose) x = 0) :
    noiseDriftCorrection σ x = grahamCovariantDriftCorr σ x := by
  rw [← rowCovDiv_sub_mulVec_transpose_eq_noiseDriftCorrection σ x, hcond, sub_zero,
    grahamCovariantDriftCorr_eq_rowCovDiv hσ hpos]

/-- Diósi matching identity under the stronger divergence-free condition `diosicond`
$\nabla^c \cdot \sigma^\top(x) = 0$. -/
theorem diosi_noiseDriftCorrection_eq_grahamCovariantDriftCorr_of_rowCovDiv_transpose
    {d m : ℕ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef)
    (hdiv : rowCovDiv σ (fun y ↦ (σ y).transpose) x = 0) :
    noiseDriftCorrection σ x = grahamCovariantDriftCorr σ x :=
  diosi_noiseDriftCorrection_eq_grahamCovariantDriftCorr hσ hpos (by rw [hdiv, Matrix.mulVec_zero])

/-- Repaired SDE equivalence (`eq: SDE diosi with Graham` vs `eq: Ito SDE B`): under
$\sigma(x)\,(\nabla^c \cdot \sigma^\top)(x) = 0$, converting the Stratonovich drift
$B - \mathrm{grahamCovariantDriftCorr}\,\sigma$ to Itô form recovers $B$. -/
theorem diosi_stratonovich_eq_ito_of_repaired_graham {d m : ℕ}
    (B : (Fin d → ℝ) → Fin d → ℝ)
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef)
    (hcond : σ x *ᵥ rowCovDiv σ (fun y ↦ (σ y).transpose) x = 0) :
    noiseConvertedDrift (1 / 2 : ℝ) 0 (fun y ↦ B y - grahamCovariantDriftCorr σ y) σ x =
      B x := by
  rw [noiseConvertedDrift_stratonovich_to_ito,
    diosi_noiseDriftCorrection_eq_grahamCovariantDriftCorr hσ hpos hcond, sub_add_cancel]

/-- In dimension $d = m = 1$, Diósi's repaired Stratonovich-to-Itô equivalence with Graham's
covariant drift correction holds unconditionally for every differentiable nondegenerate $\sigma$. -/
theorem diosi_stratonovich_eq_ito_oneDim (B : (Fin 1 → ℝ) → Fin 1 → ℝ)
    {σ : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ} {x : Fin 1 → ℝ}
    (hσ : DifferentiableAt ℝ (fun y ↦ σ y 0 0) x)
    (hpos : (diffusionMatrix σ x).PosDef) :
    noiseDriftCorrection σ x = grahamCovariantDriftCorr σ x ∧
      noiseConvertedDrift (1 / 2 : ℝ) 0 (fun y ↦ B y - grahamCovariantDriftCorr σ y) σ x =
        B x := by
  have hσ' : ∀ i ℓ : Fin 1, DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x := fun i ℓ ↦ by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim ℓ 0
    exact hσ
  have hcond : σ x *ᵥ rowCovDiv σ (fun y ↦ (σ y).transpose) x = 0 := by
    rw [rowCovDiv_transpose_oneDim_eq_zero hσ hpos, Matrix.mulVec_zero]
  exact ⟨diosi_noiseDriftCorrection_eq_grahamCovariantDriftCorr hσ' hpos hcond,
    diosi_stratonovich_eq_ito_of_repaired_graham B hσ' hpos hcond⟩

/-! ### Literal paper expressions and Christoffel sign inversion -/

/-- Literal Graham correction from `main.tex:661, 673` with inverted volume-density factors:
$\sqrt{\omega_M(x)} \sum_\alpha \partial_\alpha \bigl(M^{\alpha\mu}(x) / \sqrt{\omega_M(x)}\bigr)$.
-/
noncomputable def paperGrahamWrongCorr {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) (μ : Fin d) : ℝ :=
  riemannianVolDensity σ x *
    ∑ α : Fin d, coordPartial α (fun y ↦ diffusionMatrix σ y α μ * (riemannianVolDensity σ y)⁻¹) x

/-- Definitional function equality for `paperGrahamWrongCorr`. -/
theorem paperGrahamWrongCorr_def {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    paperGrahamWrongCorr σ = fun x μ ↦ riemannianVolDensity σ x * ∑ α : Fin d,
      coordPartial α (fun y ↦ diffusionMatrix σ y α μ * (riemannianVolDensity σ y)⁻¹) x := by
  rfl

/-- Pointwise evaluation of `paperGrahamWrongCorr`. -/
@[simp, grind =] theorem paperGrahamWrongCorr_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) (μ : Fin d) :
    paperGrahamWrongCorr σ x μ = riemannianVolDensity σ x * ∑ α : Fin d,
      coordPartial α (fun y ↦ diffusionMatrix σ y α μ * (riemannianVolDensity σ y)⁻¹) x := by
  rfl

/-- Literal un-summed single term $\sqrt{\omega_M(x)}\,\partial_j\bigl(M^{ij}(x) /
\sqrt{\omega_M(x)}\bigr)$ from `main.tex:693, 703-705`. -/
noncomputable def paperDiosiSingleTerm {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) (i j : Fin d) : ℝ :=
  riemannianVolDensity σ x *
    coordPartial j (fun y ↦ diffusionMatrix σ y i j * (riemannianVolDensity σ y)⁻¹) x

/-- Definitional function equality for `paperDiosiSingleTerm`. -/
theorem paperDiosiSingleTerm_def {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    paperDiosiSingleTerm σ = fun x i j ↦ riemannianVolDensity σ x *
      coordPartial j (fun y ↦ diffusionMatrix σ y i j * (riemannianVolDensity σ y)⁻¹) x := by
  rfl

/-- Pointwise evaluation of `paperDiosiSingleTerm`. -/
@[simp, grind =] theorem paperDiosiSingleTerm_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) (i j : Fin d) :
    paperDiosiSingleTerm σ x i j = riemannianVolDensity σ x *
      coordPartial j (fun y ↦ diffusionMatrix σ y i j * (riemannianVolDensity σ y)⁻¹) x := by
  rfl

/-- Exact expansion of `paperGrahamWrongCorr`, exhibiting the opposite sign $-\Gamma^k_{k\alpha}$ on
the Christoffel trace correction compared to `rowCovDiv`. -/
theorem paperGrahamWrongCorr_eq_euclideanRowDiv_sub_christoffel {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) (μ : Fin d) :
    paperGrahamWrongCorr σ x μ =
      euclideanRowDiv (diffusionMatrix σ) x μ -
        ∑ α : Fin d, (∑ k : Fin d, christoffelCoord σ x k α k) * diffusionMatrix σ x μ α := by
  have hρ_pos := riemannianVolDensity_pos hpos
  have hρ_diff := differentiableAt_riemannianVolDensity hσ hpos
  have hM_diff := differentiableAt_diffusionMatrix_entry_gd hσ
  have hρ_inv_diff : DifferentiableAt ℝ (fun y ↦ (riemannianVolDensity σ y)⁻¹) x :=
    hρ_diff.fun_inv hρ_pos.ne'
  rw [paperGrahamWrongCorr_apply, Finset.mul_sum]
  have hterm : ∀ α : Fin d,
      riemannianVolDensity σ x *
          coordPartial α (fun y ↦ diffusionMatrix σ y α μ * (riemannianVolDensity σ y)⁻¹) x =
        coordPartial α (fun y ↦ diffusionMatrix σ y μ α) x -
          (∑ k : Fin d, christoffelCoord σ x k α k) * diffusionMatrix σ x μ α := fun α ↦ by
    rw [coordPartial_mul_at_gd α (hM_diff α μ) hρ_inv_diff,
      coordPartial_inv_riemannianVolDensity hσ hpos α, mul_add]
    have h1 : riemannianVolDensity σ x *
        (coordPartial α (fun y ↦ diffusionMatrix σ y α μ) x * (riemannianVolDensity σ x)⁻¹) =
        coordPartial α (fun y ↦ diffusionMatrix σ y μ α) x := by
      rw [show (fun y ↦ diffusionMatrix σ y α μ) = fun y ↦ diffusionMatrix σ y μ α from
        funext fun y ↦ isSymm_diffusionMatrix_entry_gd σ y α μ]
      field_simp [hρ_pos.ne']
    have h2 : riemannianVolDensity σ x * (diffusionMatrix σ x α μ *
        -(coordPartial α (riemannianVolDensity σ) x / riemannianVolDensity σ x ^ 2)) =
        -((∑ k : Fin d, christoffelCoord σ x k α k) * diffusionMatrix σ x μ α) := by
      rw [christoffelCoord_trace_eq_inv_sqrt_mul_coordPartial hσ hpos α,
        isSymm_diffusionMatrix_entry_gd σ x α μ]
      field_simp [hρ_pos.ne']
    rw [h1, h2, sub_eq_add_neg]
  simp_rw [hterm, Finset.sum_sub_distrib, euclideanRowDiv_apply]

/-! ### Case-1 disproofs of `main.tex:661, 673, 693, 703-705` on `sinPerturbedVol1D` -/

private lemma sinPerturbedVol1D_riemannianVolDensity (y : Fin 1 → ℝ) :
    riemannianVolDensity sinPerturbedVol1D y = (2 + Real.sin (y 0))⁻¹ := by
  have hs_pos : 0 < 2 + Real.sin (y 0) := by linarith [Real.neg_one_le_sin (y 0)]
  have hdet : (diffusionMatrix sinPerturbedVol1D y).det = (2 + Real.sin (y 0)) ^ 2 := by
    rw [Matrix.det_fin_one, diffusionMatrix_entry, Fin.sum_univ_one, sinPerturbedVol1D_apply]
    simp [sq]
  rw [riemannianVolDensity_apply, omegaM_eq_det_inv, hdet, Real.sqrt_inv, Real.sqrt_sq hs_pos.le]

private lemma sinPerturbedVol1D_paperGrahamWrongCorr_zero :
    paperGrahamWrongCorr sinPerturbedVol1D 0 0 = 6 := by
  have hfn : (fun y : Fin 1 → ℝ ↦
      diffusionMatrix sinPerturbedVol1D y 0 0 * (riemannianVolDensity sinPerturbedVol1D y)⁻¹) =
      fun y ↦ (2 + Real.sin (y 0)) ^ 3 := funext fun y ↦ by
    rw [diffusionMatrix_entry, Fin.sum_univ_one, sinPerturbedVol1D_riemannianVolDensity y,
      sinPerturbedVol1D_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, inv_inv]
    ring
  have hcp : coordPartial 0 (fun y : Fin 1 → ℝ ↦
      diffusionMatrix sinPerturbedVol1D y 0 0 * (riemannianVolDensity sinPerturbedVol1D y)⁻¹) 0 =
      12 := by
    rw [hfn, coordPartial_eq_deriv_update]
    have heq : (fun t : ℝ ↦ (2 + Real.sin (Function.update (0 : Fin 1 → ℝ) 0 t 0)) ^ 3) =
        fun t ↦ (2 + Real.sin t) ^ 3 := funext fun t ↦ by simp
    rw [heq, Pi.zero_apply]
    have hd0 : HasDerivAt (fun t : ℝ ↦ 2 + Real.sin t) (Real.cos 0) 0 :=
      (Real.hasDerivAt_sin 0).const_add 2
    have hd := hd0.fun_mul (hd0.fun_mul hd0)
    have hpow : (fun t : ℝ ↦ (2 + Real.sin t) ^ 3) =
        fun t ↦ (2 + Real.sin t) * ((2 + Real.sin t) * (2 + Real.sin t)) :=
      funext fun t ↦ by ring
    rw [hpow, hd.deriv, Real.sin_zero, Real.cos_zero]
    norm_num
  rw [paperGrahamWrongCorr_apply, Fin.sum_univ_one, hcp,
    sinPerturbedVol1D_riemannianVolDensity 0, Pi.zero_apply, Real.sin_zero]
  norm_num

private lemma sinPerturbedVol1D_rowCovDiv_zero :
    rowCovDiv sinPerturbedVol1D (diffusionMatrix sinPerturbedVol1D) 0 0 = 2 := by
  have hcont := contDiff_sinPerturbedVol1D
  have hell := isUniformlyElliptic_sinPerturbedVol1D
  rw [rowCovDiv_diffusionMatrix_oneDim ((hcont 0 0).differentiable (by simp) 0) (hell.posDef 0)]
  have hcp0 : coordPartial 0 (fun y ↦ sinPerturbedVol1D y 0 0) 0 = 1 := by
    rw [coordPartial_eq_deriv_update]
    have heq : (fun t : ℝ ↦ sinPerturbedVol1D (Function.update (0 : Fin 1 → ℝ) 0 t) 0 0) =
        fun t ↦ 2 + Real.sin t := funext fun t ↦ by simp [sinPerturbedVol1D_apply]
    rw [heq, Pi.zero_apply, ((Real.hasDerivAt_sin 0).const_add 2).deriv]
    simp
  have hs0 : sinPerturbedVol1D 0 0 0 = 2 := by simp [sinPerturbedVol1D_apply]
  rw [hs0, hcp0]
  norm_num

private lemma sinPerturbedVol1D_noiseDriftCorrection_zero :
    noiseDriftCorrection sinPerturbedVol1D 0 0 = 2 := by
  have hsub := congrFun (rowCovDiv_sub_mulVec_transpose_eq_noiseDriftCorrection
    sinPerturbedVol1D 0) 0
  have hdiv0 := rowCovDiv_transpose_oneDim_eq_zero
    ((contDiff_sinPerturbedVol1D 0 0).differentiable (by simp) 0)
    (isUniformlyElliptic_sinPerturbedVol1D.posDef 0)
  rw [hdiv0, Matrix.mulVec_zero, sub_zero] at hsub
  rw [← hsub, sinPerturbedVol1D_rowCovDiv_zero]

/-- Disproof of `main.tex:703-705`: on the smooth uniformly elliptic divergence-free witness
`sinPerturbedVol1D` ($\sigma(x) = [2 + \sin(x_0)]$), `paperGrahamWrongCorr` evaluates to $6$ at
$x = 0$, whereas `rowCovDiv sinPerturbedVol1D (diffusionMatrix sinPerturbedVol1D)` evaluates to $2$
(and similarly for `paperDiosiSingleTerm`). -/
theorem not_paperGrahamWrongCorr_eq_rowCovDiv :
    (∀ i j : Fin 1, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ sinPerturbedVol1D x i j)) ∧
      IsUniformlyElliptic sinPerturbedVol1D ∧
      (∀ x : Fin 1 → ℝ, rowCovDiv sinPerturbedVol1D (fun y ↦ (sinPerturbedVol1D y).transpose) x =
        0) ∧
      paperGrahamWrongCorr sinPerturbedVol1D 0 0 ≠
        rowCovDiv sinPerturbedVol1D (diffusionMatrix sinPerturbedVol1D) 0 0 ∧
      paperDiosiSingleTerm sinPerturbedVol1D 0 0 0 ≠
        rowCovDiv sinPerturbedVol1D (diffusionMatrix sinPerturbedVol1D) 0 0 := by
  have hcont := contDiff_sinPerturbedVol1D
  have hell := isUniformlyElliptic_sinPerturbedVol1D
  refine ⟨hcont, hell, fun x ↦ rowCovDiv_transpose_oneDim_eq_zero
    ((hcont 0 0).differentiable (by simp) x) (hell.posDef x), ?_, ?_⟩
  · rw [sinPerturbedVol1D_paperGrahamWrongCorr_zero, sinPerturbedVol1D_rowCovDiv_zero]
    norm_num
  · have hsingle : paperDiosiSingleTerm sinPerturbedVol1D 0 0 0 =
        paperGrahamWrongCorr sinPerturbedVol1D 0 0 := by
      rw [paperDiosiSingleTerm_apply, paperGrahamWrongCorr_apply, Fin.sum_univ_one]
    rw [hsingle, sinPerturbedVol1D_paperGrahamWrongCorr_zero, sinPerturbedVol1D_rowCovDiv_zero]
    norm_num

/-- Disproof of `main.tex:693` (`Diosimatchingterms`): on `sinPerturbedVol1D` (which satisfies
$\nabla^c \cdot \sigma^\top = 0$ everywhere), `paperGrahamWrongCorr` evaluates to $6 \neq 2 =$
`noiseDriftCorrection` at $x = 0$ (and similarly for `paperDiosiSingleTerm`). -/
theorem not_paperGrahamWrongCorr_eq_noiseDriftCorrection :
    (∀ i j : Fin 1, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ sinPerturbedVol1D x i j)) ∧
      IsUniformlyElliptic sinPerturbedVol1D ∧
      (∀ x : Fin 1 → ℝ, rowCovDiv sinPerturbedVol1D (fun y ↦ (sinPerturbedVol1D y).transpose) x =
        0) ∧
      paperGrahamWrongCorr sinPerturbedVol1D 0 0 ≠
        noiseDriftCorrection sinPerturbedVol1D 0 0 ∧
      paperDiosiSingleTerm sinPerturbedVol1D 0 0 0 ≠
        noiseDriftCorrection sinPerturbedVol1D 0 0 := by
  have hcont := contDiff_sinPerturbedVol1D
  have hell := isUniformlyElliptic_sinPerturbedVol1D
  refine ⟨hcont, hell, fun x ↦ rowCovDiv_transpose_oneDim_eq_zero
    ((hcont 0 0).differentiable (by simp) x) (hell.posDef x), ?_, ?_⟩
  · rw [sinPerturbedVol1D_paperGrahamWrongCorr_zero, sinPerturbedVol1D_noiseDriftCorrection_zero]
    norm_num
  · have hsingle : paperDiosiSingleTerm sinPerturbedVol1D 0 0 0 =
        paperGrahamWrongCorr sinPerturbedVol1D 0 0 := by
      rw [paperDiosiSingleTerm_apply, paperGrahamWrongCorr_apply, Fin.sum_univ_one]
    rw [hsingle, sinPerturbedVol1D_paperGrahamWrongCorr_zero,
      sinPerturbedVol1D_noiseDriftCorrection_zero]
    norm_num

/-- Disproof of `main.tex:661, 673` vs `682`: subtracting the paper's `paperGrahamWrongCorr` from
any drift field $B$ yields neither an equivalent Stratonovich drift matching the Itô drift $B$
nor the Stratonovich-to-Itô drift $B + \mathrm{noiseDriftCorrection}\,\sigma$ on the divergence-free
witness `sinPerturbedVol1D` at $x = 0$. -/
theorem not_paperGraham_drift_eq_stratonovich_to_ito (B : (Fin 1 → ℝ) → Fin 1 → ℝ) :
    (∀ i j : Fin 1, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ sinPerturbedVol1D x i j)) ∧
      IsUniformlyElliptic sinPerturbedVol1D ∧
      (∀ x : Fin 1 → ℝ, rowCovDiv sinPerturbedVol1D (fun y ↦ (sinPerturbedVol1D y).transpose) x =
        0) ∧
      noiseConvertedDrift (1 / 2 : ℝ) 0
          (fun y ↦ B y - paperGrahamWrongCorr sinPerturbedVol1D y) sinPerturbedVol1D 0 ≠ B 0 ∧
      (B 0 - paperGrahamWrongCorr sinPerturbedVol1D 0) ≠
        (B 0 + noiseDriftCorrection sinPerturbedVol1D 0) := by
  have hcont := contDiff_sinPerturbedVol1D
  have hell := isUniformlyElliptic_sinPerturbedVol1D
  refine ⟨hcont, hell, fun x ↦ rowCovDiv_transpose_oneDim_eq_zero
    ((hcont 0 0).differentiable (by simp) x) (hell.posDef x), ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    rw [noiseConvertedDrift_stratonovich_to_ito, Pi.add_apply, Pi.sub_apply,
      sinPerturbedVol1D_paperGrahamWrongCorr_zero,
      sinPerturbedVol1D_noiseDriftCorrection_zero] at h0
    linarith
  · intro heq
    have h0 := congrFun heq 0
    rw [Pi.sub_apply, Pi.add_apply, sinPerturbedVol1D_paperGrahamWrongCorr_zero,
      sinPerturbedVol1D_noiseDriftCorrection_zero] at h0
    linarith

end Papers.arxiv_2511_03347
end
