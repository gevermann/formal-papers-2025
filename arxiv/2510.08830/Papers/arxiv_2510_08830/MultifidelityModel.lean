module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhi Xu, Yifan Guo, Hiroki Kawabe,
   Kentaro Yaji, "Data-driven multifidelity and multiscale topology optimization based on
   phasor-based evolutionary de-homogenization", arXiv:2510.08830 (v1),
   https://arxiv.org/abs/2510.08830. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.PlaneVoigt
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Papers.arxiv_2510_08830.GeometryExtraction
public import Papers.arxiv_2510_08830.LatentEvolution
public import Papers.arxiv_2510_08830.PhasorDehomogenization
public import Papers.arxiv_2510_08830.RadialMutation
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Multifidelity Surrogate, Voigt Tensor Rotation, and PCA Compression (`arXiv:2510.08830v1`)

This module formalizes the multifidelity Rank-2 parameterization, polynomial homogenization
surrogate, Voigt tensor frame rotation, global PCA dimensionality reduction, Section 4 density/SIMP
interpolations, and the end-to-end geometry mapping pipeline from Shuzhi Xu, Yifan Guo, Hiroki
Kawabe, and Kentaro Yaji, *Data-driven multifidelity and multiscale topology optimization based on
phasor-based evolutionary de-homogenization* (`arXiv:2510.08830v1`):

1. **Multiscale density and Rank-2 microstructure fields (Section 2.1)**:
   admissibility predicates `IsDensityField` ($\boldsymbol{\rho} \in [0, 1]^N$) and
   `IsAdmissibleMicrostructureField` ($\mathbf{X} \in \mathbb{R}^{N_m \times 3}$ with
   $\mu_1^{(e)}, \mu_2^{(e)} \in [0, 1]$).
2. **Bivariate polynomial homogenization surrogate and least-squares optimality (Section 2.1)**:
   `bivariatePolyEval` evaluating
   $\sum_{q=0}^{q_{\max}} \sum_{r=0}^{r_{\max}} \alpha^{(q,r)} (2\mu_1 - 1)^q (2\mu_2 - 1)^r$,
   mapping $[0, 1]^2 \to [-1, 1]^2$, coefficient linearity, uniform coefficient-$\ell^1$ bound on
   $[0, 1]^2$, normal-equation optimality `isMinOn_bivariateLeastSquaresLoss_iff_normal`, and
   orthotropic stiffness tensor assembly `orthotropicSurrogateTensor` with Sylvester positive
   definiteness via `Elasticity.posDef_orthotropicVoigt2D_iff`.
3. **Voigt tensor frame rotation and Section 2.1 discrepancy witness (Section 2.1)**:
   the paper's displayed transformation matrix `Elasticity.voigtStressRot2D θ`, the literal rotated
   formula `paperLiteralRotatedTensor` (`T(θ)ᵀ C T(θ)`), the physically consistent rotated
   stiffness `rotatedHomogenizedStiffness` (`Elasticity.rotateStiffness2D`), preservation of
   symmetry/determinant/positive definiteness across all macro elements, and the compiling
   counterexample `paperLiteralRotatedTensor_planeStress_counterexample` on the paper's isotropic
   plane-stress base material ($E = 1, \nu = 3/10$).
4. **Global PCA compression and Frobenius optimality (Section 2.1)**:
   `pcaEncode`, `pcaDecode`, and `pcaReconstruct`, proving exact latent round-trip recovery,
   idempotence, Frobenius isometry `frobenius_norm_mul_of_isOrthonormalCols`, orthogonality of the
   reconstruction residual, exact Pythagorean variance decomposition
   `frobenius_norm_sq_pca_pythagoras`, best-approximation optimality
   `frobenius_norm_pca_best_approx`, and full-basis exact reconstruction.
5. **Density-coupled and SIMP parameterizations (Sections 4.1.1 and 4.3.1)**:
   `macroDensityWidths` ($\mu_1 \rho, \mu_2 \rho$), `DoubleClampedBoxFeasible`, and
   `simpBarWidth` ($\mu_{\min} + (\mu_{\max} - \mu_{\min})\rho^p$) with range containment and
   monotonicity.
6. **End-to-end latent-to-geometry pipeline (Sections 2.1, 2.2, and 3)**:
   `phasorFieldOfMicrostructure` and `latentToDehomogenizedField` composing PCA decoding with
   phasor de-homogenization, together with `mftd_endToEnd_intendedDomain_witness` simultaneously
   instantiating PCA ($N_m = 2, N_c = 1$), rotated plane-stress stiffness, positive-definite
   low-fidelity equilibrium, non-dominated Pareto sorting, VAE KL loss, de-homogenized solid/void
   microstructure, MSA/EAR curve extraction with $\ge 87.5\%$ geometric accuracy, and $a = -1/2$
   radial bicubic mutation.

## Main declarations

- `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.IsDensityField`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.IsAdmissibleMicrostructureField`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.bivariatePolyEval`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.bivariateLeastSquaresLoss`,
  `EvolutionaryDehomogenization.isMinOn_bivariateLeastSquaresLoss_iff_normal`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.orthotropicSurrogateTensor`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.posDef_orthotropicSurrogateTensor_iff`.
- `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.paperLiteralRotatedTensor`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.rotatedHomogenizedStiffness`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.elementRotatedStiffness`,
  `EvolutionaryDehomogenization.paperLiteralRotatedTensor_planeStress_counterexample`.
- `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.pcaEncode`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.pcaDecode`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.pcaReconstruct`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.pcaEncode_pcaDecode_of_isOrthonormalCols`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.frobenius_norm_sq_pca_pythagoras`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.frobenius_norm_pca_best_approx`.
- `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.macroDensityWidths`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.DoubleClampedBoxFeasible`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.simpBarWidth`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.simpBarWidth_mem_Icc`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.simpBarWidth_strictMono`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.simpBarWidth_paperDefault_mem_Icc`.
- `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.phasorFieldOfMicrostructure`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.latentToDehomogenizedField`,
  `EvolutionaryDehomogenization.binaryMicrostructureBool_msaEdgeInterp_bridge`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.earStep_mul_simplification`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.mftd_endToEnd_intendedDomain_witness`.

## Source correspondence

- Compiled source `main2.tex` (`arXiv:2510.08830v1`),
  Section 2.1 (Rank-2 microstructure parameters, Voigt rotation, bivariate polynomial fitting, PCA
  reduction, geometry mapping $G_{\mathrm{map}}$; Eqs. 1–7),
  Section 4.1.1 (density-scaled widths and box constraints), and
  Section 4.3.1 (SIMP bar-width interpolation). See `README.md#formalization-notes` for discussion
  of the Section 2.1 Voigt stiffness rotation repair.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2510_08830.EvolutionaryDehomogenization

/-! ### 1. Multiscale Density Fields and Rank-2 Microstructure Parameters -/

section MicrostructureFields

/-- Admissibility predicate for a normalized fine-scale or macro-scale density field
`ρ : Fin N → ℝ` taking values in `[0, 1]`. -/
def IsDensityField {N : ℕ} (ρ : Fin N → ℝ) : Prop :=
  ∀ e : Fin N, ρ e ∈ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `IsDensityField`. -/
theorem isDensityField_def {N : ℕ} (ρ : Fin N → ℝ) :
    IsDensityField ρ = ∀ e : Fin N, ρ e ∈ Set.Icc (0 : ℝ) 1 := rfl

@[simp, grind =]
theorem isDensityField_iff {N : ℕ} {ρ : Fin N → ℝ} :
    IsDensityField ρ ↔ ∀ e : Fin N, 0 ≤ ρ e ∧ ρ e ≤ 1 := Iff.rfl

/-- Horizontal bar width `μ₁^(e)` of macro element `e` from the design matrix `X : ℝ^{N_m × 3}`.
-/
def microWidth1 {N_m : ℕ} (X : Matrix (Fin N_m) (Fin 3) ℝ) (e : Fin N_m) : ℝ :=
  X e 0

/-- Vertical bar width `μ₂^(e)` of macro element `e` from the design matrix `X : ℝ^{N_m × 3}`. -/
def microWidth2 {N_m : ℕ} (X : Matrix (Fin N_m) (Fin 3) ℝ) (e : Fin N_m) : ℝ :=
  X e 1

/-- In-plane rotation angle `θ^(e)` of macro element `e` from the design matrix `X : ℝ^{N_m × 3}`.
-/
def microAngle {N_m : ℕ} (X : Matrix (Fin N_m) (Fin 3) ℝ) (e : Fin N_m) : ℝ :=
  X e 2

/-- Constructs a Rank-2 microstructure design matrix `X : Matrix (Fin N_m) (Fin 3) ℝ` from
elementwise width and orientation fields `(μ₁, μ₂, θ)`. -/
def mkMicrostructureField {N_m : ℕ} (μ₁ μ₂ θ : Fin N_m → ℝ) : Matrix (Fin N_m) (Fin 3) ℝ :=
  Matrix.of fun e j ↦ ![μ₁ e, μ₂ e, θ e] j

@[simp, grind =]
theorem microWidth1_mkMicrostructureField {N_m : ℕ} (μ₁ μ₂ θ : Fin N_m → ℝ) (e : Fin N_m) :
    microWidth1 (mkMicrostructureField μ₁ μ₂ θ) e = μ₁ e := rfl

@[simp, grind =]
theorem microWidth2_mkMicrostructureField {N_m : ℕ} (μ₁ μ₂ θ : Fin N_m → ℝ) (e : Fin N_m) :
    microWidth2 (mkMicrostructureField μ₁ μ₂ θ) e = μ₂ e := rfl

@[simp, grind =]
theorem microAngle_mkMicrostructureField {N_m : ℕ} (μ₁ μ₂ θ : Fin N_m → ℝ) (e : Fin N_m) :
    microAngle (mkMicrostructureField μ₁ μ₂ θ) e = θ e := rfl

/-- Admissibility predicate for a Rank-2 microstructure parameter field
`X : Matrix (Fin N_m) (Fin 3) ℝ`: every macro element `e` has normalized bar widths
`μ₁^(e), μ₂^(e) ∈ [0, 1]`. -/
def IsAdmissibleMicrostructureField {N_m : ℕ} (X : Matrix (Fin N_m) (Fin 3) ℝ) : Prop :=
  ∀ e : Fin N_m, microWidth1 X e ∈ Set.Icc (0 : ℝ) 1 ∧ microWidth2 X e ∈ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `IsAdmissibleMicrostructureField`. -/
theorem isAdmissibleMicrostructureField_def {N_m : ℕ} (X : Matrix (Fin N_m) (Fin 3) ℝ) :
    IsAdmissibleMicrostructureField X =
      ∀ e : Fin N_m, microWidth1 X e ∈ Set.Icc (0 : ℝ) 1 ∧ microWidth2 X e ∈ Set.Icc (0 : ℝ) 1 :=
  rfl

@[simp, grind =]
theorem isAdmissibleMicrostructureField_iff {N_m : ℕ} {X : Matrix (Fin N_m) (Fin 3) ℝ} :
    IsAdmissibleMicrostructureField X ↔
      ∀ e : Fin N_m, (0 ≤ microWidth1 X e ∧ microWidth1 X e ≤ 1) ∧
        (0 ≤ microWidth2 X e ∧ microWidth2 X e ≤ 1) := Iff.rfl

end MicrostructureFields

/-! ### 2. Bivariate Polynomial Surrogate and Least-Squares Fitting -/

section PolynomialSurrogate

/-- Shifted bivariate polynomial expansion
`∑ q ≤ qMax, ∑ r ≤ rMax, α q r * (2 * μ₁ - 1)^q * (2 * μ₂ - 1)^r` interpolating homogenized
orthotropic elasticity components over `(μ₁, μ₂) ∈ [0, 1]²`. -/
def bivariatePolyEval (qMax rMax : ℕ) (α : Fin (qMax + 1) → Fin (rMax + 1) → ℝ)
    (μ₁ μ₂ : ℝ) : ℝ :=
  ∑ q : Fin (qMax + 1), ∑ r : Fin (rMax + 1),
    α q r * (2 * μ₁ - 1) ^ q.val * (2 * μ₂ - 1) ^ r.val

/-- Definitional unfolding of `bivariatePolyEval`. -/
theorem bivariatePolyEval_def (qMax rMax : ℕ) (α : Fin (qMax + 1) → Fin (rMax + 1) → ℝ)
    (μ₁ μ₂ : ℝ) :
    bivariatePolyEval qMax rMax α μ₁ μ₂ =
      ∑ q : Fin (qMax + 1), ∑ r : Fin (rMax + 1),
        α q r * (2 * μ₁ - 1) ^ q.val * (2 * μ₂ - 1) ^ r.val := rfl

@[simp, grind =]
theorem bivariatePolyEval_zero (qMax rMax : ℕ) (μ₁ μ₂ : ℝ) :
    bivariatePolyEval qMax rMax 0 μ₁ μ₂ = 0 := by
  simp [bivariatePolyEval_def]

/-- Additivity of `bivariatePolyEval` in the fitting coefficient array `α`. -/
theorem bivariatePolyEval_add (qMax rMax : ℕ)
    (α β : Fin (qMax + 1) → Fin (rMax + 1) → ℝ) (μ₁ μ₂ : ℝ) :
    bivariatePolyEval qMax rMax (α + β) μ₁ μ₂ =
      bivariatePolyEval qMax rMax α μ₁ μ₂ + bivariatePolyEval qMax rMax β μ₁ μ₂ := by
  simp only [bivariatePolyEval_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `bivariatePolyEval` in the fitting coefficient array `α`. -/
theorem bivariatePolyEval_smul (qMax rMax : ℕ) (c : ℝ)
    (α : Fin (qMax + 1) → Fin (rMax + 1) → ℝ) (μ₁ μ₂ : ℝ) :
    bivariatePolyEval qMax rMax (c • α) μ₁ μ₂ =
      c * bivariatePolyEval qMax rMax α μ₁ μ₂ := by
  simp only [bivariatePolyEval_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Affine coordinate rescaling `μ ↦ 2 * μ - 1` maps `[0, 1]` onto `[-1, 1]`. -/
theorem two_mul_sub_one_mem_Icc {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    2 * μ - 1 ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [hμ.1], by linarith [hμ.2]⟩

/-- Uniform `ℓ¹`-coefficient bound on `[0, 1]²`: for `μ₁, μ₂ ∈ [0, 1]`,
`|bivariatePolyEval qMax rMax α μ₁ μ₂| ≤ ∑ q, ∑ r, |α q r|`. -/
theorem abs_bivariatePolyEval_le_sum_abs (qMax rMax : ℕ)
    (α : Fin (qMax + 1) → Fin (rMax + 1) → ℝ) {μ₁ μ₂ : ℝ}
    (h₁ : μ₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : μ₂ ∈ Set.Icc (0 : ℝ) 1) :
    |bivariatePolyEval qMax rMax α μ₁ μ₂| ≤
      ∑ q : Fin (qMax + 1), ∑ r : Fin (rMax + 1), |α q r| := by
  have hb₁ : |2 * μ₁ - 1| ≤ 1 := abs_le.mpr (two_mul_sub_one_mem_Icc h₁)
  have hb₂ : |2 * μ₂ - 1| ≤ 1 := abs_le.mpr (two_mul_sub_one_mem_Icc h₂)
  rw [bivariatePolyEval_def]
  calc
    |∑ q : Fin (qMax + 1), ∑ r : Fin (rMax + 1),
        α q r * (2 * μ₁ - 1) ^ q.val * (2 * μ₂ - 1) ^ r.val|
      ≤ ∑ q : Fin (qMax + 1), |∑ r : Fin (rMax + 1),
          α q r * (2 * μ₁ - 1) ^ q.val * (2 * μ₂ - 1) ^ r.val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q : Fin (qMax + 1), ∑ r : Fin (rMax + 1),
          |α q r * (2 * μ₁ - 1) ^ q.val * (2 * μ₂ - 1) ^ r.val| := by
        refine Finset.sum_le_sum fun q _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q : Fin (qMax + 1), ∑ r : Fin (rMax + 1), |α q r| := by
        refine Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
        rw [abs_mul, abs_mul, abs_pow, abs_pow]
        have hp₁ : |2 * μ₁ - 1| ^ q.val ≤ 1 := pow_le_one₀ (abs_nonneg _) hb₁
        have hp₂ : |2 * μ₂ - 1| ^ r.val ≤ 1 := pow_le_one₀ (abs_nonneg _) hb₂
        have h1 : |α q r| * |2 * μ₁ - 1| ^ q.val ≤ |α q r| :=
          mul_le_of_le_one_right (abs_nonneg _) hp₁
        have h2 : |α q r| * |2 * μ₁ - 1| ^ q.val * |2 * μ₂ - 1| ^ r.val ≤
            |α q r| * |2 * μ₁ - 1| ^ q.val :=
          mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)) hp₂
        exact h2.trans h1

/-- At the midpoint `(μ₁, μ₂) = (1/2, 1/2)` of the unit square, `bivariatePolyEval` reduces to the
constant term `α 0 0`. -/
theorem bivariatePolyEval_half_half (qMax rMax : ℕ)
    (α : Fin (qMax + 1) → Fin (rMax + 1) → ℝ) :
    bivariatePolyEval qMax rMax α (1 / 2) (1 / 2) = α 0 0 := by
  rw [bivariatePolyEval_def]
  have hz : (2 * (1 / 2 : ℝ) - 1) = 0 := by norm_num
  rw [hz, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr0
      have hr : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
      simp [zero_pow hr]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · intro q _ hq0
    have hq : q.val ≠ 0 := fun h ↦ hq0 (Fin.ext h)
    simp [zero_pow hq]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Discrete least-squares fitting objective over a finite homogenization dataset
`samples : Fin N_s → ℝ × ℝ × ℝ` pairing `(μ₁, μ₂, y)`. -/
def bivariateLeastSquaresLoss {N_s : ℕ} (samples : Fin N_s → ℝ × ℝ × ℝ) (qMax rMax : ℕ)
    (α : Fin (qMax + 1) → Fin (rMax + 1) → ℝ) : ℝ :=
  ∑ k : Fin N_s, (bivariatePolyEval qMax rMax α (samples k).1 (samples k).2.1 - (samples k).2.2) ^ 2

/-- Definitional unfolding of `bivariateLeastSquaresLoss`. -/
theorem bivariateLeastSquaresLoss_def {N_s : ℕ} (samples : Fin N_s → ℝ × ℝ × ℝ) (qMax rMax : ℕ)
    (α : Fin (qMax + 1) → Fin (rMax + 1) → ℝ) :
    bivariateLeastSquaresLoss samples qMax rMax α =
      ∑ k : Fin N_s,
        (bivariatePolyEval qMax rMax α (samples k).1 (samples k).2.1 - (samples k).2.2) ^ 2 := rfl

private lemma bivariateLeastSquaresLoss_add {N_s : ℕ} (samples : Fin N_s → ℝ × ℝ × ℝ)
    (qMax rMax : ℕ) (α δ : Fin (qMax + 1) → Fin (rMax + 1) → ℝ) :
    bivariateLeastSquaresLoss samples qMax rMax (α + δ) -
        bivariateLeastSquaresLoss samples qMax rMax α =
      2 * ∑ q : Fin (qMax + 1), ∑ r : Fin (rMax + 1), δ q r *
          ∑ k : Fin N_s,
            (bivariatePolyEval qMax rMax α (samples k).1 (samples k).2.1 - (samples k).2.2) *
              ((2 * (samples k).1 - 1) ^ q.val * (2 * (samples k).2.1 - 1) ^ r.val) +
        ∑ k : Fin N_s, (bivariatePolyEval qMax rMax δ (samples k).1 (samples k).2.1) ^ 2 := by
  have hdiff : ∀ k : Fin N_s,
      (bivariatePolyEval qMax rMax (α + δ) (samples k).1 (samples k).2.1 - (samples k).2.2) ^ 2 -
        (bivariatePolyEval qMax rMax α (samples k).1 (samples k).2.1 - (samples k).2.2) ^ 2 =
      2 * ((bivariatePolyEval qMax rMax α (samples k).1 (samples k).2.1 - (samples k).2.2) *
          bivariatePolyEval qMax rMax δ (samples k).1 (samples k).2.1) +
        (bivariatePolyEval qMax rMax δ (samples k).1 (samples k).2.1) ^ 2 := fun k ↦ by
    rw [bivariatePolyEval_add]
    ring
  rw [bivariateLeastSquaresLoss_def, bivariateLeastSquaresLoss_def, ← Finset.sum_sub_distrib]
  simp_rw [hdiff, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  have hswap :
      (∑ k : Fin N_s,
          (bivariatePolyEval qMax rMax α (samples k).1 (samples k).2.1 - (samples k).2.2) *
            bivariatePolyEval qMax rMax δ (samples k).1 (samples k).2.1) =
        ∑ q : Fin (qMax + 1), ∑ r : Fin (rMax + 1), δ q r *
          ∑ k : Fin N_s,
            (bivariatePolyEval qMax rMax α (samples k).1 (samples k).2.1 - (samples k).2.2) *
              ((2 * (samples k).1 - 1) ^ q.val * (2 * (samples k).2.1 - 1) ^ r.val) := by
    simp only [bivariatePolyEval_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  exact hswap

/-- **Normal-equation optimality characterization for least-squares polynomial fitting**: a
coefficient matrix `α` globally minimizes `bivariateLeastSquaresLoss` if and only if the residual
is orthogonal to every bivariate basis monomial `(2 * μ₁ - 1)^q * (2 * μ₂ - 1)^r` over the
dataset. -/
theorem isMinOn_bivariateLeastSquaresLoss_iff_normal {N_s : ℕ}
    (samples : Fin N_s → ℝ × ℝ × ℝ) (qMax rMax : ℕ)
    (α : Fin (qMax + 1) → Fin (rMax + 1) → ℝ) :
    IsMinOn (bivariateLeastSquaresLoss samples qMax rMax) Set.univ α ↔
      ∀ q : Fin (qMax + 1), ∀ r : Fin (rMax + 1),
        ∑ k : Fin N_s,
          (bivariatePolyEval qMax rMax α (samples k).1 (samples k).2.1 - (samples k).2.2) *
            ((2 * (samples k).1 - 1) ^ q.val * (2 * (samples k).2.1 - 1) ^ r.val) = 0 := by
  classical
  constructor
  · intro hmin q r
    let b : ℝ := ∑ k : Fin N_s,
      (bivariatePolyEval qMax rMax α (samples k).1 (samples k).2.1 - (samples k).2.2) *
        ((2 * (samples k).1 - 1) ^ q.val * (2 * (samples k).2.1 - 1) ^ r.val)
    let e : Fin (qMax + 1) → Fin (rMax + 1) → ℝ := fun q' r' ↦
      if q' = q ∧ r' = r then 1 else 0
    let a : ℝ := ∑ k : Fin N_s, (bivariatePolyEval qMax rMax e (samples k).1 (samples k).2.1) ^ 2
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * a := by
      intro t
      have hle : bivariateLeastSquaresLoss samples qMax rMax α ≤
          bivariateLeastSquaresLoss samples qMax rMax (α + t • e) :=
        hmin (Set.mem_univ (α + t • e))
      have hexp := bivariateLeastSquaresLoss_add samples qMax rMax α (t • e)
      have hsum1 :
          (∑ q' : Fin (qMax + 1), ∑ r' : Fin (rMax + 1), (t • e) q' r' *
              ∑ k : Fin N_s,
                (bivariatePolyEval qMax rMax α (samples k).1 (samples k).2.1 - (samples k).2.2) *
                  ((2 * (samples k).1 - 1) ^ q'.val * (2 * (samples k).2.1 - 1) ^ r'.val)) =
            t * b := by
        rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single r]
          · simp [e, b]
          · intro r' _ hr'; simp [e, hr']
          · intro hr; exact absurd (Finset.mem_univ _) hr
        · intro q' _ hq'
          refine Finset.sum_eq_zero fun r' _ ↦ ?_
          simp [e, hq']
        · intro hq; exact absurd (Finset.mem_univ _) hq
      have hsum2 :
          (∑ k : Fin N_s, (bivariatePolyEval qMax rMax (t • e) (samples k).1 (samples k).2.1) ^ 2) =
            t ^ 2 * a := by
        dsimp only [a]
        simp_rw [bivariatePolyEval_smul, mul_pow, ← Finset.mul_sum]
      rw [hsum1, hsum2] at hexp
      linarith
    by_contra hb
    by_cases ha : a = 0
    · have h1 := hquad (-b)
      rw [ha, mul_zero, add_zero] at h1
      have hsq : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm ha)
      have h1 := hquad (-b / a)
      have hval : 2 * (-b / a) * b + (-b / a) ^ 2 * a = -(b ^ 2 / a) := by
        field_simp [ha_pos.ne']
        ring
      rw [hval] at h1
      have hpos : 0 < b ^ 2 / a := div_pos (sq_pos_of_ne_zero hb) ha_pos
      linarith
  · intro hnorm β _
    change bivariateLeastSquaresLoss samples qMax rMax α ≤
      bivariateLeastSquaresLoss samples qMax rMax β
    have hsub : β = α + (β - α) := (add_sub_cancel α β).symm
    rw [hsub]
    have hexp := bivariateLeastSquaresLoss_add samples qMax rMax α (β - α)
    have hlin :
        (∑ q : Fin (qMax + 1), ∑ r : Fin (rMax + 1), (β - α) q r *
            ∑ k : Fin N_s,
              (bivariatePolyEval qMax rMax α (samples k).1 (samples k).2.1 - (samples k).2.2) *
                ((2 * (samples k).1 - 1) ^ q.val * (2 * (samples k).2.1 - 1) ^ r.val)) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      rw [hnorm q r, mul_zero]
    rw [hlin, mul_zero, zero_add] at hexp
    have hnn :
        0 ≤ ∑ k : Fin N_s,
          (bivariatePolyEval qMax rMax (β - α) (samples k).1 (samples k).2.1) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact sub_nonneg.mp (hexp.symm ▸ hnn)

/-- Assembles the local homogenized 2D orthotropic elasticity tensor `C^H(μ₁, μ₂)` from the four
independent bivariate polynomial surrogate expansions `(C₁₁^H, C₂₂^H, C₁₂^H, C₃₃^H)`. -/
def orthotropicSurrogateTensor (qMax rMax : ℕ)
    (α₁₁ α₂₂ α₁₂ α₃₃ : Fin (qMax + 1) → Fin (rMax + 1) → ℝ)
    (μ₁ μ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.orthotropicVoigt2D
    (bivariatePolyEval qMax rMax α₁₁ μ₁ μ₂)
    (bivariatePolyEval qMax rMax α₂₂ μ₁ μ₂)
    (bivariatePolyEval qMax rMax α₁₂ μ₁ μ₂)
    (bivariatePolyEval qMax rMax α₃₃ μ₁ μ₂)

/-- Definitional unfolding of `orthotropicSurrogateTensor`. -/
theorem orthotropicSurrogateTensor_def (qMax rMax : ℕ)
    (α₁₁ α₂₂ α₁₂ α₃₃ : Fin (qMax + 1) → Fin (rMax + 1) → ℝ) (μ₁ μ₂ : ℝ) :
    orthotropicSurrogateTensor qMax rMax α₁₁ α₂₂ α₁₂ α₃₃ μ₁ μ₂ =
      Elasticity.orthotropicVoigt2D
        (bivariatePolyEval qMax rMax α₁₁ μ₁ μ₂)
        (bivariatePolyEval qMax rMax α₂₂ μ₁ μ₂)
        (bivariatePolyEval qMax rMax α₁₂ μ₁ μ₂)
        (bivariatePolyEval qMax rMax α₃₃ μ₁ μ₂) := rfl

/-- Every polynomial-surrogate orthotropic stiffness tensor is symmetric. -/
theorem isSymm_orthotropicSurrogateTensor (qMax rMax : ℕ)
    (α₁₁ α₂₂ α₁₂ α₃₃ : Fin (qMax + 1) → Fin (rMax + 1) → ℝ) (μ₁ μ₂ : ℝ) :
    (orthotropicSurrogateTensor qMax rMax α₁₁ α₂₂ α₁₂ α₃₃ μ₁ μ₂).IsSymm :=
  Elasticity.isSymm_orthotropicVoigt2D _ _ _ _

/-- Sylvester positive-definiteness criterion for `orthotropicSurrogateTensor`. -/
theorem posDef_orthotropicSurrogateTensor_iff (qMax rMax : ℕ)
    (α₁₁ α₂₂ α₁₂ α₃₃ : Fin (qMax + 1) → Fin (rMax + 1) → ℝ) (μ₁ μ₂ : ℝ) :
    (orthotropicSurrogateTensor qMax rMax α₁₁ α₂₂ α₁₂ α₃₃ μ₁ μ₂).PosDef ↔
      0 < bivariatePolyEval qMax rMax α₁₁ μ₁ μ₂ ∧
      0 < bivariatePolyEval qMax rMax α₁₁ μ₁ μ₂ * bivariatePolyEval qMax rMax α₂₂ μ₁ μ₂ -
        (bivariatePolyEval qMax rMax α₁₂ μ₁ μ₂) ^ 2 ∧
      0 < bivariatePolyEval qMax rMax α₃₃ μ₁ μ₂ :=
  Elasticity.posDef_orthotropicVoigt2D_iff _ _ _ _

end PolynomialSurrogate

/-! ### 3. Voigt Tensor Frame Rotation and Section 2.1 Discrepancy Witness -/

section VoigtRotation

/-- Literal frame-rotation formula `T(θ)ᵀ C T(θ)` written in Section 2.1 of `arXiv:2510.08830v1`,
where `T(θ) = Elasticity.voigtStressRot2D θ`. -/
noncomputable def paperLiteralRotatedTensor (C : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (Elasticity.voigtStressRot2D θ)ᵀ * C * Elasticity.voigtStressRot2D θ

/-- Definitional unfolding of `paperLiteralRotatedTensor`. -/
theorem paperLiteralRotatedTensor_def (C : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    paperLiteralRotatedTensor C θ =
      (Elasticity.voigtStressRot2D θ)ᵀ * C * Elasticity.voigtStressRot2D θ := rfl

/-- The literal formula `paperLiteralRotatedTensor` equals the Voigt *compliance* congruence
action `Elasticity.rotateCompliance2D C θ`. -/
theorem paperLiteralRotatedTensor_eq_rotateCompliance2D (C : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    paperLiteralRotatedTensor C θ = Elasticity.rotateCompliance2D C θ := by
  rw [paperLiteralRotatedTensor_def, Elasticity.rotateCompliance2D_def]

/-- Physically consistent global rotated stiffness tensor
`C̃^H(θ) = T_ε(θ)ᵀ C^H T_ε(θ) = T_σ(-θ) C^H T_σ(-θ)ᵀ` via `Elasticity.rotateStiffness2D`. -/
noncomputable def rotatedHomogenizedStiffness (C : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.rotateStiffness2D C θ

/-- Definitional unfolding of `rotatedHomogenizedStiffness`. -/
theorem rotatedHomogenizedStiffness_def (C : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    rotatedHomogenizedStiffness C θ = Elasticity.rotateStiffness2D C θ := rfl

/-- Stiffness frame rotation preserves symmetry, determinant, and positive definiteness. -/
theorem posDef_rotatedHomogenizedStiffness_iff (C : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    (rotatedHomogenizedStiffness C θ).PosDef ↔ C.PosDef := by
  rw [rotatedHomogenizedStiffness_def]
  exact Elasticity.posDef_rotateStiffness2D_iff C θ

/-- Elementwise rotated homogenized stiffness tensor `C̃^H(μ₁^(e), μ₂^(e), θ^(e))` for each
macro element `e : Fin N_m` of a Rank-2 design matrix `X : Matrix (Fin N_m) (Fin 3) ℝ`. -/
noncomputable def elementRotatedStiffness {N_m : ℕ} (X : Matrix (Fin N_m) (Fin 3) ℝ)
    (C_local : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (e : Fin N_m) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  rotatedHomogenizedStiffness (C_local (microWidth1 X e) (microWidth2 X e)) (microAngle X e)

/-- Definitional unfolding of `elementRotatedStiffness`. -/
theorem elementRotatedStiffness_def {N_m : ℕ} (X : Matrix (Fin N_m) (Fin 3) ℝ)
    (C_local : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (e : Fin N_m) :
    elementRotatedStiffness X C_local e =
      rotatedHomogenizedStiffness (C_local (microWidth1 X e) (microWidth2 X e))
        (microAngle X e) := rfl

/-- Elementwise rotated homogenized stiffness is symmetric and positive definite whenever the local
orthotropic stiffness tensor `C_local (μ₁^(e)) (μ₂^(e))` is symmetric and positive definite. -/
theorem isSymm_and_posDef_elementRotatedStiffness {N_m : ℕ} (X : Matrix (Fin N_m) (Fin 3) ℝ)
    (C_local : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (e : Fin N_m)
    (hSymm : (C_local (microWidth1 X e) (microWidth2 X e)).IsSymm)
    (hPosDef : (C_local (microWidth1 X e) (microWidth2 X e)).PosDef) :
    (elementRotatedStiffness X C_local e).IsSymm ∧
      (elementRotatedStiffness X C_local e).PosDef := by
  rw [elementRotatedStiffness_def, rotatedHomogenizedStiffness_def]
  exact ⟨Elasticity.isSymm_rotateStiffness2D hSymm _,
    (Elasticity.posDef_rotateStiffness2D_iff _ _).mpr hPosDef⟩

/-- **Section 2.1 discrepancy counterexample (`main2.tex:282–295`)**: on the paper's isotropic
plane-stress base material (`E = 1`, `ν = 3/10` from Section 3.2), `C_iso` is symmetric and
positive definite, yet `paperLiteralRotatedTensor C_iso (π / 4) ≠ C_iso` (violating rotational
isotropy), whereas `rotatedHomogenizedStiffness C_iso θ = C_iso` for every angle `θ`. -/
theorem paperLiteralRotatedTensor_planeStress_counterexample :
    let C_iso := Elasticity.planeStressStiffness2D 1 (3 / 10)
    C_iso.IsSymm ∧
      C_iso.PosDef ∧
      paperLiteralRotatedTensor C_iso (Real.pi / 4) ≠ C_iso ∧
      ∀ θ : ℝ, rotatedHomogenizedStiffness C_iso θ = C_iso := by
  intro C_iso
  have hSymm : C_iso.IsSymm := by
    change (Elasticity.planeStressStiffness2D 1 (3 / 10)).IsSymm
    rw [Elasticity.planeStressStiffness2D_def]
    exact Elasticity.isSymm_orthotropicVoigt2D _ _ _ _
  have hPosDef : C_iso.PosDef := (Elasticity.posDef_planeStressStiffness2D_iff 1 (3 / 10)).mpr
    (by norm_num)
  have hBad : paperLiteralRotatedTensor C_iso (Real.pi / 4) ≠ C_iso := by
    rw [paperLiteralRotatedTensor_eq_rotateCompliance2D]
    exact Elasticity.rotateCompliance2D_planeStressStiffness2D_pi_div_four_ne
  have hGood : ∀ θ : ℝ, rotatedHomogenizedStiffness C_iso θ = C_iso :=
    fun θ ↦ Elasticity.rotateStiffness2D_planeStressStiffness2D (by norm_num) (by norm_num) θ
  exact ⟨hSymm, hPosDef, hBad, hGood⟩

end VoigtRotation

/-! ### 4. Global PCA Compression and Frobenius Best-Approximation Optimality -/

section PcaReduction

variable {N_m N_c m : ℕ}

/-- PCA encoding projection `z = Φᵀ * (X - X_bar)` compressing a design matrix `X : ℝ^{N_m × m}`
onto `N_c` principal spatial modes `Φ : ℝ^{N_m × N_c}` centered at mean field `X_bar`. -/
def pcaEncode (Φ : Matrix (Fin N_m) (Fin N_c) ℝ) (X_bar X : Matrix (Fin N_m) (Fin m) ℝ) :
    Matrix (Fin N_c) (Fin m) ℝ :=
  Φᵀ * (X - X_bar)

/-- Definitional unfolding of `pcaEncode`. -/
theorem pcaEncode_def (Φ : Matrix (Fin N_m) (Fin N_c) ℝ)
    (X_bar X : Matrix (Fin N_m) (Fin m) ℝ) :
    pcaEncode Φ X_bar X = Φᵀ * (X - X_bar) := rfl

/-- PCA decoding reconstruction `X_hat = X_bar + Φ * z` lifting a reduced latent matrix
`z : ℝ^{N_c × m}` back into the macro design space `ℝ^{N_m × m}`. -/
def pcaDecode (Φ : Matrix (Fin N_m) (Fin N_c) ℝ) (X_bar : Matrix (Fin N_m) (Fin m) ℝ)
    (z : Matrix (Fin N_c) (Fin m) ℝ) : Matrix (Fin N_m) (Fin m) ℝ :=
  X_bar + Φ * z

/-- Definitional unfolding of `pcaDecode`. -/
theorem pcaDecode_def (Φ : Matrix (Fin N_m) (Fin N_c) ℝ)
    (X_bar : Matrix (Fin N_m) (Fin m) ℝ) (z : Matrix (Fin N_c) (Fin m) ℝ) :
    pcaDecode Φ X_bar z = X_bar + Φ * z := rfl

/-- Composed PCA affine rank-`N_c` reconstruction `X_bar + Φ * Φᵀ * (X - X_bar)`. -/
def pcaReconstruct (Φ : Matrix (Fin N_m) (Fin N_c) ℝ)
    (X_bar X : Matrix (Fin N_m) (Fin m) ℝ) : Matrix (Fin N_m) (Fin m) ℝ :=
  pcaDecode Φ X_bar (pcaEncode Φ X_bar X)

/-- Definitional unfolding of `pcaReconstruct`. -/
theorem pcaReconstruct_def (Φ : Matrix (Fin N_m) (Fin N_c) ℝ)
    (X_bar X : Matrix (Fin N_m) (Fin m) ℝ) :
    pcaReconstruct Φ X_bar X = pcaDecode Φ X_bar (pcaEncode Φ X_bar X) := rfl

/-- Exact round-trip encoding: when `Φ` has orthonormal columns (`Φᵀ * Φ = 1`),
`pcaEncode Φ X_bar (pcaDecode Φ X_bar z) = z` for every latent matrix `z`. -/
theorem pcaEncode_pcaDecode_of_isOrthonormalCols {Φ : Matrix (Fin N_m) (Fin N_c) ℝ}
    (hΦ : Φ.IsOrthonormalCols) (X_bar : Matrix (Fin N_m) (Fin m) ℝ)
    (z : Matrix (Fin N_c) (Fin m) ℝ) :
    pcaEncode Φ X_bar (pcaDecode Φ X_bar z) = z := by
  rw [pcaEncode_def, pcaDecode_def, add_sub_cancel_left, ← Matrix.mul_assoc,
    Matrix.isOrthonormalCols_iff.mp hΦ, Matrix.one_mul]

/-- Idempotence of PCA reconstruction when `Φ` has orthonormal columns. -/
theorem pcaReconstruct_idempotent {Φ : Matrix (Fin N_m) (Fin N_c) ℝ}
    (hΦ : Φ.IsOrthonormalCols) (X_bar X : Matrix (Fin N_m) (Fin m) ℝ) :
    pcaReconstruct Φ X_bar (pcaReconstruct Φ X_bar X) = pcaReconstruct Φ X_bar X := by
  rw [pcaReconstruct_def, pcaReconstruct_def, pcaEncode_pcaDecode_of_isOrthonormalCols hΦ]

/-- Centered image under `Φ` is invariant under `pcaReconstruct`:
`pcaReconstruct Φ X_bar (X_bar + Φ * z) = X_bar + Φ * z`. -/
theorem pcaReconstruct_pcaDecode {Φ : Matrix (Fin N_m) (Fin N_c) ℝ}
    (hΦ : Φ.IsOrthonormalCols) (X_bar : Matrix (Fin N_m) (Fin m) ℝ)
    (z : Matrix (Fin N_c) (Fin m) ℝ) :
    pcaReconstruct Φ X_bar (pcaDecode Φ X_bar z) = pcaDecode Φ X_bar z := by
  rw [pcaReconstruct_def, pcaEncode_pcaDecode_of_isOrthonormalCols hΦ]

/-- When `Φ` is a square orthogonal basis (`Φ * Φᵀ = 1`), PCA reconstruction is exact:
`pcaReconstruct Φ X_bar X = X`. -/
theorem pcaReconstruct_eq_self_of_mul_transpose_eq_one {Φ : Matrix (Fin N_m) (Fin N_c) ℝ}
    (hΦt : Φ * Φᵀ = 1) (X_bar X : Matrix (Fin N_m) (Fin m) ℝ) :
    pcaReconstruct Φ X_bar X = X := by
  rw [pcaReconstruct_def, pcaDecode_def, pcaEncode_def, ← Matrix.mul_assoc, hΦt, Matrix.one_mul,
    add_sub_cancel]

/-- Frobenius isometric embedding of `Φ * w` for orthonormal columns `Φ.IsOrthonormalCols`:
`‖Φ * w‖ = ‖w‖` in the Frobenius norm. -/
theorem frobenius_norm_mul_of_isOrthonormalCols {Φ : Matrix (Fin N_m) (Fin N_c) ℝ}
    (hΦ : Φ.IsOrthonormalCols) (w : Matrix (Fin N_c) (Fin m) ℝ) :
    ‖Φ * w‖ = ‖w‖ := by
  have hsq : ‖Φ * w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    rw [Matrix.mul_assoc wᵀ Φᵀ (Φ * w), ← Matrix.mul_assoc Φᵀ Φ w,
      Matrix.isOrthonormalCols_iff.mp hΦ, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Frobenius orthogonality of the PCA reconstruction residual `X - pcaReconstruct Φ X_bar X`
against every reconstructed latent term `Φ * z`. -/
theorem frobenius_inner_pca_residual_zero {Φ : Matrix (Fin N_m) (Fin N_c) ℝ}
    (hΦ : Φ.IsOrthonormalCols) (X_bar X : Matrix (Fin N_m) (Fin m) ℝ)
    (z : Matrix (Fin N_c) (Fin m) ℝ) :
    ⟪X - pcaReconstruct Φ X_bar X, Φ * z⟫_ℝ = 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hproj : Φᵀ * (X - pcaReconstruct Φ X_bar X) = 0 := by
    rw [pcaReconstruct_def, pcaDecode_def, pcaEncode_def]
    calc
      Φᵀ * (X - (X_bar + Φ * (Φᵀ * (X - X_bar))))
        = Φᵀ * ((X - X_bar) - Φ * (Φᵀ * (X - X_bar))) := by rw [sub_add_eq_sub_sub]
      _ = Φᵀ * (X - X_bar) - (Φᵀ * Φ) * (Φᵀ * (X - X_bar)) := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.isOrthonormalCols_iff.mp hΦ, Matrix.one_mul, sub_self]
  have hmat : (X - pcaReconstruct Φ X_bar X)ᵀ * (Φ * z) = 0 := by
    calc
      (X - pcaReconstruct Φ X_bar X)ᵀ * (Φ * z)
        = ((X - pcaReconstruct Φ X_bar X)ᵀ * Φ) * z := by rw [Matrix.mul_assoc]
      _ = (Φᵀ * (X - pcaReconstruct Φ X_bar X))ᵀ * z := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 0 := by rw [hproj, Matrix.transpose_zero, Matrix.zero_mul]
  rw [hmat, Matrix.trace_zero]

/-- **Exact Frobenius Pythagorean decomposition for PCA decoding**: for orthonormal principal
components `Φ`, `‖X - (X_bar + Φ * z)‖_F² = ‖X - pcaReconstruct Φ X_bar X‖_F² +
‖pcaEncode Φ X_bar X - z‖_F²`. -/
theorem frobenius_norm_sq_pca_pythagoras {Φ : Matrix (Fin N_m) (Fin N_c) ℝ}
    (hΦ : Φ.IsOrthonormalCols) (X_bar X : Matrix (Fin N_m) (Fin m) ℝ)
    (z : Matrix (Fin N_c) (Fin m) ℝ) :
    ‖X - pcaDecode Φ X_bar z‖ ^ 2 =
      ‖X - pcaReconstruct Φ X_bar X‖ ^ 2 + ‖pcaEncode Φ X_bar X - z‖ ^ 2 := by
  have hsplit : X - pcaDecode Φ X_bar z =
      (X - pcaReconstruct Φ X_bar X) + Φ * (pcaEncode Φ X_bar X - z) := by
    rw [pcaDecode_def, pcaReconstruct_def, pcaDecode_def, Matrix.mul_sub]
    abel
  rw [hsplit, norm_add_sq_real, frobenius_inner_pca_residual_zero hΦ, mul_zero, add_zero,
    frobenius_norm_mul_of_isOrthonormalCols hΦ]

/-- **PCA energy / variance identity**: `‖X - pcaReconstruct Φ X_bar X‖_F² + ‖z‖_F² =
‖X - X_bar‖_F²`. -/
theorem frobenius_norm_sq_pca_variance_split {Φ : Matrix (Fin N_m) (Fin N_c) ℝ}
    (hΦ : Φ.IsOrthonormalCols) (X_bar X : Matrix (Fin N_m) (Fin m) ℝ) :
    ‖X - pcaReconstruct Φ X_bar X‖ ^ 2 + ‖pcaEncode Φ X_bar X‖ ^ 2 = ‖X - X_bar‖ ^ 2 := by
  have h0 := frobenius_norm_sq_pca_pythagoras hΦ X_bar X 0
  rw [pcaDecode_def, Matrix.mul_zero, add_zero, sub_zero] at h0
  exact h0.symm

/-- **PCA best-approximation optimality**: for any target design matrix `X`,
`z = pcaEncode Φ X_bar X` uniquely minimizes the Frobenius reconstruction error
`‖X - pcaDecode Φ X_bar z‖_F`. -/
theorem frobenius_norm_pca_best_approx {Φ : Matrix (Fin N_m) (Fin N_c) ℝ}
    (hΦ : Φ.IsOrthonormalCols) (X_bar X : Matrix (Fin N_m) (Fin m) ℝ)
    (z : Matrix (Fin N_c) (Fin m) ℝ) :
    ‖X - pcaReconstruct Φ X_bar X‖ ≤ ‖X - pcaDecode Φ X_bar z‖ := by
  have hpy := frobenius_norm_sq_pca_pythagoras hΦ X_bar X z
  have hsq : ‖X - pcaReconstruct Φ X_bar X‖ ^ 2 ≤ ‖X - pcaDecode Φ X_bar z‖ ^ 2 := by
    linarith [sq_nonneg ‖pcaEncode Φ X_bar X - z‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Uniqueness of the optimal PCA latent encoding: `‖X - pcaReconstruct Φ X_bar X‖ =
‖X - pcaDecode Φ X_bar z‖` if and only if `z = pcaEncode Φ X_bar X`. -/
theorem frobenius_norm_pca_eq_iff {Φ : Matrix (Fin N_m) (Fin N_c) ℝ}
    (hΦ : Φ.IsOrthonormalCols) (X_bar X : Matrix (Fin N_m) (Fin m) ℝ)
    (z : Matrix (Fin N_c) (Fin m) ℝ) :
    ‖X - pcaReconstruct Φ X_bar X‖ = ‖X - pcaDecode Φ X_bar z‖ ↔
      z = pcaEncode Φ X_bar X := by
  constructor
  · intro heq
    have hpy := frobenius_norm_sq_pca_pythagoras hΦ X_bar X z
    rw [← heq] at hpy
    have hsq : ‖pcaEncode Φ X_bar X - z‖ ^ 2 = 0 := by linarith
    have hn : ‖pcaEncode Φ X_bar X - z‖ = 0 := sq_eq_zero_iff.mp hsq
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  · rintro rfl
    rfl

end PcaReduction

/-! ### 5. Density-Coupled and SIMP Microstructure Parameterizations (Sections 4.1.1 & 4.3.1) -/

section DensityAndSimp

/-- Macro-density-scaled Rank-2 bar widths `(μ₁ * ρ, μ₂ * ρ)` from Section 4.1.1. -/
def macroDensityWidths (μ₁ μ₂ ρ : ℝ) : ℝ × ℝ :=
  (μ₁ * ρ, μ₂ * ρ)

/-- Definitional unfolding of `macroDensityWidths`. -/
theorem macroDensityWidths_def (μ₁ μ₂ ρ : ℝ) :
    macroDensityWidths μ₁ μ₂ ρ = (μ₁ * ρ, μ₂ * ρ) := rfl

/-- Closure of `macroDensityWidths` in `[0, 1] × [0, 1]` whenever `μ₁, μ₂, ρ ∈ [0, 1]`. -/
theorem macroDensityWidths_mem_Icc {μ₁ μ₂ ρ : ℝ}
    (h₁ : μ₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : μ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (macroDensityWidths μ₁ μ₂ ρ).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (macroDensityWidths μ₁ μ₂ ρ).2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [macroDensityWidths_def]
  refine ⟨⟨mul_nonneg h₁.1 hρ.1, ?_⟩, ⟨mul_nonneg h₂.1 hρ.1, ?_⟩⟩
  · nlinarith [h₁.1, h₁.2, hρ.1, hρ.2]
  · nlinarith [h₂.1, h₂.2, hρ.1, hρ.2]

/-- Box-constraint feasibility predicate for the double-clamped beam and L-bracket low-fidelity
problem (Sections 4.1.1 and 4.2.1): `L_min ≤ μ₁, μ₂ ≤ L_max`, `ρ_min ≤ ρ ≤ ρ_max`, and
`-4π ≤ θ ≤ 4π`. -/
def DoubleClampedBoxFeasible (L_min L_max ρ_min ρ_max μ₁ μ₂ θ ρ : ℝ) : Prop :=
  L_min ≤ μ₁ ∧ μ₁ ≤ L_max ∧ L_min ≤ μ₂ ∧ μ₂ ≤ L_max ∧
    ρ_min ≤ ρ ∧ ρ ≤ ρ_max ∧ -(4 * Real.pi) ≤ θ ∧ θ ≤ 4 * Real.pi

/-- Definitional unfolding of `DoubleClampedBoxFeasible`. -/
theorem doubleClampedBoxFeasible_def (L_min L_max ρ_min ρ_max μ₁ μ₂ θ ρ : ℝ) :
    DoubleClampedBoxFeasible L_min L_max ρ_min ρ_max μ₁ μ₂ θ ρ =
      (L_min ≤ μ₁ ∧ μ₁ ≤ L_max ∧ L_min ≤ μ₂ ∧ μ₂ ≤ L_max ∧
        ρ_min ≤ ρ ∧ ρ ≤ ρ_max ∧ -(4 * Real.pi) ≤ θ ∧ θ ≤ 4 * Real.pi) := rfl

/-- Box feasibility with `[0, 1]` bounds implies `[0, 1]` admissibility of the scaled Rank-2 widths
`(μ₁ * ρ, μ₂ * ρ)`. -/
theorem macroDensityWidths_mem_Icc_of_doubleClampedBoxFeasible
    {L_min L_max ρ_min ρ_max μ₁ μ₂ θ ρ : ℝ}
    (hL0 : 0 ≤ L_min) (hL1 : L_max ≤ 1) (hρ0 : 0 ≤ ρ_min) (hρ1 : ρ_max ≤ 1)
    (hBox : DoubleClampedBoxFeasible L_min L_max ρ_min ρ_max μ₁ μ₂ θ ρ) :
    (macroDensityWidths μ₁ μ₂ ρ).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (macroDensityWidths μ₁ μ₂ ρ).2 ∈ Set.Icc (0 : ℝ) 1 :=
  macroDensityWidths_mem_Icc
    ⟨hL0.trans hBox.1, hBox.2.1.trans hL1⟩
    ⟨hL0.trans hBox.2.2.1, hBox.2.2.2.1.trans hL1⟩
    ⟨hρ0.trans hBox.2.2.2.2.1, hBox.2.2.2.2.2.1.trans hρ1⟩

/-- SIMP power-law member width interpolation `μ(ρ) = μ_min + (μ_max - μ_min) * ρ ^ p` from
Section 4.3.1. -/
noncomputable def simpBarWidth (μ_min μ_max p ρ : ℝ) : ℝ :=
  μ_min + (μ_max - μ_min) * ρ ^ p

/-- Definitional unfolding of `simpBarWidth`. -/
theorem simpBarWidth_def (μ_min μ_max p ρ : ℝ) :
    simpBarWidth μ_min μ_max p ρ = μ_min + (μ_max - μ_min) * ρ ^ p := rfl

/-- Endpoint value at `ρ = 0`: for `p > 0`, `simpBarWidth μ_min μ_max p 0 = μ_min`. -/
@[simp]
theorem simpBarWidth_zero (μ_min μ_max : ℝ) {p : ℝ} (hp : 0 < p) :
    simpBarWidth μ_min μ_max p 0 = μ_min := by
  rw [simpBarWidth_def, Real.zero_rpow hp.ne', mul_zero, add_zero]

/-- Endpoint value at `ρ = 1`: `simpBarWidth μ_min μ_max p 1 = μ_max`. -/
@[simp]
theorem simpBarWidth_one (μ_min μ_max p : ℝ) :
    simpBarWidth μ_min μ_max p 1 = μ_max := by
  rw [simpBarWidth_def, Real.one_rpow, mul_one, add_sub_cancel]

/-- Range invariance of `simpBarWidth`: for `μ_min ≤ μ_max`, `p ≥ 0`, and `ρ ∈ [0, 1]`,
`simpBarWidth μ_min μ_max p ρ ∈ [μ_min, μ_max]`. -/
theorem simpBarWidth_mem_Icc {μ_min μ_max p ρ : ℝ}
    (hμ : μ_min ≤ μ_max) (hp : 0 ≤ p) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    simpBarWidth μ_min μ_max p ρ ∈ Set.Icc μ_min μ_max := by
  rw [simpBarWidth_def]
  have hpow0 : 0 ≤ ρ ^ p := Real.rpow_nonneg hρ.1 p
  have hpow1 : ρ ^ p ≤ 1 := Real.rpow_le_one hρ.1 hρ.2 hp
  have hd : 0 ≤ μ_max - μ_min := sub_nonneg.mpr hμ
  exact ⟨by nlinarith, by nlinarith⟩

/-- Strict monotonicity of `simpBarWidth` on `[0, ∞)` when `μ_min < μ_max` and `0 < p`. -/
theorem simpBarWidth_strictMono {μ_min μ_max p ρ₁ ρ₂ : ℝ}
    (hμ : μ_min < μ_max) (hp : 0 < p) (hρ₁ : 0 ≤ ρ₁) (hlt : ρ₁ < ρ₂) :
    simpBarWidth μ_min μ_max p ρ₁ < simpBarWidth μ_min μ_max p ρ₂ := by
  rw [simpBarWidth_def, simpBarWidth_def]
  have hpow : ρ₁ ^ p < ρ₂ ^ p := Real.rpow_lt_rpow hρ₁ hlt hp
  have hd : 0 < μ_max - μ_min := sub_pos.mpr hμ
  linarith [mul_lt_mul_of_pos_left hpow hd]

/-- Paper default specialization of `simpBarWidth` from Section 4.3.1 (`μ_min = 0.3`,
`μ_max = 1`): for `p ≥ 0` and `ρ ∈ [0, 1]`, the interpolated member width lies in `[0.3, 1]`. -/
theorem simpBarWidth_paperDefault_mem_Icc {p ρ : ℝ} (hp : 0 ≤ p)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    simpBarWidth (3 / 10) 1 p ρ ∈ Set.Icc (3 / 10 : ℝ) 1 :=
  simpBarWidth_mem_Icc (by norm_num) hp hρ

end DensityAndSimp

/-! ### 6. End-to-End Latent-to-Dehomogenized Pipeline and Intended-Domain Witness -/

section EndToEndPipeline

/-- Global directional phasor wave-fields `(G₁, G₂)` generated directly from a coarse-mesh
Rank-2 microstructure parameter matrix `X : Matrix (Fin N_m) (Fin 3) ℝ` by placing element
centers `centers e` and using the element orientations `microAngle X e`. -/
noncomputable def phasorFieldOfMicrostructure {N_m : ℕ}
    (centers : Fin N_m → EuclideanSpace ℝ (Fin 2))
    (A : Fin N_m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (β_tilde ω : ℝ) (φ : Fin N_m → ℝ) (γ : ℝ)
    (X : Matrix (Fin N_m) (Fin 3) ℝ) (j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  globalPhasorField Finset.univ A
    (fun e y ↦ phasorKernel β_tilde ω (φ e) (laminationDir (microAngle X e) j) (centers e)
      (fun w ↦ anisotropicDistSq γ (laminationDir (microAngle X e) j) w (centers e)) y) x

/-- Definitional unfolding of `phasorFieldOfMicrostructure`. -/
theorem phasorFieldOfMicrostructure_def {N_m : ℕ}
    (centers : Fin N_m → EuclideanSpace ℝ (Fin 2))
    (A : Fin N_m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (β_tilde ω : ℝ) (φ : Fin N_m → ℝ) (γ : ℝ)
    (X : Matrix (Fin N_m) (Fin 3) ℝ) (j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    phasorFieldOfMicrostructure centers A β_tilde ω φ γ X j x =
      globalPhasorField Finset.univ A
        (fun e y ↦ phasorKernel β_tilde ω (φ e) (laminationDir (microAngle X e) j) (centers e)
          (fun w ↦ anisotropicDistSq γ (laminationDir (microAngle X e) j) w (centers e)) y) x :=
  rfl

/-- Uniform modulus bound `‖G_j(x)‖ ≤ 1` for `phasorFieldOfMicrostructure` under nonnegative
sub-partition-of-unity sampling filters, `β_tilde ≥ 0`, and `γ ≥ 0`. -/
theorem norm_phasorFieldOfMicrostructure_le_one {N_m : ℕ}
    (centers : Fin N_m → EuclideanSpace ℝ (Fin 2))
    (A : Fin N_m → EuclideanSpace ℝ (Fin 2) → ℝ)
    {β_tilde γ : ℝ} (hβ : 0 ≤ β_tilde) (hγ : 0 ≤ γ) (ω : ℝ) (φ : Fin N_m → ℝ)
    (X : Matrix (Fin N_m) (Fin 3) ℝ) (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2))
    (hA_nonneg : ∀ e, 0 ≤ A e x) (hA_sum : ∑ e : Fin N_m, A e x ≤ 1) :
    ‖phasorFieldOfMicrostructure centers A β_tilde ω φ γ X j x‖ ≤ 1 := by
  rw [phasorFieldOfMicrostructure_def]
  refine norm_globalPhasorField_le_one Finset.univ A _ x (fun e _ ↦ hA_nonneg e) hA_sum ?_
  intro e _
  exact norm_phasorKernel_le_one hβ ω (φ e) _ (centers e)
    (anisotropicDistSq_nonneg hγ (norm_laminationDir (microAngle X e) j) x (centers e))

/-- End-to-end latent-space de-homogenized binary solid region mapping a reduced PCA latent
design matrix `z : Matrix (Fin N_c) (Fin 3) ℝ` through `pcaDecode Φ X_bar z`, phasor
superposition, sawtooth demodulation, and elementwise thickness thresholding. -/
noncomputable def latentToDehomogenizedField {N_m N_c : ℕ}
    (Φ : Matrix (Fin N_m) (Fin N_c) ℝ) (X_bar : Matrix (Fin N_m) (Fin 3) ℝ)
    (centers : Fin N_m → EuclideanSpace ℝ (Fin 2))
    (A : Fin N_m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (β_tilde ω : ℝ) (φ : Fin N_m → ℝ) (γ : ℝ)
    (t₁ t₂ : Matrix (Fin N_m) (Fin 3) ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : Matrix (Fin N_c) (Fin 3) ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  let X := pcaDecode Φ X_bar z
  binaryMicrostructureSet
    (fun x ↦ demodulatedPhase (phasorFieldOfMicrostructure centers A β_tilde ω φ γ X 0 x))
    (fun x ↦ demodulatedPhase (phasorFieldOfMicrostructure centers A β_tilde ω φ γ X 1 x))
    (t₁ X) (t₂ X)

/-- Definitional unfolding of `latentToDehomogenizedField`. -/
theorem latentToDehomogenizedField_def {N_m N_c : ℕ}
    (Φ : Matrix (Fin N_m) (Fin N_c) ℝ) (X_bar : Matrix (Fin N_m) (Fin 3) ℝ)
    (centers : Fin N_m → EuclideanSpace ℝ (Fin 2))
    (A : Fin N_m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (β_tilde ω : ℝ) (φ : Fin N_m → ℝ) (γ : ℝ)
    (t₁ t₂ : Matrix (Fin N_m) (Fin 3) ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : Matrix (Fin N_c) (Fin 3) ℝ) :
    latentToDehomogenizedField Φ X_bar centers A β_tilde ω φ γ t₁ t₂ z =
      binaryMicrostructureSet
        (fun x ↦ demodulatedPhase
          (phasorFieldOfMicrostructure centers A β_tilde ω φ γ (pcaDecode Φ X_bar z) 0 x))
        (fun x ↦ demodulatedPhase
          (phasorFieldOfMicrostructure centers A β_tilde ω φ γ (pcaDecode Φ X_bar z) 1 x))
        (t₁ (pcaDecode Φ X_bar z)) (t₂ (pcaDecode Φ X_bar z)) := rfl

/-- Interface-contour bridge between `PhasorDehomogenization` and `GeometryExtraction`: across any
grid edge connecting a solid point `x₁ ∈ solid` and a void point `x₂ ∉ solid` of
`latentToDehomogenizedField`, the binary indicator (`1` vs `0`) triggers an active Marching
Squares crossing at threshold `c = 1 / 2` and linear interpolation recovers the edge midpoint
`(1 / 2) • (x₂ + x₁)`. -/
theorem binaryMicrostructureBool_msaEdgeInterp_bridge {N_m N_c : ℕ}
    (Φ : Matrix (Fin N_m) (Fin N_c) ℝ) (X_bar : Matrix (Fin N_m) (Fin 3) ℝ)
    (centers : Fin N_m → EuclideanSpace ℝ (Fin 2))
    (A : Fin N_m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (β_tilde ω : ℝ) (φ : Fin N_m → ℝ) (γ : ℝ)
    (t₁ t₂ : Matrix (Fin N_m) (Fin 3) ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : Matrix (Fin N_c) (Fin 3) ℝ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : x₁ ∈ latentToDehomogenizedField Φ X_bar centers A β_tilde ω φ γ t₁ t₂ z)
    (hx₂ : x₂ ∉ latentToDehomogenizedField Φ X_bar centers A β_tilde ω φ γ t₁ t₂ z) :
    let X := pcaDecode Φ X_bar z
    let φ₁ := fun x ↦ demodulatedPhase (phasorFieldOfMicrostructure centers A β_tilde ω φ γ X 0 x)
    let φ₂ := fun x ↦ demodulatedPhase (phasorFieldOfMicrostructure centers A β_tilde ω φ γ X 1 x)
    let binVal : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      if binaryMicrostructureBool φ₁ φ₂ (t₁ X) (t₂ X) x then 1 else 0
    HasIsoCrossing (1 / 2) (binVal x₂) (binVal x₁) ∧
      msaEdgeInterp (1 / 2) (binVal x₂) (binVal x₁) x₂ x₁ = (1 / 2 : ℝ) • (x₂ + x₁) := by
  intro X φ₁ φ₂ binVal
  have h1 : binaryMicrostructureBool φ₁ φ₂ (t₁ X) (t₂ X) x₁ = true :=
    (binaryMicrostructureBool_eq_true_iff φ₁ φ₂ (t₁ X) (t₂ X) x₁).mpr hx₁
  have h2 : binaryMicrostructureBool φ₁ φ₂ (t₁ X) (t₂ X) x₂ = false := by
    by_contra ht
    have htb : binaryMicrostructureBool φ₁ φ₂ (t₁ X) (t₂ X) x₂ = true := by
      cases hb : binaryMicrostructureBool φ₁ φ₂ (t₁ X) (t₂ X) x₂ <;> simp_all
    exact hx₂ ((binaryMicrostructureBool_eq_true_iff φ₁ φ₂ (t₁ X) (t₂ X) x₂).mp htb)
  have hv₁ : binVal x₁ = 1 := by dsimp only [binVal]; rw [h1]; rfl
  have hv₂ : binVal x₂ = 0 := by dsimp only [binVal]; rw [h2]; rfl
  rw [hv₁, hv₂]
  refine ⟨?_, msaEdgeInterp_binary_midpoint x₂ x₁⟩
  rw [hasIsoCrossing_iff]
  left
  norm_num

/-- Equal Arc-Length Resampling step size under simplification factor `M` (`N_ear = M * N_msa`):
when `L > 0` and `M * N_msa ≥ 2`, the uniform interval `earStep L (M * N_msa)` is strictly
positive and controls the curve Hausdorff approximation bound of `earResample`. -/
theorem earStep_mul_simplification {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (M N_msa : ℕ) (hL : 0 < totalArcLength p) (hN : 2 ≤ M * N_msa) :
    0 < earStep (totalArcLength p) (M * N_msa) ∧
      Metric.hausdorffDist (Set.range (earResample p (M * N_msa - 2)))
        (arcLengthParam p '' Set.Icc 0 (totalArcLength p)) ≤
          earStep (totalArcLength p) (M * N_msa) / 2 := by
  have hm : M * N_msa = (M * N_msa - 2) + 2 := (Nat.sub_add_cancel hN).symm
  have hstep : earStep (totalArcLength p) (M * N_msa) =
      totalArcLength p / ((M * N_msa - 2 : ℕ) + 1 : ℝ) := by
    conv_lhs => rw [hm]
    exact earStep_add_two (totalArcLength p) (M * N_msa - 2)
  refine ⟨?_, ?_⟩
  · rw [hstep]
    positivity
  · have hb := hausdorffDist_earResample_curve_le p (M * N_msa - 2)
    have hdiv : earStep (totalArcLength p) (M * N_msa) / 2 =
        totalArcLength p / (2 * ((M * N_msa - 2 : ℕ) + 1 : ℝ)) := by
      rw [hstep, div_div, mul_comm]
    linarith

/-- **Joint intended-domain non-vacuity witness for the complete MFTD pipeline**: simultaneously
instantiates:
1. Genuinely compressed PCA (`N_m = 2, N_c = 1`) with orthonormal column `Φ`, exact round-trip
   `pcaEncode`/`pcaDecode`, and `IsAdmissibleMicrostructureField`.
2. Rotated isotropic plane-stress Voigt stiffness (`E = 1, ν = 3/10`, `θ = π/6`) preserving
   positive definiteness across every macro element.
3. Feasible low-fidelity equilibrium (`LowFidelityFeasible`) and strictly positive compliance.
4. Non-dominated Pareto front (`nonDominatedFront`) and strictly positive VAE KL regularization.
5. Non-degenerate de-homogenized binary solid/void microstructure (`latentToDehomogenizedField`),
   MSA/EAR boundary extraction with `geomAccuracy ≥ 87.5%`, and `a = -1/2` bicubic radial
   mutation (`bicubicDeformMutate`). -/
theorem mftd_endToEnd_intendedDomain_witness :
    let Φ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1 / Real.sqrt 2], ![1 / Real.sqrt 2]]
    let θ₀ : ℝ := Real.pi / 6
    let X_bar : Matrix (Fin 2) (Fin 3) ℝ :=
      mkMicrostructureField (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 2) (fun _ ↦ θ₀)
    let z : Matrix (Fin 1) (Fin 3) ℝ := 0
    let X := pcaDecode Φ X_bar z
    let C_iso := Elasticity.planeStressStiffness2D 1 (3 / 10)
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) :=
      (1 / 2 : ℝ) • laminationDir θ₀ 0 + (1 / 2 : ℝ) • laminationDir θ₀ 1
    let centers : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
    let A : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1 / 2
    let solid := latentToDehomogenizedField Φ X_bar centers A 1 2 (fun _ ↦ 0) 1
      (fun M _ ↦ microWidth1 M 0) (fun M _ ↦ microWidth2 M 1) z
    let K_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let F_vec : Fin 2 → ℝ := ![1, 2]
    let U_vec : Fin 2 → ℝ := ![4 / 3, 5 / 3]
    Φ.IsOrthonormalCols ∧
      pcaEncode Φ X_bar (pcaDecode Φ X_bar z) = z ∧
      IsAdmissibleMicrostructureField X ∧
      (∀ e : Fin 2, (elementRotatedStiffness X (fun _ _ ↦ C_iso) e).PosDef) ∧
      LowFidelityFeasible (fun _ : Fin 3 → ℝ ↦ K_mat) F_vec (fun x ↦ x 0) (1 / 2)
        (fun _ ↦ 0) (fun _ ↦ 1) ![1 / 3, 1 / 2, θ₀] U_vec ∧
      0 < vaeKlLoss ![1, 0] ![1, 2] ∧
      (0 : Fin 3) ∈ nonDominatedFront Finset.univ
        (biObjective ![3 / 10, 6 / 10, 5 / 10] ![4, 2, 9 / 2]) ∧
      x₀ ∉ solid ∧
      ((1 / 4 : ℝ) • laminationDir θ₀ 0) ∈ solid ∧
      (175 / 2 : ℝ) ≤ geomAccuracy (totalArcLength lShapedPolyline)
        (Metric.hausdorffDist (Set.range (earResample lShapedPolyline 3))
          (arcLengthParam lShapedPolyline '' Set.Icc 0 (totalArcLength lShapedPolyline))) ∧
      bicubicDeformMutate (-1 / 2) (fun i j ↦ (i : ℝ) ^ 2 + (j : ℝ)) (gridPoint 0 0) 20 2
        (fun i j ↦ if i = 0 ∧ j = 0 then 1 / 2 else 0) (fun _ _ ↦ 0) 0 0 = 1 / 4 := by
  intro Φ θ₀ X_bar z X C_iso x₀ x₁ centers A solid K_mat F_vec U_vec
  have hΦ : Φ.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Φ]
    norm_num
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsq]
    norm_num [hsq]
  have hX : X = X_bar := by
    change pcaDecode Φ X_bar 0 = X_bar
    rw [pcaDecode_def, Matrix.mul_zero, add_zero]
  have hAdm : IsAdmissibleMicrostructureField X := by
    rw [hX, isAdmissibleMicrostructureField_iff]
    intro e
    simp only [X_bar, microWidth1_mkMicrostructureField, microWidth2_mkMicrostructureField]
    constructor <;> constructor <;> norm_num
  have hRot : ∀ e : Fin 2, (elementRotatedStiffness X (fun _ _ ↦ C_iso) e).PosDef := by
    intro e
    have hC_symm : (Elasticity.planeStressStiffness2D 1 (3 / 10)).IsSymm := by
      rw [Elasticity.planeStressStiffness2D_def]
      exact Elasticity.isSymm_orthotropicVoigt2D _ _ _ _
    have hC_pos : (Elasticity.planeStressStiffness2D 1 (3 / 10)).PosDef :=
      (Elasticity.posDef_planeStressStiffness2D_iff 1 (3 / 10)).mpr (by norm_num)
    exact (isSymm_and_posDef_elementRotatedStiffness X (fun _ _ ↦ C_iso) e hC_symm hC_pos).2
  have hLF : LowFidelityFeasible (fun _ : Fin 3 → ℝ ↦ K_mat) F_vec (fun x ↦ x 0) (1 / 2)
      (fun _ ↦ 0) (fun _ ↦ 1) ![1 / 3, 1 / 2, θ₀] U_vec := by
    rw [lowFidelityFeasible_iff]
    refine ⟨lowFidelity_twoByTwo_witness.2.1, by norm_num, fun i ↦ ?_⟩
    fin_cases i
    · simp; norm_num
    · simp; norm_num
    · change 0 ≤ θ₀ ∧ θ₀ ≤ 1
      constructor
      · have hpi := Real.pi_pos
        dsimp only [θ₀]
        linarith
      · have hpi := Real.pi_le_four
        dsimp only [θ₀]
        linarith
  have hSolidEq :
      solid =
        binaryMicrostructureSet
          (fun x ↦ demodulatedPhase (globalPhasorField Finset.univ A
            (fun e y ↦ phasorKernel 1 2 0 (laminationDir θ₀ 0) (centers e)
              (fun w ↦ anisotropicDistSq 1 (laminationDir θ₀ 0) w (centers e)) y) x))
          (fun x ↦ demodulatedPhase (globalPhasorField Finset.univ A
            (fun e y ↦ phasorKernel 1 2 0 (laminationDir θ₀ 1) (centers e)
              (fun w ↦ anisotropicDistSq 1 (laminationDir θ₀ 1) w (centers e)) y) x))
          (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 2) := by
    have hdec : pcaDecode Φ X_bar z = X_bar := hX
    dsimp only [solid]
    rw [latentToDehomogenizedField_def, hdec]
    simp only [X_bar, phasorFieldOfMicrostructure_def, microWidth1_mkMicrostructureField,
      microWidth2_mkMicrostructureField, microAngle_mkMicrostructureField]
  refine ⟨hΦ, pcaEncode_pcaDecode_of_isOrthonormalCols hΦ X_bar z, hAdm, hRot, hLF,
    vaeKlLoss_dimTwo_witness.2.1, nonDominatedFront_threeCandidate_witness.1, ?_, ?_,
    lShapedPolyline_ear_witness.2.2.2.2.2.2.2, lBracketMutation_witness.2.2.2.2⟩
  · rw [hSolidEq]
    exact twoElementWitness_valid.2.2.2.2.1
  · rw [hSolidEq]
    exact twoElementWitness_valid.2.2.2.2.2.1

end EndToEndPipeline

end Papers.arxiv_2510_08830.EvolutionaryDehomogenization

end
