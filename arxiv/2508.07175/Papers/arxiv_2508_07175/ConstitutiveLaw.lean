module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dambaru Bhatta, Saugata Ghosh, S. M.
   Mallikarjunaiah, "Computational investigation of crack-tip fields in a compressed nonlinear
   strain-limiting material", arXiv:2508.07175, https://arxiv.org/abs/2508.07175. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dambaru Bhatta, Saugata Ghosh, and
S. M. Mallikarjunaiah, "Computational investigation of crack-tip fields in a compressed nonlinear
strain-limiting material", arXiv:2508.07175 (v1), https://arxiv.org/abs/2508.07175. Original paper
copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2508_07175/README.md.
-/

public import Papers.arxiv_2508_07175.OrthotropicSpectral
public import Papers.arxiv_2508_07175.RadialResponse

/-!
# Fourth-Order Orthotropic Strain-Limiting and Hyperelastic Constitutive Laws

This module couples the fourth-order orthotropic compliance and elasticity spectral calculus
(`OrthotropicSpectral`) with the radial strain-limiting and hyperelastic response laws
(`RadialResponse`) for `arXiv:2508.07175v1`.

## Main declarations

- **Constitutive laws and stored-energy potential**:
  `Papers.arxiv_2508_07175.constitutiveStrain`,
  `Papers.arxiv_2508_07175.hyperelasticStress`,
  `Papers.arxiv_2508_07175.clampedHyperelasticStress`,
  `Papers.arxiv_2508_07175.hyperelasticStoredEnergy`.
- **Exact inversion equivalence and uniform strain bounds**:
  `Papers.arxiv_2508_07175.hyperelasticStress_constitutiveStrain`,
  `Papers.arxiv_2508_07175.constitutiveStrain_hyperelasticStress`,
  `Papers.arxiv_2508_07175.constitutiveStrainEquiv`,
  `Papers.arxiv_2508_07175.norm_sqrtOp_constitutiveStrain_lt`,
  `Papers.arxiv_2508_07175.norm_constitutiveStrain_lt`,
  `Papers.arxiv_2508_07175.norm_constitutiveStrain_le`,
  `Papers.arxiv_2508_07175.sSup_range_norm_constitutiveStrain`.
- **Monotonicity, Lipschitz continuity, coercivity, and pointwise coercivity counterexample**:
  `Papers.arxiv_2508_07175.inner_constitutiveStrain_sub_pos`,
  `Papers.arxiv_2508_07175.norm_constitutiveStrain_sub_le`,
  `Papers.arxiv_2508_07175.inner_constitutiveStrain_sub_le_norm_sq`,
  `Papers.arxiv_2508_07175.linear_growth_le_inner_constitutiveStrain`,
  `Papers.arxiv_2508_07175.not_forall_pointwise_quad_coercivity_constitutiveStrain`.
- **Strong monotonicity, $\delta$-clamped Lipschitz regularization, and hyperelastic potential**:
  `Papers.arxiv_2508_07175.minEig_mul_norm_sq_le_inner_hyperelasticStress`,
  `Papers.arxiv_2508_07175.clampedHyperelasticStress_eq_hyperelasticStress`,
  `Papers.arxiv_2508_07175.minEig_mul_norm_sq_le_inner_clampedHyperelasticStress`,
  `Papers.arxiv_2508_07175.norm_clampedHyperelasticStress_sub_le`,
  `Papers.arxiv_2508_07175.lipschitzWith_clampedHyperelasticStress`,
  `Papers.arxiv_2508_07175.hasFDerivAt_hyperelasticStoredEnergy`,
  `Papers.arxiv_2508_07175.strictConvexOn_hyperelasticStoredEnergy`.
- **Asymptotics and parametric monotonicity in $\beta$ and $\alpha$**:
  `Papers.arxiv_2508_07175.tendsto_constitutiveStrain_beta_zero`,
  `Papers.arxiv_2508_07175.tendsto_hyperelasticStress_beta_zero`,
  `Papers.arxiv_2508_07175.tendsto_constitutiveStrain_alpha_atTop`,
  `Papers.arxiv_2508_07175.tendsto_hyperelasticStress_alpha_atTop`,
  `Papers.arxiv_2508_07175.norm_sqrtOp_constitutiveStrain_lt_of_beta_lt`,
  `Papers.arxiv_2508_07175.half_inner_constitutiveStrain_lt_of_beta_lt`,
  `Papers.arxiv_2508_07175.norm_complianceSqrtOp_hyperelasticStress_lt_of_beta_lt`,
  `Papers.arxiv_2508_07175.hyperelasticStoredEnergy_lt_of_beta_lt`.

## Source correspondence

- `compression_draft.tex` (`arXiv:2508.07175v1`):
  - Section 2.1, equation `\label{def-F}` (lines 254–261) and properties (lines 270–275):
    `constitutiveStrain`, `norm_sqrtOp_constitutiveStrain_lt`, `norm_constitutiveStrain_le`,
    `sSup_range_norm_constitutiveStrain`, `inner_constitutiveStrain_sub_pos`,
    `norm_constitutiveStrain_sub_le`, `inner_constitutiveStrain_sub_le_norm_sq`,
    `linear_growth_le_inner_constitutiveStrain`, and
    `not_forall_pointwise_quad_coercivity_constitutiveStrain`.
  - Section 2.1, Remark 1 `\label{eq:inverted_hyperelastic}` (lines 279–285) and Remark 2
    (lines 287–289): `hyperelasticStress`, `hyperelasticStress_constitutiveStrain`,
    `constitutiveStrain_hyperelasticStress`, `constitutiveStrainEquiv`,
    `hyperelasticStoredEnergy`, `hasFDerivAt_hyperelasticStoredEnergy`, and
    `strictConvexOn_hyperelasticStoredEnergy`.
  - Section 3 Assumption A1 (line 310), Section 4.1 `\label{def:A-L}` (lines 364–368), and
    Sections 5.2–5.3 (lines 488, 630, 677, 689): `clampedHyperelasticStress`,
    `minEig_mul_norm_sq_le_inner_clampedHyperelasticStress`,
    `lipschitzWith_clampedHyperelasticStress`, `tendsto_constitutiveStrain_beta_zero`,
    `tendsto_hyperelasticStress_beta_zero`, `norm_sqrtOp_constitutiveStrain_lt_of_beta_lt`,
    `half_inner_constitutiveStrain_lt_of_beta_lt`,
    `norm_complianceSqrtOp_hyperelasticStress_lt_of_beta_lt`, and
    `hyperelasticStoredEnergy_lt_of_beta_lt`.

## Formalization Notes

Formalization notes on `arXiv:2508.07175v1`:
- Section 2.1 (lines 257–260) writes $\sup_{\boldsymbol{\sigma} \in \mathrm{Sym}}
  \|\mathcal{F}(\boldsymbol{\sigma})\| \le 1/\beta$; for a general compliance operator
  $\mathbb{K} = \mathbb{E}^{-1}$, the energy-norm bound is
  $\|\mathbb{E}^{1/2}[\mathcal{F}(\boldsymbol{\sigma})]\| < 1/\beta$
  (`norm_sqrtOp_constitutiveStrain_lt`), while the Frobenius-norm supremum is
  $\|\mathbb{K}^{1/2}\|/\beta = (\beta\sqrt{\lambda_{\min}(\mathbb{E})})^{-1}$
  (`sSup_range_norm_constitutiveStrain`).
- Section 2.1 (line 274) asserts that for every $\boldsymbol{\Pi} \in
  \mathrm{Sym}(\mathbb{R}^{2\times 2})$ and every $\mathbf{v} \ne \mathbf{0}$,
  $|\mathbf{v}\cdot\mathcal{F}(\boldsymbol{\Pi})\mathbf{v}| \ge \widehat{c}_2 \|\mathbf{v}\|^2$
  with $\widehat{c}_2 > 0$; this fails at $\boldsymbol{\Pi} = \mathbf{0}$ and on pure-shear
  tensors (`not_forall_pointwise_quad_coercivity_constitutiveStrain`), whereas $\mathcal{F}$
  satisfies $L^1$-type tensor coercivity (`linear_growth_le_inner_constitutiveStrain`).
- Section 2.1 (line 261) states unconditionally that $\mathcal{F}(\boldsymbol{\sigma})$ converges
  to linearized elasticity as $\alpha \to \infty$; `tendsto_constitutiveStrain_alpha_atTop` proves
  that for $\beta > 0$ the limit is $(\max(1, \beta \|\mathbb{K}^{1/2}[\boldsymbol{\sigma}]\|))^{-1}
  \mathbb{K}[\boldsymbol{\sigma}]$.
- Section 2.1 Remark 1 (line 280) restricts invertibility to "sufficiently small values of
  $\beta$"; `constitutiveStrainEquiv` proves that $\mathcal{F}$ is a global bijection from
  $\mathrm{Sym}(\mathbb{R}^{d\times d})$ onto
  $\{\boldsymbol{\epsilon} \mid \beta \|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}]\| < 1\}$ for all
  $\alpha > 0$ and $\beta > 0$.
-/

public section

open Filter Set
open scoped InnerProductSpace Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2508_07175

section SpectralBounds

variable {d : ℕ} (EOp : SymmTensor d →ₗ[ℝ] SymmTensor d) (hPD : IsSymmPosDefOp EOp)

/-- Pointwise norm bound `‖𝔼^{1/2} ε‖ ≤ √(maxEig EOp hPD) * ‖ε‖`. -/
theorem norm_sqrtOp_le (ε : SymmTensor d) :
    ‖sqrtOp EOp hPD ε‖ ≤ Real.sqrt (maxEig EOp hPD) * ‖ε‖ := by
  have hmax_pos : 0 < maxEig EOp hPD := maxEig_pos EOp hPD
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hmax_pos.le, norm_sq_sqrtOp]
  exact inner_le_maxEig_mul_norm_sq EOp hPD ε

/-- Pointwise lower norm bound `√(minEig EOp hPD) * ‖ε‖ ≤ ‖𝔼^{1/2} ε‖`. -/
theorem sqrt_minEig_mul_norm_le_norm_sqrtOp (ε : SymmTensor d) :
    Real.sqrt (minEig EOp hPD) * ‖ε‖ ≤ ‖sqrtOp EOp hPD ε‖ := by
  have hmin_pos : 0 < minEig EOp hPD := minEig_pos EOp hPD
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt hmin_pos.le, norm_sq_sqrtOp]
  exact minEig_mul_norm_sq_le_inner EOp hPD ε

/-- Pointwise norm bound `‖𝔼 ε‖ ≤ maxEig EOp hPD * ‖ε‖`. -/
theorem norm_EOp_le (ε : SymmTensor d) :
    ‖EOp ε‖ ≤ maxEig EOp hPD * ‖ε‖ := by
  have hmax_pos : 0 < maxEig EOp hPD := maxEig_pos EOp hPD
  rw [← sqrtOp_sqrtOp_apply EOp hPD ε]
  calc ‖sqrtOp EOp hPD (sqrtOp EOp hPD ε)‖
      ≤ Real.sqrt (maxEig EOp hPD) * ‖sqrtOp EOp hPD ε‖ := norm_sqrtOp_le EOp hPD _
    _ ≤ Real.sqrt (maxEig EOp hPD) * (Real.sqrt (maxEig EOp hPD) * ‖ε‖) :=
        mul_le_mul_of_nonneg_left (norm_sqrtOp_le EOp hPD ε) (by positivity)
    _ = maxEig EOp hPD * ‖ε‖ := by
        rw [← mul_assoc, Real.mul_self_sqrt hmax_pos.le]

end SpectralBounds

/-! ### Fourth-order orthotropic strain-limiting and hyperelastic constitutive laws -/

section ConstitutiveDefinitions

variable {d : ℕ} (EOp : SymmTensor d →ₗ[ℝ] SymmTensor d) (hPD : IsSymmPosDefOp EOp)

/-- Fourth-order orthotropic strain-limiting constitutive response
`ℱ(σ) = 𝕂[σ] / (1 + β^α ‖𝕂^{1/2}[σ]‖^α)^(1/α) = 𝕂^{1/2}[radialStrainMap α β (𝕂^{1/2}[σ])]`. -/
noncomputable def constitutiveStrain (α β : ℝ) (σ : SymmTensor d) : SymmTensor d :=
  complianceSqrtOp EOp hPD (radialStrainMap α β (complianceSqrtOp EOp hPD σ))

theorem constitutiveStrain_def (α β : ℝ) (σ : SymmTensor d) :
    constitutiveStrain EOp hPD α β σ =
      complianceSqrtOp EOp hPD (radialStrainMap α β (complianceSqrtOp EOp hPD σ)) := by rfl

/-- Explicit scalar-weight representation
`ℱ(σ) = strainWeight α β ‖𝕂^{1/2}[σ]‖ • 𝕂[σ]`. -/
theorem constitutiveStrain_eq_smul_complianceOp (α β : ℝ) (σ : SymmTensor d) :
    constitutiveStrain EOp hPD α β σ =
      strainWeight α β ‖complianceSqrtOp EOp hPD σ‖ • complianceOp EOp hPD σ := by
  rw [constitutiveStrain_def, radialStrainMap_def, map_smul,
    complianceSqrtOp_complianceSqrtOp_apply]

@[simp, grind =] theorem constitutiveStrain_zero_beta (α : ℝ) (σ : SymmTensor d) :
    constitutiveStrain EOp hPD α 0 σ = complianceOp EOp hPD σ := by
  simp [constitutiveStrain_def]

@[simp, grind =] theorem constitutiveStrain_zero_right (α β : ℝ) :
    constitutiveStrain EOp hPD α β 0 = 0 := by
  simp [constitutiveStrain_def]

@[simp, grind =] theorem constitutiveStrain_neg (α β : ℝ) (σ : SymmTensor d) :
    constitutiveStrain EOp hPD α β (-σ) = -constitutiveStrain EOp hPD α β σ := by
  simp [constitutiveStrain_def]

/-- Inverted fourth-order orthotropic hyperelastic stress response
`σ(ε) = (1 - (β ‖𝔼^{1/2}[ε]‖)^α)^(-1/α) 𝔼[ε] = 𝔼^{1/2}[radialStressMap α β (𝔼^{1/2}[ε])]`. -/
noncomputable def hyperelasticStress (α β : ℝ) (ε : SymmTensor d) : SymmTensor d :=
  sqrtOp EOp hPD (radialStressMap α β (sqrtOp EOp hPD ε))

theorem hyperelasticStress_def (α β : ℝ) (ε : SymmTensor d) :
    hyperelasticStress EOp hPD α β ε =
      sqrtOp EOp hPD (radialStressMap α β (sqrtOp EOp hPD ε)) := by rfl

/-- Explicit secant-weight representation
`σ(ε) = hyperelasticSecant α β ‖𝔼^{1/2}[ε]‖ • 𝔼[ε]`. -/
theorem hyperelasticStress_eq_smul_EOp (α β : ℝ) (ε : SymmTensor d) :
    hyperelasticStress EOp hPD α β ε =
      hyperelasticSecant α β ‖sqrtOp EOp hPD ε‖ • EOp ε := by
  rw [hyperelasticStress_def, radialStressMap_def, map_smul, sqrtOp_sqrtOp_apply]

@[simp, grind =] theorem hyperelasticStress_zero_beta (α : ℝ) (ε : SymmTensor d) :
    hyperelasticStress EOp hPD α 0 ε = EOp ε := by
  simp [hyperelasticStress_def]

@[simp, grind =] theorem hyperelasticStress_zero_right (α β : ℝ) :
    hyperelasticStress EOp hPD α β 0 = 0 := by
  simp [hyperelasticStress_def]

@[simp, grind =] theorem hyperelasticStress_neg (α β : ℝ) (ε : SymmTensor d) :
    hyperelasticStress EOp hPD α β (-ε) = -hyperelasticStress EOp hPD α β ε := by
  simp [hyperelasticStress_def]

/-- Globally well-posed $\delta$-clamped orthotropic hyperelastic stress law
`σ_δ(ε) = 𝔼^{1/2}[clampedStressMap α β δ (𝔼^{1/2}[ε])]`. -/
noncomputable def clampedHyperelasticStress (α β δ : ℝ) (ε : SymmTensor d) : SymmTensor d :=
  sqrtOp EOp hPD (clampedStressMap α β δ (sqrtOp EOp hPD ε))

theorem clampedHyperelasticStress_def (α β δ : ℝ) (ε : SymmTensor d) :
    clampedHyperelasticStress EOp hPD α β δ ε =
      sqrtOp EOp hPD (clampedStressMap α β δ (sqrtOp EOp hPD ε)) := by rfl

/-- Explicit clamped-secant representation
`σ_δ(ε) = clampedSecant α β δ ‖𝔼^{1/2}[ε]‖ • 𝔼[ε]`. -/
theorem clampedHyperelasticStress_eq_smul_EOp (α β δ : ℝ) (ε : SymmTensor d) :
    clampedHyperelasticStress EOp hPD α β δ ε =
      clampedSecant α β δ ‖sqrtOp EOp hPD ε‖ • EOp ε := by
  rw [clampedHyperelasticStress_def, clampedStressMap_def, map_smul, sqrtOp_sqrtOp_apply]

@[simp, grind =] theorem clampedHyperelasticStress_zero_beta (α δ : ℝ) (ε : SymmTensor d) :
    clampedHyperelasticStress EOp hPD α 0 δ ε = EOp ε := by
  simp [clampedHyperelasticStress_def]

@[simp, grind =] theorem clampedHyperelasticStress_zero_right (α β δ : ℝ) :
    clampedHyperelasticStress EOp hPD α β δ 0 = 0 := by
  simp [clampedHyperelasticStress_def]

@[simp, grind =] theorem clampedHyperelasticStress_neg (α β δ : ℝ) (ε : SymmTensor d) :
    clampedHyperelasticStress EOp hPD α β δ (-ε) = -clampedHyperelasticStress EOp hPD α β δ ε := by
  simp [clampedHyperelasticStress_def]

/-- Hyperelastic stored-energy potential `𝒲(ε) = radialStoredEnergy α β (𝔼^{1/2}[ε])`. -/
noncomputable def hyperelasticStoredEnergy (α β : ℝ) (ε : SymmTensor d) : ℝ :=
  radialStoredEnergy α β (sqrtOp EOp hPD ε)

theorem hyperelasticStoredEnergy_def (α β : ℝ) (ε : SymmTensor d) :
    hyperelasticStoredEnergy EOp hPD α β ε =
      radialStoredEnergy α β (sqrtOp EOp hPD ε) := by rfl

@[simp, grind =] theorem hyperelasticStoredEnergy_zero_right (α β : ℝ) :
    hyperelasticStoredEnergy EOp hPD α β 0 = 0 := by
  simp [hyperelasticStoredEnergy_def]

@[simp, grind =] theorem hyperelasticStoredEnergy_neg (α β : ℝ) (ε : SymmTensor d) :
    hyperelasticStoredEnergy EOp hPD α β (-ε) = hyperelasticStoredEnergy EOp hPD α β ε := by
  simp [hyperelasticStoredEnergy_def]

/-- At $\beta = 0$, `hyperelasticStoredEnergy` reduces to the linear elastic strain energy
`(1 / 2) * ⟨𝔼 ε, ε⟩`. -/
@[simp, grind =] theorem hyperelasticStoredEnergy_zero_beta (α : ℝ) (ε : SymmTensor d) :
    hyperelasticStoredEnergy EOp hPD α 0 ε = (1 / 2 : ℝ) * ⟪EOp ε, ε⟫_ℝ := by
  rw [hyperelasticStoredEnergy_def, radialStoredEnergy_zero_beta, norm_sq_sqrtOp]

end ConstitutiveDefinitions

/-! ### Exact inversion equivalence and uniform strain bounds -/

section InversionAndBounds

variable {d : ℕ} (EOp : SymmTensor d →ₗ[ℝ] SymmTensor d) (hPD : IsSymmPosDefOp EOp)

/-- Left-inversion `hyperelasticStress EOp hPD α β (constitutiveStrain EOp hPD α β σ) = σ`
on all of `SymmTensor d`. -/
theorem hyperelasticStress_constitutiveStrain {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (σ : SymmTensor d) :
    hyperelasticStress EOp hPD α β (constitutiveStrain EOp hPD α β σ) = σ := by
  rw [hyperelasticStress_def, constitutiveStrain_def, sqrtOp_complianceSqrtOp_apply,
    radialStressMap_radialStrainMap hα hβ, sqrtOp_complianceSqrtOp_apply]

/-- Right-inversion `constitutiveStrain EOp hPD α β (hyperelasticStress EOp hPD α β ε) = ε`
whenever $\beta \|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}]\| < 1$. -/
theorem constitutiveStrain_hyperelasticStress {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {ε : SymmTensor d} (hε : β * ‖sqrtOp EOp hPD ε‖ < 1) :
    constitutiveStrain EOp hPD α β (hyperelasticStress EOp hPD α β ε) = ε := by
  rw [constitutiveStrain_def, hyperelasticStress_def, complianceSqrtOp_sqrtOp_apply,
    radialStrainMap_radialStressMap hα hβ hε, complianceSqrtOp_sqrtOp_apply]

/-- Global bijection `SymmTensor d ≃ {ε : SymmTensor d // β * ‖sqrtOp EOp hPD ε‖ < 1}` between
symmetric stress tensors and sub-limiting symmetric strain tensors for $\alpha > 0, \beta > 0$. -/
noncomputable def constitutiveStrainEquiv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    SymmTensor d ≃ {ε : SymmTensor d // β * ‖sqrtOp EOp hPD ε‖ < 1} where
  toFun σ := ⟨constitutiveStrain EOp hPD α β σ, by
    rw [constitutiveStrain_def, sqrtOp_complianceSqrtOp_apply, ← lt_div_iff₀' hβ]
    exact norm_radialStrainMap_lt hα hβ _⟩
  invFun ε := hyperelasticStress EOp hPD α β ε.1
  left_inv σ := hyperelasticStress_constitutiveStrain EOp hPD hα hβ.le σ
  right_inv ε := Subtype.ext (constitutiveStrain_hyperelasticStress EOp hPD hα hβ.le ε.2)

@[simp, grind =] theorem coe_constitutiveStrainEquiv_apply {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (σ : SymmTensor d) :
    (constitutiveStrainEquiv EOp hPD hα hβ σ : SymmTensor d) =
      constitutiveStrain EOp hPD α β σ := by rfl

@[simp, grind =] theorem constitutiveStrainEquiv_symm_apply {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ε : {ε : SymmTensor d // β * ‖sqrtOp EOp hPD ε‖ < 1}) :
    (constitutiveStrainEquiv EOp hPD hα hβ).symm ε = hyperelasticStress EOp hPD α β ε.1 := by rfl

/-- Uniform energy-norm strain limit `‖𝔼^{1/2}[ℱ(σ)]‖ < 1 / β` for $\alpha > 0, \beta > 0$. -/
theorem norm_sqrtOp_constitutiveStrain_lt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (σ : SymmTensor d) :
    ‖sqrtOp EOp hPD (constitutiveStrain EOp hPD α β σ)‖ < 1 / β := by
  rw [constitutiveStrain_def, sqrtOp_complianceSqrtOp_apply]
  exact norm_radialStrainMap_lt hα hβ _

/-- Uniform Frobenius-norm strain limit `‖ℱ(σ)‖ < (√(minEig EOp hPD))⁻¹ / β` for
$\alpha > 0, \beta > 0$. -/
theorem norm_constitutiveStrain_lt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (σ : SymmTensor d) :
    ‖constitutiveStrain EOp hPD α β σ‖ < (Real.sqrt (minEig EOp hPD))⁻¹ / β := by
  have hmin_pos : 0 < minEig EOp hPD := minEig_pos EOp hPD
  rw [constitutiveStrain_def]
  calc ‖complianceSqrtOp EOp hPD (radialStrainMap α β (complianceSqrtOp EOp hPD σ))‖
      ≤ (Real.sqrt (minEig EOp hPD))⁻¹ *
          ‖radialStrainMap α β (complianceSqrtOp EOp hPD σ)‖ :=
        norm_complianceSqrtOp_le EOp hPD _
    _ < (Real.sqrt (minEig EOp hPD))⁻¹ * (1 / β) :=
        mul_lt_mul_of_pos_left (norm_radialStrainMap_lt hα hβ _) (by positivity)
    _ = (Real.sqrt (minEig EOp hPD))⁻¹ / β := mul_one_div _ _

/-- Uniform operator-norm strain bound `‖ℱ(σ)‖ ≤ ‖𝕂^{1/2}‖ / β` for $\alpha > 0, \beta > 0$. -/
theorem norm_constitutiveStrain_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (σ : SymmTensor d) :
    ‖constitutiveStrain EOp hPD α β σ‖ ≤ ‖complianceSqrtOp EOp hPD‖ / β := by
  rw [constitutiveStrain_def, div_eq_mul_one_div]
  exact ((complianceSqrtOp EOp hPD).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_radialStrainMap_lt hα hβ _).le (norm_nonneg _))

/-- Exact supremum `sSup (range fun σ ↦ ‖constitutiveStrain EOp hPD α β σ‖) = ‖𝕂^{1/2}‖ / β`
for $0 < d, \alpha > 0, \beta > 0$. -/
theorem sSup_range_norm_constitutiveStrain (hd : 0 < d) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    sSup (range fun σ : SymmTensor d ↦ ‖constitutiveStrain EOp hPD α β σ‖) =
      ‖complianceSqrtOp EOp hPD‖ / β := by
  have hmin_pos : 0 < minEig EOp hPD := minEig_pos EOp hPD
  have hop := opNorm_complianceSqrtOp EOp hPD hd
  have hub : ∀ y ∈ range fun σ : SymmTensor d ↦ ‖constitutiveStrain EOp hPD α β σ‖,
      y ≤ ‖complianceSqrtOp EOp hPD‖ / β := by
    rintro _ ⟨σ, rfl⟩; exact norm_constitutiveStrain_le EOp hPD hα hβ σ
  have hbdd : BddAbove (range fun σ : SymmTensor d ↦ ‖constitutiveStrain EOp hPD α β σ‖) :=
    ⟨_, hub⟩
  refine le_antisymm (csSup_le (range_nonempty _) hub) ?_
  rw [hop]
  obtain ⟨e, he_norm, he_eig⟩ := exists_unit_eigenvector_minEig EOp hPD hd
  rw [← not_lt]
  intro hlt
  let L : ℝ := sSup (range fun σ : SymmTensor d ↦ ‖constitutiveStrain EOp hPD α β σ‖)
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hsup_radial :
      L * Real.sqrt (minEig EOp hPD) < sSup (range fun x : ℝ ↦ ‖radialStrainMap α β x‖) := by
    rw [sSup_range_norm_radialStrainMap hα hβ]
    have h1 : L * Real.sqrt (minEig EOp hPD) <
        ((Real.sqrt (minEig EOp hPD))⁻¹ / β) * Real.sqrt (minEig EOp hPD) :=
      mul_lt_mul_of_pos_right hlt (Real.sqrt_pos.mpr hmin_pos)
    have h2 : ((Real.sqrt (minEig EOp hPD))⁻¹ / β) * Real.sqrt (minEig EOp hPD) = 1 / β := by
      field_simp [(Real.sqrt_pos.mpr hmin_pos).ne', hβ.ne']
    rwa [h2] at h1
  obtain ⟨_, ⟨r_raw, rfl⟩, hr_gt⟩ := exists_lt_of_lt_csSup (range_nonempty _) hsup_radial
  dsimp only at hr_gt
  let r : ℝ := |r_raw|
  have hr_eq : ‖radialStrainMap α β r‖ = ‖radialStrainMap α β r_raw‖ := by
    rw [norm_radialStrainMap hα hβ.le, norm_radialStrainMap hα hβ.le]
    simp [r]
  rw [← hr_eq] at hr_gt
  have hr_nn : 0 ≤ r := abs_nonneg r_raw
  have hKe : complianceOp EOp hPD e = (minEig EOp hPD)⁻¹ • e := by
    have h1 := congrArg (complianceOp EOp hPD) he_eig
    rw [complianceOp_apply_self, map_smul] at h1
    have h2 := congrArg ((minEig EOp hPD)⁻¹ • ·) h1
    simpa [smul_smul, inv_mul_cancel₀ hmin_pos.ne'] using h2.symm
  have hnorm_Khalf_e : ‖complianceSqrtOp EOp hPD e‖ = (Real.sqrt (minEig EOp hPD))⁻¹ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_complianceSqrtOp, hKe, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm,
      inv_pow, Real.sq_sqrt hmin_pos.le]; ring
  let t : ℝ := r * Real.sqrt (minEig EOp hPD)
  have ht_nn : 0 ≤ t := mul_nonneg hr_nn (Real.sqrt_nonneg _)
  have hnorm_Khalf_te : ‖complianceSqrtOp EOp hPD (t • e)‖ = r := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht_nn, hnorm_Khalf_e]
    dsimp only [t]
    rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hmin_pos).ne', mul_one]
  have hFte : constitutiveStrain EOp hPD α β (t • e) =
      (strainWeight α β r * (t * (minEig EOp hPD)⁻¹)) • e := by
    rw [constitutiveStrain_eq_smul_complianceOp, hnorm_Khalf_te, map_smul, hKe,
      smul_smul, smul_smul, mul_assoc]
  have hnorm_Fte : ‖constitutiveStrain EOp hPD α β (t • e)‖ =
      ‖radialStrainMap α β r‖ * (Real.sqrt (minEig EOp hPD))⁻¹ := by
    rw [hFte, norm_smul, he_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (strainWeight_nonneg hα hβ.le r)
        (mul_nonneg ht_nn (inv_nonneg.mpr hmin_pos.le))),
      radialStrainMap_def, norm_smul, Real.norm_of_nonneg hr_nn,
      Real.norm_of_nonneg (strainWeight_nonneg hα hβ.le r)]
    dsimp only [t]
    have hsq : minEig EOp hPD = Real.sqrt (minEig EOp hPD) * Real.sqrt (minEig EOp hPD) :=
      (Real.mul_self_sqrt hmin_pos.le).symm
    rw [hsq]
    field_simp [(Real.sqrt_pos.mpr hmin_pos).ne']
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hle_L : ‖constitutiveStrain EOp hPD α β (t • e)‖ ≤ L := le_csSup hbdd ⟨t • e, rfl⟩
  rw [hnorm_Fte] at hle_L
  have hgood : ‖radialStrainMap α β r‖ ≤ L * Real.sqrt (minEig EOp hPD) := by
    have := mul_le_mul_of_nonneg_right hle_L (Real.sqrt_nonneg (minEig EOp hPD))
    rwa [mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hmin_pos).ne', mul_one] at this
  linarith

end InversionAndBounds

/-! ### Monotonicity, Lipschitz continuity, coercivity, and pointwise counterexample -/

section MonotonicityLipschitzCoercivity

variable {d : ℕ} (EOp : SymmTensor d →ₗ[ℝ] SymmTensor d) (hPD : IsSymmPosDefOp EOp)

/-- Pairing identity for `constitutiveStrain` via the compliance square root `𝕂^{1/2}`. -/
theorem inner_constitutiveStrain_sub_eq {α β : ℝ} (σ₁ σ₂ : SymmTensor d) :
    ⟪constitutiveStrain EOp hPD α β σ₁ - constitutiveStrain EOp hPD α β σ₂, σ₁ - σ₂⟫_ℝ =
      ⟪radialStrainMap α β (complianceSqrtOp EOp hPD σ₁) -
        radialStrainMap α β (complianceSqrtOp EOp hPD σ₂),
        complianceSqrtOp EOp hPD σ₁ - complianceSqrtOp EOp hPD σ₂⟫_ℝ := by
  rw [constitutiveStrain_def, constitutiveStrain_def, ← map_sub, inner_complianceSqrtOp_left,
    map_sub]

/-- Strict monotonicity `0 < ⟪ℱ(σ₁) - ℱ(σ₂), σ₁ - σ₂⟫` for distinct
$\boldsymbol{\sigma}_1 \ne \boldsymbol{\sigma}_2$. -/
theorem inner_constitutiveStrain_sub_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {σ₁ σ₂ : SymmTensor d} (hne : σ₁ ≠ σ₂) :
    0 < ⟪constitutiveStrain EOp hPD α β σ₁ - constitutiveStrain EOp hPD α β σ₂, σ₁ - σ₂⟫_ℝ := by
  rw [inner_constitutiveStrain_sub_eq]
  refine inner_radialStrainMap_sub_pos hα hβ fun heq ↦ hne ?_
  have h1 := congrArg (sqrtOp EOp hPD) heq
  simpa using h1

/-- Global Lipschitz continuity `‖ℱ(σ₁) - ℱ(σ₂)‖ ≤ (minEig EOp hPD)⁻¹ * ‖σ₁ - σ₂‖`. -/
theorem norm_constitutiveStrain_sub_le {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (σ₁ σ₂ : SymmTensor d) :
    ‖constitutiveStrain EOp hPD α β σ₁ - constitutiveStrain EOp hPD α β σ₂‖ ≤
      (minEig EOp hPD)⁻¹ * ‖σ₁ - σ₂‖ := by
  have hmin_pos : 0 < minEig EOp hPD := minEig_pos EOp hPD
  rw [constitutiveStrain_def, constitutiveStrain_def, ← map_sub]
  calc ‖complianceSqrtOp EOp hPD (radialStrainMap α β (complianceSqrtOp EOp hPD σ₁) -
          radialStrainMap α β (complianceSqrtOp EOp hPD σ₂))‖
      ≤ (Real.sqrt (minEig EOp hPD))⁻¹ *
          ‖radialStrainMap α β (complianceSqrtOp EOp hPD σ₁) -
            radialStrainMap α β (complianceSqrtOp EOp hPD σ₂)‖ :=
        norm_complianceSqrtOp_le EOp hPD _
    _ ≤ (Real.sqrt (minEig EOp hPD))⁻¹ *
          ‖complianceSqrtOp EOp hPD σ₁ - complianceSqrtOp EOp hPD σ₂‖ :=
        mul_le_mul_of_nonneg_left (norm_radialStrainMap_sub_le hα hβ _ _) (by positivity)
    _ = (Real.sqrt (minEig EOp hPD))⁻¹ *
          ‖complianceSqrtOp EOp hPD (σ₁ - σ₂)‖ := by rw [map_sub]
    _ ≤ (Real.sqrt (minEig EOp hPD))⁻¹ *
          ((Real.sqrt (minEig EOp hPD))⁻¹ * ‖σ₁ - σ₂‖) :=
        mul_le_mul_of_nonneg_left (norm_complianceSqrtOp_le EOp hPD _) (by positivity)
    _ = (minEig EOp hPD)⁻¹ * ‖σ₁ - σ₂‖ := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hmin_pos.le]

/-- Quadratic monotonicity upper bound
`⟪ℱ(σ₁) - ℱ(σ₂), σ₁ - σ₂⟫ ≤ (minEig EOp hPD)⁻¹ * ‖σ₁ - σ₂‖ ^ 2`. -/
theorem inner_constitutiveStrain_sub_le_norm_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (σ₁ σ₂ : SymmTensor d) :
    ⟪constitutiveStrain EOp hPD α β σ₁ - constitutiveStrain EOp hPD α β σ₂, σ₁ - σ₂⟫_ℝ ≤
      (minEig EOp hPD)⁻¹ * ‖σ₁ - σ₂‖ ^ 2 := by
  calc ⟪constitutiveStrain EOp hPD α β σ₁ - constitutiveStrain EOp hPD α β σ₂, σ₁ - σ₂⟫_ℝ
      ≤ ‖constitutiveStrain EOp hPD α β σ₁ - constitutiveStrain EOp hPD α β σ₂‖ * ‖σ₁ - σ₂‖ :=
        real_inner_le_norm _ _
    _ ≤ ((minEig EOp hPD)⁻¹ * ‖σ₁ - σ₂‖) * ‖σ₁ - σ₂‖ :=
        mul_le_mul_of_nonneg_right (norm_constitutiveStrain_sub_le EOp hPD hα hβ σ₁ σ₂)
          (norm_nonneg _)
    _ = (minEig EOp hPD)⁻¹ * ‖σ₁ - σ₂‖ ^ 2 := by ring

/-- $L^1$-type tensor coercivity lower bound for `constitutiveStrain`:
`strainWeight α β R * (maxEig EOp hPD)⁻¹ * ‖σ‖ ^ 2 ≤ ⟪ℱ(σ), σ⟫` whenever `‖𝕂^{1/2}[σ]‖ ≤ R`. -/
theorem linear_growth_le_inner_constitutiveStrain {α β R : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {σ : SymmTensor d} (hR : ‖complianceSqrtOp EOp hPD σ‖ ≤ R) :
    strainWeight α β R * (maxEig EOp hPD)⁻¹ * ‖σ‖ ^ 2 ≤
      ⟪constitutiveStrain EOp hPD α β σ, σ⟫_ℝ := by
  have hmax_pos : 0 < maxEig EOp hPD := maxEig_pos EOp hPD
  have hw_nn : 0 ≤ strainWeight α β R := strainWeight_nonneg hα hβ R
  have hinner : ⟪constitutiveStrain EOp hPD α β σ, σ⟫_ℝ =
      ⟪radialStrainMap α β (complianceSqrtOp EOp hPD σ), complianceSqrtOp EOp hPD σ⟫_ℝ := by
    simpa using inner_constitutiveStrain_sub_eq EOp hPD σ 0
  have hrad := strainWeight_mul_norm_sq_le_inner_radialStrainMap hα hβ hR
  have hnorm_sq : (maxEig EOp hPD)⁻¹ * ‖σ‖ ^ 2 ≤ ‖complianceSqrtOp EOp hPD σ‖ ^ 2 := by
    have h1 := inner_le_maxEig_mul_norm_sq EOp hPD (complianceSqrtOp EOp hPD σ)
    have h2 : ⟪EOp (complianceSqrtOp EOp hPD σ), complianceSqrtOp EOp hPD σ⟫_ℝ = ‖σ‖ ^ 2 := by
      rw [← sqrtOp_sqrtOp_apply EOp hPD (complianceSqrtOp EOp hPD σ), inner_sqrtOp_left,
        sqrtOp_complianceSqrtOp_apply, real_inner_self_eq_norm_sq]
    rw [h2] at h1
    exact (inv_mul_le_iff₀ hmax_pos).mpr h1
  rw [hinner]
  calc strainWeight α β R * (maxEig EOp hPD)⁻¹ * ‖σ‖ ^ 2
      = strainWeight α β R * ((maxEig EOp hPD)⁻¹ * ‖σ‖ ^ 2) := by ring
    _ ≤ strainWeight α β R * ‖complianceSqrtOp EOp hPD σ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm_sq hw_nn
    _ ≤ ⟪radialStrainMap α β (complianceSqrtOp EOp hPD σ), complianceSqrtOp EOp hPD σ⟫_ℝ := hrad

/-- Counterexample to the literal pointwise quadratic coercivity claim
`∀ T ∈ Sym(ℝ^{2×2}), ∀ v ≠ 0, c₂ ‖v‖² ≤ |v · ℱ(T) v|` with `c₂ > 0`:
at `T = 0` (and also at nonzero pure-shear tensors), the quadratic form vanishes identically. -/
theorem not_forall_pointwise_quad_coercivity_constitutiveStrain
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp) (α β : ℝ) :
    ¬ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (T : SymmTensor 2) (v : EuclideanSpace ℝ (Fin 2)),
      v ≠ 0 →
      c₂ * ‖v‖ ^ 2 ≤
        |inner ℝ v (Matrix.toEuclideanLin
          ((constitutiveStrain EOp hPD α β T : SymmTensor 2) : Matrix (Fin 2) (Fin 2) ℝ) v)| := by
  rintro ⟨c₂, hc₂, h⟩
  have hv : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp at this
  have hzero := h 0 (EuclideanSpace.single 0 1) hv
  simp at hzero
  linarith

end MonotonicityLipschitzCoercivity

/-! ### Strong monotonicity, $\delta$-clamped regularization, and hyperelastic potential -/

section HyperelasticProperties

variable {d : ℕ} (EOp : SymmTensor d →ₗ[ℝ] SymmTensor d) (hPD : IsSymmPosDefOp EOp)

private lemma one_sub_one_sub_rpow_pos_aux {α δ : ℝ} (hα : 0 < α) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    0 < 1 - (1 - δ) ^ α := by
  have hpow : (1 - δ) ^ α < 1 := Real.rpow_lt_one (by linarith) (by linarith) hα
  linarith

private lemma sub_rpow_pos_of_mul_lt_one_aux {α β s : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hs : 0 ≤ s) (hbs : β * s < 1) :
    0 < 1 - (β * s) ^ α := by
  have hpow : (β * s) ^ α < 1 := Real.rpow_lt_one (mul_nonneg hβ hs) hbs hα
  linarith

/-- Strong monotonicity `minEig EOp hPD * ‖ε₁ - ε₂‖² ≤ ⟨σ(ε₁) - σ(ε₂), ε₁ - ε₂⟩` of
`hyperelasticStress` on the sub-limiting strain ball `{ε | β * ‖𝔼^{1/2}[ε]‖ < 1}`. -/
theorem minEig_mul_norm_sq_le_inner_hyperelasticStress {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {ε₁ ε₂ : SymmTensor d} (hε₁ : β * ‖sqrtOp EOp hPD ε₁‖ < 1)
    (hε₂ : β * ‖sqrtOp EOp hPD ε₂‖ < 1) :
    minEig EOp hPD * ‖ε₁ - ε₂‖ ^ 2 ≤
      ⟪hyperelasticStress EOp hPD α β ε₁ - hyperelasticStress EOp hPD α β ε₂, ε₁ - ε₂⟫_ℝ := by
  have h1 : ⟪hyperelasticStress EOp hPD α β ε₁ - hyperelasticStress EOp hPD α β ε₂, ε₁ - ε₂⟫_ℝ =
      ⟪radialStressMap α β (sqrtOp EOp hPD ε₁) - radialStressMap α β (sqrtOp EOp hPD ε₂),
        sqrtOp EOp hPD (ε₁ - ε₂)⟫_ℝ := by
    rw [hyperelasticStress_def, hyperelasticStress_def, ← map_sub, inner_sqrtOp_left]
  rw [h1, map_sub]
  calc minEig EOp hPD * ‖ε₁ - ε₂‖ ^ 2
      ≤ ⟪EOp (ε₁ - ε₂), ε₁ - ε₂⟫_ℝ := minEig_mul_norm_sq_le_inner EOp hPD (ε₁ - ε₂)
    _ = ‖sqrtOp EOp hPD (ε₁ - ε₂)‖ ^ 2 := (norm_sq_sqrtOp EOp hPD (ε₁ - ε₂)).symm
    _ = ‖sqrtOp EOp hPD ε₁ - sqrtOp EOp hPD ε₂‖ ^ 2 := by rw [map_sub]
    _ ≤ ⟪radialStressMap α β (sqrtOp EOp hPD ε₁) - radialStressMap α β (sqrtOp EOp hPD ε₂),
          sqrtOp EOp hPD ε₁ - sqrtOp EOp hPD ε₂⟫_ℝ :=
        norm_sub_sq_le_inner_radialStressMap hα hβ hε₁ hε₂

/-- Sub-limiting agreement
`clampedHyperelasticStress EOp hPD α β δ ε = hyperelasticStress EOp hPD α β ε`
whenever $\beta \|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}]\| \le 1 - \delta$. -/
theorem clampedHyperelasticStress_eq_hyperelasticStress (α : ℝ) {β δ : ℝ} (hβ : 0 ≤ β)
    {ε : SymmTensor d} (hε : β * ‖sqrtOp EOp hPD ε‖ ≤ 1 - δ) :
    clampedHyperelasticStress EOp hPD α β δ ε = hyperelasticStress EOp hPD α β ε := by
  rw [clampedHyperelasticStress_def, hyperelasticStress_def,
    clampedStressMap_eq_radialStressMap α hβ hε]

/-- Global strong monotonicity `minEig EOp hPD * ‖ε₁ - ε₂‖² ≤ ⟨σ_δ(ε₁) - σ_δ(ε₂), ε₁ - ε₂⟩` of
`clampedHyperelasticStress` on all of `SymmTensor d`. -/
theorem minEig_mul_norm_sq_le_inner_clampedHyperelasticStress {α β δ : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (ε₁ ε₂ : SymmTensor d) :
    minEig EOp hPD * ‖ε₁ - ε₂‖ ^ 2 ≤
      ⟪clampedHyperelasticStress EOp hPD α β δ ε₁ -
        clampedHyperelasticStress EOp hPD α β δ ε₂, ε₁ - ε₂⟫_ℝ := by
  have h1 : ⟪clampedHyperelasticStress EOp hPD α β δ ε₁ -
      clampedHyperelasticStress EOp hPD α β δ ε₂, ε₁ - ε₂⟫_ℝ =
      ⟪clampedStressMap α β δ (sqrtOp EOp hPD ε₁) -
        clampedStressMap α β δ (sqrtOp EOp hPD ε₂),
        sqrtOp EOp hPD (ε₁ - ε₂)⟫_ℝ := by
    rw [clampedHyperelasticStress_def, clampedHyperelasticStress_def, ← map_sub,
      inner_sqrtOp_left]
  rw [h1, map_sub]
  calc minEig EOp hPD * ‖ε₁ - ε₂‖ ^ 2
      ≤ ⟪EOp (ε₁ - ε₂), ε₁ - ε₂⟫_ℝ := minEig_mul_norm_sq_le_inner EOp hPD (ε₁ - ε₂)
    _ = ‖sqrtOp EOp hPD (ε₁ - ε₂)‖ ^ 2 := (norm_sq_sqrtOp EOp hPD (ε₁ - ε₂)).symm
    _ = ‖sqrtOp EOp hPD ε₁ - sqrtOp EOp hPD ε₂‖ ^ 2 := by rw [map_sub]
    _ ≤ ⟪clampedStressMap α β δ (sqrtOp EOp hPD ε₁) -
          clampedStressMap α β δ (sqrtOp EOp hPD ε₂),
          sqrtOp EOp hPD ε₁ - sqrtOp EOp hPD ε₂⟫_ℝ :=
        norm_sub_sq_le_inner_clampedStressMap hα hβ hδ₀ hδ₁ _ _

/-- Explicit global Lipschitz norm bound for `clampedHyperelasticStress` on all of
`SymmTensor d`. -/
theorem norm_clampedHyperelasticStress_sub_le {α β δ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (ε₁ ε₂ : SymmTensor d) :
    ‖clampedHyperelasticStress EOp hPD α β δ ε₁ -
      clampedHyperelasticStress EOp hPD α β δ ε₂‖ ≤
      maxEig EOp hPD * (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α)) * ‖ε₁ - ε₂‖ := by
  have hmax_pos : 0 < maxEig EOp hPD := maxEig_pos EOp hPD
  let M : ℝ := (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α))
  have hM_nn : 0 ≤ M := Real.rpow_nonneg (one_sub_one_sub_rpow_pos_aux hα hδ₀ hδ₁).le _
  rw [clampedHyperelasticStress_def, clampedHyperelasticStress_def, ← map_sub]
  calc ‖sqrtOp EOp hPD (clampedStressMap α β δ (sqrtOp EOp hPD ε₁) -
          clampedStressMap α β δ (sqrtOp EOp hPD ε₂))‖
      ≤ Real.sqrt (maxEig EOp hPD) *
          ‖clampedStressMap α β δ (sqrtOp EOp hPD ε₁) -
            clampedStressMap α β δ (sqrtOp EOp hPD ε₂)‖ :=
        norm_sqrtOp_le EOp hPD _
    _ ≤ Real.sqrt (maxEig EOp hPD) * (M * ‖sqrtOp EOp hPD ε₁ - sqrtOp EOp hPD ε₂‖) :=
        mul_le_mul_of_nonneg_left (norm_clampedStressMap_sub_le hα hβ hδ₀ hδ₁ _ _)
          (by positivity)
    _ = Real.sqrt (maxEig EOp hPD) * (M * ‖sqrtOp EOp hPD (ε₁ - ε₂)‖) := by rw [map_sub]
    _ ≤ Real.sqrt (maxEig EOp hPD) * (M * (Real.sqrt (maxEig EOp hPD) * ‖ε₁ - ε₂‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_sqrtOp_le EOp hPD _) hM_nn) (by positivity)
    _ = maxEig EOp hPD * M * ‖ε₁ - ε₂‖ := by
        calc Real.sqrt (maxEig EOp hPD) * (M * (Real.sqrt (maxEig EOp hPD) * ‖ε₁ - ε₂‖))
            = (Real.sqrt (maxEig EOp hPD) * Real.sqrt (maxEig EOp hPD)) * M * ‖ε₁ - ε₂‖ := by ring
          _ = maxEig EOp hPD * M * ‖ε₁ - ε₂‖ := by rw [Real.mul_self_sqrt hmax_pos.le]

/-- Global Lipschitz continuity of `clampedHyperelasticStress` on all of `SymmTensor d`. -/
theorem lipschitzWith_clampedHyperelasticStress {α β δ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    LipschitzWith
      (Real.toNNReal (maxEig EOp hPD * (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α))))
      (clampedHyperelasticStress EOp hPD α β δ) := by
  refine LipschitzWith.of_dist_le_mul fun ε₁ ε₂ ↦ ?_
  have hC_nn : 0 ≤ maxEig EOp hPD * (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α)) :=
    mul_nonneg (maxEig_pos EOp hPD).le
      (Real.rpow_nonneg (one_sub_one_sub_rpow_pos_aux hα hδ₀ hδ₁).le _)
  rw [Real.coe_toNNReal _ hC_nn, dist_eq_norm, dist_eq_norm]
  exact norm_clampedHyperelasticStress_sub_le EOp hPD hα hβ hδ₀ hδ₁ ε₁ ε₂

/-- Hyperelasticity: the Fréchet derivative of `hyperelasticStoredEnergy` at $\boldsymbol{\epsilon}$
with $\beta \|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}]\| < 1$ is the Cauchy stress pairing
$\boldsymbol{\eta} \mapsto \langle \boldsymbol{\sigma}(\boldsymbol{\epsilon}),
\boldsymbol{\eta} \rangle$. -/
theorem hasFDerivAt_hyperelasticStoredEnergy {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {ε : SymmTensor d} (hε : β * ‖sqrtOp EOp hPD ε‖ < 1) :
    HasFDerivAt (hyperelasticStoredEnergy EOp hPD α β)
      (innerSL ℝ (hyperelasticStress EOp hPD α β ε)) ε := by
  have hfun : hyperelasticStoredEnergy EOp hPD α β =
      radialStoredEnergy α β ∘ sqrtOp EOp hPD := rfl
  have hclm : (innerSL ℝ (radialStressMap α β (sqrtOp EOp hPD ε))).comp (sqrtOp EOp hPD) =
      innerSL ℝ (hyperelasticStress EOp hPD α β ε) := by
    ext η
    change ⟪radialStressMap α β (sqrtOp EOp hPD ε), sqrtOp EOp hPD η⟫_ℝ =
      ⟪hyperelasticStress EOp hPD α β ε, η⟫_ℝ
    rw [hyperelasticStress_def, inner_sqrtOp_left]
  rw [hfun, ← hclm]
  exact (hasFDerivAt_radialStoredEnergy hα hβ hε).comp ε (sqrtOp EOp hPD).hasFDerivAt

/-- Strict convexity of `hyperelasticStoredEnergy` on the sub-limiting strain ball
`{ε : SymmTensor d | β * ‖𝔼^{1/2}[ε]‖ < 1}`. -/
theorem strictConvexOn_hyperelasticStoredEnergy {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    StrictConvexOn ℝ {ε : SymmTensor d | β * ‖sqrtOp EOp hPD ε‖ < 1}
      (hyperelasticStoredEnergy EOp hPD α β) := by
  have hsc := strictConvexOn_radialStoredEnergy (V := SymmTensor d) hα hβ
  have hconv : Convex ℝ {ε : SymmTensor d | β * ‖sqrtOp EOp hPD ε‖ < 1} :=
    hsc.1.linear_preimage (sqrtOp EOp hPD).toLinearMap
  refine ⟨hconv, fun ε₁ hε₁ ε₂ hε₂ hne a b ha hb hab ↦ ?_⟩
  have hinj : sqrtOp EOp hPD ε₁ ≠ sqrtOp EOp hPD ε₂ := fun heq ↦ hne <| by
    have h1 := congrArg (complianceSqrtOp EOp hPD) heq
    simpa using h1
  have hstep := hsc.2 hε₁ hε₂ hinj ha hb hab
  rw [hyperelasticStoredEnergy_def, hyperelasticStoredEnergy_def, hyperelasticStoredEnergy_def,
    map_add, map_smul, map_smul]
  exact hstep

end HyperelasticProperties

/-! ### Asymptotics and parametric monotonicity in $\beta$ and $\alpha$ -/

section AsymptoticsAndMonotonicity

variable {d : ℕ} (EOp : SymmTensor d →ₗ[ℝ] SymmTensor d) (hPD : IsSymmPosDefOp EOp)

/-- Linear-elastic compliance limit `ℱ(σ) → 𝕂[σ]` as $\beta \to 0^+$ for $\alpha > 0$. -/
theorem tendsto_constitutiveStrain_beta_zero {α : ℝ} (hα : 0 < α) (σ : SymmTensor d) :
    Tendsto (fun β ↦ constitutiveStrain EOp hPD α β σ) (𝓝[>] 0) (𝓝 (complianceOp EOp hPD σ)) := by
  have h1 := ((complianceSqrtOp EOp hPD).continuous.tendsto _).comp
    (tendsto_radialStrainMap_beta_zero hα (complianceSqrtOp EOp hPD σ))
  have h2 : (fun β ↦ complianceSqrtOp EOp hPD
      (radialStrainMap α β (complianceSqrtOp EOp hPD σ))) =
      fun β ↦ constitutiveStrain EOp hPD α β σ := rfl
  rwa [Function.comp_def, complianceSqrtOp_complianceSqrtOp_apply, h2] at h1

/-- Linear-elastic stiffness limit `σ(ε) → 𝔼[ε]` as $\beta \to 0^+$ for $\alpha > 0$. -/
theorem tendsto_hyperelasticStress_beta_zero {α : ℝ} (hα : 0 < α) (ε : SymmTensor d) :
    Tendsto (fun β ↦ hyperelasticStress EOp hPD α β ε) (𝓝[>] 0) (𝓝 (EOp ε)) := by
  have h1 := ((sqrtOp EOp hPD).continuous.tendsto _).comp
    (tendsto_radialStressMap_beta_zero hα (sqrtOp EOp hPD ε))
  have h2 : (fun β ↦ sqrtOp EOp hPD (radialStressMap α β (sqrtOp EOp hPD ε))) =
      fun β ↦ hyperelasticStress EOp hPD α β ε := rfl
  rwa [Function.comp_def, sqrtOp_sqrtOp_apply, h2] at h1

/-- Exact $\alpha \to +\infty$ limit of `constitutiveStrain` for $\beta > 0$:
`ℱ(σ) → (max 1 (β * ‖𝕂^{1/2}[σ]‖))⁻¹ • 𝕂[σ]`. -/
theorem tendsto_constitutiveStrain_alpha_atTop {β : ℝ} (hβ : 0 < β) (σ : SymmTensor d) :
    Tendsto (fun α ↦ constitutiveStrain EOp hPD α β σ) atTop
      (𝓝 ((max 1 (β * ‖complianceSqrtOp EOp hPD σ‖))⁻¹ • complianceOp EOp hPD σ)) := by
  have h1 := ((complianceSqrtOp EOp hPD).continuous.tendsto _).comp
    (tendsto_radialStrainMap_alpha_atTop hβ (complianceSqrtOp EOp hPD σ))
  have h2 : complianceSqrtOp EOp hPD ((max 1 (β * ‖complianceSqrtOp EOp hPD σ‖))⁻¹ •
      complianceSqrtOp EOp hPD σ) =
      (max 1 (β * ‖complianceSqrtOp EOp hPD σ‖))⁻¹ • complianceOp EOp hPD σ := by
    rw [map_smul, complianceSqrtOp_complianceSqrtOp_apply]
  rw [h2] at h1
  exact h1

/-- Sub-limiting $\alpha \to +\infty$ limit `σ(ε) → 𝔼[ε]` for
$\beta \|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}]\| < 1$. -/
theorem tendsto_hyperelasticStress_alpha_atTop {β : ℝ} (hβ : 0 ≤ β) {ε : SymmTensor d}
    (hε : β * ‖sqrtOp EOp hPD ε‖ < 1) :
    Tendsto (fun α ↦ hyperelasticStress EOp hPD α β ε) atTop (𝓝 (EOp ε)) := by
  have h1 := ((sqrtOp EOp hPD).continuous.tendsto _).comp
    (tendsto_radialStressMap_alpha_atTop hβ hε)
  have h2 : (fun α ↦ sqrtOp EOp hPD (radialStressMap α β (sqrtOp EOp hPD ε))) =
      fun α ↦ hyperelasticStress EOp hPD α β ε := rfl
  rwa [Function.comp_def, sqrtOp_sqrtOp_apply, h2] at h1

/-- Strict decrease of the strain energy norm `‖𝔼^{1/2}[ℱ(σ)]‖` as $\beta \ge 0$ increases at
fixed nonzero stress $\boldsymbol{\sigma} \ne 0$. -/
theorem norm_sqrtOp_constitutiveStrain_lt_of_beta_lt {α β₁ β₂ : ℝ} (hα : 0 < α)
    {σ : SymmTensor d} (hσ : σ ≠ 0) (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂) :
    ‖sqrtOp EOp hPD (constitutiveStrain EOp hPD α β₂ σ)‖ <
      ‖sqrtOp EOp hPD (constitutiveStrain EOp hPD α β₁ σ)‖ := by
  have hKσ : complianceSqrtOp EOp hPD σ ≠ 0 := fun heq ↦ hσ <| by
    have h1 := congrArg (sqrtOp EOp hPD) heq
    simpa using h1
  rw [constitutiveStrain_def, constitutiveStrain_def, sqrtOp_complianceSqrtOp_apply,
    sqrtOp_complianceSqrtOp_apply]
  exact norm_radialStrainMap_lt_of_beta_lt hα hKσ hβ₁ hβ

/-- Strict decrease of the complementary strain-energy density `(1 / 2) * ⟨σ, ℱ(σ)⟩` as
$\beta \ge 0$ increases at fixed nonzero stress $\boldsymbol{\sigma} \ne 0$. -/
theorem half_inner_constitutiveStrain_lt_of_beta_lt {α β₁ β₂ : ℝ} (hα : 0 < α)
    {σ : SymmTensor d} (hσ : σ ≠ 0) (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂) :
    (1 / 2 : ℝ) * ⟪σ, constitutiveStrain EOp hPD α β₂ σ⟫_ℝ <
      (1 / 2 : ℝ) * ⟪σ, constitutiveStrain EOp hPD α β₁ σ⟫_ℝ := by
  have hKσ : complianceSqrtOp EOp hPD σ ≠ 0 := fun heq ↦ hσ <| by
    have h1 := congrArg (sqrtOp EOp hPD) heq
    simpa using h1
  have hrew : ∀ β : ℝ, ⟪σ, constitutiveStrain EOp hPD α β σ⟫_ℝ =
      ⟪complianceSqrtOp EOp hPD σ,
        radialStrainMap α β (complianceSqrtOp EOp hPD σ)⟫_ℝ := fun β ↦ by
    rw [constitutiveStrain_def, real_inner_comm, inner_complianceSqrtOp_left, real_inner_comm]
  rw [hrew β₂, hrew β₁]
  exact half_inner_radialStrainMap_lt_of_beta_lt hα hKσ hβ₁ hβ

/-- Strict increase of the stress energy norm `‖𝕂^{1/2}[σ(ε)]‖` as $\beta \ge 0$ increases at
fixed nonzero strain $\boldsymbol{\epsilon} \ne 0$ with
$\beta_2 \|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}]\| < 1$. -/
theorem norm_complianceSqrtOp_hyperelasticStress_lt_of_beta_lt {α β₁ β₂ : ℝ} (hα : 0 < α)
    {ε : SymmTensor d} (hε : ε ≠ 0) (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂)
    (hlim : β₂ * ‖sqrtOp EOp hPD ε‖ < 1) :
    ‖complianceSqrtOp EOp hPD (hyperelasticStress EOp hPD α β₁ ε)‖ <
      ‖complianceSqrtOp EOp hPD (hyperelasticStress EOp hPD α β₂ ε)‖ := by
  have hEε : sqrtOp EOp hPD ε ≠ 0 := fun heq ↦ hε <| by
    have h1 := congrArg (complianceSqrtOp EOp hPD) heq
    simpa using h1
  have hEε_pos : 0 < ‖sqrtOp EOp hPD ε‖ := norm_pos_iff.mpr hEε
  have hβ₂_pos : 0 < β₂ := lt_of_le_of_lt hβ₁ hβ
  have hlim₁ : β₁ * ‖sqrtOp EOp hPD ε‖ < 1 :=
    (mul_lt_mul_of_pos_right hβ hEε_pos).trans hlim
  have hsec₁_nn : 0 ≤ hyperelasticSecant α β₁ ‖sqrtOp EOp hPD ε‖ :=
    zero_le_one.trans (one_le_hyperelasticSecant hα hβ₁ (norm_nonneg _) hlim₁)
  have hsec₂_nn : 0 ≤ hyperelasticSecant α β₂ ‖sqrtOp EOp hPD ε‖ :=
    zero_le_one.trans (one_le_hyperelasticSecant hα hβ₂_pos.le (norm_nonneg _) hlim)
  rw [hyperelasticStress_def, hyperelasticStress_def, complianceSqrtOp_sqrtOp_apply,
    complianceSqrtOp_sqrtOp_apply, radialStressMap_def, radialStressMap_def, norm_smul, norm_smul,
    Real.norm_of_nonneg hsec₁_nn, Real.norm_of_nonneg hsec₂_nn]
  refine mul_lt_mul_of_pos_right ?_ hEε_pos
  rw [hyperelasticSecant_of_nonneg (β := β₁) hα (norm_nonneg _),
    hyperelasticSecant_of_nonneg (β := β₂) hα (norm_nonneg _)]
  have hpow : (β₁ * ‖sqrtOp EOp hPD ε‖) ^ α < (β₂ * ‖sqrtOp EOp hPD ε‖) ^ α :=
    Real.rpow_lt_rpow (mul_nonneg hβ₁ (norm_nonneg _)) (mul_lt_mul_of_pos_right hβ hEε_pos) hα
  have h1m_pos := sub_rpow_pos_of_mul_lt_one_aux hα hβ₂_pos.le (norm_nonneg _) hlim
  exact Real.rpow_lt_rpow_of_neg h1m_pos (by linarith) (neg_neg_of_pos (div_pos one_pos hα))

/-- Strict increase of the hyperelastic stored-energy density `𝒲(ε)` as $\beta \ge 0$ increases
at fixed nonzero strain $\boldsymbol{\epsilon} \ne 0$ with
$\beta_2 \|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}]\| < 1$. -/
theorem hyperelasticStoredEnergy_lt_of_beta_lt {α β₁ β₂ : ℝ} (hα : 0 < α)
    {ε : SymmTensor d} (hε : ε ≠ 0) (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂)
    (hlim : β₂ * ‖sqrtOp EOp hPD ε‖ < 1) :
    hyperelasticStoredEnergy EOp hPD α β₁ ε < hyperelasticStoredEnergy EOp hPD α β₂ ε := by
  have hEε : sqrtOp EOp hPD ε ≠ 0 := fun heq ↦ hε <| by
    have h1 := congrArg (complianceSqrtOp EOp hPD) heq
    simpa using h1
  have hEε_pos : 0 < ‖sqrtOp EOp hPD ε‖ := norm_pos_iff.mpr hEε
  have hβ₂_pos : 0 < β₂ := lt_of_le_of_lt hβ₁ hβ
  have hlim₁ : β₁ * ‖sqrtOp EOp hPD ε‖ < 1 :=
    (mul_lt_mul_of_pos_right hβ hEε_pos).trans hlim
  rw [hyperelasticStoredEnergy_def, hyperelasticStoredEnergy_def, radialStoredEnergy_def,
    radialStoredEnergy_def, radialEnergyProfile_def, radialEnergyProfile_def,
    abs_of_nonneg (norm_nonneg _)]
  let f₁ : ℝ → ℝ := fun r ↦ r * hyperelasticSecant α β₁ r
  let f₂ : ℝ → ℝ := fun r ↦ r * hyperelasticSecant α β₂ r
  have hf₁_cont : ContinuousOn f₁ (Icc 0 ‖sqrtOp EOp hPD ε‖) :=
    continuousOn_id.mul (ContinuousOn.congr
      (f := fun r ↦ (1 - (β₁ * r) ^ α) ^ (-(1 / α)))
      (g := hyperelasticSecant α β₁)
      ((continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).rpow_const
        fun _ _ ↦ Or.inr hα.le)).rpow_const fun r hr ↦ Or.inl
          (sub_rpow_pos_of_mul_lt_one_aux hα hβ₁ hr.1
            ((mul_le_mul_of_nonneg_left hr.2 hβ₁).trans_lt hlim₁)).ne')
      fun r hr ↦ hyperelasticSecant_of_nonneg (β := β₁) hα hr.1)
  have hf₂_cont : ContinuousOn f₂ (Icc 0 ‖sqrtOp EOp hPD ε‖) :=
    continuousOn_id.mul (ContinuousOn.congr
      (f := fun r ↦ (1 - (β₂ * r) ^ α) ^ (-(1 / α)))
      (g := hyperelasticSecant α β₂)
      ((continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).rpow_const
        fun _ _ ↦ Or.inr hα.le)).rpow_const fun r hr ↦ Or.inl
          (sub_rpow_pos_of_mul_lt_one_aux hα hβ₂_pos.le hr.1
            ((mul_le_mul_of_nonneg_left hr.2 hβ₂_pos.le).trans_lt hlim)).ne')
      fun r hr ↦ hyperelasticSecant_of_nonneg (β := β₂) hα hr.1)
  have hdiff_cont : ContinuousOn (fun r ↦ f₂ r - f₁ r) (Icc 0 ‖sqrtOp EOp hPD ε‖) :=
    hf₂_cont.sub hf₁_cont
  have hpos_int : 0 < ∫ r in (0 : ℝ)..‖sqrtOp EOp hPD ε‖, (f₂ r - f₁ r) := by
    refine intervalIntegral.integral_pos hEε_pos hdiff_cont (fun r hr ↦ ?_) ?_
    · dsimp only [f₁, f₂]
      rw [← mul_sub]
      refine mul_nonneg hr.1.le (sub_nonneg.mpr ?_)
      have hbr_lt : β₂ * r < 1 :=
        (mul_le_mul_of_nonneg_left hr.2 hβ₂_pos.le).trans_lt hlim
      rw [hyperelasticSecant_of_nonneg (β := β₁) hα hr.1.le,
        hyperelasticSecant_of_nonneg (β := β₂) hα hr.1.le]
      have hpow := Real.rpow_le_rpow (mul_nonneg hβ₁ hr.1.le)
        (mul_le_mul_of_nonneg_right hβ.le hr.1.le) hα.le
      exact Real.rpow_le_rpow_of_nonpos
        (sub_rpow_pos_of_mul_lt_one_aux hα hβ₂_pos.le hr.1.le hbr_lt) (by linarith)
        (neg_nonpos.mpr (div_nonneg zero_le_one hα.le))
    · refine ⟨‖sqrtOp EOp hPD ε‖ / 2,
        ⟨(half_pos hEε_pos).le, (half_lt_self hEε_pos).le⟩, ?_⟩
      dsimp only [f₁, f₂]
      rw [← mul_sub]
      have hr_pos : 0 < ‖sqrtOp EOp hPD ε‖ / 2 := half_pos hEε_pos
      have hbr_lt : β₂ * (‖sqrtOp EOp hPD ε‖ / 2) < 1 :=
        (mul_lt_mul_of_pos_left (half_lt_self hEε_pos) hβ₂_pos).trans hlim
      refine mul_pos hr_pos (sub_pos.mpr ?_)
      rw [hyperelasticSecant_of_nonneg (β := β₁) hα hr_pos.le,
        hyperelasticSecant_of_nonneg (β := β₂) hα hr_pos.le]
      have hpow := Real.rpow_lt_rpow (mul_nonneg hβ₁ hr_pos.le)
        (mul_lt_mul_of_pos_right hβ hr_pos) hα
      exact Real.rpow_lt_rpow_of_neg
        (sub_rpow_pos_of_mul_lt_one_aux hα hβ₂_pos.le hr_pos.le hbr_lt) (by linarith)
        (neg_neg_of_pos (div_pos one_pos hα))
  have hf₁_u : ContinuousOn f₁ (uIcc 0 ‖sqrtOp EOp hPD ε‖) := by
    rwa [uIcc_of_le hEε_pos.le]
  have hf₂_u : ContinuousOn f₂ (uIcc 0 ‖sqrtOp EOp hPD ε‖) := by
    rwa [uIcc_of_le hEε_pos.le]
  have hsub_eq : (∫ r in (0 : ℝ)..‖sqrtOp EOp hPD ε‖, (f₂ r - f₁ r)) =
      (∫ r in (0 : ℝ)..‖sqrtOp EOp hPD ε‖, f₂ r) -
        (∫ r in (0 : ℝ)..‖sqrtOp EOp hPD ε‖, f₁ r) :=
    intervalIntegral.integral_sub hf₂_u.intervalIntegrable hf₁_u.intervalIntegrable
  linarith

end AsymptoticsAndMonotonicity

end Papers.arxiv_2508_07175

end
