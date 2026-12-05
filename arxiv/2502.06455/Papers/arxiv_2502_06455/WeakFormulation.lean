module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer F. AlSohaim, Ricardo Ruiz-Baier,
   Segundo Villa-Fuentes, "Analysis of a finite element method for the
   Stokes--Poisson--Boltzmann equations", arXiv:2502.06455v2, https://arxiv.org/abs/2502.06455,
   DOI: https://doi.org/10.21914/anziamproc.v66.19580. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06455.Spaces

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bilinear and Trilinear Forms of the Stokes--Poisson--Boltzmann System

This module defines and bounds the continuous bilinear forms `a`, `b`, `d`, `A^{ψ̂}`, `a + A^{ψ̂}`
and the trilinear advection form `c` of the weak Stokes--Poisson--Boltzmann formulation
`(2.1)` and `(2.4)`.

## Main declarations

- `Papers.arxiv_2502_06455.viscousBilin`, `Papers.arxiv_2502_06455.divPressureBilin`,
  `Papers.arxiv_2502_06455.diffusionBilin`, `Papers.arxiv_2502_06455.advectionForm`,
  `Papers.arxiv_2502_06455.electricDragForm`, `Papers.arxiv_2502_06455.electricDragBilin`,
  `Papers.arxiv_2502_06455.perturbedViscousBilin`.
- `Papers.arxiv_2502_06455.perturbedViscousBilin_bound_and_coercive`.

## Source correspondence

- `arv_forANZIAM_REVISED.tex` (`arXiv:2502.06455v2`):
  - Section 2 (eqs. `(2.1)` and `(2.4)`): bilinear forms `a`, `b`, `d`, `A^{ψ̂}`,
    trilinear form `c`, continuity bounds, coercivity, and `(2.4)`
    (`perturbedViscousBilin_bound_and_coercive`).
  - Under the product `H¹(Ω; ℝ^n)` norm, Cauchy--Schwarz gives the sharp continuity bound
    `|b(v, q)| ≤ √n ‖v‖_{1,Ω} ‖q‖_{0,Ω}` (`abs_divPressureBilin_le`); for `n ≥ 2`, the
    unit-constant bound stated after eq. `(2.1)` fails whenever `‖div v‖_{0,Ω} > ‖v‖_{1,Ω}`
    (`exists_divPressureBilin_gt_one_mul_norm`).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2502_06455

section Forms

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-! ### 1. Linear Bilinear Forms `a`, `b`, and `d` -/

private def viscousRaw (μ : ℝ) (u v : TauCeti.PDE.SobolevH1Vec Ω) : ℝ :=
  μ * ⟪TauCeti.PDE.sobolevGradL u, TauCeti.PDE.sobolevGradL v⟫_ℝ

private lemma viscousRaw_add_right (μ : ℝ) (u v₁ v₂ : TauCeti.PDE.SobolevH1Vec Ω) :
    viscousRaw μ u (v₁ + v₂) = viscousRaw μ u v₁ + viscousRaw μ u v₂ := by
  dsimp only [viscousRaw]
  rw [map_add, inner_add_right, mul_add]

private lemma viscousRaw_smul_right (μ r : ℝ) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    viscousRaw μ u (r • v) = r * viscousRaw μ u v := by
  dsimp only [viscousRaw]
  rw [map_smul, inner_smul_right]
  ring

private lemma viscousRaw_add_left (μ : ℝ) (u₁ u₂ v : TauCeti.PDE.SobolevH1Vec Ω) :
    viscousRaw μ (u₁ + u₂) v = viscousRaw μ u₁ v + viscousRaw μ u₂ v := by
  dsimp only [viscousRaw]
  rw [map_add, inner_add_left, mul_add]

private lemma viscousRaw_smul_left (μ r : ℝ) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    viscousRaw μ (r • u) v = r * viscousRaw μ u v := by
  dsimp only [viscousRaw]
  rw [map_smul, inner_smul_left, RCLike.conj_to_real]
  ring

private def viscousBilinMap (μ : ℝ) :
    TauCeti.PDE.SobolevH1Vec Ω →ₗ[ℝ] TauCeti.PDE.SobolevH1Vec Ω →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ viscousRaw μ u v
      map_add' := viscousRaw_add_right μ u
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact viscousRaw_smul_right μ r u v }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ viscousRaw_add_left μ u₁ u₂ v
  map_smul' r u := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
    exact viscousRaw_smul_left μ r u v

private lemma viscousBilinMap_apply (μ : ℝ) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    viscousBilinMap μ u v = μ * ⟪TauCeti.PDE.sobolevGradL u, TauCeti.PDE.sobolevGradL v⟫_ℝ :=
  rfl

/-- The viscous bilinear form `a(u, v) = μ ∫_Ω ∇u : ∇v` on `H¹(Ω; ℝ^n)`. -/
def viscousBilin (μ : ℝ) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (viscousBilinMap μ) |μ| fun u v ↦ by
    rw [viscousBilinMap_apply, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
    have hu : ‖TauCeti.PDE.sobolevGradL u‖ ≤ ‖u‖ :=
      le_of_sq_le_sq (by
        rw [TauCeti.PDE.norm_sobolevH1Vec_sq_eq u]
        linarith [sq_nonneg ‖TauCeti.PDE.sobolevH1VecValueL u‖]) (norm_nonneg u)
    have hv : ‖TauCeti.PDE.sobolevGradL v‖ ≤ ‖v‖ :=
      le_of_sq_le_sq (by
        rw [TauCeti.PDE.norm_sobolevH1Vec_sq_eq v]
        linarith [sq_nonneg ‖TauCeti.PDE.sobolevH1VecValueL v‖]) (norm_nonneg v)
    calc |μ| * |⟪TauCeti.PDE.sobolevGradL u, TauCeti.PDE.sobolevGradL v⟫_ℝ|
        ≤ |μ| * (‖TauCeti.PDE.sobolevGradL u‖ * ‖TauCeti.PDE.sobolevGradL v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg μ)
      _ ≤ |μ| * (‖u‖ * ‖v‖) := by gcongr
      _ = |μ| * ‖u‖ * ‖v‖ := by ring

@[simp]
lemma viscousBilin_apply (μ : ℝ) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    viscousBilin μ u v = μ * ⟪TauCeti.PDE.sobolevGradL u, TauCeti.PDE.sobolevGradL v⟫_ℝ := by
  rw [viscousBilin, LinearMap.mkContinuous₂_apply]
  rfl

/-- Continuity bound `|a(u, v)| ≤ μ ‖u‖ ‖v‖` for `0 ≤ μ`. -/
theorem abs_viscousBilin_le {μ : ℝ} (hμ : 0 ≤ μ) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    |viscousBilin μ u v| ≤ μ * ‖u‖ * ‖v‖ := by
  have h := (viscousBilin (Ω := Ω) μ).le_opNorm₂ u v
  rw [Real.norm_eq_abs] at h
  have hnorm : ‖viscousBilin (Ω := Ω) μ‖ ≤ μ :=
    (LinearMap.mkContinuous₂_norm_le _ (abs_nonneg μ) _).trans_eq (abs_of_nonneg hμ)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u)) (norm_nonneg v))

/-- Coercivity `μ / C_p ^ 2 * ‖v‖ ^ 2 ≤ a(v, v)` on a subspace `V ≤ H¹(Ω; ℝ^n)` satisfying the
Poincaré inequality `‖v‖ ≤ C_p * ‖∇v‖`. -/
theorem viscousBilin_coercive {μ C_p : ℝ} (hμ : 0 ≤ μ) (hCp : 0 < C_p)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    (hpoin : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    {v : TauCeti.PDE.SobolevH1Vec Ω} (hv : v ∈ V) :
    (μ / C_p ^ 2) * ‖v‖ ^ 2 ≤ viscousBilin μ v v := by
  have h1 : ‖v‖ ^ 2 ≤ C_p ^ 2 * ‖TauCeti.PDE.sobolevGradL v‖ ^ 2 := by
    calc ‖v‖ ^ 2 ≤ (C_p * ‖TauCeti.PDE.sobolevGradL v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg v) (hpoin v hv) 2
      _ = C_p ^ 2 * ‖TauCeti.PDE.sobolevGradL v‖ ^ 2 := mul_pow _ _ 2
  have h2 : (μ / C_p ^ 2) * ‖v‖ ^ 2 ≤ μ * ‖TauCeti.PDE.sobolevGradL v‖ ^ 2 := by
    calc (μ / C_p ^ 2) * ‖v‖ ^ 2 ≤ (μ / C_p ^ 2) * (C_p ^ 2 * ‖TauCeti.PDE.sobolevGradL v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = μ * ‖TauCeti.PDE.sobolevGradL v‖ ^ 2 := by field_simp [hCp.ne']
  simpa [viscousBilin_apply, real_inner_self_eq_norm_sq] using h2

private def divPressureRaw (v : TauCeti.PDE.SobolevH1Vec Ω) (q : SobolevL2 Ω) : ℝ :=
  -⟪TauCeti.PDE.sobolevDivL v, q⟫_ℝ

private lemma divPressureRaw_add_right (v : TauCeti.PDE.SobolevH1Vec Ω) (q₁ q₂ : SobolevL2 Ω) :
    divPressureRaw v (q₁ + q₂) = divPressureRaw v q₁ + divPressureRaw v q₂ := by
  dsimp only [divPressureRaw]
  rw [inner_add_right, neg_add]

private lemma divPressureRaw_smul_right (r : ℝ) (v : TauCeti.PDE.SobolevH1Vec Ω)
    (q : SobolevL2 Ω) :
    divPressureRaw v (r • q) = r * divPressureRaw v q := by
  dsimp only [divPressureRaw]
  rw [inner_smul_right]
  ring

private lemma divPressureRaw_add_left (v₁ v₂ : TauCeti.PDE.SobolevH1Vec Ω) (q : SobolevL2 Ω) :
    divPressureRaw (v₁ + v₂) q = divPressureRaw v₁ q + divPressureRaw v₂ q := by
  dsimp only [divPressureRaw]
  rw [map_add, inner_add_left, neg_add]

private lemma divPressureRaw_smul_left (r : ℝ) (v : TauCeti.PDE.SobolevH1Vec Ω)
    (q : SobolevL2 Ω) :
    divPressureRaw (r • v) q = r * divPressureRaw v q := by
  dsimp only [divPressureRaw]
  rw [map_smul, inner_smul_left, RCLike.conj_to_real]
  ring

private def divPressureBilinMap :
    TauCeti.PDE.SobolevH1Vec Ω →ₗ[ℝ] SobolevL2 Ω →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun q ↦ divPressureRaw v q
      map_add' := divPressureRaw_add_right v
      map_smul' := fun r q ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact divPressureRaw_smul_right r v q }
  map_add' v₁ v₂ := LinearMap.ext fun q ↦ divPressureRaw_add_left v₁ v₂ q
  map_smul' r v := LinearMap.ext fun q ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
    exact divPressureRaw_smul_left r v q

private lemma divPressureBilinMap_apply (v : TauCeti.PDE.SobolevH1Vec Ω) (q : SobolevL2 Ω) :
    divPressureBilinMap v q = -⟪TauCeti.PDE.sobolevDivL v, q⟫_ℝ :=
  rfl

/-- The divergence–pressure bilinear form `b(v, q) = -∫_Ω (div v) q` on `H¹(Ω; ℝ^n) × L²(Ω)`. -/
def divPressureBilin :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] SobolevL2 Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ divPressureBilinMap (Real.sqrt (n : ℝ)) fun v q ↦ by
    rw [divPressureBilinMap_apply, Real.norm_eq_abs, abs_neg]
    have hdiv : ‖TauCeti.PDE.sobolevDivL v‖ ≤ Real.sqrt (n : ℝ) * ‖TauCeti.PDE.sobolevGradL v‖ := by
      rw [TauCeti.PDE.sobolevDivL_apply]
      have hsum : ‖∑ i : Fin n, TauCeti.PDE.w1pPartialDerivL i (v i)‖ ≤
          ∑ i : Fin n, ‖TauCeti.W1p.gradient (v i)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          TauCeti.PDE.norm_w1pPartialDerivL_le i (v i))
      refine hsum.trans (le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
        (fun i : Fin n ↦ ‖TauCeti.W1p.gradient (v i)‖)
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← TauCeti.PDE.norm_sobolevGradL_sq_eq v, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)] using hcs
    have hv : ‖TauCeti.PDE.sobolevGradL v‖ ≤ ‖v‖ :=
      le_of_sq_le_sq (by
        rw [TauCeti.PDE.norm_sobolevH1Vec_sq_eq v]
        linarith [sq_nonneg ‖TauCeti.PDE.sobolevH1VecValueL v‖]) (norm_nonneg v)
    calc |⟪TauCeti.PDE.sobolevDivL v, q⟫_ℝ|
        ≤ ‖TauCeti.PDE.sobolevDivL v‖ * ‖q‖ := abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt (n : ℝ) * ‖TauCeti.PDE.sobolevGradL v‖ * ‖q‖ := by gcongr
      _ ≤ Real.sqrt (n : ℝ) * ‖v‖ * ‖q‖ := by gcongr

@[simp]
lemma divPressureBilin_apply (v : TauCeti.PDE.SobolevH1Vec Ω) (q : SobolevL2 Ω) :
    divPressureBilin v q = -⟪TauCeti.PDE.sobolevDivL v, q⟫_ℝ := by
  rw [divPressureBilin, LinearMap.mkContinuous₂_apply]
  rfl

/-- Sharp continuity bound `|b(v, q)| ≤ √n ‖v‖ ‖q‖`. -/
theorem abs_divPressureBilin_le (v : TauCeti.PDE.SobolevH1Vec Ω) (q : SobolevL2 Ω) :
    |divPressureBilin v q| ≤ Real.sqrt (n : ℝ) * ‖v‖ * ‖q‖ := by
  have h := (divPressureBilin (Ω := Ω)).le_opNorm₂ v q
  rw [Real.norm_eq_abs] at h
  have hnorm : ‖divPressureBilin (Ω := Ω)‖ ≤ Real.sqrt (n : ℝ) :=
    LinearMap.mkContinuous₂_norm_le _ (Real.sqrt_nonneg _) _
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)) (norm_nonneg q))

/-- Counterexample for Section 2 (`arXiv:2502.06455v2`): whenever `‖div v‖_{0,Ω} > ‖v‖_{1,Ω}`,
choosing `q = -div v` yields `|b(v, q)| = ‖div v‖_{0,Ω}^2 > ‖v‖_{1,Ω} ‖q‖_{0,Ω}`, disproving
the dimension-free unit-constant bound `|b(v, q)| ≤ ‖v‖_{1,Ω} ‖q‖_{0,Ω}` when `n ≥ 2`. -/
theorem exists_divPressureBilin_gt_one_mul_norm {v : TauCeti.PDE.SobolevH1Vec Ω}
    (hdiv : ‖v‖ < ‖TauCeti.PDE.sobolevDivL v‖) :
    ∃ q : SobolevL2 Ω, 1 * ‖v‖ * ‖q‖ < |divPressureBilin v q| := by
  refine ⟨-TauCeti.PDE.sobolevDivL v, ?_⟩
  have hpos : 0 < ‖TauCeti.PDE.sobolevDivL v‖ := lt_of_le_of_lt (norm_nonneg v) hdiv
  rw [divPressureBilin_apply, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _), norm_neg, one_mul, sq]
  exact mul_lt_mul_of_pos_right hdiv hpos

private def diffusionRaw (ε : ℝ) (ψ φ : SobolevH1 Ω) : ℝ :=
  ε * ⟪TauCeti.W1p.gradientL ψ, TauCeti.W1p.gradientL φ⟫_ℝ

private lemma diffusionRaw_add_right (ε : ℝ) (ψ φ₁ φ₂ : SobolevH1 Ω) :
    diffusionRaw ε ψ (φ₁ + φ₂) = diffusionRaw ε ψ φ₁ + diffusionRaw ε ψ φ₂ := by
  dsimp only [diffusionRaw]
  rw [map_add, inner_add_right, mul_add]

private lemma diffusionRaw_smul_right (ε r : ℝ) (ψ φ : SobolevH1 Ω) :
    diffusionRaw ε ψ (r • φ) = r * diffusionRaw ε ψ φ := by
  dsimp only [diffusionRaw]
  rw [map_smul, inner_smul_right]
  ring

private lemma diffusionRaw_add_left (ε : ℝ) (ψ₁ ψ₂ φ : SobolevH1 Ω) :
    diffusionRaw ε (ψ₁ + ψ₂) φ = diffusionRaw ε ψ₁ φ + diffusionRaw ε ψ₂ φ := by
  dsimp only [diffusionRaw]
  rw [map_add, inner_add_left, mul_add]

private lemma diffusionRaw_smul_left (ε r : ℝ) (ψ φ : SobolevH1 Ω) :
    diffusionRaw ε (r • ψ) φ = r * diffusionRaw ε ψ φ := by
  dsimp only [diffusionRaw]
  rw [map_smul, inner_smul_left, RCLike.conj_to_real]
  ring

private def diffusionBilinMap (ε : ℝ) : SobolevH1 Ω →ₗ[ℝ] SobolevH1 Ω →ₗ[ℝ] ℝ where
  toFun ψ :=
    { toFun := fun φ ↦ diffusionRaw ε ψ φ
      map_add' := diffusionRaw_add_right ε ψ
      map_smul' := fun r φ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact diffusionRaw_smul_right ε r ψ φ }
  map_add' ψ₁ ψ₂ := LinearMap.ext fun φ ↦ diffusionRaw_add_left ε ψ₁ ψ₂ φ
  map_smul' r ψ := LinearMap.ext fun φ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
    exact diffusionRaw_smul_left ε r ψ φ

private lemma diffusionBilinMap_apply (ε : ℝ) (ψ φ : SobolevH1 Ω) :
    diffusionBilinMap ε ψ φ = ε * ⟪TauCeti.W1p.gradient ψ, TauCeti.W1p.gradient φ⟫_ℝ := by
  simp only [diffusionBilinMap, LinearMap.coe_mk, AddHom.coe_mk, diffusionRaw,
    TauCeti.W1p.gradientL_apply]

/-- The electrostatic diffusion bilinear form `d(ψ, φ) = ε ∫_Ω ∇ψ · ∇φ` on `H¹(Ω)`. -/
def diffusionBilin (ε : ℝ) : SobolevH1 Ω →L[ℝ] SobolevH1 Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (diffusionBilinMap ε) |ε| fun ψ φ ↦ by
    rw [diffusionBilinMap_apply, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
    calc |ε| * |⟪TauCeti.W1p.gradient ψ, TauCeti.W1p.gradient φ⟫_ℝ|
        ≤ |ε| * (‖TauCeti.W1p.gradient ψ‖ * ‖TauCeti.W1p.gradient φ‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg ε)
      _ ≤ |ε| * (‖ψ‖ * ‖φ‖) := by
          gcongr
          · exact TauCeti.W1p.norm_gradient_le ψ
          · exact TauCeti.W1p.norm_gradient_le φ
      _ = |ε| * ‖ψ‖ * ‖φ‖ := by ring

@[simp]
lemma diffusionBilin_apply (ε : ℝ) (ψ φ : SobolevH1 Ω) :
    diffusionBilin ε ψ φ = ε * ⟪TauCeti.W1p.gradient ψ, TauCeti.W1p.gradient φ⟫_ℝ := by
  rw [diffusionBilin, LinearMap.mkContinuous₂_apply, diffusionBilinMap_apply]

/-- Continuity bound `|d(ψ, φ)| ≤ ε ‖ψ‖ ‖φ‖` for `0 ≤ ε`. -/
theorem abs_diffusionBilin_le {ε : ℝ} (hε : 0 ≤ ε) (ψ φ : SobolevH1 Ω) :
    |diffusionBilin ε ψ φ| ≤ ε * ‖ψ‖ * ‖φ‖ := by
  have h := (diffusionBilin (Ω := Ω) ε).le_opNorm₂ ψ φ
  rw [Real.norm_eq_abs] at h
  have hnorm : ‖diffusionBilin (Ω := Ω) ε‖ ≤ ε :=
    (LinearMap.mkContinuous₂_norm_le _ (abs_nonneg ε) _).trans_eq (abs_of_nonneg hε)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg ψ)) (norm_nonneg φ))

/-- Coercivity `ε / C_p ^ 2 * ‖φ‖ ^ 2 ≤ d(φ, φ)` on a subspace `Φ₀ ≤ H¹(Ω)` satisfying the
Poincaré inequality `‖φ‖ ≤ C_p * ‖∇φ‖`. -/
theorem diffusionBilin_coercive {ε C_p : ℝ} (hε : 0 ≤ ε) (hCp : 0 < C_p)
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)}
    (hpoin : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    {φ : SobolevH1 Ω} (hφ : φ ∈ Φ₀) :
    (ε / C_p ^ 2) * ‖φ‖ ^ 2 ≤ diffusionBilin ε φ φ := by
  have h1 : ‖φ‖ ^ 2 ≤ C_p ^ 2 * ‖TauCeti.W1p.gradient φ‖ ^ 2 := by
    calc ‖φ‖ ^ 2 ≤ (C_p * ‖TauCeti.W1p.gradient φ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg φ) (hpoin φ hφ) 2
      _ = C_p ^ 2 * ‖TauCeti.W1p.gradient φ‖ ^ 2 := mul_pow _ _ 2
  have h2 : (ε / C_p ^ 2) * ‖φ‖ ^ 2 ≤ ε * ‖TauCeti.W1p.gradient φ‖ ^ 2 := by
    calc (ε / C_p ^ 2) * ‖φ‖ ^ 2 ≤
          (ε / C_p ^ 2) * (C_p ^ 2 * ‖TauCeti.W1p.gradient φ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε * ‖TauCeti.W1p.gradient φ‖ ^ 2 := by field_simp [hCp.ne']
  simpa [diffusionBilin_apply, real_inner_self_eq_norm_sq] using h2

/-! ### 2. `L⁴`/`L²` Hölder Helpers, Advection `c`, and Electric Drag `A^{ψ̂}` -/

private def vecEuclidVal (v : TauCeti.PDE.SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ TauCeti.W1p.value (v i) x)

private lemma vecEuclidVal_eq_sum (v : TauCeti.PDE.SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    vecEuclidVal v x =
      ∑ i : Fin n, TauCeti.W1p.value (v i) x • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [vecEuclidVal, Pi.single_apply]

private lemma aestronglyMeasurable_vecEuclidVal {C_Sob : ℝ}
    (hSob : HasSobolevL4Embedding Ω C_Sob) (v : TauCeti.PDE.SobolevH1Vec Ω) :
    AEStronglyMeasurable (vecEuclidVal v) (domainMeasure Ω) := by
  have heq : vecEuclidVal v =
      ∑ i : Fin n, fun x ↦ TauCeti.W1p.value (v i) x • EuclideanSpace.single i (1 : ℝ) := by
    ext x
    simp [vecEuclidVal_eq_sum v x]
  rw [heq]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    ((hSob.2 (v i)).1.aestronglyMeasurable).smul_const (EuclideanSpace.single i (1 : ℝ))

private lemma piLp_norm_le_sum {ι : Type*} [Fintype ι]
    (x : PiLp 2 (fun _ : ι ↦ ℝ)) : ‖x‖ ≤ ∑ i : ι, ‖x i‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

private lemma memLp_four_vecEuclidVal {C_Sob : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    (v : TauCeti.PDE.SobolevH1Vec Ω) :
    MemLp (vecEuclidVal v) 4 (domainMeasure Ω) := by
  have hcomp (i : Fin n) :
      MemLp (fun x ↦ TauCeti.W1p.value (v i) x) 4 (domainMeasure Ω) :=
    (hSob.2 (v i)).1
  have hpt : ∀ᵐ x ∂domainMeasure Ω,
      ‖vecEuclidVal v x‖ₑ ≤ ‖(∑ i ∈ Finset.univ, fun x ↦ ‖TauCeti.W1p.value (v i) x‖) x‖ₑ := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Finset.sum_apply]
    have hgnn : 0 ≤ ∑ i : Fin n, ‖TauCeti.W1p.value (v i) x‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc ‖vecEuclidVal v x‖ₑ = ENNReal.ofReal ‖vecEuclidVal v x‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (∑ i : Fin n, ‖TauCeti.W1p.value (v i) x‖) :=
          ENNReal.ofReal_le_ofReal (piLp_norm_le_sum (vecEuclidVal v x))
      _ = ‖∑ i : Fin n, ‖TauCeti.W1p.value (v i) x‖‖ₑ := by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hgnn]
  have hel : eLpNorm (vecEuclidVal v) 4 (domainMeasure Ω) ≤
      ∑ i : Fin n, eLpNorm (fun x ↦ TauCeti.W1p.value (v i) x) 4 (domainMeasure Ω) := by
    calc eLpNorm (vecEuclidVal v) 4 (domainMeasure Ω)
        ≤ eLpNorm (∑ i ∈ Finset.univ, fun x ↦ ‖TauCeti.W1p.value (v i) x‖) 4 (domainMeasure Ω) :=
          eLpNorm_mono_eNorm_ae (aestronglyMeasurable_vecEuclidVal hSob v) hpt
      _ ≤ ∑ i ∈ Finset.univ, eLpNorm (fun x ↦ ‖TauCeti.W1p.value (v i) x‖) 4 (domainMeasure Ω) :=
          eLpNorm_sum_le (by norm_num)
      _ = ∑ i : Fin n, eLpNorm (fun x ↦ TauCeti.W1p.value (v i) x) 4 (domainMeasure Ω) :=
          Finset.sum_congr rfl fun i _ ↦
            eLpNorm_norm (fun x ↦ TauCeti.W1p.value (v i) x) (hcomp i).aestronglyMeasurable
  exact lt_of_le_of_lt hel (ENNReal.sum_lt_top.mpr fun i _ ↦ (hcomp i).eLpNorm_lt_top)

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h4, h2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num

private lemma eLpNorm_four_vecEuclidVal_le {C_Sob : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    (v : TauCeti.PDE.SobolevH1Vec Ω) :
    (eLpNorm (vecEuclidVal v) 4 (domainMeasure Ω)).toReal ≤ C_Sob * ‖v‖ := by
  let _ := holderTriple_four_four_two
  have hsq_mem (i : Fin n) :
      MemLp (fun x ↦ (TauCeti.W1p.value (v i) x) ^ 2) 2 (domainMeasure Ω) := by
    have hfn : (fun x ↦ (TauCeti.W1p.value (v i) x) ^ 2) =
        (TauCeti.W1p.value (v i) : EuclideanSpace ℝ (Fin n) → ℝ) *
          (TauCeti.W1p.value (v i) : EuclideanSpace ℝ (Fin n) → ℝ) := by
      ext x; simp [sq]
    rw [hfn]
    exact ((hSob.2 (v i)).1).mul (r := 2) ((hSob.2 (v i)).1)
  have hsq_eq :
      (fun x ↦ ‖vecEuclidVal v x‖ ^ 2) =
        fun x ↦ ∑ i : Fin n, (TauCeti.W1p.value (v i) x) ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [vecEuclidVal, Real.norm_eq_abs, sq_abs]
  have h2_sq :
      (eLpNorm (fun x ↦ ‖vecEuclidVal v x‖ ^ 2) 2 (domainMeasure Ω)).toReal =
        (eLpNorm (vecEuclidVal v) 4 (domainMeasure Ω)).toReal ^ 2 := by
    have hrpow := eLpNorm_norm_rpow (p := 2) (q := 2) (vecEuclidVal v)
      (aestronglyMeasurable_vecEuclidVal hSob v) (by norm_num)
    have hp : (2 : ℝ≥0∞) * ENNReal.ofReal 2 = 4 := by norm_num
    rw [hp] at hrpow
    have hreal := congrArg ENNReal.toReal hrpow
    rw [← ENNReal.toReal_rpow] at hreal
    simpa only [Real.rpow_two] using hreal
  have hsum2 :
      (eLpNorm (fun x ↦ ∑ i : Fin n, (TauCeti.W1p.value (v i) x) ^ 2) 2
          (domainMeasure Ω)).toReal ≤
        ∑ i : Fin n,
          (eLpNorm (fun x ↦ (TauCeti.W1p.value (v i) x) ^ 2) 2 (domainMeasure Ω)).toReal := by
    have hsum_fn : (∑ i ∈ Finset.univ, fun x ↦ (TauCeti.W1p.value (v i) x) ^ 2) =
        fun x ↦ ∑ i : Fin n, (TauCeti.W1p.value (v i) x) ^ 2 := by
      ext x; simp
    have hle : eLpNorm (fun x ↦ ∑ i : Fin n, (TauCeti.W1p.value (v i) x) ^ 2) 2
        (domainMeasure Ω) ≤
        ∑ i : Fin n, eLpNorm (fun x ↦ (TauCeti.W1p.value (v i) x) ^ 2) 2 (domainMeasure Ω) := by
      rw [← hsum_fn]
      exact eLpNorm_sum_le one_le_two
    have hfin :
        ∑ i : Fin n, eLpNorm (fun x ↦ (TauCeti.W1p.value (v i) x) ^ 2) 2 (domainMeasure Ω) ≠ ∞ :=
      ENNReal.sum_ne_top.mpr fun i _ ↦ (hsq_mem i).eLpNorm_ne_top
    exact (ENNReal.toReal_mono hfin hle).trans_eq
      (ENNReal.toReal_sum fun i _ ↦ (hsq_mem i).eLpNorm_ne_top)
  have hcomp_sq (i : Fin n) :
      (eLpNorm (fun x ↦ (TauCeti.W1p.value (v i) x) ^ 2) 2 (domainMeasure Ω)).toReal =
        (eLpNorm (TauCeti.W1p.value (v i) : EuclideanSpace ℝ (Fin n) → ℝ) 4
          (domainMeasure Ω)).toReal ^ 2 := by
    have hrpow := eLpNorm_norm_rpow (p := 2) (q := 2)
      (TauCeti.W1p.value (v i) : EuclideanSpace ℝ (Fin n) → ℝ)
      ((hSob.2 (v i)).1.aestronglyMeasurable) (by norm_num)
    have hp : (2 : ℝ≥0∞) * ENNReal.ofReal 2 = 4 := by norm_num
    rw [hp] at hrpow
    have hreal := congrArg ENNReal.toReal hrpow
    rw [← ENNReal.toReal_rpow] at hreal
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hreal
  refine le_of_sq_le_sq ?_ (mul_nonneg hSob.1.le (norm_nonneg v))
  rw [← h2_sq, hsq_eq]
  calc (eLpNorm (fun x ↦ ∑ i : Fin n, (TauCeti.W1p.value (v i) x) ^ 2) 2
          (domainMeasure Ω)).toReal
      ≤ ∑ i : Fin n,
          (eLpNorm (fun x ↦ (TauCeti.W1p.value (v i) x) ^ 2) 2 (domainMeasure Ω)).toReal := hsum2
    _ = ∑ i : Fin n,
          (eLpNorm (TauCeti.W1p.value (v i) : EuclideanSpace ℝ (Fin n) → ℝ) 4
            (domainMeasure Ω)).toReal ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ hcomp_sq i
    _ ≤ ∑ i : Fin n, (C_Sob * ‖v i‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ ENNReal.toReal_nonneg (hSob.2 (v i)).2 2
    _ = (C_Sob * ‖v‖) ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]

private lemma holderTriple_four_two : ENNReal.HolderTriple 4 2 (4 / 3) where
  inv_add_inv_eq_inv := by
    have hdiv : ((4 : ℝ≥0∞) / 3)⁻¹ = ENNReal.ofReal (3 / 4) := by
      rw [ENNReal.inv_div (by norm_num) (by norm_num)]
      have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
      have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [h3, h4, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [hdiv, h4, h2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num

private lemma holderTriple_four_thirds_four : ENNReal.HolderTriple (4 / 3) 4 1 where
  inv_add_inv_eq_inv := by
    have hdiv : ((4 : ℝ≥0∞) / 3)⁻¹ = ENNReal.ofReal (3 / 4) := by
      rw [ENNReal.inv_div (by norm_num) (by norm_num)]
      have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
      have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [h3, h4, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
    rw [hdiv, h4, h1, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num

private lemma integral_mul_nonneg_le_eLpNorm {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1]
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f p (domainMeasure Ω)) (hg : MemLp g q (domainMeasure Ω))
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * g x ≤
      (eLpNorm f p (domainMeasure Ω)).toReal * (eLpNorm g q (domainMeasure Ω)).toReal := by
  have hmul : MemLp (fun x ↦ f x * g x) 1 (domainMeasure Ω) := hf.mul hg
  have hle := eLpNorm_le_eLpNorm_mul_eLpNorm (p := p) (q := q) (r := 1) (· * ·) 1 continuous_mul
    hf.aestronglyMeasurable hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simp)
  simp only [ENNReal.coe_one, one_mul] at hle
  have hfin : eLpNorm f p (domainMeasure Ω) * eLpNorm g q (domainMeasure Ω) ≠ ∞ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_eNorm hmul.aestronglyMeasurable] at hreal
  have hint : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * g x =
      (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖f x * g x‖ₑ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hf0 x) (hg0 x))
      hmul.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hf0 x) (hg0 x))]
  rwa [hint]

private lemma memLp_finset_sum_aux {ι : Type*} (s : Finset ι) {p : ℝ≥0∞}
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) p (domainMeasure Ω)) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p (domainMeasure Ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        (fun x ↦ f a x) + (fun x ↦ ∑ i ∈ s, f i x) := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_dot_grad_ae (v : TauCeti.PDE.SobolevH1Vec Ω) (ψ : SobolevH1 Ω) :
    ∀ᵐ x ∂domainMeasure Ω,
      |∑ i : Fin n, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x| ≤
        ‖vecEuclidVal v x‖ * ‖TauCeti.W1p.gradient ψ x‖ := by
  filter_upwards [ae_all_iff.2 fun i : Fin n ↦
    TauCeti.PDE.w1pPartialDerivL_apply_ae i ψ] with x hx
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i : Fin n ↦ |TauCeti.W1p.value (v i) x|)
    (fun i : Fin n ↦ |TauCeti.PDE.w1pPartialDerivL i ψ x|)
  have habs_sum :
      |∑ i : Fin n, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x| ≤
      ∑ i : Fin n, |TauCeti.W1p.value (v i) x| * |TauCeti.PDE.w1pPartialDerivL i ψ x| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ le_of_eq (abs_mul _ _))
  have hv_norm : Real.sqrt (∑ i : Fin n, |TauCeti.W1p.value (v i) x| ^ 2) =
      ‖vecEuclidVal v x‖ := by
    rw [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [vecEuclidVal])
  have hg_norm : Real.sqrt (∑ i : Fin n, |TauCeti.PDE.w1pPartialDerivL i ψ x| ^ 2) =
      ‖TauCeti.W1p.gradient ψ x‖ := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hx i, EuclideanSpace.inner_single_right]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hv_norm, hg_norm] at hcs
  exact habs_sum.trans hcs

private lemma eLpNorm_norm_vec_mul_grad_le {C_Sob : ℝ}
    (hSob : HasSobolevL4Embedding Ω C_Sob) (v : TauCeti.PDE.SobolevH1Vec Ω) (ψ : SobolevH1 Ω) :
    (eLpNorm (fun x ↦ ‖vecEuclidVal v x‖ * ‖TauCeti.W1p.gradient ψ x‖)
      (4 / 3 : ℝ≥0∞) (domainMeasure Ω)).toReal ≤ C_Sob * ‖v‖ * ‖ψ‖ := by
  let _ := holderTriple_four_two
  have hv4 := memLp_four_vecEuclidVal hSob v
  have hg2 : MemLp (TauCeti.W1p.gradient ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      2 (domainMeasure Ω) := Lp.memLp _
  have hmul_le := eLpNorm_le_eLpNorm_mul_eLpNorm (p := 4) (q := 2) (r := 4 / 3)
    (· * ·) 1 continuous_mul
    hv4.norm.aestronglyMeasurable hg2.norm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simp)
  simp only [ENNReal.coe_one, one_mul] at hmul_le
  have hfin : eLpNorm (fun x ↦ ‖vecEuclidVal v x‖) 4 (domainMeasure Ω) *
      eLpNorm (fun x ↦ ‖TauCeti.W1p.gradient ψ x‖) 2 (domainMeasure Ω) ≠ ∞ :=
    ENNReal.mul_ne_top hv4.norm.eLpNorm_ne_top hg2.norm.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfin hmul_le
  rw [ENNReal.toReal_mul, eLpNorm_norm (vecEuclidVal v) hv4.aestronglyMeasurable,
    eLpNorm_norm (TauCeti.W1p.gradient ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      hg2.aestronglyMeasurable] at hreal
  have hv_le := eLpNorm_four_vecEuclidVal_le hSob v
  have hg_le :
      (eLpNorm (TauCeti.W1p.gradient ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        2 (domainMeasure Ω)).toReal ≤ ‖ψ‖ := by
    rw [← Lp.norm_def]; exact TauCeti.W1p.norm_gradient_le ψ
  have hnonneg : 0 ≤ C_Sob * ‖v‖ := mul_nonneg hSob.1.le (norm_nonneg v)
  exact hreal.trans (mul_le_mul hv_le hg_le ENNReal.toReal_nonneg hnonneg)

/-- The advective trilinear form `c(v; ψ, φ) = ∫_Ω (v · ∇ψ) φ` on `H¹(Ω; ℝ^n) × H¹(Ω) × H¹(Ω)`. -/
def advectionForm (v : TauCeti.PDE.SobolevH1Vec Ω) (ψ φ : SobolevH1 Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    (∑ i : Fin n, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) *
      TauCeti.W1p.value φ x

private lemma integrable_advectionForm {C_Sob : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    (v : TauCeti.PDE.SobolevH1Vec Ω) (ψ φ : SobolevH1 Ω) :
    Integrable
      (fun x ↦ (∑ i : Fin n, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) *
        TauCeti.W1p.value φ x)
      (domainMeasure Ω) := by
  let _ := holderTriple_four_two
  let _ := holderTriple_four_thirds_four
  have h1 : MemLp (fun x ↦ ∑ i : Fin n,
      TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x)
      (4 / 3 : ℝ≥0∞) (domainMeasure Ω) :=
    memLp_finset_sum_aux Finset.univ fun i _ ↦
      ((hSob.2 (v i)).1).mul (Lp.memLp (TauCeti.PDE.w1pPartialDerivL i ψ))
  exact h1.integrable_mul (hSob.2 φ).1

/-- Sharp trilinear continuity bound `|c(v; ψ, φ)| ≤ C_Sob ^ 2 ‖v‖ ‖ψ‖ ‖φ‖`. -/
theorem abs_advectionForm_le {C_Sob : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    (v : TauCeti.PDE.SobolevH1Vec Ω) (ψ φ : SobolevH1 Ω) :
    |advectionForm v ψ φ| ≤ C_Sob ^ 2 * ‖v‖ * ‖ψ‖ * ‖φ‖ := by
  let _ := holderTriple_four_two
  let _ := holderTriple_four_thirds_four
  have hv4 := memLp_four_vecEuclidVal hSob v
  have hg2 : MemLp (TauCeti.W1p.gradient ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      2 (domainMeasure Ω) := Lp.memLp _
  have hφ4 := (hSob.2 φ).1
  have hvg : MemLp (fun x ↦ ‖vecEuclidVal v x‖ * ‖TauCeti.W1p.gradient ψ x‖)
      (4 / 3 : ℝ≥0∞) (domainMeasure Ω) := hv4.norm.mul hg2.norm
  have hstep1 : |advectionForm v ψ φ| ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (‖vecEuclidVal v x‖ * ‖TauCeti.W1p.gradient ψ x‖) * ‖TauCeti.W1p.value φ x‖ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (integrable_advectionForm hSob v ψ φ).norm (hvg.integrable_mul hφ4.norm) ?_)
    filter_upwards [norm_dot_grad_ae v ψ] with x hx
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hholder := integral_mul_nonneg_le_eLpNorm hvg hφ4.norm
    (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun _ ↦ norm_nonneg _)
  rw [eLpNorm_norm (TauCeti.W1p.value φ : EuclideanSpace ℝ (Fin n) → ℝ)
    hφ4.aestronglyMeasurable] at hholder
  have hnonneg : 0 ≤ C_Sob * ‖v‖ * ‖ψ‖ :=
    mul_nonneg (mul_nonneg hSob.1.le (norm_nonneg v)) (norm_nonneg ψ)
  calc |advectionForm v ψ φ|
      ≤ (eLpNorm (fun x ↦ ‖vecEuclidVal v x‖ * ‖TauCeti.W1p.gradient ψ x‖)
          (4 / 3 : ℝ≥0∞) (domainMeasure Ω)).toReal *
        (eLpNorm (TauCeti.W1p.value φ : EuclideanSpace ℝ (Fin n) → ℝ)
          4 (domainMeasure Ω)).toReal :=
        hstep1.trans hholder
    _ ≤ (C_Sob * ‖v‖ * ‖ψ‖) * (C_Sob * ‖φ‖) :=
        mul_le_mul (eLpNorm_norm_vec_mul_grad_le hSob v ψ) (hSob.2 φ).2
          ENNReal.toReal_nonneg hnonneg
    _ = C_Sob ^ 2 * ‖v‖ * ‖ψ‖ * ‖φ‖ := by ring

/-- Linearity of `advectionForm` in the velocity slot `v`. -/
lemma advectionForm_add_vel {C_Sob : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    (v₁ v₂ : TauCeti.PDE.SobolevH1Vec Ω) (ψ φ : SobolevH1 Ω) :
    advectionForm (v₁ + v₂) ψ φ = advectionForm v₁ ψ φ + advectionForm v₂ ψ φ := by
  have hae : (fun x ↦
      (∑ i : Fin n, TauCeti.W1p.value ((v₁ + v₂) i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) *
        TauCeti.W1p.value φ x) =ᵐ[domainMeasure Ω]
      (fun x ↦
        (∑ i : Fin n, TauCeti.W1p.value (v₁ i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) *
          TauCeti.W1p.value φ x +
        (∑ i : Fin n, TauCeti.W1p.value (v₂ i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) *
          TauCeti.W1p.value φ x) := by
    filter_upwards [ae_all_iff.2 fun i : Fin n ↦
      TauCeti.W1p.value_add_ae (v₁ i) (v₂ i)] with x hx
    have hsum :
        ∑ i : Fin n, TauCeti.W1p.value ((v₁ + v₂) i) x * TauCeti.PDE.w1pPartialDerivL i ψ x =
        ∑ i : Fin n, (TauCeti.W1p.value (v₁ i) x * TauCeti.PDE.w1pPartialDerivL i ψ x +
          TauCeti.W1p.value (v₂ i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) :=
      Finset.sum_congr rfl fun i _ ↦ by
        change TauCeti.W1p.value (v₁ i + v₂ i) x * _ = _
        rw [hx i, Pi.add_apply, add_mul]
    rw [hsum, Finset.sum_add_distrib, add_mul]
  simpa [advectionForm] using (integral_congr_ae hae).trans
    (integral_add (integrable_advectionForm hSob v₁ ψ φ) (integrable_advectionForm hSob v₂ ψ φ))

lemma advectionForm_sub_vel {C_Sob : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    (v₁ v₂ : TauCeti.PDE.SobolevH1Vec Ω) (ψ φ : SobolevH1 Ω) :
    advectionForm (v₁ - v₂) ψ φ = advectionForm v₁ ψ φ - advectionForm v₂ ψ φ := by
  have h1 := advectionForm_add_vel hSob (v₁ - v₂) v₂ ψ φ
  rw [sub_add_cancel] at h1
  linarith

/-- Linearity of `advectionForm` in the test slot `φ`. -/
lemma advectionForm_add_test {C_Sob : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    (v : TauCeti.PDE.SobolevH1Vec Ω) (ψ φ₁ φ₂ : SobolevH1 Ω) :
    advectionForm v ψ (φ₁ + φ₂) = advectionForm v ψ φ₁ + advectionForm v ψ φ₂ := by
  have hae : (fun x ↦
      (∑ i : Fin n, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) *
        TauCeti.W1p.value (φ₁ + φ₂) x) =ᵐ[domainMeasure Ω]
      (fun x ↦
        (∑ i : Fin n, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) *
          TauCeti.W1p.value φ₁ x +
        (∑ i : Fin n, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) *
          TauCeti.W1p.value φ₂ x) := by
    filter_upwards [TauCeti.W1p.value_add_ae φ₁ φ₂] with x hx
    rw [hx, Pi.add_apply, mul_add]
  simpa [advectionForm] using (integral_congr_ae hae).trans
    (integral_add (integrable_advectionForm hSob v ψ φ₁)
      (integrable_advectionForm hSob v ψ φ₂))

/-- Scalar homogeneity of `advectionForm` in the test slot `φ`. -/
lemma advectionForm_smul_test (v : TauCeti.PDE.SobolevH1Vec Ω) (ψ : SobolevH1 Ω)
    (r : ℝ) (φ : SobolevH1 Ω) :
    advectionForm v ψ (r • φ) = r * advectionForm v ψ φ := by
  have hae : (fun x ↦
      (∑ i : Fin n, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) *
        TauCeti.W1p.value (r • φ) x) =ᵐ[domainMeasure Ω]
      (fun x ↦ r *
        ((∑ i : Fin n, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) *
          TauCeti.W1p.value φ x)) := by
    filter_upwards [TauCeti.W1p.value_smul_ae r φ] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]; ring
  simpa [advectionForm] using (integral_congr_ae hae).trans (integral_const_mul r _)

/-- Linearity of `advectionForm` under subtraction in the trial slot `ψ`. -/
lemma advectionForm_sub_trial {C_Sob : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    (v : TauCeti.PDE.SobolevH1Vec Ω) (ψ₁ ψ₂ φ : SobolevH1 Ω) :
    advectionForm v (ψ₁ - ψ₂) φ = advectionForm v ψ₁ φ - advectionForm v ψ₂ φ := by
  have hae : (fun x ↦
      (∑ i : Fin n, TauCeti.W1p.value (v i) x *
        TauCeti.PDE.w1pPartialDerivL i (ψ₁ - ψ₂) x) * TauCeti.W1p.value φ x) =ᵐ[domainMeasure Ω]
      (fun x ↦
        (∑ i : Fin n, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ₁ x) *
          TauCeti.W1p.value φ x -
        (∑ i : Fin n, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ₂ x) *
          TauCeti.W1p.value φ x) := by
    filter_upwards [ae_all_iff.2 fun i : Fin n ↦
      Lp.coeFn_sub (TauCeti.PDE.w1pPartialDerivL i ψ₁)
        (TauCeti.PDE.w1pPartialDerivL i ψ₂)] with x hx
    have hsum : ∑ i : Fin n, TauCeti.W1p.value (v i) x *
        TauCeti.PDE.w1pPartialDerivL i (ψ₁ - ψ₂) x =
        ∑ i : Fin n, (TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ₁ x -
          TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ₂ x) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [map_sub, hx i, Pi.sub_apply, mul_sub]
    rw [hsum, Finset.sum_sub_distrib, sub_mul]
  simpa [advectionForm] using (integral_congr_ae hae).trans
    (integral_sub (integrable_advectionForm hSob v ψ₁ φ)
      (integrable_advectionForm hSob v ψ₂ φ))

/-- The electric drag bilinear form `A^{ψ̂}(u, v) = ∫_Ω (u · ∇ψ̂)(E · v)`. -/
def electricDragForm (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ψ_hat : SobolevH1 Ω) (u v : TauCeti.PDE.SobolevH1Vec Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    (∑ i : Fin n, TauCeti.W1p.value (u i) x * TauCeti.PDE.w1pPartialDerivL i ψ_hat x) *
      (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x)

private lemma memLp_top_electricCoord {E_bar : ℝ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (j : Fin n) :
    MemLp (fun x ↦ E x j) ⊤ (domainMeasure Ω) := by
  have haes : AEStronglyMeasurable (fun x ↦ E x j) (domainMeasure Ω) :=
    ((continuous_apply j).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))).comp_aestronglyMeasurable hE.2.1
  rw [MemLp, eLpNorm_exponent_top]
  · refine eLpNormEssSup_lt_top_of_ae_bound (C := E_bar) ?_
    filter_upwards [hE.2.2] with x hx
    exact (PiLp.norm_apply_le (E x) j).trans hx
  · exact haes

private lemma integrable_electricDragForm {C_Sob E_bar : ℝ}
    (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    (ψ_hat : SobolevH1 Ω) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    Integrable
      (fun x ↦
        (∑ i : Fin n, TauCeti.W1p.value (u i) x * TauCeti.PDE.w1pPartialDerivL i ψ_hat x) *
          (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x))
      (domainMeasure Ω) := by
  let _ := holderTriple_four_two
  let _ := holderTriple_four_thirds_four
  have h1 : MemLp (fun x ↦ ∑ i : Fin n,
      TauCeti.W1p.value (u i) x * TauCeti.PDE.w1pPartialDerivL i ψ_hat x)
      (4 / 3 : ℝ≥0∞) (domainMeasure Ω) :=
    memLp_finset_sum_aux Finset.univ fun i _ ↦
      ((hSob.2 (u i)).1).mul (Lp.memLp (TauCeti.PDE.w1pPartialDerivL i ψ_hat))
  have h2 : MemLp (fun x ↦ ∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x)
      4 (domainMeasure Ω) :=
    memLp_finset_sum_aux Finset.univ fun j _ ↦
      (memLp_top_electricCoord hE j).mul (hSob.2 (v j)).1
  exact h1.integrable_mul h2

/-- Sharp continuity bound `|A^{ψ̂}(u, v)| ≤ C_Sob ^ 2 * E_bar * ‖ψ̂‖ * ‖u‖ * ‖v‖`. -/
theorem abs_electricDragForm_le {C_Sob E_bar : ℝ}
    (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    (ψ_hat : SobolevH1 Ω) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    |electricDragForm E ψ_hat u v| ≤ C_Sob ^ 2 * E_bar * ‖ψ_hat‖ * ‖u‖ * ‖v‖ := by
  let _ := holderTriple_four_two
  let _ := holderTriple_four_thirds_four
  have hdot2 : ∀ᵐ x ∂domainMeasure Ω,
      |∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x| ≤ E_bar * ‖vecEuclidVal v x‖ := by
    filter_upwards [hE.2.2] with x hxE
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun j : Fin n ↦ |E x j|) (fun j : Fin n ↦ |TauCeti.W1p.value (v j) x|)
    have habs_sum : |∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x| ≤
        ∑ j : Fin n, |E x j| * |TauCeti.W1p.value (v j) x| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ le_of_eq (abs_mul _ _))
    have hE_norm : Real.sqrt (∑ j : Fin n, |E x j| ^ 2) = ‖E x‖ := by
      rw [EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by simp)
    have hv_norm : Real.sqrt (∑ j : Fin n, |TauCeti.W1p.value (v j) x| ^ 2) =
        ‖vecEuclidVal v x‖ := by
      rw [EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by simp [vecEuclidVal])
    rw [hE_norm, hv_norm] at hcs
    exact habs_sum.trans (hcs.trans (mul_le_mul_of_nonneg_right hxE (norm_nonneg _)))
  have hu4 := memLp_four_vecEuclidVal hSob u
  have hg2 : MemLp
      (TauCeti.W1p.gradient ψ_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      2 (domainMeasure Ω) := Lp.memLp _
  have hv4 := memLp_four_vecEuclidVal hSob v
  have hug : MemLp (fun x ↦ ‖vecEuclidVal u x‖ * ‖TauCeti.W1p.gradient ψ_hat x‖)
      (4 / 3 : ℝ≥0∞) (domainMeasure Ω) := hu4.norm.mul hg2.norm
  have hv_mem : MemLp (fun x ↦ E_bar * ‖vecEuclidVal v x‖) 4 (domainMeasure Ω) := by
    simpa using hv4.norm.const_mul E_bar
  have hstep1 : |electricDragForm E ψ_hat u v| ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (‖vecEuclidVal u x‖ * ‖TauCeti.W1p.gradient ψ_hat x‖) * (E_bar * ‖vecEuclidVal v x‖) := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (integrable_electricDragForm hSob hE ψ_hat u v).norm (hug.integrable_mul hv_mem) ?_)
    filter_upwards [norm_dot_grad_ae u ψ_hat, hdot2] with x hx1 hx2
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hx1 hx2 (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hholder := integral_mul_nonneg_le_eLpNorm hug hv_mem
    (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun _ ↦ mul_nonneg hE.1.le (norm_nonneg _))
  have hv_le : (eLpNorm (fun x ↦ E_bar * ‖vecEuclidVal v x‖) 4 (domainMeasure Ω)).toReal ≤
      E_bar * (C_Sob * ‖v‖) := by
    have hsmul : (fun x ↦ E_bar * ‖vecEuclidVal v x‖) = E_bar • fun x ↦ ‖vecEuclidVal v x‖ :=
      funext fun _ ↦ smul_eq_mul _ _
    rw [hsmul, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg hE.1.le, ENNReal.toReal_ofReal hE.1.le,
      eLpNorm_norm (vecEuclidVal v) hv4.aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left (eLpNorm_four_vecEuclidVal_le hSob v) hE.1.le
  have hnonneg : 0 ≤ C_Sob * ‖u‖ * ‖ψ_hat‖ :=
    mul_nonneg (mul_nonneg hSob.1.le (norm_nonneg u)) (norm_nonneg ψ_hat)
  calc |electricDragForm E ψ_hat u v|
      ≤ (eLpNorm (fun x ↦ ‖vecEuclidVal u x‖ * ‖TauCeti.W1p.gradient ψ_hat x‖)
          (4 / 3 : ℝ≥0∞) (domainMeasure Ω)).toReal *
        (eLpNorm (fun x ↦ E_bar * ‖vecEuclidVal v x‖) 4 (domainMeasure Ω)).toReal :=
        hstep1.trans hholder
    _ ≤ (C_Sob * ‖u‖ * ‖ψ_hat‖) * (E_bar * (C_Sob * ‖v‖)) :=
        mul_le_mul (eLpNorm_norm_vec_mul_grad_le hSob u ψ_hat) hv_le
          ENNReal.toReal_nonneg hnonneg
    _ = C_Sob ^ 2 * E_bar * ‖ψ_hat‖ * ‖u‖ * ‖v‖ := by ring

private lemma electricDragForm_add_test {C_Sob E_bar : ℝ}
    (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (ψ_hat : SobolevH1 Ω)
    (u v₁ v₂ : TauCeti.PDE.SobolevH1Vec Ω) :
    electricDragForm E ψ_hat u (v₁ + v₂) =
      electricDragForm E ψ_hat u v₁ + electricDragForm E ψ_hat u v₂ := by
  have hae : (fun x ↦
      (∑ i : Fin n, TauCeti.W1p.value (u i) x * TauCeti.PDE.w1pPartialDerivL i ψ_hat x) *
        (∑ j : Fin n, E x j * TauCeti.W1p.value ((v₁ + v₂) j) x)) =ᵐ[domainMeasure Ω]
      (fun x ↦
        (∑ i : Fin n, TauCeti.W1p.value (u i) x * TauCeti.PDE.w1pPartialDerivL i ψ_hat x) *
          (∑ j : Fin n, E x j * TauCeti.W1p.value (v₁ j) x) +
        (∑ i : Fin n, TauCeti.W1p.value (u i) x * TauCeti.PDE.w1pPartialDerivL i ψ_hat x) *
          (∑ j : Fin n, E x j * TauCeti.W1p.value (v₂ j) x)) := by
    filter_upwards [ae_all_iff.2 fun j : Fin n ↦
      TauCeti.W1p.value_add_ae (v₁ j) (v₂ j)] with x hx
    have hsum : ∑ j : Fin n, E x j * TauCeti.W1p.value ((v₁ + v₂) j) x =
        ∑ j : Fin n, (E x j * TauCeti.W1p.value (v₁ j) x +
          E x j * TauCeti.W1p.value (v₂ j) x) :=
      Finset.sum_congr rfl fun j _ ↦ by
        change _ * TauCeti.W1p.value (v₁ j + v₂ j) x = _
        rw [hx j, Pi.add_apply, mul_add]
    rw [hsum, Finset.sum_add_distrib, mul_add]
  simpa [electricDragForm] using (integral_congr_ae hae).trans
    (integral_add (integrable_electricDragForm hSob hE ψ_hat u v₁)
      (integrable_electricDragForm hSob hE ψ_hat u v₂))

private lemma electricDragForm_smul_test
    (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ψ_hat : SobolevH1 Ω) (r : ℝ) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    electricDragForm E ψ_hat u (r • v) = r * electricDragForm E ψ_hat u v := by
  have hae : (fun x ↦
      (∑ i : Fin n, TauCeti.W1p.value (u i) x * TauCeti.PDE.w1pPartialDerivL i ψ_hat x) *
        (∑ j : Fin n, E x j * TauCeti.W1p.value ((r • v) j) x)) =ᵐ[domainMeasure Ω]
      (fun x ↦ r *
        ((∑ i : Fin n, TauCeti.W1p.value (u i) x * TauCeti.PDE.w1pPartialDerivL i ψ_hat x) *
          (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x))) := by
    filter_upwards [ae_all_iff.2 fun j : Fin n ↦
      TauCeti.W1p.value_smul_ae r (v j)] with x hx
    have hsum : ∑ j : Fin n, E x j * TauCeti.W1p.value ((r • v) j) x =
        r * ∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change _ * TauCeti.W1p.value (r • v j) x = _
        rw [hx j, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum]; ring
  simpa [electricDragForm] using (integral_congr_ae hae).trans (integral_const_mul r _)

private lemma electricDragForm_add_trial {C_Sob E_bar : ℝ}
    (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (ψ_hat : SobolevH1 Ω)
    (u₁ u₂ v : TauCeti.PDE.SobolevH1Vec Ω) :
    electricDragForm E ψ_hat (u₁ + u₂) v =
      electricDragForm E ψ_hat u₁ v + electricDragForm E ψ_hat u₂ v := by
  have hae : (fun x ↦
      (∑ i : Fin n, TauCeti.W1p.value ((u₁ + u₂) i) x *
        TauCeti.PDE.w1pPartialDerivL i ψ_hat x) *
        (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x)) =ᵐ[domainMeasure Ω]
      (fun x ↦
        (∑ i : Fin n, TauCeti.W1p.value (u₁ i) x * TauCeti.PDE.w1pPartialDerivL i ψ_hat x) *
          (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x) +
        (∑ i : Fin n, TauCeti.W1p.value (u₂ i) x * TauCeti.PDE.w1pPartialDerivL i ψ_hat x) *
          (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x)) := by
    filter_upwards [ae_all_iff.2 fun i : Fin n ↦
      TauCeti.W1p.value_add_ae (u₁ i) (u₂ i)] with x hx
    have hsum : ∑ i : Fin n, TauCeti.W1p.value ((u₁ + u₂) i) x *
        TauCeti.PDE.w1pPartialDerivL i ψ_hat x =
        ∑ i : Fin n, (TauCeti.W1p.value (u₁ i) x * TauCeti.PDE.w1pPartialDerivL i ψ_hat x +
          TauCeti.W1p.value (u₂ i) x * TauCeti.PDE.w1pPartialDerivL i ψ_hat x) :=
      Finset.sum_congr rfl fun i _ ↦ by
        change TauCeti.W1p.value (u₁ i + u₂ i) x * _ = _
        rw [hx i, Pi.add_apply, add_mul]
    rw [hsum, Finset.sum_add_distrib, add_mul]
  simpa [electricDragForm] using (integral_congr_ae hae).trans
    (integral_add (integrable_electricDragForm hSob hE ψ_hat u₁ v)
      (integrable_electricDragForm hSob hE ψ_hat u₂ v))

private lemma electricDragForm_smul_trial
    (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ψ_hat : SobolevH1 Ω) (r : ℝ) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    electricDragForm E ψ_hat (r • u) v = r * electricDragForm E ψ_hat u v := by
  have hae : (fun x ↦
      (∑ i : Fin n, TauCeti.W1p.value ((r • u) i) x *
        TauCeti.PDE.w1pPartialDerivL i ψ_hat x) *
        (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x)) =ᵐ[domainMeasure Ω]
      (fun x ↦ r *
        ((∑ i : Fin n, TauCeti.W1p.value (u i) x * TauCeti.PDE.w1pPartialDerivL i ψ_hat x) *
          (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x))) := by
    filter_upwards [ae_all_iff.2 fun i : Fin n ↦
      TauCeti.W1p.value_smul_ae r (u i)] with x hx
    have hsum : ∑ i : Fin n, TauCeti.W1p.value ((r • u) i) x *
        TauCeti.PDE.w1pPartialDerivL i ψ_hat x =
        r * ∑ i : Fin n, TauCeti.W1p.value (u i) x * TauCeti.PDE.w1pPartialDerivL i ψ_hat x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change TauCeti.W1p.value (r • u i) x * _ = _
        rw [hx i, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum]; ring
  simpa [electricDragForm] using (integral_congr_ae hae).trans (integral_const_mul r _)

private def electricDragBilinMap {C_Sob E_bar : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (ψ_hat : SobolevH1 Ω) :
    TauCeti.PDE.SobolevH1Vec Ω →ₗ[ℝ] TauCeti.PDE.SobolevH1Vec Ω →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ electricDragForm E ψ_hat u v
      map_add' := electricDragForm_add_test hSob hE ψ_hat u
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact electricDragForm_smul_test E ψ_hat r u v }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ electricDragForm_add_trial hSob hE ψ_hat u₁ u₂ v
  map_smul' r u := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
    exact electricDragForm_smul_trial E ψ_hat r u v

/-- Electric drag coupling packaged as a continuous bilinear form
`A^{ψ̂} : H¹(Ω; ℝ^n) →L H¹(Ω; ℝ^n) →L ℝ`. -/
def electricDragBilin {C_Sob E_bar : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (ψ_hat : SobolevH1 Ω) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (electricDragBilinMap hSob hE ψ_hat)
    (C_Sob ^ 2 * E_bar * ‖ψ_hat‖) fun u v ↦ by
      rw [Real.norm_eq_abs]
      exact abs_electricDragForm_le hSob hE ψ_hat u v

@[simp]
lemma electricDragBilin_apply {C_Sob E_bar : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (ψ_hat : SobolevH1 Ω)
    (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    electricDragBilin hSob hE ψ_hat u v = electricDragForm E ψ_hat u v := by
  rw [electricDragBilin, LinearMap.mkContinuous₂_apply]
  rfl

/-- Linearity of `electricDragForm` in the potential slot `ψ̂`. -/
lemma electricDragForm_sub_pot {C_Sob E_bar : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (ψ₁ ψ₂ : SobolevH1 Ω)
    (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    electricDragForm E (ψ₁ - ψ₂) u v =
      electricDragForm E ψ₁ u v - electricDragForm E ψ₂ u v := by
  have hae : (fun x ↦
      (∑ i : Fin n, TauCeti.W1p.value (u i) x *
        TauCeti.PDE.w1pPartialDerivL i (ψ₁ - ψ₂) x) *
        (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x)) =ᵐ[domainMeasure Ω]
      (fun x ↦
        (∑ i : Fin n, TauCeti.W1p.value (u i) x * TauCeti.PDE.w1pPartialDerivL i ψ₁ x) *
          (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x) -
        (∑ i : Fin n, TauCeti.W1p.value (u i) x * TauCeti.PDE.w1pPartialDerivL i ψ₂ x) *
          (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x)) := by
    filter_upwards [ae_all_iff.2 fun i : Fin n ↦
      Lp.coeFn_sub (TauCeti.PDE.w1pPartialDerivL i ψ₁)
        (TauCeti.PDE.w1pPartialDerivL i ψ₂)] with x hx
    have hsum : ∑ i : Fin n, TauCeti.W1p.value (u i) x *
        TauCeti.PDE.w1pPartialDerivL i (ψ₁ - ψ₂) x =
        ∑ i : Fin n, (TauCeti.W1p.value (u i) x * TauCeti.PDE.w1pPartialDerivL i ψ₁ x -
          TauCeti.W1p.value (u i) x * TauCeti.PDE.w1pPartialDerivL i ψ₂ x) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [map_sub, hx i, Pi.sub_apply, mul_sub]
    rw [hsum, Finset.sum_sub_distrib, sub_mul]
  simpa [electricDragForm] using (integral_congr_ae hae).trans
    (integral_sub (integrable_electricDragForm hSob hE ψ₁ u v)
      (integrable_electricDragForm hSob hE ψ₂ u v))

/-- Perturbed viscous bilinear form `a + A^{ψ̂}` on `H¹(Ω; ℝ^n)`. -/
def perturbedViscousBilin {C_Sob E_bar : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (μ : ℝ) (ψ_hat : SobolevH1 Ω) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ :=
  viscousBilin μ + electricDragBilin hSob hE ψ_hat

@[simp]
lemma perturbedViscousBilin_apply {C_Sob E_bar : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (μ : ℝ) (ψ_hat : SobolevH1 Ω)
    (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    perturbedViscousBilin hSob hE μ ψ_hat u v =
      viscousBilin μ u v + electricDragForm E ψ_hat u v := by
  simp [perturbedViscousBilin]

/-- Continuity and coercivity `(2.4)` of `a + A^{ψ̂}` when `‖ψ̂‖ ≤ μ / (2 C_p^2 C_Sob^2 Ē)`. -/
theorem perturbedViscousBilin_bound_and_coercive {μ C_p C_Sob E_bar : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    (hpoin : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    {ψ_hat : SobolevH1 Ω}
    (hψ : ‖ψ_hat‖ ≤ μ / (2 * C_p ^ 2 * C_Sob ^ 2 * E_bar)) :
    (∀ u v : TauCeti.PDE.SobolevH1Vec Ω,
      |perturbedViscousBilin hSob hE μ ψ_hat u v| ≤
        (μ + μ / (2 * C_p ^ 2)) * ‖u‖ * ‖v‖) ∧
    (∀ v ∈ V, (μ / (2 * C_p ^ 2)) * ‖v‖ ^ 2 ≤ perturbedViscousBilin hSob hE μ ψ_hat v v) := by
  have hnonneg : 0 ≤ C_Sob ^ 2 * E_bar := mul_nonneg (sq_nonneg _) hE.1.le
  have hdrag_coef : C_Sob ^ 2 * E_bar * ‖ψ_hat‖ ≤ μ / (2 * C_p ^ 2) := by
    calc C_Sob ^ 2 * E_bar * ‖ψ_hat‖
        ≤ C_Sob ^ 2 * E_bar * (μ / (2 * C_p ^ 2 * C_Sob ^ 2 * E_bar)) :=
          mul_le_mul_of_nonneg_left hψ hnonneg
      _ = μ / (2 * C_p ^ 2) := by field_simp [hCp.ne', hSob.1.ne', hE.1.ne']
  refine ⟨fun u v ↦ ?_, fun v hv ↦ ?_⟩
  · have ha := abs_viscousBilin_le (Ω := Ω) hμ.le u v
    have hA := abs_electricDragForm_le hSob hE ψ_hat u v
    rw [perturbedViscousBilin_apply]
    calc |viscousBilin μ u v + electricDragForm E ψ_hat u v|
        ≤ |viscousBilin μ u v| + |electricDragForm E ψ_hat u v| := abs_add_le _ _
      _ ≤ μ * ‖u‖ * ‖v‖ + C_Sob ^ 2 * E_bar * ‖ψ_hat‖ * ‖u‖ * ‖v‖ := add_le_add ha hA
      _ ≤ μ * ‖u‖ * ‖v‖ + (μ / (2 * C_p ^ 2)) * ‖u‖ * ‖v‖ := by gcongr
      _ = (μ + μ / (2 * C_p ^ 2)) * ‖u‖ * ‖v‖ := by ring
  · have ha := viscousBilin_coercive hμ.le hCp hpoin hv
    have hA : -(C_Sob ^ 2 * E_bar * ‖ψ_hat‖ * ‖v‖ * ‖v‖) ≤ electricDragForm E ψ_hat v v :=
      neg_le_of_abs_le (abs_electricDragForm_le hSob hE ψ_hat v v)
    have hA' : -((μ / (2 * C_p ^ 2)) * ‖v‖ ^ 2) ≤ electricDragForm E ψ_hat v v := by
      have : C_Sob ^ 2 * E_bar * ‖ψ_hat‖ * ‖v‖ * ‖v‖ ≤ (μ / (2 * C_p ^ 2)) * ‖v‖ ^ 2 := by
        calc C_Sob ^ 2 * E_bar * ‖ψ_hat‖ * ‖v‖ * ‖v‖
            = (C_Sob ^ 2 * E_bar * ‖ψ_hat‖) * ‖v‖ ^ 2 := by ring
          _ ≤ (μ / (2 * C_p ^ 2)) * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hdrag_coef (sq_nonneg _)
      linarith
    rw [perturbedViscousBilin_apply]
    linarith [show (μ / C_p ^ 2) * ‖v‖ ^ 2 - (μ / (2 * C_p ^ 2)) * ‖v‖ ^ 2 =
      (μ / (2 * C_p ^ 2)) * ‖v‖ ^ 2 by ring]

end Forms

end Papers.arxiv_2502_06455
