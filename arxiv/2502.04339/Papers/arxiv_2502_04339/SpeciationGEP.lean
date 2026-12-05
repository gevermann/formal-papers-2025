module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Jerry George, Rodrigo Veiga, Nicolas
   Macris, "Analysis of Diffusion Models for Manifold Data", arXiv:2502.04339 (v1),
   https://arxiv.org/abs/2502.04339, DOI: https://doi.org/10.1109/ISIT63088.2025.11195641.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04339.SpeciationPotential
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi

import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Matrix Trace Identity, GEP Coefficients, Strong Law, and Hyperplane Specialization

This module formalizes Section 3.1 (`main.tex:203–233`) and Section 3.2 (`main.tex:234–237`) of
George, Veiga, and Macris (`arXiv:2502.04339v1`):

- Repeated-column center matrix `repeatedMeanMatrix` (`M = [μ | ⋯ | μ]`) and exact matrix trace
  identity `∑ j, Γ_0(λ_j)² = d⁻¹ tr[A Aᵀ]` (`\label{eq:gamma0tr}`, `main.tex:206`).
- Gaussian Equivalence Principle (GEP) coefficients `gepCoeff0`, `gepCoeff1`, `gepCoeffStarSq`
  (`main.tex:218–219`), Hermite bridges, odd-activation vanishing `ϱ_0 = 0`, Parseval expansion
  `gepCoeffStarSq_eq_tsum`, and nonnegativity `0 ≤ ϱ_*²`.
- Exact normalized trace expectation of the GEP matrix `U` (`\label{eq:gep}`, `main.tex:212, 224`
  repaired: `d⁻¹ E[tr(U Uᵀ)] = d * (ϱ_0² + ϱ_1² ‖μ̃‖² + ϱ_*²)`).
- Almost-sure convergence of `d⁻¹ ∑_{j < d} Γ_0(λ_j)²` to `E_{z ~ N(0,1)}[Γ_0(‖μ̃‖ z)²]` via
  `ProbabilityTheory.strong_law_ae_real` (`tendsto_inv_mul_sum_gamma0_sq_ae`).
- Linear hyperplane specialization (`φ = id`): `ϱ_0 = 0`, `ϱ_1 = 1`, `ϱ_*² = 0`,
  `speciationTime_id_of_isometric` (`t_S = (1/2) log(2 β d ‖μ̃‖²)`), and no-manifold limit `d = p`
  (`speciationTime_id_of_isometric_sq`).

## Source correspondence

- `main.tex` (Section 3, lines 203–237).
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped NNReal Matrix

namespace Papers.arxiv_2502_04339

/-! ### Matrix Trace Identity, GEP Coefficients, Strong Law, and Hyperplane Specialization -/

section TraceGEPAndHyperplane

/-- Repeated-column center matrix `M = [μ | μ | ⋯ | μ] ∈ ℝ^{p × d}` (`main.tex:203`). -/
@[expose] def repeatedMeanMatrix {p d : ℕ} (μ : Fin p → ℝ) : Matrix (Fin p) (Fin d) ℝ :=
  Matrix.of fun i _ ↦ μ i

@[simp]
theorem repeatedMeanMatrix_apply {p d : ℕ} (μ : Fin p → ℝ) (i : Fin p) (l : Fin d) :
    repeatedMeanMatrix (d := d) μ i l = μ i := rfl

/-- Each entry of `(F * repeatedMeanMatrix μ) / √p` equals `lambdaCenter F μ j`. -/
theorem mul_repeatedMeanMatrix_div_sqrt_eq_lambdaCenter {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    (μ : Fin p → ℝ) (j l : Fin d) :
    (F * repeatedMeanMatrix μ) j l / Real.sqrt p = lambdaCenter F μ j := by
  rw [lambdaCenter_apply, rowProj_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simp only [repeatedMeanMatrix_apply]

/-- **Matrix trace identity** (`\label{eq:gamma0tr}`, `main.tex:206`): for `0 < d`,
`∑ j, Γ_0(λ_j)² = d⁻¹ tr[A Aᵀ]` where `A_{jl} = Γ_0((FM)_{jl} / √p)`. -/
theorem sum_gamma0_sq_eq_inv_mul_trace {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (hd : 0 < d) :
    let A : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun j l ↦ gamma0 φ ρ ((F * repeatedMeanMatrix μ) j l / Real.sqrt p)
    ∑ j : Fin d, gamma0 φ ρ (lambdaCenter F μ j) ^ 2 = (d : ℝ)⁻¹ * (A * Aᵀ).trace := by
  intro A
  have hA : ∀ j l : Fin d, A j l = gamma0 φ ρ (lambdaCenter F μ j) := fun j l ↦ by
    simp [A, mul_repeatedMeanMatrix_div_sqrt_eq_lambdaCenter]
  have htr : (A * Aᵀ).trace = (d : ℝ) * ∑ j : Fin d, gamma0 φ ρ (lambdaCenter F μ j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, hA, ← sq,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rw [htr, inv_mul_cancel_left₀ (Nat.cast_pos.mpr hd).ne']

/-- Zeroth GEP coefficient `ϱ_0 = E_{u ~ N(0,1)}[Γ_0(u)]` (`main.tex:218`). -/
@[expose] def gepCoeff0 (φ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ u, gamma0 φ ρ u ∂(ProbabilityTheory.gaussianReal 0 1)

/-- Unfolding lemma for `gepCoeff0`. -/
theorem gepCoeff0_def (φ : ℝ → ℝ) (ρ : ℝ) :
    gepCoeff0 φ ρ = ∫ u, gamma0 φ ρ u ∂(ProbabilityTheory.gaussianReal 0 1) := rfl

/-- First GEP coefficient `ϱ_1 = E_{u ~ N(0,1)}[Γ_0(u) u]` (`main.tex:218`). -/
@[expose] def gepCoeff1 (φ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ u, gamma0 φ ρ u * u ∂(ProbabilityTheory.gaussianReal 0 1)

/-- Unfolding lemma for `gepCoeff1`. -/
theorem gepCoeff1_def (φ : ℝ → ℝ) (ρ : ℝ) :
    gepCoeff1 φ ρ = ∫ u, gamma0 φ ρ u * u ∂(ProbabilityTheory.gaussianReal 0 1) := rfl

/-- Residual GEP variance `ϱ_*² = E_{u ~ N(0,1)}[Γ_0(u)²] - ϱ_0² - ϱ_1²` (`main.tex:219`). -/
@[expose] def gepCoeffStarSq (φ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (∫ u, gamma0 φ ρ u ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) -
    gepCoeff0 φ ρ ^ 2 - gepCoeff1 φ ρ ^ 2

/-- Unfolding lemma for `gepCoeffStarSq`. -/
theorem gepCoeffStarSq_def (φ : ℝ → ℝ) (ρ : ℝ) :
    gepCoeffStarSq φ ρ =
      (∫ u, gamma0 φ ρ u ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) -
        gepCoeff0 φ ρ ^ 2 - gepCoeff1 φ ρ ^ 2 := rfl

/-- Bridge from `gepCoeff0` to `ProbabilityTheory.gaussianHermiteCoeff`. -/
theorem gepCoeff0_eq_gaussianHermiteCoeff_zero (φ : ℝ → ℝ) (ρ : ℝ) :
    gepCoeff0 φ ρ = ProbabilityTheory.gaussianHermiteCoeff (gamma0 φ ρ) 0 := by
  rw [gepCoeff0_def, ProbabilityTheory.gaussianHermiteCoeff_zero]

/-- Bridge from `gepCoeff1` to `ProbabilityTheory.gaussianHermiteCoeff`. -/
theorem gepCoeff1_eq_gaussianHermiteCoeff_one (φ : ℝ → ℝ) (ρ : ℝ) :
    gepCoeff1 φ ρ = ProbabilityTheory.gaussianHermiteCoeff (gamma0 φ ρ) 1 := by
  rw [gepCoeff1_def, ProbabilityTheory.gaussianHermiteCoeff_one]

/-- For an odd activation `φ`, `ϱ_0 = 0` (`main.tex:222`). -/
theorem gepCoeff0_eq_zero_of_odd {φ : ℝ → ℝ} (hφ : ∀ u, φ (-u) = -φ u) (ρ : ℝ) :
    gepCoeff0 φ ρ = 0 := by
  rw [gepCoeff0_def]
  have h := integral_neg_gaussianReal (gamma0 φ ρ)
  rw [show (fun u : ℝ ↦ gamma0 φ ρ (-u)) = fun u ↦ -gamma0 φ ρ u from
    funext (gamma0_neg_of_odd hφ ρ), integral_neg] at h
  linarith

/-- Exact Parseval expansion of `ϱ_*²` in terms of Hermite coefficients of degree `≥ 2`. -/
theorem gepCoeffStarSq_eq_tsum {φ : ℝ → ℝ} {ρ : ℝ}
    (hmem : MemLp (gamma0 φ ρ) 2 (ProbabilityTheory.gaussianReal 0 1)) :
    gepCoeffStarSq φ ρ =
      ∑' k : ℕ,
        ProbabilityTheory.gaussianHermiteCoeff (gamma0 φ ρ) (k + 2) ^ 2 /
          ((k + 2).factorial : ℝ) := by
  have hs := ProbabilityTheory.summable_gaussianHermiteCoeff_sq_div_factorial hmem
  have hsplit := hs.sum_add_tsum_nat_add 2
  rw [ProbabilityTheory.tsum_gaussianHermiteCoeff_sq_div_factorial hmem,
    Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one,
    ← gepCoeff0_eq_gaussianHermiteCoeff_zero, ← gepCoeff1_eq_gaussianHermiteCoeff_one] at hsplit
  rw [gepCoeffStarSq_def]; linarith

/-- Nonnegativity `0 ≤ ϱ_*²` for `gamma0 φ ρ ∈ L²(N(0, 1))` (`main.tex:219`). -/
theorem gepCoeffStarSq_nonneg {φ : ℝ → ℝ} {ρ : ℝ}
    (hmem : MemLp (gamma0 φ ρ) 2 (ProbabilityTheory.gaussianReal 0 1)) :
    0 ≤ gepCoeffStarSq φ ρ := by
  rw [gepCoeffStarSq_eq_tsum hmem]
  exact tsum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Gaussian-equivalent matrix `U = ϱ_0 1_d 1_dᵀ + ϱ_1 (F / √p) M + ϱ_* Ξ` (`\label{eq:gep}`,
`main.tex:212`). -/
@[expose] def gepMatrix {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (Ξ : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin p → ℝ) (ϱ₀ ϱ₁ ϱₛ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ϱ₀ • (Matrix.of fun _ _ ↦ 1) + ϱ₁ • ((Real.sqrt p)⁻¹ • (F * repeatedMeanMatrix μ)) + ϱₛ • Ξ

/-- Pointwise unfolding lemma for `gepMatrix`. -/
theorem gepMatrix_apply {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (Ξ : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin p → ℝ) (ϱ₀ ϱ₁ ϱₛ : ℝ) (j l : Fin d) :
    gepMatrix F Ξ μ ϱ₀ ϱ₁ ϱₛ j l =
      ϱ₀ + ϱ₁ * ((Real.sqrt p)⁻¹ * ∑ k : Fin p, F j k * μ k) + ϱₛ * Ξ j l := by
  simp [gepMatrix, Matrix.mul_apply, repeatedMeanMatrix_apply]

private lemma integrable_of_abs_le' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {K : ℝ}
    (hb : ∀ ω, |f ω| ≤ K) : Integrable f μ :=
  (integrable_const K).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hb ω)

private lemma integral_sq_gaussianReal :
    ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
  have hvar := ProbabilityTheory.variance_eq_sub
    (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)
  simp only [ProbabilityTheory.variance_id_gaussianReal, NNReal.coe_one, Pi.pow_apply, id_eq,
    ProbabilityTheory.integral_id_gaussianReal] at hvar
  linarith

private lemma integral_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (i : ι) :
    ∫ x : ι → ℝ, x i ∂(Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) = 0 := by
  rw [MeasureTheory.integral_eval]; exact ProbabilityTheory.integral_id_gaussianReal

private lemma integral_eval_sq_pi_gaussianReal {ι : Type*} [Fintype ι] (i : ι) :
    ∫ x : ι → ℝ, x i ^ 2 ∂(Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) = 1 := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) i
  have h := (integral_map hmp.aemeasurable (by fun_prop :
    AEStronglyMeasurable (fun t : ℝ ↦ t ^ 2) _)).symm
  rwa [hmp.map_eq, integral_sq_gaussianReal] at h

private lemma integral_eval_mul_eval_pi_gaussianReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i j : ι) :
    ∫ x : ι → ℝ, x i * x j ∂(Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [← sq]; exact integral_eval_sq_pi_gaussianReal i
  · simp only [hij, ↓reduceIte]
    have hmem (k : ι) : MemLp (fun x : ι → ℝ ↦ x k) 2
        (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) :=
      (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2
        ENNReal.ofNat_ne_top).comp_measurePreserving (measurePreserving_eval _ k)
    have hint_ij : Integrable (fun x : ι → ℝ ↦ x i * x j)
        (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) :=
      (hmem i).integrable_mul (hmem j)
    rw [TauCeti.integral_pi_eq_integral_integral_update _ hij hint_ij]
    have hinner : ∀ z : ι → ℝ, (∫ p : ℝ × ℝ,
        Function.update (Function.update z i p.1) j p.2 i *
          Function.update (Function.update z i p.1) j p.2 j
        ∂((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) = 0 :=
      fun z ↦ by
        rw [show (fun p : ℝ × ℝ ↦ Function.update (Function.update z i p.1) j p.2 i *
            Function.update (Function.update z i p.1) j p.2 j) = fun p : ℝ × ℝ ↦ p.1 * p.2 from
          funext fun p ↦ by
            rw [Function.update_of_ne hij, Function.update_self, Function.update_self],
          integral_prod_mul (fun a : ℝ ↦ a) (fun b : ℝ ↦ b),
          ProbabilityTheory.integral_id_gaussianReal, mul_zero]
    simp_rw [hinner, integral_zero]

private lemma integrable_prod_affine_sq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : MemLp X 2 μ₁) (hY : MemLp Y 2 μ₂) (c₀ c₁ c₂ : ℝ) :
    Integrable (fun ω : Ω₁ × Ω₂ ↦ (c₀ + c₁ * X ω.1 + c₂ * Y ω.2) ^ 2) (μ₁.prod μ₂) := by
  have hX1 := hX.integrable one_le_two
  have hY1 := hY.integrable one_le_two
  rw [show (fun ω : Ω₁ × Ω₂ ↦ (c₀ + c₁ * X ω.1 + c₂ * Y ω.2) ^ 2) =
      fun ω ↦ c₀ ^ 2 + (c₁ ^ 2 * X ω.1 ^ 2 + (c₂ ^ 2 * Y ω.2 ^ 2 +
        (2 * c₀ * c₁ * X ω.1 + (2 * c₀ * c₂ * Y ω.2 + 2 * c₁ * c₂ * (X ω.1 * Y ω.2))))) from
    funext fun ω ↦ by ring]
  exact (integrable_const _).add (((hX.integrable_sq.comp_fst μ₂).const_mul _).add
    (((hY.integrable_sq.comp_snd μ₁).const_mul _).add
      (((hX1.comp_fst μ₂).const_mul _).add (((hY1.comp_snd μ₁).const_mul _).add
        ((hX1.mul_prod hY1).const_mul _)))))

private lemma integral_prod_affine_sq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : MemLp X 2 μ₁) (hY : MemLp Y 2 μ₂)
    (hXm : ∫ a, X a ∂μ₁ = 0) (hYm : ∫ b, Y b ∂μ₂ = 0) (c₀ c₁ c₂ : ℝ) :
    (∫ ω : Ω₁ × Ω₂, (c₀ + c₁ * X ω.1 + c₂ * Y ω.2) ^ 2 ∂(μ₁.prod μ₂)) =
      c₀ ^ 2 + c₁ ^ 2 * (∫ a, X a ^ 2 ∂μ₁) + c₂ ^ 2 * (∫ b, Y b ^ 2 ∂μ₂) := by
  have hX1 := hX.integrable one_le_two
  have hY1 := hY.integrable one_le_two
  have i1 : Integrable (fun _ : Ω₁ × Ω₂ ↦ c₀ ^ 2) (μ₁.prod μ₂) := integrable_const _
  have i2 : Integrable (fun ω : Ω₁ × Ω₂ ↦ c₁ ^ 2 * X ω.1 ^ 2) (μ₁.prod μ₂) :=
    (hX.integrable_sq.comp_fst μ₂).const_mul _
  have i3 : Integrable (fun ω : Ω₁ × Ω₂ ↦ c₂ ^ 2 * Y ω.2 ^ 2) (μ₁.prod μ₂) :=
    (hY.integrable_sq.comp_snd μ₁).const_mul _
  have i4 : Integrable (fun ω : Ω₁ × Ω₂ ↦ 2 * c₀ * c₁ * X ω.1) (μ₁.prod μ₂) :=
    (hX1.comp_fst μ₂).const_mul _
  have i5 : Integrable (fun ω : Ω₁ × Ω₂ ↦ 2 * c₀ * c₂ * Y ω.2) (μ₁.prod μ₂) :=
    (hY1.comp_snd μ₁).const_mul _
  have i6 : Integrable (fun ω : Ω₁ × Ω₂ ↦ 2 * c₁ * c₂ * (X ω.1 * Y ω.2)) (μ₁.prod μ₂) :=
    (hX1.mul_prod hY1).const_mul _
  have i56 : Integrable (fun ω : Ω₁ × Ω₂ ↦
      2 * c₀ * c₂ * Y ω.2 + 2 * c₁ * c₂ * (X ω.1 * Y ω.2)) (μ₁.prod μ₂) := i5.add i6
  have i456 : Integrable (fun ω : Ω₁ × Ω₂ ↦
      2 * c₀ * c₁ * X ω.1 + (2 * c₀ * c₂ * Y ω.2 + 2 * c₁ * c₂ * (X ω.1 * Y ω.2)))
      (μ₁.prod μ₂) := i4.add i56
  have i3456 : Integrable (fun ω : Ω₁ × Ω₂ ↦
      c₂ ^ 2 * Y ω.2 ^ 2 + (2 * c₀ * c₁ * X ω.1 +
        (2 * c₀ * c₂ * Y ω.2 + 2 * c₁ * c₂ * (X ω.1 * Y ω.2)))) (μ₁.prod μ₂) := i3.add i456
  have i23456 : Integrable (fun ω : Ω₁ × Ω₂ ↦
      c₁ ^ 2 * X ω.1 ^ 2 + (c₂ ^ 2 * Y ω.2 ^ 2 + (2 * c₀ * c₁ * X ω.1 +
        (2 * c₀ * c₂ * Y ω.2 + 2 * c₁ * c₂ * (X ω.1 * Y ω.2))))) (μ₁.prod μ₂) := i2.add i3456
  rw [show (fun ω : Ω₁ × Ω₂ ↦ (c₀ + c₁ * X ω.1 + c₂ * Y ω.2) ^ 2) =
      fun ω ↦ c₀ ^ 2 + (c₁ ^ 2 * X ω.1 ^ 2 + (c₂ ^ 2 * Y ω.2 ^ 2 +
        (2 * c₀ * c₁ * X ω.1 + (2 * c₀ * c₂ * Y ω.2 + 2 * c₁ * c₂ * (X ω.1 * Y ω.2))))) from
    funext fun ω ↦ by ring,
    integral_add i1 i23456, integral_add i2 i3456, integral_add i3 i456, integral_add i4 i56,
    integral_add i5 i6, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    MeasureTheory.integral_prod (fun ω : Ω₁ × Ω₂ ↦ X ω.1 ^ 2) (hX.integrable_sq.comp_fst μ₂),
    MeasureTheory.integral_prod (fun ω : Ω₁ × Ω₂ ↦ Y ω.2 ^ 2) (hY.integrable_sq.comp_snd μ₁),
    MeasureTheory.integral_prod (fun ω : Ω₁ × Ω₂ ↦ X ω.1) (hX1.comp_fst μ₂),
    MeasureTheory.integral_prod (fun ω : Ω₁ × Ω₂ ↦ Y ω.2) (hY1.comp_snd μ₁),
    integral_prod_mul X Y]
  simp only [hXm, hYm, integral_const, probReal_univ, one_smul, mul_zero, add_zero]
  ring

/-- **Exact normalized trace expectation of the GEP matrix `U`** (`\label{eq:gep}`,
`main.tex:212,224` repaired): for i.i.d. `N(0, 1)` entries of `(F, Ξ)`,
`d⁻¹ E[(U Uᵀ).trace] = d * (ϱ_0² + ϱ_1² ‖μ̃‖² + ϱ_*²)`. -/
theorem inv_mul_integral_trace_gepMatrix_mul_transpose (d p : ℕ) (μ : Fin p → ℝ)
    (ϱ₀ ϱ₁ ϱₛ : ℝ) :
    let μF : Measure (Fin d × Fin p → ℝ) :=
      Measure.pi fun _ : Fin d × Fin p ↦ ProbabilityTheory.gaussianReal 0 1
    let μΞ : Measure (Fin d × Fin d → ℝ) :=
      Measure.pi fun _ : Fin d × Fin d ↦ ProbabilityTheory.gaussianReal 0 1
    (d : ℝ)⁻¹ * ∫ ω : (Fin d × Fin p → ℝ) × (Fin d × Fin d → ℝ),
        (gepMatrix (Matrix.of fun j k ↦ ω.1 (j, k)) (Matrix.of fun j l ↦ ω.2 (j, l))
            μ ϱ₀ ϱ₁ ϱₛ *
          (gepMatrix (Matrix.of fun j k ↦ ω.1 (j, k)) (Matrix.of fun j l ↦ ω.2 (j, l))
            μ ϱ₀ ϱ₁ ϱₛ)ᵀ).trace ∂(μF.prod μΞ) =
      (d : ℝ) * (ϱ₀ ^ 2 + ϱ₁ ^ 2 * (∑ k : Fin p, (μ k / Real.sqrt p) ^ 2) + ϱₛ ^ 2) := by
  intro μF μΞ
  let S : Fin d → (Fin d × Fin p → ℝ) → ℝ := fun j f ↦ ∑ k : Fin p, f (j, k) * (μ k / Real.sqrt p)
  have hF2 (j : Fin d) (k : Fin p) : MemLp (fun f : Fin d × Fin p → ℝ ↦ f (j, k)) 2 μF :=
    (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2
      ENNReal.ofNat_ne_top).comp_measurePreserving (measurePreserving_eval _ (j, k))
  have hS_memLp (j : Fin d) : MemLp (S j) 2 μF := memLp_finsetSum _ fun k _ ↦ (hF2 j k).mul_const _
  have hS_mean (j : Fin d) : ∫ f, S j f ∂μF = 0 := by
    rw [integral_finsetSum _ fun k _ ↦ ((hF2 j k).integrable one_le_two).mul_const _]
    simp only [μF, integral_mul_const, integral_eval_pi_gaussianReal, zero_mul, sum_const_zero]
  have hS_sq_mean (j : Fin d) : ∫ f, S j f ^ 2 ∂μF = ∑ k : Fin p, (μ k / Real.sqrt p) ^ 2 := by
    have hint_km (k m : Fin p) : Integrable (fun f : Fin d × Fin p → ℝ ↦
        (μ k / Real.sqrt p) * (μ m / Real.sqrt p) * (f (j, k) * f (j, m))) μF :=
      ((hF2 j k).integrable_mul (hF2 j m)).const_mul _
    rw [show (fun f : Fin d × Fin p → ℝ ↦ S j f ^ 2) = fun f ↦ ∑ k : Fin p, ∑ m : Fin p,
        (μ k / Real.sqrt p) * (μ m / Real.sqrt p) * (f (j, k) * f (j, m)) from funext fun f ↦ by
      simp only [S, sq, sum_mul_sum]; exact sum_congr rfl fun k _ ↦ sum_congr rfl fun m _ ↦ by ring,
      integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hint_km k m]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun m _ ↦ hint_km k m]
    have hterm (m : Fin p) : (∫ f, (μ k / Real.sqrt p) * (μ m / Real.sqrt p) *
          (f (j, k) * f (j, m)) ∂μF) = if k = m then (μ k / Real.sqrt p) ^ 2 else 0 := by
      rw [integral_const_mul, show (∫ f, f (j, k) * f (j, m) ∂μF) = if k = m then 1 else 0 by
        dsimp [μF]; rw [integral_eval_mul_eval_pi_gaussianReal]; simp]
      split_ifs with hkm <;> simp [hkm, sq]
    simp [hterm]
  have hX_memLp (j l : Fin d) : MemLp (fun g : Fin d × Fin d → ℝ ↦ g (j, l)) 2 μΞ :=
    (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2
      ENNReal.ofNat_ne_top).comp_measurePreserving (measurePreserving_eval _ (j, l))
  have hU_eq (j l : Fin d) (ω : (Fin d × Fin p → ℝ) × (Fin d × Fin d → ℝ)) :
      gepMatrix (Matrix.of fun a b ↦ ω.1 (a, b)) (Matrix.of fun a b ↦ ω.2 (a, b))
        μ ϱ₀ ϱ₁ ϱₛ j l = ϱ₀ + ϱ₁ * S j ω.1 + ϱₛ * ω.2 (j, l) := by
    simp only [gepMatrix_apply, Matrix.of_apply, S]
    congr 3; rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by rw [div_eq_mul_inv]; ring
  have h_entry_sq (j l : Fin d) :
      (∫ ω : (Fin d × Fin p → ℝ) × (Fin d × Fin d → ℝ),
          (gepMatrix (Matrix.of fun a b ↦ ω.1 (a, b)) (Matrix.of fun a b ↦ ω.2 (a, b))
              μ ϱ₀ ϱ₁ ϱₛ j l) ^ 2 ∂(μF.prod μΞ)) =
        ϱ₀ ^ 2 + ϱ₁ ^ 2 * (∑ k : Fin p, (μ k / Real.sqrt p) ^ 2) + ϱₛ ^ 2 := by
    simp_rw [hU_eq j l]
    rw [integral_prod_affine_sq μF μΞ (hS_memLp j) (hX_memLp j l) (hS_mean j)
      (integral_eval_pi_gaussianReal (j, l)) ϱ₀ ϱ₁ ϱₛ,
      hS_sq_mean j, integral_eval_sq_pi_gaussianReal (j, l), mul_one]
  have hint_jl (j l : Fin d) : Integrable (fun ω : (Fin d × Fin p → ℝ) × (Fin d × Fin d → ℝ) ↦
      (gepMatrix (Matrix.of fun a b ↦ ω.1 (a, b)) (Matrix.of fun a b ↦ ω.2 (a, b))
          μ ϱ₀ ϱ₁ ϱₛ j l) ^ 2) (μF.prod μΞ) := by
    simp_rw [hU_eq j l]
    exact integrable_prod_affine_sq μF μΞ (hS_memLp j) (hX_memLp j l) ϱ₀ ϱ₁ ϱₛ
  rw [show (fun ω : (Fin d × Fin p → ℝ) × (Fin d × Fin d → ℝ) ↦
      (gepMatrix (Matrix.of fun a b ↦ ω.1 (a, b)) (Matrix.of fun a b ↦ ω.2 (a, b)) μ ϱ₀ ϱ₁ ϱₛ *
        (gepMatrix (Matrix.of fun a b ↦ ω.1 (a, b)) (Matrix.of fun a b ↦ ω.2 (a, b))
          μ ϱ₀ ϱ₁ ϱₛ)ᵀ).trace) = fun ω ↦ ∑ j : Fin d, ∑ l : Fin d,
        (gepMatrix (Matrix.of fun a b ↦ ω.1 (a, b)) (Matrix.of fun a b ↦ ω.2 (a, b))
            μ ϱ₀ ϱ₁ ϱₛ j l) ^ 2 from
    funext fun ω ↦ by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq],
    integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hint_jl j l]
  simp_rw [integral_finsetSum _ fun l _ ↦ hint_jl _ l, h_entry_sq]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hd : d = 0
  · subst hd; simp
  · field_simp [Nat.cast_ne_zero.mpr hd]

/-- **Strong law of large numbers for row-wise nonlinear features** via
`ProbabilityTheory.strong_law_ae_real`: for an infinite i.i.d. sequence of standard Gaussian rows
`ω j ~ N(0, I_p)` (fixed `p`), the empirical average `d⁻¹ ∑_{j < d} Γ_0(λ_j)²` converges almost
surely as `d → ∞` to `E_{z ~ N(0,1)}[Γ_0(‖μ̃‖ z)²]`. -/
theorem tendsto_inv_mul_sum_gamma0_sq_ae {p : ℕ} {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ}
    (hφb : ∀ u, |φ u| ≤ C) (ρ : ℝ) (μ : Fin p → ℝ) :
    let μRow : Measure (Fin p → ℝ) :=
      Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1
    let μSeq : Measure (ℕ → Fin p → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μRow
    ∀ᵐ ω ∂μSeq, Filter.Tendsto
      (fun d : ℕ ↦ (d : ℝ)⁻¹ * ∑ j : Fin d,
        gamma0 φ ρ ((∑ k : Fin p, ω j k * μ k) / Real.sqrt p) ^ 2)
      Filter.atTop
      (nhds (∫ z : ℝ, gamma0 φ ρ (Real.sqrt (∑ k : Fin p, (μ k / Real.sqrt p) ^ 2) * z) ^ 2
        ∂(ProbabilityTheory.gaussianReal 0 1))) := by
  intro μRow μSeq
  have hγ_meas : Measurable (gamma0 φ ρ) :=
    ((hφm.comp (by fun_prop : Measurable fun q : ℝ × ℝ ↦
      Real.sqrt ρ * q.2 + q.1)).stronglyMeasurable.integral_prod_right').measurable
  let g : (Fin p → ℝ) → ℝ := fun f ↦ gamma0 φ ρ ((∑ k : Fin p, f k * μ k) / Real.sqrt p) ^ 2
  have hg_meas : Measurable g := (hγ_meas.comp (by fun_prop)).pow_const 2
  let X : ℕ → (ℕ → Fin p → ℝ) → ℝ := fun j ω ↦ g (ω j)
  have hg_bdd : ∀ f, |g f| ≤ max C 0 ^ 2 := fun f ↦ by
    rw [show g f = gamma0 φ ρ ((∑ k : Fin p, f k * μ k) / Real.sqrt p) ^ 2 from rfl, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_gamma0_le_of_abs_le (le_max_right C 0) (fun u ↦ (hφb u).trans (le_max_left C 0)) ρ _) 2
  have hint : Integrable (X 0) μSeq :=
    integrable_of_abs_le' μSeq (hg_meas.comp (measurable_pi_apply 0)) fun _ ↦ hg_bdd _
  have hindep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (X i) (X j) μSeq :=
    fun i j hij ↦ (ProbabilityTheory.iIndepFun_infinitePi (X := fun _ : ℕ ↦ g)
      (fun _ ↦ hg_meas)).indepFun hij
  have hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μSeq μSeq := fun i ↦ by
    refine ⟨(hg_meas.comp (measurable_pi_apply i)).aemeasurable,
      (hg_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change μSeq.map (g ∘ Function.eval i) = μSeq.map (g ∘ Function.eval 0)
    rw [← Measure.map_map hg_meas (measurable_pi_apply i),
      ← Measure.map_map hg_meas (measurable_pi_apply 0),
      Measure.infinitePi_map_eval _ i, Measure.infinitePi_map_eval _ 0]
  have hslln := ProbabilityTheory.strong_law_ae_real X hint hindep hident
  have hmean : (∫ ω, X 0 ω ∂μSeq) =
      ∫ z : ℝ, gamma0 φ ρ (Real.sqrt (∑ k : Fin p, (μ k / Real.sqrt p) ^ 2) * z) ^ 2
        ∂(ProbabilityTheory.gaussianReal 0 1) := by
    have hx_eq : (∫ ω, X 0 ω ∂μSeq) = ∫ f : Fin p → ℝ, g f ∂μRow := by
      change (∫ ω : ℕ → Fin p → ℝ, g (ω 0) ∂μSeq) = ∫ f : Fin p → ℝ, g f ∂μRow
      rw [← integral_map (measurable_pi_apply 0).aemeasurable
        (by rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ μRow) 0]
            exact hg_meas.aestronglyMeasurable),
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ μRow) 0]
    rw [hx_eq]
    set s : ℝ := Real.sqrt (∑ k : Fin p, (μ k / Real.sqrt p) ^ 2)
    by_cases hs0 : s = 0
    · have hsum0 : ∑ k : Fin p, (μ k / Real.sqrt p) ^ 2 = 0 := by
        rw [← Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
          show Real.sqrt (∑ k : Fin p, (μ k / Real.sqrt p) ^ 2) = s from rfl, hs0]
        norm_num
      have hcoord0 (k : Fin p) : μ k / Real.sqrt p = 0 :=
        sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          hsum0 k (mem_univ k))
      have hgf0 (f : Fin p → ℝ) : g f = gamma0 φ ρ 0 ^ 2 := by
        have hlin0 : (∑ k : Fin p, f k * μ k) / Real.sqrt p = 0 := by
          rw [sum_div]; exact sum_eq_zero fun k _ ↦ by rw [mul_div_assoc, hcoord0 k, mul_zero]
        dsimp only [g]; rw [hlin0]
      simp [hgf0, hs0]
    · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      let v : Fin p → ℝ := fun k ↦ (μ k / Real.sqrt p) / s
      have hv : ∑ k : Fin p, v k ^ 2 = 1 := by
        have hsum_s : ∑ k : Fin p, (μ k / Real.sqrt p) ^ 2 = s ^ 2 :=
          (Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
        dsimp only [v]; simp_rw [div_pow, ← sum_div] at hsum_s ⊢
        rw [hsum_s, div_self (sq_pos_of_pos hs_pos).ne']
      have hrow_map := map_sum_mul_pi_gaussianReal v hv
      have hgf : g = fun f ↦ gamma0 φ ρ (s * ∑ k : Fin p, v k * f k) ^ 2 := by
        ext f
        have hlin : (∑ k : Fin p, f k * μ k) / Real.sqrt p = s * ∑ k : Fin p, v k * f k := by
          rw [sum_div, mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
          dsimp only [v]; field_simp [hs_pos.ne']
        dsimp only [g]; rw [hlin]
      have hlin_meas : Measurable (fun f : Fin p → ℝ ↦ ∑ k : Fin p, v k * f k) := by fun_prop
      have hcomp := integral_map hlin_meas.aemeasurable (f := fun z : ℝ ↦ gamma0 φ ρ (s * z) ^ 2)
        (by rw [hrow_map]; exact ((hγ_meas.comp (by fun_prop)).pow_const 2).aestronglyMeasurable)
      rw [hrow_map] at hcomp; simpa [hgf, Function.comp_def] using hcomp.symm
  filter_upwards [hslln] with ω hω
  rw [hmean] at hω; refine hω.congr fun d ↦ ?_
  rw [inv_mul_eq_div, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    gamma0 φ ρ ((∑ k : Fin p, ω j k * μ k) / Real.sqrt p) ^ 2) d]

/-- For linear activation `φ = id`, `Γ_0(y) = y` (`main.tex:236`). -/
@[simp]
theorem gamma0_id (ρ y : ℝ) : gamma0 id ρ y = y := by
  rw [gamma0_apply]
  have h1 : Integrable (fun u : ℝ ↦ Real.sqrt ρ * u) (ProbabilityTheory.gaussianReal 0 1) :=
    ((ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable
      le_rfl).const_mul _
  change (∫ u : ℝ, Real.sqrt ρ * u + y ∂(ProbabilityTheory.gaussianReal 0 1)) = y
  rw [integral_add h1 (integrable_const y), integral_const_mul,
    ProbabilityTheory.integral_id_gaussianReal]; simp

/-- For linear activation `φ = id`, `Γ_1(y) = √ρ`. -/
@[simp]
theorem gamma1_id (ρ y : ℝ) : gamma1 id ρ y = Real.sqrt ρ := by
  rw [gamma1_apply]
  have h1 : Integrable (fun u : ℝ ↦ Real.sqrt ρ * u ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2
      ENNReal.ofNat_ne_top).integrable_sq.const_mul _
  have h2 : Integrable (fun u : ℝ ↦ y * u) (ProbabilityTheory.gaussianReal 0 1) :=
    ((ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable
      le_rfl).const_mul _
  rw [show (fun u : ℝ ↦ id (Real.sqrt ρ * u + y) * u) =
      fun u ↦ Real.sqrt ρ * u ^ 2 + y * u from funext fun u ↦ by simp; ring,
    integral_add h1 h2, integral_const_mul, integral_sq_gaussianReal, integral_const_mul,
    ProbabilityTheory.integral_id_gaussianReal]
  ring

/-- For linear activation `φ = id`, `Γ^{(2)}(y) = (√ρ)² + y²`. -/
theorem gamma2_id (ρ y : ℝ) : gamma2 id ρ y = Real.sqrt ρ ^ 2 + y ^ 2 := by
  rw [gamma2_apply]
  have h1 : Integrable (fun u : ℝ ↦ Real.sqrt ρ ^ 2 * u ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2
      ENNReal.ofNat_ne_top).integrable_sq.const_mul _
  have h2 : Integrable (fun u : ℝ ↦ 2 * Real.sqrt ρ * y * u) (ProbabilityTheory.gaussianReal 0 1) :=
    ((ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable
      le_rfl).const_mul _
  have h23 : Integrable (fun u : ℝ ↦ 2 * Real.sqrt ρ * y * u + y ^ 2)
      (ProbabilityTheory.gaussianReal 0 1) := h2.add (integrable_const _)
  rw [show (fun u : ℝ ↦ id (Real.sqrt ρ * u + y) ^ 2) =
      fun u ↦ Real.sqrt ρ ^ 2 * u ^ 2 + (2 * Real.sqrt ρ * y * u + y ^ 2) from
    funext fun u ↦ by simp; ring,
    integral_add h1 h23, integral_add h2 (integrable_const _), integral_const_mul,
    integral_sq_gaussianReal, integral_const_mul, ProbabilityTheory.integral_id_gaussianReal]
  simp

/-- For linear activation `φ = id`, `ϱ_0 = 0` (`main.tex:236`). -/
@[simp] theorem gepCoeff0_id (ρ : ℝ) : gepCoeff0 id ρ = 0 := by
  simp [gepCoeff0_def, ProbabilityTheory.integral_id_gaussianReal]

/-- For linear activation `φ = id`, `ϱ_1 = 1` (`main.tex:236`). -/
@[simp] theorem gepCoeff1_id (ρ : ℝ) : gepCoeff1 id ρ = 1 := by
  simp [gepCoeff1_def, ← sq, integral_sq_gaussianReal]

/-- For linear activation `φ = id`, `ϱ_*² = 0` (`main.tex:236`). -/
@[simp] theorem gepCoeffStarSq_id (ρ : ℝ) : gepCoeffStarSq id ρ = 0 := by
  simp [gepCoeffStarSq_def, integral_sq_gaussianReal]

/-- **Linear hyperplane energy identity** (`main.tex:236`): for `φ = id` and an isometric feature
matrix `Fᵀ * F = p • I_p`, `∑ j, Γ_0(λ_j)² = p ∑ k, (μ_k / √p)²`. -/
theorem sum_gamma0_id_sq_of_isometric {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    (hF : Fᵀ * F = (p : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) (ρ : ℝ) (μ : Fin p → ℝ) :
    ∑ j : Fin d, gamma0 id ρ (lambdaCenter F μ j) ^ 2 =
      (p : ℝ) * ∑ k : Fin p, (μ k / Real.sqrt p) ^ 2 := by
  by_cases hp : p = 0
  · subst hp; simp [lambdaCenter_apply, rowProj_apply]
  · have hp_real : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    have hdot : ∑ j : Fin d, F.mulVec μ j ^ 2 = (p : ℝ) * ∑ k : Fin p, μ k ^ 2 := by
      have hquad : ∑ j : Fin d, F.mulVec μ j ^ 2 = μ ⬝ᵥ (Fᵀ * F).mulVec μ := by
        calc ∑ j : Fin d, F.mulVec μ j ^ 2
            = F.mulVec μ ⬝ᵥ F.mulVec μ := by simp [dotProduct, sq]
          _ = (F.mulVec μ ᵥ* F) ⬝ᵥ μ := Matrix.dotProduct_mulVec (F.mulVec μ) F μ
          _ = (Fᵀ *ᵥ (F *ᵥ μ)) ⬝ᵥ μ := by rw [← Matrix.mulVec_transpose]
          _ = μ ⬝ᵥ Fᵀ.mulVec (F.mulVec μ) := dotProduct_comm _ _
          _ = μ ⬝ᵥ (Fᵀ * F).mulVec μ := by rw [Matrix.mulVec_mulVec]
      rw [hquad, hF, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      simp [dotProduct, sq]
    calc ∑ j : Fin d, gamma0 id ρ (lambdaCenter F μ j) ^ 2
        = ∑ j : Fin d, (F.mulVec μ j / Real.sqrt p) ^ 2 := by
          simp [lambdaCenter_apply, rowProj_apply]
      _ = (∑ j : Fin d, F.mulVec μ j ^ 2) / Real.sqrt p ^ 2 := by simp_rw [div_pow, ← sum_div]
      _ = ((p : ℝ) * ∑ k : Fin p, μ k ^ 2) / p := by rw [hdot, Real.sq_sqrt hp_real.le]
      _ = ∑ k : Fin p, μ k ^ 2 := mul_div_cancel_left₀ _ hp_real.ne'
      _ = (p : ℝ) * ∑ k : Fin p, (μ k / Real.sqrt p) ^ 2 := by
          simp_rw [div_pow, Real.sq_sqrt hp_real.le, ← sum_div, mul_div_cancel₀ _ hp_real.ne']

/-- **Hyperplane speciation time** (`main.tex:236`): for `φ = id`, `Fᵀ * F = p • I_p`, and
`p = β * d`, `t_S = (1 / 2) * log(2 * β * d * ‖μ̃‖²)`. -/
theorem speciationTime_id_of_isometric {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    (hF : Fᵀ * F = (p : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) {β : ℝ}
    (hβ : (p : ℝ) = β * (d : ℝ)) (ρ : ℝ) (μ : Fin p → ℝ) :
    speciationTime (∑ j : Fin d, gamma0 id ρ (lambdaCenter F μ j) ^ 2) =
      (1 / 2 : ℝ) * Real.log (2 * β * (d : ℝ) * ∑ k : Fin p, (μ k / Real.sqrt p) ^ 2) := by
  rw [speciationTime_def, sum_gamma0_id_sq_of_isometric F hF ρ μ, hβ]; congr 2; ring

/-- **No-manifold specialization (`d = p`, `β = 1`)** (`main.tex:236`): for `φ = id` and
`Fᵀ * F = d • I_d`, `t_S = (1 / 2) * log(2 * d * ‖μ̃‖²)`, recovering Biroli et al. -/
theorem speciationTime_id_of_isometric_sq {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (hF : Fᵀ * F = (d : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) (ρ : ℝ) (μ : Fin d → ℝ) :
    speciationTime (∑ j : Fin d, gamma0 id ρ (lambdaCenter F μ j) ^ 2) =
      (1 / 2 : ℝ) * Real.log (2 * (d : ℝ) * ∑ k : Fin d, (μ k / Real.sqrt d) ^ 2) := by
  simpa using speciationTime_id_of_isometric F hF (β := 1) (by ring) ρ μ

end TraceGEPAndHyperplane

end Papers.arxiv_2502_04339
