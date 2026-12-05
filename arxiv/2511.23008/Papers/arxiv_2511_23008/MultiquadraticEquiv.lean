module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia Caponera, Vinicius Ferreira, Emilio
   Porcu, "Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian Measures",
   arXiv:2511.23008, https://arxiv.org/abs/2511.23008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.HilbertGaussian
public import PaperLib.Probability.Distributions.GaussianKakutani
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Papers.arxiv_2511_23008.FeldmanHajekSphere
public import Papers.arxiv_2511_23008.Multiquadratic
public import Papers.arxiv_2511_23008.MultiquadraticField
public import Papers.arxiv_2511_23008.MultiquadraticRealization
public import Papers.arxiv_2511_23008.ScalarMarginalization
public import Papers.arxiv_2511_23008.SphericalCovariance
public import Papers.arxiv_2511_23008.SphericalField
public import Papers.arxiv_2511_23008.SphericalIsotropic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Gaussian Measure Equivalence for Bivariate Multiquadratic Fields (Proposition 3.4)

Formalizes the Gaussian measure equivalence conclusions of Proposition 3.4 of Caponera, Ferreira,
and Porcu, *Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian Measures*,
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.23008».MultiquadraticEquivParams`: parameter equivalence criterion of
  Proposition 3.4.
* `Papers.«arxiv-2511.23008».posOpInvSqrt_eq_cfc_sqrt_inverse` and
  `Papers.«arxiv-2511.23008».summable_hilbertSchmidtNorm_sq_multiquadraticMode_iff`: bridge from
  `Ring.inverse` / `multiquadraticSchoenbergOp` to `(CFC.sqrt _).inverse` / `multiquadraticModeOp`.
* `Papers.«arxiv-2511.23008».measureEquiv_multiquadraticMode_iff`,
  `Papers.«arxiv-2511.23008».measureEquiv_multiquadraticSchoenberg_iff`,
  `Papers.«arxiv-2511.23008».measureEquiv_hilbertGaussian_multiquadratic_iff`, and
  `Papers.«arxiv-2511.23008».measureEquiv_map_fieldPathLp_multiquadratic_iff`:
  Gaussian `MeasureEquiv` equivalences on $L^2(\mathbb{S}^d; \mathbb{R}^2)$ for bivariate
  multiquadratic models.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Metric Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2511_23008

local notation "𝕊" d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation "σₛ" d:arg =>
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)
private abbrev Op2 := Vec2 →L[ℝ] Vec2

/-- Parameter equivalence condition of Proposition 3.4 for two bivariate multiquadratic models on
$\mathbb{S}^d$. -/
def MultiquadraticEquivParams (α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁
    α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ : ℝ) : Prop :=
  (σ₁₁ = σ₁₂ ∧ σ₂₁ = σ₂₂ ∧ α₁₁₁ = α₁₁₂ ∧ α₂₂₁ = α₂₂₂ ∧
    α₁₂₁ < √(α₁₁₁ * α₂₂₁) ∧ α₁₂₂ < √(α₁₁₂ * α₂₂₂)) ∨
  ((α₁₁₁ = α₁₁₂ ∧ α₂₂₁ = α₂₂₂ ∧ α₁₂₁ = α₁₂₂ ∧ ρ₁₂₁ = ρ₁₂₂ ∧ σ₁₁ = σ₁₂ ∧ σ₂₁ = σ₂₂) ∧
    (α₁₂₁ = √(α₁₁₁ * α₂₂₁) ∨ α₁₂₂ = √(α₁₁₂ * α₂₂₂)))

/-- Definitional characterization of `MultiquadraticEquivParams`. -/
@[simp]
theorem MultiquadraticEquivParams_def (α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁
    α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ : ℝ) :
    MultiquadraticEquivParams α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ ↔
      ((σ₁₁ = σ₁₂ ∧ σ₂₁ = σ₂₂ ∧ α₁₁₁ = α₁₁₂ ∧ α₂₂₁ = α₂₂₂ ∧
          α₁₂₁ < √(α₁₁₁ * α₂₂₁) ∧ α₁₂₂ < √(α₁₁₂ * α₂₂₂)) ∨
        ((α₁₁₁ = α₁₁₂ ∧ α₂₂₁ = α₂₂₂ ∧ α₁₂₁ = α₁₂₂ ∧ ρ₁₂₁ = ρ₁₂₂ ∧ σ₁₁ = σ₁₂ ∧ σ₂₁ = σ₂₂) ∧
          (α₁₂₁ = √(α₁₁₁ * α₂₂₁) ∨ α₁₂₂ = √(α₁₁₂ * α₂₂₂)))) :=
  Iff.rfl

/-- Bridge between `Multiquadratic.posOpInvSqrt` (`Ring.inverse (CFC.sqrt B)`) and Mathlib's
`(CFC.sqrt B).inverse`. -/
theorem posOpInvSqrt_eq_cfc_sqrt_inverse
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    posOpInvSqrt B = (CFC.sqrt B).inverse := by
  rw [posOpInvSqrt_def, ContinuousLinearMap.ringInverse_eq_inverse]

private lemma isPositive_smul_of_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : ℝ} (hc : 0 ≤ c) {T : H →L[ℝ] H} (hT : T.IsPositive) : (c • T).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪(c • T) x, y⟫ = ⟪x, (c • T) y⟫
    rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    exact congrArg (c * ·) (hT.isSymmetric x y)
  · rw [smul_apply, inner_smul_left, RCLike.conj_to_real]
    exact mul_nonneg hc (hT.inner_nonneg_left x)

private lemma cfc_sqrt_smul_of_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {c : ℝ} (hc : 0 ≤ c) {B : H →L[ℝ] H} (hB : B.IsPositive) :
    CFC.sqrt (c • B) = √c • CFC.sqrt B := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [ContinuousLinearMap.mul_def, smul_comp, comp_smul, smul_smul, Real.mul_self_sqrt hc,
      ← ContinuousLinearMap.mul_def,
      CFC.sqrt_mul_sqrt_self B (ContinuousLinearMap.nonneg_iff_isPositive.mpr hB)]
  · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (isPositive_smul_of_nonneg (Real.sqrt_nonneg c)
        (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg B)))

/-- Rescaling invariance of $\|(c B_2)^{-1/2} (c B_1) (c B_2)^{-1/2} - I\|_{\mathcal{L}_2}$ for
any $c > 0$. -/
theorem hilbertSchmidtNorm_conj_smul_eq {c : ℝ} (hc : 0 < c)
    {B₁ B₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hB₂_pos : B₂.IsPositive) (hB₂_ker : LinearMap.ker B₂.toLinearMap = ⊥) :
    ((CFC.sqrt (c • B₂)).inverse ∘L (c • B₁) ∘L (CFC.sqrt (c • B₂)).inverse -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hilbertSchmidtNorm =
      ((CFC.sqrt B₂).inverse ∘L B₁ ∘L (CFC.sqrt B₂).inverse -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hilbertSchmidtNorm := by
  have hinv := isInvertible_cfc_sqrt_of_finiteDimensional hB₂_pos hB₂_ker
  have hsqrt_smul : CFC.sqrt (c • B₂) = √c • CFC.sqrt B₂ := cfc_sqrt_smul_of_nonneg hc.le hB₂_pos
  have hsc : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hinv_smul : (CFC.sqrt (c • B₂)).inverse = (√c)⁻¹ • (CFC.sqrt B₂).inverse := by
    rw [hsqrt_smul]
    refine ContinuousLinearMap.inverse_eq (g := (√c)⁻¹ • (CFC.sqrt B₂).inverse) ?_ ?_
    · rw [smul_comp, comp_smul, smul_smul, mul_inv_cancel₀ hsc, one_smul, hinv.2.1]
    · rw [smul_comp, comp_smul, smul_smul, inv_mul_cancel₀ hsc, one_smul, hinv.2.2.1]
  rw [hinv_smul]
  have hop_eq :
      ((√c)⁻¹ • (CFC.sqrt B₂).inverse) ∘L (c • B₁) ∘L ((√c)⁻¹ • (CFC.sqrt B₂).inverse) =
        (CFC.sqrt B₂).inverse ∘L B₁ ∘L (CFC.sqrt B₂).inverse := by
    simp only [comp_smul, smul_comp, smul_smul]
    have hc1 : (√c)⁻¹ * c * (√c)⁻¹ = 1 := by
      rw [mul_comm (√c)⁻¹ c, mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le,
        mul_inv_cancel₀ hc.ne']
    rw [hc1, one_smul]
  rw [hop_eq]

/-- Hilbert–Schmidt summability characterization for `multiquadraticModeOp` via Proposition 3.4. -/
theorem summable_hilbertSchmidtNorm_sq_multiquadraticMode_iff {d : ℕ}
    {α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ : ℝ}
    (h₁ : IsValidMultiquadraticParams d α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁)
    (h₂ : IsValidMultiquadraticParams d α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂) :
    Summable (fun l : ℕ ↦
      (sphericalHarmonicDim d l : ℝ) *
        ((CFC.sqrt (multiquadraticModeOp d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂)).inverse ∘L
          multiquadraticModeOp d l α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ ∘L
          (CFC.sqrt (multiquadraticModeOp d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂)).inverse -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hilbertSchmidtNorm ^ 2) ↔
      MultiquadraticEquivParams α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ := by
  have hd2 : 2 ≤ d := ((IsValidMultiquadraticParams_def _ _ _ _ _ _ _).mp h₁).1
  have hd : 1 ≤ d := by omega
  have hcongr (l : ℕ) :
      ((CFC.sqrt (multiquadraticModeOp d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂)).inverse ∘L
          multiquadraticModeOp d l α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ ∘L
          (CFC.sqrt (multiquadraticModeOp d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂)).inverse -
          ContinuousLinearMap.id ℝ Vec2).hilbertSchmidtNorm =
        (posOpInvSqrt (multiquadraticSchoenbergOp d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂) ∘L
          multiquadraticSchoenbergOp d l α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ ∘L
          posOpInvSqrt (multiquadraticSchoenbergOp d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂) -
          ContinuousLinearMap.id ℝ Vec2).hilbertSchmidtNorm := by
    have hc : (0 : ℝ) < (sphericalHarmonicDim d l : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (one_le_sphericalHarmonicDim hd l))
    rw [multiquadraticModeOp_def, multiquadraticModeOp_def,
      hilbertSchmidtNorm_conj_smul_eq hc (isPositive_multiquadraticSchoenbergOp h₂ l)
        (ker_multiquadraticSchoenbergOp_eq_bot h₂ l),
      posOpInvSqrt_eq_cfc_sqrt_inverse]
  simp_rw [hcongr]
  exact summable_hilbertSchmidtNorm_sq_multiquadratic_iff h₁ h₂

/-- **Proposition 3.4 (Gaussian measure equivalence on $L^2(\mathbb{S}^d; \mathbb{R}^2)$)** with
harmonic-mode covariance operators `multiquadraticModeOp`. -/
theorem measureEquiv_multiquadraticMode_iff {d : ℕ}
    {α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ : ℝ}
    (h₁ : IsValidMultiquadraticParams d α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁)
    (h₂ : IsValidMultiquadraticParams d α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂)
    [MeasurableSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))]
    [BorelSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))]
    {P₁ P₂ : Measure (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))} [IsGaussian P₁] [IsGaussian P₂]
    (hmean₁ : P₁[id] = 0) (hmean₂ : P₂[id] = 0)
    (hcov₁ : centeredCovarianceOperator P₁ =
      schoenbergCovOp d (multiquadraticModeOp d · α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁))
    (hcov₂ : centeredCovarianceOperator P₂ =
      schoenbergCovOp d (multiquadraticModeOp d · α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂)) :
    MeasureEquiv P₁ P₂ ↔
      MultiquadraticEquivParams α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ := by
  have hd2 : 2 ≤ d := ((IsValidMultiquadraticParams_def _ _ _ _ _ _ _).mp h₁).1
  have hd : 1 ≤ d := by omega
  rw [measureEquiv_iff_summable_hilbertSchmidtNorm_sq_of_finiteDimensional hd
    (isStrictlyPositiveSchoenbergOperatorSeq_multiquadraticMode h₁)
    (isStrictlyPositiveSchoenbergOperatorSeq_multiquadraticMode h₂) hmean₁ hmean₂ hcov₁ hcov₂]
  simp only [ContinuousLinearMap.one_def]
  exact summable_hilbertSchmidtNorm_sq_multiquadraticMode_iff h₁ h₂

/-- **Proposition 3.4 (Gaussian measure equivalence on $L^2(\mathbb{S}^d; \mathbb{R}^2)$)** with
unnormalized Schoenberg operators `multiquadraticSchoenbergOp`. -/
theorem measureEquiv_multiquadraticSchoenberg_iff {d : ℕ}
    {α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ : ℝ}
    (h₁ : IsValidMultiquadraticParams d α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁)
    (h₂ : IsValidMultiquadraticParams d α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂)
    [MeasurableSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))]
    [BorelSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))]
    {P₁ P₂ : Measure (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))} [IsGaussian P₁] [IsGaussian P₂]
    (hmean₁ : P₁[id] = 0) (hmean₂ : P₂[id] = 0)
    (hcov₁ : centeredCovarianceOperator P₁ =
      schoenbergCovOp d (multiquadraticSchoenbergOp d · α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁))
    (hcov₂ : centeredCovarianceOperator P₂ =
      schoenbergCovOp d (multiquadraticSchoenbergOp d · α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂)) :
    MeasureEquiv P₁ P₂ ↔
      MultiquadraticEquivParams α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ := by
  have hd2 : 2 ≤ d := ((IsValidMultiquadraticParams_def _ _ _ _ _ _ _).mp h₁).1
  have hd : 1 ≤ d := by omega
  rw [measureEquiv_iff_summable_hilbertSchmidtNorm_sq_of_finiteDimensional hd
    (isStrictlyPositiveSchoenbergOperatorSeq_multiquadratic h₁)
    (isStrictlyPositiveSchoenbergOperatorSeq_multiquadratic h₂) hmean₁ hmean₂ hcov₁ hcov₂]
  simp_rw [← posOpInvSqrt_eq_cfc_sqrt_inverse]
  simp only [ContinuousLinearMap.one_def, MultiquadraticEquivParams_def]
  exact summable_hilbertSchmidtNorm_sq_multiquadratic_iff h₁ h₂

/-- **Proposition 3.4 (`hilbertGaussian` instantiation)**: equivalence of canonical centered
multiquadratic `hilbertGaussian` Borel measures on $L^2(\mathbb{S}^d; \mathbb{R}^2)$. -/
theorem measureEquiv_hilbertGaussian_multiquadratic_iff {d : ℕ}
    {α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ : ℝ}
    (h₁ : IsValidMultiquadraticParams d α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁)
    (h₂ : IsValidMultiquadraticParams d α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂)
    [MeasurableSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))]
    [BorelSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))] :
    MeasureEquiv
      (@hilbertGaussian (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d)) _ _ _
        (secondCountableTopology_lp_sphere d) _ _
        (0 : Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))
        (schoenbergCovOp d (multiquadraticModeOp d · α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁)))
      (@hilbertGaussian (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d)) _ _ _
        (secondCountableTopology_lp_sphere d) _ _
        (0 : Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))
        (schoenbergCovOp d (multiquadraticModeOp d · α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂))) ↔
      MultiquadraticEquivParams α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ := by
  have hd2 : 2 ≤ d := ((IsValidMultiquadraticParams_def _ _ _ _ _ _ _).mp h₁).1
  have hd : 1 ≤ d := by omega
  have : SecondCountableTopology (Lp Vec2 2 (σₛ d)) := secondCountableTopology_lp_sphere d
  have hb₁ := isStrictlyPositiveSchoenbergOperatorSeq_multiquadraticMode h₁
  have hb₂ := isStrictlyPositiveSchoenbergOperatorSeq_multiquadraticMode h₂
  let B₁ := schoenbergCovOp d (multiquadraticModeOp d · α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁)
  let B₂ := schoenbergCovOp d (multiquadraticModeOp d · α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂)
  have hpos₁ : B₁.IsPositive :=
    isPositive_schoenbergCovOp d hb₁.isPositive
      (summable_schoenbergCovOp_term hd hb₁.toIsSchoenbergOperatorSeq)
  have hpos₂ : B₂.IsPositive :=
    isPositive_schoenbergCovOp d hb₂.isPositive
      (summable_schoenbergCovOp_term hd hb₂.toIsSchoenbergOperatorSeq)
  exact measureEquiv_multiquadraticMode_iff h₁ h₂
    (integral_id_hilbertGaussian 0 B₁) (integral_id_hilbertGaussian 0 B₂)
    (centeredCovarianceOperator_hilbertGaussian 0 hpos₁
      (schoenbergCovOp_mem_traceClass hd hb₁.toIsSchoenbergOperatorSeq))
    (centeredCovarianceOperator_hilbertGaussian 0 hpos₂
      (schoenbergCovOp_mem_traceClass hd hb₂.toIsSchoenbergOperatorSeq))

private lemma inner_isotropicSchoenbergOp_eq_double_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → Vec2} (hZ : IsIsotropicSphericalField P d Z)
    (l₀ : ℕ) (v u : Vec2) :
    ⟪isotropicSchoenbergOp P hd Z l₀ v, u⟫ =
      ∫ x : 𝕊 d, sphericalHarmonicBasisFun d l₀ ⟨0, one_le_sphericalHarmonicDim hd l₀⟩ x *
        ∫ y : 𝕊 d, sphericalHarmonicBasisFun d l₀ ⟨0, one_le_sphericalHarmonicDim hd l₀⟩ y *
          ⟪crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω y) v, u⟫ ∂(σₛ d) ∂(σₛ d) := by
  let m₀ : Fin (sphericalHarmonicDim d l₀) := ⟨0, one_le_sphericalHarmonicDim hd l₀⟩
  let Y₀ := sphericalHarmonicBasisFun d l₀ m₀
  have hb := isSchoenbergOperatorSeq_isotropicSchoenbergOp hd hZ
  have : IsProbabilityMeasure (σₛ d) :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hinner_y (x : 𝕊 d) :
      (∫ y : 𝕊 d, Y₀ y * ⟪crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω y) v, u⟫ ∂(σₛ d)) =
        Y₀ x * ⟪isotropicSchoenbergOp P hd Z l₀ v, u⟫ := by
    let F (l : ℕ) (y : 𝕊 d) : ℝ := Y₀ y *
      ∑ m : Fin (sphericalHarmonicDim d l),
        sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y *
          ⟪isotropicSchoenbergOp P hd Z l v, u⟫
    have hsum_y (y : 𝕊 d) :
        HasSum (fun l : ℕ ↦ F l y)
          (Y₀ y * ⟪crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω y) v, u⟫) := by
      have hcov := crossCovOp_eq_tsum_sphericalHarmonic hd hZ x y
      have hsc : HasSum (fun l : ℕ ↦ ∑ m : Fin (sphericalHarmonicDim d l),
          sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y *
            ⟪isotropicSchoenbergOp P hd Z l v, u⟫)
          ⟪crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω y) v, u⟫ := by
        have hraw := (innerSL ℝ u).hasSum ((ContinuousLinearMap.apply ℝ Vec2 v).hasSum hcov)
        simp only [innerSL_apply_apply, ContinuousLinearMap.apply_apply, map_sum, smul_apply,
          inner_smul_right] at hraw
        rw [real_inner_comm]
        exact hraw.congr_fun fun l ↦ Finset.sum_congr rfl fun m _ ↦ by
          rw [real_inner_comm _ u]
      exact (hsc.mul_left (Y₀ y)).congr_fun fun _ ↦ rfl
    have hF_bd (l : ℕ) (y : 𝕊 d) :
        ‖F l y‖ ≤ ‖Y₀‖ * (‖v‖ * ‖u‖) *
          ((sphericalHarmonicDim d l : ℝ) * (isotropicSchoenbergOp P hd Z l).operatorTrace) := by
      have hcs : |∑ m : Fin (sphericalHarmonicDim d l),
          sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y| ≤
          (sphericalHarmonicDim d l : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsq : ∑ m : Fin (sphericalHarmonicDim d l),
            |sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y| ≤
            (1 / 2 : ℝ) * ∑ m : Fin (sphericalHarmonicDim d l),
              (sphericalHarmonicBasisFun d l m x ^ 2 + sphericalHarmonicBasisFun d l m y ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [abs_mul]
          nlinarith [sq_nonneg (|sphericalHarmonicBasisFun d l m x| -
            |sphericalHarmonicBasisFun d l m y|), sq_abs (sphericalHarmonicBasisFun d l m x),
            sq_abs (sphericalHarmonicBasisFun d l m y)]
        rw [Finset.sum_add_distrib, sum_sphericalHarmonicBasisFun_sq hd l x,
          sum_sphericalHarmonicBasisFun_sq hd l y] at hsq
        linarith
      have hbi : |⟪isotropicSchoenbergOp P hd Z l v, u⟫| ≤
          (isotropicSchoenbergOp P hd Z l).operatorTrace * (‖v‖ * ‖u‖) := by
        have h1 : |⟪isotropicSchoenbergOp P hd Z l v, u⟫| ≤
            ‖isotropicSchoenbergOp P hd Z l‖ * ‖v‖ * ‖u‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right ((isotropicSchoenbergOp P hd Z l).le_opNorm v)
              (norm_nonneg _))
        have h2 := norm_le_operatorTrace_of_isPositive (hb.isPositive l) (hb.mem_traceClass l)
        rw [mul_assoc] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg (norm_nonneg v) (norm_nonneg u)))
      have hsum_fact :
          ∑ m : Fin (sphericalHarmonicDim d l),
            sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y *
              ⟪isotropicSchoenbergOp P hd Z l v, u⟫ =
          (∑ m : Fin (sphericalHarmonicDim d l),
            sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y) *
              ⟪isotropicSchoenbergOp P hd Z l v, u⟫ := (Finset.sum_mul _ _ _).symm
      dsimp only [F]; rw [hsum_fact, Real.norm_eq_abs, abs_mul, abs_mul]
      calc |Y₀ y| *
            (|∑ m : Fin (sphericalHarmonicDim d l),
                sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y| *
              |⟪isotropicSchoenbergOp P hd Z l v, u⟫|)
        _ ≤ ‖Y₀‖ * ((sphericalHarmonicDim d l : ℝ) *
              ((isotropicSchoenbergOp P hd Z l).operatorTrace * (‖v‖ * ‖u‖))) :=
            mul_le_mul (Y₀.norm_coe_le_norm y)
              (mul_le_mul hcs hbi (abs_nonneg _) (Nat.cast_nonneg _))
              (by positivity) (norm_nonneg _)
        _ = ‖Y₀‖ * (‖v‖ * ‖u‖) *
              ((sphericalHarmonicDim d l : ℝ) *
                (isotropicSchoenbergOp P hd Z l).operatorTrace) := by ring
    have hF_int (l : ℕ) : Integrable (F l) (σₛ d) := by
      have ht (s : Finset (Fin (sphericalHarmonicDim d l))) :
          Continuous (fun y : 𝕊 d ↦ ∑ m ∈ s,
            sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y *
              ⟪isotropicSchoenbergOp P hd Z l v, u⟫) := by
        classical
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact Continuous.add ((continuous_const.mul
              (sphericalHarmonicBasisFun d l a).continuous).mul continuous_const) ih
      have hm : Continuous (F l) := Y₀.continuous.mul (ht Finset.univ)
      exact (integrable_const _).mono' hm.aestronglyMeasurable (ae_of_all _ (hF_bd l))
    have hF_summ : Summable fun l : ℕ ↦ ∫ y : 𝕊 d, ‖F l y‖ ∂(σₛ d) := by
      refine (hb.summable_dim_mul_trace.mul_left (‖Y₀‖ * (‖v‖ * ‖u‖))).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun l ↦ ?_
      exact (integral_mono (hF_int l).norm (integrable_const _) (hF_bd l)).trans_eq
        (by simp [integral_const, probReal_univ])
    have hts := integral_tsum_of_summable_integral_norm hF_int hF_summ
    rw [show (∫ y : 𝕊 d, Y₀ y * ⟪crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω y) v, u⟫ ∂(σₛ d)) =
        ∫ y : 𝕊 d, ∑' l : ℕ, F l y ∂(σₛ d) from
        integral_congr_ae (ae_of_all _ fun y ↦ (hsum_y y).tsum_eq.symm), ← hts]
    have hterm (l : ℕ) :
        (∫ y : 𝕊 d, F l y ∂(σₛ d)) =
          if l = l₀ then Y₀ x * ⟪isotropicSchoenbergOp P hd Z l₀ v, u⟫ else 0 := by
      have hmi (m : Fin (sphericalHarmonicDim d l)) :
          Integrable (fun y : 𝕊 d ↦
            Y₀ y * (sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y *
              ⟪isotropicSchoenbergOp P hd Z l v, u⟫)) (σₛ d) := by
        have hcont : Continuous (fun y : 𝕊 d ↦
            Y₀ y * (sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y *
              ⟪isotropicSchoenbergOp P hd Z l v, u⟫)) :=
          Y₀.continuous.mul
            ((continuous_const.mul (sphericalHarmonicBasisFun d l m).continuous).mul
              continuous_const)
        refine (integrable_const (‖Y₀‖ * (‖sphericalHarmonicBasisFun d l m‖ *
          ‖sphericalHarmonicBasisFun d l m‖ *
          |⟪isotropicSchoenbergOp P hd Z l v, u⟫|))).mono'
          hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        exact mul_le_mul (Y₀.norm_coe_le_norm y)
          (mul_le_mul (mul_le_mul ((sphericalHarmonicBasisFun d l m).norm_coe_le_norm x)
            ((sphericalHarmonicBasisFun d l m).norm_coe_le_norm y)
            (abs_nonneg _) (norm_nonneg _))
            le_rfl (abs_nonneg _) (by positivity)) (by positivity) (norm_nonneg _)
      simp_rw [F, Finset.mul_sum]
      rw [integral_finsetSum _ fun m _ ↦ hmi m]
      have horth (m : Fin (sphericalHarmonicDim d l)) :
          (∫ y : 𝕊 d, Y₀ y * (sphericalHarmonicBasisFun d l m x *
              sphericalHarmonicBasisFun d l m y * ⟪isotropicSchoenbergOp P hd Z l v, u⟫) ∂(σₛ d)) =
            (sphericalHarmonicBasisFun d l m x * ⟪isotropicSchoenbergOp P hd Z l v, u⟫) *
              ∫ y : 𝕊 d, Y₀ y * sphericalHarmonicBasisFun d l m y ∂(σₛ d) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      simp_rw [horth]
      dsimp only [Y₀]
      simp_rw [integral_sphericalHarmonicBasisFun_mul d l₀ l m₀]
      by_cases hl : l = l₀
      · subst hl; simp only [↓reduceIte]; rw [Finset.sum_eq_single m₀]
        · simp
        · intro m _ hm
          rw [ite_eq_right (fun heq ↦ hm (by cases heq; rfl)), mul_zero]
        · intro hm; exact (hm (Finset.mem_univ m₀)).elim
      · simp only [hl, ↓reduceIte]; refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [ite_eq_right (fun heq ↦ hl (by cases heq; rfl)), mul_zero]
    simp_rw [hterm, tsum_ite_eq]
  change ⟪isotropicSchoenbergOp P hd Z l₀ v, u⟫ =
    ∫ x : 𝕊 d, Y₀ x * ∫ y : 𝕊 d, Y₀ y *
      ⟪crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω y) v, u⟫ ∂(σₛ d) ∂(σₛ d)
  symm
  refine (integral_congr_ae (ae_of_all _ fun x ↦ congrArg (Y₀ x * ·) (hinner_y x))).trans ?_
  rw [show (fun x : 𝕊 d ↦ Y₀ x * (Y₀ x * ⟪isotropicSchoenbergOp P hd Z l₀ v, u⟫)) =
      fun x ↦ (Y₀ x * Y₀ x) * ⟪isotropicSchoenbergOp P hd Z l₀ v, u⟫ from funext fun _ ↦ by ring,
    integral_mul_const]
  dsimp only [Y₀]
  rw [integral_sphericalHarmonicBasisFun_mul d l₀ l₀ m₀ m₀]
  simp

private lemma crossCovOp_eq_of_entry_eq
    {ΩA ΩB : Type*} [MeasurableSpace ΩA] [MeasurableSpace ΩB]
    {PA : Measure ΩA} {PB : Measure ΩB}
    {d : ℕ} (ZA : ΩA → 𝕊 d → Vec2) (ZB : ΩB → 𝕊 d → Vec2)
    (hmat : ∀ x y : 𝕊 d, ∀ i j : Fin 2,
      ⟪crossCovOp PA (fun ω ↦ ZA ω x) (fun ω ↦ ZA ω y) (EuclideanSpace.single j 1),
        EuclideanSpace.single i 1⟫ =
      ⟪crossCovOp PB (fun ω ↦ ZB ω x) (fun ω ↦ ZB ω y) (EuclideanSpace.single j 1),
        EuclideanSpace.single i 1⟫)
    (x y : 𝕊 d) :
    crossCovOp PA (fun ω ↦ ZA ω x) (fun ω ↦ ZA ω y) =
      crossCovOp PB (fun ω ↦ ZB ω x) (fun ω ↦ ZB ω y) := by
  have hsum_vec (v : Vec2) : v = ∑ i : Fin 2, v i • EuclideanSpace.single i 1 := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_two, EuclideanSpace.single]
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  conv_lhs => rw [hsum_vec v, hsum_vec u]
  conv_rhs => rw [hsum_vec v, hsum_vec u]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hmat x y i j]

private lemma isotropicSchoenbergOp_eq_of_crossCovOp_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {d : ℕ} (hd : 1 ≤ d) {Z₁ : Ω₁ → 𝕊 d → Vec2} {Z₂ : Ω₂ → 𝕊 d → Vec2}
    (hZ₁ : IsIsotropicSphericalField P₁ d Z₁) (hZ₂ : IsIsotropicSphericalField P₂ d Z₂)
    (hcov : ∀ x y : 𝕊 d, crossCovOp P₁ (fun ω ↦ Z₁ ω x) (fun ω ↦ Z₁ ω y) =
      crossCovOp P₂ (fun ω ↦ Z₂ ω x) (fun ω ↦ Z₂ ω y)) (l : ℕ) :
    isotropicSchoenbergOp P₁ hd Z₁ l = isotropicSchoenbergOp P₂ hd Z₂ l := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  rw [inner_isotropicSchoenbergOp_eq_double_integral hd hZ₁ l v u,
    inner_isotropicSchoenbergOp_eq_double_integral hd hZ₂ l v u]
  simp_rw [hcov]

/-- **Proposition 3.4 (Gaussian random field equivalence)**: for any two isotropic
$\mathbb{R}^2$-valued Gaussian random fields $Z^{(1)}, Z^{(2)}$ on $\mathbb{S}^d$ ($d \ge 2$) with
multiquadratic cross-covariance kernels `multiquadraticExactKernel`, their $L^2(\mathbb{S}^d;
\mathbb{R}^2)$ path laws are equivalent (`MeasureEquiv`) iff `MultiquadraticEquivParams` holds. -/
theorem measureEquiv_map_fieldPathLp_multiquadratic_iff
    {d : ℕ} {α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ : ℝ}
    (h₁ : IsValidMultiquadraticParams d α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁)
    (h₂ : IsValidMultiquadraticParams d α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [MeasurableSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))]
    [BorelSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))]
    {Z₁ : Ω₁ → 𝕊 d → EuclideanSpace ℝ (Fin 2)} {Z₂ : Ω₂ → 𝕊 d → EuclideanSpace ℝ (Fin 2)}
    (hZ₁ : IsIsotropicSphericalField P₁ d Z₁) (hZ₂ : IsIsotropicSphericalField P₂ d Z₂)
    [IsGaussian (P₁.map (fieldPathLp d Z₁))] [IsGaussian (P₂.map (fieldPathLp d Z₂))]
    (hR₁ : ∀ x y : 𝕊 d, ∀ i j : Fin 2,
      ⟪crossCovOp P₁ (fun ω ↦ Z₁ ω x) (fun ω ↦ Z₁ ω y) (EuclideanSpace.single j 1),
        EuclideanSpace.single i 1⟫ =
        multiquadraticExactKernel d α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ i j
          (Real.arccos ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
            (y : EuclideanSpace ℝ (Fin (d + 1)))⟫))
    (hR₂ : ∀ x y : 𝕊 d, ∀ i j : Fin 2,
      ⟪crossCovOp P₂ (fun ω ↦ Z₂ ω x) (fun ω ↦ Z₂ ω y) (EuclideanSpace.single j 1),
        EuclideanSpace.single i 1⟫ =
        multiquadraticExactKernel d α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ i j
          (Real.arccos ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
            (y : EuclideanSpace ℝ (Fin (d + 1)))⟫)) :
    MeasureEquiv (P₁.map (fieldPathLp d Z₁)) (P₂.map (fieldPathLp d Z₂)) ↔
      MultiquadraticEquivParams α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ := by
  have hd2 : 2 ≤ d := ((IsValidMultiquadraticParams_def _ _ _ _ _ _ _).mp h₁).1
  have hd : 1 ≤ d := by omega
  have : SecondCountableTopology (Lp Vec2 2 (σₛ d)) := secondCountableTopology_lp_sphere d
  obtain ⟨Ω₁', _, P₁', _, Z₁', hZ₁', -, -, hiso₁', -, -, hcov₁'⟩ :=
    exists_isotropicGaussianField_multiquadratic h₁
  obtain ⟨Ω₂', _, P₂', _, Z₂', hZ₂', -, -, hiso₂', -, -, hcov₂'⟩ :=
    exists_isotropicGaussianField_multiquadratic h₂
  have hmat₁ : ∀ x y : 𝕊 d, crossCovOp P₁ (fun ω ↦ Z₁ ω x) (fun ω ↦ Z₁ ω y) =
      crossCovOp P₁' (fun ω ↦ Z₁' ω x) (fun ω ↦ Z₁' ω y) :=
    crossCovOp_eq_of_entry_eq Z₁ Z₁' fun x y i j ↦ (hR₁ x y i j).trans (hcov₁' x y i j).symm
  have hmat₂ : ∀ x y : 𝕊 d, crossCovOp P₂ (fun ω ↦ Z₂ ω x) (fun ω ↦ Z₂ ω y) =
      crossCovOp P₂' (fun ω ↦ Z₂' ω x) (fun ω ↦ Z₂' ω y) :=
    crossCovOp_eq_of_entry_eq Z₂ Z₂' fun x y i j ↦ (hR₂ x y i j).trans (hcov₂' x y i j).symm
  have hiso₁ : isotropicSchoenbergOp P₁ hd Z₁ =
      fun l ↦ multiquadraticModeOp d l α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ := by
    funext l
    rw [isotropicSchoenbergOp_eq_of_crossCovOp_eq hd hZ₁ hZ₁' hmat₁ l]
    exact congrFun hiso₁' l
  have hiso₂ : isotropicSchoenbergOp P₂ hd Z₂ =
      fun l ↦ multiquadraticModeOp d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ := by
    funext l
    rw [isotropicSchoenbergOp_eq_of_crossCovOp_eq hd hZ₂ hZ₂' hmat₂ l]
    exact congrFun hiso₂' l
  have hmean₁ : (P₁.map (fieldPathLp d Z₁))[id] = 0 := by
    rw [integral_map (memLp_fieldPathLp hZ₁).aestronglyMeasurable.aemeasurable
      aestronglyMeasurable_id]
    exact integral_fieldPathLp_eq_zero hZ₁
  have hmean₂ : (P₂.map (fieldPathLp d Z₂))[id] = 0 := by
    rw [integral_map (memLp_fieldPathLp hZ₂).aestronglyMeasurable.aemeasurable
      aestronglyMeasurable_id]
    exact integral_fieldPathLp_eq_zero hZ₂
  have hcov₁ := centeredCovarianceOperator_map_fieldPathLp_eq_schoenbergCovOp hd hZ₁
  have hcov₂ := centeredCovarianceOperator_map_fieldPathLp_eq_schoenbergCovOp hd hZ₂
  rw [hiso₁] at hcov₁; rw [hiso₂] at hcov₂
  exact measureEquiv_multiquadraticMode_iff h₁ h₂ hmean₁ hmean₂ hcov₁ hcov₂

/-- **Counterexample for literal Eq. (7) and unscaled spherical-harmonic addition identity**:
at $d = 2$, the unscaled identity $C_l^{(1/2)}(\langle x, y \rangle) = \sum_{m=1}^{h(l)}
\mathcal{Y}_{l,m}(x)\mathcal{Y}_{l,m}(y)$ fails already at $l = 1$ and $x = y$ ($1 \ne 3$), and
for the genuine $\mathbb{R}^2$-valued isotropic Gaussian field $Z$ on $\mathbb{S}^2$ with valid
multiquadratic parameters $(\alpha_{11}, \alpha_{22}, \alpha_{12}, \rho_{12}, \sigma_1, \sigma_2) =
(1/2, 1/2, 1/4, 1/2, 1, 1)$ at $x = y = e_0$, the true $(0,0)$-variance is $1$ whereas the
unscaled Eq. (7) sum $\sum_{l=0}^\infty C_l^{(1/2)}(1)\langle b_l e_0, e_0 \rangle$ is strictly
less than $1$ (bounded above by $2/3$). -/
theorem gegenbauer_literal_eq7_d2_counterexample :
    (∀ x : 𝕊 2,
      (Polynomial.gegenbauerPoly ℝ ((((2 : ℕ) : ℝ) - 1) / 2) 1).eval
          ⟪(x : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫ = 1 ∧
        (∑ m : Fin (sphericalHarmonicDim 2 1),
          sphericalHarmonicBasisFun 2 1 m x * sphericalHarmonicBasisFun 2 1 m x) = 3 ∧
        (Polynomial.gegenbauerPoly ℝ ((((2 : ℕ) : ℝ) - 1) / 2) 1).eval
            ⟪(x : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫ ≠
          ∑ m : Fin (sphericalHarmonicDim 2 1),
            sphericalHarmonicBasisFun 2 1 m x * sphericalHarmonicBasisFun 2 1 m x) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Ω → 𝕊 2 → EuclideanSpace ℝ (Fin 2)) (x₀ : 𝕊 2),
      IsIsotropicSphericalField P 2 Z ∧
      IsGaussian (P.map fun ω ↦ Z ω x₀) ∧
      Summable (fun l : ℕ ↦
        (Polynomial.gegenbauerPoly ℝ ((((2 : ℕ) : ℝ) - 1) / 2) l).eval
            ⟪(x₀ : EuclideanSpace ℝ (Fin 3)), (x₀ : EuclideanSpace ℝ (Fin 3))⟫ •
          isotropicSchoenbergOp P (by decide : 1 ≤ 2) Z l) ∧
      ⟪crossCovOp P (fun ω ↦ Z ω x₀) (fun ω ↦ Z ω x₀) (EuclideanSpace.single 0 1),
        EuclideanSpace.single 0 1⟫ = 1 ∧
      ⟪(∑' l : ℕ,
          (Polynomial.gegenbauerPoly ℝ ((((2 : ℕ) : ℝ) - 1) / 2) l).eval
              ⟪(x₀ : EuclideanSpace ℝ (Fin 3)), (x₀ : EuclideanSpace ℝ (Fin 3))⟫ •
            isotropicSchoenbergOp P (by decide : 1 ≤ 2) Z l)
          (EuclideanSpace.single 0 1),
        EuclideanSpace.single 0 1⟫ ≤ 2 / 3 ∧
      (∑' l : ℕ,
        (Polynomial.gegenbauerPoly ℝ ((((2 : ℕ) : ℝ) - 1) / 2) l).eval
            ⟪(x₀ : EuclideanSpace ℝ (Fin 3)), (x₀ : EuclideanSpace ℝ (Fin 3))⟫ •
          isotropicSchoenbergOp P (by decide : 1 ≤ 2) Z l) ≠
        crossCovOp P (fun ω ↦ Z ω x₀) (fun ω ↦ Z ω x₀) := by
  have hdim2 (l : ℕ) : sphericalHarmonicDim 2 l = 2 * l + 1 := by
    have h := mul_sphericalHarmonicDim_eq (by decide : 2 ≤ 2) l
    simpa [Nat.choose_self] using h
  have hgeg1 (l : ℕ) :
      (Polynomial.gegenbauerPoly ℝ ((((2 : ℕ) : ℝ) - 1) / 2) l).eval 1 = 1 := by
    rw [Polynomial.eval_one_gegenbauerPoly,
      show (l : ℝ) + 2 * ((((2 : ℕ) : ℝ) - 1) / 2) - 1 = (l : ℝ) by norm_num,
      Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
  have hpart1 : ∀ x : 𝕊 2,
      (Polynomial.gegenbauerPoly ℝ ((((2 : ℕ) : ℝ) - 1) / 2) 1).eval
          ⟪(x : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫ = 1 ∧
        (∑ m : Fin (sphericalHarmonicDim 2 1),
          sphericalHarmonicBasisFun 2 1 m x * sphericalHarmonicBasisFun 2 1 m x) = 3 ∧
        (Polynomial.gegenbauerPoly ℝ ((((2 : ℕ) : ℝ) - 1) / 2) 1).eval
            ⟪(x : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫ ≠
          ∑ m : Fin (sphericalHarmonicDim 2 1),
            sphericalHarmonicBasisFun 2 1 m x * sphericalHarmonicBasisFun 2 1 m x := by
    intro x
    have hxx : ⟪(x : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, one_pow]
    have hsum3 : (∑ m : Fin (sphericalHarmonicDim 2 1),
        sphericalHarmonicBasisFun 2 1 m x * sphericalHarmonicBasisFun 2 1 m x) = 3 := by
      simp_rw [← sq]
      rw [sum_sphericalHarmonicBasisFun_sq (by decide : 1 ≤ 2) 1 x, hdim2 1]
      norm_num
    have hg : (Polynomial.gegenbauerPoly ℝ ((((2 : ℕ) : ℝ) - 1) / 2) 1).eval
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫ = 1 := by
      rw [hxx]; exact hgeg1 1
    refine ⟨hg, hsum3, ?_⟩
    rw [hg, hsum3]; norm_num
  have hpar : IsValidMultiquadraticParams 2 (1 / 2) (1 / 2) (1 / 4) (1 / 2) 1 1 :=
    multiquadratic_d2_ne_literal_counterexample.1
  let _ : MeasurableSpace (Lp Vec2 2 (σₛ 2)) := borel _
  let _ : BorelSpace (Lp Vec2 2 (σₛ 2)) := ⟨rfl⟩
  obtain ⟨Ω, instM, P, instP, Z, hZ, -, -, hiso, hpt, -, hcov⟩ :=
    exists_isotropicGaussianField_multiquadratic hpar
  let x₀ : 𝕊 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hx₀ : ⟪(x₀ : EuclideanSpace ℝ (Fin 3)), (x₀ : EuclideanSpace ℝ (Fin 3))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x₀.2, one_pow]
  have hb := isSchoenbergOperatorSeq_isotropicSchoenbergOp (by decide : 1 ≤ 2) hZ
  have hnorm_sum : Summable (fun l : ℕ ↦
      ‖(Polynomial.gegenbauerPoly ℝ ((((2 : ℕ) : ℝ) - 1) / 2) l).eval
          ⟪(x₀ : EuclideanSpace ℝ (Fin 3)), (x₀ : EuclideanSpace ℝ (Fin 3))⟫ •
        isotropicSchoenbergOp P (by decide : 1 ≤ 2) Z l‖) := by
    have hbdd : Summable (fun l : ℕ ↦
        (isotropicSchoenbergOp P (by decide : 1 ≤ 2) Z l).operatorTrace) :=
      hb.summable_dim_mul_trace.of_nonneg_of_le
        (fun l ↦ operatorTrace_nonneg_of_isPositive (hb.isPositive l))
        fun l ↦ by
          have h1 : (1 : ℝ) ≤ (sphericalHarmonicDim 2 l : ℝ) := by
            exact_mod_cast one_le_sphericalHarmonicDim (by decide : 1 ≤ 2) l
          nlinarith [operatorTrace_nonneg_of_isPositive (hb.isPositive l)]
    refine hbdd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun l ↦ ?_
    rw [hx₀, hgeg1 l, one_smul]
    exact norm_le_operatorTrace_of_isPositive (hb.isPositive l) (hb.mem_traceClass l)
  have hsumm := hnorm_sum.of_norm
  have hentry (l : ℕ) :
      ⟪isotropicSchoenbergOp P (by decide : 1 ≤ 2) Z l (EuclideanSpace.single 0 1),
        EuclideanSpace.single 0 1⟫ = (2 * (l : ℝ) + 1)⁻¹ * (2⁻¹ : ℝ) ^ (l + 1) := by
    rw [congrFun hiso l, multiquadraticModeOp_def, smul_apply, real_inner_smul_left,
      hdim2 l, inner_multiquadraticSchoenbergOp_single, multiquadraticSchoenbergEntry_def,
      multiquadraticAlpha_zero_zero, multiquadraticRho_zero_zero, multiquadraticSigma_zero]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      show 2 + l - 2 = l by omega, Nat.choose_self]
    rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one, ← inv_eq_one_div (2 : ℝ), pow_succ']
    ring
  have hgeom_half : HasSum (fun l : ℕ ↦ (2⁻¹ : ℝ) ^ (l + 1)) 1 := by
    have h : HasSum (fun l : ℕ ↦ (2⁻¹ : ℝ) ^ (l + 1)) ((1 / 2 : ℝ) * 2) :=
      (hasSum_geometric_two.mul_left (1 / 2 : ℝ)).congr_fun fun l ↦ by
        rw [← inv_eq_one_div (2 : ℝ), pow_succ', mul_comm]
    simpa only [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using h
  have hcov1 : ⟪crossCovOp P (fun ω ↦ Z ω x₀) (fun ω ↦ Z ω x₀) (EuclideanSpace.single 0 1),
      EuclideanSpace.single 0 1⟫ = 1 := by
    rw [hcov x₀ x₀ 0 0]
    have hmode := hasSum_multiquadraticMode_gegenbauer (by decide : 2 ≤ 2)
      (1 / 2) (1 / 2) (1 / 4) (1 / 2) 1 1
      (by norm_num) (by norm_num) (by norm_num) x₀ x₀ 0 0
    have hmode' : HasSum (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1))
        (multiquadraticExactKernel 2 (1 / 2) (1 / 2) (1 / 4) (1 / 2) 1 1 0 0
          (Real.arccos ⟪(x₀ : EuclideanSpace ℝ (Fin 3)), (x₀ : EuclideanSpace ℝ (Fin 3))⟫)) := by
      refine hmode.congr_fun fun n ↦ ?_
      have hne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      have hfrac : (2 * (n : ℝ) + ((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) - 1) =
          2 * (n : ℝ) + 1 := by norm_num; ring
      rw [hx₀, hgeg1 n, ← congrFun hiso n, hentry n, hfrac, mul_one]
      field_simp [hne]
    exact hmode'.unique hgeom_half
  have heval_tsum :
      ⟪(∑' l : ℕ,
          (Polynomial.gegenbauerPoly ℝ ((((2 : ℕ) : ℝ) - 1) / 2) l).eval
              ⟪(x₀ : EuclideanSpace ℝ (Fin 3)), (x₀ : EuclideanSpace ℝ (Fin 3))⟫ •
            isotropicSchoenbergOp P (by decide : 1 ≤ 2) Z l)
          (EuclideanSpace.single 0 1),
        EuclideanSpace.single 0 1⟫ =
        ∑' l : ℕ, (2 * (l : ℝ) + 1)⁻¹ * (2⁻¹ : ℝ) ^ (l + 1) := by
    let ev : (Vec2 →L[ℝ] Vec2) →L[ℝ] ℝ :=
      (innerSL ℝ (EuclideanSpace.single 0 1 : Vec2)).comp
        (ContinuousLinearMap.apply ℝ Vec2 (EuclideanSpace.single 0 1 : Vec2))
    have hev := ev.map_tsum hsumm
    rw [real_inner_comm]
    change ev (∑' l : ℕ, _) = _
    rw [hev]
    refine tsum_congr fun l ↦ ?_
    dsimp only [ev, comp_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply]
    rw [real_inner_comm, smul_apply, real_inner_smul_left, hx₀, hgeg1 l, one_mul, hentry l]
  have hsumm_term : Summable fun l : ℕ ↦ (2 * (l : ℝ) + 1)⁻¹ * (2⁻¹ : ℝ) ^ (l + 1) := by
    refine hgeom_half.summable.of_nonneg_of_le (fun l ↦ ?_) fun l ↦ ?_
    · positivity
    · have hinv : (2 * (l : ℝ) + 1)⁻¹ ≤ 1 := by
        refine inv_le_one_of_one_le₀ ?_
        linarith [Nat.cast_nonneg (α := ℝ) l]
      calc (2 * (l : ℝ) + 1)⁻¹ * (2⁻¹ : ℝ) ^ (l + 1)
        _ ≤ 1 * (2⁻¹ : ℝ) ^ (l + 1) := mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = (2⁻¹ : ℝ) ^ (l + 1) := one_mul _
  have hle_two_thirds : (∑' l : ℕ, (2 * (l : ℝ) + 1)⁻¹ * (2⁻¹ : ℝ) ^ (l + 1)) ≤ 2 / 3 := by
    rw [hsumm_term.tsum_eq_zero_add]
    have h0 : (2 * ((0 : ℕ) : ℝ) + 1)⁻¹ * (2⁻¹ : ℝ) ^ (0 + 1) = 1 / 2 := by norm_num
    have hmaj : HasSum (fun l : ℕ ↦ (1 / 12 : ℝ) * (2⁻¹ : ℝ) ^ l) (1 / 6) := by
      have h : HasSum (fun l : ℕ ↦ (1 / 12 : ℝ) * (2⁻¹ : ℝ) ^ l) ((1 / 12 : ℝ) * 2) :=
        (hasSum_geometric_two.mul_left (1 / 12 : ℝ)).congr_fun fun l ↦ by rw [inv_eq_one_div]
      simpa only [show (1 / 12 : ℝ) * 2 = 1 / 6 by norm_num] using h
    have htail : (∑' l : ℕ, (2 * ((l + 1 : ℕ) : ℝ) + 1)⁻¹ * (2⁻¹ : ℝ) ^ (l + 1 + 1)) ≤
        ∑' l : ℕ, (1 / 12 : ℝ) * (2⁻¹ : ℝ) ^ l := by
      refine (hsumm_term.comp_injective Nat.succ_injective).tsum_le_tsum (fun l ↦ ?_)
        hmaj.summable
      have h3 : (2 * ((l + 1 : ℕ) : ℝ) + 1)⁻¹ ≤ 1 / 3 := by
        rw [one_div]; refine inv_anti₀ (by norm_num) ?_
        push_cast; linarith
      rw [show (l + 1 + 1 : ℕ) = l + 2 by omega, pow_add]
      calc (2 * ((l + 1 : ℕ) : ℝ) + 1)⁻¹ * ((2⁻¹ : ℝ) ^ l * (2⁻¹ : ℝ) ^ 2)
        _ ≤ (1 / 3 : ℝ) * ((2⁻¹ : ℝ) ^ l * (2⁻¹ : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (1 / 12 : ℝ) * (2⁻¹ : ℝ) ^ l := by ring
    rw [h0, hmaj.tsum_eq] at *
    linarith
  have hne : (∑' l : ℕ,
      (Polynomial.gegenbauerPoly ℝ ((((2 : ℕ) : ℝ) - 1) / 2) l).eval
          ⟪(x₀ : EuclideanSpace ℝ (Fin 3)), (x₀ : EuclideanSpace ℝ (Fin 3))⟫ •
        isotropicSchoenbergOp P (by decide : 1 ≤ 2) Z l) ≠
      crossCovOp P (fun ω ↦ Z ω x₀) (fun ω ↦ Z ω x₀) := by
    intro heq
    have hval := congrArg (fun T : Vec2 →L[ℝ] Vec2 ↦
      ⟪T (EuclideanSpace.single 0 1), EuclideanSpace.single 0 1⟫) heq
    rw [heval_tsum, hcov1] at hval
    linarith
  exact ⟨hpart1, Ω, instM, P, instP, Z, x₀, hZ, hpt x₀, hsumm, hcov1,
    heval_tsum.le.trans hle_two_thirds, hne⟩

end Papers.arxiv_2511_23008
