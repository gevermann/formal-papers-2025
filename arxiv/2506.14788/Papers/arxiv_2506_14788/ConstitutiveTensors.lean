module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Mamun Miah, Ryuhei Wakida, Masato
   Kimura, "Energy-consistent dynamic fracture phase field models: unilateral constraints and
   finite element simulations", arXiv:2506.14788 (v1), https://arxiv.org/abs/2506.14788.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.TensorInvariants
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constitutive Elasticity Tensors, Unilateral Stress Split, and Pointwise Energy Calculus

Formalizes the continuum-mechanics constitutive laws, isotropic coercivity, unilateral
expansion/shear–compression decomposition, and time-derivative energy density identities of
Sections 2 and 3 of Miah, Wakida, and Kimura (`arXiv:2506.14788v1`).

## Main declarations

* `Papers.«arxiv-2506.14788».pointwiseStrain`, `Papers.«arxiv-2506.14788».pointwiseDiv`:
  pointwise linearized symmetric strain `e[u](x)` and divergence `div u(x)`.
* `Papers.«arxiv-2506.14788».IsCoerciveElasticityTensor`,
  `Papers.«arxiv-2506.14788».elasticStress`, `Papers.«arxiv-2506.14788».elasticEnergyDensity`,
  `Papers.«arxiv-2506.14788».damagedStress`: fourth-order elasticity tensor coercivity,
  stress `σ[u] = C e[u]`, elastic energy density `W(u) = σ[u] : e[u]`, and damaged stress
  `σ[u, z] = (1 - z)² σ[u]`.
* `Papers.«arxiv-2506.14788».isotropicStress`,
  `Papers.«arxiv-2506.14788».isotropicStress_eq_applyMatrix`,
  `Papers.«arxiv-2506.14788».isCoerciveElasticityTensor_isotropic`: isotropic Hooke--Lamé
  stress `σ[u] = λ (div u) I + 2 μ e[u]` and coercivity with `c_* = 2 μ + d min(λ, 0) > 0`
  under `μ > 0` and `d λ + 2 μ > 0`.
* `Papers.«arxiv-2506.14788».bulkModulus`, `Papers.«arxiv-2506.14788».posPart`,
  `Papers.«arxiv-2506.14788».negPart`, `Papers.«arxiv-2506.14788».expansionShearStress`,
  `Papers.«arxiv-2506.14788».compressiveStress`,
  `Papers.«arxiv-2506.14788».isotropicStress_eq_expansionShear_sub_compressive`,
  `Papers.«arxiv-2506.14788».unilateralEnergyDensity`,
  `Papers.«arxiv-2506.14788».unilateralEnergyDensity_eq`,
  `Papers.«arxiv-2506.14788».unilateralDamagedStress`: unilateral decomposition
  `σ[u] = σ_+[u] - σ_-[u]`, driving energy density `W_+(u) = λ^* (div u)_+² + 2 μ |e_D[u]|²`,
  and damaged stress `σ†[u, z] = (1 - z)² σ_+[u] - σ_-[u]`.
* `Papers.«arxiv-2506.14788».hasDerivAt_half_damaged_inner`,
  `Papers.«arxiv-2506.14788».hasDerivAt_half_unilateral_inner`: exact pointwise time-derivative
  identities for `(1 / 2) σ[u(t), z(t)] : e[u(t)]` and `(1 / 2) σ†[u(t), z(t)] : e[u(t)]`.

## Source correspondence

* `Wave_NP-F-PFM-arXiv-v3.tex`:
  Section 2 (`\eqref{coercive}`, `\eqref{stress}`, `\eqref{Wu}`, `\eqref{suz}`, `\eqref{q1}`) and
  Section 3 (`\eqref{sigma3}`, `W_+(u)`, `\sigma^\dagger[u, z]`, `\eqref{q2}`).

## Formalization notes

None in this module (Section 4.2 discrepancies are documented in `BenchmarkAndErrata.lean` and
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2506_14788

open Elasticity Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Pointwise Kinematics and General Elasticity Tensors -/

section GeneralElasticity

variable {d : ℕ}

/-- Pointwise linearized symmetric strain tensor `e[u](x) = (1 / 2)(∇u(x) + (∇u(x))ᵀ)`. -/
noncomputable def pointwiseStrain
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)

theorem pointwiseStrain_def
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseStrain u x = Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := rfl

/-- The pointwise strain tensor `e[u](x)` is symmetric. -/
theorem isSymm_pointwiseStrain
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (pointwiseStrain u x).IsSymm :=
  Matrix.isSymm_infinitesimalStrain _

/-- Pointwise scalar divergence `div u(x) = tr(e[u](x))`. -/
noncomputable def pointwiseDiv
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (pointwiseStrain u x).trace

theorem pointwiseDiv_def
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseDiv u x = (pointwiseStrain u x).trace := rfl

/-- Pointwise divergence equals the trace of the Jacobian matrix `deformationMatrix u x`. -/
theorem pointwiseDiv_eq_trace_deformationMatrix
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseDiv u x = (Matrix.deformationMatrix u x).trace :=
  Matrix.trace_infinitesimalStrain _

/-- Uniform coercivity of a fourth-order elasticity tensor `C` on symmetric matrices:
`∃ c_* > 0` such that `⟪C ξ, ξ⟫ ≥ c_* ‖ξ‖²` for all symmetric `ξ ∈ ℝ^{d × d}`. -/
def IsCoerciveElasticityTensor (C : FourthOrderTensor (Fin d)) (cstar : ℝ) : Prop :=
  0 < cstar ∧ ∀ ξ : Matrix (Fin d) (Fin d) ℝ, ξ.IsSymm →
    cstar * ‖ξ‖ ^ 2 ≤ ⟪applyMatrix C ξ, ξ⟫_ℝ

theorem isCoerciveElasticityTensor_def (C : FourthOrderTensor (Fin d)) (cstar : ℝ) :
    IsCoerciveElasticityTensor C cstar =
      (0 < cstar ∧ ∀ ξ : Matrix (Fin d) (Fin d) ℝ, ξ.IsSymm →
        cstar * ‖ξ‖ ^ 2 ≤ ⟪applyMatrix C ξ, ξ⟫_ℝ) := rfl

@[simp]
theorem isCoerciveElasticityTensor_iff {C : FourthOrderTensor (Fin d)} {cstar : ℝ} :
    IsCoerciveElasticityTensor C cstar ↔
      0 < cstar ∧ ∀ ξ : Matrix (Fin d) (Fin d) ℝ, ξ.IsSymm →
        cstar * ‖ξ‖ ^ 2 ≤ ⟪applyMatrix C ξ, ξ⟫_ℝ := Iff.rfl

/-- Cauchy stress tensor `σ[e] = C e` associated with a fourth-order elasticity tensor `C`. -/
def elasticStress (C : FourthOrderTensor (Fin d)) (e : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  applyMatrix C e

theorem elasticStress_def (C : FourthOrderTensor (Fin d)) (e : Matrix (Fin d) (Fin d) ℝ) :
    elasticStress C e = applyMatrix C e := rfl

/-- Under minor index symmetry `C_{jikl} = C_{ijkl}`, the stress tensor `C e` is symmetric. -/
theorem isSymm_elasticStress {C : FourthOrderTensor (Fin d)} (hmin : HasMinorSymm C)
    (e : Matrix (Fin d) (Fin d) ℝ) : (elasticStress C e).IsSymm := by
  rw [hasMinorSymm_iff] at hmin
  ext i j
  simp only [elasticStress_def, applyMatrix_apply, transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(hmin i j k l).1]

/-- Under major index symmetry `C_{klij} = C_{ijkl}`, `C` is self-adjoint for the Frobenius
inner product: `⟪C ξ, η⟫ = ⟪C η, ξ⟫`. -/
theorem frobenius_inner_elasticStress_comm {C : FourthOrderTensor (Fin d)} (hmaj : HasMajorSymm C)
    (ξ η : Matrix (Fin d) (Fin d) ℝ) :
    ⟪elasticStress C ξ, η⟫_ℝ = ⟪elasticStress C η, ξ⟫_ℝ := by
  rw [hasMajorSymm_iff] at hmaj
  simp only [elasticStress_def, frobenius_real_inner_eq_sum_mul, applyMatrix_apply, Finset.sum_mul]
  calc ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, C i j k l * ξ k l * η i j
      = ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, ∑ l : Fin d, C i j k l * ξ k l * η i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, C i j k l * ξ k l * η i j :=
        Finset.sum_comm
    _ = ∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d, C i j k l * ξ k l * η i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin d, ∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d, C i j k l * ξ k l * η i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin d, ∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d, C k l i j * η i j * ξ k l := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hmaj i j k l]; ring

/-- Undamaged elastic energy density `W(e) = σ[e] : e = ⟪C e, e⟫`. -/
noncomputable def elasticEnergyDensity (C : FourthOrderTensor (Fin d))
    (e : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ⟪elasticStress C e, e⟫_ℝ

theorem elasticEnergyDensity_def (C : FourthOrderTensor (Fin d))
    (e : Matrix (Fin d) (Fin d) ℝ) :
    elasticEnergyDensity C e = ⟪elasticStress C e, e⟫_ℝ := rfl

/-- Nonnegativity of `W(e)` for symmetric strains under coercivity of `C`. -/
theorem elasticEnergyDensity_nonneg {C : FourthOrderTensor (Fin d)} {cstar : ℝ}
    (hC : IsCoerciveElasticityTensor C cstar) {e : Matrix (Fin d) (Fin d) ℝ} (he : e.IsSymm) :
    0 ≤ elasticEnergyDensity C e :=
  (mul_nonneg hC.1.le (sq_nonneg ‖e‖)).trans (hC.2 e he)

/-- Damaged stress tensor `σ[e, z] = (1 - z)² σ[e]` in the standard DF-PFM. -/
def damagedStress (C : FourthOrderTensor (Fin d)) (z : ℝ) (e : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 - z) ^ 2 • elasticStress C e

theorem damagedStress_def (C : FourthOrderTensor (Fin d)) (z : ℝ)
    (e : Matrix (Fin d) (Fin d) ℝ) :
    damagedStress C z e = (1 - z) ^ 2 • elasticStress C e := rfl

/-- The damaged stress tensor is symmetric when `C` has minor symmetry. -/
theorem isSymm_damagedStress {C : FourthOrderTensor (Fin d)} (hmin : HasMinorSymm C)
    (z : ℝ) (e : Matrix (Fin d) (Fin d) ℝ) : (damagedStress C z e).IsSymm := by
  rw [damagedStress_def, IsSymm, transpose_smul, (isSymm_elasticStress hmin e).eq]

/-- Damaged elastic energy density `σ[e, z] : e = (1 - z)² W(e)`. -/
theorem frobenius_inner_damagedStress_self (C : FourthOrderTensor (Fin d)) (z : ℝ)
    (e : Matrix (Fin d) (Fin d) ℝ) :
    ⟪damagedStress C z e, e⟫_ℝ = (1 - z) ^ 2 * elasticEnergyDensity C e := by
  rw [damagedStress_def, frobenius_inner_smul_left, RCLike.conj_to_real, elasticEnergyDensity_def]

end GeneralElasticity

/-! ### 2. Isotropic Hooke--Lamé Elasticity and Coercivity -/

section IsotropicElasticity

variable {d : ℕ}

/-- Bulk modulus `λ^* = λ + 2 μ / d` in dimension `d`. -/
noncomputable def bulkModulus (d : ℕ) (lam mu : ℝ) : ℝ :=
  lam + (2 * mu) / (d : ℝ)

theorem bulkModulus_def (d : ℕ) (lam mu : ℝ) :
    bulkModulus d lam mu = lam + (2 * mu) / (d : ℝ) := rfl

/-- Isotropic Hooke--Lamé stress tensor `σ[e] = λ (tr e) I + 2 μ e`. -/
def isotropicStress (lam mu : ℝ) (e : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (lam * e.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) + (2 * mu) • e

theorem isotropicStress_def (lam mu : ℝ) (e : Matrix (Fin d) (Fin d) ℝ) :
    isotropicStress lam mu e = (lam * e.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) + (2 * mu) • e :=
  rfl

/-- Symmetry of the isotropic stress tensor for symmetric strains. -/
theorem isSymm_isotropicStress (lam mu : ℝ) {e : Matrix (Fin d) (Fin d) ℝ} (he : e.IsSymm) :
    (isotropicStress lam mu e).IsSymm := by
  rw [isotropicStress_def, IsSymm, transpose_add, transpose_smul, transpose_one, transpose_smul,
    he.eq]

/-- Spherical–deviatoric decomposition `σ[e] = λ^* (tr e) I + 2 μ e_D` (`d > 0`). -/
theorem isotropicStress_eq_bulk_add_deviatoric (hd : 0 < d) (lam mu : ℝ)
    (e : Matrix (Fin d) (Fin d) ℝ) :
    isotropicStress lam mu e =
      (bulkModulus d lam mu * e.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (2 * mu) • deviatoric e := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext i j
  simp only [isotropicStress_def, bulkModulus_def, deviatoric_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.card_fin]
  field_simp [hd0]
  ring

/-- Agreement between `isotropicStress lam mu e` and the fourth-order tensor action
`Elasticity.applyMatrix (isotropicElasticity (bulkModulus d lam mu) mu) e` on symmetric matrices.
-/
theorem isotropicStress_eq_applyMatrix (hd : 0 < d) (lam mu : ℝ)
    {e : Matrix (Fin d) (Fin d) ℝ} (he : e.IsSymm) :
    isotropicStress lam mu e =
      applyMatrix (isotropicElasticity (ι := Fin d) (bulkModulus d lam mu) mu) e := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [isotropicElasticity_apply_symm_eq _ _ he, isotropicStress_eq_bulk_add_deviatoric hd]

/-- Frobenius inner product `⟪σ[e], e⟫ = λ (tr e)² + 2 μ ‖e‖²`. -/
theorem frobenius_inner_isotropicStress_self (lam mu : ℝ) (e : Matrix (Fin d) (Fin d) ℝ) :
    ⟪isotropicStress lam mu e, e⟫_ℝ = lam * e.trace ^ 2 + 2 * mu * ‖e‖ ^ 2 := by
  rw [isotropicStress_def, inner_add_left, frobenius_inner_smul_left, frobenius_inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have h1 : ⟪(1 : Matrix (Fin d) (Fin d) ℝ), e⟫_ℝ = e.trace := by
    rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1]; ring

/-- **Isotropic Elasticity Coercivity** (Section 2, Eq. `\eqref{coercive}`):
whenever `μ > 0` and `d λ + 2 μ > 0`, the isotropic elasticity tensor
`isotropicElasticity (bulkModulus d lam mu) mu` is coercive on symmetric matrices with constant
`c_* = 2 μ + d min(λ, 0) > 0`. -/
theorem isCoerciveElasticityTensor_isotropic (hd : 0 < d) {lam mu : ℝ}
    (hmu : 0 < mu) (hbulk : 0 < (d : ℝ) * lam + 2 * mu) :
    IsCoerciveElasticityTensor (isotropicElasticity (ι := Fin d) (bulkModulus d lam mu) mu)
      (2 * mu + (d : ℝ) * min lam 0) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨?_, fun ξ hξ ↦ ?_⟩
  · rcases le_or_gt 0 lam with hlam | hlam
    · rw [min_eq_right hlam]; linarith
    · rw [min_eq_left hlam.le]; linarith
  · rw [← isotropicStress_eq_applyMatrix hd lam mu hξ, frobenius_inner_isotropicStress_self]
    have hpyth : ‖ξ‖ ^ 2 = (d : ℝ)⁻¹ * ξ.trace ^ 2 + ‖deviatoric ξ‖ ^ 2 := by
      simpa only [Fintype.card_fin] using frobenius_norm_sq_eq_trace_add_deviatoric ξ
    have htr : ξ.trace ^ 2 ≤ (d : ℝ) * ‖ξ‖ ^ 2 := by
      have h1 : (d : ℝ)⁻¹ * ξ.trace ^ 2 ≤ ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖deviatoric ξ‖]
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
      rwa [← mul_assoc, mul_inv_cancel₀ hd0, one_mul] at h2
    rcases le_or_gt 0 lam with hlam | hlam
    · rw [min_eq_right hlam]
      nlinarith [mul_nonneg hlam (sq_nonneg ξ.trace)]
    · rw [min_eq_left hlam.le]
      nlinarith

end IsotropicElasticity

/-! ### 3. Unilateral Expansion/Shear–Compression Split (Section 3) -/

section UnilateralSplit

variable {d : ℕ}

/-- Positive part `(a)_+ = max(a, 0)`. -/
def posPart (a : ℝ) : ℝ := max a 0

theorem posPart_def (a : ℝ) : posPart a = max a 0 := rfl

/-- Negative part `(a)_- = max(-a, 0)`. -/
def negPart (a : ℝ) : ℝ := max (-a) 0

theorem negPart_def (a : ℝ) : negPart a = max (-a) 0 := rfl

@[simp]
theorem posPart_nonneg (a : ℝ) : 0 ≤ posPart a := le_max_right a 0

@[simp]
theorem negPart_nonneg (a : ℝ) : 0 ≤ negPart a := le_max_right (-a) 0

/-- Jordan decomposition `a = (a)_+ - (a)_-`. -/
theorem posPart_sub_negPart (a : ℝ) : posPart a - negPart a = a := by
  rw [posPart_def, negPart_def]
  rcases le_or_gt 0 a with ha | ha
  · rw [max_eq_left ha, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right ha.le, max_eq_left (by linarith), zero_sub, neg_neg]

/-- Orthogonality of positive and negative parts: `(a)_+ (a)_- = 0`. -/
theorem posPart_mul_negPart (a : ℝ) : posPart a * negPart a = 0 := by
  rw [posPart_def, negPart_def]
  rcases le_or_gt 0 a with ha | ha
  · have hneg : -a ≤ 0 := by linarith
    rw [max_eq_left ha, max_eq_right hneg, mul_zero]
  · rw [max_eq_right ha.le, zero_mul]

/-- Product identity `(a)_+ a = (a)_+²`. -/
theorem posPart_mul_self (a : ℝ) : posPart a * a = posPart a ^ 2 := by
  conv_lhs => arg 2; rw [← posPart_sub_negPart a]
  rw [mul_sub, posPart_mul_negPart, sub_zero, sq]

/-- Product identity `(a)_- a = -(a)_-²`. -/
theorem negPart_mul_self (a : ℝ) : negPart a * a = -(negPart a ^ 2) := by
  conv_lhs => arg 2; rw [← posPart_sub_negPart a]
  rw [mul_sub, mul_comm (negPart a) (posPart a), posPart_mul_negPart, zero_sub, sq]

/-- Expansion-and-shear stress tensor `σ_+[e] = λ^* (tr e)_+ I + 2 μ e_D`. -/
noncomputable def expansionShearStress (d : ℕ) (lam mu : ℝ) (e : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (bulkModulus d lam mu * posPart e.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) +
    (2 * mu) • deviatoric e

theorem expansionShearStress_def (d : ℕ) (lam mu : ℝ) (e : Matrix (Fin d) (Fin d) ℝ) :
    expansionShearStress d lam mu e =
      (bulkModulus d lam mu * posPart e.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (2 * mu) • deviatoric e := rfl

/-- Compressive stress tensor `σ_-[e] = λ^* (tr e)_- I`. -/
noncomputable def compressiveStress (d : ℕ) (lam mu : ℝ) (e : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (bulkModulus d lam mu * negPart e.trace) • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem compressiveStress_def (d : ℕ) (lam mu : ℝ) (e : Matrix (Fin d) (Fin d) ℝ) :
    compressiveStress d lam mu e =
      (bulkModulus d lam mu * negPart e.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- Jordan stress decomposition `σ[e] = σ_+[e] - σ_-[e]` (Section 3, Eq. `\eqref{sigma3}`). -/
theorem isotropicStress_eq_expansionShear_sub_compressive (hd : 0 < d) (lam mu : ℝ)
    (e : Matrix (Fin d) (Fin d) ℝ) :
    isotropicStress lam mu e =
      expansionShearStress d lam mu e - compressiveStress d lam mu e := by
  rw [isotropicStress_eq_bulk_add_deviatoric hd, expansionShearStress_def, compressiveStress_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have htr := posPart_sub_negPart e.trace
  calc bulkModulus d lam mu * e.trace * (1 : Matrix (Fin d) (Fin d) ℝ) i j +
        2 * mu * deviatoric e i j
      = bulkModulus d lam mu * (posPart e.trace - negPart e.trace) *
          (1 : Matrix (Fin d) (Fin d) ℝ) i j + 2 * mu * deviatoric e i j := by rw [htr]
    _ = bulkModulus d lam mu * posPart e.trace * (1 : Matrix (Fin d) (Fin d) ℝ) i j +
          2 * mu * deviatoric e i j -
          bulkModulus d lam mu * negPart e.trace * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by ring

/-- Unilateral crack-driving elastic energy density `W_+(e) = σ_+[e] : e` (Section 3). -/
noncomputable def unilateralEnergyDensity (d : ℕ) (lam mu : ℝ) (e : Matrix (Fin d) (Fin d) ℝ) :
    ℝ :=
  ⟪expansionShearStress d lam mu e, e⟫_ℝ

theorem unilateralEnergyDensity_def (d : ℕ) (lam mu : ℝ) (e : Matrix (Fin d) (Fin d) ℝ) :
    unilateralEnergyDensity d lam mu e = ⟪expansionShearStress d lam mu e, e⟫_ℝ := rfl

/-- Exact closed form `W_+(e) = λ^* (tr e)_+² + 2 μ ‖e_D‖²` (`d > 0`). -/
theorem unilateralEnergyDensity_eq (hd : 0 < d) (lam mu : ℝ) (e : Matrix (Fin d) (Fin d) ℝ) :
    unilateralEnergyDensity d lam mu e =
      bulkModulus d lam mu * posPart e.trace ^ 2 + 2 * mu * ‖deviatoric e‖ ^ 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [unilateralEnergyDensity_def, expansionShearStress_def, inner_add_left,
    frobenius_inner_smul_left, frobenius_inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, frobenius_inner_deviatoric_left, real_inner_self_eq_norm_sq]
  have h1 : ⟪(1 : Matrix (Fin d) (Fin d) ℝ), e⟫_ℝ = e.trace := by
    rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1, mul_assoc (bulkModulus d lam mu), posPart_mul_self]

/-- Nonnegativity of `W_+(e)` whenever `λ^* ≥ 0` and `μ ≥ 0`. -/
theorem unilateralEnergyDensity_nonneg (hd : 0 < d) {lam mu : ℝ}
    (hlamstar : 0 ≤ bulkModulus d lam mu) (hmu : 0 ≤ mu) (e : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ unilateralEnergyDensity d lam mu e := by
  rw [unilateralEnergyDensity_eq hd]
  positivity

/-- Unilateral damaged stress tensor `σ†[e, z] = (1 - z)² σ_+[e] - σ_-[e]` (Section 3). -/
noncomputable def unilateralDamagedStress (d : ℕ) (lam mu z : ℝ)
    (e : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - z) ^ 2 • expansionShearStress d lam mu e - compressiveStress d lam mu e

theorem unilateralDamagedStress_def (d : ℕ) (lam mu z : ℝ) (e : Matrix (Fin d) (Fin d) ℝ) :
    unilateralDamagedStress d lam mu z e =
      (1 - z) ^ 2 • expansionShearStress d lam mu e - compressiveStress d lam mu e := rfl

/-- Exact energy decomposition
`(1 / 2) σ†[e, z] : e = (1 / 2)(1 - z)² W_+(e) + (1 / 2) λ^* (tr e)_-²`. -/
theorem half_frobenius_inner_unilateralDamagedStress_self (lam mu z : ℝ)
    (e : Matrix (Fin d) (Fin d) ℝ) :
    (1 / 2 : ℝ) * ⟪unilateralDamagedStress d lam mu z e, e⟫_ℝ =
      (1 / 2 : ℝ) * (1 - z) ^ 2 * unilateralEnergyDensity d lam mu e +
        (1 / 2 : ℝ) * bulkModulus d lam mu * negPart e.trace ^ 2 := by
  rw [unilateralDamagedStress_def, inner_sub_left, frobenius_inner_smul_left, RCLike.conj_to_real,
    ← unilateralEnergyDensity_def, compressiveStress_def, frobenius_inner_smul_left,
    RCLike.conj_to_real]
  have h1 : ⟪(1 : Matrix (Fin d) (Fin d) ℝ), e⟫_ℝ = e.trace := by
    rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1, mul_assoc (bulkModulus d lam mu), negPart_mul_self]
  ring

end UnilateralSplit

/-! ### 4. Pointwise Time-Derivative Identities (`\eqref{q1}` and `\eqref{q2}`) -/

section TimeDerivatives

open Filter Topology

variable {d : ℕ}

/-- The function `s ↦ (1 / 2) (s)_+²` is everywhere differentiable on `ℝ` with derivative `(s)_+`.
-/
theorem hasDerivAt_half_posPart_sq (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * posPart r ^ 2) (posPart s) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hbound : ∀ t : ℝ, t ≠ 0 →
      ‖t⁻¹ • ((1 / 2 : ℝ) * posPart (s + t) ^ 2 - (1 / 2 : ℝ) * posPart s ^ 2) - posPart s‖ ≤
        |t| := by
    intro t ht
    rw [smul_eq_mul, Real.norm_eq_abs]
    have hdiff : ∀ a b : ℝ,
        t⁻¹ * ((1 / 2 : ℝ) * a ^ 2 - (1 / 2 : ℝ) * b ^ 2) - b =
          t⁻¹ * ((1 / 2 : ℝ) * (a - b) ^ 2 + b * (a - b - t)) := by
      intro a b
      have : t⁻¹ * b * t = b := by rw [mul_right_comm, inv_mul_cancel₀ ht, one_mul]
      linear_combination this
    rw [hdiff]
    rcases le_or_gt 0 s with hs | hs
    · have hps : posPart s = s := max_eq_left hs
      rcases le_or_gt 0 (s + t) with hst | hst
      · have hpst : posPart (s + t) = s + t := max_eq_left hst
        rw [hpst, hps]
        have hsq : t⁻¹ * ((1 / 2 : ℝ) * ((s + t) - s) ^ 2 + s * ((s + t) - s - t)) =
            (1 / 2 : ℝ) * t := by
          have : t⁻¹ * t ^ 2 = t := by rw [sq, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
          linear_combination (1 / 2 : ℝ) * this
        rw [hsq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
        linarith [abs_nonneg t]
      · have hpst : posPart (s + t) = 0 := max_eq_right hst.le
        have htabs : |t| = -t := abs_of_neg (by linarith)
        rw [hpst, hps, htabs]
        have hrew : t⁻¹ * ((1 / 2 : ℝ) * (0 - s) ^ 2 + s * (0 - s - t)) =
            t⁻¹ * ((1 / 2 : ℝ) * s ^ 2 - s * (s + t)) := by ring
        rw [hrew, abs_mul, abs_inv, htabs]
        have hnum_nonneg : 0 ≤ (1 / 2 : ℝ) * s ^ 2 - s * (s + t) := by
          have : 0 ≤ -s * (s + t) := mul_nonneg_of_nonpos_of_nonpos (by linarith) hst.le
          nlinarith [sq_nonneg s]
        rw [abs_of_nonneg hnum_nonneg]
        have hlt : (1 / 2 : ℝ) * s ^ 2 - s * (s + t) ≤ (-t) ^ 2 := by nlinarith
        have hneg_pos : 0 < -t := by linarith
        calc (-t)⁻¹ * ((1 / 2 : ℝ) * s ^ 2 - s * (s + t))
            ≤ (-t)⁻¹ * (-t) ^ 2 := mul_le_mul_of_nonneg_left hlt (inv_nonneg.mpr hneg_pos.le)
          _ = -t := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hneg_pos.ne', one_mul]
    · have hps : posPart s = 0 := max_eq_right hs.le
      rcases le_or_gt 0 (s + t) with hst | hst
      · have hpst : posPart (s + t) = s + t := max_eq_left hst
        have ht_pos : 0 < t := by linarith
        rw [hpst, hps, zero_mul, add_zero, sub_zero, abs_mul, abs_inv, abs_of_pos ht_pos]
        have hsq_nonneg : 0 ≤ (1 / 2 : ℝ) * (s + t) ^ 2 := by positivity
        rw [abs_of_nonneg hsq_nonneg]
        have hlt : (1 / 2 : ℝ) * (s + t) ^ 2 ≤ t ^ 2 := by nlinarith
        calc t⁻¹ * ((1 / 2 : ℝ) * (s + t) ^ 2)
            ≤ t⁻¹ * t ^ 2 := mul_le_mul_of_nonneg_left hlt (inv_nonneg.mpr ht_pos.le)
          _ = t := by rw [sq, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
      · have hpst : posPart (s + t) = 0 := max_eq_right hst.le
        simp [hpst, hps]
  have habs_tendsto : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝 0) (𝓝 |0|) := continuous_abs.continuousAt
    rw [abs_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) habs_tendsto

/-- The function `s ↦ (1 / 2) (s)_-²` is everywhere differentiable on `ℝ` with derivative `-(s)_-`.
-/
theorem hasDerivAt_half_negPart_sq (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * negPart r ^ 2) (-negPart s) s := by
  have hc := (hasDerivAt_half_posPart_sq (-s)).comp s (hasDerivAt_neg s)
  exact hc.congr_deriv (by rw [negPart_def, posPart_def]; ring)

/-- Pointwise time-derivative identity for the standard damaged elastic energy density
(Section 2, integrand of `\eqref{q1}`):
`(d/dt) ((1 / 2) ⟪σ[e(t), z(t)], e(t)⟫) = ⟪σ[e(t), z(t)], e'(t)⟫ - (1 - z(t)) z'(t) W(e(t))`. -/
theorem hasDerivAt_half_damaged_inner
    {C : FourthOrderTensor (Fin d)} (hmaj : HasMajorSymm C)
    {e e' : ℝ → Matrix (Fin d) (Fin d) ℝ} {z z' : ℝ → ℝ} {t : ℝ}
    (he : HasDerivAt e (e' t) t) (hz : HasDerivAt z (z' t) t) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ⟪damagedStress C (z s) (e s), e s⟫_ℝ)
      (⟪damagedStress C (z t) (e t), e' t⟫_ℝ -
        (1 - z t) * z' t * elasticEnergyDensity C (e t)) t := by
  have hfun : (fun s : ℝ ↦ (1 / 2 : ℝ) * ⟪damagedStress C (z s) (e s), e s⟫_ℝ) =
      fun s : ℝ ↦ ((1 / 2 : ℝ) * (1 - z s) ^ 2) * ⟪elasticStress C (e s), e s⟫_ℝ := by
    ext s
    rw [frobenius_inner_damagedStress_self, elasticEnergyDensity_def]
    ring
  rw [hfun]
  have hd_z : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 - z s) ^ 2)
      (-(1 - z t) * z' t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - z s) (-z' t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub hz using 1
      ring
    have h2 := h1.pow 2
    convert h2.const_mul (1 / 2 : ℝ) using 1
    ring
  have hlin : HasDerivAt (fun s : ℝ ↦ elasticStress C (e s)) (elasticStress C (e' t)) t := by
    let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      { toFun := elasticStress C
        map_add' := fun A B ↦ by
          ext i j; simp only [elasticStress_def, applyMatrix_apply, Matrix.add_apply]
          simp_rw [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c A ↦ by
          ext i j; simp only [elasticStress_def, applyMatrix_apply, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring }
    exact (L.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t he
  have hd_W : HasDerivAt (fun s : ℝ ↦ ⟪elasticStress C (e s), e s⟫_ℝ)
      (2 * ⟪elasticStress C (e t), e' t⟫_ℝ) t := by
    have hprod := hlin.inner ℝ he
    convert hprod using 1
    rw [frobenius_inner_elasticStress_comm hmaj (e' t) (e t)]
    ring
  convert hd_z.mul hd_W using 1
  rw [damagedStress_def, frobenius_inner_smul_left, RCLike.conj_to_real, elasticEnergyDensity_def]
  ring

/-- Pointwise time-derivative identity for the unilateral damaged elastic energy density
(Section 3, integrand of `\eqref{q2}`):
`(d/dt) ((1 / 2) ⟪σ†[e(t), z(t)], e(t)⟫) = ⟪σ†[e(t), z(t)], e'(t)⟫ - (1 - z(t)) z'(t) W_+(e(t))`. -/
theorem hasDerivAt_half_unilateral_inner (hd : 0 < d) (lam mu : ℝ)
    {e e' : ℝ → Matrix (Fin d) (Fin d) ℝ} {z z' : ℝ → ℝ} {t : ℝ}
    (he : HasDerivAt e (e' t) t) (hz : HasDerivAt z (z' t) t) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ⟪unilateralDamagedStress d lam mu (z s) (e s), e s⟫_ℝ)
      (⟪unilateralDamagedStress d lam mu (z t) (e t), e' t⟫_ℝ -
        (1 - z t) * z' t * unilateralEnergyDensity d lam mu (e t)) t := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfun : (fun s : ℝ ↦ (1 / 2 : ℝ) * ⟪unilateralDamagedStress d lam mu (z s) (e s), e s⟫_ℝ) =
      fun s : ℝ ↦
        ((1 - z s) ^ 2 * (bulkModulus d lam mu * ((1 / 2 : ℝ) * posPart (e s).trace ^ 2) +
          mu * ⟪deviatoric (e s), deviatoric (e s)⟫_ℝ)) +
        bulkModulus d lam mu * ((1 / 2 : ℝ) * negPart (e s).trace ^ 2) := by
    ext s
    rw [half_frobenius_inner_unilateralDamagedStress_self, unilateralEnergyDensity_eq hd,
      real_inner_self_eq_norm_sq]
    ring
  rw [hfun]
  have htr : HasDerivAt (fun s : ℝ ↦ (e s).trace) (e' t).trace t := by
    let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap
    exact (trCLM.hasFDerivAt).comp_hasDerivAt t he
  have hdev : HasDerivAt (fun s : ℝ ↦ deviatoric (e s)) (deviatoric (e' t)) t := by
    let devL : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      { toFun := deviatoric
        map_add' := deviatoric_add
        map_smul' := fun c A ↦ deviatoric_smul c A }
    exact (devL.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t he
  have hd_pos : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * posPart (e s).trace ^ 2)
      (posPart (e t).trace * (e' t).trace) t := by
    change HasDerivAt ((fun r : ℝ ↦ (1 / 2 : ℝ) * posPart r ^ 2) ∘ fun s ↦ (e s).trace) _ t
    exact (hasDerivAt_half_posPart_sq (e t).trace).comp t htr
  have hd_neg : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * negPart (e s).trace ^ 2)
      (-negPart (e t).trace * (e' t).trace) t := by
    change HasDerivAt ((fun r : ℝ ↦ (1 / 2 : ℝ) * negPart r ^ 2) ∘ fun s ↦ (e s).trace) _ t
    exact (hasDerivAt_half_negPart_sq (e t).trace).comp t htr
  have hd_dev_sq : HasDerivAt (fun s : ℝ ↦ ⟪deviatoric (e s), deviatoric (e s)⟫_ℝ)
      (2 * ⟪deviatoric (e t), deviatoric (e' t)⟫_ℝ) t := by
    convert hdev.inner ℝ hdev using 1
    rw [real_inner_comm (deviatoric (e' t)) (deviatoric (e t))]
    ring
  have hd_Wplus : HasDerivAt
      (fun s : ℝ ↦ bulkModulus d lam mu * ((1 / 2 : ℝ) * posPart (e s).trace ^ 2) +
        mu * ⟪deviatoric (e s), deviatoric (e s)⟫_ℝ)
      (bulkModulus d lam mu * (posPart (e t).trace * (e' t).trace) +
        2 * mu * ⟪deviatoric (e t), deviatoric (e' t)⟫_ℝ) t := by
    convert (hd_pos.const_mul (bulkModulus d lam mu)).add (hd_dev_sq.const_mul mu) using 1
    ring
  have hd_coeff : HasDerivAt (fun s : ℝ ↦ (1 - z s) ^ 2) (-2 * (1 - z t) * z' t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - z s) (-z' t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub hz using 1
      ring
    convert h1.pow 2 using 1
    ring
  have htot := (hd_coeff.mul hd_Wplus).add (hd_neg.const_mul (bulkModulus d lam mu))
  convert htot using 1
  rw [unilateralDamagedStress_def, inner_sub_left, frobenius_inner_smul_left, RCLike.conj_to_real,
    expansionShearStress_def, inner_add_left, frobenius_inner_smul_left, frobenius_inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, frobenius_inner_deviatoric_left,
    compressiveStress_def, frobenius_inner_smul_left, RCLike.conj_to_real,
    unilateralEnergyDensity_eq hd, real_inner_self_eq_norm_sq]
  have h1 : ⟪(1 : Matrix (Fin d) (Fin d) ℝ), e' t⟫_ℝ = (e' t).trace := by
    rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1]
  ring

end TimeDerivatives

end Papers.arxiv_2506_14788
