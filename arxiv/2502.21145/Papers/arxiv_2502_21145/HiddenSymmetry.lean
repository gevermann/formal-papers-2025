module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Nieto, S. Zarrinkamar, "Hidden
   $sl(2)-$Symmetry of the Generalized Landau-Zener Vibronic Model", arXiv:2502.21145 (v1),
   https://arxiv.org/abs/2502.21145, DOI: https://doi.org/10.1016/j.aop.2025.170126. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.QuasiExactSolvability
public import Papers.arxiv_2502_21145.VibronicModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hidden `sl(2)` Symmetry and Exceptional Spectrum of the Vibronic Model

Formalization of Section 3 of L. M. Nieto and S. Zarrinkamar, *"Hidden $sl(2)-$Symmetry of the
Generalized Landau-Zener Vibronic Model"* (`arXiv:2502.21145v1`, lines 248–337):

1. **Section 3.1 Review**:
   `sl2Generators_relations`, `qesSecondOrderOp_preserves_degreeLT`, and
   `qesSecondOrderOp_normal_form`, connecting the paper's second-order `sl(2)` QES formalism
   to `LieAlgebra.QES`.
2. **Section 3.2 Hidden `sl(2)` Decomposition**:
   remainder polynomials `vibronicRemP₄` (`vibronicRemP₄_def`), `vibronicRemP₃`
   (`vibronicRemP₃_def`), `vibronicRemP₂` (`vibronicRemP₂_def`), exact operator
   decomposition `vibronicQuarticPolyOp_eq_qes_decomposition`, Zhang algebraizability iff
   `vibronicRemainder_isQesAlgebraizable_iff` (`F * ((n : 𝕜) + 1 - E₂) = 0`), and invariant
   subspace theorems `vibronicQuarticPolyOp_mapsTo_degreeLT_of_eq` and
   `vibronicQuarticPolyOp_mapsTo_degreeLT_iff`.
3. **Exceptional Energy Spectrum**: `bParam` (`bParam_def`), `epsilonEnergy`
   (`epsilonEnergy_def`), `dimlessE₂_eq_add_one_iff_epsilon`, and the swapped branch
   `dimlessE₂_swap_eq_add_one_iff_epsilon`.
4. **Polynomial-Degree Rigidity & Section 3 Erratum**:
   `E₂_eq_natDegree_add_one_of_isGaussianVibronicSol_poly`,
   `not_isGaussianVibronicSol_poly_of_E₂_zero`,
   `E₂_eq_natDegree_add_one_of_vibronicQuarticPolyOp_eq_zero`,
   `not_vibronicQuarticPolyOp_eq_zero_of_E₂_zero`, and the concrete counterexample
   `exists_paperEnergyFormula_no_poly_sol` contrasting the true polynomial quantization
   `E₂ = n + 1` (`ε = (n + 2) - b² / 2`) against the paper's printed `E₂ = n` (`ε = (n + 1) -
   b² / 2`, caused by propagated sign/derivative-shift omissions from Section 2).

Results are proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2502_21145

open Polynomial

/-! ### 1. Section 3.1 review: Turbiner–Zhang `sl(2)` generators and QES normal form -/

section Section31Review

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Turbiner–Zhang generators `(raiseOp K n, lowerOp K, cartanOp K n)` satisfy the
`sl(2)` commutation relations and form an `IsSl2Triple`. -/
theorem sl2Generators_relations (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    ⁅LieAlgebra.QES.raiseOp K n, LieAlgebra.QES.lowerOp K⁆ =
        (-2 : K) • LieAlgebra.QES.cartanOp K n ∧
      ⁅LieAlgebra.QES.raiseOp K n, LieAlgebra.QES.cartanOp K n⁆ =
        -LieAlgebra.QES.raiseOp K n ∧
      ⁅LieAlgebra.QES.lowerOp K, LieAlgebra.QES.cartanOp K n⁆ =
        LieAlgebra.QES.lowerOp K ∧
      IsSl2Triple ((2 : K) • LieAlgebra.QES.cartanOp K n) (LieAlgebra.QES.raiseOp K n)
        (-LieAlgebra.QES.lowerOp K) :=
  ⟨LieAlgebra.QES.lie_raiseOp_lowerOp n, LieAlgebra.QES.lie_raiseOp_cartanOp n,
    LieAlgebra.QES.lie_lowerOp_cartanOp n, LieAlgebra.QES.isSl2Triple_qes n⟩

/-- Any quadratic `sl(2)` QES operator preserves the finite-dimensional polynomial subspace
`Polynomial.degreeLT K (n + 1)`. -/
theorem qesSecondOrderOp_preserves_degreeLT {K : Type*} [Field K] (n : ℕ)
    (cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c : K) {p : K[X]}
    (hp : p ∈ Polynomial.degreeLT K (n + 1)) :
    LieAlgebra.QES.qesSecondOrderOp K n cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c p ∈
      Polynomial.degreeLT K (n + 1) :=
  LieAlgebra.QES.qesSecondOrderOp_mem_degreeLT n cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c hp

/-- Normal form of `qesSecondOrderOp` as `P₄ ∂² + P₃ ∂ + P₂`. -/
theorem qesSecondOrderOp_normal_form {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ)
    (cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c : K) :
    LieAlgebra.QES.qesSecondOrderOp K n cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c =
      LieAlgebra.QES.secondOrderDiffOp
        (Polynomial.C cₚₚ * Polynomial.X ^ 4 + Polynomial.C cₚ₀ * Polynomial.X ^ 3 +
          Polynomial.C cₚₘ * Polynomial.X ^ 2 + Polynomial.C c₀ₘ * Polynomial.X +
          Polynomial.C cₘₘ)
        (Polynomial.C (cₚₚ * (2 - 2 * (n : K))) * Polynomial.X ^ 3 +
          Polynomial.C (cₚ + cₚ₀ * (1 - 3 * (n : K) / 2)) * Polynomial.X ^ 2 +
          Polynomial.C (c₀ - (n : K) * cₚₘ) * Polynomial.X +
          Polynomial.C (cₘ - (n : K) / 2 * c₀ₘ))
        (Polynomial.C (cₚₚ * (n : K) * ((n : K) - 1)) * Polynomial.X ^ 2 +
          Polynomial.C ((n : K) ^ 2 / 2 * cₚ₀ - (n : K) * cₚ) * Polynomial.X +
          Polynomial.C (c - (n : K) / 2 * c₀)) :=
  LieAlgebra.QES.qesSecondOrderOp_eq_secondOrderDiffOp n cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c

end Section31Review

/-! ### 2. Section 3.2: Hidden `sl(2)` decomposition of `vibronicQuarticPolyOp` -/

private theorem mem_degreeLT_of_natDegree_lt {𝕜 : Type*} [Semiring 𝕜] {p : 𝕜[X]} {d : ℕ}
    (hd : p.natDegree < d) : p ∈ Polynomial.degreeLT 𝕜 d :=
  Polynomial.mem_degreeLT.mpr <|
    (Polynomial.degree_le_natDegree).trans_lt (Nat.cast_lt.mpr hd)

private theorem natDegree_le_of_mem_degreeLT {𝕜 : Type*} [Semiring 𝕜] {n : ℕ} {p : 𝕜[X]}
    (hp : p ∈ Polynomial.degreeLT 𝕜 (n + 1)) : p.natDegree ≤ n := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  · have hdeg := Polynomial.mem_degreeLT.mp hp
    rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt] at hdeg
    exact Nat.lt_succ_iff.mp hdeg

private theorem natDegree_iterate_derivative_le {R : Type*} [Semiring R] (k : ℕ) (p : R[X]) :
    (Polynomial.derivative^[k] p).natDegree ≤ p.natDegree - k := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      have hp := Polynomial.natDegree_derivative_le p
      exact (ih p.derivative).trans (by omega)

private theorem iterate_derivative_eq_zero_of_natDegree_lt {R : Type*} [Semiring R]
    {k : ℕ} {p : R[X]} (h : p.natDegree < k) : Polynomial.derivative^[k] p = 0 := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      by_cases h0 : p.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
        exact Function.iterate_fixed Polynomial.derivative_zero k
      · exact ih ((Polynomial.natDegree_derivative_lt h0).trans_le (Nat.lt_succ_iff.mp h))

private theorem natDegree_C_mul_X_le {R : Type*} [Semiring R] (a : R) :
    (Polynomial.C a * Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_mul_le).trans <| by
    simpa [Polynomial.natDegree_C, zero_add] using Polynomial.natDegree_X_le

private theorem natDegree_C_mul_X_pow_le {R : Type*} [Semiring R] (a : R) (k : ℕ) :
    (Polynomial.C a * Polynomial.X ^ k).natDegree ≤ k :=
  (Polynomial.natDegree_mul_le).trans <| by
    simpa [Polynomial.natDegree_C, zero_add] using Polynomial.natDegree_X_pow_le k

section RemainderPolynomials

variable {𝕜 : Type*} [Field 𝕜]

/-- Second-derivative coefficient polynomial `P₄` in the hidden `sl(2)` decomposition of
`vibronicQuarticPolyOp`. -/
def vibronicRemP₄ (F E₁ E₂ : 𝕜) (n : ℕ) : 𝕜[X] :=
  Polynomial.X ^ 2 - Polynomial.C (F / 2) * Polynomial.X +
    Polynomial.C (-(n : 𝕜) / 2 + E₁ / 2 + E₂ / 2 - 1)

/-- Definitional unfolding of `vibronicRemP₄`. -/
theorem vibronicRemP₄_def (F E₁ E₂ : 𝕜) (n : ℕ) :
    vibronicRemP₄ F E₁ E₂ n = Polynomial.X ^ 2 - Polynomial.C (F / 2) * Polynomial.X +
      Polynomial.C (-(n : 𝕜) / 2 + E₁ / 2 + E₂ / 2 - 1) := by rfl

/-- `vibronicRemP₄` has degree strictly less than `5`. -/
theorem vibronicRemP₄_mem_degreeLT (F E₁ E₂ : 𝕜) (n : ℕ) :
    vibronicRemP₄ F E₁ E₂ n ∈ Polynomial.degreeLT 𝕜 5 := by
  refine mem_degreeLT_of_natDegree_lt ?_
  rw [vibronicRemP₄_def]
  have h1 : (Polynomial.X ^ 2 - Polynomial.C (F / 2) * Polynomial.X : 𝕜[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans <| max_le
      (Polynomial.natDegree_X_pow_le 2) ((natDegree_C_mul_X_le (F / 2)).trans (by decide))
  exact ((Polynomial.natDegree_add_le _ _).trans
    (max_le h1 (by simp only [Polynomial.natDegree_C, Nat.zero_le]))).trans_lt (by decide)

/-- Degree-0 coefficient of `vibronicRemP₄`. -/
@[simp]
theorem vibronicRemP₄_coeff_zero (F E₁ E₂ : 𝕜) (n : ℕ) :
    (vibronicRemP₄ F E₁ E₂ n).coeff 0 = -(n : 𝕜) / 2 + E₁ / 2 + E₂ / 2 - 1 := by
  rw [vibronicRemP₄_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Degree-1 coefficient of `vibronicRemP₄`. -/
@[simp]
theorem vibronicRemP₄_coeff_one (F E₁ E₂ : 𝕜) (n : ℕ) :
    (vibronicRemP₄ F E₁ E₂ n).coeff 1 = -(F / 2) := by
  rw [vibronicRemP₄_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Degree-2 coefficient of `vibronicRemP₄`. -/
@[simp]
theorem vibronicRemP₄_coeff_two (F E₁ E₂ : 𝕜) (n : ℕ) :
    (vibronicRemP₄ F E₁ E₂ n).coeff 2 = 1 := by
  rw [vibronicRemP₄_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Degree-3 coefficient of `vibronicRemP₄`. -/
@[simp]
theorem vibronicRemP₄_coeff_three (F E₁ E₂ : 𝕜) (n : ℕ) :
    (vibronicRemP₄ F E₁ E₂ n).coeff 3 = 0 := by
  rw [vibronicRemP₄_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Degree-4 coefficient of `vibronicRemP₄`. -/
@[simp]
theorem vibronicRemP₄_coeff_four (F E₁ E₂ : 𝕜) (n : ℕ) :
    (vibronicRemP₄ F E₁ E₂ n).coeff 4 = 0 := by
  rw [vibronicRemP₄_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- First-derivative coefficient polynomial `P₃` in the hidden `sl(2)` decomposition of
`vibronicQuarticPolyOp`. -/
def vibronicRemP₃ (F E₁ E₂ : 𝕜) : 𝕜[X] :=
  Polynomial.C F * Polynomial.X ^ 2 + Polynomial.C (1 - E₂ - E₁) * Polynomial.X - Polynomial.C F

/-- Definitional unfolding of `vibronicRemP₃`. -/
theorem vibronicRemP₃_def (F E₁ E₂ : 𝕜) :
    vibronicRemP₃ F E₁ E₂ =
      Polynomial.C F * Polynomial.X ^ 2 + Polynomial.C (1 - E₂ - E₁) * Polynomial.X -
        Polynomial.C F := by rfl

/-- `vibronicRemP₃` has degree strictly less than `4`. -/
theorem vibronicRemP₃_mem_degreeLT (F E₁ E₂ : 𝕜) :
    vibronicRemP₃ F E₁ E₂ ∈ Polynomial.degreeLT 𝕜 4 := by
  refine mem_degreeLT_of_natDegree_lt ?_
  rw [vibronicRemP₃_def]
  have h1 : (Polynomial.C F * Polynomial.X ^ 2 +
      Polynomial.C (1 - E₂ - E₁) * Polynomial.X : 𝕜[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans <| max_le
      (natDegree_C_mul_X_pow_le F 2) ((natDegree_C_mul_X_le _).trans (by decide))
  exact ((Polynomial.natDegree_sub_le _ _).trans
    (max_le h1 (by simp only [Polynomial.natDegree_C, Nat.zero_le]))).trans_lt (by decide)

/-- Degree-0 coefficient of `vibronicRemP₃`. -/
@[simp]
theorem vibronicRemP₃_coeff_zero (F E₁ E₂ : 𝕜) :
    (vibronicRemP₃ F E₁ E₂).coeff 0 = -F := by
  rw [vibronicRemP₃_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Degree-1 coefficient of `vibronicRemP₃`. -/
@[simp]
theorem vibronicRemP₃_coeff_one (F E₁ E₂ : 𝕜) :
    (vibronicRemP₃ F E₁ E₂).coeff 1 = 1 - E₂ - E₁ := by
  rw [vibronicRemP₃_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Degree-2 coefficient of `vibronicRemP₃`. -/
@[simp]
theorem vibronicRemP₃_coeff_two (F E₁ E₂ : 𝕜) :
    (vibronicRemP₃ F E₁ E₂).coeff 2 = F := by
  rw [vibronicRemP₃_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Degree-3 coefficient of `vibronicRemP₃`. -/
@[simp]
theorem vibronicRemP₃_coeff_three (F E₁ E₂ : 𝕜) :
    (vibronicRemP₃ F E₁ E₂).coeff 3 = 0 := by
  rw [vibronicRemP₃_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Degree-4 coefficient of `vibronicRemP₃`. -/
@[simp]
theorem vibronicRemP₃_coeff_four (F E₁ E₂ : 𝕜) :
    (vibronicRemP₃ F E₁ E₂).coeff 4 = 0 := by
  rw [vibronicRemP₃_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Zeroth-derivative coefficient polynomial `P₂` in the hidden `sl(2)` decomposition of
`vibronicQuarticPolyOp`. -/
def vibronicRemP₂ (F E₁ E₂ v : 𝕜) : 𝕜[X] :=
  Polynomial.C (-F * (E₂ - 1)) * Polynomial.X + Polynomial.C (E₁ * E₂ - v ^ 2)

/-- Definitional unfolding of `vibronicRemP₂`. -/
theorem vibronicRemP₂_def (F E₁ E₂ v : 𝕜) :
    vibronicRemP₂ F E₁ E₂ v =
      Polynomial.C (-F * (E₂ - 1)) * Polynomial.X + Polynomial.C (E₁ * E₂ - v ^ 2) := by rfl

/-- `vibronicRemP₂` has degree strictly less than `3`. -/
theorem vibronicRemP₂_mem_degreeLT (F E₁ E₂ v : 𝕜) :
    vibronicRemP₂ F E₁ E₂ v ∈ Polynomial.degreeLT 𝕜 3 := by
  refine mem_degreeLT_of_natDegree_lt ?_
  rw [vibronicRemP₂_def]
  exact ((Polynomial.natDegree_add_le _ _).trans
    (max_le (natDegree_C_mul_X_le _)
      (by simp only [Polynomial.natDegree_C, Nat.zero_le]))).trans_lt (by decide)

/-- Degree-0 coefficient of `vibronicRemP₂`. -/
@[simp]
theorem vibronicRemP₂_coeff_zero (F E₁ E₂ v : 𝕜) :
    (vibronicRemP₂ F E₁ E₂ v).coeff 0 = E₁ * E₂ - v ^ 2 := by
  rw [vibronicRemP₂_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Degree-1 coefficient of `vibronicRemP₂`. -/
@[simp]
theorem vibronicRemP₂_coeff_one (F E₁ E₂ v : 𝕜) :
    (vibronicRemP₂ F E₁ E₂ v).coeff 1 = -F * (E₂ - 1) := by
  rw [vibronicRemP₂_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Degree-2 coefficient of `vibronicRemP₂`. -/
@[simp]
theorem vibronicRemP₂_coeff_two (F E₁ E₂ v : 𝕜) :
    (vibronicRemP₂ F E₁ E₂ v).coeff 2 = 0 := by
  rw [vibronicRemP₂_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Degree-3 coefficient of `vibronicRemP₂`. -/
@[simp]
theorem vibronicRemP₂_coeff_three (F E₁ E₂ v : 𝕜) :
    (vibronicRemP₂ F E₁ E₂ v).coeff 3 = 0 := by
  rw [vibronicRemP₂_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Degree-4 coefficient of `vibronicRemP₂`. -/
@[simp]
theorem vibronicRemP₂_coeff_four (F E₁ E₂ v : 𝕜) :
    (vibronicRemP₂ F E₁ E₂ v).coeff 4 = 0 := by
  rw [vibronicRemP₂_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Hidden `sl(2)` decomposition of `vibronicQuarticPolyOp` via Zhang's cubic identity
`M_X ∂³ = J₀ J₋² + (n / 2) ∂²`. -/
theorem vibronicQuarticPolyOp_eq_qes_decomposition (F E₁ E₂ v : 𝕜) (n : ℕ) :
    vibronicQuarticPolyOp F E₁ E₂ v =
      ((1 / 4 : 𝕜) • LieAlgebra.QES.lowerOp 𝕜 ^ 4 -
          LieAlgebra.QES.cartanOp 𝕜 n * LieAlgebra.QES.lowerOp 𝕜 ^ 2) +
        LieAlgebra.QES.secondOrderDiffOp (vibronicRemP₄ F E₁ E₂ n)
          (vibronicRemP₃ F E₁ E₂) (vibronicRemP₂ F E₁ E₂ v) := by
  refine LinearMap.ext fun p ↦ ?_
  rw [vibronicQuarticPolyOp_def, LieAlgebra.QES.mulXOp_mul_derivOp_cube (K := 𝕜) n]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp]
  rw [← LieAlgebra.QES.lowerOp_def (R := 𝕜), LieAlgebra.QES.secondOrderDiffOp_apply,
    LieAlgebra.QES.secondOrderDiffOp_apply, vibronicRemP₄_def, vibronicRemP₃_def,
    vibronicRemP₂_def, LieAlgebra.QES.lowerOp_def]
  simp only [LieAlgebra.QES.derivOp_pow_apply, Polynomial.smul_eq_C_mul, neg_div,
    map_add, map_sub, map_neg]
  ring

/-- Zhang algebraizability criterion for the second-order remainder of `vibronicQuarticPolyOp`:
it holds iff `F * ((n : 𝕜) + 1 - E₂) = 0`. -/
theorem vibronicRemainder_isQesAlgebraizable_iff (F E₁ E₂ v : 𝕜) (n : ℕ) :
    LieAlgebra.QES.IsQesAlgebraizable 𝕜 n (vibronicRemP₄ F E₁ E₂ n)
        (vibronicRemP₃ F E₁ E₂) (vibronicRemP₂ F E₁ E₂ v) ↔
      F * ((n : 𝕜) + 1 - E₂) = 0 := by
  rw [LieAlgebra.QES.isQesAlgebraizable_iff]
  refine ⟨fun ⟨_, _, _, _, _, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · simp only [vibronicRemP₂_coeff_one, vibronicRemP₄_coeff_three, vibronicRemP₃_coeff_two] at h
    linear_combination h
  · refine ⟨vibronicRemP₄_mem_degreeLT F E₁ E₂ n, vibronicRemP₃_mem_degreeLT F E₁ E₂,
      vibronicRemP₂_mem_degreeLT F E₁ E₂ v, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp only [vibronicRemP₂_coeff_one, vibronicRemP₄_coeff_three, vibronicRemP₃_coeff_two]
      linear_combination h

/-- Nondegenerate remainder algebraizability (`F ≠ 0`): `E₂ = (n : 𝕜) + 1`. -/
theorem vibronicRemainder_isQesAlgebraizable_iff_of_ne {F : 𝕜} (hF : F ≠ 0)
    (E₁ E₂ v : 𝕜) (n : ℕ) :
    LieAlgebra.QES.IsQesAlgebraizable 𝕜 n (vibronicRemP₄ F E₁ E₂ n)
        (vibronicRemP₃ F E₁ E₂) (vibronicRemP₂ F E₁ E₂ v) ↔
      E₂ = (n : 𝕜) + 1 := by
  rw [vibronicRemainder_isQesAlgebraizable_iff, mul_eq_zero, or_iff_right hF,
    sub_eq_zero, eq_comm]

private theorem lowerOp_pow_mem_degreeLT {n : ℕ} (k : ℕ) {p : 𝕜[X]}
    (hp : p ∈ Polynomial.degreeLT 𝕜 (n + 1)) :
    (LieAlgebra.QES.lowerOp 𝕜 ^ k) p ∈ Polynomial.degreeLT 𝕜 (n + 1) := by
  induction k generalizing p with
  | zero => simpa using hp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact LieAlgebra.QES.lowerOp_mem_degreeLT n (ih hp)

private theorem qesLeadPart_mem_degreeLT {n : ℕ} {p : 𝕜[X]}
    (hp : p ∈ Polynomial.degreeLT 𝕜 (n + 1)) :
    ((1 / 4 : 𝕜) • LieAlgebra.QES.lowerOp 𝕜 ^ 4 -
        LieAlgebra.QES.cartanOp 𝕜 n * LieAlgebra.QES.lowerOp 𝕜 ^ 2) p ∈
      Polynomial.degreeLT 𝕜 (n + 1) := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (lowerOp_pow_mem_degreeLT 4 hp))
    (LieAlgebra.QES.cartanOp_mem_degreeLT n (lowerOp_pow_mem_degreeLT 2 hp))

private theorem vibronicRemP₄_mul_deriv2_mem_degreeLT (F E₁ E₂ : 𝕜) (n : ℕ) {p : 𝕜[X]}
    (hp : p ∈ Polynomial.degreeLT 𝕜 (n + 1)) :
    vibronicRemP₄ F E₁ E₂ n * Polynomial.derivative^[2] p ∈ Polynomial.degreeLT 𝕜 (n + 1) := by
  by_cases h2 : p.natDegree < 2
  · rw [iterate_derivative_eq_zero_of_natDegree_lt h2, mul_zero]
    exact Submodule.zero_mem _
  · have hle : p.natDegree ≤ n := natDegree_le_of_mem_degreeLT hp
    refine mem_degreeLT_of_natDegree_lt ?_
    have hp4 : (vibronicRemP₄ F E₁ E₂ n).natDegree ≤ 2 := by
      rw [vibronicRemP₄_def]
      exact (Polynomial.natDegree_add_le _ _).trans <| max_le
        ((Polynomial.natDegree_sub_le _ _).trans <| max_le
          (Polynomial.natDegree_X_pow_le 2) ((natDegree_C_mul_X_le (F / 2)).trans (by decide)))
        (by simp only [Polynomial.natDegree_C, Nat.zero_le])
    have hd2 : (Polynomial.derivative^[2] p).natDegree ≤ p.natDegree - 2 :=
      natDegree_iterate_derivative_le 2 p
    exact ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add hp4 hd2)).trans_lt (by omega)

/-- When `F * ((n : 𝕜) + 1 - E₂) = 0`, `vibronicQuarticPolyOp F E₁ E₂ v` leaves
`Polynomial.degreeLT 𝕜 (n + 1)` invariant. -/
theorem vibronicQuarticPolyOp_mapsTo_degreeLT_of_eq {F E₁ E₂ v : 𝕜} {n : ℕ}
    (h : F * ((n : 𝕜) + 1 - E₂) = 0) {p : 𝕜[X]} (hp : p ∈ Polynomial.degreeLT 𝕜 (n + 1)) :
    vibronicQuarticPolyOp F E₁ E₂ v p ∈ Polynomial.degreeLT 𝕜 (n + 1) := by
  rw [vibronicQuarticPolyOp_eq_qes_decomposition F E₁ E₂ v n, LinearMap.add_apply]
  refine Submodule.add_mem _ (qesLeadPart_mem_degreeLT hp) ?_
  rw [LieAlgebra.QES.secondOrderDiffOp_apply]
  have h1 : vibronicRemP₄ F E₁ E₂ n * Polynomial.derivative^[2] p ∈
      Polynomial.degreeLT 𝕜 (n + 1) := vibronicRemP₄_mul_deriv2_mem_degreeLT F E₁ E₂ n hp
  have h2 : (Polynomial.C (1 - E₂ - E₁) * Polynomial.X - Polynomial.C F) *
      Polynomial.derivative p ∈ Polynomial.degreeLT 𝕜 (n + 1) := by
    by_cases h0 : p.natDegree < 1
    · have h1' : Polynomial.derivative^[1] p = 0 := iterate_derivative_eq_zero_of_natDegree_lt h0
      rw [Function.iterate_one] at h1'; rw [h1', mul_zero]; exact Submodule.zero_mem _
    · have hle : p.natDegree ≤ n := natDegree_le_of_mem_degreeLT hp
      refine mem_degreeLT_of_natDegree_lt ?_
      have hlin : (Polynomial.C (1 - E₂ - E₁) * Polynomial.X - Polynomial.C F).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans <| max_le
          (natDegree_C_mul_X_le _) (by simp only [Polynomial.natDegree_C, Nat.zero_le])
      exact ((Polynomial.natDegree_mul_le).trans
        (Nat.add_le_add hlin (Polynomial.natDegree_derivative_le p))).trans_lt (by omega)
  have h3 : Polynomial.C (E₁ * E₂ - v ^ 2) * p ∈ Polynomial.degreeLT 𝕜 (n + 1) := by
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hp
  have h4 : Polynomial.C F * LieAlgebra.QES.raiseOp 𝕜 n p ∈ Polynomial.degreeLT 𝕜 (n + 1) := by
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (LieAlgebra.QES.raiseOp_mem_degreeLT n hp)
  have heq : vibronicRemP₄ F E₁ E₂ n * Polynomial.derivative^[2] p +
      vibronicRemP₃ F E₁ E₂ * Polynomial.derivative p + vibronicRemP₂ F E₁ E₂ v * p =
      vibronicRemP₄ F E₁ E₂ n * Polynomial.derivative^[2] p +
      (Polynomial.C (1 - E₂ - E₁) * Polynomial.X - Polynomial.C F) * Polynomial.derivative p +
      Polynomial.C (E₁ * E₂ - v ^ 2) * p + Polynomial.C F * LieAlgebra.QES.raiseOp 𝕜 n p := by
    have hcoeff : -F * (E₂ - 1) = -(F * (n : 𝕜)) := by linear_combination h
    rw [vibronicRemP₃_def, vibronicRemP₂_def, LieAlgebra.QES.raiseOp_apply,
      ← Nat.cast_smul_eq_nsmul 𝕜 n, Polynomial.smul_eq_C_mul, hcoeff]
    simp only [map_neg, map_mul]
    ring
  rw [heq]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3) h4

/-- Characterization of `degreeLT 𝕜 (n + 1)` invariance for `vibronicQuarticPolyOp` over
characteristic zero fields and `1 ≤ n`: it holds iff `F * ((n : 𝕜) + 1 - E₂) = 0`. -/
theorem vibronicQuarticPolyOp_mapsTo_degreeLT_iff [CharZero 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (F E₁ E₂ v : 𝕜) :
    (∀ p ∈ Polynomial.degreeLT 𝕜 (n + 1),
        vibronicQuarticPolyOp F E₁ E₂ v p ∈ Polynomial.degreeLT 𝕜 (n + 1)) ↔
      F * ((n : 𝕜) + 1 - E₂) = 0 := by
  have hiff : (∀ p ∈ Polynomial.degreeLT 𝕜 (n + 1),
        vibronicQuarticPolyOp F E₁ E₂ v p ∈ Polynomial.degreeLT 𝕜 (n + 1)) ↔
      ∀ p ∈ Polynomial.degreeLT 𝕜 (n + 1),
        LieAlgebra.QES.secondOrderDiffOp (vibronicRemP₄ F E₁ E₂ n)
          (vibronicRemP₃ F E₁ E₂) (vibronicRemP₂ F E₁ E₂ v) p ∈
          Polynomial.degreeLT 𝕜 (n + 1) := by
    refine forall₂_congr fun p hp ↦ ?_
    rw [vibronicQuarticPolyOp_eq_qes_decomposition F E₁ E₂ v n, LinearMap.add_apply]
    exact Submodule.add_mem_iff_right _ (qesLeadPart_mem_degreeLT hp)
  rw [hiff, LieAlgebra.QES.mapsTo_degreeLT_secondOrderDiffOp_iff hn
    (vibronicRemP₄_mem_degreeLT F E₁ E₂ n) (vibronicRemP₃_mem_degreeLT F E₁ E₂)
    (vibronicRemP₂_mem_degreeLT F E₁ E₂ v), vibronicRemainder_isQesAlgebraizable_iff]

end RemainderPolynomials

/-! ### 3. Exceptional energy spectrum -/

/-- Dimensionless asymmetry shift parameter `b = F₂ * (1 / (m ħ Ω^3))^(1/2)`. -/
def bParam (ħ m Ω F₂ : ℝ) : ℝ := F₂ * (1 / (m * ħ * Ω ^ 3)) ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `bParam`. -/
theorem bParam_def (ħ m Ω F₂ : ℝ) :
    bParam ħ m Ω F₂ = F₂ * (1 / (m * ħ * Ω ^ 3)) ^ (1 / 2 : ℝ) := by rfl

/-- Expression of `bParam` via `Real.sqrt` for positive parameters. -/
theorem bParam_eq_div_sqrt {ħ m Ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω) (F₂ : ℝ) :
    bParam ħ m Ω F₂ = F₂ / Real.sqrt (m * ħ * Ω ^ 3) := by
  rw [bParam_def, one_div, Real.inv_rpow (by positivity), ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Dimensionless oscillator energy `ε = E / (ħ Ω) + 1 / 2`. -/
def epsilonEnergy (ħ Ω E : ℝ) : ℝ := E / (ħ * Ω) + 1 / 2

/-- Definitional unfolding of `epsilonEnergy`. -/
theorem epsilonEnergy_def (ħ Ω E : ℝ) : epsilonEnergy ħ Ω E = E / (ħ * Ω) + 1 / 2 := by rfl

/-- Exact energy relation for the `E₂ = n + 1` branch:
`dimlessE₂ ħ m Ω F₂ E = n + 1 ↔ epsilonEnergy ħ Ω E = (n + 2) - bParam ħ m Ω F₂ ^ 2 / 2`. -/
theorem dimlessE₂_eq_add_one_iff_epsilon {ħ m Ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω)
    (F₂ E : ℝ) (n : ℕ) :
    dimlessE₂ ħ m Ω F₂ E = (n : ℝ) + 1 ↔
      epsilonEnergy ħ Ω E = ((n : ℝ) + 2) - bParam ħ m Ω F₂ ^ 2 / 2 := by
  have hb : bParam ħ m Ω F₂ ^ 2 = F₂ ^ 2 / (m * ħ * Ω ^ 3) := by
    rw [bParam_eq_div_sqrt hħ hm hΩ, div_pow, Real.sq_sqrt (by positivity)]
  rw [dimlessE₂_def, epsilonEnergy_def, hb]
  have hmne := hm.ne'; have hħne := hħ.ne'; have hΩne := hΩ.ne'
  constructor <;> intro h <;> · field_simp at h ⊢; linarith

/-- Swapped-component exceptional energy relation (`F₁` in place of `F₂`). -/
theorem dimlessE₂_swap_eq_add_one_iff_epsilon {ħ m Ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω)
    (F₁ E : ℝ) (n : ℕ) :
    dimlessE₂ ħ m Ω F₁ E = (n : ℝ) + 1 ↔
      epsilonEnergy ħ Ω E = ((n : ℝ) + 2) - bParam ħ m Ω F₁ ^ 2 / 2 :=
  dimlessE₂_eq_add_one_iff_epsilon hħ hm hΩ F₁ E n

/-! ### 4. Polynomial-degree rigidity and `E₂ = n + 1` vs `E₂ = n` -/

private theorem coeff_vibronicQuarticPolyOp_natDegree_add_one {𝕜 : Type*} [Field 𝕜]
    (F E₁ E₂ v : 𝕜) (p : 𝕜[X]) :
    (vibronicQuarticPolyOp F E₁ E₂ v p).coeff (p.natDegree + 1) =
      F * ((p.natDegree : 𝕜) + 1 - E₂) * p.leadingCoeff := by
  set d := p.natDegree
  rw [vibronicQuarticPolyOp_apply]
  have hc4 : ((1 / 4 : 𝕜) • Polynomial.derivative^[4] p).coeff (d + 1) = 0 := by
    rw [AddMonoidAlgebra.coeff_smul_apply]
    by_cases hd : d < 4
    · rw [iterate_derivative_eq_zero_of_natDegree_lt hd, Polynomial.coeff_zero, smul_zero]
    · have hlt : (Polynomial.derivative^[4] p).natDegree < d + 1 :=
        (natDegree_iterate_derivative_le 4 p).trans_lt (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, smul_zero]
  have hc3 : (Polynomial.X * Polynomial.derivative^[3] p).coeff (d + 1) = 0 := by
    by_cases hd : d < 3
    · rw [iterate_derivative_eq_zero_of_natDegree_lt hd, mul_zero, Polynomial.coeff_zero]
    · have hlt : (Polynomial.X * Polynomial.derivative^[3] p).natDegree < d + 1 :=
        ((Polynomial.natDegree_mul_le).trans
          (Nat.add_le_add Polynomial.natDegree_X_le
            (natDegree_iterate_derivative_le 3 p))).trans_lt (by omega)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  have hc2 : ((Polynomial.X ^ 2 - Polynomial.C (F / 2) * Polynomial.X +
      Polynomial.C (E₁ / 2 + E₂ / 2 - 1)) * Polynomial.derivative^[2] p).coeff (d + 1) = 0 := by
    by_cases hd : d < 2
    · rw [iterate_derivative_eq_zero_of_natDegree_lt hd, mul_zero, Polynomial.coeff_zero]
    · have hp4 : (Polynomial.X ^ 2 - Polynomial.C (F / 2) * Polynomial.X +
          Polynomial.C (E₁ / 2 + E₂ / 2 - 1) : 𝕜[X]).natDegree ≤ 2 :=
        (Polynomial.natDegree_add_le _ _).trans <| max_le
          ((Polynomial.natDegree_sub_le _ _).trans <| max_le
            (Polynomial.natDegree_X_pow_le 2) ((natDegree_C_mul_X_le _).trans (by decide)))
          (by simp only [Polynomial.natDegree_C, Nat.zero_le])
      have hlt : ((Polynomial.X ^ 2 - Polynomial.C (F / 2) * Polynomial.X +
          Polynomial.C (E₁ / 2 + E₂ / 2 - 1)) * Polynomial.derivative^[2] p).natDegree <
          d + 1 :=
        ((Polynomial.natDegree_mul_le).trans
          (Nat.add_le_add hp4 (natDegree_iterate_derivative_le 2 p))).trans_lt (by omega)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  have hc1_lo : ((Polynomial.C (1 - E₂ - E₁) * Polynomial.X - Polynomial.C F) *
      Polynomial.derivative p).coeff (d + 1) = 0 := by
    by_cases hd : d < 1
    · have h0 : Polynomial.derivative^[1] p = 0 := iterate_derivative_eq_zero_of_natDegree_lt hd
      rw [Function.iterate_one] at h0; rw [h0, mul_zero, Polynomial.coeff_zero]
    · have hlin : (Polynomial.C (1 - E₂ - E₁) * Polynomial.X - Polynomial.C F).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans <| max_le
          (natDegree_C_mul_X_le _) (by simp only [Polynomial.natDegree_C, Nat.zero_le])
      have hlt : ((Polynomial.C (1 - E₂ - E₁) * Polynomial.X - Polynomial.C F) *
          Polynomial.derivative p).natDegree < d + 1 :=
        ((Polynomial.natDegree_mul_le).trans
          (Nat.add_le_add hlin (Polynomial.natDegree_derivative_le p))).trans_lt (by omega)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  have hc1_hi : (Polynomial.C F * Polynomial.X ^ 2 * Polynomial.derivative p).coeff (d + 1) =
      F * (d : 𝕜) * p.leadingCoeff := by
    by_cases hd0 : d = 0
    · have h0 : Polynomial.derivative^[1] p = 0 :=
        iterate_derivative_eq_zero_of_natDegree_lt (by omega)
      rw [Function.iterate_one] at h0
      simp [hd0, h0]
    · obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd0
      have hdp : p.natDegree = d' + 1 := hd'
      rw [show d = d' + 1 from hd', mul_assoc, Polynomial.coeff_C_mul,
        show d' + 1 + 1 = d' + 2 by omega, Polynomial.coeff_X_pow_mul,
        Polynomial.coeff_derivative, show d' + 1 = p.natDegree from hdp.symm,
        Polynomial.coeff_natDegree, hdp]
      push_cast; ring
  have hc0_lo : (Polynomial.C (E₁ * E₂ - v ^ 2) * p).coeff (d + 1) = 0 := by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d),
      mul_zero]
  have hc0_hi : (Polynomial.C (-F * (E₂ - 1)) * Polynomial.X * p).coeff (d + 1) =
      -F * (E₂ - 1) * p.leadingCoeff := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ← Polynomial.coeff_natDegree]
  have hsplit : (Polynomial.C F * Polynomial.X ^ 2 +
      Polynomial.C (1 - E₂ - E₁) * Polynomial.X - Polynomial.C F) * Polynomial.derivative p =
      Polynomial.C F * Polynomial.X ^ 2 * Polynomial.derivative p +
      (Polynomial.C (1 - E₂ - E₁) * Polynomial.X - Polynomial.C F) * Polynomial.derivative p := by
    ring
  have hsplit0 : (Polynomial.C (-F * (E₂ - 1)) * Polynomial.X + Polynomial.C (E₁ * E₂ - v ^ 2)) *
      p = Polynomial.C (-F * (E₂ - 1)) * Polynomial.X * p + Polynomial.C (E₁ * E₂ - v ^ 2) * p :=
    by ring
  rw [hsplit, hsplit0]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, hc4, hc3, hc2, hc1_lo, hc1_hi, hc0_lo,
    hc0_hi]
  ring

/-- Polynomial-degree rigidity for `vibronicQuarticPolyOp`: any nonzero polynomial kernel
element `p` when `F ≠ 0` forces `E₂ = (p.natDegree : 𝕜) + 1`. -/
theorem E₂_eq_natDegree_add_one_of_vibronicQuarticPolyOp_eq_zero {𝕜 : Type*} [Field 𝕜]
    {F E₁ E₂ v : 𝕜} (hF : F ≠ 0) {p : 𝕜[X]} (hp : p ≠ 0)
    (hq : vibronicQuarticPolyOp F E₁ E₂ v p = 0) :
    E₂ = (p.natDegree : 𝕜) + 1 := by
  have hc : (vibronicQuarticPolyOp F E₁ E₂ v p).coeff (p.natDegree + 1) = 0 := by
    rw [hq, Polynomial.coeff_zero]
  rw [coeff_vibronicQuarticPolyOp_natDegree_add_one] at hc
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hfac : (p.natDegree : 𝕜) + 1 - E₂ = 0 :=
    ((mul_eq_zero.mp hc).resolve_right hlc |> mul_eq_zero.mp).resolve_left hF
  exact (sub_eq_zero.mp hfac).symm

/-- Over any characteristic zero field, if `F ≠ 0` and `E₂ = 0`, then `vibronicQuarticPolyOp`
has no nonzero polynomial kernel element. -/
theorem not_vibronicQuarticPolyOp_eq_zero_of_E₂_zero {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {F E₁ E₂ v : 𝕜} (hF : F ≠ 0) (hE₂ : E₂ = 0) :
    ∀ p : 𝕜[X], p ≠ 0 → vibronicQuarticPolyOp F E₁ E₂ v p ≠ 0 := by
  intro p hp hq
  have h := E₂_eq_natDegree_add_one_of_vibronicQuarticPolyOp_eq_zero hF hp hq
  rw [hE₂] at h
  have h0 : ((p.natDegree + 1 : ℕ) : 𝕜) = 0 := by push_cast; exact h.symm
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p.natDegree) h0

private theorem natDegree_vibronicFirstPolyOp {F E₁ : ℝ} (hF : F ≠ 0) {y : ℝ[X]} (hy : y ≠ 0) :
    (vibronicFirstPolyOp F E₁ y).natDegree = y.natDegree + 1 := by
  set d := y.natDegree
  rw [vibronicFirstPolyOp_apply]
  have hle : (Polynomial.C (1 / 2 : ℝ) * Polynomial.derivative^[2] y -
      Polynomial.X * Polynomial.derivative y +
      (Polynomial.C (-F) * Polynomial.X + Polynomial.C E₁) * y).natDegree ≤ d + 1 := by
    have ht1 : (Polynomial.C (1 / 2 : ℝ) * Polynomial.derivative^[2] y).natDegree ≤ d + 1 := by
      by_cases hd : d < 2
      · rw [iterate_derivative_eq_zero_of_natDegree_lt hd, mul_zero, Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · exact ((Polynomial.natDegree_mul_le).trans (by
          simpa using natDegree_iterate_derivative_le 2 y)).trans (by omega)
    have ht2 : (Polynomial.X * Polynomial.derivative y).natDegree ≤ d + 1 := by
      by_cases hd : d < 1
      · have h0 : Polynomial.derivative^[1] y = 0 := iterate_derivative_eq_zero_of_natDegree_lt hd
        rw [Function.iterate_one] at h0
        rw [h0, mul_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · exact ((Polynomial.natDegree_mul_le).trans
          (Nat.add_le_add Polynomial.natDegree_X_le (Polynomial.natDegree_derivative_le y))).trans
          (by omega)
    have ht3 : ((Polynomial.C (-F) * Polynomial.X + Polynomial.C E₁) * y).natDegree ≤ d + 1 :=
      (Polynomial.natDegree_mul_le).trans <| (Nat.add_le_add
        ((Polynomial.natDegree_add_le _ _).trans <| max_le
          (natDegree_C_mul_X_le _) (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
        (le_refl d)).trans (by omega)
    exact (Polynomial.natDegree_add_le _ _).trans <| max_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le ht1 ht2)) ht3
  have hcoeff : (Polynomial.C (1 / 2 : ℝ) * Polynomial.derivative^[2] y -
      Polynomial.X * Polynomial.derivative y +
      (Polynomial.C (-F) * Polynomial.X + Polynomial.C E₁) * y).coeff (d + 1) =
      -F * y.leadingCoeff := by
    have hc1 : (Polynomial.C (1 / 2 : ℝ) * Polynomial.derivative^[2] y).coeff (d + 1) = 0 := by
      by_cases hd : d < 2
      · rw [iterate_derivative_eq_zero_of_natDegree_lt hd, mul_zero, Polynomial.coeff_zero]
      · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        exact ((Polynomial.natDegree_mul_le).trans (by
          simpa using natDegree_iterate_derivative_le 2 y)).trans_lt (by omega)
    have hc2 : (Polynomial.X * Polynomial.derivative y).coeff (d + 1) = 0 := by
      by_cases hd : d < 1
      · have h0 : Polynomial.derivative^[1] y = 0 := iterate_derivative_eq_zero_of_natDegree_lt hd
        rw [Function.iterate_one] at h0; rw [h0, mul_zero, Polynomial.coeff_zero]
      · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        exact ((Polynomial.natDegree_mul_le).trans
          (Nat.add_le_add Polynomial.natDegree_X_le
            (Polynomial.natDegree_derivative_le y))).trans_lt (by omega)
    have hc3_lo : (Polynomial.C E₁ * y).coeff (d + 1) = 0 := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d),
        mul_zero]
    have hc3_hi : (Polynomial.C (-F) * Polynomial.X * y).coeff (d + 1) =
        -F * y.leadingCoeff := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ← Polynomial.coeff_natDegree]
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_add,
      hc1, hc2, hc3_lo, hc3_hi]
    ring
  have hne : (Polynomial.C (1 / 2 : ℝ) * Polynomial.derivative^[2] y -
      Polynomial.X * Polynomial.derivative y +
      (Polynomial.C (-F) * Polynomial.X + Polynomial.C E₁) * y).coeff (d + 1) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (neg_ne_zero.mpr hF) (Polynomial.leadingCoeff_ne_zero.mpr hy)
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

/-- Polynomial-degree rigidity for `IsGaussianVibronicSol`: for `F ≠ 0` and `v ≠ 0`, any
nontrivial polynomial solution `(y₁, y₂)` has `y₁ ≠ 0`, `y₂.natDegree = y₁.natDegree + 1`,
and `E₂ = (y₁.natDegree : ℝ) + 1`. -/
theorem E₂_eq_natDegree_add_one_of_isGaussianVibronicSol_poly {F E₁ E₂ v : ℝ}
    (hF : F ≠ 0) (hv : v ≠ 0) (y₁ y₂ : ℝ[X]) (hne : y₁ ≠ 0 ∨ y₂ ≠ 0)
    (hsol : IsGaussianVibronicSol F E₁ E₂ v (fun z ↦ y₁.eval z) (fun z ↦ y₂.eval z)) :
    y₁ ≠ 0 ∧ y₂.natDegree = y₁.natDegree + 1 ∧ E₂ = (y₁.natDegree : ℝ) + 1 := by
  obtain ⟨_, hq, hy2⟩ := (isGaussianVibronicSol_iff_vibronicQuarticOp hv _ _).mp hsol
  have hq_poly : vibronicQuarticPolyOp F E₁ E₂ v y₁ = 0 := Polynomial.funext fun z ↦ by
    rw [eval_vibronicQuarticPolyOp, hq z, Polynomial.eval_zero]
  have hy2_poly : y₂ = Polynomial.C v⁻¹ * vibronicFirstPolyOp F E₁ y₁ :=
    Polynomial.funext fun z ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_vibronicFirstPolyOp, hy2 z]
  have hy1 : y₁ ≠ 0 := by
    intro h0
    subst h0
    have hz : y₂ = 0 := by simp [hy2_poly]
    exact hne.elim (fun h ↦ h rfl) (fun h ↦ h hz)
  have hdeg2 : y₂.natDegree = y₁.natDegree + 1 := by
    rw [hy2_poly, Polynomial.natDegree_C_mul (inv_ne_zero hv),
      natDegree_vibronicFirstPolyOp hF hy1]
  exact ⟨hy1, hdeg2, E₂_eq_natDegree_add_one_of_vibronicQuarticPolyOp_eq_zero hF hy1 hq_poly⟩

/-- When `F ≠ 0`, `v ≠ 0`, and `E₂ = 0`, `IsGaussianVibronicSol` admits no nontrivial
polynomial solution `(y₁, y₂)`. -/
theorem not_isGaussianVibronicSol_poly_of_E₂_zero {F E₁ E₂ v : ℝ}
    (hF : F ≠ 0) (hv : v ≠ 0) (hE₂ : E₂ = 0) (y₁ y₂ : ℝ[X]) (hne : y₁ ≠ 0 ∨ y₂ ≠ 0) :
    ¬ IsGaussianVibronicSol F E₁ E₂ v (fun z ↦ y₁.eval z) (fun z ↦ y₂.eval z) := by
  intro hsol
  obtain ⟨_, _, h⟩ := E₂_eq_natDegree_add_one_of_isGaussianVibronicSol_poly hF hv y₁ y₂ hne hsol
  rw [hE₂] at h
  linarith [Nat.cast_nonneg (α := ℝ) y₁.natDegree]

private theorem gaussian_witness_deg0 :
    IsGaussianVibronicSol 1 1 1 1
      (fun z ↦ (1 : ℝ[X]).eval z) (fun z ↦ (-Polynomial.X + 1 : ℝ[X]).eval z) := by
  rw [isGaussianVibronicSol_iff]
  refine ⟨isTwiceDiff_poly_eval _, isTwiceDiff_poly_eval _, fun z ↦ ?_⟩
  rw [← iteratedDeriv_one, ← iteratedDeriv_one (f := fun z ↦ (-Polynomial.X + 1 : ℝ[X]).eval z),
    iteratedDeriv_poly_eval 1 (1 : ℝ[X]) z,
    iteratedDeriv_poly_eval 1 (-Polynomial.X + 1 : ℝ[X]) z,
    iteratedDeriv_poly_eval 2 (1 : ℝ[X]) z,
    iteratedDeriv_poly_eval 2 (-Polynomial.X + 1 : ℝ[X]) z]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Polynomial.derivative_one,
    Polynomial.derivative_add, Polynomial.derivative_neg, Polynomial.derivative_X, add_zero,
    Polynomial.derivative_zero, Polynomial.eval_zero, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_add, Polynomial.eval_X]
  constructor <;> ring

/-- Concrete erratum witness for `main.tex` `\label{energy 1}` at physical parameters
`ħ = m = Ω = 1, F₁ = -1, F₂ = 0, V = 1`:
* At `n = 0` (`E₂ = 0`, `ε = 1 - b² / 2`), neither `IsGaussianVibronicSol` nor
  `vibronicQuarticPolyOp = 0` has a nonzero polynomial solution.
* At `n = 1` (`E₂ = 1`, `ε = 2 - b² / 2`), `(y₁, y₂) = (1, -X + 1)` is an exact polynomial
  solution of `y₁`-degree `0` (not `1`), and every nontrivial polynomial solution has
  `y₁.natDegree = 0`. -/
theorem exists_paperEnergyFormula_no_poly_sol :
    ∃ (ħ m Ω F₁ F₂ V E₀ E₁' : ℝ),
      0 < ħ ∧ 0 < m ∧ 0 < Ω ∧ V ≠ 0 ∧
        epsilonEnergy ħ Ω E₀ = 1 - bParam ħ m Ω F₂ ^ 2 / 2 ∧
        dimlessE₂ ħ m Ω F₂ E₀ = 0 ∧
        (∀ y₁ y₂ : ℝ[X], y₁ ≠ 0 ∨ y₂ ≠ 0 →
          ¬ IsGaussianVibronicSol (dimlessF ħ m Ω F₁ F₂) (dimlessE₁ ħ m Ω F₁ F₂ E₀)
            (dimlessE₂ ħ m Ω F₂ E₀) (dimlessV ħ Ω V)
            (fun z ↦ y₁.eval z) (fun z ↦ y₂.eval z)) ∧
        (∀ p : ℝ[X], p ≠ 0 →
          vibronicQuarticPolyOp (dimlessF ħ m Ω F₁ F₂) (dimlessE₁ ħ m Ω F₁ F₂ E₀)
            (dimlessE₂ ħ m Ω F₂ E₀) (dimlessV ħ Ω V) p ≠ 0) ∧
        epsilonEnergy ħ Ω E₁' = 2 - bParam ħ m Ω F₂ ^ 2 / 2 ∧
        dimlessE₂ ħ m Ω F₂ E₁' = 1 ∧
        IsGaussianVibronicSol (dimlessF ħ m Ω F₁ F₂) (dimlessE₁ ħ m Ω F₁ F₂ E₁')
          (dimlessE₂ ħ m Ω F₂ E₁') (dimlessV ħ Ω V)
          (fun z ↦ (1 : ℝ[X]).eval z) (fun z ↦ (-Polynomial.X + 1 : ℝ[X]).eval z) ∧
        (1 : ℝ[X]).natDegree = 0 ∧
        (∀ y₁ y₂ : ℝ[X], y₁ ≠ 0 ∨ y₂ ≠ 0 →
          IsGaussianVibronicSol (dimlessF ħ m Ω F₁ F₂) (dimlessE₁ ħ m Ω F₁ F₂ E₁')
            (dimlessE₂ ħ m Ω F₂ E₁') (dimlessV ħ Ω V)
            (fun z ↦ y₁.eval z) (fun z ↦ y₂.eval z) →
          y₁.natDegree = 0) := by
  have hF : dimlessF 1 1 1 (-1) 0 = 1 := by simp [dimlessF_def]
  have hv : dimlessV 1 1 1 = 1 := by simp [dimlessV_def]
  have hb : bParam 1 1 1 0 = 0 := by simp [bParam_def]
  have hE1_0 : dimlessE₁ 1 1 1 (-1) 0 (1 / 2) = 0 := by simp [dimlessE₁_def]
  have hE2_0 : dimlessE₂ 1 1 1 0 (1 / 2) = 0 := by simp [dimlessE₂_def]
  have hE1_1 : dimlessE₁ 1 1 1 (-1) 0 (3 / 2) = 1 := by simp [dimlessE₁_def]; norm_num
  have hE2_1 : dimlessE₂ 1 1 1 0 (3 / 2) = 1 := by simp [dimlessE₂_def]; norm_num
  refine ⟨1, 1, 1, -1, 0, 1, 1 / 2, 3 / 2,
    one_pos, one_pos, one_pos, one_ne_zero, ?_, hE2_0, ?_, ?_, ?_, hE2_1, ?_, by simp, ?_⟩
  · rw [epsilonEnergy_def, hb]; norm_num
  · exact fun y₁ y₂ hne ↦ not_isGaussianVibronicSol_poly_of_E₂_zero
      (by rw [hF]; exact one_ne_zero) (by rw [hv]; exact one_ne_zero) hE2_0 y₁ y₂ hne
  · exact not_vibronicQuarticPolyOp_eq_zero_of_E₂_zero
      (by rw [hF]; exact one_ne_zero) hE2_0
  · rw [epsilonEnergy_def, hb]; norm_num
  · rw [hF, hE1_1, hE2_1, hv]; exact gaussian_witness_deg0
  · intro y₁ y₂ hne hsol
    obtain ⟨_, _, hdeg⟩ := E₂_eq_natDegree_add_one_of_isGaussianVibronicSol_poly
      (by rw [hF]; exact one_ne_zero) (by rw [hv]; exact one_ne_zero) y₁ y₂ hne hsol
    rw [hE2_1] at hdeg
    have hnat : ((y₁.natDegree : ℝ)) = 0 := by linarith
    exact Nat.cast_eq_zero.mp hnat

end Papers.arxiv_2502_21145
