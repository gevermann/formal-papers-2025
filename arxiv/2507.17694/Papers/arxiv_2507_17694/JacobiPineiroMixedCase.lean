module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2507_17694.JacobiPineiroBridge
import PaperLib.LinearAlgebra.Matrix.DiagDominant
import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Section 6 Matrix (`16 × 16`) and Mixed-Type (`12 × 12`) Jacobi–Piñeiro Gauss–Borel Existence

Formalizes the remaining Section 6 Jacobi–Piñeiro `npq`-truncation Gauss–Borel factorizations
(`arXiv:2507.17694v2`):

1. **Example 2 (`q = 2, p = 2, n = 4`, `16 × 16`)**: unique nonsymmetric Gauss–Borel factorization
   of `jacobiPineiroEx2MomentMatrix.semiInfTrunc 15`.
2. **Example 3 (`q = 2, p = 3, n = 2`, `12 × 12`)**: the signed measure matrix
   `jacobiPineiroEx3SignedMeasure`, semi-infinite moment matrix `jacobiPineiroEx3MomentMatrix`,
   `12 × 12` truncation `jacobiPineiroEx3Moment12`, exact closed-form Gamma/rational block
   evaluation `jacobiPineiro_mixedType_momentBlock_eq`, and unique nonsymmetric Gauss–Borel
   factorization of `jacobiPineiroEx3MomentMatrix.semiInfTrunc 11`.

All results are proved under standard Lean axioms using explicit rational decompositions (`π` and
the lemniscatic constant `√π Γ(3/4) / Γ(1/4)` evaluated via `Real.jacobiTheta₃ 1`), integer-scaled
unitriangular preconditioning, and strict row diagonal dominance across all leading principal
minors.

## Main declarations

* `jacobiPineiroEx3SignedMeasure`, `jacobiPineiroEx3MomentMatrix`, `jacobiPineiroEx3Moment12`, and
  `jacobiPineiro_mixedType_momentBlock_eq`.
* `existsUnique_isGaussBorel_jacobiPineiroEx2Moment16`.
* `existsUnique_isGaussBorel_jacobiPineiroEx3Moment12`.

## Source correspondence

* Section 6 (`arXiv:2507.17694v2`, lines 1701–1721): Example 2 (`q = 2, p = 2, n = 4`, `npq = 16`)
  and Example 3 (`q = 2, p = 3, n = 2`, `npq = 12`).

## Formalization Notes

* Documented parameter-domain, Example 1 swap, Example 2 `A_{(1, 1)}` sign, and Section 6
  parameter non-integer-difference errata are formalized in `JacobiPineiroIntegrals`,
  `JacobiPineiroExamples`, and `JacobiPineiroMatrixCase`.
-/

public section

open MeasureTheory Set
open scoped Matrix Real

namespace Papers.arxiv_2507_17694

/-! ### 1. Example 3 (`q = 2, p = 3`) Signed Measure, Moment Matrix, and Block Formulas -/

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩; fin_cases i; exacts [h0, h1, h2]

/-- The `2 × 3` signed measure matrix for Section 6 Example 3 (`q = 2, p = 3`). -/
noncomputable def jacobiPineiroEx3SignedMeasure :
    Matrix (Fin 2) (Fin 3) (SignedMeasure (ℝ × ℝ)) :=
  jacobiPineiroSignedMeasureMatrix 0 ![1 / 2, 0] ![1, 1 / 2]
    ![0, 1 / 4, 1 / 2] ![0, 3 / 2, 1 / 4]
    jacobiPineiro_mixedType_admissible.1
    jacobiPineiro_mixedType_admissible.2.1
    jacobiPineiro_mixedType_admissible.2.2.1

/-- Definitional unfolding of `jacobiPineiroEx3SignedMeasure`. -/
theorem jacobiPineiroEx3SignedMeasure_def :
    jacobiPineiroEx3SignedMeasure =
      jacobiPineiroSignedMeasureMatrix 0 ![1 / 2, 0] ![1, 1 / 2]
        ![0, 1 / 4, 1 / 2] ![0, 3 / 2, 1 / 4]
        jacobiPineiro_mixedType_admissible.1
        jacobiPineiro_mixedType_admissible.2.1
        jacobiPineiro_mixedType_admissible.2.2.1 := by rfl

/-- Entrywise formula for `jacobiPineiroEx3SignedMeasure`. -/
@[simp, grind =] theorem jacobiPineiroEx3SignedMeasure_apply (b : Fin 2) (a : Fin 3) :
    jacobiPineiroEx3SignedMeasure b a =
      jacobiPineiroSignedMeasureMatrix 0 ![1 / 2, 0] ![1, 1 / 2]
        ![0, 1 / 4, 1 / 2] ![0, 3 / 2, 1 / 4]
        jacobiPineiro_mixedType_admissible.1
        jacobiPineiro_mixedType_admissible.2.1
        jacobiPineiro_mixedType_admissible.2.2.1 b a := by rfl

/-- Semi-infinite moment matrix of Section 6 Example 3 (`q = 2, p = 3`) over
`closure bivariateTriangle`. -/
noncomputable def jacobiPineiroEx3MomentMatrix : Matrix ℕ ℕ ℝ :=
  momentMatrix 2 3 (closure bivariateTriangle) jacobiPineiroEx3SignedMeasure

/-- Definitional unfolding of `jacobiPineiroEx3MomentMatrix`. -/
theorem jacobiPineiroEx3MomentMatrix_def :
    jacobiPineiroEx3MomentMatrix =
      momentMatrix 2 3 (closure bivariateTriangle) jacobiPineiroEx3SignedMeasure := by rfl

/-- Entrywise formula for `jacobiPineiroEx3MomentMatrix`. -/
@[simp, grind =] theorem jacobiPineiroEx3MomentMatrix_apply (m n : ℕ) :
    jacobiPineiroEx3MomentMatrix m n =
      momentMatrix 2 3 (closure bivariateTriangle) jacobiPineiroEx3SignedMeasure m n := by rfl

/-- Leading `12 × 12` (`npq = 12`) truncation of `jacobiPineiroEx3MomentMatrix`. -/
noncomputable def jacobiPineiroEx3Moment12 : Matrix (Fin 12) (Fin 12) ℝ :=
  jacobiPineiroEx3MomentMatrix.semiInfTrunc 11

/-- Definitional unfolding of `jacobiPineiroEx3Moment12`. -/
theorem jacobiPineiroEx3Moment12_def :
    jacobiPineiroEx3Moment12 = jacobiPineiroEx3MomentMatrix.semiInfTrunc 11 := by rfl

/-- Entrywise formula for `jacobiPineiroEx3Moment12`. -/
@[simp, grind =] theorem jacobiPineiroEx3Moment12_apply (r c : Fin 12) :
    jacobiPineiroEx3Moment12 r c = jacobiPineiroEx3MomentMatrix r.1 c.1 := by rfl

private noncomputable def ex3Kappa : ℝ :=
  Real.sqrt Real.pi * Real.Gamma (3 / 4) / Real.Gamma (1 / 4)

/-- Closed-form Gamma/rational evaluation of `jacobiPineiroMomentBlock` for Section 6 Example 3
(`q = 2, p = 3`). -/
theorem jacobiPineiro_mixedType_momentBlock_eq (i j : ℕ) :
    jacobiPineiroMomentBlock 0 ![1 / 2, 0] ![1, 1 / 2]
        ![0, 1 / 4, 1 / 2] ![0, 3 / 2, 1 / 4] i j =
      Matrix.of
        ![![((i.factorial : ℝ) * (∏ k ∈ Finset.range (j + 1), ((1 / 2 : ℝ) + k))) /
              (∏ k ∈ Finset.range (i + j + 4), ((1 / 2 : ℝ) + k)),
            (Real.sqrt Real.pi * Real.Gamma (3 / 4) / Real.Gamma (1 / 4)) *
              (((i.factorial : ℝ) * (∏ k ∈ Finset.range (j + 1), ((3 / 4 : ℝ) + k)) *
                (15 / 8 : ℝ)) /
                (∏ k ∈ Finset.range (i + j + 6), ((1 / 4 : ℝ) + k))),
            ((i.factorial : ℝ) * ((j + 1).factorial : ℝ) * (5 / 16 : ℝ)) /
              (∏ k ∈ Finset.range (i + j + 5), ((1 / 4 : ℝ) + k))],
          ![((i.factorial : ℝ) * (j.factorial : ℝ) * (1 / 2 : ℝ)) /
              (∏ k ∈ Finset.range (i + j + 3), ((1 / 2 : ℝ) + k)),
            (2 * (i.factorial : ℝ) * (∏ k ∈ Finset.range (j + 1), ((1 / 4 : ℝ) + k))) /
              (∏ k ∈ Finset.range (i + j + 5), ((1 / 4 : ℝ) + k)),
            (Real.sqrt Real.pi * Real.Gamma (3 / 4) / Real.Gamma (1 / 4)) *
              (((i.factorial : ℝ) * (∏ k ∈ Finset.range (j + 1), ((1 / 2 : ℝ) + k)) *
                (3 / 4 : ℝ)) /
                (∏ k ∈ Finset.range (i + j + 4), ((1 / 4 : ℝ) + k)))]] := by
  have h12 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hp12 (n : ℕ) : (∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ by positivity
  have hp14 (n : ℕ) : (∏ k ∈ Finset.range n, ((1 / 4 : ℝ) + k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ by positivity
  have hG12 : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨forall_fin_three.mpr ⟨?_, ?_, ?_⟩,
    forall_fin_three.mpr ⟨?_, ?_, ?_⟩⟩) <;>
    (rw [jacobiPineiroMomentBlock_apply_eq_gamma jacobiPineiro_mixedType_admissible.1
        jacobiPineiro_mixedType_admissible.2.1 jacobiPineiro_mixedType_admissible.2.2.1 i j,
        Matrix.of_apply]
     dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
       Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one])
  · rw [show (0 : ℝ) + (i : ℝ) + 1 = (i : ℝ) + 1 by ring,
      show (j : ℝ) + 1 / 2 + 0 + 1 = (1 / 2 : ℝ) + ((j + 1 : ℕ) : ℝ) by push_cast; ring,
      show (1 : ℝ) + 0 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num,
      show (0 : ℝ) + (i : ℝ) + (j : ℝ) + 1 / 2 + 0 + 1 + 0 + 3 =
        (1 / 2 : ℝ) + ((i + j + 4 : ℕ) : ℝ) by push_cast; ring,
      Real.Gamma_nat_eq_factorial i, Real.Gamma_nat_eq_factorial 1,
      ← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 1 / 2) (j + 1),
      ← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 1 / 2) (i + j + 4)]
    set p1 := ∏ k ∈ Finset.range (j + 1), ((1 / 2 : ℝ) + k)
    set p2 := ∏ k ∈ Finset.range (i + j + 4), ((1 / 2 : ℝ) + k)
    have hp2 : p2 ≠ 0 := hp12 _
    field_simp [h12, hp2]
    norm_num
  · rw [show (0 : ℝ) + (i : ℝ) + 1 = (i : ℝ) + 1 by ring,
      show (j : ℝ) + 1 / 2 + 1 / 4 + 1 = (3 / 4 : ℝ) + ((j + 1 : ℕ) : ℝ) by push_cast; ring,
      show (1 : ℝ) + 3 / 2 + 1 = (1 / 2 : ℝ) + ((3 : ℕ) : ℝ) by norm_num,
      show (0 : ℝ) + (i : ℝ) + (j : ℝ) + 1 / 2 + 1 / 4 + 1 + 3 / 2 + 3 =
        (1 / 4 : ℝ) + ((i + j + 6 : ℕ) : ℝ) by push_cast; ring,
      Real.Gamma_nat_eq_factorial i,
      ← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 3 / 4) (j + 1),
      ← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 1 / 2) 3,
      ← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 1 / 4) (i + j + 6),
      hG12]
    have hp3 : ∏ k ∈ Finset.range 3, ((1 / 2 : ℝ) + k) = 15 / 8 := by
      simp [Finset.prod_range_succ]; norm_num
    rw [hp3]
    set p1 := ∏ k ∈ Finset.range (j + 1), ((3 / 4 : ℝ) + k)
    set p2 := ∏ k ∈ Finset.range (i + j + 6), ((1 / 4 : ℝ) + k)
    have hp2 : p2 ≠ 0 := hp14 _
    field_simp [h14, hp2]
  · rw [show (0 : ℝ) + (i : ℝ) + 1 = (i : ℝ) + 1 by ring,
      show (j : ℝ) + 1 / 2 + 1 / 2 + 1 = ((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      show (1 : ℝ) + 1 / 4 + 1 = (1 / 4 : ℝ) + ((2 : ℕ) : ℝ) by norm_num,
      show (0 : ℝ) + (i : ℝ) + (j : ℝ) + 1 / 2 + 1 / 2 + 1 + 1 / 4 + 3 =
        (1 / 4 : ℝ) + ((i + j + 5 : ℕ) : ℝ) by push_cast; ring,
      Real.Gamma_nat_eq_factorial i, Real.Gamma_nat_eq_factorial (j + 1),
      ← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 1 / 4) 2,
      ← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 1 / 4) (i + j + 5)]
    have hp2 : ∏ k ∈ Finset.range 2, ((1 / 4 : ℝ) + k) = 5 / 16 := by
      simp [Finset.prod_range_succ]; norm_num
    rw [hp2]
    set p2 := ∏ k ∈ Finset.range (i + j + 5), ((1 / 4 : ℝ) + k)
    have hp2' : p2 ≠ 0 := hp14 _
    field_simp [h14, hp2']
  · rw [show (0 : ℝ) + (i : ℝ) + 1 = (i : ℝ) + 1 by ring,
      show (j : ℝ) + 0 + 0 + 1 = (j : ℝ) + 1 by ring,
      show (1 / 2 : ℝ) + 0 + 1 = (1 / 2 : ℝ) + ((1 : ℕ) : ℝ) by norm_num,
      show (0 : ℝ) + (i : ℝ) + (j : ℝ) + 0 + 0 + 1 / 2 + 0 + 3 =
        (1 / 2 : ℝ) + ((i + j + 3 : ℕ) : ℝ) by push_cast; ring,
      Real.Gamma_nat_eq_factorial i, Real.Gamma_nat_eq_factorial j,
      ← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 1 / 2) 1,
      ← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 1 / 2) (i + j + 3)]
    simp only [Finset.prod_range_one, Nat.cast_zero, add_zero]
    set p2 := ∏ k ∈ Finset.range (i + j + 3), ((1 / 2 : ℝ) + k)
    have hp2 : p2 ≠ 0 := hp12 _
    field_simp [h12, hp2]
  · rw [show (0 : ℝ) + (i : ℝ) + 1 = (i : ℝ) + 1 by ring,
      show (j : ℝ) + 0 + 1 / 4 + 1 = (1 / 4 : ℝ) + ((j + 1 : ℕ) : ℝ) by push_cast; ring,
      show (1 / 2 : ℝ) + 3 / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
      show (0 : ℝ) + (i : ℝ) + (j : ℝ) + 0 + 1 / 4 + 1 / 2 + 3 / 2 + 3 =
        (1 / 4 : ℝ) + ((i + j + 5 : ℕ) : ℝ) by push_cast; ring,
      Real.Gamma_nat_eq_factorial i, Real.Gamma_nat_eq_factorial 2,
      ← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 1 / 4) (j + 1),
      ← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 1 / 4) (i + j + 5)]
    set p1 := ∏ k ∈ Finset.range (j + 1), ((1 / 4 : ℝ) + k)
    set p2 := ∏ k ∈ Finset.range (i + j + 5), ((1 / 4 : ℝ) + k)
    have hp2 : p2 ≠ 0 := hp14 _
    field_simp [h14, hp2]
    norm_num
  · rw [show (0 : ℝ) + (i : ℝ) + 1 = (i : ℝ) + 1 by ring,
      show (j : ℝ) + 0 + 1 / 2 + 1 = (1 / 2 : ℝ) + ((j + 1 : ℕ) : ℝ) by push_cast; ring,
      show (1 / 2 : ℝ) + 1 / 4 + 1 = (3 / 4 : ℝ) + ((1 : ℕ) : ℝ) by norm_num,
      show (0 : ℝ) + (i : ℝ) + (j : ℝ) + 0 + 1 / 2 + 1 / 2 + 1 / 4 + 3 =
        (1 / 4 : ℝ) + ((i + j + 4 : ℕ) : ℝ) by push_cast; ring,
      Real.Gamma_nat_eq_factorial i,
      ← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 1 / 2) (j + 1),
      ← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 3 / 4) 1,
      ← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 1 / 4) (i + j + 4),
      hG12]
    simp only [Finset.prod_range_one, Nat.cast_zero, add_zero]
    set p1 := ∏ k ∈ Finset.range (j + 1), ((1 / 2 : ℝ) + k)
    set p2 := ∏ k ∈ Finset.range (i + j + 4), ((1 / 4 : ℝ) + k)
    have hp2 : p2 ≠ 0 := hp14 _
    field_simp [h14, hp2]

/-! ### 2. Lemniscatic Bounds on `exp (-π)`, `ϑ₃(1)`, and `κ₁ = √π Γ(3/4) / Γ(1/4)` -/

private lemma ex3Kappa_eq_theta :
    ex3Kappa = 1 / (Real.sqrt 2 * Real.jacobiTheta₃ 1 ^ 2) := by
  have h14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hpi14 : Real.pi ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpi34 : Real.pi ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpow : Real.pi ^ ((3 : ℝ) / 4) = Real.sqrt Real.pi * Real.pi ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    norm_num
  rw [sq]
  nth_rw 1 [Real.jacobiTheta₃_one_eq_Gamma_one_fourth]
  rw [Real.jacobiTheta₃_one_eq_Gamma_three_fourths, ex3Kappa]
  field_simp [h14, h34, hsq2, hpi14, hpi34]
  rw [hpow]

private lemma exp_neg_pi_bounds :
    (4321391826373 / 10 ^ 14 : ℝ) ≤ Real.exp (-Real.pi) ∧
      Real.exp (-Real.pi) ≤ (4321391826380 / 10 ^ 14 : ℝ) := by
  let pi0 : ℝ := 314159265359 / 10 ^ 11
  have hsplit : Real.exp (-Real.pi) =
      (Real.exp 1)⁻¹ ^ 3 * Real.exp (3 - pi0) * Real.exp (pi0 - Real.pi) := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  -- 1. Bounds on (exp 1)⁻¹ ^ 3
  have he1 := abs_sub_le_iff.mp Real.exp_one_near_20
  have he1_lo : (363916618873 / 133877442384 - 1 / 10 ^ 20 : ℝ) ≤ Real.exp 1 := by linarith [he1.2]
  have he1_hi : Real.exp 1 ≤ (363916618873 / 133877442384 + 1 / 10 ^ 20 : ℝ) := by linarith [he1.1]
  have hinv_lo : (363916618873 / 133877442384 + 1 / 10 ^ 20 : ℝ)⁻¹ ^ 3 ≤ (Real.exp 1)⁻¹ ^ 3 :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ (Real.exp_pos 1) he1_hi) 3
  have hinv_hi : (Real.exp 1)⁻¹ ^ 3 ≤ (363916618873 / 133877442384 - 1 / 10 ^ 20 : ℝ)⁻¹ ^ 3 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos 1).le)
      (inv_anti₀ (by norm_num) he1_lo) 3
  -- 2. Bounds on exp (3 - pi0) via Real.exp_bound at n = 9
  have hx0_abs : |3 - pi0| ≤ 1 := by simp [pi0]; norm_num
  have hx0 := abs_sub_le_iff.mp (Real.exp_bound hx0_abs (n := 9) (by decide))
  have hs9_lo : (8679747508824 / 10 ^ 13 : ℝ) ≤
      (∑ m ∈ Finset.range 9, (3 - pi0) ^ m / m.factorial) -
        |3 - pi0| ^ 9 * ((9 : ℕ).succ / ((9 : ℕ).factorial * (9 : ℕ))) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_succ, Nat.factorial_zero, Nat.succ_eq_add_one, pi0]
    norm_num
  have hs9_hi :
      (∑ m ∈ Finset.range 9, (3 - pi0) ^ m / m.factorial) +
          |3 - pi0| ^ 9 * ((9 : ℕ).succ / ((9 : ℕ).factorial * (9 : ℕ))) ≤
        (8679747508826 / 10 ^ 13 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_succ, Nat.factorial_zero, Nat.succ_eq_add_one, pi0]
    norm_num
  have hex0_lo : (8679747508824 / 10 ^ 13 : ℝ) ≤ Real.exp (3 - pi0) := by
    linarith [hx0.2, hs9_lo]
  have hex0_hi : Real.exp (3 - pi0) ≤ (8679747508826 / 10 ^ 13 : ℝ) := by
    linarith [hx0.1, hs9_hi]
  -- 3. Bounds on exp (pi0 - pi)
  have hpi_err : |pi0 - Real.pi| ≤ 3 / 10 ^ 13 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  have hrem := abs_sub_le_iff.mp (Real.abs_exp_sub_one_le (hpi_err.trans (by norm_num)))
  have h2err : 2 * |pi0 - Real.pi| ≤ 6 / 10 ^ 13 := by
    calc 2 * |pi0 - Real.pi| ≤ 2 * (3 / 10 ^ 13) := by gcongr
      _ = 6 / 10 ^ 13 := by norm_num
  have hrem_lo : (1 - 6 / 10 ^ 13 : ℝ) ≤ Real.exp (pi0 - Real.pi) :=
    sub_le_comm.mp (hrem.2.trans h2err)
  have hrem_hi : Real.exp (pi0 - Real.pi) ≤ (1 + 6 / 10 ^ 13 : ℝ) :=
    sub_le_iff_le_add'.mp (hrem.1.trans h2err)
  -- 4. Combine the three positive interval bounds
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · have hmul1 :
        (363916618873 / 133877442384 + 1 / 10 ^ 20 : ℝ)⁻¹ ^ 3 *
            (8679747508824 / 10 ^ 13 : ℝ) ≤
          (Real.exp 1)⁻¹ ^ 3 * Real.exp (3 - pi0) :=
      mul_le_mul hinv_lo hex0_lo (by norm_num) (by positivity)
    have hmul2 :
        ((363916618873 / 133877442384 + 1 / 10 ^ 20 : ℝ)⁻¹ ^ 3 *
              (8679747508824 / 10 ^ 13 : ℝ)) *
            (1 - 6 / 10 ^ 13 : ℝ) ≤
          ((Real.exp 1)⁻¹ ^ 3 * Real.exp (3 - pi0)) * Real.exp (pi0 - Real.pi) :=
      mul_le_mul hmul1 hrem_lo (by norm_num) (by positivity)
    have hq : (4321391826373 / 10 ^ 14 : ℝ) ≤
        ((363916618873 / 133877442384 + 1 / 10 ^ 20 : ℝ)⁻¹ ^ 3 *
            (8679747508824 / 10 ^ 13 : ℝ)) *
          (1 - 6 / 10 ^ 13 : ℝ) := by norm_num
    exact hq.trans hmul2
  · have hmul1 : (Real.exp 1)⁻¹ ^ 3 * Real.exp (3 - pi0) ≤
        (363916618873 / 133877442384 - 1 / 10 ^ 20 : ℝ)⁻¹ ^ 3 *
          (8679747508826 / 10 ^ 13 : ℝ) :=
      mul_le_mul hinv_hi hex0_hi (Real.exp_pos _).le (by positivity)
    have hmul2 :
        ((Real.exp 1)⁻¹ ^ 3 * Real.exp (3 - pi0)) * Real.exp (pi0 - Real.pi) ≤
          ((363916618873 / 133877442384 - 1 / 10 ^ 20 : ℝ)⁻¹ ^ 3 *
              (8679747508826 / 10 ^ 13 : ℝ)) *
            (1 + 6 / 10 ^ 13 : ℝ) :=
      mul_le_mul hmul1 hrem_hi (Real.exp_pos _).le (by positivity)
    have hq :
        ((363916618873 / 133877442384 - 1 / 10 ^ 20 : ℝ)⁻¹ ^ 3 *
              (8679747508826 / 10 ^ 13 : ℝ)) *
            (1 + 6 / 10 ^ 13 : ℝ) ≤
          (4321391826380 / 10 ^ 14 : ℝ) := by norm_num
    exact hmul2.trans hq

private lemma jacobiTheta₃_one_bounds :
    (10864348112131 / 10 ^ 13 : ℝ) ≤ Real.jacobiTheta₃ 1 ∧
      Real.jacobiTheta₃ 1 ≤ (10864348112135 / 10 ^ 13 : ℝ) := by
  let e : ℝ := Real.exp (-Real.pi)
  let e_lo : ℝ := 4321391826373 / 10 ^ 14
  let e_hi : ℝ := 4321391826380 / 10 ^ 14
  have ⟨he_lo, he_hi⟩ := exp_neg_pi_bounds
  have he_lo' : e_lo ≤ e := he_lo
  have he_hi' : e ≤ e_hi := he_hi
  have he_nonneg : 0 ≤ e := (Real.exp_pos _).le
  have he_hi_lt : e_hi < 1 := by norm_num [e_hi]
  have he_hi_nn : 0 ≤ e_hi := by norm_num [e_hi]
  have hf_eq (n : ℕ) : Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * 1) = e ^ ((n + 1) ^ 2) := by
    rw [mul_one, mul_comm (-Real.pi), ← Nat.cast_pow, Real.exp_nat_mul]
  have hsum : Summable (fun n : ℕ ↦ e ^ ((n + 1) ^ 2)) := by
    simpa only [hf_eq] using Real.summable_exp_neg_pi_mul_sq_nat zero_lt_one
  have hsplit := hsum.sum_add_tsum_nat_add 3
  have hpsi : Real.riemannPsi 1 =
      (e + e ^ 4 + e ^ 9) + ∑' m : ℕ, e ^ ((m + 4) ^ 2) := by
    rw [Real.riemannPsi_def]
    simp_rw [hf_eq]
    rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.zero_add, one_pow, pow_one, show (1 + 1) ^ 2 = 4 by norm_num,
      show (2 + 1) ^ 2 = 9 by norm_num, show ∀ m : ℕ, (m + 3 + 1) ^ 2 = (m + 4) ^ 2 by
        intro m; ring_nf]
  have htail_nn : 0 ≤ ∑' m : ℕ, e ^ ((m + 4) ^ 2) := tsum_nonneg fun _ ↦ pow_nonneg he_nonneg _
  have htail_le : ∑' m : ℕ, e ^ ((m + 4) ^ 2) ≤ e_hi ^ 16 * (1 - e_hi)⁻¹ := by
    have hsum_tail : Summable (fun m : ℕ ↦ e ^ ((m + 4) ^ 2)) := by
      rw [show (fun m : ℕ ↦ e ^ ((m + 4) ^ 2)) = (fun n : ℕ ↦ e ^ ((n + 1) ^ 2)) ∘ (· + 3) from
        funext fun m ↦ rfl]
      exact hsum.comp_injective (add_left_injective 3)
    have hsum_geom : Summable (fun m : ℕ ↦ e_hi ^ 16 * e_hi ^ m) :=
      (summable_geometric_of_lt_one he_hi_nn he_hi_lt).mul_left _
    calc ∑' m : ℕ, e ^ ((m + 4) ^ 2)
        ≤ ∑' m : ℕ, e_hi ^ 16 * e_hi ^ m := by
          refine hsum_tail.tsum_le_tsum (fun m ↦ ?_) hsum_geom
          have h1 : e ^ ((m + 4) ^ 2) ≤ e_hi ^ ((m + 4) ^ 2) :=
            pow_le_pow_left₀ he_nonneg he_hi' _
          have h2 : e_hi ^ ((m + 4) ^ 2) ≤ e_hi ^ (16 + m) :=
            pow_le_pow_of_le_one he_hi_nn he_hi_lt.le (by nlinarith)
          simpa [pow_add] using h1.trans h2
      _ = e_hi ^ 16 * (1 - e_hi)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one he_hi_nn he_hi_lt]
  have hp_lo : e_lo + e_lo ^ 4 + e_lo ^ 9 ≤ e + e ^ 4 + e ^ 9 := by
    have h4 : e_lo ^ 4 ≤ e ^ 4 := pow_le_pow_left₀ (by norm_num [e_lo]) he_lo' 4
    have h9 : e_lo ^ 9 ≤ e ^ 9 := pow_le_pow_left₀ (by norm_num [e_lo]) he_lo' 9
    linarith [he_lo', h4, h9]
  have hp_hi : e + e ^ 4 + e ^ 9 ≤ e_hi + e_hi ^ 4 + e_hi ^ 9 := by
    have h4 : e ^ 4 ≤ e_hi ^ 4 := pow_le_pow_left₀ he_nonneg he_hi' 4
    have h9 : e ^ 9 ≤ e_hi ^ 9 := pow_le_pow_left₀ he_nonneg he_hi' 9
    linarith [he_hi', h4, h9]
  rw [Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi zero_lt_one, hpsi]
  refine ⟨?_, ?_⟩
  · have hq : (10864348112131 / 10 ^ 13 : ℝ) ≤ 1 + 2 * (e_lo + e_lo ^ 4 + e_lo ^ 9) := by
      norm_num [e_lo]
    have hsum_lo : e_lo + e_lo ^ 4 + e_lo ^ 9 ≤ e + e ^ 4 + e ^ 9 + ∑' m : ℕ, e ^ ((m + 4) ^ 2) :=
      le_add_of_le_of_nonneg hp_lo htail_nn
    calc (10864348112131 / 10 ^ 13 : ℝ)
        ≤ 1 + 2 * (e_lo + e_lo ^ 4 + e_lo ^ 9) := hq
      _ ≤ 1 + 2 * (e + e ^ 4 + e ^ 9 + ∑' m : ℕ, e ^ ((m + 4) ^ 2)) := by gcongr
  · have hq : 1 + 2 * (e_hi + e_hi ^ 4 + e_hi ^ 9 + e_hi ^ 16 * (1 - e_hi)⁻¹) ≤
        (10864348112135 / 10 ^ 13 : ℝ) := by
      norm_num [e_hi]
    have hsum_hi : e + e ^ 4 + e ^ 9 + ∑' m : ℕ, e ^ ((m + 4) ^ 2) ≤
        e_hi + e_hi ^ 4 + e_hi ^ 9 + e_hi ^ 16 * (1 - e_hi)⁻¹ :=
      add_le_add hp_hi htail_le
    calc 1 + 2 * (e + e ^ 4 + e ^ 9 + ∑' m : ℕ, e ^ ((m + 4) ^ 2))
        ≤ 1 + 2 * (e_hi + e_hi ^ 4 + e_hi ^ 9 + e_hi ^ 16 * (1 - e_hi)⁻¹) := by gcongr
      _ ≤ (10864348112135 / 10 ^ 13 : ℝ) := hq

private lemma ex3Kappa_abs_sub_le :
    |ex3Kappa - (599070117368 / 10 ^ 12 : ℝ)| ≤ 1 / 10 ^ 12 := by
  have hsq2_lo : (14142135623730 / 10 ^ 13 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hsq2_hi : Real.sqrt 2 ≤ (14142135623732 / 10 ^ 13 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have ⟨hth_lo, hth_hi⟩ := jacobiTheta₃_one_bounds
  have hth_sq_lo : (10864348112131 / 10 ^ 13 : ℝ) ^ 2 ≤ Real.jacobiTheta₃ 1 ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hth_lo 2
  have hth_sq_hi : Real.jacobiTheta₃ 1 ^ 2 ≤ (10864348112135 / 10 ^ 13 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.jacobiTheta₃_pos zero_lt_one).le hth_hi 2
  have hprod_lo : (14142135623730 / 10 ^ 13 : ℝ) * (10864348112131 / 10 ^ 13 : ℝ) ^ 2 ≤
      Real.sqrt 2 * Real.jacobiTheta₃ 1 ^ 2 :=
    mul_le_mul hsq2_lo hth_sq_lo (by norm_num) (by norm_num)
  have hprod_hi : Real.sqrt 2 * Real.jacobiTheta₃ 1 ^ 2 ≤
      (14142135623732 / 10 ^ 13 : ℝ) * (10864348112135 / 10 ^ 13 : ℝ) ^ 2 :=
    mul_le_mul hsq2_hi hth_sq_hi (sq_nonneg _) (by positivity)
  have hden_pos : 0 < Real.sqrt 2 * Real.jacobiTheta₃ 1 ^ 2 :=
    mul_pos (Real.sqrt_pos.mpr two_pos) (sq_pos_of_pos (Real.jacobiTheta₃_pos zero_lt_one))
  rw [ex3Kappa_eq_theta, one_div]
  have hk_lo : ((14142135623732 / 10 ^ 13 : ℝ) * (10864348112135 / 10 ^ 13 : ℝ) ^ 2)⁻¹ ≤
      (Real.sqrt 2 * Real.jacobiTheta₃ 1 ^ 2)⁻¹ :=
    inv_anti₀ hden_pos hprod_hi
  have hk_hi : (Real.sqrt 2 * Real.jacobiTheta₃ 1 ^ 2)⁻¹ ≤
      ((14142135623730 / 10 ^ 13 : ℝ) * (10864348112131 / 10 ^ 13 : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (by norm_num) hprod_lo
  have hq_lo : (599070117368 / 10 ^ 12 - 1 / 10 ^ 12 : ℝ) ≤
      ((14142135623732 / 10 ^ 13 : ℝ) * (10864348112135 / 10 ^ 13 : ℝ) ^ 2)⁻¹ := by norm_num
  have hq_hi : ((14142135623730 / 10 ^ 13 : ℝ) * (10864348112131 / 10 ^ 13 : ℝ) ^ 2)⁻¹ ≤
      (599070117368 / 10 ^ 12 + 1 / 10 ^ 12 : ℝ) := by norm_num
  rw [abs_le]
  exact ⟨by linarith [hk_lo, hq_lo], by linarith [hk_hi, hq_hi]⟩

/-! ### 3. Generic Integer-Scaled Diagonal-Dominance Criterion for Unique Gauss–Borel -/

private lemma isStrictlyRowDiagDominant_leadingPrincipalSubmatrix {m p : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsStrictlyRowDiagDominant) (hp : p ≤ m) :
    (A.leadingPrincipalSubmatrix hp).IsStrictlyRowDiagDominant := by
  intro i
  rw [Matrix.offDiagRowSum_def, Matrix.leadingPrincipalSubmatrix_apply]
  have himg : ∑ j ∈ Finset.univ.erase i, ‖A.leadingPrincipalSubmatrix hp i j‖ =
      ∑ j' ∈ (Finset.univ.erase i).image (Fin.castLE hp), ‖A (Fin.castLE hp i) j'‖ := by
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun j _ ↦ rfl
    · intro a _ b _ hab; exact Fin.castLE_injective hp hab
  have hsub : (Finset.univ.erase i).image (Fin.castLE hp) ⊆
      Finset.univ.erase (Fin.castLE hp i) := by
    intro j' hj'
    rcases Finset.mem_image.mp hj' with ⟨j, hj, rfl⟩
    exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.castLE_injective hp h),
      Finset.mem_univ _⟩
  have hle : ∑ j' ∈ (Finset.univ.erase i).image (Fin.castLE hp), ‖A (Fin.castLE hp i) j'‖ ≤
      A.offDiagRowSum (Fin.castLE hp i) := by
    rw [Matrix.offDiagRowSum_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
  exact (himg.trans_le hle).trans_lt (hA (Fin.castLE hp i))

private lemma existsUnique_isGaussBorel_of_intApprox {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ}
    {P M_int Q : Matrix (Fin n) (Fin n) ℤ} {DM : ℤ}
    (hP_lo : ∀ i j : Fin n, i.1 < j.1 → P i j = 0)
    (hQ_up : ∀ i j : Fin n, j.1 < i.1 → Q i j = 0)
    (hErr : ∀ r c : Fin n, |(DM : ℝ) * M r c - (M_int r c : ℝ)| ≤ 1)
    (hDom : ∀ i : Fin n,
      let C := P * M_int * Q
      ((∑ k : Fin n, |P i k|) * (∑ l : Fin n, ∑ j : Fin n, |Q l j|) : ℤ) +
        (∑ j ∈ Finset.univ.erase i, |C i j|) < |C i i|) :
    ∃! f : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ,
      M.IsGaussBorel f.1 f.2.1 f.2.2 := by
  let PR : Matrix (Fin n) (Fin n) ℝ := P.map Int.cast
  let QR : Matrix (Fin n) (Fin n) ℝ := Q.map Int.cast
  let A : Matrix (Fin n) (Fin n) ℝ := PR * ((DM : ℝ) • M) * QR
  let C : Matrix (Fin n) (Fin n) ℤ := P * M_int * Q
  let CR : Matrix (Fin n) (Fin n) ℝ := C.map Int.cast
  let E : Matrix (Fin n) (Fin n) ℝ := (DM : ℝ) • M - M_int.map Int.cast
  let R : Matrix (Fin n) (Fin n) ℝ := PR * E * QR
  have hCR : CR = PR * (M_int.map Int.cast) * QR := by
    ext i j
    simp only [CR, C, PR, QR, Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  have hA_eq : A = CR + R := by
    have hM : (DM : ℝ) • M = M_int.map Int.cast + E := by simp [E]
    rw [show A = PR * (M_int.map Int.cast + E) * QR from by rw [← hM],
      Matrix.mul_add, Matrix.add_mul, hCR]
  have hR_bound (i : Fin n) :
      ∑ j : Fin n, |R i j| ≤
        (((∑ k : Fin n, |P i k|) * (∑ l : Fin n, ∑ j : Fin n, |Q l j|) : ℤ) : ℝ) := by
    have hR_entry (j : Fin n) :
        |R i j| ≤ (∑ k : Fin n, |PR i k|) * (∑ l : Fin n, |QR l j|) := by
      calc |R i j|
          = |∑ l : Fin n, ∑ k : Fin n, PR i k * E k l * QR l j| := by
              congr 1; simp only [R, Matrix.mul_apply, Finset.sum_mul]
        _ ≤ ∑ l : Fin n, |∑ k : Fin n, PR i k * E k l * QR l j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l : Fin n, ∑ k : Fin n, |PR i k * E k l * QR l j| :=
              Finset.sum_le_sum fun l _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l : Fin n, ∑ k : Fin n, |PR i k| * |QR l j| := by
              refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul, abs_mul]
              have hk := hErr k l
              have he : |E k l| ≤ 1 := by simpa [E] using hk
              calc |PR i k| * |E k l| * |QR l j|
                  ≤ |PR i k| * 1 * |QR l j| := by gcongr
                _ = |PR i k| * |QR l j| := by ring
        _ = (∑ k : Fin n, |PR i k|) * (∑ l : Fin n, |QR l j|) := by
              simp_rw [← Finset.sum_mul, Finset.mul_sum]
    calc ∑ j : Fin n, |R i j|
        ≤ ∑ j : Fin n, (∑ k : Fin n, |PR i k|) * (∑ l : Fin n, |QR l j|) :=
          Finset.sum_le_sum fun j _ ↦ hR_entry j
      _ = (∑ k : Fin n, |PR i k|) * (∑ j : Fin n, ∑ l : Fin n, |QR l j|) := by
          rw [← Finset.mul_sum]
      _ = (∑ k : Fin n, |PR i k|) * (∑ l : Fin n, ∑ j : Fin n, |QR l j|) := by
          rw [Finset.sum_comm]
      _ = (((∑ k : Fin n, |P i k|) * (∑ l : Fin n, ∑ j : Fin n, |Q l j|) : ℤ) : ℝ) := by
          simp only [PR, QR, Matrix.map_apply, Int.cast_mul, Int.cast_sum, Int.cast_abs]
  have hA_dom : A.IsStrictlyRowDiagDominant := by
    intro i
    have hdom_real :
        (((∑ k : Fin n, |P i k|) * (∑ l : Fin n, ∑ j : Fin n, |Q l j|) : ℤ) : ℝ) +
          (∑ j ∈ Finset.univ.erase i, |CR i j|) < |CR i i| := by
      have h := hDom i
      have hcast : ((|C i i| : ℤ) : ℝ) = |CR i i| := by simp [CR, Matrix.map_apply, Int.cast_abs]
      have hcast_sum : ((∑ j ∈ Finset.univ.erase i, |C i j| : ℤ) : ℝ) =
          ∑ j ∈ Finset.univ.erase i, |CR i j| := by
        simp [CR, Matrix.map_apply, Int.cast_abs]
      rw [← hcast, ← hcast_sum]
      exact_mod_cast h
    have hoff : A.offDiagRowSum i ≤
        (∑ j ∈ Finset.univ.erase i, |CR i j|) + ∑ j ∈ Finset.univ.erase i, |R i j| := by
      rw [Matrix.offDiagRowSum_def, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs, hA_eq, Matrix.add_apply]
      exact abs_add_le _ _
    have hdiag : |CR i i| - |R i i| ≤ ‖A i i‖ := by
      rw [Real.norm_eq_abs]
      have h := abs_add_le (A i i) (-R i i)
      rw [abs_neg, show A i i + -R i i = CR i i by rw [hA_eq, Matrix.add_apply]; ring] at h
      linarith
    have hsplit_R : |R i i| + ∑ j ∈ Finset.univ.erase i, |R i j| = ∑ j : Fin n, |R i j| :=
      Finset.add_sum_erase Finset.univ (fun j ↦ |R i j|) (Finset.mem_univ i)
    linarith [hR_bound i]
  refine (Matrix.existsUnique_isGaussBorel_iff_forall_leadingPrincipalMinor_ne_zero M).mpr
    fun k ↦ ?_
  have hk : k.1 + 1 ≤ n := Nat.succ_le_of_lt k.isLt
  have hA_det_ne : A.leadingPrincipalMinor hk ≠ 0 := by
    rw [Matrix.leadingPrincipalMinor_def]
    exact (isStrictlyRowDiagDominant_leadingPrincipalSubmatrix hA_dom hk).det_ne_zero
  have hPR_lo : PR.IsLowerTriangular := fun i j hij ↦ by
    simp [PR, Matrix.map_apply, hP_lo i j (Fin.lt_def.mp hij)]
  have hQR_up : QR.IsUpperTriangular := fun i j hij ↦ by
    simp [QR, Matrix.map_apply, hQ_up i j (Fin.lt_def.mp hij)]
  have hprod : A.leadingPrincipalMinor hk =
      PR.leadingPrincipalMinor hk * ((DM : ℝ) • M).leadingPrincipalMinor hk *
        QR.leadingPrincipalMinor hk :=
    Matrix.leadingPrincipalMinor_mul_mul_of_triangular hPR_lo hQR_up hk
  rw [Matrix.leadingPrincipalMinor_smul] at hprod
  intro hm0
  apply hA_det_ne
  rw [hprod, hm0, mul_zero, mul_zero, zero_mul]

/-! ### 4. Computable Moment-Block Rational Decompositions & Integer Matrices -/

private def grlexPair8 (I : Fin 8) : ℕ × ℕ :=
  ![(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1)] I

private lemma grlexRel_grlexPair8 (I : Fin 8) :
    GrlexRel I.1 (grlexPair8 I).1 (grlexPair8 I).2 := by
  rw [grlexRel_iff, triNum_def]
  fin_cases I <;> decide

private def ex2BlockAPair (i j : ℕ) (b a : Fin 2) : ℤ × ℤ :=
  match b, a with
  | 0, 0 => ((i.factorial * (j + 1).factorial : ℕ), (i + j + 4).factorial)
  | 0, 1 => (0, 1)
  | 1, 0 =>
      ((2 * i.factorial * (2 * j + 4).factorial * 4 ^ (i + 4) * (i + j + 6).factorial : ℕ),
        ((j + 2).factorial * (2 * (i + j + 6)).factorial))
  | 1, 1 =>
      ((3 * i.factorial * (j + 1).factorial * 4 ^ (i + j + 4) * (i + j + 5).factorial : ℕ),
        (2 * (i + j + 5)).factorial)

private def ex2BlockBPair (i j : ℕ) (b a : Fin 2) : ℤ × ℤ :=
  match b, a with
  | 0, 1 =>
      ((i.factorial * (2 * j + 2).factorial : ℕ),
        (2 * 4 ^ (j + 1) * (j + 1).factorial * (i + j + 3).factorial))
  | _, _ => (0, 1)

private def ex2APair (r c : Fin 16) : ℤ × ℤ :=
  let pi := grlexPair8 ⟨r.1 / 2, by omega⟩
  let pk := grlexPair8 ⟨c.1 / 2, by omega⟩
  ex2BlockAPair ((pi.1 - pi.2) + (pk.1 - pk.2)) (pi.2 + pk.2)
    ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩

private def ex2BPair (r c : Fin 16) : ℤ × ℤ :=
  let pi := grlexPair8 ⟨r.1 / 2, by omega⟩
  let pk := grlexPair8 ⟨c.1 / 2, by omega⟩
  ex2BlockBPair ((pi.1 - pi.2) + (pk.1 - pk.2)) (pi.2 + pk.2)
    ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩

private def intPoch (sNum sDen : ℤ) (n : ℕ) : ℤ :=
  ∏ k ∈ Finset.range n, (sNum + (k : ℤ) * sDen)

private lemma intPoch_cast_eq (sNum sDen : ℤ) (hs : sDen ≠ 0) (q : ℝ)
    (hq : q = (sNum : ℝ) / (sDen : ℝ)) (n : ℕ) :
    ((intPoch sNum sDen n : ℤ) : ℝ) =
      (sDen : ℝ) ^ n * ∏ k ∈ Finset.range n, (q + (k : ℝ)) := by
  subst hq
  have hsR : (sDen : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hs
  have hc : (sDen : ℝ) ^ n = ∏ _k ∈ Finset.range n, (sDen : ℝ) := by simp
  rw [intPoch]
  push_cast
  rw [hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  field_simp [hsR]

private def ex3BlockAPair (i j : ℕ) (b : Fin 2) (a : Fin 3) : ℤ × ℤ :=
  match b, a with
  | 0, 0 =>
      ((i.factorial : ℤ) * intPoch 1 2 (j + 1) * (2 ^ (i + j + 4) : ℤ),
        (2 ^ (j + 1) : ℤ) * intPoch 1 2 (i + j + 4))
  | 0, 1 => (0, 1)
  | 0, 2 =>
      ((i.factorial * (j + 1).factorial : ℤ) * 5 * (4 ^ (i + j + 5) : ℤ),
        16 * intPoch 1 4 (i + j + 5))
  | 1, 0 =>
      ((i.factorial * j.factorial : ℤ) * (2 ^ (i + j + 3) : ℤ),
        2 * intPoch 1 2 (i + j + 3))
  | 1, 1 =>
      ((2 * i.factorial : ℤ) * intPoch 1 4 (j + 1) * (4 ^ (i + j + 5) : ℤ),
        (4 ^ (j + 1) : ℤ) * intPoch 1 4 (i + j + 5))
  | 1, 2 => (0, 1)

private def ex3BlockBPair (i j : ℕ) (b : Fin 2) (a : Fin 3) : ℤ × ℤ :=
  match b, a with
  | 0, 1 =>
      ((i.factorial : ℤ) * intPoch 3 4 (j + 1) * 15 * (4 ^ (i + j + 6) : ℤ),
        (4 ^ (j + 1) : ℤ) * 8 * intPoch 1 4 (i + j + 6))
  | 1, 2 =>
      ((i.factorial : ℤ) * intPoch 1 2 (j + 1) * 3 * (4 ^ (i + j + 4) : ℤ),
        (2 ^ (j + 1) : ℤ) * 4 * intPoch 1 4 (i + j + 4))
  | _, _ => (0, 1)

private def ex3APair (r c : Fin 12) : ℤ × ℤ :=
  let pi := grlexPair8 ⟨r.1 / 2, by omega⟩
  let pk := grlexPair8 ⟨c.1 / 3, by omega⟩
  ex3BlockAPair ((pi.1 - pi.2) + (pk.1 - pk.2)) (pi.2 + pk.2)
    ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨c.1 % 3, Nat.mod_lt _ (by omega)⟩

private def ex3BPair (r c : Fin 12) : ℤ × ℤ :=
  let pi := grlexPair8 ⟨r.1 / 2, by omega⟩
  let pk := grlexPair8 ⟨c.1 / 3, by omega⟩
  ex3BlockBPair ((pi.1 - pi.2) + (pk.1 - pk.2)) (pi.2 + pk.2)
    ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨c.1 % 3, Nat.mod_lt _ (by omega)⟩

private def ex2MIntRow : ℕ → List ℤ
  | 0 =>
      [4166666666667, 13089969389957, 833333333333, 3272492347489, 1666666666667,
        4908738521234, 277777777778, 1308996938996, 277777777778, 981747704247, 833333333333,
        2454369260617, 119047619048, 654498469498, 79365079365, 327249234749]
  | 1 =>
      [923520923521, 2539682539683, 142080142080, 461760461760, 355200355200, 923520923521,
        37888037888, 142080142080, 47360047360, 142080142080, 165760165760, 426240426240,
        13372248666, 56832056832, 11143540555, 37888037888]
  | 2 =>
      [833333333333, 3272492347489, 277777777778, 1308996938996, 277777777778, 981747704247,
        119047619048, 654498469498, 79365079365, 327249234749, 119047619048, 409061543436,
        59523809524, 373999125427, 29761904762, 140249672035]
  | 3 =>
      [142080142080, 461760461760, 37888037888, 142080142080, 47360047360, 142080142080,
        13372248666, 56832056832, 11143540555, 37888037888, 19501195972, 56832056832,
        5630420491, 26744497333, 3519012807, 13372248666]
  | 4 =>
      [1666666666667, 4908738521234, 277777777778, 981747704247, 833333333333, 2454369260617,
        79365079365, 327249234749, 119047619048, 409061543436, 476190476190, 1431715402027,
        29761904762, 140249672035, 29761904762, 116874726696]
  | 5 =>
      [355200355200, 923520923521, 47360047360, 142080142080, 165760165760, 426240426240,
        11143540555, 37888037888, 19501195972, 56832056832, 87755381873, 227328227328,
        3519012807, 13372248666, 4105514941, 13372248666]
  | 6 =>
      [277777777778, 1308996938996, 119047619048, 654498469498, 79365079365, 327249234749,
        59523809524, 373999125427, 29761904762, 140249672035, 29761904762, 116874726696,
        33068783069, 233749453392, 13227513228, 70124836018]
  | 7 =>
      [37888037888, 142080142080, 13372248666, 56832056832, 11143540555, 37888037888,
        5630420491, 26744497333, 3519012807, 13372248666, 4105514941, 13372248666, 2681152615,
        14076051228, 1340576307, 5630420491]
  | 8 =>
      [277777777778, 981747704247, 79365079365, 327249234749, 119047619048, 409061543436,
        29761904762, 140249672035, 29761904762, 116874726696, 59523809524, 204530771718,
        13227513228, 70124836018, 9920634921, 43828022511]
  | 9 =>
      [47360047360, 142080142080, 11143540555, 37888037888, 19501195972, 56832056832,
        3519012807, 13372248666, 4105514941, 13372248666, 9237408618, 26744497333, 1340576307,
        5630420491, 1173004269, 4222815368]
  | 10 =>
      [833333333333, 2454369260617, 119047619048, 409061543436, 476190476190, 1431715402027,
        29761904762, 116874726696, 59523809524, 204530771718, 297619047619, 920388472731,
        9920634921, 43828022511, 13227513228, 51132692930]
  | 11 =>
      [165760165760, 426240426240, 19501195972, 56832056832, 87755381873, 227328227328,
        4105514941, 13372248666, 9237408618, 26744497333, 50805747400, 133722486664,
        1173004269, 4222815368, 1759506403, 5630420491]
  | 12 =>
      [119047619048, 654498469498, 59523809524, 373999125427, 29761904762, 140249672035,
        33068783069, 233749453392, 13227513228, 70124836018, 9920634921, 43828022511,
        19841269841, 155832968928, 6613756614, 38958242232]
  | 13 =>
      [13372248666, 56832056832, 5630420491, 26744497333, 3519012807, 13372248666, 2681152615,
        14076051228, 1340576307, 5630420491, 1173004269, 4222815368, 1398862234, 8043457844,
        582859264, 2681152615]
  | 14 =>
      [79365079365, 327249234749, 29761904762, 140249672035, 29761904762, 116874726696,
        13227513228, 70124836018, 9920634921, 43828022511, 13227513228, 51132692930,
        6613756614, 38958242232, 3968253968, 19479121116]
  | 15 =>
      [11143540555, 37888037888, 3519012807, 13372248666, 4105514941, 13372248666, 1340576307,
        5630420491, 1173004269, 4222815368, 1759506403, 5630420491, 582859264, 2681152615,
        408001485, 1608691569]
  | _ => []

private def ex2PIntRow : ℕ → List ℤ
  | 0 =>
      [100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 =>
      [-22164502, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 =>
      [-60113018, 180978657, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3 =>
      [9194929, -36531663, -22538953, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4 =>
      [-50000000, 0, 50000000, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5 =>
      [16888487, -62927686, -17955228, 41321405, -23209175, 100000000, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0]
  | 6 =>
      [4304495, -8043087, -86894260, 244938437, 10761754, -52394312, 100000000, 0, 0, 0, 0, 0,
        0, 0, 0, 0]
  | 7 =>
      [-2166849, 6549807, 40954087, -150982240, -4566038, 22230059, -49579334, 100000000, 0, 0,
        0, 0, 0, 0, 0, 0]
  | 8 =>
      [22532974, -56559644, -79933956, 53397715, -34112645, 84936895, 57620727, 7199036,
        100000000, 0, 0, 0, 0, 0, 0, 0]
  | 9 =>
      [-2421853, 9396402, 15312821, -64317852, 3364977, -15329756, -13273035, 39683457,
        -17729481, 100000000, 0, 0, 0, 0, 0, 0]
  | 10 =>
      [-5916067, 45522144, 10811539, -22807758, -94735440, 67851494, -5034034, 4214126,
        96292890, 37782594, 100000000, 0, 0, 0, 0, 0]
  | 11 =>
      [6316495, -68979640, -5032964, -4031505, 221485023, -252393201, -1393300, -1927629,
        -228196219, 5078045, -228369382, 100000000, 0, 0, 0, 0]
  | 12 =>
      [7595182, -96988709, 24486006, -81277048, 323417609, -365162326, -124632265, 261458776,
        -319116611, -108640595, -335460792, 156203626, 100000000, 0, 0, 0]
  | 13 =>
      [38638245, -493324410, 123076833, -394770322, 1642675070, -1854701265, -627859955,
        1242264775, -1620829809, -551798024, -1703843776, 793376100, 502749861, 100000000, 0, 0]
  | 14 =>
      [-7364514, 43056735, 55474246, -125774190, -89907290, 91738570, -109721081, 105019759,
        25486643, 176416752, 99848643, -46493422, 61780807, 7150075, 100000000, 0]
  | 15 =>
      [823171, -4741658, -8199757, 32387572, 7233690, -5652865, 20204168, -77717374, 2213655,
        -52821628, -8334866, 3881039, -12971379, 38989298, -18115096, 100000000]
  | _ => []

private def ex2QIntRow : ℕ → List ℤ
  | 0 =>
      [100000000, -314159265, 17027401, 61458636, 37495844, 144822998, -2269384, -11655609,
        -10036831, -21855388, 36501284, 25054175, -4150849, -380424311, 7111537, -16558613]
  | 1 =>
      [0, 100000000, -11786188, -11300626, -36615028, -38300364, 1733482, -2874896, 5713791,
        4518675, -7473148, -1722254, 94304, 6230607, -1193598, 911705]
  | 2 =>
      [0, 0, 100000000, -522482439, 31644256, -111840032, -15945335, 367560035, 4329688,
        212649721, -66479518, 9980797, 4465189, 277611656, -3628903, -110368243]
  | 3 =>
      [0, 0, 0, 100000000, 39731196, 27286917, -8599833, -15794471, -25724094, -39160798,
        19676182, -2083218, 3343049, 351098020, 7456668, 17056246]
  | 4 =>
      [0, 0, 0, 0, 100000000, -353429174, 1502753, -4401931, 6655432, 54354116, -89381046,
        115482368, -17747420, -1671973206, 20602292, -97306420]
  | 5 =>
      [0, 0, 0, 0, 0, 100000000, -425192, 1245492, -5925132, -12630232, -3510785, -99640169,
        15877951, 1490802730, -19674299, 80286866]
  | 6 =>
      [0, 0, 0, 0, 0, 0, 100000000, -1073132410, 37305110, -179191509, 19821692, -23165222,
        -55932571, -4744983281, -33614965, 391301528]
  | 7 =>
      [0, 0, 0, 0, 0, 0, 0, 100000000, 20972424, 30020666, -12485378, 4135441, -6493958,
        -727144671, -14253710, -57279983]
  | 8 =>
      [0, 0, 0, 0, 0, 0, 0, 0, 100000000, -480340390, 92192513, -107743575, 18082532,
        1717797844, -31616433, 315039537]
  | 9 =>
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 100000000, 4930900, 97980509, -15950688, -1500531445,
        13360459, -114975859]
  | 10 =>
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100000000, -116868031, 17682637, 1664311436, -21884134,
        86466127]
  | 11 =>
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100000000, -15860804, -1488849906, 20631741, -78472284]
  | 12 =>
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100000000, 8900347035, 39871581, -262956670]
  | 13 =>
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100000000, 8297685, 37287040]
  | 14 =>
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100000000, -659509006]
  | 15 =>
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100000000]
  | _ => []

private def ex3MIntRow : ℕ → List ℤ
  | 0 =>
      [76190476190, 16522511317, 32176973353, 16931216931, 2643601811, 6128947305, 25396825397,
        4626303169, 12257894611, 6156806157, 729269465, 1961263138]
  | 1 =>
      [266666666667, 51483157366, 98308942337, 76190476190, 9806315689, 23131515844,
        76190476190, 12257894611, 34697273766, 33862433862, 3138021020, 8812006036]
  | 2 =>
      [16931216931, 2643601811, 6128947305, 6156806157, 729269465, 1961263138, 4617604618,
        638110782, 1961263138, 2841602842, 265188896, 811557160]
  | 3 =>
      [76190476190, 9806315689, 23131515844, 33862433862, 3138021020, 8812006036, 16931216931,
        1961263138, 6609004527, 18470418470, 1298491457, 4229762897]
  | 4 =>
      [25396825397, 4626303169, 12257894611, 4617604618, 638110782, 1961263138, 11544011544,
        1754804650, 5883789413, 1420801421, 154693523, 541038107]
  | 5 =>
      [76190476190, 12257894611, 34697273766, 16931216931, 1961263138, 6609004527, 33862433862,
        4412842060, 16522511317, 6156806157, 541038107, 2114881449]
  | 6 =>
      [6156806157, 729269465, 1961263138, 2841602842, 265188896, 811557160, 1420801421,
        154693523, 541038107, 1515521516, 114676280, 393482260]
  | 7 =>
      [33862433862, 3138021020, 8812006036, 18470418470, 1298491457, 4229762897, 6156806157,
        541038107, 2114881449, 11366411366, 629571615, 2333662288]
  | 8 =>
      [4617604618, 638110782, 1961263138, 1420801421, 154693523, 541038107, 1776001776,
        212703594, 811557160, 568320568, 50170872, 196741130]
  | 9 =>
      [16931216931, 1961263138, 6609004527, 6156806157, 541038107, 2114881449, 6156806157,
        608667870, 2643601811, 2841602842, 196741130, 875123358]
  | 10 =>
      [11544011544, 1754804650, 5883789413, 1776001776, 212703594, 811557160, 6216006216,
        797638477, 3246228642, 473600474, 45989966, 196741130]
  | 11 =>
      [33862433862, 4412842060, 16522511317, 6156806157, 608667870, 2643601811, 18470418470,
        1978170579, 9252606338, 1894401894, 147555847, 729269465]
  | _ => []

private def ex3PIntRow : ℕ → List ℤ
  | 0 =>
      [1000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 =>
      [-3500000, 1000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 =>
      [344819, -162012, 1000000, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3 =>
      [1082431, -296327, -4703791, 1000000, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4 =>
      [3254728, -804601, -20259914, 3730246, 1000000, 0, 0, 0, 0, 0, 0, 0]
  | 5 =>
      [735350, -158989, -277158, -4199, -3339301, 1000000, 0, 0, 0, 0, 0, 0]
  | 6 =>
      [-106437, 36584, -114461, -87507, 328579, -98997, 1000000, 0, 0, 0, 0, 0]
  | 7 =>
      [-385418, 113436, 3198320, -831876, 156577, -42771, -4261149, 1000000, 0, 0, 0, 0]
  | 8 =>
      [-41581, 9641, 653143, -81819, -2441, -41646, -2079665, 212443, 1000000, 0, 0, 0]
  | 9 =>
      [-425113, 101343, 4088286, -704218, 745785, -307089, -7859068, 1014986, -1874969,
        1000000, 0, 0]
  | 10 =>
      [6872250, -1632337, -63272732, 11184001, -12059204, 4492074, 118069900, -15729196,
        30666672, -14918185, 1000000, 0]
  | 11 =>
      [233537, -14494, -69679, 2415, 1173017, -963775, -66589, 23107, -445022, 806111,
        -1309890, 1000000]
  | _ => []

private def ex3QIntRow : ℕ → List ℤ
  | 0 =>
      [1000000, -216858, 66728, -782893, -460749, 40951, -545570, 79291, -134854, 1403751,
        -9609183, 285119]
  | 1 =>
      [0, 1000000, -2255168, 2061776, 1242969, 256832, 776663, -62725, 662824, -5460752,
        36218011, -1741134]
  | 2 =>
      [0, 0, 1000000, 268890, 98744, -195788, -369017, -398938, -829462, 4708524, -29145395,
        2472355]
  | 3 =>
      [0, 0, 0, 1000000, 516607, -100541, 734735, -103951, 138567, -2416550, 17058842, -140049]
  | 4 =>
      [0, 0, 0, 0, 1000000, -2076864, 4992696, 23176, 331437, -222382, -468100, -64145]
  | 5 =>
      [0, 0, 0, 0, 0, 1000000, -1701246, 427101, 922526, -4997080, 30542462, -3301276]
  | 6 =>
      [0, 0, 0, 0, 0, 0, 1000000, 90034, 68581, 38369, -717490, -241351]
  | 7 =>
      [0, 0, 0, 0, 0, 0, 0, 1000000, 678002, -1472056, 5633787, -2386952]
  | 8 =>
      [0, 0, 0, 0, 0, 0, 0, 0, 1000000, -7866313, 51679761, -2604151]
  | 9 =>
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1000000, -7359707, -189477]
  | 10 =>
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1000000, -1967961]
  | 11 =>
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1000000]
  | _ => []

private def ex2MInt : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun r c ↦ (ex2MIntRow r.1).getD c.1 0

private def ex2PInt : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun r c ↦ (ex2PIntRow r.1).getD c.1 0

private def ex2QInt : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun r c ↦ (ex2QIntRow r.1).getD c.1 0

private def ex3MInt : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun r c ↦ (ex3MIntRow r.1).getD c.1 0

private def ex3PInt : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun r c ↦ (ex3PIntRow r.1).getD c.1 0

private def ex3QInt : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun r c ↦ (ex3QIntRow r.1).getD c.1 0

/-! ### 5. Example 2 (`16 × 16`) and Example 3 (`12 × 12`) Gauss–Borel Existence & Uniqueness -/

private lemma ex2Block_entry_eq (i j : ℕ) (b a : Fin 2) :
    jacobiPineiroMomentBlock 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] i j b a =
      ((ex2BlockAPair i j b a).1 : ℝ) / ((ex2BlockAPair i j b a).2 : ℝ) +
        Real.pi * (((ex2BlockBPair i j b a).1 : ℝ) / ((ex2BlockBPair i j b a).2 : ℝ)) := by
  revert b a
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    (rw [jacobiPineiro_matrixCase_momentBlock_eq, Matrix.of_apply]
     dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
     simp only [ex2BlockAPair, ex2BlockBPair, Int.cast_zero, Int.cast_one, Int.cast_natCast,
       zero_div, mul_zero, add_zero, zero_add]
     push_cast
     ring)

private lemma ex2Moment16_apply_eq (r c : Fin 16) :
    (jacobiPineiroEx2MomentMatrix.semiInfTrunc 15) r c =
      ((ex2APair r c).1 : ℝ) / ((ex2APair r c).2 : ℝ) +
        Real.pi * (((ex2BPair r c).1 : ℝ) / ((ex2BPair r c).2 : ℝ)) := by
  let ir : Fin 8 := ⟨r.1 / 2, by omega⟩
  let kc : Fin 8 := ⟨c.1 / 2, by omega⟩
  let br : Fin 2 := ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩
  let ac : Fin 2 := ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
  have hr : ir.1 * 2 + br.1 = r.1 := by dsimp [ir, br]; omega
  have hc : kc.1 * 2 + ac.1 = c.1 := by dsimp [kc, ac]; omega
  have hblk : (jacobiPineiroEx2MomentMatrix.semiInfTrunc 15) r c =
      blockEntry 2 2
        (momentMatrix 2 2 (closure bivariateTriangle) jacobiPineiroEx2SignedMeasure)
        ir.1 kc.1 br ac := by
    rw [Matrix.semiInfTrunc_apply, jacobiPineiroEx2MomentMatrix_apply, blockEntry_apply, hr, hc]
  rw [hblk, jacobiPineiroEx2SignedMeasure_def,
    blockEntry_momentMatrix_jacobiPineiro_eq jacobiPineiro_matrixCase_example_admissible.1
      jacobiPineiro_matrixCase_example_admissible.2.1
      jacobiPineiro_matrixCase_example_admissible.2.2.1
      (grlexRel_grlexPair8 ir) (grlexRel_grlexPair8 kc)]
  exact ex2Block_entry_eq _ _ br ac

/-- **Unique existence of the `16 × 16` (`npq = 16`) Gauss–Borel factorization for Section 6
Example 2 (`q = 2, p = 2, n = 4`)**. -/
theorem existsUnique_isGaussBorel_jacobiPineiroEx2Moment16 :
    ∃! f : Matrix (Fin 16) (Fin 16) ℝ × (Fin 16 → ℝ) × Matrix (Fin 16) (Fin 16) ℝ,
      (jacobiPineiroEx2MomentMatrix.semiInfTrunc 15).IsGaussBorel f.1 f.2.1 f.2.2 := by
  let DM : ℤ := 10 ^ 14
  let pi0Num : ℤ := 314159265358979323846
  let pi0Den : ℤ := 10 ^ 20
  have hDenA : ∀ r c : Fin 16, 0 < (ex2APair r c).2 := by decide
  have hDenB : ∀ r c : Fin 16, 0 < (ex2BPair r c).2 := by decide
  have hRatErr : ∀ r c : Fin 16,
      2 * |DM * (ex2APair r c).1 * pi0Den * (ex2BPair r c).2 +
          DM * pi0Num * (ex2BPair r c).1 * (ex2APair r c).2 -
          ex2MInt r c * pi0Den * (ex2APair r c).2 * (ex2BPair r c).2| ≤
        pi0Den * (ex2APair r c).2 * (ex2BPair r c).2 := by decide
  have hB_int : ∀ r c : Fin 16, 24 * |(ex2BPair r c).1| ≤ (ex2BPair r c).2 := by decide
  have hPi_err : |Real.pi - (pi0Num : ℝ) / (pi0Den : ℝ)| ≤ 1 / 10 ^ 20 := by
    rw [abs_le]
    have h1 : (pi0Num : ℝ) / (pi0Den : ℝ) = (314159265358979323846 / 10 ^ 20 : ℝ) := by
      norm_num [pi0Num, pi0Den]
    rw [h1]
    refine ⟨?_, ?_⟩ <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  have hErr : ∀ r c : Fin 16,
      |(DM : ℝ) * (jacobiPineiroEx2MomentMatrix.semiInfTrunc 15) r c -
        (ex2MInt r c : ℝ)| ≤ 1 := by
    intro r c
    rw [ex2Moment16_apply_eq]
    have hdA_pos : (0 : ℝ) < ((ex2APair r c).2 : ℝ) := Int.cast_pos.mpr (hDenA r c)
    have hdA : ((ex2APair r c).2 : ℝ) ≠ 0 := hdA_pos.ne'
    have hdB_pos : (0 : ℝ) < ((ex2BPair r c).2 : ℝ) := Int.cast_pos.mpr (hDenB r c)
    have hdB : ((ex2BPair r c).2 : ℝ) ≠ 0 := hdB_pos.ne'
    have hpiD_pos : (0 : ℝ) < (pi0Den : ℝ) := by norm_num [pi0Den]
    have hpiD : (pi0Den : ℝ) ≠ 0 := hpiD_pos.ne'
    have hsplit :
        (DM : ℝ) * (((ex2APair r c).1 : ℝ) / ((ex2APair r c).2 : ℝ) +
            Real.pi * (((ex2BPair r c).1 : ℝ) / ((ex2BPair r c).2 : ℝ))) - (ex2MInt r c : ℝ) =
          ((DM : ℝ) * (((ex2APair r c).1 : ℝ) / ((ex2APair r c).2 : ℝ) +
              ((pi0Num : ℝ) / (pi0Den : ℝ)) *
                (((ex2BPair r c).1 : ℝ) / ((ex2BPair r c).2 : ℝ))) - (ex2MInt r c : ℝ)) +
            (DM : ℝ) * (Real.pi - (pi0Num : ℝ) / (pi0Den : ℝ)) *
              (((ex2BPair r c).1 : ℝ) / ((ex2BPair r c).2 : ℝ)) := by ring
    have hrat_eq :
        (DM : ℝ) * (((ex2APair r c).1 : ℝ) / ((ex2APair r c).2 : ℝ) +
            ((pi0Num : ℝ) / (pi0Den : ℝ)) *
              (((ex2BPair r c).1 : ℝ) / ((ex2BPair r c).2 : ℝ))) - (ex2MInt r c : ℝ) =
          ((DM * (ex2APair r c).1 * pi0Den * (ex2BPair r c).2 +
              DM * pi0Num * (ex2BPair r c).1 * (ex2APair r c).2 -
              ex2MInt r c * pi0Den * (ex2APair r c).2 * (ex2BPair r c).2 : ℤ) : ℝ) /
            ((pi0Den * (ex2APair r c).2 * (ex2BPair r c).2 : ℤ) : ℝ) := by
      push_cast
      field_simp [hpiD, hdA, hdB]
    have h1 :
        |(DM : ℝ) * (((ex2APair r c).1 : ℝ) / ((ex2APair r c).2 : ℝ) +
            ((pi0Num : ℝ) / (pi0Den : ℝ)) *
              (((ex2BPair r c).1 : ℝ) / ((ex2BPair r c).2 : ℝ))) - (ex2MInt r c : ℝ)| ≤
          1 / 2 := by
      rw [hrat_eq, abs_div]
      have hden_pos : (0 : ℝ) < ((pi0Den * (ex2APair r c).2 * (ex2BPair r c).2 : ℤ) : ℝ) := by
        push_cast; positivity
      rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos,
        show (1 / 2 : ℝ) * ((pi0Den * (ex2APair r c).2 * (ex2BPair r c).2 : ℤ) : ℝ) =
          ((pi0Den * (ex2APair r c).2 * (ex2BPair r c).2 : ℤ) : ℝ) / 2 by ring,
        le_div_iff₀ (by norm_num), mul_comm]
      exact_mod_cast hRatErr r c
    have h2 : |((ex2BPair r c).1 : ℝ) / ((ex2BPair r c).2 : ℝ)| ≤ 1 / 24 := by
      rw [abs_div, abs_of_pos hdB_pos, div_le_iff₀ hdB_pos,
        show (1 / 24 : ℝ) * ((ex2BPair r c).2 : ℝ) = ((ex2BPair r c).2 : ℝ) / 24 by ring,
        le_div_iff₀ (by norm_num), mul_comm]
      exact_mod_cast hB_int r c
    have h3 :
        |(DM : ℝ) * (Real.pi - (pi0Num : ℝ) / (pi0Den : ℝ)) *
            (((ex2BPair r c).1 : ℝ) / ((ex2BPair r c).2 : ℝ))| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (DM : ℝ))]
      calc (DM : ℝ) * |Real.pi - (pi0Num : ℝ) / (pi0Den : ℝ)| *
            |((ex2BPair r c).1 : ℝ) / ((ex2BPair r c).2 : ℝ)|
          ≤ (DM : ℝ) * (1 / 10 ^ 20) * (1 / 24) := by gcongr
        _ ≤ 1 / 2 := by norm_num [DM]
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add h1 h3).trans (by norm_num))
  exact existsUnique_isGaussBorel_of_intApprox
    (P := ex2PInt) (M_int := ex2MInt) (Q := ex2QInt) (DM := DM)
    (by dsimp only [ex2PInt, Matrix.of_apply]; decide)
    (by dsimp only [ex2QInt, Matrix.of_apply]; decide) hErr (by decide)

private lemma ex3Block_entry_eq (i j : ℕ) (b : Fin 2) (a : Fin 3) :
    jacobiPineiroMomentBlock 0 ![1 / 2, 0] ![1, 1 / 2]
        ![0, 1 / 4, 1 / 2] ![0, 3 / 2, 1 / 4] i j b a =
      ((ex3BlockAPair i j b a).1 : ℝ) / ((ex3BlockAPair i j b a).2 : ℝ) +
        ex3Kappa * (((ex3BlockBPair i j b a).1 : ℝ) / ((ex3BlockBPair i j b a).2 : ℝ)) := by
  have h14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hp12 (n : ℕ) : (∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ by positivity
  have hp14 (n : ℕ) : (∏ k ∈ Finset.range n, ((1 / 4 : ℝ) + k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ by positivity
  revert b a
  refine Fin.forall_fin_two.mpr ⟨forall_fin_three.mpr ⟨?_, ?_, ?_⟩,
    forall_fin_three.mpr ⟨?_, ?_, ?_⟩⟩ <;>
    (rw [jacobiPineiro_mixedType_momentBlock_eq, Matrix.of_apply]
     dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
       Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
     simp only [ex3BlockAPair, ex3BlockBPair, ex3Kappa, Int.cast_zero, Int.cast_one, Int.cast_mul,
       Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, zero_div, mul_zero, add_zero, zero_add])
  · rw [intPoch_cast_eq 1 2 (by norm_num) (1 / 2) (by norm_num),
      intPoch_cast_eq 1 2 (by norm_num) (1 / 2) (by norm_num)]
    simp only [Int.cast_ofNat]
    set p1 := ∏ k ∈ Finset.range (j + 1), ((1 / 2 : ℝ) + k)
    set p2 := ∏ k ∈ Finset.range (i + j + 4), ((1 / 2 : ℝ) + k)
    have hp2 : p2 ≠ 0 := hp12 _
    field_simp [hp2]
  · rw [intPoch_cast_eq 3 4 (by norm_num) (3 / 4) (by norm_num),
      intPoch_cast_eq 1 4 (by norm_num) (1 / 4) (by norm_num)]
    simp only [Int.cast_ofNat]
    set p1 := ∏ k ∈ Finset.range (j + 1), ((3 / 4 : ℝ) + k)
    set p2 := ∏ k ∈ Finset.range (i + j + 6), ((1 / 4 : ℝ) + k)
    have hp2 : p2 ≠ 0 := hp14 _
    field_simp [h14, hp2]
  · rw [intPoch_cast_eq 1 4 (by norm_num) (1 / 4) (by norm_num)]
    simp only [Int.cast_ofNat]
    set p2 := ∏ k ∈ Finset.range (i + j + 5), ((1 / 4 : ℝ) + k)
    have hp2 : p2 ≠ 0 := hp14 _
    field_simp [hp2]
  · rw [intPoch_cast_eq 1 2 (by norm_num) (1 / 2) (by norm_num)]
    simp only [Int.cast_ofNat]
    set p2 := ∏ k ∈ Finset.range (i + j + 3), ((1 / 2 : ℝ) + k)
    have hp2 : p2 ≠ 0 := hp12 _
    field_simp [hp2]
  · rw [intPoch_cast_eq 1 4 (by norm_num) (1 / 4) (by norm_num),
      intPoch_cast_eq 1 4 (by norm_num) (1 / 4) (by norm_num)]
    simp only [Int.cast_ofNat]
    set p1 := ∏ k ∈ Finset.range (j + 1), ((1 / 4 : ℝ) + k)
    set p2 := ∏ k ∈ Finset.range (i + j + 5), ((1 / 4 : ℝ) + k)
    have hp2 : p2 ≠ 0 := hp14 _
    field_simp [hp2]
  · rw [intPoch_cast_eq 1 2 (by norm_num) (1 / 2) (by norm_num),
      intPoch_cast_eq 1 4 (by norm_num) (1 / 4) (by norm_num)]
    simp only [Int.cast_ofNat]
    set p1 := ∏ k ∈ Finset.range (j + 1), ((1 / 2 : ℝ) + k)
    set p2 := ∏ k ∈ Finset.range (i + j + 4), ((1 / 4 : ℝ) + k)
    have hp2 : p2 ≠ 0 := hp14 _
    field_simp [h14, hp2]

private lemma ex3Moment12_apply_eq (r c : Fin 12) :
    (jacobiPineiroEx3MomentMatrix.semiInfTrunc 11) r c =
      ((ex3APair r c).1 : ℝ) / ((ex3APair r c).2 : ℝ) +
        ex3Kappa * (((ex3BPair r c).1 : ℝ) / ((ex3BPair r c).2 : ℝ)) := by
  let ir : Fin 8 := ⟨r.1 / 2, by omega⟩
  let kc : Fin 8 := ⟨c.1 / 3, by omega⟩
  let br : Fin 2 := ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩
  let ac : Fin 3 := ⟨c.1 % 3, Nat.mod_lt _ (by omega)⟩
  have hr : ir.1 * 2 + br.1 = r.1 := by dsimp [ir, br]; omega
  have hc : kc.1 * 3 + ac.1 = c.1 := by dsimp [kc, ac]; omega
  have hblk : (jacobiPineiroEx3MomentMatrix.semiInfTrunc 11) r c =
      blockEntry 2 3 (momentMatrix 2 3 (closure bivariateTriangle) jacobiPineiroEx3SignedMeasure)
        ir.1 kc.1 br ac := by
    rw [Matrix.semiInfTrunc_apply, jacobiPineiroEx3MomentMatrix_apply, blockEntry_apply, hr, hc]
  rw [hblk, jacobiPineiroEx3SignedMeasure_def,
    blockEntry_momentMatrix_jacobiPineiro_eq jacobiPineiro_mixedType_admissible.1
      jacobiPineiro_mixedType_admissible.2.1
      jacobiPineiro_mixedType_admissible.2.2.1
      (grlexRel_grlexPair8 ir) (grlexRel_grlexPair8 kc)]
  exact ex3Block_entry_eq _ _ br ac

/-- **Unique existence of the `12 × 12` (`npq = 12`) Gauss–Borel factorization for Section 6
Example 3 (`q = 2, p = 3, n = 2`)**. -/
theorem existsUnique_isGaussBorel_jacobiPineiroEx3Moment12 :
    ∃! f : Matrix (Fin 12) (Fin 12) ℝ × (Fin 12 → ℝ) × Matrix (Fin 12) (Fin 12) ℝ,
      (jacobiPineiroEx3MomentMatrix.semiInfTrunc 11).IsGaussBorel f.1 f.2.1 f.2.2 := by
  let DM : ℤ := 10 ^ 12
  let k0Num : ℤ := 599070117368
  let k0Den : ℤ := 10 ^ 12
  have hDenA : ∀ r c : Fin 12, 0 < (ex3APair r c).2 := by decide
  have hDenB : ∀ r c : Fin 12, 0 < (ex3BPair r c).2 := by decide
  have hRatErr : ∀ r c : Fin 12,
      2 * |DM * (ex3APair r c).1 * k0Den * (ex3BPair r c).2 +
          DM * k0Num * (ex3BPair r c).1 * (ex3APair r c).2 -
          ex3MInt r c * k0Den * (ex3APair r c).2 * (ex3BPair r c).2| ≤
        k0Den * (ex3APair r c).2 * (ex3BPair r c).2 := by decide
  have hB_int : ∀ r c : Fin 12, 6 * |(ex3BPair r c).1| ≤ (ex3BPair r c).2 := by decide
  have hk_err : |ex3Kappa - (k0Num : ℝ) / (k0Den : ℝ)| ≤ 1 / 10 ^ 12 := by
    have h1 : (k0Num : ℝ) / (k0Den : ℝ) = (599070117368 / 10 ^ 12 : ℝ) := by
      norm_num [k0Num, k0Den]
    rw [h1]
    exact ex3Kappa_abs_sub_le
  have hErr : ∀ r c : Fin 12,
      |(DM : ℝ) * (jacobiPineiroEx3MomentMatrix.semiInfTrunc 11) r c -
        (ex3MInt r c : ℝ)| ≤ 1 := by
    intro r c
    rw [ex3Moment12_apply_eq]
    have hdA_pos : (0 : ℝ) < ((ex3APair r c).2 : ℝ) := Int.cast_pos.mpr (hDenA r c)
    have hdA : ((ex3APair r c).2 : ℝ) ≠ 0 := hdA_pos.ne'
    have hdB_pos : (0 : ℝ) < ((ex3BPair r c).2 : ℝ) := Int.cast_pos.mpr (hDenB r c)
    have hdB : ((ex3BPair r c).2 : ℝ) ≠ 0 := hdB_pos.ne'
    have hkD_pos : (0 : ℝ) < (k0Den : ℝ) := by norm_num [k0Den]
    have hkD : (k0Den : ℝ) ≠ 0 := hkD_pos.ne'
    have hsplit :
        (DM : ℝ) * (((ex3APair r c).1 : ℝ) / ((ex3APair r c).2 : ℝ) +
            ex3Kappa * (((ex3BPair r c).1 : ℝ) / ((ex3BPair r c).2 : ℝ))) - (ex3MInt r c : ℝ) =
          ((DM : ℝ) * (((ex3APair r c).1 : ℝ) / ((ex3APair r c).2 : ℝ) +
              ((k0Num : ℝ) / (k0Den : ℝ)) *
                (((ex3BPair r c).1 : ℝ) / ((ex3BPair r c).2 : ℝ))) - (ex3MInt r c : ℝ)) +
            (DM : ℝ) * (ex3Kappa - (k0Num : ℝ) / (k0Den : ℝ)) *
              (((ex3BPair r c).1 : ℝ) / ((ex3BPair r c).2 : ℝ)) := by ring
    have hrat_eq :
        (DM : ℝ) * (((ex3APair r c).1 : ℝ) / ((ex3APair r c).2 : ℝ) +
            ((k0Num : ℝ) / (k0Den : ℝ)) *
              (((ex3BPair r c).1 : ℝ) / ((ex3BPair r c).2 : ℝ))) - (ex3MInt r c : ℝ) =
          ((DM * (ex3APair r c).1 * k0Den * (ex3BPair r c).2 +
              DM * k0Num * (ex3BPair r c).1 * (ex3APair r c).2 -
              ex3MInt r c * k0Den * (ex3APair r c).2 * (ex3BPair r c).2 : ℤ) : ℝ) /
            ((k0Den * (ex3APair r c).2 * (ex3BPair r c).2 : ℤ) : ℝ) := by
      push_cast
      field_simp [hkD, hdA, hdB]
    have h1 :
        |(DM : ℝ) * (((ex3APair r c).1 : ℝ) / ((ex3APair r c).2 : ℝ) +
            ((k0Num : ℝ) / (k0Den : ℝ)) *
              (((ex3BPair r c).1 : ℝ) / ((ex3BPair r c).2 : ℝ))) - (ex3MInt r c : ℝ)| ≤
          1 / 2 := by
      rw [hrat_eq, abs_div]
      have hden_pos : (0 : ℝ) < ((k0Den * (ex3APair r c).2 * (ex3BPair r c).2 : ℤ) : ℝ) := by
        push_cast; positivity
      rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos,
        show (1 / 2 : ℝ) * ((k0Den * (ex3APair r c).2 * (ex3BPair r c).2 : ℤ) : ℝ) =
          ((k0Den * (ex3APair r c).2 * (ex3BPair r c).2 : ℤ) : ℝ) / 2 by ring,
        le_div_iff₀ (by norm_num), mul_comm]
      exact_mod_cast hRatErr r c
    have h2 : |((ex3BPair r c).1 : ℝ) / ((ex3BPair r c).2 : ℝ)| ≤ 1 / 6 := by
      rw [abs_div, abs_of_pos hdB_pos, div_le_iff₀ hdB_pos,
        show (1 / 6 : ℝ) * ((ex3BPair r c).2 : ℝ) = ((ex3BPair r c).2 : ℝ) / 6 by ring,
        le_div_iff₀ (by norm_num), mul_comm]
      exact_mod_cast hB_int r c
    have h3 :
        |(DM : ℝ) * (ex3Kappa - (k0Num : ℝ) / (k0Den : ℝ)) *
            (((ex3BPair r c).1 : ℝ) / ((ex3BPair r c).2 : ℝ))| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (DM : ℝ))]
      calc (DM : ℝ) * |ex3Kappa - (k0Num : ℝ) / (k0Den : ℝ)| *
            |((ex3BPair r c).1 : ℝ) / ((ex3BPair r c).2 : ℝ)|
          ≤ (DM : ℝ) * (1 / 10 ^ 12) * (1 / 6) := by gcongr
        _ ≤ 1 / 2 := by norm_num [DM]
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add h1 h3).trans (by norm_num))
  exact existsUnique_isGaussBorel_of_intApprox
    (P := ex3PInt) (M_int := ex3MInt) (Q := ex3QInt) (DM := DM)
    (by dsimp only [ex3PInt, Matrix.of_apply]; decide)
    (by dsimp only [ex3QInt, Matrix.of_apply]; decide) hErr (by decide)

end Papers.arxiv_2507_17694
