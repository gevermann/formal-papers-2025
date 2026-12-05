module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipa Das, Sushant Kala, Arunabha
   Mukhopadhyay, Anwesh Ray, "On the distribution of shapes of pure quartic number fields",
   arXiv:2506.23766, https://arxiv.org/abs/2506.23766, DOI:
   https://doi.org/10.1017/S0013091526101515. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23766.Defs
public import Papers.arxiv_2506_23766.FunakuraOrder
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Characteristic Polynomial Integrality and Exclusion of Prime `p = 2`

This file verifies `basisIIVec a b c i ∈ funakuraSubalgebra hF`, computes the explicit
characteristic polynomial coefficients `cpC0..cpC3` of `ℚ`-linear combinations in `basisIIVec`,
proves that integrality forces `D^k ∣ cpC_{4-k}`, and rules out `p = 2` dividing the index of
`funakuraOrder hF` across all five Funakura congruence types `I..V`.

## Main declarations

* `Papers.arxiv_2506_23766.basisIIVec_mem_funakuraSubalgebra`: every `(1, α, β, γ)` lies in
  `funakuraSubalgebra hF`.
* `Papers.arxiv_2506_23766.cpC0`, `cpC1`, `cpC2`, `cpC3`: integer numerator polynomials for the
  characteristic polynomial coefficients over `basisIIVec`.
* `Papers.arxiv_2506_23766.dvd_charpolyCoeffs_of_isIntegral`: integrality of a vector with
  denominator `D` forces `D^k ∣ cpC_{4-k}`.
* `Papers.arxiv_2506_23766.not_two_div_index_funakuraOrder`: no nontrivial half-integer vector
  in `(1/2) O_*` is integral over `ℤ` for any Funakura type `I..V`.

All results are proved under standard Lean axioms.
-/

public section

open Polynomial NumberField
open scoped Matrix

namespace Papers.arxiv_2506_23766

/-! ### 1. Inclusion of `(1, α, β, γ)` in `O_*` -/

private lemma basisIIVec_mem_span_of_comb {t : QuarticType} {a b c : ℤ} (i : Fin 4)
    (k0 k1 k2 k3 : ℤ)
    (h : basisIIVec a b c i =
      k0 • funakuraBasisVec t a b c 0 + k1 • funakuraBasisVec t a b c 1 +
      k2 • funakuraBasisVec t a b c 2 + k3 • funakuraBasisVec t a b c 3) :
    basisIIVec a b c i ∈ Submodule.span ℤ (Set.range (funakuraBasisVec t a b c)) := by
  rw [h]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Every Type II vector `(1, α, β, γ)` belongs to the Funakura order `funakuraSubalgebra hF`. -/
theorem basisIIVec_mem_funakuraSubalgebra {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (i : Fin 4) : basisIIVec a b c i ∈ funakuraSubalgebra hF := by
  set t := quarticTypeOf (tripleValue a b c) with ht_def
  rw [mem_funakuraSubalgebra]
  have hzs : ∀ (k : ℤ) (v : PureQuarticField (tripleValue a b c)), k • v = (k : ℚ) • v :=
    fun k v ↦ by simp [Algebra.smul_def]
  have hrw : ∀ j : Fin 4, funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c j =
      funakuraBasisVec t a b c j := fun j ↦ by rw [← ht_def]
  cases ht : t
  · rw [← ht_def, ht]
    fin_cases i
    · refine basisIIVec_mem_span_of_comb 0 1 0 0 0 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]
    · refine basisIIVec_mem_span_of_comb 1 (-1) 2 0 0 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]
    · refine basisIIVec_mem_span_of_comb 2 0 0 1 0 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]
    · refine basisIIVec_mem_span_of_comb 3 (1 - a * b) (-2) (-b) 4 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]; module
  · have hEq : basisIIVec a b c i =
        funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c i := by
      rw [← ht_def, ht]
      fin_cases i <;> simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four]
    rw [hEq]; exact Submodule.subset_span ⟨i, rfl⟩
  · rw [← ht_def, ht]
    fin_cases i
    · refine basisIIVec_mem_span_of_comb 0 1 0 0 0 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]
    · refine basisIIVec_mem_span_of_comb 1 (-1) 2 0 0 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]
    · refine basisIIVec_mem_span_of_comb 2 0 0 1 0 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]
    · refine basisIIVec_mem_span_of_comb 3 0 0 (-1) 2 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]
  · rw [← ht_def, ht]
    fin_cases i
    · refine basisIIVec_mem_span_of_comb 0 1 0 0 0 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]
    · refine basisIIVec_mem_span_of_comb 1 0 1 0 0 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]
    · refine basisIIVec_mem_span_of_comb 2 (-1) (-1) 2 0 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]; module
    · refine basisIIVec_mem_span_of_comb 3 1 1 (-2) 2 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]; module
  · obtain ⟨_, hb2, _, _, _⟩ := typeV_congr hF (ht_def ▸ ht)
    obtain ⟨b1, hb1_eq⟩ : ∃ b1 : ℤ, b = 2 * b1 := ⟨b / 2, by omega⟩
    rw [← ht_def, ht]
    fin_cases i
    · refine basisIIVec_mem_span_of_comb 0 1 0 0 0 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]
    · refine basisIIVec_mem_span_of_comb 1 0 1 0 0 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]
    · refine basisIIVec_mem_span_of_comb 2 (-1) (-1) 2 0 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs]; module
    · refine basisIIVec_mem_span_of_comb 3 b1 (b1 - 2) (-2 * b1) 4 ?_
      simp [funakuraBasisVec_eq_sum_smul, Fin.sum_univ_four, hzs, hb1_eq]; module

/-! ### 2. Explicit characteristic polynomial and integrality divisibility -/

/-- Scaled `X^3` characteristic-polynomial coefficient `-4 u_0`. -/
def cpC3 (u0 : ℤ) : ℤ := -4 * u0

/-- Scaled `X^2` characteristic-polynomial coefficient. -/
def cpC2 (a b c u0 u1 u2 u3 : ℤ) : ℤ :=
  -4 * a * b * c * u2 * u3 - 2 * a * c * u1 ^ 2 + 6 * u0 ^ 2

/-- Scaled `X^1` characteristic-polynomial coefficient. -/
def cpC1 (a b c u0 u1 u2 u3 : ℤ) : ℤ :=
  -4 * a ^ 2 * b * c * u1 * u3 ^ 2 - 4 * a * b * c ^ 2 * u1 * u2 ^ 2 +
    8 * a * b * c * u0 * u2 * u3 + 4 * a * c * u0 * u1 ^ 2 - 4 * u0 ^ 3

/-- Scaled constant term `X^0` of the characteristic polynomial. -/
def cpC0 (a b c u0 u1 u2 u3 : ℤ) : ℤ :=
  -a ^ 3 * b ^ 2 * c * u3 ^ 4 + 2 * a ^ 2 * b ^ 2 * c ^ 2 * u2 ^ 2 * u3 ^ 2 -
    4 * a ^ 2 * b * c ^ 2 * u1 ^ 2 * u2 * u3 + 4 * a ^ 2 * b * c * u0 * u1 * u3 ^ 2 +
    a ^ 2 * c ^ 2 * u1 ^ 4 - a * b ^ 2 * c ^ 3 * u2 ^ 4 +
    4 * a * b * c ^ 2 * u0 * u1 * u2 ^ 2 - 4 * a * b * c * u0 ^ 2 * u2 * u3 -
    2 * a * c * u0 ^ 2 * u1 ^ 2 + u0 ^ 4

theorem cpC3_def (u0 : ℤ) : cpC3 u0 = -4 * u0 := by rfl

theorem cpC2_def (a b c u0 u1 u2 u3 : ℤ) :
    cpC2 a b c u0 u1 u2 u3 = -4 * a * b * c * u2 * u3 - 2 * a * c * u1 ^ 2 + 6 * u0 ^ 2 := by
  rfl

theorem cpC1_def (a b c u0 u1 u2 u3 : ℤ) :
    cpC1 a b c u0 u1 u2 u3 =
      -4 * a ^ 2 * b * c * u1 * u3 ^ 2 - 4 * a * b * c ^ 2 * u1 * u2 ^ 2 +
        8 * a * b * c * u0 * u2 * u3 + 4 * a * c * u0 * u1 ^ 2 - 4 * u0 ^ 3 := by
  rfl

theorem cpC0_def (a b c u0 u1 u2 u3 : ℤ) :
    cpC0 a b c u0 u1 u2 u3 =
      -a ^ 3 * b ^ 2 * c * u3 ^ 4 + 2 * a ^ 2 * b ^ 2 * c ^ 2 * u2 ^ 2 * u3 ^ 2 -
        4 * a ^ 2 * b * c ^ 2 * u1 ^ 2 * u2 * u3 + 4 * a ^ 2 * b * c * u0 * u1 * u3 ^ 2 +
        a ^ 2 * c ^ 2 * u1 ^ 4 - a * b ^ 2 * c ^ 3 * u2 ^ 4 +
        4 * a * b * c ^ 2 * u0 * u1 * u2 ^ 2 - 4 * a * b * c * u0 ^ 2 * u2 * u3 -
        2 * a * c * u0 ^ 2 * u1 ^ 2 + u0 ^ 4 := by
  rfl

private lemma cpC0_eq_sub_sq (a b c u0 u1 u2 u3 : ℤ) :
    cpC0 a b c u0 u1 u2 u3 =
      (u0 ^ 2 + a * c * u1 ^ 2 - 2 * a * b * c * u2 * u3) ^ 2 -
        a * c * (2 * u0 * u1 - b * c * u2 ^ 2 - a * b * u3 ^ 2) ^ 2 := by
  simp only [cpC0]; ring

private lemma leftMulMatrix_linearComb {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) (x0 x1 x2 x3 : ℚ) :
    Algebra.leftMulMatrix (basisIIBasis (a := a) hb hc)
      (x0 • basisIIVec a b c 0 + x1 • basisIIVec a b c 1 +
        x2 • basisIIVec a b c 2 + x3 • basisIIVec a b c 3) =
      Matrix.of ![![x0, x1 * a * c, x3 * a * b * c, x2 * a * b * c],
                  ![x1, x0, x2 * b * c, x3 * a * b],
                  ![x2, x3 * a, x0, x1 * a],
                  ![x3, x2 * c, x1 * c, x0]] := by
  let B := basisIIBasis (a := a) hb hc
  have hB : ∀ j : Fin 4, B j = basisIIVec a b c j := basisIIBasis_apply hb hc
  have hrep : ∀ (q0 q1 q2 q3 : ℚ) (i : Fin 4),
      B.repr (q0 • basisIIVec a b c 0 + q1 • basisIIVec a b c 1 +
        q2 • basisIIVec a b c 2 + q3 • basisIIVec a b c 3) i = ![q0, q1, q2, q3] i := by
    intro q0 q1 q2 q3 i
    simp only [← hB, map_add, map_smul, B.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    fin_cases i <;> simp
  have hcomb : ∀ (y : Fin 4 → ℚ),
      (x0 • basisIIVec a b c 0 + x1 • basisIIVec a b c 1 +
        x2 • basisIIVec a b c 2 + x3 • basisIIVec a b c 3) *
        (∑ j : Fin 4, y j • basisIIVec a b c j) =
      (x0 * y 0 + a * c * x1 * y 1 + a * b * c * (x2 * y 3 + x3 * y 2)) • basisIIVec a b c 0 +
      (x0 * y 1 + x1 * y 0 + b * c * x2 * y 2 + a * b * x3 * y 3) • basisIIVec a b c 1 +
      (x0 * y 2 + x2 * y 0 + a * (x1 * y 3 + x3 * y 1)) • basisIIVec a b c 2 +
      (x0 * y 3 + x3 * y 0 + c * (x1 * y 2 + x2 * y 1)) • basisIIVec a b c 3 := by
    intro y
    have hx : x0 • basisIIVec a b c 0 + x1 • basisIIVec a b c 1 +
        x2 • basisIIVec a b c 2 + x3 • basisIIVec a b c 3 =
        ∑ i : Fin 4, ![x0, x1, x2, x3] i • basisIIVec a b c i := by simp [Fin.sum_univ_four]
    rw [hx, basisII_comb_mul hb hc]; simp
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hB j]
  have hj : basisIIVec a b c j =
      ∑ k : Fin 4, (if k = j then (1 : ℚ) else 0) • basisIIVec a b c k := by
    simp
  rw [hj, hcomb, hrep]
  fin_cases j <;> fin_cases i <;> simp <;> ring

private lemma charpoly_lmul_linearComb {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) (x0 x1 x2 x3 : ℚ)
    [FiniteDimensional ℚ (PureQuarticField (tripleValue a b c))] :
    (Algebra.lmul ℚ (PureQuarticField (tripleValue a b c))
      (x0 • basisIIVec a b c 0 + x1 • basisIIVec a b c 1 +
        x2 • basisIIVec a b c 2 + x3 • basisIIVec a b c 3)).charpoly =
      X ^ 4 + C (-4 * x0) * X ^ 3 +
        C (-4 * a * b * c * x2 * x3 - 2 * a * c * x1 ^ 2 + 6 * x0 ^ 2) * X ^ 2 +
        C (-4 * a ^ 2 * b * c * x1 * x3 ^ 2 - 4 * a * b * c ^ 2 * x1 * x2 ^ 2 +
          8 * a * b * c * x0 * x2 * x3 + 4 * a * c * x0 * x1 ^ 2 - 4 * x0 ^ 3) * X +
        C (-a ^ 3 * b ^ 2 * c * x3 ^ 4 + 2 * a ^ 2 * b ^ 2 * c ^ 2 * x2 ^ 2 * x3 ^ 2 -
          4 * a ^ 2 * b * c ^ 2 * x1 ^ 2 * x2 * x3 +
          4 * a ^ 2 * b * c * x0 * x1 * x3 ^ 2 + a ^ 2 * c ^ 2 * x1 ^ 4 -
          a * b ^ 2 * c ^ 3 * x2 ^ 4 + 4 * a * b * c ^ 2 * x0 * x1 * x2 ^ 2 -
          4 * a * b * c * x0 ^ 2 * x2 * x3 - 2 * a * c * x0 ^ 2 * x1 ^ 2 + x0 ^ 4) := by
  rw [← LinearMap.charpoly_toMatrix _ (basisIIBasis (a := a) hb hc),
    ← Algebra.leftMulMatrix_apply, leftMulMatrix_linearComb hb hc]
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, Matrix.det_fin_three, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue]
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue]
  norm_num [Fin.succ, Fin.castSucc]
  simp only [C_ofNat]
  ring

/-- If a `ℚ`-linear combination `(∑ u_i B_{II,i}) / D` is integral over `ℤ`,
then `D^k ∣ cpC_{4-k}`. -/
theorem dvd_charpolyCoeffs_of_isIntegral {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))]
    {D u0 u1 u2 u3 : ℤ} (hD : D ≠ 0)
    (hint : IsIntegral ℤ
      (((u0 : ℚ) / D) • basisIIVec a b c 0 + ((u1 : ℚ) / D) • basisIIVec a b c 1 +
        ((u2 : ℚ) / D) • basisIIVec a b c 2 + ((u3 : ℚ) / D) • basisIIVec a b c 3)) :
    D ∣ cpC3 u0 ∧ D ^ 2 ∣ cpC2 a b c u0 u1 u2 u3 ∧
      D ^ 3 ∣ cpC1 a b c u0 u1 u2 u3 ∧ D ^ 4 ∣ cpC0 a b c u0 u1 u2 u3 := by
  set y := ((u0 : ℚ) / D) • basisIIVec a b c 0 + ((u1 : ℚ) / D) • basisIIVec a b c 1 +
    ((u2 : ℚ) / D) • basisIIVec a b c 2 + ((u3 : ℚ) / D) • basisIIVec a b c 3
  have hcp_int : ∃ P : ℤ[X],
      (Algebra.lmul ℚ (PureQuarticField (tripleValue a b c)) y).charpoly =
        P.map (Int.castRingHom ℚ) := by
    let yO : 𝓞 (PureQuarticField (tripleValue a b c)) := ⟨y, hint⟩
    let bZ := NumberField.RingOfIntegers.basis (PureQuarticField (tripleValue a b c))
    let bQ := NumberField.integralBasis (PureQuarticField (tripleValue a b c))
    refine ⟨(Algebra.leftMulMatrix bZ yO).charpoly, ?_⟩
    rw [← Matrix.charpoly_map (Algebra.leftMulMatrix bZ yO) (Int.castRingHom ℚ),
      ← LinearMap.charpoly_toMatrix _ bQ, ← Algebra.leftMulMatrix_apply bQ]
    congr 1; ext i j
    simp only [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
    have hbj : bQ j = algebraMap (𝓞 (PureQuarticField (tripleValue a b c)))
        (PureQuarticField (tripleValue a b c)) (bZ j) :=
      NumberField.integralBasis_apply (PureQuarticField (tripleValue a b c)) j
    have hmul : y * bQ j = algebraMap (𝓞 (PureQuarticField (tripleValue a b c)))
        (PureQuarticField (tripleValue a b c)) (yO * bZ j) := by
      rw [hbj, map_mul]; rfl
    rw [hmul, NumberField.integralBasis_repr_apply]; rfl
  obtain ⟨P, hP⟩ := hcp_int
  have hcp : (Algebra.lmul ℚ (PureQuarticField (tripleValue a b c)) y).charpoly =
      X ^ 4 + C (-4 * ((u0 : ℚ) / D)) * X ^ 3 +
        C (-4 * a * b * c * ((u2 : ℚ) / D) * ((u3 : ℚ) / D) -
          2 * a * c * ((u1 : ℚ) / D) ^ 2 + 6 * ((u0 : ℚ) / D) ^ 2) * X ^ 2 +
        C (-4 * a ^ 2 * b * c * ((u1 : ℚ) / D) * ((u3 : ℚ) / D) ^ 2 -
          4 * a * b * c ^ 2 * ((u1 : ℚ) / D) * ((u2 : ℚ) / D) ^ 2 +
          8 * a * b * c * ((u0 : ℚ) / D) * ((u2 : ℚ) / D) * ((u3 : ℚ) / D) +
          4 * a * c * ((u0 : ℚ) / D) * ((u1 : ℚ) / D) ^ 2 -
          4 * ((u0 : ℚ) / D) ^ 3) * X +
        C (-a ^ 3 * b ^ 2 * c * ((u3 : ℚ) / D) ^ 4 +
          2 * a ^ 2 * b ^ 2 * c ^ 2 * ((u2 : ℚ) / D) ^ 2 * ((u3 : ℚ) / D) ^ 2 -
          4 * a ^ 2 * b * c ^ 2 * ((u1 : ℚ) / D) ^ 2 * ((u2 : ℚ) / D) * ((u3 : ℚ) / D) +
          4 * a ^ 2 * b * c * ((u0 : ℚ) / D) * ((u1 : ℚ) / D) * ((u3 : ℚ) / D) ^ 2 +
          a ^ 2 * c ^ 2 * ((u1 : ℚ) / D) ^ 4 - a * b ^ 2 * c ^ 3 * ((u2 : ℚ) / D) ^ 4 +
          4 * a * b * c ^ 2 * ((u0 : ℚ) / D) * ((u1 : ℚ) / D) * ((u2 : ℚ) / D) ^ 2 -
          4 * a * b * c * ((u0 : ℚ) / D) ^ 2 * ((u2 : ℚ) / D) * ((u3 : ℚ) / D) -
          2 * a * c * ((u0 : ℚ) / D) ^ 2 * ((u1 : ℚ) / D) ^ 2 + ((u0 : ℚ) / D) ^ 4) :=
    charpoly_lmul_linearComb (a := a) hb hc ((u0 : ℚ) / D) ((u1 : ℚ) / D)
      ((u2 : ℚ) / D) ((u3 : ℚ) / D)
  have hD0 : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
  have hdvd_of_rat : ∀ (k : ℕ) (num : ℤ),
      ((Algebra.lmul ℚ (PureQuarticField (tripleValue a b c)) y).charpoly).coeff (4 - k) =
        (num : ℚ) / (D : ℚ) ^ k → D ^ k ∣ num := fun k num heq ↦ by
    refine ⟨P.coeff (4 - k), Int.cast_injective (α := ℚ) ?_⟩
    have hn : ((Algebra.lmul ℚ (PureQuarticField (tripleValue a b c)) y).charpoly).coeff (4 - k) =
        (P.coeff (4 - k) : ℚ) := by rw [hP, Polynomial.coeff_map]; rfl
    have hq := heq.symm.trans hn
    field_simp [hD0] at hq
    push_cast; linarith
  have hc3 : D ^ 1 ∣ cpC3 u0 := hdvd_of_rat 1 (cpC3 u0) <| by
    rw [hcp, show (4 - 1 : ℕ) = 3 by rfl]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, cpC3]
    norm_num; field_simp [hD0]
  have hc2 : D ^ 2 ∣ cpC2 a b c u0 u1 u2 u3 := hdvd_of_rat 2 (cpC2 a b c u0 u1 u2 u3) <| by
    rw [hcp, show (4 - 2 : ℕ) = 2 by rfl]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, cpC2]
    norm_num; field_simp [hD0]
  have hc1 : D ^ 3 ∣ cpC1 a b c u0 u1 u2 u3 := hdvd_of_rat 3 (cpC1 a b c u0 u1 u2 u3) <| by
    rw [hcp, show (4 - 3 : ℕ) = 1 by rfl]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, cpC1]
    norm_num; field_simp [hD0]
  have hc0 : D ^ 4 ∣ cpC0 a b c u0 u1 u2 u3 := hdvd_of_rat 4 (cpC0 a b c u0 u1 u2 u3) <| by
    rw [hcp, show (4 - 4 : ℕ) = 0 by rfl]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, cpC0]
    norm_num; field_simp [hD0]
  exact ⟨by simpa using hc3, hc2, hc1, hc0⟩

/-! ### 3. Ruling out prime `p = 2` for all five Funakura types -/

private lemma not_two_div_I {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (ht : quarticTypeOf (tripleValue a b c) = .I)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))]
    (z0 z1 z2 z3 : ℤ) (hz0 : z0 = 0 ∨ z0 = 1) (hz1 : z1 = 0 ∨ z1 = 1)
    (hz2 : z2 = 0 ∨ z2 = 1) (hz3 : z3 = 0 ∨ z3 = 1)
    (hne : ¬ (z0 = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0))
    (hint : IsIntegral ℤ
      ((1 / 2 : ℚ) • ((z0 : ℚ) • funakuraBasisVec .I a b c 0 +
        (z1 : ℚ) • funakuraBasisVec .I a b c 1 +
        (z2 : ℚ) • funakuraBasisVec .I a b c 2 +
        (z3 : ℚ) • funakuraBasisVec .I a b c 3))) : False := by
  obtain ⟨_, hb0, hc0⟩ := normal_ne_zero hF
  obtain ⟨ha1, hb1, hc1, hac⟩ := typeI_congr hF ht
  have heq : (1 / 2 : ℚ) • ((z0 : ℚ) • funakuraBasisVec .I a b c 0 +
      (z1 : ℚ) • funakuraBasisVec .I a b c 1 +
      (z2 : ℚ) • funakuraBasisVec .I a b c 2 +
      (z3 : ℚ) • funakuraBasisVec .I a b c 3) =
      (((4 * z0 + 2 * z1 + a * b * z3 : ℤ) : ℚ) / (8 : ℤ)) • basisIIVec a b c 0 +
      (((2 * z1 + z3 : ℤ) : ℚ) / (8 : ℤ)) • basisIIVec a b c 1 +
      (((4 * z2 + b * z3 : ℤ) : ℚ) / (8 : ℤ)) • basisIIVec a b c 2 +
      (((z3 : ℤ) : ℚ) / (8 : ℤ)) • basisIIVec a b c 3 := by
    simp only [funakuraBasisVec_eq_sum_smul, changeMatrix_I, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; module
  rw [heq] at hint
  obtain ⟨hc3, hc2, _, hc0'⟩ :=
    dvd_charpolyCoeffs_of_isIntegral hb0 hc0 (by decide : (8 : ℤ) ≠ 0) hint
  rcases hz3 with rfl | rfl
  · rcases hz1 with rfl | rfl
    · rcases hz0 with rfl | rfl
      · rcases hz2 with rfl | rfl
        · exact hne ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨k, hk⟩ := hc0'
          have hodd : (a * b ^ 2 * c ^ 3) % 2 = 1 := by
            rw [Int.mul_emod, Int.mul_emod a, sq, Int.mul_emod b, pow_three, Int.mul_emod c,
              Int.mul_emod c, ha1, hb1, hc1]; decide
          have hrew : cpC0 a b c 0 0 4 0 = -256 * (a * b ^ 2 * c ^ 3) := by simp [cpC0]; ring
          have hk' : cpC0 a b c 0 0 4 0 = 4096 * k := by simpa using hk
          rw [hrew] at hk'; omega
      · simp only [cpC2] at hc2; obtain ⟨k, hk⟩ := hc2; norm_num at hk; omega
    · simp only [cpC2] at hc2
      have hac4 : (a * c) % 4 = 1 := by
        rw [Int.mul_emod]
        have ha' : a % 4 = c % 4 := by omega
        rcases (by omega : c % 4 = 1 ∨ c % 4 = 3) with hc' | hc' <;> (rw [ha', hc']; decide)
      have hac2 : (a * c) % 2 = 1 := by omega
      rcases hz0 with rfl | rfl
      · obtain ⟨k, hk⟩ := hc2
        have hk' : cpC2 a b c 2 2 0 0 = 64 * k := by
          norm_num [cpC2] at hk ⊢; linear_combination hk
        have hrew : cpC2 a b c 2 2 0 0 = 24 - 8 * (a * c) := by simp [cpC2]; ring
        rw [hrew] at hk'; omega
      · obtain ⟨k, hk⟩ := hc2
        have hk' : cpC2 a b c 6 2 0 0 = 64 * k := by
          norm_num [cpC2] at hk ⊢; linear_combination hk
        have hrew : cpC2 a b c 6 2 0 0 = 216 - 8 * (a * c) := by simp [cpC2]; ring
        rw [hrew] at hk'; omega
  · simp only [cpC3] at hc3
    have hab1 : (a * b) % 2 = 1 := by rw [Int.mul_emod, ha1, hb1]; decide
    obtain ⟨k, hk⟩ := hc3; norm_num at hk; omega

private lemma not_two_div_II {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (ht : quarticTypeOf (tripleValue a b c) = .II)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))]
    (z0 z1 z2 z3 : ℤ) (hz0 : z0 = 0 ∨ z0 = 1) (hz1 : z1 = 0 ∨ z1 = 1)
    (hz2 : z2 = 0 ∨ z2 = 1) (hz3 : z3 = 0 ∨ z3 = 1)
    (hne : ¬ (z0 = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0))
    (hint : IsIntegral ℤ
      ((1 / 2 : ℚ) • ((z0 : ℚ) • funakuraBasisVec .II a b c 0 +
        (z1 : ℚ) • funakuraBasisVec .II a b c 1 +
        (z2 : ℚ) • funakuraBasisVec .II a b c 2 +
        (z3 : ℚ) • funakuraBasisVec .II a b c 3))) : False := by
  obtain ⟨_, hb0, hc0⟩ := normal_ne_zero hF
  have heq : (1 / 2 : ℚ) • ((z0 : ℚ) • funakuraBasisVec .II a b c 0 +
      (z1 : ℚ) • funakuraBasisVec .II a b c 1 +
      (z2 : ℚ) • funakuraBasisVec .II a b c 2 +
      (z3 : ℚ) • funakuraBasisVec .II a b c 3) =
      (((z0 : ℤ) : ℚ) / (2 : ℤ)) • basisIIVec a b c 0 +
      (((z1 : ℤ) : ℚ) / (2 : ℤ)) • basisIIVec a b c 1 +
      (((z2 : ℤ) : ℚ) / (2 : ℤ)) • basisIIVec a b c 2 +
      (((z3 : ℤ) : ℚ) / (2 : ℤ)) • basisIIVec a b c 3 := by
    simp only [funakuraBasisVec_eq_sum_smul, changeMatrix_II, Fin.sum_univ_four, Matrix.one_apply]
    push_cast; module
  rw [heq] at hint
  obtain ⟨_, hc2, hc1, hc0'⟩ :=
    dvd_charpolyCoeffs_of_isIntegral hb0 hc0 (by decide : (2 : ℤ) ≠ 0) hint
  rcases typeII_congr hF ht with ⟨ha2, hb1, hc1_mod⟩ | ⟨ha1, hb1, hc1_mod, hac3⟩
  · obtain ⟨a1, rfl⟩ : ∃ a1 : ℤ, a = 2 * a1 := ⟨a / 2, by omega⟩
    have ha1_odd : a1 % 2 = 1 := by omega
    have hac2 : (a1 * c) % 2 = 1 := by rw [Int.mul_emod, ha1_odd, hc1_mod]; decide
    have hz0_zero : z0 = 0 := by
      rcases hz0 with rfl | rfl
      · rfl
      · simp only [cpC2] at hc2
        obtain ⟨k, hk⟩ := hc2
        have hpar : -4 * (2 * a1) * b * c * z2 * z3 - 2 * (2 * a1) * c * z1 ^ 2 + 6 * 1 ^ 2 =
            4 * (-2 * a1 * b * c * z2 * z3 - a1 * c * z1 ^ 2 + 1) + 2 := by ring
        rw [hpar] at hk; omega
    subst hz0_zero
    have hz2_zero : z2 = 0 := by
      rcases hz2 with rfl | rfl
      · rfl
      · have hodd : (a1 * b ^ 2 * c ^ 3) % 2 = 1 := by
          rw [Int.mul_emod, Int.mul_emod a1, sq, Int.mul_emod b, pow_three, Int.mul_emod c,
            Int.mul_emod c, ha1_odd, hb1, hc1_mod]; decide
        have hrew : cpC0 (2 * a1) b c 0 z1 1 z3 =
            4 * (-2 * a1 ^ 3 * b ^ 2 * c * z3 ^ 4 + 2 * a1 ^ 2 * b ^ 2 * c ^ 2 * z3 ^ 2 -
              4 * a1 ^ 2 * b * c ^ 2 * z1 ^ 2 * z3 + a1 ^ 2 * c ^ 2 * z1 ^ 4) -
            2 * (a1 * b ^ 2 * c ^ 3) := by simp only [cpC0]; ring
        have h24 : (16 : ℤ) ∣ 4 * (-2 * a1 ^ 3 * b ^ 2 * c * z3 ^ 4 +
            2 * a1 ^ 2 * b ^ 2 * c ^ 2 * z3 ^ 2 - 4 * a1 ^ 2 * b * c ^ 2 * z1 ^ 2 * z3 +
            a1 ^ 2 * c ^ 2 * z1 ^ 4) - 2 * (a1 * b ^ 2 * c ^ 3) := by
          simpa [hrew] using hc0'
        obtain ⟨k', hk'⟩ := h24
        omega
    subst hz2_zero
    rcases hz1 with rfl | rfl
    · rcases hz3 with rfl | rfl
      · exact hne ⟨rfl, rfl, rfl, rfl⟩
      · have hodd : (a1 ^ 3 * b ^ 2 * c) % 2 = 1 := by
          rw [Int.mul_emod, Int.mul_emod (a1 ^ 3), pow_three, Int.mul_emod a1, Int.mul_emod a1,
            sq, Int.mul_emod b, ha1_odd, hb1, hc1_mod]; decide
        have hrew : cpC0 (2 * a1) b c 0 0 0 1 = -8 * (a1 ^ 3 * b ^ 2 * c) := by simp [cpC0]; ring
        have h16 : (16 : ℤ) ∣ -8 * (a1 ^ 3 * b ^ 2 * c) := by simpa [hrew] using hc0'
        obtain ⟨k', hk'⟩ := h16; omega
    · have hodd : (a1 ^ 2 * c ^ 2) % 2 = 1 := by
        rw [Int.mul_emod, sq, sq, Int.mul_emod a1, Int.mul_emod c, ha1_odd, hc1_mod]; decide
      have hrew : cpC0 (2 * a1) b c 0 1 0 z3 =
          8 * (-a1 ^ 3 * b ^ 2 * c * z3 ^ 4) + 4 * (a1 ^ 2 * c ^ 2) := by simp [cpC0]; ring
      have h16 : (16 : ℤ) ∣ 8 * (-a1 ^ 3 * b ^ 2 * c * z3 ^ 4) + 4 * (a1 ^ 2 * c ^ 2) := by
        simpa [hrew] using hc0'
      obtain ⟨k', hk'⟩ := h16; omega
  · have hac2 : (a * c) % 2 = 1 := by rw [Int.mul_emod, ha1, hc1_mod]; decide
    have hz01 : z0 = z1 := by
      simp only [cpC2] at hc2
      rcases hz0 with rfl | rfl <;> rcases hz1 with rfl | rfl
      · rfl
      · obtain ⟨k, hk⟩ := hc2
        have hpar : -4 * a * b * c * z2 * z3 - 2 * a * c * 1 ^ 2 + 6 * 0 ^ 2 =
            -4 * (a * b * c * z2 * z3) - 2 * (a * c) := by ring
        rw [hpar] at hk; omega
      · obtain ⟨k, hk⟩ := hc2
        have hpar : -4 * a * b * c * z2 * z3 - 2 * a * c * 0 ^ 2 + 6 * 1 ^ 2 =
            -4 * (a * b * c * z2 * z3) + 6 := by ring
        rw [hpar] at hk; omega
      · rfl
    subst hz01
    have hac_sub : (a - c) % 4 = 2 := by
      have h' := hac3; rw [Int.mul_emod] at h'
      rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h1 | h1 <;>
        rcases (by omega : c % 4 = 1 ∨ c % 4 = 3) with h2 | h2 <;>
        rw [h1, h2] at h' <;> omega
    rcases hz0 with rfl | rfl
    · have hfac : cpC0 a b c 0 0 z2 z3 = -(a * b ^ 2 * c) * (a * z3 ^ 2 - c * z2 ^ 2) ^ 2 := by
        simp [cpC0]; ring
      rw [hfac] at hc0'
      have habc_odd : (a * b ^ 2 * c) % 2 = 1 := by
        rw [Int.mul_emod, Int.mul_emod a, sq, Int.mul_emod b, ha1, hb1, hc1_mod]; decide
      rcases hz2 with rfl | rfl <;> rcases hz3 with rfl | rfl
      · exact hne ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨k, hk⟩ := hc0'
        have hodd : (a * b ^ 2 * c * a ^ 2) % 2 = 1 := by
          rw [Int.mul_emod, habc_odd, sq, Int.mul_emod a, ha1]; decide
        have hrew : -(a * b ^ 2 * c) * (a * 1 ^ 2 - c * 0 ^ 2) ^ 2 = -(a * b ^ 2 * c * a ^ 2) := by
          ring
        rw [hrew] at hk; omega
      · obtain ⟨k, hk⟩ := hc0'
        have hodd : (a * b ^ 2 * c * c ^ 2) % 2 = 1 := by
          rw [Int.mul_emod, habc_odd, sq, Int.mul_emod c, hc1_mod]; decide
        have hrew : -(a * b ^ 2 * c) * (a * 0 ^ 2 - c * 1 ^ 2) ^ 2 = -(a * b ^ 2 * c * c ^ 2) := by
          ring
        rw [hrew] at hk; omega
      · obtain ⟨d, hd⟩ : ∃ d : ℤ, a - c = 2 * d := ⟨(a - c) / 2, by omega⟩
        obtain ⟨k, hk⟩ := hc0'
        have hrew : -(a * b ^ 2 * c) * (a * 1 ^ 2 - c * 1 ^ 2) ^ 2 =
            -4 * ((a * b ^ 2 * c) * d ^ 2) := by
          have : a * 1 ^ 2 - c * 1 ^ 2 = 2 * d := by linear_combination hd
          rw [this]; ring
        have hodd : ((a * b ^ 2 * c) * d ^ 2) % 2 = 1 := by
          have hd2 : d ^ 2 % 2 = 1 := by
            have := sq_emod_eight_of_odd (by omega : d % 2 = 1); omega
          rw [Int.mul_emod, habc_odd, hd2]; decide
        rw [hrew] at hk; omega
    · have hz23 : z2 = z3 := by
        simp only [cpC1] at hc1
        have hodd1 : (a ^ 2 * b * c) % 2 = 1 := by
          rw [Int.mul_emod, Int.mul_emod (a ^ 2), sq, Int.mul_emod a, ha1, hb1, hc1_mod]; decide
        have hodd2 : (a * b * c ^ 2) % 2 = 1 := by
          rw [Int.mul_emod, Int.mul_emod a, sq, Int.mul_emod c, ha1, hb1, hc1_mod]; decide
        rcases hz2 with rfl | rfl <;> rcases hz3 with rfl | rfl
        · rfl
        · obtain ⟨k, hk⟩ := hc1
          have hpar : (-4 * a ^ 2 * b * c * 1 * 1 ^ 2 - 4 * a * b * c ^ 2 * 1 * 0 ^ 2 +
              8 * a * b * c * 1 * 0 * 1 + 4 * a * c * 1 * 1 ^ 2 - 4 * 1 ^ 3) =
              -4 * (a ^ 2 * b * c) + 4 * (a * c - 1) := by ring
          rw [hpar] at hk; omega
        · obtain ⟨k, hk⟩ := hc1
          have hpar : (-4 * a ^ 2 * b * c * 1 * 0 ^ 2 - 4 * a * b * c ^ 2 * 1 * 1 ^ 2 +
              8 * a * b * c * 1 * 1 * 0 + 4 * a * c * 1 * 1 ^ 2 - 4 * 1 ^ 3) =
              -4 * (a * b * c ^ 2) + 4 * (a * c - 1) := by ring
          rw [hpar] at hk; omega
        · rfl
      subst hz23
      obtain ⟨t, ht'⟩ : ∃ t : ℤ, 1 - a * c = 2 * t := ⟨(1 - a * c) / 2, by omega⟩
      have ht2 : t ^ 2 % 4 = 1 := by have := sq_emod_eight_of_odd (by omega : t % 2 = 1); omega
      rcases hz2 with rfl | rfl
      · have hrew : cpC0 a b c 1 1 0 0 = (1 - a * c) ^ 2 := by simp [cpC0]; ring
        rw [hrew, ht'] at hc0'; obtain ⟨k, hk⟩ := hc0'
        have : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
        rw [this] at hk; omega
      · have hrew : cpC0 a b c 1 1 1 1 =
            (1 - a * c) ^ 2 - a * b ^ 2 * c * (a - c) ^ 2 + 4 * a * b * c * (a - 1) * (1 - c) := by
          simp [cpC0]; ring
        obtain ⟨d, hd⟩ : ∃ d : ℤ, a - c = 2 * d := ⟨(a - c) / 2, by omega⟩
        have hd2 : d ^ 2 % 4 = 1 := by have := sq_emod_eight_of_odd (by omega : d % 2 = 1); omega
        have hb2 : b ^ 2 % 4 = 1 := by have := sq_emod_eight_of_odd hb1; omega
        have h8_dvd : (8 : ℤ) ∣ (a - 1) * (1 - c) := by
          have h' := hac3; rw [Int.mul_emod] at h'
          rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h1 | h1 <;>
            rcases (by omega : c % 4 = 1 ∨ c % 4 = 3) with h2 | h2
          · rw [h1, h2] at h'; omega
          · exact ⟨((a - 1) / 4) * ((1 - c) / 2), by
              have hA : a - 1 = 4 * ((a - 1) / 4) := by omega
              have hC : 1 - c = 2 * ((1 - c) / 2) := by omega
              linear_combination (1 - c) * hA + 4 * ((a - 1) / 4) * hC⟩
          · exact ⟨((a - 1) / 2) * ((1 - c) / 4), by
              have hA : a - 1 = 2 * ((a - 1) / 2) := by omega
              have hC : 1 - c = 4 * ((1 - c) / 4) := by omega
              linear_combination (1 - c) * hA + 2 * ((a - 1) / 2) * hC⟩
          · rw [h1, h2] at h'; omega
        obtain ⟨m8, hm8⟩ := h8_dvd
        obtain ⟨k, hk⟩ := hc0'
        rw [hrew, ht', hd] at hk
        have hterm : (a * b ^ 2 * c * d ^ 2) % 4 = 3 := by
          have : a * b ^ 2 * c * d ^ 2 = (a * c) * b ^ 2 * d ^ 2 := by ring
          rw [this, Int.mul_emod, Int.mul_emod (a * c), hac3, hb2, hd2]; decide
        have hsum : (2 * t) ^ 2 - a * b ^ 2 * c * (2 * d) ^ 2 +
            4 * a * b * c * (a - 1) * (1 - c) =
            4 * t ^ 2 - 4 * (a * b ^ 2 * c * d ^ 2) + 32 * (a * b * c * m8) := by
          linear_combination 4 * a * b * c * hm8
        rw [hsum] at hk; omega

private lemma typeIII_mod32_helper {a c u0 u2 : ℤ} (hc : c % 2 = 1) (hu0 : u0 % 2 = 1)
    (hu2 : u2 % 2 = 1) (hac : (a * c) % 8 = 5) :
    ¬ (32 : ℤ) ∣ (4 * u0 ^ 3 * u2 - (3 * u0 ^ 2 - a * c) * (a + c * u2 ^ 2)) := by
  have ha1 : a % 2 = 1 := odd_a_of_odd_mul (show (a * c) % 2 = 1 by omega)
  have ha_sub : (a - c) % 8 = 4 := by
    have h' := hac; rw [Int.mul_emod] at h'
    rcases (by omega : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7) with h1 | h1 | h1 | h1 <;>
      rcases (by omega : c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7) with h2 | h2 | h2 | h2 <;>
      rw [h1, h2] at h' <;> omega
  obtain ⟨d, hd⟩ : ∃ d : ℤ, a = c + 4 * d := ⟨(a - c) / 4, by omega⟩
  have hd1 : d % 2 = 1 := by omega
  obtain ⟨k0, hk0⟩ := eight_dvd_sq_sub_one hu0
  obtain ⟨k2, hk2⟩ := eight_dvd_sq_sub_one hu2
  obtain ⟨kc, hkc⟩ := eight_dvd_sq_sub_one hc
  have hfac : 4 * u0 ^ 3 * u2 - (3 * u0 ^ 2 - a * c) * (a + c * u2 ^ 2) =
      4 * (u0 ^ 3 * u2 - (1 + 12 * k0 - 4 * kc - 2 * c * d) * (c + 4 * c * k2 + 2 * d)) := by
    rw [hd]
    have h1 : 3 * u0 ^ 2 - (c + 4 * d) * c = 2 * (1 + 12 * k0 - 4 * kc - 2 * c * d) := by
      linear_combination 3 * hk0 - hkc
    have h2 : (c + 4 * d) + c * u2 ^ 2 = 2 * (c + 4 * c * k2 + 2 * d) := by
      linear_combination c * hk2
    rw [h1, h2]; ring
  intro ⟨q, hq⟩
  rw [hfac] at hq
  have h8 : (8 : ℤ) ∣ u0 ^ 3 * u2 -
      (1 + 12 * k0 - 4 * kc - 2 * c * d) * (c + 4 * c * k2 + 2 * d) :=
    ⟨q, mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) (by linear_combination hq)⟩
  have h8_red : (u0 ^ 3 * u2 - (c + 4 * k0 + 4 * k2 - 4 * kc + 4)) % 8 = 0 := by
    have hmod_d : (4 * c * d ^ 2) % 8 = 4 := by
      have hcd : (c * d ^ 2) % 2 = 1 := by
        rw [Int.mul_emod, hc]; have := sq_emod_eight_of_odd hd1; omega
      obtain ⟨r, hr⟩ : ∃ r : ℤ, c * d ^ 2 = 2 * r + 1 := ⟨(c * d ^ 2 - 1) / 2, by omega⟩
      have : 4 * c * d ^ 2 = 8 * r + 4 := by linear_combination 4 * hr
      omega
    have hmod_c : (2 * d - 2 * c ^ 2 * d) % 8 = 0 := by
      have : 2 * d - 2 * c ^ 2 * d = -16 * (d * kc) := by linear_combination -2 * d * hkc
      omega
    obtain ⟨t3, ht3⟩ : ∃ t : ℤ, 3 * c - 1 = 2 * t := ⟨(3 * c - 1) / 2, by omega⟩
    obtain ⟨tc1, htc1⟩ : ∃ t : ℤ, c - 1 = 2 * t := ⟨(c - 1) / 2, by omega⟩
    have hexp : (1 + 12 * k0 - 4 * kc - 2 * c * d) * (c + 4 * c * k2 + 2 * d) -
        (c + 4 * k0 + 4 * k2 - 4 * kc + 4) =
        8 * (k0 * t3 + k2 * tc1 - kc * tc1 + 6 * k0 * c * k2 + 3 * k0 * d -
          2 * kc * c * k2 - kc * d - c ^ 2 * d * k2) +
        (2 * d - 2 * c ^ 2 * d) - (4 * c * d ^ 2 + 4) := by
      linear_combination 4 * k0 * ht3 + 4 * (k2 - kc) * htc1
    obtain ⟨m, hm⟩ := h8; omega
  have hk_par : ∀ x k : ℤ, x ^ 2 - 1 = 8 * k →
      (x % 8 = 1 ∨ x % 8 = 7 → k % 2 = 0) ∧ (x % 8 = 3 ∨ x % 8 = 5 → k % 2 = 1) := by
    intro x k hx
    have hdiv : x = 8 * (x / 8) + x % 8 := (Int.mul_ediv_add_emod x 8).symm
    have hsq : x ^ 2 - 1 = 64 * (x / 8) ^ 2 + 16 * (x / 8) * (x % 8) + ((x % 8) ^ 2 - 1) := by
      linear_combination (x + 8 * (x / 8) + x % 8) * hdiv
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rcases h with h | h <;> (rw [h] at hsq; omega)
  have hu0_pow : u0 ^ 3 % 8 = u0 % 8 := by
    have : u0 ^ 3 - u0 = 8 * (u0 * k0) := by linear_combination u0 * hk0
    omega
  have hprod : (u0 ^ 3 * u2) % 8 = ((u0 % 8) * (u2 % 8)) % 8 := by
    rw [Int.mul_emod, hu0_pow, ← Int.mul_emod]
  have hpk0 := hk_par u0 k0 hk0; have hpk2 := hk_par u2 k2 hk2; have hpkc := hk_par c kc hkc
  have hmod_eq :
      ((u0 % 8) * (u2 % 8) - (c % 8 + 4 * (k0 % 2) + 4 * (k2 % 2) - 4 * (kc % 2) + 4)) % 8 = 0 := by
    omega
  have hk0_cases : (u0 % 8 = 1 ∨ u0 % 8 = 7) ∧ k0 % 2 = 0 ∨
      (u0 % 8 = 3 ∨ u0 % 8 = 5) ∧ k0 % 2 = 1 := by
    rcases (by omega : u0 % 8 = 1 ∨ u0 % 8 = 3 ∨ u0 % 8 = 5 ∨ u0 % 8 = 7) with h | h | h | h
    · exact Or.inl ⟨Or.inl h, hpk0.1 (Or.inl h)⟩
    · exact Or.inr ⟨Or.inl h, hpk0.2 (Or.inl h)⟩
    · exact Or.inr ⟨Or.inr h, hpk0.2 (Or.inr h)⟩
    · exact Or.inl ⟨Or.inr h, hpk0.1 (Or.inr h)⟩
  have hk2_cases : (u2 % 8 = 1 ∨ u2 % 8 = 7) ∧ k2 % 2 = 0 ∨
      (u2 % 8 = 3 ∨ u2 % 8 = 5) ∧ k2 % 2 = 1 := by
    rcases (by omega : u2 % 8 = 1 ∨ u2 % 8 = 3 ∨ u2 % 8 = 5 ∨ u2 % 8 = 7) with h | h | h | h
    · exact Or.inl ⟨Or.inl h, hpk2.1 (Or.inl h)⟩
    · exact Or.inr ⟨Or.inl h, hpk2.2 (Or.inl h)⟩
    · exact Or.inr ⟨Or.inr h, hpk2.2 (Or.inr h)⟩
    · exact Or.inl ⟨Or.inr h, hpk2.1 (Or.inr h)⟩
  have hkc_cases : (c % 8 = 1 ∨ c % 8 = 7) ∧ kc % 2 = 0 ∨
      (c % 8 = 3 ∨ c % 8 = 5) ∧ kc % 2 = 1 := by
    rcases (by omega : c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7) with h | h | h | h
    · exact Or.inl ⟨Or.inl h, hpkc.1 (Or.inl h)⟩
    · exact Or.inr ⟨Or.inl h, hpkc.2 (Or.inl h)⟩
    · exact Or.inr ⟨Or.inr h, hpkc.2 (Or.inr h)⟩
    · exact Or.inl ⟨Or.inr h, hpkc.1 (Or.inr h)⟩
  rcases hk0_cases with ⟨h0 | h0, hk0'⟩ | ⟨h0 | h0, hk0'⟩ <;>
    rcases hk2_cases with ⟨h2 | h2, hk2'⟩ | ⟨h2 | h2, hk2'⟩ <;>
    rcases hkc_cases with ⟨hc' | hc', hkc'⟩ | ⟨hc' | hc', hkc'⟩ <;>
    (rw [h0, h2, hc', hk0', hk2', hkc'] at hmod_eq; omega)

private lemma not_two_div_III {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (ht : quarticTypeOf (tripleValue a b c) = .III)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))]
    (z0 z1 z2 z3 : ℤ) (hz0 : z0 = 0 ∨ z0 = 1) (hz1 : z1 = 0 ∨ z1 = 1)
    (hz2 : z2 = 0 ∨ z2 = 1) (hz3 : z3 = 0 ∨ z3 = 1)
    (hne : ¬ (z0 = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0))
    (hint : IsIntegral ℤ
      ((1 / 2 : ℚ) • ((z0 : ℚ) • funakuraBasisVec .III a b c 0 +
        (z1 : ℚ) • funakuraBasisVec .III a b c 1 +
        (z2 : ℚ) • funakuraBasisVec .III a b c 2 +
        (z3 : ℚ) • funakuraBasisVec .III a b c 3))) : False := by
  obtain ⟨_, hb0, hc0⟩ := normal_ne_zero hF
  obtain ⟨ha1, hc1_mod, hac4, hac_eq, hb_cases⟩ := typeIII_congr hF ht
  have hac2 : (a * c) % 2 = 1 := by rw [Int.mul_emod, ha1, hc1_mod]; decide
  have heq : (1 / 2 : ℚ) • ((z0 : ℚ) • funakuraBasisVec .III a b c 0 +
      (z1 : ℚ) • funakuraBasisVec .III a b c 1 +
      (z2 : ℚ) • funakuraBasisVec .III a b c 2 +
      (z3 : ℚ) • funakuraBasisVec .III a b c 3) =
      (((2 * z0 + z1 : ℤ) : ℚ) / (4 : ℤ)) • basisIIVec a b c 0 +
      (((z1 : ℤ) : ℚ) / (4 : ℤ)) • basisIIVec a b c 1 +
      (((2 * z2 + z3 : ℤ) : ℚ) / (4 : ℤ)) • basisIIVec a b c 2 +
      (((z3 : ℤ) : ℚ) / (4 : ℤ)) • basisIIVec a b c 3 := by
    simp only [funakuraBasisVec_eq_sum_smul, changeMatrix_III, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; module
  rw [heq] at hint
  obtain ⟨_, hc2, hc1, hc0'⟩ :=
    dvd_charpolyCoeffs_of_isIntegral hb0 hc0 (by decide : (4 : ℤ) ≠ 0) hint
  rcases hz1 with rfl | rfl
  · rcases hz3 with rfl | rfl
    · rcases hz0 with rfl | rfl
      · rcases hz2 with rfl | rfl
        · exact hne ⟨rfl, rfl, rfl, rfl⟩
        · have hrew : cpC0 a b c 0 0 2 0 = -16 * tripleValue a b c := by
            simp [cpC0, tripleValue_def]; ring
          have hm3 := (quarticTypeOf_eq_iff_of_not_eight_dvd
            (not_eight_dvd_of_isFunakuraNormal hF)).2.2.1.mp ht
          obtain ⟨k, hk⟩ := hc0'
          have hk' : cpC0 a b c 0 0 2 0 = 256 * k := by simpa using hk
          rw [hrew] at hk'; omega
      · simp only [cpC2] at hc2; obtain ⟨k, hk⟩ := hc2; norm_num at hk; omega
    · rcases hb_cases with hb2 | ⟨hb1, _⟩
      · obtain ⟨b1, rfl⟩ : ∃ b1 : ℤ, b = 2 * b1 := ⟨b / 2, by omega⟩
        have hb1 : b1 % 2 = 1 := by omega
        rcases hz0 with rfl | rfl
        · have hrew : cpC2 a (2 * b1) c 0 0 (2 * z2 + 1) 1 =
              -8 * (a * b1 * c * (2 * z2 + 1)) := by simp [cpC2]; ring
          obtain ⟨k, hk⟩ := hc2
          have hk' : cpC2 a (2 * b1) c 0 0 (2 * z2 + 1) 1 = 16 * k := by simpa using hk
          have hodd : (a * b1 * c * (2 * z2 + 1)) % 2 = 1 := by
            rw [Int.mul_emod, Int.mul_emod (a * b1), Int.mul_emod a, ha1, hb1, hc1_mod]
            rcases hz2 with rfl | rfl <;> decide
          rw [hrew] at hk'; omega
        · set u2 : ℤ := 2 * z2 + 1
          have hrew : cpC0 a (2 * b1) c 2 0 u2 1 =
              -4 * (a * c * b1 ^ 2 * (a - c * u2 ^ 2) ^ 2 + 8 * a * b1 * c * u2 - 4) := by
            simp [cpC0]; ring
          obtain ⟨ku2, hku2⟩ := eight_dvd_sq_sub_one (by omega : u2 % 2 = 1)
          have h4_sub : (4 : ℤ) ∣ a - c * u2 ^ 2 := by
            have : a - c * u2 ^ 2 = (a - c) - 8 * (c * ku2) := by linear_combination -c * hku2
            omega
          obtain ⟨w, hw⟩ := h4_sub; obtain ⟨k, hk⟩ := hc0'
          have hk' : cpC0 a (2 * b1) c 2 0 u2 1 = 256 * k := by simpa [u2] using hk
          rw [hrew, hw] at hk'
          have h1 : -4 * (a * c * b1 ^ 2 * (4 * w) ^ 2 + 8 * a * b1 * c * u2 - 4) =
              -32 * (2 * a * c * b1 ^ 2 * w ^ 2 + a * b1 * c * u2) + 16 := by ring
          rw [h1] at hk'; omega
      · simp only [cpC2] at hc2; obtain ⟨k, hk⟩ := hc2
        have hodd : (a * b * c * (2 * z2 + 1)) % 2 = 1 := by
          rw [Int.mul_emod, Int.mul_emod (a * b), Int.mul_emod a, ha1, hb1, hc1_mod]
          rcases hz2 with rfl | rfl <;> decide
        rcases hz0 with rfl | rfl
        · have hrew : (-4 * a * b * c * (2 * z2 + 1) * 1 - 2 * a * c * 0 ^ 2 +
              6 * (2 * 0 + 0) ^ 2) = -4 * (a * b * c * (2 * z2 + 1)) := by ring
          rw [hrew] at hk; omega
        · have hrew : (-4 * a * b * c * (2 * z2 + 1) * 1 - 2 * a * c * 0 ^ 2 +
              6 * (2 * 1 + 0) ^ 2) = -4 * (a * b * c * (2 * z2 + 1)) + 24 := by ring
          rw [hrew] at hk; omega
  · rcases hz3 with rfl | rfl
    · simp only [cpC2] at hc2; obtain ⟨k, hk⟩ := hc2
      rcases hz0 with rfl | rfl
      · have hrew : (-4 * a * b * c * (2 * z2 + 0) * 0 - 2 * a * c * 1 ^ 2 +
            6 * (2 * 0 + 1) ^ 2) = -2 * (a * c - 3) := by ring
        rw [hrew] at hk; omega
      · have hrew : (-4 * a * b * c * (2 * z2 + 0) * 0 - 2 * a * c * 1 ^ 2 +
            6 * (2 * 1 + 1) ^ 2) = -2 * (a * c - 27) := by ring
        rw [hrew] at hk; omega
    · rcases hb_cases with hb2 | ⟨hb1, hac8⟩
      · simp only [cpC2] at hc2
        obtain ⟨b1, rfl⟩ : ∃ b1 : ℤ, b = 2 * b1 := ⟨b / 2, by omega⟩
        obtain ⟨k, hk⟩ := hc2
        rcases hz0 with rfl | rfl
        · have hrew : (-4 * a * (2 * b1) * c * (2 * z2 + 1) * 1 - 2 * a * c * 1 ^ 2 +
              6 * (2 * 0 + 1) ^ 2) =
              -8 * (a * b1 * c * (2 * z2 + 1)) - 2 * (a * c) + 6 := by ring
          rw [hrew] at hk; omega
        · have hrew : (-4 * a * (2 * b1) * c * (2 * z2 + 1) * 1 - 2 * a * c * 1 ^ 2 +
              6 * (2 * 1 + 1) ^ 2) =
              -8 * (a * b1 * c * (2 * z2 + 1)) - 2 * (a * c) + 54 := by ring
          rw [hrew] at hk; omega
      · set u0 : ℤ := 2 * z0 + 1; set u2 : ℤ := 2 * z2 + 1
        have hu0 : u0 % 2 = 1 := by omega
        have hu2 : u2 % 2 = 1 := by omega
        have hid : 2 * u2 * cpC1 a b c u0 1 u2 1 =
            2 * cpC2 a b c u0 1 u2 1 * (a + c * u2 ^ 2 - 2 * u0 * u2) +
            4 * (4 * u0 ^ 3 * u2 - (3 * u0 ^ 2 - a * c) * (a + c * u2 ^ 2)) := by
          simp [cpC1, cpC2]; ring
        have h4_fac : (4 : ℤ) ∣ a + c * u2 ^ 2 - 2 * u0 * u2 := by
          obtain ⟨ku2, hku2⟩ := eight_dvd_sq_sub_one hu2
          have h1 : a + c * u2 ^ 2 - 2 * u0 * u2 =
              (a - c) + 2 * (c - u0 * u2) + 8 * (c * ku2) := by linear_combination c * hku2
          have h2 : (c - u0 * u2) % 2 = 0 := by
            rw [Int.sub_emod, Int.mul_emod, hc1_mod, hu0, hu2]; decide
          omega
        obtain ⟨k1, hk1⟩ := hc1; obtain ⟨k2, hk2⟩ := hc2; obtain ⟨k3, hk3⟩ := h4_fac
        apply typeIII_mod32_helper hc1_mod hu0 hu2 hac8
        refine ⟨u2 * k1 - k2 * k3, ?_⟩
        have hsum : 4 * (4 * u0 ^ 3 * u2 - (3 * u0 ^ 2 - a * c) * (a + c * u2 ^ 2)) =
            4 * (32 * (u2 * k1 - k2 * k3)) := by
          linear_combination -hid + 2 * u2 * hk1 -
            2 * (a + c * u2 ^ 2 - 2 * u0 * u2) * hk2 - 2 * (16 * k2) * hk3
        omega

private lemma not_two_div_IV {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (ht : quarticTypeOf (tripleValue a b c) = .IV)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))]
    (z0 z1 z2 z3 : ℤ) (hz0 : z0 = 0 ∨ z0 = 1) (hz1 : z1 = 0 ∨ z1 = 1)
    (hz2 : z2 = 0 ∨ z2 = 1) (hz3 : z3 = 0 ∨ z3 = 1)
    (hne : ¬ (z0 = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0))
    (hint : IsIntegral ℤ
      ((1 / 2 : ℚ) • ((z0 : ℚ) • funakuraBasisVec .IV a b c 0 +
        (z1 : ℚ) • funakuraBasisVec .IV a b c 1 +
        (z2 : ℚ) • funakuraBasisVec .IV a b c 2 +
        (z3 : ℚ) • funakuraBasisVec .IV a b c 3))) : False := by
  obtain ⟨_, hb0, hc0⟩ := normal_ne_zero hF
  obtain ⟨ha1, hb2, hc1_mod, hac8, hac_add⟩ := typeIV_congr hF ht
  obtain ⟨b1, hb1_eq⟩ : ∃ b1 : ℤ, b = 2 * b1 := ⟨b / 2, by omega⟩
  have hb1 : b1 % 2 = 1 := by omega
  have heq : (1 / 2 : ℚ) • ((z0 : ℚ) • funakuraBasisVec .IV a b c 0 +
      (z1 : ℚ) • funakuraBasisVec .IV a b c 1 +
      (z2 : ℚ) • funakuraBasisVec .IV a b c 2 +
      (z3 : ℚ) • funakuraBasisVec .IV a b c 3) =
      (((2 * z0 + z2 : ℤ) : ℚ) / (4 : ℤ)) • basisIIVec a b c 0 +
      (((2 * z1 + z2 : ℤ) : ℚ) / (4 : ℤ)) • basisIIVec a b c 1 +
      (((z2 + z3 : ℤ) : ℚ) / (4 : ℤ)) • basisIIVec a b c 2 +
      (((z3 : ℤ) : ℚ) / (4 : ℤ)) • basisIIVec a b c 3 := by
    simp only [funakuraBasisVec_eq_sum_smul, changeMatrix_IV, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; module
  rw [heq] at hint
  obtain ⟨_, hc2, _, hc0'⟩ :=
    dvd_charpolyCoeffs_of_isIntegral hb0 hc0 (by decide : (4 : ℤ) ≠ 0) hint
  rcases hz2 with rfl | rfl
  · rcases hz3 with rfl | rfl
    · rcases hz0 with rfl | rfl <;> rcases hz1 with rfl | rfl
      · exact hne ⟨rfl, rfl, rfl, rfl⟩
      · simp only [cpC2] at hc2; obtain ⟨k, hk⟩ := hc2
        have hrew : (-4 * a * b * c * (0 + 0) * 0 - 2 * a * c * (2 * 1 + 0) ^ 2 +
            6 * (2 * 0 + 0) ^ 2) = -8 * (a * c) := by ring
        rw [hrew] at hk; omega
      · simp only [cpC2] at hc2; obtain ⟨k, hk⟩ := hc2; norm_num at hk; omega
      · have hrew : cpC0 a b c 2 2 0 0 = 16 * (1 - a * c) ^ 2 := by simp [cpC0]; ring
        have hc0'' : (256 : ℤ) ∣ 16 * (1 - a * c) ^ 2 := by simpa [hrew] using hc0'
        obtain ⟨t, ht'⟩ : ∃ t : ℤ, 1 - a * c = 2 * t := ⟨(1 - a * c) / 2, by omega⟩
        have ht2 : t ^ 2 % 4 = 1 := by have := sq_emod_eight_of_odd (by omega : t % 2 = 1); omega
        obtain ⟨k, hk⟩ := hc0''; rw [ht'] at hk
        have : 16 * (2 * t) ^ 2 = 64 * t ^ 2 := by ring
        rw [this] at hk; omega
    · obtain ⟨s, hs⟩ : ∃ s : ℤ, a + c = 4 * s := ⟨(a + c) / 4, by omega⟩
      have hs2 : s ^ 2 % 8 = 1 := sq_emod_eight_of_odd (by omega : s % 2 = 1)
      have hb1_sq : b1 ^ 2 % 8 = 1 := sq_emod_eight_of_odd hb1
      have hprod3 : ((a * c) * b1 ^ 2 * s ^ 2) % 4 = 3 := by
        have hac4 : (a * c) % 4 = 3 := by omega
        have hb14 : b1 ^ 2 % 4 = 1 := by omega
        have hs4 : s ^ 2 % 4 = 1 := by omega
        rw [Int.mul_emod, Int.mul_emod (a * c), hac4, hb14, hs4]; decide
      have hodd_abc : (a * b1 * c) % 2 = 1 := by
        rw [Int.mul_emod, Int.mul_emod a, ha1, hb1, hc1_mod]; decide
      rcases hz0 with rfl | rfl <;> rcases hz1 with rfl | rfl
      · have hrew : cpC2 a (2 * b1) c 0 0 1 1 = -8 * (a * b1 * c) := by simp [cpC2]; ring
        rw [hb1_eq] at hc2; obtain ⟨k, hk⟩ := hc2
        have hk' : cpC2 a (2 * b1) c 0 0 1 1 = 16 * k := by simpa using hk
        rw [hrew] at hk'; omega
      · have hrew : cpC0 a b c 0 2 1 1 =
            16 * (a * c) ^ 2 * (b1 - 1) ^ 2 - 64 * (a * c) * b1 ^ 2 * s ^ 2 := by
          simp only [cpC0]; rw [hb1_eq]
          have : (a - c) ^ 2 = 16 * s ^ 2 - 4 * a * c := by linear_combination (a + c + 4 * s) * hs
          linear_combination -(4 * a * c * b1 ^ 2) * this
        have hc0'' : (256 : ℤ) ∣ 16 * (a * c) ^ 2 * (b1 - 1) ^ 2 -
            64 * (a * c) * b1 ^ 2 * s ^ 2 := by simpa [hrew] using hc0'
        have hac_sq : ((a * c) ^ 2) % 8 = 1 := sq_emod_eight_of_odd (by omega)
        obtain ⟨k, hk⟩ := hc0''
        rcases (by omega : b1 % 4 = 1 ∨ b1 % 4 = 3) with h1 | h3
        · obtain ⟨j, hj⟩ : ∃ j : ℤ, b1 - 1 = 4 * j := ⟨(b1 - 1) / 4, by omega⟩
          rw [hj] at hk
          have : 16 * (a * c) ^ 2 * (4 * j) ^ 2 - 64 * (a * c) * b1 ^ 2 * s ^ 2 =
              256 * ((a * c) ^ 2 * j ^ 2) - 64 * ((a * c) * b1 ^ 2 * s ^ 2) := by ring
          rw [this] at hk; omega
        · obtain ⟨j, hj⟩ : ∃ j : ℤ, b1 - 1 = 2 * j := ⟨(b1 - 1) / 2, by omega⟩
          have hj2 : j ^ 2 % 4 = 1 := by have := sq_emod_eight_of_odd (by omega : j % 2 = 1); omega
          have hterm1 : ((a * c) ^ 2 * j ^ 2) % 4 = 1 := by
            rw [Int.mul_emod, show (a * c) ^ 2 % 4 = 1 by omega, hj2]; decide
          rw [hj] at hk
          have : 16 * (a * c) ^ 2 * (2 * j) ^ 2 - 64 * (a * c) * b1 ^ 2 * s ^ 2 =
              64 * ((a * c) ^ 2 * j ^ 2) - 64 * ((a * c) * b1 ^ 2 * s ^ 2) := by ring
          rw [this] at hk; omega
      · have hrew : cpC0 a b c 2 0 1 1 =
            16 * (a * c * b1 - 1) ^ 2 - 64 * (a * c) * b1 ^ 2 * s ^ 2 := by
          simp only [cpC0]; rw [hb1_eq]
          have : (a - c) ^ 2 = 16 * s ^ 2 - 4 * a * c := by linear_combination (a + c + 4 * s) * hs
          linear_combination -(4 * a * c * b1 ^ 2) * this
        have hc0'' : (256 : ℤ) ∣ 16 * (a * c * b1 - 1) ^ 2 -
            64 * (a * c) * b1 ^ 2 * s ^ 2 := by simpa [hrew] using hc0'
        have habc_odd : (a * c * b1) % 2 = 1 := by rw [Int.mul_emod, hb1]; omega
        obtain ⟨k, hk⟩ := hc0''
        rcases (by omega : (a * c * b1) % 4 = 1 ∨ (a * c * b1) % 4 = 3) with h1 | h3
        · obtain ⟨j, hj⟩ : ∃ j : ℤ, a * c * b1 - 1 = 4 * j := ⟨(a * c * b1 - 1) / 4, by omega⟩
          rw [hj] at hk
          have : 16 * (4 * j) ^ 2 - 64 * (a * c) * b1 ^ 2 * s ^ 2 =
              256 * j ^ 2 - 64 * ((a * c) * b1 ^ 2 * s ^ 2) := by ring
          rw [this] at hk; omega
        · obtain ⟨j, hj⟩ : ∃ j : ℤ, a * c * b1 - 1 = 2 * j := ⟨(a * c * b1 - 1) / 2, by omega⟩
          have hj2 : j ^ 2 % 4 = 1 := by have := sq_emod_eight_of_odd (by omega : j % 2 = 1); omega
          rw [hj] at hk
          have : 16 * (2 * j) ^ 2 - 64 * (a * c) * b1 ^ 2 * s ^ 2 =
              64 * j ^ 2 - 64 * ((a * c) * b1 ^ 2 * s ^ 2) := by ring
          rw [this] at hk; omega
      · have hrew : cpC2 a (2 * b1) c 2 2 1 1 = -8 * (a * b1 * c + a * c - 3) := by
          simp [cpC2]; ring
        rw [hb1_eq] at hc2; obtain ⟨k, hk⟩ := hc2
        have hk' : cpC2 a (2 * b1) c 2 2 1 1 = 16 * k := by simpa using hk
        rw [hrew] at hk'; omega
  · set u0 : ℤ := 2 * z0 + 1; set u1 : ℤ := 2 * z1 + 1
    have hu0 : u0 % 2 = 1 := by omega
    have hu1 : u1 % 2 = 1 := by omega
    have hP_mod8 : (u0 ^ 2 + a * c * u1 ^ 2 - 2 * a * b * c * (1 + z3) * z3) % 8 = 4 := by
      have hu0_sq : u0 ^ 2 % 8 = 1 := sq_emod_eight_of_odd hu0
      have hmid : (a * c * u1 ^ 2) % 8 = 3 := by
        rw [Int.mul_emod, hac8, sq_emod_eight_of_odd hu1]; decide
      have h2abc : (2 * a * b * c * (1 + z3) * z3) % 8 = 0 := by
        rw [hb1_eq]
        rcases hz3 with rfl | rfl
        · simp
        · have : (2 * a * (2 * b1) * c * (1 + 1) * 1) = 8 * (a * b1 * c) := by ring
          rw [this]; omega
      omega
    obtain ⟨A, hA⟩ : ∃ A : ℤ, u0 ^ 2 + a * c * u1 ^ 2 - 2 * a * b * c * (1 + z3) * z3 = 4 * A :=
      ⟨(u0 ^ 2 + a * c * u1 ^ 2 - 2 * a * b * c * (1 + z3) * z3) / 4, by omega⟩
    have hA2 : A ^ 2 % 4 = 1 := by have := sq_emod_eight_of_odd (by omega : A % 2 = 1); omega
    have hQ_dvd4 : (4 : ℤ) ∣ 2 * u0 * u1 - b * c * (1 + z3) ^ 2 - a * b * z3 ^ 2 := by
      rw [hb1_eq]
      have h1 : 2 * u0 * u1 - 2 * b1 * c * (1 + z3) ^ 2 - a * (2 * b1) * z3 ^ 2 =
          2 * (u0 * u1 - b1 * (c * (1 + z3) ^ 2 + a * z3 ^ 2)) := by ring
      rw [h1]
      have hpar : (u0 * u1 - b1 * (c * (1 + z3) ^ 2 + a * z3 ^ 2)) % 2 = 0 := by
        rw [Int.sub_emod, Int.mul_emod u0, Int.mul_emod b1, hu0, hu1, hb1]
        rcases hz3 with rfl | rfl <;> omega
      exact Int.mul_dvd_mul_left 2 (Int.dvd_of_emod_eq_zero hpar)
    obtain ⟨B, hB⟩ := hQ_dvd4
    rw [cpC0_eq_sub_sq, hA, hB] at hc0'
    obtain ⟨k, hk⟩ := hc0'
    have hrew : (4 * A) ^ 2 - a * c * (4 * B) ^ 2 = 16 * (A ^ 2 - a * c * B ^ 2) := by ring
    rw [hrew] at hk
    have hB2 : B ^ 2 % 4 = 0 ∨ B ^ 2 % 4 = 1 := by
      rcases Int.emod_two_eq_zero_or_one B with h0 | h1
      · left; obtain ⟨t, ht'⟩ : ∃ t : ℤ, B = 2 * t := ⟨B / 2, by omega⟩
        rw [ht']; have : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
        omega
      · right; have := sq_emod_eight_of_odd h1; omega
    have hprod : (a * c * B ^ 2) % 4 = 0 ∨ (a * c * B ^ 2) % 4 = 3 := by
      rw [Int.mul_emod]; rcases hB2 with h | h <;> (rw [h]; omega)
    omega

private lemma not_two_div_V {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (ht : quarticTypeOf (tripleValue a b c) = .V)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))]
    (z0 z1 z2 z3 : ℤ) (hz0 : z0 = 0 ∨ z0 = 1) (hz1 : z1 = 0 ∨ z1 = 1)
    (hz2 : z2 = 0 ∨ z2 = 1) (hz3 : z3 = 0 ∨ z3 = 1)
    (hne : ¬ (z0 = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0))
    (hint : IsIntegral ℤ
      ((1 / 2 : ℚ) • ((z0 : ℚ) • funakuraBasisVec .V a b c 0 +
        (z1 : ℚ) • funakuraBasisVec .V a b c 1 +
        (z2 : ℚ) • funakuraBasisVec .V a b c 2 +
        (z3 : ℚ) • funakuraBasisVec .V a b c 3))) : False := by
  obtain ⟨_, hb0, hc0⟩ := normal_ne_zero hF
  obtain ⟨ha1, hb2, hc1_mod, hac8, _⟩ := typeV_congr hF ht
  obtain ⟨b1, hb1_eq⟩ : ∃ b1 : ℤ, b = 2 * b1 := ⟨b / 2, by omega⟩
  have hb1 : b1 % 2 = 1 := by omega
  have heq : (1 / 2 : ℚ) • ((z0 : ℚ) • funakuraBasisVec .V a b c 0 +
      (z1 : ℚ) • funakuraBasisVec .V a b c 1 +
      (z2 : ℚ) • funakuraBasisVec .V a b c 2 +
      (z3 : ℚ) • funakuraBasisVec .V a b c 3) =
      (((4 * z0 + 2 * z2 : ℤ) : ℚ) / (8 : ℤ)) • basisIIVec a b c 0 +
      (((4 * z1 + 2 * z2 + 2 * z3 : ℤ) : ℚ) / (8 : ℤ)) • basisIIVec a b c 1 +
      (((2 * z2 + b1 * z3 : ℤ) : ℚ) / (8 : ℤ)) • basisIIVec a b c 2 +
      (((z3 : ℤ) : ℚ) / (8 : ℤ)) • basisIIVec a b c 3 := by
    simp only [funakuraBasisVec_eq_sum_smul, changeMatrix_V, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hb1_eq]
    push_cast; module
  rw [heq] at hint
  obtain ⟨_, hc2, _, hc0'⟩ :=
    dvd_charpolyCoeffs_of_isIntegral hb0 hc0 (by decide : (8 : ℤ) ≠ 0) hint
  have hac4 : (a * c) % 4 = 3 := by omega
  rcases hz3 with rfl | rfl
  · rcases hz2 with rfl | rfl
    · rcases hz0 with rfl | rfl <;> rcases hz1 with rfl | rfl
      · exact hne ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨k, hk⟩ := hc2
        have hrew : cpC2 a b c 0 4 0 0 = -32 * (a * c) := by simp [cpC2]; ring
        have hk' : cpC2 a b c 0 4 0 0 = 64 * k := by simpa using hk
        rw [hrew] at hk'; omega
      · obtain ⟨k, hk⟩ := hc2
        have hrew : cpC2 a b c 4 0 0 0 = 96 := by simp [cpC2]
        have hk' : cpC2 a b c 4 0 0 0 = 64 * k := by simpa using hk
        rw [hrew] at hk'; omega
      · have hrew : cpC0 a b c 4 4 0 0 = 256 * (1 - a * c) ^ 2 := by simp [cpC0]; ring
        have hc0'' : (4096 : ℤ) ∣ 256 * (1 - a * c) ^ 2 := by simpa [hrew] using hc0'
        obtain ⟨t, ht'⟩ : ∃ t : ℤ, 1 - a * c = 2 * t := ⟨(1 - a * c) / 2, by omega⟩
        have ht2 : t ^ 2 % 4 = 1 := by have := sq_emod_eight_of_odd (by omega : t % 2 = 1); omega
        obtain ⟨k, hk⟩ := hc0''; rw [ht'] at hk
        have : 256 * (2 * t) ^ 2 = 1024 * t ^ 2 := by ring
        rw [this] at hk; omega
    · obtain ⟨k, hk⟩ := hc2
      rcases hz0 with rfl | rfl <;> rcases hz1 with rfl | rfl
      · have hrew : cpC2 a b c 2 2 2 0 = 24 - 8 * (a * c) := by simp [cpC2]; ring
        have hk' : cpC2 a b c 2 2 2 0 = 64 * k := by simpa using hk
        rw [hrew] at hk'; omega
      · have hrew : cpC2 a b c 2 6 2 0 = 24 - 72 * (a * c) := by simp [cpC2]; ring
        have hk' : cpC2 a b c 2 6 2 0 = 64 * k := by simpa using hk
        rw [hrew] at hk'; omega
      · have hrew : cpC2 a b c 6 2 2 0 = 216 - 8 * (a * c) := by simp [cpC2]; ring
        have hk' : cpC2 a b c 6 2 2 0 = 64 * k := by simpa using hk
        rw [hrew] at hk'; omega
      · have hrew : cpC2 a b c 6 6 2 0 = 216 - 72 * (a * c) := by simp [cpC2]; ring
        have hk' : cpC2 a b c 6 6 2 0 = 64 * k := by simpa using hk
        rw [hrew] at hk'; omega
  · rw [hb1_eq] at hc2; obtain ⟨k, hk⟩ := hc2
    have hb1_sq : b1 ^ 2 % 8 = 1 := sq_emod_eight_of_odd hb1
    rcases hz2 with rfl | rfl
    · have hrew : cpC2 a (2 * b1) c (4 * z0) (4 * z1 + 2) b1 1 =
          96 * z0 ^ 2 - 8 * (a * c * b1 ^ 2) - 8 * (a * c * (2 * z1 + 1) ^ 2) := by
        simp [cpC2]; ring
      have h1 : (a * c * b1 ^ 2) % 4 = 3 := by
        rw [Int.mul_emod, hac4, show b1 ^ 2 % 4 = 1 by omega]; decide
      have h2 : (a * c * (2 * z1 + 1) ^ 2) % 4 = 3 := by
        have hsq : ((2 * z1 + 1) ^ 2) % 4 = 1 := by
          rcases hz1 with rfl | rfl <;> decide
        rw [Int.mul_emod, hac4, hsq]; decide
      have hk' : cpC2 a (2 * b1) c (4 * z0) (4 * z1 + 2) b1 1 = 64 * k := by simpa using hk
      rw [hrew] at hk'; rcases hz0 with rfl | rfl <;> omega
    · have hrew : cpC2 a (2 * b1) c (4 * z0 + 2) (4 * z1 + 4) (2 + b1) 1 =
          24 * (2 * z0 + 1) ^ 2 - 32 * (a * c * (z1 + 1) ^ 2) -
          8 * (a * c * (b1 ^ 2 + 2 * b1)) := by simp [cpC2]; ring
      have h2 : (a * c * (b1 ^ 2 + 2 * b1)) % 4 = 1 := by
        have hb1_sum : (b1 ^ 2 + 2 * b1) % 4 = 3 := by
          rcases (by omega : b1 % 4 = 1 ∨ b1 % 4 = 3) with h | h <;>
            (rw [Int.add_emod, sq, Int.mul_emod b1 b1, Int.mul_emod 2 b1, h]; decide)
        rw [Int.mul_emod, hac4, hb1_sum]; decide
      have hk' : cpC2 a (2 * b1) c (4 * z0 + 2) (4 * z1 + 4) (2 + b1) 1 = 64 * k := by
        simpa [add_assoc] using hk
      rw [hrew] at hk'; rcases hz0 with rfl | rfl <;> omega

/-- No nontrivial half-integer vector `(1/2) ∑ z_i B_{*,i}` with `z_i ∈ {0, 1}` is integral over
`ℤ` for any Funakura normal triple `(a, b, c)`. -/
theorem not_two_div_index_funakuraOrder {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))]
    (z0 z1 z2 z3 : ℤ) (hz0 : z0 = 0 ∨ z0 = 1) (hz1 : z1 = 0 ∨ z1 = 1)
    (hz2 : z2 = 0 ∨ z2 = 1) (hz3 : z3 = 0 ∨ z3 = 1)
    (hne : ¬ (z0 = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0))
    (hint : IsIntegral ℤ
      ((1 / 2 : ℚ) • ((z0 : ℚ) • funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c 0 +
        (z1 : ℚ) • funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c 1 +
        (z2 : ℚ) • funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c 2 +
        (z3 : ℚ) • funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c 3))) : False := by
  set t := quarticTypeOf (tripleValue a b c) with ht_def
  cases ht : t with
  | I   => exact not_two_div_I hF (ht_def ▸ ht) z0 z1 z2 z3 hz0 hz1 hz2 hz3 hne
             (by simpa [ht] using hint)
  | II  => exact not_two_div_II hF (ht_def ▸ ht) z0 z1 z2 z3 hz0 hz1 hz2 hz3 hne
             (by simpa [ht] using hint)
  | III => exact not_two_div_III hF (ht_def ▸ ht) z0 z1 z2 z3 hz0 hz1 hz2 hz3 hne
             (by simpa [ht] using hint)
  | IV  => exact not_two_div_IV hF (ht_def ▸ ht) z0 z1 z2 z3 hz0 hz1 hz2 hz3 hne
             (by simpa [ht] using hint)
  | V   => exact not_two_div_V hF (ht_def ▸ ht) z0 z1 z2 z3 hz0 hz1 hz2 hz3 hne
             (by simpa [ht] using hint)

end Papers.arxiv_2506_23766
