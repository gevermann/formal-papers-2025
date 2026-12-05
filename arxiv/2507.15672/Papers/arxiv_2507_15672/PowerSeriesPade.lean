module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Starovoitov, I. V. Kruglikov, T. M.
   Osnach, "Consistent rational approximations of power series, trigonometric series and series
   of Chebyshev polynomials", arXiv:2507.15672v1, https://arxiv.org/abs/2507.15672v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.HermitePade
public import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Univariate Jacobi Theorem and Example 1

Formalization of Section 1.1 and Section 1.2 (through Example 1 and Remark 1) of Starovoitov,
Kruglikov, and Osnach (`arXiv:2507.15672`), proved under standard Lean axioms.

## Main declarations

* `jacobiHankelMatrix`, `jacobiHankelDet`, `jacobiHankelDet_ne_zero_iff_padeAMatrix`: univariate
  Jacobi Hankel determinant $H_{n,m}$ and its relation to the Padé Toeplitz matrix.
* `jacobi_padeJacobi_exists_and_eq_frobenius`: Theorem 1 (Jacobi's theorem).
* `hermiteJacobi_isHermitePade`: Remark 1 (every Hermite–Jacobi approximant is Hermite–Padé).
* `example1Series`, `example1Den`, `example1Num`, `example1_isHermitePadeApprox`,
  `example1_eval_zero_eq_zero`, `example1_not_exists_hermiteJacobi`,
  `example1_cancelled_fraction_coeff_three`, `example1_rat_and_complex`: Example 1 and Remark 1
  witness showing nonexistence of Hermite–Jacobi approximants even when Hermite–Padé exists.
-/

public section

open scoped Matrix Polynomial PowerSeries BigOperators

namespace Papers.arxiv_2507_15672

/-! ### 1. Univariate Jacobi Hankel Determinant and Jacobi's Theorem -/

section UnivariateJacobi

variable {R : Type*} [CommRing R]

private lemma intCoeff_eq_seqCoeff (f : R⟦X⟧) (p : ℤ) :
    PowerSeries.intCoeff f p = PowerSeries.seqCoeff (fun l ↦ f.coeff l) p := by
  by_cases hp : 0 ≤ p <;> simp [PowerSeries.intCoeff_def, PowerSeries.seqCoeff_def, hp]

private lemma unit_mul_ne_zero_iff (u : Rˣ) (a : R) : (u : R) * a ≠ 0 ↔ a ≠ 0 :=
  not_congr ⟨fun h ↦ by
    simpa [← mul_assoc] using congrArg (fun x ↦ ((u⁻¹ : Rˣ) : R) * x) h, fun h ↦ by simp [h]⟩

/-- The $m \times m$ Jacobi Hankel matrix $H_{n,m}$ with `(i, j)`-entry
`intCoeff f (n - m + 1 + i + j)`. -/
noncomputable def jacobiHankelMatrix (f : R⟦X⟧) (n m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ PowerSeries.intCoeff f ((n : ℤ) - (m : ℤ) + 1 + (i.1 : ℤ) + (j.1 : ℤ))

theorem jacobiHankelMatrix_def (f : R⟦X⟧) (n m : ℕ) :
    jacobiHankelMatrix f n m = Matrix.of fun (i j : Fin m) ↦
      PowerSeries.intCoeff f ((n : ℤ) - (m : ℤ) + 1 + (i.1 : ℤ) + (j.1 : ℤ)) := by rfl

@[simp, grind =]
theorem jacobiHankelMatrix_apply (f : R⟦X⟧) (n m : ℕ) (i j : Fin m) :
    jacobiHankelMatrix f n m i j =
      PowerSeries.intCoeff f ((n : ℤ) - (m : ℤ) + 1 + (i.1 : ℤ) + (j.1 : ℤ)) := by rfl

/-- The Jacobi Hankel determinant $H_{n,m}(f) = \det H_{n,m}$. -/
noncomputable def jacobiHankelDet (f : R⟦X⟧) (n m : ℕ) : R := (jacobiHankelMatrix f n m).det

theorem jacobiHankelDet_def (f : R⟦X⟧) (n m : ℕ) :
    jacobiHankelDet f n m = (jacobiHankelMatrix f n m).det := by rfl

/-- Reversing rows of `jacobiHankelMatrix f n m` yields
`(padeAMatrix (fun l ↦ f.coeff l) n m)ᵀ`. -/
theorem jacobiHankelMatrix_submatrix_rev (f : R⟦X⟧) (n m : ℕ) :
    (jacobiHankelMatrix f n m).submatrix Fin.revPerm id =
      (PowerSeries.padeAMatrix (fun l ↦ f.coeff l) n m)ᵀ := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, jacobiHankelMatrix_apply, Matrix.transpose_apply,
    PowerSeries.padeAMatrix_apply, Fin.revPerm_apply, Fin.val_rev, ← intCoeff_eq_seqCoeff]
  congr 1; have hi : i.1 < m := i.isLt; omega

/-- `jacobiHankelDet f n m` equals `± (padeAMatrix (fun l ↦ f.coeff l) n m).det`. -/
theorem jacobiHankelDet_eq_sign_mul_padeAMatrix (f : R⟦X⟧) (n m : ℕ) :
    jacobiHankelDet f n m = ((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : R) *
      (PowerSeries.padeAMatrix (fun l ↦ f.coeff l) n m).det := by
  have hperm := Matrix.det_permute (Fin.revPerm (n := m)) (jacobiHankelMatrix f n m)
  rw [jacobiHankelMatrix_submatrix_rev, Matrix.det_transpose] at hperm
  have hsq : ((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : R) *
      ((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := m))) with h | h <;> simp [h]
  calc
    jacobiHankelDet f n m = (((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : R) *
        ((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : R)) *
          (jacobiHankelMatrix f n m).det := by rw [jacobiHankelDet_def, hsq, one_mul]
    _ = ((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : R) *
          (PowerSeries.padeAMatrix (fun l ↦ f.coeff l) n m).det := by rw [mul_assoc, hperm]

/-- Over any commutative ring, `jacobiHankelDet f n m ≠ 0` iff
`(PowerSeries.padeAMatrix (fun l ↦ f.coeff l) n m).det ≠ 0`. -/
theorem jacobiHankelDet_ne_zero_iff_padeAMatrix (f : R⟦X⟧) (n m : ℕ) :
    jacobiHankelDet f n m ≠ 0 ↔
      (PowerSeries.padeAMatrix (fun l ↦ f.coeff l) n m).det ≠ 0 := by
  rw [jacobiHankelDet_eq_sign_mul_padeAMatrix]
  exact unit_mul_ne_zero_iff
    (Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign (Fin.revPerm (n := m)))) _

private lemma rat_powerSeries_eq_of_smul {K : Type*} [Field K] {P₀ Q₀ P Q : K[X]} {c : K}
    (hc : c ≠ 0) (hQ₀ : Q₀.eval 0 ≠ 0) (hQ_eq : Q = c • Q₀) (hP_eq : P = c • P₀) :
    (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹ = (P₀ : K⟦X⟧) * (Q₀ : K⟦X⟧)⁻¹ := by
  have hc0 : PowerSeries.constantCoeff (Q₀ : K⟦X⟧) ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]
  have hcQ : PowerSeries.constantCoeff (Q : K⟦X⟧) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, hQ_eq, Polynomial.eval_smul, smul_eq_mul]
    exact mul_ne_zero hc hQ₀
  have hPcoe : (P : K⟦X⟧) = PowerSeries.C c * (P₀ : K⟦X⟧) := by
    rw [hP_eq, Polynomial.smul_eq_C_mul, Polynomial.coe_mul, Polynomial.coe_C]
  have hQcoe : (Q : K⟦X⟧) = PowerSeries.C c * (Q₀ : K⟦X⟧) := by
    rw [hQ_eq, Polynomial.smul_eq_C_mul, Polynomial.coe_mul, Polynomial.coe_C]
  calc
    (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹ = ((PowerSeries.C c * (P₀ : K⟦X⟧)) * (Q : K⟦X⟧)⁻¹) *
        ((Q₀ : K⟦X⟧) * (Q₀ : K⟦X⟧)⁻¹) := by
        rw [hPcoe, PowerSeries.mul_inv_cancel _ hc0, mul_one]
    _ = ((P₀ : K⟦X⟧) * (Q₀ : K⟦X⟧)⁻¹) *
          ((PowerSeries.C c * (Q₀ : K⟦X⟧)) * (Q : K⟦X⟧)⁻¹) := by ring
    _ = (P₀ : K⟦X⟧) * (Q₀ : K⟦X⟧)⁻¹ := by
        rw [← hQcoe, PowerSeries.mul_inv_cancel _ hcQ, mul_one]

/-- **Theorem 1 (Jacobi's theorem)**: if `jacobiHankelDet f n m ≠ 0`, then a Padé–Jacobi
approximant `(padeNumPoly, padeDenPoly)` exists and coincides up to a nonzero scalar multiple
with every Frobenius–Padé approximant `(P, Q)` (and `P * Q⁻¹ = padeNumPoly * padeDenPoly⁻¹`). -/
theorem jacobi_padeJacobi_exists_and_eq_frobenius {K : Type*} [Field K] (f : K⟦X⟧) (n m : ℕ)
    (hdet : jacobiHankelDet f n m ≠ 0) :
    let P₀ := PowerSeries.padeNumPoly (fun l ↦ f.coeff l) n m
    let Q₀ := PowerSeries.padeDenPoly (fun l ↦ f.coeff l) n m
    PowerSeries.IsBakerPadeApprox f n m P₀ Q₀ ∧
      ∀ {P Q : K[X]}, PowerSeries.IsFrobeniusPadeApprox f n m P Q →
        PowerSeries.IsBakerPadeApprox f n m P Q ∧ Q.eval 0 ≠ 0 ∧
          Q = Q.eval 0 • Q₀ ∧ P = Q.eval 0 • P₀ ∧
          (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹ = (P₀ : K⟦X⟧) * (Q₀ : K⟦X⟧)⁻¹ := by
  intro P₀ Q₀
  have hA : (PowerSeries.padeAMatrix (fun l ↦ f.coeff l) n m).det ≠ 0 :=
    (jacobiHankelDet_ne_zero_iff_padeAMatrix f n m).mp hdet
  have hf : PowerSeries.mk (fun l ↦ f.coeff l) = f :=
    PowerSeries.ext fun l ↦ PowerSeries.coeff_mk l _
  refine ⟨by simpa [hf, P₀, Q₀] using PowerSeries.isBakerPadeApprox_padeNumPoly_padeDenPoly hA,
    fun {P Q} hFrob ↦ ?_⟩
  have hFrob' : PowerSeries.IsFrobeniusPadeApprox (PowerSeries.mk fun l ↦ f.coeff l) n m P Q :=
    hf.symm ▸ hFrob
  have hQ0 : Q.eval 0 ≠ 0 := PowerSeries.eval_zero_ne_zero_of_isFrobeniusPadeApprox hA hFrob'
  have hQ_eq : Q = Q.eval 0 • Q₀ :=
    PowerSeries.eq_smul_padeDenPoly_of_isFrobeniusPadeApprox hA hFrob'
  have hP_eq : P = Q.eval 0 • P₀ :=
    PowerSeries.eq_smul_padeNumPoly_of_isFrobeniusPadeApprox hA hFrob'
  have hQ₀0 : Q₀.eval 0 ≠ 0 := by rw [PowerSeries.eval_zero_padeDenPoly hA]; exact one_ne_zero
  exact ⟨by simpa [hf] using PowerSeries.isBakerPadeApprox_of_isFrobeniusPadeApprox hA hFrob',
    hQ0, hQ_eq, hP_eq, rat_powerSeries_eq_of_smul hQ0 hQ₀0 hQ_eq hP_eq⟩

end UnivariateJacobi

/-! ### 2. Remark 1 and Example 1 (Hermite–Padé vs. Hermite–Jacobi) -/

section Remark1AndExample1

/-- **Remark 1 (first part)**: every Hermite–Jacobi approximant is a Hermite–Padé approximant. -/
theorem hermiteJacobi_isHermitePade {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    {f : Fin k → R⟦X⟧} {n : ℕ} {mVec : Fin k → ℕ} {P : Fin k → R[X]} {Q : R[X]}
    (h : PowerSeries.IsHermiteJacobiApprox f n mVec P Q) :
    PowerSeries.IsHermitePadeApprox f n mVec P Q := h.isHermitePadeApprox

/-- The pair of power series in **Example 1**:
`f₁(z) = 2 + z + 2z² + z³ + ...` and `f₂(z) = 1 + z + 2z² + 3z³ + ...`. -/
noncomputable def example1Series (K : Type*) [CommRing K] : Fin 2 → K⟦X⟧
  | ⟨0, _⟩ => PowerSeries.mk fun l ↦ if l % 2 = 0 then (2 : K) else 1
  | ⟨1, _⟩ => PowerSeries.mk fun l ↦ if l = 0 then (1 : K) else (l : K)

theorem example1Series_def (K : Type*) [CommRing K] :
    example1Series K = fun j : Fin 2 ↦ match j with
      | ⟨0, _⟩ => PowerSeries.mk fun l ↦ if l % 2 = 0 then (2 : K) else 1
      | ⟨1, _⟩ => PowerSeries.mk fun l ↦ if l = 0 then (1 : K) else (l : K) := by rfl

@[simp, grind =]
theorem example1Series_coeff_zero (K : Type*) [CommRing K] (l : ℕ) :
    (example1Series K 0).coeff l = if l % 2 = 0 then (2 : K) else 1 := by simp [example1Series]

@[simp, grind =]
theorem example1Series_coeff_one (K : Type*) [CommRing K] (l : ℕ) :
    (example1Series K 1).coeff l = if l = 0 then (1 : K) else (l : K) := by simp [example1Series]

theorem example1Series_map_rat_complex (j : Fin 2) :
    PowerSeries.map (algebraMap ℚ ℂ) (example1Series ℚ j) = example1Series ℂ j := by
  rcases (by fin_cases j <;> [left; right] <;> rfl : j = 0 ∨ j = 1) with rfl | rfl <;>
    (ext l; simp only [PowerSeries.coeff_map, example1Series_coeff_zero, example1Series_coeff_one]
     split_ifs <;> simp)

/-- Denominator polynomial `Q₂(z) = z - 2z²` of Example 1. -/
noncomputable def example1Den (K : Type*) [CommRing K] : K[X] :=
  Polynomial.X - 2 * Polynomial.X ^ 2

theorem example1Den_def (K : Type*) [CommRing K] :
    example1Den K = Polynomial.X - 2 * Polynomial.X ^ 2 := by rfl

/-- Numerator polynomials `P¹₂(z) = 2z - 3z²` and `P²₂(z) = z - z²` of Example 1. -/
noncomputable def example1Num (K : Type*) [CommRing K] : Fin 2 → K[X]
  | ⟨0, _⟩ => 2 * Polynomial.X - 3 * Polynomial.X ^ 2
  | ⟨1, _⟩ => Polynomial.X - Polynomial.X ^ 2

theorem example1Num_def (K : Type*) [CommRing K] :
    example1Num K = fun j : Fin 2 ↦ match j with
      | ⟨0, _⟩ => 2 * Polynomial.X - 3 * Polynomial.X ^ 2
      | ⟨1, _⟩ => Polynomial.X - Polynomial.X ^ 2 := by rfl

@[simp, grind =]
theorem example1Num_zero (K : Type*) [CommRing K] :
    example1Num K 0 = 2 * Polynomial.X - 3 * Polynomial.X ^ 2 := by rfl

@[simp, grind =]
theorem example1Num_one (K : Type*) [CommRing K] :
    example1Num K 1 = Polynomial.X - Polynomial.X ^ 2 := by rfl

private lemma example1_multiIndexOrder : PowerSeries.multiIndexOrder (![1, 1] : Fin 2 → ℕ) = 2 := by
  simp [PowerSeries.multiIndexOrder_def]

private lemma example1_hermiteNumDeg (j : Fin 2) :
    PowerSeries.hermiteNumDeg 1 (![1, 1] : Fin 2 → ℕ) j = 2 := by
  fin_cases j <;> simp [PowerSeries.hermiteNumDeg_def, PowerSeries.multiIndexOrder_def]

private lemma example1Den_coeff (K : Type*) [CommRing K] (d : ℕ) :
    (example1Den K).coeff d = if d = 1 then 1 else if d = 2 then -2 else 0 := by
  rw [example1Den_def]
  rcases d with _ | _ | _ | d <;> simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]

private lemma example1Num_zero_coeff (K : Type*) [CommRing K] (d : ℕ) :
    (example1Num K 0).coeff d = if d = 1 then 2 else if d = 2 then -3 else 0 := by
  rw [example1Num_zero]
  rcases d with _ | _ | _ | d <;> simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]

private lemma example1Num_one_coeff (K : Type*) [CommRing K] (d : ℕ) :
    (example1Num K 1).coeff d = if d = 1 then 1 else if d = 2 then -1 else 0 := by
  rw [example1Num_one]
  rcases d with _ | _ | _ | d <;> simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]

private lemma example1Series_zero_vals (K : Type*) [CommRing K] :
    (example1Series K 0).coeff 0 = 2 ∧ (example1Series K 0).coeff 1 = 1 ∧
      (example1Series K 0).coeff 2 = 2 ∧ (example1Series K 0).coeff 3 = 1 := by
  simp [example1Series_coeff_zero]

private lemma example1Series_one_vals (K : Type*) [CommRing K] :
    (example1Series K 1).coeff 0 = 1 ∧ (example1Series K 1).coeff 1 = 1 ∧
      (example1Series K 1).coeff 2 = 2 ∧ (example1Series K 1).coeff 3 = 3 := by
  simp [example1Series_coeff_one]

/-- **Example 1 & Remark 1 (witness)**: `(example1Num K, example1Den K)` is a Hermite–Padé
approximant for `example1Series K` at `(n, mVec) = (1, ![1, 1])`. -/
theorem example1_isHermitePadeApprox (K : Type*) [CommRing K] [Nontrivial K] :
    PowerSeries.IsHermitePadeApprox (example1Series K) 1 ![1, 1]
      (example1Num K) (example1Den K) := by
  rw [PowerSeries.isHermitePadeApprox_iff, example1_multiIndexOrder]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0; have h1 := congrArg (fun p : K[X] ↦ p.coeff 1) h0
    rw [example1Den_coeff] at h1; simp at h1
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ by
      rw [example1Den_coeff]; split_ifs <;> first | rfl | omega
  · intro j; refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
    have hdeg := example1_hermiteNumDeg j
    rcases (by fin_cases j <;> [left; right] <;> rfl : j = 0 ∨ j = 1) with rfl | rfl
    · rw [example1Num_zero_coeff]; split_ifs <;> first | rfl | omega
    · rw [example1Num_one_coeff]; split_ifs <;> first | rfl | omega
  · intro j l hl
    have hl' : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rw [map_sub, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rcases example1Series_zero_vals K with ⟨z0, z1, z2, z3⟩
    rcases example1Series_one_vals K with ⟨o0, o1, o2, o3⟩
    rcases (by fin_cases j <;> [left; right] <;> rfl : j = 0 ∨ j = 1) with rfl | rfl <;>
      rcases hl' with rfl | rfl | rfl | rfl <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.coeff_coe,
        example1Den_coeff, example1Num_zero_coeff, example1Num_one_coeff,
        z0, z1, z2, z3, o0, o1, o2, o3] <;> norm_num

/-- **Example 1**: if `2 ≠ 0` in `K`, every Hermite–Padé approximant `(P, Q)` to
`example1Series K` at `(1, ![1, 1])` satisfies `Q.eval 0 = 0`, and is a nonzero scalar multiple
of `(example1Num K, example1Den K)`. -/
theorem example1_eval_zero_eq_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {P : Fin 2 → K[X]} {Q : K[X]}
    (hPQ : PowerSeries.IsHermitePadeApprox (example1Series K) 1 ![1, 1] P Q) :
    Q.eval 0 = 0 ∧ ∃ c : K, c ≠ 0 ∧ Q = c • example1Den K ∧
      ∀ j : Fin 2, P j = c • example1Num K j := by
  rw [PowerSeries.isHermitePadeApprox_iff, example1_multiIndexOrder] at hPQ
  rcases hPQ with ⟨hQne, hQdeg, hPdeg, hvan⟩
  have hP_3 : ∀ j : Fin 2, (P j).coeff 3 = 0 := fun j ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (hPdeg j) (by rw [example1_hermiteNumDeg]; decide))
  have hQ3 : Q.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rcases example1Series_zero_vals K with ⟨z0, z1, z2, z3⟩
  rcases example1Series_one_vals K with ⟨o0, o1, o2, o3⟩
  have hvan0 : Q.coeff 0 + 2 * Q.coeff 1 + Q.coeff 2 = 0 := by
    have hv := hvan 0 3 (by decide)
    rw [map_sub, Polynomial.coeff_coe, hP_3 0, sub_zero, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.coeff_coe, hQ3,
      zero_mul, z0, z1, z2, z3] at hv
    linear_combination hv
  have hvan1 : 3 * Q.coeff 0 + 2 * Q.coeff 1 + Q.coeff 2 = 0 := by
    have hv := hvan 1 3 (by decide)
    rw [map_sub, Polynomial.coeff_coe, hP_3 1, sub_zero, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.coeff_coe, hQ3,
      zero_mul, o0, o1, o2, o3] at hv
    linear_combination hv
  have hq0 : Q.coeff 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination hvan1 - hvan0 : 2 * Q.coeff 0 = 0)).resolve_left h2
  have hq2 : Q.coeff 2 = -2 * Q.coeff 1 := by linear_combination hvan0 - hq0
  have hc_ne : Q.coeff 1 ≠ 0 := by
    intro hq1; apply hQne; ext d; rcases lt_or_ge d 3 with hd | hd
    · interval_cases d <;> simp [hq0, hq1, hq2]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hQ_eq : Q = Q.coeff 1 • example1Den K := by
    ext d; rcases lt_or_ge d 3 with hd | hd
    · interval_cases d <;> simp [hq0, hq2, example1Den_coeff]; ring
    · have hQd : Q.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [hQd, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, example1Den_coeff,
        ite_eq_right (by omega : d ≠ 1), ite_eq_right (by omega : d ≠ 2), mul_zero]
  have hP_eq : ∀ j : Fin 2, P j = Q.coeff 1 • example1Num K j := fun j ↦ by
    have hP_coeff : ∀ l ≤ 2, (P j).coeff l = ((Q : K⟦X⟧) * example1Series K j).coeff l :=
      fun l hl ↦ by
        have hv := hvan j l (by omega)
        rw [map_sub, Polynomial.coeff_coe, sub_eq_zero] at hv; exact hv.symm
    rcases (by fin_cases j <;> [left; right] <;> rfl : j = 0 ∨ j = 1) with rfl | rfl <;>
      (ext d; rcases lt_or_ge d 3 with hd | hd)
    · rw [hP_coeff d (by omega), PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      interval_cases d <;>
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.coeff_coe,
          hq0, hq2, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, example1Num_zero_coeff,
          z0, z1, z2] <;> norm_num; ring
    · have hPd : (P 0).coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
        (by have := example1_hermiteNumDeg 0; have := hPdeg 0; omega)
      simp only [hPd, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, example1Num_zero_coeff,
        ite_eq_right (by omega : d ≠ 1), ite_eq_right (by omega : d ≠ 2), mul_zero]
    · rw [hP_coeff d (by omega), PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      interval_cases d <;>
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.coeff_coe,
          hq0, hq2, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, example1Num_one_coeff,
          o0, o1, o2] <;> norm_num; ring
    · have hPd : (P 1).coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
        (by have := example1_hermiteNumDeg 1; have := hPdeg 1; omega)
      simp only [hPd, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, example1Num_one_coeff,
        ite_eq_right (by omega : d ≠ 1), ite_eq_right (by omega : d ≠ 2), mul_zero]
  refine ⟨by rwa [← Polynomial.coeff_zero_eq_eval_zero], Q.coeff 1, hc_ne, hQ_eq, hP_eq⟩

/-- **Example 1 & Remark 1**: when `2 ≠ 0` in `K`, no Hermite–Jacobi approximant exists for
`example1Series K` at `(1, ![1, 1])`. -/
theorem example1_not_exists_hermiteJacobi {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ PowerSeries.IsHermiteJacobiApprox (example1Series K) 1 ![1, 1]
        (example1Num K) (example1Den K) ∧
      ¬ ∃ (P : Fin 2 → K[X]) (Q : K[X]),
        PowerSeries.IsHermiteJacobiApprox (example1Series K) 1 ![1, 1] P Q := by
  have hno : ¬ ∃ (P : Fin 2 → K[X]) (Q : K[X]),
      PowerSeries.IsHermiteJacobiApprox (example1Series K) 1 ![1, 1] P Q := by
    rintro ⟨P, Q, hHJ⟩
    have hQ0 := (example1_eval_zero_eq_zero h2 (hermiteJacobi_isHermitePade hHJ)).1
    rw [PowerSeries.isHermiteJacobiApprox_iff_field] at hHJ
    exact hHJ.2.2.1 hQ0
  exact ⟨fun h ↦ hno ⟨example1Num K, example1Den K, h⟩, hno⟩

/-- After cancelling `X`, `(2 - 3X)/(1 - 2X)` and `(1 - X)/(1 - 2X)` fail to match `f₁` and `f₂`
at order `z³`, with degree-`3` residual coefficients equal to `-3` and `-1`. -/
theorem example1_cancelled_fraction_coeff_three (K : Type*) [Field K] :
    Polynomial.X * (1 - 2 * Polynomial.X) = example1Den K ∧
      Polynomial.X * (2 - 3 * Polynomial.X) = example1Num K 0 ∧
      Polynomial.X * (1 - Polynomial.X) = example1Num K 1 ∧
      (example1Series K 0 - ((2 - 3 * Polynomial.X : K[X]) : K⟦X⟧) *
        ((1 - 2 * Polynomial.X : K[X]) : K⟦X⟧)⁻¹).coeff 3 = (-3 : K) ∧
      (example1Series K 1 - ((1 - Polynomial.X : K[X]) : K⟦X⟧) *
        ((1 - 2 * Polynomial.X : K[X]) : K⟦X⟧)⁻¹).coeff 3 = (-1 : K) := by
  set d : K⟦X⟧ := ((1 - 2 * Polynomial.X : K[X]) : K⟦X⟧)
  set q : K[X] := 1 + 2 * Polynomial.X + 4 * Polynomial.X ^ 2 + 8 * Polynomial.X ^ 3
  have hd0 : PowerSeries.constantCoeff d ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]; simp
  have hd_sub : d * (q : K⟦X⟧) + ((16 * Polynomial.X ^ 4 : K[X]) : K⟦X⟧) = 1 := by
    have hp : (1 - 2 * Polynomial.X) * q + 16 * Polynomial.X ^ 4 = 1 := by dsimp [q]; ring
    have hc := congrArg (fun p : K[X] ↦ (p : K⟦X⟧)) hp
    rw [Polynomial.coe_add, Polynomial.coe_mul] at hc; simpa [d] using hc
  have hinv_eq : d⁻¹ = (q : K⟦X⟧) + ((16 * Polynomial.X ^ 4 : K[X]) : K⟦X⟧) * d⁻¹ := by
    calc
      d⁻¹ = d⁻¹ * (d * (q : K⟦X⟧) + ((16 * Polynomial.X ^ 4 : K[X]) : K⟦X⟧)) := by
            rw [hd_sub, mul_one]
      _ = (d⁻¹ * d) * (q : K⟦X⟧) + ((16 * Polynomial.X ^ 4 : K[X]) : K⟦X⟧) * d⁻¹ := by ring
      _ = (q : K⟦X⟧) + ((16 * Polynomial.X ^ 4 : K[X]) : K⟦X⟧) * d⁻¹ := by
            rw [PowerSeries.inv_mul_cancel d hd0, one_mul]
  have hrem0 : ∀ p : K⟦X⟧,
      (p * (((16 * Polynomial.X ^ 4 : K[X]) : K⟦X⟧) * d⁻¹)).coeff 3 = 0 := fun p ↦ by
    have hpow : ((16 * Polynomial.X ^ 4 : K[X]) : K⟦X⟧) =
        PowerSeries.X ^ 4 * ((16 : K[X]) : K⟦X⟧) := by
      have h16 : (16 * Polynomial.X ^ 4 : K[X]) = Polynomial.X ^ 4 * 16 := by ring
      have hpowX : ((Polynomial.X ^ 4 : K[X]) : K⟦X⟧) = PowerSeries.X ^ 4 := by
        simp [Polynomial.coe_X]
      rw [h16, Polynomial.coe_mul, hpowX]
    have hmul : p * (((16 * Polynomial.X ^ 4 : K[X]) : K⟦X⟧) * d⁻¹) =
        PowerSeries.X ^ 4 * (p * ((16 : K[X]) : K⟦X⟧) * d⁻¹) := by rw [hpow]; ring
    rw [hmul, PowerSeries.coeff_X_pow_mul']; simp
  refine ⟨by rw [example1Den_def]; ring, by rw [example1Num_zero]; ring,
    by rw [example1Num_one]; ring, ?_, ?_⟩
  · rw [map_sub, hinv_eq, mul_add, map_add, hrem0, add_zero, ← Polynomial.coe_mul,
      Polynomial.coeff_coe]
    have h1 : ((2 - 3 * Polynomial.X) * q : K[X]).coeff 3 = 4 := by
      rw [show (2 - 3 * Polynomial.X) * q = Polynomial.C (2 : K) + Polynomial.X +
        Polynomial.C (2 : K) * Polynomial.X ^ 2 + Polynomial.C (4 : K) * Polynomial.X ^ 3 -
        Polynomial.C (24 : K) * Polynomial.X ^ 4 by dsimp [q]; simp only [map_ofNat]; ring]
      simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rw [h1, (example1Series_zero_vals K).2.2.2]; norm_num
  · rw [map_sub, hinv_eq, mul_add, map_add, hrem0, add_zero, ← Polynomial.coe_mul,
      Polynomial.coeff_coe]
    have h2 : ((1 - Polynomial.X) * q : K[X]).coeff 3 = 4 := by
      rw [show (1 - Polynomial.X) * q = Polynomial.C (1 : K) + Polynomial.X +
        Polynomial.C (2 : K) * Polynomial.X ^ 2 + Polynomial.C (4 : K) * Polynomial.X ^ 3 -
        Polynomial.C (8 : K) * Polynomial.X ^ 4 by dsimp [q]; simp only [map_one, map_ofNat]; ring]
      simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rw [h2, (example1Series_one_vals K).2.2.2]; norm_num

/-- Concrete `ℚ` and `ℂ` specializations of **Example 1**. -/
theorem example1_rat_and_complex :
    (¬ ∃ (P : Fin 2 → ℚ[X]) (Q : ℚ[X]),
        PowerSeries.IsHermiteJacobiApprox (example1Series ℚ) 1 ![1, 1] P Q) ∧
      (¬ ∃ (P : Fin 2 → ℂ[X]) (Q : ℂ[X]),
        PowerSeries.IsHermiteJacobiApprox (example1Series ℂ) 1 ![1, 1] P Q) ∧
      (example1Series ℂ 0 - ((2 - 3 * Polynomial.X : ℂ[X]) : ℂ⟦X⟧) *
        ((1 - 2 * Polynomial.X : ℂ[X]) : ℂ⟦X⟧)⁻¹).coeff 3 ≠ 0 ∧
      (example1Series ℂ 1 - ((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) *
        ((1 - 2 * Polynomial.X : ℂ[X]) : ℂ⟦X⟧)⁻¹).coeff 3 ≠ 0 := by
  refine ⟨(example1_not_exists_hermiteJacobi (by norm_num : (2 : ℚ) ≠ 0)).2,
    (example1_not_exists_hermiteJacobi (by norm_num : (2 : ℂ) ≠ 0)).2, ?_, ?_⟩
  · rw [(example1_cancelled_fraction_coeff_three ℂ).2.2.2.1]; norm_num
  · rw [(example1_cancelled_fraction_coeff_three ℂ).2.2.2.2]; norm_num

end Remark1AndExample1

end Papers.arxiv_2507_15672
