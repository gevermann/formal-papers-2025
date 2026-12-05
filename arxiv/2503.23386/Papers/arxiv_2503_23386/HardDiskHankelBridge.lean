module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Yukalov, E. P. Yukalova, D. Sornette,
   "Self-Similar Bridge between Regular and Critical Regions", arXiv:2503.23386 (v1),
   https://arxiv.org/abs/2503.23386v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2503_23386.HardDiskVirialBridge

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hankel Characteristic Polynomials and Lagrange Residue Moment-Matching Bridge

Formalization of the general Hankel characteristic polynomial construction, determinant
orthogonality, and even- and odd-order Lagrange residue moment-matching theorems underlying
Section 3 (Equation `\label{B5}` and Table 1) of V. I. Yukalov, E. P. Yukalova, and D. Sornette,
*Self-Similar Bridge between Regular and Critical Regions* (`arXiv:2503.23386v1`).

## Main declarations

- `hankelOrder`, `hankelOrder_def`, `hankelMoment`, `hankelMoment_def`, `hankelMinor`,
  `hankelMinor_def`, `hankelPoly`, `hankelPoly_def`, `hankelResidueNumPoly`,
  `hankelResidueNumPoly_def`, `hankelCoeff`, `hankelCoeff_def`, `hardDiskHankelPoly`,
  `hardDiskHankelPoly_def`, `coeff_hankelPoly`, `coeff_hardDiskHankelPoly`,
  `hardDiskResidueNumPoly`, `hardDiskResidueNumPoly_def`, `hardDiskResidueDenPoly`,
  `hardDiskResidueDenPoly_def`, `hardDiskResidueExponent`, `hardDiskResidueExponent_def`,
  `natDegree_hankelPoly_le`, `natDegree_hardDiskHankelPoly_le`: general and hard-disk Hankel
  characteristic polynomials, Lagrange residue rational functions, and degree/coefficient lemmas.
- `hankelCoeff_orthogonal`, `hardDiskHankel_orthogonal`: determinant orthogonality of Hankel
  characteristic coefficients for general moment sequences and `logCumulant hardDiskB`.
- `hankel_moment_matching`, `odd_hankel_moment_matching`: Lagrange residue weight and exponent
  theorems showing that the roots and residue weights of `hankelPoly` match all `2 * N` power-sum
  moments (and all `2 * N + 1` cumulants with unit-pole weight `n₀` for shifted moments).

## Source correspondence

- `self_sim_bridge_Arxiv.tex` (`arXiv:2503.23386v1`, Section 3):
  - Equation `\label{B5}` and Table 1 Hankel moment-matching theory:
    `hankelOrder`, `hankelMoment`, `hankelMinor`, `hankelPoly`, `hankelResidueNumPoly`,
    `hardDiskHankelPoly`, `hardDiskResidueExponent`, `hankelCoeff_orthogonal`,
    `hardDiskHankel_orthogonal`, `hankel_moment_matching`, `odd_hankel_moment_matching`.

## Formalization Notes

In Equation `\label{B5}`, the critical amplitude `C_k` inherits the missing scale factor `x_c ^ α`
from Section 2 (`repairedCriticalAmplitude`), so `Z_k^*(x)` approaches `C_k * (x_c - x) ^ (-α)`
with `C_k = x_c ^ α * ∏_{j ≠ m} (1 + A_j * x_c) ^ n_j`.
-/

@[expose] public section

namespace Papers.arxiv_2503_23386

/-- Degree `N` of the Hankel characteristic polynomial at order `k`: `k / 2` for even `k` and
`(k - 1) / 2` for odd `k`. -/
def hankelOrder (k : ℕ) : ℕ := if Even k then k / 2 else (k - 1) / 2

/-- Definitional identity for `hankelOrder`. -/
theorem hankelOrder_def (k : ℕ) :
    hankelOrder k = if Even k then k / 2 else (k - 1) / 2 := rfl

/-- Moment sequence entering the Hankel characteristic determinant at order `k`:
`c_m` for even `k` and shifted cumulants `c_{m+1} - c_m` for odd `k`. -/
noncomputable def hankelMoment (k m : ℕ) : ℝ :=
  if Even k then logCumulant hardDiskB m
  else logCumulant hardDiskB (m + 1) - logCumulant hardDiskB m

/-- Definitional identity for `hankelMoment`. -/
theorem hankelMoment_def (k m : ℕ) :
    hankelMoment k m =
      if Even k then logCumulant hardDiskB m
      else logCumulant hardDiskB (m + 1) - logCumulant hardDiskB m := rfl

/-- `N × N` minor obtained by deleting row `r` and column `N` from the `(N + 1) × (N + 1)`
Hankel characteristic matrix. -/
noncomputable def hankelMinor (N : ℕ) (s : ℕ → ℝ) (r : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ s ((if (i : ℕ) < r then (i : ℕ) else (i : ℕ) + 1) + (j : ℕ) + 1)

/-- Definitional identity for `hankelMinor`. -/
theorem hankelMinor_def (N : ℕ) (s : ℕ → ℝ) (r : ℕ) :
    hankelMinor N s r =
      fun (i j : Fin N) ↦ s ((if (i : ℕ) < r then (i : ℕ) else (i : ℕ) + 1) + (j : ℕ) + 1) :=
  rfl

/-- General degree-`N` Hankel characteristic polynomial for an arbitrary moment sequence `s`. -/
noncomputable def hankelPoly (N : ℕ) (s : ℕ → ℝ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (N + 1),
    Polynomial.C ((-1 : ℝ) ^ (r + N) * (hankelMinor N s r).det) * Polynomial.X ^ r

/-- Definitional identity for `hankelPoly`. -/
theorem hankelPoly_def (N : ℕ) (s : ℕ → ℝ) :
    hankelPoly N s = ∑ r ∈ Finset.range (N + 1),
      Polynomial.C ((-1 : ℝ) ^ (r + N) * (hankelMinor N s r).det) * Polynomial.X ^ r := rfl

/-- General Lagrange residue numerator polynomial for a moment sequence `s` and degree `N`. -/
noncomputable def hankelResidueNumPoly (N : ℕ) (s : ℕ → ℝ) : Polynomial ℝ :=
  ∑ m ∈ Finset.range N,
    ∑ r ∈ Finset.Icc (m + 1) N,
      Polynomial.C ((hankelPoly N s).coeff r * s (m + 1)) * Polynomial.X ^ (r - 1 - m)

/-- Definitional identity for `hankelResidueNumPoly`. -/
theorem hankelResidueNumPoly_def (N : ℕ) (s : ℕ → ℝ) :
    hankelResidueNumPoly N s = ∑ m ∈ Finset.range N,
      ∑ r ∈ Finset.Icc (m + 1) N,
        Polynomial.C ((hankelPoly N s).coeff r * s (m + 1)) * Polynomial.X ^ (r - 1 - m) := rfl

/-- `r`-th coefficient of the Hankel characteristic polynomial at order `k`. -/
noncomputable def hankelCoeff (k r : ℕ) : ℝ :=
  (-1 : ℝ) ^ (r + hankelOrder k) * (hankelMinor (hankelOrder k) (hankelMoment k) r).det

/-- Definitional identity for `hankelCoeff`. -/
theorem hankelCoeff_def (k r : ℕ) :
    hankelCoeff k r =
      (-1 : ℝ) ^ (r + hankelOrder k) * (hankelMinor (hankelOrder k) (hankelMoment k) r).det := rfl

/-- Exact Hankel characteristic polynomial `hardDiskHankelPoly k` of degree `k / 2` (even `k`)
or `(k - 1) / 2` (odd `k`) constructed directly from `logCumulant hardDiskB`. -/
noncomputable def hardDiskHankelPoly (k : ℕ) : Polynomial ℝ :=
  hankelPoly (hankelOrder k) (hankelMoment k)

/-- Definitional identity for `hardDiskHankelPoly`. -/
theorem hardDiskHankelPoly_def (k : ℕ) :
    hardDiskHankelPoly k =
      ∑ r ∈ Finset.range (hankelOrder k + 1), Polynomial.C (hankelCoeff k r) * Polynomial.X ^ r :=
  rfl

/-- Coefficient extraction formula for `hankelPoly N s`. -/
theorem coeff_hankelPoly (N : ℕ) (s : ℕ → ℝ) (r : ℕ) :
    (hankelPoly N s).coeff r =
      if r ≤ N then (-1 : ℝ) ^ (r + N) * (hankelMinor N s r).det else 0 := by
  simp only [hankelPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- Coefficient extraction formula for `hardDiskHankelPoly k`. -/
theorem coeff_hardDiskHankelPoly (k r : ℕ) :
    (hardDiskHankelPoly k).coeff r = if r ≤ hankelOrder k then hankelCoeff k r else 0 :=
  coeff_hankelPoly (hankelOrder k) (hankelMoment k) r

/-- Numerator polynomial for the Lagrange residue critical exponent at order `k`. -/
noncomputable def hardDiskResidueNumPoly (k : ℕ) : Polynomial ℝ :=
  hankelResidueNumPoly (hankelOrder k) (hankelMoment k)

/-- Definitional identity for `hardDiskResidueNumPoly`. -/
theorem hardDiskResidueNumPoly_def (k : ℕ) :
    hardDiskResidueNumPoly k =
      ∑ m ∈ Finset.range (hankelOrder k),
        ∑ r ∈ Finset.Icc (m + 1) (hankelOrder k),
          Polynomial.C ((hardDiskHankelPoly k).coeff r * hankelMoment k (m + 1)) *
            Polynomial.X ^ (r - 1 - m) := rfl

/-- Denominator polynomial for the Lagrange residue critical exponent at order `k`. -/
noncomputable def hardDiskResidueDenPoly (k : ℕ) : Polynomial ℝ :=
  if Even k then Polynomial.X * (hardDiskHankelPoly k).derivative
  else Polynomial.X * (Polynomial.X - 1) * (hardDiskHankelPoly k).derivative

/-- Definitional identity for `hardDiskResidueDenPoly`. -/
theorem hardDiskResidueDenPoly_def (k : ℕ) :
    hardDiskResidueDenPoly k =
      if Even k then Polynomial.X * (hardDiskHankelPoly k).derivative
      else Polynomial.X * (Polynomial.X - 1) * (hardDiskHankelPoly k).derivative := rfl

/-- Rational critical-exponent residue function `hardDiskResidueExponent k A` evaluated at a root
`A` of `hardDiskHankelPoly k`. -/
noncomputable def hardDiskResidueExponent (k : ℕ) (A : ℝ) : ℝ :=
  -((hardDiskResidueNumPoly k).eval A / (hardDiskResidueDenPoly k).eval A)

/-- Definitional identity for `hardDiskResidueExponent`. -/
theorem hardDiskResidueExponent_def (k : ℕ) (A : ℝ) :
    hardDiskResidueExponent k A =
      -((hardDiskResidueNumPoly k).eval A / (hardDiskResidueDenPoly k).eval A) := rfl

/-- Degree bound `(hankelPoly N s).natDegree ≤ N`. -/
theorem natDegree_hankelPoly_le (N : ℕ) (s : ℕ → ℝ) :
    (hankelPoly N s).natDegree ≤ N := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hr
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le r).trans hr)

/-- Degree bound `(hardDiskHankelPoly k).natDegree ≤ hankelOrder k`. -/
theorem natDegree_hardDiskHankelPoly_le (k : ℕ) :
    (hardDiskHankelPoly k).natDegree ≤ hankelOrder k :=
  natDegree_hankelPoly_le (hankelOrder k) (hankelMoment k)

/-! ### General Hankel Orthogonality and Lagrange Residue Moment-Matching Bridge -/

private lemma val_succAbove_eq {N : ℕ} (c : Fin (N + 1)) (k : Fin N) :
    (c.succAbove k : ℕ) = if (k : ℕ) < (c : ℕ) then (k : ℕ) else (k : ℕ) + 1 := by
  by_cases h : k.castSucc < c
  · have hk : (k : ℕ) < (c : ℕ) := h
    rw [Fin.succAbove_of_castSucc_lt c k h, ite_eq_left_iff.mpr fun hneg ↦ absurd hk hneg]; rfl
  · have hge : c ≤ k.castSucc := not_lt.mp h
    have hk : ¬ (k : ℕ) < (c : ℕ) := not_lt.mpr hge
    rw [Fin.succAbove_of_le_castSucc c k hge, ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hk]
    rfl

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

/-- Hankel orthogonality of the characteristic polynomial coefficients: for any sequence
`s : ℕ → ℝ`, degree `N : ℕ`, and index `j < N`,
`∑ r ∈ Finset.range (N + 1), ((-1 : ℝ) ^ (r + N) * (hankelMinor N s r).det) * s (r + j + 1) = 0`. -/
theorem hankelCoeff_orthogonal (N : ℕ) (s : ℕ → ℝ) {j : ℕ} (hj : j < N) :
    ∑ r ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ (r + N) * (hankelMinor N s r).det) * s (r + j + 1) = 0 := by
  let A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun r c ↦
    if (r : ℕ) = 0 then s ((c : ℕ) + j + 1) else s ((c : ℕ) + ((r : ℕ) - 1) + 1)
  have hrow_eq : A 0 = A ⟨j + 1, by omega⟩ := by
    ext c; simp [A]
  have hdet0 : A.det = 0 :=
    Matrix.det_zero_of_row_eq (by simp [Fin.ext_iff]) hrow_eq
  rw [Matrix.det_succ_row_zero A] at hdet0
  have hsub : ∀ c : Fin (N + 1),
      (A.submatrix Fin.succ c.succAbove).det = (hankelMinor N s (c : ℕ)).det := by
    intro c
    have hmat : A.submatrix Fin.succ c.succAbove = (hankelMinor N s (c : ℕ)).transpose := by
      ext i k
      rw [Matrix.submatrix_apply, Matrix.transpose_apply]
      dsimp only [hankelMinor, A]
      rw [Fin.val_succ, val_succAbove_eq]
      have hne : (i : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, Nat.add_sub_cancel]
    rw [hmat, Matrix.det_transpose]
  have hrow0 : ∀ c : Fin (N + 1), A 0 c = s ((c : ℕ) + j + 1) := fun _ ↦ rfl
  have hsum :
      (∑ c : Fin (N + 1), (-1 : ℝ) ^ (c : ℕ) * A 0 c *
        (A.submatrix Fin.succ c.succAbove).det) =
      (-1 : ℝ) ^ N * ∑ r ∈ Finset.range (N + 1),
        ((-1 : ℝ) ^ (r + N) * (hankelMinor N s r).det) * s (r + j + 1) := by
    simp_rw [hsub, hrow0]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦
      (-1 : ℝ) ^ r * s (r + j + 1) * (hankelMinor N s r).det) (N + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsign : (-1 : ℝ) ^ N * (-1 : ℝ) ^ (r + N) = (-1 : ℝ) ^ r := by
      rw [← pow_add, show N + (r + N) = r + 2 * N by ring, pow_add, pow_mul]
      norm_num
    calc
      (-1 : ℝ) ^ r * s (r + j + 1) * (hankelMinor N s r).det
        = ((-1 : ℝ) ^ N * (-1 : ℝ) ^ (r + N)) * s (r + j + 1) * (hankelMinor N s r).det := by
          rw [hsign]
      _ = (-1 : ℝ) ^ N * (((-1 : ℝ) ^ (r + N) * (hankelMinor N s r).det) * s (r + j + 1)) := by
          ring
  rw [hsum] at hdet0
  rcases mul_eq_zero.mp hdet0 with hpow | htarget
  · exact absurd hpow (pow_ne_zero N (by norm_num))
  · exact htarget

/-- Hankel orthogonality for the hard-disk characteristic coefficients `hankelCoeff k`:
for every order `k` and `j < hankelOrder k`,
`∑ r ∈ Finset.range (hankelOrder k + 1), hankelCoeff k r * hankelMoment k (r + j + 1) = 0`. -/
theorem hardDiskHankel_orthogonal (k : ℕ) {j : ℕ} (hj : j < hankelOrder k) :
    ∑ r ∈ Finset.range (hankelOrder k + 1),
      hankelCoeff k r * hankelMoment k (r + j + 1) = 0 := by
  simpa [hankelCoeff_def] using hankelCoeff_orthogonal (hankelOrder k) (hankelMoment k) hj

private lemma sum_range_telescoping_poly (a : ℝ) (r : ℕ) :
    ∑ m ∈ Finset.range r, Polynomial.C (a ^ (r - 1 - m)) *
        (Polynomial.X ^ (m + 1) - Polynomial.C a * Polynomial.X ^ m) =
      Polynomial.X ^ r - Polynomial.C (a ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hterm :
        ∀ m ∈ Finset.range r,
          Polynomial.C (a ^ (r - m)) *
              (Polynomial.X ^ (m + 1) - Polynomial.C a * Polynomial.X ^ m) =
            Polynomial.C a * (Polynomial.C (a ^ (r - 1 - m)) *
              (Polynomial.X ^ (m + 1) - Polynomial.C a * Polynomial.X ^ m)) := by
      intro m hm
      have hm_lt : m < r := Finset.mem_range.mp hm
      rw [show r - m = (r - 1 - m) + 1 by omega, pow_succ', map_mul, mul_assoc]
    have hsum :
        (∑ m ∈ Finset.range r,
          Polynomial.C (a ^ (r - m)) *
            (Polynomial.X ^ (m + 1) - Polynomial.C a * Polynomial.X ^ m)) =
        Polynomial.C a * (Polynomial.X ^ r - Polynomial.C (a ^ r)) := by
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih]
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, hsum, Nat.sub_self, pow_zero, map_one, one_mul,
      pow_succ, pow_succ, map_mul]
    ring

private lemma X_sub_C_mul_quotPoly (P : Polynomial ℝ) {N : ℕ} (hdeg : P.natDegree ≤ N)
    {a : ℝ} (ha : P.eval a = 0) :
    (Polynomial.X - Polynomial.C a) *
      (∑ m ∈ Finset.range N,
        Polynomial.C (∑ r ∈ Finset.Icc (m + 1) N, P.coeff r * a ^ (r - 1 - m)) *
          Polynomial.X ^ m) = P := by
  have h1 :
      (Polynomial.X - Polynomial.C a) *
        (∑ m ∈ Finset.range N,
          Polynomial.C (∑ r ∈ Finset.Icc (m + 1) N, P.coeff r * a ^ (r - 1 - m)) *
            Polynomial.X ^ m) =
      ∑ m ∈ Finset.range N, ∑ r ∈ Finset.range (N + 1),
        if m < r then Polynomial.C (P.coeff r) * (Polynomial.C (a ^ (r - 1 - m)) *
          (Polynomial.X ^ (m + 1) - Polynomial.C a * Polynomial.X ^ m)) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < N := Finset.mem_range.mp hm
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    have hinner :
        (∑ r ∈ Finset.Icc (m + 1) N,
          (Polynomial.X - Polynomial.C a) *
            (Polynomial.C (P.coeff r * a ^ (r - 1 - m)) * Polynomial.X ^ m)) =
        ∑ r ∈ Finset.Icc (m + 1) N,
          Polynomial.C (P.coeff r) * (Polynomial.C (a ^ (r - 1 - m)) *
            (Polynomial.X ^ (m + 1) - Polynomial.C a * Polynomial.X ^ m)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [map_mul, pow_succ]; ring
    rw [hinner, show Finset.Icc (m + 1) N = (Finset.range (N + 1)).filter (fun r ↦ m < r) by
      ext r; simp [Finset.mem_Icc, Finset.mem_range]; omega, Finset.sum_filter]
  rw [h1, Finset.sum_comm]
  have h2 :
      (∑ r ∈ Finset.range (N + 1), ∑ m ∈ Finset.range N,
        if m < r then Polynomial.C (P.coeff r) * (Polynomial.C (a ^ (r - 1 - m)) *
          (Polynomial.X ^ (m + 1) - Polynomial.C a * Polynomial.X ^ m)) else 0) =
      ∑ r ∈ Finset.range (N + 1),
        Polynomial.C (P.coeff r) * (Polynomial.X ^ r - Polynomial.C (a ^ r)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Finset.sum_filter, show (Finset.range N).filter (fun m ↦ m < r) = Finset.range r by
      ext m; simp [Finset.mem_range]; omega, ← Finset.mul_sum, sum_range_telescoping_poly]
  rw [h2]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← map_mul, ← map_sum]
  rw [← Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg),
    ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), ha, map_zero, sub_zero]

/-- General Hankel–Lagrange moment-matching theorem: if `A : Fin N → ℝ` are `N` pairwise
distinct nonzero roots of `hankelPoly N s` with `(hankelPoly N s).coeff N ≠ 0` and
`(hankelPoly N s).derivative.eval (A ℓ) ≠ 0`, then the Lagrange residue weights
`w ℓ = (hankelResidueNumPoly N s).eval (A ℓ) / (A ℓ * (hankelPoly N s).derivative.eval (A ℓ))`
reproduce all `2 * N` moments `∑ ℓ : Fin N, w ℓ * A ℓ ^ m = s m` (`1 ≤ m ≤ 2 * N`). -/
theorem hankel_moment_matching (N : ℕ) (s : ℕ → ℝ) (A : Fin N → ℝ)
    (hA_inj : Function.Injective A) (hA_ne : ∀ ℓ, A ℓ ≠ 0)
    (hroot : ∀ ℓ, (hankelPoly N s).eval (A ℓ) = 0)
    (hlead : (hankelPoly N s).coeff N ≠ 0)
    (hderiv : ∀ ℓ, (hankelPoly N s).derivative.eval (A ℓ) ≠ 0) :
    let w : Fin N → ℝ := fun ℓ ↦
      (hankelResidueNumPoly N s).eval (A ℓ) / (A ℓ * (hankelPoly N s).derivative.eval (A ℓ))
    ∀ m ∈ Finset.Icc 1 (2 * N), ∑ ℓ : Fin N, w ℓ * A ℓ ^ m = s m := by
  intro w m hm
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp at hm
  set P : Polynomial ℝ := hankelPoly N s
  have hP_deg : P.natDegree ≤ N := natDegree_hankelPoly_le N s
  let Q : Fin N → Polynomial ℝ := fun ℓ ↦
    ∑ m' ∈ Finset.range N,
      Polynomial.C (∑ r ∈ Finset.Icc (m' + 1) N, P.coeff r * A ℓ ^ (r - 1 - m')) *
        Polynomial.X ^ m'
  have hXQ : ∀ ℓ : Fin N, (Polynomial.X - Polynomial.C (A ℓ)) * Q ℓ = P := fun ℓ ↦
    X_sub_C_mul_quotPoly P hP_deg (hroot ℓ)
  have hQ_deg : ∀ ℓ : Fin N, (Q ℓ).natDegree ≤ N - 1 := by
    intro ℓ; refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m' hm' ↦ ?_
    have hm'_lt : m' < N := Finset.mem_range.mp hm'
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le m').trans (by omega))
  have hQ_ne : ∀ ℓ ℓ' : Fin N, ℓ' ≠ ℓ → (Q ℓ).eval (A ℓ') = 0 := by
    intro ℓ ℓ' hne
    have hev := congrArg (Polynomial.eval (A ℓ')) (hXQ ℓ)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, hroot ℓ'] at hev
    exact (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr (hA_inj.ne hne))
  have hQ_self : ∀ ℓ : Fin N, (Q ℓ).eval (A ℓ) = P.derivative.eval (A ℓ) := by
    intro ℓ
    have hder := congrArg Polynomial.derivative (hXQ ℓ)
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul] at hder
    have hev := congrArg (Polynomial.eval (A ℓ)) hder
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
    exact hev
  let L : Polynomial ℝ → ℝ := fun R ↦ ∑ m' ∈ Finset.range N, R.coeff m' * s (m' + 1)
  have hL_add : ∀ R₁ R₂ : Polynomial ℝ, L (R₁ + R₂) = L R₁ + L R₂ := fun R₁ R₂ ↦ by
    simp only [L, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  have hL_sum : ∀ (t : Finset (Fin N)) (f : Fin N → Polynomial ℝ),
      L (∑ i ∈ t, f i) = ∑ i ∈ t, L (f i) := by
    intro t f; classical induction t using Finset.induction with
    | empty => simp [L]
    | insert a t ha ih => rw [Finset.sum_insert ha, hL_add, ih, Finset.sum_insert ha]
  have hL_smul : ∀ (c : ℝ) (R : Polynomial ℝ), L (Polynomial.C c * R) = c * L R := by
    intro c R; simp only [L, Polynomial.coeff_C_mul, Finset.mul_sum]; refine Finset.sum_congr rfl
      fun m' _ ↦ by ring
  have hL_X_pow : ∀ j : ℕ, j < N → L (Polynomial.X ^ j) = s (j + 1) := by
    intro j hj; simp only [L, Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']; simp [hj]
  have hL_Q : ∀ ℓ : Fin N, L (Q ℓ) = (hankelResidueNumPoly N s).eval (A ℓ) := by
    intro ℓ
    have hcoeff_Q : ∀ m' < N,
        (Q ℓ).coeff m' = ∑ r ∈ Finset.Icc (m' + 1) N, P.coeff r * A ℓ ^ (r - 1 - m') := by
      intro m' hm'
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]; simp [hm']
    rw [hankelResidueNumPoly, eval_finset_sum]
    dsimp [L]
    refine Finset.sum_congr rfl fun m' hm' ↦ ?_
    rw [hcoeff_Q m' (Finset.mem_range.mp hm'), eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, P]
    ring
  have hbase : ∀ j : ℕ, j < N → ∑ ℓ : Fin N, w ℓ * A ℓ ^ (j + 1) = s (j + 1) := by
    intro j hj
    let D : Polynomial ℝ :=
      Polynomial.X ^ j - ∑ ℓ : Fin N, Polynomial.C (A ℓ ^ j / P.derivative.eval (A ℓ)) * Q ℓ
    have hD_zero : D = 0 := by
      by_contra hne
      have hD_deg : D.natDegree ≤ N - 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_X_pow_le j).trans (by omega))
          (Polynomial.natDegree_sum_le_of_forall_le _ _ fun ℓ _ ↦
            (Polynomial.natDegree_C_mul_le _ _).trans (hQ_deg ℓ)))
      have hsub_roots : Finset.univ.image A ⊆ D.roots.toFinset := by
        intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨ℓ', _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        dsimp [D]
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, eval_finset_sum]
        have hterm :
            ∀ ℓ ∈ Finset.univ, ℓ ≠ ℓ' →
              (Polynomial.C (A ℓ ^ j / P.derivative.eval (A ℓ)) * Q ℓ).eval (A ℓ') = 0 := by
          intro ℓ _ hne'
          rw [Polynomial.eval_mul, hQ_ne ℓ ℓ' hne'.symm, mul_zero]
        rw [Finset.sum_eq_single ℓ' hterm (fun hmem ↦ absurd (Finset.mem_univ ℓ') hmem),
          Polynomial.eval_mul, Polynomial.eval_C, hQ_self ℓ',
          div_mul_cancel₀ _ (hderiv ℓ'), sub_self]
      have hcard_le : (Finset.univ.image A).card ≤ D.natDegree :=
        (Finset.card_le_card hsub_roots).trans
          ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' D))
      rw [Finset.card_image_of_injective _ hA_inj, Finset.card_univ, Fintype.card_fin] at hcard_le
      omega
    have hpoly_eq :
        Polynomial.X ^ j =
          ∑ ℓ : Fin N, Polynomial.C (A ℓ ^ j / P.derivative.eval (A ℓ)) * Q ℓ :=
      sub_eq_zero.mp hD_zero
    have hL_eq := congrArg L hpoly_eq
    rw [hL_X_pow j hj, hL_sum] at hL_eq
    rw [hL_eq]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hL_smul, hL_Q ℓ]; dsimp [w, P]
    have hA0 : A ℓ ≠ 0 := hA_ne ℓ
    rw [pow_succ]; field_simp [hA0, hderiv ℓ]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [Finset.mem_Icc] at hm
    by_cases hmN : m ≤ N
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      exact hbase j (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, m = N + j + 1 := ⟨m - N - 1, by omega⟩
      have hj : j < N := by omega
      have hrec_sum :
          ∑ r ∈ Finset.range (N + 1), P.coeff r * (∑ ℓ : Fin N, w ℓ * A ℓ ^ (r + j + 1)) = 0 := by
        have hswap :
            (∑ r ∈ Finset.range (N + 1), P.coeff r * (∑ ℓ : Fin N, w ℓ * A ℓ ^ (r + j + 1))) =
              ∑ ℓ : Fin N, (w ℓ * A ℓ ^ (j + 1)) * P.eval (A ℓ) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg), Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [show r + j + 1 = (j + 1) + r by omega, pow_add]; ring
        rw [hswap]; exact Finset.sum_eq_zero fun ℓ _ ↦ by rw [hroot ℓ, mul_zero]
      rw [Finset.sum_range_succ] at hrec_sum
      have hih_sum :
          (∑ r ∈ Finset.range N, P.coeff r * (∑ ℓ : Fin N, w ℓ * A ℓ ^ (r + j + 1))) =
            ∑ r ∈ Finset.range N, P.coeff r * s (r + j + 1) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrN : r < N := Finset.mem_range.mp hr
        rw [ih (r + j + 1) (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      have horth := hankelCoeff_orthogonal N s hj
      rw [Finset.sum_range_succ] at horth
      have horth' :
          (∑ r ∈ Finset.range N, P.coeff r * s (r + j + 1)) + P.coeff N * s (N + j + 1) = 0 := by
        have h1 : (∑ r ∈ Finset.range N, P.coeff r * s (r + j + 1)) =
            ∑ r ∈ Finset.range N,
              ((-1 : ℝ) ^ (r + N) * (hankelMinor N s r).det) * s (r + j + 1) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrN : r ≤ N := (Finset.mem_range.mp hr).le
          rw [coeff_hankelPoly, ite_eq_left_iff.mpr fun hnot ↦ absurd hrN hnot]
        have h2 : P.coeff N = (-1 : ℝ) ^ (N + N) * (hankelMinor N s N).det := by
          rw [coeff_hankelPoly, ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot]
        rw [h1, h2]; exact horth
      rw [hih_sum] at hrec_sum
      have hdiff : P.coeff N * (∑ ℓ : Fin N, w ℓ * A ℓ ^ (N + j + 1) - s (N + j + 1)) = 0 := by
        linear_combination hrec_sum - horth'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hlead)

private lemma odd_hankel_moment_matching_aux (N : ℕ) (c s : ℕ → ℝ)
    (hs : ∀ m, s m = c (m + 1) - c m) (A : Fin N → ℝ)
    (hA_inj : Function.Injective A) (hA_ne0 : ∀ ℓ, A ℓ ≠ 0) (hA_ne1 : ∀ ℓ, A ℓ ≠ 1)
    (hroot : ∀ ℓ, (hankelPoly N s).eval (A ℓ) = 0)
    (hlead : (hankelPoly N s).coeff N ≠ 0)
    (hderiv : ∀ ℓ, (hankelPoly N s).derivative.eval (A ℓ) ≠ 0) :
    let n : Fin N → ℝ := fun ℓ ↦
      (hankelResidueNumPoly N s).eval (A ℓ) /
        (A ℓ * (A ℓ - 1) * (hankelPoly N s).derivative.eval (A ℓ))
    let n₀ : ℝ := c 1 - ∑ ℓ : Fin N, n ℓ * A ℓ
    ∀ m ∈ Finset.Icc 1 (2 * N + 1), n₀ * (1 : ℝ) ^ m + ∑ ℓ : Fin N, n ℓ * A ℓ ^ m = c m := by
  intro n n₀ m hm
  have hshifted := hankel_moment_matching N s A hA_inj hA_ne0 hroot hlead hderiv
  have hstep : ∀ k ∈ Finset.Icc 1 (2 * N),
      ∑ ℓ : Fin N, n ℓ * A ℓ ^ (k + 1) - ∑ ℓ : Fin N, n ℓ * A ℓ ^ k = c (k + 1) - c k := by
    intro k hk
    have hk_eq :
        (∑ ℓ : Fin N,
          ((hankelResidueNumPoly N s).eval (A ℓ) /
            (A ℓ * (hankelPoly N s).derivative.eval (A ℓ))) * A ℓ ^ k) = c (k + 1) - c k := by
      simpa only [hs k] using hshifted k hk
    rw [← hk_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    dsimp [n]
    have h0 : A ℓ ≠ 0 := hA_ne0 ℓ
    have h1 : A ℓ - 1 ≠ 0 := sub_ne_zero.mpr (hA_ne1 ℓ)
    have hd : (hankelPoly N s).derivative.eval (A ℓ) ≠ 0 := hderiv ℓ
    rw [pow_succ]; field_simp [h0, h1, hd]
  rw [Finset.mem_Icc] at hm
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hr : r ≤ 2 * N := by omega
  clear hm
  induction r with
  | zero => simp [n₀]
  | succ r ih =>
    have ih' := ih (by omega)
    have hs' := hstep (r + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simp only [one_pow, mul_one] at ih' ⊢
    linear_combination ih' + hs'

/-- Odd-order Hankel–Lagrange cumulant-matching theorem: for shifted cumulant moments
`s m = c (m + 1) - c m` and `N` pairwise distinct roots `A : Fin N → ℝ` of `hankelPoly N s`
avoiding `0` and `1` with `(hankelPoly N s).coeff N ≠ 0` and
`(hankelPoly N s).derivative.eval (A ℓ) ≠ 0`, setting
`n ℓ = (hankelResidueNumPoly N s).eval (A ℓ) /`
`  (A ℓ * (A ℓ - 1) * (hankelPoly N s).derivative.eval (A ℓ))`
and `n₀ = c 1 - ∑ ℓ : Fin N, n ℓ * A ℓ` reproduces all `2 * N + 1` cumulants
`n₀ * (1 : ℝ) ^ m + ∑ ℓ : Fin N, n ℓ * A ℓ ^ m = c m` (`1 ≤ m ≤ 2 * N + 1`). -/
theorem odd_hankel_moment_matching (N : ℕ) (c : ℕ → ℝ) (A : Fin N → ℝ)
    (hA_inj : Function.Injective A) (hA_ne0 : ∀ ℓ, A ℓ ≠ 0) (hA_ne1 : ∀ ℓ, A ℓ ≠ 1)
    (hroot : ∀ ℓ, (hankelPoly N (fun m ↦ c (m + 1) - c m)).eval (A ℓ) = 0)
    (hlead : (hankelPoly N (fun m ↦ c (m + 1) - c m)).coeff N ≠ 0)
    (hderiv : ∀ ℓ, (hankelPoly N (fun m ↦ c (m + 1) - c m)).derivative.eval (A ℓ) ≠ 0) :
    let s : ℕ → ℝ := fun m ↦ c (m + 1) - c m
    let n : Fin N → ℝ := fun ℓ ↦
      (hankelResidueNumPoly N s).eval (A ℓ) /
        (A ℓ * (A ℓ - 1) * (hankelPoly N s).derivative.eval (A ℓ))
    let n₀ : ℝ := c 1 - ∑ ℓ : Fin N, n ℓ * A ℓ
    ∀ m ∈ Finset.Icc 1 (2 * N + 1), n₀ * (1 : ℝ) ^ m + ∑ ℓ : Fin N, n ℓ * A ℓ ^ m = c m :=
  odd_hankel_moment_matching_aux N c (fun m ↦ c (m + 1) - c m) (fun _ ↦ rfl)
    A hA_inj hA_ne0 hA_ne1 hroot hlead hderiv

end Papers.arxiv_2503_23386
