module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "$d$-orthogonal polynomials,
   Fuss-Catalan matrices and lattice paths", arXiv:2505.16718, https://arxiv.org/abs/2505.16718.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Papers.arxiv_2505_16718.RiordanCharacterization

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Almost-Riordan Groups and Merlini–He Matrix Characterization

This module formalizes the remaining portions of Section 2 of Paul Barry, *$d$-orthogonal
polynomials, Fuss-Catalan matrices and lattice paths* (`arXiv:2505.16718v1`), under standard Lean
axioms: general order-`m` almost-Riordan arrays (`AlmostRiordanArray R m`), their group
laws, the proper subgroup embedding of the Riordan group (`ofRiordanHom`), Merlini–He matrix
characterization (`HasMatrixRecurrence`, Theorem 8), and the colored lattice-path quadratic
functional equation.

## Main declarations

- **Almost-Riordan groups**: `Papers.arxiv_2505_16718.AlmostRiordanArray`,
  `Papers.arxiv_2505_16718.FirstOrderAlmostRiordan`,
  `Papers.arxiv_2505_16718.SecondOrderAlmostRiordan`,
  `Papers.arxiv_2505_16718.AlmostRiordanArray.instGroup`,
  `Papers.arxiv_2505_16718.AlmostRiordanArray.ofRiordanHom`,
  `Papers.arxiv_2505_16718.exists_almostRiordanArray_not_riordan_int`.
- **Merlini–He matrix characterization and colored lattice paths**:
  `Papers.arxiv_2505_16718.HasMatrixRecurrence`,
  `Papers.arxiv_2505_16718.merliniHeRowSumSeries`,
  `Papers.arxiv_2505_16718.riordanArray_hasMatrixRecurrence_iff`,
  `Papers.arxiv_2505_16718.exists_riordanArray_iff_hasMatrixRecurrence`,
  `Papers.arxiv_2505_16718.coloredLatticePath_quadratic_closedForm`,
  `Papers.arxiv_2505_16718.coloredLatticePath_riordanArray_f_closedForm`.

## Source correspondence

- Section 2, lines 195–196: `AlmostRiordanArray`, `FirstOrderAlmostRiordan`,
  `SecondOrderAlmostRiordan`, `AlmostRiordanArray.instGroup`, `AlmostRiordanArray.ofRiordanHom`,
  `exists_almostRiordanArray_not_riordan_int`, `exists_firstOrderAlmostRiordan_not_riordan_int`,
  `exists_secondOrderAlmostRiordan_not_riordan_int`.
- Section 2, lines 235–265 (Theorem 8): `HasMatrixRecurrence`, `merliniHeRowSumSeries`,
  `f_eq_merliniHe_of_hasMatrixRecurrence`, `hasMatrixRecurrence_of_f_eq_merliniHe`,
  `riordanArray_hasMatrixRecurrence_iff`, `exists_riordanArray_iff_hasMatrixRecurrence`,
  `coloredLatticePath_quadratic_closedForm`, `coloredLatticePath_riordanArray_f_closedForm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_16718

open scoped PowerSeries

/-! ### 1. Almost-Riordan Arrays of General, First, and Second Order -/

section AlmostRiordan

/-- An almost-Riordan array of order `m : ℕ` over a commutative ring `R`: a lower-triangular
infinite matrix whose first `m` columns `j < m` have power-series generating functions `cols j`
with `[Xⁿ](cols j) = 0` for `n < j` and unit diagonal entry `[Xʲ](cols j)`, and whose shifted
block `(M (n + m) (k + m))_{n, k ≥ 0}` is a proper Riordan array `core`. -/
@[ext]
structure AlmostRiordanArray (R : Type*) [CommRing R] (m : ℕ) where
  /-- Generating series of the initial `m` columns (`j < m`). -/
  cols : Fin m → R⟦X⟧
  /-- Lower-triangularity of each initial column: `[Xⁿ](cols j) = 0` for `n < j`. -/
  coeff_lt_cols : ∀ j : Fin m, ∀ n < j.1, PowerSeries.coeff n (cols j) = 0
  /-- Invertibility of the diagonal entry `[Xʲ](cols j)` for each initial column. -/
  isUnit_diag_cols : ∀ j : Fin m, IsUnit (PowerSeries.coeff j.1 (cols j))
  /-- Embedded proper Riordan array occupying rows and columns `≥ m`. -/
  core : Combinatorics.RiordanArray R

/-- An almost-Riordan array of the first order `(a(X); g(X), f(X))` (`m = 1`). -/
abbrev FirstOrderAlmostRiordan (R : Type*) [CommRing R] : Type _ :=
  AlmostRiordanArray R 1

/-- An almost-Riordan array of the second order (`m = 2`). -/
abbrev SecondOrderAlmostRiordan (R : Type*) [CommRing R] : Type _ :=
  AlmostRiordanArray R 2

namespace FirstOrderAlmostRiordan

/-- Smart constructor for a first-order almost-Riordan array `(a(X); g(X), f(X))` from a single
column-`0` series `a` with unit constant coefficient and an embedded Riordan array `core`. -/
def mkOfSeries {R : Type*} [CommRing R] (a : R⟦X⟧)
    (ha : IsUnit (PowerSeries.constantCoeff a)) (core : Combinatorics.RiordanArray R) :
    FirstOrderAlmostRiordan R where
  cols := ![a]
  coeff_lt_cols j n hn := by
    have hj : j.1 = 0 := Fin.eq_zero j ▸ rfl
    omega
  isUnit_diag_cols j := by
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using ha
  core := core

end FirstOrderAlmostRiordan

namespace AlmostRiordanArray

variable {R : Type*} [CommRing R]

/-- Matrix representation of an order-`m` almost-Riordan array `A : AlmostRiordanArray R m`. -/
noncomputable def toMatrix {m : ℕ} (A : AlmostRiordanArray R m) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦
    if hk : k < m then PowerSeries.coeff n (A.cols ⟨k, hk⟩)
    else if _ : m ≤ n then A.core.entry (n - m) (k - m)
    else 0

/-- Unfolding formula for `AlmostRiordanArray.toMatrix`. -/
theorem toMatrix_def {m : ℕ} (A : AlmostRiordanArray R m) :
    A.toMatrix = Matrix.of fun n k ↦
      if hk : k < m then PowerSeries.coeff n (A.cols ⟨k, hk⟩)
      else if _ : m ≤ n then A.core.entry (n - m) (k - m)
      else 0 :=
  rfl

/-- Entry evaluation in the initial `m` columns of `A.toMatrix`. -/
@[simp]
theorem toMatrix_apply_of_lt {m : ℕ} (A : AlmostRiordanArray R m) (n : ℕ) {k : ℕ} (hk : k < m) :
    A.toMatrix n k = PowerSeries.coeff n (A.cols ⟨k, hk⟩) := by
  simp [toMatrix_def, hk]

/-- Entry evaluation in the embedded Riordan block of `A.toMatrix` (`m ≤ n`, `m ≤ k`). -/
@[simp]
theorem toMatrix_apply_add {m : ℕ} (A : AlmostRiordanArray R m) (n k : ℕ) :
    A.toMatrix (n + m) (k + m) = A.core.entry n k := by
  have hk : ¬k + m < m := by omega
  have hn : m ≤ n + m := Nat.le_add_left m n
  simp [toMatrix_def, hk, hn]

/-- Vanishing above the `m × m` top-left corner (`n < m ≤ k`). -/
theorem toMatrix_apply_eq_zero_of_lt_of_le {m : ℕ} (A : AlmostRiordanArray R m) {n k : ℕ}
    (hn : n < m) (hk : m ≤ k) : A.toMatrix n k = 0 := by
  have hnk : ¬k < m := not_lt_of_ge hk
  have hmn : ¬m ≤ n := not_le_of_gt hn
  simp [toMatrix_def, hnk, hmn]

/-- Lower-triangularity of `A.toMatrix` for every order-`m` almost-Riordan array `A`. -/
theorem isLowerTriangular_toMatrix {m : ℕ} (A : AlmostRiordanArray R m) :
    A.toMatrix.IsLowerTriangular := by
  intro n k hnk
  have hnk' : n < k := OrderDual.toDual_lt_toDual.mp hnk
  by_cases hk : k < m
  · rw [A.toMatrix_apply_of_lt n hk]
    exact A.coeff_lt_cols ⟨k, hk⟩ n hnk'
  · by_cases hn : n < m
    · exact A.toMatrix_apply_eq_zero_of_lt_of_le hn (le_of_not_gt hk)
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hk)
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
      rw [A.toMatrix_apply_add]
      exact A.core.entry_eq_zero_of_lt (by omega)

/-- Diagonal entries of `A.toMatrix` are units in `R`. -/
theorem isUnit_toMatrix_diag {m : ℕ} (A : AlmostRiordanArray R m) (n : ℕ) :
    IsUnit (A.toMatrix n n) := by
  by_cases hn : n < m
  · rw [A.toMatrix_apply_of_lt n hn]
    exact A.isUnit_diag_cols ⟨n, hn⟩
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
    rw [A.toMatrix_apply_add]
    exact A.core.isUnit_entry_diag n'

/-- Injectivity of `AlmostRiordanArray.toMatrix`. -/
theorem toMatrix_injective {m : ℕ} : Function.Injective (toMatrix (R := R) (m := m)) := by
  intro A B h
  have hcore : A.core = B.core := by
    refine Combinatorics.RiordanArray.toMatrix_injective ?_
    ext n k
    have hnk := congrArg (fun M : Matrix ℕ ℕ R ↦ M (n + m) (k + m)) h
    simpa only [toMatrix_apply_add, Combinatorics.RiordanArray.toMatrix_apply] using hnk
  ext j n
  · have hn := congrArg (fun M : Matrix ℕ ℕ R ↦ M n j.1) h
    simpa only [toMatrix_apply_of_lt _ n j.isLt] using hn
  · rw [hcore]
  · rw [hcore]

private theorem ltMul_toMatrix_block_eq {m : ℕ} (A B : AlmostRiordanArray R m) (n k : ℕ) :
    (A.toMatrix.ltMul B.toMatrix) (n + m) (k + m) = (A.core * B.core).entry n k := by
  rw [Matrix.ltMul_apply, show n + m + 1 = m + (n + 1) by omega, Finset.sum_range_add]
  have hhead : ∑ r ∈ Finset.range m, A.toMatrix (n + m) r * B.toMatrix r (k + m) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [B.toMatrix_apply_eq_zero_of_lt_of_le (Finset.mem_range.mp hr) (Nat.le_add_left m k),
        mul_zero]
  rw [hhead, zero_add, ← Combinatorics.RiordanArray.toMatrix_apply,
    Combinatorics.RiordanArray.toMatrix_mul, Matrix.ltMul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [add_comm m r, A.toMatrix_apply_add, B.toMatrix_apply_add,
    Combinatorics.RiordanArray.toMatrix_apply, Combinatorics.RiordanArray.toMatrix_apply]

private theorem ltMul_toMatrix_col_eq {m : ℕ} (A B : AlmostRiordanArray R m) (j : Fin m)
    (n : ℕ) :
    PowerSeries.coeff n
        ((∑ r : Fin m, PowerSeries.coeff r.1 (B.cols j) • A.cols r) +
          PowerSeries.X ^ m *
            (A.core.g *
              (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + m) (B.cols j)).subst A.core.f)) =
      (A.toMatrix.ltMul B.toMatrix) n j.1 := by
  let tail : R⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + m) (B.cols j)
  have hhead :
      PowerSeries.coeff n (∑ r : Fin m, PowerSeries.coeff r.1 (B.cols j) • A.cols r) =
        ∑ r ∈ Finset.range (min m (n + 1)), A.toMatrix n r * B.toMatrix r j.1 := by
    rw [map_sum]
    simp_rw [PowerSeries.coeff_smul, smul_eq_mul]
    have hmin :
        (∑ r : Fin m, PowerSeries.coeff r.1 (B.cols j) * PowerSeries.coeff n (A.cols r)) =
          ∑ r : Fin m, if r.1 < n + 1 then A.toMatrix n r.1 * B.toMatrix r.1 j.1 else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [B.toMatrix_apply_of_lt r.1 j.isLt, A.toMatrix_apply_of_lt n r.isLt]
      split_ifs with hr
      · ring
      · rw [A.coeff_lt_cols r n (by omega), mul_zero]
    rw [hmin, ← Finset.sum_filter]
    have heq : (Finset.univ.filter fun r : Fin m ↦ r.1 < n + 1).image Fin.val =
        Finset.range (min m (n + 1)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, lt_min_iff]
      exact ⟨fun ⟨⟨x, hx⟩, hxn, hxx⟩ ↦ hxx ▸ ⟨hx, hxn⟩,
        fun ⟨hx, hxn⟩ ↦ ⟨⟨x, hx⟩, hxn, rfl⟩⟩
    rw [← heq, Finset.sum_image (fun a _ b _ h ↦ Fin.ext h)]
  have htail :
      PowerSeries.coeff n (PowerSeries.X ^ m * (A.core.g * tail.subst A.core.f)) =
        if hmn : m ≤ n then
          ∑ r ∈ Finset.range (n - m + 1), A.core.entry (n - m) r * B.toMatrix (r + m) j.1
        else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hmn
    · rw [← A.core.ltMulVec_toMatrix_apply tail (n - m)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [PowerSeries.coeff_mk, B.toMatrix_apply_of_lt (r + m) j.isLt]
    · rfl
  rw [map_add, hhead, htail]
  by_cases hmn : m ≤ n
  · rw [dite_eq_left hmn, show min m (n + 1) = m by omega]
    conv_rhs => rw [Matrix.ltMul_apply, show n + 1 = m + (n - m + 1) by omega, Finset.sum_range_add]
    refine congrArg (fun t ↦ (∑ r ∈ Finset.range m, A.toMatrix n r * B.toMatrix r j.1) + t)
      (Finset.sum_congr rfl fun r _ ↦ ?_)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hmn
    rw [hd, Nat.add_sub_cancel, add_comm m r, A.toMatrix_apply_add,
      B.toMatrix_apply_of_lt (r + m) j.isLt]
  · rw [dite_eq_right hmn, add_zero, show min m (n + 1) = n + 1 by omega, Matrix.ltMul_apply]

/-- Multiplication on `AlmostRiordanArray R m`, corresponding to `Matrix.ltMul`. -/
noncomputable def mul {m : ℕ} (A B : AlmostRiordanArray R m) : AlmostRiordanArray R m where
  cols j :=
    (∑ r : Fin m, PowerSeries.coeff r.1 (B.cols j) • A.cols r) +
      PowerSeries.X ^ m *
        (A.core.g * (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + m) (B.cols j)).subst A.core.f)
  coeff_lt_cols j n hnj := by
    have hcol := ltMul_toMatrix_col_eq A B j n
    change PowerSeries.coeff n _ = (A.toMatrix.ltMul B.toMatrix) n j.1 at hcol
    rw [hcol, Matrix.ltMul_apply]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrj : r < j.1 := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hnj
    rw [B.toMatrix_apply_of_lt r j.isLt, B.coeff_lt_cols j r hrj, mul_zero]
  isUnit_diag_cols j := by
    have hdiag : (A.toMatrix.ltMul B.toMatrix) j.1 j.1 =
        A.toMatrix j.1 j.1 * B.toMatrix j.1 j.1 := by
      rw [Matrix.ltMul_apply, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      intro r hr
      rw [B.isLowerTriangular_toMatrix (OrderDual.toDual_lt_toDual.mpr (Finset.mem_range.mp hr)),
        mul_zero]
    have hcol := ltMul_toMatrix_col_eq A B j j.1
    change PowerSeries.coeff j.1 _ = (A.toMatrix.ltMul B.toMatrix) j.1 j.1 at hcol
    rw [hcol, hdiag]
    exact (A.isUnit_toMatrix_diag j.1).mul (B.isUnit_toMatrix_diag j.1)
  core := A.core * B.core

/-- Identity element of `AlmostRiordanArray R m`, representing `1 : Matrix ℕ ℕ R`. -/
noncomputable def one (m : ℕ) : AlmostRiordanArray R m where
  cols j := PowerSeries.X ^ j.1
  coeff_lt_cols j n hnj := by rw [PowerSeries.coeff_X_pow, ite_eq_right (ne_of_lt hnj)]
  isUnit_diag_cols j := by rw [PowerSeries.coeff_X_pow, ite_eq_left rfl]; exact isUnit_one
  core := 1

/-- Inverse of an order-`m` almost-Riordan array, representing `ltInv A.toMatrix`. -/
noncomputable def inv {m : ℕ} (A : AlmostRiordanArray R m) : AlmostRiordanArray R m where
  cols j := PowerSeries.mk fun n ↦
    ltInv A.toMatrix A.isLowerTriangular_toMatrix A.isUnit_toMatrix_diag n j.1
  coeff_lt_cols j n hnj := by
    rw [PowerSeries.coeff_mk]
    exact ltInv_eq_zero_of_lt A.toMatrix A.isLowerTriangular_toMatrix A.isUnit_toMatrix_diag hnj
  isUnit_diag_cols j := by
    rw [PowerSeries.coeff_mk]
    exact isUnit_ltInv_diag A.toMatrix A.isLowerTriangular_toMatrix A.isUnit_toMatrix_diag j.1
  core := A.core⁻¹

/-- Multiplication on `AlmostRiordanArray R m`, corresponding to `Matrix.ltMul`. -/
noncomputable instance instMul {m : ℕ} : Mul (AlmostRiordanArray R m) where
  mul := mul

/-- Identity element on `AlmostRiordanArray R m`, corresponding to `1 : Matrix ℕ ℕ R`. -/
noncomputable instance instOne {m : ℕ} : One (AlmostRiordanArray R m) where
  one := one m

/-- Inverse on `AlmostRiordanArray R m`, corresponding to `ltInv`. -/
noncomputable instance instInv {m : ℕ} : Inv (AlmostRiordanArray R m) where
  inv := inv

/-- Inhabited instance on `AlmostRiordanArray R m`. -/
noncomputable instance instInhabited {m : ℕ} : Inhabited (AlmostRiordanArray R m) := ⟨1⟩

private theorem one_def' {m : ℕ} : (1 : AlmostRiordanArray R m) = one m := rfl
private theorem mul_def' {m : ℕ} (A B : AlmostRiordanArray R m) : A * B = mul A B := rfl
private theorem inv_def' {m : ℕ} (A : AlmostRiordanArray R m) : A⁻¹ = inv A := rfl

/-- Matrix representation of the identity almost-Riordan array is `1`. -/
@[simp]
theorem toMatrix_one {m : ℕ} : (1 : AlmostRiordanArray R m).toMatrix = 1 := by
  ext n k
  rw [Matrix.one_apply]
  by_cases hk : k < m
  · simp [one_def', one, toMatrix_apply_of_lt _ n hk, PowerSeries.coeff_X_pow]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hk)
    by_cases hn : n < m
    · simp [toMatrix_apply_eq_zero_of_lt_of_le _ hn (Nat.le_add_left m k'),
        show n ≠ k' + m by omega]
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hn)
      rw [toMatrix_apply_add]
      simp [one_def', one, Combinatorics.RiordanArray.entry_def, PowerSeries.coeff_X_pow]

/-- Matrix representation of a product of order-`m` almost-Riordan arrays is `Matrix.ltMul`. -/
@[simp]
theorem toMatrix_mul {m : ℕ} (A B : AlmostRiordanArray R m) :
    (A * B).toMatrix = A.toMatrix.ltMul B.toMatrix := by
  ext n k
  by_cases hk : k < m
  · rw [toMatrix_apply_of_lt _ n hk, mul_def']
    exact ltMul_toMatrix_col_eq A B ⟨k, hk⟩ n
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hk)
    by_cases hn : n < m
    · rw [toMatrix_apply_eq_zero_of_lt_of_le _ hn (Nat.le_add_left m k'), Matrix.ltMul_apply]
      refine (Finset.sum_eq_zero fun r hr ↦ ?_).symm
      rw [B.toMatrix_apply_eq_zero_of_lt_of_le
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hn)
        (Nat.le_add_left m k'), mul_zero]
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hn)
      rw [toMatrix_apply_add, mul_def']
      exact (ltMul_toMatrix_block_eq A B n' k').symm

/-- Matrix representation of the inverse of an order-`m` almost-Riordan array is `ltInv`. -/
@[simp]
theorem toMatrix_inv {m : ℕ} (A : AlmostRiordanArray R m) :
    (A⁻¹).toMatrix = ltInv A.toMatrix A.isLowerTriangular_toMatrix A.isUnit_toMatrix_diag := by
  let L := ltInv A.toMatrix A.isLowerTriangular_toMatrix A.isUnit_toMatrix_diag
  have hL : L.IsLowerTriangular :=
    isLowerTriangular_ltInv A.toMatrix A.isLowerTriangular_toMatrix A.isUnit_toMatrix_diag
  have hblock : ∀ n k : ℕ, L (n + m) (k + m) = (A.core⁻¹).entry n k := by
    have hmul := self_ltMul_ltInv A.toMatrix A.isLowerTriangular_toMatrix A.isUnit_toMatrix_diag
    have hLmul : A.core.toMatrix.ltMul (Matrix.of fun i j ↦ L (i + m) (j + m)) = 1 := by
      ext n k
      have h := congrArg (fun M : Matrix ℕ ℕ R ↦ M (n + m) (k + m)) hmul
      rw [Matrix.ltMul_apply, show n + m + 1 = m + (n + 1) by omega, Finset.sum_range_add] at h
      have hzero : ∑ r ∈ Finset.range m, A.toMatrix (n + m) r * L r (k + m) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          rw [hL (OrderDual.toDual_lt_toDual.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr)
            (Nat.le_add_left m k))), mul_zero]
      rw [hzero, zero_add] at h
      rw [Matrix.ltMul_apply]
      have hlhs : ∑ x ∈ Finset.range (n + 1),
          A.core.toMatrix n x * (Matrix.of fun i j ↦ L (i + m) (j + m)) x k =
          ∑ x ∈ Finset.range (n + 1), A.toMatrix (n + m) (m + x) * L (m + x) (k + m) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [Matrix.of_apply, add_comm m x, A.toMatrix_apply_add,
            Combinatorics.RiordanArray.toMatrix_apply]
      rw [hlhs, h, Matrix.one_apply, Matrix.one_apply]
      simp [Nat.add_right_cancel_iff]
    have hsub := (eq_ltInv_of_ltMul_eq_one A.core.isLowerTriangular_toMatrix
      A.core.isUnit_entry_diag hLmul).trans (ltInv_toMatrix A.core)
    intro n k
    simpa only [Matrix.of_apply, Combinatorics.RiordanArray.toMatrix_apply] using
      congrArg (fun M : Matrix ℕ ℕ R ↦ M n k) hsub
  ext n k
  by_cases hk : k < m
  · simp [inv_def', inv, toMatrix_apply_of_lt _ n hk]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hk)
    by_cases hn : n < m
    · rw [toMatrix_apply_eq_zero_of_lt_of_le _ hn (Nat.le_add_left m k')]
      exact (hL (OrderDual.toDual_lt_toDual.mpr (by omega))).symm
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hn)
      rw [toMatrix_apply_add]
      exact (hblock n' k').symm

/-- Group structure on order-`m` almost-Riordan arrays over `R` (in particular yielding
`Group (FirstOrderAlmostRiordan R)` and `Group (SecondOrderAlmostRiordan R)`). -/
noncomputable instance instGroup {m : ℕ} : Group (AlmostRiordanArray R m) where
  mul_assoc A B C := toMatrix_injective <| by
    simp only [toMatrix_mul]; exact B.isLowerTriangular_toMatrix.ltMul_assoc
  one_mul A := toMatrix_injective <| by
    simp only [toMatrix_mul, toMatrix_one]; exact Matrix.IsLowerTriangular.one_ltMul _
  mul_one A := toMatrix_injective <| by
    simp only [toMatrix_mul, toMatrix_one]; exact A.isLowerTriangular_toMatrix.ltMul_one
  inv_mul_cancel A := toMatrix_injective <| by
    simp only [toMatrix_mul, toMatrix_inv, toMatrix_one]
    exact ltInv_ltMul_self A.toMatrix A.isLowerTriangular_toMatrix A.isUnit_toMatrix_diag
  npow := npowRec
  zpow := zpowRec

/-- Embed a proper Riordan array `D : Combinatorics.RiordanArray R` as an order-`m`
almost-Riordan array. -/
noncomputable def ofRiordan (m : ℕ) (D : Combinatorics.RiordanArray R) :
    AlmostRiordanArray R m where
  cols j := D.g * D.f ^ j.1
  coeff_lt_cols j n hnj := D.entry_eq_zero_of_lt hnj
  isUnit_diag_cols j := D.isUnit_entry_diag j.1
  core :=
    { g := D.g * PowerSeries.shift D.f ^ m
      f := D.f
      isUnit_constantCoeff_g := by
        rw [map_mul, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply D.f.shift,
          PowerSeries.coeff_shift, zero_add]
        exact D.isUnit_constantCoeff_g.mul (D.isUnit_coeff_one_f.pow m)
      constantCoeff_f := D.constantCoeff_f
      isUnit_coeff_one_f := D.isUnit_coeff_one_f }

private theorem toMatrix_ofRiordan_aux {m : ℕ} (D : Combinatorics.RiordanArray R) :
    (ofRiordan m D).toMatrix = D.toMatrix := by
  ext n k
  by_cases hk : k < m
  · simp [ofRiordan, toMatrix_apply_of_lt _ n hk, Combinatorics.RiordanArray.entry_def]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hk)
    by_cases hn : n < m
    · rw [toMatrix_apply_eq_zero_of_lt_of_le _ hn (Nat.le_add_left m k')]
      exact (D.entry_eq_zero_of_lt (by omega)).symm
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hn)
      rw [toMatrix_apply_add, Combinatorics.RiordanArray.toMatrix_apply]
      change PowerSeries.coeff n' ((D.g * PowerSeries.shift D.f ^ m) * D.f ^ k') =
        D.entry (n' + m) (k' + m)
      rw [Combinatorics.RiordanArray.entry_def]
      conv_rhs => rw [← PowerSeries.X_mul_shift_of_constantCoeff_zero D.constantCoeff_f]
      have hpow : D.g * ((PowerSeries.X * PowerSeries.shift D.f) ^ (k' + m)) =
          PowerSeries.X ^ m * ((D.g * PowerSeries.shift D.f ^ m) *
            (PowerSeries.X * PowerSeries.shift D.f) ^ k') := by
        rw [pow_add, mul_pow, mul_pow]; ring
      rw [hpow, PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left m n'),
        Nat.add_sub_cancel, PowerSeries.X_mul_shift_of_constantCoeff_zero D.constantCoeff_f]

/-- Group embedding `Combinatorics.RiordanArray R →* AlmostRiordanArray R m` preserving infinite
matrix representations (`(ofRiordanHom m D).toMatrix = D.toMatrix`). -/
noncomputable def ofRiordanHom (m : ℕ) :
    Combinatorics.RiordanArray R →* AlmostRiordanArray R m where
  toFun := ofRiordan m
  map_one' := toMatrix_injective <| by
    change (ofRiordan m 1).toMatrix = (1 : AlmostRiordanArray R m).toMatrix
    rw [toMatrix_ofRiordan_aux, toMatrix_one, Combinatorics.RiordanArray.toMatrix_one]
  map_mul' D₁ D₂ := toMatrix_injective <| by
    change (ofRiordan m (D₁ * D₂)).toMatrix = (ofRiordan m D₁ * ofRiordan m D₂).toMatrix
    rw [toMatrix_ofRiordan_aux, toMatrix_mul, toMatrix_ofRiordan_aux, toMatrix_ofRiordan_aux,
      Combinatorics.RiordanArray.toMatrix_mul]

/-- The matrix representation of `ofRiordanHom m D` equals `D.toMatrix`. -/
@[simp]
theorem toMatrix_ofRiordanHom (m : ℕ) (D : Combinatorics.RiordanArray R) :
    (ofRiordanHom m D).toMatrix = D.toMatrix :=
  toMatrix_ofRiordan_aux D

/-- Injectivity of the Riordan-group embedding into `AlmostRiordanArray R m`. -/
theorem ofRiordanHom_injective (m : ℕ) :
    Function.Injective (ofRiordanHom (R := R) m) := by
  intro D₁ D₂ h
  refine Combinatorics.RiordanArray.toMatrix_injective ?_
  simpa only [toMatrix_ofRiordanHom] using congrArg AlmostRiordanArray.toMatrix h

end AlmostRiordanArray

/-- For every order `m ≥ 1`, the Riordan group over `ℤ` embeds as a proper subgroup of the
order-`m` almost-Riordan group `AlmostRiordanArray ℤ m`. -/
theorem exists_almostRiordanArray_not_riordan_int {m : ℕ} (hm : 1 ≤ m) :
    ∃ A : AlmostRiordanArray ℤ m, ∀ D : Combinatorics.RiordanArray ℤ,
      A.toMatrix ≠ D.toMatrix := by
  let A : AlmostRiordanArray ℤ m :=
    { cols := fun j ↦ if j.1 = 0 then 1 + PowerSeries.X else PowerSeries.X ^ j.1
      coeff_lt_cols := fun j n hn ↦ by
        split_ifs with hj
        · omega
        · rw [PowerSeries.coeff_X_pow, ite_eq_right (ne_of_lt hn)]
      isUnit_diag_cols := fun j ↦ by
        split_ifs with hj
        · rw [hj]; simp
        · rw [PowerSeries.coeff_X_pow, ite_eq_left rfl]; exact isUnit_one
      core := 1 }
  refine ⟨A, fun D h ↦ ?_⟩
  have h00 : D.entry 0 0 = 1 := by
    have hA : A.toMatrix 0 0 = 1 := by
      rw [AlmostRiordanArray.toMatrix_apply_of_lt _ 0 hm]; simp [A]
    simpa only [Combinatorics.RiordanArray.toMatrix_apply] using
      (congrArg (fun M : Matrix ℕ ℕ ℤ ↦ M 0 0) h).symm.trans hA
  have h10 : D.entry 1 0 = 1 := by
    have hA : A.toMatrix 1 0 = 1 := by
      rw [AlmostRiordanArray.toMatrix_apply_of_lt _ 1 hm]; simp [A]
    simpa only [Combinatorics.RiordanArray.toMatrix_apply] using
      (congrArg (fun M : Matrix ℕ ℕ ℤ ↦ M 1 0) h).symm.trans hA
  have h11 : D.entry 1 1 = 1 := by
    have hA : A.toMatrix 1 1 = 1 := by
      by_cases hm1 : 1 < m
      · rw [AlmostRiordanArray.toMatrix_apply_of_lt _ 1 hm1]; simp [A]
      · have hm_eq : m = 1 := by omega
        subst hm_eq
        simpa [A, Combinatorics.RiordanArray.entry_def] using
          AlmostRiordanArray.toMatrix_apply_add A 0 0
    simpa only [Combinatorics.RiordanArray.toMatrix_apply] using
      (congrArg (fun M : Matrix ℕ ℕ ℤ ↦ M 1 1) h).symm.trans hA
  have h21 : D.entry 2 1 = 0 := by
    have hA : A.toMatrix 2 1 = 0 := by
      by_cases hm1 : 1 < m
      · rw [AlmostRiordanArray.toMatrix_apply_of_lt _ 2 hm1]; simp [A, PowerSeries.coeff_X]
      · have hm_eq : m = 1 := by omega
        subst hm_eq
        simpa [A, Combinatorics.RiordanArray.entry_def] using
          AlmostRiordanArray.toMatrix_apply_add A 1 0
    simpa only [Combinatorics.RiordanArray.toMatrix_apply] using
      (congrArg (fun M : Matrix ℕ ℕ ℤ ↦ M 2 1) h).symm.trans hA
  have h32 : D.entry 3 2 = 0 := by
    have hA : A.toMatrix 3 2 = 0 := by
      by_cases hm2 : 2 < m
      · rw [AlmostRiordanArray.toMatrix_apply_of_lt _ 3 hm2]; simp [A, PowerSeries.coeff_X_pow]
      · obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hm2)
        obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' (show m ≤ 3 by omega)
        have hadd := AlmostRiordanArray.toMatrix_apply_add A n' k'
        rw [← hn', ← hk'] at hadd
        rw [hadd]
        simp only [A, Combinatorics.RiordanArray.entry_def, Combinatorics.RiordanArray.one_g,
          Combinatorics.RiordanArray.one_f, one_mul, PowerSeries.coeff_X_pow]
        rw [ite_eq_right (by omega)]
    simpa only [Combinatorics.RiordanArray.toMatrix_apply] using
      (congrArg (fun M : Matrix ℕ ℕ ℤ ↦ M 3 2) h).symm.trans hA
  have hg0 : PowerSeries.constantCoeff D.g = 1 := by
    simpa [Combinatorics.RiordanArray.entry_def, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      using h00
  have hg1 : PowerSeries.coeff 1 D.g = 1 := by
    simpa [Combinatorics.RiordanArray.entry_def] using h10
  have hf1 : PowerSeries.coeff 1 D.f = 1 := by
    have hd := D.entry_diag 1; rw [h11, hg0, one_mul, pow_one] at hd; exact hd.symm
  have h21_eq : D.entry 2 1 = PowerSeries.coeff 1 D.g * PowerSeries.coeff 1 D.f +
      PowerSeries.constantCoeff D.g * PowerSeries.coeff 2 D.f := by
    rw [Combinatorics.RiordanArray.entry_def, pow_one, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [D.constantCoeff_f, PowerSeries.coeff_zero_eq_constantCoeff_apply]; ring
  have hf2 : PowerSeries.coeff 2 D.f = -1 := by
    rw [h21, hg1, hf1, hg0] at h21_eq; linarith
  have h32_eq : D.entry 3 2 = PowerSeries.constantCoeff D.g * PowerSeries.coeff 3 (D.f ^ 2) +
      PowerSeries.coeff 1 D.g * PowerSeries.coeff 2 (D.f ^ 2) := by
    have hf2_0 : PowerSeries.coeff 0 (D.f ^ 2) = 0 := by simp [D.constantCoeff_f]
    have hf2_1 : PowerSeries.coeff 1 (D.f ^ 2) = 0 := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp [D.constantCoeff_f]
    rw [Combinatorics.RiordanArray.entry_def, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hf2_0, hf2_1, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hf2_2 : PowerSeries.coeff 2 (D.f ^ 2) = PowerSeries.coeff 1 D.f ^ 2 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [D.constantCoeff_f]; ring
  have hf2_3 : PowerSeries.coeff 3 (D.f ^ 2) =
      2 * PowerSeries.coeff 1 D.f * PowerSeries.coeff 2 D.f := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [D.constantCoeff_f]; ring
  rw [h32, hg0, hg1, hf2_2, hf2_3, hf1, hf2] at h32_eq
  norm_num at h32_eq

/-- The Riordan group over `ℤ` embeds as a proper subgroup of `FirstOrderAlmostRiordan ℤ`. -/
theorem exists_firstOrderAlmostRiordan_not_riordan_int :
    ∃ A : FirstOrderAlmostRiordan ℤ, ∀ D : Combinatorics.RiordanArray ℤ,
      A.toMatrix ≠ D.toMatrix :=
  exists_almostRiordanArray_not_riordan_int (m := 1) le_rfl

/-- The Riordan group over `ℤ` embeds as a proper subgroup of `SecondOrderAlmostRiordan ℤ`. -/
theorem exists_secondOrderAlmostRiordan_not_riordan_int :
    ∃ A : SecondOrderAlmostRiordan ℤ, ∀ D : Combinatorics.RiordanArray ℤ,
      A.toMatrix ≠ D.toMatrix :=
  exists_almostRiordanArray_not_riordan_int (m := 2) (by decide)

end AlmostRiordan

/-! ### 2. Matrix Characterization (Theorem 8) and Colored Lattice-Path Quadratic Root -/

section MerliniHeCharacterization

/-- Merlini–He matrix recurrence for a lower-triangular matrix `M : Matrix ℕ ℕ R` with array
`A : ℕ → ℕ → R` and sequence `ρ : ℕ → R`:
`M (n + 1) (k + 1) = ∑ i ≤ n, ∑ j ≤ n - i - k, A i j * M (n - i) (k + j) +
  ∑ j ≤ n - k, ρ j * M (n + 1) (k + j + 2)`. -/
def HasMatrixRecurrence {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R) (A : ℕ → ℕ → R)
    (ρ : ℕ → R) : Prop :=
  ∀ n k : ℕ, M (n + 1) (k + 1) =
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i - k + 1),
      A i j * M (n - i) (k + j) +
    ∑ j ∈ Finset.range (n - k + 1), ρ j * M (n + 1) (k + j + 2)

/-- Unfolding formula for `HasMatrixRecurrence`. -/
theorem hasMatrixRecurrence_def {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R) (A : ℕ → ℕ → R)
    (ρ : ℕ → R) :
    HasMatrixRecurrence M A ρ ↔
      ∀ n k : ℕ, M (n + 1) (k + 1) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i - k + 1),
          A i j * M (n - i) (k + j) +
        ∑ j ∈ Finset.range (n - k + 1), ρ j * M (n + 1) (k + j + 2) :=
  Iff.rfl

/-- Series encoding `∑_{i ≥ 0} Xⁱ R^{(i)}(f)` in the Merlini–He recurrence, whose `Xᵐ`-coefficient
is `∑ i ≤ m, [X^{m - i}] ((mk (A i)).subst f)`. -/
noncomputable def merliniHeRowSumSeries {R : Type*} [CommRing R] (A : ℕ → ℕ → R)
    (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦
    ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff (m - i) ((PowerSeries.mk (A i)).subst f)

/-- Unfolding formula for `merliniHeRowSumSeries`. -/
theorem merliniHeRowSumSeries_def {R : Type*} [CommRing R] (A : ℕ → ℕ → R) (f : R⟦X⟧) :
    merliniHeRowSumSeries A f = PowerSeries.mk fun m ↦
      ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff (m - i) ((PowerSeries.mk (A i)).subst f) :=
  rfl

/-- Coefficient extraction for `merliniHeRowSumSeries`. -/
@[simp, grind =]
theorem coeff_merliniHeRowSumSeries {R : Type*} [CommRing R] (A : ℕ → ℕ → R) (f : R⟦X⟧)
    (m : ℕ) :
    PowerSeries.coeff m (merliniHeRowSumSeries A f) =
      ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff (m - i) ((PowerSeries.mk (A i)).subst f) :=
  PowerSeries.coeff_mk m _

private theorem coeff_mul_subst_eq_ltMulVec {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (h : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (D.g * h.subst D.f) =
      ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff j h * D.entry m j := by
  rw [← D.ltMulVec_toMatrix_apply h m]
  exact Finset.sum_congr rfl fun j _ ↦ by
    change D.toMatrix m j * PowerSeries.coeff j h = PowerSeries.coeff j h * D.entry m j
    rw [Combinatorics.RiordanArray.toMatrix_apply, mul_comm]

private theorem coeff_f_mul_g_subst_eq {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (h : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (D.g * (D.f ^ 2 * h.subst D.f)) =
      ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff j h * D.entry m (j + 2) := by
  have hsub : D.f ^ 2 * h.subst D.f = (PowerSeries.X ^ 2 * h).subst D.f := by
    rw [PowerSeries.subst_mul D.hasSubst_f, PowerSeries.subst_pow D.hasSubst_f,
      PowerSeries.subst_X D.hasSubst_f]
  rw [hsub, coeff_mul_subst_eq_ltMulVec]
  by_cases hm : m < 2
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro j _; rw [D.entry_eq_zero_of_lt (by omega), mul_zero]
    · intro j hj
      have hj2 : j < 2 := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hm
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), zero_mul]
  · have hm2 : 2 ≤ m := Nat.le_of_not_lt hm
    have hsplitL :
        (∑ j ∈ Finset.range (m + 1),
            PowerSeries.coeff j (PowerSeries.X ^ 2 * h) * D.entry m j) =
          ∑ j ∈ Finset.range (m - 1),
            PowerSeries.coeff (2 + j) (PowerSeries.X ^ 2 * h) * D.entry m (2 + j) := by
      rw [show m + 1 = 2 + (m - 1) by omega, Finset.sum_range_add]
      have hzero :
          ∑ j ∈ Finset.range 2, PowerSeries.coeff j (PowerSeries.X ^ 2 * h) * D.entry m j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [PowerSeries.coeff_X_pow_mul',
            ite_eq_right (by simp only [Finset.mem_range] at hj; omega), zero_mul]
      rw [hzero, zero_add]
    have hsplitR :
        (∑ j ∈ Finset.range (m + 1), PowerSeries.coeff j h * D.entry m (j + 2)) =
          ∑ j ∈ Finset.range (m - 1), PowerSeries.coeff j h * D.entry m (j + 2) := by
      rw [show m + 1 = (m - 1) + 2 by omega, Finset.sum_range_add]
      have htail :
          ∑ x ∈ Finset.range 2, PowerSeries.coeff (m - 1 + x) h * D.entry m (m - 1 + x + 2) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [D.entry_eq_zero_of_lt (by omega), mul_zero]
      rw [htail, add_zero]
    rw [hsplitL, hsplitR]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right 2 j),
      Nat.add_sub_cancel_left, add_comm 2 j]

private theorem coeff_g_mul_f_pow_mul_merliniHeRowSumSeries {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (A : ℕ → ℕ → R) (n k : ℕ) :
    PowerSeries.coeff n (D.g * D.f ^ k * merliniHeRowSumSeries A D.f) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i - k + 1),
        A i j * D.entry (n - i) (k + j) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change (∑ x ∈ Finset.range (n + 1),
      PowerSeries.coeff x (D.g * D.f ^ k) *
        PowerSeries.coeff (n - x) (merliniHeRowSumSeries A D.f)) =
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i - k + 1),
      A i j * D.entry (n - i) (k + j)
  simp_rw [coeff_merliniHeRowSumSeries, ← Combinatorics.RiordanArray.entry_def, Finset.mul_sum]
  have hswap :
      (∑ x ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - x + 1),
          D.entry x k * PowerSeries.coeff (n - x - i) ((PowerSeries.mk (A i)).subst D.f)) =
        ∑ i ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - i + 1),
          D.entry (n - i - s) k * PowerSeries.coeff s ((PowerSeries.mk (A i)).subst D.f) := by
    let F : ℕ → ℕ → R := fun i r ↦
      D.entry r k * PowerSeries.coeff (n - r - i) ((PowerSeries.mk (A i)).subst D.f)
    have hL :
        (∑ x ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - x + 1), F i x) =
          ∑ x ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
            if x + i ≤ n then F i x else 0 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxn : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      conv_rhs => rw [show n + 1 = (n - x + 1) + x by omega, Finset.sum_range_add]
      have htail : ∑ y ∈ Finset.range x,
          (if x + (n - x + 1 + y) ≤ n then F (n - x + 1 + y) x else 0) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ ite_eq_right (by omega)
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n - x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (ite_eq_left (by omega)).symm
    have hR :
        (∑ i ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - i + 1), F i (n - i - s)) =
          ∑ i ∈ Finset.range (n + 1), ∑ x ∈ Finset.range (n + 1),
            if x + i ≤ n then F i x else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hflip :
          (∑ s ∈ Finset.range (n - i + 1), F i (n - i - s)) =
            ∑ x ∈ Finset.range (n - i + 1), F i x :=
        (Finset.sum_range_reflect (fun x ↦ F i x) (n - i + 1)).trans <|
          Finset.sum_congr rfl fun s hs ↦ by
            have hsn : s ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            exact congrArg (F i) (by omega)
      rw [hflip]
      conv_rhs => rw [show n + 1 = (n - i + 1) + i by omega, Finset.sum_range_add]
      have htail : ∑ y ∈ Finset.range i,
          (if (n - i + 1 + y) + i ≤ n then F i (n - i + 1 + y) else 0) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ ite_eq_right (by omega)
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxn : x ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      exact (ite_eq_left (by omega)).symm
    rw [hL, Finset.sum_comm, ← hR]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hs' : s ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    simp only [F, show n - (n - i - s) - i = s by omega]
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcauchy :
      (∑ s ∈ Finset.range (n - i + 1),
          D.entry (n - i - s) k * PowerSeries.coeff s ((PowerSeries.mk (A i)).subst D.f)) =
        PowerSeries.coeff (n - i) ((D.g * D.f ^ k) * (PowerSeries.mk (A i)).subst D.f) := by
    rw [mul_comm (D.g * D.f ^ k), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Combinatorics.RiordanArray.entry_def, mul_comm]
  have hsubst :
      PowerSeries.coeff (n - i) ((D.g * D.f ^ k) * (PowerSeries.mk (A i)).subst D.f) =
        ∑ j ∈ Finset.range (n - i + 1),
          PowerSeries.coeff j (PowerSeries.X ^ k * PowerSeries.mk (A i)) *
            D.entry (n - i) j := by
    have hmul : (D.g * D.f ^ k) * (PowerSeries.mk (A i)).subst D.f =
        D.g * (PowerSeries.X ^ k * PowerSeries.mk (A i)).subst D.f := by
      rw [PowerSeries.subst_mul D.hasSubst_f, PowerSeries.subst_pow D.hasSubst_f,
        PowerSeries.subst_X D.hasSubst_f]
      ring
    rw [hmul, coeff_mul_subst_eq_ltMulVec]
  rw [hcauchy, hsubst]
  by_cases hki : k ≤ n - i
  · rw [show n - i + 1 = k + (n - i - k + 1) by omega, Finset.sum_range_add]
    have hzero :
        ∑ j ∈ Finset.range k,
          PowerSeries.coeff j (PowerSeries.X ^ k * PowerSeries.mk (A i)) *
            D.entry (n - i) j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [PowerSeries.coeff_X_pow_mul',
          ite_eq_right (by simp only [Finset.mem_range] at hj; omega), zero_mul]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right k j),
      Nat.add_sub_cancel_left, PowerSeries.coeff_mk]
  · have hzero1 :
        ∑ j ∈ Finset.range (n - i + 1),
          PowerSeries.coeff j (PowerSeries.X ^ k * PowerSeries.mk (A i)) *
            D.entry (n - i) j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [PowerSeries.coeff_X_pow_mul',
          ite_eq_right (by simp only [Finset.mem_range] at hj; omega), zero_mul]
    rw [hzero1, Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hki), zero_add, Finset.sum_range_one,
      add_zero, D.entry_eq_zero_of_lt (by omega), mul_zero]

private theorem coeff_rho_sum_eq {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (ρ : ℕ → R) (n k : ℕ) :
    PowerSeries.coeff (n + 1) (D.g * (D.f ^ 2 * (PowerSeries.X ^ k * PowerSeries.mk ρ).subst D.f)) =
      ∑ j ∈ Finset.range (n - k + 1), ρ j * D.entry (n + 1) (k + j + 2) := by
  rw [coeff_f_mul_g_subst_eq]
  have hterm : ∀ j : ℕ,
      PowerSeries.coeff j (PowerSeries.X ^ k * PowerSeries.mk ρ) * D.entry (n + 1) (j + 2) =
        if k ≤ j then ρ (j - k) * D.entry (n + 1) (j + 2) else 0 := fun j ↦ by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [PowerSeries.coeff_mk]
  simp_rw [hterm]
  by_cases hkn : k ≤ n
  · rw [show n + 1 + 1 = k + (n - k + 2) by omega, Finset.sum_range_add]
    have hzero :
        ∑ x ∈ Finset.range k, (if k ≤ x then ρ (x - k) * D.entry (n + 1) (x + 2) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦
        ite_eq_right (by simp only [Finset.mem_range] at hx; omega)
    rw [hzero, zero_add, show n - k + 2 = (n - k + 1) + 1 by omega, Finset.sum_range_succ,
      ite_eq_left (Nat.le_add_right k (n - k + 1)), D.entry_eq_zero_of_lt (by omega), mul_zero,
      add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_left (Nat.le_add_right k j), Nat.add_sub_cancel_left, add_right_comm k j 2]
  · have hkn_le : n + 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_not_ge hkn)
    have hzero1 :
        ∑ j ∈ Finset.range (n + 2),
          (if k ≤ j then ρ (j - k) * D.entry (n + 1) (j + 2) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        by_cases hkj : k ≤ j
        · rw [ite_eq_left hkj, D.entry_eq_zero_of_lt (by omega), mul_zero]
        · exact ite_eq_right hkj
    have hlt : n + 1 < k + 2 := Nat.lt_of_le_of_lt hkn_le (Nat.lt_add_of_pos_right (by decide))
    rw [hzero1, Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hkn), zero_add, Finset.sum_range_one,
      add_zero, D.entry_eq_zero_of_lt hlt, mul_zero]

private theorem coeff_g_mul_shift_f_mul_f_subst {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (ρ : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (D.g * (PowerSeries.shift D.f * D.f * (PowerSeries.mk ρ).subst D.f)) =
      ∑ j ∈ Finset.range (n + 1), ρ j * D.entry (n + 1) (j + 2) := by
  have hfX : PowerSeries.X * PowerSeries.shift D.f = D.f :=
    PowerSeries.X_mul_shift_of_constantCoeff_zero D.constantCoeff_f
  have hmulX : PowerSeries.X * (D.g * (PowerSeries.shift D.f * D.f *
      (PowerSeries.mk ρ).subst D.f)) =
        D.g * (D.f ^ 2 * (PowerSeries.X ^ 0 * PowerSeries.mk ρ).subst D.f) := by
    rw [pow_zero, one_mul, sq]
    calc
      PowerSeries.X * (D.g * (D.f.shift * D.f * (PowerSeries.mk ρ).subst D.f))
          = D.g * ((PowerSeries.X * D.f.shift) * D.f * (PowerSeries.mk ρ).subst D.f) := by
              simp only [mul_assoc, mul_left_comm]
      _ = D.g * (D.f * D.f * (PowerSeries.mk ρ).subst D.f) := by rw [hfX]
  rw [← PowerSeries.coeff_succ_X_mul, hmulX]
  simpa only [Nat.sub_zero, zero_add] using coeff_rho_sum_eq D ρ n 0

/-- **Forward Merlini–He functional equation**: if a Riordan array `D` satisfies
`HasMatrixRecurrence D.toMatrix A ρ`, then `D.f` solves
`D.f = X * merliniHeRowSumSeries A D.f + D.f ^ 2 * (mk ρ).subst D.f`. -/
theorem f_eq_merliniHe_of_hasMatrixRecurrence {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (A : ℕ → ℕ → R) (ρ : ℕ → R)
    (hrec : HasMatrixRecurrence D.toMatrix A ρ) :
    D.f =
      PowerSeries.X * merliniHeRowSumSeries A D.f + D.f ^ 2 * (PowerSeries.mk ρ).subst D.f := by
  have hfX : PowerSeries.X * PowerSeries.shift D.f = D.f :=
    PowerSeries.X_mul_shift_of_constantCoeff_zero D.constantCoeff_f
  have heq : D.g * PowerSeries.shift D.f =
      D.g * (merliniHeRowSumSeries A D.f +
        PowerSeries.shift D.f * D.f * (PowerSeries.mk ρ).subst D.f) := by
    ext n
    have h0 := hrec n 0
    simp only [Combinatorics.RiordanArray.toMatrix_apply, zero_add, Nat.sub_zero] at h0
    have hlhs : PowerSeries.coeff n (D.g * PowerSeries.shift D.f) = D.entry (n + 1) 1 := by
      rw [← PowerSeries.coeff_succ_X_mul, mul_left_comm, hfX, Combinatorics.RiordanArray.entry_def,
        pow_one]
    have hsum1 :
        PowerSeries.coeff n (D.g * merliniHeRowSumSeries A D.f) =
          ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
            A i j * D.entry (n - i) j := by
      simpa using coeff_g_mul_f_pow_mul_merliniHeRowSumSeries D A n 0
    have hsum2 := coeff_g_mul_shift_f_mul_f_subst D ρ n
    rw [mul_add, map_add, hsum1, hsum2, hlhs, h0]
  have hs := D.isUnit_g.mul_left_cancel heq
  have hm := congrArg (PowerSeries.X * ·) hs
  rw [hfX, mul_add] at hm
  have hterm :
      PowerSeries.X * (PowerSeries.shift D.f * D.f * (PowerSeries.mk ρ).subst D.f) =
        D.f ^ 2 * (PowerSeries.mk ρ).subst D.f := by
    simp only [← mul_assoc, hfX, sq]
  exact hm.trans (congrArg (PowerSeries.X * merliniHeRowSumSeries A D.f + ·) hterm)

/-- **Converse Merlini–He matrix characterization**: any Riordan array `D` whose
multiplier `D.f` solves `D.f = X * merliniHeRowSumSeries A D.f + D.f ^ 2 * (mk ρ).subst D.f`
satisfies `HasMatrixRecurrence D.toMatrix A ρ`. -/
theorem hasMatrixRecurrence_of_f_eq_merliniHe {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (A : ℕ → ℕ → R) (ρ : ℕ → R)
    (hf : D.f =
      PowerSeries.X * merliniHeRowSumSeries A D.f + D.f ^ 2 * (PowerSeries.mk ρ).subst D.f) :
    HasMatrixRecurrence D.toMatrix A ρ := by
  intro n k
  have hmul := congrArg (D.g * D.f ^ k * ·) hf
  rw [mul_add] at hmul
  have hlhs : D.g * D.f ^ k * D.f = D.g * D.f ^ (k + 1) := by rw [pow_succ, mul_assoc]
  have h1 : D.g * D.f ^ k * (PowerSeries.X * merliniHeRowSumSeries A D.f) =
      PowerSeries.X * (D.g * D.f ^ k * merliniHeRowSumSeries A D.f) := by ring
  have h2 : D.g * D.f ^ k * (D.f ^ 2 * (PowerSeries.mk ρ).subst D.f) =
      D.g * (D.f ^ 2 * (PowerSeries.X ^ k * PowerSeries.mk ρ).subst D.f) := by
    rw [PowerSeries.subst_mul D.hasSubst_f, PowerSeries.subst_pow D.hasSubst_f,
      PowerSeries.subst_X D.hasSubst_f]
    ring
  rw [hlhs, h1, h2] at hmul
  have hc := congrArg (PowerSeries.coeff (n + 1)) hmul
  rw [← Combinatorics.RiordanArray.entry_def, map_add, PowerSeries.coeff_succ_X_mul,
    coeff_g_mul_f_pow_mul_merliniHeRowSumSeries, coeff_rho_sum_eq] at hc
  simpa only [Combinatorics.RiordanArray.toMatrix_apply] using hc

/-- **Equivalence between Merlini–He matrix recurrence and functional equation** for
any Riordan array `D`. -/
theorem riordanArray_hasMatrixRecurrence_iff {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (A : ℕ → ℕ → R) (ρ : ℕ → R) :
    HasMatrixRecurrence D.toMatrix A ρ ↔
      D.f =
        PowerSeries.X * merliniHeRowSumSeries A D.f + D.f ^ 2 * (PowerSeries.mk ρ).subst D.f :=
  ⟨f_eq_merliniHe_of_hasMatrixRecurrence D A ρ,
    hasMatrixRecurrence_of_f_eq_merliniHe D A ρ⟩

private noncomputable def merliniHeCoeff {R : Type*} [CommRing R]
    (A : ℕ → ℕ → R) (ρ : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 =>
    let uPoly : R⟦X⟧ := ∑ m ∈ Finset.range (n + 1),
      PowerSeries.C (if _ : m < n + 1 then merliniHeCoeff A ρ m else 0) * PowerSeries.X ^ m
    PowerSeries.coeff (n + 1)
      (PowerSeries.X * merliniHeRowSumSeries A uPoly + uPoly ^ 2 * (PowerSeries.mk ρ).subst uPoly)

private theorem merliniHeCoeff_zero {R : Type*} [CommRing R] (A : ℕ → ℕ → R) (ρ : ℕ → R) :
    merliniHeCoeff A ρ 0 = 0 := by
  rw [merliniHeCoeff]

private theorem merliniHeCoeff_succ {R : Type*} [CommRing R]
    (A : ℕ → ℕ → R) (ρ : ℕ → R) (n : ℕ) :
    merliniHeCoeff A ρ (n + 1) =
      PowerSeries.coeff (n + 1)
        (PowerSeries.X * merliniHeRowSumSeries A
            (∑ m ∈ Finset.range (n + 1),
              PowerSeries.C (merliniHeCoeff A ρ m) * PowerSeries.X ^ m) +
          (∑ m ∈ Finset.range (n + 1),
              PowerSeries.C (merliniHeCoeff A ρ m) * PowerSeries.X ^ m) ^ 2 *
            (PowerSeries.mk ρ).subst
              (∑ m ∈ Finset.range (n + 1),
                PowerSeries.C (merliniHeCoeff A ρ m) * PowerSeries.X ^ m)) := by
  have hpoly :
      (∑ m ∈ Finset.range (n + 1),
          PowerSeries.C (if _ : m < n + 1 then merliniHeCoeff A ρ m else 0) * PowerSeries.X ^ m) =
        ∑ m ∈ Finset.range (n + 1),
          PowerSeries.C (merliniHeCoeff A ρ m) * PowerSeries.X ^ m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [dite_eq_left (Finset.mem_range.mp hm)]
  rw [merliniHeCoeff]
  exact congrArg (fun q ↦ PowerSeries.coeff (n + 1)
    (PowerSeries.X * merliniHeRowSumSeries A q + q ^ 2 * (PowerSeries.mk ρ).subst q)) hpoly

private theorem exists_f_eq_merliniHe {R : Type*} [CommRing R] (A : ℕ → ℕ → R) (ρ : ℕ → R) :
    ∃ f : R⟦X⟧, PowerSeries.constantCoeff f = 0 ∧ PowerSeries.coeff 1 f = A 0 0 ∧
      f = PowerSeries.X * merliniHeRowSumSeries A f + f ^ 2 * (PowerSeries.mk ρ).subst f := by
  let f : R⟦X⟧ := PowerSeries.mk (merliniHeCoeff A ρ)
  have hf₀ : PowerSeries.constantCoeff f = 0 := by
    rw [PowerSeries.constantCoeff_mk, merliniHeCoeff_zero]
  let p : ℕ → R⟦X⟧ := fun n ↦
    ∑ m ∈ Finset.range (n + 1), PowerSeries.C (merliniHeCoeff A ρ m) * PowerSeries.X ^ m
  have hp₀ : ∀ n : ℕ, PowerSeries.constantCoeff (p n) = 0 := fun n ↦ by
    simp only [p, map_sum, map_mul, PowerSeries.constantCoeff_C, map_pow,
      PowerSeries.constantCoeff_X]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    cases m with
    | zero => simp [merliniHeCoeff_zero]
    | succ m => simp
  have hX_div : ∀ n : ℕ, PowerSeries.X ^ (n + 1) ∣ f - p n := fun n ↦ by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
    symm
    simp only [p, map_sum, PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k (fun b _ hbk ↦ ite_eq_right hbk.symm)
      (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (by omega))))]
    exact ite_eq_left rfl
  have hsubst_mod : ∀ (n : ℕ) (h : R⟦X⟧),
      PowerSeries.X ^ (n + 1) ∣ h.subst f - h.subst (p n) := fun n h ↦
    PowerSeries.X_pow_dvd_subst_sub_subst hf₀ (hX_div n) h
  have hsq_mod : ∀ n : ℕ, PowerSeries.X ^ (n + 2) ∣
      f ^ 2 * (PowerSeries.mk ρ).subst f - p n ^ 2 * (PowerSeries.mk ρ).subst (p n) := by
    intro n
    have hfp : PowerSeries.X ^ (n + 1) ∣ f - p n := hX_div n
    have hX1 : PowerSeries.X ∣ f := PowerSeries.X_dvd_iff.mpr hf₀
    have hXp : PowerSeries.X ∣ p n := PowerSeries.X_dvd_iff.mpr (hp₀ n)
    have hdiff_sq : PowerSeries.X ^ (n + 2) ∣ f ^ 2 - p n ^ 2 := by
      have hfac : f ^ 2 - p n ^ 2 = (f - p n) * (f + p n) := by ring
      rw [hfac, pow_succ]
      exact mul_dvd_mul hfp (dvd_add hX1 hXp)
    have hdiff_sub : PowerSeries.X ^ (n + 2) ∣
        p n ^ 2 * ((PowerSeries.mk ρ).subst f - (PowerSeries.mk ρ).subst (p n)) := by
      have hp2 : PowerSeries.X ^ 2 ∣ p n ^ 2 := by
        rw [pow_two, pow_two]; exact mul_dvd_mul hXp hXp
      have hr : PowerSeries.X ^ n ∣ (PowerSeries.mk ρ).subst f - (PowerSeries.mk ρ).subst (p n) :=
        dvd_trans ⟨PowerSeries.X, by ring⟩ (hsubst_mod n (PowerSeries.mk ρ))
      rw [show n + 2 = 2 + n by omega, pow_add]
      exact mul_dvd_mul hp2 hr
    have hcombine :
        f ^ 2 * (PowerSeries.mk ρ).subst f - p n ^ 2 * (PowerSeries.mk ρ).subst (p n) =
          (f ^ 2 - p n ^ 2) * (PowerSeries.mk ρ).subst f +
            p n ^ 2 * ((PowerSeries.mk ρ).subst f - (PowerSeries.mk ρ).subst (p n)) := by ring
    rw [hcombine]
    exact dvd_add (dvd_mul_of_dvd_left hdiff_sq _) hdiff_sub
  have heq : f = PowerSeries.X * merliniHeRowSumSeries A f +
      f ^ 2 * (PowerSeries.mk ρ).subst f := by
    ext k
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf₀, map_add,
        PowerSeries.coeff_zero_X_mul, zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_mul, map_pow, hf₀, sq, zero_mul, zero_mul]
    | succ n =>
      rw [PowerSeries.coeff_mk, merliniHeCoeff_succ, map_add, map_add,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        coeff_merliniHeRowSumSeries, coeff_merliniHeRowSumSeries]
      have h1 :
          ∑ i ∈ Finset.range (n + 1),
              PowerSeries.coeff (n - i) ((PowerSeries.mk (A i)).subst f) =
            ∑ i ∈ Finset.range (n + 1),
              PowerSeries.coeff (n - i) ((PowerSeries.mk (A i)).subst (p n)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hni : n - i < n + 1 := by simp only [Finset.mem_range] at hi; omega
        have hc := PowerSeries.X_pow_dvd_iff.mp (hsubst_mod n (PowerSeries.mk (A i))) (n - i) hni
        rwa [map_sub, sub_eq_zero] at hc
      have h2 := PowerSeries.X_pow_dvd_iff.mp (hsq_mod n) (n + 1) (Nat.lt_succ_self (n + 1))
      rw [map_sub, sub_eq_zero] at h2
      rw [h1, h2]
  have hf1 : PowerSeries.coeff 1 f = A 0 0 := by
    have hc := congrArg (PowerSeries.coeff 1) heq
    rw [map_add, PowerSeries.coeff_succ_X_mul, coeff_merliniHeRowSumSeries, Finset.sum_range_one,
      Nat.sub_zero] at hc
    have hconst : PowerSeries.coeff 0 ((PowerSeries.mk (A 0)).subst f) = A 0 0 := by
      have hc0 := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hf₀ (PowerSeries.mk (A 0))
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      change MvPowerSeries.constantCoeff ((PowerSeries.mk (A 0)).subst f) = A 0 0
      rw [hc0]
      simp [PowerSeries.constantCoeff_mk]
    have h2 : PowerSeries.coeff 1 (f ^ 2 * (PowerSeries.mk ρ).subst f) = 0 := by
      have hx : PowerSeries.X ∣ f := PowerSeries.X_dvd_iff.mpr hf₀
      have hsq : PowerSeries.X ^ 2 ∣ f ^ 2 * (PowerSeries.mk ρ).subst f := by
        rw [pow_two, pow_two]; exact dvd_mul_of_dvd_left (mul_dvd_mul hx hx) _
      exact PowerSeries.X_pow_dvd_iff.mp hsq 1 (by decide)
    rwa [hconst, h2, add_zero] at hc
  exact ⟨f, hf₀, hf1, heq⟩

/-- **Merlini–He matrix characterization of Riordan arrays**: a lower-triangular
matrix `M : Matrix ℕ ℕ R` with `IsUnit (M 0 0)` is the matrix of a Riordan array `D` if and only
if there exist `A : ℕ → ℕ → R` with `IsUnit (A 0 0)` and `ρ : ℕ → R` satisfying
`HasMatrixRecurrence M A ρ`. -/
theorem exists_riordanArray_iff_hasMatrixRecurrence {R : Type*} [CommRing R]
    {M : Matrix ℕ ℕ R} (hM : M.IsLowerTriangular) (hM₀ : IsUnit (M 0 0)) :
    (∃ D : Combinatorics.RiordanArray R, D.toMatrix = M) ↔
      ∃ (A : ℕ → ℕ → R) (ρ : ℕ → R), IsUnit (A 0 0) ∧ HasMatrixRecurrence M A ρ := by
  constructor
  · rintro ⟨D, rfl⟩
    refine ⟨fun i j ↦ if i = 0 then D.aSeq j else 0, fun _ ↦ 0, ?_, ?_⟩
    · simp [D.aSeq_zero, D.isUnit_coeff_one_f]
    · intro n k
      simp only [Combinatorics.RiordanArray.toMatrix_apply, zero_mul, Finset.sum_const_zero,
        add_zero]
      rw [Finset.sum_eq_single 0]
      · simp [D.entry_succ_succ_eq_sum_aSeq n k]
      · intro i _ hi; simp [hi]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  · rintro ⟨A, ρ, hA₀, hrec⟩
    obtain ⟨f, hf₀, hf₁, hfeq⟩ := exists_f_eq_merliniHe A ρ
    let D : Combinatorics.RiordanArray R :=
      { g := PowerSeries.mk fun n ↦ M n 0
        f := f
        isUnit_constantCoeff_g := by simpa only [PowerSeries.constantCoeff_mk] using hM₀
        constantCoeff_f := hf₀
        isUnit_coeff_one_f := hf₁ ▸ hA₀ }
    have hDrec : HasMatrixRecurrence D.toMatrix A ρ :=
      hasMatrixRecurrence_of_f_eq_merliniHe D A ρ hfeq
    refine ⟨D, ?_⟩
    ext n k
    rw [Combinatorics.RiordanArray.toMatrix_apply]
    induction n using Nat.strong_induction_on generalizing k with
    | ind n ihn =>
      cases n with
      | zero =>
        cases k with
        | zero => simp [D]
        | succ k =>
          rw [D.entry_eq_zero_of_lt (Nat.zero_lt_succ k),
            hM (OrderDual.toDual_lt_toDual.mpr (Nat.zero_lt_succ k))]
      | succ n =>
        have hcol_zero : D.entry (n + 1) 0 = M (n + 1) 0 := by
          rw [Combinatorics.RiordanArray.entry_def, pow_zero, mul_one, PowerSeries.coeff_mk]
        have hdesc : ∀ d : ℕ, ∀ k : ℕ, (n + 1) - k ≤ d → D.entry (n + 1) k = M (n + 1) k := by
          intro d
          induction d with
          | zero =>
            intro k hdk
            have hle : n + 1 ≤ k := by omega
            by_cases hlt : n + 1 < k
            · rw [D.entry_eq_zero_of_lt hlt, hM (OrderDual.toDual_lt_toDual.mpr hlt)]
            · have hk_eq : k = n + 1 := by omega
              subst hk_eq
              have hDr := hDrec n n
              have hMr := hrec n n
              simp only [Combinatorics.RiordanArray.toMatrix_apply] at hDr
              rw [hDr, hMr]
              congr 1
              · refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                cases i with
                | zero =>
                  simp only [Nat.sub_zero, Nat.sub_self, zero_add, Finset.sum_range_one]
                  have hnn := ihn n (Nat.lt_succ_self n) n
                  exact congrArg (A 0 0 * ·) hnn
                | succ i =>
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  have hlt_ij : n - (i + 1) < n + j := by omega
                  rw [D.entry_eq_zero_of_lt hlt_ij, hM (OrderDual.toDual_lt_toDual.mpr hlt_ij)]
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hlt_j : n + 1 < n + j + 2 := by omega
                rw [D.entry_eq_zero_of_lt hlt_j, hM (OrderDual.toDual_lt_toDual.mpr hlt_j)]
          | succ d ihd =>
            intro k hdk
            cases k with
            | zero => exact hcol_zero
            | succ k =>
              have hDr := hDrec n k
              have hMr := hrec n k
              simp only [Combinatorics.RiordanArray.toMatrix_apply] at hDr
              rw [hDr, hMr]
              congr 1
              · refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                have hin : n - i < n + 1 := by simp only [Finset.mem_range] at hi; omega
                rw [ihn (n - i) hin (k + j)]
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [ihd (k + j + 2) (by omega)]
        exact hdesc ((n + 1) - k) k le_rfl

/-- Finite-row evaluation of `merliniHeRowSumSeries`: if `A i = 0` for `I < i`, then
`merliniHeRowSumSeries A f = ∑ i ≤ I, X ^ i * (mk (A i)).subst f`. -/
theorem merliniHeRowSumSeries_eq_sum_of_gt {R : Type*} [CommRing R] (A : ℕ → ℕ → R) (I : ℕ)
    (hA : ∀ i, I < i → ∀ j, A i j = 0) (f : R⟦X⟧) :
    merliniHeRowSumSeries A f =
      ∑ i ∈ Finset.range (I + 1), PowerSeries.X ^ i * (PowerSeries.mk (A i)).subst f := by
  ext m
  rw [coeff_merliniHeRowSumSeries, map_sum]
  simp_rw [PowerSeries.coeff_X_pow_mul']
  by_cases hmI : m ≤ I
  · symm
    rw [show I + 1 = (m + 1) + (I - m) by omega, Finset.sum_range_add]
    have hzero :
        ∑ x ∈ Finset.range (I - m),
          (if m + 1 + x ≤ m then PowerSeries.coeff (m - (m + 1 + x))
              ((PowerSeries.mk (A (m + 1 + x))).subst f) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ ite_eq_right (by omega)
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  · rw [show m + 1 = (I + 1) + (m - I) by omega, Finset.sum_range_add]
    have hzero :
        ∑ x ∈ Finset.range (m - I),
          PowerSeries.coeff (m - (I + 1 + x))
            ((PowerSeries.mk (A (I + 1 + x))).subst f) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hmk : PowerSeries.mk (A (I + 1 + x)) = 0 := by ext j; simp [hA (I + 1 + x) (by omega) j]
      simp [hmk]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (ite_eq_left (by simp only [Finset.mem_range] at hi; omega)).symm

/-- **Quadratic functional equation for colored-step lattice paths**:
if `u : R⟦X⟧` satisfies `u = X * (1 + α X u + β X u ^ 2) + γ u ^ 2` with `constantCoeff u = 0`
and `2` invertible in `R`, then
`2 * (γ + β X^2) * u = (1 - α X^2) - posSqrt(1 - 4 γ X - 2 α X^2 - 4 β X^3 + α^2 X^4)`. -/
theorem coloredLatticePath_quadratic_closedForm {R : Type*} [CommRing R] [Invertible (2 : R)]
    (α β γ : R) (u : R⟦X⟧) (hu₀ : PowerSeries.constantCoeff u = 0)
    (hu : u = PowerSeries.X * (1 + PowerSeries.C α * PowerSeries.X * u +
        PowerSeries.C β * PowerSeries.X * u ^ 2) + PowerSeries.C γ * u ^ 2) :
    2 * (PowerSeries.C γ + PowerSeries.C β * PowerSeries.X ^ 2) * u =
      (1 - PowerSeries.C α * PowerSeries.X ^ 2) -
        PowerSeries.posSqrt (1 - 4 * PowerSeries.C γ * PowerSeries.X -
          2 * PowerSeries.C α * PowerSeries.X ^ 2 - 4 * PowerSeries.C β * PowerSeries.X ^ 3 +
          PowerSeries.C α ^ 2 * PowerSeries.X ^ 4) := by
  let P : R⟦X⟧ := PowerSeries.C γ + PowerSeries.C β * PowerSeries.X ^ 2
  let Q : R⟦X⟧ := 1 - PowerSeries.C α * PowerSeries.X ^ 2
  let D : R⟦X⟧ := 1 - 4 * PowerSeries.C γ * PowerSeries.X -
    2 * PowerSeries.C α * PowerSeries.X ^ 2 - 4 * PowerSeries.C β * PowerSeries.X ^ 3 +
    PowerSeries.C α ^ 2 * PowerSeries.X ^ 4
  have hS_sq : (Q - 2 * P * u) ^ 2 = D := by
    have hquad : P * u ^ 2 - Q * u + PowerSeries.X = 0 := by
      have hu' : u = PowerSeries.X + PowerSeries.C α * PowerSeries.X ^ 2 * u +
          PowerSeries.C β * PowerSeries.X ^ 2 * u ^ 2 + PowerSeries.C γ * u ^ 2 := by
        calc
          u = PowerSeries.X * (1 + PowerSeries.C α * PowerSeries.X * u +
                PowerSeries.C β * PowerSeries.X * u ^ 2) + PowerSeries.C γ * u ^ 2 := hu
          _ = _ := by ring
      calc
        P * u ^ 2 - Q * u + PowerSeries.X
            = (PowerSeries.X + PowerSeries.C α * PowerSeries.X ^ 2 * u +
                PowerSeries.C β * PowerSeries.X ^ 2 * u ^ 2 + PowerSeries.C γ * u ^ 2) - u := by
                  simp only [P, Q]; ring
        _ = 0 := sub_eq_zero.mpr hu'.symm
    have hdisc : D = Q ^ 2 - 4 * P * PowerSeries.X := by simp only [D, P, Q]; ring
    rw [hdisc]
    calc
      (Q - 2 * P * u) ^ 2 = Q ^ 2 - 4 * P * PowerSeries.X +
          4 * P * (P * u ^ 2 - Q * u + PowerSeries.X) := by ring
      _ = Q ^ 2 - 4 * P * PowerSeries.X := by rw [hquad, mul_zero, add_zero]
  have hS₀ : PowerSeries.constantCoeff (Q - 2 * P * u) = 1 := by simp [Q, hu₀]
  have hS_eq := PowerSeries.eq_posSqrt_of_sq_eq hS₀ hS_sq
  change 2 * P * u = Q - PowerSeries.posSqrt D
  linear_combination -hS_eq

/-- Colored-step lattice-path recurrence implies the Merlini–He quadratic functional equation
and closed form for `D.f`. -/
theorem coloredLatticePath_riordanArray_f_closedForm {R : Type*} [CommRing R] [Invertible (2 : R)]
    (D : Combinatorics.RiordanArray R) (α β γ : R)
    (hrec : ∀ n k : ℕ, D.entry (n + 1) (k + 1) =
      D.entry n k +
        (if 1 ≤ n then α * D.entry (n - 1) (k + 1) + β * D.entry (n - 1) (k + 2) else 0) +
        γ * D.entry (n + 1) (k + 2)) :
    2 * (PowerSeries.C γ + PowerSeries.C β * PowerSeries.X ^ 2) * D.f =
      (1 - PowerSeries.C α * PowerSeries.X ^ 2) -
        PowerSeries.posSqrt (1 - 4 * PowerSeries.C γ * PowerSeries.X -
          2 * PowerSeries.C α * PowerSeries.X ^ 2 - 4 * PowerSeries.C β * PowerSeries.X ^ 3 +
          PowerSeries.C α ^ 2 * PowerSeries.X ^ 4) := by
  let A : ℕ → ℕ → R := fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 1 then α else if j = 2 then β else 0)
    else 0
  let ρ : ℕ → R := fun j ↦ if j = 0 then γ else 0
  have hMrec : HasMatrixRecurrence D.toMatrix A ρ := by
    intro n k
    simp only [Combinatorics.RiordanArray.toMatrix_apply, hrec n k]
    have hρ : ∑ j ∈ Finset.range (n - k + 1), ρ j * D.entry (n + 1) (k + j + 2) =
        γ * D.entry (n + 1) (k + 2) := by
      rw [Finset.sum_eq_single 0]
      · simp [ρ]
      · intro j _ hj; simp [ρ, hj]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
    rw [hρ]
    congr 1
    have h0 : ∑ j ∈ Finset.range (n - 0 - k + 1), A 0 j * D.entry (n - 0) (k + j) =
        D.entry n k := by
      rw [Finset.sum_eq_single 0]
      · simp [A]
      · intro j _ hj; simp [A, hj]
      · intro h0'; exact False.elim (h0' (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
    by_cases hn : 1 ≤ n
    · rw [show n + 1 = 2 + (n - 1) by omega, Finset.sum_range_add]
      have htail :
          ∑ x ∈ Finset.range (n - 1), ∑ j ∈ Finset.range (n - (2 + x) - k + 1),
              A (2 + x) j * D.entry (n - (2 + x)) (k + j) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          have h2 : A (2 + x) j = 0 := by
            dsimp [A]
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [h2, zero_mul]
      rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_one, h0]
      have h1 : ∑ j ∈ Finset.range (n - 1 - k + 1), A 1 j * D.entry (n - 1) (k + j) =
          α * D.entry (n - 1) (k + 1) + β * D.entry (n - 1) (k + 2) := by
        by_cases hkn1 : n - 1 < k + 1
        · have h1' : n - 1 < k + 2 := by omega
          rw [D.entry_eq_zero_of_lt hkn1, D.entry_eq_zero_of_lt h1', mul_zero, mul_zero, add_zero]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rcases j with _ | _ | _ | j
          · simp [A]
          · simp [A, D.entry_eq_zero_of_lt hkn1]
          · simp [A, D.entry_eq_zero_of_lt h1']
          · simp [A]
        · by_cases hk2 : 2 ≤ n - 1 - k
          · rw [show n - 1 - k + 1 = 3 + (n - 1 - k - 2) by omega, Finset.sum_range_add,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_zero, zero_add]
            have htail1 :
                ∑ x ∈ Finset.range (n - 1 - k - 2),
                    A 1 (3 + x) * D.entry (n - 1) (k + (3 + x)) = 0 :=
              Finset.sum_eq_zero fun x _ ↦ by
                have h3 : A 1 (3 + x) = 0 := by
                  dsimp [A]
                  simp [show 3 + x ≠ 1 by omega, show 3 + x ≠ 2 by omega]
                rw [h3, zero_mul]
            rw [htail1, add_zero]
            simp [A]
          · have hdiff : n - 1 - k = 1 := by omega
            have h1' : n - 1 < k + 2 := by omega
            rw [hdiff, Finset.sum_range_succ, Finset.sum_range_one, D.entry_eq_zero_of_lt h1',
              mul_zero, add_zero]
            simp [A]
      rw [h1, ite_eq_left hn]
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [Finset.sum_range_one, h0, ite_eq_right (by omega), add_zero]
  have hf := f_eq_merliniHe_of_hasMatrixRecurrence D A ρ hMrec
  have hrow := merliniHeRowSumSeries_eq_sum_of_gt A 1 (fun i hi _ ↦ by
    dsimp [A]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]) D.f
  have hA0 : PowerSeries.mk (A 0) = 1 := by ext j; cases j <;> simp [A]
  have hA1 : PowerSeries.mk (A 1) =
      PowerSeries.C α * PowerSeries.X + PowerSeries.C β * PowerSeries.X ^ 2 := by
    ext j
    rcases j with _ | _ | _ | j <;> simp [A]
  have hρs : PowerSeries.mk ρ = PowerSeries.C γ := by ext j; cases j <;> simp [ρ]
  have hC : ∀ c : R, (PowerSeries.C c).subst D.f = PowerSeries.C c := fun c ↦ by
    simpa [PowerSeries.C] using PowerSeries.subst_C (a := D.f) c
  rw [hrow, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one, hA0, hA1,
    PowerSeries.subst_one, PowerSeries.subst_add D.hasSubst_f, PowerSeries.subst_mul D.hasSubst_f,
    PowerSeries.subst_mul D.hasSubst_f, hC, hC, PowerSeries.subst_X D.hasSubst_f,
    PowerSeries.subst_pow D.hasSubst_f, PowerSeries.subst_X D.hasSubst_f, hρs, hC] at hf
  have hu : D.f = PowerSeries.X * (1 + PowerSeries.C α * PowerSeries.X * D.f +
      PowerSeries.C β * PowerSeries.X * D.f ^ 2) + PowerSeries.C γ * D.f ^ 2 := by
    calc
      D.f = PowerSeries.X * (1 + PowerSeries.X * (PowerSeries.C α * D.f +
            PowerSeries.C β * D.f ^ 2)) + D.f ^ 2 * PowerSeries.C γ := hf
      _ = _ := by ring
  exact coloredLatticePath_quadratic_closedForm α β γ D.f D.constantCoeff_f hu

end MerliniHeCharacterization

end Papers.arxiv_2505_16718
