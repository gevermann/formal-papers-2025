module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenichi Takemura, "Alternating Power
   Difference and Matrix Symmetry: Closed-Form Formulas for the First Appearance Degree $m_1$",
   arXiv:2512.18169 (v1), https://arxiv.org/abs/2512.18169. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Factorial.SuperFactorial
public import PaperLib.NumericalAnalysis.Interpolation.Prony.Basic
public import Papers.arxiv_2512_18169.Defs

/-!
# Row-Shifted Power Lattices, Hankel Structure, and Multiplication Table Carriers

This module formalizes the lattice and matrix carrier definitions of Kenichi Takemura,
*Alternating Power Difference and Matrix Symmetry: Closed-Form Formulas for the First Appearance
Degree $m_1$* (`arXiv:2512.18169v1`), Sections 7.1--7.3, 8.2, 9.1, and 9.4. It defines the $n$-th
order $d$-shifted $r$-th power lattice $A_{d,r}$ over a semiring as well as its integer-exponent
generalization over a division ring (used to realize the Hilbert matrix at $d = 1, r = -1$),
establishes the anti-diagonal constancy, symmetry, and canonical Hankel matrix identification at
$d = 1$, records the explicit $4 \times 4$ lattice examples, and defines the symmetric
multiplication table power lattices $M^{(r)}_n$, $M_n$, and the Core APD Value
$V_{\mathrm{Core}}(n)$.

## Main declarations

* `Papers.arxiv_2512_18169.rowShiftedPowerLattice`: the $n$-th order $d$-shifted $r$-th power
  lattice with $(i, j)$-entry $(j + (i - 1)d)^r$ in 1-based indexing.
* `Papers.arxiv_2512_18169.rowShiftedPowerLattice_one_shift_transpose`,
  `Papers.arxiv_2512_18169.rowShiftedPowerLattice_one_shift_hankel`,
  `Papers.arxiv_2512_18169.rowShiftedPowerLattice_one_shift_eq_hankelMatrix`: symmetry,
  anti-diagonal constancy, and identification with `NumericalAnalysis.hankelMatrix` at $d = 1$.
* `Papers.arxiv_2512_18169.rowShiftedPowerLattice_four_four_one`,
  `Papers.arxiv_2512_18169.rowShiftedPowerLattice_four_four_two`,
  `Papers.arxiv_2512_18169.rowShiftedPowerLattice_four_one_one`,
  `Papers.arxiv_2512_18169.rowShiftedPowerLattice_four_one_two`: exact $4 \times 4$ matrix
  identities for Examples 1--4.
* `Papers.arxiv_2512_18169.zpowRowShiftedPowerLattice`,
  `Papers.arxiv_2512_18169.zpowRowShiftedPowerLattice_natCast`: integer-shift and
  integer-exponent row-shifted power lattice over a division ring and agreement with
  `rowShiftedPowerLattice` on non-negative parameters.
* `Papers.arxiv_2512_18169.multTablePowerLattice`, `Papers.arxiv_2512_18169.multTableMatrix`,
  `Papers.arxiv_2512_18169.multTablePowerLattice_transpose`: the $n$-th order multiplication
  table $r$-th power lattice $M^{(r)}_n[i, j] = (i \cdot j)^r$, its specialization
  $M_n = M^{(1)}_n$, and matrix symmetry.
* `Papers.arxiv_2512_18169.coreApdValue`: the Core APD Value
  $V_{\mathrm{Core}}(n) = T_{n-1}! \cdot \prod_{k=1}^{n-1} k!$.

## Source correspondence

* Section 7.1 (Definition of row-shifted $r$-th power lattice): `rowShiftedPowerLattice`.
* Sections 7.2--7.3 (Examples 1--4, Hankel and skew-diagonal remarks):
  `rowShiftedPowerLattice_four_four_one`, `rowShiftedPowerLattice_four_four_two`,
  `rowShiftedPowerLattice_one_shift_apply`, `rowShiftedPowerLattice_one_shift_transpose`,
  `rowShiftedPowerLattice_one_shift_hankel`, `rowShiftedPowerLattice_one_shift_eq_hankelMatrix`,
  `rowShiftedPowerLattice_four_one_one`, `rowShiftedPowerLattice_four_one_two`.
* Section 8.2 (Interpretation of the Hilbert matrix as a $(d = 1, r = -1)$ row-shifted power
  lattice): `zpowRowShiftedPowerLattice`, `zpowRowShiftedPowerLattice_natCast`.
* Sections 9.1 & 9.4 (Definition 7 `\label{def:multiplication-table-matrix}`, Remark 3
  `\label{rem:superfactorial}`, Definition 8 $V_{\mathrm{Core}}(n)$): `multTablePowerLattice`,
  `multTablePowerLattice_transpose`, `multTableMatrix`, `superFactorial_eq_prod_Icc`,
  `coreApdValue`, `coreApdValue_eq_prod_Icc`.
-/

public section

namespace Papers.arxiv_2512_18169

open Matrix PaperLib

/-! ### 1. Row-shifted $r$-th power lattices and Hankel structure (Sections 7.1--7.3) -/

/-- The $n$-th order **row-shifted $r$-th power lattice** with shift $d$, whose $(i, j)$-entry in
1-based indexing is $(j + (i - 1)d)^r$. -/
def rowShiftedPowerLattice (R : Type*) [Semiring R] (n d r : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (((j.1 + 1 + i.1 * d) ^ r : ℕ) : R)

/-- Definitional unfolding of `rowShiftedPowerLattice`. -/
theorem rowShiftedPowerLattice_def (R : Type*) [Semiring R] (n d r : ℕ) :
    rowShiftedPowerLattice R n d r =
      Matrix.of fun i j : Fin n ↦ (((j.1 + 1 + i.1 * d) ^ r : ℕ) : R) := by rfl

@[simp, grind =]
theorem rowShiftedPowerLattice_apply (R : Type*) [Semiring R] (n d r : ℕ) (i j : Fin n) :
    rowShiftedPowerLattice R n d r i j = (((j.1 + 1 + i.1 * d) ^ r : ℕ) : R) := by rfl

/-- When $d = 1$, the $(i, j)$-entry of the skew-diagonal $r$-th power lattice depends only on
the index sum $i + j$, equal to $(i + j + 1)^r$ in 0-based `Fin n` coordinates. -/
theorem rowShiftedPowerLattice_one_shift_apply (R : Type*) [Semiring R] (n r : ℕ) (i j : Fin n) :
    rowShiftedPowerLattice R n 1 r i j = (((i.1 + j.1 + 1) ^ r : ℕ) : R) := by
  rw [rowShiftedPowerLattice_apply]
  congr 2
  omega

/-- Symmetry of the skew-diagonal $r$-th power lattice ($d = 1$). -/
@[simp]
theorem rowShiftedPowerLattice_one_shift_transpose (R : Type*) [Semiring R] (n r : ℕ) :
    (rowShiftedPowerLattice R n 1 r)ᵀ = rowShiftedPowerLattice R n 1 r := by
  ext i j
  simp only [Matrix.transpose_apply, rowShiftedPowerLattice_one_shift_apply]
  congr 2
  omega

/-- Hankel anti-diagonal constancy of the skew-diagonal $r$-th power lattice ($d = 1$): entries
along each anti-diagonal $i + j = k + l$ coincide. -/
theorem rowShiftedPowerLattice_one_shift_hankel (R : Type*) [Semiring R] {n r : ℕ}
    {i j k l : Fin n} (h : i.1 + j.1 = k.1 + l.1) :
    rowShiftedPowerLattice R n 1 r i j = rowShiftedPowerLattice R n 1 r k l := by
  simp only [rowShiftedPowerLattice_one_shift_apply, h]

/-- Canonical Hankel matrix realization of the skew-diagonal $r$-th power lattice ($d = 1$),
generated by the shifted $r$-th power sequence $k \mapsto (k + 1)^r$. -/
theorem rowShiftedPowerLattice_one_shift_eq_hankelMatrix (R : Type*) [Semiring R] (n r : ℕ) :
    rowShiftedPowerLattice R n 1 r =
      NumericalAnalysis.hankelMatrix n (fun k ↦ (((k + 1) ^ r : ℕ) : R)) := by
  ext i j
  simp only [rowShiftedPowerLattice_one_shift_apply, NumericalAnalysis.hankelMatrix_def,
    Matrix.of_apply]

/-! ### 2. Concrete $4 \times 4$ lattice examples (Sections 7.2--7.3, Examples 1--4) -/

/-- Explicit $4 \times 4$ matrix form of the $4$-th order $4$-shifted $1$-st power lattice
(natural square of consecutive integers $1, \dots, 16$). -/
theorem rowShiftedPowerLattice_four_four_one :
    rowShiftedPowerLattice ℕ 4 4 1 =
      Matrix.of ![![1, 2, 3, 4], ![5, 6, 7, 8], ![9, 10, 11, 12], ![13, 14, 15, 16]] := by
  ext i j
  simp only [rowShiftedPowerLattice_apply, Matrix.of_apply]
  revert i j
  decide

/-- Explicit $4 \times 4$ matrix form of the $4$-th order $4$-shifted $2$-nd power lattice
(squared natural square). -/
theorem rowShiftedPowerLattice_four_four_two :
    rowShiftedPowerLattice ℕ 4 4 2 =
      Matrix.of ![![1, 4, 9, 16], ![25, 36, 49, 64],
        ![81, 100, 121, 144], ![169, 196, 225, 256]] := by
  ext i j
  simp only [rowShiftedPowerLattice_apply, Matrix.of_apply]
  revert i j
  decide

/-- Explicit $4 \times 4$ matrix form of the $4$-th order $1$-shifted $1$-st power skew-diagonal
lattice. -/
theorem rowShiftedPowerLattice_four_one_one :
    rowShiftedPowerLattice ℕ 4 1 1 =
      Matrix.of ![![1, 2, 3, 4], ![2, 3, 4, 5], ![3, 4, 5, 6], ![4, 5, 6, 7]] := by
  ext i j
  simp only [rowShiftedPowerLattice_apply, Matrix.of_apply]
  revert i j
  decide

/-- Explicit $4 \times 4$ matrix form of the $4$-th order $1$-shifted $2$-nd power skew-diagonal
lattice. -/
theorem rowShiftedPowerLattice_four_one_two :
    rowShiftedPowerLattice ℕ 4 1 2 =
      Matrix.of ![![1, 4, 9, 16], ![4, 9, 16, 25], ![9, 16, 25, 36], ![16, 25, 36, 49]] := by
  ext i j
  simp only [rowShiftedPowerLattice_apply, Matrix.of_apply]
  revert i j
  decide

/-! ### 3. Integer-exponent row-shifted power lattices (Section 8.2) -/

/-- The $n$-th order **integer-exponent row-shifted $r$-th power lattice** over a division ring
$K$ with integer shift $d \in \mathbb{Z}$ and integer exponent $r \in \mathbb{Z}$, whose
$(i, j)$-entry in 1-based indexing is $(j + (i - 1)d)^r$. -/
def zpowRowShiftedPowerLattice (K : Type*) [DivisionRing K] (n : ℕ) (d r : ℤ) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ (((j.1 : ℤ) + 1 + (i.1 : ℤ) * d : ℤ) : K) ^ r

/-- Definitional unfolding of `zpowRowShiftedPowerLattice`. -/
theorem zpowRowShiftedPowerLattice_def (K : Type*) [DivisionRing K] (n : ℕ) (d r : ℤ) :
    zpowRowShiftedPowerLattice K n d r =
      Matrix.of fun i j : Fin n ↦ (((j.1 : ℤ) + 1 + (i.1 : ℤ) * d : ℤ) : K) ^ r := by rfl

@[simp, grind =]
theorem zpowRowShiftedPowerLattice_apply (K : Type*) [DivisionRing K] (n : ℕ) (d r : ℤ)
    (i j : Fin n) :
    zpowRowShiftedPowerLattice K n d r i j =
      (((j.1 : ℤ) + 1 + (i.1 : ℤ) * d : ℤ) : K) ^ r := by rfl

/-- For non-negative shift $d \in \mathbb{N}$ and non-negative exponent $r \in \mathbb{N}$, the
integer-exponent row-shifted power lattice coincides with `rowShiftedPowerLattice`. -/
theorem zpowRowShiftedPowerLattice_natCast (K : Type*) [DivisionRing K] (n d r : ℕ) :
    zpowRowShiftedPowerLattice K n (d : ℤ) (r : ℤ) = rowShiftedPowerLattice K n d r := by
  ext i j
  simp only [zpowRowShiftedPowerLattice_apply, rowShiftedPowerLattice_apply, zpow_natCast]
  norm_cast

/-! ### 4. Multiplication table lattices and Core APD Value (Sections 9.1 & 9.4) -/

/-- The $n$-th order **multiplication table $r$-th power lattice** $M^{(r)}_n$ with
$(i, j)$-entry $(i \cdot j)^r$ in 1-based indexing. -/
def multTablePowerLattice (R : Type*) [Semiring R] (n r : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ ((((i.1 + 1) * (j.1 + 1)) ^ r : ℕ) : R)

/-- Definitional unfolding of `multTablePowerLattice`. -/
theorem multTablePowerLattice_def (R : Type*) [Semiring R] (n r : ℕ) :
    multTablePowerLattice R n r =
      Matrix.of fun i j : Fin n ↦ ((((i.1 + 1) * (j.1 + 1)) ^ r : ℕ) : R) := by rfl

@[simp, grind =]
theorem multTablePowerLattice_apply (R : Type*) [Semiring R] (n r : ℕ) (i j : Fin n) :
    multTablePowerLattice R n r i j = ((((i.1 + 1) * (j.1 + 1)) ^ r : ℕ) : R) := by rfl

/-- The multiplication table $r$-th power lattice $M^{(r)}_n$ is symmetric for all $n$ and $r$. -/
@[simp]
theorem multTablePowerLattice_transpose (R : Type*) [Semiring R] (n r : ℕ) :
    (multTablePowerLattice R n r)ᵀ = multTablePowerLattice R n r := by
  ext i j
  simp only [Matrix.transpose_apply, multTablePowerLattice_apply]
  rw [Nat.mul_comm]

/-- The $n$-th order **multiplication table lattice** $M_n = M^{(1)}_n$. -/
def multTableMatrix (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  multTablePowerLattice R n 1

/-- Definitional unfolding of `multTableMatrix`. -/
theorem multTableMatrix_def (R : Type*) [Semiring R] (n : ℕ) :
    multTableMatrix R n = multTablePowerLattice R n 1 := by rfl

@[simp, grind =]
theorem multTableMatrix_apply (R : Type*) [Semiring R] (n : ℕ) (i j : Fin n) :
    multTableMatrix R n i j = (((i.1 + 1) * (j.1 + 1) : ℕ) : R) := by
  simp [multTableMatrix_def]

/-- The multiplication table lattice $M_n$ is symmetric. -/
@[simp]
theorem multTableMatrix_transpose (R : Type*) [Semiring R] (n : ℕ) :
    (multTableMatrix R n)ᵀ = multTableMatrix R n := by
  rw [multTableMatrix_def, multTablePowerLattice_transpose]

/-- `Nat.superFactorial k` equals the product $\prod_{j=1}^k j!$. -/
theorem superFactorial_eq_prod_Icc (k : ℕ) :
    Nat.superFactorial k = ∏ j ∈ Finset.Icc 1 k, j.factorial :=
  (Nat.prod_Icc_factorial k).symm

/-- The **Core APD Value** $V_{\mathrm{Core}}(n) = T_{n-1}! \cdot \prod_{k=1}^{n-1} k!$. -/
@[expose] def coreApdValue (n : ℕ) : ℕ :=
  (triangular (n - 1)).factorial * Nat.superFactorial (n - 1)

/-- Definitional unfolding of `coreApdValue`. -/
theorem coreApdValue_def (n : ℕ) :
    coreApdValue n = (triangular (n - 1)).factorial * Nat.superFactorial (n - 1) := rfl

/-- Expanded product form $V_{\mathrm{Core}}(n) = T_{n-1}! \cdot \prod_{k=1}^{n-1} k!$. -/
theorem coreApdValue_eq_prod_Icc (n : ℕ) :
    coreApdValue n =
      (triangular (n - 1)).factorial * ∏ k ∈ Finset.Icc 1 (n - 1), k.factorial := by
  rw [coreApdValue_def, superFactorial_eq_prod_Icc]

end Papers.arxiv_2512_18169
