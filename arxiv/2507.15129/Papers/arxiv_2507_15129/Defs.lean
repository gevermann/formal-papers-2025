module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rivin, "Counting Matrices in SL3(Z)
   with Fixed Completely Split Character Polynomial: Preliminary Upper Bounds",
   arXiv:2507.15129, https://arxiv.org/abs/2507.15129. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Counting Matrices in $\mathrm{SL}_n(\mathbb{Z})$

This module defines the canonical matrix height norms, characteristic polynomials, counting
functions, and normal-form matrix constructors studied in Igor Rivin, *Counting Matrices in
$\mathrm{SL}_3(\mathbb{Z})$ with Fixed Completely Split Character Polynomial: Preliminary Upper
Bounds* (`arXiv:2507.15129`).

## Main declarations

* `Papers.arxiv_2507_15129.infHeight`: entrywise supremum norm $\max_{i,j} |A_{i,j}|$ of an
  integer matrix, valued in $\mathbb{R}$.
* `Papers.arxiv_2507_15129.lpHeight`, `Papers.arxiv_2507_15129.frobeniusHeight`: entrywise
  $\ell^p$ and Frobenius ($p = 2$) matrix heights.
* `Papers.arxiv_2507_15129.charpolyCount`, `Papers.arxiv_2507_15129.charpolyCountLp`:
  counting functions $N_p(H)$ for matrices in $\mathrm{SL}_n(\mathbb{Z})$ with fixed
  characteristic polynomial $p$ and bounded height.
* `Papers.arxiv_2507_15129.mixedPoly`, `Papers.arxiv_2507_15129.unipotentCubicPoly`,
  `Papers.arxiv_2507_15129.splitTwoEigenPoly`, `Papers.arxiv_2507_15129.unipotentPoly`:
  completely split characteristic polynomials $(x+1)^2(x-1)$, $(x-1)^3$, $(x-1)^a(x+1)^b$,
  and $(x-1)^n$.
* `Papers.arxiv_2507_15129.mixedUpperTri`, `Papers.arxiv_2507_15129.unipotentUpperTri`,
  `Papers.arxiv_2507_15129.lowerUnipotent3`, `Papers.arxiv_2507_15129.upperBlockMatrix`:
  rank-3 and general-dimension upper-block normal-form constructors.
* `Papers.arxiv_2507_15129.IsIntegrallyConjugate`,
  `Papers.arxiv_2507_15129.IsQDiagonalizable`: $\mathrm{SL}_n(\mathbb{Z})$-conjugacy and
  $\mathbb{Q}$-diagonalizability predicates with concrete non-vacuity producers.

## Source correspondence

* `main.tex` lines 68--75: counting functions $N_p(H)$,
  $\|A\|_\infty$, $p_1(x) = (x+1)^2(x-1)$, and $p_2(x) = (x-1)^3$.
* `main.tex` lines 110--124, 233--236, 455--459: rank-3 upper
  triangular matrices $T(a,b,c)$, $U(a,b,c)$ and lower unipotent matrices $L(u_{21},u_{31},u_{32})$.
* `main.tex` lines 280--301, 334--338, 421--431: general-dimension
  two-eigenvalue polynomials, upper block normal forms, and $\ell^p$ heights.
-/

public section

namespace Papers.arxiv_2507_15129

open Matrix Polynomial

/-- Extensionality helper for $3 \times 3$ matrices avoiding case-splitting tactic chains. -/
theorem ext_fin_three {R : Type*} {M N : Matrix (Fin 3) (Fin 3) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) :
    M = N := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  match i, j with
  | 0, 0 => exact h00
  | 0, 1 => exact h01
  | 0, 2 => exact h02
  | 1, 0 => exact h10
  | 1, 1 => exact h11
  | 1, 2 => exact h12
  | 2, 0 => exact h20
  | 2, 1 => exact h21
  | 2, 2 => exact h22
  | k + 3, _ => omega
  | _, k + 3 => omega

private theorem cast_natAbs_eq_abs_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-! ### Entrywise height norms and counting functions -/

/-- Entrywise supremum height $\|A\|_\infty = \max_{i,j} |A_{i,j}|$ of an integer matrix,
valued in $\mathbb{R}$. -/
def infHeight {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) : ℝ :=
  ((Finset.univ.sup fun ij : m × n ↦ (A ij.1 ij.2).natAbs : ℕ) : ℝ)

theorem infHeight_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    infHeight A = ((Finset.univ.sup fun ij : m × n ↦ (A ij.1 ij.2).natAbs : ℕ) : ℝ) := by
  rfl

@[simp]
theorem infHeight_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    0 ≤ infHeight A := by
  exact Nat.cast_nonneg _

@[simp]
theorem infHeight_zero (m n : Type*) [Fintype m] [Fintype n] :
    infHeight (0 : Matrix m n ℤ) = 0 := by
  simp [infHeight]

/-- Every matrix entry is bounded in absolute value by `infHeight A`. -/
theorem abs_entry_le_infHeight {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) (i : m) (j : n) :
    |(A i j : ℝ)| ≤ infHeight A := by
  have hle : (A i j).natAbs ≤ Finset.univ.sup fun ij : m × n ↦ (A ij.1 ij.2).natAbs :=
    Finset.le_sup (f := fun ij : m × n ↦ (A ij.1 ij.2).natAbs) (Finset.mem_univ (i, j))
  rw [← cast_natAbs_eq_abs_real, infHeight_def]
  exact Nat.cast_le.mpr hle

/-- For `0 ≤ H`, `infHeight A ≤ H` holds if and only if every entry has absolute value at most
`H`. -/
theorem infHeight_le_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℤ} {H : ℝ} (hH : 0 ≤ H) :
    infHeight A ≤ H ↔ ∀ i j, |(A i j : ℝ)| ≤ H := by
  constructor
  · intro h i j
    exact (abs_entry_le_infHeight A i j).trans h
  · intro h
    by_cases hne : (Finset.univ : Finset (m × n)).Nonempty
    · obtain ⟨⟨i, j⟩, _, hsup⟩ :=
        Finset.exists_mem_eq_sup Finset.univ hne (fun ij : m × n ↦ (A ij.1 ij.2).natAbs)
      rw [infHeight_def, hsup, cast_natAbs_eq_abs_real]
      exact h i j
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simpa [infHeight, hne] using hH

/-- Entrywise $\ell^p$ height $H_p(A) = \bigl(\sum_{i,j} |A_{i,j}|^p\bigr)^{1/p}$ of an integer
matrix for real $p$. -/
noncomputable def lpHeight {m n : Type*} [Fintype m] [Fintype n]
    (p : ℝ) (A : Matrix m n ℤ) : ℝ :=
  (∑ ij : m × n, |(A ij.1 ij.2 : ℝ)| ^ p) ^ (1 / p)

theorem lpHeight_def {m n : Type*} [Fintype m] [Fintype n] (p : ℝ) (A : Matrix m n ℤ) :
    lpHeight p A = (∑ ij : m × n, |(A ij.1 ij.2 : ℝ)| ^ p) ^ (1 / p) := by
  rfl

/-- Frobenius ($\ell^2$) matrix height $H_2(A) = \|A\|_2$. -/
noncomputable def frobeniusHeight {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) : ℝ :=
  lpHeight 2 A

theorem frobeniusHeight_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    frobeniusHeight A = lpHeight 2 A := by
  rfl

/-- Finiteness of the set of $m \times n$ integer matrices of supremum height at most $H$. -/
theorem finite_matrix_infHeight_le (m n : Type*) [Fintype m] [Fintype n] (H : ℝ) :
    {A : Matrix m n ℤ | infHeight A ≤ H}.Finite := by
  by_cases hH : 0 ≤ H
  · let k : ℤ := ⌊H⌋ + 1
    have hsub : {A : Matrix m n ℤ | infHeight A ≤ H} ⊆
        {A : Matrix m n ℤ | ∀ i j, A i j ∈ Set.Icc (-k) k} := by
      intro A hA i j
      have hij : |(A i j : ℝ)| ≤ H := (infHeight_le_iff hH).mp hA i j
      have hlt : H < (k : ℝ) := by
        dsimp [k]
        push_cast
        exact Int.lt_floor_add_one H
      have habs : |(A i j : ℝ)| ≤ (k : ℝ) := hij.trans hlt.le
      have habsZ : |A i j| ≤ k := by
        exact_mod_cast habs
      exact abs_le.mp habsZ
    have hbox : {A : Matrix m n ℤ | ∀ i j, A i j ∈ Set.Icc (-k) k}.Finite := by
      classical
      let e : Matrix m n ℤ ≃ (m × n → ℤ) :=
        { toFun := fun A ij ↦ A ij.1 ij.2
          invFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hpi : (Set.pi Set.univ fun _ : m × n ↦ Set.Icc (-k) k).Finite :=
        Set.Finite.pi fun _ ↦ Set.finite_Icc (-k) k
      refine (hpi.preimage e.injective.injOn).subset ?_
      intro A hA ij _
      exact hA ij.1 ij.2
    exact hbox.subset hsub
  · refine Set.Finite.subset Set.finite_empty ?_
    intro A hA
    exact False.elim (hH ((infHeight_nonneg A).trans hA))

/-- Finiteness of the set of matrices in $\mathrm{SL}_n(\mathbb{Z})$ with supremum height at most
$H$. -/
theorem finite_sl_infHeight_le (n : ℕ) (H : ℝ) :
    {A : SpecialLinearGroup (Fin n) ℤ | infHeight (A : Matrix (Fin n) (Fin n) ℤ) ≤ H}.Finite :=
  (finite_matrix_infHeight_le (Fin n) (Fin n) H).preimage Subtype.val_injective.injOn

/-- Counting function $N_p(H) = \#\{A \in \mathrm{SL}_n(\mathbb{Z}) : \chi_A = p,\ \|A\|_\infty
\le H\}$. -/
noncomputable def charpolyCount (n : ℕ) (p : ℤ[X]) (H : ℝ) : ℕ :=
  Set.ncard {A : SpecialLinearGroup (Fin n) ℤ |
    (A : Matrix (Fin n) (Fin n) ℤ).charpoly = p ∧
      infHeight (A : Matrix (Fin n) (Fin n) ℤ) ≤ H}

theorem charpolyCount_def (n : ℕ) (p : ℤ[X]) (H : ℝ) :
    charpolyCount n p H =
      Set.ncard {A : SpecialLinearGroup (Fin n) ℤ |
        (A : Matrix (Fin n) (Fin n) ℤ).charpoly = p ∧
          infHeight (A : Matrix (Fin n) (Fin n) ℤ) ≤ H} := by
  rfl

/-- Counting function $\#\{A \in \mathrm{SL}_n(\mathbb{Z}) : \chi_A = p,\ H_q(A) \le H\}$ with
respect to the entrywise $\ell^q$ height. -/
noncomputable def charpolyCountLp (n : ℕ) (q : ℝ) (p : ℤ[X]) (H : ℝ) : ℕ :=
  Set.ncard {A : SpecialLinearGroup (Fin n) ℤ |
    (A : Matrix (Fin n) (Fin n) ℤ).charpoly = p ∧
      lpHeight q (A : Matrix (Fin n) (Fin n) ℤ) ≤ H}

theorem charpolyCountLp_def (n : ℕ) (q : ℝ) (p : ℤ[X]) (H : ℝ) :
    charpolyCountLp n q p H =
      Set.ncard {A : SpecialLinearGroup (Fin n) ℤ |
        (A : Matrix (Fin n) (Fin n) ℤ).charpoly = p ∧
          lpHeight q (A : Matrix (Fin n) (Fin n) ℤ) ≤ H} := by
  rfl

/-- Monotonicity of `charpolyCount` in the height bound `H`. -/
theorem charpolyCount_mono (n : ℕ) (p : ℤ[X]) {H₁ H₂ : ℝ} (hH : H₁ ≤ H₂) :
    charpolyCount n p H₁ ≤ charpolyCount n p H₂ := by
  refine Set.ncard_le_ncard (fun A hA ↦ ⟨hA.1, hA.2.trans hH⟩) ?_
  exact (finite_sl_infHeight_le n H₂).subset fun A hA ↦ hA.2

/-! ### Completely split characteristic polynomials -/

/-- The mixed completely split cubic polynomial $p_1(x) = (x + 1)^2 (x - 1) \in \mathbb{Z}[x]$. -/
noncomputable def mixedPoly : ℤ[X] :=
  (X + 1) ^ 2 * (X - 1)

theorem mixedPoly_def : mixedPoly = (X + 1) ^ 2 * (X - 1) := by
  rfl

/-- The unipotent cubic polynomial $p_2(x) = (x - 1)^3 \in \mathbb{Z}[x]$. -/
noncomputable def unipotentCubicPoly : ℤ[X] :=
  (X - 1) ^ 3

theorem unipotentCubicPoly_def : unipotentCubicPoly = (X - 1) ^ 3 := by
  rfl

/-- General two-eigenvalue completely split polynomial $p(x) = (x - 1)^a (x + 1)^b \in
\mathbb{Z}[x]$. -/
noncomputable def splitTwoEigenPoly (a b : ℕ) : ℤ[X] :=
  (X - 1) ^ a * (X + 1) ^ b

theorem splitTwoEigenPoly_def (a b : ℕ) :
    splitTwoEigenPoly a b = (X - 1) ^ a * (X + 1) ^ b := by
  rfl

/-- General all-unipotent polynomial $p(x) = (x - 1)^n \in \mathbb{Z}[x]$. -/
noncomputable def unipotentPoly (n : ℕ) : ℤ[X] :=
  (X - 1) ^ n

theorem unipotentPoly_def (n : ℕ) : unipotentPoly n = (X - 1) ^ n := by
  rfl

@[simp]
theorem splitTwoEigenPoly_one_two : splitTwoEigenPoly 1 2 = mixedPoly := by
  simp [splitTwoEigenPoly, mixedPoly, mul_comm]

@[simp]
theorem splitTwoEigenPoly_zero_right (n : ℕ) : splitTwoEigenPoly n 0 = unipotentPoly n := by
  simp [splitTwoEigenPoly, unipotentPoly]

@[simp]
theorem unipotentPoly_three : unipotentPoly 3 = unipotentCubicPoly := by
  rfl

/-- Counting function $N_{(x+1)^2(x-1)}(H)$ for $\mathrm{SL}_3(\mathbb{Z})$. -/
noncomputable def countingMixed (H : ℝ) : ℕ :=
  charpolyCount 3 mixedPoly H

theorem countingMixed_def (H : ℝ) : countingMixed H = charpolyCount 3 mixedPoly H := by
  rfl

/-- Counting function $N_{(x-1)^3}(H)$ for $\mathrm{SL}_3(\mathbb{Z})$. -/
noncomputable def countingUnipotent3 (H : ℝ) : ℕ :=
  charpolyCount 3 unipotentCubicPoly H

theorem countingUnipotent3_def (H : ℝ) :
    countingUnipotent3 H = charpolyCount 3 unipotentCubicPoly H := by
  rfl

/-! ### Rank-3 normal-form and unipotent conjugation matrices -/

/-- Underlying $3 \times 3$ integer matrix of $T(a, b, c) = \begin{pmatrix} -1 & a & b \\
0 & -1 & c \\ 0 & 0 & 1 \end{pmatrix}$. -/
def mixedUpperTriMat (a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1
    | 0, 1 => a
    | 0, 2 => b
    | 1, 0 => 0
    | 1, 1 => -1
    | 1, 2 => c
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 1

@[simp]
theorem mixedUpperTriMat_apply (a b c : ℤ) (i j : Fin 3) :
    mixedUpperTriMat a b c i j =
      match i, j with
      | 0, 0 => -1
      | 0, 1 => a
      | 0, 2 => b
      | 1, 0 => 0
      | 1, 1 => -1
      | 1, 2 => c
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => 1 := by
  rfl

@[simp]
theorem det_mixedUpperTriMat (a b c : ℤ) : (mixedUpperTriMat a b c).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [mixedUpperTriMat]

/-- Upper triangular representative $T(a, b, c) \in \mathrm{SL}_3(\mathbb{Z})$ for the mixed
polynomial $(x + 1)^2 (x - 1)$. -/
def mixedUpperTri (a b c : ℤ) : SpecialLinearGroup (Fin 3) ℤ :=
  ⟨mixedUpperTriMat a b c, det_mixedUpperTriMat a b c⟩

@[simp]
theorem coe_mixedUpperTri (a b c : ℤ) :
    (mixedUpperTri a b c : Matrix (Fin 3) (Fin 3) ℤ) = mixedUpperTriMat a b c := by
  rfl

/-- Every matrix $T(a, b, c)$ is upper triangular. -/
theorem isUpperTriangular_mixedUpperTriMat (a b c : ℤ) :
    (mixedUpperTriMat a b c).IsUpperTriangular := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  change j < i at hij
  match i, j with
  | 1, 0 => rfl
  | 2, 0 => rfl
  | 2, 1 => rfl
  | 0, _ => omega
  | 1, _ + 1 => omega
  | 2, _ + 2 => omega
  | _ + 3, _ => omega

/-- Every matrix $T(a, b, c)$ has characteristic polynomial $(X + 1)^2 (X - 1)$. -/
@[simp]
theorem charpoly_mixedUpperTriMat (a b c : ℤ) :
    (mixedUpperTriMat a b c).charpoly = mixedPoly := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (isUpperTriangular_mixedUpperTriMat a b c)]
  rw [Fin.prod_univ_three]
  dsimp [mixedUpperTriMat, mixedPoly]
  simp only [map_neg, map_one, sub_neg_eq_add]
  ring

/-- Underlying $3 \times 3$ integer matrix of $U(a, b, c) = \begin{pmatrix} 1 & a & b \\
0 & 1 & c \\ 0 & 0 & 1 \end{pmatrix}$. -/
def unipotentUpperTriMat (a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => a
    | 0, 2 => b
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => c
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 1

@[simp]
theorem unipotentUpperTriMat_apply (a b c : ℤ) (i j : Fin 3) :
    unipotentUpperTriMat a b c i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => a
      | 0, 2 => b
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => c
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => 1 := by
  rfl

@[simp]
theorem det_unipotentUpperTriMat (a b c : ℤ) : (unipotentUpperTriMat a b c).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [unipotentUpperTriMat]

/-- Upper unitriangular representative $U(a, b, c) \in \mathrm{SL}_3(\mathbb{Z})$. -/
def unipotentUpperTri (a b c : ℤ) : SpecialLinearGroup (Fin 3) ℤ :=
  ⟨unipotentUpperTriMat a b c, det_unipotentUpperTriMat a b c⟩

@[simp]
theorem coe_unipotentUpperTri (a b c : ℤ) :
    (unipotentUpperTri a b c : Matrix (Fin 3) (Fin 3) ℤ) = unipotentUpperTriMat a b c := by
  rfl

/-- Every matrix $U(a, b, c)$ is upper unitriangular. -/
theorem isUpperUnitriangular_unipotentUpperTriMat (a b c : ℤ) :
    (unipotentUpperTriMat a b c).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change j < i at hij
    match i, j with
    | 1, 0 => rfl
    | 2, 0 => rfl
    | 2, 1 => rfl
    | 0, _ => omega
    | 1, _ + 1 => omega
    | 2, _ + 2 => omega
    | _ + 3, _ => omega
  · intro ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => omega

/-- Every matrix $U(a, b, c)$ has characteristic polynomial $(X - 1)^3$. -/
@[simp]
theorem charpoly_unipotentUpperTriMat (a b c : ℤ) :
    (unipotentUpperTriMat a b c).charpoly = unipotentCubicPoly := by
  have htri : (unipotentUpperTriMat a b c).IsUpperTriangular :=
    (isUpperUnitriangular_unipotentUpperTriMat a b c).isUpperTriangular
  rw [Matrix.charpoly_of_isUpperTriangular _ htri]
  rw [Fin.prod_univ_three]
  simp [unipotentUpperTriMat, unipotentCubicPoly]
  ring

/-- Underlying $3 \times 3$ integer matrix of $L(u_{21}, u_{31}, u_{32}) =
\begin{pmatrix} 1 & 0 & 0 \\ u_{21} & 1 & 0 \\ u_{31} & u_{32} & 1 \end{pmatrix}$. -/
def lowerUnipotent3Mat (u21 u31 u32 : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 0
    | 1, 0 => u21
    | 1, 1 => 1
    | 1, 2 => 0
    | 2, 0 => u31
    | 2, 1 => u32
    | 2, 2 => 1

@[simp]
theorem lowerUnipotent3Mat_apply (u21 u31 u32 : ℤ) (i j : Fin 3) :
    lowerUnipotent3Mat u21 u31 u32 i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 0, 2 => 0
      | 1, 0 => u21
      | 1, 1 => 1
      | 1, 2 => 0
      | 2, 0 => u31
      | 2, 1 => u32
      | 2, 2 => 1 := by
  rfl

@[simp]
theorem det_lowerUnipotent3Mat (u21 u31 u32 : ℤ) :
    (lowerUnipotent3Mat u21 u31 u32).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [lowerUnipotent3Mat]

/-- Lower unitriangular matrix $L(u_{21}, u_{31}, u_{32}) \in \mathrm{SL}_3(\mathbb{Z})$. -/
def lowerUnipotent3 (u21 u31 u32 : ℤ) : SpecialLinearGroup (Fin 3) ℤ :=
  ⟨lowerUnipotent3Mat u21 u31 u32, det_lowerUnipotent3Mat u21 u31 u32⟩

@[simp]
theorem coe_lowerUnipotent3 (u21 u31 u32 : ℤ) :
    (lowerUnipotent3 u21 u31 u32 : Matrix (Fin 3) (Fin 3) ℤ) =
      lowerUnipotent3Mat u21 u31 u32 := by
  rfl

/-- Explicit inverse formula for $L(u_{21}, u_{31}, u_{32}) \in \mathrm{SL}_3(\mathbb{Z})$. -/
theorem inv_lowerUnipotent3 (u21 u31 u32 : ℤ) :
    (lowerUnipotent3 u21 u31 u32)⁻¹ =
      lowerUnipotent3 (-u21) (u21 * u32 - u31) (-u32) := by
  apply mul_left_cancel (a := lowerUnipotent3 u21 u31 u32)
  rw [mul_inv_cancel]
  apply Subtype.ext
  change (1 : Matrix (Fin 3) (Fin 3) ℤ) =
    lowerUnipotent3Mat u21 u31 u32 * lowerUnipotent3Mat (-u21) (u21 * u32 - u31) (-u32)
  refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [lowerUnipotent3Mat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [lowerUnipotent3Mat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [lowerUnipotent3Mat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [lowerUnipotent3Mat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [lowerUnipotent3Mat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [lowerUnipotent3Mat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [lowerUnipotent3Mat, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp [lowerUnipotent3Mat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [lowerUnipotent3Mat, Matrix.mul_apply, Fin.sum_univ_three]

/-- Explicit inverse formula for $U(x, y, z) \in \mathrm{SL}_3(\mathbb{Z})$. -/
theorem inv_unipotentUpperTri (x y z : ℤ) :
    (unipotentUpperTri x y z)⁻¹ =
      unipotentUpperTri (-x) (x * z - y) (-z) := by
  apply mul_left_cancel (a := unipotentUpperTri x y z)
  rw [mul_inv_cancel]
  apply Subtype.ext
  change (1 : Matrix (Fin 3) (Fin 3) ℤ) =
    unipotentUpperTriMat x y z * unipotentUpperTriMat (-x) (x * z - y) (-z)
  refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [unipotentUpperTriMat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [unipotentUpperTriMat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [unipotentUpperTriMat, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp [unipotentUpperTriMat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [unipotentUpperTriMat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [unipotentUpperTriMat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [unipotentUpperTriMat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [unipotentUpperTriMat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [unipotentUpperTriMat, Matrix.mul_apply, Fin.sum_univ_three]

/-! ### General-dimension upper-block normal forms and conjugacy predicates -/

/-- Predicate that a square matrix is strictly upper triangular (upper triangular with zero
diagonal). -/
def IsStrictlyUpperTriangularInt {m : Type*} [LT m] (M : Matrix m m ℤ) : Prop :=
  M.IsUpperTriangular ∧ ∀ i : m, M i i = 0

@[simp]
theorem isStrictlyUpperTriangularInt_iff {m : Type*} [LT m] {M : Matrix m m ℤ} :
    IsStrictlyUpperTriangularInt M ↔ M.IsUpperTriangular ∧ ∀ i : m, M i i = 0 := by
  rfl

/-- The zero matrix is strictly upper triangular (concrete producer for
`IsStrictlyUpperTriangularInt`). -/
theorem isStrictlyUpperTriangularInt_zero (m : Type*) [LT m] :
    IsStrictlyUpperTriangularInt (0 : Matrix m m ℤ) :=
  ⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Nonzero $2 \times 2$ strictly upper triangular matrix producer. -/
theorem exists_nonzero_strictlyUpperTriangularInt :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M ≠ 0 ∧ IsStrictlyUpperTriangularInt M := by
  refine ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0, ?_, ?_⟩
  · intro h
    have h01 : (Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℤ) else 0)) 0 1 = 0 := by
      rw [h]
      rfl
    norm_num at h01
  · refine ⟨?_, ?_⟩
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      change j < i at hij
      match i, j with
      | 1, 0 => simp
      | 0, _ => omega
      | 1, _ + 1 => omega
      | _ + 2, _ => omega
    · intro ⟨i, hi⟩
      match i with
      | 0 => simp
      | 1 => simp
      | _ + 2 => omega

/-- Upper block matrix $\begin{pmatrix} I_a + X & B \\ 0 & -I_b + Y \end{pmatrix}$ indexed on
`Fin (a + b)` via `finSumFinEquiv`. -/
def upperBlockMatrix {a b : ℕ}
    (X : Matrix (Fin a) (Fin a) ℤ) (Y : Matrix (Fin b) (Fin b) ℤ)
    (B : Matrix (Fin a) (Fin b) ℤ) : Matrix (Fin (a + b)) (Fin (a + b)) ℤ :=
  (Matrix.fromBlocks (1 + X) B 0 (-1 + Y)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem upperBlockMatrix_def {a b : ℕ}
    (X : Matrix (Fin a) (Fin a) ℤ) (Y : Matrix (Fin b) (Fin b) ℤ)
    (B : Matrix (Fin a) (Fin b) ℤ) :
    upperBlockMatrix X Y B =
      (Matrix.fromBlocks (1 + X) B 0 (-1 + Y)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  rfl

/-- Integral conjugacy in $\mathrm{SL}_n(\mathbb{Z})$: $B = P A P^{-1}$ for some $P \in
\mathrm{SL}_n(\mathbb{Z})$. -/
def IsIntegrallyConjugate {n : ℕ} (A B : SpecialLinearGroup (Fin n) ℤ) : Prop :=
  ∃ P : SpecialLinearGroup (Fin n) ℤ, P * A * P⁻¹ = B

@[simp]
theorem isIntegrallyConjugate_iff {n : ℕ} {A B : SpecialLinearGroup (Fin n) ℤ} :
    IsIntegrallyConjugate A B ↔ ∃ P : SpecialLinearGroup (Fin n) ℤ, P * A * P⁻¹ = B := by
  rfl

/-- Reflexivity producer for `IsIntegrallyConjugate`. -/
theorem isIntegrallyConjugate_refl {n : ℕ} (A : SpecialLinearGroup (Fin n) ℤ) :
    IsIntegrallyConjugate A A :=
  ⟨1, by simp⟩

/-- Characteristic polynomial invariance under $\mathrm{SL}_n(\mathbb{Z})$-conjugation. -/
theorem charpoly_conj_sl {n : ℕ} (P A : SpecialLinearGroup (Fin n) ℤ) :
    ((P * A * P⁻¹ : SpecialLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ).charpoly =
      (A : Matrix (Fin n) (Fin n) ℤ).charpoly := by
  have hcoe :
      ((P * A * P⁻¹ : SpecialLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
        ((P : Matrix (Fin n) (Fin n) ℤ) * (A : Matrix (Fin n) (Fin n) ℤ)) *
          ((P⁻¹ : SpecialLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) := by
    simp [mul_assoc]
  rw [hcoe, Matrix.charpoly_mul_comm, ← mul_assoc]
  have hinv :
      ((P⁻¹ : SpecialLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *
        (P : Matrix (Fin n) (Fin n) ℤ) = 1 := by
    have hmul : P⁻¹ * P = 1 := inv_mul_cancel P
    exact congrArg Subtype.val hmul
  rw [hinv, one_mul]

/-- Non-triangular concrete producer for `IsIntegrallyConjugate` in $\mathrm{SL}_3(\mathbb{Z})$
with characteristic polynomial $(x + 1)^2 (x - 1)$. -/
theorem exists_nontriangular_integrallyConjugate_mixed :
    ∃ A : SpecialLinearGroup (Fin 3) ℤ,
      (A : Matrix (Fin 3) (Fin 3) ℤ).charpoly = mixedPoly ∧
        ¬ (A : Matrix (Fin 3) (Fin 3) ℤ).IsUpperTriangular ∧
        IsIntegrallyConjugate A (mixedUpperTri 1 0 0) := by
  refine ⟨lowerUnipotent3 1 0 0 * mixedUpperTri 1 0 0 * (lowerUnipotent3 1 0 0)⁻¹, ?_, ?_, ?_⟩
  · rw [charpoly_conj_sl]
    exact charpoly_mixedUpperTriMat 1 0 0
  · intro htri
    have h10 :
        ((lowerUnipotent3 1 0 0 * mixedUpperTri 1 0 0 * (lowerUnipotent3 1 0 0)⁻¹ :
          SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 1 0 = 0 :=
      htri (by decide : (0 : Fin 3) < 1)
    have hval :
        ((lowerUnipotent3 1 0 0 * mixedUpperTri 1 0 0 * (lowerUnipotent3 1 0 0)⁻¹ :
          SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 1 0 = -1 := by
      simp [inv_lowerUnipotent3, SpecialLinearGroup.coe_mul, lowerUnipotent3Mat,
        mixedUpperTriMat, Matrix.mul_apply, Fin.sum_univ_three]
    omega
  · rw [isIntegrallyConjugate_iff]
    refine ⟨(lowerUnipotent3 1 0 0)⁻¹, ?_⟩
    group

/-- Diagonalizability of an integer matrix over $\mathbb{Q}$: existence of $P \in
\mathrm{GL}_n(\mathbb{Q})$ conjugating $A$ to a diagonal matrix. -/
def IsQDiagonalizable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ P : GeneralLinearGroup (Fin n) ℚ,
    (P.val * A.map (Int.castRingHom ℚ) * P⁻¹.val).IsDiag

@[simp]
theorem isQDiagonalizable_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} :
    IsQDiagonalizable A ↔
      ∃ P : GeneralLinearGroup (Fin n) ℚ,
        (P.val * A.map (Int.castRingHom ℚ) * P⁻¹.val).IsDiag := by
  rfl

/-- Concrete inhabitant of a $\mathbb{Q}$-diagonalizable matrix in $\mathrm{SL}_3(\mathbb{Z})$
with characteristic polynomial $(x + 1)^2 (x - 1)$. -/
theorem isQDiagonalizable_mixedUpperTriMat_zero :
    IsQDiagonalizable (mixedUpperTriMat 0 0 0) := by
  rw [isQDiagonalizable_iff]
  refine ⟨1, ?_⟩
  have hid :
      (1 : GeneralLinearGroup (Fin 3) ℚ).val *
          (mixedUpperTriMat 0 0 0).map (Int.castRingHom ℚ) *
          (1 : GeneralLinearGroup (Fin 3) ℚ)⁻¹.val =
        (mixedUpperTriMat 0 0 0).map (Int.castRingHom ℚ) := by
    simp
  rw [hid]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  match i, j with
  | 0, 1 => simp [mixedUpperTriMat]
  | 0, 2 => simp [mixedUpperTriMat]
  | 1, 0 => simp [mixedUpperTriMat]
  | 1, 2 => simp [mixedUpperTriMat]
  | 2, 0 => simp [mixedUpperTriMat]
  | 2, 1 => simp [mixedUpperTriMat]
  | 0, 0 => exact False.elim (hij rfl)
  | 1, 1 => exact False.elim (hij rfl)
  | 2, 2 => exact False.elim (hij rfl)
  | _ + 3, _ => omega
  | _, _ + 3 => omega

end Papers.arxiv_2507_15129
