module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra N. Bhat, Cristian Cobeli, Shuta
   Iwai, Zimeng Ye, Alexandru Zaharescu, "Twisted aughts of alternating involutions",
   arXiv:2509.17838, https://arxiv.org/abs/2509.17838v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basis
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

import Mathlib.Tactic.FinCases

/-!
# Alternating Involutions $K_j$ and Product Formulas

Formalization of Sections 1--2 of Bhat, Cobeli, Iwai, Ye, and Zaharescu, *Twisted aughts of
alternating involutions* (`arXiv:2509.17838v1`), under standard Lean axioms. Indices use 0-based
`Fin n` matching 1-based `1..n` via `j ↦ (j : ℕ) + 1`.

## Source correspondence & errata

- `eqDefKj`, $n=3$ examples: `stdCol`, `altRow`, `involutionK`, `involutionKUnit`,
  `involutionK_three_{zero,one,two}`.
- `Remark_G` (1)--(5): `stdCol_transpose_mul_self`, `altRow_mul_stdCol{_apply,_comm,_self}`,
  `stdCol_transpose_mul_altRow_transpose`, `altRow_mul_altRow_transpose`,
  `stdCol_mul_stdCol_transpose`, `stdCol_mul_altRow_apply`, `stdCol_transpose_mul_stdCol_of_ne`,
  `stdCol_mul_altRow_mul`.
- `LemmaInvolutionK`, `LemmaFormulaKjl`, `LemmaOrderKjl`: `involutionK_sq`, `involutionKUnit_sq`,
  `involutionK_mul_of_ne`, `involutionK_braid{_eq,}`, `involutionK_mul_cube`,
  `orderOf_involutionKUnit_mul`.
- `LemmaOrderedProducts`, `LemmaOrderedProductsReversed`, `TheoremOrderMany` (`eqProductlMany`):
  `involutionK_prod_{up,down,up_reversed,down_reversed}`, `prod_involutionK_{list,embedding}`.
- `PropositionPodDI` (matrix half, `eqKseS`, `eqPowers-{ejrj,S}`): `prodAll{Up,Down}`,
  `subdiagMatrix`, `prodAllDown_eq_subdiagMatrix`, `stdCol_mul_altRow_pow`, `subdiagMatrix_pow*`.
- **Source discrepancies**: In `PropositionPodDI` (line 1187 of `Aughts_BCIYZ_Med.tex`), the
  display for
  $K_1 \cdots K_n$ prints row $n$'s final two exponents as $2n - 1, 2n$ rather than
  $2n - 2, 2n - 1$; `prodAllUp_apply` and `prodAllUp_bottomRight` give the exact `n + (k : ℕ)`.
-/

@[expose] public section

namespace Papers.arxiv_2509_17838

open Matrix

/-! ### Basic definitions and concrete examples -/

/-- The `j`-th standard basis column vector in $\mathbb{Z}^{n \times 1}$. -/
def stdCol (n : ℕ) (j : Fin n) : Matrix (Fin n) (Fin 1) ℤ :=
  Matrix.of fun i _ ↦ if i = j then 1 else 0

theorem stdCol_def (n : ℕ) (j : Fin n) :
    stdCol n j = Matrix.of fun i _ ↦ if i = j then 1 else 0 := rfl

@[simp, grind =] theorem stdCol_apply (n : ℕ) (j i : Fin n) (k : Fin 1) :
    stdCol n j i k = if i = j then 1 else 0 := rfl

/-- `stdCol n j` equals `Matrix.single j 0 1`. -/
theorem stdCol_eq_single (n : ℕ) (j : Fin n) : stdCol n j = Matrix.single j 0 (1 : ℤ) := by
  ext i k; fin_cases k; by_cases hi : i = j <;> simp [hi, Ne.symm]

/-- The `j`-th alternating row vector $\mathbf{r}_j \in \mathbb{Z}^{1 \times n}$. -/
def altRow (n : ℕ) (j : Fin n) : Matrix (Fin 1) (Fin n) ℤ :=
  Matrix.of fun _ k ↦ (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ) + 1)

theorem altRow_def (n : ℕ) (j : Fin n) :
    altRow n j = Matrix.of fun (_ : Fin 1) (k : Fin n) ↦ (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ) + 1) :=
  rfl

@[simp, grind =] theorem altRow_apply (n : ℕ) (j : Fin n) (i : Fin 1) (k : Fin n) :
    altRow n j i k = (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ) + 1) := rfl

/-- The alternating involution matrix $K_j = I - \mathbf{e}_j \mathbf{e}_j^T +
\mathbf{e}_j \mathbf{r}_j$ over $\mathbb{Z}$. -/
def involutionK (n : ℕ) (j : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  1 - stdCol n j * (stdCol n j)ᵀ + stdCol n j * altRow n j

theorem involutionK_def (n : ℕ) (j : Fin n) :
    involutionK n j = 1 - stdCol n j * (stdCol n j)ᵀ + stdCol n j * altRow n j := rfl

private lemma neg_one_pow_add_cancel (a b c : ℕ) :
    (-1 : ℤ) ^ (a + b + 1) * (-1 : ℤ) ^ (b + c + 1) = (-1 : ℤ) ^ (a + c) := by
  rw [← pow_add, show a + b + 1 + (b + c + 1) = (a + c) + 2 * (b + 1) by omega,
    pow_add, pow_mul]; simp

private lemma neg_one_pow_sq (m : ℕ) : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

private lemma neg_one_pow_two_mul_add_one (m : ℕ) : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
  rw [pow_add, pow_mul]; simp

private lemma zpow_neg_one_succ (m : ℕ) : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by
  rw [pow_succ]; ring

@[simp, grind =] theorem involutionK_apply (n : ℕ) (j i k : Fin n) :
    involutionK n j i k =
      if i = j then (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ) + 1) else if i = k then 1 else 0 := by
  simp only [involutionK, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    Fin.sum_univ_one, Matrix.transpose_apply, stdCol_apply, altRow_apply]
  by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : k = j <;>
    simp [hij, hik, hjk, Ne.symm]

/-- Explicit matrix form of $K_1$ in dimension $n = 3$ (0-based index `0`). -/
theorem involutionK_three_zero : involutionK 3 0 =
    Matrix.of ![![-1, 1, -1], ![0, 1, 0], ![0, 0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Explicit matrix form of $K_2$ in dimension $n = 3$ (0-based index `1`). -/
theorem involutionK_three_one : involutionK 3 1 =
    Matrix.of ![![1, 0, 0], ![1, -1, 1], ![0, 0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Explicit matrix form of $K_3$ in dimension $n = 3$ (0-based index `2`). -/
theorem involutionK_three_two : involutionK 3 2 =
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1, 1, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-! ### Basic matrix identities -/

/-- $\mathbf{e}_j^T \mathbf{e}_j = 1$ as a $1 \times 1$ matrix. -/
theorem stdCol_transpose_mul_self (n : ℕ) (j : Fin n) : (stdCol n j)ᵀ * stdCol n j = 1 := by
  ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply]

/-- Entrywise formula for the $1 \times 1$ product $\mathbf{r}_j \mathbf{e}_\ell$. -/
theorem altRow_mul_stdCol_apply (n : ℕ) (j l : Fin n) (a b : Fin 1) :
    (altRow n j * stdCol n l) a b = (-1 : ℤ) ^ ((j : ℕ) + (l : ℕ) + 1) := by
  simp [Matrix.mul_apply]

/-- The $1 \times 1$ matrix $\mathbf{r}_j \mathbf{e}_\ell$ equals $(-1)^{j+\ell+1} \cdot I_1$. -/
theorem altRow_mul_stdCol (n : ℕ) (j l : Fin n) :
    altRow n j * stdCol n l =
      ((-1 : ℤ) ^ ((j : ℕ) + (l : ℕ) + 1)) • (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  ext a b; fin_cases a; fin_cases b; simp [altRow_mul_stdCol_apply]

/-- Symmetry $\mathbf{r}_j \mathbf{e}_\ell = \mathbf{r}_\ell \mathbf{e}_j$. -/
theorem altRow_mul_stdCol_comm (n : ℕ) (j l : Fin n) :
    altRow n j * stdCol n l = altRow n l * stdCol n j := by simp [altRow_mul_stdCol, add_comm]

/-- $\mathbf{r}_j \mathbf{e}_j = -1$ as a $1 \times 1$ matrix. -/
theorem altRow_mul_stdCol_self (n : ℕ) (j : Fin n) : altRow n j * stdCol n j = -1 := by
  ext a b; fin_cases a; fin_cases b
  rw [Matrix.neg_apply, Matrix.one_apply_eq, altRow_mul_stdCol_apply,
    show (j : ℕ) + (j : ℕ) + 1 = 2 * (j : ℕ) + 1 by omega, neg_one_pow_two_mul_add_one]

/-- $\mathbf{e}_j^T \mathbf{r}_j^T = -1$ as a $1 \times 1$ matrix. -/
theorem stdCol_transpose_mul_altRow_transpose (n : ℕ) (j : Fin n) :
    (stdCol n j)ᵀ * (altRow n j)ᵀ = -1 := by
  rw [← Matrix.transpose_mul, altRow_mul_stdCol_self, Matrix.transpose_neg, Matrix.transpose_one]

/-- $\mathbf{r}_j \mathbf{r}_j^T = n \cdot I_1$ as a $1 \times 1$ matrix. -/
theorem altRow_mul_altRow_transpose (n : ℕ) (j : Fin n) :
    altRow n j * (altRow n j)ᵀ = (n : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, neg_one_pow_sq]

/-- $\mathbf{e}_j \mathbf{e}_\ell^T$ has $1$ at $(j, \ell)$ and $0$ elsewhere. -/
theorem stdCol_mul_stdCol_transpose (n : ℕ) (j l : Fin n) :
    stdCol n j * (stdCol n l)ᵀ = Matrix.single j l (1 : ℤ) := by
  ext i k; simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, stdCol_apply,
    Matrix.single_apply]
  by_cases hi : j = i <;> by_cases hk : l = k <;> simp [hi, hk, Ne.symm]

/-- Entrywise formula for $\mathbf{e}_j \mathbf{r}_j$. -/
theorem stdCol_mul_altRow_apply (n : ℕ) (j i k : Fin n) :
    (stdCol n j * altRow n j) i k =
      if i = j then (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ) + 1) else 0 := by simp [Matrix.mul_apply]

/-- Orthogonality $\mathbf{e}_j^T \mathbf{e}_\ell = 0$ for distinct indices $j \neq \ell$. -/
theorem stdCol_transpose_mul_stdCol_of_ne {n : ℕ} {j l : Fin n} (hjl : j ≠ l) :
    (stdCol n j)ᵀ * stdCol n l = 0 := by
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, stdCol_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ if hij : i = j then by simp [hij, hjl] else by simp [hij]

/-- Product identity $(\mathbf{e}_\ell \mathbf{r}_\ell)(\mathbf{e}_j \mathbf{r}_j) =
-\mathbf{e}_\ell \mathbf{r}_\ell$, holding unconditionally for all $j, \ell$. -/
theorem stdCol_mul_altRow_mul (n : ℕ) (j l : Fin n) :
    (stdCol n l * altRow n l) * (stdCol n j * altRow n j) = -(stdCol n l * altRow n l) := by
  ext i k; rw [Matrix.neg_apply, stdCol_mul_altRow_apply, Matrix.mul_apply]
  by_cases hil : i = l
  · subst hil; simp [stdCol_mul_altRow_apply, mul_ite, mul_zero, neg_one_pow_add_cancel,
      pow_succ (-1 : ℤ) ((i : ℕ) + (k : ℕ))]
  · simp [hil, stdCol_mul_altRow_apply]

private lemma altRow_add_smul_altRow (n : ℕ) (j l : Fin n) :
    altRow n j + ((-1 : ℤ) ^ ((j : ℕ) + (l : ℕ) + 1)) • altRow n l = 0 := by
  ext a k; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, altRow_apply,
    Matrix.zero_apply]
  rw [neg_one_pow_add_cancel, pow_succ (-1 : ℤ) ((j : ℕ) + (k : ℕ))]; ring

private lemma col_proj_mul {n : ℕ} (j : Fin n) {p : ℕ} (X : Matrix (Fin 1) (Fin p) ℤ) :
    (stdCol n j * (stdCol n j)ᵀ) * (stdCol n j * X) = stdCol n j * X := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (stdCol n j)ᵀ (stdCol n j),
    stdCol_transpose_mul_self, Matrix.one_mul]

private lemma alt_mul_col_assoc {n : ℕ} (j k : Fin n) {p : ℕ} (X : Matrix (Fin 1) (Fin p) ℤ) :
    (stdCol n j * altRow n j) * (stdCol n k * X) =
      (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ) + 1) • (stdCol n j * X) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (altRow n j) (stdCol n k), altRow_mul_stdCol,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

private lemma col_mul_col_proj_ne {n : ℕ} {j l k : Fin n} (h : l ≠ k) {p : ℕ}
    (X : Matrix (Fin 1) (Fin p) ℤ) : (stdCol n j * (stdCol n l)ᵀ) * (stdCol n k * X) = 0 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (stdCol n l)ᵀ (stdCol n k),
    stdCol_transpose_mul_stdCol_of_ne h, Matrix.zero_mul, Matrix.mul_zero]

/-! ### Involutions, two-factor products, and braid relations -/

/-- Every matrix $K_j$ is an involution: $K_j^2 = I$. -/
theorem involutionK_sq (n : ℕ) (j : Fin n) : involutionK n j * involutionK n j = 1 := by
  rw [involutionK_def]
  have h3 : (stdCol n j * altRow n j) * (stdCol n j * (stdCol n j)ᵀ) =
      -(stdCol n j * (stdCol n j)ᵀ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (altRow n j) (stdCol n j), altRow_mul_stdCol_self,
      Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, col_proj_mul, h3, stdCol_mul_altRow_mul]; abel

/-- The involution $K_j$ viewed as an element of `Matrix.GeneralLinearGroup (Fin n) ℤ`. -/
def involutionKUnit (n : ℕ) (j : Fin n) : Matrix.GeneralLinearGroup (Fin n) ℤ :=
  ⟨involutionK n j, involutionK n j, involutionK_sq n j, involutionK_sq n j⟩

theorem involutionKUnit_def (n : ℕ) (j : Fin n) : involutionKUnit n j =
    ⟨involutionK n j, involutionK n j, involutionK_sq n j, involutionK_sq n j⟩ := rfl

@[simp, grind =] theorem involutionKUnit_val (n : ℕ) (j : Fin n) :
    (involutionKUnit n j : Matrix (Fin n) (Fin n) ℤ) = involutionK n j := rfl

/-- Each `involutionKUnit n j` has square `1` in `GL (Fin n) ℤ`. -/
theorem involutionKUnit_sq (n : ℕ) (j : Fin n) :
    involutionKUnit n j * involutionKUnit n j = 1 := Units.ext (involutionK_sq n j)

/-- Each `involutionKUnit n j` equals its own inverse in `GL (Fin n) ℤ`. -/
theorem involutionKUnit_inv (n : ℕ) (j : Fin n) :
    (involutionKUnit n j)⁻¹ = involutionKUnit n j := rfl

/-- Product of two distinct involutions $K_j K_\ell$ for $j \neq \ell$. -/
theorem involutionK_mul_of_ne {n : ℕ} {j l : Fin n} (hjl : j ≠ l) :
    involutionK n j * involutionK n l =
      1 - stdCol n j * (stdCol n j)ᵀ - stdCol n l * (stdCol n l)ᵀ +
        stdCol n l * altRow n l +
        (-1 : ℤ) ^ ((j : ℕ) + (l : ℕ)) • (stdCol n j * (stdCol n l)ᵀ) := by
  have hcancel : stdCol n j * altRow n j +
      (-1 : ℤ) ^ ((j : ℕ) + (l : ℕ) + 1) • (stdCol n j * altRow n l) = 0 := by
    rw [← Matrix.mul_smul, ← Matrix.mul_add, altRow_add_smul_altRow, Matrix.mul_zero]
  rw [involutionK_def, involutionK_def]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, col_mul_col_proj_ne hjl, alt_mul_col_assoc]
  rw [eq_neg_of_add_eq_zero_right hcancel]
  simp only [sub_eq_add_neg, zpow_neg_one_succ, neg_smul]; abel

/-- Explicit symmetric formula for $K_j K_\ell K_j$ when $j \neq \ell$. -/
theorem involutionK_braid_eq {n : ℕ} {j l : Fin n} (hjl : j ≠ l) :
    involutionK n j * involutionK n l * involutionK n j =
      1 - stdCol n j * (stdCol n j)ᵀ - stdCol n l * (stdCol n l)ᵀ +
        (-1 : ℤ) ^ ((j : ℕ) + (l : ℕ)) •
          (stdCol n j * (stdCol n l)ᵀ + stdCol n l * (stdCol n j)ᵀ) := by
  rw [involutionK_mul_of_ne hjl, involutionK_def]
  have hr := stdCol_mul_altRow_mul n j l
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, col_proj_mul, col_mul_col_proj_ne hjl.symm, hr,
    alt_mul_col_assoc, smul_zero, add_comm (l : ℕ) (j : ℕ), zpow_neg_one_succ, neg_smul,
    smul_add]; abel

/-- Braid relation $K_j K_\ell K_j = K_\ell K_j K_\ell$ for $j \neq \ell$. -/
theorem involutionK_braid {n : ℕ} {j l : Fin n} (hjl : j ≠ l) :
    involutionK n j * involutionK n l * involutionK n j =
      involutionK n l * involutionK n j * involutionK n l := by
  rw [involutionK_braid_eq hjl, involutionK_braid_eq hjl.symm, add_comm (j : ℕ) (l : ℕ),
    add_comm (stdCol n j * (stdCol n l)ᵀ)]; abel

/-- $(K_j K_\ell)^3 = I$ for distinct indices $j \neq \ell$. -/
theorem involutionK_mul_cube {n : ℕ} {j l : Fin n} (hjl : j ≠ l) :
    (involutionK n j * involutionK n l) ^ 3 = 1 := by
  have hsq : ∀ (k : Fin n) (A : Matrix (Fin n) (Fin n) ℤ),
      involutionK n k * (involutionK n k * A) = A := fun k A ↦ by
    rw [← Matrix.mul_assoc, involutionK_sq, Matrix.one_mul]
  calc (involutionK n j * involutionK n l) ^ 3
      = (involutionK n j * involutionK n l * involutionK n j) *
          (involutionK n l * involutionK n j * involutionK n l) := by
            simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    _ = _ := by rw [involutionK_braid hjl]; simp only [Matrix.mul_assoc, hsq, involutionK_sq]

/-- For $j \neq \ell$, $K_j K_\ell \neq I$. -/
theorem involutionK_mul_ne_one {n : ℕ} {j l : Fin n} (hjl : j ≠ l) :
    involutionK n j * involutionK n l ≠ 1 := by
  intro h; have hjj := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M j j) h
  rw [involutionK_mul_of_ne hjl] at hjj
  simp [stdCol_mul_stdCol_transpose, stdCol_mul_altRow_apply, hjl, hjl.symm] at hjj

/-- In `GL (Fin n) ℤ`, $(K_j K_\ell)^3 = 1$ for $j \neq \ell$. -/
theorem involutionKUnit_mul_cube {n : ℕ} {j l : Fin n} (hjl : j ≠ l) :
    (involutionKUnit n j * involutionKUnit n l) ^ 3 = 1 :=
  Units.ext (by simpa using involutionK_mul_cube hjl)

/-- For $j \neq \ell$, the product `involutionKUnit n j * involutionKUnit n l` has order `3`. -/
theorem orderOf_involutionKUnit_mul {n : ℕ} {j l : Fin n} (hjl : j ≠ l) :
    orderOf (involutionKUnit n j * involutionKUnit n l) = 3 := by
  set x := involutionKUnit n j * involutionKUnit n l
  have hcube : x ^ 3 = 1 := involutionKUnit_mul_cube hjl
  have hne : x ≠ 1 := fun hx ↦
    involutionK_mul_ne_one hjl (by simpa [x] using congrArg Units.val hx)
  rw [orderOf_eq_iff (by decide : 0 < 3)]; refine ⟨hcube, fun m hm3 hm0 ↦ ?_⟩
  interval_cases m
  · simpa using hne
  · exact fun hsq ↦ hne (by simpa [pow_succ, hsq] using hcube)

/-! ### General products of distinct involutions and ordered products -/

private lemma prod_step_right {n : ℕ} (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℤ)
    (a k : Fin n) (hkS : k ∉ S) (hMk : M * stdCol n k = 0) :
    (1 - ∑ j ∈ S, stdCol n j * (stdCol n j)ᵀ + M + stdCol n a * altRow n a) *
        involutionK n k =
      1 - ∑ j ∈ insert k S, stdCol n j * (stdCol n j)ᵀ +
        (M + (-1 : ℤ) ^ ((a : ℕ) + (k : ℕ)) • (stdCol n a * (stdCol n k)ᵀ)) +
        stdCol n k * altRow n k := by
  have hSk : (∑ j ∈ S, stdCol n j * (stdCol n j)ᵀ) * stdCol n k = 0 := by
    rw [Matrix.sum_mul, Finset.sum_eq_zero]; intro j hj
    rw [Matrix.mul_assoc, stdCol_transpose_mul_stdCol_of_ne (fun (h : j = k) ↦ hkS (h ▸ hj)),
      Matrix.mul_zero]
  have hS0 (X : Matrix (Fin 1) (Fin n) ℤ) :
      (∑ j ∈ S, stdCol n j * (stdCol n j)ᵀ) * (stdCol n k * X) = 0 := by
    rw [← Matrix.mul_assoc, hSk, Matrix.zero_mul]
  have hM0 (X : Matrix (Fin 1) (Fin n) ℤ) : M * (stdCol n k * X) = 0 := by
    rw [← Matrix.mul_assoc, hMk, Matrix.zero_mul]
  rw [involutionK_def, Finset.sum_insert hkS]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, hS0, hM0, stdCol_mul_altRow_mul n k a, alt_mul_col_assoc a k (stdCol n k)ᵀ]
  simp only [zpow_neg_one_succ, neg_smul, sub_eq_add_neg]; abel

private lemma zip_tail_concat {α : Type*} :
    ∀ (l : List α) (_ : l ≠ []) (k : α),
      (l ++ [k]).zip (l ++ [k]).tail = l.zip l.tail ++ [(l.getLast ‹l ≠ []›, k)]
  | [], hl, _ => False.elim (hl rfl)
  | [_], _, _ => by simp
  | _ :: y :: xs, _, k => by simpa using zip_tail_concat (y :: xs) (List.cons_ne_nil y xs) k

/-- Closed formula for $K_{j_1} K_{j_2} \cdots K_{j_s}$ along any nonempty duplicate-free
list `l : List (Fin n)`. -/
theorem prod_involutionK_list {n : ℕ} {l : List (Fin n)} (hl : l ≠ []) (hn : l.Nodup) :
    (l.map (involutionK n)).prod =
      1 - ∑ j ∈ l.toFinset, stdCol n j * (stdCol n j)ᵀ +
        ∑ p ∈ (l.zip l.tail).toFinset,
          (-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) • (stdCol n p.1 * (stdCol n p.2)ᵀ) +
        stdCol n (l.getLast hl) * altRow n (l.getLast hl) := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l₀ k ih =>
    rcases l₀ with _ | ⟨x, xs⟩
    · simp [involutionK_def]
    · have hl₀ : x :: xs ≠ [] := List.cons_ne_nil x xs
      have hk_not : k ∉ x :: xs := fun hm ↦ (List.nodup_append.mp hn).2.2 k hm k (by simp) rfl
      have hpair_not : ((x :: xs).getLast hl₀, k) ∉ ((x :: xs).zip (x :: xs).tail).toFinset :=
        fun hm ↦ hk_not (List.mem_of_mem_tail (List.of_mem_zip (List.mem_toFinset.mp hm)).2)
      have hMk : (∑ p ∈ ((x :: xs).zip (x :: xs).tail).toFinset, (-1 : ℤ) ^ ((p.1 : ℕ) +
          (p.2 : ℕ)) • (stdCol n p.1 * (stdCol n p.2)ᵀ)) * stdCol n k = 0 := by
        rw [Matrix.sum_mul, Finset.sum_eq_zero]; intro p hp
        have hpk : p.2 ≠ k := fun h ↦
          hk_not (h ▸ List.mem_of_mem_tail (List.of_mem_zip (List.mem_toFinset.mp hp)).2)
        rw [Matrix.smul_mul, Matrix.mul_assoc, stdCol_transpose_mul_stdCol_of_ne hpk,
          Matrix.mul_zero, smul_zero]
      have hS : (x :: xs ++ [k]).toFinset = insert k (x :: xs).toFinset := by ext; simp; tauto
      have hZ : ((x :: xs ++ [k]).zip (x :: xs ++ [k]).tail).toFinset =
          insert ((x :: xs).getLast hl₀, k) ((x :: xs).zip (x :: xs).tail).toFinset := by
        rw [zip_tail_concat (x :: xs) hl₀ k]; ext; simp
      rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        ih hl₀ hn.of_append_left, prod_step_right (x :: xs).toFinset _ ((x :: xs).getLast hl₀)
          k (by simpa using hk_not) hMk, hS, hZ, Finset.sum_insert hpair_not,
        List.getLast_append_singleton,
        add_comm ((-1 : ℤ) ^ (((x :: xs).getLast hl₀ : ℕ) + (k : ℕ)) • _)]

private lemma finRange_zip_tail (s : ℕ) :
    (List.finRange s).zip (List.finRange s).tail =
      (List.finRange (s - 1)).map fun i : Fin (s - 1) ↦
        ((⟨i.1, by omega⟩ : Fin s), (⟨i.1 + 1, by omega⟩ : Fin s)) := by
  refine List.ext_getElem (by simp [List.length_zip, List.length_tail]) fun i h1 h2 ↦ ?_
  simp [List.getElem_zip, List.getElem_tail, List.getElem_finRange]

/-- Closed product formula for an $s$-tuple of distinct indices `j : Fin s ↪ Fin n` with
$s \ge 1$. -/
theorem prod_involutionK_embedding {s n : ℕ} (hs : 1 ≤ s) (j : Fin s ↪ Fin n) :
    ((List.finRange s).map fun i ↦ involutionK n (j i)).prod =
      1 - ∑ i : Fin s, stdCol n (j i) * (stdCol n (j i))ᵀ +
        ∑ i : Fin (s - 1),
          (-1 : ℤ) ^ ((j ⟨i.1, by omega⟩ : ℕ) + (j ⟨i.1 + 1, by omega⟩ : ℕ)) •
            (stdCol n (j ⟨i.1, by omega⟩) * (stdCol n (j ⟨i.1 + 1, by omega⟩))ᵀ) +
        stdCol n (j ⟨s - 1, by omega⟩) * altRow n (j ⟨s - 1, by omega⟩) := by
  let l := (List.finRange s).map j
  have hl : l ≠ [] := by simp [l, List.finRange_eq_nil_iff]; omega
  have hprod := prod_involutionK_list hl ((List.nodup_finRange s).map j.injective)
  have hsum1 : ∑ x ∈ l.toFinset, stdCol n x * (stdCol n x)ᵀ =
      ∑ i : Fin s, stdCol n (j i) * (stdCol n (j i))ᵀ := by
    rw [show l.toFinset = Finset.univ.image j by ext x; simp [l],
      Finset.sum_image (fun _ _ _ _ hab ↦ j.injective hab)]
  let φ : Fin (s - 1) → Fin n × Fin n := fun i ↦ (j ⟨i.1, by omega⟩, j ⟨i.1 + 1, by omega⟩)
  have hzip : l.zip l.tail = (List.finRange (s - 1)).map φ := by
    have htail : l.tail = (List.finRange s).tail.map j := by
      cases hfr : List.finRange s <;> simp [l, hfr]
    rw [htail]; change ((List.finRange s).map j).zip ((List.finRange s).tail.map j) = _
    rw [List.zip_map, finRange_zip_tail, List.map_map]; rfl
  have hsum2 : ∑ p ∈ (l.zip l.tail).toFinset,
      (-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) • (stdCol n p.1 * (stdCol n p.2)ᵀ) =
      ∑ i : Fin (s - 1), (-1 : ℤ) ^ ((j ⟨i.1, by omega⟩ : ℕ) + (j ⟨i.1 + 1, by omega⟩ : ℕ)) •
          (stdCol n (j ⟨i.1, by omega⟩) * (stdCol n (j ⟨i.1 + 1, by omega⟩))ᵀ) := by
    rw [show (l.zip l.tail).toFinset = Finset.univ.image φ by rw [hzip]; ext p; simp,
      Finset.sum_image fun _ _ _ _ hab ↦
        Fin.ext (by simpa using congrArg Fin.val (j.injective (congrArg Prod.fst hab)))]
  have hlast : l.getLast hl = j ⟨s - 1, by omega⟩ := by rw [List.getLast_eq_getElem]; simp [l]
  rw [← show l.map (involutionK n) = (List.finRange s).map fun i ↦ involutionK n (j i) by
    simp [l], hprod, hsum1, hsum2, hlast]

private lemma prod_involutionK_rev_embedding {s n : ℕ} (hs : 1 ≤ s) (j : Fin s ↪ Fin n) :
    ((List.finRange s).reverse.map fun i ↦ involutionK n (j i)).prod =
      1 - ∑ i : Fin s, stdCol n (j i) * (stdCol n (j i))ᵀ +
        ∑ i : Fin (s - 1),
          (-1 : ℤ) ^ ((j ⟨i.1 + 1, by omega⟩ : ℕ) + (j ⟨i.1, by omega⟩ : ℕ)) •
            (stdCol n (j ⟨i.1 + 1, by omega⟩) * (stdCol n (j ⟨i.1, by omega⟩))ᵀ) +
        stdCol n (j ⟨0, by omega⟩) * altRow n (j ⟨0, by omega⟩) := by
  have hrev : ((List.finRange s).reverse.map fun i ↦ involutionK n (j i)) =
      (List.finRange s).map fun i ↦ involutionK n (j (Fin.revPerm i)) := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp only [List.length_map, List.length_reverse, List.length_finRange] at h1
    simp only [List.getElem_map, List.getElem_reverse, List.length_finRange,
      List.getElem_finRange]
    congr 2; ext; simp [Fin.val_rev]; omega
  let emb : Fin s ↪ Fin n := ⟨fun i ↦ j (Fin.revPerm i), fun _ _ hab ↦
    Fin.revPerm.injective (j.injective hab)⟩
  have h := prod_involutionK_embedding hs emb
  have hemb : ∀ i : Fin s, emb i = j (Fin.revPerm i) := fun _ ↦ rfl; simp_rw [hemb] at h
  have hsum1 : ∑ i : Fin s, stdCol n (j (Fin.revPerm i)) * (stdCol n (j (Fin.revPerm i)))ᵀ =
      ∑ i : Fin s, stdCol n (j i) * (stdCol n (j i))ᵀ :=
    Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
  have hsum2 : ∑ i : Fin (s - 1), (-1 : ℤ) ^ ((j (Fin.revPerm ⟨i.1, by omega⟩) : ℕ) +
        (j (Fin.revPerm ⟨i.1 + 1, by omega⟩) : ℕ)) • (stdCol n (j (Fin.revPerm ⟨i.1, by omega⟩)) *
          (stdCol n (j (Fin.revPerm ⟨i.1 + 1, by omega⟩)))ᵀ) =
      ∑ i : Fin (s - 1), (-1 : ℤ) ^ ((j ⟨i.1 + 1, by omega⟩ : ℕ) + (j ⟨i.1, by omega⟩ : ℕ)) •
          (stdCol n (j ⟨i.1 + 1, by omega⟩) * (stdCol n (j ⟨i.1, by omega⟩))ᵀ) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_; have := i.2
    rw [show Fin.revPerm (⟨i.1, by omega⟩ : Fin s) = ⟨(Fin.revPerm i).1 + 1, by omega⟩ by
      ext; simp [Fin.val_rev]; omega, show Fin.revPerm (⟨i.1 + 1, by omega⟩ : Fin s) =
      ⟨(Fin.revPerm i).1, by omega⟩ by ext; simp [Fin.val_rev]; omega]
  rw [hrev, h, hsum1, hsum2, show Fin.revPerm (⟨s - 1, by omega⟩ : Fin s) = ⟨0, by omega⟩ by
    ext; simp [Fin.val_rev]; omega]

private def castEmb {s n : ℕ} (hs : s ≤ n) : Fin s ↪ Fin n :=
  ⟨Fin.castLE hs, Fin.castLE_injective hs⟩

private def downEmb {s n : ℕ} (hs : s ≤ n) : Fin s ↪ Fin n :=
  ⟨fun j ↦ ⟨n - 1 - j.1, by omega⟩, fun a b hab ↦
    Fin.ext (by have := a.2; have := b.2; have := congrArg Fin.val hab; dsimp at this; omega)⟩

private lemma downEmb_apply {s n : ℕ} (hs : s ≤ n) (i : Fin s) :
    downEmb hs i = ⟨n - 1 - i.1, by omega⟩ := rfl

private lemma sum_odd_zpow_smul {m n : ℕ} (f : Fin m → ℕ) (g : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hf : ∀ i : Fin m, ∃ t, f i = 2 * t + 1) :
    (∑ i : Fin m, (-1 : ℤ) ^ f i • g i) = -∑ i : Fin m, g i := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨t, ht⟩ := hf i; rw [ht, neg_one_pow_two_mul_add_one, neg_one_smul]

/-- Ascending ordered product $K_1 K_2 \cdots K_s$ for $1 \le s \le n$. -/
theorem involutionK_prod_up {s n : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    ((List.finRange s).map fun j : Fin s ↦ involutionK n (Fin.castLE hs j)).prod =
      1 - ∑ j : Fin s, stdCol n (Fin.castLE hs j) * (stdCol n (Fin.castLE hs j))ᵀ -
        ∑ j : Fin (s - 1), stdCol n ⟨j.1, by omega⟩ * (stdCol n ⟨j.1 + 1, by omega⟩)ᵀ +
        stdCol n ⟨s - 1, by omega⟩ * altRow n ⟨s - 1, by omega⟩ := by
  have h := prod_involutionK_embedding hs1 (castEmb hs); dsimp [castEmb] at h
  rw [h, sum_odd_zpow_smul _ _ (fun i ↦ ⟨i.1, by omega⟩),
    sub_eq_add_neg (1 - ∑ j : Fin s, _)]

/-- Descending ordered product $K_n K_{n-1} \cdots K_{n-s+1}$ for $1 \le s \le n$. -/
theorem involutionK_prod_down {s n : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    ((List.finRange s).map fun j : Fin s ↦ involutionK n ⟨n - 1 - j.1, by omega⟩).prod =
      1 - ∑ j : Fin s,
            stdCol n ⟨n - 1 - j.1, by omega⟩ * (stdCol n ⟨n - 1 - j.1, by omega⟩)ᵀ -
        ∑ j : Fin (s - 1),
            stdCol n ⟨n - 1 - j.1, by omega⟩ * (stdCol n ⟨n - 2 - j.1, by omega⟩)ᵀ +
        stdCol n ⟨n - s, by omega⟩ * altRow n ⟨n - s, by omega⟩ := by
  have h := prod_involutionK_embedding hs1 (downEmb hs)
  simp_rw [downEmb_apply] at h
  have hidx : ∀ i : Fin (s - 1),
      (⟨n - 1 - (⟨i.1 + 1, by omega⟩ : Fin s).1, by omega⟩ : Fin n) = ⟨n - 2 - i.1, by omega⟩ :=
    fun i ↦ Fin.ext (by have := i.2; dsimp; omega)
  have hidx0 : ∀ i : Fin (s - 1),
      (⟨n - 1 - (⟨i.1, by omega⟩ : Fin s).1, by omega⟩ : Fin n) = ⟨n - 1 - i.1, by omega⟩ :=
    fun _ ↦ Fin.ext rfl
  have hlast : (⟨n - 1 - (⟨s - 1, by omega⟩ : Fin s).1, by omega⟩ : Fin n) = ⟨n - s, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  simp_rw [hidx, hidx0, hlast] at h
  rw [h, sum_odd_zpow_smul _ _ (fun i ↦ ⟨n - 2 - i.1, by have := i.2; omega⟩),
    sub_eq_add_neg (1 - ∑ j : Fin s, _)]

/-- Reversed ascending product $K_s K_{s-1} \cdots K_1$ for $1 \le s \le n$. -/
theorem involutionK_prod_up_reversed {s n : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    ((List.finRange s).reverse.map fun j : Fin s ↦ involutionK n (Fin.castLE hs j)).prod =
      1 - ∑ j : Fin s, stdCol n (Fin.castLE hs j) * (stdCol n (Fin.castLE hs j))ᵀ -
        ∑ j : Fin (s - 1), stdCol n ⟨j.1 + 1, by omega⟩ * (stdCol n ⟨j.1, by omega⟩)ᵀ +
        stdCol n ⟨0, by omega⟩ * altRow n ⟨0, by omega⟩ := by
  have h := prod_involutionK_rev_embedding hs1 (castEmb hs); dsimp [castEmb] at h
  rw [h, sum_odd_zpow_smul _ _ (fun i ↦ ⟨i.1, by omega⟩),
    sub_eq_add_neg (1 - ∑ j : Fin s, _)]

/-- Reversed descending product $K_{n-s+1} \cdots K_{n-1} K_n$ for $1 \le s \le n$. -/
theorem involutionK_prod_down_reversed {s n : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    ((List.finRange s).reverse.map fun j : Fin s ↦
        involutionK n ⟨n - 1 - j.1, by omega⟩).prod =
      1 - ∑ j : Fin s,
            stdCol n ⟨n - 1 - j.1, by omega⟩ * (stdCol n ⟨n - 1 - j.1, by omega⟩)ᵀ -
        ∑ j : Fin (s - 1),
            stdCol n ⟨n - 2 - j.1, by omega⟩ * (stdCol n ⟨n - 1 - j.1, by omega⟩)ᵀ +
        stdCol n ⟨n - 1, by omega⟩ * altRow n ⟨n - 1, by omega⟩ := by
  have h := prod_involutionK_rev_embedding hs1 (downEmb hs)
  simp_rw [downEmb_apply] at h
  have hidx : ∀ i : Fin (s - 1),
      (⟨n - 1 - (⟨i.1 + 1, by omega⟩ : Fin s).1, by omega⟩ : Fin n) = ⟨n - 2 - i.1, by omega⟩ :=
    fun i ↦ Fin.ext (by have := i.2; dsimp; omega)
  have hidx0 : ∀ i : Fin (s - 1),
      (⟨n - 1 - (⟨i.1, by omega⟩ : Fin s).1, by omega⟩ : Fin n) = ⟨n - 1 - i.1, by omega⟩ :=
    fun _ ↦ Fin.ext rfl
  have hfirst : (⟨n - 1 - (⟨0, by omega⟩ : Fin s).1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
    Fin.ext rfl
  simp_rw [hidx, hidx0, hfirst] at h
  rw [h, sum_odd_zpow_smul _ _ (fun i ↦ ⟨n - 2 - i.1, by have := i.2; omega⟩),
    sub_eq_add_neg (1 - ∑ j : Fin s, _)]

/-! ### Full-length products and subdiagonal matrix powers -/

private lemma sum_shift_single_apply {n m d1 d2 : ℕ} (h1 : m + d1 ≤ n) (h2 : m + d2 ≤ n)
    (a b : Fin n) :
    (∑ j : Fin m, stdCol n ⟨j.1 + d1, by omega⟩ * (stdCol n ⟨j.1 + d2, by omega⟩)ᵀ) a b =
      if d1 ≤ (a : ℕ) ∧ (a : ℕ) < m + d1 ∧ d2 ≤ (b : ℕ) ∧
          (a : ℕ) + d2 = (b : ℕ) + d1 then 1 else 0 := by
  have ha2 := a.2; have hb2 := b.2
  rw [Matrix.sum_apply]; simp_rw [stdCol_mul_stdCol_transpose, Matrix.single_apply]
  split_ifs with hcond
  · rw [Finset.sum_eq_single ⟨a.1 - d1, by omega⟩]
    · simp [Fin.ext_iff]; omega
    · intro j _ hj; refine ite_eq_right_iff.mpr fun ⟨hj1, _⟩ ↦ False.elim (hj (Fin.ext ?_))
      have := congrArg Fin.val hj1; simp at this ⊢; omega
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun ⟨hj1, hj2⟩ ↦ ?_
    have := j.2; have h1' := congrArg Fin.val hj1; have h2' := congrArg Fin.val hj2
    simp at h1' h2'; exact False.elim (hcond (by omega))

/-- The ascending full product $K_1 K_2 \cdots K_n$. -/
def prodAllUp (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  ((List.finRange n).map (involutionK n)).prod

theorem prodAllUp_def (n : ℕ) : prodAllUp n = ((List.finRange n).map (involutionK n)).prod := rfl

/-- The descending full product $K_n K_{n-1} \cdots K_1$. -/
def prodAllDown (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  ((List.finRange n).reverse.map (involutionK n)).prod

theorem prodAllDown_def (n : ℕ) :
    prodAllDown n = ((List.finRange n).reverse.map (involutionK n)).prod := rfl

/-- The subdiagonal shift matrix $S = \sum_{j=1}^{n-1} \mathbf{e}_{j+1} \mathbf{e}_j^T$. -/
def subdiagMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  ∑ j : Fin (n - 1), stdCol n ⟨j.1 + 1, by omega⟩ * (stdCol n ⟨j.1, by omega⟩)ᵀ

theorem subdiagMatrix_def (n : ℕ) : subdiagMatrix n =
    ∑ j : Fin (n - 1), stdCol n ⟨j.1 + 1, by omega⟩ * (stdCol n ⟨j.1, by omega⟩)ᵀ := rfl

@[simp, grind =] theorem subdiagMatrix_apply (n : ℕ) (i k : Fin n) :
    subdiagMatrix n i k = if (i : ℕ) = (k : ℕ) + 1 then 1 else 0 := by
  have hi := i.2; have hk := k.2
  have hs := sum_shift_single_apply (n := n) (m := n - 1) (d1 := 1) (d2 := 0) (by omega)
    (by omega) i k
  simp only [Nat.add_zero] at hs; rw [subdiagMatrix_def, hs]; split_ifs <;> first | rfl | omega

/-- Decomposition $K_n K_{n-1} \cdots K_1 = \mathbf{e}_1 \mathbf{r}_1 - S$ for $n \ge 1$. -/
theorem prodAllDown_eq_subdiagMatrix (n : ℕ) [NeZero n] :
    prodAllDown n = stdCol n 0 * altRow n 0 - subdiagMatrix n := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hdiag : ∑ j : Fin n, stdCol n (Fin.castLE le_rfl j) * (stdCol n (Fin.castLE le_rfl j))ᵀ =
      (1 : Matrix (Fin n) (Fin n) ℤ) := by
    simp_rw [stdCol_mul_stdCol_transpose, Fin.castLE_refl, Matrix.sum_single_one]
  rw [prodAllDown_def]
  change ((List.finRange n).reverse.map fun j ↦ involutionK n (Fin.castLE le_rfl j)).prod = _
  rw [involutionK_prod_up_reversed hn le_rfl, hdiag, sub_self, zero_sub,
    show (⟨0, hn⟩ : Fin n) = 0 from rfl, subdiagMatrix_def, neg_add_eq_sub]

@[simp, grind =] theorem prodAllDown_apply (n : ℕ) (i k : Fin n) :
    prodAllDown n i k = if (i : ℕ) = 0 then (-1 : ℤ) ^ ((k : ℕ) + 1)
      else if (i : ℕ) = (k : ℕ) + 1 then -1 else 0 := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.2)⟩
  rw [prodAllDown_eq_subdiagMatrix, Matrix.sub_apply, stdCol_mul_altRow_apply,
    subdiagMatrix_apply]
  by_cases hi0 : (i : ℕ) = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hi_eq hc),
      ite_eq_left_iff.mpr (fun hc ↦ absurd hi0 hc),
      show (0 : Fin n).1 = 0 from rfl, zero_add,
      ite_eq_right_iff.mpr (fun hc ↦ absurd (by omega : False) id), sub_zero]
  · have hi_ne : i ≠ 0 := fun h ↦ hi0 (congrArg Fin.val h)
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hi_ne),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hi0), zero_sub]
    split_ifs <;> rfl

@[simp, grind =] theorem prodAllUp_apply (n : ℕ) (i k : Fin n) :
    prodAllUp n i k = if (i : ℕ) + 1 = n then (-1 : ℤ) ^ (n + (k : ℕ))
      else if (k : ℕ) = (i : ℕ) + 1 then -1 else 0 := by
  have hilt := i.2; have hklt := k.2
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hilt))
  have hdiag : ∑ j : Fin n, stdCol n (Fin.castLE le_rfl j) * (stdCol n (Fin.castLE le_rfl j))ᵀ =
      (1 : Matrix (Fin n) (Fin n) ℤ) := by
    simp_rw [stdCol_mul_stdCol_transpose, Fin.castLE_refl, Matrix.sum_single_one]
  have hsum := sum_shift_single_apply (n := n) (m := n - 1) (d1 := 0) (d2 := 1) (by omega)
    (by omega) i k
  simp only [Nat.add_zero] at hsum; rw [prodAllUp_def]
  change ((List.finRange n).map fun j ↦ involutionK n (Fin.castLE le_rfl j)).prod i k = _
  rw [involutionK_prod_up hn le_rfl, hdiag, sub_self, zero_sub, neg_add_eq_sub, Matrix.sub_apply,
    stdCol_mul_altRow_apply, hsum]
  simp only [show (i = ⟨n - 1, by omega⟩) ↔ (i : ℕ) + 1 = n by simp [Fin.ext_iff]; omega]
  by_cases hil : (i : ℕ) + 1 = n
  · rw [ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc hil)),
      ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc hil)),
      ite_eq_right_iff.mpr (fun hc ↦ False.elim (by omega)), sub_zero]; congr 1; omega
  · rw [ite_eq_right_iff.mpr (fun hc ↦ False.elim (hil hc)),
      ite_eq_right_iff.mpr (fun hc ↦ False.elim (hil hc)), zero_sub]
    split_ifs <;> first | rfl | omega

/-- The bottom-right entry of $K_1 \cdots K_n$ equals `-1` for all $n \ge 1$. -/
theorem prodAllUp_bottomRight (n : ℕ) (hn : 1 ≤ n) :
    prodAllUp n ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = -1 := by
  rw [prodAllUp_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by simp; omega))),
    show n + (n - 1) = 2 * (n - 1) + 1 by omega, neg_one_pow_two_mul_add_one]

/-- Powers of $\mathbf{e}_j \mathbf{r}_j$: $(\mathbf{e}_j \mathbf{r}_j)^k =
(-1)^{k+1} \mathbf{e}_j \mathbf{r}_j$ for $k \ge 1$. -/
theorem stdCol_mul_altRow_pow {n k : ℕ} (j : Fin n) (hk : 1 ≤ k) :
    (stdCol n j * altRow n j) ^ k = (-1 : ℤ) ^ (k + 1) • (stdCol n j * altRow n j) := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · rw [pow_succ, ih hkpos, Matrix.smul_mul, stdCol_mul_altRow_mul, smul_neg, ← neg_smul,
        pow_succ (-1 : ℤ) (k + 1)]; ring_nf

/-- Entrywise formula for $S^k$: $(S^k)_{i, \ell} = 1$ if $i = \ell + k$ and $0$ otherwise. -/
theorem subdiagMatrix_pow_apply (n k : ℕ) (i l : Fin n) :
    (subdiagMatrix n ^ k) i l = if (i : ℕ) = (l : ℕ) + k then 1 else 0 := by
  induction k generalizing i l with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih, subdiagMatrix_apply]
    split_ifs with hik
    · have hm : (l : ℕ) + 1 < n := by have := i.2; omega
      rw [Finset.sum_eq_single ⟨l.1 + 1, hm⟩]
      · simp [hik, (by omega : (l : ℕ) + (k + 1) = (l : ℕ) + 1 + k)]
      · intro m _ hmne; simp [show (m : ℕ) ≠ (l : ℕ) + 1 from fun h ↦ hmne (Fin.ext h)]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : (m : ℕ) = (l : ℕ) + 1 <;> [ (simp [hm]; omega); simp [hm] ]

/-- Explicit matrix sum formula for $S^k$ for all $n, k \in \mathbb{N}$ (recovering
$\sum_{\ell=k+1}^n \mathbf{e}_\ell \mathbf{e}_{\ell-k}^T$ for $1 \le k \le n - 1$). -/
theorem subdiagMatrix_pow (n k : ℕ) :
    subdiagMatrix n ^ k =
      ∑ l : Fin (n - k), stdCol n ⟨l.1 + k, by omega⟩ * (stdCol n ⟨l.1, by omega⟩)ᵀ := by
  ext i m; have hi := i.2; have hm := m.2; rw [subdiagMatrix_pow_apply]
  rcases le_or_gt k n with hkn | hkn
  · have hs := sum_shift_single_apply (n := n) (m := n - k) (d1 := k) (d2 := 0) (by omega)
      (by omega) i m
    simp only [Nat.add_zero] at hs; rw [hs]; split_ifs <;> first | rfl | omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), Matrix.sum_apply, Finset.sum_eq_zero]
    intro l _; have := l.2; omega

/-- $S^n = 0$ (nilpotency of the subdiagonal matrix). -/
theorem subdiagMatrix_pow_self (n : ℕ) : subdiagMatrix n ^ n = 0 := by
  rw [subdiagMatrix_pow]; exact Finset.sum_eq_zero fun l _ ↦ False.elim (by have := l.2; omega)

end Papers.arxiv_2509_17838
