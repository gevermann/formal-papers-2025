module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Trabelsi, "From Symmetric Toeplitz
   Hamiltonians to Quantum Circuits", arXiv:2508.10167, https://arxiv.org/abs/2508.10167.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.LinearAlgebra.Matrix.Monomial
public import PaperLib.LinearAlgebra.Matrix.Pauli
public import PaperLib.LinearAlgebra.Matrix.WalshHadamard

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric Toeplitz Hamiltonians and Quantum Gate Operators (`arXiv:2508.10167`)

Core definitions and algebraic API for the formalization of Rayan Trabelsi,
*"From Symmetric Toeplitz Hamiltonians to Quantum Circuits"* (`arXiv:2508.10167`),
covering Section 2.1 (Toeplitz, symmetric Toeplitz, and banded symmetric Toeplitz Hamiltonians),
Section 2.2 (diagonal decomposition $H = \sum_{k=0}^{N-1} M_k$, Pauli-$X$ tensor operators
$T_k$ and $T'_k$, cyclic decrement permutation $P$, truncated operator $E_k$, and congruence
classes $C_j$), and the elementary quantum gates ($R_x$, $R_z$, Hadamard, multi-controlled
$X$, $Z$, $R_x$, and $0$-controlled $X$, $R_z$) used in Section 2.3 and Section 3.

## Main definitions

* `IsToeplitzMatrix`, `IsSymmetricToeplitz`, `IsBandedSymmetricToeplitz`, `symmToeplitz`:
  Toeplitz, symmetric Toeplitz, and banded symmetric Toeplitz matrices.
* `diagComponent`, `outerProductComponent`: the $k$-th symmetric diagonal matrix $M_k$
  (`main.tex:96-126`) and the literal outer-product sum from `main.tex:100`.
* `singleQubitGate`, `pauliXAt`, `pauliXString`: $n$-qubit tensor-product operators built on
  `PaperLib.LinearAlgebra.Matrix.WalshHadamard` (`Matrix.qubitTensor`) and
  `PaperLib.LinearAlgebra.Matrix.Pauli` (`Matrix.pauliXFin`, `Matrix.pauliZFin`).
* `cyclicDecPerm`, `cyclicDecMat`, `truncOp`, `congruenceClass`: the cyclic decrement operator
  $P$, truncated operator $E_k$, and congruence class $C_j$ (`main.tex:129-180`).
* `rxGate`, `rzGate`, `hadamardGate`, `projZero`, `mcxGate`, `mczGate`, `mcrxGate`,
  `zeroMcxGate`, `zeroMcrzGate`, `hadamardLayer`, `diagCongruenceOp`: quantum circuit building
  blocks (`main.tex:211-295`).

## Main results

* `symmToeplitz_isToeplitzMatrix`, `symmToeplitz_isSymmetricToeplitz`,
  `symmToeplitz_isHermitian`, `symmToeplitz_isBandedSymmetricToeplitz`: structural properties.
* `symmToeplitz_eq_sum_diagComponent`: exact decomposition $H = \sum_{k=0}^{2^n-1} M_k$.
* `diagComponent_eq_outerProductComponent`: exact agreement of `diagComponent` with the
  outer-product sum for all $k \ge 1$.
* `outerProductComponent_zero_ne_diagComponent_zero`: counterexample witnessing the $k = 0$
  factor-of-$2$ discrepancy in `main.tex:100`.
* `pauliXString_apply`, `pauliXAt_apply`, `cyclicDecMat_pow_apply`, `cyclicDecMat_inv_pow_apply`:
  entrywise and bitwise characterizations of the tensor and permutation operators.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2508_10167

/-! ### 1. Symmetric and Banded Toeplitz Hamiltonians (Section 2.1) -/

section Toeplitz

/-- A matrix `H : Matrix (Fin N) (Fin N) R` is Toeplitz if its entries are constant along every
diagonal (`main.tex:68-72`). -/
def IsToeplitzMatrix {N : ℕ} {R : Type*} (H : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ i j : Fin N, ∀ (hi : i.val + 1 < N) (hj : j.val + 1 < N),
    H i j = H ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩

/-- A matrix `H : Matrix (Fin N) (Fin N) R` is symmetric Toeplitz if it is Toeplitz and symmetric
(`main.tex:73-76`). -/
def IsSymmetricToeplitz {N : ℕ} {R : Type*} (H : Matrix (Fin N) (Fin N) R) : Prop :=
  IsToeplitzMatrix H ∧ H.IsSymm

/-- The `N × N` complex symmetric Toeplitz matrix with real diagonal coefficients `a : ℕ → ℝ`,
having entry `(i, j) ↦ (a |i - j| : ℂ)` (`main.tex:73-85`). -/
def symmToeplitz (N : ℕ) (a : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ (a (Nat.dist i.val j.val) : ℂ)

/-- Entrywise evaluation of `symmToeplitz`. -/
theorem symmToeplitz_apply (N : ℕ) (a : ℕ → ℝ) (i j : Fin N) :
    symmToeplitz N a i j = (a (Nat.dist i.val j.val) : ℂ) := by rfl

/-- `symmToeplitz N a` is a Toeplitz matrix. -/
theorem symmToeplitz_isToeplitzMatrix (N : ℕ) (a : ℕ → ℝ) :
    IsToeplitzMatrix (symmToeplitz N a) := by
  intro i j hi hj
  simp only [symmToeplitz_apply, Nat.dist_succ_succ]

/-- `symmToeplitz N a` is symmetric (`Hᵀ = H`). -/
theorem symmToeplitz_isSymm (N : ℕ) (a : ℕ → ℝ) :
    (symmToeplitz N a).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmToeplitz_apply, Nat.dist_comm]

/-- `symmToeplitz N a` is Hermitian (`Hᴴ = H`) since its entries are real and symmetric. -/
theorem symmToeplitz_isHermitian (N : ℕ) (a : ℕ → ℝ) :
    (symmToeplitz N a).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, symmToeplitz_apply, Complex.star_def,
    Complex.conj_ofReal, Nat.dist_comm]

/-- `symmToeplitz N a` is a symmetric Toeplitz matrix. -/
theorem symmToeplitz_isSymmetricToeplitz (N : ℕ) (a : ℕ → ℝ) :
    IsSymmetricToeplitz (symmToeplitz N a) :=
  ⟨symmToeplitz_isToeplitzMatrix N a, symmToeplitz_isSymm N a⟩

/-- A matrix `H : Matrix (Fin N) (Fin N) R` is a banded symmetric Toeplitz matrix of bandwidth
`b` (`0 ≤ b < N - 1`, `main.tex:86-89`) if it is symmetric Toeplitz and vanishes whenever
`|i - j| > b`. -/
def IsBandedSymmetricToeplitz {N : ℕ} {R : Type*} [Zero R]
    (H : Matrix (Fin N) (Fin N) R) (b : ℕ) : Prop :=
  IsSymmetricToeplitz H ∧ b + 1 < N ∧ ∀ i j : Fin N, b < Nat.dist i.val j.val → H i j = 0

/-- `symmToeplitz N a` is banded with bandwidth `b` whenever `b + 1 < N` and `a k = 0` for all
`k > b`. -/
theorem symmToeplitz_isBandedSymmetricToeplitz (N b : ℕ) (a : ℕ → ℝ)
    (hb : b + 1 < N) (ha : ∀ k : ℕ, b < k → a k = 0) :
    IsBandedSymmetricToeplitz (symmToeplitz N a) b := by
  refine ⟨symmToeplitz_isSymmetricToeplitz N a, hb, fun i j hij ↦ ?_⟩
  simp only [symmToeplitz_apply, ha _ hij, Complex.ofReal_zero]

/-- Characterization of symmetric Toeplitz matrices: any `H : Matrix (Fin N) (Fin N) R` satisfying
`IsSymmetricToeplitz H` has entries depending only on `|i - j|`. -/
theorem isSymmetricToeplitz_entry_eq {N : ℕ} {R : Type*} {H : Matrix (Fin N) (Fin N) R}
    (hH : IsSymmetricToeplitz H) (i j : Fin N) :
    H i j = H ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      ⟨Nat.dist i.val j.val, by have := i.isLt; have := j.isLt; rw [Nat.dist]; omega⟩ := by
  obtain ⟨ht, hsymm⟩ := hH
  have hshift : ∀ (d r c : ℕ) (hr : r + d < N) (hc : c + d < N),
      H ⟨r, by omega⟩ ⟨c, by omega⟩ = H ⟨r + d, hr⟩ ⟨c + d, hc⟩ := by
    intro d
    induction d with
    | zero => intro r c hr hc; rfl
    | succ d ih =>
      intro r c hr hc
      exact (ih r c (by omega) (by omega)).trans (ht ⟨r + d, by omega⟩ ⟨c + d, by omega⟩ hr hc)
  rcases le_total i.val j.val with hij | hji
  · have hdist : Nat.dist i.val j.val = j.val - i.val := by
      rw [Nat.dist, Nat.sub_eq_zero_of_le hij, zero_add]
    have h0 := hshift i.val 0 (j.val - i.val) (by omega) (by omega)
    have hr : (⟨0 + i.val, by omega⟩ : Fin N) = i := Fin.ext (by simp)
    have hc : (⟨j.val - i.val + i.val, by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
    have hdistFin : (⟨j.val - i.val, by omega⟩ : Fin N) =
        ⟨Nat.dist i.val j.val, by have := i.isLt; have := j.isLt; rw [Nat.dist]; omega⟩ :=
      Fin.ext hdist.symm
    rw [hr, hc, hdistFin] at h0
    exact h0.symm
  · have hdist : Nat.dist i.val j.val = i.val - j.val := by
      rw [Nat.dist, Nat.sub_eq_zero_of_le hji, add_zero]
    have h0 := hshift j.val 0 (i.val - j.val) (by omega) (by omega)
    have hsym : H i j = H j i := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsymm j) i
    have hr : (⟨0 + j.val, by omega⟩ : Fin N) = j := Fin.ext (by simp)
    have hc : (⟨i.val - j.val + j.val, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
    have hdistFin : (⟨i.val - j.val, by omega⟩ : Fin N) =
        ⟨Nat.dist i.val j.val, by have := i.isLt; have := j.isLt; rw [Nat.dist]; omega⟩ :=
      Fin.ext hdist.symm
    rw [hr, hc, hdistFin] at h0
    exact hsym.trans h0.symm

end Toeplitz

/-! ### 2. Diagonal Decomposition $H = \sum_{k=0}^{N-1} M_k$ (Section 2.2) -/

section DiagonalComponents

/-- The `k`-th symmetric diagonal component `M_k` of an `N × N` symmetric Toeplitz matrix with
`N = 2 ^ n` (`main.tex:96-126`): `(M_k)_{r, c} = a_k` if `|r - c| = k` and `0` otherwise. -/
def diagComponent (n : ℕ) (a : ℕ → ℝ) (k : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c ↦ if Nat.dist r.val c.val = k then (a k : ℂ) else 0

/-- Entrywise evaluation of `diagComponent`. -/
theorem diagComponent_apply (n : ℕ) (a : ℕ → ℝ) (k : ℕ) (r c : Fin (2 ^ n)) :
    diagComponent n a k r c = if Nat.dist r.val c.val = k then (a k : ℂ) else 0 := by rfl

/-- `diagComponent n a 0` is the scalar diagonal matrix `a 0 • 1`, matching `main.tex:103-109`. -/
theorem diagComponent_zero (n : ℕ) (a : ℕ → ℝ) :
    diagComponent n a 0 = (a 0 : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  ext r c
  simp only [diagComponent_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases hrc : r = c
  · subst hrc
    simp [Nat.dist_self]
  · have hne : Nat.dist r.val c.val ≠ 0 := by
      intro h
      exact hrc (Fin.ext (Nat.eq_of_dist_eq_zero h))
    simp [hrc, hne]

/-- `diagComponent n a k` is Hermitian for every `k`. -/
theorem diagComponent_isHermitian (n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (diagComponent n a k).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, diagComponent_apply, Nat.dist_comm]
  split_ifs <;> simp

/-- Exact decomposition `H = ∑ k : Fin (2 ^ n), M_k` (`main.tex:96`). -/
theorem symmToeplitz_eq_sum_diagComponent (n : ℕ) (a : ℕ → ℝ) :
    symmToeplitz (2 ^ n) a = ∑ k : Fin (2 ^ n), diagComponent n a k.val := by
  ext r c
  rw [symmToeplitz_apply, Matrix.sum_apply]
  have hd : Nat.dist r.val c.val < 2 ^ n := by
    have := r.isLt; have := c.isLt; rw [Nat.dist]; omega
  rw [Finset.sum_eq_single (⟨Nat.dist r.val c.val, hd⟩ : Fin (2 ^ n))]
  · simp [diagComponent_apply]
  · intro k _ hk
    simp only [diagComponent_apply]
    have hne : Nat.dist r.val c.val ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Computational basis outer product `|i⟩⟨j| = Matrix.single i j 1` on `Fin (2 ^ n)`. -/
def ketBra {N : ℕ} (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.single i j (1 : ℂ)

/-- Entrywise evaluation of `ketBra`. -/
theorem ketBra_apply {N : ℕ} (i j r c : Fin N) :
    ketBra i j r c = if i = r ∧ j = c then 1 else 0 := by
  simp [ketBra, Matrix.single]

/-- The literal outer-product sum `a_k ∑_{i=0}^{2^n - 1 - k} (|i⟩⟨i+k| + |i+k⟩⟨i|)` written in
`main.tex:100`. -/
def outerProductComponent (n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (a k : ℂ) • ∑ i : Fin (2 ^ n - k),
    (ketBra ⟨i.val, by omega⟩ ⟨i.val + k, by omega⟩ +
      ketBra ⟨i.val + k, by omega⟩ ⟨i.val, by omega⟩)

/-- For every `k ≥ 1`, `diagComponent n a k` coincides identically with the outer-product sum
`outerProductComponent n a k` from `main.tex:100`. -/
theorem diagComponent_eq_outerProductComponent (n : ℕ) (a : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    diagComponent n a k = outerProductComponent n a k := by
  ext r c
  simp only [diagComponent_apply, outerProductComponent, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.add_apply, ketBra_apply, smul_eq_mul]
  by_cases hdist : Nat.dist r.val c.val = k
  · simp only [hdist, ↓reduceIte]
    rcases lt_or_gt_of_ne (show r.val ≠ c.val by rw [Nat.dist] at hdist; omega) with hlt | hgt
    · have hck : r.val + k = c.val := by rw [Nat.dist] at hdist; omega
      have hrlt : r.val < 2 ^ n - k := by have := c.isLt; omega
      rw [Finset.sum_eq_single (⟨r.val, hrlt⟩ : Fin (2 ^ n - k))]
      · have h1 : (⟨r.val, by omega⟩ : Fin (2 ^ n)) = r := Fin.ext rfl
        have h2 : (⟨r.val + k, by omega⟩ : Fin (2 ^ n)) = c := Fin.ext hck
        have hrc : c ≠ r := fun h ↦ by have := congrArg Fin.val h; omega
        simp [h1, h2, hrc]
      · intro i _ hi
        have hne1 : ¬ ((⟨i.val, by omega⟩ : Fin (2 ^ n)) = r ∧
            (⟨i.val + k, by omega⟩ : Fin (2 ^ n)) = c) := by
          intro ⟨h, _⟩
          have hv : i.val = r.val := congrArg Fin.val h
          exact hi (Fin.ext hv)
        have hne2 : ¬ ((⟨i.val + k, by omega⟩ : Fin (2 ^ n)) = r ∧
            (⟨i.val, by omega⟩ : Fin (2 ^ n)) = c) := by
          intro ⟨h1, h2⟩
          have hv1 : i.val + k = r.val := congrArg Fin.val h1
          have hv2 : i.val = c.val := congrArg Fin.val h2
          omega
        simp [hne1, hne2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hrk : c.val + k = r.val := by rw [Nat.dist] at hdist; omega
      have hclt : c.val < 2 ^ n - k := by have := r.isLt; omega
      rw [Finset.sum_eq_single (⟨c.val, hclt⟩ : Fin (2 ^ n - k))]
      · have h1 : (⟨c.val + k, by omega⟩ : Fin (2 ^ n)) = r := Fin.ext hrk
        have h2 : (⟨c.val, by omega⟩ : Fin (2 ^ n)) = c := Fin.ext rfl
        have hrc : c ≠ r := fun h ↦ by have := congrArg Fin.val h; omega
        simp [h1, h2, hrc]
      · intro i _ hi
        have hne1 : ¬ ((⟨i.val, by omega⟩ : Fin (2 ^ n)) = r ∧
            (⟨i.val + k, by omega⟩ : Fin (2 ^ n)) = c) := by
          intro ⟨h1, h2⟩
          have hv1 : i.val = r.val := congrArg Fin.val h1
          have hv2 : i.val + k = c.val := congrArg Fin.val h2
          omega
        have hne2 : ¬ ((⟨i.val + k, by omega⟩ : Fin (2 ^ n)) = r ∧
            (⟨i.val, by omega⟩ : Fin (2 ^ n)) = c) := by
          intro ⟨_, h2⟩
          have hv : i.val = c.val := congrArg Fin.val h2
          exact hi (Fin.ext hv)
        simp [hne1, hne2]
      · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hdist, ↓reduceIte]
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (2 ^ n - k))),
        (if (⟨i.val, by omega⟩ : Fin (2 ^ n)) = r ∧ (⟨i.val + k, by omega⟩ : Fin (2 ^ n)) = c
          then (1 : ℂ) else 0) +
        (if (⟨i.val + k, by omega⟩ : Fin (2 ^ n)) = r ∧ (⟨i.val, by omega⟩ : Fin (2 ^ n)) = c
          then (1 : ℂ) else 0) = 0 := by
      intro i _
      have hne1 : ¬ ((⟨i.val, by omega⟩ : Fin (2 ^ n)) = r ∧
          (⟨i.val + k, by omega⟩ : Fin (2 ^ n)) = c) := by
        intro ⟨h1, h2⟩
        have hv1 : i.val = r.val := congrArg Fin.val h1
        have hv2 : i.val + k = c.val := congrArg Fin.val h2
        apply hdist; rw [Nat.dist]; omega
      have hne2 : ¬ ((⟨i.val + k, by omega⟩ : Fin (2 ^ n)) = r ∧
          (⟨i.val, by omega⟩ : Fin (2 ^ n)) = c) := by
        intro ⟨h1, h2⟩
        have hv1 : i.val + k = r.val := congrArg Fin.val h1
        have hv2 : i.val = c.val := congrArg Fin.val h2
        apply hdist; rw [Nat.dist]; omega
      simp [hne1, hne2]
    rw [Finset.sum_eq_zero hzero, mul_zero]

/-- At `k = 0`, the literal outer-product sum in `main.tex:100` evaluates to `2 * a 0 • 1` rather
than `a 0 • 1`. -/
theorem outerProductComponent_zero (n : ℕ) (a : ℕ → ℝ) :
    outerProductComponent n a 0 = (2 : ℂ) • diagComponent n a 0 := by
  ext r c
  rw [diagComponent_zero]
  simp only [outerProductComponent, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply,
    ketBra_apply, Matrix.one_apply, smul_eq_mul, Nat.sub_zero]
  by_cases hrc : r = c
  · subst hrc
    rw [Finset.sum_eq_single r]
    · have h0 : (⟨r.val + 0, by omega⟩ : Fin (2 ^ n)) = r := Fin.ext (Nat.add_zero r.val)
      simp only [Fin.eta, h0, and_self, ↓reduceIte]
      ring
    · intro i _ hi
      simp [Fin.eta, hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (2 ^ n))),
        (if (⟨i.val, by omega⟩ : Fin (2 ^ n)) = r ∧ (⟨i.val + 0, by omega⟩ : Fin (2 ^ n)) = c
          then (1 : ℂ) else 0) +
        (if (⟨i.val + 0, by omega⟩ : Fin (2 ^ n)) = r ∧ (⟨i.val, by omega⟩ : Fin (2 ^ n)) = c
          then (1 : ℂ) else 0) = 0 := by
      intro i _
      have hnot : ¬ (i = r ∧ i = c) := fun ⟨h1, h2⟩ ↦ hrc (h1.symm.trans h2)
      simp [Fin.eta, hnot]
    rw [Finset.sum_eq_zero hzero]
    simp [hrc]

/-- Counterexample for `main.tex:100` at `k = 0`: whenever `a 0 ≠ 0`, the literal outer-product
sum `outerProductComponent n a 0` differs from the diagonal matrix `diagComponent n a 0 = a_0 I`
displayed in `main.tex:103-109`. -/
theorem outerProductComponent_zero_ne_diagComponent_zero (n : ℕ) (a : ℕ → ℝ) (ha : a 0 ≠ 0) :
    outerProductComponent n a 0 ≠ diagComponent n a 0 := by
  intro h
  rw [outerProductComponent_zero] at h
  have h00 := congr_fun (congr_fun h ⟨0, Nat.two_pow_pos n⟩) ⟨0, Nat.two_pow_pos n⟩
  simp only [Matrix.smul_apply, diagComponent_apply, Nat.dist_self, ↓reduceIte, smul_eq_mul] at h00
  have haC : (a 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have : (a 0 : ℂ) = 0 := by linear_combination h00
  exact haC this

end DiagonalComponents

/-! ### 3. Bitwise Indexing and Tensor-Product Operators -/

section BitwiseTensor

/-- Helper connecting `Matrix.bitsEquiv n` (big-endian bit tuple equivalence from
`PaperLib.LinearAlgebra.Matrix.WalshHadamard`) to `Nat.testBit`: for `ρ : Fin n → Fin 2` and
`r < n`, bit `r` (counting from the least significant bit) of `bitsEquiv n ρ` is `ρ (n - 1 - r)`.
-/
theorem testBit_bitsEquiv (n : ℕ) (ρ : Fin n → Fin 2) {r : ℕ} (hr : r < n) :
    (Matrix.bitsEquiv n ρ : ℕ).testBit r = ((ρ ⟨n - 1 - r, by omega⟩ : ℕ) == 1) := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rw [Matrix.bitsEquiv_succ, Matrix.qubitSplitEquiv_val]
    cases r with
    | zero =>
      have hlast : (⟨n + 1 - 1 - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [hlast]
      have hb : (ρ (Fin.last n) : ℕ) = 0 ∨ (ρ (Fin.last n) : ℕ) = 1 := by omega
      rcases hb with hb0 | hb1
      · simp [hb0]
      · simp [hb1, Nat.testBit_zero]
    | succ r =>
      have hr' : r < n := by omega
      have hdiv : (2 * (Matrix.bitsEquiv n (Fin.init ρ) : ℕ) + (ρ (Fin.last n) : ℕ)) / 2 =
          (Matrix.bitsEquiv n (Fin.init ρ) : ℕ) := by
        have := (ρ (Fin.last n)).isLt
        omega
      rw [Nat.testBit_succ, hdiv, ih (Fin.init ρ) hr']
      have hidx : (Fin.init ρ ⟨n - 1 - r, by omega⟩) = ρ ⟨n + 1 - 1 - (r + 1), by omega⟩ := by
        simp only [Fin.init]
        congr 1
        exact Fin.ext (by simp; omega)
      rw [hidx]

/-- Recovering a coordinate of `(Matrix.bitsEquiv n).symm x` from `Nat.testBit x.val`. -/
theorem bitsEquiv_symm_val (n : ℕ) (x : Fin (2 ^ n)) (i : Fin n) :
    (((Matrix.bitsEquiv n).symm x i : Fin 2) : ℕ) =
      if x.val.testBit (n - 1 - i.val) then 1 else 0 := by
  have htb := testBit_bitsEquiv n ((Matrix.bitsEquiv n).symm x) (r := n - 1 - i.val) (by omega)
  rw [Equiv.apply_symm_apply] at htb
  have hidx : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
  rw [hidx] at htb
  have hb : (((Matrix.bitsEquiv n).symm x i : Fin 2) : ℕ) = 0 ∨
      (((Matrix.bitsEquiv n).symm x i : Fin 2) : ℕ) = 1 := by omega
  rcases hb with h0 | h1
  · rw [h0] at htb ⊢
    simp [htb]
  · rw [h1] at htb ⊢
    simp [htb]

/-- Single-qubit gate `U : Matrix (Fin 2) (Fin 2) ℂ` embedded on bit position `pos` (0-indexed from
the least significant bit, corresponding to qubit `q_{pos + 1}` in `main.tex`), i.e.,
`I^{\otimes (n - pos - 1)} ⊗ U ⊗ I^{\otimes pos}`. -/
def singleQubitGate (n pos : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.qubitTensor n fun i : Fin n ↦ if i.val = n - 1 - pos then U else 1

/-- Composition of two single-qubit gates acting on the same qubit position `pos`. -/
theorem singleQubitGate_mul (n pos : ℕ) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitGate n pos U * singleQubitGate n pos V = singleQubitGate n pos (U * V) := by
  rw [singleQubitGate, singleQubitGate, singleQubitGate, ← Matrix.qubitTensor_mul]
  congr 1
  funext i
  split_ifs <;> simp

/-- Single-qubit identity gate equals the `2 ^ n × 2 ^ n` identity matrix. -/
@[simp]
theorem singleQubitGate_one (n pos : ℕ) :
    singleQubitGate n pos 1 = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  rw [singleQubitGate]
  have h : (fun i : Fin n ↦ if i.val = n - 1 - pos then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 1) =
      fun _ ↦ 1 := by
    funext i; split_ifs <;> rfl
  rw [h, Matrix.qubitTensor_one]

/-- Conjugate transpose of a single-qubit gate. -/
theorem singleQubitGate_conjTranspose (n pos : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (singleQubitGate n pos U)ᴴ = singleQubitGate n pos Uᴴ := by
  rw [singleQubitGate, singleQubitGate, Matrix.qubitTensor_conjTranspose]
  congr 1
  funext i
  split_ifs <;> simp [Matrix.conjTranspose_one]

/-- Entrywise evaluation of `singleQubitGate n pos U` for `pos < n`: entries vanish unless `r` and
`c` agree on every bit other than `pos`, in which case the entry is `U (bit pos r) (bit pos c)`.
-/
theorem singleQubitGate_apply {n pos : ℕ} (hpos : pos < n) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (r c : Fin (2 ^ n)) :
    singleQubitGate n pos U r c =
      if ∀ b : ℕ, b < n → b ≠ pos → r.val.testBit b = c.val.testBit b then
        U ⟨if r.val.testBit pos then 1 else 0, by split_ifs <;> omega⟩
          ⟨if c.val.testBit pos then 1 else 0, by split_ifs <;> omega⟩
      else 0 := by
  set ρ := (Matrix.bitsEquiv n).symm r
  set σ := (Matrix.bitsEquiv n).symm c
  have hr : r = Matrix.bitsEquiv n ρ := ((Matrix.bitsEquiv n).apply_symm_apply r).symm
  have hc : c = Matrix.bitsEquiv n σ := ((Matrix.bitsEquiv n).apply_symm_apply c).symm
  conv_lhs => rw [hr, hc, singleQubitGate, Matrix.qubitTensor_bitsEquiv_apply]
  have hbit : ∀ i : Fin n, (ρ i = σ i) ↔ r.val.testBit (n - 1 - i.val) =
      c.val.testBit (n - 1 - i.val) := by
    intro i
    rw [Fin.ext_iff, bitsEquiv_symm_val n r i, bitsEquiv_symm_val n c i]
    by_cases h1 : r.val.testBit (n - 1 - i.val) <;> by_cases h2 : c.val.testBit (n - 1 - i.val) <;>
      simp [h1, h2]
  set i0 : Fin n := ⟨n - 1 - pos, by omega⟩
  have hagree : (∀ i : Fin n, i ≠ i0 → ρ i = σ i) ↔
      (∀ b : ℕ, b < n → b ≠ pos → r.val.testBit b = c.val.testBit b) := by
    constructor
    · intro h b hbn hbne
      have hi : (⟨n - 1 - b, by omega⟩ : Fin n) ≠ i0 := by
        intro heq
        have := congrArg Fin.val heq
        dsimp [i0] at this
        omega
      have hEq := (hbit ⟨n - 1 - b, by omega⟩).mp (h _ hi)
      have : n - 1 - (n - 1 - b) = b := by omega
      simpa [this] using hEq
    · intro h i hi
      apply (hbit i).mpr
      apply h (n - 1 - i.val) (by omega)
      intro heq
      apply hi
      exact Fin.ext (by dsimp [i0]; omega)
  by_cases hall : ∀ b : ℕ, b < n → b ≠ pos → r.val.testBit b = c.val.testBit b
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    have hall' := hagree.mpr hall
    rw [Finset.prod_eq_single i0]
    · simp only [i0, ↓reduceIte]
      have hr0 : ρ i0 = ⟨if r.val.testBit pos then 1 else 0, by split_ifs <;> omega⟩ := by
        apply Fin.ext
        have := bitsEquiv_symm_val n r i0
        have hsub : n - 1 - i0.val = pos := by dsimp [i0]; omega
        simpa [ρ, hsub] using this
      have hc0 : σ i0 = ⟨if c.val.testBit pos then 1 else 0, by split_ifs <;> omega⟩ := by
        apply Fin.ext
        have := bitsEquiv_symm_val n c i0
        have hsub : n - 1 - i0.val = pos := by dsimp [i0]; omega
        simpa [σ, hsub] using this
      rw [hr0, hc0]
    · intro i _ hi
      have hne : i.val ≠ n - 1 - pos := fun h ↦ hi (Fin.ext h)
      simp only [hne, ↓reduceIte]
      rw [hall' i hi, Matrix.one_apply_eq]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
    have hnot : ¬ ∀ i : Fin n, i ≠ i0 → ρ i = σ i := fun h ↦ hall (hagree.mp h)
    push Not at hnot
    obtain ⟨i, hi, hne⟩ := hnot
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hvalne : i.val ≠ n - 1 - pos := fun h ↦ hi (Fin.ext h)
    simp only [hvalne, ↓reduceIte, Matrix.one_apply_ne hne]

/-- The single-bit Pauli-$X$ tensor operator $T_{2^m} = I^{\otimes (n-m-1)} \otimes X \otimes
I^{\otimes m}$ (`main.tex:139`), built on `Matrix.pauliXFin ℂ`. -/
def pauliXAt (n m : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  singleQubitGate n m (Matrix.pauliXFin ℂ)

/-- Characterization of `pauliXAt` as a single-qubit Pauli-$X$ gate. -/
theorem pauliXAt_eq_singleQubitGate (n m : ℕ) :
    pauliXAt n m = singleQubitGate n m (Matrix.pauliXFin ℂ) := by rfl

/-- The multi-qubit Pauli-$X$ string $T'_k = \bigotimes_{i=1}^n X^{b_i(k)}$ (`main.tex:179-182`),
where bit `r` of `k` controls the factor at bit position `r` from the LSB. -/
def pauliXString (n k : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.qubitTensor n fun i : Fin n ↦
    if k.testBit (n - 1 - i.val) then Matrix.pauliXFin ℂ else 1

/-- Entrywise evaluation of `pauliXString n k` for `k < 2 ^ n`:
`(T'_k)_{r, c} = 1` iff `r ^^^ c = k`. -/
theorem pauliXString_apply {n k : ℕ} (hk : k < 2 ^ n) (r c : Fin (2 ^ n)) :
    pauliXString n k r c = if r.val ^^^ c.val = k then 1 else 0 := by
  set ρ := (Matrix.bitsEquiv n).symm r
  set σ := (Matrix.bitsEquiv n).symm c
  have hr : r = Matrix.bitsEquiv n ρ := ((Matrix.bitsEquiv n).apply_symm_apply r).symm
  have hc : c = Matrix.bitsEquiv n σ := ((Matrix.bitsEquiv n).apply_symm_apply c).symm
  conv_lhs => rw [hr, hc, pauliXString, Matrix.qubitTensor_bitsEquiv_apply]
  have hfac : ∀ i : Fin n,
      (if k.testBit (n - 1 - i.val) then Matrix.pauliXFin ℂ else 1) (ρ i) (σ i) =
        if (r.val ^^^ c.val).testBit (n - 1 - i.val) = k.testBit (n - 1 - i.val) then 1 else 0 := by
    intro i
    rw [Nat.testBit_xor]
    have hri := bitsEquiv_symm_val n r i
    have hci := bitsEquiv_symm_val n c i
    have hreq : (ρ i = σ i) ↔ r.val.testBit (n - 1 - i.val) = c.val.testBit (n - 1 - i.val) := by
      rw [Fin.ext_iff, hri, hci]
      by_cases b1 : r.val.testBit (n - 1 - i.val) <;>
        by_cases b2 : c.val.testBit (n - 1 - i.val) <;> simp [b1, b2]
    by_cases hkb : k.testBit (n - 1 - i.val) = true
    · simp only [hkb, ↓reduceIte, Matrix.pauliXFin_apply]
      by_cases h1 : r.val.testBit (n - 1 - i.val) = true <;>
        by_cases h2 : c.val.testBit (n - 1 - i.val) = true <;>
        simp [hreq, h1, h2]
    · have hkbf : k.testBit (n - 1 - i.val) = false := Bool.eq_false_iff.mpr hkb
      simp only [hkbf, Bool.false_eq_true, ↓reduceIte, Matrix.one_apply]
      by_cases h1 : r.val.testBit (n - 1 - i.val) = true <;>
        by_cases h2 : c.val.testBit (n - 1 - i.val) = true <;>
        simp [hreq, h1, h2]
  simp_rw [hfac]
  have hiff : (∀ i : Fin n,
      (r.val ^^^ c.val).testBit (n - 1 - i.val) = k.testBit (n - 1 - i.val)) ↔
      r.val ^^^ c.val = k := by
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro b
      by_cases hbn : b < n
      · have := h ⟨n - 1 - b, by omega⟩
        have hsub : n - 1 - (n - 1 - b) = b := by omega
        simpa [hsub] using this
      · have hle : n ≤ b := by omega
        have hxor_lt : r.val ^^^ c.val < 2 ^ n := Nat.xor_lt_two_pow r.isLt c.isLt
        have hpow : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hle
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hxor_lt hpow),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hk hpow)]
    · intro h i
      rw [h]
  by_cases hxor : r.val ^^^ c.val = k
  · simp only [hxor, ↓reduceIte]
    exact Finset.prod_eq_one fun i _ ↦ by simp
  · simp only [hxor, ↓reduceIte]
    have hnot : ¬ ∀ i : Fin n,
        (r.val ^^^ c.val).testBit (n - 1 - i.val) = k.testBit (n - 1 - i.val) :=
      fun h ↦ hxor (hiff.mp h)
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [hi, ↓reduceIte]

/-- `pauliXString n (2 ^ m)` equals `pauliXAt n m` whenever `m < n`. -/
theorem pauliXString_two_pow {n m : ℕ} (hm : m < n) :
    pauliXString n (2 ^ m) = pauliXAt n m := by
  rw [pauliXString, pauliXAt, singleQubitGate]
  congr 1
  funext i
  rw [Nat.testBit_two_pow]
  by_cases h : i.val = n - 1 - m
  · have hEq : decide (m = n - 1 - i.val) = true := by simp; omega
    rw [hEq]
    simp [h]
  · have hNe : decide (m = n - 1 - i.val) = false := by simp; omega
    rw [hNe]
    simp [h]

/-- Entrywise evaluation of `pauliXAt n m` for `m < n`:
`(T_{2^m})_{r, c} = 1` iff `r ^^^ c = 2 ^ m`. -/
theorem pauliXAt_apply {n m : ℕ} (hm : m < n) (r c : Fin (2 ^ n)) :
    pauliXAt n m r c = if r.val ^^^ c.val = 2 ^ m then 1 else 0 := by
  rw [← pauliXString_two_pow hm]
  exact pauliXString_apply (Nat.pow_lt_pow_right (by omega) hm) r c

/-- `pauliXAt n m` is an involution (`T_k * T_k = 1`). -/
@[simp]
theorem pauliXAt_mul_self (n m : ℕ) : pauliXAt n m * pauliXAt n m = 1 := by
  rw [pauliXAt, singleQubitGate_mul, Matrix.pauliXFin_mul_pauliXFin, singleQubitGate_one]

/-- `pauliXAt n m` is Hermitian. -/
theorem pauliXAt_isHermitian (n m : ℕ) : (pauliXAt n m).IsHermitian := by
  change (pauliXAt n m)ᴴ = pauliXAt n m
  rw [pauliXAt, singleQubitGate_conjTranspose, (Matrix.isHermitian_pauliXFin ℂ).eq]

/-- Any two Pauli-$X$ strings commute (`main.tex:253`). -/
theorem commute_pauliXString (n k₁ k₂ : ℕ) :
    Commute (pauliXString n k₁) (pauliXString n k₂) := by
  change pauliXString n k₁ * pauliXString n k₂ = pauliXString n k₂ * pauliXString n k₁
  rw [pauliXString, pauliXString, ← Matrix.qubitTensor_mul, ← Matrix.qubitTensor_mul]
  congr 1
  funext i
  split_ifs <;> simp

/-- Every Pauli-$X$ string is an involution (`T'_k * T'_k = 1`). -/
@[simp]
theorem pauliXString_mul_self (n k : ℕ) : pauliXString n k * pauliXString n k = 1 := by
  rw [pauliXString, ← Matrix.qubitTensor_mul]
  have h : (fun i : Fin n ↦
      (if k.testBit (n - 1 - i.val) then Matrix.pauliXFin ℂ else 1) *
      (if k.testBit (n - 1 - i.val) then Matrix.pauliXFin ℂ else 1)) = fun _ ↦ 1 := by
    funext i
    split_ifs <;> simp [Matrix.pauliXFin_mul_pauliXFin]
  rw [h, Matrix.qubitTensor_one]

/-- Every Pauli-$X$ string is Hermitian. -/
theorem pauliXString_isHermitian (n k : ℕ) : (pauliXString n k).IsHermitian := by
  change (pauliXString n k)ᴴ = pauliXString n k
  rw [pauliXString, Matrix.qubitTensor_conjTranspose]
  congr 1
  funext i
  split_ifs
  · exact (Matrix.isHermitian_pauliXFin ℂ).eq
  · exact Matrix.conjTranspose_one

end BitwiseTensor

/-! ### 4. Cyclic Decrement $P$, Truncated Operator $E_k$, and Congruence Classes $C_j$ -/

section PermutationAndTruncation

/-- The cyclic decrement permutation `i ↦ (i - 1) mod 2 ^ n` on `Fin (2 ^ n)` (`main.tex:139`). -/
def cyclicDecPerm (n : ℕ) : Equiv.Perm (Fin (2 ^ n)) where
  toFun i := ⟨(i.val + (2 ^ n - 1)) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  invFun i := ⟨(i.val + 1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hi : i.val < 2 ^ n := i.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : i.val + (2 ^ n - 1) + 1 = i.val + 2 ^ n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hi : i.val < 2 ^ n := i.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : i.val + 1 + (2 ^ n - 1) = i.val + 2 ^ n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Iterated cyclic decrement: `(cyclicDecPerm n ^ k) i` subtracts `k` modulo `2 ^ n`. -/
theorem cyclicDecPerm_pow_val (n k : ℕ) (i : Fin (2 ^ n)) :
    ((cyclicDecPerm n ^ k) i : ℕ) = (i.val + k * (2 ^ n - 1)) % 2 ^ n := by
  induction k generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    change ((i.val + (2 ^ n - 1)) % 2 ^ n + k * (2 ^ n - 1)) % 2 ^ n = _
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    ring

/-- Iterated inverse cyclic decrement (cyclic increment): `(cyclicDecPerm n ^ k)⁻¹ i` adds `k`
modulo `2 ^ n`. -/
theorem cyclicDecPerm_inv_pow_val (n k : ℕ) (i : Fin (2 ^ n)) :
    (((cyclicDecPerm n)⁻¹ ^ k) i : ℕ) = (i.val + k) % 2 ^ n := by
  induction k generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    change ((i.val + 1) % 2 ^ n + k) % 2 ^ n = _
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    ring

/-- The cyclic decrement permutation matrix `P` acting as `P |c⟩ = |(c - 1) mod 2 ^ n⟩`
(`main.tex:139`), given by `Matrix.permMatrixHom (cyclicDecPerm n)` so that
`P r c = 1 ↔ r = cyclicDecPerm n c`. -/
def cyclicDecMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.permMatrixHom (cyclicDecPerm n)

private lemma permMatrixHom_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (r c : Fin N) :
    (Matrix.permMatrixHom (R := ℂ) σ) r c = if r = σ c then 1 else 0 := by
  change (σ⁻¹.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) ℂ) r c = _
  rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  by_cases h : r = σ c
  · simp [h]
  · have hc : σ.symm r ≠ c := fun hc ↦ h (by rw [← hc, Equiv.apply_symm_apply])
    simp [h, hc]

/-- Entrywise evaluation of `cyclicDecMat n`. -/
theorem cyclicDecMat_apply (n : ℕ) (r c : Fin (2 ^ n)) :
    cyclicDecMat n r c = if r = cyclicDecPerm n c then 1 else 0 :=
  permMatrixHom_apply (cyclicDecPerm n) r c

/-- `cyclicDecMat n` equals the permutation matrix of `(cyclicDecPerm n)⁻¹`. -/
theorem cyclicDecMat_eq_permMatrix (n : ℕ) :
    cyclicDecMat n = Equiv.Perm.permMatrix ℂ (cyclicDecPerm n)⁻¹ := by rfl

/-- Transpose of `cyclicDecMat n` equals `Matrix.permMatrixHom (cyclicDecPerm n)⁻¹`. -/
theorem cyclicDecMat_transpose_eq_permMatrixHom (n : ℕ) :
    (cyclicDecMat n)ᵀ = Matrix.permMatrixHom (cyclicDecPerm n)⁻¹ := by
  change ((cyclicDecPerm n)⁻¹.permMatrix ℂ)ᵀ = ((cyclicDecPerm n)⁻¹)⁻¹.permMatrix ℂ
  rw [Matrix.transpose_permMatrix]

/-- `cyclicDecMat n` is orthogonal (`P * Pᵀ = 1`). -/
@[simp]
theorem cyclicDecMat_mul_transpose (n : ℕ) :
    cyclicDecMat n * (cyclicDecMat n)ᵀ = 1 := by
  rw [cyclicDecMat_transpose_eq_permMatrixHom, cyclicDecMat, ← map_mul, mul_inv_cancel, map_one]

/-- `cyclicDecMat n` is orthogonal (`Pᵀ * P = 1`). -/
@[simp]
theorem transpose_mul_cyclicDecMat (n : ℕ) :
    (cyclicDecMat n)ᵀ * cyclicDecMat n = 1 := by
  rw [cyclicDecMat_transpose_eq_permMatrixHom, cyclicDecMat, ← map_mul, inv_mul_cancel, map_one]

/-- `cyclicDecMat n` is unitary (`P ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ`). -/
theorem cyclicDecMat_mem_unitaryGroup (n : ℕ) :
    cyclicDecMat n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change cyclicDecMat n * (cyclicDecMat n)ᴴ = 1
  have hH : (cyclicDecMat n)ᴴ = (cyclicDecMat n)ᵀ := by
    ext r c
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, cyclicDecMat_apply]
    split_ifs <;> simp
  rw [hH]
  exact cyclicDecMat_mul_transpose n

/-- `cyclicDecMat n` is a unit, with inverse equal to its transpose (`P⁻¹ = Pᵀ`, `main.tex:139`). -/
theorem cyclicDecMat_isUnit (n : ℕ) : IsUnit (cyclicDecMat n) :=
  ⟨⟨cyclicDecMat n, (cyclicDecMat n)ᵀ, cyclicDecMat_mul_transpose n,
    transpose_mul_cyclicDecMat n⟩, rfl⟩

/-- Inverse of `cyclicDecMat n` equals its transpose (`P⁻¹ = Pᵀ`). -/
theorem cyclicDecMat_inv_eq_transpose (n : ℕ) :
    (cyclicDecMat n)⁻¹ = (cyclicDecMat n)ᵀ :=
  Matrix.inv_eq_right_inv (cyclicDecMat_mul_transpose n)

/-- Powers of `cyclicDecMat n`: `P ^ k = Matrix.permMatrixHom (cyclicDecPerm n ^ k)`. -/
theorem cyclicDecMat_pow_eq_permMatrixHom (n k : ℕ) :
    cyclicDecMat n ^ k = Matrix.permMatrixHom (cyclicDecPerm n ^ k) := by
  rw [cyclicDecMat, ← map_pow]

/-- Inverse powers `(Pᵀ ^ k) = (P ^ k)⁻¹` correspond to cyclic increment by `k`. -/
theorem cyclicDecMat_transpose_pow_eq_permMatrixHom (n k : ℕ) :
    (cyclicDecMat n)ᵀ ^ k = Matrix.permMatrixHom ((cyclicDecPerm n)⁻¹ ^ k) := by
  rw [cyclicDecMat_transpose_eq_permMatrixHom, ← map_pow]

/-- `(P ^ k)⁻¹ = (Pᵀ) ^ k`. -/
theorem cyclicDecMat_pow_inv (n k : ℕ) :
    (cyclicDecMat n ^ k)⁻¹ = (cyclicDecMat n)ᵀ ^ k := by
  refine Matrix.inv_eq_right_inv ?_
  rw [cyclicDecMat_pow_eq_permMatrixHom, cyclicDecMat_transpose_pow_eq_permMatrixHom,
    ← map_mul, inv_pow, mul_inv_cancel, map_one]

/-- `P ^ k` is a unit for every `k`. -/
theorem cyclicDecMat_pow_isUnit (n k : ℕ) : IsUnit (cyclicDecMat n ^ k) :=
  (cyclicDecMat_isUnit n).pow k

/-- `(Pᵀ) ^ k` is a unit for every `k`. -/
theorem cyclicDecMat_transpose_pow_isUnit (n k : ℕ) : IsUnit ((cyclicDecMat n)ᵀ ^ k) := by
  rw [← cyclicDecMat_pow_inv]
  exact Matrix.isUnit_nonsing_inv_iff.mpr (cyclicDecMat_pow_isUnit n k)

private lemma permMatrixHom_conj_apply {N : ℕ} (σ : Equiv.Perm (Fin N))
    (A : Matrix (Fin N) (Fin N) ℂ) (j l : Fin N) :
    (Matrix.permMatrixHom (R := ℂ) σ * A * Matrix.permMatrixHom (R := ℂ) σ⁻¹) j l =
      A (σ⁻¹ j) (σ⁻¹ l) := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, permMatrixHom_apply]
  rw [Finset.sum_eq_single (σ⁻¹ l)]
  · have h1 : (∑ x : Fin N, (if j = σ x then (1 : ℂ) else 0) * A x (σ⁻¹ l)) =
        A (σ⁻¹ j) (σ⁻¹ l) := by
      rw [Finset.sum_eq_single (σ⁻¹ j)]
      · simp
      · intro x _ hx
        have hne : j ≠ σ x := fun h ↦ hx (by rw [h]; simp)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1]
    simp
  · intro x _ hx
    simp only [hx, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Entrywise conjugation formula for `P ^ k * A * (P ^ k)⁻¹` (`main.tex:174`):
`(P ^ k * A * P^{-k})_{j, l} = A_{(j + k) mod N, (l + k) mod N}`. -/
theorem cyclicDecMat_conj_apply (n k : ℕ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (j l : Fin (2 ^ n)) :
    (cyclicDecMat n ^ k * A * (cyclicDecMat n ^ k)⁻¹) j l =
      A (((cyclicDecPerm n)⁻¹ ^ k) j) (((cyclicDecPerm n)⁻¹ ^ k) l) := by
  rw [cyclicDecMat_pow_inv, cyclicDecMat_pow_eq_permMatrixHom,
    cyclicDecMat_transpose_pow_eq_permMatrixHom, inv_pow]
  exact permMatrixHom_conj_apply (cyclicDecPerm n ^ k) A j l

/-- Entrywise conjugation formula for the repaired direction `(P ^ k)⁻¹ * A * P ^ k`:
`(P^{-k} * A * P^k)_{j, l} = A_{(j - k) mod N, (l - k) mod N}`. -/
theorem cyclicDecMat_inv_conj_apply (n k : ℕ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (j l : Fin (2 ^ n)) :
    ((cyclicDecMat n ^ k)⁻¹ * A * cyclicDecMat n ^ k) j l =
      A ((cyclicDecPerm n ^ k) j) ((cyclicDecPerm n ^ k) l) := by
  rw [cyclicDecMat_pow_inv, cyclicDecMat_pow_eq_permMatrixHom,
    cyclicDecMat_transpose_pow_eq_permMatrixHom]
  have h := permMatrixHom_conj_apply ((cyclicDecPerm n)⁻¹ ^ k) A j l
  simpa [inv_pow] using h

/-- The truncated operator `E_{2^m}` (`main.tex:139-145, 172`), obtained from `T_{2^m}` by setting
its bottom-right `2k × 2k` submatrix (`r ≥ 2^n - 2k ∧ c ≥ 2^n - 2k` in 0-based indexing,
where `k = 2^m`) to zero. -/
def truncOp (n m : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c ↦
    if 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val then 0 else pauliXAt n m r c

/-- Entrywise evaluation of `truncOp n m`. -/
theorem truncOp_apply (n m : ℕ) (r c : Fin (2 ^ n)) :
    truncOp n m r c =
      if 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val then 0 else pauliXAt n m r c := by
  rfl

/-- `truncOp n m` is Hermitian. -/
theorem truncOp_isHermitian (n m : ℕ) : (truncOp n m).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, truncOp_apply, and_comm]
  split_ifs
  · simp
  · exact congr_fun (congr_fun (pauliXAt_isHermitian n m).eq r) c

/-- The congruence class `C_j = {k | 1 ≤ k < 2 ^ n, k ≡ 2 ^ (j - 1) (mod 2 ^ j)}`
(`main.tex:179`). -/
def congruenceClass (n j : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (2 ^ n)).filter fun k ↦ k % 2 ^ j = 2 ^ (j - 1)

/-- Membership characterization for `congruenceClass n j`. -/
theorem mem_congruenceClass {n j k : ℕ} :
    k ∈ congruenceClass n j ↔ 1 ≤ k ∧ k < 2 ^ n ∧ k % 2 ^ j = 2 ^ (j - 1) := by
  simp [congruenceClass, and_assoc]

end PermutationAndTruncation

/-! ### 5. Quantum Gates for Circuit Synthesis (Section 2.3 & Section 3) -/

section QuantumGates

/-- Single-qubit `X`-rotation gate $R_x(\theta) = \cos(\theta/2) I - i \sin(\theta/2) X$
(`main.tex:226`). -/
noncomputable def rxGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * Real.sin (θ / 2)) • Matrix.pauliXFin ℂ

/-- Single-qubit `Z`-rotation gate
$R_z(\theta) = \mathrm{diag}(e^{-i\theta/2}, e^{i\theta/2})$ (`main.tex:286`). -/
noncomputable def rzGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (-Complex.I * (θ / 2 : ℝ)),
    Complex.exp (Complex.I * (θ / 2 : ℝ))]

/-- Normalized `2 × 2` Hadamard gate `H = (1 / √2) [[1, 1], [1, -1]]`, reusing
`Matrix.hadamardTwoMatrix ℂ` from `PaperLib.LinearAlgebra.Matrix.Monomial`. -/
noncomputable abbrev hadamardGate : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.hadamardTwoMatrix ℂ

/-- Single-qubit computational-basis projector `|0⟩⟨0|`. -/
def projZero : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, 0]

/-- `rxGate 0 = 1`. -/
@[simp]
theorem rxGate_zero : rxGate 0 = 1 := by
  simp [rxGate]

/-- Group law `rxGate θ₁ * rxGate θ₂ = rxGate (θ₁ + θ₂)`. -/
theorem rxGate_mul (θ₁ θ₂ : ℝ) : rxGate θ₁ * rxGate θ₂ = rxGate (θ₁ + θ₂) := by
  have hcos : (Real.cos ((θ₁ + θ₂) / 2) : ℂ) =
      (Real.cos (θ₁ / 2) : ℂ) * (Real.cos (θ₂ / 2) : ℂ) +
        (Complex.I * (Real.sin (θ₁ / 2) : ℂ)) * (Complex.I * (Real.sin (θ₂ / 2) : ℂ)) := by
    rw [add_div, Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination -(Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) * Complex.I_sq
  have hsin : Complex.I * (Real.sin ((θ₁ + θ₂) / 2) : ℂ) =
      (Real.cos (θ₁ / 2) : ℂ) * (Complex.I * (Real.sin (θ₂ / 2) : ℂ)) +
        (Complex.I * (Real.sin (θ₁ / 2) : ℂ)) * (Real.cos (θ₂ / 2) : ℂ) := by
    rw [add_div, Real.sin_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  rw [rxGate, rxGate, rxGate, hcos, hsin, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.pauliXFin_mul_pauliXFin]
  simp only [smul_smul, add_smul]
  abel

/-- Pauli `X` commutes with `rxGate θ`. -/
theorem pauliXFin_mul_rxGate (θ : ℝ) :
    Matrix.pauliXFin ℂ * rxGate θ = rxGate θ * Matrix.pauliXFin ℂ := by
  simp only [rxGate, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- Pauli `Z` conjugates `rxGate θ` to `rxGate (-θ)`. -/
theorem pauliZFin_conj_rxGate (θ : ℝ) :
    Matrix.pauliZFin ℂ * rxGate θ * Matrix.pauliZFin ℂ = rxGate (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rxGate, Matrix.mul_apply, neg_div]

/-- `rzGate 0 = 1`. -/
@[simp]
theorem rzGate_zero : rzGate 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rzGate]

/-- Group law `rzGate θ₁ * rzGate θ₂ = rzGate (θ₁ + θ₂)`. -/
theorem rzGate_mul (θ₁ θ₂ : ℝ) : rzGate θ₁ * rzGate θ₂ = rzGate (θ₁ + θ₂) := by
  rw [rzGate, rzGate, rzGate, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i
  · change Complex.exp (-Complex.I * (θ₁ / 2 : ℝ)) * Complex.exp (-Complex.I * (θ₂ / 2 : ℝ)) =
      Complex.exp (-Complex.I * ((θ₁ + θ₂) / 2 : ℝ))
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  · change Complex.exp (Complex.I * (θ₁ / 2 : ℝ)) * Complex.exp (Complex.I * (θ₂ / 2 : ℝ)) =
      Complex.exp (Complex.I * ((θ₁ + θ₂) / 2 : ℝ))
    rw [← Complex.exp_add]
    congr 1; push_cast; ring

/-- Pauli `X` conjugates `rzGate θ` to `rzGate (-θ)`. -/
theorem pauliXFin_conj_rzGate (θ : ℝ) :
    Matrix.pauliXFin ℂ * rzGate θ * Matrix.pauliXFin ℂ = rzGate (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rzGate, Matrix.mul_apply, Fin.sum_univ_two, neg_div]

/-- `hadamardGate` is self-adjoint (`Hᴴ = H`). -/
theorem hadamardGate_conjTranspose : hadamardGateᴴ = hadamardGate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardGate, Matrix.hadamardTwoMatrix_apply, Matrix.conjTranspose_apply]

/-- `hadamardGate` is an involution (`H * H = 1`). -/
@[simp]
theorem hadamardGate_mul_self : hadamardGate * hadamardGate = 1 := by
  have hu : hadamardGate * hadamardGateᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.hadamardTwoMatrix_mem_unitaryGroup (𝕜 := ℂ))
  rwa [hadamardGate_conjTranspose] at hu

/-- `X = H Z H` (`main.tex:268`). -/
theorem pauliX_eq_hadamard_pauliZ_hadamard :
    Matrix.pauliXFin ℂ = hadamardGate * Matrix.pauliZFin ℂ * hadamardGate := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardGate, Matrix.hadamardTwoMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -2 * hsq
  · linear_combination -2 * hsq

/-- `I + X = 2 H |0⟩⟨0| H` (`main.tex:268`). -/
theorem one_add_pauliX_eq_two_hadamard_projZero_hadamard :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) + Matrix.pauliXFin ℂ =
      (2 : ℂ) • (hadamardGate * projZero * hadamardGate) := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardGate, Matrix.hadamardTwoMatrix_apply, projZero, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    linear_combination -2 * hsq

/-- Multi-controlled single-qubit gate controlled on the upper qubits `q_{m+2}, ..., q_n`
(bit positions `m + 1, ..., n - 1`) all being `1` (equivalently `x ≥ 2^n - 2^(m+1)`), acting by
`U` on target qubit `q_{m+1}` (bit position `m`). -/
def upperOneControlledGate (n m : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c ↦
    if 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val then
      singleQubitGate n m U r c
    else
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) r c

/-- Multi-controlled `X` gate with controls `q_{m+2}, ..., q_n = 1` and target `q_{m+1}`
(the `\targ` / `\ctrl` gate in Figure 1, `main.tex:241-245`). -/
def mcxGate (n m : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  upperOneControlledGate n m (Matrix.pauliXFin ℂ)

/-- Multi-controlled `Z` gate with controls `q_{m+2}, ..., q_n = 1` and target `q_{m+1}`
(used in the repaired 4-gate circuit for `exp (-i θ E_k)`). -/
def mczGate (n m : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  upperOneControlledGate n m (Matrix.pauliZFin ℂ)

/-- Multi-controlled `R_x(θ)` gate with controls `q_{m+2}, ..., q_n = 1` and target `q_{m+1}`. -/
noncomputable def mcrxGate (n m : ℕ) (θ : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  upperOneControlledGate n m (rxGate θ)

/-- Multi-controlled single-qubit gate controlled on the upper qubits `q_{j+1}, ..., q_n`
(bit positions `j, ..., n - 1`) all being `0` (equivalently `x < 2 ^ j`), acting by `U` on
target qubit `q_j` (bit position `j - 1`). -/
def upperZeroControlledGate (n j : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c ↦
    if r.val < 2 ^ j ∧ c.val < 2 ^ j then
      singleQubitGate n (j - 1) U r c
    else
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) r c

/-- Zero-controlled `X` gate with controls `q_{j+1}, ..., q_n = 0` and target `q_j`
(the `\targ` / `\ctrlo` gate in Figure 2, `main.tex:286-290`). -/
def zeroMcxGate (n j : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  upperZeroControlledGate n j (Matrix.pauliXFin ℂ)

/-- Zero-controlled `R_z(θ)` gate with controls `q_{j+1}, ..., q_n = 0` and target `q_j`. -/
noncomputable def zeroMcrzGate (n j : ℕ) (θ : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  upperZeroControlledGate n j (rzGate θ)

/-- Hadamard layer $\mathcal{H} = H^{\otimes (n - j + 1)} \otimes I^{\otimes (j - 1)}$
(`main.tex:270-276`), applying `H` on qubits `q_j, ..., q_n` (bit positions `j - 1, ..., n - 1`).
-/
noncomputable def hadamardLayer (n j : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.qubitTensor n fun i : Fin n ↦ if i.val ≤ n - j then hadamardGate else 1

/-- `hadamardLayer n j` is an involution (`ℋ * ℋ = 1`). -/
@[simp]
theorem hadamardLayer_mul_self (n j : ℕ) : hadamardLayer n j * hadamardLayer n j = 1 := by
  rw [hadamardLayer, ← Matrix.qubitTensor_mul]
  have h : (fun i : Fin n ↦
      (if i.val ≤ n - j then hadamardGate else 1) *
      (if i.val ≤ n - j then hadamardGate else 1)) = fun _ ↦ 1 := by
    funext i
    split_ifs <;> simp
  rw [h, Matrix.qubitTensor_one]

/-- `hadamardLayer n j` is invertible, with inverse equal to itself. -/
theorem hadamardLayer_isUnit (n j : ℕ) : IsUnit (hadamardLayer n j) :=
  ⟨⟨hadamardLayer n j, hadamardLayer n j, hadamardLayer_mul_self n j,
    hadamardLayer_mul_self n j⟩, rfl⟩

/-- Inverse of `hadamardLayer n j` equals `hadamardLayer n j`. -/
@[simp]
theorem hadamardLayer_inv (n j : ℕ) : (hadamardLayer n j)⁻¹ = hadamardLayer n j :=
  Matrix.inv_eq_right_inv (hadamardLayer_mul_self n j)

/-- The diagonalized congruence-class operator
$(\ket{0}\bra{0})^{\otimes (n - j)} \otimes Z \otimes I^{\otimes (j - 1)}$ (`main.tex:270`). -/
def diagCongruenceOp (n j : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.qubitTensor n fun i : Fin n ↦
    if i.val < n - j then projZero
    else if i.val = n - j then Matrix.pauliZFin ℂ
    else 1

/-- The factored congruence-class tensor product
$(I + X)^{\otimes (n - j)} \otimes X \otimes I^{\otimes (j - 1)}$ (`main.tex:266`). -/
def factoredCongruenceOp (n j : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.qubitTensor n fun i : Fin n ↦
    if i.val < n - j then (1 : Matrix (Fin 2) (Fin 2) ℂ) + Matrix.pauliXFin ℂ
    else if i.val = n - j then Matrix.pauliXFin ℂ
    else 1

/-- Entrywise formula for `rxGate θ`. -/
theorem rxGate_apply (θ : ℝ) (i j : Fin 2) :
    rxGate θ i j =
      (Real.cos (θ / 2) : ℂ) * (if i = j then 1 else 0) -
        (Complex.I * Real.sin (θ / 2)) * (if i = j then 0 else 1) := by
  simp [rxGate, Matrix.one_apply, Matrix.pauliXFin_apply]

/-- Entrywise formula for `rzGate θ`. -/
theorem rzGate_apply (θ : ℝ) (i j : Fin 2) :
    rzGate θ i j =
      if i = j then
        if i = 0 then Complex.exp (-Complex.I * (θ / 2 : ℝ))
        else Complex.exp (Complex.I * (θ / 2 : ℝ))
      else 0 := by
  fin_cases i <;> fin_cases j <;> simp [rzGate]

/-- Entrywise formula for `projZero`. -/
theorem projZero_apply (i j : Fin 2) :
    projZero i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [projZero]

/-- Entrywise evaluation of `upperOneControlledGate`. -/
theorem upperOneControlledGate_apply (n m : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (r c : Fin (2 ^ n)) :
    upperOneControlledGate n m U r c =
      if 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val then
        singleQubitGate n m U r c
      else
        (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) r c := by rfl

/-- Characterization of `mcxGate` via `upperOneControlledGate`. -/
theorem mcxGate_eq (n m : ℕ) :
    mcxGate n m = upperOneControlledGate n m (Matrix.pauliXFin ℂ) := by rfl

/-- Characterization of `mczGate` via `upperOneControlledGate`. -/
theorem mczGate_eq (n m : ℕ) :
    mczGate n m = upperOneControlledGate n m (Matrix.pauliZFin ℂ) := by rfl

/-- Characterization of `mcrxGate` via `upperOneControlledGate`. -/
theorem mcrxGate_eq (n m : ℕ) (θ : ℝ) :
    mcrxGate n m θ = upperOneControlledGate n m (rxGate θ) := by rfl

/-- Entrywise evaluation of `upperZeroControlledGate`. -/
theorem upperZeroControlledGate_apply (n j : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (r c : Fin (2 ^ n)) :
    upperZeroControlledGate n j U r c =
      if r.val < 2 ^ j ∧ c.val < 2 ^ j then
        singleQubitGate n (j - 1) U r c
      else
        (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) r c := by rfl

/-- Characterization of `zeroMcxGate` via `upperZeroControlledGate`. -/
theorem zeroMcxGate_eq (n j : ℕ) :
    zeroMcxGate n j = upperZeroControlledGate n j (Matrix.pauliXFin ℂ) := by rfl

/-- Characterization of `zeroMcrzGate` via `upperZeroControlledGate`. -/
theorem zeroMcrzGate_eq (n j : ℕ) (θ : ℝ) :
    zeroMcrzGate n j θ = upperZeroControlledGate n j (rzGate θ) := by rfl

/-- Tensor-product formula for `hadamardLayer`. -/
theorem hadamardLayer_eq_qubitTensor (n j : ℕ) :
    hadamardLayer n j =
      Matrix.qubitTensor n fun i : Fin n ↦ if i.val ≤ n - j then hadamardGate else 1 := by rfl

/-- Tensor-product formula for `diagCongruenceOp`. -/
theorem diagCongruenceOp_eq_qubitTensor (n j : ℕ) :
    diagCongruenceOp n j =
      Matrix.qubitTensor n fun i : Fin n ↦
        if i.val < n - j then projZero
        else if i.val = n - j then Matrix.pauliZFin ℂ
        else 1 := by rfl

/-- Tensor-product formula for `factoredCongruenceOp`. -/
theorem factoredCongruenceOp_eq_qubitTensor (n j : ℕ) :
    factoredCongruenceOp n j =
      Matrix.qubitTensor n fun i : Fin n ↦
        if i.val < n - j then (1 : Matrix (Fin 2) (Fin 2) ℂ) + Matrix.pauliXFin ℂ
        else if i.val = n - j then Matrix.pauliXFin ℂ
        else 1 := by rfl

end QuantumGates

end Papers.arxiv_2508_10167
