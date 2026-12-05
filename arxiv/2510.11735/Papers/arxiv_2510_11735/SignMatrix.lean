module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Fedin, A. A. Morozov, "Mathematical
   aspects of the decomposition of diagonal U(N) operators", arXiv:2510.11735 (v1),
   https://arxiv.org/abs/2510.11735. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2510_11735.PerfectBinaryTree
public import PaperLib.LinearAlgebra.Matrix.WalshHadamard
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sign Matrix $r_n$, Hadamard Tensor Structure, and Core Parameter Equivalence

This module formalizes Sections 4.1–4.2 and the core linear parameter equivalence of
M. M. Fedin and A. A. Morozov, *"Mathematical aspects of the decomposition of diagonal U(N)
operators"*, `arXiv:2510.11735v1`, reusing `Matrix.hadamardCore2` and `Matrix.sylvesterHadamard`
from `PaperLib.LinearAlgebra.Matrix.WalshHadamard`:
- Prefix parities `prefixParity` of a control sequence $A_n$, emptiness of `ControlSeq 1`, the
  $2^{n-1} \times 2^{n-1}$ sign matrix $r_n$ (`def:r`), its bridge to `uTail` and `blockDiagSU2`,
  the column-step vector `rStepCol` with its $n$-qubit diagonal tensor decomposition, and the
  Hadamard column recurrence.
- Aliases `r2Matrix` (`Matrix.hadamardCore2`) and `r2TensorPow` (`Matrix.sylvesterHadamard`),
  determinant formulas, and explicit evaluations of $r_2, r_3, r_4$ on `pbtSeq` (`eq:matrices`).
- Universal column-selection identity expressing $r_{m+1}$ as a column submatrix of
  $r_2^{\otimes m}$ (`eq:general_from_core`), exact nonsingularity characterizations in terms of
  bijectivity of `prefixParity`, Gray-code bijectivity of `prefixParity` for `pbtSeq`,
  column-permutation equivalence $r_{n+1} = \sigma(r_2^{\otimes n})$ (`th:core`), and the
  `pbtSeq` absolute determinant formula `abs_det_rMatrix_pbtSeq`.
- Orthogonal-scale inverse $M^{-1} = 2^{-n} M^{\mathsf{T}}$ for arbitrary row-and-column
  permutations of $r_2^{\otimes n}$, yielding $r_{n+1}^{-1} = 2^{-n} r_{n+1}^{\mathsf{T}}$
  (`th:inverse`, `eq:r_n_minus1`).
- Linear parameter equivalences `rLinearEquiv` and `paramLinearEquiv`, together with the general
  recurrent decomposition theorem `diagUnitary_succ_eq_recurrent_of_valid` for valid control
  sequences.

## Main declarations

- `Papers.«arxiv-2510.11735».isEmpty_controlSeq_one`,
  `Papers.«arxiv-2510.11735».prefixParity`: emptiness of `ControlSeq 1` and prefix-count parity
  modulo $2$ of control indices.
- `Papers.«arxiv-2510.11735».rMatrix`: sign matrix $r_n$ of a control sequence $A_n$.
- `Papers.«arxiv-2510.11735».uTail_succ_eq_blockDiagSU2_rMatrix`: tail block-diagonal formula
  $U_{\mathrm{tail}} = \mathrm{blockDiagSU2}(r_{m+1} \beta)$.
- `Papers.«arxiv-2510.11735».rStepCol`,
  `Papers.«arxiv-2510.11735».rMatrix_col_succ_eq_hadamard`: column-step vector and Hadamard column
  recurrence.
- `Papers.«arxiv-2510.11735».r2Matrix`, `Papers.«arxiv-2510.11735».r2TensorPow`: $2 \times 2$
  sign core $r_2$ (`Matrix.hadamardCore2`) and tensor power $r_2^{\otimes m}$
  (`Matrix.sylvesterHadamard`).
- `Papers.«arxiv-2510.11735».rMatrix_succ_eq_r2TensorPow_submatrix`,
  `Papers.«arxiv-2510.11735».isUnit_det_rMatrix_iff_bijective`,
  `Papers.«arxiv-2510.11735».prefixParity_pbtSeq_bijective`,
  `Papers.«arxiv-2510.11735».exists_perm_rMatrix_pbtSeq`,
  `Papers.«arxiv-2510.11735».abs_det_rMatrix_pbtSeq`: column-selection identity, nonsingularity
  characterization, and Perfect Binary Tree column-permutation and determinant theorems.
- `Papers.«arxiv-2510.11735».r2TensorPow_submatrix_inv`,
  `Papers.«arxiv-2510.11735».rMatrix_inv_eq_transpose`,
  `Papers.«arxiv-2510.11735».rMatrix_pbtSeq_inv_eq_transpose`: inverse formula
  $r_{n+1}^{-1} = 2^{-n} r_{n+1}^{\mathsf{T}}$.
- `Papers.«arxiv-2510.11735».rLinearEquiv`, `Papers.«arxiv-2510.11735».paramLinearEquiv`,
  `Papers.«arxiv-2510.11735».diagUnitary_succ_eq_recurrent_of_valid`: invertible parameter map
  $\mathcal{L}$ and recurrent decomposition for valid control sequences.

## Source correspondence

- `def:r`, `eq:linear_formula`, and Section `sec:r_formula` (`parts/Chapter5.tex:543-649`):
  `isEmpty_controlSeq_one`, `prefixParity`, `rMatrix`, `uTail_succ_eq_blockDiagSU2_rMatrix`,
  `rStepCol`, `diagonal_rStepCol_eq_qubitTensor`, `rMatrix_col_zero`,
  `rMatrix_col_eq_prod_rStepCol`, `rMatrix_col_succ_eq_hadamard`.
- `eq:matrices`, `eq:r_n_minus1`, and determinant relations (`parts/Chapter5.tex:650-695`):
  `r2Matrix`, `r2TensorPow`, `r2TensorPow_bitsEquiv_apply`, `r2TensorPow_transpose`,
  `r2TensorPow_mul_self`, `det_r2Matrix`, `abs_det_r2TensorPow`, `rMatrix_two_pbtSeq`,
  `rMatrix_three_pbtSeq`, `rMatrix_four_pbtSeq`, `abs_det_rMatrix_of_bijective`,
  `abs_det_rMatrix_pbtSeq`.
- `th:core` and `eq:general_from_core` (`parts/Chapter5.tex:703-817, 855`):
  `rMatrix_succ_eq_r2TensorPow_submatrix`, `exists_perm_rMatrix_iff_bijective`,
  `isUnit_det_rMatrix_iff_bijective`, `prefixParity_pbtSeq_bijective`,
  `exists_perm_rMatrix_pbtSeq`.
- `th:inverse` (`parts/Chapter5.tex:820-832`): `r2TensorPow_submatrix_mul_transpose`,
  `r2TensorPow_submatrix_transpose_mul`, `r2TensorPow_submatrix_inv`, `rMatrix_mul_transpose`,
  `rMatrix_transpose_mul`, `rMatrix_inv_eq_transpose`, `rMatrix_pbtSeq_inv_eq_transpose`.
- Section `sec:fullproof` core linear map (`parts/Chapter5.tex:834-879`): `rLinearEquiv`,
  `paramLinearEquiv`, `diagUnitary_paramLinearEquiv_eq_recurrent`,
  `diagUnitary_succ_eq_recurrent_of_valid`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_11735

open Matrix
open scoped BigOperators Matrix

/-! ### Prefix parities, sign matrix $r_n$, and Hadamard column recurrence -/

/-- For $n = 1$ qubits there are no control wires (`Fin 0`), so `ControlSeq 1` is empty
(`parts/Chapter0.tex:171-173`, `parts/Chapter5.tex:836`). -/
theorem isEmpty_controlSeq_one : IsEmpty (ControlSeq 1) :=
  ⟨fun A ↦ (A 0).elim0⟩

/-- Prefix-count parity modulo $2$ of control wire `q` over steps `k < i` in a control sequence
$A_n$ (`parts/Chapter5.tex:713-720`). -/
def prefixParity {n : ℕ} (A : ControlSeq n) (i : Fin (2 ^ (n - 1))) (q : Fin (n - 1)) :
    Fin 2 :=
  ⟨(∑ k ∈ Finset.univ.filter (· < i), if A k = q then 1 else 0) % 2,
    Nat.mod_lt _ (by decide)⟩

theorem prefixParity_def {n : ℕ} (A : ControlSeq n) (i : Fin (2 ^ (n - 1))) :
    prefixParity A i = fun q ↦
      ⟨(∑ k ∈ Finset.univ.filter (· < i), if A k = q then 1 else 0) % 2,
        Nat.mod_lt _ (by decide)⟩ := by
  rfl

@[simp]
theorem prefixParity_apply {n : ℕ} (A : ControlSeq n) (i : Fin (2 ^ (n - 1)))
    (q : Fin (n - 1)) :
    prefixParity A i q =
      ⟨(∑ k ∈ Finset.univ.filter (· < i), if A k = q then 1 else 0) % 2,
        Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- Sign matrix $r_n \in \mathbb{R}^{2^{n-1} \times 2^{n-1}}$ mapping circuit angles $\beta$ to
block-diagonal $\mathbf{SU}(2)$ phases $\gamma_j = \sum_i r_{j,n}^i \beta_i$ (`def:r`,
`parts/Chapter5.tex:543-586`). -/
def rMatrix (n : ℕ) (A : ControlSeq n) :
    Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) ℝ :=
  Matrix.of fun j i ↦
    (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (· < i), chiSeq A ((bitsEquiv (n - 1)).symm j) k)

theorem rMatrix_def (n : ℕ) (A : ControlSeq n) :
    rMatrix n A =
      Matrix.of fun j i ↦
        (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (· < i),
          chiSeq A ((bitsEquiv (n - 1)).symm j) k) := by
  rfl

@[simp]
theorem rMatrix_apply (n : ℕ) (A : ControlSeq n) (j i : Fin (2 ^ (n - 1))) :
    rMatrix n A j i =
      (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (· < i),
        chiSeq A ((bitsEquiv (n - 1)).symm j) k) := by
  rfl

/-- Under `IsXMatrix X` and `IsEvenControlSeq A`, the tail operator $U_{\mathrm{tail}}$ equals
`blockDiagSU2 m (rMatrix (m + 1) A *ᵥ β)` (`def:r`, `parts/Chapter5.tex:545-586`). -/
theorem uTail_succ_eq_blockDiagSU2_rMatrix {m : ℕ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) {A : ControlSeq (m + 1)} (hEven : IsEvenControlSeq A)
    (β : Fin (2 ^ m) → ℝ) :
    uTail (m + 1) X A β = blockDiagSU2 m (rMatrix (m + 1) A *ᵥ β) := by
  rw [uTail_succ_eq_blockDiagSU2 hX hEven β]
  congr 1

/-- Column-step vector $\bar{r}_{\cdot, n}(k)_j = (-1)^{\rho(j)_k}$ recording the sign flip induced
by control wire `k` (`parts/Chapter5.tex:615-639`). -/
def rStepCol {n : ℕ} (k : Fin (n - 1)) : Fin (2 ^ (n - 1)) → ℝ :=
  fun j ↦ (-1 : ℝ) ^ (((bitsEquiv (n - 1)).symm j k).1)

theorem rStepCol_def {n : ℕ} (k : Fin (n - 1)) :
    rStepCol k = fun j ↦ (-1 : ℝ) ^ (((bitsEquiv (n - 1)).symm j k).1) := by
  rfl

@[simp]
theorem rStepCol_apply {n : ℕ} (k : Fin (n - 1)) (j : Fin (2 ^ (n - 1))) :
    rStepCol k j = (-1 : ℝ) ^ (((bitsEquiv (n - 1)).symm j k).1) := by
  rfl

/-- Tensor-product realization of `Matrix.diagonal (rStepCol k)` placing $\mathrm{diag}(1, -1)$ on
qubit `k` and $I_2$ on all other control wires (`parts/Chapter5.tex:630, 638`). -/
theorem diagonal_rStepCol_eq_qubitTensor {n : ℕ} (k : Fin (n - 1)) :
    Matrix.diagonal (rStepCol k) =
      qubitTensor (n - 1) (fun q ↦
        if q = k then Matrix.diagonal (fun b : Fin 2 ↦ if b = 0 then (1 : ℝ) else -1)
        else 1) := by
  ext p r
  obtain ⟨ρ, rfl⟩ := (bitsEquiv (n - 1)).surjective p
  obtain ⟨σ, rfl⟩ := (bitsEquiv (n - 1)).surjective r
  rw [qubitTensor_bitsEquiv_apply]
  by_cases hρσ : ρ = σ
  · subst hρσ
    rw [Matrix.diagonal_apply_eq, rStepCol_apply, Equiv.symm_apply_apply,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    have hrest : ∏ q ∈ Finset.univ.erase k,
        (if q = k then Matrix.diagonal (fun b : Fin 2 ↦ if b = 0 then (1 : ℝ) else -1)
          else 1) (ρ q) (ρ q) = 1 :=
      Finset.prod_eq_one fun q hq ↦ by simp [Finset.ne_of_mem_erase hq]
    rw [hrest, one_mul]
    simp only [↓reduceIte, Matrix.diagonal_apply_eq]
    generalize ρ k = b
    fin_cases b <;> simp
  · have hne : bitsEquiv (n - 1) ρ ≠ bitsEquiv (n - 1) σ :=
      fun heq ↦ hρσ ((bitsEquiv (n - 1)).injective heq)
    rw [Matrix.diagonal_apply_ne _ hne]
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hρσ
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
    by_cases hqk : q = k
    · subst hqk
      simp [Matrix.diagonal_apply_ne _ hq]
    · simp [hqk, Matrix.one_apply_ne hq]

/-- The first column ($i = 0$, 1-based $i = 1$) of $r_n$ is identically $1$
(`parts/Chapter5.tex:593-595`). -/
theorem rMatrix_col_zero (n : ℕ) (A : ControlSeq n) :
    (rMatrix n A).col 0 = 1 := by
  ext j
  simp [Matrix.col]

/-- Column `i` of $r_n$ equals the cumulative elementwise product of `rStepCol (A k)` over all
steps `k < i` (`parts/Chapter5.tex:642-646`). -/
theorem rMatrix_col_eq_prod_rStepCol (n : ℕ) (A : ControlSeq n) (i : Fin (2 ^ (n - 1))) :
    (rMatrix n A).col i =
      ∏ k ∈ Finset.univ.filter (· < i), rStepCol (A k) := by
  ext j
  simp only [Matrix.col, transpose_apply, rMatrix_apply, chiSeq_apply, Finset.prod_apply,
    rStepCol_apply]
  rw [Finset.prod_pow_eq_pow_sum]

/-- Neighboring column matrices of $r_n$ are related by the Hadamard product (`⊙`) with the
column-step vector `rStepCol (A i)` (`parts/Chapter5.tex:605-621`). -/
theorem rMatrix_col_succ_eq_hadamard {n i : ℕ} (A : ControlSeq n)
    (hi : i + 1 < 2 ^ (n - 1)) :
    Matrix.of (fun j (_ : Unit) ↦ rMatrix n A j ⟨i + 1, hi⟩) =
      Matrix.of (fun j (_ : Unit) ↦ rMatrix n A j ⟨i, Nat.lt_of_succ_lt hi⟩) ⊙
        Matrix.of (fun j (_ : Unit) ↦ rStepCol (A ⟨i, Nat.lt_of_succ_lt hi⟩) j) := by
  let i₀ : Fin (2 ^ (n - 1)) := ⟨i, Nat.lt_of_succ_lt hi⟩
  let i₁ : Fin (2 ^ (n - 1)) := ⟨i + 1, hi⟩
  have hfilter : Finset.univ.filter (· < i₁) =
      insert i₀ (Finset.univ.filter (· < i₀)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff, i₀, i₁]
    omega
  have hnotmem : i₀ ∉ Finset.univ.filter (· < i₀) := by simp
  ext j _
  have hcol1 := congr_fun (rMatrix_col_eq_prod_rStepCol n A i₁) j
  have hcol0 := congr_fun (rMatrix_col_eq_prod_rStepCol n A i₀) j
  simp only [Matrix.col, transpose_apply] at hcol1 hcol0
  simp only [of_apply, hadamard_apply]
  rw [hcol1, hcol0, hfilter, Finset.prod_insert hnotmem, Pi.mul_apply, mul_comm]

/-! ### Explicit $r_2$ and $r_2^{\otimes m}$ (`eq:matrices`) -/

/-- Fundamental $2 \times 2$ sign matrix $r_2 = \begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$
(`eq:matrices`, `parts/Chapter5.tex:653, 701`), aliased to `Matrix.hadamardCore2`. -/
abbrev r2Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.hadamardCore2

theorem r2Matrix_def :
    r2Matrix = Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then -1 else 1 :=
  Matrix.hadamardCore2_def

theorem r2Matrix_apply (a b : Fin 2) :
    r2Matrix a b = if a = 1 ∧ b = 1 then -1 else 1 :=
  Matrix.hadamardCore2_apply a b

theorem r2Matrix_transpose : r2Matrixᵀ = r2Matrix :=
  Matrix.hadamardCore2_transpose

/-- Orthogonality relation $r_2^2 = 2 I_2$ (`parts/Chapter5.tex:671, 823`). -/
theorem r2Matrix_mul_self : r2Matrix * r2Matrix = (2 : ℝ) • 1 :=
  Matrix.hadamardCore2_mul_self

/-- Determinant $\det(r_2) = -2$ (`parts/Chapter5.tex:653, 678`). -/
theorem det_r2Matrix : r2Matrix.det = -2 :=
  Matrix.det_hadamardCore2

/-- Iterated $m$-qubit Kronecker power $r_2^{\otimes m} \in \mathbb{R}^{2^m \times 2^m}$
(`parts/Chapter5.tex:684, 706`), aliased to `Matrix.sylvesterHadamard`. -/
abbrev r2TensorPow (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  Matrix.sylvesterHadamard m

theorem r2TensorPow_def (m : ℕ) :
    r2TensorPow m = qubitTensor m (fun _ ↦ r2Matrix) :=
  Matrix.sylvesterHadamard_def m

/-- Base-level Kronecker power $r_2^{\otimes 0} = I_1$. -/
theorem r2TensorPow_zero : r2TensorPow 0 = 1 :=
  Matrix.sylvesterHadamard_zero

/-- Recursive Kronecker decomposition $r_2^{\otimes (m+1)} = r_2^{\otimes m} \otimes r_2$. -/
theorem r2TensorPow_succ (m : ℕ) :
    r2TensorPow (m + 1) = qubitKronecker (r2TensorPow m) r2Matrix :=
  Matrix.sylvesterHadamard_succ m

/-- Explicit Walsh–Hadamard entry formula $(r_2^{\otimes m})_{\rho, \tau} =
(-1)^{\sum_q \rho_q \tau_q}$ in big-endian bit coordinates (`parts/Chapter5.tex:716`). -/
theorem r2TensorPow_bitsEquiv_apply (m : ℕ) (ρ τ : Fin m → Fin 2) :
    r2TensorPow m (bitsEquiv m ρ) (bitsEquiv m τ) =
      (-1 : ℝ) ^ (∑ q : Fin m, (ρ q).1 * (τ q).1) :=
  Matrix.sylvesterHadamard_bitsEquiv_apply m ρ τ

/-- Symmetry $(r_2^{\otimes m})^{\mathsf{T}} = r_2^{\otimes m}$ (`parts/Chapter5.tex:823`). -/
theorem r2TensorPow_transpose (m : ℕ) : (r2TensorPow m)ᵀ = r2TensorPow m :=
  Matrix.sylvesterHadamard_transpose m

/-- Orthogonality relation $(r_2^{\otimes m})^2 = 2^m I_{2^m}$ (`parts/Chapter5.tex:823`). -/
theorem r2TensorPow_mul_self : ∀ m : ℕ, r2TensorPow m * r2TensorPow m = (2 ^ m : ℝ) • 1 :=
  Matrix.sylvesterHadamard_mul_self

/-- Absolute determinant identity $|\det(r_2^{\otimes k})| = |\det(r_2)|^{k \cdot 2^{k-1}}$ for
$k \ge 1$ (`parts/Chapter5.tex:684`). -/
theorem abs_det_r2TensorPow {k : ℕ} (hk : 1 ≤ k) :
    |(r2TensorPow k).det| = |r2Matrix.det| ^ (k * 2 ^ (k - 1)) :=
  Matrix.abs_det_sylvesterHadamard hk

/-! ### Column-selection identity, nonsingularity, and Gray-code bijectivity (`th:core`) -/

private theorem neg_one_pow_eq_pow_mod_two (s : ℕ) :
    (-1 : ℝ) ^ s = (-1 : ℝ) ^ (s % 2) := by
  conv_lhs => rw [← Nat.div_add_mod s 2]
  rw [pow_add, pow_mul]
  norm_num

/-- Universal column-selection identity: for any control sequence $A_{m+1}$, column `i` of
`rMatrix (m + 1) A` equals column `bitsEquiv m (prefixParity A i)` of `r2TensorPow m`
(`eq:general_from_core`, `parts/Chapter5.tex:712-719`). -/
theorem rMatrix_succ_eq_r2TensorPow_submatrix (m : ℕ) (A : ControlSeq (m + 1)) :
    rMatrix (m + 1) A =
      (r2TensorPow m).submatrix id (fun i ↦ bitsEquiv m (prefixParity A i)) := by
  ext j i
  obtain ⟨ρ, rfl⟩ := (bitsEquiv m).surjective j
  have hsymm : (bitsEquiv (m + 1 - 1)).symm (bitsEquiv m ρ) = ρ :=
    (bitsEquiv m).symm_apply_apply ρ
  simp only [rMatrix_apply, hsymm, chiSeq_apply, Matrix.submatrix_apply, id_eq,
    r2TensorPow_bitsEquiv_apply]
  let s : Finset (Fin (2 ^ m)) := Finset.univ.filter (· < i)
  have hfiber : (∑ k ∈ s, (ρ (A k)).1) =
      ∑ q : Fin m, (ρ q).1 * (∑ k ∈ s, if A k = q then 1 else 0) := by
    calc
      (∑ k ∈ s, (ρ (A k)).1)
          = ∑ k ∈ s, ∑ q : Fin m, (ρ q).1 * (if A k = q then 1 else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [mul_ite]
      _ = ∑ q : Fin m, (ρ q).1 * (∑ k ∈ s, if A k = q then 1 else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
  change (-1 : ℝ) ^ (∑ k ∈ s, (ρ (A k)).1) = _
  rw [hfiber, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [pow_mul', neg_one_pow_eq_pow_mod_two (∑ k ∈ s, if A k = q then 1 else 0), ← pow_mul']
  rfl

private theorem bijective_of_injective_prefixParity {m : ℕ} {A : ControlSeq (m + 1)}
    (hinj : Function.Injective (prefixParity A)) :
    Function.Bijective (prefixParity A) := by
  have hbij : Function.Bijective ((bitsEquiv m) ∘ prefixParity A) :=
    Finite.injective_iff_bijective.mp ((bitsEquiv m).injective.comp hinj)
  exact ⟨hinj, fun ρ ↦ let ⟨i, hi⟩ := hbij.2 (bitsEquiv m ρ); ⟨i, (bitsEquiv m).injective hi⟩⟩

/-- Permuting rows by `τ` and columns by `σ` preserves orthogonality up to $2^n$:
$M (2^{-n} M^{\mathsf{T}}) = I_{2^n}$ (`th:inverse`, `parts/Chapter5.tex:822-827`). -/
theorem r2TensorPow_submatrix_mul_transpose (n : ℕ) (τ σ : Equiv.Perm (Fin (2 ^ n))) :
    (r2TensorPow n).submatrix τ σ *
      ((1 / 2 ^ n : ℝ) • ((r2TensorPow n).submatrix τ σ)ᵀ) = 1 := by
  rw [Matrix.mul_smul, Matrix.sylvesterHadamard_submatrix_mul_transpose τ σ, smul_smul,
    one_div_mul_cancel (pow_ne_zero n two_ne_zero), one_smul]

/-- Left-inverse form $(2^{-n} M^{\mathsf{T}}) M = I_{2^n}$ for any row-and-column permutation
$M$ of `r2TensorPow n` (`th:inverse`, `parts/Chapter5.tex:822-827`). -/
theorem r2TensorPow_submatrix_transpose_mul (n : ℕ) (τ σ : Equiv.Perm (Fin (2 ^ n))) :
    ((1 / 2 ^ n : ℝ) • ((r2TensorPow n).submatrix τ σ)ᵀ) *
      (r2TensorPow n).submatrix τ σ = 1 := by
  rw [Matrix.smul_mul, Matrix.sylvesterHadamard_submatrix_transpose_mul τ σ, smul_smul,
    one_div_mul_cancel (pow_ne_zero n two_ne_zero), one_smul]

/-- Explicit inverse $M^{-1} = 2^{-n} M^{\mathsf{T}}$ for any row-and-column permutation $M$ of
`r2TensorPow n` (`th:inverse`, `parts/Chapter5.tex:822-827`). -/
theorem r2TensorPow_submatrix_inv (n : ℕ) (τ σ : Equiv.Perm (Fin (2 ^ n))) :
    ((r2TensorPow n).submatrix τ σ)⁻¹ =
      (1 / 2 ^ n : ℝ) • ((r2TensorPow n).submatrix τ σ)ᵀ :=
  Matrix.sylvesterHadamard_submatrix_inv τ σ

/-- `rMatrix (m + 1) A` is a column permutation of `r2TensorPow m` if and only if `prefixParity A`
is bijective (`th:core`, `parts/Chapter5.tex:703-721, 855`). -/
theorem exists_perm_rMatrix_iff_bijective (m : ℕ) (A : ControlSeq (m + 1)) :
    (∃ σ : Equiv.Perm (Fin (2 ^ m)),
      rMatrix (m + 1) A = (r2TensorPow m).submatrix id σ) ↔
      Function.Bijective (prefixParity A) := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine bijective_of_injective_prefixParity fun i₁ i₂ heq ↦ ?_
    apply σ.injective
    refine Matrix.sylvesterHadamard_col_injective m (funext fun j ↦ ?_)
    have h1 := congr_fun (congr_fun hσ j) i₁
    have h2 := congr_fun (congr_fun hσ j) i₂
    have hsub := rMatrix_succ_eq_r2TensorPow_submatrix m A
    have hs1 := congr_fun (congr_fun hsub j) i₁
    have hs2 := congr_fun (congr_fun hsub j) i₂
    simp only [Matrix.submatrix_apply, id_eq] at h1 h2 hs1 hs2
    change r2TensorPow m j (σ i₁) = r2TensorPow m j (σ i₂)
    rw [← h1, hs1, heq, ← hs2, h2]
  · intro hbij
    exact ⟨(Equiv.ofBijective (prefixParity A) hbij).trans (bitsEquiv m),
      rMatrix_succ_eq_r2TensorPow_submatrix m A⟩

/-- Nonsingularity characterization: `rMatrix (m + 1) A` has invertible determinant if and only if
`prefixParity A` is bijective (`parts/Chapter5.tex:855`). -/
theorem isUnit_det_rMatrix_iff_bijective (m : ℕ) (A : ControlSeq (m + 1)) :
    IsUnit (rMatrix (m + 1) A).det ↔ Function.Bijective (prefixParity A) := by
  rw [rMatrix_succ_eq_r2TensorPow_submatrix,
    Matrix.isUnit_det_sylvesterHadamard_colSubmatrix_iff]
  exact ⟨fun h ↦ bijective_of_injective_prefixParity (fun _ _ heq ↦ h.injective (congr_arg _ heq)),
    fun h ↦ (bitsEquiv m).bijective.comp h⟩

/-- Absolute determinant formula $|\det(r_{m+1})| = |\det(r_2)|^{m \cdot 2^{m-1}}$ for any
$m \ge 1$ and any control sequence $A_{m+1}$ with bijective `prefixParity`
(`parts/Chapter5.tex:678`). -/
theorem abs_det_rMatrix_of_bijective {m : ℕ} (hm : 1 ≤ m) {A : ControlSeq (m + 1)}
    (hbij : Function.Bijective (prefixParity A)) :
    |(rMatrix (m + 1) A).det| = |r2Matrix.det| ^ (m * 2 ^ (m - 1)) := by
  obtain ⟨σ, hσ⟩ := (exists_perm_rMatrix_iff_bijective m A).mpr hbij
  have hdet : (rMatrix (m + 1) A).det = Equiv.Perm.sign σ * (r2TensorPow m).det := by
    calc
      (rMatrix (m + 1) A).det = (rMatrix (m + 1) A)ᵀ.det := (Matrix.det_transpose _).symm
      _ = ((r2TensorPow m).submatrix σ id).det := by
        rw [hσ, Matrix.transpose_submatrix, r2TensorPow_transpose]
      _ = Equiv.Perm.sign σ * (r2TensorPow m).det := Matrix.det_permute σ (r2TensorPow m)
  have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [hdet, abs_mul, hsign, one_mul, abs_det_r2TensorPow hm]

private theorem sum_filter_lt_eq_take_count {α : Type*} [DecidableEq α] {N : ℕ}
    (f : Fin N → α) (q : α) :
    ∀ {r : ℕ}, r ≤ N →
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < r), if f k = q then 1 else 0) =
        ((List.ofFn f).take r).count q
  | 0, _ => by simp
  | r + 1, hr => by
    let rFin : Fin N := ⟨r, hr⟩
    have hfilter : Finset.univ.filter (fun k : Fin N ↦ k.1 < r + 1) =
        insert rFin (Finset.univ.filter (fun k : Fin N ↦ k.1 < r)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, rFin]
      omega
    have hnotmem : rFin ∉ Finset.univ.filter (fun k : Fin N ↦ k.1 < r) := by simp [rFin]
    have hlen : r < (List.ofFn f).length := by simpa using hr
    rw [hfilter, Finset.sum_insert hnotmem, sum_filter_lt_eq_take_count f q (Nat.le_of_lt hr),
      List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.count_append,
      List.getElem_ofFn]
    by_cases hfq : f rFin = q <;> simp [hfq, rFin, add_comm]

private theorem count_zero_map_succ {m : ℕ} (L : List (Fin m)) :
    (L.map Fin.succ).count (0 : Fin (m + 1)) = 0 :=
  List.count_eq_zero.mpr (by simp [Fin.succ_ne_zero])

private def pbtTakeParity (m : ℕ) (idx : ℕ) (q : Fin m) : Fin 2 :=
  ⟨((pbtHalfList m).take idx).count q % 2, Nat.mod_lt _ (by decide)⟩

private theorem pbtTakeParity_add_two_lt (d : ℕ) {idx : ℕ} (hidx : idx < 2 ^ (d + 1)) :
    pbtTakeParity (d + 2) idx 0 = 0 ∧
      ∀ k : Fin (d + 1), pbtTakeParity (d + 2) idx k.succ = pbtTakeParity (d + 1) idx k := by
  let L : List (Fin (d + 2)) := (pbtHalfList (d + 1)).map Fin.succ
  have hLlen : L.length = 2 ^ (d + 1) - 1 := by simp [L]
  have hle1 : idx ≤ (L ++ [0]).length := by
    simp only [List.length_append, hLlen, List.length_singleton]; omega
  have htake : (pbtHalfList (d + 2)).take idx = ((pbtHalfList (d + 1)).take idx).map Fin.succ := by
    rw [pbtHalfList_add_two]
    change ((L ++ [0]) ++ L).take idx = _
    rw [List.take_append_of_le_length hle1, List.take_append_of_le_length (by omega), List.map_take]
  refine ⟨Fin.ext ?_, fun k ↦ Fin.ext ?_⟩
  · simp only [pbtTakeParity, htake, count_zero_map_succ, Nat.zero_mod, Fin.val_zero]
  · simp only [pbtTakeParity, htake, List.count_map_of_injective _ Fin.succ (Fin.succ_injective _)]

private theorem pbtTakeParity_add_two_ge (d : ℕ) {idx : ℕ} (hge : 2 ^ (d + 1) ≤ idx) :
    pbtTakeParity (d + 2) idx 0 = 1 ∧
      ∀ k : Fin (d + 1), (pbtTakeParity (d + 2) idx k.succ).1 =
        ((pbtHalfList (d + 1)).count k +
          ((pbtHalfList (d + 1)).take (idx - 2 ^ (d + 1))).count k) % 2 := by
  let L : List (Fin (d + 2)) := (pbtHalfList (d + 1)).map Fin.succ
  let r : ℕ := idx - 2 ^ (d + 1)
  have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hL0len : (L ++ [0]).length = 2 ^ (d + 1) := by simp [L]; omega
  have htake : (pbtHalfList (d + 2)).take idx =
      (L ++ [0]) ++ ((pbtHalfList (d + 1)).take r).map Fin.succ := by
    rw [pbtHalfList_add_two]
    change ((L ++ [0]) ++ L).take idx = _
    rw [show idx = (L ++ [0]).length + r by omega, List.take_append,
      List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.map_take]
  refine ⟨Fin.ext ?_, fun k ↦ ?_⟩
  · have h00 : ([0] : List (Fin (d + 2))).count 0 = 1 := by simp
    simp only [pbtTakeParity, htake, List.count_append, L, count_zero_map_succ, h00]; rfl
  · have h0k : ([0] : List (Fin (d + 2))).count k.succ = 0 :=
      List.count_eq_zero.mpr (by simp [Fin.succ_ne_zero])
    simp only [pbtTakeParity, htake, List.count_append, L, r, h0k, add_zero,
      List.count_map_of_injective _ Fin.succ (Fin.succ_injective _)]

private theorem pbtTakeParity_injective :
    ∀ {m : ℕ}, 1 ≤ m → Function.Injective (fun i : Fin (2 ^ m) ↦ pbtTakeParity m i.1)
  | 0, hm => by omega
  | 1, _ => fun i₁ i₂ h ↦ by
    have h0 := congr_fun h 0
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [pbtTakeParity]
  | d + 2, _ => fun i₁ i₂ h ↦ by
    dsimp only at h
    have ih := pbtTakeParity_injective (m := d + 1) (Nat.succ_le_succ (Nat.zero_le d))
    have hpow2 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
    by_cases h1 : i₁.1 < 2 ^ (d + 1) <;> by_cases h2 : i₂.1 < 2 ^ (d + 1)
    · have hp1 := (pbtTakeParity_add_two_lt d h1).2
      have hp2 := (pbtTakeParity_add_two_lt d h2).2
      have hprev : pbtTakeParity (d + 1) i₁.1 = pbtTakeParity (d + 1) i₂.1 :=
        funext fun k ↦ by rw [← hp1 k, ← hp2 k, h]
      exact Fin.ext (congr_arg (Fin.val (n := 2 ^ (d + 1)))
        (ih (a₁ := ⟨i₁.1, h1⟩) (a₂ := ⟨i₂.1, h2⟩) hprev))
    · have h0 := congr_fun h 0
      rw [(pbtTakeParity_add_two_lt d h1).1,
        (pbtTakeParity_add_two_ge d (Nat.le_of_not_lt h2)).1] at h0
      exact absurd h0 (by decide)
    · have h0 := congr_fun h 0
      rw [(pbtTakeParity_add_two_ge d (Nat.le_of_not_lt h1)).1,
        (pbtTakeParity_add_two_lt d h2).1] at h0
      exact absurd h0 (by decide)
    · have hp1 := (pbtTakeParity_add_two_ge d (Nat.le_of_not_lt h1)).2
      have hp2 := (pbtTakeParity_add_two_ge d (Nat.le_of_not_lt h2)).2
      let r₁ : Fin (2 ^ (d + 1)) := ⟨i₁.1 - 2 ^ (d + 1), by omega⟩
      let r₂ : Fin (2 ^ (d + 1)) := ⟨i₂.1 - 2 ^ (d + 1), by omega⟩
      have hprev : pbtTakeParity (d + 1) r₁.1 = pbtTakeParity (d + 1) r₂.1 := by
        funext k; apply Fin.ext
        have hk := congr_arg Fin.val (congr_fun h k.succ)
        rw [hp1 k, hp2 k] at hk; simp only [pbtTakeParity, r₁, r₂] at hk ⊢; omega
      have hr : r₁.1 = r₂.1 := congr_arg (Fin.val (n := 2 ^ (d + 1))) (ih hprev)
      exact Fin.ext (by dsimp [r₁, r₂] at hr; omega)

private theorem prefixParity_pbtSeq_eq_pbtTakeParity (m : ℕ) (hm : 1 ≤ m) :
    prefixParity (pbtSeq (m + 1) (by omega)) = fun i : Fin (2 ^ m) ↦ pbtTakeParity m i.1 := by
  ext i q
  have hi : i.1 < 2 ^ m := i.isLt
  have hsum := sum_filter_lt_eq_take_count (pbtSeq (m + 1) (by omega)) q (Nat.le_of_lt i.isLt)
  dsimp only [prefixParity, pbtTakeParity]
  change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (m + 1 - 1)) ↦ k.1 < i.1),
      if pbtSeq (m + 1) (by omega) k = q then 1 else 0) % 2 = _
  rw [hsum, ofFn_pbtSeq (m + 1) (by omega), pbtList_def, List.take_append_of_le_length]
  · rfl
  · rw [pbtHalfList_length]; change i.1 ≤ 2 ^ m - 1; omega

/-- For every $m \ge 1$, the prefix parities of the Perfect Binary Tree control sequence
`pbtSeq (m + 1)` visit all $2^m$ bit tuples in `Fin m → Fin 2` bijectively (`th:core`,
`fig:visual_proof`, `parts/Chapter5.tex:720-817`). -/
theorem prefixParity_pbtSeq_bijective (m : ℕ) (hm : 1 ≤ m) :
    Function.Bijective (prefixParity (pbtSeq (m + 1) (by omega))) := by
  refine bijective_of_injective_prefixParity ?_
  rw [prefixParity_pbtSeq_eq_pbtTakeParity m hm]
  exact pbtTakeParity_injective hm

/-- For every $n \ge 1$, the sign matrix $r_{n+1}$ of the Perfect Binary Tree control sequence
`pbtSeq (n + 1)` is obtained from $r_2^{\otimes n}$ by permuting columns (`th:core`,
`parts/Chapter5.tex:703-709`). -/
theorem exists_perm_rMatrix_pbtSeq (n : ℕ) (hn : 1 ≤ n) :
    ∃ σ : Equiv.Perm (Fin (2 ^ n)),
      rMatrix (n + 1) (pbtSeq (n + 1) (by omega)) = (r2TensorPow n).submatrix id σ :=
  (exists_perm_rMatrix_iff_bijective n _).mpr (prefixParity_pbtSeq_bijective n hn)

/-- Absolute determinant formula $|\det(r_n)| = |\det(r_2)|^{(n - 1) \cdot 2^{n - 2}}$ for the
Perfect Binary Tree control sequence `pbtSeq n` and every $n \ge 2$ (`parts/Chapter5.tex:678`). -/
theorem abs_det_rMatrix_pbtSeq {n : ℕ} (hn : 2 ≤ n) :
    |(rMatrix n (pbtSeq n hn)).det| = |r2Matrix.det| ^ ((n - 1) * 2 ^ (n - 2)) := by
  rcases n with _ | _ | k
  · omega
  · omega
  · exact abs_det_rMatrix_of_bijective (Nat.succ_le_succ (Nat.zero_le k))
      (prefixParity_pbtSeq_bijective (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))

/-! ### Explicit evaluation of $r_2, r_3, r_4$ on `pbtSeq` (`eq:matrices`) -/

private def pbtHalfListVal : (m : ℕ) → List (Fin m)
  | 0 => []
  | 1 => [0]
  | d + 2 =>
    (pbtHalfListVal (d + 1)).map Fin.succ ++ [0] ++ (pbtHalfListVal (d + 1)).map Fin.succ

private theorem pbtHalfList_eq_val : ∀ m : ℕ, pbtHalfList m = pbtHalfListVal m
  | 0 => pbtHalfList_zero
  | 1 => pbtHalfList_one
  | d + 2 => by rw [pbtHalfList_add_two, pbtHalfListVal, pbtHalfList_eq_val (d + 1)]

private def r2PowEntry : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | m + 1, j, c => r2PowEntry m (j / 2) (c / 2) * (if j % 2 = 1 ∧ c % 2 = 1 then -1 else 1)

private theorem r2TensorPow_apply_eq_entry :
    ∀ (m : ℕ) (j c : Fin (2 ^ m)), r2TensorPow m j c = (r2PowEntry m j.1 c.1 : ℝ)
  | 0, j, c => by
    have hj : j = 0 := Fin.ext (by omega)
    have hc : c = 0 := Fin.ext (by omega)
    subst hj hc; simp [r2TensorPow_zero, r2PowEntry]
  | m + 1, j, c => by
    rw [r2TensorPow_succ, qubitKronecker_apply, r2TensorPow_apply_eq_entry m]
    simp only [qubitSplitEquiv_symm_fst_val, r2PowEntry, Int.cast_mul]
    congr 1
    rw [← qubitSplitEquiv_symm_snd_val j, ← qubitSplitEquiv_symm_snd_val c]
    generalize ((qubitSplitEquiv m).symm j).2 = b₁
    generalize ((qubitSplitEquiv m).symm c).2 = b₂
    fin_cases b₁ <;> fin_cases b₂ <;> simp

private def pbtColIdx (m idx : ℕ) : ℕ :=
  ∑ q : Fin m, 2 ^ (m - 1 - q.1) * (((pbtHalfListVal m).take idx).count q % 2)

private theorem rMatrix_pbtSeq_entry {m : ℕ} (hm : 1 ≤ m) (j i : Fin (2 ^ m)) :
    rMatrix (m + 1) (pbtSeq (m + 1) (by omega)) j i = (r2PowEntry m j.1 (pbtColIdx m i.1) : ℝ) := by
  rw [rMatrix_succ_eq_r2TensorPow_submatrix]
  simp only [Matrix.submatrix_apply, id_eq]
  rw [r2TensorPow_apply_eq_entry]
  congr 2
  rw [bitsEquiv_val_eq_bitIndex, bitIndex_def, prefixParity_pbtSeq_eq_pbtTakeParity m hm]
  simp only [pbtTakeParity, pbtHalfList_eq_val, pbtColIdx]

private theorem rMatrix_pbtSeq_of_int {m : ℕ} (hm : 1 ≤
    m) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ)
    (hM : Matrix.of (fun j i : Fin (2 ^ m) ↦ r2PowEntry m j.1 (pbtColIdx m i.1)) = M) :
    rMatrix (m + 1) (pbtSeq (m + 1) (by omega)) = M.map Int.cast := by
  ext j i
  rw [rMatrix_pbtSeq_entry hm j i, Matrix.map_apply, ← hM, Matrix.of_apply]

/-- Explicit $2 \times 2$ sign matrix $r_2$ for `pbtSeq 2` (`eq:matrices`,
`parts/Chapter5.tex:653`). -/
theorem rMatrix_two_pbtSeq :
    rMatrix 2 (pbtSeq 2 (by decide)) = Matrix.of ![![1, 1], ![1, -1]] := by
  rw [rMatrix_pbtSeq_of_int (m := 1) (by decide) (Matrix.of ![![1, 1], ![1, -1]]) (by decide)]
  ext j i; fin_cases j <;> fin_cases i <;> simp

/-- Explicit $4 \times 4$ sign matrix $r_3$ for `pbtSeq 3` (`eq:matrices`,
`parts/Chapter5.tex:654`). -/
theorem rMatrix_three_pbtSeq :
    rMatrix 3 (pbtSeq 3 (by decide)) =
      Matrix.of ![![1, 1, 1, 1], ![1, -1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1]] := by
  rw [rMatrix_pbtSeq_of_int (m := 2) (by decide)
    (Matrix.of ![![1, 1, 1, 1], ![1, -1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1]]) (by decide)]
  ext j i; fin_cases j <;> fin_cases i <;> simp

/-- Explicit $8 \times 8$ sign matrix $r_4$ for `pbtSeq 4` (`eq:matrices`,
`parts/Chapter5.tex:655-663`). -/
theorem rMatrix_four_pbtSeq :
    rMatrix 4 (pbtSeq 4 (by decide)) =
      Matrix.of ![![1, 1, 1, 1, 1, 1, 1, 1],
                  ![1, -1, -1, 1, 1, -1, -1, 1],
                  ![1, 1, -1, -1, -1, -1, 1, 1],
                  ![1, -1, 1, -1, -1, 1, -1, 1],
                  ![1, 1, 1, 1, -1, -1, -1, -1],
                  ![1, -1, -1, 1, -1, 1, 1, -1],
                  ![1, 1, -1, -1, 1, 1, -1, -1],
                  ![1, -1, 1, -1, 1, -1, 1, -1]] := by
  rw [rMatrix_pbtSeq_of_int (m := 3) (by decide)
    (Matrix.of ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, -1, -1, 1, 1, -1, -1, 1],
      ![1, 1, -1, -1, -1, -1, 1, 1], ![1, -1, 1, -1, -1, 1, -1, 1],
      ![1, 1, 1, 1, -1, -1, -1, -1], ![1, -1, -1, 1, -1, 1, 1, -1],
      ![1, 1, -1, -1, 1, 1, -1, -1], ![1, -1, 1, -1, 1, -1, 1, -1]]) (by decide)]
  ext j i; fin_cases j <;> fin_cases i <;> simp

/-! ### Inverse of $r_{n+1}$ (`th:inverse`, `eq:r_n_minus1`) -/

/-- Right-inverse identity $r_{n+1} (2^{-n} r_{n+1}^{\mathsf{T}}) = I_{2^n}$ for any control
sequence $A_{n+1}$ with bijective `prefixParity` (`th:inverse`, `parts/Chapter5.tex:820-832`). -/
theorem rMatrix_mul_transpose {n : ℕ} {A : ControlSeq (n + 1)}
    (hbij : Function.Bijective (prefixParity A)) :
    rMatrix (n + 1) A * ((1 / 2 ^ n : ℝ) • (rMatrix (n + 1) A)ᵀ) = 1 := by
  obtain ⟨σ, hσ⟩ := (exists_perm_rMatrix_iff_bijective n A).mpr hbij
  rw [hσ]; exact r2TensorPow_submatrix_mul_transpose n (Equiv.refl _) σ

/-- Left-inverse identity $(2^{-n} r_{n+1}^{\mathsf{T}}) r_{n+1} = I_{2^n}$ for any control
sequence $A_{n+1}$ with bijective `prefixParity` (`th:inverse`, `parts/Chapter5.tex:820-832`). -/
theorem rMatrix_transpose_mul {n : ℕ} {A : ControlSeq (n + 1)}
    (hbij : Function.Bijective (prefixParity A)) :
    ((1 / 2 ^ n : ℝ) • (rMatrix (n + 1) A)ᵀ) * rMatrix (n + 1) A = 1 := by
  obtain ⟨σ, hσ⟩ := (exists_perm_rMatrix_iff_bijective n A).mpr hbij
  rw [hσ]; exact r2TensorPow_submatrix_transpose_mul n (Equiv.refl _) σ

/-- Explicit inverse formula $r_{n+1}^{-1} = 2^{-n} r_{n+1}^{\mathsf{T}}$ for any control sequence
$A_{n+1}$ with bijective `prefixParity` (`th:inverse`, `eq:r_n_minus1`,
`parts/Chapter5.tex:671, 820`). -/
theorem rMatrix_inv_eq_transpose {n : ℕ} {A : ControlSeq (n + 1)}
    (hbij : Function.Bijective (prefixParity A)) :
    (rMatrix (n + 1) A)⁻¹ = (1 / 2 ^ n : ℝ) • (rMatrix (n + 1) A)ᵀ :=
  Matrix.inv_eq_right_inv (rMatrix_mul_transpose hbij)

/-- Explicit inverse formula $r_{n+1}^{-1} = 2^{-n} r_{n+1}^{\mathsf{T}}$ specialized to the
Perfect Binary Tree control sequence `pbtSeq (n + 1)` (`th:inverse`,
`parts/Chapter5.tex:820-832`). -/
theorem rMatrix_pbtSeq_inv_eq_transpose (n : ℕ) (hn : 1 ≤ n) :
    (rMatrix (n + 1) (pbtSeq (n + 1) (by omega)))⁻¹ =
      (1 / 2 ^ n : ℝ) • (rMatrix (n + 1) (pbtSeq (n + 1) (by omega)))ᵀ :=
  rMatrix_inv_eq_transpose (prefixParity_pbtSeq_bijective n hn)

/-! ### Core linear parameter equivalence $\mathcal{L}$ and recurrent decomposition step -/

/-- Linear equivalence $\beta \mapsto r_{m+1} \beta$ with explicit inverse
$\gamma \mapsto 2^{-m} r_{m+1}^{\mathsf{T}} \gamma$ for any control sequence $A_{m+1}$ with
bijective `prefixParity` (`parts/Chapter5.tex:546, 855-870`). -/
noncomputable def rLinearEquiv {m : ℕ} (A : ControlSeq (m + 1))
    (hbij : Function.Bijective (prefixParity A)) :
    (Fin (2 ^ m) → ℝ) ≃ₗ[ℝ] (Fin (2 ^ m) → ℝ) where
  toFun β := rMatrix (m + 1) A *ᵥ β
  map_add' β₁ β₂ := Matrix.mulVec_add _ β₁ β₂
  map_smul' c β := by simp [Matrix.mulVec_smul]
  invFun γ := (1 / 2 ^ m : ℝ) • ((rMatrix (m + 1) A)ᵀ *ᵥ γ)
  left_inv β := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← Matrix.smul_mul,
      rMatrix_transpose_mul hbij, Matrix.one_mulVec]
  right_inv γ := by
    dsimp only
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← Matrix.mul_smul,
      rMatrix_mul_transpose hbij, Matrix.one_mulVec]

@[simp]
theorem rLinearEquiv_apply {m : ℕ} (A : ControlSeq (m + 1))
    (hbij : Function.Bijective (prefixParity A)) (β : Fin (2 ^ m) → ℝ) :
    rLinearEquiv A hbij β = rMatrix (m + 1) A *ᵥ β := by rfl

@[simp]
theorem rLinearEquiv_symm_apply {m : ℕ} (A : ControlSeq (m + 1))
    (hbij : Function.Bijective (prefixParity A)) (γ : Fin (2 ^ m) → ℝ) :
    (rLinearEquiv A hbij).symm γ = (1 / 2 ^ m : ℝ) • ((rMatrix (m + 1) A)ᵀ *ᵥ γ) := by rfl

/-- Combined linear parameter equivalence
$\mathcal{L} : (\bar{\alpha}, \beta) \mapsto \bar{\alpha} \otimes [1, 1] +
(r_{m+1} \beta) \otimes [1, -1]$ between circuit parameters and diagonal phases of $D_{m+1}$
(`parts/Chapter5.tex:841-875`). -/
noncomputable def paramLinearEquiv {m : ℕ} (A : ControlSeq (m + 1))
    (hbij : Function.Bijective (prefixParity A)) :
    ((Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) ≃ₗ[ℝ] (Fin (2 ^ (m + 1)) → ℝ) :=
  ((LinearEquiv.refl ℝ (Fin (2 ^ m) → ℝ)).prodCongr (rLinearEquiv A hbij)).trans
    (halfSumDiffEquiv m)

@[simp]
theorem paramLinearEquiv_apply {m : ℕ} (A : ControlSeq (m + 1))
    (hbij : Function.Bijective (prefixParity A))
    (p : (Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) :
    paramLinearEquiv A hbij p = halfSumDiffEquiv m (p.1, rMatrix (m + 1) A *ᵥ p.2) := by rfl

@[simp]
theorem paramLinearEquiv_symm_apply {m : ℕ} (A : ControlSeq (m + 1))
    (hbij : Function.Bijective (prefixParity A)) (α : Fin (2 ^ (m + 1)) → ℝ) :
    (paramLinearEquiv A hbij).symm α =
      (((halfSumDiffEquiv m).symm α).1,
        (1 / 2 ^ m : ℝ) • ((rMatrix (m + 1) A)ᵀ *ᵥ ((halfSumDiffEquiv m).symm α).2)) := by rfl

/-- Forward recurrent decomposition identity $D_{m+1}(\mathcal{L}(\bar{\alpha}, \beta)) =
(D_m(\bar{\alpha}) \otimes I_2) \cdot U_{\mathrm{tail}}(A_{m+1}, \beta)$ for any even control
sequence with bijective `prefixParity` (`parts/Chapter5.tex:839-853`). -/
theorem diagUnitary_paramLinearEquiv_eq_recurrent {m : ℕ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) {A : ControlSeq (m + 1)} (hEven : IsEvenControlSeq A)
    (hbij : Function.Bijective (prefixParity A)) (αBar β : Fin (2 ^ m) → ℝ) :
    diagUnitary (m + 1) (paramLinearEquiv A hbij (αBar, β)) =
      qubitKronecker (diagUnitary m αBar) 1 * uTail (m + 1) X A β := by
  rw [uTail_succ_eq_blockDiagSU2_rMatrix hX hEven β,
    qubitKronecker_diagUnitary_mul_blockDiagSU2, paramLinearEquiv_apply]

/-- General recurrent decomposition step: for any gate $X$ satisfying `IsXMatrix X` and any
control sequence $A_{m+1}$ with `IsEvenControlSeq A` and `Function.Bijective (prefixParity A)`,
every diagonal unitary $D_{m+1}(\alpha)$ factors as $(D_m(\bar{\alpha}) \otimes I_2) \cdot
U_{\mathrm{tail}}(A_{m+1}, \beta)$ at $(\bar{\alpha}, \beta) = \mathcal{L}^{-1}(\alpha)$
(`th:reccurent`, `parts/Chapter5.tex:837-879`). -/
theorem diagUnitary_succ_eq_recurrent_of_valid {m : ℕ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) {A : ControlSeq (m + 1)} (hEven : IsEvenControlSeq A)
    (hbij : Function.Bijective (prefixParity A)) (α : Fin (2 ^ (m + 1)) → ℝ) :
    let p := (paramLinearEquiv A hbij).symm α
    diagUnitary (m + 1) α =
      qubitKronecker (diagUnitary m p.1) 1 * uTail (m + 1) X A p.2 := by
  intro p
  have hp : paramLinearEquiv A hbij (p.1, p.2) = α :=
    (paramLinearEquiv A hbij).apply_symm_apply α
  rw [← diagUnitary_paramLinearEquiv_eq_recurrent hX hEven hbij p.1 p.2, hp]

end Papers.arxiv_2510_11735
