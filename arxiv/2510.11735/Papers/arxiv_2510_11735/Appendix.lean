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

public import «Papers».arxiv_2510_11735.Defs
public import PaperLib.LinearAlgebra.Matrix.UnitaryBlockEmbedding
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Block-Unitary Embedding $\mathbf{U}(N) \hookrightarrow \mathbf{U}(2^n)$ and Binary Decomposition

This module formalizes the two compiled results in the Appendix of M. M. Fedin and A. A. Morozov,
*"Mathematical aspects of the decomposition of diagonal U(N) operators"*, `arXiv:2510.11735v1`,
reusing the general unitary block-diagonal embedding in
`PaperLib.LinearAlgebra.Matrix.UnitaryBlockEmbedding`:
1. The block-diagonal embedding $A_N \mapsto \mathrm{diag}(A_N, I_{2^n - N})$ of $\mathbf{U}(N)$
   into $\mathbf{U}(2^n)$ for $N < 2^n$, establishing that the nested matrices form a subgroup of
   $\mathbf{U}(2^n)$ isomorphic to $\mathbf{U}(N)$ and reducing diagonal $\mathbf{U}(N)$ matrices to
   padded $n$-qubit diagonal unitaries $D_n$.
2. The mutual decomposition equivalence between a big-endian binary index
   $j(\rho) = \sum_{i=1}^{n-1} 2^{n - 1 - i} \rho_i < 2^{n - 1}$ and its individual bits $\rho_i$,
   proved in both directions via telescoping remainders and suffix modulo sums.

## Main declarations

- `Papers.«arxiv-2510.11735».embedBlockEquiv`, `embedBlockMatrix`: block split and padding.
- `Papers.«arxiv-2510.11735».embedBlockMatrix_mem_unitaryGroup_iff`,
  `embedBlockMatrix_diagonal_exp`: unitarity characterization and diagonal-phase padding into $D_n$.
- `Papers.«arxiv-2510.11735».unitaryEmbedHom`, `unitarySubgroup`, `unitarySubgroupMulEquiv`:
  injective embedding $\mathbf{U}(N) \hookrightarrow \mathbf{U}(2^n)$ and subgroup isomorphism.
- `Papers.«arxiv-2510.11735».bitIndex_mod_two_pow_sub`, `sum_two_pow_mul_bit_extract`,
  `bitIndex_eq_iff_bit_extract`: big-endian binary index / bit-extraction equivalence.
- `Papers.«arxiv-2510.11735».literalPaperBitFormula`, `counterexample_printed_bit_formula`:
  literal evaluation and counterexample for the printed exponent $2^{n + 1 - i}$.

## Source correspondence

- `sec:suNtosu2n` (`parts/Appendix.tex:8-72`): `embedBlockEquiv`, `embedBlockMatrix`,
  `embedBlockMatrix_submatrix_castLE`, `embedBlockMatrix_conjTranspose_mul_self`,
  `embedBlockMatrix_mul`, `embedBlockMatrix_mem_unitaryGroup_iff`, `embedBlockMatrix_diagonal_exp`,
  `unitaryEmbedHom`, `unitaryEmbedHom_injective`, `unitaryEmbedHom_tail_nonempty`,
  `unitarySubgroup`, `diagUnitary_pad_mem_unitarySubgroup`, `unitarySubgroupMulEquiv`,
  `unitarySubgroupMulEquiv_submatrix_castLE`.
- `sec:j_to_rho` (`parts/Appendix.tex:74-100`, `parts/Chapter5.tex:575`): `bitIndex_lt_two_pow`,
  `bitIndex_mod_two_pow_sub`, `sum_two_pow_mul_bit_extract`, `bitIndex_eq_iff_bit_extract`,
  `bitIndex_sub_one_eq_iff_bit_extract`, `bitIndex_sub_one_eq_iff_oneBased`.

## Formalization notes

In `parts/Chapter5.tex:575` and `parts/Appendix.tex:79` (along with the intermediate display lines
in `parts/Appendix.tex:87-96`), the subtracted modulus in the bit-extraction formula is printed as
$j \bmod 2^{n + 1 - i}$ instead of $j \bmod 2^{n - 1 - i}$ (and the bound $j < 2^{n - 1}$ used in
`parts/Appendix.tex:88` is implicit in the displayed equivalence). Formalized literally as
`literalPaperBitFormula`, the printed expression disagrees with $\rho$ on $n = 3$, $\rho = (1, 0)$
(`counterexample_printed_bit_formula`); replacing $2^{n + 1 - i}$ by $2^{n - 1 - i}$ yields
the exact equivalence `bitIndex_sub_one_eq_iff_oneBased`.
-/

public section

namespace Papers.arxiv_2510_11735

open Matrix Complex
open scoped BigOperators

/-! ### Block-diagonal unitary embedding (`sec:suNtosu2n`) -/

/-- Block-index equivalence `Fin N ⊕ Fin (2 ^ n - N) ≃ Fin (2 ^ n)` splitting the first $N$
basis indices from the complementary $2^n - N$ tail indices when $N \le 2^n$. -/
def embedBlockEquiv (n N : ℕ) (hN : N ≤ 2 ^ n) : Fin N ⊕ Fin (2 ^ n - N) ≃ Fin (2 ^ n) :=
  Matrix.padBlockEquiv N (2 ^ n) hN
@[simp] theorem embedBlockEquiv_inl (n N : ℕ) (hN : N ≤ 2 ^ n) (i : Fin N) :
    embedBlockEquiv n N hN (Sum.inl i) = Fin.castLE hN i := Matrix.padBlockEquiv_inl N (2 ^ n) hN i
@[simp] theorem embedBlockEquiv_inr_val (n N : ℕ) (hN : N ≤ 2 ^ n) (k : Fin (2 ^ n - N)) :
    (embedBlockEquiv n N hN (Sum.inr k)).1 = N + k.1 := Matrix.padBlockEquiv_inr_val N (2 ^ n) hN k
@[simp] theorem embedBlockEquiv_symm_castLE (n N : ℕ) (hN : N ≤ 2 ^ n) (i : Fin N) :
    (embedBlockEquiv n N hN).symm (Fin.castLE hN i) = Sum.inl i :=
  Matrix.padBlockEquiv_symm_castLE N (2 ^ n) hN i

/-- Block-diagonal matrix embedding $A \mapsto \mathrm{diag}(A, I_{2^n - N})$ of an $N \times N$
complex matrix into `Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ` when $N \le 2^n$ (`sec:suNtosu2n`). -/
def embedBlockMatrix (n N : ℕ) (hN : N ≤ 2 ^ n) (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := Matrix.unitaryPadBlock N (2 ^ n) hN A
/-- The top-left $N \times N$ principal submatrix of `embedBlockMatrix n N hN A` recovers $A$
(`sec:suNtosu2n`). -/
@[simp] theorem embedBlockMatrix_submatrix_castLE (n N : ℕ) (hN : N ≤ 2 ^ n)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    (embedBlockMatrix n N hN A).submatrix (Fin.castLE hN) (Fin.castLE hN) = A :=
  Matrix.unitaryPadBlock_submatrix_castLE N (2 ^ n) hN A
@[simp] theorem embedBlockMatrix_apply_inr (n N : ℕ) (hN : N ≤ 2 ^ n)
    (A : Matrix (Fin N) (Fin N) ℂ) (k l : Fin (2 ^ n - N)) :
    embedBlockMatrix n N hN A
      (embedBlockEquiv n N hN (Sum.inr k)) (embedBlockEquiv n N hN (Sum.inr l)) =
      (1 : Matrix (Fin (2 ^ n - N)) (Fin (2 ^ n - N)) ℂ) k l := by
  rw [Matrix.one_apply]; exact Matrix.unitaryPadBlock_apply_inr N (2 ^ n) hN A k l
/-- Block-diagonal matrix embedding into `Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ` is injective. -/
theorem embedBlockMatrix_injective (n N : ℕ) (hN : N ≤ 2 ^ n) :
    Function.Injective (embedBlockMatrix n N hN) := Matrix.unitaryPadBlock_injective N (2 ^ n) hN
@[simp] theorem embedBlockMatrix_one (n N : ℕ) (hN : N ≤ 2 ^ n) :
    embedBlockMatrix n N hN 1 = 1 := Matrix.unitaryPadBlock_one N (2 ^ n) hN
/-- Block-diagonal embedding preserves matrix multiplication:
$\mathrm{diag}(A, I)\,\mathrm{diag}(B, I) = \mathrm{diag}(AB, I)$ (`sec:suNtosu2n`). -/
theorem embedBlockMatrix_mul (n N : ℕ) (hN : N ≤ 2 ^ n) (A B : Matrix (Fin N) (Fin N) ℂ) :
    embedBlockMatrix n N hN A * embedBlockMatrix n N hN B = embedBlockMatrix n N hN (A * B) :=
  Matrix.unitaryPadBlock_mul N (2 ^ n) hN A B
@[simp] theorem embedBlockMatrix_conjTranspose (n N : ℕ) (hN : N ≤ 2 ^ n)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    (embedBlockMatrix n N hN A)ᴴ = embedBlockMatrix n N hN Aᴴ :=
  Matrix.unitaryPadBlock_conjTranspose N (2 ^ n) hN A
/-- Conjugate-transpose Gram identity
`(embedBlockMatrix n N hN A)ᴴ * embedBlockMatrix n N hN A = embedBlockMatrix n N hN (Aᴴ * A)`
(`sec:suNtosu2n`). -/
theorem embedBlockMatrix_conjTranspose_mul_self (n N : ℕ) (hN : N ≤ 2 ^ n)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    (embedBlockMatrix n N hN A)ᴴ * embedBlockMatrix n N hN A =
      embedBlockMatrix n N hN (Aᴴ * A) :=
  Matrix.unitaryPadBlock_conjTranspose_mul_self N (2 ^ n) hN A
/-- An $N \times N$ complex matrix $A$ embeds to a unitary $2^n \times 2^n$ matrix if and only if
$A \in \mathbf{U}(N)$ (`sec:suNtosu2n`). -/
theorem embedBlockMatrix_mem_unitaryGroup_iff (n N : ℕ) (hN : N ≤ 2 ^ n)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    embedBlockMatrix n N hN A ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ↔
      A ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  Matrix.unitaryPadBlock_mem_unitaryGroup_iff N (2 ^ n) hN A
/-- Embedding a diagonal unitary matrix $\mathrm{diag}(e^{i\alpha_1}, \dots, e^{i\alpha_N}) \in
\mathbf{U}(N)$ yields the $n$-qubit diagonal unitary operator $D_n$ padded by zero phases on
indices $\ge N$ (`sec:suNtosu2n`). -/
theorem embedBlockMatrix_diagonal_exp (n N : ℕ) (hN : N ≤ 2 ^ n) (α : Fin N → ℝ) :
    embedBlockMatrix n N hN (Matrix.diagonal (fun j ↦ Complex.exp (Complex.I * (α j : ℂ)))) =
      diagUnitary n (fun p ↦ if hp : p.1 < N then α ⟨p.1, hp⟩ else 0) := by
  rw [diagUnitary_def]; exact Matrix.unitaryPadBlock_diagonal_exp N (2 ^ n) hN α

private lemma diagonal_exp_mem_unitaryGroup (N : ℕ) (α : Fin N → ℝ) :
    Matrix.diagonal (fun j ↦ Complex.exp (Complex.I * (α j : ℂ))) ∈
      Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Pi.star_apply, ← Complex.exp_conj, ← Complex.exp_add]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Group homomorphism $\mathbf{U}(N) \to \mathbf{U}(2^n)$ sending $A_N \in \mathbf{U}(N)$ to the
block-diagonal unitary matrix $\mathrm{diag}(A_N, I_{2^n - N}) \in \mathbf{U}(2^n)$ when
$N < 2^n$ (`sec:suNtosu2n`). -/
def unitaryEmbedHom (n N : ℕ) (hN : N < 2 ^ n) :
    Matrix.unitaryGroup (Fin N) ℂ →* Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
  Matrix.unitaryEmbedHom N (2 ^ n) hN.le
@[simp] theorem unitaryEmbedHom_val (n N : ℕ) (hN : N < 2 ^ n)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (unitaryEmbedHom n N hN U).1 = embedBlockMatrix n N hN.le U.1 :=
  Matrix.unitaryEmbedHom_val N (2 ^ n) hN.le U
/-- The block-diagonal unitary group homomorphism $\mathbf{U}(N) \to \mathbf{U}(2^n)$ is injective
(`sec:suNtosu2n`). -/
theorem unitaryEmbedHom_injective (n N : ℕ) (hN : N < 2 ^ n) :
    Function.Injective (unitaryEmbedHom n N hN) := Matrix.unitaryEmbedHom_injective N (2 ^ n) hN.le
/-- When $N < 2^n$, the complementary identity block has positive size $0 < 2^n - N$ and contains
a tail basis index on which every embedded unitary acts with diagonal entry $1$
(`sec:suNtosu2n`). -/
theorem unitaryEmbedHom_tail_nonempty (n N : ℕ) (hN : N < 2 ^ n) :
    0 < 2 ^ n - N ∧
      ∃ k : Fin (2 ^ n - N), ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
        (unitaryEmbedHom n N hN U).1
          (embedBlockEquiv n N hN.le (Sum.inr k))
          (embedBlockEquiv n N hN.le (Sum.inr k)) = 1 :=
  ⟨Nat.sub_pos_of_lt hN, ⟨0, Nat.sub_pos_of_lt hN⟩, fun U ↦ by simp⟩

/-- Subgroup of $\mathbf{U}(2^n)$ consisting of all nested block-diagonal unitary matrices
$\mathrm{diag}(A_N, I_{2^n - N})$ with $A_N \in \mathbf{U}(N)$ when $N < 2^n$ (`sec:suNtosu2n`). -/
def unitarySubgroup (n N : ℕ) (hN : N < 2 ^ n) :
    Subgroup (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) := Matrix.nestedUnitarySubgroup N (2 ^ n) hN.le
@[simp] theorem mem_unitarySubgroup_iff (n N : ℕ) (hN : N < 2 ^ n)
    (V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    V ∈ unitarySubgroup n N hN ↔
      ∃ U : Matrix.unitaryGroup (Fin N) ℂ, V.1 = embedBlockMatrix n N hN.le U.1 := by
  rw [unitarySubgroup, Matrix.mem_nestedUnitarySubgroup_iff]
  exact ⟨fun ⟨U, hU⟩ ↦ ⟨U, hU ▸ Matrix.unitaryEmbedHom_val N (2 ^ n) hN.le U⟩,
    fun ⟨U, hU⟩ ↦ ⟨U, Subtype.ext ((Matrix.unitaryEmbedHom_val N (2 ^ n) hN.le U).trans hU.symm)⟩⟩
/-- Every zero-padded $n$-qubit diagonal unitary `diagUnitary n ...` obtained from $N < 2^n$ real
phases lies in `unitarySubgroup n N hN` (`sec:suNtosu2n`). -/
theorem diagUnitary_pad_mem_unitarySubgroup (n N : ℕ) (hN : N < 2 ^ n) (α : Fin N → ℝ) :
    (⟨diagUnitary n (fun p ↦ if hp : p.1 < N then α ⟨p.1, hp⟩ else 0),
      diagUnitary_mem_unitaryGroup n _⟩ : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) ∈
      unitarySubgroup n N hN := by
  rw [mem_unitarySubgroup_iff]
  exact ⟨⟨Matrix.diagonal (fun j ↦ Complex.exp (Complex.I * (α j : ℂ))),
    diagonal_exp_mem_unitaryGroup N α⟩, (embedBlockMatrix_diagonal_exp n N hN.le α).symm⟩

/-- For $N < 2^n$, the block-diagonal embedding $A_N \mapsto \mathrm{diag}(A_N, I_{2^n - N})$
defines a group isomorphism between $\mathbf{U}(N)$ and the nested subgroup
`unitarySubgroup n N hN` of $\mathbf{U}(2^n)$ (`sec:suNtosu2n`). -/
def unitarySubgroupMulEquiv (n N : ℕ) (hN : N < 2 ^ n) :
    Matrix.unitaryGroup (Fin N) ℂ ≃* unitarySubgroup n N hN :=
  Matrix.unitarySubgroupMulEquiv N (2 ^ n) hN.le
@[simp] theorem unitarySubgroupMulEquiv_coe_val (n N : ℕ) (hN : N < 2 ^ n)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (unitarySubgroupMulEquiv n N hN U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ).1 =
      embedBlockMatrix n N hN.le U.1 :=
  Matrix.unitarySubgroupMulEquiv_coe_val N (2 ^ n) hN.le U
/-- Every unitary matrix $U \in \mathbf{U}(N)$ is recovered as the top-left $N \times N$ principal
submatrix of its image in $\mathbf{U}(2^n)$ under `unitarySubgroupMulEquiv` (`sec:suNtosu2n`). -/
theorem unitarySubgroupMulEquiv_submatrix_castLE (n N : ℕ) (hN : N < 2 ^ n)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (unitarySubgroupMulEquiv n N hN U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ).1.submatrix
      (Fin.castLE hN.le) (Fin.castLE hN.le) = U.1 :=
  Matrix.unitarySubgroupMulEquiv_submatrix_castLE N (2 ^ n) hN.le U

/-! ### Mutual binary decomposition and printed bit-extraction formula (`sec:j_to_rho`) -/

/-- Every big-endian bit tuple $\rho : \mathrm{Fin}\, m \to \mathrm{Fin}\, 2$ has integer index
$\mathrm{bitIndex}\, m\, \rho < 2^m$. -/
theorem bitIndex_lt_two_pow (m : ℕ) (ρ : Fin m → Fin 2) : bitIndex m ρ < 2 ^ m := by
  rw [← bitsEquiv_val_eq_bitIndex]; exact (bitsEquiv m ρ).2

/-- Suffix remainder identity for big-endian binary indices: for $k \le m$, reducing
`bitIndex m ρ` modulo $2^{m - k}$ retains the suffix sum over bit positions $i \ge k$
(`sec:j_to_rho`). -/
theorem bitIndex_mod_two_pow_sub (m : ℕ) (ρ : Fin m → Fin 2) (k : ℕ) (hk : k ≤ m) :
    bitIndex m ρ % 2 ^ (m - k) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ i.1), 2 ^ (m - 1 - i.1) * (ρ i).1 := by
  have hsplit :
      bitIndex m ρ =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ i.1), 2 ^ (m - 1 - i.1) * (ρ i).1) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ k ≤ i.1), 2 ^ (m - 1 - i.1) * (ρ i).1 := by
    rw [bitIndex_def]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ k ≤ i.1) _).symm
  have hdvd :
      2 ^ (m - k) ∣
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ k ≤ i.1), 2 ^ (m - 1 - i.1) * (ρ i).1 := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _
  let ρ' : Fin (m - k) → Fin 2 := fun t ↦ ρ ⟨k + t.1, by omega⟩
  have hbij :
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ i.1), 2 ^ (m - 1 - i.1) * (ρ i).1 =
        bitIndex (m - k) ρ' := by
    rw [bitIndex_def]; symm
    refine Finset.sum_nbij (fun t : Fin (m - k) ↦ (⟨k + t.1, by omega⟩ : Fin m))
      (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ ?_) (fun i hi ↦ ?_) (fun t _ ↦ ?_)
    · ext; have hval := congr_arg Fin.val h; dsimp at hval; omega
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1 - k, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext (by dsimp; omega)⟩
    · have hexp : m - k - 1 - t.1 = m - 1 - (k + t.1) := by omega
      rw [hexp]
  have hlt :
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ i.1), 2 ^ (m - 1 - i.1) * (ρ i).1 <
        2 ^ (m - k) := hbij ▸ bitIndex_lt_two_pow (m - k) ρ'
  rcases hdvd with ⟨q, hq⟩
  rw [hsplit, hq, mul_comm (2 ^ (m - k)) q, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private lemma mod_two_pow_le_succ (j d : ℕ) : j % 2 ^ d ≤ j % 2 ^ (d + 1) := by
  have hmod : (j % 2 ^ (d + 1)) % 2 ^ d = j % 2 ^ d := Nat.mod_mod_of_dvd j ⟨2, by ring⟩
  rw [← hmod]; exact Nat.mod_le _ _

private lemma two_pow_mul_div_sub_mod (j d : ℕ) :
    2 ^ d * ((j % 2 ^ (d + 1) - j % 2 ^ d) / 2 ^ d) = j % 2 ^ (d + 1) - j % 2 ^ d := by
  have hmod : (j % 2 ^ (d + 1)) % 2 ^ d = j % 2 ^ d := Nat.mod_mod_of_dvd j ⟨2, by ring⟩
  have hdiv := Nat.div_add_mod (j % 2 ^ (d + 1)) (2 ^ d)
  have hsub : j % 2 ^ (d + 1) - j % 2 ^ d = 2 ^ d * (j % 2 ^ (d + 1) / 2 ^ d) := by omega
  rw [hsub, Nat.mul_div_right _ (by positivity)]

private lemma sum_telescoping_sub :
    ∀ (m : ℕ) (f : ℕ → ℕ), f 0 = 0 → (∀ d, f d ≤ f (d + 1)) →
      ∑ i : Fin m, (f (m - i.1) - f (m - 1 - i.1)) = f m
  | 0, f, hf0, _ => by simp [hf0]
  | m + 1, f, hf0, hmono => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.val_succ]
    have htail :
        (∑ i : Fin m, (f (m + 1 - (i.1 + 1)) - f (m - (i.1 + 1)))) =
          ∑ i : Fin m, (f (m - i.1) - f (m - 1 - i.1)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show m + 1 - (i.1 + 1) = m - i.1 by omega,
          show m - (i.1 + 1) = m - 1 - i.1 by omega]
    rw [htail, sum_telescoping_sub m f hf0 hmono, Nat.sub_add_cancel (hmono m)]

/-- Telescoping binary reconstruction identity: summing
$2^{m - 1 - i} \cdot \bigl((j \bmod 2^{m - i} - j \bmod 2^{m - 1 - i}) / 2^{m - 1 - i}\bigr)$
over `i : Fin m` yields `j % 2 ^ m` (`sec:j_to_rho`). -/
theorem sum_two_pow_mul_bit_extract (m j : ℕ) :
    ∑ i : Fin m,
        2 ^ (m - 1 - i.1) * ((j % 2 ^ (m - i.1) - j % 2 ^ (m - 1 - i.1)) / 2 ^ (m - 1 - i.1)) =
      j % 2 ^ m := by
  have hcongr :
      (∑ i : Fin m,
          2 ^ (m - 1 - i.1) * ((j % 2 ^ (m - i.1) - j % 2 ^ (m - 1 - i.1)) / 2 ^ (m - 1 - i.1))) =
        ∑ i : Fin m, (j % 2 ^ (m - i.1) - j % 2 ^ (m - 1 - i.1)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show m - i.1 = m - 1 - i.1 + 1 by omega, two_pow_mul_div_sub_mod]
  rw [hcongr]
  exact sum_telescoping_sub m (fun d ↦ j % 2 ^ d) (Nat.mod_one j) (mod_two_pow_le_succ j)

/-- Bit-extraction formula for `bitIndex`: each bit $\rho_i$ of $\rho : \mathrm{Fin}\, m \to
\mathrm{Fin}\, 2$ equals
$\bigl(\mathrm{bitIndex}\, m\, \rho \bmod 2^{m - i} -
\mathrm{bitIndex}\, m\, \rho \bmod 2^{m - 1 - i}\bigr) / 2^{m - 1 - i}$ (`sec:j_to_rho`). -/
theorem bitIndex_bit_extract (m : ℕ) (ρ : Fin m → Fin 2) (i : Fin m) :
    (ρ i).1 =
      (bitIndex m ρ % 2 ^ (m - i.1) - bitIndex m ρ % 2 ^ (m - 1 - i.1)) / 2 ^ (m - 1 - i.1) := by
  have h1 := bitIndex_mod_two_pow_sub m ρ i.1 (by omega)
  have h2 := bitIndex_mod_two_pow_sub m ρ (i.1 + 1) (by omega)
  rw [show m - (i.1 + 1) = m - 1 - i.1 by omega] at h2
  have hset :
      Finset.univ.filter (fun t : Fin m ↦ i.1 ≤ t.1) =
        insert i (Finset.univ.filter (fun t : Fin m ↦ i.1 + 1 ≤ t.1)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [h1, h2, hset, Finset.sum_insert (by simp), Nat.add_sub_cancel_right,
    Nat.mul_div_right _ (by positivity)]

/-- Repaired mutual decomposition equivalence between a big-endian binary index $j < 2^m$ and its
bit tuple $\rho : \mathrm{Fin}\, m \to \mathrm{Fin}\, 2$:
$j = \sum_{i=0}^{m-1} 2^{m - 1 - i} \rho_i$ if and only if
$\rho_i = (j \bmod 2^{m - i} - j \bmod 2^{m - 1 - i}) / 2^{m - 1 - i}$ for all $i$
(`sec:j_to_rho`). -/
theorem bitIndex_eq_iff_bit_extract {m : ℕ} {j : ℕ} (hj : j < 2 ^ m) (ρ : Fin m → Fin 2) :
    j = bitIndex m ρ ↔
      ∀ i : Fin m,
        (ρ i).1 = (j % 2 ^ (m - i.1) - j % 2 ^ (m - 1 - i.1)) / 2 ^ (m - 1 - i.1) := by
  refine ⟨fun h i ↦ h ▸ bitIndex_bit_extract m ρ i, fun hρ ↦ ?_⟩
  rw [bitIndex_def]
  have hsum :
      (∑ i : Fin m, 2 ^ (m - 1 - i.1) * (ρ i).1) =
        ∑ i : Fin m,
          2 ^ (m - 1 - i.1) *
            ((j % 2 ^ (m - i.1) - j % 2 ^ (m - 1 - i.1)) / 2 ^ (m - 1 - i.1)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hρ i]
  rw [hsum, sum_two_pow_mul_bit_extract, Nat.mod_eq_of_lt hj]

/-- Explicit bit-extraction formula for the inverse big-endian equivalence `(bitsEquiv m).symm`. -/
theorem bitsEquiv_symm_apply_val {m : ℕ} (p : Fin (2 ^ m)) (i : Fin m) :
    ((bitsEquiv m).symm p i).1 =
      (p.1 % 2 ^ (m - i.1) - p.1 % 2 ^ (m - 1 - i.1)) / 2 ^ (m - 1 - i.1) := by
  have hp : p.1 = bitIndex m ((bitsEquiv m).symm p) := by
    rw [← bitsEquiv_val_eq_bitIndex, Equiv.apply_symm_apply]
  exact (bitIndex_eq_iff_bit_extract p.2 ((bitsEquiv m).symm p)).mp hp i

/-- Multi-qubit specialization of `bitIndex_eq_iff_bit_extract` on $m = n - 1$ control bits
(`sec:j_to_rho`): for $j < 2^{n - 1}$ and $\rho : \mathrm{Fin}\, (n - 1) \to \mathrm{Fin}\, 2$,
$j = \mathrm{bitIndex}\, (n - 1)\, \rho$ holds if and only if
$\rho_i = (j \bmod 2^{n - 1 - i} - j \bmod 2^{n - 2 - i}) / 2^{n - 2 - i}$ for all $i$. -/
theorem bitIndex_sub_one_eq_iff_bit_extract {n j : ℕ} (hj : j < 2 ^ (n - 1))
    (ρ : Fin (n - 1) → Fin 2) :
    j = bitIndex (n - 1) ρ ↔
      ∀ i : Fin (n - 1),
        (ρ i).1 =
          (j % 2 ^ (n - 1 - i.1) - j % 2 ^ (n - 2 - i.1)) / 2 ^ (n - 2 - i.1) := by
  rw [bitIndex_eq_iff_bit_extract hj ρ]
  exact forall_congr' fun i ↦ by rw [show n - 1 - 1 - i.1 = n - 2 - i.1 by omega]

/-- Repaired 1-based form of the mutual decomposition equivalence on $n$ qubits (`sec:j_to_rho`):
writing $k = i.1 + 1 \in \{1, \dots, n - 1\}$ for the 1-based bit index of `i : Fin (n - 1)`,
$j = \mathrm{bitIndex}\, (n - 1)\, \rho$ holds for $j < 2^{n - 1}$ if and only if
$\rho_i = (j \bmod 2^{n - (i + 1)} - j \bmod 2^{n - 1 - (i + 1)}) / 2^{n - 1 - (i + 1)}$. -/
theorem bitIndex_sub_one_eq_iff_oneBased {n j : ℕ} (hj : j < 2 ^ (n - 1))
    (ρ : Fin (n - 1) → Fin 2) :
    j = bitIndex (n - 1) ρ ↔
      ∀ i : Fin (n - 1),
        (ρ i).1 =
          (j % 2 ^ (n - (i.1 + 1)) - j % 2 ^ (n - 1 - (i.1 + 1))) /
            2 ^ (n - 1 - (i.1 + 1)) := by
  rw [bitIndex_sub_one_eq_iff_bit_extract hj ρ]
  exact forall_congr' fun i ↦ by
    rw [show n - 1 - i.1 = n - (i.1 + 1) by omega,
      show n - 2 - i.1 = n - 1 - (i.1 + 1) by omega]

/-- Literal rational evaluation of the printed right-hand side
$\bigl((j \bmod 2^{n - i}) - (j \bmod 2^{n + 1 - i})\bigr) / 2^{n - 1 - i}$ for 1-based bit index
$i \in \{1, \dots, n - 1\}$ (`sec:j_to_rho`). -/
def literalPaperBitFormula (n i j : ℕ) : ℚ :=
  (((j % 2 ^ (n - i) : ℕ) : ℚ) - ((j % 2 ^ (n + 1 - i) : ℕ) : ℚ)) / (2 ^ (n - 1 - i) : ℚ)

/-- Counterexample on $n = 3$ qubits with $\rho = (1, 0) : \mathrm{Fin}\, 2 \to \mathrm{Fin}\, 2$
and $j(\rho) = 2 < 2^2$: the unedited formula `literalPaperBitFormula` with exponent
$2^{n + 1 - i}$ evaluates to $0 \ne \rho_1$ at 1-based index $i = 1$ and to $-2 \ne \rho_2$ at
1-based index $i = 2$ (`sec:j_to_rho`). -/
theorem counterexample_printed_bit_formula :
    let ρ : Fin 2 → Fin 2 := ![1, 0]
    bitIndex 2 ρ = 2 ∧
      bitIndex 2 ρ < 2 ^ (3 - 1) ∧
      literalPaperBitFormula 3 1 (bitIndex 2 ρ) = 0 ∧
      literalPaperBitFormula 3 1 (bitIndex 2 ρ) ≠ ((ρ 0).1 : ℚ) ∧
      literalPaperBitFormula 3 2 (bitIndex 2 ρ) = -2 ∧
      literalPaperBitFormula 3 2 (bitIndex 2 ρ) ≠ ((ρ 1).1 : ℚ) := by
  dsimp only
  have hidx : bitIndex 2 (![1, 0] : Fin 2 → Fin 2) = 2 := by
    rw [bitIndex_def, Fin.sum_univ_two]; rfl
  rw [hidx]
  refine ⟨rfl, by norm_num, ?_, ?_, ?_, ?_⟩ <;> norm_num [literalPaperBitFormula]

end Papers.arxiv_2510_11735
