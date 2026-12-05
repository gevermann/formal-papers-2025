module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04921.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Permutations, Linear Additions, and Hadamard Anti-Transpose Conjugation

This module formalizes Sections 2.2–2.4 (Definitions 2 and 3, the combining identity Eq. `fig:R+L`,
and the `M ⊕ M⁻¹` / `M⁻¹ ⊕ M` gadgets Eq. `fig:M-M`) and the Appendix A anti-transpose lemma
(`H^{⊗ n} B M⁻¹ B H^{⊗ n} = antiTranspose M`) of `arXiv:2510.04921`.

## Main definitions

* `Papers.arxiv_2510_04921.applyBinMat`, `linearPermUnitary`:
  Definition 2 — linear permutation unitary `|x⟩ ↦ |Mx⟩` for `M ∈ GL(n, 𝔽₂)`.
* `Papers.arxiv_2510_04921.fromBlocksFin`, `blockDiagGL`, `swapBlocksGL`:
  `2n × 2n` block matrix operations in `GL(2n, 𝔽₂)`.
* `Papers.arxiv_2510_04921.matrixWeight`, `lowerAddGL`, `upperAddGL`,
  `lowerAddLayer`, `upperAddLayer`:
  Definition 3 (`eq:M-XOR`) — linear additions and single-layer CNOT realizations.
* `Papers.arxiv_2510_04921.hadamardAllLayer`, `hadamardAllUnitary`, `revGL`,
  `antiTranspose`, `antiTransposeGL`:
  all-qubit Hadamard layer, qubit reversal `B`, and matrix anti-transpose.

## Main results

* `Papers.arxiv_2510_04921.matrix_lowerAddLayer`, `matrix_upperAddLayer`:
  each linear addition `|x⟩|y⟩ ↦ |x⟩|y + Mx⟩` is realized by one commuting CNOT layer of size
  `matrixWeight M`.
* `Papers.arxiv_2510_04921.blockDiag_mul_inv_eq_add_layers`,
  `blockDiag_inv_mul_eq_add_layers`: Eq. `fig:M-M` (a) and (b).
* `Papers.arxiv_2510_04921.hadamardAll_conj_rev_inv_rev`:
  Appendix A Lemma — `H^{⊗ n} B M⁻¹ B H^{⊗ n}` equals the anti-transpose of `M`.
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Definition 2: Linear permutations -/

/-- Apply a binary `n × n` matrix `M` to an `n`-bit string `x` in mod-2 arithmetic. -/
def applyBinMat {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    Fin n → Bool :=
  (vecToZMod2 n).symm (M *ᵥ vecToZMod2 n x)

theorem applyBinMat_one {n : ℕ} (x : Fin n → Bool) :
    applyBinMat (1 : Matrix (Fin n) (Fin n) (ZMod 2)) x = x := by
  simp [applyBinMat]

theorem applyBinMat_mul {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    applyBinMat (M₁ * M₂) x = applyBinMat M₁ (applyBinMat M₂ x) := by
  simp [applyBinMat, Matrix.mulVec_mulVec]

/-- An invertible binary matrix `M ∈ GL(n, 𝔽₂)` defines a permutation of `{0,1}^n`. -/
def linearPermEquiv {n : ℕ} (M : GL (Fin n) (ZMod 2)) : Equiv.Perm (Fin n → Bool) where
  toFun := applyBinMat M.val
  invFun := applyBinMat M.inv
  left_inv x := by rw [← applyBinMat_mul, M.inv_val, applyBinMat_one]
  right_inv x := by rw [← applyBinMat_mul, M.val_inv, applyBinMat_one]

/-- Definition 2: the linear permutation unitary `|x⟩ ↦ |Mx⟩` on `n` qubits for `M ∈ GL(n, 𝔽₂)`. -/
noncomputable def linearPermUnitary {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    unitaryGroup (Fin n → Bool) ℂ :=
  Gate.ofPerm (linearPermEquiv M)

theorem linearPermUnitary_apply {n : ℕ} (M : GL (Fin n) (ZMod 2)) (y x : Fin n → Bool) :
    (linearPermUnitary M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = applyBinMat M.val x then 1 else 0 :=
  Gate.ofPerm_apply (linearPermEquiv M) y x

theorem linearPermUnitary_eval_ket {n : ℕ} (M : GL (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    unitaryEquiv (linearPermUnitary M) (ket x) = ket (applyBinMat M.val x) := by
  ext y
  simp [unitaryEquiv_apply, mulVec, dotProduct, linearPermUnitary_apply, ket_apply]

theorem linearPermUnitary_one (n : ℕ) :
    linearPermUnitary (1 : GL (Fin n) (ZMod 2)) = 1 := by
  apply Subtype.ext
  ext y x
  simp [linearPermUnitary_apply, applyBinMat_one, Matrix.one_apply]

theorem linearPermUnitary_mul {n : ℕ} (M₁ M₂ : GL (Fin n) (ZMod 2)) :
    linearPermUnitary (M₁ * M₂) = linearPermUnitary M₁ * linearPermUnitary M₂ := by
  apply Subtype.ext
  ext y x
  simp only [linearPermUnitary_apply, Submonoid.coe_mul, Matrix.mul_apply, Units.val_mul,
    applyBinMat_mul]
  rw [Finset.sum_eq_single (applyBinMat M₂.val x)]
  · simp
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem linearPermUnitary_inv {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    linearPermUnitary M⁻¹ = (linearPermUnitary M)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (by rw [← linearPermUnitary_mul, inv_mul_cancel,
    linearPermUnitary_one])).symm

theorem linearPermUnitary_injective (n : ℕ) :
    Function.Injective (linearPermUnitary (n := n)) := by
  intro M₁ M₂ h
  apply Units.ext
  ext i j
  let ej : Fin n → Bool := fun k => decide (k = j)
  have hket := congrArg (fun U => unitaryEquiv U (ket ej)) h
  rw [linearPermUnitary_eval_ket, linearPermUnitary_eval_ket] at hket
  have heq : applyBinMat M₁.val ej = applyBinMat M₂.val ej := by
    by_contra hne
    have h0 := congrArg (fun v : Qubits n => v.ofLp (applyBinMat M₁.val ej)) hket
    simp [ket_apply, hne] at h0
  have hv := congrFun (congrArg (vecToZMod2 n) heq) i
  have hcol : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2),
      (vecToZMod2 n (applyBinMat M ej)) i = M i j := by
    intro M
    rw [applyBinMat, Equiv.apply_symm_apply]
    simp only [mulVec, dotProduct, vecToZMod2_apply, ej]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hcol M₁.val, hcol M₂.val] at hv
  exact hv

/-- Reindexing a `(Fin n ⊕ Fin n)` matrix onto `Fin (n + n)` via `finSumFinEquiv`. -/
def fromBlocksFin {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2) :=
  (Matrix.fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem fromBlocksFin_mul {n : ℕ}
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    fromBlocksFin A₁ B₁ C₁ D₁ * fromBlocksFin A₂ B₂ C₂ D₂ =
      fromBlocksFin (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  simp only [fromBlocksFin, submatrix_mul_equiv, fromBlocks_multiply]

theorem fromBlocksFin_one (n : ℕ) :
    fromBlocksFin (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 0 0 1 = 1 := by
  simp [fromBlocksFin, fromBlocks_one]

/-- Direct sum `A ⊕ B = diag(A, B)` in `GL(2n, 𝔽₂)`. -/
def blockDiagGL {n : ℕ} (A B : GL (Fin n) (ZMod 2)) : GL (Fin (n + n)) (ZMod 2) where
  val := fromBlocksFin A.val 0 0 B.val
  inv := fromBlocksFin A.inv 0 0 B.inv
  val_inv := by
    rw [fromBlocksFin_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, A.val_inv, B.val_inv,
      fromBlocksFin_one]
  inv_val := by
    rw [fromBlocksFin_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, A.inv_val, B.inv_val,
      fromBlocksFin_one]

theorem blockDiagGL_mul {n : ℕ} (A₁ B₁ A₂ B₂ : GL (Fin n) (ZMod 2)) :
    blockDiagGL A₁ B₁ * blockDiagGL A₂ B₂ = blockDiagGL (A₁ * A₂) (B₁ * B₂) := by
  apply Units.ext
  change fromBlocksFin A₁.val 0 0 B₁.val * fromBlocksFin A₂.val 0 0 B₂.val = _
  rw [fromBlocksFin_mul]
  simp [blockDiagGL]

theorem blockDiagGL_one (n : ℕ) :
    blockDiagGL (1 : GL (Fin n) (ZMod 2)) 1 = 1 := by
  apply Units.ext
  exact fromBlocksFin_one n

/-- Swapping two `n`-qubit registers as `[[0, I], [I, 0]] ∈ GL(2n, 𝔽₂)`. -/
def swapBlocksGL (n : ℕ) : GL (Fin (n + n)) (ZMod 2) where
  val := fromBlocksFin 0 1 1 0
  inv := fromBlocksFin 0 1 1 0
  val_inv := by rw [fromBlocksFin_mul]; simp [fromBlocksFin_one]
  inv_val := by rw [fromBlocksFin_mul]; simp [fromBlocksFin_one]

theorem swapBlocksGL_mul_self (n : ℕ) : swapBlocksGL n * swapBlocksGL n = 1 := by
  apply Units.ext
  change fromBlocksFin 0 1 1 0 * fromBlocksFin 0 1 1 0 = 1
  rw [fromBlocksFin_mul]
  simp [fromBlocksFin_one]

/-! ### Definition 3: Linear additions and single-layer CNOT realization -/

/-- The weight of a binary matrix `M`: the number of nonzero (`= 1`) entries. -/
def matrixWeight {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  (Finset.univ.filter (fun p : Fin m × Fin n => M p.1 p.2 = 1)).card

theorem matrixWeight_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    matrixWeight (A + B) ≤ matrixWeight A + matrixWeight B := by
  unfold matrixWeight
  calc (Finset.univ.filter (fun p : Fin m × Fin n => (A + B) p.1 p.2 = 1)).card
      ≤ ((Finset.univ.filter (fun p : Fin m × Fin n => A p.1 p.2 = 1)) ∪
          (Finset.univ.filter (fun p : Fin m × Fin n => B p.1 p.2 = 1))).card := by
        apply Finset.card_le_card
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        have hsum : A p.1 p.2 + B p.1 p.2 = 1 := hp.2
        rcases eq_or_ne (A p.1 p.2) 1 with hA | hA
        · exact Or.inl ⟨Finset.mem_univ _, hA⟩
        · refine Or.inr ⟨Finset.mem_univ _, ?_⟩
          have hA0 : A p.1 p.2 = 0 := by
            rcases zmod2_eq_zero_or_one (A p.1 p.2) with h0 | h1
            · exact h0
            · exact absurd h1 hA
          rw [hA0, zero_add] at hsum
          exact hsum
    _ ≤ _ := Finset.card_union_le _ _

theorem matrixWeight_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    matrixWeight Mᵀ = matrixWeight M := by
  unfold matrixWeight
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hq.2⟩

/-- Definition 3 (`eq:M-XOR`): the lower block linear addition `[[I, 0], [M, I]] ∈ GL(2n, 𝔽₂)`
corresponding to `|x⟩|y⟩ ↦ |x⟩|y + Mx⟩`. -/
def lowerAddGL {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : GL (Fin (n + n)) (ZMod 2) where
  val := fromBlocksFin 1 0 M 1
  inv := fromBlocksFin 1 0 M 1
  val_inv := by
    rw [fromBlocksFin_mul]
    have hMM : M + M = 0 := by ext i j; simp [CharTwo.add_self_eq_zero]
    simp [hMM, fromBlocksFin_one]
  inv_val := by
    rw [fromBlocksFin_mul]
    have hMM : M + M = 0 := by ext i j; simp [CharTwo.add_self_eq_zero]
    simp [hMM, fromBlocksFin_one]

/-- The upper block linear addition `[[I, M], [0, I]] ∈ GL(2n, 𝔽₂)`
corresponding to `|x⟩|y⟩ ↦ |x + My⟩|y⟩`. -/
def upperAddGL {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : GL (Fin (n + n)) (ZMod 2) where
  val := fromBlocksFin 1 M 0 1
  inv := fromBlocksFin 1 M 0 1
  val_inv := by
    rw [fromBlocksFin_mul]
    have hMM : M + M = 0 := by ext i j; simp [CharTwo.add_self_eq_zero]
    simp [hMM, fromBlocksFin_one]
  inv_val := by
    rw [fromBlocksFin_mul]
    have hMM : M + M = 0 := by ext i j; simp [CharTwo.add_self_eq_zero]
    simp [hMM, fromBlocksFin_one]

/-- Eq. `fig:R+L`: combining two aligned lower linear additions yields `A + B`. -/
theorem lowerAddGL_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    lowerAddGL B * lowerAddGL A = lowerAddGL (A + B) := by
  apply Units.ext
  change fromBlocksFin 1 0 B 1 * fromBlocksFin 1 0 A 1 = fromBlocksFin 1 0 (A + B) 1
  rw [fromBlocksFin_mul]
  simp [add_comm]

/-- Combining two aligned upper linear additions yields `A + B`. -/
theorem upperAddGL_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    upperAddGL B * upperAddGL A = upperAddGL (A + B) := by
  apply Units.ext
  change fromBlocksFin 1 B 0 1 * fromBlocksFin 1 A 0 1 = fromBlocksFin 1 (A + B) 0 1
  rw [fromBlocksFin_mul]
  simp [add_comm]

/-- Eq. `fig:M-M` (a): `SWAP · Add_{1→2}(M) · Add_{2→1}(M⁻¹) · Add_{1→2}(M) = M ⊕ M⁻¹`. -/
theorem blockDiag_mul_inv_eq_add_layers {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    swapBlocksGL n * lowerAddGL M.val * upperAddGL M.inv * lowerAddGL M.val =
      blockDiagGL M M⁻¹ := by
  apply Units.ext
  change (fromBlocksFin 0 1 1 0 * fromBlocksFin 1 0 M.val 1) *
    fromBlocksFin 1 M.inv 0 1 * fromBlocksFin 1 0 M.val 1 = fromBlocksFin M.val 0 0 M.inv
  simp only [fromBlocksFin_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    zero_add, add_zero, M.val_inv, M.inv_val]
  have h2 : (1 : Matrix (Fin n) (Fin n) (ZMod 2)) + 1 = 0 := by
    ext i j; simp [CharTwo.add_self_eq_zero]
  simp [h2]

/-- Eq. `fig:M-M` (b): `Add_{1→2}(M) · Add_{2→1}(M⁻¹) · Add_{1→2}(M) · SWAP = M⁻¹ ⊕ M`. -/
theorem blockDiag_inv_mul_eq_add_layers {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    lowerAddGL M.val * upperAddGL M.inv * lowerAddGL M.val * swapBlocksGL n =
      blockDiagGL M⁻¹ M := by
  apply Units.ext
  change fromBlocksFin 1 0 M.val 1 * fromBlocksFin 1 M.inv 0 1 *
    fromBlocksFin 1 0 M.val 1 * fromBlocksFin 0 1 1 0 = fromBlocksFin M.inv 0 0 M.val
  simp only [fromBlocksFin_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul,
    zero_add, add_zero, M.val_inv, M.inv_val]
  have h2 : (1 : Matrix (Fin n) (Fin n) (ZMod 2)) + 1 = 0 := by
    ext i j; simp [CharTwo.add_self_eq_zero]
  simp [h2]

/-- Top-bottom flipped `M ⊕ M⁻¹` identity starting with `upperAddGL`. -/
theorem blockDiag_mul_inv_eq_upper_layers {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    swapBlocksGL n * upperAddGL M.inv * lowerAddGL M.val * upperAddGL M.inv =
      blockDiagGL M M⁻¹ := by
  apply Units.ext
  change (fromBlocksFin 0 1 1 0 * fromBlocksFin 1 M.inv 0 1) *
    fromBlocksFin 1 0 M.val 1 * fromBlocksFin 1 M.inv 0 1 = fromBlocksFin M.val 0 0 M.inv
  simp only [fromBlocksFin_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    zero_add, add_zero, M.val_inv, M.inv_val]
  have h2 : (1 : Matrix (Fin n) (Fin n) (ZMod 2)) + 1 = 0 := by
    ext i j; simp [CharTwo.add_self_eq_zero]
  simp [h2]

/-- Top-bottom flipped `M⁻¹ ⊕ M` identity starting with `SWAP` and `upperAddGL`. -/
theorem blockDiag_inv_mul_eq_upper_layers {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    upperAddGL M.inv * lowerAddGL M.val * upperAddGL M.inv * swapBlocksGL n =
      blockDiagGL M⁻¹ M := by
  apply Units.ext
  change fromBlocksFin 1 M.inv 0 1 * fromBlocksFin 1 0 M.val 1 *
    fromBlocksFin 1 M.inv 0 1 * fromBlocksFin 0 1 1 0 = fromBlocksFin M.inv 0 0 M.val
  simp only [fromBlocksFin_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul,
    zero_add, add_zero, M.val_inv, M.inv_val]
  have h2 : (1 : Matrix (Fin n) (Fin n) (ZMod 2)) + 1 = 0 := by
    ext i j; simp [CharTwo.add_self_eq_zero]
  simp [h2]

/-- Ordered list of nonzero coordinates `(i, j)` of a binary matrix `M`. -/
def nonzeroCoords {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    List (Fin m × Fin n) :=
  ((List.finRange m).flatMap fun i => (List.finRange n).map fun j => (i, j)).filter
    fun p => decide (M p.1 p.2 = 1)

theorem nodup_nonzeroCoords {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (nonzeroCoords M).Nodup := by
  apply List.Nodup.filter
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_finRange n).map (fun j₁ j₂ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange m).imp_of_mem ?_
  intro i₁ i₂ _ _ hne p hp₁ hp₂
  simp only [List.mem_map] at hp₁ hp₂
  rcases hp₁ with ⟨_, _, rfl⟩
  rcases hp₂ with ⟨_, _, h⟩
  exact hne (Prod.mk.inj h).1.symm

theorem mem_nonzeroCoords {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (p : Fin m × Fin n) : p ∈ nonzeroCoords M ↔ M p.1 p.2 = 1 := by
  simp [nonzeroCoords, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange]

theorem length_nonzeroCoords {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (nonzeroCoords M).length = matrixWeight M := by
  rw [matrixWeight, ← List.toFinset_card_of_nodup (nodup_nonzeroCoords M)]
  congr 1
  ext p
  simp [mem_nonzeroCoords]

private theorem addNat_ne_castAdd {n : ℕ} (i j : Fin n) :
    Fin.castAdd n j ≠ Fin.natAdd n i := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- A single commuting CNOT layer implementing `lowerAddGL M` (`|x⟩|y⟩ ↦ |x⟩|y + Mx⟩`). -/
noncomputable def lowerAddLayer {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Circuit (n + n) :=
  (nonzeroCoords M).map fun p =>
    cnotPlaced (Fin.castAdd n p.2) (Fin.natAdd n p.1) (addNat_ne_castAdd p.1 p.2)

/-- A single commuting CNOT layer implementing `upperAddGL M` (`|x⟩|y⟩ ↦ |x + My⟩|y⟩`). -/
noncomputable def upperAddLayer {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Circuit (n + n) :=
  (nonzeroCoords M).map fun p =>
    cnotPlaced (Fin.natAdd n p.2) (Fin.castAdd n p.1) (addNat_ne_castAdd p.2 p.1).symm

theorem length_lowerAddLayer {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (lowerAddLayer M).length = matrixWeight M := by
  simp [lowerAddLayer, length_nonzeroCoords]

theorem length_upperAddLayer {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (upperAddLayer M).length = matrixWeight M := by
  simp [upperAddLayer, length_nonzeroCoords]

theorem isCommutingLayer_lowerAddLayer {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsCommutingLayer cnotGateSet (lowerAddLayer M) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨p, _, rfl⟩
    exact cnotPlaced_mem_cnotGateSet _ _ _
  · intro g₁ hg₁ g₂ hg₂
    rcases List.mem_map.mp hg₁ with ⟨p₁, _, rfl⟩
    rcases List.mem_map.mp hg₂ with ⟨p₂, _, rfl⟩
    exact cnotPlaced_commute_of_disjoint_ctrl_targ _ _
      (addNat_ne_castAdd p₂.1 p₁.2) (addNat_ne_castAdd p₁.1 p₂.2).symm

theorem isCommutingLayer_upperAddLayer {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsCommutingLayer cnotGateSet (upperAddLayer M) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨p, _, rfl⟩
    exact cnotPlaced_mem_cnotGateSet _ _ _
  · intro g₁ hg₁ g₂ hg₂
    rcases List.mem_map.mp hg₁ with ⟨p₁, _, rfl⟩
    rcases List.mem_map.mp hg₂ with ⟨p₂, _, rfl⟩
    exact cnotPlaced_commute_of_disjoint_ctrl_targ _ _
      (addNat_ne_castAdd p₁.2 p₂.1).symm (addNat_ne_castAdd p₂.2 p₁.1)

/-- Elementary single-entry binary matrix `E_{i, j}` with `1` at `(i, j)` and `0` elsewhere. -/
def unitMat {m n : ℕ} (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  fun r c => if r = i ∧ c = j then 1 else 0

private theorem transvection_mul_self {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (1 + unitMat t c) * (1 + unitMat t c) = 1 := by
  have hE2 : unitMat t c * unitMat t c = 0 := by
    ext i j
    simp only [Matrix.mul_apply, unitMat, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hkc : k = c
    · subst hkc; simp [hct]
    · simp [hkc]
  have h2E : unitMat t c + unitMat t c = 0 := by
    ext i j; simp [CharTwo.add_self_eq_zero]
  rw [mul_add, add_mul, add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, add_assoc,
    ← add_assoc (unitMat t c), h2E, zero_add, hE2, add_zero]

/-- Elementary transvection `I + E_{t, c}` in `GL(n, 𝔽₂)` for `c ≠ t`. -/
def transvectionGL {n : ℕ} (c t : Fin n) (hct : c ≠ t) : GL (Fin n) (ZMod 2) where
  val := 1 + unitMat t c
  inv := 1 + unitMat t c
  val_inv := transvection_mul_self c t hct
  inv_val := transvection_mul_self c t hct

theorem cnotPlaced_eq_linearPerm_transvection {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (cnotPlaced c t hct).matrix = linearPermUnitary (transvectionGL c t hct) := by
  apply Subtype.ext
  ext y x
  rw [cnotPlaced_matrix_apply, linearPermUnitary_apply]
  congr 1
  have hfun : Function.update x t (x t ^^ x c) =
      applyBinMat (transvectionGL c t hct).val x := by
    funext i
    apply boolToZMod2.injective
    simp only [applyBinMat, transvectionGL, vecToZMod2_symm_apply, boolToZMod2.apply_symm_apply,
      Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, vecToZMod2_apply]
    have hsb : (unitMat t c *ᵥ vecToZMod2 n x) i =
        if i = t then boolToZMod2 (x c) else 0 := by
      simp only [mulVec, dotProduct, unitMat, vecToZMod2_apply]
      rw [Finset.sum_eq_single c]
      · by_cases hit : i = t <;> simp [hit]
      · intro k _ hkc; simp [hkc]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    rw [hsb]
    by_cases hit : i = t
    · subst hit; simp [boolToZMod2_xor]
    · simp [hit]
  rw [hfun]

private theorem castAdd_ne_addNat {n : ℕ} (a b : Fin n) :
    Fin.castAdd n a ≠ b.addNat n := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_addNat] at this
  omega

private theorem addNat_ne_castAdd' {n : ℕ} (a b : Fin n) :
    a.addNat n ≠ Fin.castAdd n b :=
  (castAdd_ne_addNat b a).symm

private theorem fromBlocksFin_unitMat_lower {n : ℕ} (i j : Fin n) :
    fromBlocksFin 1 0 (unitMat i j) 1 =
      1 + unitMat (Fin.natAdd n i) (Fin.castAdd n j) := by
  ext r c
  simp only [fromBlocksFin, submatrix_apply, Matrix.add_apply, Matrix.one_apply, unitMat]
  cases hr : finSumFinEquiv.symm r with
  | inl r' =>
    have hr_eq : r = Fin.castAdd n r' := by
      rw [← finSumFinEquiv_apply_left, ← hr, Equiv.apply_symm_apply]
    cases hc : finSumFinEquiv.symm c with
    | inl c' =>
      have hc_eq : c = Fin.castAdd n c' := by
        rw [← finSumFinEquiv_apply_left, ← hc, Equiv.apply_symm_apply]
      rw [hr_eq, hc_eq]
      simp [Matrix.one_apply, castAdd_ne_addNat]
    | inr c' =>
      have hc_eq : c = Fin.natAdd n c' := by
        rw [← finSumFinEquiv_apply_right, ← hc, Equiv.apply_symm_apply]
      rw [hr_eq, hc_eq]
      simp [castAdd_ne_addNat]
  | inr r' =>
    have hr_eq : r = Fin.natAdd n r' := by
      rw [← finSumFinEquiv_apply_right, ← hr, Equiv.apply_symm_apply]
    cases hc : finSumFinEquiv.symm c with
    | inl c' =>
      have hc_eq : c = Fin.castAdd n c' := by
        rw [← finSumFinEquiv_apply_left, ← hc, Equiv.apply_symm_apply]
      rw [hr_eq, hc_eq]
      simp [addNat_ne_castAdd', unitMat]
    | inr c' =>
      have hc_eq : c = Fin.natAdd n c' := by
        rw [← finSumFinEquiv_apply_right, ← hc, Equiv.apply_symm_apply]
      rw [hr_eq, hc_eq]
      simp [Matrix.one_apply, addNat_ne_castAdd']

private theorem fromBlocksFin_unitMat_upper {n : ℕ} (i j : Fin n) :
    fromBlocksFin 1 (unitMat i j) 0 1 =
      1 + unitMat (Fin.castAdd n i) (Fin.natAdd n j) := by
  ext r c
  simp only [fromBlocksFin, submatrix_apply, Matrix.add_apply, Matrix.one_apply, unitMat]
  cases hr : finSumFinEquiv.symm r with
  | inl r' =>
    have hr_eq : r = Fin.castAdd n r' := by
      rw [← finSumFinEquiv_apply_left, ← hr, Equiv.apply_symm_apply]
    cases hc : finSumFinEquiv.symm c with
    | inl c' =>
      have hc_eq : c = Fin.castAdd n c' := by
        rw [← finSumFinEquiv_apply_left, ← hc, Equiv.apply_symm_apply]
      rw [hr_eq, hc_eq]
      simp [Matrix.one_apply, castAdd_ne_addNat]
    | inr c' =>
      have hc_eq : c = Fin.natAdd n c' := by
        rw [← finSumFinEquiv_apply_right, ← hc, Equiv.apply_symm_apply]
      rw [hr_eq, hc_eq]
      simp [castAdd_ne_addNat, unitMat]
  | inr r' =>
    have hr_eq : r = Fin.natAdd n r' := by
      rw [← finSumFinEquiv_apply_right, ← hr, Equiv.apply_symm_apply]
    cases hc : finSumFinEquiv.symm c with
    | inl c' =>
      have hc_eq : c = Fin.castAdd n c' := by
        rw [← finSumFinEquiv_apply_left, ← hc, Equiv.apply_symm_apply]
      rw [hr_eq, hc_eq]
      simp [addNat_ne_castAdd']
    | inr c' =>
      have hc_eq : c = Fin.natAdd n c' := by
        rw [← finSumFinEquiv_apply_right, ← hc, Equiv.apply_symm_apply]
      rw [hr_eq, hc_eq]
      simp [Matrix.one_apply, addNat_ne_castAdd']

private theorem list_sum_matrix_apply {α β R : Type*} [AddCommMonoid R]
    (L : List (Matrix α β R)) (i : α) (j : β) :
    L.sum i j = (L.map fun M => M i j).sum := by
  induction L with
  | nil => simp
  | cons M Ms ih => simp [ih]

private theorem sum_nonzeroCoords_unitMat {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ((nonzeroCoords M).map fun p => unitMat p.1 p.2).sum = M := by
  ext i j
  rw [list_sum_matrix_apply, List.map_map]
  dsimp only [Function.comp_def]
  have hsum : ((nonzeroCoords M).map fun p => unitMat p.1 p.2 i j).sum =
      ∑ p ∈ (nonzeroCoords M).toFinset, unitMat p.1 p.2 i j := by
    rw [List.sum_toFinset _ (nodup_nonzeroCoords M)]
  rw [hsum]
  by_cases hM : M i j = 1
  · rw [Finset.sum_eq_single (i, j)]
    · simp [unitMat, hM]
    · intro p _ hp
      have hne : ¬(i = p.1 ∧ j = p.2) := by
        rintro ⟨rfl, rfl⟩; exact hp rfl
      simp [unitMat, hne]
    · intro hmem
      exact absurd (List.mem_toFinset.mpr ((mem_nonzeroCoords M (i, j)).mpr hM)) hmem
  · have hM0 : M i j = 0 := by
      rcases zmod2_eq_zero_or_one (M i j) with h0 | h1
      · exact h0
      · exact absurd h1 hM
    rw [hM0]
    apply Finset.sum_eq_zero
    intro p hp
    have hp1 : M p.1 p.2 = 1 := (mem_nonzeroCoords M p).mp (List.mem_toFinset.mp hp)
    have hne : ¬(i = p.1 ∧ j = p.2) := by
      rintro ⟨rfl, rfl⟩; exact hM hp1
    simp [unitMat, hne]

/-- A single commuting CNOT layer `lowerAddLayer M` implements `lowerAddGL M`. -/
theorem matrix_lowerAddLayer {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (lowerAddLayer M).matrix = linearPermUnitary (lowerAddGL M) := by
  have haux : ∀ L : List (Fin n × Fin n),
      Circuit.matrix (L.map fun p =>
        cnotPlaced (Fin.castAdd n p.2) (Fin.natAdd n p.1) (addNat_ne_castAdd p.1 p.2)) =
      linearPermUnitary
        (lowerAddGL (L.map (fun p => unitMat p.1 p.2)).sum) := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, Circuit.matrix_nil, List.sum_nil]
      rw [← linearPermUnitary_one]
      congr 1
      apply Units.ext
      exact (fromBlocksFin_one n).symm
    | cons p ps ih =>
      simp only [List.map_cons, Circuit.matrix_cons, List.sum_cons, ih]
      rw [cnotPlaced_eq_linearPerm_transvection]
      have h1 : transvectionGL (Fin.castAdd n p.2) (Fin.natAdd n p.1)
          (addNat_ne_castAdd p.1 p.2) =
          lowerAddGL (unitMat p.1 p.2) := by
        apply Units.ext
        exact (fromBlocksFin_unitMat_lower p.1 p.2).symm
      rw [h1, ← linearPermUnitary_mul, lowerAddGL_mul]
  rw [lowerAddLayer, haux, sum_nonzeroCoords_unitMat]

/-- A single commuting CNOT layer `upperAddLayer M` implements `upperAddGL M`. -/
theorem matrix_upperAddLayer {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (upperAddLayer M).matrix = linearPermUnitary (upperAddGL M) := by
  have haux : ∀ L : List (Fin n × Fin n),
      Circuit.matrix (L.map fun p =>
        cnotPlaced (Fin.natAdd n p.2) (Fin.castAdd n p.1) (addNat_ne_castAdd p.2 p.1).symm) =
      linearPermUnitary
        (upperAddGL (L.map (fun p => unitMat p.1 p.2)).sum) := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, Circuit.matrix_nil, List.sum_nil]
      rw [← linearPermUnitary_one]
      congr 1
      apply Units.ext
      exact (fromBlocksFin_one n).symm
    | cons p ps ih =>
      simp only [List.map_cons, Circuit.matrix_cons, List.sum_cons, ih]
      rw [cnotPlaced_eq_linearPerm_transvection]
      have h1 : transvectionGL (Fin.natAdd n p.2) (Fin.castAdd n p.1)
          (addNat_ne_castAdd p.2 p.1).symm =
          upperAddGL (unitMat p.1 p.2) := by
        apply Units.ext
        exact (fromBlocksFin_unitMat_upper p.1 p.2).symm
      rw [h1, ← linearPermUnitary_mul, upperAddGL_mul]
  rw [upperAddLayer, haux, sum_nonzeroCoords_unitMat]

/-! ### Hadamard tensor layer, reversal matrix `B`, and Appendix A anti-transpose lemma -/

/-- A single commuting layer applying Hadamard `H` to every qubit in `Fin n`. -/
noncomputable def hadamardAllLayer (n : ℕ) : Circuit n :=
  (List.finRange n).map (placeOne Gate.hadamard)

/-- The `n`-qubit Hadamard tensor unitary `H^{⊗ n}`. -/
noncomputable def hadamardAllUnitary (n : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  (hadamardAllLayer n).matrix

theorem length_hadamardAllLayer (n : ℕ) : (hadamardAllLayer n).length = n := by
  simp [hadamardAllLayer]

theorem isCommutingLayer_hadamardAllLayer (n : ℕ) :
    IsCommutingLayer cliffordGateSet (hadamardAllLayer n) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨q, _, rfl⟩
    exact placeOne_mem_cliffordGateSet hadamard_mem_singleQubitCliffordGroup q
  · intro g₁ hg₁ g₂ hg₂
    rcases List.mem_map.mp hg₁ with ⟨q₁, _, rfl⟩
    rcases List.mem_map.mp hg₂ with ⟨q₂, _, rfl⟩
    by_cases hq : q₁ = q₂
    · subst hq; exact Commute.refl _
    · exact PlacedGate.commute_of_disjoint _ _ (fun _ _ => by simp [hq])

private theorem hadamardPrefix_matrix_apply {n : ℕ} (L : List (Fin n)) (hL : L.Nodup)
    (y x : Fin n → Bool) :
    (Circuit.matrix (L.map (placeOne Gate.hadamard)) : Matrix _ _ ℂ) y x =
      if ∀ j, j ∉ L → y j = x j then
        (∏ j ∈ L.toFinset, (signVal (y j && x j) : ℂ)) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L.length
      else 0 := by
  induction L generalizing x with
  | nil =>
    simp [Matrix.one_apply, funext_iff]
  | cons q qs ih =>
    rcases List.nodup_cons.mp hL with ⟨hq_not, hqs⟩
    simp only [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply, ih hqs]
    have hplace : ∀ z : Fin n → Bool,
        ((placeOne Gate.hadamard q).matrix : Matrix _ _ ℂ) z x =
          if ∀ j, j ≠ q → z j = x j then
            (signVal (z q && x q) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          else 0 := by
      intro z
      rw [placeOne_matrix_apply, Gate.hadamard_apply]
      have hsign : (if z q && x q then (-1 : ℂ) else 1) = (signVal (z q && x q) : ℂ) := by
        cases z q <;> cases x q <;> simp
      simp only [hsign]
    simp_rw [hplace]
    let z0 : Fin n → Bool := Function.update x q (y q)
    by_cases hrest : ∀ j, j ∉ q :: qs → y j = x j
    · rw [ite_eq_left hrest]
      rw [Finset.sum_eq_single z0]
      · have h1 : ∀ j, j ∉ qs → y j = z0 j := by
          intro j hj
          by_cases hjq : j = q
          · subst hjq; simp [z0]
          · simp only [z0, Function.update_of_ne hjq]
            exact hrest j (by simp [hjq, hj])
        have h2 : ∀ j, j ≠ q → z0 j = x j := fun j hj => Function.update_of_ne hj _ _
        rw [ite_eq_left h1, ite_eq_left h2]
        have hprod_eq : ∏ j ∈ qs.toFinset, (signVal (y j && z0 j) : ℂ) =
            ∏ j ∈ qs.toFinset, (signVal (y j && x j) : ℂ) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hjq : j ≠ q := fun h => hq_not (h ▸ List.mem_toFinset.mp hj)
          simp [z0, Function.update_of_ne hjq]
        rw [hprod_eq]
        simp only [z0, Function.update_self, List.toFinset_cons,
          Finset.prod_insert (show q ∉ qs.toFinset by simp [hq_not]), List.length_cons, pow_succ]
        ring
      · intro z _ hz
        by_cases h1 : ∀ j, j ∉ qs → y j = z j
        · by_cases h2 : ∀ j, j ≠ q → z j = x j
          · exfalso; apply hz; funext j
            by_cases hjq : j = q
            · subst hjq; simp [z0, (h1 j hq_not).symm]
            · simp [z0, Function.update_of_ne hjq, h2 j hjq]
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hrest]
      apply Finset.sum_eq_zero
      intro z _
      push Not at hrest
      rcases hrest with ⟨j₀, hj₀_not, hj₀_ne⟩
      have hj₀q : j₀ ≠ q := fun h => hj₀_not (by simp [h])
      have hj₀qs : j₀ ∉ qs := fun h => hj₀_not (by simp [h])
      by_cases h1 : ∀ j, j ∉ qs → y j = z j
      · have h2 : ¬∀ j, j ≠ q → z j = x j := by
          intro h2
          exact hj₀_ne ((h1 j₀ hj₀qs).trans (h2 j₀ hj₀q))
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]

/-- Entrywise formula for `H^{⊗ n}`: `⟨y| H^{⊗ n} |x⟩ = (-1)^{y·x} / (√2)^n`. -/
theorem hadamardAllUnitary_apply (n : ℕ) (y x : Fin n → Bool) :
    (hadamardAllUnitary n : Matrix _ _ ℂ) y x =
      (signVal (y ⬝ᵥ x) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  rw [hadamardAllUnitary, hadamardAllLayer, hadamardPrefix_matrix_apply _ (List.nodup_finRange n)]
  have hall : ∀ j : Fin n, j ∉ List.finRange n → y j = x j :=
    fun j hj => absurd (List.mem_finRange j) hj
  rw [ite_eq_left hall, List.length_finRange]
  congr 1
  have hfin : (List.finRange n).toFinset = Finset.univ := by
    ext j; simp
  rw [hfin]
  have hprod : ∀ s : Finset (Fin n),
      ∏ j ∈ s, (signVal (y j && x j) : ℂ) = (signVal (∑ j ∈ s, y j * x j) : ℂ) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      have h0 : (0 : Bool) = false := rfl
      simp [h0]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih]
      have hadd : y a * x a + ∑ j ∈ s, y j * x j = ((y a && x a) ^^ (∑ j ∈ s, y j * x j)) := rfl
      rw [hadd, signVal_xor, Complex.ofReal_mul]
  exact hprod Finset.univ

theorem hadamardAllUnitary_mul_self (n : ℕ) :
    hadamardAllUnitary n * hadamardAllUnitary n = 1 := by
  have haux : ∀ L : List (Fin n), L.Nodup →
      Circuit.matrix (L.map (placeOne Gate.hadamard)) *
        Circuit.matrix (L.map (placeOne Gate.hadamard)) = 1 := by
    intro L hL
    induction L with
    | nil => simp
    | cons q qs ih =>
      rcases List.nodup_cons.mp hL with ⟨hq, hqs⟩
      simp only [List.map_cons, Circuit.matrix_cons]
      have hcomm : Commute (Circuit.matrix (qs.map (placeOne Gate.hadamard)))
          (placeOne Gate.hadamard q).matrix := by
        have hmem : ∀ g ∈ qs.map (placeOne Gate.hadamard),
            Commute g.matrix (placeOne Gate.hadamard q).matrix := by
          intro g hg
          rcases List.mem_map.mp hg with ⟨q', hq', rfl⟩
          exact PlacedGate.commute_of_disjoint _ _ (fun _ _ h => by
            simp only [placeOne_wires] at h
            exact hq (h ▸ hq'))
        clear hqs ih hL
        induction qs with
        | nil => simp [Commute.one_left]
        | cons r rs ihs =>
          simp only [List.map_cons, Circuit.matrix_cons]
          have h1 := hmem (placeOne Gate.hadamard r) (by simp)
          have h2 := ihs (fun h => hq (by simp [h])) (fun g hg => hmem g (by simp [hg]))
          exact h2.mul_left h1
      have hsq : (placeOne Gate.hadamard q).matrix * (placeOne Gate.hadamard q).matrix = 1 := by
        rw [placeOne_matrix_mul, Gate.hadamard_mul_self, placeOne_matrix_one]
      let A := Circuit.matrix (qs.map (placeOne Gate.hadamard))
      let B := (placeOne Gate.hadamard q).matrix
      have hAB : A * B = B * A := hcomm.eq
      calc (A * B) * (A * B)
          = A * (B * A) * B := by simp only [mul_assoc]
        _ = A * (A * B) * B := by rw [← hAB]
        _ = (A * A) * (B * B) := by simp only [mul_assoc]
        _ = 1 := by rw [ih hqs, hsq, mul_one]
  exact haux (List.finRange n) (List.nodup_finRange n)

/-- The transpose of an invertible matrix in `GL(n, 𝔽₂)`. -/
def transposeGL {n : ℕ} (M : GL (Fin n) (ZMod 2)) : GL (Fin n) (ZMod 2) where
  val := M.valᵀ
  inv := M.invᵀ
  val_inv := by rw [← Matrix.transpose_mul, M.inv_val, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, M.val_inv, Matrix.transpose_one]

/-- The qubit-reversal permutation matrix `B` mapping `|b₁, ..., bₙ⟩ ↦ |bₙ, ..., b₁⟩`. -/
def revMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if i = j.rev then 1 else 0

theorem revMatrix_mul_self (n : ℕ) : revMatrix n * revMatrix n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, revMatrix, Matrix.one_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp [Fin.rev_rev]
  · intro k _ hki
    have : i ≠ k.rev := fun h => hki (by rw [h, Fin.rev_rev])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem revMatrix_transpose (n : ℕ) : (revMatrix n)ᵀ = revMatrix n := by
  ext i j
  simp only [Matrix.transpose_apply, revMatrix]
  have hiff : j = i.rev ↔ i = j.rev := by
    constructor <;> intro h <;> rw [h, Fin.rev_rev]
  simp [hiff]

/-- The reversal permutation `B` in `GL(n, 𝔽₂)`. -/
def revGL (n : ℕ) : GL (Fin n) (ZMod 2) where
  val := revMatrix n
  inv := revMatrix n
  val_inv := revMatrix_mul_self n
  inv_val := revMatrix_mul_self n

/-- The anti-transpose of an `n × n` matrix (flipped across the anti-diagonal). -/
def antiTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => M j.rev i.rev

theorem antiTranspose_eq_rev_mul_transpose_mul_rev {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    antiTranspose M = revMatrix n * Mᵀ * revMatrix n := by
  ext i j
  simp only [antiTranspose, Matrix.mul_apply, revMatrix, Matrix.transpose_apply]
  rw [Finset.sum_eq_single j.rev]
  · rw [Finset.sum_eq_single i.rev]
    · simp [Fin.rev_rev]
    · intro k _ hk
      have : i ≠ k.rev := fun h => hk (by rw [h, Fin.rev_rev])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem matrixWeight_antiTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matrixWeight (antiTranspose M) = matrixWeight M := by
  unfold matrixWeight antiTranspose
  refine Finset.card_bij (fun p _ => (p.2.rev, p.1.rev)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro p₁ _ p₂ _ h
    have h1 := congrArg (fun q : Fin n × Fin n => q.2.rev) h
    have h2 := congrArg (fun q : Fin n × Fin n => q.1.rev) h
    simp only [Fin.rev_rev] at h1 h2
    exact Prod.ext h1 h2
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(q.2.rev, q.1.rev), ?_, by simp [Fin.rev_rev]⟩
    rw [Finset.mem_filter]
    simpa [Fin.rev_rev] using hq

/-- The anti-transpose of an invertible matrix in `GL(n, 𝔽₂)`. -/
def antiTransposeGL {n : ℕ} (M : GL (Fin n) (ZMod 2)) : GL (Fin n) (ZMod 2) :=
  revGL n * transposeGL M * revGL n

theorem antiTransposeGL_val {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    (antiTransposeGL M).val = antiTranspose M.val :=
  (antiTranspose_eq_rev_mul_transpose_mul_rev M.val).symm

/-- Fourier orthogonality on `{0,1}^n`: `∑_u (-1)^{w · u} = 2^n` if `w = 0`, else `0`. -/
theorem sum_signVal_dotProduct {n : ℕ} (w : Fin n → Bool) :
    (∑ u : Fin n → Bool, (signVal (w ⬝ᵥ u) : ℂ)) = if w = 0 then (2 : ℂ) ^ n else 0 := by
  by_cases hw : w = 0
  · subst hw
    have h0 : (0 : Bool) = false := rfl
    simp only [zero_dotProduct, h0, signVal_false, Complex.ofReal_one, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat, ↓reduceIte]
  · simp only [hw, ↓reduceIte]
    have hex : ∃ i, w i = true := by
      by_contra h
      push Not at h
      apply hw; funext i
      cases hi : w i
      · rfl
      · exact absurd hi (h i)
    rcases hex with ⟨i₀, hi₀⟩
    let flip : Equiv.Perm (Fin n → Bool) :=
      Equiv.addRight (fun j => decide (j = i₀))
    have hneg : ∀ u : Fin n → Bool,
        (signVal (w ⬝ᵥ flip u) : ℂ) = -(signVal (w ⬝ᵥ u) : ℂ) := by
      intro u
      have hdot : (w ⬝ᵥ flip u) = ((w ⬝ᵥ u) ^^ true) := by
        apply boolToZMod2.injective
        rw [vecToZMod2_dotProduct, boolToZMod2_xor, vecToZMod2_dotProduct, boolToZMod2_true]
        simp only [dotProduct, vecToZMod2_apply]
        have hflip : ∀ j, flip u j = u j + decide (j = i₀) := fun _ => rfl
        have hterm : ∀ j : Fin n,
            boolToZMod2 (w j) * boolToZMod2 (flip u j) =
              boolToZMod2 (w j) * boolToZMod2 (u j) +
                if j = i₀ then 1 else 0 := by
          intro j
          rw [hflip, boolToZMod2.map_add, mul_add]
          congr 1
          by_cases hj : j = i₀
          · subst hj; simp [hi₀]
          · simp [hj]
        simp_rw [hterm, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq' Finset.univ i₀ (fun _ => (1 : ZMod 2)),
          ite_eq_left (Finset.mem_univ i₀)]
      rw [hdot, signVal_xor, signVal_true, mul_neg_one, Complex.ofReal_neg]
    have hsum : (∑ u : Fin n → Bool, (signVal (w ⬝ᵥ u) : ℂ)) =
        -(∑ u : Fin n → Bool, (signVal (w ⬝ᵥ u) : ℂ)) := by
      calc (∑ u : Fin n → Bool, (signVal (w ⬝ᵥ u) : ℂ))
          = ∑ u : Fin n → Bool, (signVal (w ⬝ᵥ flip u) : ℂ) :=
            (Equiv.sum_comp flip _).symm
        _ = ∑ u : Fin n → Bool, -(signVal (w ⬝ᵥ u) : ℂ) :=
            Finset.sum_congr rfl fun u _ => hneg u
        _ = -(∑ u : Fin n → Bool, (signVal (w ⬝ᵥ u) : ℂ)) := Finset.sum_neg_distrib _
    linear_combination (1 / 2 : ℂ) * hsum

/-- Conjugating a linear permutation `M` by `H^{⊗ n}` yields `(Mᵀ)⁻¹`. -/
theorem hadamardAll_conj_linearPermUnitary {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    hadamardAllUnitary n * linearPermUnitary M * hadamardAllUnitary n =
      linearPermUnitary (transposeGL M)⁻¹ := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, hadamardAllUnitary_apply,
    linearPermUnitary_apply]
  have hinner : ∀ u : Fin n → Bool,
      (∑ z : Fin n → Bool,
        (signVal (y ⬝ᵥ z) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
          (if z = applyBinMat M.val u then (1 : ℂ) else 0)) =
        (signVal (y ⬝ᵥ applyBinMat M.val u) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
    intro u
    rw [Finset.sum_eq_single (applyBinMat M.val u)]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  have h2n : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) =
      ((2 : ℂ) ^ n)⁻¹ := by
    rw [← mul_pow, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num),
      Complex.ofReal_inv, inv_pow]
    norm_num
  have hfact :
      (∑ u : Fin n → Bool,
        (signVal (y ⬝ᵥ applyBinMat M.val u) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
          ((signVal (u ⬝ᵥ x) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n)) =
      ((2 : ℂ) ^ n)⁻¹ *
        ∑ u : Fin n → Bool,
          (signVal ((applyBinMat M.valᵀ y + x) ⬝ᵥ u) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdot : ((y ⬝ᵥ applyBinMat M.val u) ^^ (u ⬝ᵥ x)) =
        ((applyBinMat M.valᵀ y + x) ⬝ᵥ u) := by
      apply boolToZMod2.injective
      rw [boolToZMod2_xor, vecToZMod2_dotProduct, vecToZMod2_dotProduct, vecToZMod2_dotProduct,
        vecToZMod2_add, add_dotProduct]
      simp only [applyBinMat, Equiv.apply_symm_apply, dotProduct_mulVec, Matrix.mulVec_transpose,
        dotProduct_comm (vecToZMod2 n u) (vecToZMod2 n x)]
    calc (signVal (y ⬝ᵥ applyBinMat M.val u) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
            ((signVal (u ⬝ᵥ x) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n)
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) *
            ((signVal (y ⬝ᵥ applyBinMat M.val u) : ℂ) * (signVal (u ⬝ᵥ x) : ℂ)) := by ring
      _ = ((2 : ℂ) ^ n)⁻¹ * (signVal ((applyBinMat M.valᵀ y + x) ⬝ᵥ u) : ℂ) := by
          rw [h2n, ← Complex.ofReal_mul, ← signVal_xor, hdot]
  rw [hfact, sum_signVal_dotProduct]
  have hiff : applyBinMat M.valᵀ y + x = 0 ↔ y = applyBinMat (transposeGL M)⁻¹.val x := by
    have hinv : (transposeGL M)⁻¹.val = M.invᵀ := rfl
    rw [hinv]
    constructor
    · intro h
      have hv : M.valᵀ *ᵥ vecToZMod2 n y = vecToZMod2 n x := by
        have h0 := congrArg (vecToZMod2 n) h
        rw [vecToZMod2_add] at h0
        funext i
        have hi := congrFun h0 i
        simp only [applyBinMat, Equiv.apply_symm_apply, Pi.add_apply] at hi
        have hz : vecToZMod2 n 0 i = 0 := by simp [vecToZMod2_apply]
        have hadd : (M.valᵀ *ᵥ vecToZMod2 n y) i + vecToZMod2 n x i = 0 := by
          simpa [hz] using hi
        have hself : vecToZMod2 n x i + vecToZMod2 n x i = 0 := CharTwo.add_self_eq_zero _
        calc (M.valᵀ *ᵥ vecToZMod2 n y) i
            = (M.valᵀ *ᵥ vecToZMod2 n y) i + (vecToZMod2 n x i + vecToZMod2 n x i) := by
                rw [hself, add_zero]
          _ = ((M.valᵀ *ᵥ vecToZMod2 n y) i + vecToZMod2 n x i) + vecToZMod2 n x i := by
                rw [add_assoc]
          _ = vecToZMod2 n x i := by rw [hadd, zero_add]
      apply (vecToZMod2 n).injective
      simp only [applyBinMat, Equiv.apply_symm_apply]
      rw [← hv, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, M.val_inv, Matrix.transpose_one,
        Matrix.one_mulVec]
    · intro hy
      subst hy
      apply (vecToZMod2 n).injective
      rw [vecToZMod2_add]
      funext i
      simp only [applyBinMat, Equiv.apply_symm_apply, Matrix.mulVec_mulVec,
        ← Matrix.transpose_mul, M.inv_val, Matrix.transpose_one, Matrix.one_mulVec,
        Pi.add_apply, Pi.zero_apply, vecToZMod2_apply, boolToZMod2_zero]
      exact CharTwo.add_self_eq_zero _
  by_cases h0 : applyBinMat M.valᵀ y + x = 0
  · have hy : y = applyBinMat (transposeGL M)⁻¹.val x := hiff.mp h0
    rw [ite_eq_left h0, ite_eq_left hy]
    exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))
  · have hy : y ≠ applyBinMat (transposeGL M)⁻¹.val x := fun h => h0 (hiff.mpr h)
    rw [ite_eq_right h0, ite_eq_right hy, mul_zero]

/-- Appendix A Lemma (L1261–1263): for any invertible binary `n × n` matrix `M`,
`H^{⊗ n} B M⁻¹ B H^{⊗ n}` is the linear permutation of the anti-transpose of `M`. -/
theorem hadamardAll_conj_rev_inv_rev {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    hadamardAllUnitary n * linearPermUnitary (revGL n * M⁻¹ * revGL n) * hadamardAllUnitary n =
      linearPermUnitary (antiTransposeGL M) := by
  rw [hadamardAll_conj_linearPermUnitary]
  congr 1
  apply Units.ext
  change ((revGL n * M⁻¹ * revGL n).inv)ᵀ = (revGL n * transposeGL M * revGL n).val
  have h1 : (revGL n * M⁻¹ * revGL n).inv = (revGL n * M⁻¹ * revGL n)⁻¹.val := rfl
  rw [h1, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
  have hrev_inv : (revGL n)⁻¹ = revGL n := by
    apply inv_eq_of_mul_eq_one_left
    apply Units.ext
    exact revMatrix_mul_self n
  rw [hrev_inv]
  simp only [Units.val_mul, Matrix.transpose_mul, revGL, transposeGL, revMatrix_transpose,
    Matrix.mul_assoc]

/-! ### Anti-transpose algebra, reversal weight invariance, and circuit embedding -/

theorem antiTranspose_one (n : ℕ) :
    antiTranspose (1 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  ext i j
  simp only [antiTranspose, Matrix.one_apply]
  have hiff : j.rev = i.rev ↔ i = j := by
    constructor
    · intro h; simpa [Fin.rev_rev] using (congrArg Fin.rev h).symm
    · intro h; subst h; rfl
  simp [hiff]

theorem antiTranspose_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    antiTranspose (A * B) = antiTranspose B * antiTranspose A := by
  rw [antiTranspose_eq_rev_mul_transpose_mul_rev, Matrix.transpose_mul,
    antiTranspose_eq_rev_mul_transpose_mul_rev, antiTranspose_eq_rev_mul_transpose_mul_rev]
  calc revMatrix n * (Bᵀ * Aᵀ) * revMatrix n
      = revMatrix n * Bᵀ * (revMatrix n * revMatrix n) * Aᵀ * revMatrix n := by
        rw [revMatrix_mul_self, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = (revMatrix n * Bᵀ * revMatrix n) * (revMatrix n * Aᵀ * revMatrix n) := by
        simp only [Matrix.mul_assoc]

theorem antiTranspose_antiTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    antiTranspose (antiTranspose M) = M := by
  ext i j
  simp [antiTranspose, Fin.rev_rev]

theorem antiTransposeGL_antiTransposeGL {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    antiTransposeGL (antiTransposeGL M) = M := by
  apply Units.ext
  rw [antiTransposeGL_val, antiTransposeGL_val, antiTranspose_antiTranspose]

theorem revGL_inv (n : ℕ) : (revGL n)⁻¹ = revGL n := by
  apply inv_eq_of_mul_eq_one_left
  apply Units.ext
  exact revMatrix_mul_self n

theorem matrixWeight_rev_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matrixWeight (revMatrix n * M) = matrixWeight M := by
  have hval : ∀ i j, (revMatrix n * M) i j = M i.rev j := by
    intro i j
    simp only [Matrix.mul_apply, revMatrix]
    rw [Finset.sum_eq_single i.rev]
    · simp [Fin.rev_rev]
    · intro k _ hk
      have : i ≠ k.rev := fun h => hk (by rw [h, Fin.rev_rev])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold matrixWeight
  refine Finset.card_bij (fun p _ => (p.1.rev, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, by simpa [hval] using hp.2⟩
  · intro p₁ _ p₂ _ h
    have h1 := congrArg (fun q : Fin n × Fin n => q.1.rev) h
    have h2 := congrArg Prod.snd h
    simp only [Fin.rev_rev] at h1
    exact Prod.ext h1 h2
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(q.1.rev, q.2), ?_, by simp [Fin.rev_rev]⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa [hval, Fin.rev_rev] using hq.2⟩

theorem matrixWeight_mul_rev {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matrixWeight (M * revMatrix n) = matrixWeight M := by
  rw [← matrixWeight_transpose, Matrix.transpose_mul, revMatrix_transpose,
    matrixWeight_rev_mul, matrixWeight_transpose]

/-- Placing along a composition of wire embeddings factors as nested `place`. -/
theorem place_trans {a b c : ℕ} (f : Fin a ↪ Fin b) (e : Fin b ↪ Fin c)
    (U : unitaryGroup (Fin a → Bool) ℂ) :
    place (f.trans e) U = place e (place f U) := by
  apply Subtype.ext
  ext y x
  rw [place_apply, place_apply]
  by_cases hfe : ∀ j, (¬∃ i : Fin a, (f.trans e) i = j) → y j = x j
  · have he : ∀ j, (¬∃ k : Fin b, e k = j) → y j = x j :=
      fun j hj => hfe j (by rintro ⟨i, hi⟩; exact hj ⟨f i, hi⟩)
    rw [ite_eq_left hfe, ite_eq_left he, place_apply]
    have hf : ∀ k : Fin b, (¬∃ i : Fin a, f i = k) → (y ∘ e) k = (x ∘ e) k := by
      intro k hk
      exact hfe (e k) (by rintro ⟨i, hi⟩; exact hk ⟨i, e.injective hi⟩)
    rw [ite_eq_left hf]
    rfl
  · rw [ite_eq_right hfe]
    by_cases he : ∀ j, (¬∃ k : Fin b, e k = j) → y j = x j
    · rw [ite_eq_left he, place_apply]
      have hnf : ¬∀ k : Fin b, (¬∃ i : Fin a, f i = k) → (y ∘ e) k = (x ∘ e) k := by
        intro hf
        apply hfe
        intro j hj
        by_cases hje : ∃ k : Fin b, e k = j
        · rcases hje with ⟨k, rfl⟩
          exact hf k (by rintro ⟨i, rfl⟩; exact hj ⟨i, rfl⟩)
        · exact he j hje
      rw [ite_eq_right hnf]
    · rw [ite_eq_right he]

/-- Unitaries placed on disjoint wire sets commute. -/
theorem place_commute_of_disjoint {a b n : ℕ} (e₁ : Fin a ↪ Fin n) (e₂ : Fin b ↪ Fin n)
    (hdisj : ∀ i₁ i₂, e₁ i₁ ≠ e₂ i₂)
    (U₁ : unitaryGroup (Fin a → Bool) ℂ) (U₂ : unitaryGroup (Fin b → Bool) ℂ) :
    Commute (place e₁ U₁) (place e₂ U₂) := by
  let g₁ : PlacedGate n := ⟨a, U₁, e₁⟩
  let g₂ : PlacedGate n := ⟨b, U₂, e₂⟩
  exact PlacedGate.commute_of_disjoint g₁ g₂ hdisj

/-- Reindex a placed gate from `k` qubits into `n` qubits along an embedding `e : Fin k ↪ Fin n`. -/
def PlacedGate.embed {k n : ℕ} (e : Fin k ↪ Fin n) (g : PlacedGate k) : PlacedGate n where
  arity := g.arity
  gate := g.gate
  wires := g.wires.trans e

theorem PlacedGate.matrix_embed {k n : ℕ} (e : Fin k ↪ Fin n) (g : PlacedGate k) :
    (PlacedGate.embed e g).matrix = place e g.matrix :=
  place_trans g.wires e g.gate

/-- Reindex a circuit layer along an embedding `e : Fin k ↪ Fin n`. -/
def Circuit.embed {k n : ℕ} (e : Fin k ↪ Fin n) (L : Circuit k) : Circuit n :=
  L.map (PlacedGate.embed e)

theorem Circuit.length_embed {k n : ℕ} (e : Fin k ↪ Fin n) (L : Circuit k) :
    (Circuit.embed e L).length = L.length := by
  simp [Circuit.embed]

theorem Circuit.matrix_embed {k n : ℕ} (e : Fin k ↪ Fin n) (L : Circuit k) :
    (Circuit.embed e L).matrix = place e L.matrix := by
  induction L with
  | nil => simp [Circuit.embed]
  | cons g gs ih =>
    simp only [Circuit.embed, List.map_cons, Circuit.matrix_cons, map_mul]
    rw [← Circuit.embed, ih, PlacedGate.matrix_embed]

theorem IsCommutingLayer.embed {B : Set (Σ m, Gate m)} {k n : ℕ} (e : Fin k ↪ Fin n)
    {L : Circuit k} (hL : IsCommutingLayer B L) :
    IsCommutingLayer B (Circuit.embed e L) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
    exact hL.isOver g₀ hg₀
  · intro g₁ hg₁ g₂ hg₂
    rcases List.mem_map.mp hg₁ with ⟨a₁, ha₁, rfl⟩
    rcases List.mem_map.mp hg₂ with ⟨a₂, ha₂, rfl⟩
    rw [PlacedGate.matrix_embed, PlacedGate.matrix_embed]
    exact (hL.commute a₁ ha₁ a₂ ha₂).map (place e)

/-- Reindex a layered circuit along an embedding `e : Fin k ↪ Fin n`, preserving depth and size. -/
def LayeredCircuit.embed {B : Set (Σ m, Gate m)} {k n : ℕ} (e : Fin k ↪ Fin n)
    (C : LayeredCircuit B k) : LayeredCircuit B n where
  layers := C.layers.map (Circuit.embed e)
  isCommuting L hL := by
    rcases List.mem_map.mp hL with ⟨L₀, hL₀, rfl⟩
    exact (C.isCommuting L₀ hL₀).embed e

@[simp] theorem LayeredCircuit.depth_embed {B : Set (Σ m, Gate m)} {k n : ℕ} (e : Fin k ↪ Fin n)
    (C : LayeredCircuit B k) : (C.embed e).depth = C.depth := by
  rw [LayeredCircuit.depth_eq_layers_length, LayeredCircuit.depth_eq_layers_length]
  simp [LayeredCircuit.embed]

@[simp] theorem LayeredCircuit.size_embed {B : Set (Σ m, Gate m)} {k n : ℕ} (e : Fin k ↪ Fin n)
    (C : LayeredCircuit B k) : (C.embed e).size = C.size := by
  rw [LayeredCircuit.size_eq_layers_sum, LayeredCircuit.size_eq_layers_sum]
  simp [LayeredCircuit.embed, List.map_map, Function.comp_def, Circuit.length_embed]

@[simp] theorem LayeredCircuit.matrix_embed {B : Set (Σ m, Gate m)} {k n : ℕ} (e : Fin k ↪ Fin n)
    (C : LayeredCircuit B k) : (C.embed e).matrix = place e C.matrix := by
  have hflat : (C.layers.map (Circuit.embed e)).flatten = Circuit.embed e C.layers.flatten := by
    induction C.layers with
    | nil => rfl
    | cons L Ls ih =>
      simp only [List.map_cons, List.flatten_cons, ih, Circuit.embed, List.map_append]
  rw [LayeredCircuit.matrix_eq_flatten, LayeredCircuit.matrix_eq_flatten]
  change Circuit.matrix (C.layers.map (Circuit.embed e)).flatten =
    place e (Circuit.matrix C.layers.flatten)
  rw [hflat, Circuit.matrix_embed]

/-- Placing `linearPermUnitary A` on the left register and `linearPermUnitary B` on the right
register yields `linearPermUnitary (blockDiagGL A B)`. -/
theorem place_left_mul_place_right_linearPerm {n : ℕ} (A B : GL (Fin n) (ZMod 2)) :
    place (Fin.castAddEmb n) (linearPermUnitary A) *
      place (Fin.natAddEmb n) (linearPermUnitary B) =
    linearPermUnitary (blockDiagGL A B) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, place_apply, linearPermUnitary_apply]
  let z0 : Fin (n + n) → Bool := fun j =>
    match finSumFinEquiv.symm j with
    | Sum.inl i => x (Fin.castAdd n i)
    | Sum.inr i => applyBinMat B.val (x ∘ Fin.natAddEmb n) i
  have h1 : ∀ j, (¬∃ i : Fin n, Fin.natAddEmb n i = j) → z0 j = x j := by
    intro j hj
    dsimp only [z0]
    cases h : finSumFinEquiv.symm j with
    | inl i =>
      have hj_eq : j = Fin.castAdd n i := by
        rw [← finSumFinEquiv_apply_left, ← h, Equiv.apply_symm_apply]
      rw [hj_eq]
    | inr i =>
      exfalso
      apply hj
      refine ⟨i, ?_⟩
      change Fin.natAdd n i = j
      rw [← finSumFinEquiv_apply_right, ← h, Equiv.apply_symm_apply]
  have h2 : z0 ∘ Fin.natAddEmb n = applyBinMat B.val (x ∘ Fin.natAddEmb n) := by
    funext i
    change z0 (Fin.natAdd n i) = _
    dsimp only [z0]
    have hs : finSumFinEquiv.symm (Fin.natAdd n i) = Sum.inr i := by
      rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
    rw [hs]
  have h3 : z0 ∘ Fin.castAddEmb n = x ∘ Fin.castAddEmb n := by
    funext i
    change z0 (Fin.castAdd n i) = x (Fin.castAdd n i)
    dsimp only [z0]
    have hs : finSumFinEquiv.symm (Fin.castAdd n i) = Sum.inl i := by
      rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
    rw [hs]
  rw [Finset.sum_eq_single z0]
  · rw [ite_eq_left h1, ite_eq_left h2, mul_one, h3]
    have hiff : ((∀ j, (¬∃ i : Fin n, Fin.castAddEmb n i = j) → y j = z0 j) ∧
        y ∘ Fin.castAddEmb n = applyBinMat A.val (x ∘ Fin.castAddEmb n)) ↔
        y = applyBinMat (blockDiagGL A B).val x := by
      have happly : ∀ j : Fin (n + n),
          applyBinMat (blockDiagGL A B).val x j =
            match finSumFinEquiv.symm j with
            | Sum.inl i => applyBinMat A.val (x ∘ Fin.castAddEmb n) i
            | Sum.inr i => applyBinMat B.val (x ∘ Fin.natAddEmb n) i := by
        intro j
        apply boolToZMod2.injective
        simp only [applyBinMat, vecToZMod2_symm_apply, boolToZMod2.apply_symm_apply,
          blockDiagGL, fromBlocksFin, mulVec, dotProduct, submatrix_apply, vecToZMod2_apply]
        cases hj : finSumFinEquiv.symm j with
        | inl i =>
          rw [← finSumFinEquiv.sum_comp]
          simp [Fintype.sum_sum_type]
        | inr i =>
          rw [← finSumFinEquiv.sum_comp]
          simp [Fintype.sum_sum_type, Fin.natAddEmb_apply]
      constructor
      · rintro ⟨hoff, hon⟩
        funext j
        rw [happly j]
        cases hj : finSumFinEquiv.symm j with
        | inl i =>
          have hj_eq : j = Fin.castAdd n i := by
            rw [← finSumFinEquiv_apply_left, ← hj, Equiv.apply_symm_apply]
          rw [hj_eq]
          exact congrFun hon i
        | inr i =>
          have hj_eq : j = Fin.natAdd n i := by
            rw [← finSumFinEquiv_apply_right, ← hj, Equiv.apply_symm_apply]
          have hnot : ¬∃ k : Fin n, Fin.castAddEmb n k = j := by
            rintro ⟨k, hk⟩
            have : Fin.castAdd n k = Fin.natAdd n i := hk.trans hj_eq
            exact addNat_ne_castAdd i k this
          have hyz := hoff j hnot
          simpa [z0, hj] using hyz
      · intro hy
        subst hy
        refine ⟨?_, ?_⟩
        · intro j hj
          rw [happly j]
          dsimp only [z0]
          cases h : finSumFinEquiv.symm j with
          | inl i =>
            exfalso
            apply hj
            refine ⟨i, ?_⟩
            change Fin.castAdd n i = j
            rw [← finSumFinEquiv_apply_left, ← h, Equiv.apply_symm_apply]
          | inr i => rfl
        · funext i
          change applyBinMat (blockDiagGL A B).val x (Fin.castAdd n i) = _
          rw [happly (Fin.castAdd n i)]
          have hs : finSumFinEquiv.symm (Fin.castAdd n i) = Sum.inl i := by
            rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
          rw [hs]
    by_cases hcond : (∀ j, (¬∃ i : Fin n, Fin.castAddEmb n i = j) → y j = z0 j) ∧
        y ∘ Fin.castAddEmb n = applyBinMat A.val (x ∘ Fin.castAddEmb n)
    · rw [ite_eq_left hcond.1, ite_eq_left hcond.2, ite_eq_left (hiff.mp hcond)]
    · rw [ite_eq_right (fun hy => hcond (hiff.mpr hy))]
      by_cases ha : ∀ j, (¬∃ i : Fin n, Fin.castAddEmb n i = j) → y j = z0 j
      · have hb : y ∘ Fin.castAddEmb n ≠ applyBinMat A.val (x ∘ Fin.castAddEmb n) :=
          fun hb => hcond ⟨ha, hb⟩
        rw [ite_eq_left ha, ite_eq_right hb]
      · rw [ite_eq_right ha]
  · intro z _ hz
    by_cases ha : ∀ j, (¬∃ i : Fin n, Fin.natAddEmb n i = j) → z j = x j
    · by_cases hb : z ∘ Fin.natAddEmb n = applyBinMat B.val (x ∘ Fin.natAddEmb n)
      · exfalso; apply hz; funext j
        dsimp only [z0]
        cases hj : finSumFinEquiv.symm j with
        | inl i =>
          have hj_eq : j = Fin.castAdd n i := by
            rw [← finSumFinEquiv_apply_left, ← hj, Equiv.apply_symm_apply]
          have hnot : ¬∃ k : Fin n, Fin.natAddEmb n k = j := by
            rintro ⟨k, hk⟩
            exact (addNat_ne_castAdd k i).symm (hk.trans hj_eq)
          rw [ha j hnot, hj_eq]
        | inr i =>
          have hj_eq : j = Fin.natAdd n i := by
            rw [← finSumFinEquiv_apply_right, ← hj, Equiv.apply_symm_apply]
          rw [hj_eq]
          exact congrFun hb i
      · rw [ite_eq_left ha, ite_eq_right hb, mul_zero]
    · rw [ite_eq_right ha, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Semantic API lemmas for unexposed definitions -/

theorem applyBinMat_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → Bool)
    (i : Fin n) : boolToZMod2 (applyBinMat M x i) = (M *ᵥ vecToZMod2 n x) i := by
  simp only [applyBinMat, vecToZMod2_symm_apply, boolToZMod2.apply_symm_apply]

theorem antiTranspose_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    antiTranspose M i j = M j.rev i.rev := by rfl

theorem matrixWeight_eq_card_filter {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    matrixWeight M = (Finset.univ.filter (fun p : Fin m × Fin n => M p.1 p.2 = 1)).card := by rfl

theorem matrixWeight_eq_sum {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    matrixWeight M = ∑ i : Fin m, ∑ j : Fin n, if M i j = 1 then 1 else 0 := by
  unfold matrixWeight
  rw [← Fintype.sum_prod_type', Finset.sum_boole, Nat.cast_id]

theorem unitMat_apply {m n : ℕ} (i : Fin m) (j : Fin n) (r : Fin m) (c : Fin n) :
    unitMat i j r c = if r = i ∧ c = j then 1 else 0 := by rfl

theorem transvectionGL_val {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (transvectionGL c t hct).val = 1 + unitMat t c := by rfl

theorem blockDiagGL_val {n : ℕ} (A B : GL (Fin n) (ZMod 2)) :
    (blockDiagGL A B).val = fromBlocksFin A.val 0 0 B.val := by rfl

theorem swapBlocksGL_val (n : ℕ) :
    (swapBlocksGL n).val = fromBlocksFin 0 1 1 0 := by rfl

theorem revGL_val (n : ℕ) : (revGL n).val = revMatrix n := by rfl

theorem revGL_inv_val (n : ℕ) : (revGL n).inv = revMatrix n := by rfl

theorem lowerAddGL_val {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (lowerAddGL M).val = fromBlocksFin 1 0 M 1 := by rfl

theorem upperAddGL_val {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (upperAddGL M).val = fromBlocksFin 1 M 0 1 := by rfl

theorem hadamardAllLayer_matrix (n : ℕ) :
    (hadamardAllLayer n).matrix = hadamardAllUnitary n := by rfl

theorem fromBlocksFin_apply {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) (ZMod 2))
    (i j : Fin (n + n)) :
    fromBlocksFin A B C D i j =
      Matrix.fromBlocks A B C D (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by rfl

theorem transposeGL_val {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    (transposeGL M).val = M.valᵀ := by rfl

theorem transposeGL_inv {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    (transposeGL M)⁻¹.val = M.invᵀ := by rfl

theorem transposeGL_conj_rev_inv {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    (transposeGL (revGL n * M⁻¹ * revGL n))⁻¹ = antiTransposeGL M := by
  apply Units.ext
  rw [transposeGL_inv, antiTransposeGL_val, antiTranspose_eq_rev_mul_transpose_mul_rev]
  have h1 : (revGL n * M⁻¹ * revGL n).inv = (revGL n * M⁻¹ * revGL n)⁻¹.val := rfl
  rw [h1, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, revGL_inv]
  simp only [Units.val_mul, Matrix.transpose_mul, revGL_val, revMatrix_transpose, Matrix.mul_assoc]

theorem applyBinMat_transvectionGL {n : ℕ} (c t : Fin n) (hct : c ≠ t) (x : Fin n → Bool) :
    applyBinMat (transvectionGL c t hct).val x = Function.update x t (x t ^^ x c) := by
  funext i
  apply boolToZMod2.injective
  rw [applyBinMat_apply, transvectionGL_val, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
    vecToZMod2_apply]
  have hsb : (unitMat t c *ᵥ vecToZMod2 n x) i = if i = t then boolToZMod2 (x c) else 0 := by
    simp only [mulVec, dotProduct, unitMat_apply, vecToZMod2_apply]
    rw [Finset.sum_eq_single c]
    · by_cases hit : i = t <;> simp [hit]
    · intro k _ hkc; simp [hkc]
    · intro hcm; exact absurd (Finset.mem_univ c) hcm
  rw [hsb]
  by_cases hit : i = t
  · subst hit; simp [boolToZMod2_xor]
  · simp [hit]

theorem Circuit.mem_embed {k n : ℕ} (e : Fin k ↪ Fin n) {L : Circuit k} {g : PlacedGate n} :
    g ∈ Circuit.embed e L ↔ ∃ g₀ ∈ L, g = PlacedGate.embed e g₀ := by
  simp only [Circuit.embed, List.mem_map, eq_comm]

theorem PlacedGate.embed_arity {k n : ℕ} (e : Fin k ↪ Fin n) (g : PlacedGate k) :
    (PlacedGate.embed e g).arity = g.arity := by rfl

theorem PlacedGate.matrix_embed_placeOne {k n : ℕ} (e : Fin k ↪ Fin n) (U : Gate 1) (q : Fin k) :
    (PlacedGate.embed e (placeOne U q)).matrix = (placeOne U (e q)).matrix := by
  apply Subtype.ext
  ext y x
  rw [PlacedGate.matrix_embed, place_apply, placeOne_matrix_apply, placeOne_matrix_apply]
  have hiff : ((∀ j, (¬∃ i : Fin k, e i = j) → y j = x j) ∧
      (∀ i : Fin k, i ≠ q → (y ∘ e) i = (x ∘ e) i)) ↔
      (∀ j : Fin n, j ≠ e q → y j = x j) := by
    constructor
    · rintro ⟨hout, hin⟩ j hj
      by_cases hex : ∃ i : Fin k, e i = j
      · rcases hex with ⟨i, rfl⟩
        exact hin i (fun hiq => hj (congrArg e hiq))
      · exact hout j hex
    · intro hall
      exact ⟨fun j hj => hall j (fun h => hj ⟨q, h.symm⟩),
        fun i hi => hall (e i) (fun h => hi (e.injective h))⟩
  by_cases h : ∀ j : Fin n, j ≠ e q → y j = x j
  · have h12 := hiff.mpr h
    rw [ite_eq_left h12.1, ite_eq_left h12.2, ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    by_cases h1 : ∀ j, (¬∃ i : Fin k, e i = j) → y j = x j
    · rw [ite_eq_left h1, ite_eq_right (fun h2 => h (hiff.mp ⟨h1, h2⟩))]
    · rw [ite_eq_right h1]

theorem mem_hadamardAllLayer {n : ℕ} {g : PlacedGate n} :
    g ∈ hadamardAllLayer n ↔ ∃ q : Fin n, g = placeOne Gate.hadamard q := by
  simp only [hadamardAllLayer, List.mem_map, List.mem_finRange, true_and, eq_comm]

end Papers.arxiv_2510_04921
