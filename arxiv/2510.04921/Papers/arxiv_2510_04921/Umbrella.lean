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
public import Papers.arxiv_2510_04921.LinearOps
public import Papers.arxiv_2510_04921.PrefixSum
public import Papers.arxiv_2510_04921.PrefixSumDouble
public import Papers.arxiv_2510_04921.PrefixSumCircuit
public import Papers.arxiv_2510_04921.ThompsonKrylov
public import Papers.arxiv_2510_04921.ThompsonCompanion
public import Papers.arxiv_2510_04921.ThompsonBlocks
public import Papers.arxiv_2510_04921.Thompson
public import Papers.arxiv_2510_04921.LinearCircuits
public import Papers.arxiv_2510_04921.CliffordSymplectic
public import Papers.arxiv_2510_04921.CliffordDecomp
public import Papers.arxiv_2510_04921.CliffordQuot
public import Papers.arxiv_2510_04921.CountingBounds
public import Papers.arxiv_2510_04921.LowerBoundsLinear
public import Papers.arxiv_2510_04921.LowerBoundsHelpers
public import Papers.arxiv_2510_04921.LowerBoundsCommute
public import Papers.arxiv_2510_04921.LowerBounds

/-!
# Improved Clifford Operations in Constant Commutative Depth

Lean 4 formalization of Richard Cleve, Zhiqian Ding, and Luke Schaeffer,
*"Improved Clifford operations in constant commutative depth"* (`arXiv:2510.04921`).

All definitions, intermediate lemmas, theorems, corollaries, and appendix results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- **Theorem 1** (`thm_prefix_sum`, `thm_prefix_sum_even`, `thm_prefix_sum_odd`):
  In-place `n`-qubit Prefix Sum in commutative depth `16` (for even `n`) or `17` (for odd `n`)
  and gate count `Θ(n log n)`.
- **Lemma 1 & Lemma 2** (`ladnerR_eq_hadamard_conj_ladnerL`, `matrixWeight_ladnerL`,
  `matrixWeight_prunedL_le`, `matrixWeight_prunedL_ge`):
  Hadamard/anti-transpose symmetry and `Θ(n log n)` sparsity of the Ladner–Fischer factors.
- **Lemma 3** (`lem_invertible_upper_block`, `lem_invertible_upper_block_lt`):
  Single lower-addition layer making the top-left `m × m` block of `M ∈ GL(n, 𝔽₂)` invertible.
- **Lemma 4** (`lem_schur`, `lem_schur_zmod2`): Schur complement block factorization.
- **Theorem 2** (`thm_commutator`, `thm_commutator_mat`):
  Thompson's commutator theorem for `GL(n, 𝔽₂)` (`n ≥ 3`).
- **Theorem 3** (`thm_ten_layers`) & **Corollary 1** (`cor_main_linear`):
  Arbitrary invertible linear operations on `2m` qubits in commutative depth `10` (with
  invertible top-left block, `m ≥ 3`) and depth `11` unconditionally.
- **Theorem 4** (`thm_decompose_clifford`) & **Corollary 2** (`cor_main_clifford`):
  Bravyi–Maslov 6-layer Clifford decomposition (`S–CNOT–CZ–S–CZ–S`) and arbitrary `2m`-qubit
  Clifford operations in commutative depth `16` with no ancillas.
- **Theorem 5** (`thm_lower_bound_linear_explicit`, `thm_lower_bound_linear`):
  Commutative depth lower bound `≥ 4` for linear operations (`n ≥ 14`).
- **Theorem 6** (`thm_lower_bound_clifford_explicit`, `thm_lower_bound_clifford`,
  `thm_lower_bound_clifford_standard`, `thm_lower_bound_clifford_with_swap`):
  Commutative depth lower bound `≥ 4` for Clifford operations (over standard Clifford,
  generalized CNOT, and generalized CNOT + SWAP gate sets).
- **Depth–size tradeoff theorem** (`thm_clifford_depth_size_tradeoff`,
  `cor_clifford_const_depth_size`):
  Every `n` admits an `n`-qubit Clifford operation requiring commutative depth `d ≥ n / 5` or
  at least `n² / (2 (1 + log₂ d))` two-qubit gates; constant commutative depth requires
  `Ω(n²)` gates.
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix

/-! ### Non-degenerate joint-hypothesis witnesses -/

example :
    ∃ C : LayeredCircuit cliffordGateSet 4,
      C.depth = 16 ∧ C.matrix = prefixSumUnitary 4 ∧
      C.size ≤ 4 * 4 * (Nat.log 2 4 + 1) + 12 * 4 := by
  rcases thm_prefix_sum_even 4 ⟨2, rfl⟩ with ⟨C, h1, h2, h3, _⟩
  exact ⟨C, h1, h2, h3⟩

example :
    ∃ C : LayeredCircuit cliffordGateSet 5,
      C.depth = 17 ∧ C.matrix = prefixSumUnitary 5 := by
  rcases thm_prefix_sum_odd 5 ⟨2, rfl⟩ with ⟨C, h1, h2, _, _⟩
  exact ⟨C, h1, h2⟩

example : IsCommutator (prefixSumGL 3) :=
  thm_commutator (by omega) (prefixSumGL 3)

example :
    ∃ C : LayeredCircuit cnotGateSet (3 + 3),
      C.depth = 10 ∧
      C.matrix = linearPermUnitary (lowerAddGL (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))) := by
  refine thm_ten_layers (by omega) (lowerAddGL (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))) ?_
  have hblk : (Matrix.of fun i j : Fin 3 =>
      (lowerAddGL (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))).val
        (Fin.castAdd 3 i) (Fin.castAdd 3 j)) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
    ext i j
    have hi : finSumFinEquiv.symm (Fin.castAdd 3 i) = Sum.inl i := by
      rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
    have hj : finSumFinEquiv.symm (Fin.castAdd 3 j) = Sum.inl j := by
      rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
    rw [Matrix.of_apply, lowerAddGL_val, fromBlocksFin_apply, hi, hj, Matrix.fromBlocks_apply₁₁]
  rw [hblk, Matrix.det_one]
  exact isUnit_one

example :
    ∃ C : LayeredCircuit cnotGateSet (3 + 3),
      C.depth = 11 ∧ C.matrix = linearPermUnitary (prefixSumGL (3 + 3)) :=
  cor_main_linear (prefixSumGL (3 + 3))

example :
    ∃ C : LayeredCircuit cliffordGateSet (2 + 2),
      C.depth = 16 ∧ UpToPhase C.matrix (linearPermUnitary (prefixSumGL (2 + 2))) :=
  cor_main_clifford (linearPermUnitary (prefixSumGL (2 + 2)))
    (hasSymplecticAction_linearPermUnitary (prefixSumGL (2 + 2))).isCliffordUnitary

example :
    ∃ M : GL (Fin 14) (ZMod 2),
      ∀ C : LayeredCircuit cnotGateSet 14,
        UpToPhase C.matrix (linearPermUnitary M) → 4 ≤ C.depth :=
  thm_lower_bound_linear_explicit (by omega)

example :
    ∃ U : unitaryGroup (Fin 29 → Bool) ℂ, IsCliffordUnitary U ∧
      ∀ C : LayeredCircuit generalizedCliffordGateSet 29,
        UpToPhase C.matrix U → 4 ≤ C.depth :=
  thm_lower_bound_clifford_explicit (by omega)

example :
    ∃ U : unitaryGroup (Fin 4 → Bool) ℂ, IsCliffordUnitary U ∧
      ∀ C : LayeredCircuit generalizedCliffordGateSet 4,
        UpToPhase C.matrix U →
        (4 : ℝ) / 5 ≤ (C.depth : ℝ) ∨
          (4 : ℝ) ^ 2 / (2 * (1 + Real.logb 2 (C.depth : ℝ))) ≤ (C.twoQubitSize : ℝ) :=
  thm_clifford_depth_size_tradeoff 4

end Papers.arxiv_2510_04921
