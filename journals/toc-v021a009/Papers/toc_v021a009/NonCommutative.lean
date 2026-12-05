module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.RangeLowerBound
public import Papers.toc_v021a009.Commutative
public import Papers.toc_v021a009.RangeReduction
public import Papers.toc_v021a009.YaoUpper
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Non-Commutative Co-Sparse Linear Operators: Theorems 4.10, 4.1, and 1.3

This module completes Section 4 of Kulikov–Mikhailin–Mokhov–Podolskii (*Complexity of Linear
Operators*, Theory of Computing, Vol. 21, Article 9, 2025, `doi:10.4086/toc.2025.v021a009`):

- **Theorem 4.10** (`theorem_4_10`): bridges `BinSemigroupCircuit` modulo `symCon n` (`X_sym`) to
  `PaperLib.Computability.Circuit.chazelle_rosenberg_range_circuit_lower_bound`, yielding an
  `Ω(n * Nat.inverseAckermann n)` lower bound for `n` range queries over `X_sym`.
- **Square exact-two-zeroes packing** (`packSquareRangesMatrix`): extends `packRangesMatrix qs`
  to a square `(m + 2) × (m + 2)` `0/1`-matrix with exact `2` zeroes in every row (`m ≥ 1`).
- **Theorem 4.1 / Theorem 1.3** (`theorem_4_1`, `theorem_1_3`): combines Lemma 4.8
  (`lemma_4_8_stronglyNonCommutative`, `lemma_4_8_circuit`), Theorem 4.9 (`theorem_4_9`), and
  Theorem 4.10 (`theorem_4_10`) to prove that for every `n ≥ N₀`, there exists an `n × n`
  `0/1`-matrix `A` with exact two zeroes in every row whose complexity over every faithful
  non-commutative semigroup `(S, *)` is `Ω(n * Nat.inverseAckermann n)` (both for
  `binaryLinearOpComplexity` and for `linearOpComplexity`), together with the matching
  `O(n * Nat.inverseAckermann n)` upper bound for every semigroup `(S, *)` and every co-sparse
  matrix `A` via Yao's construction (`yao_matrix_dag`, `yao_matrix_upper`).
- **Joint-hypothesis non-vacuity witnesses** (`nonvacuity_*`): unconditional witnesses under
  standard Lean axioms showing that all headline theorem hypotheses are jointly inhabited by
  non-degenerate mathematical objects.
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits
open Cslib.Circuits.Prefix
open PaperLib.Computability.Circuit

/-! ### Bridging `BinSemigroupCircuit` to `finsetUnionInterp` and Theorem 4.10 -/

private def binProgToPrefix {n : ℕ} :
    ∀ {k : ℕ}, Program semigroupBinarySig n k → Program prefixSignature n k
  | _, .empty => .empty
  | _, .gate p ⟨.mul, wires⟩ => .gate (binProgToPrefix p) ⟨.mul, wires⟩

private def binCircToPrefix {n m : ℕ} (circ : BinSemigroupCircuit n m) :
    Circuit prefixSignature n m where
  size := circ.size
  program := binProgToPrefix circ.program
  outputs := circ.outputs

private theorem binProgToPrefix_trace_finsetUnion {n : ℕ} :
    ∀ {k : ℕ} (p : Program semigroupBinarySig n k) (w : Wire n k),
      (binProgToPrefix p).trace (finsetUnionInterp n) (fun j ↦ {j}) w =
        wordVars (progWireWord p w)
  | _, .empty, .input j => by
    simp [binProgToPrefix, progWireWord_input, wordVars_of]
  | _, .empty, .gate g => g.elim0
  | s + 1, .gate p ⟨.mul, wires⟩, .input j => by
    simp [binProgToPrefix, progWireWord_input, wordVars_of]
  | s + 1, .gate p ⟨.mul, wires⟩, .gate g => by
    refine Fin.lastCases ?_ ?_ g
    · simp only [binProgToPrefix, Program.trace_gate_last]
      change (binProgToPrefix p).trace (finsetUnionInterp n) (fun j ↦ {j}) (wires 0) ∪
          (binProgToPrefix p).trace (finsetUnionInterp n) (fun j ↦ {j}) (wires 1) =
        wordVars (progWireWord (p.gate ⟨.mul, wires⟩) (.gate (Fin.last s)))
      rw [progWireWord_gate_last, wordVars_mul,
        binProgToPrefix_trace_finsetUnion p (wires 0),
        binProgToPrefix_trace_finsetUnion p (wires 1)]
    · intro g'
      simp only [binProgToPrefix]
      change ((binProgToPrefix p).gate _).trace (finsetUnionInterp n) (fun j ↦ {j})
          (Wire.gate g').castSucc =
        wordVars (progWireWord (p.gate ⟨.mul, wires⟩) (Wire.gate g').castSucc)
      rw [Program.trace_gate_castSucc, progWireWord_gate_castSucc]
      exact binProgToPrefix_trace_finsetUnion p (.gate g')

private theorem binCircToPrefix_binaryComplexity {n m : ℕ} (circ : BinSemigroupCircuit n m) :
    binaryComplexity (binCircToPrefix circ) = circ.size := by
  have h : ∀ {k : ℕ} (p : Program semigroupBinarySig n k),
      (binProgToPrefix p).cost (fun | .mul => 1 | .id => 0) = k := by
    intro k p
    induction p with
    | empty => rfl
    | gate q line ih =>
      cases line with
      | mk op wires =>
        cases op
        simp only [binProgToPrefix, Program.cost_gate]
        exact congrArg (· + 1) ih
  exact h circ.program

private theorem rangeSet_eq_Icc {n : ℕ} (q : Range n) :
    rangeSet q = Finset.Icc q.left q.right := by
  ext x
  rw [mem_rangeSet, Finset.mem_Icc]

/-- **Theorem 4.10 (Chazelle–Rosenberg [6])**: There exist absolute constants `C > 0` and `N₀`
such that for every `n ≥ N₀`, there exists a family `qs : Fin n → Range n` of `n` ranges over
`X_sym` (`symCon n`) such that every binary circuit computing `qs` modulo `symCon n` satisfies
`n * Nat.inverseAckermann n ≤ C * circ.size`. -/
theorem theorem_4_10 :
    ∃ C N₀ : ℕ, 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ qs : Fin n → Range n,
        ∀ circ : BinSemigroupCircuit n n,
          ComputesRangesMod circ (symCon n) qs →
          n * Nat.inverseAckermann n ≤ C * circ.size := by
  obtain ⟨C, N₀, hC, hCR⟩ := chazelle_rosenberg_range_circuit_lower_bound
  refine ⟨C, N₀, hC, fun n hn ↦ ?_⟩
  obtain ⟨l, r, hlr, hlb⟩ := hCR n hn
  refine ⟨fun i ↦ ⟨l i, r i, hlr i⟩, fun circ hcirc ↦ ?_⟩
  have heval : (binCircToPrefix circ).eval (finsetUnionInterp n) (fun j ↦ {j}) =
      (fun i ↦ Finset.Icc (l i) (r i)) := by
    funext i
    change (binProgToPrefix circ.program).trace (finsetUnionInterp n) (fun j ↦ {j})
      (circ.outputs i) = Finset.Icc (l i) (r i)
    rw [binProgToPrefix_trace_finsetUnion]
    have hi := hcirc i
    rw [eval_eq_progWireWord, symCon_iff, wordVars_range_word] at hi
    rw [hi, rangeSet_eq_Icc]
  have h1 := hlb (binCircToPrefix circ) heval
  rwa [binCircToPrefix_binaryComplexity] at h1

/-! ### Square Packing with Exact Two Zeroes per Row -/

/-- Square `(m + 2) × (m + 2)` `0/1`-matrix extending `packRangesMatrix qs` by two rows having
zeroes exclusively at columns `0` and `1`. -/
def packSquareRangesMatrix {m : ℕ} (qs : Fin m → Range m) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) Bool :=
  fun i j ↦
    if hi : i.val < m then
      packRangesMatrix qs ⟨i.val, hi⟩ j
    else
      decide (j.val ≠ 0 ∧ j.val ≠ 1)

theorem packSquareRangesMatrix_hasNonemptyRows {m : ℕ} (hm : 1 ≤ m) (qs : Fin m → Range m) :
    HasNonemptyRows (packSquareRangesMatrix qs) := by
  intro i
  by_cases hi : i.val < m
  · obtain ⟨j, hj⟩ := packRangesMatrix_hasNonemptyRows qs ⟨i.val, hi⟩
    refine ⟨j, ?_⟩
    simp only [packSquareRangesMatrix, hi, ↓reduceDIte, hj]
  · refine ⟨⟨2, by omega⟩, ?_⟩
    simp only [packSquareRangesMatrix, hi, ↓reduceDIte]
    simp

theorem packSquareRangesMatrix_rowZeroCount {m : ℕ} (qs : Fin m → Range m) (i : Fin (m + 2)) :
    rowZeroCount (packSquareRangesMatrix qs) i = 2 := by
  by_cases hi : i.val < m
  · have hrow : ∀ j : Fin (m + 2),
        packSquareRangesMatrix qs i j = packRangesMatrix qs ⟨i.val, hi⟩ j := fun j ↦ by
      simp only [packSquareRangesMatrix, hi, ↓reduceDIte]
    have hfilt : (Finset.univ.filter fun j : Fin (m + 2) ↦
        packSquareRangesMatrix qs i j = false) =
        (Finset.univ.filter fun j : Fin (m + 2) ↦
          packRangesMatrix qs ⟨i.val, hi⟩ j = false) := by
      ext j; simp [hrow j]
    rw [rowZeroCount_eq, hfilt, ← rowZeroCount_eq]
    exact packRangesMatrix_rowZeroCount qs ⟨i.val, hi⟩
  · have hfilt : (Finset.univ.filter fun j : Fin (m + 2) ↦
        packSquareRangesMatrix qs i j = false) =
        ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 2))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, packSquareRangesMatrix, hi,
        ↓reduceDIte, decide_eq_false_iff_not, not_and_or, not_not, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
    rw [rowZeroCount_eq, hfilt, Finset.card_pair]
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)

theorem packSquareRangesMatrix_zeroCount {m : ℕ} (qs : Fin m → Range m) :
    zeroCount (packSquareRangesMatrix qs) = 2 * (m + 2) := by
  rw [zeroCount_eq_sum_rowZeroCount]
  simp [packSquareRangesMatrix_rowZeroCount, mul_comm]

private theorem list_eq_of_pairwise_lt_mem {n : ℕ} :
    ∀ (l₁ l₂ : List (Fin n)), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp List.mem_cons_self) (by simp)
  | a :: t₁, b :: t₂, h1, h2, hmem => by
    rw [List.pairwise_cons] at h1 h2
    have hab : a = b := by
      have ha : a ∈ b :: t₂ := (hmem a).mp List.mem_cons_self
      have hb : b ∈ a :: t₁ := (hmem b).mpr List.mem_cons_self
      rcases List.mem_cons.mp ha with rfl | hat
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hbt
        · rfl
        · exact absurd (lt_trans (h2.1 a hat) (h1.1 b hbt)) (lt_irrefl b)
    subst hab
    congr 1
    refine list_eq_of_pairwise_lt_mem t₁ t₂ h1.2 h2.2 fun x ↦ ?_
    have hx := hmem x
    simp only [List.mem_cons] at hx
    constructor
    · intro hxt
      rcases hx.mp (Or.inr hxt) with rfl | h
      · exact absurd (h1.1 x hxt) (lt_irrefl x)
      · exact h
    · intro hxt
      rcases hx.mpr (Or.inr hxt) with rfl | h
      · exact absurd (h2.1 x hxt) (lt_irrefl x)
      · exact h

private theorem restrictSquareCircuit_computes {m : ℕ} (hm : 1 ≤ m) (qs : Fin m → Range m)
    {c : Con (FreeSemigroup (Fin (m + 2)))}
    (circ : BinSemigroupCircuit (m + 2) (m + 2))
    (hcirc : ComputesMatrixMod circ c (packSquareRangesMatrix qs)
      (packSquareRangesMatrix_hasNonemptyRows hm qs)) :
    let circ' : BinSemigroupCircuit (m + 2) m :=
      { size := circ.size
        program := circ.program
        outputs := fun i ↦ circ.outputs ⟨i.val, by omega⟩ }
    ComputesMatrixMod circ' c (packRangesMatrix qs) (packRangesMatrix_hasNonemptyRows qs) := by
  intro circ' i
  have hi := hcirc ⟨i.val, by omega⟩
  have hrow_eq :
      rowWord (packSquareRangesMatrix qs) ⟨i.val, by omega⟩
        (packSquareRangesMatrix_hasNonemptyRows hm qs ⟨i.val, by omega⟩) =
      rowWord (packRangesMatrix qs) i (packRangesMatrix_hasNonemptyRows qs i) := by
    apply wordList_injective
    rw [rowWord_eq, rowWord_eq, wordList_freeSemigroupOfList, wordList_freeSemigroupOfList]
    refine list_eq_of_pairwise_lt_mem _ _ (rowTrueList_pairwise_lt _ _)
      (rowTrueList_pairwise_lt _ _) fun j ↦ ?_
    rw [mem_rowTrueList, mem_rowTrueList]
    simp only [packSquareRangesMatrix, i.isLt, ↓reduceDIte]
  rw [← hrow_eq]
  exact hi

private theorem inverseAckermann_add_two_le_two_mul {m : ℕ} (hm : 2 ≤ m) :
    Nat.inverseAckermann (m + 2) ≤ 2 * Nat.inverseAckermann m := by
  let k := Nat.inverseAckermann m
  have hk1 : 1 ≤ k := Nat.one_le_inverseAckermann m
  have hlog : Nat.log 2 m + 1 < Nat.ackermann k 1 :=
    Nat.log_add_one_lt_ackermann_inverseAckermann m
  have hle_mul : m + 2 ≤ 2 * m := by omega
  have hlog_add : Nat.log 2 (m + 2) ≤ Nat.log 2 m + 1 := by
    calc
      Nat.log 2 (m + 2) ≤ Nat.log 2 (2 * m) := Nat.log_mono_right hle_mul
      _ = Nat.log 2 m + 1 := by rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
  have hack_lt : Nat.ackermann k 1 < Nat.ackermann (k + 1) 1 :=
    Nat.ackermann_lt_succ_left k (le_refl 1)
  have hle_succ : Nat.inverseAckermann (m + 2) ≤ k + 1 :=
    (Nat.inverseAckermann_le_iff (by omega : 1 ≤ k + 1)).mpr (by omega)
  omega

/-! ### Theorem 4.1 and Theorem 1.3 -/

/-- **Theorem 4.1 (Theorem 1.3 restated)**:
1. **Lower bound (`Ω(n α(n))`)**: There exist absolute constants `C > 0` and `N₀` such that for
   every `n ≥ N₀`, there exists an `n × n` `0/1`-matrix `A` with nonempty rows and exact two zeroes
   in every row (`∀ i, rowZeroCount A i = 2`) such that for every faithful non-commutative
   semigroup `(S, *)` (`IsFaithfulNonCommutative S`), both the binary gate complexity
   `binaryLinearOpComplexity S A hA` and the general DAG wire complexity `linearOpComplexity S A hA`
   satisfy `n * Nat.inverseAckermann n ≤ C * binaryLinearOpComplexity S A hA` and
   `n * Nat.inverseAckermann n ≤ C * linearOpComplexity S A hA`.
2. **Matching upper bound (`O(n α(n))`)**: For every `n`, every `n × n` `0/1`-matrix `A` with
   nonempty rows and `zeroCount A ≤ c * n` (in particular any matrix with exact two zeroes in every
   row, `c = 2`), and every semigroup `(S, *)`, `A x` is computable by both a `BinSemigroupCircuit`
   and a `SemigroupDAGCircuit` of size at most
   `32 * n + (2 * Nat.inverseAckermann n + 8) * (c + 1) * n`. -/
theorem theorem_4_1 :
    (∃ C N₀ : ℕ, 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ (A : Matrix (Fin n) (Fin n) Bool) (hA : HasNonemptyRows A),
        (∀ i : Fin n, rowZeroCount A i = 2) ∧
        ∀ (S : Type*) [Semigroup S], IsFaithfulNonCommutative S →
          n * Nat.inverseAckermann n ≤ C * binaryLinearOpComplexity S A hA ∧
          n * Nat.inverseAckermann n ≤ C * linearOpComplexity S A hA) ∧
    (∀ {n c : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (hA : HasNonemptyRows A),
      zeroCount A ≤ c * n →
      ∀ (S : Type*) [Semigroup S],
        binaryLinearOpComplexity S A hA ≤
          32 * n + (2 * Nat.inverseAckermann n + 8) * (c + 1) * n ∧
        linearOpComplexity S A hA ≤
          32 * n + (2 * Nat.inverseAckermann n + 8) * (c + 1) * n) := by
  constructor
  · obtain ⟨C, N₀, hC, h410⟩ := theorem_4_10
    refine ⟨4 * C, max (N₀ + 2) 4, by omega, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm2 : 2 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    obtain ⟨qs, hqs⟩ := h410 m (by omega)
    let A := packSquareRangesMatrix qs
    let hA := packSquareRangesMatrix_hasNonemptyRows hm1 qs
    refine ⟨A, hA, packSquareRangesMatrix_rowZeroCount qs, fun S _ hFaith ↦ ?_⟩
    have hbin : ∀ circ : BinSemigroupCircuit (m + 2) (m + 2),
        circ.ComputesMatrix (S := S) A hA →
        (m + 2) * Nat.inverseAckermann (m + 2) ≤ 4 * C * circ.size := by
      intro circ hcirc
      have hmod : ComputesMatrixMod circ (semigroupIdentCon S (m + 2)) A hA :=
        (computesMatrix_iff_computesMatrixMod circ A hA).mp hcirc
      have hidem_mod : ComputesMatrixMod circ (idempotentQuot (semigroupIdentCon S (m + 2))) A hA :=
        lemma_4_8_circuit (semigroupIdentCon S (m + 2)) A hA circ hmod
      have hstrong : IsStronglyNonCommutative (idempotentQuot (semigroupIdentCon S (m + 2))) :=
        lemma_4_8_stronglyNonCommutative (hFaith.stronglyNonCommutative (m + 2))
      have hidem : IsIdempotentCon (idempotentQuot (semigroupIdentCon S (m + 2))) :=
        isIdempotentCon_idempotentQuot (semigroupIdentCon S (m + 2))
      let circ' : BinSemigroupCircuit (m + 2) m :=
        { size := circ.size
          program := circ.program
          outputs := fun i ↦ circ.outputs ⟨i.val, by omega⟩ }
      have hcirc' : ComputesMatrixMod circ' (idempotentQuot (semigroupIdentCon S (m + 2)))
          (packRangesMatrix qs) (packRangesMatrix_hasNonemptyRows qs) :=
        restrictSquareCircuit_computes hm1 qs circ hidem_mod
      obtain ⟨rc, hrc_sz, hrc_comp⟩ :=
        theorem_4_9_range_of_matrix hstrong hidem qs circ' hcirc'
      have hlb := hqs rc hrc_comp
      have ha : Nat.inverseAckermann (m + 2) ≤ 2 * Nat.inverseAckermann m :=
        inverseAckermann_add_two_le_two_mul hm2
      have hm_le : m + 2 ≤ 2 * m := by omega
      calc
        (m + 2) * Nat.inverseAckermann (m + 2)
            ≤ (2 * m) * (2 * Nat.inverseAckermann m) := Nat.mul_le_mul hm_le ha
        _ = 4 * (m * Nat.inverseAckermann m) := by ring
        _ ≤ 4 * (C * rc.size) := Nat.mul_le_mul_left 4 hlb
        _ = 4 * C * rc.size := by ring
        _ ≤ 4 * C * circ.size := Nat.mul_le_mul_left (4 * C) hrc_sz
    obtain ⟨circ_opt, hopt_comp, hopt_sz⟩ :=
      exists_binSemigroupCircuit_eq_binaryLinearOpComplexity S A hA
    have hbin_lb : (m + 2) * Nat.inverseAckermann (m + 2) ≤
        4 * C * binaryLinearOpComplexity S A hA := by
      rw [← hopt_sz]
      exact hbin circ_opt hopt_comp
    exact ⟨hbin_lb, hbin_lb.trans (Nat.mul_le_mul_left (4 * C)
      (binaryLinearOpComplexity_le_linearOpComplexity S A hA))⟩
  · intro n c A hA hz S _
    obtain ⟨D, _, hD_sz, hD_comp⟩ := yao_matrix_dag A hA
    obtain ⟨circ, hcirc_sz, hcirc_comp⟩ := yao_matrix_upper A hA
    have hzn : zeroCount A + n ≤ (c + 1) * n := by
      calc
        zeroCount A + n ≤ c * n + n := Nat.add_le_add_right hz n
        _ = (c + 1) * n := by ring
    have hbound : 32 * n + (2 * Nat.inverseAckermann n + 8) * (zeroCount A + n) ≤
        32 * n + (2 * Nat.inverseAckermann n + 8) * (c + 1) * n := by
      rw [mul_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hzn) _
    exact ⟨(binaryLinearOpComplexity_le_of_circuit circ (hcirc_comp S)).trans
        (hcirc_sz.trans hbound),
      (linearOpComplexity_le_of_circuit D (hD_comp S)).trans (hD_sz.trans hbound)⟩

/-- **Theorem 1.3**: Alias of `theorem_4_1` matching the Introduction numbering. -/
theorem theorem_1_3 :
    (∃ C N₀ : ℕ, 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ (A : Matrix (Fin n) (Fin n) Bool) (hA : HasNonemptyRows A),
        (∀ i : Fin n, rowZeroCount A i = 2) ∧
        ∀ (S : Type*) [Semigroup S], IsFaithfulNonCommutative S →
          n * Nat.inverseAckermann n ≤ C * binaryLinearOpComplexity S A hA ∧
          n * Nat.inverseAckermann n ≤ C * linearOpComplexity S A hA) ∧
    (∀ {n c : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (hA : HasNonemptyRows A),
      zeroCount A ≤ c * n →
      ∀ (S : Type*) [Semigroup S],
        binaryLinearOpComplexity S A hA ≤
          32 * n + (2 * Nat.inverseAckermann n + 8) * (c + 1) * n ∧
        linearOpComplexity S A hA ≤
          32 * n + (2 * Nat.inverseAckermann n + 8) * (c + 1) * n) :=
  theorem_4_1

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

private def complId4 : Matrix (Fin 4) (Fin 4) Bool :=
  fun i j ↦ decide (i ≠ j)

private def twoZeroMat4 : Matrix (Fin 4) (Fin 4) Bool :=
  fun i j ↦ decide (j.val ≠ i.val ∧ j.val ≠ (i.val + 1) % 4)

/-- Non-vacuity witness for **Theorem 1.1 / 3.1** and **Corollary 1.2 / 3.2** on the non-degenerate
`4 × 4` complement of the identity matrix over `ℕ` (under standard Lean axioms). -/
theorem nonvacuity_commutative_headlines :
    ∃ (A : Matrix (Fin 4) (Fin 4) Bool) (hA : HasNonemptyRows A)
      (zeroes : List (Fin 4 × Fin 4)),
      zeroes.Nodup ∧
      (∀ i j, (i, j) ∈ zeroes ↔ A i j = false) ∧
      4 ≤ zeroCount A ∧
      zeroCount A ≤ 1 * 4 ∧
      (∃ C : SemigroupDAGCircuit 4 4,
        C.wireSize ≤ 494 * zeroCount A ∧
        C.ComputesMatrix (S := ℕ) A hA) ∧
      ((mulMatrixDet A (1 : Matrix (Fin 4) (Fin 4) ℕ)).ret =
        (A.map fun b ↦ if b then (1 : ℕ) else 0) * (1 : Matrix (Fin 4) (Fin 4) ℕ)) := by
  have hA : HasNonemptyRows complId4 := fun i ↦ by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  let zeroes : List (Fin 4 × Fin 4) := [(0, 0), (1, 1), (2, 2), (3, 3)]
  have hnd : zeroes.Nodup := by decide
  have hz_mem : ∀ i j : Fin 4, (i, j) ∈ zeroes ↔ complId4 i j = false := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hzc : zeroCount complId4 = 4 := by
    rw [zeroCount_eq_sum_rowZeroCount]
    simp only [rowZeroCount_eq]
    decide
  have h11 := theorem_1_1.{0, 0, 0} complId4 hA (by omega) zeroes hnd hz_mem
  have h12 := corollary_1_2 complId4 (c := 1) (by omega) (1 : Matrix (Fin 4) (Fin 4) ℕ)
  obtain ⟨hregD, hDsz, _, hDc⟩ := h11.2.2
  exact ⟨complId4, hA, zeroes, hnd, hz_mem, by omega, by omega,
    ⟨_, hDsz, hDc ℕ⟩, h12.1⟩

/-- Non-vacuity witness for **Lemma 3.4** on a `4 × 4` matrix with exact `2` zeroes in every row
(under standard Lean axioms). -/
theorem nonvacuity_lemma_3_4 :
    ∃ (A : Matrix (Fin 4) (Fin 4) Bool) (hA : HasNonemptyRows A),
      (∀ i : Fin 4, rowZeroCount A i = 2) ∧
      ∃ C : SemigroupDAGCircuit 4 4,
        C.wireSize ≤ 144 ∧ C.ComputesMatrix (S := ℕ) A hA := by
  have hA : HasNonemptyRows twoZeroMat4 := fun i ↦ by
    fin_cases i
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  have hz2 : ∀ i : Fin 4, rowZeroCount twoZeroMat4 i = 2 := by
    intro i; rw [rowZeroCount_eq]; fin_cases i <;> decide
  obtain ⟨C, _, hsz, hcomp⟩ := lemma_3_4_dag twoZeroMat4 hA (fun i ↦ le_of_eq (hz2 i))
  exact ⟨twoZeroMat4, hA, hz2, C, by omega, hcomp ℕ⟩

/-- Non-vacuity witness for the faithful non-commutative hypothesis of **Theorem 4.1 / 1.3** and
the bidirectional **Theorem 4.9**: `FreeSemigroup (Fin 2)` is genuinely non-commutative,
nontrivial, and faithful non-commutative, and `packSquareRangesMatrix` realizes exact two zeroes
per row on `n = 4` (under standard Lean axioms). -/
theorem nonvacuity_noncommutative_hypotheses :
    IsFaithfulNonCommutative (FreeSemigroup (Fin 2)) ∧
    FreeSemigroup.of (0 : Fin 2) * FreeSemigroup.of (1 : Fin 2) ≠
      FreeSemigroup.of (1 : Fin 2) * FreeSemigroup.of (0 : Fin 2) ∧
    ∃ (qs : Fin 2 → Range 2),
      HasNonemptyRows (packSquareRangesMatrix qs) ∧
      (∀ i : Fin 4, rowZeroCount (packSquareRangesMatrix qs) i = 2) := by
  refine ⟨freeSemigroup_two_faithful_nonCommutative, ?_,
    fun i ↦ ⟨0, i, Nat.zero_le _⟩,
    packSquareRangesMatrix_hasNonemptyRows (by omega) _,
    packSquareRangesMatrix_rowZeroCount _⟩
  intro h
  have hwl := congrArg wordList h
  simp [wordList_mul, wordList_of] at hwl

end Papers.toc_v021a009
