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


public import Cslib.Algorithms.Lean.TimeM
public import Papers.toc_v021a009.BinaryConversion
public import Papers.toc_v021a009.CommutativeGreedy
public import Papers.toc_v021a009.CommutativeRand
public import Papers.toc_v021a009.Defs
public import Papers.toc_v021a009.LongRange
public import Papers.toc_v021a009.SmallZeros
public import Papers.toc_v021a009.TwoZeros
public import Papers.toc_v021a009.WireReversal
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Commutative Linear Operators and Matrix Multiplication (Theorem 1.1 / 3.1, Corollary 1.2 / 3.2)

This module completes Section 3 of Kulikov–Mikhailin–Mokhov–Podolskii (*Complexity of Linear
Operators*, Theory of Computing, Vol. 21, Article 9, 2025, `doi:10.4086/toc.2025.v021a009`):

- **Lemma 3.6** (`lemma36RandBuild`, `lemma_3_6_rand`, `lemma_3_6`): combines the randomized
  `O(n + z)`-time algorithm (failure fraction `≤ 4 * L^5 / n`) and deterministic `O(n log^4 n)`-time
  algorithm (`lemma_3_6_det`) for `m × n` matrices (`m ≤ n`) with `≤ log n` zeroes per row.
- **Theorem 3.1 / Theorem 1.1** (`theorem31DetBuild`, `theorem31RandBuild`, `theorem_3_1`,
  `theorem_1_1`): splits rows at `L = max 1 (Nat.log 2 n)` zeroes, handles high-zero rows via
  transpose + Alon–Schieber (`alonSchieberMatrixDAG`) + wire reversal (`observation_2_1`), and
  low-zero rows via Lemma 3.6, yielding regular circuits of linear size `O(n + z)` (`O(z)` for
  `z = Ω(n)`) computing `A x` over every commutative semigroup, plus randomized `O(z)`-time and
  deterministic `O(z + n log^4 n)`-time constructions.
- **Corollary 3.2 / Corollary 1.2** (`RegularDAGOpt.evalAddTime`, `mulMatrixDet`, `corollary_3_2`,
  `corollary_1_2`): deterministic `O(n^2)`-time multiplication of a `0/1`-matrix `A` with `O(n)`
  zeroes by an arbitrary `n × n` matrix `B` over any semiring `S`.
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits Cslib.Algorithms.Lean

/-! ## Randomized Algorithm for Lemma 3.6 -/

/-- Randomized `TimeM ℕ` algorithm for Lemma 3.6 parameterized by a random column permutation
`σ : Equiv.Perm (Fin n)`. Always finishes in `O(n + z)` ticks, and outputs a regular circuit for
`A` of wire size `≤ 13 * n + 4 * (z + m)` whenever `shortRangeTotalLen (A.submatrix id σ) L ≤ n`. -/
noncomputable def lemma36RandBuild {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (zeroes : List (Fin m × Fin n)) (σ : Equiv.Perm (Fin n)) : TimeM ℕ (RegularDAGOpt n m) := do
  let L := max 1 (Nat.log 2 n)
  TimeM.tick n
  let _ ← longRangeBuild n
  TimeM.tick (2 * n + 3 * zeroes.length + 2 * m)
  if shortRangeTotalLen (A.submatrix id σ) L ≤ n then
    TimeM.tick (shortRangeTotalLen (A.submatrix id σ) L + 4 * (zeroes.length + m))
    pure (Classical.choose (regularDAGOpt_of_perm A σ))
  else
    TimeM.tick n
    pure (RegularDAGOpt.allZero n m)

theorem lemma_3_6_rand {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hm : m ≤ n) (hrow : ∀ i, rowZeroCount A i ≤ max 1 (Nat.log 2 n))
    (zeroes : List (Fin m × Fin n)) (hnd : zeroes.Nodup)
    (hzeroes : ∀ i j, (i, j) ∈ zeroes ↔ A i j = false) :
    let L := max 1 (Nat.log 2 n)
    let Bad : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun σ ↦ n ≤ L * shortRangeTotalLen (A.submatrix id σ) L
    Bad.card * n ≤ 4 * L ^ 5 * Nat.factorial n ∧
    (∀ σ : Equiv.Perm (Fin n),
      (lemma36RandBuild A zeroes σ).time ≤ 10 * n + 7 * zeroCount A + 6 * m) ∧
    (∀ σ : Equiv.Perm (Fin n), σ ∉ Bad →
      (lemma36RandBuild A zeroes σ).ret.IsRegularFor A ∧
      (lemma36RandBuild A zeroes σ).ret.wireSize ≤ 13 * n + 4 * (zeroCount A + m)) := by
  classical
  dsimp only
  set L := max 1 (Nat.log 2 n)
  have hLpos : 1 ≤ L := le_max_left 1 _
  have hz_len : zeroes.length = zeroCount A := by
    rw [← List.toFinset_card_of_nodup hnd, zeroCount_eq_sum_rowZeroCount]
    have hcard : zeroes.toFinset.card =
        (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = false).card := by
      congr 1; ext ⟨i, j⟩; simp [hzeroes]
    rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rowZeroCount_eq, Finset.card_filter]
  refine ⟨card_bad_perms_le A hm hrow, fun σ ↦ ?_, fun σ hgood ↦ ?_⟩
  · dsimp only [lemma36RandBuild]
    have hlr := longRangeBuild_time n
    split_ifs with hs
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      omega
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hgood
    have hs_le : shortRangeTotalLen (A.submatrix id σ) (max 1 (Nat.log 2 n)) ≤ n := by
      have hmul : 1 * shortRangeTotalLen (A.submatrix id σ) L ≤
          L * shortRangeTotalLen (A.submatrix id σ) L := Nat.mul_le_mul_right _ hLpos
      change shortRangeTotalLen (A.submatrix id σ) L ≤ n
      omega
    have hret : (lemma36RandBuild A zeroes σ).ret =
        Classical.choose (regularDAGOpt_of_perm A σ) := by
      simp only [lemma36RandBuild, TimeM.ret_bind, hs_le, ↓reduceIte, TimeM.ret_pure]
    have hspec := Classical.choose_spec (regularDAGOpt_of_perm A σ)
    rw [hret]
    exact ⟨hspec.1, by have := hspec.2; omega⟩

/-- **Lemma 3.6**: Complete statement for `m × n` `0/1`-matrices (`m ≤ n`) with at most
`L = max 1 (Nat.log 2 n)` zeroes per row, combining circuit existence, the randomized `O(n + z)`
algorithm (`O(z)` when `z = Ω(n)`) with failure fraction `≤ 4 * L^5 / n`, and the deterministic
`O(n * L^4)` algorithm. -/
theorem lemma_3_6 {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hm : m ≤ n) (hrow : ∀ i, rowZeroCount A i ≤ max 1 (Nat.log 2 n))
    (zeroes : List (Fin m × Fin n)) (hnd : zeroes.Nodup)
    (hzeroes : ∀ i j, (i, j) ∈ zeroes ↔ A i j = false) :
    let L := max 1 (Nat.log 2 n)
    (∃ C : RegularDAGOpt n m,
      C.IsRegularFor A ∧ C.wireSize ≤ 464 * n + 22 * zeroCount A + 6 * m) ∧
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        n ≤ L * shortRangeTotalLen (A.submatrix id σ) L).card * n ≤
      4 * L ^ 5 * Nat.factorial n ∧
     (∀ σ : Equiv.Perm (Fin n),
       (lemma36RandBuild A zeroes σ).time ≤ 10 * n + 7 * zeroCount A + 6 * m) ∧
     (∀ σ : Equiv.Perm (Fin n),
       L * shortRangeTotalLen (A.submatrix id σ) L < n →
       (lemma36RandBuild A zeroes σ).ret.IsRegularFor A ∧
       (lemma36RandBuild A zeroes σ).ret.wireSize ≤ 13 * n + 4 * (zeroCount A + m))) ∧
    ((lemma36DetBuild A zeroes).ret.IsRegularFor A ∧
     (lemma36DetBuild A zeroes).ret.wireSize ≤ 464 * n + 22 * zeroCount A + 6 * m ∧
     (lemma36DetBuild A zeroes).time ≤ 500 * n * L ^ 4 + 1200 * n) := by
  have hdet := lemma_3_6_det A hm hrow zeroes hnd hzeroes
  have hrand := lemma_3_6_rand A hm hrow zeroes hnd hzeroes
  refine ⟨⟨(lemma36DetBuild A zeroes).ret, hdet.1, hdet.2.1⟩, ?_, hdet⟩
  refine ⟨hrand.1, hrand.2.1, fun σ hlt ↦ hrand.2.2 σ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  exact hlt

/-! ## High-Zero Rows via Transpose, Alon–Schieber, and Wire Reversal -/

private theorem finPartitionEquiv {m : ℕ} (p : Fin m → Prop) :
    ∃ (m₁ m₂ : ℕ) (e : Fin m ≃ Fin m₁ ⊕ Fin m₂),
      (∀ i₁, p (e.symm (.inl i₁))) ∧ (∀ i₂, ¬ p (e.symm (.inr i₂))) := by
  classical
  let e₁ := Fintype.equivFin { i : Fin m // p i }
  let e₂ := Fintype.equivFin { i : Fin m // ¬ p i }
  let e : Fin m ≃ Fin (Fintype.card { i : Fin m // p i }) ⊕
      Fin (Fintype.card { i : Fin m // ¬ p i }) :=
    (Equiv.sumCompl p).symm.trans (Equiv.sumCongr e₁ e₂)
  refine ⟨_, _, e, fun i₁ ↦ (e₁.symm i₁).2, fun i₂ ↦ (e₂.symm i₂).2⟩

private theorem zeroCount_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    zeroCount A.transpose = zeroCount A := by
  simp only [zeroCount_eq_sum_rowZeroCount, rowZeroCount_eq, Matrix.transpose_apply]
  trans ∑ j : Fin n, ∑ i : Fin m, if A i j = false then 1 else 0
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm

/-- Regular circuit construction for any `k × n` matrix via transpose + Alon–Schieber + wire
reversal (Observation 2.1), handling all-zero rows and columns cleanly. -/
theorem transposeAlonSchieberOpt {k n : ℕ} (A : Matrix (Fin k) (Fin n) Bool) :
    ∃ C : RegularDAGOpt n k,
      C.IsRegularFor A ∧
      C.wireSize ≤ 2 * k * Nat.clog 2 k + 2 * (zeroCount A + n) := by
  classical
  obtain ⟨k_ne, k_z, eR, hR_ne, hR_z⟩ :=
    finPartitionEquiv (fun i : Fin k ↦ ∃ j : Fin n, A i j = true)
  have hk_sum : k_ne + k_z = k := by
    have h := Fintype.card_congr eR
    simp only [Fintype.card_fin, Fintype.card_sum] at h
    omega
  let Ane : Matrix (Fin k_ne) (Fin n) Bool := fun i j ↦ A (eR.symm (.inl i)) j
  let Az : Matrix (Fin k_z) (Fin n) Bool := fun i j ↦ A (eR.symm (.inr i)) j
  obtain ⟨n_ne, n_z, eC, hC_ne, hC_z⟩ :=
    finPartitionEquiv (fun j : Fin n ↦ ∃ i : Fin k_ne, Ane i j = true)
  have hn_sum : n_ne + n_z = n := by
    have h := Fintype.card_congr eC
    simp only [Fintype.card_fin, Fintype.card_sum] at h
    omega
  let B : Matrix (Fin k_ne) (Fin n_ne) Bool := fun i j ↦ Ane i (eC.symm (.inl j))
  have hBT_ne : HasNonemptyRows B.transpose := fun j ↦ by
    obtain ⟨i, hi⟩ := hC_ne j
    exact ⟨i, hi⟩
  have hB_ne : HasNonemptyRows B := fun i ↦ by
    obtain ⟨j, hj⟩ := hR_ne i
    cases he : eC j with
    | inl j₁ =>
      have hj' : eC.symm (.inl j₁) = j := by rw [← he, Equiv.symm_apply_apply]
      exact ⟨j₁, by dsimp only [B, Ane]; rw [hj']; exact hj⟩
    | inr j₂ =>
      have hj' : eC.symm (.inr j₂) = j := by rw [← he, Equiv.symm_apply_apply]
      exfalso
      exact hC_z j₂ ⟨i, by dsimp only [Ane]; rw [hj']; exact hj⟩
  obtain ⟨D, hD_reg, hD_sz, _⟩ := alonSchieberMatrixDAG.{0} B.transpose hBT_ne
  obtain ⟨D', hD'_reg, hD'_sz⟩ := SemigroupDAGCircuit.observation_2_1 hD_reg hB_ne
  have hD'_regB : D'.IsRegularFor B := by
    simpa [Matrix.transpose_transpose] using hD'_reg
  let C_ne_cne : RegularDAGOpt n_ne k_ne := RegularDAGOpt.ofSemigroupDAG D'
  let C_ne_cz : RegularDAGOpt n_z k_ne := RegularDAGOpt.allZero n_z k_ne
  let C_ne : RegularDAGOpt n k_ne := RegularDAGOpt.colUnion eC C_ne_cne C_ne_cz
  let C_z : RegularDAGOpt n k_z := RegularDAGOpt.allZero n k_z
  let C : RegularDAGOpt n k := RegularDAGOpt.rowUnion eR C_ne C_z
  refine ⟨C, ?_, ?_⟩
  · refine RegularDAGOpt.isRegularFor_rowUnion eR A C_ne C_z ?_ ?_
    · refine RegularDAGOpt.isRegularFor_colUnion eC Ane C_ne_cne C_ne_cz ?_ ?_
      · exact RegularDAGOpt.isRegularFor_ofSemigroupDAG D' B hD'_regB
      · refine RegularDAGOpt.isRegularFor_allZero _ fun i j ↦ ?_
        by_contra hne
        have ht : Ane i (eC.symm (.inr j)) = true := Bool.eq_true_of_not_eq_false hne
        exact hC_z j ⟨i, ht⟩
    · refine RegularDAGOpt.isRegularFor_allZero Az fun i j ↦ ?_
      by_contra hne
      have ht : A (eR.symm (.inr i)) j = true := Bool.eq_true_of_not_eq_false hne
      exact hR_z i ⟨j, ht⟩
  · have hsz : C.wireSize = D'.wireSize := by
      simp only [C, C_ne, C_z, C_ne_cne, C_ne_cz, RegularDAGOpt.wireSize_rowUnion,
        RegularDAGOpt.wireSize_colUnion, RegularDAGOpt.wireSize_allZero,
        RegularDAGOpt.wireSize_ofSemigroupDAG, add_zero]
    have hzB_le : zeroCount B ≤ zeroCount A := by
      have h1 : zeroCount B ≤ zeroCount Ane := by
        simp only [zeroCount_eq_sum_rowZeroCount]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [rowZeroCount_eq, rowZeroCount_eq]
        refine Finset.card_le_card_of_injOn (fun j ↦ eC.symm (.inl j)) ?_ ?_
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, hj.2⟩
        · intro j₁ _ j₂ _ h
          exact Sum.inl.inj (eC.symm.injective h)
      have h2 : zeroCount Ane ≤ zeroCount A := by
        simp only [zeroCount_eq_sum_rowZeroCount]
        let f : Fin k_ne ⊕ Fin k_z → ℕ :=
          Sum.elim (fun i₁ ↦ rowZeroCount A (eR.symm (.inl i₁)))
            (fun i₂ ↦ rowZeroCount A (eR.symm (.inr i₂)))
        have hf : ∑ x, f x =
            (∑ i₁ : Fin k_ne, rowZeroCount A (eR.symm (.inl i₁))) +
              (∑ i₂ : Fin k_z, rowZeroCount A (eR.symm (.inr i₂))) :=
          Fintype.sum_sum_type f
        have hsum : ∑ i : Fin k, rowZeroCount A i =
            (∑ i₁ : Fin k_ne, rowZeroCount A (eR.symm (.inl i₁))) +
              (∑ i₂ : Fin k_z, rowZeroCount A (eR.symm (.inr i₂))) := by
          rw [← hf]
          refine Fintype.sum_equiv eR _ f fun i ↦ ?_
          cases he : eR i with
          | inl i₁ =>
            have hi : eR.symm (.inl i₁) = i := by rw [← he, Equiv.symm_apply_apply]
            simp [f, hi]
          | inr i₂ =>
            have hi : eR.symm (.inr i₂) = i := by rw [← he, Equiv.symm_apply_apply]
            simp [f, hi]
        have hAne : ∑ i : Fin k_ne, rowZeroCount Ane i =
            ∑ i₁ : Fin k_ne, rowZeroCount A (eR.symm (.inl i₁)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [rowZeroCount_eq, rowZeroCount_eq]
        rw [hAne, hsum]
        exact Nat.le_add_right _ _
      exact h1.trans h2
    have hclog : Nat.clog 2 k_ne ≤ Nat.clog 2 k := Nat.clog_mono_right 2 (by omega)
    have hmul : 2 * k_ne * Nat.clog 2 k_ne ≤ 2 * k * Nat.clog 2 k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hclog
    rw [hsz]
    have hzt := zeroCount_transpose B
    omega

/-- Auxiliary: `Nat.clog 2 k ≤ 2 * max 1 (Nat.log 2 n)` whenever `k ≤ n`. -/
private theorem clog_le_two_max_log {k n : ℕ} (hk : k ≤ n) :
    Nat.clog 2 k ≤ 2 * max 1 (Nat.log 2 n) := by
  have h1 : Nat.clog 2 k ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hk
  have h2 : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr
      (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n))
  have h3 : Nat.log 2 n + 1 ≤ 2 * max 1 (Nat.log 2 n) := by
    have := le_max_left 1 (Nat.log 2 n)
    have := le_max_right 1 (Nat.log 2 n)
    omega
  omega

/-- Partition a deduplicated list of matrix zeroes according to a row equivalence
`eR : Fin m ≃ Fin m₀ ⊕ Fin m₁`. -/
private def splitZeroes {m m₀ m₁ n : ℕ} (eR : Fin m ≃ Fin m₀ ⊕ Fin m₁)
    (zeroes : List (Fin m × Fin n)) :
    List (Fin m₀ × Fin n) × List (Fin m₁ × Fin n) :=
  (zeroes.filterMap fun p ↦
      match eR p.1 with
      | .inl i₀ => some (i₀, p.2)
      | .inr _ => none,
   zeroes.filterMap fun p ↦
      match eR p.1 with
      | .inl _ => none
      | .inr i₁ => some (i₁, p.2))

private theorem splitZeroes_spec {m m₀ m₁ n : ℕ} (eR : Fin m ≃ Fin m₀ ⊕ Fin m₁)
    (A : Matrix (Fin m) (Fin n) Bool) (zeroes : List (Fin m × Fin n))
    (hnd : zeroes.Nodup) (hzeroes : ∀ i j, (i, j) ∈ zeroes ↔ A i j = false) :
    let zs := splitZeroes eR zeroes
    zs.1.Nodup ∧ zs.2.Nodup ∧
    zs.1.length + zs.2.length = zeroes.length ∧
    (∀ i₀ j, (i₀, j) ∈ zs.1 ↔ A (eR.symm (.inl i₀)) j = false) ∧
    (∀ i₁ j, (i₁, j) ∈ zs.2 ↔ A (eR.symm (.inr i₁)) j = false) := by
  have hmem1 : ∀ i₀ j, (i₀, j) ∈ (splitZeroes eR zeroes).1 ↔ A (eR.symm (.inl i₀)) j = false := by
    intro i₀ j
    simp only [splitZeroes, List.mem_filterMap]
    constructor
    · rintro ⟨⟨i, j'⟩, hmem, hopt⟩
      cases he : eR i with
      | inl i₀' =>
        rw [he] at hopt
        have hp := Option.some.inj hopt
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        have hi : eR.symm (.inl i₀') = i := by rw [← he, Equiv.symm_apply_apply]
        rw [hi]; exact (hzeroes i j').mp hmem
      | inr _ => rw [he] at hopt; cases hopt
    · intro hA
      refine ⟨(eR.symm (.inl i₀), j), (hzeroes _ j).mpr hA, ?_⟩
      simp
  have hmem2 : ∀ i₁ j, (i₁, j) ∈ (splitZeroes eR zeroes).2 ↔ A (eR.symm (.inr i₁)) j = false := by
    intro i₁ j
    simp only [splitZeroes, List.mem_filterMap]
    constructor
    · rintro ⟨⟨i, j'⟩, hmem, hopt⟩
      cases he : eR i with
      | inl _ => rw [he] at hopt; cases hopt
      | inr i₁' =>
        rw [he] at hopt
        have hp := Option.some.inj hopt
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        have hi : eR.symm (.inr i₁') = i := by rw [← he, Equiv.symm_apply_apply]
        rw [hi]; exact (hzeroes i j').mp hmem
    · intro hA
      refine ⟨(eR.symm (.inr i₁), j), (hzeroes _ j).mpr hA, ?_⟩
      simp
  have hnd_fm : ∀ {α β : Type} (l : List α) (f : α → Option β),
      l.Nodup → (∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) →
      (l.filterMap f).Nodup := by
    intro α β l f hndl hinj
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hndl
      simp only [List.filterMap_cons]
      cases hfa : f a with
      | none => exact ih hndl.2
      | some b =>
        rw [List.nodup_cons]
        refine ⟨fun hb ↦ ?_, ih hndl.2⟩
        rcases List.mem_filterMap.mp hb with ⟨a', ha', hfa'⟩
        have heq : a = a' := hinj a a' b hfa hfa'
        exact hndl.1 (heq ▸ ha')
  have hnd1 : (splitZeroes eR zeroes).1.Nodup := by
    refine hnd_fm zeroes _ hnd fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨i₀, j₀⟩ h1 h2 ↦ ?_
    cases he1 : eR i₁ <;> rw [he1] at h1
    · cases he2 : eR i₂ <;> rw [he2] at h2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
        obtain ⟨hi0, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
        have hi : i₁ = i₂ := eR.injective (by rw [he1, he2, hi0])
        rw [hi]
      · cases h2
    · cases h1
  have hnd2 : (splitZeroes eR zeroes).2.Nodup := by
    refine hnd_fm zeroes _ hnd fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨i₀, j₀⟩ h1 h2 ↦ ?_
    cases he1 : eR i₁ <;> rw [he1] at h1
    · cases h1
    · cases he2 : eR i₂ <;> rw [he2] at h2
      · cases h2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
        obtain ⟨hi0, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
        have hi : i₁ = i₂ := eR.injective (by rw [he1, he2, hi0])
        rw [hi]
  have hlen : (splitZeroes eR zeroes).1.length + (splitZeroes eR zeroes).2.length =
      zeroes.length := by
    have hlen_aux : ∀ l : List (Fin m × Fin n),
        (splitZeroes eR l).1.length + (splitZeroes eR l).2.length = l.length := by
      intro l
      dsimp only [splitZeroes]
      induction l with
      | nil => simp
      | cons p t ih =>
        simp only [List.filterMap_cons, List.length_cons]
        cases eR p.1 <;> dsimp only <;> simp only [List.length_cons] <;> omega
    exact hlen_aux zeroes
  exact ⟨hnd1, hnd2, hlen, hmem1, hmem2⟩

/-! ## Theorem 3.1 / Theorem 1.1: Commutative Linear Operators -/

/-- Deterministic `TimeM ℕ` algorithm for Theorem 3.1 / Theorem 1.1 on any `n × n` `0/1`-matrix `A`
given its sparse zero list `zeroes`. Runs in `O(z + n log^4 n)` time and outputs a regular circuit
`RegularDAGOpt n n` of wire size `≤ 472 * n + 22 * z`. -/
noncomputable def theorem31DetBuild {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (zeroes : List (Fin n × Fin n)) : TimeM ℕ (RegularDAGOpt n n) := by
  classical
  let L := max 1 (Nat.log 2 n)
  let hpart := finPartitionEquiv (fun i : Fin n ↦ L ≤ rowZeroCount A i)
  let k₀ := Classical.choose hpart
  let hpart1 := Classical.choose_spec hpart
  let k₁ := Classical.choose hpart1
  let hpart2 := Classical.choose_spec hpart1
  let eR : Fin n ≃ Fin k₀ ⊕ Fin k₁ := Classical.choose hpart2
  let A₀ : Matrix (Fin k₀) (Fin n) Bool := fun i j ↦ A (eR.symm (.inl i)) j
  let A₁ : Matrix (Fin k₁) (Fin n) Bool := fun i j ↦ A (eR.symm (.inr i)) j
  let zs := splitZeroes eR zeroes
  exact do
    TimeM.tick (zeroes.length + n)
    TimeM.tick (2 * k₀ * Nat.clog 2 k₀ + 2 * (zs.1.length + n))
    let C₀ := Classical.choose (transposeAlonSchieberOpt A₀)
    let C₁ ← lemma36DetBuild A₁ zs.2
    pure (RegularDAGOpt.rowUnion eR C₀ C₁)

/-- Randomized `TimeM ℕ` algorithm for Theorem 3.1 / Theorem 1.1 parameterized by a random column
permutation `σ : Equiv.Perm (Fin n)`. Always finishes in `O(n + z)` ticks (`O(z)` for `z = Ω(n)`)
and outputs a regular circuit of wire size `≤ 21 * n + 6 * z` with failure probability at most
`4 * L^5 / n`. -/
noncomputable def theorem31RandBuild {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (zeroes : List (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) : TimeM ℕ (RegularDAGOpt n n) := by
  classical
  let L := max 1 (Nat.log 2 n)
  let hpart := finPartitionEquiv (fun i : Fin n ↦ L ≤ rowZeroCount A i)
  let k₀ := Classical.choose hpart
  let hpart1 := Classical.choose_spec hpart
  let k₁ := Classical.choose hpart1
  let hpart2 := Classical.choose_spec hpart1
  let eR : Fin n ≃ Fin k₀ ⊕ Fin k₁ := Classical.choose hpart2
  let A₀ : Matrix (Fin k₀) (Fin n) Bool := fun i j ↦ A (eR.symm (.inl i)) j
  let A₁ : Matrix (Fin k₁) (Fin n) Bool := fun i j ↦ A (eR.symm (.inr i)) j
  let zs := splitZeroes eR zeroes
  exact do
    TimeM.tick (zeroes.length + n)
    TimeM.tick (2 * k₀ * Nat.clog 2 k₀ + 2 * (zs.1.length + n))
    let C₀ := Classical.choose (transposeAlonSchieberOpt A₀)
    let C₁ ← lemma36RandBuild A₁ zs.2 σ
    pure (RegularDAGOpt.rowUnion eR C₀ C₁)

theorem theorem31DetBuild_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (zeroes : List (Fin n × Fin n)) (hnd : zeroes.Nodup)
    (hzeroes : ∀ i j, (i, j) ∈ zeroes ↔ A i j = false) :
    let res := theorem31DetBuild A zeroes
    let L := max 1 (Nat.log 2 n)
    res.ret.IsRegularFor A ∧
    res.ret.wireSize ≤ 472 * n + 22 * zeroCount A ∧
    res.time ≤ 500 * n * L ^ 4 + 1205 * n + 7 * zeroCount A := by
  classical
  dsimp only
  set L := max 1 (Nat.log 2 n)
  have hz_len : zeroes.length = zeroCount A := by
    rw [← List.toFinset_card_of_nodup hnd, zeroCount_eq_sum_rowZeroCount]
    have hcard : zeroes.toFinset.card =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 = false).card := by
      congr 1; ext ⟨i, j⟩; simp [hzeroes]
    rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rowZeroCount_eq, Finset.card_filter]
  let hpart := finPartitionEquiv (fun i : Fin n ↦ L ≤ rowZeroCount A i)
  let k₀ := Classical.choose hpart
  let hpart1 := Classical.choose_spec hpart
  let k₁ := Classical.choose hpart1
  let hpart2 := Classical.choose_spec hpart1
  let eR : Fin n ≃ Fin k₀ ⊕ Fin k₁ := Classical.choose hpart2
  have heR := Classical.choose_spec hpart2
  have hk_sum : k₀ + k₁ = n := by
    have h := Fintype.card_congr eR
    simp only [Fintype.card_fin, Fintype.card_sum] at h
    omega
  let A₀ : Matrix (Fin k₀) (Fin n) Bool := fun i j ↦ A (eR.symm (.inl i)) j
  let A₁ : Matrix (Fin k₁) (Fin n) Bool := fun i j ↦ A (eR.symm (.inr i)) j
  let zs := splitZeroes eR zeroes
  obtain ⟨hnd0, hnd1, hlen_zs, hmem0, hmem1⟩ := splitZeroes_spec eR A zeroes hnd hzeroes
  have hz_split : zeroCount A₀ + zeroCount A₁ = zeroCount A := by
    simp only [zeroCount_eq_sum_rowZeroCount]
    let f : Fin k₀ ⊕ Fin k₁ → ℕ :=
      Sum.elim (fun i₀ ↦ rowZeroCount A₀ i₀) (fun i₁ ↦ rowZeroCount A₁ i₁)
    have hf : ∑ x, f x = (∑ i₀ : Fin k₀, rowZeroCount A₀ i₀) +
        (∑ i₁ : Fin k₁, rowZeroCount A₁ i₁) :=
      Fintype.sum_sum_type f
    rw [← hf]
    symm
    refine Fintype.sum_equiv eR _ f fun i ↦ ?_
    cases he : eR i with
    | inl i₀ =>
      have hi : eR.symm (.inl i₀) = i := by rw [← he, Equiv.symm_apply_apply]
      dsimp only [f, Sum.elim_inl]
      rw [rowZeroCount_eq, rowZeroCount_eq]
      simp [A₀, hi]
    | inr i₁ =>
      have hi : eR.symm (.inr i₁) = i := by rw [← he, Equiv.symm_apply_apply]
      dsimp only [f, Sum.elim_inr]
      rw [rowZeroCount_eq, rowZeroCount_eq]
      simp [A₁, hi]
  have hk0_L : k₀ * L ≤ zeroCount A₀ := by
    rw [zeroCount_eq_sum_rowZeroCount]
    calc
      k₀ * L = ∑ _ : Fin k₀, L := by simp
      _ ≤ ∑ i₀ : Fin k₀, rowZeroCount A₀ i₀ := by
        refine Finset.sum_le_sum fun i₀ _ ↦ ?_
        have h : L ≤ rowZeroCount A (eR.symm (.inl i₀)) := heR.1 i₀
        have heq : rowZeroCount A₀ i₀ = rowZeroCount A (eR.symm (.inl i₀)) := by
          rw [rowZeroCount_eq, rowZeroCount_eq]
        rwa [heq]
  have hk0_clog : 2 * k₀ * Nat.clog 2 k₀ ≤ 4 * zeroCount A₀ := by
    rcases Nat.eq_zero_or_pos n with rfl | _
    · have hk0 : k₀ = 0 := by omega
      simp [hk0]
    · have hc := clog_le_two_max_log (k := k₀) (n := n) (by omega)
      calc
        2 * k₀ * Nat.clog 2 k₀ ≤ 2 * k₀ * (2 * L) := Nat.mul_le_mul_left _ hc
        _ = 4 * (k₀ * L) := by ring
        _ ≤ 4 * zeroCount A₀ := Nat.mul_le_mul_left 4 hk0_L
  have hA1_row : ∀ i₁ : Fin k₁, rowZeroCount A₁ i₁ ≤ L := by
    intro i₁
    have h : ¬ L ≤ rowZeroCount A (eR.symm (.inr i₁)) := heR.2 i₁
    have heq : rowZeroCount A₁ i₁ = rowZeroCount A (eR.symm (.inr i₁)) := by
      rw [rowZeroCount_eq, rowZeroCount_eq]
    rw [heq]; omega
  have hC₀ := Classical.choose_spec (transposeAlonSchieberOpt A₀)
  have hC₁ := lemma_3_6_det A₁ (by omega) hA1_row zs.2 hnd1 hmem1
  have hret : (theorem31DetBuild A zeroes).ret =
      RegularDAGOpt.rowUnion eR (Classical.choose (transposeAlonSchieberOpt A₀))
        (lemma36DetBuild A₁ zs.2).ret := by
    simp only [theorem31DetBuild, TimeM.ret_bind, TimeM.ret_pure, L, k₀, k₁, eR, A₀, A₁, zs]
  have htime : (theorem31DetBuild A zeroes).time =
      (zeroes.length + n) + (2 * k₀ * Nat.clog 2 k₀ + 2 * (zs.1.length + n)) +
        (lemma36DetBuild A₁ zs.2).time := by
    simp only [theorem31DetBuild, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      L, k₀, k₁, eR, A₁, zs]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hret]
    exact RegularDAGOpt.isRegularFor_rowUnion eR A _ _ hC₀.1 hC₁.1
  · rw [hret, RegularDAGOpt.wireSize_rowUnion]
    have h0 := hC₀.2
    have h1 := hC₁.2.1
    omega
  · rw [htime]
    have ht1 : (lemma36DetBuild A₁ zs.2).time ≤ 500 * n * L ^ 4 + 1200 * n := hC₁.2.2
    have hzs : zs.1.length + zs.2.length = zeroes.length := hlen_zs
    omega

theorem theorem31RandBuild_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (zeroes : List (Fin n × Fin n)) (hnd : zeroes.Nodup)
    (hzeroes : ∀ i j, (i, j) ∈ zeroes ↔ A i j = false) :
    let L := max 1 (Nat.log 2 n)
    ∃ Bad : Finset (Equiv.Perm (Fin n)),
      Bad.card * n ≤ 4 * L ^ 5 * Nat.factorial n ∧
      (∀ σ : Equiv.Perm (Fin n),
        (theorem31RandBuild A zeroes σ).time ≤ 19 * n + 14 * zeroCount A) ∧
      (∀ σ : Equiv.Perm (Fin n), σ ∉ Bad →
        (theorem31RandBuild A zeroes σ).ret.IsRegularFor A ∧
        (theorem31RandBuild A zeroes σ).ret.wireSize ≤ 21 * n + 6 * zeroCount A) := by
  classical
  dsimp only
  set L := max 1 (Nat.log 2 n)
  have hz_len : zeroes.length = zeroCount A := by
    rw [← List.toFinset_card_of_nodup hnd, zeroCount_eq_sum_rowZeroCount]
    have hcard : zeroes.toFinset.card =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 = false).card := by
      congr 1; ext ⟨i, j⟩; simp [hzeroes]
    rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rowZeroCount_eq, Finset.card_filter]
  let hpart := finPartitionEquiv (fun i : Fin n ↦ L ≤ rowZeroCount A i)
  let k₀ := Classical.choose hpart
  let hpart1 := Classical.choose_spec hpart
  let k₁ := Classical.choose hpart1
  let hpart2 := Classical.choose_spec hpart1
  let eR : Fin n ≃ Fin k₀ ⊕ Fin k₁ := Classical.choose hpart2
  have heR := Classical.choose_spec hpart2
  have hk_sum : k₀ + k₁ = n := by
    have h := Fintype.card_congr eR
    simp only [Fintype.card_fin, Fintype.card_sum] at h
    omega
  let A₀ : Matrix (Fin k₀) (Fin n) Bool := fun i j ↦ A (eR.symm (.inl i)) j
  let A₁ : Matrix (Fin k₁) (Fin n) Bool := fun i j ↦ A (eR.symm (.inr i)) j
  let zs := splitZeroes eR zeroes
  obtain ⟨hnd0, hnd1, hlen_zs, hmem0, hmem1⟩ := splitZeroes_spec eR A zeroes hnd hzeroes
  have hz_split : zeroCount A₀ + zeroCount A₁ = zeroCount A := by
    simp only [zeroCount_eq_sum_rowZeroCount]
    let f : Fin k₀ ⊕ Fin k₁ → ℕ :=
      Sum.elim (fun i₀ ↦ rowZeroCount A₀ i₀) (fun i₁ ↦ rowZeroCount A₁ i₁)
    have hf : ∑ x, f x = (∑ i₀ : Fin k₀, rowZeroCount A₀ i₀) +
        (∑ i₁ : Fin k₁, rowZeroCount A₁ i₁) :=
      Fintype.sum_sum_type f
    rw [← hf]
    symm
    refine Fintype.sum_equiv eR _ f fun i ↦ ?_
    cases he : eR i with
    | inl i₀ =>
      have hi : eR.symm (.inl i₀) = i := by rw [← he, Equiv.symm_apply_apply]
      dsimp only [f, Sum.elim_inl]
      rw [rowZeroCount_eq, rowZeroCount_eq]
      simp [A₀, hi]
    | inr i₁ =>
      have hi : eR.symm (.inr i₁) = i := by rw [← he, Equiv.symm_apply_apply]
      dsimp only [f, Sum.elim_inr]
      rw [rowZeroCount_eq, rowZeroCount_eq]
      simp [A₁, hi]
  have hk0_L : k₀ * L ≤ zeroCount A₀ := by
    rw [zeroCount_eq_sum_rowZeroCount]
    calc
      k₀ * L = ∑ _ : Fin k₀, L := by simp
      _ ≤ ∑ i₀ : Fin k₀, rowZeroCount A₀ i₀ := by
        refine Finset.sum_le_sum fun i₀ _ ↦ ?_
        have h : L ≤ rowZeroCount A (eR.symm (.inl i₀)) := heR.1 i₀
        have heq : rowZeroCount A₀ i₀ = rowZeroCount A (eR.symm (.inl i₀)) := by
          rw [rowZeroCount_eq, rowZeroCount_eq]
        rwa [heq]
  have hk0_clog : 2 * k₀ * Nat.clog 2 k₀ ≤ 4 * zeroCount A₀ := by
    rcases Nat.eq_zero_or_pos n with rfl | _
    · have hk0 : k₀ = 0 := by omega
      simp [hk0]
    · have hc := clog_le_two_max_log (k := k₀) (n := n) (by omega)
      calc
        2 * k₀ * Nat.clog 2 k₀ ≤ 2 * k₀ * (2 * L) := Nat.mul_le_mul_left _ hc
        _ = 4 * (k₀ * L) := by ring
        _ ≤ 4 * zeroCount A₀ := Nat.mul_le_mul_left 4 hk0_L
  have hA1_row : ∀ i₁ : Fin k₁, rowZeroCount A₁ i₁ ≤ L := by
    intro i₁
    have h : ¬ L ≤ rowZeroCount A (eR.symm (.inr i₁)) := heR.2 i₁
    have heq : rowZeroCount A₁ i₁ = rowZeroCount A (eR.symm (.inr i₁)) := by
      rw [rowZeroCount_eq, rowZeroCount_eq]
    rw [heq]; omega
  have hC₀ := Classical.choose_spec (transposeAlonSchieberOpt A₀)
  have hR₁ := lemma_3_6_rand A₁ (by omega) hA1_row zs.2 hnd1 hmem1
  let Bad := Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
    n ≤ L * shortRangeTotalLen (A₁.submatrix id σ) L
  refine ⟨Bad, hR₁.1, fun σ ↦ ?_, fun σ hgood ↦ ?_⟩
  · have htime : (theorem31RandBuild A zeroes σ).time =
        (zeroes.length + n) + (2 * k₀ * Nat.clog 2 k₀ + 2 * (zs.1.length + n)) +
          (lemma36RandBuild A₁ zs.2 σ).time := by
      simp only [theorem31RandBuild, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        L, k₀, k₁, eR, A₁, zs]
      omega
    have ht1 := hR₁.2.1 σ
    have hzs : zs.1.length + zs.2.length = zeroes.length := hlen_zs
    rw [htime]
    omega
  · have hret : (theorem31RandBuild A zeroes σ).ret =
        RegularDAGOpt.rowUnion eR (Classical.choose (transposeAlonSchieberOpt A₀))
          (lemma36RandBuild A₁ zs.2 σ).ret := by
      simp only [theorem31RandBuild, TimeM.ret_bind, TimeM.ret_pure, L, k₀, k₁, eR, A₀, A₁, zs]
    obtain ⟨h1_reg, h1_sz⟩ := hR₁.2.2 σ hgood
    rw [hret]
    refine ⟨RegularDAGOpt.isRegularFor_rowUnion eR A _ _ hC₀.1 h1_reg, ?_⟩
    rw [RegularDAGOpt.wireSize_rowUnion]
    have h0 := hC₀.2
    omega

/-- **Theorem 3.1 (Theorem 1.1 restated)**: For any `n × n` `0/1`-matrix `A` with nonempty rows
and `z = zeroCount A` zeroes:
1. There exists a binary regular circuit (`BinSemigroupCircuit n n`) of size `≤ 944 * n + 44 * z`
   (`≤ 988 * z` whenever `n ≤ z`) computing `A x` over every commutative semigroup `(S, *)`.
2. Given the deduplicated zero list `zeroes`, the randomized algorithm `theorem31RandBuild` runs in
   `TimeM ℕ` time `≤ 19 * n + 14 * z` (`≤ 33 * z` for `n ≤ z`) and succeeds on all column
   permutations outside a bad set of fraction at most `4 * L^5 / n`, outputting a regular circuit
   of wire size `≤ 21 * n + 6 * z` (`≤ 27 * z` for `n ≤ z`).
3. The deterministic algorithm `theorem31DetBuild` runs in `TimeM ℕ` time
   `≤ 500 * n * L^4 + 1205 * n + 7 * z` (`O(z + n log^4 n)`) and outputs a regular circuit of wire
   size `≤ 472 * n + 22 * z` (`≤ 494 * z` for `n ≤ z`). -/
theorem theorem_3_1 {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (hA : HasNonemptyRows A)
    (zeroes : List (Fin n × Fin n)) (hnd : zeroes.Nodup)
    (hzeroes : ∀ i j, (i, j) ∈ zeroes ↔ A i j = false) :
    let L := max 1 (Nat.log 2 n)
    (∃ circ : BinSemigroupCircuit n n,
      circ.size ≤ 944 * n + 44 * zeroCount A ∧
      ∀ (S : Type*) [CommSemigroup S], circ.ComputesMatrix (S := S) A hA) ∧
    (∃ Bad : Finset (Equiv.Perm (Fin n)),
      Bad.card * n ≤ 4 * L ^ 5 * Nat.factorial n ∧
      (∀ σ : Equiv.Perm (Fin n),
        (theorem31RandBuild A zeroes σ).time ≤ 19 * n + 14 * zeroCount A) ∧
      (∀ σ : Equiv.Perm (Fin n), σ ∉ Bad →
        ∃ hreg : (theorem31RandBuild A zeroes σ).ret.IsRegularFor A,
          let C := (theorem31RandBuild A zeroes σ).ret.toSemigroupDAG A hA hreg
          C.wireSize ≤ 21 * n + 6 * zeroCount A ∧
          ∀ (S : Type*) [CommSemigroup S], C.ComputesMatrix (S := S) A hA)) ∧
    (∃ hreg : (theorem31DetBuild A zeroes).ret.IsRegularFor A,
      let C := (theorem31DetBuild A zeroes).ret.toSemigroupDAG A hA hreg
      C.wireSize ≤ 472 * n + 22 * zeroCount A ∧
      (theorem31DetBuild A zeroes).time ≤ 500 * n * L ^ 4 + 1205 * n + 7 * zeroCount A ∧
      ∀ (S : Type*) [CommSemigroup S], C.ComputesMatrix (S := S) A hA) := by
  have hdet := theorem31DetBuild_spec A zeroes hnd hzeroes
  have hrand := theorem31RandBuild_spec A zeroes hnd hzeroes
  let Cdag := (theorem31DetBuild A zeroes).ret.toSemigroupDAG A hA hdet.1
  have hCdag_reg : Cdag.IsRegularFor A :=
    RegularDAGOpt.isRegularFor_toSemigroupDAG _ A hA hdet.1
  have hCdag_sz : Cdag.wireSize ≤ 472 * n + 22 * zeroCount A := by
    rw [RegularDAGOpt.wireSize_toSemigroupDAG]
    exact hdet.2.1
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Cdag.toBinSemigroupCircuit, ?_, fun S _ x ↦ ?_⟩
    · have hs := Cdag.size_toBinSemigroupCircuit_le
      omega
    · have h1 := Cdag.eval_toBinSemigroupCircuit (S := S) x
      have h3 := hCdag_reg.computesMatrix (S := S) hA x
      exact h1.trans h3
  · obtain ⟨Bad, hBad_card, hR_time, hR_good⟩ := hrand
    refine ⟨Bad, hBad_card, hR_time, fun σ hσ ↦ ?_⟩
    obtain ⟨hregσ, hszσ⟩ := hR_good σ hσ
    refine ⟨hregσ, ?_, fun S _ ↦
      (RegularDAGOpt.isRegularFor_toSemigroupDAG _ A hA hregσ).computesMatrix (S := S) hA⟩
    rw [RegularDAGOpt.wireSize_toSemigroupDAG]
    exact hszσ
  · refine ⟨hdet.1, hCdag_sz, hdet.2.2, fun S _ ↦ hCdag_reg.computesMatrix (S := S) hA⟩

/-- **Theorem 1.1**: Specialization of `theorem_3_1` to the `z = Ω(n)` regime (`n ≤ zeroCount A`),
giving pure `O(z)` circuit size and randomized `O(z)` construction time. -/
theorem theorem_1_1 {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (hA : HasNonemptyRows A)
    (hz : n ≤ zeroCount A)
    (zeroes : List (Fin n × Fin n)) (hnd : zeroes.Nodup)
    (hzeroes : ∀ i j, (i, j) ∈ zeroes ↔ A i j = false) :
    let L := max 1 (Nat.log 2 n)
    (∃ circ : BinSemigroupCircuit n n,
      circ.size ≤ 988 * zeroCount A ∧
      ∀ (S : Type*) [CommSemigroup S], circ.ComputesMatrix (S := S) A hA) ∧
    (∃ Bad : Finset (Equiv.Perm (Fin n)),
      Bad.card * n ≤ 4 * L ^ 5 * Nat.factorial n ∧
      (∀ σ : Equiv.Perm (Fin n),
        (theorem31RandBuild A zeroes σ).time ≤ 33 * zeroCount A) ∧
      (∀ σ : Equiv.Perm (Fin n), σ ∉ Bad →
        ∃ hreg : (theorem31RandBuild A zeroes σ).ret.IsRegularFor A,
          let C := (theorem31RandBuild A zeroes σ).ret.toSemigroupDAG A hA hreg
          C.wireSize ≤ 27 * zeroCount A ∧
          ∀ (S : Type*) [CommSemigroup S], C.ComputesMatrix (S := S) A hA)) ∧
    (∃ hreg : (theorem31DetBuild A zeroes).ret.IsRegularFor A,
      let C := (theorem31DetBuild A zeroes).ret.toSemigroupDAG A hA hreg
      C.wireSize ≤ 494 * zeroCount A ∧
      (theorem31DetBuild A zeroes).time ≤ 500 * n * L ^ 4 + 1212 * zeroCount A ∧
      ∀ (S : Type*) [CommSemigroup S], C.ComputesMatrix (S := S) A hA) := by
  obtain ⟨⟨circ, hcirc_sz, hcirc_comp⟩, ⟨Bad, hBad, hRt, hRg⟩, ⟨hregD, hDsz, hDt, hDc⟩⟩ :=
    theorem_3_1 A hA zeroes hnd hzeroes
  refine ⟨⟨circ, by omega, hcirc_comp⟩,
    ⟨Bad, hBad, fun σ ↦ by have := hRt σ; omega, fun σ hσ ↦ ?_⟩,
    ⟨hregD, by omega, by omega, hDc⟩⟩
  obtain ⟨hregσ, hszσ, hcompσ⟩ := hRg σ hσ
  exact ⟨hregσ, by omega, hcompσ⟩

/-! ## Corollary 3.2 / Corollary 1.2: `O(n^2)` Matrix Multiplication over Arbitrary Semirings -/

namespace RegularDAGOpt

/-- Evaluate the first `k` internal gates of `C` in topological order over an arbitrary semiring
`S`, charging one tick per incoming wire. -/
def evalInternalVec {S : Type*} [Semiring S] {n m : ℕ} (C : RegularDAGOpt n m)
    (x : Fin n → S) : (k : ℕ) → k ≤ C.numInternal → TimeM ℕ (Fin k → S)
  | 0, _ => pure Fin.elim0
  | k + 1, hk => do
    let prev ← C.evalInternalVec x k (by omega)
    let inputs := C.gateInputs ⟨k, hk⟩
    TimeM.tick inputs.length
    let val : S := (inputs.map fun w ↦
      match w with
      | .inl j => x j
      | .inr p => prev p).sum
    pure (Fin.snoc prev val)

private theorem evalInternalVec_time {S : Type*} [Semiring S] {n m : ℕ}
    (C : RegularDAGOpt n m) (x : Fin n → S) :
    ∀ (k : ℕ) (hk : k ≤ C.numInternal),
      (C.evalInternalVec x k hk).time =
        ∑ g : Fin k, (C.gateInputs ⟨g.val, by omega⟩).length
  | 0, _ => by simp [evalInternalVec]
  | k + 1, hk => by
    simp only [evalInternalVec, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    rw [evalInternalVec_time C x k (by omega), Fin.sum_univ_castSucc]
    rfl

private theorem list_sum_map_finset_sum {S : Type*} [AddCommMonoid S] {α : Type} {n : ℕ}
    (l : List α) (f : α → Fin n → S) :
    (l.map fun a ↦ ∑ j : Fin n, f a j).sum = ∑ j : Fin n, (l.map fun a ↦ f a j).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private theorem list_sum_nsmul {S : Type*} [AddCommMonoid S] {α : Type}
    (l : List α) (f : α → ℕ) (v : S) :
    (l.map fun a ↦ f a • v).sum = (l.map f).sum • v := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_nsmul]

private theorem evalInternalVec_ret {S : Type*} [Semiring S] {n m : ℕ}
    (C : RegularDAGOpt n m) (x : Fin n → S) :
    ∀ (k : ℕ) (hk : k ≤ C.numInternal) (g : Fin k),
      (C.evalInternalVec x k hk).ret g =
        ∑ j : Fin n, C.internalPathCount j g.val (by omega) • x j
  | 0, _, g => g.elim0
  | k + 1, hk, g => by
    simp only [evalInternalVec, TimeM.ret_bind, TimeM.ret_pure]
    refine Fin.lastCases ?_ ?_ g
    · simp only [Fin.snoc_last]
      have hterm :
          ((C.gateInputs ⟨k, hk⟩).map fun w ↦
            match w with
            | .inl j' => x j'
            | .inr p => (C.evalInternalVec x k (by omega)).ret p) =
          (C.gateInputs ⟨k, hk⟩).map fun w ↦
            ∑ j : Fin n,
              (match w with
               | .inl j' => if j' = j then 1 else 0
               | .inr p => C.internalPathCount j p.val (lt_trans p.isLt hk)) • x j := by
        refine List.map_congr_left fun w _ ↦ ?_
        cases w with
        | inl j' =>
          have : ∑ j : Fin n, (if j' = j then (1 : ℕ) else 0) • x j = x j' := by
            rw [Finset.sum_eq_single j']
            · simp
            · intro j _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ j') h
          exact this.symm
        | inr p => exact evalInternalVec_ret C x k (by omega) p
      rw [hterm, list_sum_map_finset_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [list_sum_nsmul]
      change _ = C.internalPathCount j k hk • x j
      rw [internalPathCount_eq C j k hk]
      rfl
    · intro g'
      simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      exact evalInternalVec_ret C x k (by omega) g'

/-- Topological evaluation of a `RegularDAGOpt n m` over any semiring `S` on an input vector
`x : Fin n → S`, taking exact `C.wireSize` ticks. -/
def evalAddTime {S : Type*} [Semiring S] {n m : ℕ} (C : RegularDAGOpt n m)
    (x : Fin n → S) : TimeM ℕ (Fin m → S) := do
  let ivals ← C.evalInternalVec x C.numInternal (le_refl _)
  TimeM.tick (∑ i : Fin m, (C.outInputs i).length)
  pure fun i ↦ ((C.outInputs i).map fun w ↦
    match w with
    | .inl j => x j
    | .inr g => ivals g).sum

theorem evalAddTime_time {S : Type*} [Semiring S] {n m : ℕ} (C : RegularDAGOpt n m)
    (x : Fin n → S) : (C.evalAddTime x).time = C.wireSize := by
  simp only [evalAddTime, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
    evalInternalVec_time, wireSize_eq]

theorem evalAddTime_ret_of_regular {S : Type*} [Semiring S] {n m : ℕ}
    (C : RegularDAGOpt n m) (A : Matrix (Fin m) (Fin n) Bool) (hreg : C.IsRegularFor A)
    (x : Fin n → S) (i : Fin m) :
    (C.evalAddTime x).ret i = ∑ j : Fin n, (if A i j then (1 : S) else 0) * x j := by
  simp only [evalAddTime, TimeM.ret_bind, TimeM.ret_pure]
  have hterm :
      ((C.outInputs i).map fun w ↦
        match w with
        | .inl j' => x j'
        | .inr g => (C.evalInternalVec x C.numInternal (le_refl _)).ret g) =
      (C.outInputs i).map fun w ↦ ∑ j : Fin n, C.wirePathCount j w • x j := by
    refine List.map_congr_left fun w _ ↦ ?_
    cases w with
    | inl j' =>
      simp [wirePathCount_inl]
    | inr g =>
      simpa [wirePathCount_inr] using evalInternalVec_ret C x C.numInternal (le_refl _) g
  rw [hterm, list_sum_map_finset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [list_sum_nsmul]
  change C.outPathCount i j • x j = _
  rw [hreg i j]
  cases A i j <;> simp

end RegularDAGOpt

/-- Scan all `n^2` entries of `A` to produce its deduplicated list of zero positions in `n^2`
ticks. -/
def extractZeroes {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : TimeM ℕ (List (Fin n × Fin n)) := do
  TimeM.tick (n * n)
  pure (((List.finRange n).flatMap fun i ↦
      (List.finRange n).map fun j ↦ (i, j)).filter fun p ↦ !A p.1 p.2)

private theorem extractZeroes_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    (extractZeroes A).time = n * n ∧
    (extractZeroes A).ret.Nodup ∧
    ∀ i j, (i, j) ∈ (extractZeroes A).ret ↔ A i j = false := by
  refine ⟨by simp [extractZeroes], ?_, fun i j ↦ ?_⟩
  · dsimp only [extractZeroes]
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    refine List.Nodup.filter _ ?_
    rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ (List.nodup_finRange n).map (fun _ _ h ↦ (Prod.mk.inj h).2), ?_⟩
    refine (List.nodup_finRange n).imp_of_mem ?_
    intro i₁ _ i₂ _ hne p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨j₁, _, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨j₂, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm
  · simp [extractZeroes]

/-- Evaluate `C` on the first `k` columns of `B : Matrix (Fin n) (Fin n) S`, charging `C.wireSize`
ticks per column. -/
def evalCols {S : Type*} [Semiring S] {n : ℕ} (C : RegularDAGOpt n n)
    (B : Matrix (Fin n) (Fin n) S) : (k : ℕ) → k ≤ n → TimeM ℕ (Fin k → Fin n → S)
  | 0, _ => pure Fin.elim0
  | k + 1, hk => do
    let prev ← evalCols C B k (by omega)
    let col ← C.evalAddTime fun j ↦ B j ⟨k, hk⟩
    pure (Fin.snoc prev col)

private theorem evalCols_time {S : Type*} [Semiring S] {n : ℕ} (C : RegularDAGOpt n n)
    (B : Matrix (Fin n) (Fin n) S) :
    ∀ (k : ℕ) (hk : k ≤ n), (evalCols C B k hk).time = k * C.wireSize
  | 0, _ => by simp [evalCols]
  | k + 1, hk => by
    simp only [evalCols, TimeM.time_bind, TimeM.time_pure, add_zero, RegularDAGOpt.evalAddTime_time]
    rw [evalCols_time C B k (by omega), Nat.succ_mul]

private theorem evalCols_ret {S : Type*} [Semiring S] {n : ℕ} (C : RegularDAGOpt n n)
    (B : Matrix (Fin n) (Fin n) S) :
    ∀ (k : ℕ) (hk : k ≤ n) (col : Fin k) (i : Fin n),
      (evalCols C B k hk).ret col i = (C.evalAddTime fun j ↦ B j ⟨col.val, by omega⟩).ret i
  | 0, _, col, _ => col.elim0
  | k + 1, hk, col, i => by
    simp only [evalCols, TimeM.ret_bind, TimeM.ret_pure]
    refine Fin.lastCases ?_ ?_ col
    · simp only [Fin.snoc_last, Fin.val_last]
    · intro col'
      simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      exact evalCols_ret C B k (by omega) col' i

/-- Deterministic `O(n^2)` semiring matrix multiplication algorithm (Corollary 3.2 / 1.2):
builds a linear-size regular circuit for `A` via `theorem31DetBuild` and evaluates it in
topological order on all `n` columns of `B`. -/
noncomputable def mulMatrixDet {S : Type*} [Semiring S] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Bool) (B : Matrix (Fin n) (Fin n) S) :
    TimeM ℕ (Matrix (Fin n) (Fin n) S) :=
  let ez := extractZeroes A
  let cRes := theorem31DetBuild A ez.ret
  do
    TimeM.tick (ez.time + cRes.time)
    let cols ← evalCols cRes.ret B n (le_refl n)
    pure fun i j ↦ cols j i

private theorem max_log_pow4_le (n : ℕ) (hn : 1 ≤ n) : (max 1 (Nat.log 2 n)) ^ 4 ≤ 21 * n := by
  have hpow : ∀ k : ℕ, k ^ 4 ≤ 21 * 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      by_cases hk : k ≤ 7
      · interval_cases k <;> norm_num
      · have hk8 : 8 ≤ k := by omega
        have h6 : 6 * k ^ 2 ≤ k ^ 3 := by nlinarith
        have h4 : 4 * k + 1 ≤ k ^ 3 := by nlinarith
        have h8 : 8 * k ^ 3 ≤ k ^ 4 := by
          calc
            8 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ hk8
            _ = k ^ 4 := by ring
        have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
          have hexp : (k + 1) ^ 4 = k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 := by ring
          omega
        calc
          (k + 1) ^ 4 ≤ 2 * k ^ 4 := hstep
          _ ≤ 2 * (21 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 21 * 2 ^ (k + 1) := by ring
  by_cases h0 : Nat.log 2 n = 0
  · simp [h0]; omega
  · have hmax : max 1 (Nat.log 2 n) = Nat.log 2 n := max_eq_right (by omega)
    rw [hmax]
    have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    calc
      (Nat.log 2 n) ^ 4 ≤ 21 * 2 ^ Nat.log 2 n := hpow (Nat.log 2 n)
      _ ≤ 21 * n := Nat.mul_le_mul_left 21 h2

/-- **Corollary 3.2 (Corollary 1.2 restated)**: Over any semiring `S`, given a `0/1`-matrix
`A ∈ {0, 1}^{n × n}` with `zeroCount A ≤ c * n` and any matrix `B ∈ S^{n × n}`, `mulMatrixDet A B`
deterministically computes the matrix product `(A.map fun b ↦ if b then (1 : S) else 0) * B` in
`TimeM ℕ` time `≤ (12200 + 29 * c) * n ^ 2` (`O(n^2)`). -/
theorem corollary_3_2 {S : Type*} [Semiring S] {n c : ℕ}
    (A : Matrix (Fin n) (Fin n) Bool) (hz : zeroCount A ≤ c * n)
    (B : Matrix (Fin n) (Fin n) S) :
    (mulMatrixDet A B).ret = (A.map fun b ↦ if b then (1 : S) else 0) * B ∧
    (mulMatrixDet A B).time ≤ (12200 + 29 * c) * n ^ 2 := by
  obtain ⟨hez_time, hez_nd, hez_mem⟩ := extractZeroes_spec A
  let zeroes := (extractZeroes A).ret
  have hdet := theorem31DetBuild_spec A zeroes hez_nd hez_mem
  let C := (theorem31DetBuild A zeroes).ret
  constructor
  · ext i k
    simp only [mulMatrixDet, TimeM.ret_bind, Matrix.mul_apply, Matrix.map_apply]
    change (evalCols C B n (le_refl n)).ret k i = _
    rw [evalCols_ret C B n (le_refl n) k i,
      C.evalAddTime_ret_of_regular A hdet.1 (fun j ↦ B j k) i]
  · simp only [mulMatrixDet, TimeM.time_bind, TimeM.time_tick, hez_time, evalCols_time]
    change n * n + (theorem31DetBuild A zeroes).time + n * C.wireSize ≤ (12200 + 29 * c) * n ^ 2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ht0 : (theorem31DetBuild A zeroes).time = 0 := by
        have h := hdet.2.2
        have hz0 : zeroCount A = 0 := by omega
        omega
      simp [ht0]
    · have hL4 : (max 1 (Nat.log 2 n)) ^ 4 ≤ 21 * n := max_log_pow4_le n hn
      have hnL4 : n * (max 1 (Nat.log 2 n)) ^ 4 ≤ 21 * n ^ 2 := by
        calc
          n * (max 1 (Nat.log 2 n)) ^ 4 ≤ n * (21 * n) := Nat.mul_le_mul_left n hL4
          _ = 21 * n ^ 2 := by ring
      have hn_le_sq : n ≤ n ^ 2 := by nlinarith
      have hdet_t : (theorem31DetBuild A zeroes).time ≤ (11705 + 7 * c) * n ^ 2 := by
        have h := hdet.2.2
        have h500 : 500 * n * (max 1 (Nat.log 2 n)) ^ 4 ≤ 10500 * n ^ 2 := by
          calc
            500 * n * (max 1 (Nat.log 2 n)) ^ 4 =
                500 * (n * (max 1 (Nat.log 2 n)) ^ 4) := by ring
            _ ≤ 500 * (21 * n ^ 2) := Nat.mul_le_mul_left 500 hnL4
            _ = 10500 * n ^ 2 := by ring
        have h7z : 7 * zeroCount A ≤ 7 * c * n ^ 2 := by
          calc
            7 * zeroCount A ≤ 7 * (c * n) := Nat.mul_le_mul_left 7 hz
            _ = 7 * c * n := by ring
            _ ≤ 7 * c * n ^ 2 := Nat.mul_le_mul_left (7 * c) hn_le_sq
        nlinarith
      have hC_sz : n * C.wireSize ≤ (472 + 22 * c) * n ^ 2 := by
        have h := hdet.2.1
        calc
          n * C.wireSize ≤ n * (472 * n + 22 * zeroCount A) := Nat.mul_le_mul_left n h
          _ ≤ n * (472 * n + 22 * (c * n)) :=
              Nat.mul_le_mul_left n (Nat.add_le_add_left (Nat.mul_le_mul_left 22 hz) _)
          _ = (472 + 22 * c) * n ^ 2 := by ring
      nlinarith

/-- **Corollary 1.2**: Alias of `corollary_3_2` matching the Introduction numbering. -/
theorem corollary_1_2 {S : Type*} [Semiring S] {n c : ℕ}
    (A : Matrix (Fin n) (Fin n) Bool) (hz : zeroCount A ≤ c * n)
    (B : Matrix (Fin n) (Fin n) S) :
    (mulMatrixDet A B).ret = (A.map fun b ↦ if b then (1 : S) else 0) * B ∧
    (mulMatrixDet A B).time ≤ (12200 + 29 * c) * n ^ 2 :=
  corollary_3_2 A hz B

end Papers.toc_v021a009
