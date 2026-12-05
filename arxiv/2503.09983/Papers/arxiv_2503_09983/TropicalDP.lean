module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Papers.arxiv_2503_09983.Encodings

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tropical Dynamic Programming Memoization Bounds and Recursive Solvers

This module formalizes the finite one-sided linear solution enumerations, reachable memoization
subproblem bounds, recursive dynamic programming decision procedures (Algorithms 1 & 2), and
bottom-up DP table equivalence from Section 4 of Buchinskiy, Kotov, and Treier, *On tropical
knapsack-type problems* (`arXiv:2503.09983`), under standard Lean axioms.

## Main declarations

- **Mixed-radix indexing and finite solution sets**: `radixDigit`, `radixCode`, `decodeMatMaxPlus`,
  `matDigitMaxPlus`, `encodeMatMaxPlus`, `decodeMatMaxTimes`, `toMaxPlusMat`,
  `encodeMatMaxTimes`, `linSolFinsetMaxPlus`, `mem_linSolFinsetMaxPlus_iff`,
  `linSolFinsetMaxTimes`, `mem_linSolFinsetMaxTimes_iff`.
- **Memoization state-space bounds**: `reachableSubproblemsMaxPlus`, `memoTableFinsetMaxPlus`,
  `ncard_reachableSubproblemsMaxPlus_le`, `reachableSubproblemsMaxTimes`,
  `memoTableFinsetMaxTimes`, `ncard_reachableSubproblemsMaxTimes_le`.
- **Recursive Algorithms 1 & 2 and decision equivalences**: `solveSSPMaxPlus`,
  `solveSSPMaxPlus_eq_true_iff`, `solveSSPMaxTimes`, `solveSSPMaxTimes_eq_true_iff`,
  `solveKPMaxPlus`, `solveKPMaxPlus_eq_true_iff`, `solveKPMaxTimes`,
  `solveKPMaxTimes_eq_true_iff`.
- **Bottom-up DP table evaluator**: `dpStepSSP`, `dpRelaxKP`, `dpEvalKP`, `dpEval_eq_solve`.

## Source correspondence

- Section 4, Algorithm 1 (`\label{ALgo1}`, lines 640–666): `solveSSPMaxPlus`, `solveSSPMaxTimes`,
  `solveSSPMaxPlus_eq_true_iff`, `solveSSPMaxTimes_eq_true_iff`.
- Section 4, Lemma 11 (`\label{LemmaAlgo1}`, lines 668–680): `reachableSubproblemsMaxPlus`,
  `reachableSubproblemsMaxTimes`, `ncard_reachableSubproblemsMaxPlus_le`,
  `ncard_reachableSubproblemsMaxTimes_le`.
- Section 4, Algorithm 2 (`\label{ALgo2}`, lines 684–711): `solveKPMaxPlus`, `solveKPMaxTimes`,
  `solveKPMaxPlus_eq_true_iff`, `solveKPMaxTimes_eq_true_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

open Computability

/-! ### Part 1: Mixed-Radix Matrix Indexing, Finite Solution Sets, and Memoization State Bounds -/

/-- Extract the `r`-th base-`b` digit of `idx`. -/
def radixDigit (b idx r : ℕ) : ℕ := (idx / b ^ r) % b

/-- Encode an `n`-digit tuple `d` in base `b`. -/
def radixCode (b n : ℕ) (d : ℕ → ℕ) : ℕ := ∑ r ∈ Finset.range n, d r * b ^ r

theorem radixCode_lt {b n : ℕ} (hb : 1 ≤ b) {d : ℕ → ℕ} (hd : ∀ r < n, d r < b) :
    radixCode b n d < b ^ n := by
  induction n with
  | zero => simp [radixCode]
  | succ n ih =>
    have hlow : radixCode b n d < b ^ n := ih fun r hr ↦ hd r (by omega)
    have hdig : d n ≤ b - 1 := by have := hd n (by omega); omega
    have hsum : radixCode b (n + 1) d = radixCode b n d + d n * b ^ n := Finset.sum_range_succ _ n
    rw [hsum, pow_succ']
    calc radixCode b n d + d n * b ^ n
      _ < b ^ n + (b - 1) * b ^ n :=
        Nat.add_lt_add_of_lt_of_le hlow (Nat.mul_le_mul_right _ hdig)
      _ = (1 + (b - 1)) * b ^ n := by ring
      _ = b * b ^ n := by rw [show 1 + (b - 1) = b by omega]

theorem radixDigit_radixCode {b n : ℕ} (hb : 1 ≤ b) {d : ℕ → ℕ}
    (hd : ∀ r < n, d r < b) {r : ℕ} (hr : r < n) :
    radixDigit b (radixCode b n d) r = d r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlow : radixCode b n d < b ^ n := radixCode_lt hb fun t ht ↦ hd t (by omega)
    have hsum : radixCode b (n + 1) d = radixCode b n d + d n * b ^ n := Finset.sum_range_succ _ n
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl | hrn
    · rw [radixDigit, hsum, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_zero_iff.mpr (.inr hlow), zero_add, Nat.mod_eq_of_lt (hd r (by omega))]
    · have hexp : b ^ n = b ^ (n - 1 - r) * b * b ^ r := by
        rw [← pow_succ, ← pow_add, show n - 1 - r + 1 + r = n by omega]
      have hmul : d n * b ^ n = (d n * b ^ (n - 1 - r) * b) * b ^ r := by rw [hexp]; ring
      rw [radixDigit, hsum, hmul, Nat.add_mul_div_right _ _ (by positivity),
        Nat.add_mul_mod_self_right]
      exact ih (fun t ht ↦ hd t (by omega)) hrn

/-- Decode a mixed-radix code `idx` into a `k × k` max-plus matrix with entries in `0..M`. -/
def decodeMatMaxPlus (k M idx : ℕ) : MaxPlusMat k :=
  fun i j ↦ radixDigit (M + 1) idx (i.1 * k + j.1)

/-- Row-major flat digit lookup for a `MaxPlusMat k`. -/
def matDigitMaxPlus {k : ℕ} (Y : MaxPlusMat k) (r : ℕ) : ℕ :=
  if h : r / k < k ∧ r % k < k then Y ⟨r / k, h.1⟩ ⟨r % k, h.2⟩ else 0

lemma matDigitMaxPlus_def {k : ℕ} (Y : MaxPlusMat k) (r : ℕ) :
    matDigitMaxPlus Y r =
      if h : r / k < k ∧ r % k < k then Y ⟨r / k, h.1⟩ ⟨r % k, h.2⟩ else 0 := rfl

/-- Base-`(M + 1)` row-major index code of `Y : MaxPlusMat k`. -/
def encodeMatMaxPlus {k : ℕ} (M : ℕ) (Y : MaxPlusMat k) : ℕ :=
  radixCode (M + 1) (k ^ 2) (matDigitMaxPlus Y)

theorem flat_idx_lt_sq {k : ℕ} (i j : Fin k) : i.1 * k + j.1 < k ^ 2 := by
  have hi : i.1 + 1 ≤ k := i.2; have hj : j.1 + 1 ≤ k := j.2; nlinarith [sq k]

theorem matDigitMaxPlus_flat {k : ℕ} (Y : MaxPlusMat k) (i j : Fin k) :
    matDigitMaxPlus Y (i.1 * k + j.1) = Y i j := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.2
  have hdiv : (i.1 * k + j.1) / k = i.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_zero_iff.mpr (.inr j.2), zero_add]
  have hmod : (i.1 * k + j.1) % k = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  simp only [matDigitMaxPlus, hdiv, hmod, i.2, j.2, and_self, ↓reduceDIte]

theorem decodeMatMaxPlus_le (k M idx : ℕ) (i j : Fin k) :
    decodeMatMaxPlus k M idx i j ≤ M := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))

theorem encodeMatMaxPlus_spec {k : ℕ} (M : ℕ) {Y : MaxPlusMat k}
    (hY : ∀ i j : Fin k, Y i j ≤ M) :
    encodeMatMaxPlus M Y < (M + 1) ^ (k ^ 2) ∧
      decodeMatMaxPlus k M (encodeMatMaxPlus M Y) = Y := by
  have hdig : ∀ r < k ^ 2, matDigitMaxPlus Y r < M + 1 := fun r _ ↦ by
    dsimp only [matDigitMaxPlus]; split_ifs with h; exacts [Nat.lt_succ_of_le (hY _ _), by omega]
  refine ⟨radixCode_lt (by omega) hdig, funext fun i ↦ funext fun j ↦ ?_⟩
  change radixDigit (M + 1) (radixCode (M + 1) (k ^ 2) (matDigitMaxPlus Y)) (i.1 * k + j.1) = Y i j
  rw [radixDigit_radixCode (by omega) hdig (flat_idx_lt_sq i j), matDigitMaxPlus_flat]

/-- Decode a mixed-radix code `idx` into a `k × k` max-times matrix with entries clamped to `≥ 1`.
-/
def decodeMatMaxTimes (k M idx : ℕ) : MaxTimesMat k :=
  fun i j ↦ ⟨max 1 (decodeMatMaxPlus k M idx i j), by positivity⟩

/-- Underlying natural-number matrix of a `MaxTimesMat k`. -/
def toMaxPlusMat {k : ℕ} (Y : MaxTimesMat k) : MaxPlusMat k := fun i j ↦ (Y i j : ℕ)

lemma toMaxPlusMat_def {k : ℕ} (Y : MaxTimesMat k) :
    toMaxPlusMat Y = fun i j ↦ (Y i j : ℕ) := rfl

@[simp, grind =]
lemma toMaxPlusMat_apply {k : ℕ} (Y : MaxTimesMat k) (i j : Fin k) :
    toMaxPlusMat Y i j = (Y i j : ℕ) := rfl

/-- Base-`(M + 1)` row-major index code of `Y : MaxTimesMat k`. -/
def encodeMatMaxTimes {k : ℕ} (M : ℕ) (Y : MaxTimesMat k) : ℕ :=
  encodeMatMaxPlus M (toMaxPlusMat Y)

theorem decodeMatMaxTimes_le {k M : ℕ} (hM : 1 ≤ M) (idx : ℕ) (i j : Fin k) :
    (decodeMatMaxTimes k M idx i j : ℕ) ≤ M := max_le hM (decodeMatMaxPlus_le k M idx i j)

theorem encodeMatMaxTimes_spec {k : ℕ} (M : ℕ) {Y : MaxTimesMat k}
    (hY : ∀ i j : Fin k, (Y i j : ℕ) ≤ M) :
    encodeMatMaxTimes M Y < (M + 1) ^ (k ^ 2) ∧
      decodeMatMaxTimes k M (encodeMatMaxTimes M Y) = Y := by
  obtain ⟨hlt, hdec⟩ := encodeMatMaxPlus_spec M (Y := toMaxPlusMat Y) hY
  refine ⟨hlt, funext fun i ↦ funext fun j ↦ PNat.eq ?_⟩
  change max 1 (decodeMatMaxPlus k M (encodeMatMaxPlus M (toMaxPlusMat Y)) i j) = (Y i j : ℕ)
  rw [congrFun (congrFun hdec i) j]
  exact max_eq_right (Y i j).2

/-- Finite enumeration of `MaxPlusMat k` matrices with all entries at most `M`. -/
def boundedMatFinsetMaxPlus (k M : ℕ) : Finset (MaxPlusMat k) :=
  (Finset.range ((M + 1) ^ (k ^ 2))).image (decodeMatMaxPlus k M)

private lemma mem_boundedMatFinsetMaxPlus_iff {k M : ℕ} {Y : MaxPlusMat k} :
    Y ∈ boundedMatFinsetMaxPlus k M ↔ ∀ i j : Fin k, Y i j ≤ M := by
  simp only [boundedMatFinsetMaxPlus, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨idx, _, hEq⟩ i j ↦ hEq ▸ decodeMatMaxPlus_le k M idx i j,
    fun hY ↦ ⟨encodeMatMaxPlus M Y, encodeMatMaxPlus_spec M hY⟩⟩

private lemma card_boundedMatFinsetMaxPlus_le (k M : ℕ) :
    (boundedMatFinsetMaxPlus k M).card ≤ (M + 1) ^ (k ^ 2) := Finset.card_image_le.trans (by simp)

/-- Finite enumeration of `MaxTimesMat k` matrices with all entries at most `M`. -/
def boundedMatFinsetMaxTimes (k M : ℕ) : Finset (MaxTimesMat k) :=
  ((Finset.range ((M + 1) ^ (k ^ 2))).image (decodeMatMaxTimes k M)).filter
    fun Y ↦ ∀ i j : Fin k, (Y i j : ℕ) ≤ M

private lemma mem_boundedMatFinsetMaxTimes_iff {k M : ℕ} {Y : MaxTimesMat k} :
    Y ∈ boundedMatFinsetMaxTimes k M ↔ ∀ i j : Fin k, (Y i j : ℕ) ≤ M := by
  simp only [boundedMatFinsetMaxTimes, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun hY ↦ ⟨⟨encodeMatMaxTimes M Y, encodeMatMaxTimes_spec M hY⟩, hY⟩⟩

private lemma card_boundedMatFinsetMaxTimes_le (k M : ℕ) :
    (boundedMatFinsetMaxTimes k M).card ≤ (M + 1) ^ (k ^ 2) :=
  (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

/-- Computable finite enumeration of $\mathrm{V}_{\mathcal{M}_{\max,+}^k}(A \otimes X = B)$. -/
def linSolFinsetMaxPlus {k : ℕ} [NeZero k] (A B : MaxPlusMat k) : Finset (MaxPlusMat k) :=
  (boundedMatFinsetMaxPlus k (maxEntryMaxPlus B)).filter fun X ↦ mulMaxPlus A X = B

@[simp, grind =]
theorem mem_linSolFinsetMaxPlus_iff {k : ℕ} [NeZero k] {A B X : MaxPlusMat k} :
    X ∈ linSolFinsetMaxPlus A B ↔ X ∈ linSolMaxPlus A B := by
  rw [linSolFinsetMaxPlus, Finset.mem_filter, mem_boundedMatFinsetMaxPlus_iff,
    mem_linSolMaxPlus_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i j ↦
    (h ▸ entry_le_mulMaxPlus_right A X i j).trans (entry_le_maxEntryMaxPlus B i j), h⟩⟩

/-- Computable finite enumeration of $\mathrm{V}_{\mathcal{M}_{\max,\times}^k}(A \otimes X = B)$. -/
def linSolFinsetMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) : Finset (MaxTimesMat k) :=
  (boundedMatFinsetMaxTimes k (maxEntryMaxTimes B)).filter fun X ↦ mulMaxTimes A X = B

@[simp, grind =]
theorem mem_linSolFinsetMaxTimes_iff {k : ℕ} [NeZero k] {A B X : MaxTimesMat k} :
    X ∈ linSolFinsetMaxTimes A B ↔ X ∈ linSolMaxTimes A B := by
  rw [linSolFinsetMaxTimes, Finset.mem_filter, mem_boundedMatFinsetMaxTimes_iff,
    mem_linSolMaxTimes_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i j ↦
    (h ▸ (PNat.coe_le_coe _ _).mpr (entry_le_mulMaxTimes_right A X i j)).trans
      (entry_le_maxEntryMaxTimes B i j), h⟩⟩

/-- Set of memoized recursive subproblem instances `(I.weights.drop r, Y)` reachable from a
`MaxPlusMat k` instance `I`. -/
def reachableSubproblemsMaxPlus {k : ℕ} [NeZero k] (I : TropInst (MaxPlusMat k)) :
    Set (TropInst (MaxPlusMat k)) :=
  {J | ∃ r ≤ I.weights.length, J.weights = I.weights.drop r ∧
    (J.target = I.target ∨ ∃ P : MaxPlusMat k, mulMaxPlus P J.target = I.target)}

lemma reachableSubproblemsMaxPlus_def {k : ℕ} [NeZero k] (I : TropInst (MaxPlusMat k)) :
    reachableSubproblemsMaxPlus I =
      {J | ∃ r ≤ I.weights.length, J.weights = I.weights.drop r ∧
        (J.target = I.target ∨ ∃ P : MaxPlusMat k, mulMaxPlus P J.target = I.target)} := by rfl

@[simp, grind =]
lemma mem_reachableSubproblemsMaxPlus_iff {k : ℕ} [NeZero k] {I J : TropInst (MaxPlusMat k)} :
    J ∈ reachableSubproblemsMaxPlus I ↔
      ∃ r ≤ I.weights.length, J.weights = I.weights.drop r ∧
        (J.target = I.target ∨ ∃ P : MaxPlusMat k, mulMaxPlus P J.target = I.target) := by rfl

/-- Explicit finite memoization table bounding all reachable subproblems of
`I : TropInst (MaxPlusMat k)`. -/
def memoTableFinsetMaxPlus {k : ℕ} [NeZero k] (I : TropInst (MaxPlusMat k)) :
    Finset (TropInst (MaxPlusMat k)) :=
  (Finset.range (I.weights.length + 1) ×ˢ
    boundedMatFinsetMaxPlus k (maxEntryMaxPlus I.target)).image fun p ↦ ⟨I.weights.drop p.1, p.2⟩

/-- Every reachable subproblem of `I` lies in `memoTableFinsetMaxPlus I`. -/
theorem subset_memoTableFinsetMaxPlus {k : ℕ} [NeZero k] (I : TropInst (MaxPlusMat k)) :
    reachableSubproblemsMaxPlus I ⊆ (memoTableFinsetMaxPlus I : Set (TropInst (MaxPlusMat k))) := by
  intro J hJ; rcases mem_reachableSubproblemsMaxPlus_iff.mp hJ with ⟨r, hr, hw, ht⟩
  rw [Finset.mem_coe, memoTableFinsetMaxPlus, Finset.mem_image]
  refine ⟨(r, J.target), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩,
    TropInst.ext hw.symm rfl⟩
  rw [mem_boundedMatFinsetMaxPlus_iff]; intro i j; rcases ht with hEq | ⟨P, hP⟩
  · exact hEq ▸ entry_le_maxEntryMaxPlus I.target i j
  · exact (hP ▸ entry_le_mulMaxPlus_right P J.target i j).trans (entry_le_maxEntryMaxPlus _ i j)

/-- Cardinality bound on `memoTableFinsetMaxPlus I`. -/
theorem card_memoTableFinsetMaxPlus_le {k : ℕ} [NeZero k] (I : TropInst (MaxPlusMat k)) :
    (memoTableFinsetMaxPlus I).card ≤
      (I.weights.length + 1) * (maxEntryMaxPlus I.target + 1) ^ (k ^ 2) := by
  rw [memoTableFinsetMaxPlus]; exact Finset.card_image_le.trans (by
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_left _ (card_boundedMatFinsetMaxPlus_le k _))

/-- Finiteness of `reachableSubproblemsMaxPlus I`. -/
theorem finite_reachableSubproblemsMaxPlus {k : ℕ} [NeZero k] (I : TropInst (MaxPlusMat k)) :
    (reachableSubproblemsMaxPlus I).Finite :=
  (memoTableFinsetMaxPlus I).finite_toSet.subset (subset_memoTableFinsetMaxPlus I)

/-- Polynomial state-space bound on `reachableSubproblemsMaxPlus I`. -/
theorem ncard_reachableSubproblemsMaxPlus_le {k : ℕ} [NeZero k] (I : TropInst (MaxPlusMat k)) :
    (reachableSubproblemsMaxPlus I).ncard ≤
      (I.weights.length + 1) * (maxEntryMaxPlus I.target + 1) ^ (k ^ 2) :=
  (Set.ncard_le_ncard (subset_memoTableFinsetMaxPlus I)
    (memoTableFinsetMaxPlus I).finite_toSet).trans
    ((Set.ncard_coe_finset _).le.trans (card_memoTableFinsetMaxPlus_le I))

/-- Set of memoized recursive subproblem instances `(I.weights.drop r, Y)` reachable from a
`MaxTimesMat k` instance `I`. -/
def reachableSubproblemsMaxTimes {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    Set (TropInst (MaxTimesMat k)) :=
  {J | ∃ r ≤ I.weights.length, J.weights = I.weights.drop r ∧
    (J.target = I.target ∨ ∃ P : MaxTimesMat k, mulMaxTimes P J.target = I.target)}

lemma reachableSubproblemsMaxTimes_def {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    reachableSubproblemsMaxTimes I =
      {J | ∃ r ≤ I.weights.length, J.weights = I.weights.drop r ∧
        (J.target = I.target ∨ ∃ P : MaxTimesMat k, mulMaxTimes P J.target = I.target)} := by rfl

@[simp, grind =]
lemma mem_reachableSubproblemsMaxTimes_iff {k : ℕ} [NeZero k] {I J : TropInst (MaxTimesMat k)} :
    J ∈ reachableSubproblemsMaxTimes I ↔
      ∃ r ≤ I.weights.length, J.weights = I.weights.drop r ∧
        (J.target = I.target ∨ ∃ P : MaxTimesMat k, mulMaxTimes P J.target = I.target) := by rfl

/-- Explicit finite memoization table bounding all reachable subproblems of
`I : TropInst (MaxTimesMat k)`. -/
def memoTableFinsetMaxTimes {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    Finset (TropInst (MaxTimesMat k)) :=
  (Finset.range (I.weights.length + 1) ×ˢ
    boundedMatFinsetMaxTimes k (maxEntryMaxTimes I.target)).image
    fun p ↦ ⟨I.weights.drop p.1, p.2⟩

/-- Every reachable subproblem of `I` lies in `memoTableFinsetMaxTimes I`. -/
theorem subset_memoTableFinsetMaxTimes {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    reachableSubproblemsMaxTimes I ⊆
      (memoTableFinsetMaxTimes I : Set (TropInst (MaxTimesMat k))) := by
  intro J hJ; rcases mem_reachableSubproblemsMaxTimes_iff.mp hJ with ⟨r, hr, hw, ht⟩
  rw [Finset.mem_coe, memoTableFinsetMaxTimes, Finset.mem_image]
  refine ⟨(r, J.target), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩,
    TropInst.ext hw.symm rfl⟩
  rw [mem_boundedMatFinsetMaxTimes_iff]; intro i j; rcases ht with hEq | ⟨P, hP⟩
  · exact hEq ▸ entry_le_maxEntryMaxTimes I.target i j
  · exact (hP ▸ (PNat.coe_le_coe _ _).mpr (entry_le_mulMaxTimes_right P J.target i j)).trans
      (entry_le_maxEntryMaxTimes _ i j)

/-- Cardinality bound on `memoTableFinsetMaxTimes I`. -/
theorem card_memoTableFinsetMaxTimes_le {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    (memoTableFinsetMaxTimes I).card ≤
      (I.weights.length + 1) * (maxEntryMaxTimes I.target + 1) ^ (k ^ 2) := by
  rw [memoTableFinsetMaxTimes]; exact Finset.card_image_le.trans (by
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_left _ (card_boundedMatFinsetMaxTimes_le k _))

/-- Finiteness of `reachableSubproblemsMaxTimes I`. -/
theorem finite_reachableSubproblemsMaxTimes {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    (reachableSubproblemsMaxTimes I).Finite :=
  (memoTableFinsetMaxTimes I).finite_toSet.subset (subset_memoTableFinsetMaxTimes I)

/-- Polynomial state-space bound on `reachableSubproblemsMaxTimes I`. -/
theorem ncard_reachableSubproblemsMaxTimes_le {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    (reachableSubproblemsMaxTimes I).ncard ≤
      (I.weights.length + 1) * (maxEntryMaxTimes I.target + 1) ^ (k ^ 2) :=
  (Set.ncard_le_ncard (subset_memoTableFinsetMaxTimes I)
    (memoTableFinsetMaxTimes I).finite_toSet).trans
    ((Set.ncard_coe_finset _).le.trans (card_memoTableFinsetMaxTimes_le I))

/-! ### Part 2: Recursive Dynamic Programming Procedures (Algorithms 1 & 2) and Soundness -/

private lemma bool_sup_eq_true_iff (a b : Bool) : (a ⊔ b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

private lemma finset_attach_sup_bool_eq_true_iff {α : Type*} (s : Finset α)
    (f : {x // x ∈ s} → Bool) :
    s.attach.sup f = true ↔ ∃ (x : α) (hx : x ∈ s), f ⟨x, hx⟩ = true := by
  have hsup : ∀ t : Finset {x // x ∈ s}, t.sup f = true ↔ ∃ y ∈ t, f y = true := fun t ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t _ ih => rw [Finset.sup_insert, bool_sup_eq_true_iff, ih]; simp
  rw [hsup]
  exact ⟨fun ⟨⟨x, hx⟩, _, hfx⟩ ↦ ⟨x, hx, hfx⟩,
    fun ⟨x, hx, hfx⟩ ↦ ⟨⟨x, hx⟩, Finset.mem_attach _ _, hfx⟩⟩

/-- Sum of entries of `A : MaxPlusMat k`. -/
def entrySumMaxPlus {k : ℕ} (A : MaxPlusMat k) : ℕ := ∑ i : Fin k, ∑ j : Fin k, A i j

lemma entrySumMaxPlus_def {k : ℕ} (A : MaxPlusMat k) :
    entrySumMaxPlus A = ∑ i : Fin k, ∑ j : Fin k, A i j := rfl

/-- Sum of entries of `A : MaxTimesMat k`. -/
def entrySumMaxTimes {k : ℕ} (A : MaxTimesMat k) : ℕ := ∑ i : Fin k, ∑ j : Fin k, (A i j : ℕ)

lemma entrySumMaxTimes_def {k : ℕ} (A : MaxTimesMat k) :
    entrySumMaxTimes A = ∑ i : Fin k, ∑ j : Fin k, (A i j : ℕ) := rfl

private lemma sum_lt_sum_matrix {k : ℕ} {A B : Fin k → Fin k → ℕ}
    (hle : ∀ i j : Fin k, A i j ≤ B i j) (hne : ∃ i₀ j₀ : Fin k, A i₀ j₀ ≠ B i₀ j₀) :
    (∑ i : Fin k, ∑ j : Fin k, A i j) < ∑ i : Fin k, ∑ j : Fin k, B i j := by
  obtain ⟨i₀, j₀, hij⟩ := hne
  exact Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_lt_sum (fun j _ ↦ hle i₀ j)
      ⟨j₀, Finset.mem_univ j₀, lt_of_le_of_ne (hle i₀ j₀) hij⟩⟩

theorem entrySumMaxPlus_lt_of_mul_eq {k : ℕ} [NeZero k] {W X C : MaxPlusMat k}
    (hmul : mulMaxPlus W X = C) (hne : X ≠ C) : entrySumMaxPlus X < entrySumMaxPlus C := by
  refine sum_lt_sum_matrix (fun i j ↦ hmul ▸ entry_le_mulMaxPlus_right W X i j) ?_
  by_contra! hall; exact hne (funext fun i ↦ funext fun j ↦ hall i j)

theorem entrySumMaxTimes_lt_of_mul_eq {k : ℕ} [NeZero k] {W X C : MaxTimesMat k}
    (hmul : mulMaxTimes W X = C) (hne : X ≠ C) : entrySumMaxTimes X < entrySumMaxTimes C := by
  refine sum_lt_sum_matrix
    (fun i j ↦ hmul ▸ (PNat.coe_le_coe _ _).mpr (entry_le_mulMaxTimes_right W X i j)) ?_
  by_contra! hall; exact hne (funext fun i ↦ funext fun j ↦ PNat.eq (hall i j))

/-- Recursive dynamic programming decision procedure for $\mathbf{SSP}(\mathcal{M}_{\max,+}^k)$. -/
def solveSSPMaxPlus {k : ℕ} [NeZero k] : TropInst (MaxPlusMat k) → Bool
  | ⟨[], _⟩ => false
  | ⟨W :: ws, C⟩ =>
    decide (W = C) || solveSSPMaxPlus ⟨ws, C⟩ ||
      (linSolFinsetMaxPlus W C).attach.sup fun X ↦ solveSSPMaxPlus ⟨ws, X.1⟩
termination_by I => I.weights.length

@[simp, grind =]
theorem solveSSPMaxPlus_nil {k : ℕ} [NeZero k] (C : MaxPlusMat k) :
    solveSSPMaxPlus ⟨[], C⟩ = false := by unfold solveSSPMaxPlus; rfl

theorem solveSSPMaxPlus_cons {k : ℕ} [NeZero k] (W : MaxPlusMat k) (ws : List (MaxPlusMat k))
    (C : MaxPlusMat k) :
    solveSSPMaxPlus ⟨W :: ws, C⟩ =
      (decide (W = C) || solveSSPMaxPlus ⟨ws, C⟩ ||
        (linSolFinsetMaxPlus W C).attach.sup fun X ↦ solveSSPMaxPlus ⟨ws, X.1⟩) := by
  conv_lhs => unfold solveSSPMaxPlus

/-- Recursive dynamic programming decision procedure for
$\mathbf{SSP}(\mathcal{M}_{\max,\times}^k)$. -/
def solveSSPMaxTimes {k : ℕ} [NeZero k] : TropInst (MaxTimesMat k) → Bool
  | ⟨[], _⟩ => false
  | ⟨W :: ws, C⟩ =>
    decide (W = C) || solveSSPMaxTimes ⟨ws, C⟩ ||
      (linSolFinsetMaxTimes W C).attach.sup fun X ↦ solveSSPMaxTimes ⟨ws, X.1⟩
termination_by I => I.weights.length

@[simp, grind =]
theorem solveSSPMaxTimes_nil {k : ℕ} [NeZero k] (C : MaxTimesMat k) :
    solveSSPMaxTimes ⟨[], C⟩ = false := by unfold solveSSPMaxTimes; rfl

theorem solveSSPMaxTimes_cons {k : ℕ} [NeZero k] (W : MaxTimesMat k) (ws : List (MaxTimesMat k))
    (C : MaxTimesMat k) :
    solveSSPMaxTimes ⟨W :: ws, C⟩ =
      (decide (W = C) || solveSSPMaxTimes ⟨ws, C⟩ ||
        (linSolFinsetMaxTimes W C).attach.sup fun X ↦ solveSSPMaxTimes ⟨ws, X.1⟩) := by
  conv_lhs => unfold solveSSPMaxTimes

/-- Recursive dynamic programming decision procedure for $\mathbf{KP}(\mathcal{M}_{\max,+}^k)$. -/
def solveKPMaxPlus {k : ℕ} [NeZero k] : TropInst (MaxPlusMat k) → Bool
  | ⟨[], _⟩ => false
  | ⟨W :: ws, C⟩ =>
    decide (W = C) || solveKPMaxPlus ⟨ws, C⟩ ||
      (linSolFinsetMaxPlus W C).attach.sup fun X ↦
        solveKPMaxPlus ⟨ws, X.1⟩ || if _hne : X.1 ≠ C then solveKPMaxPlus ⟨W :: ws, X.1⟩ else false
termination_by I => (I.weights.length, entrySumMaxPlus I.target)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp)
  · exact Prod.Lex.left _ _ (by simp)
  · exact Prod.Lex.right _ (entrySumMaxPlus_lt_of_mul_eq
      (mem_linSolMaxPlus_iff.mp (mem_linSolFinsetMaxPlus_iff.mp X.2)) _hne)

@[simp, grind =]
theorem solveKPMaxPlus_nil {k : ℕ} [NeZero k] (C : MaxPlusMat k) :
    solveKPMaxPlus ⟨[], C⟩ = false := by unfold solveKPMaxPlus; rfl

theorem solveKPMaxPlus_cons {k : ℕ} [NeZero k] (W : MaxPlusMat k) (ws : List (MaxPlusMat k))
    (C : MaxPlusMat k) :
    solveKPMaxPlus ⟨W :: ws, C⟩ =
      (decide (W = C) || solveKPMaxPlus ⟨ws, C⟩ ||
        (linSolFinsetMaxPlus W C).attach.sup fun X ↦
          solveKPMaxPlus ⟨ws, X.1⟩ || (decide (X.1 ≠ C) && solveKPMaxPlus ⟨W :: ws, X.1⟩)) := by
  conv_lhs => unfold solveKPMaxPlus
  congr 1; refine Finset.sup_congr rfl fun X _ ↦ ?_; by_cases hne : X.1 ≠ C <;> simp [hne]

/-- Recursive dynamic programming decision procedure for
$\mathbf{KP}(\mathcal{M}_{\max,\times}^k)$. -/
def solveKPMaxTimes {k : ℕ} [NeZero k] : TropInst (MaxTimesMat k) → Bool
  | ⟨[], _⟩ => false
  | ⟨W :: ws, C⟩ =>
    decide (W = C) || solveKPMaxTimes ⟨ws, C⟩ ||
      (linSolFinsetMaxTimes W C).attach.sup fun X ↦
        solveKPMaxTimes ⟨ws, X.1⟩ ||
          if _hne : X.1 ≠ C then solveKPMaxTimes ⟨W :: ws, X.1⟩ else false
termination_by I => (I.weights.length, entrySumMaxTimes I.target)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp)
  · exact Prod.Lex.left _ _ (by simp)
  · exact Prod.Lex.right _ (entrySumMaxTimes_lt_of_mul_eq
      (mem_linSolMaxTimes_iff.mp (mem_linSolFinsetMaxTimes_iff.mp X.2)) _hne)

@[simp, grind =]
theorem solveKPMaxTimes_nil {k : ℕ} [NeZero k] (C : MaxTimesMat k) :
    solveKPMaxTimes ⟨[], C⟩ = false := by unfold solveKPMaxTimes; rfl

theorem solveKPMaxTimes_cons {k : ℕ} [NeZero k] (W : MaxTimesMat k) (ws : List (MaxTimesMat k))
    (C : MaxTimesMat k) :
    solveKPMaxTimes ⟨W :: ws, C⟩ =
      (decide (W = C) || solveKPMaxTimes ⟨ws, C⟩ ||
        (linSolFinsetMaxTimes W C).attach.sup fun X ↦
          solveKPMaxTimes ⟨ws, X.1⟩ || (decide (X.1 ≠ C) && solveKPMaxTimes ⟨W :: ws, X.1⟩)) := by
  conv_lhs => unfold solveKPMaxTimes
  congr 1; refine Finset.sup_congr rfl fun X _ ↦ ?_; by_cases hne : X.1 ≠ C <;> simp [hne]

private theorem ssp_rec_eq_true_iff {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S)
    (hpow1 : ∀ W : S, powPos W 1 = W) (solve : TropInst S → Bool)
    (hnil : ∀ C : S, solve ⟨[], C⟩ = false)
    (hcons : ∀ (W : S) (ws : List S) (C : S), solve ⟨W :: ws, C⟩ = true ↔
      W = C ∨ solve ⟨ws, C⟩ = true ∨ ∃ X : S, mul W X = C ∧ solve ⟨ws, X⟩ = true)
    (I : TropInst S) : solve I = true ↔ I ∈ semigroupSSP mul powPos := by
  rcases I with ⟨ws, C⟩; induction ws generalizing C with
  | nil => simp [hnil, mem_semigroupSSP_iff]
  | cons W ws ih =>
    rw [hcons, mem_semigroupSSP_iff]; constructor
    · rintro (rfl | hskip | ⟨X, hmul, hX⟩)
      · refine ⟨1 :: List.replicate ws.length 0, by simp, fun x hx ↦ ?_, by simp [hpow1]⟩
        rcases List.mem_cons.mp hx with rfl | hmem; exacts [le_rfl, by simp at hmem; omega]
      · obtain ⟨xs, hlen, h01, hev⟩ := (ih C).mp hskip
        exact ⟨0 :: xs, by simp [hlen],
          fun x hx ↦ by rcases List.mem_cons.mp hx with rfl | hm; exacts [Nat.zero_le _, h01 x hm],
          by simp [hev]⟩
      · obtain ⟨xs, hlen, h01, hev⟩ := (ih X).mp hX
        exact ⟨1 :: xs, by simp [hlen],
          fun x hx ↦ by rcases List.mem_cons.mp hx with rfl | hm; exacts [le_rfl, h01 x hm],
          by simp [hev, hpow1, hmul]⟩
    · rintro ⟨exps, hlen, h01, hev⟩
      cases exps with
      | nil => simp at hlen
      | cons x xs =>
        have hlen' : xs.length = ws.length := by simpa using hlen
        have hxs01 : ∀ y ∈ xs, y ≤ 1 := fun y hy ↦ h01 y (List.mem_cons_of_mem _ hy)
        rcases (by have := h01 x List.mem_cons_self; omega : x = 0 ∨ x = 1) with rfl | rfl
        · rw [evalSubprod_cons_zero] at hev
          exact Or.inr (Or.inl ((ih C).mpr ⟨xs, hlen', hxs01, hev⟩))
        · rw [evalSubprod_cons_succ, hpow1] at hev
          cases htail : evalSubprod mul powPos ws xs with
          | none => rw [htail, Option.some.injEq] at hev; exact Or.inl hev
          | some X =>
            rw [htail, Option.some.injEq] at hev
            exact Or.inr (Or.inr ⟨X, hev, (ih X).mpr ⟨xs, hlen', hxs01, htail⟩⟩)

private theorem kp_rec_eq_true_iff {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S)
    (measure : S → ℕ) (hassoc : ∀ A B C : S, mul (mul A B) C = mul A (mul B C))
    (hpow1 : ∀ W : S, powPos W 1 = W)
    (hpow_succ_left : ∀ (W : S) {x : ℕ}, 1 ≤ x → powPos W (x + 1) = mul W (powPos W x))
    (hdec : ∀ W X C : S, mul W X = C → X ≠ C → measure X < measure C)
    (solve : TropInst S → Bool) (hnil : ∀ C : S, solve ⟨[], C⟩ = false)
    (hcons : ∀ (W : S) (ws : List S) (C : S), solve ⟨W :: ws, C⟩ = true ↔
      W = C ∨ solve ⟨ws, C⟩ = true ∨
        ∃ X : S, mul W X = C ∧ (solve ⟨ws, X⟩ = true ∨ (X ≠ C ∧ solve ⟨W :: ws, X⟩ = true)))
    (I : TropInst S) : solve I = true ↔ I ∈ semigroupKP mul powPos := by
  have hpeel : ∀ (W : S) (ws : List S) (y : ℕ) (xs : List ℕ) (C : S),
      evalSubprod mul powPos (W :: ws) ((y + 2) :: xs) = some C →
        ∃ X : S, mul W X = C ∧ evalSubprod mul powPos (W :: ws) ((y + 1) :: xs) = some X := by
    intro W ws y xs C hev; rw [evalSubprod_cons_succ, hpow_succ_left W (Nat.succ_pos y)] at hev
    cases htail : evalSubprod mul powPos ws xs with
    | none => rw [htail, Option.some.injEq] at hev; exact ⟨powPos W (y + 1), hev, by simp [htail]⟩
    | some P =>
      rw [htail, Option.some.injEq, hassoc] at hev
      exact ⟨mul (powPos W (y + 1)) P, hev, by simp [htail]⟩
  rcases I with ⟨ws, C⟩; induction ws generalizing C with
  | nil => simp [hnil, mem_semigroupKP_iff]
  | cons W ws ih =>
    constructor
    · intro htrue
      have hsound : ∀ (m : ℕ) (Y : S), measure Y = m → solve ⟨W :: ws, Y⟩ = true →
          ⟨W :: ws, Y⟩ ∈ semigroupKP mul powPos := by
        intro m; induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro Y hm hsol; rw [hcons] at hsol
          rcases hsol with rfl | hskip | ⟨X, hmul, hX | ⟨hne, hsame⟩⟩
          · exact ⟨1 :: List.replicate ws.length 0, by simp, by simp [hpow1]⟩
          · obtain ⟨xs, hlen, hev⟩ := (ih Y).mp hskip
            exact ⟨0 :: xs, by simp [hlen], by simp [hev]⟩
          · obtain ⟨xs, hlen, hev⟩ := (ih X).mp hX
            exact ⟨1 :: xs, by simp [hlen], by simp [hev, hpow1, hmul]⟩
          · obtain ⟨exps, hlen, hev⟩ := ihm (measure X) (hm ▸ hdec W X Y hmul hne) X rfl hsame
            cases exps with
            | nil => simp at hlen
            | cons x xs =>
              have hlen' : xs.length = ws.length := by simpa using hlen
              cases x with
              | zero =>
                rw [evalSubprod_cons_zero] at hev
                exact ⟨1 :: xs, by simp [hlen'], by simp [hev, hpow1, hmul]⟩
              | succ y =>
                refine ⟨(y + 2) :: xs, by simp [hlen'], ?_⟩
                rw [evalSubprod_cons_succ] at hev ⊢; rw [hpow_succ_left W (Nat.succ_pos y)]
                cases htail : evalSubprod mul powPos ws xs with
                | none => rw [htail, Option.some.injEq] at hev; simp [hev, hmul]
                | some P => rw [htail, Option.some.injEq] at hev; simp [hassoc, hev, hmul]
      exact hsound (measure C) C rfl htrue
    · rintro ⟨exps₀, hlen₀, hev₀⟩
      have hcomp : ∀ (m : ℕ) (Y : S),
          (∃ exps : List ℕ, exps.length = (W :: ws).length ∧
            evalSubprod mul powPos (W :: ws) exps = some Y ∧ exps.sum = m) →
          solve ⟨W :: ws, Y⟩ = true := by
        intro m; induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro Y ⟨exps, hlen, hev, hsum⟩; cases exps with
          | nil => simp at hlen
          | cons x xs =>
            have hlen' : xs.length = ws.length := by simpa using hlen
            match x with
            | 0 =>
              rw [evalSubprod_cons_zero] at hev
              exact (hcons W ws Y).mpr (Or.inr (Or.inl ((ih Y).mpr ⟨xs, hlen', hev⟩)))
            | 1 =>
              rw [evalSubprod_cons_succ, hpow1] at hev
              cases htail : evalSubprod mul powPos ws xs with
              | none =>
                rw [htail, Option.some.injEq] at hev; exact (hcons W ws Y).mpr (Or.inl hev)
              | some X =>
                rw [htail, Option.some.injEq] at hev
                exact (hcons W ws Y).mpr
                  (Or.inr (Or.inr ⟨X, hev, Or.inl ((ih X).mpr ⟨xs, hlen', htail⟩)⟩))
            | y + 2 =>
              obtain ⟨X, hmul, hevX⟩ := hpeel W ws y xs Y hev
              have hlt : ((y + 1) :: xs).sum < m := by simp only [List.sum_cons] at hsum ⊢; omega
              by_cases hXY : X = Y
              · exact hXY ▸ ihm _ hlt X ⟨(y + 1) :: xs, by simp [hlen'], hevX, rfl⟩
              · exact (hcons W ws Y).mpr (Or.inr (Or.inr ⟨X, hmul,
                  Or.inr ⟨hXY, ihm _ hlt X ⟨(y + 1) :: xs, by simp [hlen'], hevX, rfl⟩⟩⟩))
      exact hcomp exps₀.sum C ⟨exps₀, hlen₀, hev₀, rfl⟩

theorem solveSSPMaxPlus_cons_iff {k : ℕ} [NeZero k] (W : MaxPlusMat k)
    (ws : List (MaxPlusMat k)) (C : MaxPlusMat k) :
    solveSSPMaxPlus ⟨W :: ws, C⟩ = true ↔
      W = C ∨ solveSSPMaxPlus ⟨ws, C⟩ = true ∨
        ∃ X : MaxPlusMat k, mulMaxPlus W X = C ∧ solveSSPMaxPlus ⟨ws, X⟩ = true := by
  rw [solveSSPMaxPlus_cons]
  simp only [Bool.or_eq_true, decide_eq_true_eq, finset_attach_sup_bool_eq_true_iff, or_assoc]
  exact Iff.or Iff.rfl (Iff.or Iff.rfl
    ⟨fun ⟨X, hX, hs⟩ ↦ ⟨X, mem_linSolMaxPlus_iff.mp (mem_linSolFinsetMaxPlus_iff.mp hX), hs⟩,
     fun ⟨X, hm, hs⟩ ↦ ⟨X, mem_linSolFinsetMaxPlus_iff.mpr (mem_linSolMaxPlus_iff.mpr hm), hs⟩⟩)

theorem solveSSPMaxTimes_cons_iff {k : ℕ} [NeZero k] (W : MaxTimesMat k)
    (ws : List (MaxTimesMat k)) (C : MaxTimesMat k) :
    solveSSPMaxTimes ⟨W :: ws, C⟩ = true ↔
      W = C ∨ solveSSPMaxTimes ⟨ws, C⟩ = true ∨
        ∃ X : MaxTimesMat k, mulMaxTimes W X = C ∧ solveSSPMaxTimes ⟨ws, X⟩ = true := by
  rw [solveSSPMaxTimes_cons]
  simp only [Bool.or_eq_true, decide_eq_true_eq, finset_attach_sup_bool_eq_true_iff, or_assoc]
  exact Iff.or Iff.rfl (Iff.or Iff.rfl
    ⟨fun ⟨X, hX, hs⟩ ↦ ⟨X, mem_linSolMaxTimes_iff.mp (mem_linSolFinsetMaxTimes_iff.mp hX), hs⟩,
     fun ⟨X, hm, hs⟩ ↦ ⟨X, mem_linSolFinsetMaxTimes_iff.mpr (mem_linSolMaxTimes_iff.mpr hm), hs⟩⟩)

theorem solveKPMaxPlus_cons_iff {k : ℕ} [NeZero k] (W : MaxPlusMat k)
    (ws : List (MaxPlusMat k)) (C : MaxPlusMat k) :
    solveKPMaxPlus ⟨W :: ws, C⟩ = true ↔
      W = C ∨ solveKPMaxPlus ⟨ws, C⟩ = true ∨ ∃ X : MaxPlusMat k, mulMaxPlus W X = C ∧
        (solveKPMaxPlus ⟨ws, X⟩ = true ∨ (X ≠ C ∧ solveKPMaxPlus ⟨W :: ws, X⟩ = true)) := by
  rw [solveKPMaxPlus_cons]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    finset_attach_sup_bool_eq_true_iff, or_assoc]
  exact Iff.or Iff.rfl (Iff.or Iff.rfl
    ⟨fun ⟨X, hX, hs⟩ ↦ ⟨X, mem_linSolMaxPlus_iff.mp (mem_linSolFinsetMaxPlus_iff.mp hX), hs⟩,
     fun ⟨X, hm, hs⟩ ↦ ⟨X, mem_linSolFinsetMaxPlus_iff.mpr (mem_linSolMaxPlus_iff.mpr hm), hs⟩⟩)

theorem solveKPMaxTimes_cons_iff {k : ℕ} [NeZero k] (W : MaxTimesMat k)
    (ws : List (MaxTimesMat k)) (C : MaxTimesMat k) :
    solveKPMaxTimes ⟨W :: ws, C⟩ = true ↔
      W = C ∨ solveKPMaxTimes ⟨ws, C⟩ = true ∨ ∃ X : MaxTimesMat k, mulMaxTimes W X = C ∧
        (solveKPMaxTimes ⟨ws, X⟩ = true ∨ (X ≠ C ∧ solveKPMaxTimes ⟨W :: ws, X⟩ = true)) := by
  rw [solveKPMaxTimes_cons]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    finset_attach_sup_bool_eq_true_iff, or_assoc]
  exact Iff.or Iff.rfl (Iff.or Iff.rfl
    ⟨fun ⟨X, hX, hs⟩ ↦ ⟨X, mem_linSolMaxTimes_iff.mp (mem_linSolFinsetMaxTimes_iff.mp hX), hs⟩,
     fun ⟨X, hm, hs⟩ ↦ ⟨X, mem_linSolFinsetMaxTimes_iff.mpr (mem_linSolMaxTimes_iff.mpr hm), hs⟩⟩)

/-- Exact decision equivalence for `solveSSPMaxPlus`: returns `true` if and only if
`I ∈ sspMaxPlus k`. -/
theorem solveSSPMaxPlus_eq_true_iff {k : ℕ} [NeZero k] (I : TropInst (MaxPlusMat k)) :
    solveSSPMaxPlus I = true ↔ I ∈ sspMaxPlus k :=
  sspMaxPlus_def k ▸ ssp_rec_eq_true_iff mulMaxPlus powMaxPlus powMaxPlus_one solveSSPMaxPlus
    solveSSPMaxPlus_nil solveSSPMaxPlus_cons_iff I

/-- Exact decision equivalence for `solveSSPMaxTimes`: returns `true` if and only if
`I ∈ sspMaxTimes k`. -/
theorem solveSSPMaxTimes_eq_true_iff {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    solveSSPMaxTimes I = true ↔ I ∈ sspMaxTimes k :=
  sspMaxTimes_def k ▸ ssp_rec_eq_true_iff mulMaxTimes powMaxTimes powMaxTimes_one solveSSPMaxTimes
    solveSSPMaxTimes_nil solveSSPMaxTimes_cons_iff I

/-- Exact decision equivalence for `solveKPMaxPlus`: returns `true` if and only if
`I ∈ kpMaxPlus k`. -/
theorem solveKPMaxPlus_eq_true_iff {k : ℕ} [NeZero k] (I : TropInst (MaxPlusMat k)) :
    solveKPMaxPlus I = true ↔ I ∈ kpMaxPlus k :=
  kpMaxPlus_def k ▸ kp_rec_eq_true_iff mulMaxPlus powMaxPlus entrySumMaxPlus mulMaxPlus_assoc
    powMaxPlus_one (fun W _ hx ↦ by rw [Nat.add_comm, powMaxPlus_add W le_rfl hx, powMaxPlus_one])
    (fun _ _ _ ↦ entrySumMaxPlus_lt_of_mul_eq) solveKPMaxPlus solveKPMaxPlus_nil
    solveKPMaxPlus_cons_iff I

/-- Exact decision equivalence for `solveKPMaxTimes`: returns `true` if and only if
`I ∈ kpMaxTimes k`. -/
theorem solveKPMaxTimes_eq_true_iff {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    solveKPMaxTimes I = true ↔ I ∈ kpMaxTimes k :=
  kpMaxTimes_def k ▸ kp_rec_eq_true_iff mulMaxTimes powMaxTimes entrySumMaxTimes mulMaxTimes_assoc
    powMaxTimes_one
    (fun W _ hx ↦ by rw [Nat.add_comm, powMaxTimes_add W le_rfl hx, powMaxTimes_one])
    (fun _ _ _ ↦ entrySumMaxTimes_lt_of_mul_eq) solveKPMaxTimes solveKPMaxTimes_nil
    solveKPMaxTimes_cons_iff I

/-! ### Part 3: Bottom-Up Memo-Table Evaluation and Equivalence with Algorithms 1 & 2 -/

/-- SSP / initial-row DP step. -/
def dpStepSSP {S : Type} [DecidableEq S] (mul : S → S → S) (W : S) (B : ℕ)
    (dec : ℕ → S) (row : List Bool) : List Bool :=
  (List.range B).map fun idx ↦
    decide (W = dec idx) || row.getD idx false ||
      (List.range B).any fun idx' ↦ decide (mul W (dec idx') = dec idx) && row.getD idx' false

@[simp, grind =]
lemma length_dpStepSSP {S : Type} [DecidableEq S] (mul : S → S → S) (W : S) (B : ℕ)
    (dec : ℕ → S) (row : List Bool) : (dpStepSSP mul W B dec row).length = B := by
  simp [dpStepSSP]

/-- KP relaxation DP step. -/
def dpRelaxKP {S : Type} [DecidableEq S] (mul : S → S → S) (W : S) (B : ℕ)
    (dec : ℕ → S) (row : List Bool) : List Bool :=
  (List.range B).map fun idx ↦
    row.getD idx false ||
      (List.range B).any fun idx' ↦
        decide (mul W (dec idx') = dec idx) && !(decide (dec idx' = dec idx)) &&
          row.getD idx' false

@[simp, grind =]
lemma length_dpRelaxKP {S : Type} [DecidableEq S] (mul : S → S → S) (W : S) (B : ℕ)
    (dec : ℕ → S) (row : List Bool) : (dpRelaxKP mul W B dec row).length = B := by
  simp [dpRelaxKP]

/-- Iterated bottom-up memo-table evaluator unifying Algorithms 1 & 2 (`R I = 0` for SSP). -/
def dpEvalKP {S : Type} [DecidableEq S] (mul : S → S → S)
    (B R : TropInst S → ℕ) (dec : TropInst S → ℕ → S) (enc : TropInst S → S → ℕ)
    (I : TropInst S) : Bool :=
  (iterUnary
    (fun p : (TropInst S × ℕ) × List Bool ↦
      iterUnary
        (fun q : (((TropInst S × ℕ) × List Bool) × ℕ) × List Bool ↦
          dpRelaxKP mul
            (q.1.1.1.1.weights.getD (q.1.1.1.1.weights.length - 1 - q.1.1.1.2) q.1.1.1.1.target)
            (B q.1.1.1.1) (dec q.1.1.1.1) q.2)
        (fun p' ↦
          dpStepSSP mul (p'.1.1.weights.getD (p'.1.1.weights.length - 1 - p'.1.2) p'.1.1.target)
            (B p'.1.1) (dec p'.1.1) p'.2)
        p (R p.1.1))
    (fun J ↦ List.replicate (B J) false) I I.weights.length).getD (enc I I.target) false

private lemma getD_map_range (B : ℕ) (f : ℕ → Bool) {idx : ℕ} (hidx : idx < B) :
    ((List.range B).map f).getD idx false = f idx := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx]), Option.getD_some,
    List.getElem_map, List.getElem_range]

/-- Length preservation for `iterUnary` under invariant-length step functions. -/
theorem length_iterUnary_eq {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (B : α → ℕ) (hinit : ∀ x, (init x).length = B x)
    (hstep : ∀ x k s, (step ((x, k), s)).length = B x) (x : α) (n : ℕ) :
    (iterUnary step init x n).length = B x := by
  cases n with
  | zero => rw [iterUnary_zero]; exact hinit x
  | succ n' => rw [iterUnary_succ]; exact hstep x n' _

/-- Exact equivalence between the bottom-up memo-table evaluator `dpEvalKP` and any recursive
solver satisfying the Algorithm 1/2 recurrence. -/
theorem dpEval_eq_solve {S : Type} [DecidableEq S] (allowRep : Bool) (mul : S → S → S)
    (measure : S → ℕ) (M_bound : TropInst S → S → Prop)
    (B R : TropInst S → ℕ) (dec : TropInst S → ℕ → S) (enc : TropInst S → S → ℕ)
    (solve : TropInst S → Bool) (hnil : ∀ C : S, solve ⟨[], C⟩ = false)
    (hcons : ∀ (W : S) (ws : List S) (C : S), solve ⟨W :: ws, C⟩ = true ↔
      W = C ∨ solve ⟨ws, C⟩ = true ∨ ∃ X : S, mul W X = C ∧
        (solve ⟨ws, X⟩ = true ∨ (allowRep = true ∧ X ≠ C ∧ solve ⟨W :: ws, X⟩ = true)))
    (hR0 : allowRep = false → ∀ I, R I = 0)
    (htarget : ∀ I : TropInst S, M_bound I I.target)
    (hdec : ∀ (I : TropInst S) {idx : ℕ}, idx < B I → M_bound I (dec I idx))
    (henc : ∀ (I : TropInst S) {Y : S}, M_bound I Y → enc I Y < B I ∧ dec I (enc I Y) = Y)
    (hmul_closed : ∀ (I : TropInst S) {W X Y : S}, M_bound I Y → mul W X = Y → M_bound I X)
    (hmeas_lt : allowRep = true → ∀ {W X Y : S}, mul W X = Y → X ≠ Y → measure X < measure Y)
    (hmeas_le : ∀ (I : TropInst S) {idx : ℕ}, idx < B I → measure (dec I idx) ≤ R I)
    (I : TropInst S) : dpEvalKP mul B R dec enc I = solve I := by
  let relaxFn : (((TropInst S × ℕ) × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    dpRelaxKP mul
      (q.1.1.1.1.weights.getD (q.1.1.1.1.weights.length - 1 - q.1.1.1.2) q.1.1.1.1.target)
      (B q.1.1.1.1) (dec q.1.1.1.1) q.2
  let seedFn : (TropInst S × ℕ) × List Bool → List Bool := fun p' ↦
    dpStepSSP mul (p'.1.1.weights.getD (p'.1.1.weights.length - 1 - p'.1.2) p'.1.1.target)
      (B p'.1.1) (dec p'.1.1) p'.2
  let outerStep : (TropInst S × ℕ) × List Bool → List Bool := fun p ↦
    iterUnary relaxFn seedFn p (R p.1.1)
  have hinv : ∀ s ≤ I.weights.length, ∀ idx < B I,
      (iterUnary outerStep (fun J ↦ List.replicate (B J) false) I s).getD idx false =
        solve ⟨I.weights.drop (I.weights.length - s), dec I idx⟩ := by
    intro s; induction s with
    | zero => intro _ idx hidx; simp [iterUnary_zero, List.getD_eq_getElem?_getD, hidx, hnil]
    | succ s ih =>
      intro hs idx hidx
      let prev := iterUnary outerStep (fun J ↦ List.replicate (B J) false) I s
      have ih_val := ih (by omega)
      have hr_lt : I.weights.length - 1 - s < I.weights.length := by omega
      let W := I.weights[I.weights.length - 1 - s]
      let ws' := I.weights.drop (I.weights.length - s)
      have hdrop : I.weights.drop (I.weights.length - (s + 1)) = W :: ws' := by
        dsimp only [W, ws']
        rw [show I.weights.length - (s + 1) = I.weights.length - 1 - s by omega,
          show I.weights.length - s = (I.weights.length - 1 - s) + 1 by omega]
        exact List.drop_eq_getElem_cons hr_lt
      have hgetD : I.weights.getD (I.weights.length - 1 - s) I.target = W := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
      let rowAt (t : ℕ) := iterUnary relaxFn seedFn ((I, s), prev) t
      have hrow0 : ∀ i < B I, (rowAt 0).getD i false = true ↔
          W = dec I i ∨ solve ⟨ws', dec I i⟩ = true ∨
            ∃ X : S, mul W X = dec I i ∧ solve ⟨ws', X⟩ = true := by
        intro i hi; dsimp only [rowAt]; rw [iterUnary_zero]; dsimp only [seedFn]
        rw [hgetD, dpStepSSP, getD_map_range (B I) _ hi, ih_val i hi]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
          List.mem_range, or_assoc]
        refine Iff.or Iff.rfl (Iff.or Iff.rfl ⟨fun ⟨idx', hidx', hmul, hval⟩ ↦
          ⟨dec I idx', hmul, (ih_val idx' hidx') ▸ hval⟩, fun ⟨X, hmul, hval⟩ ↦ ?_⟩)
        obtain ⟨he_lt, he_eq⟩ := henc I (hmul_closed I (hdec I hi) hmul)
        exact ⟨enc I X, he_lt, he_eq.symm ▸ hmul, by rw [ih_val (enc I X) he_lt, he_eq]; exact hval⟩
      have hrow_mono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → ∀ i < B I,
          (rowAt t₁).getD i false = true → (rowAt t₂).getD i false = true := by
        intro t₁ t₂ hle; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        induction d with
        | zero => intro _ _ h; exact h
        | succ d ihd =>
          intro i hi h; dsimp only [rowAt]; rw [Nat.add_succ, iterUnary_succ]; dsimp only [relaxFn]
          rw [hgetD, dpRelaxKP, getD_map_range (B I) _ hi]
          exact Bool.or_eq_true _ _ |>.mpr (Or.inl (ihd (by omega) i hi h))
      have hsound : ∀ (t : ℕ), (allowRep = false → t = 0) → ∀ i < B I,
          (rowAt t).getD i false = true → solve ⟨W :: ws', dec I i⟩ = true := by
        intro t; induction t with
        | zero =>
          intro _ i hi h0; rw [hrow0 i hi] at h0; rw [hcons]
          rcases h0 with hW | hprev | ⟨X, hmul, hX⟩
          · exact Or.inl hW
          · exact Or.inr (Or.inl hprev)
          · exact Or.inr (Or.inr ⟨X, hmul, Or.inl hX⟩)
        | succ t iht =>
          intro hrep i hi ht1
          have har : allowRep = true := by
            cases allowRep; exacts [absurd (hrep rfl) (by omega), rfl]
          dsimp only [rowAt] at ht1; rw [iterUnary_succ] at ht1; dsimp only [relaxFn] at ht1
          rw [hgetD, dpRelaxKP, getD_map_range (B I) _ hi] at ht1
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq, List.any_eq_true, List.mem_range] at ht1
          rcases ht1 with ht | ⟨idx', hidx', ⟨hmul, hne⟩, hprev'⟩
          · exact iht (fun h ↦ absurd h (by simp [har])) i hi ht
          · exact (hcons W ws' (dec I i)).mpr (Or.inr (Or.inr
              ⟨dec I idx', hmul, Or.inr ⟨har, hne,
                iht (fun h ↦ absurd h (by simp [har])) idx' hidx' hprev'⟩⟩))
      have hcomp : ∀ (t i : ℕ), i < B I → measure (dec I i) ≤ t →
          solve ⟨W :: ws', dec I i⟩ = true → (rowAt t).getD i false = true := by
        intro t; induction t with
        | zero =>
          intro i hi hm0 hsol; rw [hcons] at hsol; rw [hrow0 i hi]
          rcases hsol with hW | hskip | ⟨X, hmul, hX | ⟨har, hne, _⟩⟩
          · exact Or.inl hW
          · exact Or.inr (Or.inl hskip)
          · exact Or.inr (Or.inr ⟨X, hmul, hX⟩)
          · exact absurd (hmeas_lt har hmul hne) (by omega)
        | succ t iht =>
          intro i hi hmt hsol; rw [hcons] at hsol
          rcases hsol with hW | hskip | ⟨X, hmul, hX | ⟨har, hne, hsame⟩⟩
          · exact hrow_mono (Nat.zero_le _) i hi ((hrow0 i hi).mpr (Or.inl hW))
          · exact hrow_mono (Nat.zero_le _) i hi ((hrow0 i hi).mpr (Or.inr (Or.inl hskip)))
          · exact hrow_mono (Nat.zero_le _) i hi ((hrow0 i hi).mpr (Or.inr (Or.inr ⟨X, hmul, hX⟩)))
          · obtain ⟨he_lt, he_eq⟩ := henc I (hmul_closed I (hdec I hi) hmul)
            have hX_meas : measure (dec I (enc I X)) ≤ t := by
              rw [he_eq]; have := hmeas_lt har hmul hne; omega
            have hrec := iht (enc I X) he_lt hX_meas (he_eq.symm ▸ hsame)
            dsimp only [rowAt]; rw [iterUnary_succ]; dsimp only [relaxFn]
            rw [hgetD, dpRelaxKP, getD_map_range (B I) _ hi]
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true, List.mem_range]
            exact Or.inr ⟨enc I X, he_lt, ⟨he_eq.symm ▸ hmul, he_eq.symm ▸ hne⟩, hrec⟩
      rw [iterUnary_succ, hdrop]
      exact Bool.eq_iff_iff.mpr
        ⟨hsound (R I) (fun h ↦ hR0 h I) idx hidx, hcomp (R I) idx hidx (hmeas_le I hidx)⟩
  obtain ⟨ht_lt, ht_eq⟩ := henc I (htarget I)
  simpa [dpEvalKP, outerStep, relaxFn, seedFn, ht_eq] using
    hinv I.weights.length le_rfl (enc I I.target) ht_lt

end Papers.arxiv_2503_09983
