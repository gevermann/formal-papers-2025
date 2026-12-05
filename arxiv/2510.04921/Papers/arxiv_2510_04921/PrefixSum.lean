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

public import Papers.arxiv_2510_04921.LinearOps
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ladner–Fischer Factorization, Weights, and Symmetric Pruning for Prefix Sum

This module formalizes the Prefix Sum matrix `P_n` (Eqs. `eq:prefix-sum-intro`, `eq:P`), the
recursive Ladner–Fischer `L`/`R` factorization and Lemma 1 (`eq:R-in-terms-of-L`,
`eq:L-in-terms-of-R`), Lemma 2 and Appendix A exact weight formulas (`O(n log n)` / `O(n)`),
and Appendix B symmetric pruning for arbitrary odd `m` from `arXiv:2510.04921`.

## Main definitions

* `Papers.arxiv_2510_04921.prefixSumMatrix`, `prefixSumGL`, `prefixSumUnitary`:
  the `n`-qubit Prefix Sum linear operation `P_n` (Eqs. `eq:prefix-sum-intro`, `eq:P`).
* `Papers.arxiv_2510_04921.lfSize`, `ladnerL`, `ladnerR`, `ladnerLInv`, `ladnerRInv`,
  `ladnerLGL`, `ladnerRGL`:
  recursive Ladner–Fischer factors for `n = 2^(k+1) - 1`.
* `Papers.arxiv_2510_04921.prunedL`, `prunedR`, `prunedLGL`, `prunedRGL`:
  symmetrically pruned Ladner–Fischer factors for arbitrary odd `m` (Appendix B).

## Main results

* `Papers.arxiv_2510_04921.ladnerR_eq_hadamard_conj_ladnerL`,
  `Papers.arxiv_2510_04921.ladnerL_eq_hadamard_conj_ladnerR`:
  Section 3.1 Lemma 1 (`eq:R-in-terms-of-L`, `eq:L-in-terms-of-R`).
* `Papers.arxiv_2510_04921.matrixWeight_ladnerL`, `matrixWeight_ladnerR`,
  `matrixWeight_ladnerLInv_le`, `matrixWeight_ladnerRInv_le`:
  Section 3.1 Lemma 2 & Appendix A exact weight formulas and `O(n log n)` / `O(n)` bounds.
* `Papers.arxiv_2510_04921.prunedRGL_mul_prunedLGL`,
  `Papers.arxiv_2510_04921.matrixWeight_prunedL_le`,
  `Papers.arxiv_2510_04921.matrixWeight_prunedL_ge`:
  Appendix B pruning correctness and upper/lower weight bounds.
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### The Prefix Sum linear operation `P_n` -/

/-- The `n × n` lower-triangular all-ones Prefix Sum matrix `P_n` over `𝔽₂`. -/
def prefixSumMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if j ≤ i then 1 else 0

/-- The inverse of `P_n` over `𝔽₂`: ones on the main diagonal and first subdiagonal. -/
def prefixSumInvMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if i = j ∨ i.val = j.val + 1 then 1 else 0

theorem prefixSumInvMatrix_mul_prefixSumMatrix (n : ℕ) :
    prefixSumInvMatrix n * prefixSumMatrix n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, prefixSumInvMatrix, prefixSumMatrix, Matrix.one_apply]
  by_cases hi0 : i.val = 0
  · rw [Finset.sum_eq_single i]
    · have hij : j ≤ i ↔ i = j := by
        constructor
        · intro h; apply Fin.ext; omega
        · intro h; subst h; exact le_rfl
      simp [hij]
    · intro k _ hki
      have hne : ¬(i = k ∨ i.val = k.val + 1) := by
        rintro (rfl | h)
        · exact hki rfl
        · omega
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · let prev : Fin n := ⟨i.val - 1, by omega⟩
    have hprev_ne : prev ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp [prev] at this; omega
    have hsum : (∑ k : Fin n,
        (if i = k ∨ i.val = k.val + 1 then (1 : ZMod 2) else 0) * (if j ≤ k then 1 else 0)) =
        (if j ≤ i then (1 : ZMod 2) else 0) + (if j ≤ prev then 1 else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, prev} : Finset (Fin n)))]
      · rw [Finset.sum_pair hprev_ne.symm]
        have hp : i.val = prev.val + 1 := by dsimp [prev]; omega
        simp [hp]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hne : ¬(i = k ∨ i.val = k.val + 1) := by
          rintro (rfl | h)
          · exact hk.1 rfl
          · exact hk.2 (Fin.ext (by dsimp [prev]; omega))
        simp [hne]
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬(i ≤ prev) := by
        intro h; have : i.val ≤ prev.val := h; dsimp [prev] at this; omega
      simp [hnot]
    · rw [ite_eq_right hij]
      by_cases hji : j ≤ i
      · have hjprev : j ≤ prev := by
          change j.val ≤ i.val - 1
          have hlt : j.val < i.val := lt_of_le_of_ne hji (fun h => hij (Fin.ext h).symm)
          omega
        rw [ite_eq_left hji, ite_eq_left hjprev]
        exact CharTwo.add_self_eq_zero 1
      · have hjprev : ¬(j ≤ prev) := by
          intro h; apply hji; exact le_trans h (by change prev.val ≤ i.val; dsimp [prev]; omega)
        rw [ite_eq_right hji, ite_eq_right hjprev, add_zero]

theorem prefixSumMatrix_mul_prefixSumInvMatrix (n : ℕ) :
    prefixSumMatrix n * prefixSumInvMatrix n = 1 :=
  mul_eq_one_comm.mp (prefixSumInvMatrix_mul_prefixSumMatrix n)

/-- The Prefix Sum matrix `P_n` as an element of `GL(n, 𝔽₂)`. -/
def prefixSumGL (n : ℕ) : GL (Fin n) (ZMod 2) where
  val := prefixSumMatrix n
  inv := prefixSumInvMatrix n
  val_inv := prefixSumMatrix_mul_prefixSumInvMatrix n
  inv_val := prefixSumInvMatrix_mul_prefixSumMatrix n

/-- The `n`-qubit Prefix Sum unitary `P_n`. -/
noncomputable def prefixSumUnitary (n : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  linearPermUnitary (prefixSumGL n)

/-- Eq. `eq:prefix-sum-intro`: `P_n |b⟩ = |b₁, b₁+b₂, ..., b₁+...+bₙ⟩` (mod 2). -/
theorem prefixSumUnitary_eval_ket (n : ℕ) (b : Fin n → Bool) :
    unitaryEquiv (prefixSumUnitary n) (ket b) =
      ket (fun i => ∑ j ∈ Finset.univ.filter (· ≤ i), b j) := by
  rw [prefixSumUnitary, linearPermUnitary_eval_ket]
  congr 1
  funext i
  apply boolToZMod2.injective
  rw [applyBinMat_apply]
  simp only [prefixSumGL, prefixSumMatrix, mulVec, dotProduct, vecToZMod2_apply, map_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j ≤ i <;> simp [hji]

/-! ### Recursive Ladner–Fischer matrices `L` and `R` for `n = 2^(k+1) - 1` -/

/-- Size `2^(k+1) - 1` of the `k`-th Ladner–Fischer block (`1, 3, 7, ...`). -/
def lfSize (k : ℕ) : ℕ := 2 ^ (k + 1) - 1

theorem lfSize_zero : lfSize 0 = 1 := by rfl

theorem lfSize_succ (k : ℕ) : lfSize (k + 1) = lfSize k + 1 + lfSize k := by
  unfold lfSize
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
  omega

theorem lfSize_pos (k : ℕ) : 0 < lfSize k := by
  unfold lfSize
  have : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
  omega

/-- Helper to split a sum over `Fin (lfSize (k + 1))` into left half `< m`, middle `= m`,
and right half `> m` where `m = lfSize k`. -/
private theorem sum_fin_lfSize_succ {R : Type*} [AddCommMonoid R] (k : ℕ)
    (f : Fin (lfSize (k + 1)) → R) :
    (∑ t : Fin (lfSize (k + 1)), f t) =
      (∑ t : Fin (lfSize k), f ⟨t.val, by have := lfSize_succ k; omega⟩) +
      f ⟨lfSize k, by have := lfSize_succ k; omega⟩ +
      (∑ t : Fin (lfSize k), f ⟨lfSize k + 1 + t.val, by have := lfSize_succ k; omega⟩) := by
  have hsz : lfSize (k + 1) = (lfSize k + 1) + lfSize k := lfSize_succ k
  let e : Fin (lfSize (k + 1)) ≃ Fin ((lfSize k + 1) + lfSize k) := finCongr hsz
  rw [← Equiv.sum_comp e.symm f]
  rw [Fin.sum_univ_add (a := lfSize k + 1) (b := lfSize k)]
  rw [Fin.sum_univ_add (a := lfSize k) (b := 1)]
  rw [Fin.sum_univ_one]
  congr 1

/-- The recursive Ladner–Fischer `L` matrix of dimension `2^(k+1) - 1`. -/
def ladnerL : (k : ℕ) → Matrix (Fin (lfSize k)) (Fin (lfSize k)) (ZMod 2)
  | 0 => fun _ _ => 1
  | k + 1 => fun i j =>
      let m := lfSize k
      if hi : i.val < m then
        if hj : j.val < m then ladnerL k ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if i.val = m then
        if j.val ≤ m then 1 else 0
      else
        if hj : m < j.val then
          ladnerL k ⟨i.val - (m + 1), by have := lfSize_succ k; omega⟩
            ⟨j.val - (m + 1), by have := lfSize_succ k; omega⟩
        else 0

/-- The companion Ladner–Fischer `R` matrix, defined as the anti-transpose of `L`. -/
def ladnerR (k : ℕ) : Matrix (Fin (lfSize k)) (Fin (lfSize k)) (ZMod 2) :=
  antiTranspose (ladnerL k)

theorem ladnerL_lowerTri (k : ℕ) {i j : Fin (lfSize k)} (h : i < j) :
    ladnerL k i j = 0 := by
  induction k with
  | zero =>
    exfalso; have hi := i.isLt; have hj := j.isLt; simp only [lfSize_zero] at hi hj
    have : i.val < j.val := h; omega
  | succ k ih =>
    dsimp only [ladnerL]
    have hlt : i.val < j.val := h
    by_cases hi : i.val < lfSize k
    · rw [dite_eq_left hi]
      by_cases hj : j.val < lfSize k
      · rw [dite_eq_left hj]
        exact ih hlt
      · rw [dite_eq_right hj]
    · rw [dite_eq_right hi]
      by_cases him : i.val = lfSize k
      · rw [ite_eq_left him]
        have hnot : ¬(j.val ≤ lfSize k) := by omega
        rw [ite_eq_right hnot]
      · rw [ite_eq_right him]
        have hj : lfSize k < j.val := by omega
        rw [dite_eq_left hj]
        exact ih (show i.val - (lfSize k + 1) < j.val - (lfSize k + 1) by omega)

theorem ladnerR_lowerTri (k : ℕ) {i j : Fin (lfSize k)} (h : i < j) :
    ladnerR k i j = 0 := by
  rw [ladnerR, antiTranspose_apply]
  apply ladnerL_lowerTri
  change j.rev.val < i.rev.val
  simp only [Fin.val_rev]
  have hi := i.isLt; have hj := j.isLt; have hlt : i.val < j.val := h
  omega

/-- Recursive characterization of `ladnerR (k + 1)` from `antiTranspose (ladnerL (k + 1))`. -/
theorem ladnerR_succ_apply (k : ℕ) (i j : Fin (lfSize (k + 1))) :
    ladnerR (k + 1) i j =
      let m := lfSize k
      if hi : i.val < m then
        if hj : j.val < m then ladnerR k ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if i.val = m then
        if j.val = m then 1 else 0
      else
        if j.val = m then 1
        else if hj : m < j.val then
          ladnerR k ⟨i.val - (m + 1), by have := lfSize_succ k; omega⟩
            ⟨j.val - (m + 1), by have := lfSize_succ k; omega⟩
        else 0 := by
  have hsz := lfSize_succ k
  simp only [ladnerR, antiTranspose_apply]
  dsimp only [ladnerL]
  have hirev : i.rev.val = lfSize k + 1 + lfSize k - (i.val + 1) := by
    simp only [Fin.val_rev, hsz]
  have hjrev : j.rev.val = lfSize k + 1 + lfSize k - (j.val + 1) := by
    simp only [Fin.val_rev, hsz]
  have hi_lt := i.isLt; have hj_lt := j.isLt
  by_cases hi : i.val < lfSize k
  · rw [dite_eq_left hi]
    by_cases hj : j.val < lfSize k
    · rw [dite_eq_left hj]
      have h1 : ¬(j.rev.val < lfSize k) := by omega
      have h2 : j.rev.val ≠ lfSize k := by omega
      have h3 : lfSize k < i.rev.val := by omega
      rw [dite_eq_right h1, ite_eq_right h2, dite_eq_left h3]
      congr 1 <;> (apply Fin.ext; simp only [Fin.val_rev]; omega)
    · rw [dite_eq_right hj]
      by_cases hjm : j.val = lfSize k
      · have h1 : ¬(j.rev.val < lfSize k) := by omega
        have h2 : j.rev.val = lfSize k := by omega
        have h3 : ¬(i.rev.val ≤ lfSize k) := by omega
        rw [dite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
      · have h1 : j.rev.val < lfSize k := by omega
        have h2 : ¬(i.rev.val < lfSize k) := by omega
        rw [dite_eq_left h1, dite_eq_right h2]
  · rw [dite_eq_right hi]
    by_cases him : i.val = lfSize k
    · rw [ite_eq_left him]
      by_cases hjm : j.val = lfSize k
      · rw [ite_eq_left hjm]
        have h1 : ¬(j.rev.val < lfSize k) := by omega
        have h2 : j.rev.val = lfSize k := by omega
        have h3 : i.rev.val ≤ lfSize k := by omega
        rw [dite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
      · rw [ite_eq_right hjm]
        by_cases hj : j.val < lfSize k
        · have h1 : ¬(j.rev.val < lfSize k) := by omega
          have h2 : j.rev.val ≠ lfSize k := by omega
          have h3 : ¬(lfSize k < i.rev.val) := by omega
          rw [dite_eq_right h1, ite_eq_right h2, dite_eq_right h3]
        · have h1 : j.rev.val < lfSize k := by omega
          have h2 : ¬(i.rev.val < lfSize k) := by omega
          rw [dite_eq_left h1, dite_eq_right h2]
    · rw [ite_eq_right him]
      by_cases hjm : j.val = lfSize k
      · rw [ite_eq_left hjm]
        have h1 : ¬(j.rev.val < lfSize k) := by omega
        have h2 : j.rev.val = lfSize k := by omega
        have h3 : i.rev.val ≤ lfSize k := by omega
        rw [dite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
      · rw [ite_eq_right hjm]
        by_cases hj : lfSize k < j.val
        · rw [dite_eq_left hj]
          have h1 : j.rev.val < lfSize k := by omega
          have h2 : i.rev.val < lfSize k := by omega
          rw [dite_eq_left h1, dite_eq_left h2]
          congr 1 <;> (apply Fin.ext; simp only [Fin.val_rev]; omega)
        · rw [dite_eq_right hj]
          have h1 : ¬(j.rev.val < lfSize k) := by omega
          have h2 : j.rev.val ≠ lfSize k := by omega
          have h3 : ¬(lfSize k < i.rev.val) := by omega
          rw [dite_eq_right h1, ite_eq_right h2, dite_eq_right h3]

/-- Factorization `R * L = P` for every `k` (`n = 2^(k+1) - 1`). -/
theorem ladnerR_mul_ladnerL (k : ℕ) :
    ladnerR k * ladnerL k = prefixSumMatrix (lfSize k) := by
  induction k with
  | zero =>
    ext i j
    let z0 : Fin (lfSize 0) := ⟨0, by simp [lfSize_zero]⟩
    have hi : i = z0 := Fin.ext (by have h : i.val < 1 := i.isLt; change i.val = 0; omega)
    have hj : j = z0 := Fin.ext (by have h : j.val < 1 := j.isLt; change j.val = 0; omega)
    subst hi; subst hj
    rw [Matrix.mul_apply, Finset.sum_eq_single z0]
    · rw [ladnerR, antiTranspose_apply]; simp [ladnerL, prefixSumMatrix, z0]
    · intro k _ hk
      exact absurd (Fin.ext (by have h : k.val < 1 := k.isLt; change k.val = 0; omega)) hk
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ k ih =>
    have hsz := lfSize_succ k
    ext i j
    rw [Matrix.mul_apply, sum_fin_lfSize_succ k]
    dsimp only [prefixSumMatrix]
    by_cases hi : i.val < lfSize k
    · have hmid : ladnerR (k + 1) i ⟨lfSize k, by omega⟩ = 0 := by
        rw [ladnerR_succ_apply]; simp [hi]
      have hright : ∀ t : Fin (lfSize k),
          ladnerR (k + 1) i ⟨lfSize k + 1 + t.val, by omega⟩ = 0 := by
        intro t; rw [ladnerR_succ_apply]
        have hnt : ¬(lfSize k + 1 + t.val < lfSize k) := by omega
        simp [hi, hnt]
      simp_rw [hmid, hright, zero_mul, Finset.sum_const_zero, add_zero]
      by_cases hj : j.val < lfSize k
      · have hterm : ∀ t : Fin (lfSize k),
            ladnerR (k + 1) i ⟨t.val, by omega⟩ * ladnerL (k + 1) ⟨t.val, by omega⟩ j =
              ladnerR k ⟨i.val, hi⟩ t * ladnerL k t ⟨j.val, hj⟩ := by
          intro t
          rw [ladnerR_succ_apply]; dsimp only [ladnerL]
          simp [hi, t.isLt, hj]
        simp_rw [hterm]
        have hih := congrFun (congrFun ih ⟨i.val, hi⟩) ⟨j.val, hj⟩
        simpa [Matrix.mul_apply, prefixSumMatrix] using hih
      · have hterm : ∀ t : Fin (lfSize k),
            ladnerL (k + 1) ⟨t.val, by omega⟩ j = 0 := by
          intro t; dsimp only [ladnerL]; simp [t.isLt, hj]
        simp_rw [hterm, mul_zero, Finset.sum_const_zero]
        have hnot : ¬(j ≤ i) := by change ¬(j.val ≤ i.val); omega
        simp [hnot]
    · by_cases him : i.val = lfSize k
      · have hleft : ∀ t : Fin (lfSize k),
            ladnerR (k + 1) i ⟨t.val, by omega⟩ = 0 := by
          intro t; rw [ladnerR_succ_apply]
          have hne : t.val ≠ lfSize k := by omega
          simp [him, hne]
        have hright : ∀ t : Fin (lfSize k),
            ladnerR (k + 1) i ⟨lfSize k + 1 + t.val, by omega⟩ = 0 := by
          intro t; rw [ladnerR_succ_apply]
          have hne : lfSize k + 1 + t.val ≠ lfSize k := by omega
          simp [him, hne]
        have hmid : ladnerR (k + 1) i ⟨lfSize k, by omega⟩ = 1 := by
          rw [ladnerR_succ_apply]; simp [him]
        simp_rw [hleft, hright, zero_mul, Finset.sum_const_zero, zero_add, add_zero, hmid, one_mul]
        dsimp only [ladnerL]
        have h1 : ¬(lfSize k < lfSize k) := lt_irrefl _
        simp only [dite_eq_right h1, ↓reduceIte, Fin.le_iff_val_le_val, him]
      · have hi_gt : lfSize k < i.val := by omega
        have hleft : ∀ t : Fin (lfSize k),
            ladnerR (k + 1) i ⟨t.val, by omega⟩ = 0 := by
          intro t; rw [ladnerR_succ_apply]
          have hne : t.val ≠ lfSize k := by omega
          have hng : ¬(lfSize k < t.val) := by omega
          simp [hi, him, hne, hng]
        have hmid : ladnerR (k + 1) i ⟨lfSize k, by omega⟩ = 1 := by
          rw [ladnerR_succ_apply]; simp [hi, him]
        simp_rw [hleft, zero_mul, Finset.sum_const_zero, zero_add, hmid, one_mul]
        by_cases hj : j.val ≤ lfSize k
        · have hmidL : ladnerL (k + 1) ⟨lfSize k, by omega⟩ j = 1 := by
            dsimp only [ladnerL]; simp [hj]
          have hrightL : ∀ t : Fin (lfSize k),
              ladnerL (k + 1) ⟨lfSize k + 1 + t.val, by omega⟩ j = 0 := by
            intro t; dsimp only [ladnerL]
            have h1 : ¬(lfSize k + 1 + t.val < lfSize k) := by omega
            have h2 : lfSize k + 1 + t.val ≠ lfSize k := by omega
            have h3 : ¬(lfSize k < j.val) := by omega
            simp [h1, h2, h3]
          simp_rw [hmidL, hrightL, mul_zero, Finset.sum_const_zero, add_zero]
          have hji : j ≤ i := by change j.val ≤ i.val; omega
          simp [hji]
        · have hj_gt : lfSize k < j.val := by omega
          have hmidL : ladnerL (k + 1) ⟨lfSize k, by omega⟩ j = 0 := by
            dsimp only [ladnerL]; simp [hj]
          rw [hmidL, zero_add]
          have hterm : ∀ t : Fin (lfSize k),
              ladnerR (k + 1) i ⟨lfSize k + 1 + t.val, by omega⟩ *
                ladnerL (k + 1) ⟨lfSize k + 1 + t.val, by omega⟩ j =
                ladnerR k ⟨i.val - (lfSize k + 1), by omega⟩ t *
                  ladnerL k t ⟨j.val - (lfSize k + 1), by omega⟩ := by
            intro t
            rw [ladnerR_succ_apply]; dsimp only [ladnerL]
            have h1 : lfSize k + 1 + t.val ≠ lfSize k := by omega
            have h2 : lfSize k < lfSize k + 1 + t.val := by omega
            have h3 : ¬(lfSize k + 1 + t.val < lfSize k) := by omega
            simp only [dite_eq_right hi, ite_eq_right him, ite_eq_right h1, dite_eq_left h2,
              dite_eq_right h3, dite_eq_left hj_gt]
            have ht : lfSize k + 1 + t.val - (lfSize k + 1) = t.val := by omega
            congr 2 <;> (apply Fin.ext; simp [ht])
          simp_rw [hterm]
          have hih := congrFun (congrFun ih ⟨i.val - (lfSize k + 1), by omega⟩)
            ⟨j.val - (lfSize k + 1), by omega⟩
          have hiff : j.val - (lfSize k + 1) ≤ i.val - (lfSize k + 1) ↔ j.val ≤ i.val := by
            omega
          simpa [Matrix.mul_apply, prefixSumMatrix, hiff] using hih

/-- Row vector `v_k` of weight `k + 1` satisfying `v_k^T L_k = 1^T`. -/
def ladnerVec : (k : ℕ) → Fin (lfSize k) → ZMod 2
  | 0 => fun _ => 1
  | k + 1 => fun j =>
      let m := lfSize k
      if hj1 : j.val < m then 0
      else if hj2 : j.val = m then 1
      else ladnerVec k ⟨j.val - (m + 1), by have := lfSize_succ k; omega⟩

theorem ladnerVec_mul_ladnerL (k : ℕ) (j : Fin (lfSize k)) :
    ∑ t : Fin (lfSize k), ladnerVec k t * ladnerL k t j = 1 := by
  induction k with
  | zero =>
    let z0 : Fin (lfSize 0) := ⟨0, by simp [lfSize_zero]⟩
    have hj : j = z0 := Fin.ext (by have h : j.val < 1 := j.isLt; change j.val = 0; omega)
    subst hj
    rw [Finset.sum_eq_single z0]
    · simp [ladnerVec, ladnerL]
    · intro t _ ht
      exact absurd (Fin.ext (by have h : t.val < 1 := t.isLt; change t.val = 0; omega)) ht
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ k ih =>
    have hsz := lfSize_succ k
    rw [sum_fin_lfSize_succ k]
    have hleft : ∀ t : Fin (lfSize k),
        ladnerVec (k + 1) ⟨t.val, by omega⟩ = 0 := by
      intro t; dsimp only [ladnerVec]; simp [t.isLt]
    have hmidV : ladnerVec (k + 1) ⟨lfSize k, by omega⟩ = 1 := by
      dsimp only [ladnerVec]; simp
    simp_rw [hleft, zero_mul, Finset.sum_const_zero, zero_add, hmidV, one_mul]
    by_cases hj : j.val ≤ lfSize k
    · have hmidL : ladnerL (k + 1) ⟨lfSize k, by omega⟩ j = 1 := by
        dsimp only [ladnerL]; simp [hj]
      have hrightL : ∀ t : Fin (lfSize k),
          ladnerL (k + 1) ⟨lfSize k + 1 + t.val, by omega⟩ j = 0 := by
        intro t; dsimp only [ladnerL]
        have h1 : ¬(lfSize k + 1 + t.val < lfSize k) := by omega
        have h2 : lfSize k + 1 + t.val ≠ lfSize k := by omega
        have h3 : ¬(lfSize k < j.val) := by omega
        simp [h1, h2, h3]
      simp_rw [hmidL, hrightL, mul_zero, Finset.sum_const_zero, add_zero]
    · have hj_gt : lfSize k < j.val := by omega
      have hmidL : ladnerL (k + 1) ⟨lfSize k, by omega⟩ j = 0 := by
        dsimp only [ladnerL]; simp [hj]
      rw [hmidL, zero_add]
      have hterm : ∀ t : Fin (lfSize k),
          ladnerVec (k + 1) ⟨lfSize k + 1 + t.val, by omega⟩ *
            ladnerL (k + 1) ⟨lfSize k + 1 + t.val, by omega⟩ j =
            ladnerVec k t * ladnerL k t ⟨j.val - (lfSize k + 1), by omega⟩ := by
        intro t; dsimp only [ladnerVec, ladnerL]
        have h1 : ¬(lfSize k + 1 + t.val < lfSize k) := by omega
        have h2 : lfSize k + 1 + t.val ≠ lfSize k := by omega
        have ht : lfSize k + 1 + t.val - (lfSize k + 1) = t.val := by omega
        simp only [dite_eq_right h1, dite_eq_right h2, ite_eq_right h2, dite_eq_left hj_gt]
        congr 2 <;> (apply Fin.ext; simp [ht])
      simp_rw [hterm]
      exact ih ⟨j.val - (lfSize k + 1), by omega⟩

/-- Explicit recursive inverse `L_k⁻¹` of `ladnerL k` (Appendix A). -/
def ladnerLInv : (k : ℕ) → Matrix (Fin (lfSize k)) (Fin (lfSize k)) (ZMod 2)
  | 0 => fun _ _ => 1
  | k + 1 => fun i j =>
      let m := lfSize k
      if hi : i.val < m then
        if hj : j.val < m then ladnerLInv k ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if i.val = m then
        if hj : j.val < m then ladnerVec k ⟨j.val, hj⟩
        else if j.val = m then 1 else 0
      else
        if hj : m < j.val then
          ladnerLInv k ⟨i.val - (m + 1), by have := lfSize_succ k; omega⟩
            ⟨j.val - (m + 1), by have := lfSize_succ k; omega⟩
        else 0

/-- Explicit inverse `R_k⁻¹ = antiTranspose (L_k⁻¹)`. -/
def ladnerRInv (k : ℕ) : Matrix (Fin (lfSize k)) (Fin (lfSize k)) (ZMod 2) :=
  antiTranspose (ladnerLInv k)

theorem ladnerLInv_lowerTri (k : ℕ) {i j : Fin (lfSize k)} (h : i < j) :
    ladnerLInv k i j = 0 := by
  induction k with
  | zero =>
    exfalso; have hi := i.isLt; have hj := j.isLt; simp only [lfSize_zero] at hi hj
    have : i.val < j.val := h; omega
  | succ k ih =>
    dsimp only [ladnerLInv]
    have hlt : i.val < j.val := h
    by_cases hi : i.val < lfSize k
    · rw [dite_eq_left hi]
      by_cases hj : j.val < lfSize k
      · rw [dite_eq_left hj]; exact ih hlt
      · rw [dite_eq_right hj]
    · rw [dite_eq_right hi]
      by_cases him : i.val = lfSize k
      · rw [ite_eq_left him]
        have h1 : ¬(j.val < lfSize k) := by omega
        have h2 : j.val ≠ lfSize k := by omega
        rw [dite_eq_right h1, ite_eq_right h2]
      · rw [ite_eq_right him]
        have hj : lfSize k < j.val := by omega
        rw [dite_eq_left hj]
        exact ih (show i.val - (lfSize k + 1) < j.val - (lfSize k + 1) by omega)

theorem ladnerRInv_lowerTri (k : ℕ) {i j : Fin (lfSize k)} (h : i < j) :
    ladnerRInv k i j = 0 := by
  rw [ladnerRInv, antiTranspose_apply]
  apply ladnerLInv_lowerTri
  change j.rev.val < i.rev.val
  simp only [Fin.val_rev]
  have hi := i.isLt; have hj := j.isLt; have hlt : i.val < j.val := h
  omega

theorem ladnerLInv_mul_ladnerL (k : ℕ) : ladnerLInv k * ladnerL k = 1 := by
  induction k with
  | zero =>
    ext i j
    let z0 : Fin (lfSize 0) := ⟨0, by simp [lfSize_zero]⟩
    have hi : i = z0 := Fin.ext (by have h : i.val < 1 := i.isLt; change i.val = 0; omega)
    have hj : j = z0 := Fin.ext (by have h : j.val < 1 := j.isLt; change j.val = 0; omega)
    subst hi; subst hj
    rw [Matrix.mul_apply, Finset.sum_eq_single z0]
    · simp [ladnerLInv, ladnerL]
    · intro k _ hk
      exact absurd (Fin.ext (by have h : k.val < 1 := k.isLt; change k.val = 0; omega)) hk
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ k ih =>
    have hsz := lfSize_succ k
    ext i j
    rw [Matrix.mul_apply, sum_fin_lfSize_succ k]
    by_cases hi : i.val < lfSize k
    · have hmid : ladnerLInv (k + 1) i ⟨lfSize k, by omega⟩ = 0 := by
        dsimp only [ladnerLInv]; simp [hi]
      have hright : ∀ t : Fin (lfSize k),
          ladnerLInv (k + 1) i ⟨lfSize k + 1 + t.val, by omega⟩ = 0 := by
        intro t; dsimp only [ladnerLInv]
        have hnt : ¬(lfSize k + 1 + t.val < lfSize k) := by omega
        simp [hi, hnt]
      simp_rw [hmid, hright, zero_mul, Finset.sum_const_zero, add_zero]
      by_cases hj : j.val < lfSize k
      · have hterm : ∀ t : Fin (lfSize k),
            ladnerLInv (k + 1) i ⟨t.val, by omega⟩ * ladnerL (k + 1) ⟨t.val, by omega⟩ j =
              ladnerLInv k ⟨i.val, hi⟩ t * ladnerL k t ⟨j.val, hj⟩ := by
          intro t; dsimp only [ladnerLInv, ladnerL]; simp [hi, t.isLt, hj]
        simp_rw [hterm]
        have hih := congrFun (congrFun ih ⟨i.val, hi⟩) ⟨j.val, hj⟩
        have hiff : (⟨i.val, hi⟩ : Fin (lfSize k)) = ⟨j.val, hj⟩ ↔ i = j := by
          simp [Fin.ext_iff]
        simpa [Matrix.mul_apply, Matrix.one_apply, hiff] using hih
      · have hterm : ∀ t : Fin (lfSize k), ladnerL (k + 1) ⟨t.val, by omega⟩ j = 0 := by
          intro t; dsimp only [ladnerL]; simp [t.isLt, hj]
        simp_rw [hterm, mul_zero, Finset.sum_const_zero]
        have hne : i ≠ j := by intro h; subst h; exact hj hi
        simp [hne]
    · by_cases him : i.val = lfSize k
      · have hright : ∀ t : Fin (lfSize k),
            ladnerLInv (k + 1) i ⟨lfSize k + 1 + t.val, by omega⟩ = 0 := by
          intro t; dsimp only [ladnerLInv]
          have h1 : ¬(lfSize k + 1 + t.val < lfSize k) := by omega
          have h2 : lfSize k + 1 + t.val ≠ lfSize k := by omega
          simp [him, h1, h2]
        have hmidI : ladnerLInv (k + 1) i ⟨lfSize k, by omega⟩ = 1 := by
          dsimp only [ladnerLInv]; simp [him]
        simp_rw [hright, zero_mul, Finset.sum_const_zero, add_zero, hmidI, one_mul]
        by_cases hj : j.val < lfSize k
        · have hterm : ∀ t : Fin (lfSize k),
              ladnerLInv (k + 1) i ⟨t.val, by omega⟩ * ladnerL (k + 1) ⟨t.val, by omega⟩ j =
                ladnerVec k t * ladnerL k t ⟨j.val, hj⟩ := by
            intro t; dsimp only [ladnerLInv, ladnerL]; simp [him, t.isLt, hj]
          simp_rw [hterm, ladnerVec_mul_ladnerL]
          have hmidL : ladnerL (k + 1) ⟨lfSize k, by omega⟩ j = 1 := by
            dsimp only [ladnerL]
            have hle : j.val ≤ lfSize k := by omega
            simp [hle]
          have hne : i ≠ j := by intro h; subst h; omega
          rw [hmidL, Matrix.one_apply, ite_eq_right hne]
          exact CharTwo.add_self_eq_zero 1
        · have hleft : ∀ t : Fin (lfSize k), ladnerL (k + 1) ⟨t.val, by omega⟩ j = 0 := by
            intro t; dsimp only [ladnerL]; simp [t.isLt, hj]
          simp_rw [hleft, mul_zero, Finset.sum_const_zero, zero_add]
          dsimp only [ladnerL]
          have hiff : j.val ≤ lfSize k ↔ i = j := by
            constructor
            · intro h; apply Fin.ext; omega
            · intro h; subst h; omega
          simp [Matrix.one_apply, hiff]
      · have hi_gt : lfSize k < i.val := by omega
        have hleft : ∀ t : Fin (lfSize k),
            ladnerLInv (k + 1) i ⟨t.val, by omega⟩ = 0 := by
          intro t; dsimp only [ladnerLInv]
          have hnt : ¬(lfSize k < t.val) := by omega
          simp [hi, him, hnt]
        have hmid : ladnerLInv (k + 1) i ⟨lfSize k, by omega⟩ = 0 := by
          dsimp only [ladnerLInv]; simp [hi, him]
        simp_rw [hleft, hmid, zero_mul, Finset.sum_const_zero, zero_add]
        by_cases hj : lfSize k < j.val
        · have hterm : ∀ t : Fin (lfSize k),
              ladnerLInv (k + 1) i ⟨lfSize k + 1 + t.val, by omega⟩ *
                ladnerL (k + 1) ⟨lfSize k + 1 + t.val, by omega⟩ j =
                ladnerLInv k ⟨i.val - (lfSize k + 1), by omega⟩ t *
                  ladnerL k t ⟨j.val - (lfSize k + 1), by omega⟩ := by
            intro t; dsimp only [ladnerLInv, ladnerL]
            have h1 : ¬(lfSize k + 1 + t.val < lfSize k) := by omega
            have h2 : lfSize k + 1 + t.val ≠ lfSize k := by omega
            have h3 : lfSize k < lfSize k + 1 + t.val := by omega
            have ht : lfSize k + 1 + t.val - (lfSize k + 1) = t.val := by omega
            simp only [dite_eq_right hi, ite_eq_right him, dite_eq_left h3, dite_eq_right h1,
              ite_eq_right h2, dite_eq_left hj]
            congr 2 <;> (apply Fin.ext; simp [ht])
          simp_rw [hterm]
          have hih := congrFun (congrFun ih ⟨i.val - (lfSize k + 1), by omega⟩)
            ⟨j.val - (lfSize k + 1), by omega⟩
          have hiff : (⟨i.val - (lfSize k + 1), by omega⟩ : Fin (lfSize k)) =
              ⟨j.val - (lfSize k + 1), by omega⟩ ↔ i = j := by
            simp only [Fin.ext_iff]; omega
          simpa [Matrix.mul_apply, Matrix.one_apply, hiff] using hih
        · have hterm : ∀ t : Fin (lfSize k),
              ladnerL (k + 1) ⟨lfSize k + 1 + t.val, by omega⟩ j = 0 := by
            intro t; dsimp only [ladnerL]
            have h1 : ¬(lfSize k + 1 + t.val < lfSize k) := by omega
            have h2 : lfSize k + 1 + t.val ≠ lfSize k := by omega
            simp [h1, h2, hj]
          simp_rw [hterm, mul_zero, Finset.sum_const_zero]
          have hne : i ≠ j := by intro h; subst h; omega
          simp [hne]

theorem ladnerL_mul_ladnerLInv (k : ℕ) : ladnerL k * ladnerLInv k = 1 :=
  mul_eq_one_comm.mp (ladnerLInv_mul_ladnerL k)

/-- `L_k` as an element of `GL(2^(k+1) - 1, 𝔽₂)`. -/
def ladnerLGL (k : ℕ) : GL (Fin (lfSize k)) (ZMod 2) where
  val := ladnerL k
  inv := ladnerLInv k
  val_inv := ladnerL_mul_ladnerLInv k
  inv_val := ladnerLInv_mul_ladnerL k

/-- `R_k = antiTranspose(L_k)` as an element of `GL(2^(k+1) - 1, 𝔽₂)`. -/
def ladnerRGL (k : ℕ) : GL (Fin (lfSize k)) (ZMod 2) :=
  antiTransposeGL (ladnerLGL k)

theorem ladnerRGL_val (k : ℕ) : (ladnerRGL k).val = ladnerR k :=
  antiTransposeGL_val (ladnerLGL k)

theorem ladnerRGL_inv (k : ℕ) : (ladnerRGL k).inv = ladnerRInv k := by
  have hmul : ladnerR k * ladnerRInv k = 1 := by
    rw [ladnerR, ladnerRInv, ← antiTranspose_mul, ladnerLInv_mul_ladnerL, antiTranspose_one]
  have h1 : (ladnerRGL k).inv = (ladnerRGL k).inv * (ladnerR k * ladnerRInv k) := by
    rw [hmul, Matrix.mul_one]
  rw [h1, ← Matrix.mul_assoc, ← ladnerRGL_val, (ladnerRGL k).inv_val, Matrix.one_mul]

/-- Section 3.1 Lemma 1 (`eq:R-in-terms-of-L`): `H^{⊗ n} B L⁻¹ B H^{⊗ n} = R`
for `n = 2^(k+1) - 1`. -/
theorem ladnerR_eq_hadamard_conj_ladnerL (k : ℕ) :
    hadamardAllUnitary (lfSize k) *
      linearPermUnitary (revGL (lfSize k) * (ladnerLGL k)⁻¹ * revGL (lfSize k)) *
      hadamardAllUnitary (lfSize k) =
    linearPermUnitary (ladnerRGL k) :=
  hadamardAll_conj_rev_inv_rev (ladnerLGL k)

/-- Section 3.1 Lemma 1 (`eq:L-in-terms-of-R`): `H^{⊗ n} B R⁻¹ B H^{⊗ n} = L`
for `n = 2^(k+1) - 1`. -/
theorem ladnerL_eq_hadamard_conj_ladnerR (k : ℕ) :
    hadamardAllUnitary (lfSize k) *
      linearPermUnitary (revGL (lfSize k) * (ladnerRGL k)⁻¹ * revGL (lfSize k)) *
      hadamardAllUnitary (lfSize k) =
    linearPermUnitary (ladnerLGL k) := by
  rw [hadamardAll_conj_rev_inv_rev, ladnerRGL, antiTransposeGL_antiTransposeGL]

/-! ### Exact weight formulas and Lemma 2 (`O(n log n)` and `O(n)`) -/

/-- Exact weight of the auxiliary row vector `ladnerVec k` is `k + 1`. -/
theorem weight_ladnerVec (k : ℕ) :
    (∑ j : Fin (lfSize k), if ladnerVec k j = 1 then 1 else 0) = k + 1 := by
  induction k with
  | zero =>
    simp [ladnerVec, lfSize_zero]
  | succ k ih =>
    have hsz := lfSize_succ k
    rw [sum_fin_lfSize_succ k]
    have hleft : ∀ t : Fin (lfSize k),
        (if ladnerVec (k + 1) ⟨t.val, by omega⟩ = 1 then 1 else 0) = 0 := by
      intro t; dsimp only [ladnerVec]; simp [t.isLt]
    have hmid : (if ladnerVec (k + 1) ⟨lfSize k, by omega⟩ = 1 then 1 else 0) = 1 := by
      have hv : ladnerVec (k + 1) ⟨lfSize k, by omega⟩ = 1 := by dsimp only [ladnerVec]; simp
      rw [hv]; simp
    have hright : ∀ t : Fin (lfSize k),
        (if ladnerVec (k + 1) ⟨lfSize k + 1 + t.val, by omega⟩ = 1 then 1 else 0) =
          if ladnerVec k t = 1 then 1 else 0 := by
      intro t
      have hv : ladnerVec (k + 1) ⟨lfSize k + 1 + t.val, by omega⟩ = ladnerVec k t := by
        dsimp only [ladnerVec]
        have h1 : ¬(lfSize k + 1 + t.val < lfSize k) := by omega
        have h2 : lfSize k + 1 + t.val ≠ lfSize k := by omega
        simp only [dite_eq_right h1, dite_eq_right h2]
        congr 1; apply Fin.ext; simp
      rw [hv]
    simp_rw [hleft, hright, Finset.sum_const_zero, zero_add, hmid, ih]
    omega

/-- Appendix A exact weight formula for `L_k`: `w(L_k) = (k + 1) * 2^k`. -/
theorem matrixWeight_ladnerL (k : ℕ) :
    matrixWeight (ladnerL k) = (k + 1) * 2 ^ k := by
  induction k with
  | zero =>
    rw [matrixWeight_eq_sum]
    simp [ladnerL, lfSize_zero]
  | succ k ih =>
    have hsz := lfSize_succ k
    rw [matrixWeight_eq_sum, sum_fin_lfSize_succ k]
    have hleft : ∀ i : Fin (lfSize k),
        (∑ j : Fin (lfSize (k + 1)),
          if ladnerL (k + 1) ⟨i.val, by omega⟩ j = 1 then 1 else 0) =
        ∑ j : Fin (lfSize k), if ladnerL k i j = 1 then 1 else 0 := by
      intro i
      rw [sum_fin_lfSize_succ k]
      have h1 : ∀ t : Fin (lfSize k),
          ladnerL (k + 1) ⟨i.val, by omega⟩ ⟨t.val, by omega⟩ = ladnerL k i t := by
        intro t; dsimp only [ladnerL]; simp [i.isLt, t.isLt]
      have h2 : ladnerL (k + 1) ⟨i.val, by omega⟩ ⟨lfSize k, by omega⟩ = 0 := by
        dsimp only [ladnerL]; simp [i.isLt]
      have h3 : ∀ t : Fin (lfSize k),
          ladnerL (k + 1) ⟨i.val, by omega⟩ ⟨lfSize k + 1 + t.val, by omega⟩ = 0 := by
        intro t; dsimp only [ladnerL]
        have hnt : ¬(lfSize k + 1 + t.val < lfSize k) := by omega
        simp [i.isLt, hnt]
      simp_rw [h1, h2, h3]
      simp
    have hmid : (∑ j : Fin (lfSize (k + 1)),
        if ladnerL (k + 1) ⟨lfSize k, by omega⟩ j = 1 then 1 else 0) = lfSize k + 1 := by
      rw [sum_fin_lfSize_succ k]
      have h1 : ∀ t : Fin (lfSize k),
          ladnerL (k + 1) ⟨lfSize k, by omega⟩ ⟨t.val, by omega⟩ = 1 := by
        intro t; dsimp only [ladnerL]
        have hle : t.val ≤ lfSize k := by omega
        simp [hle]
      have h2 : ladnerL (k + 1) ⟨lfSize k, by omega⟩ ⟨lfSize k, by omega⟩ = 1 := by
        dsimp only [ladnerL]; simp
      have h3 : ∀ t : Fin (lfSize k),
          ladnerL (k + 1) ⟨lfSize k, by omega⟩ ⟨lfSize k + 1 + t.val, by omega⟩ = 0 := by
        intro t; dsimp only [ladnerL]
        have hle : ¬(lfSize k + 1 + t.val ≤ lfSize k) := by omega
        simp [hle]
      simp_rw [h1, h2, h3]
      simp
    have hright : ∀ i : Fin (lfSize k),
        (∑ j : Fin (lfSize (k + 1)),
          if ladnerL (k + 1) ⟨lfSize k + 1 + i.val, by omega⟩ j = 1 then 1 else 0) =
        ∑ j : Fin (lfSize k), if ladnerL k i j = 1 then 1 else 0 := by
      intro i
      rw [sum_fin_lfSize_succ k]
      have ha : ¬(lfSize k + 1 + i.val < lfSize k) := by omega
      have hb : lfSize k + 1 + i.val ≠ lfSize k := by omega
      have h1 : ∀ t : Fin (lfSize k),
          ladnerL (k + 1) ⟨lfSize k + 1 + i.val, by omega⟩ ⟨t.val, by omega⟩ = 0 := by
        intro t; dsimp only [ladnerL]
        have hnt : ¬(lfSize k < t.val) := by omega
        simp [ha, hb, hnt]
      have h2 : ladnerL (k + 1) ⟨lfSize k + 1 + i.val, by omega⟩ ⟨lfSize k, by omega⟩ = 0 := by
        dsimp only [ladnerL]
        simp [ha, hb]
      have h3 : ∀ t : Fin (lfSize k),
          ladnerL (k + 1) ⟨lfSize k + 1 + i.val, by omega⟩ ⟨lfSize k + 1 + t.val, by omega⟩ =
            ladnerL k i t := by
        intro t; dsimp only [ladnerL]
        have hgt : lfSize k < lfSize k + 1 + t.val := by omega
        simp only [dite_eq_right ha, ite_eq_right hb, dite_eq_left hgt]
        congr 1 <;> (apply Fin.ext; simp)
      simp_rw [h1, h2, h3]
      simp
    simp_rw [hleft, hmid, hright, ← matrixWeight_eq_sum, ih]
    have hlf : lfSize k + 1 = 2 ^ (k + 1) := by
      unfold lfSize; have := Nat.one_le_pow (k + 1) 2 (by norm_num); omega
    rw [hlf]
    ring

/-- Exact weight formula for `R_k`: `w(R_k) = (k + 1) * 2^k`. -/
theorem matrixWeight_ladnerR (k : ℕ) :
    matrixWeight (ladnerR k) = (k + 1) * 2 ^ k := by
  rw [ladnerR, matrixWeight_antiTranspose, matrixWeight_ladnerL]

/-- Appendix A exact weight formula for `L_k⁻¹`: `w(L_k⁻¹) = 2^(k+2) - (k + 3)`. -/
theorem matrixWeight_ladnerLInv (k : ℕ) :
    matrixWeight (ladnerLInv k) = 2 ^ (k + 2) - (k + 3) := by
  induction k with
  | zero =>
    rw [matrixWeight_eq_sum]
    simp [ladnerLInv, lfSize_zero]
  | succ k ih =>
    have hsz := lfSize_succ k
    rw [matrixWeight_eq_sum, sum_fin_lfSize_succ k]
    have hleft : ∀ i : Fin (lfSize k),
        (∑ j : Fin (lfSize (k + 1)),
          if ladnerLInv (k + 1) ⟨i.val, by omega⟩ j = 1 then 1 else 0) =
        ∑ j : Fin (lfSize k), if ladnerLInv k i j = 1 then 1 else 0 := by
      intro i
      rw [sum_fin_lfSize_succ k]
      have h1 : ∀ t : Fin (lfSize k),
          ladnerLInv (k + 1) ⟨i.val, by omega⟩ ⟨t.val, by omega⟩ = ladnerLInv k i t := by
        intro t; dsimp only [ladnerLInv]; simp [i.isLt, t.isLt]
      have h2 : ladnerLInv (k + 1) ⟨i.val, by omega⟩ ⟨lfSize k, by omega⟩ = 0 := by
        dsimp only [ladnerLInv]; simp [i.isLt]
      have h3 : ∀ t : Fin (lfSize k),
          ladnerLInv (k + 1) ⟨i.val, by omega⟩ ⟨lfSize k + 1 + t.val, by omega⟩ = 0 := by
        intro t; dsimp only [ladnerLInv]
        have hnt : ¬(lfSize k + 1 + t.val < lfSize k) := by omega
        simp [i.isLt, hnt]
      simp_rw [h1, h2, h3]
      simp
    have hmid : (∑ j : Fin (lfSize (k + 1)),
        if ladnerLInv (k + 1) ⟨lfSize k, by omega⟩ j = 1 then 1 else 0) = k + 2 := by
      rw [sum_fin_lfSize_succ k]
      have h1 : ∀ t : Fin (lfSize k),
          ladnerLInv (k + 1) ⟨lfSize k, by omega⟩ ⟨t.val, by omega⟩ = ladnerVec k t := by
        intro t; dsimp only [ladnerLInv]; simp [t.isLt]
      have h2 : ladnerLInv (k + 1) ⟨lfSize k, by omega⟩ ⟨lfSize k, by omega⟩ = 1 := by
        dsimp only [ladnerLInv]; simp
      have h3 : ∀ t : Fin (lfSize k),
          ladnerLInv (k + 1) ⟨lfSize k, by omega⟩ ⟨lfSize k + 1 + t.val, by omega⟩ = 0 := by
        intro t; dsimp only [ladnerLInv]
        have ha : ¬(lfSize k + 1 + t.val < lfSize k) := by omega
        have hb : lfSize k + 1 + t.val ≠ lfSize k := by omega
        simp [ha, hb]
      simp_rw [h1, h2, h3, weight_ladnerVec]
      simp
    have hright : ∀ i : Fin (lfSize k),
        (∑ j : Fin (lfSize (k + 1)),
          if ladnerLInv (k + 1) ⟨lfSize k + 1 + i.val, by omega⟩ j = 1 then 1 else 0) =
        ∑ j : Fin (lfSize k), if ladnerLInv k i j = 1 then 1 else 0 := by
      intro i
      rw [sum_fin_lfSize_succ k]
      have ha : ¬(lfSize k + 1 + i.val < lfSize k) := by omega
      have hb : lfSize k + 1 + i.val ≠ lfSize k := by omega
      have h1 : ∀ t : Fin (lfSize k),
          ladnerLInv (k + 1) ⟨lfSize k + 1 + i.val, by omega⟩ ⟨t.val, by omega⟩ = 0 := by
        intro t; dsimp only [ladnerLInv]
        have hnt : ¬(lfSize k < t.val) := by omega
        simp [ha, hb, hnt]
      have h2 : ladnerLInv (k + 1) ⟨lfSize k + 1 + i.val, by omega⟩ ⟨lfSize k, by omega⟩ = 0 := by
        dsimp only [ladnerLInv]
        simp [ha, hb]
      have h3 : ∀ t : Fin (lfSize k),
          ladnerLInv (k + 1) ⟨lfSize k + 1 + i.val, by omega⟩ ⟨lfSize k + 1 + t.val, by omega⟩ =
            ladnerLInv k i t := by
        intro t; dsimp only [ladnerLInv]
        have hgt : lfSize k < lfSize k + 1 + t.val := by omega
        simp only [dite_eq_right ha, ite_eq_right hb, dite_eq_left hgt]
        congr 1 <;> (apply Fin.ext; simp)
      simp_rw [h1, h2, h3]
      simp
    simp_rw [hleft, hmid, hright, ← matrixWeight_eq_sum, ih]
    have hbound : k + 3 ≤ 2 ^ (k + 2) := by
      clear ih hsz hleft hmid hright
      induction k with
      | zero => norm_num
      | succ k ihk =>
        have hpow : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by ring
        omega
    have hpow : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by ring
    omega

/-- Section 3.1 Lemma 2: `w(L_k⁻¹) ≤ 2 n` (`O(n)`). -/
theorem matrixWeight_ladnerLInv_le (k : ℕ) :
    matrixWeight (ladnerLInv k) ≤ 2 * lfSize k := by
  rw [matrixWeight_ladnerLInv]
  unfold lfSize
  have h1 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
  have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- Section 3.1 Lemma 2: `w(R_k⁻¹) ≤ 2 n` (`O(n)`). -/
theorem matrixWeight_ladnerRInv_le (k : ℕ) :
    matrixWeight (ladnerRInv k) ≤ 2 * lfSize k := by
  rw [ladnerRInv, matrixWeight_antiTranspose]
  exact matrixWeight_ladnerLInv_le k

/-- Section 3.1 Lemma 2: `w(L_k) = w(R_k) ≤ (k + 1) * n` (`O(n log n)`). -/
theorem matrixWeight_ladnerL_le (k : ℕ) :
    matrixWeight (ladnerL k) ≤ (k + 1) * lfSize k := by
  rw [matrixWeight_ladnerL]
  apply Nat.mul_le_mul_left
  unfold lfSize
  have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
  omega

/-! ### Appendix B: Symmetric pruning for arbitrary odd `m` -/

/-- Central `m × m` principal submatrix obtained by pruning `r` rows/columns from top and bottom
when `2 * r + m = N`. -/
def centralSubmatrix {N : ℕ} (r m : ℕ) (h : 2 * r + m = N)
    (A : Matrix (Fin N) (Fin N) (ZMod 2)) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  fun i j => A ⟨r + i.val, by omega⟩ ⟨r + j.val, by omega⟩

theorem centralSubmatrix_one {N : ℕ} (r m : ℕ) (h : 2 * r + m = N) :
    centralSubmatrix r m h (1 : Matrix (Fin N) (Fin N) (ZMod 2)) = 1 := by
  ext i j
  simp only [centralSubmatrix, Matrix.one_apply]
  have hiff : (⟨r + i.val, by omega⟩ : Fin N) = ⟨r + j.val, by omega⟩ ↔ i = j := by
    simp [Fin.ext_iff]
  simp [hiff]

theorem centralSubmatrix_prefixSum {N : ℕ} (r m : ℕ) (h : 2 * r + m = N) :
    centralSubmatrix r m h (prefixSumMatrix N) = prefixSumMatrix m := by
  ext i j
  simp only [centralSubmatrix, prefixSumMatrix]
  have hiff : (⟨r + j.val, by omega⟩ : Fin N) ≤ ⟨r + i.val, by omega⟩ ↔ j ≤ i := by
    simp
  simp [hiff]

theorem centralSubmatrix_antiTranspose {N : ℕ} (r m : ℕ) (h : 2 * r + m = N)
    (A : Matrix (Fin N) (Fin N) (ZMod 2)) :
    centralSubmatrix r m h (antiTranspose A) = antiTranspose (centralSubmatrix r m h A) := by
  ext i j
  simp only [centralSubmatrix, antiTranspose_apply]
  congr 1 <;> (apply Fin.ext; simp only [Fin.val_rev]; omega)

theorem centralSubmatrix_mul_of_lowerTri {N : ℕ} (r m : ℕ) (h : 2 * r + m = N)
    (A B : Matrix (Fin N) (Fin N) (ZMod 2))
    (hA : ∀ i j : Fin N, i < j → A i j = 0)
    (hB : ∀ i j : Fin N, i < j → B i j = 0) :
    centralSubmatrix r m h (A * B) = centralSubmatrix r m h A * centralSubmatrix r m h B := by
  ext i j
  simp only [centralSubmatrix, Matrix.mul_apply]
  let e : Fin m ↪ Fin N := ⟨fun t => ⟨r + t.val, by omega⟩, fun a b hab => by
    apply Fin.ext; have := congrArg Fin.val hab; dsimp at this; omega⟩
  symm
  change (∑ t : Fin m, A ⟨r + i.val, by omega⟩ (e t) * B (e t) ⟨r + j.val, by omega⟩) = _
  rw [← Finset.sum_map Finset.univ e
    (fun t => A ⟨r + i.val, by omega⟩ t * B t ⟨r + j.val, by omega⟩)]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro t _ ht
  by_cases h1 : t.val < r
  · have hlt : (⟨t.val, t.isLt⟩ : Fin N) < ⟨r + j.val, by omega⟩ := by
      change t.val < r + j.val; omega
    rw [hB t ⟨r + j.val, by omega⟩ hlt, mul_zero]
  · by_cases h2 : r + m ≤ t.val
    · have hlt : (⟨r + i.val, by omega⟩ : Fin N) < t := by
        change r + i.val < t.val; omega
      rw [hA ⟨r + i.val, by omega⟩ t hlt, zero_mul]
    · exfalso
      apply ht
      rw [Finset.mem_map]
      refine ⟨⟨t.val - r, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext; change r + (t.val - r) = t.val; omega

theorem matrixWeight_centralSubmatrix_le {N : ℕ} (r m : ℕ) (h : 2 * r + m = N)
    (A : Matrix (Fin N) (Fin N) (ZMod 2)) :
    matrixWeight (centralSubmatrix r m h A) ≤ matrixWeight A := by
  rw [matrixWeight_eq_card_filter, matrixWeight_eq_card_filter]
  let f : Fin m × Fin m ↪ Fin N × Fin N :=
    ⟨fun p => (⟨r + p.1.val, by omega⟩, ⟨r + p.2.val, by omega⟩), by
      intro p₁ p₂ hp
      have h1 := congrArg (fun q : Fin N × Fin N => q.1.val) hp
      have h2 := congrArg (fun q : Fin N × Fin N => q.2.val) hp
      dsimp at h1 h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  calc (Finset.univ.filter (fun p : Fin m × Fin m => centralSubmatrix r m h A p.1 p.2 = 1)).card
      = ((Finset.univ.filter
          (fun p : Fin m × Fin m => centralSubmatrix r m h A p.1 p.2 = 1)).map f).card :=
        (Finset.card_map f).symm
    _ ≤ (Finset.univ.filter (fun q : Fin N × Fin N => A q.1 q.2 = 1)).card := by
        apply Finset.card_le_card
        intro q hq
        rw [Finset.mem_map] at hq
        rcases hq with ⟨p, hp, rfl⟩
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, hp.2⟩

/-- Pruning margin `r = (lfSize (Nat.log 2 m) - m) / 2` for an odd `m`. -/
def pruneOffset (m : ℕ) : ℕ := (lfSize (Nat.log 2 m) - m) / 2

theorem two_mul_pruneOffset_add {m : ℕ} (hm : Odd m) :
    2 * pruneOffset m + m = lfSize (Nat.log 2 m) := by
  rcases hm with ⟨t, rfl⟩
  have hpos : 2 * t + 1 ≠ 0 := by omega
  have hlt : 2 * t + 1 < 2 ^ (Nat.log 2 (2 * t + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (2 * t + 1)
  have hpow_even : Even (2 ^ (Nat.log 2 (2 * t + 1) + 1)) := by
    refine ⟨2 ^ (Nat.log 2 (2 * t + 1)), ?_⟩; ring
  rcases hpow_even with ⟨u, hu⟩
  unfold pruneOffset lfSize
  omega

/-- Symmetrically pruned Ladner–Fischer matrix `L^{(m)}` for arbitrary odd `m` (Appendix B). -/
def prunedL (m : ℕ) (hm : Odd m) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  centralSubmatrix (pruneOffset m) m (two_mul_pruneOffset_add hm) (ladnerL (Nat.log 2 m))

/-- Symmetrically pruned inverse `(L^{(m)})⁻¹` for arbitrary odd `m`. -/
def prunedLInv (m : ℕ) (hm : Odd m) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  centralSubmatrix (pruneOffset m) m (two_mul_pruneOffset_add hm) (ladnerLInv (Nat.log 2 m))

/-- Symmetrically pruned `R^{(m)} = antiTranspose (L^{(m)})` for arbitrary odd `m`. -/
def prunedR (m : ℕ) (hm : Odd m) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  antiTranspose (prunedL m hm)

theorem prunedR_eq_centralSubmatrix (m : ℕ) (hm : Odd m) :
    prunedR m hm =
      centralSubmatrix (pruneOffset m) m (two_mul_pruneOffset_add hm) (ladnerR (Nat.log 2 m)) := by
  rw [prunedR, prunedL, ← centralSubmatrix_antiTranspose, ladnerR]

theorem prunedLInv_mul_prunedL (m : ℕ) (hm : Odd m) :
    prunedLInv m hm * prunedL m hm = 1 := by
  rw [prunedLInv, prunedL, ← centralSubmatrix_mul_of_lowerTri _ _ _ _ _
    (fun _ _ h => ladnerLInv_lowerTri _ h) (fun _ _ h => ladnerL_lowerTri _ h),
    ladnerLInv_mul_ladnerL, centralSubmatrix_one]

theorem prunedL_mul_prunedLInv (m : ℕ) (hm : Odd m) :
    prunedL m hm * prunedLInv m hm = 1 :=
  mul_eq_one_comm.mp (prunedLInv_mul_prunedL m hm)

/-- Pruned `L^{(m)}` in `GL(m, 𝔽₂)`. -/
def prunedLGL (m : ℕ) (hm : Odd m) : GL (Fin m) (ZMod 2) where
  val := prunedL m hm
  inv := prunedLInv m hm
  val_inv := prunedL_mul_prunedLInv m hm
  inv_val := prunedLInv_mul_prunedL m hm

/-- Pruned `R^{(m)} = antiTransposeGL (prunedLGL m hm)` in `GL(m, 𝔽₂)`. -/
def prunedRGL (m : ℕ) (hm : Odd m) : GL (Fin m) (ZMod 2) :=
  antiTransposeGL (prunedLGL m hm)

theorem prunedRGL_val (m : ℕ) (hm : Odd m) : (prunedRGL m hm).val = prunedR m hm :=
  antiTransposeGL_val (prunedLGL m hm)

theorem prunedRGL_mul_prunedLGL (m : ℕ) (hm : Odd m) :
    prunedRGL m hm * prunedLGL m hm = prefixSumGL m := by
  apply Units.ext
  change (prunedRGL m hm).val * prunedL m hm = prefixSumMatrix m
  rw [prunedRGL_val, prunedR_eq_centralSubmatrix, prunedL,
    ← centralSubmatrix_mul_of_lowerTri _ _ _ _ _
      (fun _ _ h => ladnerR_lowerTri _ h) (fun _ _ h => ladnerL_lowerTri _ h),
    ladnerR_mul_ladnerL, centralSubmatrix_prefixSum]

theorem matrixWeight_prunedL_le (m : ℕ) (hm : Odd m) :
    matrixWeight (prunedL m hm) ≤ m * (Nat.log 2 m + 1) := by
  have hm_pos : m ≠ 0 := by rcases hm with ⟨t, rfl⟩; omega
  have hle : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm_pos
  calc matrixWeight (prunedL m hm)
      ≤ matrixWeight (ladnerL (Nat.log 2 m)) := matrixWeight_centralSubmatrix_le _ _ _ _
    _ = (Nat.log 2 m + 1) * 2 ^ Nat.log 2 m := matrixWeight_ladnerL _
    _ = 2 ^ Nat.log 2 m * (Nat.log 2 m + 1) := mul_comm _ _
    _ ≤ m * (Nat.log 2 m + 1) := Nat.mul_le_mul_right _ hle

theorem matrixWeight_prunedR_eq (m : ℕ) (hm : Odd m) :
    matrixWeight (prunedR m hm) = matrixWeight (prunedL m hm) :=
  matrixWeight_antiTranspose _

theorem matrixWeight_prunedLInv_le (m : ℕ) (hm : Odd m) :
    matrixWeight (prunedLGL m hm).inv ≤ 4 * m := by
  have hm_pos : m ≠ 0 := by rcases hm with ⟨t, rfl⟩; omega
  have hle : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm_pos
  have hlf : lfSize (Nat.log 2 m) ≤ 2 * m := by
    unfold lfSize
    have hpow : 2 ^ (Nat.log 2 m + 1) = 2 * 2 ^ Nat.log 2 m := by ring
    omega
  calc matrixWeight (prunedLGL m hm).inv
      = matrixWeight (prunedLInv m hm) := rfl
    _ ≤ matrixWeight (ladnerLInv (Nat.log 2 m)) :=
        matrixWeight_centralSubmatrix_le _ _ (two_mul_pruneOffset_add hm) _
    _ ≤ 2 * lfSize (Nat.log 2 m) := matrixWeight_ladnerLInv_le _
    _ ≤ 4 * m := by omega

theorem matrixWeight_prunedRInv_eq (m : ℕ) (hm : Odd m) :
    matrixWeight (prunedRGL m hm).inv = matrixWeight (prunedLGL m hm).inv := by
  have hinv : (prunedRGL m hm).inv = antiTranspose (prunedLInv m hm) := by
    have hmul : prunedR m hm * antiTranspose (prunedLInv m hm) = 1 := by
      rw [prunedR, ← antiTranspose_mul, prunedLInv_mul_prunedL, antiTranspose_one]
    have h1 : (prunedRGL m hm).inv =
        (prunedRGL m hm).inv * (prunedR m hm * antiTranspose (prunedLInv m hm)) := by
      rw [hmul, Matrix.mul_one]
    rw [h1, ← Matrix.mul_assoc, ← prunedRGL_val, (prunedRGL m hm).inv_val, Matrix.one_mul]
  rw [hinv, matrixWeight_antiTranspose]
  rfl

/-- Lower bound on the weight of `prunedL m` for `m ≥ 5`: the central `m × m` window contains an
entire intact copy of `ladnerL (Nat.log 2 m - 2)`, proving `w(prunedL m) = Ω(m log m)`. -/
theorem matrixWeight_prunedL_ge {m : ℕ} (hm : Odd m) (hm5 : 5 ≤ m) :
    (Nat.log 2 m - 1) * 2 ^ (Nat.log 2 m - 2) ≤ matrixWeight (prunedL m hm) := by
  set k := Nat.log 2 m with hk_def
  have hk2 : 2 ≤ k := by
    rw [hk_def, Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    omega
  set j := k - 2 with hj_def
  have hk_eq : k = j + 2 := by omega
  have hm_ge : 2 ^ k < m := by
    have hle : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hne : m ≠ 2 ^ k := by
      intro heq
      rcases hm with ⟨t, ht⟩
      have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      rw [← heq, ht] at h2k
      omega
    omega
  set r := pruneOffset m with hr_def
  have h2rm : 2 * r + m = lfSize k := two_mul_pruneOffset_add hm
  have hr_lt : r < 2 ^ (j + 1) := by
    have hszk : lfSize k = 2 ^ (j + 3) - 1 := by unfold lfSize; rw [hk_eq]
    have hpow1 : 2 ^ k = 2 ^ (j + 2) := by rw [hk_eq]
    have hpow2 : 2 ^ (j + 3) = 2 * 2 ^ (j + 2) := by ring
    have hpow3 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
    omega
  have htop : 2 ^ (j + 1) + lfSize j ≤ r + m := by
    have hszk : lfSize k = 2 ^ (j + 3) - 1 := by unfold lfSize; rw [hk_eq]
    have hszj : lfSize j = 2 ^ (j + 1) - 1 := rfl
    have hpow2 : 2 ^ (j + 3) = 4 * 2 ^ (j + 1) := by ring
    have hpos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  -- Map `Fin (lfSize j)` into `Fin m` via `t ↦ (2^(j+1) - r) + t`, landing in the
  -- lower-right sub-block `[lfSize j + 1, 2*lfSize j + 1)` of the top-left `ladnerL (j+1)` block!
  let emb : Fin (lfSize j) × Fin (lfSize j) ↪ Fin m × Fin m :=
    ⟨fun p => (⟨2 ^ (j + 1) - r + p.1.val, by omega⟩, ⟨2 ^ (j + 1) - r + p.2.val, by omega⟩), by
      intro p₁ p₂ hp
      have h1 := congrArg (fun q : Fin m × Fin m => q.1.val) hp
      have h2 := congrArg (fun q : Fin m × Fin m => q.2.val) hp
      dsimp at h1 h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  have hmatch : ∀ p : Fin (lfSize j) × Fin (lfSize j),
      prunedL m hm (emb p).1 (emb p).2 = ladnerL j p.1 p.2 := by
    intro p
    unfold prunedL centralSubmatrix
    dsimp only [emb]
    have hidx1 : r + (2 ^ (j + 1) - r + p.1.val) = lfSize j + 1 + p.1.val := by
      unfold lfSize; have := Nat.one_le_pow (j + 1) 2 (by norm_num); omega
    have hidx2 : r + (2 ^ (j + 1) - r + p.2.val) = lfSize j + 1 + p.2.val := by
      unfold lfSize; have := Nat.one_le_pow (j + 1) 2 (by norm_num); omega
    have h1lt : lfSize j + 1 + p.1.val < lfSize (j + 1) := by
      have := lfSize_succ j; omega
    have h2lt : lfSize j + 1 + p.2.val < lfSize (j + 1) := by
      have := lfSize_succ j; omega
    have h1ge : ¬(lfSize j + 1 + p.1.val < lfSize j) := by omega
    have h1ne : lfSize j + 1 + p.1.val ≠ lfSize j := by omega
    have h2gt : lfSize j < lfSize j + 1 + p.2.val := by omega
    have hcast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (a b : ℕ) (ha : a < lfSize k₁) (hb : b < lfSize k₁)
        (ha' : a < lfSize k₂) (hb' : b < lfSize k₂),
        ladnerL k₁ ⟨a, ha⟩ ⟨b, hb⟩ = ladnerL k₂ ⟨a, ha'⟩ ⟨b, hb'⟩ := by
      rintro k₁ _ rfl a b ha hb ha' hb'; rfl
    have hsz2 : lfSize (j + 2) = lfSize (j + 1) + 1 + lfSize (j + 1) := lfSize_succ (j + 1)
    have hszlog : lfSize (Nat.log 2 m) = lfSize (j + 2) := by
      rw [← hk_def, hk_eq]
    have hstep1 : ladnerL (Nat.log 2 m)
        ⟨pruneOffset m + (2 ^ (j + 1) - r + p.1.val), by rw [hszlog]; omega⟩
        ⟨pruneOffset m + (2 ^ (j + 1) - r + p.2.val), by rw [hszlog]; omega⟩ =
        ladnerL (j + 2) ⟨lfSize j + 1 + p.1.val, by omega⟩
          ⟨lfSize j + 1 + p.2.val, by omega⟩ := by
      rw [hcast (hk_def.symm.trans hk_eq) _ _ _ _ (by omega) (by omega)]
      congr 1 <;> (apply Fin.ext; dsimp; omega)
    change ladnerL (Nat.log 2 m)
        ⟨pruneOffset m + (2 ^ (j + 1) - r + p.1.val), by rw [hszlog]; omega⟩
        ⟨pruneOffset m + (2 ^ (j + 1) - r + p.2.val), by rw [hszlog]; omega⟩ = _
    rw [hstep1]
    conv_lhs => unfold ladnerL
    rw [dite_eq_left h1lt, dite_eq_left h2lt]
    conv_lhs => unfold ladnerL
    simp only [dite_eq_right h1ge, ite_eq_right h1ne, dite_eq_left h2gt]
    congr 1 <;> (apply Fin.ext; simp)
  have hwt : (k - 1) * 2 ^ (k - 2) = matrixWeight (ladnerL j) := by
    rw [matrixWeight_ladnerL]; congr 1; omega
  rw [hwt, matrixWeight_eq_card_filter, matrixWeight_eq_card_filter]
  calc (Finset.univ.filter (fun p : Fin (lfSize j) × Fin (lfSize j) => ladnerL j p.1 p.2 = 1)).card
      = ((Finset.univ.filter (fun p : Fin (lfSize j) × Fin (lfSize j) =>
          ladnerL j p.1 p.2 = 1)).map emb).card := (Finset.card_map emb).symm
    _ ≤ (Finset.univ.filter (fun q : Fin m × Fin m => prunedL m hm q.1 q.2 = 1)).card := by
        apply Finset.card_le_card
        intro q hq
        rw [Finset.mem_map] at hq
        rcases hq with ⟨p, hp, rfl⟩
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, by rw [hmatch p]; exact hp.2⟩

theorem prefixSumMatrix_apply (n : ℕ) (i j : Fin n) :
    prefixSumMatrix n i j = if j ≤ i then 1 else 0 := by rfl

theorem prefixSumGL_val (n : ℕ) : (prefixSumGL n).val = prefixSumMatrix n := by rfl

theorem prefixSumUnitary_eq_linearPerm (n : ℕ) :
    prefixSumUnitary n = linearPermUnitary (prefixSumGL n) := by rfl

theorem prunedLGL_val (m : ℕ) (hm : Odd m) : (prunedLGL m hm).val = prunedL m hm := by rfl

theorem prunedRGL_eq_antiTransposeGL (m : ℕ) (hm : Odd m) :
    prunedRGL m hm = antiTransposeGL (prunedLGL m hm) := by rfl

end Papers.arxiv_2510_04921
