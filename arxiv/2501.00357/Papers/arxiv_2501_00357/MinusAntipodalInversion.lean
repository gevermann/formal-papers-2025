module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 321 with symmetric and minus-antipodal shadings",
   arXiv:2501.00357 (v3), https://arxiv.org/abs/2501.00357. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00357.SymmetricBijections
public import Papers.arxiv_2501_00357.SymmetricRecurrences
public import Papers.arxiv_2501_00357.MinusAntipodalStirling
public import Papers.arxiv_2501_00357.MinusAntipodalA25Univar
public import Papers.arxiv_2501_00357.MinusAntipodalA33
public import PaperLib.Combinatorics.PermutationPattern.InversionVincular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equidistribution of `A25`–`A36`, OEIS A102038, Inversion Sequences, and Unified Summary

Unification of all 24 mesh patterns appearing in minus-antipodal pairs `A25`–`A36`, their common
four-term coefficient and univariate generating-polynomial recurrences, OEIS A102038 avoidance
counts, literal `\underline{00}` counterexamples, exact equidistribution with positive adjacent
equalities (`0\underline{11}`-type vincular occurrences) on inversion sequences, and unified
headline joint-equidistribution theorems across all 20 proved symmetric pairs (`S1`–`S20`) and
all 36 minus-antipodal pairs (`A1`–`A36`) from Shuzhen Lv and Philip B. Zhang (`arXiv:2501.00357v3`,
`mesh_pattern_123_321-v3.tex`).

## Main declarations

- `Papers.arxiv_2501_00357.isJointEquidistributed_symPair_of_lt_20`,
  `Papers.arxiv_2501_00357.isJointEquidistributed_antiPair`,
  `Papers.arxiv_2501_00357.isJointEquidistributed_table2AntiPair`.
- `Papers.arxiv_2501_00357.isEquidistributed_pairA25_fst_pairA33_fst`,
  `Papers.arxiv_2501_00357.isEquidistributed_pairA25_fst_antiPair_24_to_35`,
  `Papers.arxiv_2501_00357.isEquidistributed_antiPair_24_to_35`,
  `Papers.arxiv_2501_00357.isEquidistributed_table2AntiPair_24_to_35`.
- `Papers.arxiv_2501_00357.meshCountDist_antiPair_24_to_35_recurrence`,
  `Papers.arxiv_2501_00357.univarPoly_antiPair_24_to_35_recurrence`,
  `Papers.arxiv_2501_00357.meshCountDist_antiPair_24_to_35_zero_small`.
- `Papers.arxiv_2501_00357.countAdjEqual_two_zero_ne_meshCountDist_antiPair_24_to_35`,
  `Papers.arxiv_2501_00357.countAdjEqual_three_one_ne_meshCountDist_antiPair_24_to_35`,
  `Papers.arxiv_2501_00357.countAdjEqual_two_zero_ne_countAvoidsVincular011_two`: counterexamples
  to the literal `\underline{00}` formulation.
- `Papers.arxiv_2501_00357.countPosAdjEqual_eq_meshCountDist_pairA25_fst`,
  `Papers.arxiv_2501_00357.countPosAdjEqual_eq_meshCountDist_antiPair_24_to_35`,
  `Papers.arxiv_2501_00357.countAvoidsVincular011_eq_meshCountDist_zero_antiPair_24_to_35`:
  exact inversion-sequence equidistribution via positive adjacent equalities (`0\underline{11}`).

## Source correspondence

Corresponds to `mesh_pattern_123_321-v3.tex` (`arXiv:2501.00357v3`, lines 1476–1544): Corollary 8,
Equations (22)–(23), Remark (`A102038`), Theorem 9, and Equation (24).

## Formalization Notes

In Theorem 9 (`mesh_pattern_123_321-v3.tex`, lines 1522–1544), defining
`\mathcal{I}(n,k)` by all consecutive equal entries `\underline{00}` gives
`I_{2,0} = 1 ≠ 2 = T_{2,0}` and `I_{3,1} = 3 ≠ 1 = T_{3,1}`, and contradicts the proof's opening
claim `I_{n,0} = |I_n(0\underline{11})|` at `n = 2` (`1 ≠ 2`), formalized in
`countAdjEqual_two_zero_ne_meshCountDist_antiPair_24_to_35`,
`countAdjEqual_three_one_ne_meshCountDist_antiPair_24_to_35`, and
`countAdjEqual_two_zero_ne_countAvoidsVincular011_two`. Counting positive adjacent equalities
`0 < e_j = e_{j+1}` (`Combinatorics.InversionSequence.countPosAdjEqual`) matches the proof's case
analysis and satisfies `countPosAdjEqual n k = MeshPattern.meshCountDist n p k` for all `n, k : ℕ`
and all 24 patterns `p` of `A25`–`A36` (`countPosAdjEqual_eq_meshCountDist_antiPair_24_to_35`).
-/

public section

namespace Papers.arxiv_2501_00357

open Combinatorics

/-! ### 1. Corollary 8: mutual equidistribution and common recurrences of `A25`–`A36` -/

private lemma meshCountDist_lt_two_eq_ite {n : ℕ} (hn : n < 2) {p : MeshPattern}
    (hp : p.pattern.size = 3) (k : ℕ) :
    MeshPattern.meshCountDist n p k = if k = 0 then 1 else 0 := by
  have hz : ∀ ω : Equiv.Perm (Fin n), ω.meshCount p = 0 := fun ω ↦
    ω.meshCount_eq_zero_of_lt p (by omega)
  by_cases hk : k = 0
  · subst hk
    rw [MeshPattern.meshCountDist_zero_eq_card_avoidsMesh]; simp only [↓reduceIte]
    have hfull : (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsMesh p) =
        Finset.univ :=
      Finset.filter_eq_self.mpr fun ω _ ↦ Equiv.Perm.meshCount_eq_zero_iff.mp (hz ω)
    rw [hfull, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.factorial_eq_one.mpr (by omega)]
  · have hemp : (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount p = k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ω _ hω ↦ hk (hω ▸ hz ω)
    rw [MeshPattern.meshCountDist_def, hemp, Finset.card_empty]; simp only [hk, ↓reduceIte]

private lemma meshCountDist_two_eq_ite {p : MeshPattern} (hp : p.pattern.size = 3) (k : ℕ) :
    MeshPattern.meshCountDist 2 p k = if k = 0 then 2 else 0 := by
  have hz : ∀ ω : Equiv.Perm (Fin 2), ω.meshCount p = 0 := fun ω ↦
    ω.meshCount_eq_zero_of_lt p (by omega)
  by_cases hk : k = 0
  · subst hk
    rw [MeshPattern.meshCountDist_zero_eq_card_avoidsMesh]; simp only [↓reduceIte]
    have hfull : (Finset.univ.filter fun ω : Equiv.Perm (Fin 2) ↦ ω.AvoidsMesh p) =
        Finset.univ :=
      Finset.filter_eq_self.mpr fun ω _ ↦ Equiv.Perm.meshCount_eq_zero_iff.mp (hz ω)
    rw [hfull, Finset.card_univ, Fintype.card_perm]; rfl
  · have hemp : (Finset.univ.filter fun ω : Equiv.Perm (Fin 2) ↦ ω.meshCount p = k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ω _ hω ↦ hk (hω ▸ hz ω)
    rw [MeshPattern.meshCountDist_def, hemp, Finset.card_empty]; simp only [hk, ↓reduceIte]

/-- `pairA25.1` and `pairA33.1` are equidistributed across all `n, k : ℕ`. -/
theorem isEquidistributed_pairA25_fst_pairA33_fst :
    MeshPattern.IsEquidistributed pairA25.1 pairA33.1 := by
  rw [MeshPattern.isEquidistributed_def]; intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k
    rcases (by omega : n < 2 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with hn2 | rfl | rfl | hn4
    · rw [meshCountDist_lt_two_eq_ite hn2 rfl k, meshCountDist_lt_two_eq_ite hn2 rfl k]
    · rw [meshCountDist_two_eq_ite rfl k, meshCountDist_two_eq_ite rfl k]
    · rcases (by omega : k = 0 ∨ k = 1 ∨ 1 < k) with rfl | rfl | hk
      · exact meshCountDist_pairA25_fst_small.2.2.1.trans
          (meshCountDist_antiPair_32_to_35_initial (i := 32) (by decide) (Or.inl rfl)).2.1.symm
      · exact meshCountDist_pairA25_fst_small.2.2.2.1.trans
          (meshCountDist_antiPair_32_to_35_initial (i := 32) (by decide) (Or.inl rfl)).2.2.symm
      · have hb25 := (meshCountDist_of_isEquidistributed_pairA25_fst
          (MeshPattern.IsEquidistributed.refl pairA25.1)).2.2.2.1 (n := 3) (k := k)
          (by omega) (by omega)
        have hb33 := meshCountDist_antiPair_32_to_35_eq_zero_of_ge (i := 32) (by decide)
          (Or.inl rfl) (n := 3) (k := k) (by omega) (by omega)
        exact hb25.trans hb33.symm
    · apply Nat.cast_inj (R := ℤ) |>.mp
      have h33 : (antiPair 32).1 = pairA33.1 := by decide
      rw [meshCountDist_pairA25_fst_recurrence_int hn4 k, ← h33,
        intCast_meshCountDist_antiPair_32_to_35_rec (i := 32) (by decide) (Or.inl rfl) hn4 k,
        h33, ih (n - 1) (by omega) k, ih (n - 1) (by omega) (k - 1),
        ih (n - 2) (by omega) k, ih (n - 2) (by omega) (k - 1)]
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; push_cast; ring
      · simp only [hk, ↓reduceIte]; ring

/-- All 24 mesh patterns occurring in `antiPair i` across `A25`–`A36` (`24 ≤ i.val < 36`) are
equidistributed with `pairA25.1`. -/
theorem isEquidistributed_pairA25_fst_antiPair_24_to_35 {i : Fin 36} (hi : 24 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) :
    MeshPattern.IsEquidistributed pairA25.1 p := by
  rcases lt_or_ge i.val 32 with hi32 | hi32
  · rcases isEquidistributed_pairA25_fst_antiPair_24_to_31 i hi hi32 with ⟨h1, h2⟩
    rcases hp with rfl | rfl <;> assumption
  · exact isEquidistributed_pairA25_fst_pairA33_fst.trans
      (isEquidistributed_pairA33_fst_antiPair_32_to_35 hi32 hp)

/-- Any two mesh patterns among the 24 patterns of `A25`–`A36` (`24 ≤ i.val, j.val < 36`) are
equidistributed. -/
theorem isEquidistributed_antiPair_24_to_35 {i j : Fin 36} (hi : 24 ≤ i.val) (hj : 24 ≤ j.val)
    {p q : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2)
    (hq : q = (antiPair j).1 ∨ q = (antiPair j).2) :
    MeshPattern.IsEquidistributed p q :=
  (isEquidistributed_pairA25_fst_antiPair_24_to_35 hi hp).symm.trans
    (isEquidistributed_pairA25_fst_antiPair_24_to_35 hj hq)

/-- `table2Perm` fixes all indices `24 ≤ i.val < 36`, so `table2AntiPair i = antiPair i`. -/
theorem table2AntiPair_eq_antiPair_of_24_le {i : Fin 36} (hi : 24 ≤ i.val) :
    table2AntiPair i = antiPair i := by
  have hperm : table2Perm i = i := by revert hi; fin_cases i <;> decide
  rw [table2AntiPair_def, hperm]

/-- Any two mesh patterns among `table2AntiPair i` and `table2AntiPair j` for `24 ≤ i.val, j.val`
are equidistributed. -/
theorem isEquidistributed_table2AntiPair_24_to_35 {i j : Fin 36} (hi : 24 ≤ i.val)
    (hj : 24 ≤ j.val) {p q : MeshPattern}
    (hp : p = (table2AntiPair i).1 ∨ p = (table2AntiPair i).2)
    (hq : q = (table2AntiPair j).1 ∨ q = (table2AntiPair j).2) :
    MeshPattern.IsEquidistributed p q := by
  rw [table2AntiPair_eq_antiPair_of_24_le hi] at hp
  rw [table2AntiPair_eq_antiPair_of_24_le hj] at hq
  exact isEquidistributed_antiPair_24_to_35 hi hj hp hq

/-- Unified univariate recurrence and initial values for every component `p` among the 24 mesh
patterns of `A25`–`A36` (`24 ≤ i.val < 36`): initial counts for `n ≤ 3`, degree bound `n - 2 < k`,
avoidance recurrence (`2 ≤ n`), and four-term recurrences (`4 ≤ n`) in `ℕ` and `ℤ`. -/
theorem meshCountDist_antiPair_24_to_35_recurrence {i : Fin 36} (hi : 24 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) :
    MeshPattern.meshCountDist 0 p 0 = 1 ∧
      MeshPattern.meshCountDist 1 p 0 = 1 ∧
      MeshPattern.meshCountDist 2 p 0 = 2 ∧
      MeshPattern.meshCountDist 3 p 0 = 5 ∧
      MeshPattern.meshCountDist 3 p 1 = 1 ∧
      (∀ {n k : ℕ}, 2 ≤ n → n - 2 < k → MeshPattern.meshCountDist n p k = 0) ∧
      (∀ {n : ℕ}, 2 ≤ n → MeshPattern.meshCountDist n p 0 =
        (n - 1) * MeshPattern.meshCountDist (n - 1) p 0 + MeshPattern.meshCountDist (n - 2) p 0) ∧
      (∀ {n : ℕ}, 4 ≤ n → ∀ k : ℕ, MeshPattern.meshCountDist n p (k + 1) =
        (n - 1) * MeshPattern.meshCountDist (n - 1) p (k + 1) +
          MeshPattern.meshCountDist (n - 1) p k +
          MeshPattern.meshCountDist (n - 2) p (k + 1) -
          MeshPattern.meshCountDist (n - 2) p k) ∧
      (∀ {n : ℕ}, 4 ≤ n → ∀ k : ℕ, (MeshPattern.meshCountDist n p k : ℤ) =
        (n - 1 : ℤ) * (MeshPattern.meshCountDist (n - 1) p k : ℤ) +
          (if k = 0 then 0 else (MeshPattern.meshCountDist (n - 1) p (k - 1) : ℤ) -
            (MeshPattern.meshCountDist (n - 2) p (k - 1) : ℤ)) +
          (MeshPattern.meshCountDist (n - 2) p k : ℤ)) := by
  have heq := isEquidistributed_pairA25_fst_antiPair_24_to_35 hi hp
  have heq_eq := (MeshPattern.isEquidistributed_def pairA25.1 p).mp heq
  have h0 : MeshPattern.meshCountDist 0 pairA25.1 0 = 1 := by
    rw [meshCountDist_lt_two_eq_ite (n := 0) (by omega) rfl 0]; simp only [↓reduceIte]
  have h1 : MeshPattern.meshCountDist 1 pairA25.1 0 = 1 := by
    rw [meshCountDist_lt_two_eq_ite (n := 1) (by omega) rfl 0]; simp only [↓reduceIte]
  rcases meshCountDist_of_isEquidistributed_pairA25_fst heq with
    ⟨h2, h30, h31, hbound, hzero, hsucc, hint⟩
  exact ⟨(heq_eq 0 0).symm.trans h0, (heq_eq 1 0).symm.trans h1, h2, h30, h31,
    hbound, hzero, hsucc, hint⟩

/-- Unified univariate generating-polynomial recurrence `T_n(x) = (n + x - 1) T_{n-1}(x) +
(1 - x) T_{n-2}(x)` (`4 ≤ n`) with `T_2(x) = 2` and `T_3(x) = x + 5` for all 24 patterns of
`A25`–`A36`. -/
theorem univarPoly_antiPair_24_to_35_recurrence {i : Fin 36} (hi : 24 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) :
    univarPoly p 2 = 2 ∧
      univarPoly p 3 = Polynomial.X + 5 ∧
      (∀ {n : ℕ}, 2 ≤ n → univarPoly p n = MeshPattern.univarGenPoly p n) ∧
      (∀ {n : ℕ}, 4 ≤ n → univarPoly p n =
        (Polynomial.C (n - 1 : ℤ) + Polynomial.X) * univarPoly p (n - 1) +
          (1 - Polynomial.X) * univarPoly p (n - 2)) :=
  univarPoly_of_isEquidistributed_pairA25_fst
    (isEquidistributed_pairA25_fst_antiPair_24_to_35 hi hp)

/-- Initial OEIS A102038 avoidance counts `T_{n,0} = 1, 1, 2, 5, 17, 73` for `n = 0..5` on every
component pattern of `A25`–`A36`. -/
theorem meshCountDist_antiPair_24_to_35_zero_small {i : Fin 36} (hi : 24 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) :
    MeshPattern.meshCountDist 0 p 0 = 1 ∧
      MeshPattern.meshCountDist 1 p 0 = 1 ∧
      MeshPattern.meshCountDist 2 p 0 = 2 ∧
      MeshPattern.meshCountDist 3 p 0 = 5 ∧
      MeshPattern.meshCountDist 4 p 0 = 17 ∧
      MeshPattern.meshCountDist 5 p 0 = 73 := by
  rcases meshCountDist_antiPair_24_to_35_recurrence hi hp with
    ⟨h0, h1, h2, h3, _, _, hzero, _, _⟩
  have h4 : MeshPattern.meshCountDist 4 p 0 = 17 := by
    rw [hzero (n := 4) (by omega), h3, h2]
  have h5 : MeshPattern.meshCountDist 5 p 0 = 73 := by
    rw [hzero (n := 5) (by omega), h4, h3]
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-! ### 2. Literal `\underline{00}` counterexamples and exact `posAdjEqual` equidistribution -/

/-- Counterexample at `(n, k) = (2, 0)` showing that the literal consecutive-equality statistic
`\underline{00}` (`countAdjEqual`) does not match `meshCountDist 2 p 0` for any pattern `p` of
`A25`–`A36` (`1 ≠ 2`). -/
theorem countAdjEqual_two_zero_ne_meshCountDist_antiPair_24_to_35 {i : Fin 36} (hi : 24 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) :
    InversionSequence.countAdjEqual 2 0 ≠ MeshPattern.meshCountDist 2 p 0 := by
  have hT := (meshCountDist_antiPair_24_to_35_recurrence hi hp).2.2.1
  rw [InversionSequence.countAdjEqual_two_zero, hT]; decide

/-- Counterexample at `(n, k) = (3, 1)` showing that `countAdjEqual 3 1 ≠ meshCountDist 3 p 1`
for any pattern `p` of `A25`–`A36` (`3 ≠ 1`). -/
theorem countAdjEqual_three_one_ne_meshCountDist_antiPair_24_to_35 {i : Fin 36} (hi : 24 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) :
    InversionSequence.countAdjEqual 3 1 ≠ MeshPattern.meshCountDist 3 p 1 := by
  have hT := (meshCountDist_antiPair_24_to_35_recurrence hi hp).2.2.2.2.1
  rw [InversionSequence.countAdjEqual_three_one, hT]; decide

/-- Counterexample at `n = 2` showing that `countAdjEqual 2 0 ≠ countAvoidsVincular011 2`
(`1 ≠ 2`). -/
theorem countAdjEqual_two_zero_ne_countAvoidsVincular011_two :
    InversionSequence.countAdjEqual 2 0 ≠ InversionSequence.countAvoidsVincular011 2 := by
  rw [InversionSequence.countAdjEqual_two_zero, InversionSequence.countAvoidsVincular011_two]
  decide

/-- Exact equidistribution between `InversionSequence.countPosAdjEqual n k` (positive consecutive
equal entries `0 < e_j = e_{j+1}`) and `MeshPattern.meshCountDist n pairA25.1 k` for all
`n, k : ℕ`. -/
theorem countPosAdjEqual_eq_meshCountDist_pairA25_fst (n k : ℕ) :
    InversionSequence.countPosAdjEqual n k = MeshPattern.meshCountDist n pairA25.1 k := by
  revert k
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k
    rcases (by omega : n < 2 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with hn2 | rfl | rfl | hn4
    · have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl
      · rw [InversionSequence.countPosAdjEqual_zero, meshCountDist_lt_two_eq_ite (by omega) rfl k]
      · rw [InversionSequence.countPosAdjEqual_one, meshCountDist_lt_two_eq_ite (by omega) rfl k]
    · rw [InversionSequence.countPosAdjEqual_two, meshCountDist_two_eq_ite rfl k]
    · rw [InversionSequence.countPosAdjEqual_three]
      rcases (by omega : k = 0 ∨ k = 1 ∨ 1 < k) with rfl | rfl | hk
      · simp [meshCountDist_pairA25_fst_small.2.2.1]
      · simp [meshCountDist_pairA25_fst_small.2.2.2.1]
      · have hb := (meshCountDist_of_isEquidistributed_pairA25_fst
          (MeshPattern.IsEquidistributed.refl pairA25.1)).2.2.2.1 (n := 3) (k := k)
          (by omega) (by omega)
        simp [show k ≠ 0 by omega, show k ≠ 1 by omega, hb]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel (by omega)).symm⟩
      apply Nat.cast_inj (R := ℤ) |>.mp
      rw [InversionSequence.intCast_countPosAdjEqual_add_two m k,
        meshCountDist_pairA25_fst_recurrence_int hn4 k,
        Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega,
        ih (m + 1) (by omega) k, ih (m + 1) (by omega) (k - 1),
        ih m (by omega) k, ih m (by omega) (k - 1)]
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; push_cast; ring
      · simp only [hk, ↓reduceIte]; push_cast; ring

/-- Exact equidistribution between `InversionSequence.countPosAdjEqual n k` and
`MeshPattern.meshCountDist n p k` for every `n, k : ℕ` and every component pattern `p` of
`A25`–`A36` (`24 ≤ i.val < 36`). -/
theorem countPosAdjEqual_eq_meshCountDist_antiPair_24_to_35 {i : Fin 36} (hi : 24 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) (n k : ℕ) :
    InversionSequence.countPosAdjEqual n k = MeshPattern.meshCountDist n p k :=
  (countPosAdjEqual_eq_meshCountDist_pairA25_fst n k).trans
    ((MeshPattern.isEquidistributed_def _ _).mp
      (isEquidistributed_pairA25_fst_antiPair_24_to_35 hi hp) n k)

/-- `0\underline{11}`-avoiding inversion sequences of length `n` (`countAvoidsVincular011 n`) are
equinumerous with `p`-avoiding permutations in `S_n` (`MeshPattern.meshCountDist n p 0`) for every
`n : ℕ` and every pattern `p` of `A25`–`A36`. -/
theorem countAvoidsVincular011_eq_meshCountDist_zero_antiPair_24_to_35 {i : Fin 36}
    (hi : 24 ≤ i.val) {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) (n : ℕ) :
    InversionSequence.countAvoidsVincular011 n = MeshPattern.meshCountDist n p 0 :=
  (InversionSequence.countAvoidsVincular011_eq_countPosAdjEqual_zero n).trans
    (countPosAdjEqual_eq_meshCountDist_antiPair_24_to_35 hi hp n 0)

/-! ### 3. Unified headline joint-equidistribution theorems (`S1`–`S20` and `A1`–`A36`) -/

/-- All 20 proved symmetric `(123, 321)` pairs `S1`–`S20` (`i.val < 20`) are jointly
equidistributed. -/
theorem isJointEquidistributed_symPair_of_lt_20 (i : Fin 22) (hi : i.val < 20) :
    MeshPattern.IsJointEquidistributed (symPair i).1 (symPair i).2 := by
  rcases lt_or_ge i.val 18 with hi18 | hi18
  · exact isJointEquidistributed_symPair_of_lt_18 i hi18
  · have h1819 : i = 18 ∨ i = 19 := by revert hi hi18; fin_cases i <;> decide
    rcases h1819 with rfl | rfl
    · exact isJointEquidistributed_pairS19
    · exact isJointEquidistributed_pairS20

/-- All 36 minus-antipodal `(123, 321)` pairs `A1`–`A36` (`i : Fin 36`) are jointly
equidistributed. -/
theorem isJointEquidistributed_antiPair (i : Fin 36) :
    MeshPattern.IsJointEquidistributed (antiPair i).1 (antiPair i).2 := by
  rcases lt_or_ge i.val 16 with hi16 | hi16
  · exact isJointEquidistributed_antiPair_of_lt_16 i hi16
  · rcases lt_or_ge i.val 24 with hi24 | hi24
    · exact isJointEquidistributed_antiPair_16_to_23 i hi16 hi24
    · rcases lt_or_ge i.val 32 with hi32 | hi32
      · exact isJointEquidistributed_antiPair_24_to_31 i hi24 hi32
      · exact isJointEquidistributed_antiPair_32_to_35 i hi32

/-- All 36 minus-antipodal `(123, 321)` pairs in Table 2 order (`table2AntiPair i`, `i : Fin 36`)
are jointly equidistributed. -/
theorem isJointEquidistributed_table2AntiPair (i : Fin 36) :
    MeshPattern.IsJointEquidistributed (table2AntiPair i).1 (table2AntiPair i).2 := by
  rw [table2AntiPair_def]
  exact isJointEquidistributed_antiPair (table2Perm i)

end Papers.arxiv_2501_00357
