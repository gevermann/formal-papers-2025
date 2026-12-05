module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camilo Barreto, Melissa Beerbower, Jennifer
   Elder, Pamela E. Harris, Lucy Martinez, José L. Ramírez, Samuel Ramírez, Grant Shirley,
   Julio C. Vásquez, "Lucky Cars in Fubini Rankings and Unit Fubini Rankings",
   arXiv:2510.27574, https://arxiv.org/abs/2510.27574. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27574.Defs
public import Papers.arxiv_2510_27574.FixedLuckySets
public import Papers.arxiv_2510_27574.FubiniPolyAndInc
public import Papers.arxiv_2510_27574.UnitFubiniCountAndPoly
public import Papers.arxiv_2510_27574.UnitFubiniInc
public import Papers.arxiv_2510_27574.UnitIntervalBijection

import Papers.arxiv_2510_27574.FubiniPartitions

/-!
# Formalization Notes Disproofs and Concrete Examples for `arXiv:2510.27574`

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Erratum #1** (`main.tex:745, 750-752`): disproof of
   `ufrLuckyCount n k = k! * (restrictedOrderedSetPartitions n k).card` under the literal
   ordered-set-partition definition of `S_{≤ 2}(n, k)` (`(2, 2)` and `(4, 2)` counterexamples),
   together with the unordered witness `stirlingSecondLeTwo 4 2 = 3`.
2. **Erratum #2** (`main.tex:997`): disproof of
   `L_{UFR_0^↑}(q) = 0` (`luckyPoly ℕ (weaklyIncUnitFubiniRankings 0) = 1 ≠ 0`, and pointwise
   `≠ 0` over `ℝ`).
3. **Erratum #3** (`main.tex:1165-1167, 1176-1177`): disproof of the unguarded characterization
   `UnguardedWeakIncUfrLuckyCond` (omitting `(n - 1) - i_{k-1} ≤ 1`) via `{0, 1} : Finset (Fin 4)`
   plus non-vacuity on `{0, 2} : Finset (Fin 4)`.
4. **Prose notes and paper examples**: verification of the `ψ`-map `main.tex:658` endpoint, the
   Zeilberger certificate identity `G_1 = R_1 * F_1` (`main.tex:856`), boundary guard at `n = 0`
   for `expectedLucky (weaklyIncFubiniRankings 0)`, and concrete numerical examples from Sections
   1–3 (`main.tex:174, 181, 240, 262, 307, 606-610, 639, 820, 929`).
-/

public section

namespace Papers.arxiv_2510_27574

open Finset
open scoped Nat

/-! ### 1. Erratum #1: `S_{≤ 2}(n, k)` ordered vs unordered (`main.tex:745, 750-752`) -/

section ErratumOne

/-- Concrete counterexamples `(n, k) = (2, 2)` and `(4, 2)` showing that `f_UFR(n, k)` does not
equal `k! * |restrictedOrderedSetPartitions n k|` under the literal `main.tex:745` definition. -/
theorem erratum_coro_k_lucky_unit_fub_witness :
    ufrLuckyCount 2 2 = 2 ∧
      2 ! * (restrictedOrderedSetPartitions 2 2).card = 4 ∧
      ufrLuckyCount 4 2 = 6 ∧
      2 ! * (restrictedOrderedSetPartitions 4 2).card = 12 := by
  have h22 : ufrLuckyCount 2 2 = 2 := by
    rw [ufrLuckyCount_eq_factorial_div_mul_choose le_rfl]; decide
  have h42 : ufrLuckyCount 4 2 = 6 := by
    rw [ufrLuckyCount_eq_factorial_div_mul_choose (by decide)]; decide
  refine ⟨h22, ?_, h42, ?_⟩
  · rw [← ufrLuckyCount_eq_card_restrictedOrderedSetPartitions, h22]; decide
  · rw [← ufrLuckyCount_eq_card_restrictedOrderedSetPartitions, h42]; decide

/-- Disproof of the literal `main.tex:745 + 751` identity `f_UFR(n, k) = k! * |ROSP(n, k)|`. -/
theorem not_ufrLuckyCount_eq_factorial_mul_restrictedOrderedSetPartitions :
    ¬ ∀ n k : ℕ, ufrLuckyCount n k = k ! * (restrictedOrderedSetPartitions n k).card := by
  intro h
  have h22 := h 2 2
  have hw := erratum_coro_k_lucky_unit_fub_witness
  omega

/-- Repaired unordered restricted Stirling witness `S_{≤ 2}(4, 2) = 3` and `f_UFR(4, 2) = 2! * 3`.
-/
theorem stirlingSecondLeTwo_four_two_witness :
    stirlingSecondLeTwo 4 2 = 3 ∧ ufrLuckyCount 4 2 = 2 ! * stirlingSecondLeTwo 4 2 := by
  have h42 := erratum_coro_k_lucky_unit_fub_witness.2.2.1
  have hrep := ufrLuckyCount_eq_factorial_mul_stirlingSecondLeTwo 4 2
  have h2fac : 2 ! = 2 := by decide
  rw [h2fac] at hrep
  exact ⟨by omega, ufrLuckyCount_eq_factorial_mul_stirlingSecondLeTwo 4 2⟩

end ErratumOne

/-! ### 2. Erratum #2: `L_{UFR_0^↑}(q) = 1 ≠ 0` (`main.tex:997`) -/

section ErratumTwo

/-- Disproof of `L_{UFR_0^↑}(q) = 0` (`main.tex:997`): `weaklyIncUnitFubiniRankings 0` is the
singleton `{Fin.elim0}`, so `luckyPoly ℕ (weaklyIncUnitFubiniRankings 0) = 1 ≠ 0`. -/
theorem not_luckyPoly_weaklyIncUnitFubiniRankings_zero_eq_zero :
    luckyPoly ℕ (weaklyIncUnitFubiniRankings 0) ≠ 0 ∧
      luckyPoly ℕ (weaklyIncUnitFubiniRankings 0) = 1 := by
  have h1 : luckyPoly ℕ (weaklyIncUnitFubiniRankings 0) = 1 :=
    luckyPoly_weaklyIncUnitFubiniRankings_zero
  exact ⟨by rw [h1]; exact one_ne_zero, h1⟩

/-- Pointwise disproof over `ℝ`: `(luckyPoly ℝ (weaklyIncUnitFubiniRankings 0)).eval q ≠ 0` for
every `q : ℝ`. -/
theorem eval_luckyPoly_weaklyIncUnitFubiniRankings_zero_ne_zero (q : ℝ) :
    (luckyPoly ℝ (weaklyIncUnitFubiniRankings 0)).eval q ≠ 0 := by
  rw [luckyPoly_weaklyIncUnitFubiniRankings_zero, Polynomial.eval_one]
  exact one_ne_zero

/-- Explicit singleton form `UFR_0^↑ = {Fin.elim0}` confirming `L_{UFR_0^↑}(q) = q ^ 0 = 1`. -/
theorem weaklyIncUnitFubiniRankings_zero_eq_singleton :
    weaklyIncUnitFubiniRankings 0 = {Fin.elim0} := by
  ext x
  simp only [mem_weaklyIncUnitFubiniRankings, mem_singleton, isUnitFubiniRanking_iff,
    isFubiniRanking_iff]
  refine ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ ↦ ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
    fun i ↦ i.elim0⟩⟩

end ErratumTwo

/-! ### 3. Erratum #3: Unguarded `thm:lucky-characterization` (`main.tex:1165-1181`) -/

section ErratumThree

/-- Literal `main.tex:1166` condition for `I` to be a lucky set of `UFR_n^↑` (without the
right-endpoint bound `(n - 1) - i_{k-1} ≤ 1`). -/
def UnguardedWeakIncUfrLuckyCond {n : ℕ} (I : Finset (Fin n)) : Prop :=
  (∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) ∧
    (n + 1) / 2 ≤ I.card ∧
    ∀ (ℓ : Fin I.card) (h : ℓ.1 + 1 < I.card),
      (I.orderEmbOfFin rfl ⟨ℓ.1 + 1, h⟩).1 - (I.orderEmbOfFin rfl ℓ).1 ≤ 2

/-- Definitional unfolding of `UnguardedWeakIncUfrLuckyCond`. -/
theorem unguardedWeakIncUfrLuckyCond_def {n : ℕ} (I : Finset (Fin n)) :
    UnguardedWeakIncUfrLuckyCond I =
      ((∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) ∧
        (n + 1) / 2 ≤ I.card ∧
        ∀ (ℓ : Fin I.card) (h : ℓ.1 + 1 < I.card),
          (I.orderEmbOfFin rfl ⟨ℓ.1 + 1, h⟩).1 - (I.orderEmbOfFin rfl ℓ).1 ≤ 2) := by rfl

/-- Characterization of `UnguardedWeakIncUfrLuckyCond`. -/
theorem unguardedWeakIncUfrLuckyCond_iff {n : ℕ} {I : Finset (Fin n)} :
    UnguardedWeakIncUfrLuckyCond I ↔
      (∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) ∧
        (n + 1) / 2 ≤ I.card ∧
        ∀ (ℓ : Fin I.card) (h : ℓ.1 + 1 < I.card),
          (I.orderEmbOfFin rfl ⟨ℓ.1 + 1, h⟩).1 - (I.orderEmbOfFin rfl ℓ).1 ≤ 2 := by rfl

/-- Concrete counterexample on `Fin 4`: `{0, 1}` satisfies the literal `main.tex:1166` conditions
yet is not a lucky set of `UFR_4^↑`. -/
theorem unguarded_fin4_counterexample_witness :
    UnguardedWeakIncUfrLuckyCond ({0, 1} : Finset (Fin 4)) ∧
      ¬ IsLuckySet (weaklyIncUnitFubiniRankings 4) ({0, 1} : Finset (Fin 4)) := by
  refine ⟨unguardedWeakIncUfrLuckyCond_iff.mpr
      ⟨fun _ ↦ Finset.mem_insert_self _ _, by decide, fun ℓ h ↦ ?_⟩,
    not_isLuckySet_weaklyIncUnitFubiniRankings_fin4_witness⟩
  have hmem : ∀ x ∈ ({0, 1} : Finset (Fin 4)), x.1 ≤ 1 := by decide
  have h1 := hmem _ (orderEmbOfFin_mem ({0, 1} : Finset (Fin 4)) rfl ⟨ℓ.1 + 1, h⟩)
  omega

/-- Disproof of the literal unguarded characterization `thm:lucky-characterization`
(`main.tex:1165-1167`). -/
theorem not_isLuckySet_weaklyIncUnitFubiniRankings_iff_unguarded :
    ¬ ∀ (n : ℕ) (I : Finset (Fin n)),
      IsLuckySet (weaklyIncUnitFubiniRankings n) I ↔ UnguardedWeakIncUfrLuckyCond I := by
  intro h
  have h4 := (h 4 {0, 1}).mpr unguarded_fin4_counterexample_witness.1
  exact unguarded_fin4_counterexample_witness.2 h4

/-- Non-vacuity witness on `Fin 4`: `(1, 1, 3, 3)` realizes the valid lucky set `{0, 2}`. -/
theorem weaklyIncUnitFubiniRankings_fin4_nonvacuity_witness :
    (![0, 0, 2, 2] : Fin 4 → Fin 4) ∈ weaklyIncUnitFubiniRankings 4 ∧
      luckyCars (![0, 0, 2, 2] : Fin 4 → Fin 4) = ({0, 2} : Finset (Fin 4)) ∧
      IsLuckySet (weaklyIncUnitFubiniRankings 4) ({0, 2} : Finset (Fin 4)) := by
  have hF : IsFubiniRanking (![0, 0, 2, 2] : Fin 4 → Fin 4) :=
    isFubiniRanking_iff.mpr (by decide)
  have hocc : ∀ j : Fin 4, Combinatorics.occupationCount (![0, 0, 2, 2] : Fin 4 → Fin 4) j ≤ 2 := by
    simp only [Combinatorics.occupationCount_apply]
    decide
  have hmono : Monotone (![0, 0, 2, 2] : Fin 4 → Fin 4) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hmem : (![0, 0, 2, 2] : Fin 4 → Fin 4) ∈ weaklyIncUnitFubiniRankings 4 :=
    mem_weaklyIncUnitFubiniRankings.mpr ⟨isUnitFubiniRanking_iff.mpr ⟨hF, hocc⟩, hmono⟩
  have hlucky : luckyCars (![0, 0, 2, 2] : Fin 4 → Fin 4) = ({0, 2} : Finset (Fin 4)) := by
    rw [luckyCars_of_isFubiniRanking hF]
    ext i; fin_cases i <;> decide
  exact ⟨hmem, hlucky, isLuckySet_iff.mpr ⟨_, hmem, hlucky⟩⟩

end ErratumThree

/-! ### 4. Prose notes, boundary guards, and concrete paper examples -/

section ExamplesAndGuards

/-- Prose clarification for `main.tex:658`: on a tie block of size `j = 3` (`![0, 0, 0]`), `ψ`
outputs `x, x, x + 1` (`![0, 0, 1]`, ending at `x + j - 2`), preserving `luckyCars = {0}` (whereas
`![0, 0, 2]` has `luckyCars = {0, 2}`). -/
theorem psiMap_all_zeros_fin3_witness :
    psiMap (![0, 0, 0] : Fin 3 → Fin 3) = ![0, 0, 1] ∧
      luckyCars (![0, 0, 0] : Fin 3 → Fin 3) = {0} ∧
      luckyCars (![0, 0, 1] : Fin 3 → Fin 3) = {0} ∧
      luckyCars (![0, 0, 2] : Fin 3 → Fin 3) = ({0, 2} : Finset (Fin 3)) := by
  have hF0 : IsFubiniRanking (![0, 0, 0] : Fin 3 → Fin 3) :=
    isFubiniRanking_iff.mpr (by decide)
  have hF2 : IsFubiniRanking (![0, 0, 2] : Fin 3 → Fin 3) :=
    isFubiniRanking_iff.mpr (by decide)
  have hpsi : psiMap (![0, 0, 0] : Fin 3 → Fin 3) = ![0, 0, 1] := by
    ext i; rw [psiMap_apply hF0 i]; fin_cases i <;> decide
  have hl0 : luckyCars (![0, 0, 0] : Fin 3 → Fin 3) = {0} := by
    rw [luckyCars_of_isFubiniRanking hF0]; ext i; fin_cases i <;> decide
  have hl1 : luckyCars (![0, 0, 1] : Fin 3 → Fin 3) = {0} := by
    rw [← hpsi, luckyCars_psiMap hF0, hl0]
  have hl2 : luckyCars (![0, 0, 2] : Fin 3 → Fin 3) = ({0, 2} : Finset (Fin 3)) := by
    rw [luckyCars_of_isFubiniRanking hF2]; ext i; fin_cases i <;> decide
  exact ⟨hpsi, hl0, hl1, hl2⟩

/-- Zeilberger note for `main.tex:856`: the telescoping certificate satisfies `G_1 = R_1 * F_1`
rather than `R_1 = F_1 / G_1`, witnessed concretely at `(n, k) = (4, 3)`. -/
theorem zeilberger_F1_G1_ratio_witness :
    let F1 : ℕ → ℕ → ℚ := fun n k ↦ (2 : ℚ) ^ k * (k.choose (n - k) : ℚ)
    let R1 : ℕ → ℕ → ℚ := fun n k ↦
      -(((n : ℚ) - 2 * k) * (-2 * k + n + 1)) / ((-k + n + 1) * (-k + n + 2))
    let G1 : ℕ → ℕ → ℚ := fun n k ↦ R1 n k * F1 n k
    F1 (4 + 2) 3 - 2 * F1 (4 + 1) 3 - 2 * F1 4 3 = G1 4 (3 + 1) - G1 4 3 ∧
      F1 4 3 / G1 4 3 ≠ R1 4 3 := by
  norm_num [Nat.choose]

/-- Introduction parking-function witnesses (`main.tex:174, 181-182`): `(3, 2, 4, 4, 1)` is a
parking function with `luckyCars = {0, 1, 2, 4}`, `(1, 5, 5, 2, 3)` is not a parking function, and
the all-zeros tuple has `{0}` as its lucky set. -/
theorem intro_parkingFunction_examples_witness :
    Combinatorics.IsParkingFunction (![2, 1, 3, 3, 0] : Fin 5 → Fin 5) ∧
      luckyCars (![2, 1, 3, 3, 0] : Fin 5 → Fin 5) = ({0, 1, 2, 4} : Finset (Fin 5)) ∧
      luckyCount (![2, 1, 3, 3, 0] : Fin 5 → Fin 5) = 4 ∧
      ¬ Combinatorics.IsParkingFunction (![0, 4, 4, 1, 2] : Fin 5 → Fin 5) ∧
      luckyCars (fun _ : Fin 4 ↦ (0 : Fin 4)) = {0} := by
  have hl1 : luckyCars (![2, 1, 3, 3, 0] : Fin 5 → Fin 5) = ({0, 1, 2, 4} : Finset (Fin 5)) := by
    ext i; rw [mem_luckyCars]; fin_cases i <;> decide
  have hc1 : luckyCount (![2, 1, 3, 3, 0] : Fin 5 → Fin 5) = 4 := by
    rw [luckyCount_def, hl1]; decide
  have hl0 : luckyCars (fun _ : Fin 4 ↦ (0 : Fin 4)) = {0} := by
    ext i; rw [mem_luckyCars]; fin_cases i <;> decide
  exact ⟨by decide, hl1, hc1, by decide, hl0⟩

/-- Fubini ranking examples (`main.tex:240, 262, 307`): `(8, 1, 2, 5, 6, 2, 2, 6) ∈ FR_8`,
`(1, 1, 1, 2) ∉ FR_4`, `(1, 1, 2)` is a non-Fubini parking function with `luckyCars = {0}`, and the
ordered set partition of `(8, 1, 2, 5, 6, 2, 2, 6)` has the five blocks `{1}, {2,5,6}, {3}, {4,7},
{0}` (`0`-indexed). -/
theorem fubini_examples_witness :
    (![7, 0, 1, 4, 5, 1, 1, 5] : Fin 8 → Fin 8) ∈ fubiniRankings 8 ∧
      (![0, 0, 0, 1] : Fin 4 → Fin 4) ∉ fubiniRankings 4 ∧
      Combinatorics.IsParkingFunction (![0, 0, 1] : Fin 3 → Fin 3) ∧
      ¬ IsFubiniRanking (![0, 0, 1] : Fin 3 → Fin 3) ∧
      luckyCars (![0, 0, 1] : Fin 3 → Fin 3) = {0} ∧
      List.ofFn (fubiniToOrderedSetPartition (![7, 0, 1, 4, 5, 1, 1, 5] : Fin 8 → Fin 8)
        (by decide : (Finset.univ.image (![7, 0, 1, 4, 5, 1, 1, 5] : Fin 8 → Fin 8)).card = 5)) =
        [{1}, {2, 5, 6}, {3}, {4, 7}, {0}] := by
  let x : Fin 8 → Fin 8 := ![7, 0, 1, 4, 5, 1, 1, 5]
  have hk : (Finset.univ.image x).card = 5 := by decide
  have hemb : (Finset.univ.image x).orderEmbOfFin hk = (![0, 1, 4, 5, 7] : Fin 5 → Fin 8) :=
    (orderEmbOfFin_unique hk (fun i ↦ by fin_cases i <;> decide)
      (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)).symm
  refine ⟨mem_fubiniRankings.mpr (isFubiniRanking_iff.mpr (by decide)),
    fun h ↦ (by decide : ¬ ∀ i : Fin 4,
      (Finset.univ.filter fun j : Fin 4 ↦ (![0, 0, 0, 1] : Fin 4 → Fin 4) j <
        (![0, 0, 0, 1] : Fin 4 → Fin 4) i).card = ((![0, 0, 0, 1] : Fin 4 → Fin 4) i).1)
      (isFubiniRanking_iff.mp (mem_fubiniRankings.mp h)),
    by decide, fun h ↦ (by decide : ¬ ∀ i : Fin 3,
      (Finset.univ.filter fun j : Fin 3 ↦ (![0, 0, 1] : Fin 3 → Fin 3) j <
        (![0, 0, 1] : Fin 3 → Fin 3) i).card = ((![0, 0, 1] : Fin 3 → Fin 3) i).1)
      (isFubiniRanking_iff.mp h),
    psiMap_all_zeros_fin3_witness.2.2.1, ?_⟩
  have hpart : ∀ ℓ : Fin 5, fubiniToOrderedSetPartition x hk ℓ =
      (![{1}, {2, 5, 6}, {3}, {4, 7}, {0}] : Fin 5 → Finset (Fin 8)) ℓ := fun ℓ ↦ by
    ext j
    rw [fubiniToOrderedSetPartition_apply, hemb]
    simp only [mem_filter, mem_univ, true_and]
    dsimp only [x]
    fin_cases ℓ <;> fin_cases j <;> decide
  change List.ofFn (fubiniToOrderedSetPartition x hk) = [{1}, {2, 5, 6}, {3}, {4, 7}, {0}]
  rw [funext hpart]; simp [List.ofFn_succ]

/-- Fixed-lucky-set examples (`main.tex:606-610, 639`): `|Lucky_{FR_5}({0, 1, 4})| = 24` and the
unique realization in `FR_8^↑` of `{0, 2, 6}` is `![0, 0, 2, 2, 2, 2, 6, 6]`. -/
theorem fixed_lucky_examples_witness :
    (withLuckySet (fubiniRankings 5) ({0, 1, 4} : Finset (Fin 5))).card = 24 ∧
      (![0, 0, 2, 2, 2, 2, 6, 6] : Fin 8 → Fin 8) ∈
        withLuckySet (weaklyIncFubiniRankings 8) ({0, 2, 6} : Finset (Fin 8)) ∧
      (withLuckySet (weaklyIncFubiniRankings 8) ({0, 2, 6} : Finset (Fin 8))).card = 1 := by
  let I5 : Finset (Fin 5) := {0, 1, 4}
  have hI5_card : I5.card = 3 := by decide
  have hI5 : IsLuckySet (fubiniRankings 5) I5 :=
    isLuckySet_fubiniRankings_iff.mpr fun _ ↦ Finset.mem_insert_self _ _
  have hmem_I5 : ∀ a ∈ I5, a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 4 := by decide
  have he01 := Fin.lt_def.mp ((I5.orderEmbOfFin rfl).strictMono
    (show (⟨0, by omega⟩ : Fin I5.card) < ⟨1, by omega⟩ from by simp))
  have he12 := Fin.lt_def.mp ((I5.orderEmbOfFin rfl).strictMono
    (show (⟨1, by omega⟩ : Fin I5.card) < ⟨2, by omega⟩ from by simp))
  have hm0 := hmem_I5 _ (orderEmbOfFin_mem I5 rfl ⟨0, by omega⟩)
  have hm1 := hmem_I5 _ (orderEmbOfFin_mem I5 rfl ⟨1, by omega⟩)
  have hm2 := hmem_I5 _ (orderEmbOfFin_mem I5 rfl ⟨2, by omega⟩)
  have hv0 : (I5.orderEmbOfFin rfl ⟨0, by omega⟩).1 = 0 := by omega
  have hv1 : (I5.orderEmbOfFin rfl ⟨1, by omega⟩).1 = 1 := by omega
  have hv2 : (I5.orderEmbOfFin rfl ⟨2, by omega⟩).1 = 4 := by omega
  have h24 : (withLuckySet (fubiniRankings 5) I5).card = 24 := by
    rw [card_withLuckySet_fubiniRankings hI5]
    have hprod := Fintype.prod_equiv (finCongr hI5_card)
      (fun ℓ : Fin I5.card ↦ (ℓ.1 + 1) ^
        (if h : ℓ.1 + 1 < I5.card then
          (I5.orderEmbOfFin rfl ⟨ℓ.1 + 1, h⟩).1 - (I5.orderEmbOfFin rfl ℓ).1
        else 5 - (I5.orderEmbOfFin rfl ℓ).1))
      (![1, 8, 3] : Fin 3 → ℕ)
      fun ℓ ↦ by
        rcases ℓ with ⟨i, hi⟩
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
        · rw [show finCongr hI5_card ⟨0, hi⟩ = 0 from Fin.ext rfl]
          split_ifs with hlt
          · rw [show (⟨0 + 1, hlt⟩ : Fin I5.card) = ⟨1, by omega⟩ from rfl,
              show (⟨0, hi⟩ : Fin I5.card) = ⟨0, by omega⟩ from rfl, hv0, hv1]
            dsimp only; decide
          · exfalso; exact hlt (by simp [hI5_card])
        · rw [show finCongr hI5_card ⟨1, hi⟩ = 1 from Fin.ext rfl]
          split_ifs with hlt
          · rw [show (⟨1 + 1, hlt⟩ : Fin I5.card) = ⟨2, by omega⟩ from rfl,
              show (⟨1, hi⟩ : Fin I5.card) = ⟨1, by omega⟩ from rfl, hv1, hv2]
            dsimp only; decide
          · exfalso; exact hlt (by simp [hI5_card])
        · rw [show finCongr hI5_card ⟨2, hi⟩ = 2 from Fin.ext rfl]
          split_ifs with hlt
          · exfalso; simp [hI5_card] at hlt
          · rw [show (⟨2, hi⟩ : Fin I5.card) = ⟨2, by omega⟩ from rfl, hv2]
            dsimp only; decide
    rw [hprod, Fin.prod_univ_three]
    decide
  let y : Fin 8 → Fin 8 := ![0, 0, 2, 2, 2, 2, 6, 6]
  have hyF : IsFubiniRanking y := isFubiniRanking_iff.mpr (by decide)
  have hyM : Monotone y := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [y]
  have hyL : luckyCars y = ({0, 2, 6} : Finset (Fin 8)) := by
    rw [luckyCars_of_isFubiniRanking hyF]; ext i; fin_cases i <;> decide
  have hy_mem : y ∈ withLuckySet (weaklyIncFubiniRankings 8) ({0, 2, 6} : Finset (Fin 8)) :=
    mem_withLuckySet.mpr ⟨mem_weaklyIncFubiniRankings.mpr ⟨hyF, hyM⟩, hyL⟩
  exact ⟨h24, hy_mem, card_withLuckySet_weaklyIncFubiniRankings
    (isLuckySet_iff.mpr ⟨y, (mem_withLuckySet.mp hy_mem).1, hyL⟩)⟩

/-- Low-degree `UFR_n` lucky polynomials (`main.tex:820`) and sequence values (`main.tex:929`):
`|UFR_0..4| = 1, 1, 3, 12, 66`. -/
theorem ufr_low_degree_witness :
    luckyPoly ℕ (unitFubiniRankings 0) = 1 ∧
      luckyPoly ℕ (unitFubiniRankings 1) = Polynomial.X ∧
      luckyPoly ℕ (unitFubiniRankings 2) = 2 * Polynomial.X ^ 2 + Polynomial.X ∧
      luckyPoly ℕ (unitFubiniRankings 3) = 6 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 ∧
      luckyPoly ℕ (unitFubiniRankings 4) =
        24 * Polynomial.X ^ 4 + 36 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 ∧
      (unitFubiniRankings 0).card = 1 ∧
      (unitFubiniRankings 1).card = 1 ∧
      (unitFubiniRankings 2).card = 3 ∧
      (unitFubiniRankings 3).card = 12 ∧
      (unitFubiniRankings 4).card = 66 := by
  have hp0 : luckyPoly ℕ (unitFubiniRankings 0) = 1 := by
    simp (disch := decide) [luckyPoly_unitFubiniRankings_eq_sum_ufrLuckyCount,
      ufrLuckyCount_eq_factorial_div_mul_choose]
  have hp1 : luckyPoly ℕ (unitFubiniRankings 1) = Polynomial.X := by
    simp (disch := decide) [luckyPoly_unitFubiniRankings_eq_sum_ufrLuckyCount, sum_range_succ,
      ufrLuckyCount_eq_factorial_div_mul_choose]
  have hp2 : luckyPoly ℕ (unitFubiniRankings 2) = 2 * Polynomial.X ^ 2 + Polynomial.X := by
    simp (disch := decide) [luckyPoly_unitFubiniRankings_eq_sum_ufrLuckyCount, sum_range_succ,
      ufrLuckyCount_eq_factorial_div_mul_choose]
    ring
  have hp3 :
      luckyPoly ℕ (unitFubiniRankings 3) = 6 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 := by
    simp (disch := decide) [luckyPoly_unitFubiniRankings_eq_sum_ufrLuckyCount, sum_range_succ,
      ufrLuckyCount_eq_factorial_div_mul_choose]
    norm_num [Nat.factorial, Nat.choose]; ring
  have hp4 : luckyPoly ℕ (unitFubiniRankings 4) =
      24 * Polynomial.X ^ 4 + 36 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 := by
    simp (disch := decide) [luckyPoly_unitFubiniRankings_eq_sum_ufrLuckyCount, sum_range_succ,
      ufrLuckyCount_eq_factorial_div_mul_choose]
    norm_num [Nat.factorial, Nat.choose]; ring
  have hcards : ∀ n : ℕ, (unitFubiniRankings n).card =
      (luckyPoly ℕ (unitFubiniRankings n)).eval 1 := fun n ↦
    (eval_one_luckyPoly (R := ℕ) (unitFubiniRankings n)).symm
  refine ⟨hp0, hp1, hp2, hp3, hp4, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hcards, hp0, hp1, hp2, hp3, hp4]

/-- Boundary guard at `n = 0` for `expectedLucky (weaklyIncFubiniRankings n)` (`main.tex:523`):
`expectedLucky (weaklyIncFubiniRankings 0) = 0 ≠ (0 + 1) / 2`. -/
theorem expectedLucky_weaklyIncFubiniRankings_zero_guard :
    expectedLucky (weaklyIncFubiniRankings 0) = 0 ∧
      expectedLucky (weaklyIncFubiniRankings 0) ≠ ((0 : ℝ) + 1) / 2 := by
  have hz : expectedLucky (weaklyIncFubiniRankings 0) = 0 := by
    rw [expectedLucky_eq_eval_derivative_div, luckyPoly_weaklyIncFubiniRankings_zero]
    simp
  exact ⟨hz, by rw [hz]; norm_num⟩

end ExamplesAndGuards

end Papers.arxiv_2510_27574
