module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Cloitre's Self-Generating
   Sequence", arXiv:2501.00784v1, https://arxiv.org/abs/2501.00784v1. Original paper copyright (c)
   2025 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00784.RunDecomposition
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cloitre's Self-Generating Sequence, Density, and OEIS A091960

This module formalizes Sections 1, 4 (conclusion), 5, and 6 of Jeffrey Shallit, *Cloitre's
Self-Generating Sequence* (`arXiv:2501.00784v1`), under standard Lean axioms:

1. **Existence and uniqueness of Cloitre's sequence (`IsCloitreSeq`, `cloitreSeq`)**:
   characterization `IsCloitreSeq` of `1`-indexed `{1, 2}` sequences starting with `a 1 = 1` whose
   `n`-th run sum equals `2 * a n`, proof that the paperfolding run-length sequence `bSeq`
   satisfies `IsCloitreSeq` (`isCloitreSeq_bSeq`), and uniqueness `existsUnique_isCloitreSeq`.
2. **Cloitre's density conjecture (`theorem_one_bounds`, `theorem_one_tendsto`)**:
   exact bounds `0 ≤ 3 * gSeq n - 2 * n ≤ 4` for all `n : ℕ` and asymptotic density
   `Filter.Tendsto (fun n : ℕ ↦ (gSeq n : ℝ) / n) Filter.atTop (nhds (2 / 3))`.
3. **Cloitre's inverse sequence and OEIS A091960 (`wSeq`)**:
   definition `wSeq n = min {t ≥ 1 | ePrime t ≥ n}`, closed-form formulas modulo `4`, proof of
   the OEIS A091960 recurrences `wSeq 1 = 1`, `wSeq (2 * n) = wSeq (2 * n - 1) + wSeq n % 2`, and
   `wSeq (2 * n + 1) = wSeq (2 * n) + 1` for `n ≥ 1`, and uniqueness (`existsUnique_a091960`).

## Main declarations

- `Papers.arxiv_2501_00784.IsCloitreSeq`, `cloitreSeq`, `isCloitreSeq_bSeq`,
  `eq_of_isCloitreSeq`, `bSeq_eq_cloitreSeq`, `existsUnique_isCloitreSeq`.
- `Papers.arxiv_2501_00784.theorem_one_bounds`, `theorem_one_nat_bounds`, `hSeq_bounds`,
  `theorem_one_tendsto`, `cloitreGSeq`, `cloitre_theorem_one_bounds`,
  `cloitre_theorem_one_tendsto`.
- `Papers.arxiv_2501_00784.wSeq`, `wSeq_eq_sInf`, `wSeq_one`, `wSeq_four_mul_add_two`,
  `wSeq_four_mul_add_three`, `wSeq_four_mul_add_four`, `wSeq_four_mul_add_five`, `wSeq_two_mul`,
  `wSeq_two_mul_add_one`, `existsUnique_a091960`.

## Source correspondence

- Section 1 & Section 4 conclusion (`cloitre.tex`, lines 83–97, 520–522):
  `IsCloitreSeq`, `cloitreSeq`, `isCloitreSeq_bSeq`, `existsUnique_isCloitreSeq`.
- Section 5 (`cloitre.tex`, Theorem `\ref{thm1}`, lines 528–538):
  `theorem_one_bounds`, `theorem_one_nat_bounds`, `theorem_one_tendsto`.
- Section 6 (`cloitre.tex`, lines 569–589, OEIS A091960):
  `wSeq`, `wSeq_eq_sInf`, `wSeq_one`, `wSeq_two_mul`, `wSeq_two_mul_add_one`,
  `existsUnique_a091960`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00784

private lemma nat_cases_mod_three (n : ℕ) :
    n = 0 ∨ n = 1 ∨ ∃ k : ℕ, n = 3 * k + 2 ∨ n = 3 * k + 3 ∨ n = 3 * k + 4 := by
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · exact Or.inl (Nat.lt_one_iff.mp hn0)
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ⟨(n - 2) / 3, ?_⟩)
    have hmod : (n - 2) % 3 < 3 := Nat.mod_lt _ (by omega)
    omega

private lemma nat_cases_pos_mod_four {n : ℕ} (hn : 1 ≤ n) :
    n = 1 ∨ ∃ r : ℕ, n = 4 * r + 2 ∨ n = 4 * r + 3 ∨ n = 4 * r + 4 ∨ n = 4 * r + 5 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact Or.inl rfl
  · refine Or.inr ⟨(n - 2) / 4, ?_⟩
    have hmod : (n - 2) % 4 < 4 := Nat.mod_lt _ (by omega)
    omega

/-! ### 1. Existence and Uniqueness of Cloitre's Self-Generating Sequence -/

/-- Defining predicate of Cloitre's self-generating sequence `(a_n)_{n ≥ 1}`: `a 1 = 1`, every
positive term lies in `{1, 2}`, and for every `n ≥ 1` the sum of the `n`-th run equals `2 * a n`.
-/
def IsCloitreSeq (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧
  (∀ n : ℕ, 1 ≤ n → a n = 1 ∨ a n = 2) ∧
  (∀ n : ℕ, 1 ≤ n → InfiniteWord.runSum a n = 2 * a n)

/-- Definitional unfolding of `IsCloitreSeq`. -/
theorem isCloitreSeq_def (a : ℕ → ℕ) :
    IsCloitreSeq a =
      (a 1 = 1 ∧
        (∀ n : ℕ, 1 ≤ n → a n = 1 ∨ a n = 2) ∧
        (∀ n : ℕ, 1 ≤ n → InfiniteWord.runSum a n = 2 * a n)) := (rfl)

/-- Characterization of `IsCloitreSeq`. -/
@[simp, grind =]
theorem isCloitreSeq_iff {a : ℕ → ℕ} :
    IsCloitreSeq a ↔
      a 1 = 1 ∧
      (∀ n : ℕ, 1 ≤ n → a n = 1 ∨ a n = 2) ∧
      (∀ n : ℕ, 1 ≤ n → InfiniteWord.runSum a n = 2 * a n) := Iff.rfl

/-- Every sequence satisfying `IsCloitreSeq` has finite runs. -/
theorem hasFiniteRuns_of_isCloitreSeq {a : ℕ → ℕ} (ha : IsCloitreSeq a) :
    InfiniteWord.HasFiniteRuns a := by
  rcases ha with ⟨_, hval, hsum⟩
  by_contra hnot
  rw [InfiniteWord.hasFiniteRuns_iff] at hnot
  push Not at hnot
  obtain ⟨m, hm1, hm⟩ := hnot
  have hconst : ∀ k : ℕ, m ≤ k → a k = a m := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (hm k hk).trans ih
  have hKm : m ≤ InfiniteWord.runEnd a m := InfiniteWord.le_runEnd a m
  have hnojump : ¬ ∃ j : ℕ, InfiniteWord.runEnd a m < j ∧ a (j + 1) ≠ a j := by
    rintro ⟨j, hj1, hj2⟩
    exact hj2 (hm j (by omega))
  have hset :
      {k : ℕ | InfiniteWord.runEnd a m < k ∧
        (a (k + 1) ≠ a k ∨ ¬ ∃ j : ℕ, InfiniteWord.runEnd a m < j ∧ a (j + 1) ≠ a j)} =
      {k : ℕ | InfiniteWord.runEnd a m < k} := by
    ext k
    simp [hnojump]
  have hE : InfiniteWord.runEnd a (m + 1) = InfiniteWord.runEnd a m + 1 := by
    rw [InfiniteWord.runEnd_succ, hset]
    exact le_antisymm (Nat.sInf_le (Nat.lt_succ_self _))
      (le_csInf ⟨InfiniteWord.runEnd a m + 1, Nat.lt_succ_self _⟩ fun _ h ↦ h)
  have hrsum : InfiniteWord.runSum a (m + 1) = a (InfiniteWord.runEnd a m + 1) := by
    rw [InfiniteWord.runSum_succ, hE, Finset.Icc_self, Finset.sum_singleton]
  have ha1 : a (InfiniteWord.runEnd a m + 1) = a m := hconst _ (by omega)
  have ha2 : a (m + 1) = a m := hconst _ (by omega)
  have h2mul := hsum (m + 1) (by omega)
  rw [hrsum, ha1, ha2] at h2mul
  rcases hval m hm1 with hmval | hmval <;> omega

/-- Any two sequences satisfying `IsCloitreSeq` agree on all positive indices `n ≥ 1`. -/
theorem eq_on_pos_of_isCloitreSeq {a₁ a₂ : ℕ → ℕ}
    (h₁ : IsCloitreSeq a₁) (h₂ : IsCloitreSeq a₂) :
    ∀ n : ℕ, 1 ≤ n → a₁ n = a₂ n := by
  have hf₁ : InfiniteWord.HasFiniteRuns a₁ := hasFiniteRuns_of_isCloitreSeq h₁
  have hf₂ : InfiniteWord.HasFiniteRuns a₂ := hasFiniteRuns_of_isCloitreSeq h₂
  rcases h₁ with ⟨h1_one, h1_val, h1_sum⟩
  rcases h₂ with ⟨h2_one, h2_val, h2_sum⟩
  have hmain : ∀ m : ℕ,
      InfiniteWord.runEnd a₁ m = InfiniteWord.runEnd a₂ m ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ InfiniteWord.runEnd a₁ m → a₁ j = a₂ j := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp, fun j hj1 hj2 ↦ ?_⟩
      simp at hj2
      omega
    | succ m ih =>
      obtain ⟨hE, hAgree⟩ := ih
      set E : ℕ := InfiniteWord.runEnd a₁ m
      have hsucc : a₁ (E + 1) = a₂ (E + 1) := by
        cases m with
        | zero =>
          have hE0 : E = 0 := InfiniteWord.runEnd_zero a₁
          rw [hE0, zero_add, h1_one, h2_one]
        | succ k =>
          have hkpos : 1 ≤ k + 1 := by omega
          have hEpos : 1 ≤ E := InfiniteWord.runEnd_pos a₁ hkpos
          have hne1 : a₁ (E + 1) ≠ a₁ E := InfiniteWord.ne_succ_runEnd hf₁ hkpos
          have hne2 : a₂ (E + 1) ≠ a₂ E := by
            have h := InfiniteWord.ne_succ_runEnd hf₂ hkpos
            rwa [← hE] at h
          have hEE : a₁ E = a₂ E := hAgree E hEpos le_rfl
          rcases h1_val E hEpos with hc | hc <;>
            rcases h1_val (E + 1) (by omega) with ha | ha <;>
            rcases h2_val (E + 1) (by omega) with hb | hb <;> omega
      have hm_le : m ≤ E := InfiniteWord.le_runEnd a₁ m
      have hm1 : a₁ (m + 1) = a₂ (m + 1) := by
        rcases le_or_gt (m + 1) E with hle | hgt
        · exact hAgree (m + 1) (by omega) hle
        · have hmeq : m + 1 = E + 1 := by omega
          rw [hmeq, hsucc]
      have hlen : InfiniteWord.runLength a₁ (m + 1) = InfiniteWord.runLength a₂ (m + 1) := by
        have hs1 := InfiniteWord.runSum_nat_eq_mul hf₁ (by omega : 1 ≤ m + 1)
        have hs2 := InfiniteWord.runSum_nat_eq_mul hf₂ (by omega : 1 ≤ m + 1)
        have hv1 : InfiniteWord.runVal a₁ (m + 1) = a₁ (E + 1) :=
          InfiniteWord.runVal_succ a₁ m
        have hv2 : InfiniteWord.runVal a₂ (m + 1) = a₂ (E + 1) := by
          rw [InfiniteWord.runVal_succ, ← hE]
        rw [hv1, h1_sum (m + 1) (by omega)] at hs1
        rw [hv2, h2_sum (m + 1) (by omega)] at hs2
        have hpos : 1 ≤ a₁ (E + 1) := by
          rcases h1_val (E + 1) (by omega) with ha | ha <;> omega
        nlinarith
      have hE' : InfiniteWord.runEnd a₁ (m + 1) = InfiniteWord.runEnd a₂ (m + 1) := by
        have hlt1 := InfiniteWord.lt_runEnd_succ a₁ m
        have hlt2 := InfiniteWord.lt_runEnd_succ a₂ m
        have hl1 : InfiniteWord.runLength a₁ (m + 1) =
            InfiniteWord.runEnd a₁ (m + 1) - E := InfiniteWord.runLength_succ a₁ m
        have hl2 : InfiniteWord.runLength a₂ (m + 1) =
            InfiniteWord.runEnd a₂ (m + 1) - E := by
          rw [InfiniteWord.runLength_succ, hE]
        omega
      refine ⟨hE', fun j hj1 hj2 ↦ ?_⟩
      rcases le_or_gt j E with hjE | hjE
      · exact hAgree j hj1 hjE
      · have hj_a1 : a₁ j = a₁ (E + 1) := InfiniteWord.eq_of_lt_runEnd_le hf₁ hjE hj2
        have hj_a2 : a₂ j = a₂ (E + 1) := by
          have h := InfiniteWord.eq_of_lt_runEnd_le hf₂ (hE ▸ hjE) (hE' ▸ hj2)
          rwa [← hE] at h
        exact hj_a1.trans (hsucc.trans hj_a2.symm)
  intro n hn
  exact (hmain n).2 n hn (InfiniteWord.le_runEnd a₁ n)

/-- Uniqueness of Cloitre's self-generating sequence normalized by `a 0 = 0`. -/
theorem eq_of_isCloitreSeq {a₁ a₂ : ℕ → ℕ}
    (h₁0 : a₁ 0 = 0) (h₁ : IsCloitreSeq a₁) (h₂0 : a₂ 0 = 0) (h₂ : IsCloitreSeq a₂) :
    a₁ = a₂ := by
  funext n
  cases n with
  | zero => exact h₁0.trans h₂0.symm
  | succ m => exact eq_on_pos_of_isCloitreSeq h₁ h₂ (m + 1) (by omega)

/-- The regular paperfolding run-length sequence `bSeq` satisfies `IsCloitreSeq`. -/
theorem isCloitreSeq_bSeq : IsCloitreSeq bSeq :=
  ⟨bSeq_one, fun _ hn ↦ bSeq_eq_one_or_two hn,
    fun _ hn ↦ (sigmaSeq_def _).symm.trans (sigmaSeq_eq_two_mul_bSeq hn)⟩

/-- Cloitre's self-generating sequence `(a_n)_{n ≥ 1}` (with `cloitreSeq 0 = 0`). -/
noncomputable def cloitreSeq : ℕ → ℕ :=
  bSeq

/-- Definitional unfolding of `cloitreSeq`. -/
theorem cloitreSeq_def : cloitreSeq = bSeq := (rfl)

/-- At index `0`, `cloitreSeq 0 = 0`. -/
@[simp, grind =]
theorem cloitreSeq_zero : cloitreSeq 0 = 0 := bSeq_zero

/-- At index `1`, `cloitreSeq 1 = 1`. -/
@[simp, grind =]
theorem cloitreSeq_one : cloitreSeq 1 = 1 := bSeq_one

/-- `cloitreSeq` satisfies `IsCloitreSeq`. -/
theorem isCloitreSeq_cloitreSeq : IsCloitreSeq cloitreSeq := isCloitreSeq_bSeq

/-- Exact equality `bSeq n = cloitreSeq n` for all `n : ℕ`. -/
theorem bSeq_eq_cloitreSeq (n : ℕ) : bSeq n = cloitreSeq n := (rfl)

/-- Exact equality `cloitreSeq n = bSeq n` for all `n : ℕ`. -/
theorem cloitreSeq_eq_bSeq (n : ℕ) : cloitreSeq n = bSeq n := (rfl)

/-- **Existence and uniqueness of Cloitre's self-generating sequence**: there is a unique
sequence `a : ℕ → ℕ` with `a 0 = 0` satisfying `IsCloitreSeq a`. -/
theorem existsUnique_isCloitreSeq : ∃! a : ℕ → ℕ, a 0 = 0 ∧ IsCloitreSeq a :=
  ⟨cloitreSeq, ⟨cloitreSeq_zero, isCloitreSeq_cloitreSeq⟩,
    fun _ ⟨ha0, ha⟩ ↦ eq_of_isCloitreSeq ha0 ha cloitreSeq_zero isCloitreSeq_cloitreSeq⟩

/-! ### 2. Theorem 1: Exact Bounds and Asymptotic Density `2 / 3` -/

/-- **Theorem 1 (exact integer bounds)**: for every `n : ℕ`, `0 ≤ 3 * gSeq n - 2 * n ≤ 4`. -/
theorem theorem_one_bounds (n : ℕ) :
    0 ≤ 3 * (gSeq n : ℤ) - 2 * (n : ℤ) ∧ 3 * (gSeq n : ℤ) - 2 * (n : ℤ) ≤ 4 := by
  rcases nat_cases_mod_three n with rfl | rfl | ⟨k, rfl | rfl | rfl⟩
  · simp
  · rw [gSeq_one]
    omega
  · rw [gSeq_three_mul_add_two]
    omega
  · rw [gSeq_three_mul_add_three]
    have h := epsSeq_le_one k
    omega
  · rw [gSeq_three_mul_add_four]
    have h := epsSeq_le_one k
    omega

/-- **Theorem 1 (natural-number form)**: for every `n : ℕ`,
`2 * n ≤ 3 * gSeq n ≤ 2 * n + 4`. -/
theorem theorem_one_nat_bounds (n : ℕ) :
    2 * n ≤ 3 * gSeq n ∧ 3 * gSeq n ≤ 2 * n + 4 := by
  have h := theorem_one_bounds n
  omega

/-- Exact bounds `0 ≤ hSeq n ≤ 4` for the discrepancy sequence `hSeq`. -/
theorem hSeq_bounds (n : ℕ) : 0 ≤ hSeq n ∧ hSeq n ≤ 4 := by
  simpa [hSeq_apply] using theorem_one_bounds n

private lemma tendsto_div_three_mul_atTop (C : ℝ) (hC : 0 ≤ C) :
    Filter.Tendsto (fun n : ℕ ↦ C / (3 * (n : ℝ))) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (3 * ε))
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N) hn
  have hnN : N ≤ n := le_trans (le_max_right 1 N) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_lt : C / (3 * ε) < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hnN)
  have hmul : C < (3 * ε) * (n : ℝ) := (div_lt_iff₀' (by positivity)).mp hN_lt
  have hdiv : C / (3 * (n : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hdiv

/-- **Theorem 1 (asymptotic density)**: `gSeq n / n → 2 / 3` as `n → ∞`. -/
theorem theorem_one_tendsto :
    Filter.Tendsto (fun n : ℕ ↦ (gSeq n : ℝ) / (n : ℝ)) Filter.atTop (nhds (2 / 3 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  have hlim := Metric.tendsto_atTop.mp (tendsto_div_three_mul_atTop 4 (by norm_num))
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N) hn
  have hnN : N ≤ n := le_trans (le_max_right 1 N) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb := theorem_one_bounds n
  have hb0 : (0 : ℝ) ≤ 3 * (gSeq n : ℝ) - 2 * (n : ℝ) := by exact_mod_cast hb.1
  have hb4 : 3 * (gSeq n : ℝ) - 2 * (n : ℝ) ≤ 4 := by exact_mod_cast hb.2
  have hdiff : (gSeq n : ℝ) / (n : ℝ) - 2 / 3 =
      (3 * (gSeq n : ℝ) - 2 * (n : ℝ)) / (3 * (n : ℝ)) := by
    field_simp
  have hnonneg : 0 ≤ (gSeq n : ℝ) / (n : ℝ) - 2 / 3 := by
    rw [hdiff]
    positivity
  have hle : (gSeq n : ℝ) / (n : ℝ) - 2 / 3 ≤ 4 / (3 * (n : ℝ)) := by
    rw [hdiff]
    exact div_le_div_of_nonneg_right hb4 (by positivity)
  have hdistN := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdistN
  rw [Real.dist_eq, abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt hle hdistN

/-- Prefix count of `1`'s in Cloitre's self-generating sequence `cloitreSeq`. -/
noncomputable def cloitreGSeq (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).filter (fun i ↦ cloitreSeq i = 1) |>.card

/-- Definitional unfolding of `cloitreGSeq`. -/
theorem cloitreGSeq_def (n : ℕ) :
    cloitreGSeq n = ((Finset.Icc 1 n).filter (fun i ↦ cloitreSeq i = 1)).card := (rfl)

/-- Exact equality `cloitreGSeq n = gSeq n`. -/
@[simp, grind =]
theorem cloitreGSeq_eq_gSeq (n : ℕ) : cloitreGSeq n = gSeq n := by
  rw [cloitreGSeq_def, gSeq_def]
  congr 1

/-- Theorem 1 (exact bounds) stated directly for `cloitreGSeq`. -/
theorem cloitre_theorem_one_bounds (n : ℕ) :
    0 ≤ 3 * (cloitreGSeq n : ℤ) - 2 * (n : ℤ) ∧
      3 * (cloitreGSeq n : ℤ) - 2 * (n : ℤ) ≤ 4 := by
  simpa only [cloitreGSeq_eq_gSeq] using theorem_one_bounds n

/-- Theorem 1 (asymptotic density `2 / 3`) stated directly for `cloitreGSeq`. -/
theorem cloitre_theorem_one_tendsto :
    Filter.Tendsto (fun n : ℕ ↦ (cloitreGSeq n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (2 / 3 : ℝ)) := by
  simpa only [cloitreGSeq_eq_gSeq] using theorem_one_tendsto

/-! ### 3. Section 6: Inverse Run-Endpoint Sequence `wSeq` and OEIS A091960 -/

/-- Cloitre's inverse sequence `w_n = min {t ≥ 1 : e'_t ≥ n}` (with `wSeq 0 = 0`), defined via
`InfiniteWord.runIndex dPrime`. -/
noncomputable def wSeq (n : ℕ) : ℕ :=
  if n = 0 then 0 else InfiniteWord.runIndex dPrime n

/-- Definitional unfolding of `wSeq`. -/
theorem wSeq_def (n : ℕ) :
    wSeq n = if n = 0 then 0 else InfiniteWord.runIndex dPrime n := (rfl)

/-- At index `0`, `wSeq 0 = 0`. -/
@[simp, grind =]
theorem wSeq_zero : wSeq 0 = 0 := (rfl)

/-- For every `n ≥ 1`, `1 ≤ wSeq n`. -/
theorem wSeq_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ wSeq n := by
  have hn0 : n ≠ 0 := by omega
  rw [wSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0)]
  exact InfiniteWord.runIndex_pos dPrime n

/-- Specification `wSeq n = min {t ≥ 1 : ePrime t ≥ n}` for `n ≥ 1`. -/
theorem wSeq_eq_sInf {n : ℕ} (hn : 1 ≤ n) :
    wSeq n = sInf {t : ℕ | 1 ≤ t ∧ n ≤ ePrime t} := by
  have hn0 : n ≠ 0 := by omega
  simp only [wSeq_def, hn0, ↓reduceIte, InfiniteWord.runIndex_def, ePrime_def]

private lemma wSeq_eq_of_bounds {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hle : m ≤ ePrime t) (hlt : t = 1 ∨ ePrime (t - 1) < m) : wSeq m = t := by
  have hm0 : m ≠ 0 := by omega
  rw [wSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)]
  have hle' : InfiniteWord.runIndex dPrime m ≤ t :=
    (InfiniteWord.runIndex_le_iff dPrime m ht).mpr (by simpa [ePrime_def] using hle)
  have hge' : t ≤ InfiniteWord.runIndex dPrime m := by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · exact InfiniteWord.runIndex_pos dPrime m
    · rcases hlt with rfl | hlt
      · omega
      · have ht1 : 1 ≤ t - 1 := by omega
        have hlt1 : t - 1 < InfiniteWord.runIndex dPrime m :=
          (InfiniteWord.lt_runIndex_iff dPrime m ht1).mpr (by simpa [ePrime_def] using hlt)
        omega
  exact le_antisymm hle' hge'

/-- At index `1`, `wSeq 1 = 1`. -/
@[simp, grind =]
theorem wSeq_one : wSeq 1 = 1 :=
  wSeq_eq_of_bounds le_rfl le_rfl (by rw [ePrime_one]) (Or.inl rfl)

/-- Closed-form value `wSeq (4 * k + 2) = 3 * k + 2`. -/
theorem wSeq_four_mul_add_two (k : ℕ) : wSeq (4 * k + 2) = 3 * k + 2 := by
  refine wSeq_eq_of_bounds (by omega) (by omega) (by rw [ePrime_three_mul_add_two]) ?_
  cases k with
  | zero => exact Or.inr (by simp [ePrime_one])
  | succ r =>
    refine Or.inr ?_
    rw [show 3 * (r + 1) + 2 - 1 = 3 * r + 4 by omega, ePrime_three_mul_add_four]
    omega

/-- Closed-form value `wSeq (4 * k + 3) = 3 * k + 3`. -/
theorem wSeq_four_mul_add_three (k : ℕ) : wSeq (4 * k + 3) = 3 * k + 3 := by
  refine wSeq_eq_of_bounds (by omega) (by omega) ?_ (Or.inr ?_)
  · rw [ePrime_three_mul_add_three]
    have := epsSeq_le_one k
    omega
  · rw [show 3 * k + 3 - 1 = 3 * k + 2 by omega, ePrime_three_mul_add_two]
    omega

/-- Closed-form value `wSeq (4 * k + 4) = 3 * k + 3 + epsSeq k`. -/
theorem wSeq_four_mul_add_four (k : ℕ) : wSeq (4 * k + 4) = 3 * k + 3 + epsSeq k := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one k) with hk | hk <;> rw [hk]
  · refine wSeq_eq_of_bounds (by omega) (by omega) ?_ (Or.inr ?_)
    · rw [ePrime_three_mul_add_three, hk]
      omega
    · rw [show 3 * k + 3 + 0 - 1 = 3 * k + 2 by omega, ePrime_three_mul_add_two]
      omega
  · refine wSeq_eq_of_bounds (by omega) (by omega) ?_ (Or.inr ?_)
    · rw [ePrime_three_mul_add_four, hk]
      omega
    · rw [show 3 * k + 3 + 1 - 1 = 3 * k + 3 by omega, ePrime_three_mul_add_three, hk]
      omega

/-- Closed-form value `wSeq (4 * k + 5) = 3 * k + 4 + epsSeq k`. -/
theorem wSeq_four_mul_add_five (k : ℕ) : wSeq (4 * k + 5) = 3 * k + 4 + epsSeq k := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one k) with hk | hk <;> rw [hk]
  · refine wSeq_eq_of_bounds (by omega) (by omega) ?_ (Or.inr ?_)
    · rw [ePrime_three_mul_add_four, hk]
      omega
    · rw [show 3 * k + 4 + 0 - 1 = 3 * k + 3 by omega, ePrime_three_mul_add_three, hk]
      omega
  · refine wSeq_eq_of_bounds (by omega) (by omega) ?_ (Or.inr ?_)
    · rw [show 3 * k + 4 + 1 = 3 * (k + 1) + 2 by ring, ePrime_three_mul_add_two]
      omega
    · rw [show 3 * k + 4 + 1 - 1 = 3 * k + 4 by omega, ePrime_three_mul_add_four, hk]
      omega

/-- Odd-index OEIS A091960 recurrence `wSeq (2 * n + 1) = wSeq (2 * n) + 1` for `n ≥ 1`. -/
theorem wSeq_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    wSeq (2 * n + 1) = wSeq (2 * n) + 1 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (2 * (r + 1)) + 1 = 4 * r + 5 by ring,
      show 2 * (2 * (r + 1)) = 4 * r + 4 by ring,
      wSeq_four_mul_add_five, wSeq_four_mul_add_four]
    omega
  · rw [show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring,
      show 2 * (2 * k + 1) = 4 * k + 2 by ring,
      wSeq_four_mul_add_three, wSeq_four_mul_add_two]

private lemma mod_two_three_mul_add_three_add_epsSeq (r : ℕ) :
    (3 * r + 3 + epsSeq r) % 2 = 1 - regQ (r + 1) := by
  rcases Nat.even_or_odd' r with ⟨s, rfl | rfl⟩
  · rw [epsSeq_two_mul, regQ_two_mul_add_one]
    omega
  · rw [epsSeq_two_mul_add_one, show 2 * s + 1 + 1 = 2 * (s + 1) by ring, regQ_two_mul]
    have := regQ_lt_two (s + 1)
    omega

/-- Even-index OEIS A091960 recurrence `wSeq (2 * n) = wSeq (2 * n - 1) + wSeq n % 2` for
`n ≥ 1`. -/
theorem wSeq_two_mul {n : ℕ} (hn : 1 ≤ n) :
    wSeq (2 * n) = wSeq (2 * n - 1) + wSeq n % 2 := by
  rcases nat_cases_pos_mod_four hn with rfl | ⟨r, rfl | rfl | rfl | rfl⟩
  · rw [show 2 * 1 = 4 * 0 + 2 by rfl, wSeq_four_mul_add_two, wSeq_one]
  · rw [show 2 * (4 * r + 2) = 4 * (2 * r) + 4 by ring,
      show 4 * (2 * r) + 4 - 1 = 4 * (2 * r) + 3 by omega,
      wSeq_four_mul_add_four, wSeq_four_mul_add_three, wSeq_four_mul_add_two, epsSeq_two_mul]
    omega
  · rw [show 2 * (4 * r + 3) = 4 * (2 * r + 1) + 2 by ring,
      show 4 * (2 * r + 1) + 2 - 1 = 4 * (2 * r) + 5 by omega,
      wSeq_four_mul_add_two, wSeq_four_mul_add_five, wSeq_four_mul_add_three, epsSeq_two_mul]
    omega
  · have hq := regQ_lt_two (r + 1)
    have hmod := mod_two_three_mul_add_three_add_epsSeq r
    rw [show 2 * (4 * r + 4) = 4 * (2 * r + 1) + 4 by ring,
      show 4 * (2 * r + 1) + 4 - 1 = 4 * (2 * r + 1) + 3 by omega,
      wSeq_four_mul_add_four, wSeq_four_mul_add_three, wSeq_four_mul_add_four,
      epsSeq_two_mul_add_one]
    omega
  · have hq := regQ_lt_two (r + 1)
    have hmod := mod_two_three_mul_add_three_add_epsSeq r
    rw [show 2 * (4 * r + 5) = 4 * (2 * r + 2) + 2 by ring,
      show 4 * (2 * r + 2) + 2 - 1 = 4 * (2 * r + 1) + 5 by omega,
      wSeq_four_mul_add_two, wSeq_four_mul_add_five, wSeq_four_mul_add_five,
      epsSeq_two_mul_add_one]
    omega

/-- **Existence and uniqueness of OEIS A091960**: `wSeq` is the unique sequence `w : ℕ → ℕ`
normalized by `w 0 = 0` that satisfies `w 1 = 1`, `w (2 * n) = w (2 * n - 1) + w n % 2`, and
`w (2 * n + 1) = w (2 * n) + 1` for all `n ≥ 1`. -/
theorem existsUnique_a091960 :
    ∃! w : ℕ → ℕ, w 0 = 0 ∧ w 1 = 1 ∧
      (∀ n : ℕ, 1 ≤ n → w (2 * n) = w (2 * n - 1) + w n % 2) ∧
      (∀ n : ℕ, 1 ≤ n → w (2 * n + 1) = w (2 * n) + 1) := by
  refine ⟨wSeq, ⟨wSeq_zero, wSeq_one, fun _ hn ↦ wSeq_two_mul hn,
    fun _ hn ↦ wSeq_two_mul_add_one hn⟩, ?_⟩
  rintro w ⟨hw0, hw1, hweven, hwodd⟩
  funext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · exact hw0.trans wSeq_zero.symm
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm0)) with rfl | hm2
      · exact hw1.trans wSeq_one.symm
      · rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
        · have hn1 : 1 ≤ n := by omega
          rw [hweven n hn1, wSeq_two_mul hn1, ih (2 * n - 1) (by omega), ih n (by omega)]
        · have hn1 : 1 ≤ n := by omega
          rw [hwodd n hn1, wSeq_two_mul_add_one hn1, ih (2 * n) (by omega)]

end Papers.arxiv_2501_00784
