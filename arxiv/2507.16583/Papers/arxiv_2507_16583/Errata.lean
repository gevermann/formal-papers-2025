module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison Beemer, Jessalyn Bolkema, "SASH:
   Decoding Community Structure in Graphs", arXiv:2507.16583 (v1),
   https://arxiv.org/abs/2507.16583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16583.CodeParameters
public import Papers.arxiv_2507_16583.MinimumDiscrepancy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Compiled-Source Discrepancy Counterexamples and Sharp Repairs

This module formalizes compiling counterexamples and sharp repairs for the two mathematical
discrepancies identified in `arXiv:2507.16583v1` (`ISTC_FINAL.tex`)
under standard Lean axioms:

1. **Lemma 3.3 (`ISTC_FINAL.tex`, lines 520–525)**: for `m > 1`, the recurrence
   `B_m(n) = ∑_{k=0}^{n-m} \binom{n-1}{k} B_m(k)` (`n ≥ m`) is stated with initial values
   `B_m(0) = ⋯ = B_m(m-2) = 0` and `B_m(m-1) = 1`. Because the empty set `[0]` has one valid
   partition (the empty partition) and `[m-1]` has none for `m > 1`, the true base values are
   `B_m(0) = 1` and `B_m(1) = ⋯ = B_m(m-1) = 0`; the paper's initial values give `B_m(m) = 0 ≠ 1`.
2. **Theorem 3.11 (`ISTC_FINAL.tex`, lines 849–859)**: the exact minimum discrepancy formulas
   `δ(C_{2m,m}) = min{2(m-1)(1+γ), m^2}` and `δ(C_{3m,m}) = min{2(m-1)(1+γ), m^2, 2m-1+γ m}` omit
   the hypothesis `m ≥ 2`. At `m = 1` (which satisfies `1 ≤ m ≤ n`), both formulas evaluate to `0`,
   whereas `δ_{p,q}(C_{2,1}) = δ_{p,q}(C_{3,1}) = 1`.

## Main declarations

* `paperAssocBellNumber`, `paperAssocBellNumber_lt_sub_one`, `paperAssocBellNumber_sub_one`,
  `paperAssocBellNumber_eq_sum_choose`, `paperAssocBellNumber_self_eq_zero`,
  `lemma_3_3_initial_condition_counterexample`, `lemma_3_3_paper_recurrence_ne_self`,
  `not_lemma_3_3_paper_recurrence`, `lemma_3_3_sharp_repair`: counterexamples, universal
  refutation, and sharp repair for Lemma 3.3.
* `theorem_3_11_two_mul_counterexample`, `theorem_3_11_three_mul_counterexample`,
  `not_theorem_3_11_two_mul_unrestricted`, `not_theorem_3_11_three_mul_unrestricted`,
  `theorem_3_11_sharp_repair`: counterexamples at `m = 1`, universal refutations under all
  standing hypotheses, and sharp repair (`2 ≤ m`) for Theorem 3.11.
-/

public section

namespace Papers.arxiv_2507_16583

/-! ### Erratum 1: Lemma 3.3 initial conditions for `B_m(n)` (`m > 1`) -/

/-- The sequence `B_m^{\mathrm{paper}}(n)` defined by the recurrence of Lemma 3.3
(`ISTC_FINAL.tex`, lines 520–525) with the paper's stated initial conditions
`B_m(0) = ⋯ = B_m(m-2) = 0` and `B_m(m-1) = 1`. -/
noncomputable def paperAssocBellNumber (m n : ℕ) : ℕ :=
  n.strongRecOn fun k ih ↦
    if hm0 : m = 0 then 0
    else if hkm1 : k < m - 1 then 0
    else if hkeq : k = m - 1 then 1
    else ∑ j ∈ (Finset.range (k - m + 1)).attach,
      (k - 1).choose j.1 * ih j.1 (by have := Finset.mem_range.1 j.2; omega)

/-- For `n < m - 1`, `paperAssocBellNumber m n = 0`. -/
theorem paperAssocBellNumber_lt_sub_one {m n : ℕ} (hn : n < m - 1) :
    paperAssocBellNumber m n = 0 := by
  rw [paperAssocBellNumber, Nat.strongRecOn, WellFounded.fix_eq]
  dsimp only
  split_ifs
  all_goals rfl

/-- At `n = m - 1` (`2 ≤ m`), `paperAssocBellNumber m (m - 1) = 1`. -/
theorem paperAssocBellNumber_sub_one {m : ℕ} (hm : 2 ≤ m) :
    paperAssocBellNumber m (m - 1) = 1 := by
  rw [paperAssocBellNumber, Nat.strongRecOn, WellFounded.fix_eq]
  dsimp only
  split_ifs <;> omega

/-- For `2 ≤ m` and `m ≤ n`, `paperAssocBellNumber m n` satisfies the binomial recurrence of
Lemma 3.3. -/
theorem paperAssocBellNumber_eq_sum_choose {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    paperAssocBellNumber m n =
      ∑ k ∈ Finset.range (n - m + 1), (n - 1).choose k * paperAssocBellNumber m k := by
  rw [paperAssocBellNumber, Nat.strongRecOn, WellFounded.fix_eq]
  dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  exact Finset.sum_attach (Finset.range (n - m + 1))
    fun k ↦ (n - 1).choose k * paperAssocBellNumber m k

/-- For every `m ≥ 2`, the paper's initial conditions force `paperAssocBellNumber m m = 0`. -/
theorem paperAssocBellNumber_self_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    paperAssocBellNumber m m = 0 := by
  rw [paperAssocBellNumber_eq_sum_choose hm le_rfl, Nat.sub_self, zero_add,
    Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, one_mul]
  exact paperAssocBellNumber_lt_sub_one (by omega)

/-- **Counterexample to Lemma 3.3 initial conditions**: for `m = 2`, the true code sizes are
`|C_{1,2}| = 0` and `|C_{2,2}| = 1`, whereas the paper's initial conditions yield
`paperAssocBellNumber 2 1 = 1` and `paperAssocBellNumber 2 2 = 0`. -/
theorem lemma_3_3_initial_condition_counterexample :
    (communityCodeFinset 1 2).card = 0 ∧ paperAssocBellNumber 2 1 = 1 ∧
      (communityCodeFinset 2 2).card = 1 ∧ paperAssocBellNumber 2 2 = 0 := by
  have h1 : (communityCodeFinset 1 2).card = 0 := by
    rw [communityCodeFinset_card_eq_assocBellNumber (by decide),
      assocBellNumber_eq_zero_of_lt (by decide) (by decide)]
  have h2 : (communityCodeFinset 2 2).card = 1 := by
    rw [communityCodeFinset_card_eq_assocBellNumber (by decide),
      assocBellNumber_eq_sum_choose (by decide) (by decide)]
    simp
  exact ⟨h1, paperAssocBellNumber_sub_one (by decide),
    h2, paperAssocBellNumber_self_eq_zero (by decide)⟩

/-- For every `m ≥ 2`, `|C_{m,m}| = 1 ≠ 0 = paperAssocBellNumber m m`. -/
theorem lemma_3_3_paper_recurrence_ne_self {m : ℕ} (hm : 2 ≤ m) :
    (communityCodeFinset m m).card ≠ paperAssocBellNumber m m := by
  have hcard : (communityCodeFinset m m).card = 1 := by
    rw [communityCodeFinset_card_eq_assocBellNumber (by omega),
      assocBellNumber_eq_sum_choose (by omega) le_rfl, Nat.sub_self, zero_add,
      Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, one_mul,
      assocBellNumber_zero]
  rw [hcard, paperAssocBellNumber_self_eq_zero hm]
  exact one_ne_zero

/-- Universal refutation of Lemma 3.3 under its stated initial conditions: it is false that
`|C_{n,m}| = paperAssocBellNumber m n` holds for all `2 ≤ m ≤ n`. -/
theorem not_lemma_3_3_paper_recurrence :
    ¬ ∀ {m n : ℕ}, 2 ≤ m → m ≤ n → (communityCodeFinset n m).card = paperAssocBellNumber m n :=
  fun h ↦ lemma_3_3_paper_recurrence_ne_self le_rfl (h le_rfl le_rfl)

/-- **Sharp repair of Lemma 3.3**: with `B_m(0) = 1` and `B_m(1) = ⋯ = B_m(m-1) = 0`, the
binomial recurrence `B_m(n) = ∑_{k=0}^{n-m} \binom{n-1}{k} B_m(k)` holds for all `2 ≤ m ≤ n` and
equals `|C_{n,m}| = ∑_{k=1}^n S_m(n, k)`. -/
theorem lemma_3_3_sharp_repair {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (communityCodeFinset n m).card = assocBellNumber m n ∧
      (communityCodeFinset n m).card = ∑ k ∈ Finset.Icc 1 n, Nat.stirlingSecondAssoc m n k ∧
      assocBellNumber m 0 = 1 ∧
      (∀ k, 1 ≤ k → k < m → assocBellNumber m k = 0) ∧
      assocBellNumber m n =
        ∑ k ∈ Finset.range (n - m + 1), (n - 1).choose k * assocBellNumber m k :=
  ⟨communityCodeFinset_card_eq_assocBellNumber (by omega),
    communityCodeFinset_card_eq_sum_stirlingSecondAssoc (by omega) hmn,
    assocBellNumber_zero m,
    fun _ hk1 hkm ↦ assocBellNumber_eq_zero_of_lt hk1 hkm,
    assocBellNumber_eq_sum_choose (by omega) hmn⟩

/-! ### Erratum 2: Theorem 3.11 at `m = 1` (`n = 2m` and `n = 3m`) -/

private lemma bacMinDiscrepancy_communityCode_one_eq_one {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1) {n : ℕ} (hn : 2 ≤ n) :
    (communityCode n 1).bacMinDiscrepancy p q = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · have h0 : (0 : Fin (n.choose 2) → ZMod 2) ∈ communityCode n 1 := by
      rw [mem_communityCode_iff, ← graphUpperEquiv_bot n, Equiv.symm_apply_apply,
        isClusterGraph_iff_isP3Free]
      refine ⟨fun _ _ _ h ↦ False.elim h, fun v ↦ ?_⟩
      have hv : v ∈ ({w : Fin n | w = v ∨ (⊥ : SimpleGraph (Fin n)).Adj v w} : Finset (Fin n)) := by
        simp
      exact Finset.card_pos.2 ⟨v, hv⟩
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    have hv01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
    let c1 : Fin (n.choose 2) → ZMod 2 := graphUpperEquiv n (SimpleGraph.edge v0 v1)
    have hc1 : c1 ∈ communityCode n 1 := by
      rw [mem_communityCode_iff, Equiv.symm_apply_apply, isClusterGraph_iff_isP3Free]
      refine ⟨fun u v w huv hvw huw ↦ ?_, fun u ↦ Finset.card_pos.2 ⟨u, by simp⟩⟩
      rw [SimpleGraph.edge_adj] at huv hvw
      rcases huv.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hvw.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all
    have hnorm : hammingNorm c1 = 1 := by
      rw [hammingNorm_graphUpperEquiv]
      refine Finset.card_eq_one.2 ⟨s(v0, v1), ?_⟩
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.edge_adj,
          Finset.mem_singleton, Sym2.eq_iff]
        grind
    have hc10 : c1 ≠ 0 := by
      intro h
      rw [h, hammingNorm_zero] at hnorm
      omega
    have hdisc : InformationTheory.bacDiscrepancy p q 0 c1 = 1 := by
      rw [InformationTheory.bacDiscrepancy_zero_left, hnorm, Nat.cast_one]
    exact hdisc ▸ Set.bacMinDiscrepancy_le p q hc1 h0 hc10
  · have hge := bacMinDiscrepancy_communityCode_ge hp hpq hpq1 (n := n) (m := 1) le_rfl (by omega)
    simp only [Nat.cast_one] at hge
    have hγ := InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1
    have hmin :
        min ((1 : ℝ) ^ 2) ((1 + InformationTheory.bacDiscrepancyWeight p q) * (1 : ℝ)) = 1 := by
      rw [min_eq_left] <;> linarith
    exact hmin.symm.trans_le hge

/-- **Counterexample to Theorem 3.11 at `n = 2m`, `m = 1`**: for every BAC with `0 < p ≤ q` and
`p + q < 1`, `δ_{p,q}(C_{2,1}) = 1`, whereas the unguarded formula
`min {2(m - 1)(1 + γ_{p,q}), m^2}` evaluates to `0` at `m = 1`. -/
theorem theorem_3_11_two_mul_counterexample {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1) :
    (communityCode (2 * 1) 1).bacMinDiscrepancy p q = 1 ∧
      min (2 * ((1 : ℝ) - 1) * (1 + InformationTheory.bacDiscrepancyWeight p q))
        ((1 : ℝ) ^ 2) = 0 := by
  refine ⟨bacMinDiscrepancy_communityCode_one_eq_one hp hpq hpq1 (by decide), ?_⟩
  norm_num

/-- **Counterexample to Theorem 3.11 at `n = 3m`, `m = 1`**: for every BAC with `0 < p ≤ q` and
`p + q < 1`, `δ_{p,q}(C_{3,1}) = 1`, whereas the unguarded formula
`min {2(m - 1)(1 + γ_{p,q}), m^2, 2m - 1 + γ_{p,q} m}` evaluates to `0` at `m = 1`. -/
theorem theorem_3_11_three_mul_counterexample {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1) :
    (communityCode (3 * 1) 1).bacMinDiscrepancy p q = 1 ∧
      min (min (2 * ((1 : ℝ) - 1) * (1 + InformationTheory.bacDiscrepancyWeight p q))
        ((1 : ℝ) ^ 2))
        ((2 * (1 : ℝ) - 1) + InformationTheory.bacDiscrepancyWeight p q * (1 : ℝ)) = 0 := by
  refine ⟨bacMinDiscrepancy_communityCode_one_eq_one hp hpq hpq1 (by decide), ?_⟩
  have hγ := InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1
  norm_num
  linarith

/-- Universal refutation of Theorem 3.11 (`n = 2m`) without `2 ≤ m`, instantiated at
`p = 1/10, q = 3/10, m = 1`. -/
theorem not_theorem_3_11_two_mul_unrestricted :
    ¬ ∀ {p q : ℝ}, 0 < p → p ≤ q → p + q < 1 → ∀ {m : ℕ}, 1 ≤ m →
      (communityCode (2 * m) m).bacMinDiscrepancy p q =
        min (2 * ((m : ℝ) - 1) * (1 + InformationTheory.bacDiscrepancyWeight p q))
          ((m : ℝ) ^ 2) := by
  intro h
  have hce := theorem_3_11_two_mul_counterexample (p := 1 / 10) (q := 3 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  have heq := h (p := 1 / 10) (q := 3 / 10) (by norm_num) (by norm_num) (by norm_num)
    (m := 1) le_rfl
  simp only [Nat.cast_one] at heq
  linarith [hce.1, hce.2]

/-- Universal refutation of Theorem 3.11 (`n = 3m`) without `2 ≤ m`, instantiated at
`p = 1/10, q = 3/10, m = 1`. -/
theorem not_theorem_3_11_three_mul_unrestricted :
    ¬ ∀ {p q : ℝ}, 0 < p → p ≤ q → p + q < 1 → ∀ {m : ℕ}, 1 ≤ m →
      (communityCode (3 * m) m).bacMinDiscrepancy p q =
        min (min (2 * ((m : ℝ) - 1) * (1 + InformationTheory.bacDiscrepancyWeight p q))
          ((m : ℝ) ^ 2))
          ((2 * (m : ℝ) - 1) + InformationTheory.bacDiscrepancyWeight p q * (m : ℝ)) := by
  intro h
  have hce := theorem_3_11_three_mul_counterexample (p := 1 / 10) (q := 3 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  have heq := h (p := 1 / 10) (q := 3 / 10) (by norm_num) (by norm_num) (by norm_num)
    (m := 1) le_rfl
  simp only [Nat.cast_one] at heq
  linarith [hce.1, hce.2]

/-- **Sharp repair of Theorem 3.11**: under the additional hypothesis `2 ≤ m`, the exact formulas
for `δ_{p,q}(C_{2m,m})` and `δ_{p,q}(C_{3m,m})` hold for all BAC parameters `0 < p ≤ q` with
`p + q < 1`. -/
theorem theorem_3_11_sharp_repair {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1)
    {m : ℕ} (hm : 2 ≤ m) :
    (communityCode (2 * m) m).bacMinDiscrepancy p q =
      min (2 * ((m : ℝ) - 1) * (1 + InformationTheory.bacDiscrepancyWeight p q))
        ((m : ℝ) ^ 2) ∧
    (communityCode (3 * m) m).bacMinDiscrepancy p q =
      min (min (2 * ((m : ℝ) - 1) * (1 + InformationTheory.bacDiscrepancyWeight p q))
        ((m : ℝ) ^ 2))
        ((2 * (m : ℝ) - 1) + InformationTheory.bacDiscrepancyWeight p q * (m : ℝ)) :=
  ⟨bacMinDiscrepancy_communityCode_two_mul hp hpq hpq1 hm,
    bacMinDiscrepancy_communityCode_three_mul hp hpq hpq1 hm⟩

end Papers.arxiv_2507_16583
