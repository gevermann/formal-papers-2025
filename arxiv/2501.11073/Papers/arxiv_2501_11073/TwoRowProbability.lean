module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albin Jaldevik, Jan Snellman, "Poset
   probability in two-row partition posets", arXiv:2501.11073 (v5),
   https://arxiv.org/abs/2501.11073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.SkewDecomposition
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.Real
public import Papers.arxiv_2501_11073.Defs
public import Papers.arxiv_2501_11073.TwoRowLimits
public import TauCeti.Combinatorics.Young.HookLength.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Papers.arxiv_2501_11073.PartitionPosets
import Papers.arxiv_2501_11073.SmallPosets
import Papers.arxiv_2501_11073.TwoRowAitken
import Papers.arxiv_2501_11073.TwoRowBlocking
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Poset Probabilities and Asymptotic Limits for Two-Row Partition Posets

This module formalizes Sections 4.1, 4.4.1, and 4.4.2 of Albin Jaldevik and Jan Snellman, "Poset
probability in two-row partition posets" (`arXiv:2501.11073v5`), covering exact counts, poset
probabilities, concrete matrix and table spot-checks, and asymptotic limits:

* **Section 4.1** (`blocking_ideals.tex:1032-1120`, Catalan warmup, `eq-cat1`–`eq-cat3liminv`):
  `linExtBeforeCount_catalan_row1_lt_row0`, `posetProb_catalan_row1_lt_row0`,
  `catalan_sub_eq_prod`, `posetProb_catalan_row1_lt_row0_prod`,
  `posetProb_catalan_row0_lt_row1_prod`, `tendsto_posetProb_catalan_row1_lt_row0`, and
  `tendsto_posetProb_catalan_row0_lt_row1`.
* **Section 4.4.1** (`blocking_ideals.tex:1418-1607`, `thm-b-br`, `eq:lam2b1expansion`,
  `eq:lam2b1value-exceptional`, `eq:f3`, `eq:f4`, `tab-tworow-b1`):
  `linExtBeforeCount_twoRow_b1`, `posetProb_twoRow_b1`, `skewStandardCount_twoRow_b1_of_le`,
  `posetProb_twoRow_b1_of_le`, `skewStandardCount_twoRow_b1_of_lt`, `posetProb_twoRow_b1_of_lt`,
  `tendsto_posetProb_twoRow_b1_boundedDiff`, `tendsto_posetProb_twoRow_b1_atTop`,
  `example_tab_tworow_b1_entries`, and `example_tab_tworow_b1_limits`.
* **Section 4.4.2** (`blocking_ideals.tex:1684-1873`, `thm-tworows-prob`, `eq:fexp-ag-bg`,
  `eq:fexp-prob`, `tab:limprobsmall`): `posetProb_twoRow_eq_blocking_div`,
  `posetProb_twoRow_eq_blocking_sum`, `twoRowProbLimit`, `tendsto_posetProb_twoRow_general`,
  `example_thm_tworows_prob_table`, and `example_thm_tworows_prob_matrices`.

All declarations live inside `namespace Papers.arxiv_2501_11073` under standard Lean axioms.
-/

namespace Papers.arxiv_2501_11073

open scoped Nat Topology

public section

/-! ### Private analytic and combinatorial helpers -/

private lemma oneRowDiagram_zero_eq_bot : oneRowDiagram 0 = ⊥ := by
  ext ⟨i, j⟩
  simp

private lemma catalan_pos' (n : ℕ) : 0 < catalan n := by
  rw [← standardCount_twoRow_diag n, ← linExtCount_cellPoset]
  exact linExtCount_pos _

private lemma standardCount_pos (lam : YoungDiagram) : 0 < TauCeti.standardCount lam := by
  rw [← linExtCount_cellPoset]
  exact linExtCount_pos _

private lemma tendsto_linear_ratio_atTop (a b c d : ℝ) (ha : a ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ (b * (n : ℝ) + c) / (a * (n : ℝ) + d))
      Filter.atTop (𝓝 (b / a)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hnum : Filter.Tendsto (fun n : ℕ ↦ b + c * (n : ℝ)⁻¹) Filter.atTop (𝓝 (b + c * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hden : Filter.Tendsto (fun n : ℕ ↦ a + d * (n : ℝ)⁻¹) Filter.atTop (𝓝 (a + d * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  simp only [mul_zero, add_zero] at hnum hden
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ (b + c * (n : ℝ)⁻¹) / (a + d * (n : ℝ)⁻¹))
      Filter.atTop (𝓝 (b / a)) := hnum.div hden ha
  refine hdiv.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun n hn ↦ ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma tendsto_sub_boundedDiffFilter (t r : ℕ) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ (p.1 - t, p.2 - t))
      (boundedDiffFilter r) (boundedDiffFilter r) := by
  rw [tendsto_boundedDiffFilter_iff]
  intro s hs
  obtain ⟨N, hN⟩ := (mem_boundedDiffFilter_iff r).mp hs
  exact ⟨N + t, fun lam₁ lam₂ h2 hle hbd ↦
    hN (lam₁ - t) (lam₂ - t) (by omega) (by omega) (by omega)⟩

/-! ### Section 4.1: Warmup: Catalan poset, `α` and `β` touching -/

/-- Section 4.1 (`eq-cat1`–`eq-cat2`, `blocking_ideals.tex:1056-1072`): for `1 ≤ b` and
`b + 1 ≤ n`, in the Catalan poset `P_{(n, n)}`, the number of linear extensions placing
`(1, b - 1)` before `(0, b)` is `C_b * C_{n - b}`. -/
theorem linExtBeforeCount_catalan_row1_lt_row0 {n b : ℕ} (hb : 1 ≤ b) (hbn : b + 1 ≤ n)
    {α β : CellPoset (twoRowDiagram n n le_rfl)}
    (hα : α.1 = (1, b - 1)) (hβ : β.1 = (0, b)) :
    linExtBeforeCount (CellPoset (twoRowDiagram n n le_rfl)) α β = catalan b * catalan (n - b) := by
  have hβ' : β.1 = (0, (b + 1) - 1) := by simpa using hβ
  have hred := linExtBeforeCount_twoRow_row1_reduced (lam₁ := n) (lam₂ := n)
    (a := b) (b := b + 1) le_rfl hb (Nat.lt_succ_self b) hbn (by omega) hα hβ'
  have hatt : (Finset.Ico b (b + 1)).attach =
      {⟨b, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self b⟩⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    rw [Finset.mem_Ico] at hx
    omega
  rw [hred, hatt, Finset.sum_singleton]
  dsimp only
  rw [Nat.sub_self, oneRowDiagram_zero_eq_bot, YoungDiagram.skewStandardCount_bot,
    standardCount_twoRow_pred b hb, standardCount_twoRow_diag (n - b)]

/-- Section 4.1 (`eq-cat2`, `blocking_ideals.tex:1071`): for `1 ≤ b` and `b + 1 ≤ n`,
`Pr(P_{(n, n)}; (1, b - 1) < (0, b)) = C_b * C_{n - b} / C_n`. -/
theorem posetProb_catalan_row1_lt_row0 {n b : ℕ} (hb : 1 ≤ b) (hbn : b + 1 ≤ n)
    {α β : CellPoset (twoRowDiagram n n le_rfl)}
    (hα : α.1 = (1, b - 1)) (hβ : β.1 = (0, b)) :
    posetProb (CellPoset (twoRowDiagram n n le_rfl)) α β =
      (catalan b : ℝ) * (catalan (n - b) : ℝ) / (catalan n : ℝ) := by
  rw [posetProb_def, linExtBeforeCount_catalan_row1_lt_row0 hb hbn hα hβ,
    linExtCount_cellPoset, standardCount_twoRow_diag]
  push_cast
  rfl

private lemma catalan_sub_div_catalan_eq_prod {n b : ℕ} (hb : b ≤ n) :
    (catalan (n - b) : ℝ) / (catalan n : ℝ) =
      (2 : ℝ) ^ (-(b : ℤ)) *
        ∏ k ∈ Finset.range b, ((n : ℝ) - (k : ℝ) + 1) / (2 * ((n : ℝ) - (k : ℝ)) - 1) := by
  induction b with
  | zero =>
    have hcat : (catalan n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos' n).ne'
    simp [div_self hcat]
  | succ b ih =>
    let m : ℕ := n - (b + 1)
    have hmb : n - b = m + 1 := by omega
    have hrec := congrArg (Nat.cast (R := ℝ)) (Nat.add_two_mul_catalan_succ m)
    push_cast at hrec
    have hmR : (m : ℝ) = (n : ℝ) - (b : ℝ) - 1 := by
      have hcast := congrArg (Nat.cast (R := ℝ)) (show m + (b + 1) = n by omega)
      push_cast at hcast; linarith
    have hden1 : 2 * ((n : ℝ) - (b : ℝ)) - 1 ≠ 0 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
    have hcat_succ : (catalan (n - b) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (catalan_pos' (n - b)).ne'
    have hcat_m1 : (catalan (m + 1) : ℝ) ≠ 0 := by rwa [← hmb]
    have hstep : (catalan (n - (b + 1)) : ℝ) / (catalan (n - b) : ℝ) =
        (2 : ℝ) ^ (-1 : ℤ) * (((n : ℝ) - (b : ℝ) + 1) / (2 * ((n : ℝ) - (b : ℝ)) - 1)) := by
      change (catalan m : ℝ) / (catalan (n - b) : ℝ) = _
      rw [hmb, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, div_mul_div_comm, one_mul,
        div_eq_div_iff hcat_m1 (mul_ne_zero (by norm_num) hden1)]
      rw [show (n : ℝ) - (b : ℝ) + 1 = (m : ℝ) + 2 by linarith,
        show 2 * ((n : ℝ) - (b : ℝ)) - 1 = 2 * (m : ℝ) + 1 by linarith]
      linarith
    have hdiv_eq : (catalan (n - (b + 1)) : ℝ) / (catalan n : ℝ) =
        ((catalan (n - (b + 1)) : ℝ) / (catalan (n - b) : ℝ)) *
          ((catalan (n - b) : ℝ) / (catalan n : ℝ)) := by field_simp
    have hzpow : (2 : ℝ) ^ (-((b : ℤ) + 1)) = (2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ (-(b : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    rw [hdiv_eq, hstep, ih (Nat.le_of_succ_le hb), Finset.prod_range_succ, Nat.cast_add,
      Nat.cast_one, hzpow]
    ring

/-- Section 4.1 (`eq-cat2b`, `blocking_ideals.tex:1082`): for `b ≤ n`,
`C_{n - b} = 2 ^ (-b) * (∏ k < b, (n - k + 1) / (2 * (n - k) - 1)) * C_n`. -/
theorem catalan_sub_eq_prod {n b : ℕ} (hb : b ≤ n) :
    (catalan (n - b) : ℝ) =
      (2 : ℝ) ^ (-(b : ℤ)) *
        (∏ k ∈ Finset.range b, ((n : ℝ) - (k : ℝ) + 1) / (2 * ((n : ℝ) - (k : ℝ)) - 1)) *
        (catalan n : ℝ) := by
  have hcat : (catalan n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos' n).ne'
  exact (div_eq_iff hcat).mp (catalan_sub_div_catalan_eq_prod hb)

/-- Section 4.1 (`eq-cat3`, `blocking_ideals.tex:1087-1088`): for `1 ≤ b` and `b + 1 ≤ n`,
`Pr(P_{(n, n)}; (1, b - 1) < (0, b)) =
  C_b * 2 ^ (-b) * ∏ k < b, (n - k + 1) / (2 * (n - k) - 1)`. -/
theorem posetProb_catalan_row1_lt_row0_prod {n b : ℕ} (hb : 1 ≤ b) (hbn : b + 1 ≤ n)
    {α β : CellPoset (twoRowDiagram n n le_rfl)}
    (hα : α.1 = (1, b - 1)) (hβ : β.1 = (0, b)) :
    posetProb (CellPoset (twoRowDiagram n n le_rfl)) α β =
      (catalan b : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) *
        ∏ k ∈ Finset.range b, ((n : ℝ) - (k : ℝ) + 1) / (2 * ((n : ℝ) - (k : ℝ)) - 1) := by
  rw [posetProb_catalan_row1_lt_row0 hb hbn hα hβ, mul_div_assoc,
    catalan_sub_div_catalan_eq_prod (by omega)]
  ring

/-- Section 4.1 (`eq-cat3inv`, `blocking_ideals.tex:1091-1095`): for `1 ≤ b` and `b + 1 ≤ n`,
`Pr(P_{(n, n)}; (0, b) < (1, b - 1)) =
  1 - C_b * 2 ^ (-b) * ∏ k < b, (n - k + 1) / (2 * (n - k) - 1)`. -/
theorem posetProb_catalan_row0_lt_row1_prod {n b : ℕ} (hb : 1 ≤ b) (hbn : b + 1 ≤ n)
    {α β : CellPoset (twoRowDiagram n n le_rfl)}
    (hα : α.1 = (0, b)) (hβ : β.1 = (1, b - 1)) :
    posetProb (CellPoset (twoRowDiagram n n le_rfl)) α β =
      1 - (catalan b : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) *
        ∏ k ∈ Finset.range b, ((n : ℝ) - (k : ℝ) + 1) / (2 * ((n : ℝ) - (k : ℝ)) - 1) := by
  have hinc : Incomparable α β := by
    rw [incomparable_iff]
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · have h2 : α.1.2 ≤ β.1.2 := hle.2
      rw [hα, hβ] at h2
      omega
    · have h1 : β.1.1 ≤ α.1.1 := hle.1
      rw [hα, hβ] at h1
      omega
  have hsum := posetProb_add_symm hinc
  rw [posetProb_catalan_row1_lt_row0_prod hb hbn hβ hα] at hsum
  linarith

/-- Section 4.1 (`eq-cat3lim`, `blocking_ideals.tex:1098-1108`): for fixed `b ≥ 1`, as `n → ∞`,
`Pr(P_{(n, n)}; (1, b - 1) < (0, b)) → 4 ^ (-b) * C_b`. -/
theorem tendsto_posetProb_catalan_row1_lt_row0 (b : ℕ) (hb : 1 ≤ b) :
    Filter.Tendsto
      (fun n : ℕ ↦
        if h : b + 1 ≤ n then
          posetProb (CellPoset (twoRowDiagram n n le_rfl))
            ⟨(1, b - 1), (mem_twoRowDiagram n n le_rfl (1, b - 1)).mpr (Or.inr ⟨rfl, by omega⟩)⟩
            ⟨(0, b), (mem_twoRowDiagram n n le_rfl (0, b)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
        else 0)
      Filter.atTop (𝓝 ((4 : ℝ) ^ (-(b : ℤ)) * (catalan b : ℝ))) := by
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦
        (catalan b : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) *
          ∏ k ∈ Finset.range b, ((n : ℝ) - (k : ℝ) + 1) / (2 * ((n : ℝ) - (k : ℝ)) - 1))
      Filter.atTop
      (𝓝 ((catalan b : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) * ∏ _k ∈ Finset.range b, (1 / 2 : ℝ))) := by
    refine tendsto_const_nhds.mul (tendsto_finsetProd (Finset.range b) fun k _ ↦ ?_)
    rw [show (fun n : ℕ ↦ ((n : ℝ) - (k : ℝ) + 1) / (2 * ((n : ℝ) - (k : ℝ)) - 1)) =
        fun n : ℕ ↦ (1 * (n : ℝ) + (1 - (k : ℝ))) / (2 * (n : ℝ) + (-(2 * (k : ℝ) + 1))) by
      ext n; ring]
    exact tendsto_linear_ratio_atTop 2 1 (1 - (k : ℝ)) (-(2 * (k : ℝ) + 1)) (by norm_num)
  have hpow : (2 : ℝ) ^ (-(b : ℤ)) * (2 : ℝ) ^ (-(b : ℤ)) = (4 : ℝ) ^ (-(b : ℤ)) := by
    rw [← mul_zpow]; norm_num
  have hlim : (catalan b : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) * ∏ _k ∈ Finset.range b, (1 / 2 : ℝ) =
      (4 : ℝ) ^ (-(b : ℤ)) * (catalan b : ℝ) := by
    rw [Finset.prod_const, Finset.card_range, one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    calc
      (catalan b : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) * (2 : ℝ) ^ (-(b : ℤ))
        = ((2 : ℝ) ^ (-(b : ℤ)) * (2 : ℝ) ^ (-(b : ℤ))) * (catalan b : ℝ) := by ring
      _ = (4 : ℝ) ^ (-(b : ℤ)) * (catalan b : ℝ) := by rw [hpow]
  rw [hlim] at hprod
  refine hprod.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨b + 1, fun n hn ↦ ?_⟩
  split_ifs with h'
  · exact (posetProb_catalan_row1_lt_row0_prod hb hn rfl rfl).symm
  · exact absurd hn h'

/-- Section 4.1 (`eq-cat3liminv`, `blocking_ideals.tex:1110-1113`): for fixed `b ≥ 1`, as
`n → ∞`, `Pr(P_{(n, n)}; (0, b) < (1, b - 1)) → 1 - 4 ^ (-b) * C_b`. -/
theorem tendsto_posetProb_catalan_row0_lt_row1 (b : ℕ) (hb : 1 ≤ b) :
    Filter.Tendsto
      (fun n : ℕ ↦
        if h : b + 1 ≤ n then
          posetProb (CellPoset (twoRowDiagram n n le_rfl))
            ⟨(0, b), (mem_twoRowDiagram n n le_rfl (0, b)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
            ⟨(1, b - 1), (mem_twoRowDiagram n n le_rfl (1, b - 1)).mpr (Or.inr ⟨rfl, by omega⟩)⟩
        else 0)
      Filter.atTop (𝓝 (1 - (4 : ℝ) ^ (-(b : ℤ)) * (catalan b : ℝ))) := by
  refine (tendsto_const_nhds.sub (tendsto_posetProb_catalan_row1_lt_row0 b hb)).congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨b + 1, fun n hn ↦ ?_⟩
  split_ifs with h'
  · rw [posetProb_catalan_row1_lt_row0_prod hb hn rfl rfl,
      posetProb_catalan_row0_lt_row1_prod hb hn rfl rfl]
  · exact absurd hn h'

/-! ### Section 4.4.1: Row 1 precedes row 2 with `b = 1` (`thm-b-br`, `tab-tworow-b1`) -/

/-- Section 4.4.1 (`thm-b-br`, `eq:lam2b1expansion`, `blocking_ideals.tex:1434`): for
`2 ≤ a ≤ λ₁` and `1 ≤ λ₂ ≤ λ₁`, `e(P_λ; (0, a - 1) < (1, 0)) = f^{λ / (a)}`. -/
theorem linExtBeforeCount_twoRow_b1 {lam₁ lam₂ a : ℕ} (h : lam₂ ≤ lam₁) (ha : 2 ≤ a)
    (ha1 : a ≤ lam₁) (h2 : 1 ≤ lam₂) {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)}
    (hα : α.1 = (0, a - 1)) (hβ : β.1 = (1, 0)) :
    linExtBeforeCount (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β =
      (oneRowDiagram a).skewStandardCount (twoRowDiagram lam₁ lam₂ h) := by
  have hβ' : β.1 = (1, 1 - 1) := hβ
  have hred := linExtBeforeCount_twoRow_row0_reduced h (le_rfl : 1 ≤ 1) (by omega) ha1 h2 hα hβ'
  have hemp : (Finset.Ico 1 1).attach = ∅ := by decide
  rw [hred, hemp, Finset.sum_empty, add_zero]

/-- Section 4.4.1 (`thm-b-br`, `eq:lam2b1expansion`, `blocking_ideals.tex:1435`): for
`2 ≤ a ≤ λ₁` and `1 ≤ λ₂ ≤ λ₁`, `Pr(P_λ; (0, a - 1) < (1, 0)) = f^{λ / (a)} / f^λ`. -/
theorem posetProb_twoRow_b1 {lam₁ lam₂ a : ℕ} (h : lam₂ ≤ lam₁) (ha : 2 ≤ a)
    (ha1 : a ≤ lam₁) (h2 : 1 ≤ lam₂) {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)}
    (hα : α.1 = (0, a - 1)) (hβ : β.1 = (1, 0)) :
    posetProb (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β =
      ((oneRowDiagram a).skewStandardCount (twoRowDiagram lam₁ lam₂ h) : ℝ) /
        (TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) : ℝ) := by
  rw [posetProb_def, linExtBeforeCount_twoRow_b1 h ha ha1 h2 hα hβ, linExtCount_cellPoset]

/-- Section 4.4.1 (`thm-b-br`, `eq:lam2b1value-exceptional`, `blocking_ideals.tex:1442`): in the
special case `λ₂ ≤ a ≤ λ₁`, `f^{λ / (a)} = (λ₁ + λ₂ - a)! / ((λ₁ - a)! * λ₂!)`. -/
theorem skewStandardCount_twoRow_b1_of_le {K : Type*} [Field K] [CharZero K]
    {lam₁ lam₂ a : ℕ} (h : lam₂ ≤ lam₁) (hle : lam₂ ≤ a) (ha1 : a ≤ lam₁) :
    ((oneRowDiagram a).skewStandardCount (twoRowDiagram lam₁ lam₂ h) : K) =
      ((lam₁ + lam₂ - a)! : K) / (((lam₁ - a)! : K) * (lam₂ ! : K)) :=
  skewStandardCount_twoRow_oneRow_of_ge_cast h hle ha1

/-- Section 4.4.1 (`thm-b-br`, `eq:lam2b1value-exceptional`, `blocking_ideals.tex:1443`): when
`1 ≤ λ₂ ≤ a ≤ λ₁`, `Pr(P_λ; (0, a - 1) < (1, 0)) = ((λ₁ + λ₂ - a)! * (λ₁ + 1)!) /
  ((λ₁ - a)! * (λ₁ + λ₂)! * (1 + λ₁ - λ₂))`. -/
theorem posetProb_twoRow_b1_of_le {lam₁ lam₂ a : ℕ} (h : lam₂ ≤ lam₁) (ha : 2 ≤ a)
    (h2 : 1 ≤ lam₂) (hle : lam₂ ≤ a) (ha1 : a ≤ lam₁)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)}
    (hα : α.1 = (0, a - 1)) (hβ : β.1 = (1, 0)) :
    posetProb (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β =
      (((lam₁ + lam₂ - a)! : ℝ) * ((lam₁ + 1)! : ℝ)) /
        (((lam₁ - a)! : ℝ) * ((lam₁ + lam₂)! : ℝ) * (1 + (lam₁ : ℝ) - (lam₂ : ℝ))) := by
  rw [posetProb_twoRow_b1 h ha ha1 h2 hα hβ,
    skewStandardCount_div_standardCount_twoRow_of_ge (K := ℝ) h hle ha1]

/-- Section 4.4.1 (`thm-b-br`, `eq:f3`, `blocking_ideals.tex:1449-1450`): in the generic case
`a < λ₂ ≤ λ₁`, `f^{λ / (a)} = -(1 / ((λ₂ - a - 1)! * (λ₁ + 1)!) - 1 / ((λ₁ - a)! * λ₂!)) *
  (λ₁ + λ₂ - a)!`. -/
theorem skewStandardCount_twoRow_b1_of_lt {K : Type*} [Field K] [CharZero K]
    {lam₁ lam₂ a : ℕ} (h : lam₂ ≤ lam₁) (hlt : a < lam₂) :
    ((oneRowDiagram a).skewStandardCount (twoRowDiagram lam₁ lam₂ h) : K) =
      -(1 / (((lam₂ - a - 1)! : K) * ((lam₁ + 1)! : K)) -
        1 / (((lam₁ - a)! : K) * (lam₂ ! : K))) * ((lam₁ + lam₂ - a)! : K) := by
  rw [skewStandardCount_twoRow_oneRow_of_lt (K := K) h hlt]
  ring

/-- Section 4.4.1 (`thm-b-br`, `eq:f3`, `blocking_ideals.tex:1451-1452`): when `2 ≤ a < λ₂ ≤ λ₁`,
`Pr(P_λ; (0, a - 1) < (1, 0)) = twoRowSkewRatioFormula λ₁ λ₂ a`. -/
theorem posetProb_twoRow_b1_of_lt {lam₁ lam₂ a : ℕ} (h : lam₂ ≤ lam₁) (ha : 2 ≤ a)
    (hlt : a < lam₂) {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)}
    (hα : α.1 = (0, a - 1)) (hβ : β.1 = (1, 0)) :
    posetProb (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β =
      twoRowSkewRatioFormula lam₁ lam₂ a := by
  rw [posetProb_twoRow_b1 h ha (by omega) (by omega) hα hβ,
    skewStandardCount_div_standardCount_twoRow_of_lt h hlt]

/-- Section 4.4.1 (`eq:f4`, `blocking_ideals.tex:1579-1587`): for `a ≥ 2` and `r : ℕ`, along
`boundedDiffFilter r`, `Pr(P_λ; (0, a - 1) < (1, 0)) → (a + 1) / 2 ^ a`. -/
theorem tendsto_posetProb_twoRow_b1_boundedDiff (a r : ℕ) (ha : 2 ≤ a) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        if h : p.2 ≤ p.1 ∧ a ≤ p.1 ∧ 1 ≤ p.2 then
          posetProb (CellPoset (twoRowDiagram p.1 p.2 h.1))
            ⟨(0, a - 1), (mem_twoRowDiagram p.1 p.2 h.1 (0, a - 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
            ⟨(1, 0), (mem_twoRowDiagram p.1 p.2 h.1 (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩
        else 0)
      (boundedDiffFilter r)
      (𝓝 (((a : ℝ) + 1) / (2 : ℝ) ^ a)) := by
  refine (tendsto_skewStandardCount_div_standardCount_twoRow a r).congr' ?_
  rw [Filter.EventuallyEq, eventually_boundedDiffFilter_iff]
  refine ⟨a + 1, fun lam₁ lam₂ h2 hle _ ↦ ?_⟩
  split_ifs with h₁ h₂
  · exact (posetProb_twoRow_b1 hle ha (by omega) (by omega) rfl rfl).symm
  · exact (h₂ ⟨hle, by omega, by omega⟩).elim
  · exact (h₁ ⟨hle, by omega⟩).elim
  · rfl

/-- Section 4.4.1 (`blocking_ideals.tex:1589-1590`): for fixed `λ₂ ≥ 1` and `a ≥ 2`,
`Pr(P_{(λ₁, λ₂)}; (0, a - 1) < (1, 0)) → 1` as `λ₁ → ∞`. -/
theorem tendsto_posetProb_twoRow_b1_atTop (lam₂ a : ℕ) (h2 : 1 ≤ lam₂) (ha : 2 ≤ a) :
    Filter.Tendsto
      (fun lam₁ : ℕ ↦
        if h : lam₂ ≤ lam₁ ∧ a ≤ lam₁ then
          posetProb (CellPoset (twoRowDiagram lam₁ lam₂ h.1))
            ⟨(0, a - 1), (mem_twoRowDiagram lam₁ lam₂ h.1 (0, a - 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
            ⟨(1, 0), (mem_twoRowDiagram lam₁ lam₂ h.1 (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩
        else 0)
      Filter.atTop (𝓝 1) := by
  by_cases hcmp : lam₂ ≤ a
  · refine (tendsto_twoRowSkewRatio_atTop_of_le lam₂ a).congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨max lam₂ a + 1, fun lam₁ hlam ↦ ?_⟩
    split_ifs with h'
    · rw [posetProb_twoRow_b1_of_le h'.1 ha h2 hcmp h'.2 rfl rfl]
      have hleR : (lam₂ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr h'.1
      have hdiff_ne : (1 + (lam₁ : ℝ) - (lam₂ : ℝ)) ≠ 0 := by linarith
      have hdiff_ne' : ((lam₁ : ℝ) - (lam₂ : ℝ) + 1) ≠ 0 := by linarith
      have hf1 : ((lam₁ + lam₂)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((lam₁ - a)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
      ring
    · exact absurd ⟨by omega, by omega⟩ h'
  · have hlt : a < lam₂ := Nat.lt_of_not_ge hcmp
    refine (tendsto_twoRowSkewRatioFormula_atTop_of_lt lam₂ a hlt).congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨lam₂, fun lam₁ hlam ↦ ?_⟩
    split_ifs with h'
    · exact (posetProb_twoRow_b1_of_lt h'.1 ha hlt rfl rfl).symm
    · exact absurd ⟨hlam, by omega⟩ h'

/-- Section 4.4.1 (`example-a2`, `blocking_ideals.tex:1471-1485`): concrete entries of
`c(λ₁, λ₂) = Pr(P_{(λ₁, λ₂)}; (0, 1) < (1, 0))` for `(2, 1)`, `(2, 2)`, `(3, 2)`, `(3, 3)`, and
`(4, 2)` (`a = 2, b = 1`; the compiled matrix starts `λ₁, λ₂` at `a = 2`, so its entries `(1, 1)`,
`(2, 1)`, `(2, 2)`, `(3, 1)` correspond to `(2, 2) = 1/2`, `(3, 2) = 3/5`, `(3, 3) = 3/5`, and
`(4, 2) = 2/3`). -/
theorem example_tab_tworow_b1_entries :
    posetProb (CellPoset (twoRowDiagram 2 1 (by omega)))
        ⟨(0, 1), (mem_twoRowDiagram 2 1 (by omega) (0, 1)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 2 1 (by omega) (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ = 1 / 2 ∧
      posetProb (CellPoset (twoRowDiagram 2 2 le_rfl))
        ⟨(0, 1), (mem_twoRowDiagram 2 2 le_rfl (0, 1)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 2 2 le_rfl (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ = 1 / 2 ∧
      posetProb (CellPoset (twoRowDiagram 3 2 (by omega)))
        ⟨(0, 1), (mem_twoRowDiagram 3 2 (by omega) (0, 1)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 3 2 (by omega) (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ = 3 / 5 ∧
      posetProb (CellPoset (twoRowDiagram 3 3 le_rfl))
        ⟨(0, 1), (mem_twoRowDiagram 3 3 le_rfl (0, 1)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 3 3 le_rfl (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ = 3 / 5 ∧
      posetProb (CellPoset (twoRowDiagram 4 2 (by omega)))
        ⟨(0, 1), (mem_twoRowDiagram 4 2 (by omega) (0, 1)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 4 2 (by omega) (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ =
          2 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [posetProb_twoRow_b1_of_le (lam₁ := 2) (lam₂ := 1) (a := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_b1_of_le (lam₁ := 2) (lam₂ := 2) (a := 2)
      le_rfl (by omega) (by omega) (by omega) (by omega) rfl rfl]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_b1_of_le (lam₁ := 3) (lam₂ := 2) (a := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_b1_of_lt (lam₁ := 3) (lam₂ := 3) (a := 2)
      le_rfl (by omega) (by omega) rfl rfl, twoRowSkewRatioFormula_def]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_b1_of_le (lam₁ := 4) (lam₂ := 2) (a := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl]
    norm_num [Nat.factorial]

/-- Section 4.4.1 (`tab-tworow-b1`, `blocking_ideals.tex:1600-1607`): verification of the
tabulated limit probabilities `(a + 1) / 2 ^ a` for `a = 2, ..., 10`. -/
theorem example_tab_tworow_b1_limits :
    ((2 : ℝ) + 1) / (2 : ℝ) ^ (2 : ℕ) = 3 / 4 ∧
      ((3 : ℝ) + 1) / (2 : ℝ) ^ (3 : ℕ) = 1 / 2 ∧
      ((4 : ℝ) + 1) / (2 : ℝ) ^ (4 : ℕ) = 5 / 16 ∧
      ((5 : ℝ) + 1) / (2 : ℝ) ^ (5 : ℕ) = 3 / 16 ∧
      ((6 : ℝ) + 1) / (2 : ℝ) ^ (6 : ℕ) = 7 / 64 ∧
      ((7 : ℝ) + 1) / (2 : ℝ) ^ (7 : ℕ) = 1 / 16 ∧
      ((8 : ℝ) + 1) / (2 : ℝ) ^ (8 : ℕ) = 9 / 256 ∧
      ((9 : ℝ) + 1) / (2 : ℝ) ^ (9 : ℕ) = 5 / 256 ∧
      ((10 : ℝ) + 1) / (2 : ℝ) ^ (10 : ℕ) = 11 / 1024 := by
  norm_num

/-! ### Section 4.4.2: General case (`thm-tworows-prob`, matrices, and limit tables) -/

/-- Section 4.4.2 (`thm-tworows-prob`, `eq:fexp-ag-bg` first display,
`blocking_ideals.tex:1690-1691`): single-fraction blocking expansion of
`Pr(P_{(λ₁, λ₂)}; (0, a - 1) < (1, b - 1))` for `1 ≤ b < a ≤ λ₁` and `b ≤ λ₂ ≤ λ₁`. -/
theorem posetProb_twoRow_eq_blocking_div {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁)
    (hb : 1 ≤ b) (hba : b < a) (ha1 : a ≤ lam₁) (hb2 : b ≤ lam₂)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)}
    (hα : α.1 = (0, a - 1)) (hβ : β.1 = (1, b - 1)) :
    posetProb (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β =
      (((oneRowDiagram a).skewStandardCount (twoRowDiagram lam₁ lam₂ h) : ℝ) +
        ∑ t ∈ (Finset.Ico 1 b).attach,
          (TauCeti.standardCount
              (twoRowDiagram (a - 1) t.1 (by have := (Finset.mem_Ico.mp t.2).2; omega)) : ℝ) *
            ((oneRowDiagram (a - t.1)).skewStandardCount
              (twoRowDiagram (lam₁ - t.1) (lam₂ - t.1) (by omega)) : ℝ)) /
        (TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) : ℝ) := by
  rw [posetProb_def, linExtBeforeCount_twoRow_row0_reduced h hb hba ha1 hb2 hα hβ,
    linExtCount_cellPoset]
  push_cast
  rfl

/-- Section 4.4.2 (`thm-tworows-prob`, `eq:fexp-ag-bg` second display,
`blocking_ideals.tex:1692-1693`): factored blocking expansion of
`Pr(P_{(λ₁, λ₂)}; (0, a - 1) < (1, b - 1))` for `1 ≤ b < a ≤ λ₁` and `b ≤ λ₂ ≤ λ₁`. -/
theorem posetProb_twoRow_eq_blocking_sum {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁)
    (hb : 1 ≤ b) (hba : b < a) (ha1 : a ≤ lam₁) (hb2 : b ≤ lam₂)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)}
    (hα : α.1 = (0, a - 1)) (hβ : β.1 = (1, b - 1)) :
    posetProb (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β =
      ((oneRowDiagram a).skewStandardCount (twoRowDiagram lam₁ lam₂ h) : ℝ) /
          (TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) : ℝ) +
        ∑ t ∈ (Finset.Ico 1 b).attach,
          (TauCeti.standardCount
              (twoRowDiagram (a - 1) t.1 (by have := (Finset.mem_Ico.mp t.2).2; omega)) : ℝ) *
            (((oneRowDiagram (a - t.1)).skewStandardCount
                (twoRowDiagram (lam₁ - t.1) (lam₂ - t.1) (by omega)) : ℝ) /
              (TauCeti.standardCount
                (twoRowDiagram (lam₁ - t.1) (lam₂ - t.1) (by omega)) : ℝ)) *
            ((TauCeti.standardCount
                (twoRowDiagram (lam₁ - t.1) (lam₂ - t.1) (by omega)) : ℝ) /
              (TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) : ℝ)) := by
  rw [posetProb_def, linExtBeforeCount_twoRow_row0_reduced h hb hba ha1 hb2 hα hβ,
    linExtCount_cellPoset, Nat.cast_add, add_div, Nat.cast_sum, Finset.sum_div]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
  have hsub_ne :
      (TauCeti.standardCount (twoRowDiagram (lam₁ - t.1) (lam₂ - t.1) (by omega)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (standardCount_pos _).ne'
  rw [Nat.cast_mul]
  field_simp

/-- Section 4.4.2 (`thm-tworows-prob`, `eq:fexp-prob`, `blocking_ideals.tex:1699-1700`):
asymptotic limit probability for `Pr(P_{(λ₁, λ₂)}; (0, a - 1) < (1, b - 1))` as
`(λ₁, λ₂) → (∞, ∞)` with bounded difference:
`2 ^ (-a) * ((a + 1) + ∑_{t=1}^{b-1} ((a - 1 + t)! * (a - t) * (a - t + 1) / (a! * t!)) *
  2 ^ (-t))`. -/
noncomputable def twoRowProbLimit (a b : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(a : ℤ)) * ((a + 1 : ℝ) +
    ∑ t ∈ Finset.Ico 1 b,
      (((a - 1 + t)! : ℝ) * ((a - t : ℝ) * (a - t + 1 : ℝ))) /
        ((a ! : ℝ) * (t ! : ℝ)) * (2 : ℝ) ^ (-(t : ℤ)))

lemma twoRowProbLimit_def (a b : ℕ) :
    twoRowProbLimit a b =
      (2 : ℝ) ^ (-(a : ℤ)) * ((a + 1 : ℝ) +
        ∑ t ∈ Finset.Ico 1 b,
          (((a - 1 + t)! : ℝ) * ((a - t : ℝ) * (a - t + 1 : ℝ))) /
            ((a ! : ℝ) * (t ! : ℝ)) * (2 : ℝ) ^ (-(t : ℤ))) := by
  rw [twoRowProbLimit]

private lemma standardCount_twoRow_pred_arg {a t : ℕ} (ht1 : 1 ≤ t) (hle : t ≤ a - 1) :
    (TauCeti.standardCount (twoRowDiagram (a - 1) t hle) : ℝ) =
      (((a - 1 + t)! : ℝ) * ((a : ℝ) - (t : ℝ))) / ((a ! : ℝ) * (t ! : ℝ)) := by
  rw [standardCount_twoRow_cast (K := ℝ) (a - 1) t hle]
  have ha1 : a - 1 + 1 = a := by omega
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [ha1, hcast]
  ring

private lemma twoRowProbLimit_term_eq {a t : ℕ} (ht1 : 1 ≤ t) (hle : t ≤ a - 1) :
    (TauCeti.standardCount (twoRowDiagram (a - 1) t hle) : ℝ) *
        ((((a - t : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (a - t)) * (2 : ℝ) ^ (-(2 * (t : ℤ))) =
      (2 : ℝ) ^ (-(a : ℤ)) *
        ((((a - 1 + t)! : ℝ) * ((a - t : ℝ) * (a - t + 1 : ℝ))) /
          ((a ! : ℝ) * (t ! : ℝ)) * (2 : ℝ) ^ (-(t : ℤ))) := by
  rw [standardCount_twoRow_pred_arg ht1 hle, Nat.cast_sub (by omega), div_eq_mul_inv]
  have hpow : ((2 : ℝ) ^ (a - t))⁻¹ * (2 : ℝ) ^ (-(2 * (t : ℤ))) =
      (2 : ℝ) ^ (-(a : ℤ)) * (2 : ℝ) ^ (-(t : ℤ)) := by
    have hne : (2 : ℝ) ≠ 0 := by norm_num
    rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hne, ← zpow_add₀ hne]
    congr 1; have hsubZ : ((a - t : ℕ) : ℤ) = (a : ℤ) - (t : ℤ) := Int.ofNat_sub (by omega); omega
  calc
    (((a - 1 + t)! : ℝ) * ((a : ℝ) - (t : ℝ))) / ((a ! : ℝ) * (t ! : ℝ)) *
        (((a : ℝ) - (t : ℝ) + 1) * ((2 : ℝ) ^ (a - t))⁻¹) * (2 : ℝ) ^ (-(2 * (t : ℤ)))
      = (((a - 1 + t)! : ℝ) * ((a : ℝ) - (t : ℝ)) * ((a : ℝ) - (t : ℝ) + 1)) /
          ((a ! : ℝ) * (t ! : ℝ)) * (((2 : ℝ) ^ (a - t))⁻¹ * (2 : ℝ) ^ (-(2 * (t : ℤ)))) := by
          ring
    _ = _ := by rw [hpow]; ring

/-- Section 4.4.2 (`thm-tworows-prob`, `eq:fexp-prob`, `blocking_ideals.tex:1699-1700`): for
`1 ≤ b < a` and `r : ℕ`, along `boundedDiffFilter r`,
`Pr(P_{(λ₁, λ₂)}; (0, a - 1) < (1, b - 1)) → twoRowProbLimit a b`. -/
theorem tendsto_posetProb_twoRow_general (a b r : ℕ) (hb : 1 ≤ b) (hba : b < a) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        if h : p.2 ≤ p.1 ∧ a ≤ p.1 ∧ b ≤ p.2 then
          posetProb (CellPoset (twoRowDiagram p.1 p.2 h.1))
            ⟨(0, a - 1),
              (mem_twoRowDiagram p.1 p.2 h.1 (0, a - 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
            ⟨(1, b - 1),
              (mem_twoRowDiagram p.1 p.2 h.1 (1, b - 1)).mpr (Or.inr ⟨rfl, by omega⟩)⟩
        else 0)
      (boundedDiffFilter r) (𝓝 (twoRowProbLimit a b)) := by
  let f₀ : ℕ × ℕ → ℝ := fun p ↦
    if h : p.2 ≤ p.1 ∧ a ≤ p.1 then
      ((oneRowDiagram a).skewStandardCount (twoRowDiagram p.1 p.2 h.1) : ℝ) /
        (TauCeti.standardCount (twoRowDiagram p.1 p.2 h.1) : ℝ)
    else 0
  let fTerm : {t // t ∈ Finset.Ico 1 b} → ℕ × ℕ → ℝ := fun t p ↦
    (TauCeti.standardCount
        (twoRowDiagram (a - 1) t.1 (by have := (Finset.mem_Ico.mp t.2).2; omega)) : ℝ) *
      (if h : p.2 - t.1 ≤ p.1 - t.1 ∧ a - t.1 ≤ p.1 - t.1 then
        ((oneRowDiagram (a - t.1)).skewStandardCount
            (twoRowDiagram (p.1 - t.1) (p.2 - t.1) h.1) : ℝ) /
          (TauCeti.standardCount (twoRowDiagram (p.1 - t.1) (p.2 - t.1) h.1) : ℝ)
      else 0) *
      (if h : p.2 ≤ p.1 ∧ t.1 ≤ p.2 then
        (TauCeti.standardCount
            (twoRowDiagram (p.1 - t.1) (p.2 - t.1) (Nat.sub_le_sub_right h.1 t.1)) : ℝ) /
          (TauCeti.standardCount (twoRowDiagram p.1 p.2 h.1) : ℝ)
      else 0)
  have hf₀ : Filter.Tendsto f₀ (boundedDiffFilter r)
      (𝓝 ((2 : ℝ) ^ (-(a : ℤ)) * ((a : ℝ) + 1))) := by
    have h0 := tendsto_skewStandardCount_div_standardCount_twoRow a r
    rwa [show (((a : ℝ) + 1) / (2 : ℝ) ^ a) = (2 : ℝ) ^ (-(a : ℤ)) * ((a : ℝ) + 1) by
      rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, mul_comm]] at h0
  have hfTerm : ∀ t ∈ (Finset.Ico 1 b).attach,
      Filter.Tendsto (fTerm t) (boundedDiffFilter r)
        (𝓝 ((2 : ℝ) ^ (-(a : ℤ)) *
          ((((a - 1 + t.1)! : ℝ) * ((a - t.1 : ℝ) * (a - t.1 + 1 : ℝ))) /
            ((a ! : ℝ) * (t.1 ! : ℝ)) * (2 : ℝ) ^ (-(t.1 : ℤ))))) := by
    intro t _
    have ht := Finset.mem_Ico.mp t.2
    have h2 := (tendsto_skewStandardCount_div_standardCount_twoRow (a - t.1) r).comp
      (tendsto_sub_boundedDiffFilter t.1 r)
    let c : ℝ := (TauCeti.standardCount (twoRowDiagram (a - 1) t.1 (by omega)) : ℝ)
    have hmul := (tendsto_const_nhds (x := c).mul h2).mul (tendsto_twoRow_reduce_ratio t.1 r)
    rwa [twoRowProbLimit_term_eq ht.1 (by omega)] at hmul
  have hsum := hf₀.add (tendsto_finsetSum (Finset.Ico 1 b).attach hfTerm)
  let g : ℕ → ℝ := fun t ↦ (2 : ℝ) ^ (-(a : ℤ)) *
    ((((a - 1 + t)! : ℝ) * ((a - t : ℝ) * (a - t + 1 : ℝ))) /
      ((a ! : ℝ) * (t ! : ℝ)) * (2 : ℝ) ^ (-(t : ℤ)))
  have hlim_eq : (2 : ℝ) ^ (-(a : ℤ)) * ((a : ℝ) + 1) +
      ∑ t ∈ (Finset.Ico 1 b).attach, g t.1 = twoRowProbLimit a b := by
    rw [Finset.sum_attach (Finset.Ico 1 b) g]
    dsimp only [g]
    rw [← Finset.mul_sum, ← mul_add, twoRowProbLimit_def]
  rw [show (2 : ℝ) ^ (-(a : ℤ)) * ((a : ℝ) + 1) +
      ∑ t ∈ (Finset.Ico 1 b).attach, g t.1 = twoRowProbLimit a b from hlim_eq] at hsum
  refine hsum.congr' ?_
  rw [Filter.EventuallyEq, eventually_boundedDiffFilter_iff]
  refine ⟨a, fun lam₁ lam₂ h2 hle _ ↦ ?_⟩
  split_ifs with hmain
  · rw [posetProb_twoRow_eq_blocking_sum hle hb hba hmain.2.1 hmain.2.2 rfl rfl]
    dsimp only [f₀, fTerm]
    split_ifs with hcond0
    · refine congrArg (_ + ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
      have ht := Finset.mem_Ico.mp t.2
      split_ifs with hcond2 hcond3 <;>
        first | rfl | exact (hcond3 ⟨hle, by omega⟩).elim | exact (hcond2 ⟨by omega, by omega⟩).elim
    · exact (hcond0 ⟨hle, by omega⟩).elim
  · exact (hmain ⟨hle, by omega, by omega⟩).elim

/-- Section 4.4.2 (`tab:limprobsmall`, `blocking_ideals.tex:1851-1853`): spot-checks of
`twoRowProbLimit` at `(2, 1)`, `(3, 2)`, `(4, 3)` together with the finite check
`Pr(P_{(3, 2)}; (0, 2) < (1, 1)) = 3 / 5`. -/
theorem example_thm_tworows_prob_table :
    let lam := twoRowDiagram 3 2 (by omega)
    let α : CellPoset lam :=
      ⟨(0, 2), (mem_twoRowDiagram 3 2 (by omega) (0, 2)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
    let β : CellPoset lam :=
      ⟨(1, 1), (mem_twoRowDiagram 3 2 (by omega) (1, 1)).mpr (Or.inr ⟨rfl, by decide⟩)⟩
    twoRowProbLimit 2 1 = 3 / 4 ∧
      twoRowProbLimit 3 2 = 7 / 8 ∧
      twoRowProbLimit 4 3 = 59 / 64 ∧
      posetProb (CellPoset lam) α β = 3 / 5 := by
  intro lam α β
  have h21 : twoRowProbLimit 2 1 = 3 / 4 := by
    rw [twoRowProbLimit_def, Finset.Ico_self, Finset.sum_empty]; norm_num
  have h32 : twoRowProbLimit 3 2 = 7 / 8 := by
    rw [twoRowProbLimit_def, Nat.Ico_succ_singleton, Finset.sum_singleton]
    norm_num [Nat.factorial]
  have h43 : twoRowProbLimit 4 3 = 59 / 64 := by
    have hico : Finset.Ico 1 3 = {1, 2} := by decide
    rw [twoRowProbLimit_def, hico, Finset.sum_pair (by decide)]; norm_num [Nat.factorial]
  have hprob : posetProb (CellPoset lam) α β = 3 / 5 := by
    rw [posetProb_twoRow_eq_blocking_sum (lam₁ := 3) (lam₂ := 2) (a := 3) (b := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl]
    have hatt : (Finset.Ico 1 2).attach = {⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩} := by
      ext ⟨x, hx⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      rw [Finset.mem_Ico] at hx; omega
    rw [hatt, Finset.sum_singleton]; dsimp only; simp only [Nat.reduceSub]
    rw [skewStandardCount_div_standardCount_twoRow_of_ge (K := ℝ)
        (lam₁ := 3) (lam₂ := 2) (μ₁ := 3) (by omega) (by omega) (by omega),
      skewStandardCount_div_standardCount_twoRow_of_ge (K := ℝ)
        (lam₁ := 2) (lam₂ := 1) (μ₁ := 2) (by omega) (by omega) (by omega),
      standardCount_twoRow_cast (K := ℝ) 2 1 (by omega),
      standardCount_twoRow_cast (K := ℝ) 3 2 (by omega)]
    norm_num [Nat.factorial]
  exact ⟨h21, h32, h43, hprob⟩

/-- Section 4.4.2 (`blocking_ideals.tex:1778-1860`): concrete probability-matrix entries for
`(a, b) ∈ {(3, 2), (4, 2), (5, 2)}` together with row `a = 5` of `tab:limprobsmall`. -/
theorem example_thm_tworows_prob_matrices :
    posetProb (CellPoset (twoRowDiagram 3 3 le_rfl))
        ⟨(0, 2), (mem_twoRowDiagram 3 3 le_rfl (0, 2)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 1), (mem_twoRowDiagram 3 3 le_rfl (1, 1)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ = 3 / 5 ∧
      posetProb (CellPoset (twoRowDiagram 4 3 (by omega)))
        ⟨(0, 2), (mem_twoRowDiagram 4 3 (by omega) (0, 2)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 1), (mem_twoRowDiagram 4 3 (by omega) (1, 1)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ = 5 / 7 ∧
      posetProb (CellPoset (twoRowDiagram 4 4 le_rfl))
        ⟨(0, 3), (mem_twoRowDiagram 4 4 le_rfl (0, 3)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 1), (mem_twoRowDiagram 4 4 le_rfl (1, 1)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ = 2 / 7 ∧
      posetProb (CellPoset (twoRowDiagram 5 5 le_rfl))
        ⟨(0, 4), (mem_twoRowDiagram 5 5 le_rfl (0, 4)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 1), (mem_twoRowDiagram 5 5 le_rfl (1, 1)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ = 5 / 42 ∧
      twoRowProbLimit 5 2 = 1 / 2 ∧
      twoRowProbLimit 5 3 = 25 / 32 ∧
      twoRowProbLimit 5 4 = 121 / 128 := by
  have hatt : (Finset.Ico 1 2).attach = {⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    rw [Finset.mem_Ico] at hx; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [posetProb_twoRow_eq_blocking_sum (lam₁ := 3) (lam₂ := 3) (a := 3) (b := 2)
      le_rfl (by omega) (by omega) (by omega) (by omega) rfl rfl,
      hatt, Finset.sum_singleton]; dsimp only; simp only [Nat.reduceSub]
    rw [skewStandardCount_div_standardCount_twoRow_of_ge (K := ℝ)
        (lam₁ := 3) (lam₂ := 3) (μ₁ := 3) le_rfl le_rfl le_rfl,
      skewStandardCount_div_standardCount_twoRow_of_ge (K := ℝ)
        (lam₁ := 2) (lam₂ := 2) (μ₁ := 2) le_rfl le_rfl le_rfl,
      standardCount_twoRow_cast (K := ℝ) 2 1 (by omega),
      standardCount_twoRow_cast (K := ℝ) 2 2 le_rfl,
      standardCount_twoRow_cast (K := ℝ) 3 3 le_rfl]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_eq_blocking_sum (lam₁ := 4) (lam₂ := 3) (a := 3) (b := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl,
      hatt, Finset.sum_singleton]; dsimp only; simp only [Nat.reduceSub]
    rw [skewStandardCount_div_standardCount_twoRow_of_ge (K := ℝ)
        (lam₁ := 4) (lam₂ := 3) (μ₁ := 3) (by omega) le_rfl (by omega),
      skewStandardCount_div_standardCount_twoRow_of_ge (K := ℝ)
        (lam₁ := 3) (lam₂ := 2) (μ₁ := 2) (by omega) le_rfl (by omega),
      standardCount_twoRow_cast (K := ℝ) 2 1 (by omega),
      standardCount_twoRow_cast (K := ℝ) 3 2 (by omega),
      standardCount_twoRow_cast (K := ℝ) 4 3 (by omega)]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_eq_blocking_sum (lam₁ := 4) (lam₂ := 4) (a := 4) (b := 2)
      le_rfl (by omega) (by omega) le_rfl (by omega) rfl rfl,
      hatt, Finset.sum_singleton]; dsimp only; simp only [Nat.reduceSub]
    rw [skewStandardCount_div_standardCount_twoRow_of_ge (K := ℝ)
        (lam₁ := 4) (lam₂ := 4) (μ₁ := 4) le_rfl le_rfl le_rfl,
      skewStandardCount_div_standardCount_twoRow_of_ge (K := ℝ)
        (lam₁ := 3) (lam₂ := 3) (μ₁ := 3) le_rfl le_rfl le_rfl,
      standardCount_twoRow_cast (K := ℝ) 3 1 (by omega),
      standardCount_twoRow_cast (K := ℝ) 3 3 le_rfl,
      standardCount_twoRow_cast (K := ℝ) 4 4 le_rfl]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_eq_blocking_sum (lam₁ := 5) (lam₂ := 5) (a := 5) (b := 2)
      le_rfl (by omega) (by omega) le_rfl (by omega) rfl rfl,
      hatt, Finset.sum_singleton]; dsimp only; simp only [Nat.reduceSub]
    rw [skewStandardCount_div_standardCount_twoRow_of_ge (K := ℝ)
        (lam₁ := 5) (lam₂ := 5) (μ₁ := 5) le_rfl le_rfl le_rfl,
      skewStandardCount_div_standardCount_twoRow_of_ge (K := ℝ)
        (lam₁ := 4) (lam₂ := 4) (μ₁ := 4) le_rfl le_rfl le_rfl,
      standardCount_twoRow_cast (K := ℝ) 4 1 (by omega),
      standardCount_twoRow_cast (K := ℝ) 4 4 le_rfl,
      standardCount_twoRow_cast (K := ℝ) 5 5 le_rfl]
    norm_num [Nat.factorial]
  · rw [twoRowProbLimit_def, Nat.Ico_succ_singleton, Finset.sum_singleton]
    norm_num [Nat.factorial]
  · have hico : Finset.Ico 1 3 = {1, 2} := by decide
    rw [twoRowProbLimit_def, hico, Finset.sum_pair (by decide)]
    norm_num [Nat.factorial]
  · have hico : Finset.Ico 1 4 = {1, 2, 3} := by decide
    rw [twoRowProbLimit_def, hico, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [Nat.factorial]

end

end Papers.arxiv_2501_11073
