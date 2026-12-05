module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa A. Huggan, M. E. Messinger, Dylan
   Pearson, "A note on the strength of a hypercube", arXiv:2507.21908,
   https://arxiv.org/abs/2507.21908. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21908.BitstringOrder

import Mathlib.Tactic.Ring

/-!
# Preliminary Observations, Endpoint Structure, and Prefix Slice Identities

This module formalizes Section 2.1 and the auxiliary prefix/complement slice-count identities of
Huggan, Messinger, and Pearson (`arXiv:2507.21908`) for the canonical vertex ordering
`paperBijection n` on `hypercubeGraph n`:

1. **Weight-parity structure on maximizing edges**: if `(hypercubeGraph n).Adj x y` achieves
   `(hypercubeGraph n).orderingStrength (paperBijection n)` with `Odd (bitWeight x)`, then `y` has
   even weight `bitWeight x - 1`.
2. **Last-bit alignment (`w1` vs `w0`)**: for `n ≥ 2`, any maximizing adjacent pair `(x, y)` with
   `Odd (bitWeight x)` has the form `x = appendBit _ w true`, `y = appendBit _ w false` for an
   `(n - 1)`-bit string `w` of even weight `bitWeight x - 1`.
3. **Alternating binomial sum and slice-count expansion**: explicit evaluation of
   `paperBijection n (appendBit _ w true) + paperBijection n (appendBit _ w false)` in terms of
   `paperBijection_appendBit_add_int` in terms of `succAfterRev` ($A$) and `precBeforeLex` ($B$).
4. **Prefix and complement slice identities**: recursive formulas for
   `#(succAfterRev (prependBit ...))` and `#(precBeforeLex (prependBit ...))` after prepending
   `0`, `1`, `11`, or `10`, together with one's-complement duality.

## Main declarations

- `Papers.arxiv_2507_21908.paperBijection_lt_of_even_bitWeight_lt`,
  `Papers.arxiv_2507_21908.bitWeight_eq_sub_one_of_orderingStrength_eq_of_odd`,
  `Papers.arxiv_2507_21908.exists_adj_orderingStrength_paperBijection_eq_odd`.
- `Papers.arxiv_2507_21908.eq_appendBit_of_orderingStrength_eq`,
  `Papers.arxiv_2507_21908.exists_appendBit_orderingStrength_eq`.
- `Papers.arxiv_2507_21908.alternating_sum_range_choose`,
  `Papers.arxiv_2507_21908.sum_odd_sub_sum_even_choose`,
  `Papers.arxiv_2507_21908.paperBijection_appendBit_add_int`,
  `Papers.arxiv_2507_21908.paperBijection_appendBit_add_nat`.
- `Papers.arxiv_2507_21908.card_succAfterRev_prependBit_false`,
  `Papers.arxiv_2507_21908.card_precBeforeLex_prependBit_false`,
  `Papers.arxiv_2507_21908.card_succAfterRev_prependBit_true`,
  `Papers.arxiv_2507_21908.card_precBeforeLex_prependBit_true`,
  `Papers.arxiv_2507_21908.card_succAfterRev_prependBit_true_true`,
  `Papers.arxiv_2507_21908.card_precBeforeLex_prependBit_true_true`,
  `Papers.arxiv_2507_21908.card_succAfterRev_add_card_precBeforeLex_bitCompl`,
  `Papers.arxiv_2507_21908.card_succAfterRev_prependBit_true_false`,
  `Papers.arxiv_2507_21908.card_precBeforeLex_prependBit_true_false`.

## Source correspondence

Corresponds to `Strength_MessingerHuggan.tex` (`arXiv:2507.21908`,
Section 2.1 and Section 2.2 prefix identities):
- `\label{remark1}`: `bitWeight_eq_sub_one_of_orderingStrength_eq_of_odd`,
  `exists_adj_orderingStrength_paperBijection_eq_odd`.
- `\label{lem:ends}`: `eq_appendBit_of_orderingStrength_eq`,
  `exists_appendBit_orderingStrength_eq`.
- `\label{obs:x'y'}`: `paperBijection_appendBit_add_int`, `paperBijection_appendBit_add_nat`
  (and footnote alternating binomial identity `alternating_sum_range_choose`).
- `\label{eqn:succ}`, `\label{eqn:prec}`: `card_succAfterRev_prependBit_false`,
  `card_precBeforeLex_prependBit_false`.
- `\label{eqFirstOne}`, `\label{eqSecondOne}`: `card_succAfterRev_prependBit_true_true`,
  `card_precBeforeLex_prependBit_true_true`.
- `\label{eq1st}`, `\label{eqczz}`: `card_succAfterRev_prependBit_true_false`,
  `card_precBeforeLex_prependBit_true_false`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_21908

open Finset SimpleGraph
open scoped Papers.arxiv_2507_21908

/-! ### 1. Weight-Parity Structure and Endpoint Alignment -/

section RemarksAndEnds

/-- For even-weight bitstrings, strictly smaller Hamming weight implies strictly larger label
under `paperBijection n` (since even weights appear in descending order in `S_n`). -/
theorem paperBijection_lt_of_even_bitWeight_lt {n : ℕ} {y₁ y₂ : Fin n → Bool}
    (he₁ : Even (bitWeight y₁)) (he₂ : Even (bitWeight y₂)) (hlt : bitWeight y₂ < bitWeight y₁) :
    paperBijection n y₁ < paperBijection n y₂ := by
  rw [paperBijection_of_even_weight he₁, paperBijection_of_even_weight he₂]
  have hmem₁ : bitWeight y₁ ∈ (Finset.Icc 0 (bitWeight y₁)).filter Even :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, he₁⟩
  have hsub : (Finset.Icc 0 (bitWeight y₂)).filter Even ⊆
      ((Finset.Icc 0 (bitWeight y₁)).filter Even).erase (bitWeight y₁) := by
    intro r hr
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    exact ⟨by omega, ⟨Nat.zero_le _, by omega⟩, hr.2⟩
  have hsum_le :
      (∑ r ∈ (Finset.Icc 0 (bitWeight y₂)).filter Even, n.choose r) + n.choose (bitWeight y₁) ≤
        ∑ r ∈ (Finset.Icc 0 (bitWeight y₁)).filter Even, n.choose r := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun r ↦ n.choose r) hsub
    have h2 := Finset.add_sum_erase ((Finset.Icc 0 (bitWeight y₁)).filter Even)
      (fun r ↦ n.choose r) hmem₁
    omega
  have hsum_ub : ∑ r ∈ (Finset.Icc 0 (bitWeight y₁)).filter Even, n.choose r ≤ 2 ^ n := by
    have hsub_rng : (Finset.Icc 0 (bitWeight y₁)).filter Even ⊆ Finset.range (n + 1) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hr ⊢
      have := bitWeight_le y₁
      omega
    exact (Finset.sum_le_sum_of_subset (f := fun r ↦ n.choose r) hsub_rng).trans
      (Nat.sum_range_choose n).le
  have hprec₁ : (precBeforeLex y₁).card + 1 ≤ n.choose (bitWeight y₁) := by
    simpa [succAfterRev_eq_precBeforeLex] using (idxOf_revLexWeightList y₁).2
  omega

/-- If an adjacent pair `(x, y)` maximizes `paperBijection n x + paperBijection n y` and `x` has
odd weight, then `y` has even weight equal to `bitWeight x - 1`. -/
theorem bitWeight_eq_sub_one_of_orderingStrength_eq_of_odd {n : ℕ} {x y : Fin n → Bool}
    (hxy : (hypercubeGraph n).Adj x y) (hx : Odd (bitWeight x))
    (hmax : (hypercubeGraph n).orderingStrength (paperBijection n) =
      paperBijection n x + paperBijection n y) :
    Even (bitWeight y) ∧ bitWeight y = bitWeight x - 1 := by
  obtain ⟨heven, hcase⟩ := even_bitWeight_of_adj_of_odd hxy hx
  refine ⟨heven, hcase.elim id fun hsucc ↦ False.elim ?_⟩
  have hpos : 0 < bitWeight x := hx.pos
  have hex : ∃ k : Fin n, x k = true := by
    rw [bitWeight_def, Finset.card_pos] at hpos
    obtain ⟨k, hk⟩ := hpos
    exact ⟨k, (Finset.mem_filter.mp hk).2⟩
  obtain ⟨k, hk⟩ := hex
  let y' : Fin n → Bool := Function.update x k false
  have hy'_adj : (hypercubeGraph n).Adj x y' :=
    adj_hypercubeGraph_update x k (by simp [hk])
  have hy'_wt : bitWeight y' = bitWeight x - 1 := by
    have hupd := bitWeight_update_not x k
    simpa [hk, y'] using hupd
  have hy'_even : Even (bitWeight y') := by
    rw [hy'_wt]
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, by omega⟩
  have hlt_wt : bitWeight y' < bitWeight y := by omega
  have hlt_f : paperBijection n y < paperBijection n y' :=
    paperBijection_lt_of_even_bitWeight_lt heven hy'_even hlt_wt
  have hle_str : paperBijection n x + paperBijection n y' ≤
      (hypercubeGraph n).orderingStrength (paperBijection n) :=
    add_le_orderingStrength (paperBijection n) hy'_adj
  omega

/-- For every $n \ge 1$, there exist adjacent vertices `x, y` in `Q_n` achieving
`orderingStrength (hypercubeGraph n) (paperBijection n)` such that `Odd (bitWeight x)`,
`Even (bitWeight y)`, and `bitWeight y = bitWeight x - 1`. -/
theorem exists_adj_orderingStrength_paperBijection_eq_odd {n : ℕ} (hn : 1 ≤ n) :
    ∃ x y : Fin n → Bool, (hypercubeGraph n).Adj x y ∧
      (hypercubeGraph n).orderingStrength (paperBijection n) =
        paperBijection n x + paperBijection n y ∧
      Odd (bitWeight x) ∧ Even (bitWeight y) ∧ bitWeight y = bitWeight x - 1 := by
  have hne : hypercubeGraph n ≠ ⊥ := by
    rw [ne_eq, hypercubeGraph_eq_bot_iff]
    omega
  obtain ⟨u, v, huv, hmax⟩ := exists_adj_orderingStrength_eq hne (paperBijection n)
  rcases Nat.even_or_odd (bitWeight u) with hu_even | hu_odd
  · have hv_odd : Odd (bitWeight v) := by
      rcases bitWeight_adj_eq_add_or_sub huv with h | h
      · rw [h] at hu_even
        exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hu_even)
      · rw [h]; exact hu_even.add_one
    have hmax' : (hypercubeGraph n).orderingStrength (paperBijection n) =
        paperBijection n v + paperBijection n u := by rw [hmax, add_comm]
    obtain ⟨_, hwt⟩ := bitWeight_eq_sub_one_of_orderingStrength_eq_of_odd huv.symm hv_odd hmax'
    exact ⟨v, u, huv.symm, hmax', hv_odd, hu_even, hwt⟩
  · obtain ⟨hv_even, hwt⟩ := bitWeight_eq_sub_one_of_orderingStrength_eq_of_odd huv hu_odd hmax
    exact ⟨u, v, huv, hmax, hu_odd, hv_even, hwt⟩

private lemma card_succAfterRev_lt_of_lt {n : ℕ} {x₁ x₂ : Fin n → Bool}
    (hwt : bitWeight x₁ = bitWeight x₂) (hlt : toLex x₁ < toLex x₂) :
    (succAfterRev x₁).card < (succAfterRev x₂).card := by
  refine Finset.card_lt_card ⟨fun z hz ↦ ?_, ?_⟩
  · simp only [succAfterRev_def, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨hz.1.trans hwt, hz.2.trans hlt⟩
  · intro hsub
    have hx₁ : x₁ ∈ succAfterRev x₂ := by
      simp only [succAfterRev_def, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hwt, hlt⟩
    have hself := hsub hx₁
    simp only [succAfterRev_def, Finset.mem_filter, Finset.mem_univ, true_and] at hself
    exact lt_irrefl _ hself

private lemma card_precBeforeLex_lt_of_lt {n : ℕ} {y₁ y₂ : Fin n → Bool}
    (hwt : bitWeight y₁ = bitWeight y₂) (hlt : toLex y₁ < toLex y₂) :
    (precBeforeLex y₁).card < (precBeforeLex y₂).card :=
  card_succAfterRev_lt_of_lt hwt hlt

/-- For $n \ge 2$, any maximizing adjacent pair `(x, y)` with `Odd (bitWeight x)` satisfies
`x = appendBit _ w true` and `y = appendBit _ w false` for an `(n - 1)`-bit string `w` of weight
`bitWeight x - 1`. -/
theorem eq_appendBit_of_orderingStrength_eq {n : ℕ} (hn : 2 ≤ n) {x y : Fin n → Bool}
    (hxy : (hypercubeGraph n).Adj x y) (hx : Odd (bitWeight x))
    (hmax : (hypercubeGraph n).orderingStrength (paperBijection n) =
      paperBijection n x + paperBijection n y) :
    ∃ w : Fin (n - 1) → Bool,
      bitWeight w = bitWeight x - 1 ∧
        x = appendBit (by omega) w true ∧ y = appendBit (by omega) w false := by
  have hn1 : 1 ≤ n := by omega
  have hxpos : 1 ≤ bitWeight x := hx.pos
  obtain ⟨hy_even, hy_wt⟩ := bitWeight_eq_sub_one_of_orderingStrength_eq_of_odd hxy hx hmax
  have hy_last : y ⟨n - 1, by omega⟩ = false := by
    cases hx_last : x ⟨n - 1, by omega⟩ with
    | false =>
      by_contra hyt
      have hy1 : y ⟨n - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hyt
      obtain ⟨k, hne, heq⟩ := hxy
      have hk : k = ⟨n - 1, by omega⟩ := by
        by_contra hnk
        have hfalse := heq ⟨n - 1, by omega⟩ (Ne.symm hnk)
        rw [hx_last, hy1] at hfalse
        exact Bool.false_ne_true hfalse
      subst hk
      have hy_eq : y = Function.update x ⟨n - 1, by omega⟩ (!x ⟨n - 1, by omega⟩) := by
        ext j
        by_cases hj : j = ⟨n - 1, by omega⟩
        · subst hj; simp [hx_last, hy1]
        · rw [Function.update_of_ne hj]; exact (heq j hj).symm
      have hupd := bitWeight_update_not x ⟨n - 1, by omega⟩
      rw [← hy_eq, hx_last] at hupd
      simp at hupd
      omega
    | true =>
      by_contra hyt
      have hy1 : y ⟨n - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hyt
      let z : Fin (n - 1) → Bool := initBits hn1 x
      have hx_eq : x = appendBit hn1 z true := by
        simpa only [z, hx_last] using (appendBit_initBits hn1 x).symm
      let y' : Fin n → Bool := appendBit hn1 z false
      have hy'_adj : (hypercubeGraph n).Adj x y' := by
        rw [hx_eq]
        exact hypercubeGraph_adj_appendBit hn1 z
      have hy'_wt : bitWeight y' = bitWeight y := by
        have hwx : bitWeight x = bitWeight z + 1 := by
          rw [hx_eq, bitWeight_appendBit]; simp
        have hwy' : bitWeight y' = bitWeight z := by
          rw [bitWeight_appendBit]; simp
        omega
      obtain ⟨k, hne, heq⟩ := hxy
      have hk_lt : k.1 < n - 1 := by
        have hlt := k.isLt
        have hne_last : k.1 ≠ n - 1 := fun h ↦ by
          have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext h
          rw [hk_eq, hx_last, hy1] at hne
          exact hne rfl
        omega
      have hxk_true : x k = true := by
        by_contra hxf
        have hxk0 : x k = false := Bool.eq_false_of_not_eq_true hxf
        have hyk1 : y k = true := by
          cases hyk : y k <;> simp_all
        have hy_eq : y = Function.update x k (!x k) := by
          ext j
          by_cases hj : j = k
          · subst hj; simp [hxk0, hyk1]
          · rw [Function.update_of_ne hj]; exact (heq j hj).symm
        have hupd := bitWeight_update_not x k
        rw [← hy_eq, hxk0] at hupd
        simp at hupd
        omega
      have hyk_false : y k = false := by
        cases hyk : y k <;> simp_all
      have hlex : toLex y < toLex y' := by
        rw [toLex_lt_iff]
        refine ⟨k, fun j hj ↦ ?_, hyk_false, ?_⟩
        · have hjne : j ≠ k := ne_of_lt hj
          have hj_lt : j.1 < n - 1 := (Fin.lt_def.mp hj).trans hk_lt
          have hjeq : j = ⟨j.1, by omega⟩ := Fin.ext rfl
          dsimp only [y']
          rw [← heq j hjne, hx_eq, hjeq, appendBit_cast hn1 z true ⟨j.1, hj_lt⟩,
            appendBit_cast hn1 z false ⟨j.1, hj_lt⟩]
        · have hkeq : k = ⟨k.1, by omega⟩ := Fin.ext rfl
          dsimp only [y']
          rw [hkeq, appendBit_cast hn1 z false ⟨k.1, hk_lt⟩]
          have hzk : z ⟨k.1, hk_lt⟩ = x k := by simp only [z, initBits_def]
          exact hzk.trans hxk_true
      have hcard_lt : (precBeforeLex y).card < (precBeforeLex y').card :=
        card_precBeforeLex_lt_of_lt hy'_wt.symm hlex
      have hf_lt : paperBijection n y < paperBijection n y' := by
        rw [paperBijection_of_even_weight hy_even,
          paperBijection_of_even_weight (hy'_wt ▸ hy_even), hy'_wt]
        omega
      have hstr := add_le_orderingStrength (paperBijection n) hy'_adj
      omega
  let w : Fin (n - 1) → Bool := initBits hn1 y
  have hy_eq : y = appendBit hn1 w false := by
    simpa only [w, hy_last] using (appendBit_initBits hn1 y).symm
  have hw_wt : bitWeight w = bitWeight x - 1 := by
    have hwy : bitWeight y = bitWeight w := by
      rw [hy_eq, bitWeight_appendBit]; simp
    omega
  have hx_eq : x = appendBit hn1 w true := by
    by_contra hxne
    let x' : Fin n → Bool := appendBit hn1 w true
    have hx'_adj : (hypercubeGraph n).Adj x' y := by
      rw [hy_eq]
      exact hypercubeGraph_adj_appendBit hn1 w
    have hx'_wt : bitWeight x' = bitWeight x := by
      rw [bitWeight_appendBit]
      simp only [Bool.toNat_true]
      omega
    obtain ⟨k, hne, heq⟩ := hxy
    have hk_lt : k.1 < n - 1 := by
      have hlt := k.isLt
      have hne_last : k.1 ≠ n - 1 := fun h ↦ by
        have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext h
        have hxl : x ⟨n - 1, by omega⟩ = true := by
          cases hxl0 : x ⟨n - 1, by omega⟩
          · rw [hk_eq] at hne
            exact absurd (hxl0.trans hy_last.symm) hne
          · rfl
        apply hxne
        ext j
        by_cases hj : j = ⟨n - 1, by omega⟩
        · subst hj; rw [hxl, appendBit_last]
        · have hjlt : j.1 < n - 1 := by
            have := j.isLt
            have : j.1 ≠ n - 1 := fun e ↦ hj (Fin.ext e)
            omega
          have hjeq : j = ⟨j.1, by omega⟩ := Fin.ext rfl
          rw [hjeq, heq ⟨j.1, by omega⟩ (fun e ↦ hj (hk_eq ▸ e)), hy_eq,
            appendBit_cast hn1 w false ⟨j.1, hjlt⟩, appendBit_cast hn1 w true ⟨j.1, hjlt⟩]
      omega
    have hyk_false : y k = false := by
      by_contra hyf
      have hyk1 : y k = true := Bool.eq_true_of_not_eq_false hyf
      have hxk0 : x k = false := by
        cases hxk : x k <;> simp_all
      have hx_upd : x = Function.update y k (!y k) := by
        ext j
        by_cases hj : j = k
        · subst hj; simp [hyk1, hxk0]
        · rw [Function.update_of_ne hj]; exact heq j hj
      have hupd := bitWeight_update_not y k
      rw [← hx_upd, hyk1] at hupd
      simp at hupd
      omega
    have hxk_true : x k = true := by
      cases hxk : x k <;> simp_all
    have hlex : toLex x' < toLex x := by
      rw [toLex_lt_iff]
      refine ⟨k, fun j hj ↦ ?_, ?_, hxk_true⟩
      · have hjne : j ≠ k := ne_of_lt hj
        have hj_lt : j.1 < n - 1 := (Fin.lt_def.mp hj).trans hk_lt
        have hjeq : j = ⟨j.1, by omega⟩ := Fin.ext rfl
        dsimp only [x']
        rw [heq j hjne, hy_eq, hjeq, appendBit_cast hn1 w false ⟨j.1, hj_lt⟩,
          appendBit_cast hn1 w true ⟨j.1, hj_lt⟩]
      · have hkeq : k = ⟨k.1, by omega⟩ := Fin.ext rfl
        dsimp only [x']
        rw [hkeq, appendBit_cast hn1 w true ⟨k.1, hk_lt⟩]
        have hwk : w ⟨k.1, hk_lt⟩ = y k := by simp only [w, initBits_def]
        exact hwk.trans hyk_false
    have hcard_lt : (succAfterRev x').card < (succAfterRev x).card :=
      card_succAfterRev_lt_of_lt hx'_wt hlex
    have hf_lt : paperBijection n x < paperBijection n x' := by
      rw [paperBijection_of_odd_weight hx,
        paperBijection_of_odd_weight (hx'_wt ▸ hx), hx'_wt]
      have hle_c := (idxOf_revLexWeightList x).2
      have hmem_x : bitWeight x ∈ (Finset.Icc 1 (bitWeight x)).filter Odd :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx.pos, le_rfl⟩, hx⟩
      have hle_sum := Finset.single_le_sum (f := fun r ↦ n.choose r)
        (fun _ _ ↦ Nat.zero_le _) hmem_x
      omega
    have hstr := add_le_orderingStrength (paperBijection n) hx'_adj.symm
    omega
  exact ⟨w, hw_wt, hx_eq, hy_eq⟩

/-- Existential form of last-bit alignment: for $n \ge 2$, some `(n - 1)`-bit string `w` of
even weight satisfies `str_f(Q_n) = f(w1) + f(w0)`. -/
theorem exists_appendBit_orderingStrength_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ w : Fin (n - 1) → Bool, Even (bitWeight w) ∧
      (hypercubeGraph n).orderingStrength (paperBijection n) =
        paperBijection n (appendBit (by omega) w true) +
          paperBijection n (appendBit (by omega) w false) := by
  obtain ⟨x, y, hxy, hmax, hx_odd, _, _⟩ :=
    exists_adj_orderingStrength_paperBijection_eq_odd (by omega : 1 ≤ n)
  obtain ⟨w, hw_wt, hx_eq, hy_eq⟩ := eq_appendBit_of_orderingStrength_eq hn hxy hx_odd hmax
  have hw_even : Even (bitWeight w) := by
    rw [hw_wt]
    obtain ⟨k, hk⟩ := hx_odd
    exact ⟨k, by omega⟩
  rw [hx_eq, hy_eq] at hmax
  exact ⟨w, hw_even, hmax⟩

end RemarksAndEnds

/-! ### 2. Alternating Binomial Identity and Expansion of $f(w1) + f(w0)$ -/

section SumFormula

/-- Alternating binomial sum identity: for $1 \le N$ and $\ell \in \mathbb{N}$,
$\sum_{k=0}^\ell (-1)^k \binom{N}{k} = (-1)^\ell \binom{N - 1}{\ell}$. -/
theorem alternating_sum_range_choose {N : ℕ} (hN : 1 ≤ N) (ℓ : ℕ) :
    ∑ k ∈ Finset.range (ℓ + 1), (-1 : ℤ) ^ k * (N.choose k : ℤ) =
      (-1 : ℤ) ^ ℓ * ((N - 1).choose ℓ : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simp only [Nat.succ_sub_one]
  induction ℓ with
  | zero => simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    rw [pow_succ]
    ring

/-- For $1 \le N$ and odd $i$, the difference of odd-index and even-index binomial coefficients up
to $i$ equals $\binom{N - 1}{i}$. -/
theorem sum_odd_sub_sum_even_choose {N i : ℕ} (hN : 1 ≤ N) (hi : Odd i) :
    (∑ r ∈ (Finset.Icc 1 i).filter Odd, (N.choose r : ℤ)) -
        (∑ r ∈ (Finset.Icc 0 (i - 1)).filter Even, (N.choose r : ℤ)) =
      ((N - 1).choose i : ℤ) := by
  have halt := alternating_sum_range_choose hN i
  have hpart :
      Finset.range (i + 1) =
        (Finset.Icc 1 i).filter Odd ∪ (Finset.Icc 0 (i - 1)).filter Even := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    rcases Nat.even_or_odd r with he | ho
    · refine ⟨fun hr ↦ Or.inr ⟨⟨Nat.zero_le _, ?_⟩, he⟩, ?_⟩
      · have hne : r ≠ i := fun h ↦ (Nat.not_odd_iff_even.mpr (h ▸ he)) hi
        omega
      · rintro (⟨_, hro⟩ | ⟨⟨_, hrle⟩, _⟩)
        · exact absurd he (Nat.not_even_iff_odd.mpr hro)
        · omega
    · refine ⟨fun hr ↦ Or.inl ⟨⟨ho.pos, by omega⟩, ho⟩, ?_⟩
      rintro (⟨⟨_, hrle⟩, _⟩ | ⟨_, hre⟩)
      · omega
      · exact absurd ho (Nat.not_odd_iff_even.mpr hre)
  have hdisj : Disjoint ((Finset.Icc 1 i).filter Odd) ((Finset.Icc 0 (i - 1)).filter Even) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact (Nat.not_odd_iff_even.mpr h2.2) h1.2
  rw [hpart, Finset.sum_union hdisj] at halt
  have h1 : ∑ r ∈ (Finset.Icc 1 i).filter Odd, (-1 : ℤ) ^ r * (N.choose r : ℤ) =
      - ∑ r ∈ (Finset.Icc 1 i).filter Odd, (N.choose r : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2.neg_one_pow, neg_one_mul]
  have h2 : ∑ r ∈ (Finset.Icc 0 (i - 1)).filter Even, (-1 : ℤ) ^ r * (N.choose r : ℤ) =
      ∑ r ∈ (Finset.Icc 0 (i - 1)).filter Even, (N.choose r : ℤ) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2.neg_one_pow, one_mul]
  rw [h1, h2, hi.neg_one_pow] at halt
  linarith

/-- Integer formula for `f(w1) + f(w0)` when `n ≥ 2` and `w` has even Hamming weight `i - 1`. -/
theorem paperBijection_appendBit_add_int {n : ℕ} (hn : 2 ≤ n) {w : Fin (n - 1) → Bool}
    (hw : Even (bitWeight w)) :
    (paperBijection n (appendBit (by omega) w true) +
        paperBijection n (appendBit (by omega) w false) : ℤ) =
      (2 ^ n : ℤ) + ((n - 1).choose (bitWeight w + 1) : ℤ) -
        ((succAfterRev (appendBit (by omega) w true)).card : ℤ) +
        ((precBeforeLex (appendBit (by omega) w false)).card : ℤ) + 1 := by
  have hn1 : 1 ≤ n := by omega
  have hw1_odd : Odd (bitWeight (appendBit hn1 w true)) := by
    rw [bitWeight_appendBit, Bool.toNat_true]
    exact hw.add_one
  have hw0_even : Even (bitWeight (appendBit hn1 w false)) := by
    rw [bitWeight_appendBit, Bool.toNat_false, add_zero]
    exact hw
  rw [paperBijection_of_odd_weight hw1_odd, paperBijection_of_even_weight hw0_even]
  have hwt1 : bitWeight (appendBit hn1 w true) = bitWeight w + 1 := by
    rw [bitWeight_appendBit, Bool.toNat_true]
  have hwt0 : bitWeight (appendBit hn1 w false) = bitWeight w := by
    rw [bitWeight_appendBit, Bool.toNat_false, add_zero]
  have hle_succ : (succAfterRev (appendBit hn1 w true)).card ≤
      ∑ r ∈ (Finset.Icc 1 (bitWeight (appendBit hn1 w true))).filter Odd, n.choose r := by
    have hidx := (idxOf_revLexWeightList (appendBit hn1 w true)).2
    have hmem : bitWeight (appendBit hn1 w true) ∈
        (Finset.Icc 1 (bitWeight (appendBit hn1 w true))).filter Odd :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw1_odd.pos, le_rfl⟩, hw1_odd⟩
    have h1 := Finset.single_le_sum (f := fun r ↦ n.choose r) (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  have hle_even : ∑ r ∈ (Finset.Icc 0 (bitWeight (appendBit hn1 w false))).filter Even, n.choose r ≤
      2 ^ n := by
    have hsub : (Finset.Icc 0 (bitWeight (appendBit hn1 w false))).filter Even ⊆
        Finset.range (n + 1) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hr ⊢
      have := bitWeight_le (appendBit hn1 w false)
      omega
    exact (Finset.sum_le_sum_of_subset (f := fun r ↦ n.choose r) hsub).trans
      (Nat.sum_range_choose n).le
  have halt := sum_odd_sub_sum_even_choose (N := n) (i := bitWeight w + 1) hn1 (hw.add_one)
  simp only [Nat.add_sub_cancel] at halt
  rw [hwt1] at hle_succ ⊢
  rw [hwt0] at hle_even ⊢
  zify [hle_succ, hle_even]
  linarith

/-- Additive natural-number formula for `f(w1) + f(w0)` (free of truncated subtraction). -/
theorem paperBijection_appendBit_add_nat {n : ℕ} (hn : 2 ≤ n) {w : Fin (n - 1) → Bool}
    (hw : Even (bitWeight w)) :
    paperBijection n (appendBit (by omega) w true) +
        paperBijection n (appendBit (by omega) w false) +
        (succAfterRev (appendBit (by omega) w true)).card =
      2 ^ n + (n - 1).choose (bitWeight w + 1) +
        (precBeforeLex (appendBit (by omega) w false)).card + 1 := by
  have hz := paperBijection_appendBit_add_int hn hw
  have h2 : (2 : ℤ) ^ n = ((2 ^ n : ℕ) : ℤ) := (Nat.cast_pow 2 n).symm
  rw [h2] at hz
  omega

end SumFormula

/-! ### 3. Prefix and One's-Complement Slice Identities -/

section PrefixAndComplement

/-- Prepending `false` preserves `succAfterRev` cardinality. -/
theorem card_succAfterRev_prependBit_false {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) :
    (succAfterRev (prependBit hn false w)).card = (succAfterRev w).card := by
  have himg : succAfterRev (prependBit hn false w) =
      (succAfterRev w).image (prependBit hn false) := by
    ext z
    simp only [succAfterRev_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hwt, hlex⟩
      have hz0 : z ⟨0, hn⟩ = false := by
        by_contra hzt
        have hz1 : z ⟨0, hn⟩ = true := Bool.eq_true_of_not_eq_false hzt
        have hlt : toLex (prependBit hn false w) < toLex z := by
          rw [toLex_lt_iff]
          exact ⟨⟨0, hn⟩, fun j hj ↦ absurd (Fin.lt_def.mp hj) (by simp), by simp, hz1⟩
        exact lt_asymm hlex hlt
      refine ⟨tailBits hn z, ⟨?_, ?_⟩, ?_⟩
      · have hw1 := congrArg bitWeight (prependBit_tailBits hn z)
        rw [hz0, bitWeight_prependBit, Bool.toNat_false, zero_add] at hw1
        rw [bitWeight_prependBit, Bool.toNat_false, zero_add] at hwt
        omega
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hlex' : toLex (Fin.cons (α := fun _ ↦ Bool) false (tailBits hn z)) <
            toLex (Fin.cons (α := fun _ ↦ Bool) false w) := by
          simpa only [← prependBit_succ_dim, ← hz0, prependBit_tailBits] using hlex
        exact (toLex_cons_same_lt_iff false).mp hlex'
      · simpa only [← hz0] using prependBit_tailBits hn z
    · rintro ⟨u, ⟨hu_wt, hu_lex⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp [hu_wt]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simpa only [prependBit_succ_dim, toLex_cons_same_lt_iff] using hu_lex
  rw [himg, Finset.card_image_of_injective]
  intro u₁ u₂ h
  simpa only [tailBits_prependBit] using congrArg (tailBits hn) h

/-- Prepending `false` preserves `precBeforeLex` cardinality. -/
theorem card_precBeforeLex_prependBit_false {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) :
    (precBeforeLex (prependBit hn false w)).card = (precBeforeLex w).card :=
  card_succAfterRev_prependBit_false hn w

/-- Prepending `true` shifts `succAfterRev` cardinality by $\binom{n - 1}{\mathrm{wt}(w) + 1}$.
-/
theorem card_succAfterRev_prependBit_true {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) :
    (succAfterRev (prependBit hn true w)).card =
      (n - 1).choose (bitWeight w + 1) + (succAfterRev w).card := by
  have hpart :
      succAfterRev (prependBit hn true w) =
        (Finset.univ.filter fun u : Fin (n - 1) → Bool ↦
            bitWeight u = bitWeight w + 1).image (prependBit hn false) ∪
          (succAfterRev w).image (prependBit hn true) := by
    ext z
    simp only [succAfterRev_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hwt, hlex⟩
      rw [bitWeight_prependBit, Bool.toNat_true, add_comm] at hwt
      cases hz0 : z ⟨0, hn⟩ with
      | false =>
        refine Or.inl ⟨tailBits hn z, ?_, by simpa only [← hz0] using prependBit_tailBits hn z⟩
        have hw1 := congrArg bitWeight (prependBit_tailBits hn z)
        rw [hz0, bitWeight_prependBit, Bool.toNat_false, zero_add] at hw1
        omega
      | true =>
        refine Or.inr ⟨tailBits hn z, ⟨?_, ?_⟩,
          by simpa only [← hz0] using prependBit_tailBits hn z⟩
        · have hw1 := congrArg bitWeight (prependBit_tailBits hn z)
          rw [hz0, bitWeight_prependBit, Bool.toNat_true] at hw1
          omega
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          have hlex' : toLex (Fin.cons (α := fun _ ↦ Bool) true (tailBits hn z)) <
              toLex (Fin.cons (α := fun _ ↦ Bool) true w) := by
            simpa only [← prependBit_succ_dim, ← hz0, prependBit_tailBits] using hlex
          exact (toLex_cons_same_lt_iff true).mp hlex'
    · rintro (⟨u, hu, rfl⟩ | ⟨u, ⟨hu_wt, hu_lex⟩, rfl⟩)
      · refine ⟨by simp [hu]; omega, ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simpa only [prependBit_succ_dim] using toLex_cons_false_lt_true u w
      · refine ⟨by simp [hu_wt], ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simpa only [prependBit_succ_dim, toLex_cons_same_lt_iff] using hu_lex
  have hdisj : Disjoint
      ((Finset.univ.filter fun u : Fin (n - 1) → Bool ↦
          bitWeight u = bitWeight w + 1).image (prependBit hn false))
      ((succAfterRev w).image (prependBit hn true)) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨u₂, _, hu₂⟩ := Finset.mem_image.mp hz₂
    have h0 := congrFun hu₂ ⟨0, hn⟩
    simp at h0
  have hinj : ∀ b : Bool, Function.Injective (prependBit hn b) := fun b u₁ u₂ h ↦ by
    simpa only [tailBits_prependBit] using congrArg (tailBits hn) h
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (hinj false),
    Finset.card_image_of_injective _ (hinj true), card_filter_bitWeight_eq]

/-- Prepending `true` shifts `precBeforeLex` cardinality by
$\binom{n - 1}{\mathrm{wt}(w) + 1}$. -/
theorem card_precBeforeLex_prependBit_true {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) :
    (precBeforeLex (prependBit hn true w)).card =
      (n - 1).choose (bitWeight w + 1) + (precBeforeLex w).card :=
  card_succAfterRev_prependBit_true hn w

/-- Prepending `11` onto `u` satisfies the two-step `succAfterRev` shift formula. -/
theorem card_succAfterRev_prependBit_true_true {n : ℕ} (hn : 2 ≤ n) (u : Fin (n - 2) → Bool) :
    (succAfterRev (prependBit (by omega) true (prependBit (by omega) true u))).card =
      (succAfterRev u).card + 2 * (n - 2).choose (bitWeight u + 1) +
        (n - 2).choose (bitWeight u + 2) := by
  have h1 := card_succAfterRev_prependBit_true (by omega : 1 ≤ n) (prependBit (by omega) true u)
  have h2 := card_succAfterRev_prependBit_true (by omega : 1 ≤ n - 1) u
  have hwt : bitWeight (prependBit (by omega : 1 ≤ n - 1) true u) + 1 = bitWeight u + 2 := by
    rw [bitWeight_prependBit, Bool.toNat_true]; omega
  have hpas : (n - 1).choose (bitWeight u + 2) =
      (n - 2).choose (bitWeight u + 1) + (n - 2).choose (bitWeight u + 2) := by
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    rw [hn1, show bitWeight u + 2 = (bitWeight u + 1) + 1 by omega, Nat.choose_succ_succ]
  have hdefeq : (n - 1 - 1).choose (bitWeight u + 1) = (n - 2).choose (bitWeight u + 1) := rfl
  rw [h1, h2, hwt, hdefeq, hpas]
  ring

/-- Prepending `11` onto `u` satisfies the two-step `precBeforeLex` shift formula. -/
theorem card_precBeforeLex_prependBit_true_true {n : ℕ} (hn : 2 ≤ n) (u : Fin (n - 2) → Bool) :
    (precBeforeLex (prependBit (by omega) true (prependBit (by omega) true u))).card =
      (n - 2).choose (bitWeight u + 2) + 2 * (n - 2).choose (bitWeight u + 1) +
        (precBeforeLex u).card := by
  have h := card_succAfterRev_prependBit_true_true hn u
  simp only [succAfterRev_eq_precBeforeLex] at h
  omega

/-- Complement duality for `succAfterRev` and `precBeforeLex`:
`#(succAfterRev v) + #(precBeforeLex (bitCompl v)) + 1 = m.choose (bitWeight v)`. -/
theorem card_succAfterRev_add_card_precBeforeLex_bitCompl {m : ℕ} (v : Fin m → Bool) :
    (succAfterRev v).card + (precBeforeLex (bitCompl v)).card + 1 = m.choose (bitWeight v) := by
  have hprec : (precBeforeLex (bitCompl v)).card =
      (revLexWeightList m (bitWeight v)).idxOf v := by
    have himg :
        precBeforeLex (bitCompl v) =
          (Finset.univ.filter fun z : Fin m → Bool ↦
            bitWeight z = bitWeight v ∧ toLex v < toLex z).image bitCompl := by
      ext w
      simp only [precBeforeLex_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        bitWeight_bitCompl]
      refine ⟨fun ⟨hw1, hw2⟩ ↦ ⟨bitCompl w, ⟨?_, ?_⟩, bitCompl_bitCompl w⟩, ?_⟩
      · rw [bitWeight_bitCompl]; have := bitWeight_le v; omega
      · simpa only [bitCompl_bitCompl] using toLex_bitCompl_lt_iff.mpr hw2
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        exact ⟨by rw [bitWeight_bitCompl, hz1], by simpa only [toLex_bitCompl_lt_iff] using hz2⟩
    rw [himg, Finset.card_image_of_injective _ (bitCompl_injective m)]
    have hsplit : m.choose (bitWeight v) = (succAfterRev v).card + 1 +
        #(Finset.univ.filter fun z : Fin m → Bool ↦
          bitWeight z = bitWeight v ∧ toLex v < toLex z) := by
      rw [← card_filter_bitWeight_eq]
      have hpart :
          (Finset.univ.filter fun z : Fin m → Bool ↦ bitWeight z = bitWeight v) =
            succAfterRev v ∪ {v} ∪
              (Finset.univ.filter fun z : Fin m → Bool ↦
                bitWeight z = bitWeight v ∧ toLex v < toLex z) := by
        ext z
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, succAfterRev_def]
        refine ⟨fun hz ↦ ?_, ?_⟩
        · rcases lt_trichotomy (toLex z) (toLex v) with h | h | h
          · exact Or.inl (Or.inl ⟨hz, h⟩)
          · exact Or.inl (Or.inr (toLex_inj.mp h))
          · exact Or.inr ⟨hz, h⟩
        · rintro ((⟨hz, _⟩ | rfl) | ⟨hz, _⟩)
          · exact hz
          · rfl
          · exact hz
      have hd₁ : Disjoint (succAfterRev v) ({v} : Finset (Fin m → Bool)) := by
        rw [Finset.disjoint_singleton_right, succAfterRev_def, Finset.mem_filter]
        rintro ⟨_, _, h⟩; exact lt_irrefl _ h
      have hd₂ : Disjoint (succAfterRev v ∪ {v})
          (Finset.univ.filter fun z : Fin m → Bool ↦
            bitWeight z = bitWeight v ∧ toLex v < toLex z) := by
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, succAfterRev_def] at hz₁ hz₂
        rcases hz₁ with ⟨_, hlt⟩ | rfl
        · exact lt_asymm hlt hz₂.2
        · exact lt_irrefl _ hz₂.2
      rw [hpart, Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁,
        Finset.card_singleton]
    have hidx' := idxOf_revLexWeightList v
    omega
  rw [hprec]
  exact card_succAfterRev_add_idxOf_add_one v

/-- Prepending `10` onto `u` relates `#(succAfterRev (10u))` to `#(precBeforeLex (bitCompl u))`.
-/
theorem card_succAfterRev_prependBit_true_false {n : ℕ} (hn : 2 ≤ n) (u : Fin (n - 2) → Bool) :
    (succAfterRev (prependBit (by omega) true (prependBit (by omega) false u))).card +
        (precBeforeLex (bitCompl u)).card + 1 =
      2 * (n - 2).choose (bitWeight u) + (n - 2).choose (bitWeight u + 1) := by
  have h1 := card_succAfterRev_prependBit_true (by omega : 1 ≤ n) (prependBit (by omega) false u)
  have h2 := card_succAfterRev_prependBit_false (by omega : 1 ≤ n - 1) u
  have hwt : bitWeight (prependBit (by omega : 1 ≤ n - 1) false u) + 1 = bitWeight u + 1 := by
    rw [bitWeight_prependBit, Bool.toNat_false, zero_add]
  have hpas : (n - 1).choose (bitWeight u + 1) =
      (n - 2).choose (bitWeight u) + (n - 2).choose (bitWeight u + 1) := by
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    rw [hn1, Nat.choose_succ_succ]
  have hcomp := card_succAfterRev_add_card_precBeforeLex_bitCompl u
  rw [h1, h2, hwt, hpas]
  omega

/-- Prepending `10` onto `u` relates `#(precBeforeLex (10u))` to `#(succAfterRev (bitCompl u))`. -/
theorem card_precBeforeLex_prependBit_true_false {n : ℕ} (hn : 2 ≤ n) (u : Fin (n - 2) → Bool) :
    (precBeforeLex (prependBit (by omega) true (prependBit (by omega) false u))).card +
        (succAfterRev (bitCompl u)).card + 1 =
      2 * (n - 2).choose (bitWeight u) + (n - 2).choose (bitWeight u + 1) := by
  have h := card_succAfterRev_prependBit_true_false hn u
  simpa only [succAfterRev_eq_precBeforeLex] using h

end PrefixAndComplement

end Papers.arxiv_2507_21908
