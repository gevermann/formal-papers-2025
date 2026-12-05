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

public import PaperLib.Combinatorics.SimpleGraph.HammingBurning
public import PaperLib.Combinatorics.SimpleGraph.Strength
public import Papers.arxiv_2507_21908.BitstringOrder

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Known Lower and Upper Bounds on the Strength of the Hypercube

This module formalizes the prior bounds on $\mathrm{str}(Q_n)$ cited in Section 1 of Huggan,
Messinger, and Pearson (`arXiv:2507.21908`), proved under standard Lean axioms on
`SimpleGraph.hypercubeGraph n` and `SimpleGraph.strength`:

1. **Ichishima, Muntaner-Batle, and Oshima (2018)**: exact values $\mathrm{str}(Q_1) = 3$ and
   $\mathrm{str}(Q_2) = 6$, and for all $n \ge 3$ the two-sided bound
   $2^n + n \le \mathrm{str}(Q_n) \le 2^n + 2^{n-2} + 1$ (using a 4-block parity-prefix ordering).
2. **Gao, Lau, and Shiu (2021)**: $K_{2,3}$-freeness and triangle-to-$K_{2,2}$-neighborhood
   bounds on $Q_n$ yielding exact values $\mathrm{str}(Q_3) = 11$, $\mathrm{str}(Q_4) = 21$,
   $\mathrm{str}(Q_5) = 40$, the linear-excess lower bound $2^n + 4n - 12 \le \mathrm{str}(Q_n)$ for
   $5 \le n \le 9$, and the quadratic-excess lower bound
   $2^n + \lfloor n^2 / 4 \rfloor + 4 \le \mathrm{str}(Q_n)$ for all $n \ge 10$.

## Main declarations

- `Papers.arxiv_2507_21908.strength_hypercubeGraph_one`,
  `Papers.arxiv_2507_21908.strength_hypercubeGraph_two`,
  `Papers.arxiv_2507_21908.strength_hypercubeGraph_ge_two_pow_add`,
  `Papers.arxiv_2507_21908.strength_hypercubeGraph_le_ichishima`,
  `Papers.arxiv_2507_21908.ichishima_hypercube_strength`.
- `Papers.arxiv_2507_21908.hypercubeGraph_commonNeighbors_card_le_two`,
  `Papers.arxiv_2507_21908.strength_hypercubeGraph_three`,
  `Papers.arxiv_2507_21908.strength_hypercubeGraph_four`,
  `Papers.arxiv_2507_21908.strength_hypercubeGraph_five`,
  `Papers.arxiv_2507_21908.strength_hypercubeGraph_ge_four_mul_sub`,
  `Papers.arxiv_2507_21908.strength_hypercubeGraph_ge_sq_div_four`,
  `Papers.arxiv_2507_21908.gaoLauShiu_hypercube_strength`.

## Source correspondence

Corresponds to `Strength_MessingerHuggan.tex` (`arXiv:2507.21908`,
Section 1):
- `\label{Hyper}`: `ichishima_hypercube_strength` (and its component results
  `strength_hypercubeGraph_one`, `strength_hypercubeGraph_two`,
  `strength_hypercubeGraph_ge_two_pow_add`, `strength_hypercubeGraph_le_ichishima`).
- `\label{G.L.S.2021}`: `gaoLauShiu_hypercube_strength` (and its component results
  `strength_hypercubeGraph_three`, `strength_hypercubeGraph_four`, `strength_hypercubeGraph_five`,
  `strength_hypercubeGraph_ge_four_mul_sub`, `strength_hypercubeGraph_ge_sq_div_four`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_21908

open Finset SimpleGraph
open scoped Papers.arxiv_2507_21908

/-! ### 1. Exact Small Values and Ichishima et al. (2018) Bounds -/

section IchishimaBounds

/-- The $1$-dimensional hypercube $Q_1$ has strength `3`. -/
theorem strength_hypercubeGraph_one : (hypercubeGraph 1).strength = 3 := by
  have htop : hypercubeGraph 1 = ⊤ := by
    ext x y
    simp only [hypercubeGraph_adj, top_adj, ne_eq, funext_iff]
    refine ⟨fun ⟨_, hne, _⟩ h ↦ hne (h _), fun h ↦ ⟨0, fun heq ↦ h fun i ↦ ?_, fun j hj ↦ ?_⟩⟩
    · rw [Fin.eq_zero i]; exact heq
    · exact absurd (Fin.eq_zero j) hj
  rw [htop, strength_top (by simp)]
  simp

/-- The $2$-dimensional hypercube $Q_2$ has strength `6`. -/
theorem strength_hypercubeGraph_two : (hypercubeGraph 2).strength = 6 :=
  hypercubeGraphTwoIsoCycleGraphFour.strength_eq.trans strength_cycleGraph_four

/-- Degree lower bound on hypercube strength: $2^n + n \le \mathrm{str}(Q_n)$ for all $n \ge 1$.
-/
theorem strength_hypercubeGraph_ge_two_pow_add {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n + n ≤ (hypercubeGraph n).strength := by
  have h := (isRegularOfDegree_hypercubeGraph n).card_add_degree_le_strength hn
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

private lemma card_filter_even_bitWeight (m : ℕ) (hm : 1 ≤ m) :
    #(Finset.univ.filter fun t : Fin m → Bool ↦ Even (bitWeight t)) = 2 ^ (m - 1) := by
  have hpart :
      (Finset.univ.filter fun t : Fin m → Bool ↦ Even (bitWeight t)) =
        ((Finset.range (m + 1)).filter Even).biUnion
          fun r ↦ Finset.univ.filter fun t : Fin m → Bool ↦ bitWeight t = r := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨fun he ↦ ⟨bitWeight t, ⟨Nat.lt_succ_of_le (bitWeight_le t), he⟩, rfl⟩, ?_⟩
    rintro ⟨r, ⟨_, hr⟩, htr⟩
    exact htr ▸ hr
  rw [hpart, Finset.card_biUnion]
  · simp_rw [card_filter_bitWeight_eq]
    exact sum_filter_even_choose hm
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    exact hne (ht₁.symm.trans ht₂)

private lemma card_filter_odd_bitWeight (m : ℕ) (hm : 1 ≤ m) :
    #(Finset.univ.filter fun t : Fin m → Bool ↦ Odd (bitWeight t)) = 2 ^ (m - 1) := by
  have hsplit := Finset.card_filter_add_card_filter_not (fun t : Fin m → Bool ↦ Even (bitWeight t))
    (s := Finset.univ)
  have hodd :
      (Finset.univ.filter fun t : Fin m → Bool ↦ ¬ Even (bitWeight t)) =
        Finset.univ.filter fun t : Fin m → Bool ↦ Odd (bitWeight t) := by
    ext t; simp [Nat.not_even_iff_odd]
  rw [hodd, card_filter_even_bitWeight m hm, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at hsplit
  have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [pow_succ]; ring
  omega

/-- Upper bound on hypercube strength: $\mathrm{str}(Q_n) \le 2^n + 2^{n-2} + 1$ for all
$n \ge 2$. -/
theorem strength_hypercubeGraph_le_ichishima {n : ℕ} (hn : 2 ≤ n) :
    (hypercubeGraph n).strength ≤ 2 ^ n + 2 ^ (n - 2) + 1 := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hnm : 1 ≤ n - 1 := by omega
  let m : ℕ := 2 ^ (n - 2)
  have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
  have hpow_pred : 2 ^ (n - 1) = 2 * m := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    dsimp only [m]; ring
  have hpow_n : 2 ^ n = 4 * m := by
    rw [show n = (n - 2) + 2 by omega, pow_add]
    dsimp only [m]; ring
  let T0 := { t : Fin (n - 1) → Bool // Even (bitWeight t) }
  let T1 := { t : Fin (n - 1) → Bool // Odd (bitWeight t) }
  have hcard0 : Fintype.card T0 = m := by
    rw [Fintype.card_subtype]
    simpa [m, show n - 1 - 1 = n - 2 by omega] using card_filter_even_bitWeight (n - 1) hnm
  have hcard1 : Fintype.card T1 = m := by
    rw [Fintype.card_subtype]
    simpa [m, show n - 1 - 1 = n - 2 by omega] using card_filter_odd_bitWeight (n - 1) hnm
  let e0 : T0 ≃ Fin m := Fintype.equivFinOfCardEq hcard0
  let e1 : T1 ≃ Fin m := Fintype.equivFinOfCardEq hcard1
  let idx0 : (Fin (n - 1) → Bool) → ℕ :=
    fun t ↦ if h : Even (bitWeight t) then (e0 ⟨t, h⟩).1 else 0
  let idx1 : (Fin (n - 1) → Bool) → ℕ :=
    fun t ↦ if h : Odd (bitWeight t) then (e1 ⟨t, h⟩).1 else 0
  have hidx0_lt : ∀ t, idx0 t < m := fun t ↦ by
    dsimp only [idx0]
    split_ifs with h
    · exact (e0 ⟨t, h⟩).isLt
    · exact hm_pos
  have hidx1_lt : ∀ t, idx1 t < m := fun t ↦ by
    dsimp only [idx1]
    split_ifs with h
    · exact (e1 ⟨t, h⟩).isLt
    · exact hm_pos
  have hidx0_inj : ∀ {t₁ t₂}, Even (bitWeight t₁) → Even (bitWeight t₂) →
      idx0 t₁ = idx0 t₂ → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ heq
    dsimp only [idx0] at heq
    simp only [h₁, h₂, dite_true] at heq
    exact congrArg Subtype.val (e0.injective (Fin.ext heq))
  have hidx1_inj : ∀ {t₁ t₂}, Odd (bitWeight t₁) → Odd (bitWeight t₂) →
      idx1 t₁ = idx1 t₂ → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ heq
    dsimp only [idx1] at heq
    simp only [h₁, h₂, dite_true] at heq
    exact congrArg Subtype.val (e1.injective (Fin.ext heq))
  have hwt_split : ∀ x : Fin n → Bool,
      bitWeight x = (x ⟨0, hn1⟩).toNat + bitWeight (tailBits hn1 x) := by
    intro x
    conv_lhs => rw [← prependBit_tailBits hn1 x]
    rw [bitWeight_prependBit]
  let f : (Fin n → Bool) → ℕ := fun x ↦
    if Odd (bitWeight x) then
      if x ⟨0, hn1⟩ = false then idx1 (tailBits hn1 x) + 1
      else m + idx0 (tailBits hn1 x) + 1
    else
      if x ⟨0, hn1⟩ = true then 2 * m + idx1 (tailBits hn1 x) + 1
      else 4 * m - idx0 (tailBits hn1 x)
  have hf_maps : ∀ x : Fin n → Bool, f x ∈ Set.Icc 1 (Nat.card (Fin n → Bool)) := by
    intro x
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hpow_n]
    have h0 := hidx0_lt (tailBits hn1 x)
    have h1 := hidx1_lt (tailBits hn1 x)
    dsimp only [f]
    split_ifs <;> refine ⟨?_, ?_⟩ <;> omega
  have hf_fo : ∀ {z}, z ⟨0, hn1⟩ = false → Odd (bitWeight (tailBits hn1 z)) →
      f z = idx1 (tailBits hn1 z) + 1 := by
    intro z hz0 htz
    have hz_odd : Odd (bitWeight z) := by
      rw [hwt_split z, hz0, Bool.toNat_false, zero_add]; exact htz
    dsimp only [f]
    simp [hz_odd, hz0]
  have hf_te : ∀ {z}, z ⟨0, hn1⟩ = true → Even (bitWeight (tailBits hn1 z)) →
      f z = m + idx0 (tailBits hn1 z) + 1 := by
    intro z hz0 htz
    have hz_odd : Odd (bitWeight z) := by
      rw [hwt_split z, hz0, Bool.toNat_true, add_comm]; exact htz.add_one
    dsimp only [f]
    simp [hz_odd, hz0]
  have hf_to : ∀ {z}, z ⟨0, hn1⟩ = true → Odd (bitWeight (tailBits hn1 z)) →
      f z = 2 * m + idx1 (tailBits hn1 z) + 1 := by
    intro z hz0 htz
    have hz_even : ¬ Odd (bitWeight z) := by
      rw [hwt_split z, hz0, Bool.toNat_true, add_comm]
      exact Nat.not_odd_iff_even.mpr htz.add_one
    dsimp only [f]
    simp [hz_even, hz0]
  have hf_fe : ∀ {z}, z ⟨0, hn1⟩ = false → Even (bitWeight (tailBits hn1 z)) →
      f z = 4 * m - idx0 (tailBits hn1 z) := by
    intro z hz0 htz
    have hz_even : ¬ Odd (bitWeight z) := by
      rw [hwt_split z, hz0, Bool.toNat_false, zero_add]
      exact Nat.not_odd_iff_even.mpr htz
    dsimp only [f]
    simp [hz_even, hz0]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hx_tail : tailBits hn1 x = tailBits hn1 y ∧ x ⟨0, hn1⟩ = y ⟨0, hn1⟩ := by
      have h0x := hidx0_lt (tailBits hn1 x)
      have h1x := hidx1_lt (tailBits hn1 x)
      have h0y := hidx0_lt (tailBits hn1 y)
      have h1y := hidx1_lt (tailBits hn1 y)
      cases hx0 : x ⟨0, hn1⟩ <;> cases hy0 : y ⟨0, hn1⟩ <;>
        rcases Nat.even_or_odd (bitWeight (tailBits hn1 x)) with htx | htx <;>
        rcases Nat.even_or_odd (bitWeight (tailBits hn1 y)) with hty | hty
      · rw [hf_fe hx0 htx, hf_fe hy0 hty] at hxy
        exact ⟨hidx0_inj htx hty (by omega), rfl⟩
      · rw [hf_fe hx0 htx, hf_fo hy0 hty] at hxy; omega
      · rw [hf_fo hx0 htx, hf_fe hy0 hty] at hxy; omega
      · rw [hf_fo hx0 htx, hf_fo hy0 hty] at hxy
        exact ⟨hidx1_inj htx hty (by omega), rfl⟩
      · rw [hf_fe hx0 htx, hf_te hy0 hty] at hxy; omega
      · rw [hf_fe hx0 htx, hf_to hy0 hty] at hxy; omega
      · rw [hf_fo hx0 htx, hf_te hy0 hty] at hxy; omega
      · rw [hf_fo hx0 htx, hf_to hy0 hty] at hxy; omega
      · rw [hf_te hx0 htx, hf_fe hy0 hty] at hxy; omega
      · rw [hf_te hx0 htx, hf_fo hy0 hty] at hxy; omega
      · rw [hf_to hx0 htx, hf_fe hy0 hty] at hxy; omega
      · rw [hf_to hx0 htx, hf_fo hy0 hty] at hxy; omega
      · rw [hf_te hx0 htx, hf_te hy0 hty] at hxy
        exact ⟨hidx0_inj htx hty (by omega), rfl⟩
      · rw [hf_te hx0 htx, hf_to hy0 hty] at hxy; omega
      · rw [hf_to hx0 htx, hf_te hy0 hty] at hxy; omega
      · rw [hf_to hx0 htx, hf_to hy0 hty] at hxy
        exact ⟨hidx1_inj htx hty (by omega), rfl⟩
    rw [← prependBit_tailBits hn1 x, ← prependBit_tailBits hn1 y, hx_tail.1, hx_tail.2]
  have hf_ord : IsVertexOrdering (Fin n → Bool) f := by
    rw [isVertexOrdering_iff]
    refine ⟨fun x _ ↦ hf_maps x, fun x _ y _ hxy ↦ hf_inj hxy, fun k hk ↦ ?_⟩
    have hcard : Nat.card (Fin n → Bool) = 2 ^ n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have himg : Finset.univ.image f = Finset.Icc 1 (2 ^ n) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro r hr
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
        rw [Finset.mem_Icc]
        simpa [hcard] using hf_maps x
      · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Nat.card_Icc]
        omega
    rw [hcard, Set.mem_Icc, ← Finset.mem_Icc, ← himg, Finset.mem_image] at hk
    obtain ⟨x, _, hx⟩ := hk
    exact ⟨x, Set.mem_univ _, hx⟩
  refine (hypercubeGraph n).strength_le_orderingStrength hf_ord |>.trans
    (orderingStrength_le_iff.mpr fun u v huv ↦ ?_)
  have hadj_sum : ∀ a b : Fin n → Bool, (hypercubeGraph n).Adj a b →
      Odd (bitWeight a) → f a + f b ≤ 2 ^ n + 2 ^ (n - 2) + 1 := by
    intro a b hab ha_odd
    have hb_even : ¬ Odd (bitWeight b) :=
      Nat.not_odd_iff_even.mpr (even_bitWeight_of_adj_of_odd hab ha_odd).1
    have h1a := hidx1_lt (tailBits hn1 a)
    have h0a := hidx0_lt (tailBits hn1 a)
    have h1b := hidx1_lt (tailBits hn1 b)
    have h0b := hidx0_lt (tailBits hn1 b)
    rw [hpow_n]
    change f a + f b ≤ 4 * m + m + 1
    by_cases ha0 : a ⟨0, hn1⟩ = false
    · have hfa : f a ≤ m := by
        dsimp only [f]
        simp only [ha_odd, ite_true, ha0]
        omega
      have hfb : f b ≤ 4 * m := by
        have := (hf_maps b).2
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          hpow_n] at this
        exact this
      omega
    · have ha1 : a ⟨0, hn1⟩ = true := Bool.eq_true_of_not_eq_false ha0
      by_cases hb0 : b ⟨0, hn1⟩ = true
      · have hfa : f a ≤ 2 * m := by
          dsimp only [f]
          simp [ha_odd, ha0]
          omega
        have hfb : f b ≤ 3 * m := by
          dsimp only [f]
          simp [hb_even, hb0]
          omega
        omega
      · have hb1 : b ⟨0, hn1⟩ = false := Bool.eq_false_of_not_eq_true hb0
        have htail : tailBits hn1 a = tailBits hn1 b := by
          obtain ⟨i, hne, heq⟩ := hab
          have hi0 : i = ⟨0, hn1⟩ := by
            by_contra hne0
            have hc : true = false := ha1.symm.trans ((heq ⟨0, hn1⟩ (Ne.symm hne0)).trans hb1)
            exact Bool.false_ne_true hc.symm
          subst hi0
          ext j
          exact heq ⟨j.1 + 1, by omega⟩ (fun h ↦ by have := Fin.mk.inj h; omega)
        have hfa : f a = m + idx0 (tailBits hn1 a) + 1 := by
          dsimp only [f]
          simp [ha_odd, ha0]
        have hfb : f b = 4 * m - idx0 (tailBits hn1 b) := by
          dsimp only [f]
          simp [hb_even, hb0]
        rw [hfa, hfb, htail]
        omega
  rcases Nat.even_or_odd (bitWeight u) with hu_even | hu_odd
  · have hv_odd : Odd (bitWeight v) := by
      rcases bitWeight_adj_eq_add_or_sub huv with h | h
      · rw [h] at hu_even
        exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hu_even)
      · rw [h]; exact hu_even.add_one
    rw [add_comm]
    exact hadj_sum v u huv.symm hv_odd
  · exact hadj_sum u v huv hu_odd

/-- **Ichishima, Muntaner-Batle, and Oshima (2018)**: exact values for $n \in \{1, 2\}$ and
two-sided bounds $2^n + n \le \mathrm{str}(Q_n) \le 2^n + 2^{n-2} + 1$ for every $n \ge 3$. -/
theorem ichishima_hypercube_strength :
    (hypercubeGraph 1).strength = 3 ∧
      (hypercubeGraph 2).strength = 6 ∧
      ∀ n : ℕ, 3 ≤ n →
        2 ^ n + n ≤ (hypercubeGraph n).strength ∧
          (hypercubeGraph n).strength ≤ 2 ^ n + 2 ^ (n - 2) + 1 :=
  ⟨strength_hypercubeGraph_one, strength_hypercubeGraph_two,
    fun _ hn ↦ ⟨strength_hypercubeGraph_ge_two_pow_add (by omega),
      strength_hypercubeGraph_le_ichishima (by omega)⟩⟩

end IchishimaBounds

/-! ### 2. Gao, Lau, and Shiu (2021) Lower Bounds and Exact Strengths for $Q_3, Q_4, Q_5$ -/

section GaoLauShiuBounds

/-- Any two distinct vertices in `hypercubeGraph n` have at most `2` common neighbors ($Q_n$ is
$K_{2,3}$-free). -/
theorem hypercubeGraph_commonNeighbors_card_le_two {n : ℕ} (a b : Fin n → Bool) (hab : a ≠ b) :
    ((hypercubeGraph n).neighborFinset a ∩ (hypercubeGraph n).neighborFinset b).card ≤ 2 := by
  by_cases hne :
      ((hypercubeGraph n).neighborFinset a ∩ (hypercubeGraph n).neighborFinset b).Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw₀
    have hdist : hammingDist a b ≤ 2 := by
      have htri := hammingDist_triangle a w₀ b
      rw [hypercubeGraph_adj_iff_hammingDist_eq_one.mp hw₀.1,
        hypercubeGraph_adj_iff_hammingDist_eq_one.mp hw₀.2.symm] at htri
      exact htri
    have hsub :
        (hypercubeGraph n).neighborFinset a ∩ (hypercubeGraph n).neighborFinset b ⊆
          (Finset.univ.filter fun i : Fin n ↦ a i ≠ b i).image
            fun i ↦ Function.update a i (!a i) := by
      intro w hw
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
      obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hw.1
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
      intro hai
      obtain ⟨j, hjb, heq⟩ := hw.2
      by_cases hij : j = i
      · subst hij
        have hrest : ∀ k : Fin n, a k = b k := fun k ↦ by
          by_cases hk : k = j
          · exact hk ▸ hai
          · exact (Function.update_of_ne hk (!a j) a).symm.trans (heq k hk).symm
        exact hab (funext hrest)
      · have hwi : Function.update a i (!a i) i = b i := (heq i (Ne.symm hij)).symm
        rw [Function.update_self, hai] at hwi
        exact Bool.not_ne_self (b i) hwi
    refine (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans ?_)
    simpa only [hammingDist] using hdist
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private lemma hammingDist_eq_two_of_commonNeighbor {n : ℕ} {a b w : Fin n → Bool}
    (hab : a ≠ b) (ha : (hypercubeGraph n).Adj a w) (hb : (hypercubeGraph n).Adj b w) :
    hammingDist a b = 2 := by
  have hle : hammingDist a b ≤ 2 := by
    have htri := hammingDist_triangle a w b
    rw [hypercubeGraph_adj_iff_hammingDist_eq_one.mp ha,
      hypercubeGraph_adj_iff_hammingDist_eq_one.mp hb.symm] at htri
    exact htri
  have hne0 : hammingDist a b ≠ 0 := fun h ↦ hab (hammingDist_eq_zero.mp h)
  have hne1 : hammingDist a b ≠ 1 := by
    intro h1
    have hadj : (hypercubeGraph n).Adj a b := hypercubeGraph_adj_iff_hammingDist_eq_one.mpr h1
    rcases bitWeight_adj_eq_add_or_sub hadj with h | h
    · rcases bitWeight_adj_eq_add_or_sub ha with ha1 | ha1 <;>
        rcases bitWeight_adj_eq_add_or_sub hb with hb1 | hb1 <;> omega
    · rcases bitWeight_adj_eq_add_or_sub ha with ha1 | ha1 <;>
        rcases bitWeight_adj_eq_add_or_sub hb with hb1 | hb1 <;> omega
  omega

private lemma triangle_commonNeighbor_of_pairwise_commonNeighbor {n : ℕ} {a b c : Fin n → Bool}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwab : ((hypercubeGraph n).neighborFinset a ∩ (hypercubeGraph n).neighborFinset b).Nonempty)
    (hwac : ((hypercubeGraph n).neighborFinset a ∩ (hypercubeGraph n).neighborFinset c).Nonempty)
    (hwbc : ((hypercubeGraph n).neighborFinset b ∩ (hypercubeGraph n).neighborFinset c).Nonempty) :
    ∃ w : Fin n → Bool,
      (hypercubeGraph n).Adj w a ∧ (hypercubeGraph n).Adj w b ∧ (hypercubeGraph n).Adj w c := by
  obtain ⟨u₁, hu₁⟩ := hwab
  obtain ⟨u₂, hu₂⟩ := hwac
  obtain ⟨u₃, hu₃⟩ := hwbc
  rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hu₁ hu₂ hu₃
  have hd_ab : hammingDist b a = 2 := by
    rw [hammingDist_comm]; exact hammingDist_eq_two_of_commonNeighbor hab hu₁.1 hu₁.2
  have hd_ac : hammingDist c a = 2 := by
    rw [hammingDist_comm]; exact hammingDist_eq_two_of_commonNeighbor hac hu₂.1 hu₂.2
  have hd_bc : hammingDist b c = 2 := hammingDist_eq_two_of_commonNeighbor hbc hu₃.1 hu₃.2
  let Sb : Finset (Fin n) := Finset.univ.filter fun k ↦ b k ≠ a k
  let Sc : Finset (Fin n) := Finset.univ.filter fun k ↦ c k ≠ a k
  have hSb : Sb.card = 2 := by simpa [Sb, hammingDist] using hd_ab
  have hSc : Sc.card = 2 := by simpa [Sc, hammingDist] using hd_ac
  have hsymm : symmDiff Sb Sc = Finset.univ.filter fun k ↦ b k ≠ c k := by
    ext k
    simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and, Sb, Sc]
    cases a k <;> cases b k <;> cases c k <;> decide
  have hsymm_card : (symmDiff Sb Sc).card = 2 := by
    rw [hsymm]
    simpa [hammingDist] using hd_bc
  have hpart_b : (Sb \ Sc).card + (Sb ∩ Sc).card = 2 := by
    rw [Finset.card_sdiff_add_card_inter, hSb]
  have hpart_c : (Sc \ Sb).card + (Sb ∩ Sc).card = 2 := by
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, hSc]
  have hunion : (symmDiff Sb Sc).card = (Sb \ Sc).card + (Sc \ Sb).card := by
    rw [symmDiff_def]
    exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  have hinter_pos : 0 < (Sb ∩ Sc).card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hinter_pos
  have hpSb : p ∈ Sb := (Finset.mem_inter.mp hp).1
  have hpSc : p ∈ Sc := (Finset.mem_inter.mp hp).2
  let w : Fin n → Bool := Function.update a p (!a p)
  refine ⟨w, (adj_hypercubeGraph_update a p (Bool.not_ne_self _)).symm, ?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun k ↦ w k ≠ b k) = Sb.erase p := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Sb, w]
      by_cases hkp : k = p
      · subst hkp
        have hba : b k ≠ a k := (Finset.mem_filter.mp hpSb).2
        cases ha_k : a k <;> cases hb_k : b k <;> simp_all
      · simp [hkp, ne_comm]
    rw [hypercubeGraph_adj_iff_hammingDist_eq_one, hammingDist, hfilt,
      Finset.card_erase_of_mem hpSb, hSb]
  · have hfilt : (Finset.univ.filter fun k ↦ w k ≠ c k) = Sc.erase p := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Sc, w]
      by_cases hkp : k = p
      · subst hkp
        have hca : c k ≠ a k := (Finset.mem_filter.mp hpSc).2
        cases ha_k : a k <;> cases hc_k : c k <;> simp_all
      · simp [hkp, ne_comm]
    rw [hypercubeGraph_adj_iff_hammingDist_eq_one, hammingDist, hfilt,
      Finset.card_erase_of_mem hpSc, hSc]

private lemma card_biUnion_neighborFinset_hypercubeGraph_excess {n : ℕ}
    (A : Finset (Fin n → Bool)) :
    let N := A.biUnion fun a ↦ (hypercubeGraph n).neighborFinset a
    let dA := fun w ↦ (A.filter fun a ↦ (hypercubeGraph n).Adj w a).card
    let P := A.offDiag.filter fun p ↦
      ((hypercubeGraph n).neighborFinset p.1 ∩ (hypercubeGraph n).neighborFinset p.2).Nonempty
    let N3 := N.filter fun w ↦ dA w = 3
    let N4 := N.filter fun w ↦ 4 ≤ dA w
    (∑ w ∈ N, (dA w - 1)) + N.card = A.card * n ∧
      (∑ w ∈ N, (dA w - 1)) + N3.card + 3 * N4.card ≤ P.card := by
  intro N dA P N3 N4
  have hdA_pos : ∀ w ∈ N, 1 ≤ dA w := by
    intro w hw
    obtain ⟨a, haA, haw⟩ := Finset.mem_biUnion.mp hw
    exact Finset.card_pos.mpr
      ⟨a, Finset.mem_filter.mpr ⟨haA, ((mem_neighborFinset _ a w).mp haw).symm⟩⟩
  have hsum_deg : ∑ w ∈ N, dA w = A.card * n := by
    have hdouble :
        ∑ w ∈ N, ∑ a ∈ A, (if (hypercubeGraph n).Adj w a then 1 else 0) =
          ∑ a ∈ A, ∑ w ∈ N, (if (hypercubeGraph n).Adj w a then 1 else 0) :=
      Finset.sum_comm
    have hlhs : ∑ w ∈ N, dA w =
        ∑ w ∈ N, ∑ a ∈ A, (if (hypercubeGraph n).Adj w a then 1 else 0) :=
      Finset.sum_congr rfl fun w _ ↦ by simp only [dA, Finset.card_filter]
    have hrhs : ∑ a ∈ A, ∑ w ∈ N, (if (hypercubeGraph n).Adj w a then 1 else 0) = A.card * n := by
      calc
        ∑ a ∈ A, ∑ w ∈ N, (if (hypercubeGraph n).Adj w a then 1 else 0)
          = ∑ a ∈ A, ((hypercubeGraph n).neighborFinset a).card := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [← Finset.card_filter]
            congr 1
            ext w
            simp only [Finset.mem_filter, Finset.mem_biUnion, mem_neighborFinset, N]
            exact ⟨fun ⟨_, hwa⟩ ↦ hwa.symm, fun haw ↦ ⟨⟨a, ha, haw⟩, haw.symm⟩⟩
        _ = ∑ _a ∈ A, n := Finset.sum_congr rfl fun a _ ↦
            (card_neighborFinset_eq_degree (G := hypercubeGraph n) (v := a)).trans
              (degree_hypercubeGraph a)
        _ = A.card * n := by rw [Finset.sum_const, smul_eq_mul]
    rw [hlhs, hdouble, hrhs]
  have hsum_excess : (∑ w ∈ N, (dA w - 1)) + N.card = A.card * n := by
    have h1 : (∑ w ∈ N, (dA w - 1)) + N.card = ∑ w ∈ N, ((dA w - 1) + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1, ← hsum_deg]
    refine Finset.sum_congr rfl fun w hw ↦ Nat.sub_add_cancel (hdA_pos w hw)
  have hpair : ∑ w ∈ N, dA w * (dA w - 1) ≤ 2 * P.card := by
    have hlhs :
        ∑ w ∈ N, dA w * (dA w - 1) =
          ∑ w ∈ N, (A.offDiag.filter fun p ↦
            (hypercubeGraph n).Adj w p.1 ∧ (hypercubeGraph n).Adj w p.2).card := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      let S := A.filter fun a ↦ (hypercubeGraph n).Adj w a
      have hoff : S.offDiag = A.offDiag.filter fun p ↦
          (hypercubeGraph n).Adj w p.1 ∧ (hypercubeGraph n).Adj w p.2 := by
        ext ⟨a, b⟩
        simp only [Finset.mem_offDiag, Finset.mem_filter, S]
        tauto
      rw [← hoff, Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hswap :
        ∑ w ∈ N, (A.offDiag.filter fun p ↦
            (hypercubeGraph n).Adj w p.1 ∧ (hypercubeGraph n).Adj w p.2).card =
          ∑ p ∈ A.offDiag, (N.filter fun w ↦
            (hypercubeGraph n).Adj w p.1 ∧ (hypercubeGraph n).Adj w p.2).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hrhs :
        ∑ p ∈ A.offDiag, (N.filter fun w ↦
            (hypercubeGraph n).Adj w p.1 ∧ (hypercubeGraph n).Adj w p.2).card ≤ 2 * P.card := by
      have hterm : ∀ p ∈ A.offDiag,
          (N.filter fun w ↦ (hypercubeGraph n).Adj w p.1 ∧ (hypercubeGraph n).Adj w p.2).card ≤
            if p ∈ P then 2 else 0 := by
        intro p hp
        have hsub : N.filter (fun w ↦ (hypercubeGraph n).Adj w p.1 ∧ (hypercubeGraph n).Adj w p.2) =
            (hypercubeGraph n).neighborFinset p.1 ∩ (hypercubeGraph n).neighborFinset p.2 := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, Finset.mem_biUnion, N]
          refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦
            ⟨⟨p.1, (Finset.mem_offDiag.mp hp).1, h1⟩, h1.symm, h2.symm⟩⟩
        rw [hsub]
        by_cases hpP : p ∈ P
        · simp only [hpP, ite_true]
          exact hypercubeGraph_commonNeighbors_card_le_two p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
        · simp only [hpP, ite_false]
          have hne : ¬ ((hypercubeGraph n).neighborFinset p.1 ∩
              (hypercubeGraph n).neighborFinset p.2).Nonempty := by
            intro h
            exact hpP (Finset.mem_filter.mpr ⟨hp, h⟩)
          rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      calc
        ∑ p ∈ A.offDiag, (N.filter fun w ↦
            (hypercubeGraph n).Adj w p.1 ∧ (hypercubeGraph n).Adj w p.2).card
          ≤ ∑ p ∈ A.offDiag, (if p ∈ P then 2 else 0) := Finset.sum_le_sum hterm
        _ = 2 * P.card := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
          ring
    rw [hlhs, hswap]
    exact hrhs
  have hcomb :
      2 * (∑ w ∈ N, (dA w - 1)) + 2 * N3.card + 6 * N4.card ≤ ∑ w ∈ N, dA w * (dA w - 1) := by
    have hN3 : N3.card = ∑ w ∈ N, (if dA w = 3 then 1 else 0) := by
      simp only [N3, Finset.card_filter]
    have hN4 : N4.card = ∑ w ∈ N, (if 4 ≤ dA w then 1 else 0) := by
      simp only [N4, Finset.card_filter]
    rw [hN3, hN4, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hw1 := hdA_pos w hw
    rcases Nat.lt_or_ge (dA w) 4 with hlt | hge
    · interval_cases hd : dA w <;> simp_all
    · have hneq3 : dA w ≠ 3 := by omega
      simp only [hneq3, ite_false, hge, ite_true, mul_one, mul_zero, add_zero]
      zify [hw1]
      nlinarith
  exact ⟨hsum_excess, by omega⟩

private lemma card_N3_of_N4_empty {n : ℕ} (A : Finset (Fin n → Bool))
    (hN4 : ∀ w ∈ A.biUnion fun a ↦ (hypercubeGraph n).neighborFinset a,
      (A.filter fun a ↦ (hypercubeGraph n).Adj w a).card ≤ 3) :
    let N := A.biUnion fun a ↦ (hypercubeGraph n).neighborFinset a
    let dA := fun w ↦ (A.filter fun a ↦ (hypercubeGraph n).Adj w a).card
    let P := A.offDiag.filter fun p ↦
      ((hypercubeGraph n).neighborFinset p.1 ∩ (hypercubeGraph n).neighborFinset p.2).Nonempty
    let N3 := N.filter fun w ↦ dA w = 3
    A.card.choose 3 ≤ N3.card + ((A.offDiag \ P).card * (A.card - 2)) / 2 := by
  intro N dA P N3
  let S : (Fin n → Bool) → Finset (Fin n → Bool) :=
    fun w ↦ A.filter fun a ↦ (hypercubeGraph n).Adj w a
  let good : Finset (Finset (Fin n → Bool)) :=
    (A.powersetCard 3).filter fun T ↦ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a, b) ∈ P
  let bad : Finset (Finset (Fin n → Bool)) :=
    (A.powersetCard 3).filter fun T ↦ ∃ p ∈ A.offDiag \ P, p.1 ∈ T ∧ p.2 ∈ T
  have hsub_union : A.powersetCard 3 ⊆ good ∪ bad := by
    intro T hT
    rw [Finset.mem_union]
    by_cases hgood : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a, b) ∈ P
    · exact Or.inl (Finset.mem_filter.mpr ⟨hT, hgood⟩)
    · push Not at hgood
      obtain ⟨a, haT, b, hbT, hab, habP⟩ := hgood
      have hTA := (Finset.mem_powersetCard.mp hT).1
      have hp : (a, b) ∈ A.offDiag \ P :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_offDiag.mpr ⟨hTA haT, hTA hbT, hab⟩, habP⟩
      exact Or.inr (Finset.mem_filter.mpr ⟨hT, ⟨(a, b), hp, haT, hbT⟩⟩)
  have hpow_le : A.card.choose 3 ≤ good.card + bad.card := by
    rw [← Finset.card_powersetCard 3 A]
    exact (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
  have hgood_le : good.card ≤ N3.card := by
    refine (Finset.card_le_card (s := good) (t := N3.image S) ?_).trans
      Finset.card_image_le
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨hTA, hT3⟩, hTP⟩ := hT
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
    have habP := (Finset.mem_filter.mp (hTP a (by simp) b (by simp) hab)).2
    have hacP := (Finset.mem_filter.mp (hTP a (by simp) c (by simp) hac)).2
    have hbcP := (Finset.mem_filter.mp (hTP b (by simp) c (by simp) hbc)).2
    obtain ⟨w, hwa, hwb, hwc⟩ := triangle_commonNeighbor_of_pairwise_commonNeighbor
      hab hac hbc habP hacP hbcP
    have hwN : w ∈ N := Finset.mem_biUnion.mpr
      ⟨a, hTA (by simp), (mem_neighborFinset _ a w).mpr hwa.symm⟩
    have hsub_Sw : ({a, b, c} : Finset (Fin n → Bool)) ⊆ S w := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      refine Finset.mem_filter.mpr ⟨hTA (by simp [hu]), ?_⟩
      rcases hu with rfl | rfl | rfl <;> assumption
    have hcard_ge : 3 ≤ (S w).card := by
      rw [← hT3]
      exact Finset.card_le_card hsub_Sw
    have hcard_le : (S w).card ≤ 3 := hN4 w hwN
    have hdAw : (S w).card = 3 := by omega
    have hSw_eq : S w = {a, b, c} :=
      (Finset.eq_of_subset_of_card_le hsub_Sw (by rw [hT3, hdAw])).symm
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwN, hdAw⟩, hSw_eq⟩
  have hbad_le : 2 * bad.card ≤ (A.offDiag \ P).card * (A.card - 2) := by
    have hleft : 2 * bad.card ≤
        ∑ T ∈ bad, ((A.offDiag \ P).filter fun q ↦ q.1 ∈ T ∧ q.2 ∈ T).card := by
      calc
        2 * bad.card = ∑ _T ∈ bad, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ T ∈ bad, ((A.offDiag \ P).filter fun q ↦ q.1 ∈ T ∧ q.2 ∈ T).card := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          obtain ⟨p, hp, hp1, hp2⟩ := (Finset.mem_filter.mp hT).2
          have hp_off := (Finset.mem_sdiff.mp hp).1
          have hp_notP := (Finset.mem_sdiff.mp hp).2
          have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp_off).2.2
          have hswap_mem : (p.2, p.1) ∈ A.offDiag \ P := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_offDiag.mpr
              ⟨(Finset.mem_offDiag.mp hp_off).2.1, (Finset.mem_offDiag.mp hp_off).1, hne.symm⟩,
              fun h ↦ hp_notP ?_⟩
            rw [Finset.mem_filter] at h ⊢
            refine ⟨hp_off, ?_⟩
            simpa only [Finset.inter_comm] using h.2
          have hpair_sub : ({p, (p.2, p.1)} : Finset _) ⊆
              (A.offDiag \ P).filter fun q ↦ q.1 ∈ T ∧ q.2 ∈ T := by
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hp, hp1, hp2⟩
            · exact Finset.mem_filter.mpr ⟨hswap_mem, hp2, hp1⟩
          have hne_pair : p ≠ (p.2, p.1) := fun h ↦ hne (congrArg Prod.fst h)
          simpa only [Finset.card_pair hne_pair] using Finset.card_le_card hpair_sub
    have hswap :
        ∑ T ∈ bad, ((A.offDiag \ P).filter fun q ↦ q.1 ∈ T ∧ q.2 ∈ T).card =
          ∑ q ∈ A.offDiag \ P, (bad.filter fun T ↦ q.1 ∈ T ∧ q.2 ∈ T).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hright :
        ∑ q ∈ A.offDiag \ P, (bad.filter fun T ↦ q.1 ∈ T ∧ q.2 ∈ T).card ≤
          (A.offDiag \ P).card * (A.card - 2) := by
      calc
        ∑ q ∈ A.offDiag \ P, (bad.filter fun T ↦ q.1 ∈ T ∧ q.2 ∈ T).card
          ≤ ∑ _q ∈ A.offDiag \ P, (A.card - 2) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hq_off := (Finset.mem_sdiff.mp hq).1
            obtain ⟨hq1, hq2, hqne⟩ := Finset.mem_offDiag.mp hq_off
            have himg_sub : bad.filter (fun T ↦ q.1 ∈ T ∧ q.2 ∈ T) ⊆
                (A \ {q.1, q.2}).image fun z ↦ {q.1, q.2, z} := by
              intro T hT
              rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hT
              obtain ⟨⟨⟨hTA, hT3⟩, _⟩, hq1T, hq2T⟩ := hT
              have hsub2 : ({q.1, q.2} : Finset (Fin n → Bool)) ⊆ T := by
                intro u hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl <;> assumption
              have hsdiff_pos : 0 < (T \ {q.1, q.2}).card := by
                rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hqne, hT3]
                omega
              obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
              rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
              refine Finset.mem_image.mpr ⟨z, Finset.mem_sdiff.mpr
                ⟨hTA hz.1, by simp [hz.2]⟩, ?_⟩
              have hsub3 : ({q.1, q.2, z} : Finset (Fin n → Bool)) ⊆ T := by
                intro u hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl
                · exact hq1T
                · exact hq2T
                · exact hz.1
              have hcard3 : ({q.1, q.2, z} : Finset (Fin n → Bool)).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · simp [Ne.symm hz.2.2]
                · simp [hqne, Ne.symm hz.2.1]
              exact Finset.eq_of_subset_of_card_le hsub3 (by rw [hcard3, hT3])
            have hcard_sdiff : (A \ {q.1, q.2}).card = A.card - 2 := by
              have hsubA : ({q.1, q.2} : Finset (Fin n → Bool)) ⊆ A := by
                intro u hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl <;> assumption
              rw [Finset.card_sdiff_of_subset hsubA, Finset.card_pair hqne]
            exact (Finset.card_le_card himg_sub).trans (Finset.card_image_le.trans hcard_sdiff.le)
        _ = (A.offDiag \ P).card * (A.card - 2) := by
          rw [Finset.sum_const, smul_eq_mul]
    omega
  omega

private lemma card_biUnion_neighborFinset_ge_four_mul_sub {n : ℕ}
    (A : Finset (Fin n → Bool)) (hA : A.card = 4) :
    4 * n - 9 ≤ (A.biUnion fun a ↦ (hypercubeGraph n).neighborFinset a).card := by
  have ⟨hsum, hbound⟩ := card_biUnion_neighborFinset_hypercubeGraph_excess A
  rw [hA] at hsum
  set N := A.biUnion fun a ↦ (hypercubeGraph n).neighborFinset a
  set dA := fun w ↦ (A.filter fun a ↦ (hypercubeGraph n).Adj w a).card
  set P := A.offDiag.filter fun p ↦
    ((hypercubeGraph n).neighborFinset p.1 ∩ (hypercubeGraph n).neighborFinset p.2).Nonempty
  set N3 := N.filter fun w ↦ dA w = 3
  set N4 := N.filter fun w ↦ 4 ≤ dA w
  have hP_le : P.card ≤ 12 := by
    have h1 := Finset.card_filter_le A.offDiag fun p ↦
      ((hypercubeGraph n).neighborFinset p.1 ∩ (hypercubeGraph n).neighborFinset p.2).Nonempty
    rw [Finset.offDiag_card, hA] at h1
    omega
  have hE_le : ∑ w ∈ N, (dA w - 1) ≤ 9 := by
    by_cases h4 : N4.Nonempty
    · have h1 := Finset.card_pos.mpr h4
      omega
    · have h4le : ∀ w ∈ N, dA w ≤ 3 := by
        intro w hw
        by_contra hlt
        push Not at hlt
        exact h4 ⟨w, Finset.mem_filter.mpr ⟨hw, hlt⟩⟩
      by_cases hP : P.card ≤ 9
      · omega
      · have htri := card_N3_of_N4_empty A h4le
        have hsd : (A.offDiag \ P).card = 12 - P.card := by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.offDiag_card, hA]
        change A.card.choose 3 ≤ N3.card + ((A.offDiag \ P).card * (A.card - 2)) / 2 at htri
        have hch : (4 : ℕ).choose 3 = 4 := by decide
        rw [hA, hsd, hch] at htri
        omega
  omega

private lemma card_biUnion_neighborFinset_ge_five_mul_sub {n : ℕ}
    (A : Finset (Fin n → Bool)) (hA : A.card = 5) :
    5 * n - 17 ≤ (A.biUnion fun a ↦ (hypercubeGraph n).neighborFinset a).card := by
  have ⟨hsum, hbound⟩ := card_biUnion_neighborFinset_hypercubeGraph_excess A
  rw [hA] at hsum
  set N := A.biUnion fun a ↦ (hypercubeGraph n).neighborFinset a
  set dA := fun w ↦ (A.filter fun a ↦ (hypercubeGraph n).Adj w a).card
  set P := A.offDiag.filter fun p ↦
    ((hypercubeGraph n).neighborFinset p.1 ∩ (hypercubeGraph n).neighborFinset p.2).Nonempty
  set N3 := N.filter fun w ↦ dA w = 3
  set N4 := N.filter fun w ↦ 4 ≤ dA w
  have hP_le : P.card ≤ 20 := by
    have h1 := Finset.card_filter_le A.offDiag fun p ↦
      ((hypercubeGraph n).neighborFinset p.1 ∩ (hypercubeGraph n).neighborFinset p.2).Nonempty
    rw [Finset.offDiag_card, hA] at h1
    omega
  have hE_le : ∑ w ∈ N, (dA w - 1) ≤ 17 := by
    by_cases h4 : N4.Nonempty
    · have h1 := Finset.card_pos.mpr h4
      omega
    · have h4le : ∀ w ∈ N, dA w ≤ 3 := by
        intro w hw
        by_contra hlt
        push Not at hlt
        exact h4 ⟨w, Finset.mem_filter.mpr ⟨hw, hlt⟩⟩
      by_cases hP : P.card ≤ 17
      · omega
      · have htri := card_N3_of_N4_empty A h4le
        have hsd : (A.offDiag \ P).card = 20 - P.card := by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.offDiag_card, hA]
        change A.card.choose 3 ≤ N3.card + ((A.offDiag \ P).card * (A.card - 2)) / 2 at htri
        have hch : (5 : ℕ).choose 3 = 10 := by decide
        rw [hA, hsd, hch] at htri
        omega
  omega

/-- For $n \ge 4$, $\mathrm{str}(Q_n) \ge 2^n + 4n - 12$. -/
theorem strength_hypercubeGraph_ge_four_mul_sub {n : ℕ} (hn : 4 ≤ n) :
    2 ^ n + 4 * n - 12 ≤ (hypercubeGraph n).strength := by
  have h2n : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have h4n_pow : 4 * n - 5 ≤ 2 ^ n + 2 := by
    clear h2n
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have : 4 ≤ 2 ^ k := (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ]; omega
  have hlb := le_strength_of_indep_neighbor_bound (V := Fin n → Bool) (G := hypercubeGraph n)
    (s := 4) (m := 4 * n - 9) (by decide) (by simpa using h2n) (by omega)
    (by simpa using (by omega : (4 * n - 9) + 4 ≤ 2 ^ n + 2))
    fun A hA _ ↦ card_biUnion_neighborFinset_ge_four_mul_sub A hA
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hlb
  omega

/-- Exact strength of the $3$-dimensional hypercube: $\mathrm{str}(Q_3) = 11$. -/
theorem strength_hypercubeGraph_three : (hypercubeGraph 3).strength = 11 := by
  refine le_antisymm ?_ ?_
  · exact ((hypercubeGraph 3).strength_le_orderingStrength
      (isVertexOrdering_paperBijection 3)).trans
        orderingStrength_hypercubeGraph_paperBijection_three.le
  · have hlb := le_strength_of_indep_neighbor_bound (V := Fin 3 → Bool) (G := hypercubeGraph 3)
      (s := 2) (m := 4) (by decide) (by decide) (by decide) (by decide) fun A hA _ ↦ by
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
        have hU :
            ({a, b} : Finset (Fin 3 → Bool)).biUnion (fun v ↦ (hypercubeGraph 3).neighborFinset v) =
              (hypercubeGraph 3).neighborFinset a ∪ (hypercubeGraph 3).neighborFinset b := by
          simp
        rw [hU]
        have hcard := Finset.card_union_add_card_inter
          ((hypercubeGraph 3).neighborFinset a) ((hypercubeGraph 3).neighborFinset b)
        have ha : ((hypercubeGraph 3).neighborFinset a).card = 3 := by
          rw [card_neighborFinset_eq_degree, degree_hypercubeGraph]
        have hb : ((hypercubeGraph 3).neighborFinset b).card = 3 := by
          rw [card_neighborFinset_eq_degree, degree_hypercubeGraph]
        have hint := hypercubeGraph_commonNeighbors_card_le_two a b hab
        omega
    simpa using hlb

/-- Exact strength of the $4$-dimensional hypercube: $\mathrm{str}(Q_4) = 21$. -/
theorem strength_hypercubeGraph_four : (hypercubeGraph 4).strength = 21 := by
  refine le_antisymm ?_ ?_
  · exact ((hypercubeGraph 4).strength_le_orderingStrength
      (isVertexOrdering_paperBijection 4)).trans
        orderingStrength_hypercubeGraph_paperBijection_four.le
  · have hlb := le_strength_of_indep_neighbor_bound (V := Fin 4 → Bool) (G := hypercubeGraph 4)
      (s := 2) (m := 6) (by decide) (by decide) (by decide) (by decide) fun A hA _ ↦ by
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
        have hU :
            ({a, b} : Finset (Fin 4 → Bool)).biUnion (fun v ↦ (hypercubeGraph 4).neighborFinset v) =
              (hypercubeGraph 4).neighborFinset a ∪ (hypercubeGraph 4).neighborFinset b := by
          simp
        rw [hU]
        have hcard := Finset.card_union_add_card_inter
          ((hypercubeGraph 4).neighborFinset a) ((hypercubeGraph 4).neighborFinset b)
        have ha : ((hypercubeGraph 4).neighborFinset a).card = 4 := by
          rw [card_neighborFinset_eq_degree, degree_hypercubeGraph]
        have hb : ((hypercubeGraph 4).neighborFinset b).card = 4 := by
          rw [card_neighborFinset_eq_degree, degree_hypercubeGraph]
        have hint := hypercubeGraph_commonNeighbors_card_le_two a b hab
        omega
    simpa using hlb

/-- Exact strength of the $5$-dimensional hypercube: $\mathrm{str}(Q_5) = 40$. -/
theorem strength_hypercubeGraph_five : (hypercubeGraph 5).strength = 40 := by
  refine le_antisymm ?_ ?_
  · exact ((hypercubeGraph 5).strength_le_orderingStrength
      (isVertexOrdering_paperBijection 5)).trans
        orderingStrength_hypercubeGraph_paperBijection_five.le
  · have h := strength_hypercubeGraph_ge_four_mul_sub (n := 5) (by decide)
    omega

/-- For $n \ge 10$, $\mathrm{str}(Q_n) \ge 2^n + \lfloor n^2 / 4 \rfloor + 4$. -/
theorem strength_hypercubeGraph_ge_sq_div_four {n : ℕ} (hn : 10 ≤ n) :
    2 ^ n + n ^ 2 / 4 + 4 ≤ (hypercubeGraph n).strength := by
  rcases eq_or_lt_of_le hn with rfl | h11
  · have hlb := le_strength_of_indep_neighbor_bound (V := Fin 10 → Bool) (G := hypercubeGraph 10)
      (s := 5) (m := 33) (by decide)
      (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide)
      (by decide)
      (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide)
      fun A hA _ ↦ card_biUnion_neighborFinset_ge_five_mul_sub A hA
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hlb
    exact hlb
  · rcases eq_or_lt_of_le (by omega : 11 ≤ n) with rfl | hn12
    · have hlb := le_strength_of_indep_neighbor_bound (V := Fin 11 → Bool) (G := hypercubeGraph 11)
        (s := 5) (m := 38) (by decide)
        (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide)
        (by decide)
        (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide)
        fun A hA _ ↦ card_biUnion_neighborFinset_ge_five_mul_sub A hA
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hlb
      exact hlb
    · have hpow_ge : 2 * n + n ^ 2 / 4 + 1 ≤ 2 ^ n := by
        induction n, hn12 using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
          have hdiv : (k + 1) ^ 2 / 4 ≤ k ^ 2 / 4 + k := by
            have hrem := Nat.div_add_mod (k ^ 2) 4
            have hmod : k ^ 2 % 4 ≤ 3 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
            have h4 : (k + 1) ^ 2 ≤ 4 * (k ^ 2 / 4 + k) + 3 := by nlinarith
            have hdiv_le := Nat.div_mul_le_self ((k + 1) ^ 2) 4
            omega
          rw [pow_succ 2 k]
          omega
      have hn_le_pow : n ≤ 2 ^ n := by omega
      have hm_le : (n + n ^ 2 / 4 + 3) + n ≤ 2 ^ n + 2 := by omega
      have hlb := le_strength_of_indep_neighbor_bound (V := Fin n → Bool) (G := hypercubeGraph n)
        (s := n) (m := n + n ^ 2 / 4 + 3) (by omega) (by simpa using hn_le_pow) (by omega)
        (by simpa using hm_le) fun A hA _ ↦ by
          have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
          have hcs := mul_sq_le_card_biUnion_neighborFinset_of_commonNeighbors_le_two
            (isRegularOfDegree_hypercubeGraph n)
            hypercubeGraph_commonNeighbors_card_le_two hAne
          rw [hA] at hcs
          set Ncard := (A.biUnion fun v ↦ (hypercubeGraph n).neighborFinset v).card
          by_contra hlt
          push Not at hlt
          have hN_le : Ncard ≤ n + n ^ 2 / 4 + 2 := by omega
          have h1 : n * n ^ 2 ≤ (n + n ^ 2 / 4 + 2) * (n + 2 * (n - 1)) :=
            hcs.trans (Nat.mul_le_mul_right _ hN_le)
          have h2 : 4 * (n + n ^ 2 / 4 + 2) ≤ n ^ 2 + 4 * n + 8 := by
            have := Nat.div_mul_le_self (n ^ 2) 4
            omega
          have h3 : 4 * n ^ 3 ≤ (n ^ 2 + 4 * n + 8) * (3 * n - 2) := by
            have : n + 2 * (n - 1) = 3 * n - 2 := by omega
            rw [this] at h1
            nlinarith
          have h4 : 3 * n - 2 + 2 = 3 * n := by omega
          nlinarith
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hlb
      omega

/-- **Gao, Lau, and Shiu (2021)**: exact strengths for $n \in \{3, 4, 5\}$ and lower bounds
$2^n + 4n - 12$ for $5 \le n \le 9$ and $2^n + \lfloor n^2 / 4 \rfloor + 4$ for $n \ge 10$. -/
theorem gaoLauShiu_hypercube_strength :
    (hypercubeGraph 3).strength = 11 ∧
      (hypercubeGraph 4).strength = 21 ∧
      (hypercubeGraph 5).strength = 40 ∧
      (∀ n : ℕ, 5 ≤ n → n ≤ 9 → 2 ^ n + 4 * n - 12 ≤ (hypercubeGraph n).strength) ∧
      (∀ n : ℕ, 10 ≤ n → 2 ^ n + n ^ 2 / 4 + 4 ≤ (hypercubeGraph n).strength) :=
  ⟨strength_hypercubeGraph_three, strength_hypercubeGraph_four, strength_hypercubeGraph_five,
    fun _ hn _ ↦ strength_hypercubeGraph_ge_four_mul_sub (by omega),
    fun _ hn ↦ strength_hypercubeGraph_ge_sq_div_four hn⟩

end GaoLauShiuBounds

end Papers.arxiv_2507_21908
