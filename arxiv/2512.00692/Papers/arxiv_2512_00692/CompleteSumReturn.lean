module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerry Seekamp, "Orbits of toric promotion
   on bridge sums", arXiv:2512.00692, https://arxiv.org/abs/2512.00692v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ToricPromotion.Basic
import Papers.arxiv_2512_00692.CompleteSumLaps
import Papers.arxiv_2512_00692.CompleteSumOrder

/-!
# Unique Swap Pairs, Last-Step Hit, and No-Early-Return on `⊤ ⊕g ⊥`

This module derives the remaining structural properties of the `n * (N - 1)`-step lap excursion on
`G := (⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)` (`|V| = n ≥ 1`, `|W| = e ≥ 1`, `N = n + e`)
from `top_sum_bot_return_cyc`:
1. `top_sum_bot_swap_unique`: every ordered pair `(.inl k, .inr w)` occurs at a unique time step
   `r < n * (N - 1)`.
2. `top_sum_bot_last_step_eq`: if `s.labeling (.inr w_last) = s.prevLabel`, then `(.inl k₀,
   .inr w_last)` occurs at the final step `n * (N - 1) - 1`.
3. `top_sum_bot_no_early_cyc`: no strictly intermediate step `0 < r < n * (N - 1)` is a cyclic
   shift `ToricState.cyc^[d] s`.

## Main declarations

- `Papers.arxiv_2512_00692.top_sum_bot_swap_unique`
- `Papers.arxiv_2512_00692.top_sum_bot_last_step_eq`
- `Papers.arxiv_2512_00692.top_sum_bot_no_early_cyc`

## Source correspondence

Corresponds to the crossing uniqueness, final-step swap, and first-return statements in
`OrbitsOfToricPromotionOnBridgeSums.tex` (Lemma 14 proof
`OrbitsOfToricPromotionOnBridgeSums.tex:400-450` and `450-496`, Theorem 10 proof
`OrbitsOfToricPromotionOnBridgeSums.tex:544-605`).
-/

public section

namespace Papers.arxiv_2512_00692

open SimpleGraph

section Helpers

private lemma fin_val_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) : ((1 : Fin N) : ℕ) = 1 :=
  Nat.mod_eq_of_lt hN

private lemma cyc_iterate_coin_eq {X : Type*} [Fintype X] (s : ToricState X) (d : ℕ) :
    (ToricState.cyc^[d] s).coin = s.coin := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, ih, ToricState.cyc_coin]

private lemma cyc_iterate_prevLabel_comm {X : Type*} [Fintype X] (d : ℕ) (x : ToricState X) :
    (ToricState.cyc^[d] x).prevLabel = (finRotate (Fintype.card X))^[d] x.prevLabel := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih x.cyc]
    congr 1
    have := x.neZeroCard
    rw [x.cyc.prevLabel_eq_sub_one, ToricState.cyc_label, x.nextLabel_eq_add_one,
      add_sub_cancel_right, (⟨x.labeling, x.prevLabel⟩ : ToricState X).finRotate_label,
      ToricState.nextLabel_prevLabel]

end Helpers

/-- Every ordered pair `(.inl k, .inr w)` (`k : V`, `w : W`) occurs at a unique time step
`r < Fintype.card V * (Fintype.card (V ⊕ W) - 1)` when running `(⊤ : SimpleGraph V) ⊕g
(⊥ : SimpleGraph W)` from a state `s` with `s.coin = .inl k₀`. -/
theorem top_sum_bot_swap_unique {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W]
    [DecidableRel (((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W))).Adj]
    (s : ToricState (V ⊕ W)) {k₀ : V} (hs : s.coin = .inl k₀) (k : V) (w : W) :
    ∃! r : ℕ, r < Fintype.card V * (Fintype.card (V ⊕ W) - 1) ∧
      (((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).toricPromotion^[r] s).coin = .inl k ∧
      (((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).toricPromotion^[r] s).nextCoin = .inr w := by
  classical
  let G := (⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)
  let n := Fintype.card V
  let e := Fintype.card W
  let N := Fintype.card (V ⊕ W)
  let T := n * (N - 1)
  have hn : 1 ≤ n := Fintype.card_pos
  have he : 1 ≤ e := Fintype.card_pos
  have hN_sum : N = n + e := Fintype.card_sum
  have hN2 : 2 ≤ N := by omega
  have hret := top_sum_bot_return_cyc s hs
  change G.toricPromotion^[T] s = ToricState.cyc^[e] s at hret
  let cnt : V → W → ℕ := fun u z ↦
    ((Finset.range T).filter fun r ↦
      (G.toricPromotion^[r] s).coin = .inl u ∧
        (G.toricPromotion^[r] s).nextCoin = .inr z).card
  have hnever : ∀ (z : W) (r : ℕ), r < T → (G.toricPromotion^[r] s).coin ≠ .inr z := fun z r _ ↦
    let ⟨_, hb⟩ := top_sum_bot_coin_inl s hs r
    by rw [hb]; simp
  have hcnt_w : ∀ (u : V) (z₁ z₂ : W), cnt u z₁ = cnt u z₂ := fun u z₁ z₂ ↦ by
    have heq := @sum_inr_swapCount_eq_of_cyc V W _ inferInstance _ inferInstance
      (⊤ : SimpleGraph V) inferInstance s k₀ hs T e
      (by convert hret) u z₁ z₂
    convert heq
  have hmod : ∀ x : V ⊕ W, (cumDisp G s T x - cumDisp G s 0 x - (e : ℤ)) % (N : ℤ) = 0 := by
    intro x
    have h1 := cumDisp_mod_card_eq_labeling G s T x
    change cumDisp G s T x % (N : ℤ) = ((G.toricPromotion^[T] s).labeling x).1 at h1
    have hnz := s.neZeroCard
    rw [hret, ToricState.cyc_iterate_labeling_apply, finRotate_iterate_val] at h1
    have h1' : cumDisp G s T x % (N : ℤ) = (cumDisp G s 0 x + e) % (N : ℤ) := by
      rw [h1, cumDisp_zero]
      exact Int.natCast_emod ((s.labeling x).1 + e) N
    simpa [sub_sub] using show (cumDisp G s T x - (cumDisp G s 0 x + e)) % (N : ℤ) = 0 by
      rw [Int.sub_emod, h1', sub_self, Int.zero_emod]
  have hcnt_u : ∀ (u₁ u₂ : V) (z : W), cnt u₁ z = cnt u₂ z := by
    intro u₁ u₂ z
    by_cases hu : u₁ = u₂
    · subst hu; rfl
    · have hadj : G.Adj (.inl u₁) (.inl u₂) := by simp [G, hu]
      have hconst := div_sub_cumDisp_const_of_adj G s T hadj
      change (cumDisp G s T (.inl u₁) - cumDisp G s T (.inl u₂)) / (N : ℤ) =
        (cumDisp G s 0 (.inl u₁) - cumDisp G s 0 (.inl u₂)) / (N : ℤ) at hconst
      have hm1 := hmod (.inl u₁)
      have hm2 := hmod (.inl u₂)
      have heq1 : cumDisp G s T (.inl u₁) - cumDisp G s 0 (.inl u₁) =
          cumDisp G s T (.inl u₂) - cumDisp G s 0 (.inl u₂) := by
        have h1d := Int.emod_add_mul_ediv
          (cumDisp G s T (.inl u₁) - cumDisp G s T (.inl u₂)) (N : ℤ)
        have h2d := Int.emod_add_mul_ediv
          (cumDisp G s 0 (.inl u₁) - cumDisp G s 0 (.inl u₂)) (N : ℤ)
        have hme : (cumDisp G s T (.inl u₁) - cumDisp G s T (.inl u₂)) % (N : ℤ) =
            (cumDisp G s 0 (.inl u₁) - cumDisp G s 0 (.inl u₂)) % (N : ℤ) := by
          obtain ⟨q₁, hq₁⟩ := Int.dvd_of_emod_eq_zero hm1
          obtain ⟨q₂, hq₂⟩ := Int.dvd_of_emod_eq_zero hm2
          have hsub : cumDisp G s T (.inl u₁) - cumDisp G s T (.inl u₂) =
              (cumDisp G s 0 (.inl u₁) - cumDisp G s 0 (.inl u₂)) +
                (N : ℤ) * (q₁ - q₂) := by
            rw [mul_sub]; omega
          rw [hsub, Int.add_mul_emod_self_left]
        rw [hme, hconst] at h1d
        dsimp only [N] at *
        omega
      have hc1 := div_sub_cumDisp_eq_swapCount G s T (by simp : Sum.inl u₁ ≠ Sum.inr z) (hnever z)
      have hc2 := div_sub_cumDisp_eq_swapCount G s T (by simp : Sum.inl u₂ ≠ Sum.inr z) (hnever z)
      have hn1 : ¬ G.Adj (.inl u₁) (.inr z) := by simp [G]
      have hn2 : ¬ G.Adj (.inl u₂) (.inr z) := by simp [G]
      simp only [hn1, hn2, not_false_eq_true, and_true] at hc1 hc2
      have hdiv_eq : (cumDisp G s T (.inl u₁) - cumDisp G s T (.inr z)) / (N : ℤ) -
          (cumDisp G s 0 (.inl u₁) - cumDisp G s 0 (.inr z)) / (N : ℤ) =
          (cumDisp G s T (.inl u₂) - cumDisp G s T (.inr z)) / (N : ℤ) -
          (cumDisp G s 0 (.inl u₂) - cumDisp G s 0 (.inr z)) / (N : ℤ) := by
        have hq : ∃ q : ℤ, cumDisp G s T (.inl u₁) - cumDisp G s 0 (.inl u₁) -
            (cumDisp G s T (.inr z) - cumDisp G s 0 (.inr z)) = (N : ℤ) * q := by
          obtain ⟨q₁, hq₁⟩ := Int.dvd_of_emod_eq_zero hm1
          obtain ⟨q₃, hq₃⟩ := Int.dvd_of_emod_eq_zero (hmod (.inr z))
          exact ⟨q₁ - q₃, by rw [mul_sub]; omega⟩
        rcases hq with ⟨q, hq⟩
        have h1eq : cumDisp G s T (.inl u₁) - cumDisp G s T (.inr z) =
            (cumDisp G s 0 (.inl u₁) - cumDisp G s 0 (.inr z)) + (N : ℤ) * q := by omega
        have h2eq : cumDisp G s T (.inl u₂) - cumDisp G s T (.inr z) =
            (cumDisp G s 0 (.inl u₂) - cumDisp G s 0 (.inr z)) + (N : ℤ) * q := by omega
        rw [h1eq, h2eq, Int.add_mul_ediv_left _ _ (by omega),
          Int.add_mul_ediv_left _ _ (by omega)]
        omega
      have hc1' : (cnt u₁ z : ℤ) = (cumDisp G s T (.inl u₁) - cumDisp G s T (.inr z)) / (N : ℤ) -
          (cumDisp G s 0 (.inl u₁) - cumDisp G s 0 (.inr z)) / (N : ℤ) := by
        convert hc1.symm using 2
      have hc2' : (cnt u₂ z : ℤ) = (cumDisp G s T (.inl u₂) - cumDisp G s T (.inr z)) / (N : ℤ) -
          (cumDisp G s 0 (.inl u₂) - cumDisp G s 0 (.inr z)) / (N : ℤ) := by
        convert hc2.symm using 2
      exact Int.ofNat.inj (hc1'.trans (hdiv_eq.trans hc2'.symm))
  let C := cnt k w
  have hC_eq : ∀ u z, cnt u z = C := fun u z ↦ (hcnt_u u k z).trans (hcnt_w k z w)
  have hsum_le : n * e * C ≤ T := by
    let f : V × W → Finset ℕ := fun p ↦ (Finset.range T).filter fun r ↦
      (G.toricPromotion^[r] s).coin = .inl p.1 ∧ (G.toricPromotion^[r] s).nextCoin = .inr p.2
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (V × W)) f := by
      rintro ⟨u₁, z₁⟩ _ ⟨u₂, z₂⟩ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [f, Finset.mem_filter] at hr1 hr2
      exact hne (Prod.ext (Sum.inl.inj (hr1.2.1.symm.trans hr2.2.1))
        (Sum.inr.inj (hr1.2.2.symm.trans hr2.2.2)))
    have hsub : (Finset.univ : Finset (V × W)).biUnion f ⊆ Finset.range T := by
      intro r hr
      rw [Finset.mem_biUnion] at hr
      rcases hr with ⟨_, _, hr⟩
      exact (Finset.mem_filter.mp hr).1
    have hcard_u := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.card_range] at hcard_u
    have hsum_eq : ∑ p : V × W, (f p).card = n * e * C := by
      have hitem : ∀ p : V × W, (f p).card = C := fun ⟨u, z⟩ ↦ hC_eq u z
      simp_rw [hitem, Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
      rfl
    rw [← hsum_eq]; exact hcard_u
  have heC_le : e * C ≤ n + e - 1 := by
    have hle : n * (e * C) ≤ n * (n + e - 1) := by
      calc n * (e * C) = n * e * C := (Nat.mul_assoc n e C).symm
        _ ≤ T := hsum_le
        _ = n * (n + e - 1) := by simp [T, N, hN_sum]
    exact Nat.le_of_mul_le_mul_left hle hn
  have hdisp_w : cumDisp G s T (.inr w) - cumDisp G s 0 (.inr w) = -((n * C : ℕ) : ℤ) := by
    have hstep : ∀ t, cumDisp G s t (.inr w) - cumDisp G s 0 (.inr w) =
        -(((Finset.range t).filter fun r ↦
          (G.toricPromotion^[r] s).nextCoin = .inr w).card : ℤ) := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        rw [cumDisp_succ, Finset.range_add_one, Finset.filter_insert]
        obtain ⟨u, hu⟩ := top_sum_bot_coin_inl s hs t
        have hsd : (G.toricPromotion^[t] s).stepDelta G (.inr w) =
            if (G.toricPromotion^[t] s).nextCoin = .inr w then -1 else 0 := by
          rw [ToricState.stepDelta_def]
          have hne_c : (Sum.inr w : V ⊕ W) ≠ (G.toricPromotion^[t] s).coin := by rw [hu]; simp
          have h0 : (if (Sum.inr w : V ⊕ W) = (G.toricPromotion^[t] s).coin then (1 : ℤ) else 0) =
              0 := ite_eq_right_iff.mpr fun h ↦ absurd h hne_c
          by_cases hnc : (G.toricPromotion^[t] s).nextCoin = .inr w
          · have hnadj :
                ¬ G.Adj (G.toricPromotion^[t] s).coin (G.toricPromotion^[t] s).nextCoin := by
              rw [hu, hnc]; simp [G]
            have h1 : (if (Sum.inr w : V ⊕ W) = (G.toricPromotion^[t] s).nextCoin then
                (1 : ℤ) else 0) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hnc.symm h
            have h2 : (if (G.toricPromotion^[t] s).nextCoin = Sum.inr w then (-1 : ℤ) else 0) =
                -1 := ite_eq_left_iff.mpr fun h ↦ absurd hnc h
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnadj, h0, h1, h2, zero_sub]
          · have h1 : (if (Sum.inr w : V ⊕ W) = (G.toricPromotion^[t] s).nextCoin then
                (1 : ℤ) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.symm hnc
            rw [h0, h1, ite_eq_right_iff.mpr fun h ↦ absurd h hnc, sub_self, ite_self]
        rw [hsd]
        split_ifs with hnc
        · rw [Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one]; omega
        · omega
    have hcard_w : ((Finset.range T).filter fun r ↦
        (G.toricPromotion^[r] s).nextCoin = .inr w).card = n * C := by
      let g : V → Finset ℕ := fun u ↦ (Finset.range T).filter fun r ↦
        (G.toricPromotion^[r] s).coin = .inl u ∧ (G.toricPromotion^[r] s).nextCoin = .inr w
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) g := by
        intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [g, Finset.mem_filter] at hr1 hr2
        exact hne (Sum.inl.inj (hr1.2.1.symm.trans hr2.2.1))
      have heq_set : (Finset.univ : Finset V).biUnion g = (Finset.range T).filter fun r ↦
          (G.toricPromotion^[r] s).nextCoin = .inr w := by
        ext r
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, g]
        constructor
        · rintro ⟨u, hr, _, hnc⟩; exact ⟨hr, hnc⟩
        · rintro ⟨hr, hnc⟩
          obtain ⟨u, hu⟩ := top_sum_bot_coin_inl s hs r
          exact ⟨u, hr, hu, hnc⟩
      rw [← heq_set, Finset.card_biUnion hdisj]
      have hitem : ∀ u : V, (g u).card = C := fun u ↦ hC_eq u w
      simp_rw [hitem, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rfl
    rw [hstep T, hcard_w]
  have hdvd : n + e ∣ n * C + e := by
    have hm := hmod (.inr w)
    rw [hdisp_w, hN_sum] at hm
    have hm' : (-((n * C + e : ℕ) : ℤ)) % ((n + e : ℕ) : ℤ) = 0 := by
      convert hm using 2; push_cast; omega
    have hd := Int.dvd_of_emod_eq_zero hm'
    rw [Int.dvd_neg] at hd
    exact Int.ofNat_dvd.mp hd
  have hC1 : C = 1 := by
    by_contra hne1
    rcases Nat.eq_zero_or_pos C with hC0 | hCpos
    · rw [hC0, mul_zero, zero_add] at hdvd
      have hle := Nat.le_of_dvd he hdvd
      omega
    · have hC2 : 2 ≤ C := by omega
      have hdvd' : n + e ∣ n * (C - 1) := by
        have heq : n * C + e = n * (C - 1) + (n + e) := by
          rw [Nat.mul_sub_left_distrib, mul_one]
          have : n ≤ n * C := Nat.le_mul_of_pos_right n hCpos
          omega
        rw [heq] at hdvd
        exact (Nat.dvd_add_self_right).mp hdvd
      rcases hdvd' with ⟨m, hm⟩
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        have : 1 ≤ n * (C - 1) := Nat.mul_pos hn (by omega)
        omega
      have hm_lt : m < C - 1 := by
        have hlt : (n + e) * m > n * m := by
          rw [Nat.add_mul]
          have : 0 < e * m := Nat.mul_pos he hm_pos
          omega
        rw [← hm] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      have he_le : n ≤ e * m := by
        have : n * (C - 1 - m) = e * m := by
          rw [Nat.mul_sub_left_distrib, hm, Nat.add_mul]
          omega
        rw [← this]
        exact Nat.le_mul_of_pos_right n (by omega)
      have hlt_e : e * m < e * (C - 1) := Nat.mul_lt_mul_of_pos_left hm_lt he
      have hle_e : e * (C - 1) ≤ n - 1 := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        have : e ≤ e * C := Nat.le_mul_of_pos_right e hCpos
        omega
      omega
  have hcard_one : ((Finset.range T).filter fun r ↦
      (G.toricPromotion^[r] s).coin = .inl k ∧
        (G.toricPromotion^[r] s).nextCoin = .inr w).card = 1 := hC1
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard_one
  refine ⟨r, ?_, ?_⟩
  · have hmem : r ∈ (Finset.range T).filter fun r ↦
        (G.toricPromotion^[r] s).coin = .inl k ∧
          (G.toricPromotion^[r] s).nextCoin = .inr w := by
      rw [hr]; exact Finset.mem_singleton_self r
    rw [Finset.mem_filter, Finset.mem_range] at hmem
    exact hmem
  · intro r' hr'
    have hmem : r' ∈ (Finset.range T).filter fun r ↦
        (G.toricPromotion^[r] s).coin = .inl k ∧
          (G.toricPromotion^[r] s).nextCoin = .inr w := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact hr'
    rw [hr, Finset.mem_singleton] at hmem
    exact hmem

/-- If `s.coin = .inl k₀` and `s.labeling (.inr w_last) = s.prevLabel`, then in
`(⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)` the unique pair `(.inl k₀, .inr w_last)` occurs at
the very last step `Fintype.card V * (Fintype.card (V ⊕ W) - 1) - 1`. -/
theorem top_sum_bot_last_step_eq {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W]
    [DecidableRel (((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W))).Adj]
    (s : ToricState (V ⊕ W)) {k₀ : V} (hs : s.coin = .inl k₀)
    {w_last : W} (hw : s.labeling (.inr w_last) = s.prevLabel) :
    let G := (⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)
    let T := Fintype.card V * (Fintype.card (V ⊕ W) - 1)
    (G.toricPromotion^[T - 1] s).coin = .inl k₀ ∧
      (G.toricPromotion^[T - 1] s).nextCoin = .inr w_last := by
  let G := (⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)
  let T := Fintype.card V * (Fintype.card (V ⊕ W) - 1)
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have he : 1 ≤ Fintype.card W := Fintype.card_pos
  have hN2 : 2 ≤ Fintype.card (V ⊕ W) := by rw [Fintype.card_sum]; omega
  have hT_pos : 1 ≤ T := Nat.mul_pos hn (by omega)
  let z := G.toricPromotion^[T - 1] s
  let s' := ToricState.cyc^[Fintype.card W] s
  have hret : G.toricPromotion z = s' := by
    dsimp only [z]
    rw [← Function.iterate_succ_apply' G.toricPromotion (T - 1) s,
      show (T - 1).succ = T by omega]
    exact top_sum_bot_return_cyc s hs
  have hs'_coin : s'.coin = .inl k₀ := by
    rw [cyc_iterate_coin_eq s (Fintype.card W)]; exact hs
  have hs'_prev : s'.labeling (.inr w_last) = s'.prevLabel := by
    have hnz : NeZero (Fintype.card (V ⊕ W)) := s.neZeroCard
    dsimp only [s']
    rw [ToricState.cyc_iterate_labeling_apply, hw, ← cyc_iterate_prevLabel_comm]
  by_cases hadj : G.Adj z.coin z.nextCoin
  · rw [toricPromotion_eq_of_adj G z hadj] at hret
    have hlbl_eq : z.labeling = s'.labeling := by rw [← hret]; rfl
    have hnl_eq : z.nextLabel = s'.label := by rw [← hret]; rfl
    have hprev_eq : z.label = s'.prevLabel := by
      have : z.label = (⟨z.labeling, z.nextLabel⟩ : ToricState (V ⊕ W)).prevLabel :=
        (ToricState.prevLabel_nextLabel z).symm
      rw [this, hnl_eq]; rfl
    have hz_coin : z.coin = .inr w_last :=
      z.labeling.symm_apply_eq.mpr (by rw [hprev_eq, hlbl_eq, hs'_prev])
    obtain ⟨k, hk⟩ := top_sum_bot_coin_inl s hs (T - 1)
    change z.coin = .inl k at hk
    rw [hk] at hz_coin
    exact absurd hz_coin (by simp)
  · rw [toricPromotion_eq_of_not_adj G z hadj] at hret
    have hnl_eq : z.nextLabel = s'.label := by rw [← hret]
    have hprev_eq : z.label = s'.prevLabel := by
      have : z.label = (⟨z.labeling, z.nextLabel⟩ : ToricState (V ⊕ W)).prevLabel :=
        (ToricState.prevLabel_nextLabel z).symm
      rw [this, hnl_eq]; rfl
    have hlab_eq : z.labeling.trans (Equiv.swap z.label z.nextLabel) = s'.labeling := by
      rw [← hret]
    have h1 : z.labeling (.inl k₀) = z.label := by
      have hfl := congrArg (fun f : (V ⊕ W) ≃ Fin (Fintype.card (V ⊕ W)) ↦ f (.inl k₀)) hlab_eq
      rw [Equiv.trans_apply, show s'.labeling (.inl k₀) = s'.label from by
          rw [← hs'_coin, s'.labeling_coin]] at hfl
      have hswap_l : (Equiv.swap z.label z.nextLabel) z.label = s'.label := by
        rw [Equiv.swap_apply_left, hnl_eq]
      exact (Equiv.swap z.label z.nextLabel).injective (hfl.trans hswap_l.symm)
    have h2 : z.labeling (.inr w_last) = z.nextLabel := by
      have hfl := congrArg (fun f : (V ⊕ W) ≃ Fin (Fintype.card (V ⊕ W)) ↦ f (.inr w_last))
        hlab_eq
      rw [Equiv.trans_apply, hs'_prev] at hfl
      have hswap_r : (Equiv.swap z.label z.nextLabel) z.nextLabel = s'.prevLabel := by
        rw [Equiv.swap_apply_right, hprev_eq]
      exact (Equiv.swap z.label z.nextLabel).injective (hfl.trans hswap_r.symm)
    exact ⟨z.labeling.symm_apply_eq.mpr h1.symm, z.labeling.symm_apply_eq.mpr h2.symm⟩

/-- On `(⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)` with `s.coin = .inl k₀`, no strictly
intermediate iterate `0 < r < n * (N - 1)` is a cyclic shift `ToricState.cyc^[d] s`. -/
theorem top_sum_bot_no_early_cyc {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W]
    [DecidableRel (((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W))).Adj]
    (s : ToricState (V ⊕ W)) {k₀ : V} (hs : s.coin = .inl k₀) {r d : ℕ}
    (hr0 : 0 < r) (hrT : r < Fintype.card V * (Fintype.card (V ⊕ W) - 1))
    (hcyc : ((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).toricPromotion^[r] s =
      ToricState.cyc^[d] s) : False := by
  classical
  let G := (⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)
  let n := Fintype.card V
  let e := Fintype.card W
  let N := Fintype.card (V ⊕ W)
  let T := n * (N - 1)
  have hn : 1 ≤ n := Fintype.card_pos
  have he : 1 ≤ e := Fintype.card_pos
  have hN_sum : N = n + e := Fintype.card_sum
  have hN2 : 2 ≤ N := by omega
  have hno_zero : ∀ (t : ℕ) (s₀ : ToricState (V ⊕ W)) (k : V) (d₀ : ℕ),
      0 < t → s₀.coin = .inl k → G.toricPromotion^[t] s₀ = ToricState.cyc^[d₀] s₀ →
      (∀ (j : ℕ) (u : V) (w : W), j < t →
        ¬ ((G.toricPromotion^[j] s₀).coin = .inl u ∧
          (G.toricPromotion^[j] s₀).nextCoin = .inr w)) → False := by
    intro t s₀ k d₀ ht0 hs₀ hcyc₀ hno
    have hstep_adj : ∀ j < t, G.Adj (G.toricPromotion^[j] s₀).coin
        (G.toricPromotion^[j] s₀).nextCoin := by
      intro j hj
      obtain ⟨u, hu⟩ := top_sum_bot_coin_inl s₀ hs₀ j
      rcases hnc : (G.toricPromotion^[j] s₀).nextCoin with v | w
      · have hne : u ≠ v := by
          intro h; subst h
          have hne_c := (G.toricPromotion^[j] s₀).coin_ne_nextCoin hN2
          rw [hu, hnc] at hne_c
          exact hne_c rfl
        rw [hu]; simp [G, hne]
      · exact absurd ⟨hu, hnc⟩ (hno j u w hj)
    have hiter : ∀ j ≤ t, G.toricPromotion^[j] s₀ =
        ⟨s₀.labeling, (finRotate N)^[j] s₀.label⟩ := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          toricPromotion_eq_of_adj G _ (hstep_adj j (by omega)), ih (by omega)]
        apply ToricState.ext
        · rfl
        · rw [ToricState.advanceLabel_label,
            ← (⟨s₀.labeling, (finRotate N)^[j] s₀.label⟩ : ToricState (V ⊕ W)).finRotate_label]
    have heq_t := hiter t le_rfl
    rw [hcyc₀] at heq_t
    have hlbl_eq : (ToricState.cyc^[d₀] s₀).labeling (.inl k) = s₀.labeling (.inl k) := by
      simpa using congrArg (fun x : ToricState (V ⊕ W) ↦ x.labeling (.inl k)) heq_t
    have hnz := s₀.neZeroCard
    rw [ToricState.cyc_iterate_labeling_apply, Fin.ext_iff, finRotate_iterate_val] at hlbl_eq
    have hd_dvd : N ∣ d₀ := by
      have hcong : (s₀.labeling (.inl k)).1 + d₀ ≡ (s₀.labeling (.inl k)).1 + 0 [MOD N] := by
        rw [Nat.ModEq, add_zero, Nat.mod_eq_of_lt (s₀.labeling (.inl k)).isLt]
        exact hlbl_eq
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ hcong)
    have hcyc_id : ToricState.cyc^[d₀] s₀ = s₀ := by
      rw [cyc_iterate_mod_card s₀ d₀, Nat.dvd_iff_mod_eq_zero.mp hd_dvd]; rfl
    rw [hcyc_id] at hcyc₀
    have hlbl_t := congrArg (fun x : ToricState (V ⊕ W) ↦ x.label.1) hcyc₀
    rw [toricPromotion_iterate_label_val] at hlbl_t
    have ht_dvd : N ∣ t := by
      have hcong : s₀.label.1 + t ≡ s₀.label.1 + 0 [MOD N] := by
        rw [Nat.ModEq, add_zero, Nat.mod_eq_of_lt s₀.label.isLt]
        exact hlbl_t
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ hcong)
    have hNt : N ≤ t := Nat.le_of_dvd ht0 ht_dvd
    obtain ⟨w₀⟩ := ‹Nonempty W›
    obtain ⟨j₀, hj₀, hmod⟩ :=
      exists_rotAdd_eq s₀.label.pos (s₀.label.1 + 1) (s₀.labeling (.inr w₀)).1
        (s₀.labeling (.inr w₀)).isLt
    have hj₀_lt : j₀ < t := by omega
    have hj_st := hiter j₀ (by omega)
    have hnc : (G.toricPromotion^[j₀] s₀).nextCoin = .inr w₀ := by
      rw [hj_st]
      apply (⟨s₀.labeling, (finRotate N)^[j₀] s₀.label⟩ : ToricState (V ⊕ W)).labeling.injective
      rw [(⟨s₀.labeling, (finRotate N)^[j₀] s₀.label⟩ : ToricState (V ⊕ W)).labeling_nextCoin]
      apply Fin.ext
      rw [ToricState.nextLabel_eq_add_one, Fin.val_add, fin_val_one hN2, finRotate_iterate_val]
      change ((s₀.label.1 + j₀) % N + 1) % N = _
      rw [Nat.mod_add_mod, add_assoc, add_comm j₀ 1, ← add_assoc]
      exact hmod
    obtain ⟨u₀, hu₀⟩ := top_sum_bot_coin_inl s₀ hs₀ j₀
    exact hno j₀ u₀ w₀ hj₀_lt ⟨hu₀, hnc⟩
  obtain ⟨w₀⟩ := ‹Nonempty W›
  let cnt_r : V → W → ℕ := fun u w ↦ ((Finset.range r).filter fun j ↦
    (G.toricPromotion^[j] s).coin = .inl u ∧ (G.toricPromotion^[j] s).nextCoin = .inr w).card
  have hcnt_w : ∀ (u : V) (w₁ w₂ : W), cnt_r u w₁ = cnt_r u w₂ := fun u w₁ w₂ ↦ by
    have heq := @sum_inr_swapCount_eq_of_cyc V W _ inferInstance _ inferInstance
      (⊤ : SimpleGraph V) inferInstance s k₀ hs r d (by convert hcyc) u w₁ w₂
    convert heq
  have hcnt_le1 : ∀ u w, cnt_r u w ≤ 1 := by
    intro u w
    obtain ⟨r_u, _, huniq⟩ := top_sum_bot_swap_unique s hs u w
    have hsub : ((Finset.range r).filter fun j ↦
        (G.toricPromotion^[j] s).coin = .inl u ∧
          (G.toricPromotion^[j] s).nextCoin = .inr w) ⊆ {r_u} := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      exact Finset.mem_singleton.mpr (huniq j ⟨hj.1.trans hrT, hj.2⟩)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hcnt_u : ∀ (u₁ u₂ : V) (w : W), cnt_r u₁ w = cnt_r u₂ w := by
    intro u₁ u₂ w
    by_cases hu : u₁ = u₂
    · subst hu; rfl
    · have hadj : G.Adj (.inl u₁) (.inl u₂) := by simp [G, hu]
      have hconst := div_sub_cumDisp_const_of_adj G s r hadj
      change (cumDisp G s r (.inl u₁) - cumDisp G s r (.inl u₂)) / (N : ℤ) =
        (cumDisp G s 0 (.inl u₁) - cumDisp G s 0 (.inl u₂)) / (N : ℤ) at hconst
      have hmod_r : ∀ x : V ⊕ W,
          (cumDisp G s r x - cumDisp G s 0 x - (d : ℤ)) % (N : ℤ) = 0 := fun x ↦ by
        have h1 := cumDisp_mod_card_eq_labeling G s r x
        change cumDisp G s r x % (N : ℤ) = ((G.toricPromotion^[r] s).labeling x).1 at h1
        have hnz := s.neZeroCard
        rw [hcyc, ToricState.cyc_iterate_labeling_apply, finRotate_iterate_val] at h1
        have h1' : cumDisp G s r x % (N : ℤ) = (cumDisp G s 0 x + d) % (N : ℤ) := by
          rw [h1, cumDisp_zero]
          exact Int.natCast_emod ((s.labeling x).1 + d) N
        simpa [sub_sub] using show (cumDisp G s r x - (cumDisp G s 0 x + d)) % (N : ℤ) = 0 by
          rw [Int.sub_emod, h1', sub_self, Int.zero_emod]
      have hnever_r : ∀ (z : W) (j : ℕ), j < r → (G.toricPromotion^[j] s).coin ≠ .inr z :=
        fun z j _ ↦ let ⟨_, hb⟩ := top_sum_bot_coin_inl s hs j; by rw [hb]; simp
      have hq : ∃ q : ℤ, cumDisp G s r (.inl u₁) - cumDisp G s 0 (.inl u₁) -
          (cumDisp G s r (.inr w) - cumDisp G s 0 (.inr w)) = (N : ℤ) * q ∧
          cumDisp G s r (.inl u₂) - cumDisp G s 0 (.inl u₂) -
          (cumDisp G s r (.inr w) - cumDisp G s 0 (.inr w)) = (N : ℤ) * q := by
        obtain ⟨q₁, hq₁⟩ := Int.dvd_of_emod_eq_zero (hmod_r (.inl u₁))
        obtain ⟨q₂, hq₂⟩ := Int.dvd_of_emod_eq_zero (hmod_r (.inl u₂))
        obtain ⟨q₃, hq₃⟩ := Int.dvd_of_emod_eq_zero (hmod_r (.inr w))
        have h1d := Int.emod_add_mul_ediv
          (cumDisp G s r (.inl u₁) - cumDisp G s r (.inl u₂)) (N : ℤ)
        have h2d := Int.emod_add_mul_ediv
          (cumDisp G s 0 (.inl u₁) - cumDisp G s 0 (.inl u₂)) (N : ℤ)
        have hme : (cumDisp G s r (.inl u₁) - cumDisp G s r (.inl u₂)) % (N : ℤ) =
            (cumDisp G s 0 (.inl u₁) - cumDisp G s 0 (.inl u₂)) % (N : ℤ) := by
          have hsub : cumDisp G s r (.inl u₁) - cumDisp G s r (.inl u₂) =
              (cumDisp G s 0 (.inl u₁) - cumDisp G s 0 (.inl u₂)) +
                (N : ℤ) * (q₁ - q₂) := by
            rw [mul_sub]; omega
          rw [hsub, Int.add_mul_emod_self_left]
        rw [hme, hconst] at h1d
        have hq12 : q₁ = q₂ := by
          have : (N : ℤ) * (q₁ - q₂) = 0 := by rw [mul_sub]; omega
          rcases mul_eq_zero.mp this with hN0 | h0 <;> omega
        subst hq12
        dsimp only [N] at *
        exact ⟨q₁ - q₃, by rw [mul_sub]; omega, by rw [mul_sub]; omega⟩
      rcases hq with ⟨q, hqA, hqB⟩
      have hc1 := div_sub_cumDisp_eq_swapCount G s r (by simp : Sum.inl u₁ ≠ Sum.inr w)
        (hnever_r w)
      have hc2 := div_sub_cumDisp_eq_swapCount G s r (by simp : Sum.inl u₂ ≠ Sum.inr w)
        (hnever_r w)
      have hn1 : ¬ G.Adj (.inl u₁) (.inr w) := by simp [G]
      have hn2 : ¬ G.Adj (.inl u₂) (.inr w) := by simp [G]
      simp only [hn1, hn2, not_false_eq_true, and_true] at hc1 hc2
      have h1eq : (cumDisp G s r (.inl u₁) - cumDisp G s r (.inr w)) / (N : ℤ) -
          (cumDisp G s 0 (.inl u₁) - cumDisp G s 0 (.inr w)) / (N : ℤ) = q := by
        have : cumDisp G s r (.inl u₁) - cumDisp G s r (.inr w) =
            (cumDisp G s 0 (.inl u₁) - cumDisp G s 0 (.inr w)) + (N : ℤ) * q := by omega
        rw [this, Int.add_mul_ediv_left _ _ (by omega)]; omega
      have h2eq : (cumDisp G s r (.inl u₂) - cumDisp G s r (.inr w)) / (N : ℤ) -
          (cumDisp G s 0 (.inl u₂) - cumDisp G s 0 (.inr w)) / (N : ℤ) = q := by
        have : cumDisp G s r (.inl u₂) - cumDisp G s r (.inr w) =
            (cumDisp G s 0 (.inl u₂) - cumDisp G s 0 (.inr w)) + (N : ℤ) * q := by omega
        rw [this, Int.add_mul_ediv_left _ _ (by omega)]; omega
      have hc1' : (cnt_r u₁ w : ℤ) = q := by convert hc1.symm.trans h1eq using 2
      have hc2' : (cnt_r u₂ w : ℤ) = q := by convert hc2.symm.trans h2eq using 2
      exact Int.ofNat.inj (hc1'.trans hc2'.symm)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hcnt_le1 k₀ w₀) with h0 | h1
  · refine hno_zero r s k₀ d hr0 hs hcyc fun j u w hj ⟨hu, hw⟩ ↦ ?_
    have hc0 : cnt_r u w = 0 := (hcnt_u u k₀ w).trans ((hcnt_w k₀ w w₀).trans h0)
    have hmem : j ∈ (Finset.range r).filter fun j ↦
        (G.toricPromotion^[j] s).coin = .inl u ∧ (G.toricPromotion^[j] s).nextCoin = .inr w :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hu, hw⟩
    have := Finset.card_pos.mpr ⟨j, hmem⟩
    change 0 < cnt_r u w at this
    omega
  · have hret := top_sum_bot_return_cyc s hs
    change G.toricPromotion^[T] s = ToricState.cyc^[e] s at hret
    let r' := T - r
    have hr'_pos : 0 < r' := by
      change r < T at hrT
      omega
    let s' := ToricState.cyc^[d] s
    have hs'_coin : s'.coin = .inl k₀ := by
      rw [cyc_iterate_coin_eq s d]; exact hs
    have hcyc' : G.toricPromotion^[r'] s' = ToricState.cyc^[N + e - (d % N)] s' := by
      have hr_add : r' + r = T := by
        change r < T at hrT
        omega
      have h1 : G.toricPromotion^[r'] s' = ToricState.cyc^[e] s := by
        dsimp only [s']
        rw [← hcyc, ← Function.iterate_add_apply, hr_add]
        exact hret
      rw [h1]
      dsimp only [s']
      rw [← Function.iterate_add_apply]
      refine cyc_iterate_of_mod_eq s ?_
      have hdlt : d % N < N := Nat.mod_lt d (by omega)
      have hsum : (N + e - d % N + d) % N = (N + e - d % N + d % N) % N :=
        (Nat.add_mod_mod _ _ _).symm
      have hsum2 : N + e - d % N + d % N = N + e := by omega
      rw [hsum, hsum2, Nat.add_mod_left]
    refine hno_zero r' s' k₀ (N + e - d % N) hr'_pos hs'_coin hcyc' fun j u w hj ⟨hu, hw⟩ ↦ ?_
    dsimp only [s'] at hu hw
    rw [← hcyc, ← Function.iterate_add_apply] at hu hw
    obtain ⟨r₀, ⟨hr₀_lt, hu₀, hw₀⟩, huniq⟩ := top_sum_bot_swap_unique s hs u w
    have heq_lt : j + r = r₀ := huniq (j + r) ⟨by
      change j < T - r at hj
      change r < T at hrT
      dsimp only [T, n, N] at hj hrT
      omega, hu, hw⟩
    have hc1 : cnt_r u w = 1 := (hcnt_u u k₀ w).trans ((hcnt_w k₀ w w₀).trans h1)
    obtain ⟨r₁, hr₁⟩ := Finset.card_eq_one.mp hc1
    have hr₁_mem : r₁ ∈ (Finset.range r).filter fun m ↦
        (G.toricPromotion^[m] s).coin = .inl u ∧
          (G.toricPromotion^[m] s).nextCoin = .inr w := by
      rw [hr₁]; exact Finset.mem_singleton_self r₁
    rw [Finset.mem_filter, Finset.mem_range] at hr₁_mem
    have heq_r1 : r₁ = r₀ := huniq r₁ ⟨hr₁_mem.1.trans hrT, hr₁_mem.2⟩
    change r < T at hrT
    change r₀ < T at hr₀_lt
    omega

end Papers.arxiv_2512_00692
