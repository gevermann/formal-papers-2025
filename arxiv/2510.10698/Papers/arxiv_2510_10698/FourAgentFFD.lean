module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin,
   "Improved Weighted Maximin Share Guarantees for Indivisible Chores", arXiv:2510.10698,
   https://arxiv.org/abs/2510.10698. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10698.SymmetricFFD

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric 4-Agent `20/17`-MMS Guarantee

This module proves the `20/17`-MMS bound for `4` symmetric agents ([HuangSegalHalevi2023]) via
the single-agent relaxed FFD framework, reusing the universal obstruction lemmas from
`RelaxedFFD` and `RelaxedFFDHelpers` together with the 3-agent bound `relaxedFFD_three_le` (for
`α = 20 / 17 ≥ 15 / 13`) to eliminate all singleton-bin configurations.

## Main results

* `Papers.arxiv_2510_10698.relaxedFFD_four_le`: for `n = 4`, the fourth bin of any
  `RelaxedFFD 4 m (20 / 17)` has total cost at most `20 / 17`.
* `Papers.arxiv_2510_10698.exists_four_uniform_wmms`: every symmetric `4`-agent chore division
  instance admits a `20/17`-`WMMS` assignment.
* `Papers.arxiv_2510_10698.bestApprox_four_uniform_le`:
  `bestApprox (Entitlements.uniform 4 _) ≤ 20 / 17`.
-/

public section

namespace Papers.arxiv_2510_10698

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Helper: asymmetric `(2, 2, 2, 4)` subcase with one bin before `c₁` and one straddling -/

/-- Discharges both asymmetric subcases of `(2, 2, 2, 4)` with optimal bin sizes `(3, 3, 2, 2)`:
`B_p = {a₁, a₂}` straddles `c₁` (`c₁ < a₂`), while `B_q = {b₁, b₂}` precedes `c₁` (`b₂ < c₁`). -/
private theorem case_2224_mixed {m : ℕ} (F : RelaxedFFD 4 m (20 / 17)) {gmin : Fin m}
    (hxmin_417 : (4 : ℝ) / 17 < F.v gmin)
    {j₃ j₄ : Fin 4} (hj34 : j₃ ≠ j₄)
    (hj₃2 : (F.opt.bundle j₃).card = 2) (hj₄2 : (F.opt.bundle j₄).card = 2)
    {Big3 Small2 S6 : Finset (Fin m)}
    (hSmall2_eq : Small2 = F.opt.bundle j₃ ∪ F.opt.bundle j₄)
    (hpart : ∀ z : Fin m, z ∈ Big3 ∨ z ∈ Small2)
    (hBig3_le : ∀ z ∈ Big3, F.v z ≤ 1 - 2 * F.v gmin)
    (hBig3_pair_lt : ∀ u ∈ S6 ∩ Big3, ∀ v ∈ S6 ∩ Big3, u ≠ v →
      F.v u + F.v v < 20 / 17 - F.v gmin)
    {a₁ b₁ b₂ c₁ c₂ : Fin m}
    (hb₁S : b₁ ∈ S6) (hb₂S : b₂ ∈ S6) (hc₁S : c₁ ∈ S6) (hc₂S : c₂ ∈ S6)
    (hb12 : b₁ < b₂) (hb2c1 : b₂ < c₁) (hc12 : c₁ < c₂)
    (ha1_c1_gt : (20 : ℝ) / 17 < F.v a₁ + F.v c₁)
    (hc_gt : (20 : ℝ) / 17 < F.v c₁ + F.v c₂ + F.v gmin)
    (ha1_ne : ∀ y ∈ ({b₁, b₂, c₁} : Finset (Fin m)), a₁ ≠ y) :
    False := by
  have hge_c1 : ∀ y ∈ ({b₁, b₂, c₁} : Finset (Fin m)), F.v c₁ ≤ F.v y := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · exact F.antitone (hb12.trans hb2c1).le
    · rcases Finset.mem_insert.1 hy' with rfl | hy''
      · exact F.antitone hb2c1.le
      · rw [Finset.mem_singleton.1 hy'']
  have h3_in_S6 : ∀ y ∈ ({b₁, b₂, c₁} : Finset (Fin m)), y ∈ S6 := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · exact hb₁S
    · rcases Finset.mem_insert.1 hy' with rfl | hy''
      · exact hb₂S
      · rw [Finset.mem_singleton.1 hy'']; exact hc₁S
  have h3_card : ({b₁, b₂, c₁} : Finset (Fin m)).card = 3 := by
    have h12 : b₁ ≠ b₂ := hb12.ne
    have h13 : b₁ ≠ c₁ := (hb12.trans hb2c1).ne
    have h23 : b₂ ≠ c₁ := hb2c1.ne
    simp [h12, h13, h23]
  have hc2_not_in3 : c₂ ∉ ({b₁, b₂, c₁} : Finset (Fin m)) := by
    simp [((hb12.trans hb2c1).trans hc12).ne', (hb2c1.trans hc12).ne', hc12.ne']
  have ha1_sep : ∀ j : Fin 4, a₁ ∈ F.opt.bundle j →
      ∀ y ∈ ({b₁, b₂, c₁} : Finset (Fin m)), y ∉ F.opt.bundle j := by
    intro j hj y hy hyj
    have hsub : ({a₁, y} : Finset (Fin m)) ⊆ F.opt.bundle j :=
      Finset.insert_subset_iff.2 ⟨hj, Finset.singleton_subset_iff.2 hyj⟩
    have hle1 : F.v a₁ + F.v y ≤ 1 := by
      calc
        F.v a₁ + F.v y = F.cost {a₁, y} := (F.cost_pair (ha1_ne y hy)).symm
        _ ≤ F.cost (F.opt.bundle j) := F.cost_mono hsub
        _ ≤ 1 := F.opt_le_one j
    linarith [hge_c1 y hy]
  -- Case A: `a₁ ∈ Big3` forces all three of `{b₁, b₂, c₁}` to be `> 1/2` and lie in `Small2`.
  rcases hpart a₁ with ha1_big | ha1_small
  · have ha1_le : F.v a₁ ≤ 1 - 2 * F.v gmin := hBig3_le a₁ ha1_big
    have h3_gt_half : ∀ y ∈ ({b₁, b₂, c₁} : Finset (Fin m)), (1 : ℝ) / 2 < F.v y := by
      intro y hy
      have := hge_c1 y hy
      linarith
    have h3_in_small : ∀ y ∈ ({b₁, b₂, c₁} : Finset (Fin m)), y ∈ Small2 := by
      intro y hy
      rcases hpart y with hybig | hysmall
      · have hle := hBig3_le y hybig
        have := hge_c1 y hy
        linarith
      · exact hysmall
    have hbin_atmost1 : ∀ j : Fin 4,
        (F.opt.bundle j ∩ {b₁, b₂, c₁}).card ≤ 1 := by
      intro j
      by_contra h2
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1
        (by omega : 1 < (F.opt.bundle j ∩ {b₁, b₂, c₁}).card)
      have hsub : ({p, q} : Finset (Fin m)) ⊆ F.opt.bundle j :=
        Finset.insert_subset_iff.2
          ⟨(Finset.mem_inter.1 hp).1, Finset.singleton_subset_iff.2 (Finset.mem_inter.1 hq).1⟩
      have hle1 : F.v p + F.v q ≤ 1 := by
        calc
          F.v p + F.v q = F.cost {p, q} := (F.cost_pair hpq).symm
          _ ≤ F.cost (F.opt.bundle j) := F.cost_mono hsub
          _ ≤ 1 := F.opt_le_one j
      linarith [h3_gt_half p (Finset.mem_inter.1 hp).2, h3_gt_half q (Finset.mem_inter.1 hq).2]
    have hsub_u : ({b₁, b₂, c₁} : Finset (Fin m)) ⊆
        (F.opt.bundle j₃ ∩ {b₁, b₂, c₁}) ∪ (F.opt.bundle j₄ ∩ {b₁, b₂, c₁}) := by
      intro y hy
      have hys := h3_in_small y hy
      rw [hSmall2_eq] at hys
      rcases Finset.mem_union.1 hys with h3 | h4
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨h3, hy⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨h4, hy⟩)
    have hcard_le : ({b₁, b₂, c₁} : Finset (Fin m)).card ≤ 2 := by
      calc
        ({b₁, b₂, c₁} : Finset (Fin m)).card
            ≤ ((F.opt.bundle j₃ ∩ {b₁, b₂, c₁}) ∪ (F.opt.bundle j₄ ∩ {b₁, b₂, c₁})).card :=
              Finset.card_le_card hsub_u
        _ ≤ (F.opt.bundle j₃ ∩ {b₁, b₂, c₁}).card + (F.opt.bundle j₄ ∩ {b₁, b₂, c₁}).card :=
              Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (hbin_atmost1 j₃) (hbin_atmost1 j₄)
        _ = 2 := rfl
    omega
  -- Case B: `a₁ ∈ Small2 = O_{j₃} ∪ O_{j₄}`. WLOG `a₁ ∈ O_{j₃}`.
  · rw [hSmall2_eq] at ha1_small
    suffices hsym : ∀ {jp jq : Fin 4}, jp ≠ jq →
        (F.opt.bundle jp).card = 2 → (F.opt.bundle jq).card = 2 →
        Small2 = F.opt.bundle jp ∪ F.opt.bundle jq →
        a₁ ∈ F.opt.bundle jp → False by
      rcases Finset.mem_union.1 ha1_small with h3 | h4
      · exact hsym hj34 hj₃2 hj₄2 hSmall2_eq h3
      · exact hsym hj34.symm hj₄2 hj₃2 (by rw [hSmall2_eq, Finset.union_comm]) h4
    intro jp jq hne_pq hjp2 hjq2 hS2_pq ha1_p
    have h3_not_jp : ∀ y ∈ ({b₁, b₂, c₁} : Finset (Fin m)), y ∉ F.opt.bundle jp :=
      ha1_sep jp ha1_p
    have hex_w : ∃ w ∈ ({b₁, b₂, c₁} : Finset (Fin m)), w ∈ Big3 := by
      by_contra hnone
      push Not at hnone
      have hsub : ({b₁, b₂, c₁} : Finset (Fin m)) ⊆ F.opt.bundle jq := by
        intro y hy
        have hys : y ∈ Small2 := (hpart y).resolve_left (hnone y hy)
        rw [hS2_pq] at hys
        exact (Finset.mem_union.1 hys).resolve_left (h3_not_jp y hy)
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨w, hw3, hw_big⟩ := hex_w
    have hc1_le : F.v c₁ ≤ 1 - 2 * F.v gmin := (hge_c1 w hw3).trans (hBig3_le w hw_big)
    have hc2_not_big : c₂ ∉ Big3 := by
      intro hc2_big
      have hne_wc2 : w ≠ c₂ := fun h ↦ hc2_not_in3 (h ▸ hw3)
      have hlt := hBig3_pair_lt w (Finset.mem_inter.2 ⟨h3_in_S6 w hw3, hw_big⟩)
        c₂ (Finset.mem_inter.2 ⟨hc₂S, hc2_big⟩) hne_wc2
      linarith [hge_c1 w hw3]
    have hc2_small : c₂ ∈ Small2 := (hpart c₂).resolve_left hc2_not_big
    rw [hS2_pq] at hc2_small
    rcases Finset.mem_union.1 hc2_small with hc2_p | hc2_q
    · have ha1_ne_c2 : a₁ ≠ c₂ := by
        intro heq; subst heq
        have hle : F.v a₁ ≤ F.v c₁ := F.antitone hc12.le
        linarith
      have hsub : ({a₁, c₂} : Finset (Fin m)) ⊆ F.opt.bundle jp :=
        Finset.insert_subset_iff.2 ⟨ha1_p, Finset.singleton_subset_iff.2 hc2_p⟩
      have hle1 : F.v a₁ + F.v c₂ ≤ 1 := by
        calc
          F.v a₁ + F.v c₂ = F.cost {a₁, c₂} := (F.cost_pair ha1_ne_c2).symm
          _ ≤ F.cost (F.opt.bundle jp) := F.cost_mono hsub
          _ ≤ 1 := F.opt_le_one jp
      linarith
    · have hcard_jq_inter : (({b₁, b₂, c₁} : Finset (Fin m)) ∩ F.opt.bundle jq).card ≤ 1 := by
        have hsub : ({b₁, b₂, c₁} : Finset (Fin m)) ∩ F.opt.bundle jq ⊆
            (F.opt.bundle jq).erase c₂ := by
          intro y hy
          refine Finset.mem_erase.2 ⟨fun heq ↦ hc2_not_in3 (heq ▸ (Finset.mem_inter.1 hy).1),
            (Finset.mem_inter.1 hy).2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hc2_q, hjq2] at hle
        exact hle
      have hcard_diff : 2 ≤ (({b₁, b₂, c₁} : Finset (Fin m)) \ F.opt.bundle jq).card := by
        have h1 := Finset.card_sdiff_add_card_inter ({b₁, b₂, c₁} : Finset (Fin m))
          (F.opt.bundle jq)
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1
        (by omega : 1 < (({b₁, b₂, c₁} : Finset (Fin m)) \ F.opt.bundle jq).card)
      have hu3 : u ∈ ({b₁, b₂, c₁} : Finset (Fin m)) := (Finset.mem_sdiff.1 hu).1
      have hv3 : v ∈ ({b₁, b₂, c₁} : Finset (Fin m)) := (Finset.mem_sdiff.1 hv).1
      have hu_big : u ∈ Big3 := by
        refine (hpart u).resolve_right fun hs ↦ ?_
        rw [hS2_pq] at hs
        rcases Finset.mem_union.1 hs with hp | hq
        · exact h3_not_jp u hu3 hp
        · exact (Finset.mem_sdiff.1 hu).2 hq
      have hv_big : v ∈ Big3 := by
        refine (hpart v).resolve_right fun hs ↦ ?_
        rw [hS2_pq] at hs
        rcases Finset.mem_union.1 hs with hp | hq
        · exact h3_not_jp v hv3 hp
        · exact (Finset.mem_sdiff.1 hv).2 hq
      have hlt := hBig3_pair_lt u (Finset.mem_inter.2 ⟨h3_in_S6 u hu3, hu_big⟩)
        v (Finset.mem_inter.2 ⟨h3_in_S6 v hv3, hv_big⟩) huv
      have hvc2_le_c1 : F.v c₂ ≤ F.v c₁ := F.antitone hc12.le
      linarith [hge_c1 u hu3, hge_c1 v hv3]

/-! ### Factored `(2, 2, 2, 4)` subcase of `relaxedFFD_four_le` -/

/-- Eliminates the `(2, 2, 2, 4)` cardinality configuration (10 total items) for `n = 4` at
`α = 20 / 17`. -/
private theorem relaxedFFD_four_case_2224 {m : ℕ} (F : RelaxedFFD 4 m (20 / 17)) {gmin : Fin m}
    (hgmin : gmin ∈ F.bin.bundle 3)
    (hmin : ∀ g : Fin m, F.v gmin ≤ F.v g)
    (hover' : (20 : ℝ) / 17 < F.cost (F.bin.bundle 3))
    (hxmin_417 : (4 : ℝ) / 17 < F.v gmin)
    (hcard4 : (F.bin.bundle 3).card = 4)
    (hall_ge_x1 : ∀ c : Fin m, c ∉ F.bin.bundle 3 →
      F.v ((F.bin.bundle 3).min' (Finset.card_pos.1 (by omega))) ≤ F.v c)
    (hopt_le3 : ∀ j : Fin 4, (F.opt.bundle j).card ≤ 3)
    (hc0 : (F.bin.bundle 0).card = 2)
    (hc1 : (F.bin.bundle 1).card = 2)
    (hc2 : (F.bin.bundle 2).card = 2) :
    False := by
  classical
  let x₁ : Fin m := (F.bin.bundle 3).min' (Finset.card_pos.1 (by omega))
  have htot_eq := F.sum_card_bins_eq_sum_card_opt
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at htot_eq
  have hpair_ord : ∀ k : Fin 4, (F.bin.bundle k).card = 2 →
      ∃ p q : Fin m, p < q ∧ F.bin.bundle k = {p, q} := fun k hk2 ↦ by
    obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.1 hk2
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, heq⟩
    · exact ⟨v, u, h, by rw [heq, Finset.pair_comm]⟩
  have hbin2_not_both3 : ∀ {k : Fin 4}, k < 3 → (F.bin.bundle k).card = 2 →
      ∀ u v : Fin m, u ≠ v → F.bin.bundle k = {u, v} →
      ∀ j₁ j₂ : Fin 4, u ∈ F.opt.bundle j₁ → v ∈ F.opt.bundle j₂ →
      3 ≤ (F.opt.bundle j₁).card → 3 ≤ (F.opt.bundle j₂).card → False := by
    intro k hklt _ u v huv hkeq j₁ j₂ hju hjv hj1 hj2
    have huv_gt : (20 : ℝ) / 17 < F.v u + F.v v + F.v gmin := by
      have h := F.skip_full hklt hgmin
      rwa [hkeq, F.cost_pair huv] at h
    have hu_not : u ∉ F.bin.bundle 3 := fun hm ↦
      hklt.ne (F.bin.eq_of_mem_bundle (by rw [hkeq]; simp) hm)
    have hv_not : v ∉ F.bin.bundle 3 := fun hm ↦
      hklt.ne (F.bin.eq_of_mem_bundle (by rw [hkeq]; simp) hm)
    exact F.pair_in_three_item_opt_false (by decide) (by norm_num) hmin hcard4 hover'
      hall_ge_x1 huv hu_not hv_not huv_gt hju hjv hj1 hj2
  obtain ⟨a₁, a₂, ha12, hB0_eq⟩ := hpair_ord 0 hc0
  obtain ⟨b₁, b₂, hb12, hB1_eq⟩ := hpair_ord 1 hc1
  obtain ⟨c₁, c₂, hc12, hB2_eq⟩ := hpair_ord 2 hc2
  -- First rule out optimal bin sizes `(3, 3, 3, 1)` (some bin has size `≤ 1`).
  by_cases hex_le1 : ∃ j₁ : Fin 4, (F.opt.bundle j₁).card ≤ 1
  · obtain ⟨j₁, hj₁_le1⟩ := hex_le1
    have hother3 : ∀ j : Fin 4, j ≠ j₁ → (F.opt.bundle j).card = 3 := by
      intro j hj
      have := hopt_le3 0; have := hopt_le3 1; have := hopt_le3 2; have := hopt_le3 3
      match j₁, j with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact (hj rfl).elim
      | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3
      | 3, 0 | 3, 1 | 3, 2 => omega
    have hex_disj : ∃ k : Fin 4, k < 3 ∧ Disjoint (F.bin.bundle k) (F.opt.bundle j₁) := by
      by_contra hall
      push Not at hall
      have hne0 : (F.bin.bundle 0 ∩ F.opt.bundle j₁).Nonempty :=
        Finset.nonempty_iff_ne_empty.2 fun hemp ↦
          hall 0 (by decide) (Finset.disjoint_iff_inter_eq_empty.2 hemp)
      have hne1 : (F.bin.bundle 1 ∩ F.opt.bundle j₁).Nonempty :=
        Finset.nonempty_iff_ne_empty.2 fun hemp ↦
          hall 1 (by decide) (Finset.disjoint_iff_inter_eq_empty.2 hemp)
      obtain ⟨x, hx⟩ := hne0
      obtain ⟨y, hy⟩ := hne1
      have hxy : x ≠ y := fun heq ↦ (by decide : (0 : Fin 4) ≠ 1)
        (F.bin.eq_of_mem_bundle (Finset.mem_inter.1 hx).1 (heq ▸ (Finset.mem_inter.1 hy).1))
      have hsub : ({x, y} : Finset (Fin m)) ⊆ F.opt.bundle j₁ :=
        Finset.insert_subset_iff.2
          ⟨(Finset.mem_inter.1 hx).2, Finset.singleton_subset_iff.2 (Finset.mem_inter.1 hy).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hxy] at hle
      omega
    obtain ⟨k, hklt, hdisj⟩ := hex_disj
    have hk2 : (F.bin.bundle k).card = 2 := by
      match k with
      | 0 => exact hc0
      | 1 => exact hc1
      | 2 => exact hc2
      | 3 => exact (lt_irrefl _ hklt).elim
    obtain ⟨u, v, huv, hkeq⟩ := hpair_ord k hk2
    obtain ⟨ju, hju⟩ := F.opt_complete u
    obtain ⟨jv, hjv⟩ := F.opt_complete v
    have hju_ne : ju ≠ j₁ := fun h ↦ Finset.disjoint_left.1 hdisj
      (by rw [hkeq]; simp) (h ▸ hju)
    have hjv_ne : jv ≠ j₁ := fun h ↦ Finset.disjoint_left.1 hdisj
      (by rw [hkeq]; simp) (h ▸ hjv)
    exact hbin2_not_both3 hklt hk2 u v huv.ne hkeq ju jv hju hjv
      (hother3 ju hju_ne).ge (hother3 jv hjv_ne).ge
  -- Optimal bin sizes are a permutation of `(3, 3, 2, 2)`.
  push Not at hex_le1
  have hopt_ge2 : ∀ j : Fin 4, 2 ≤ (F.opt.bundle j).card := hex_le1
  let J3 : Finset (Fin 4) := Finset.univ.filter fun j ↦ (F.opt.bundle j).card = 3
  let J2 : Finset (Fin 4) := Finset.univ.filter fun j ↦ (F.opt.bundle j).card = 2
  have hJ_disj : Disjoint J3 J2 := Finset.disjoint_filter.2 fun _ _ h3 h2 ↦ by omega
  have hJ_union : J3 ∪ J2 = Finset.univ := by
    ext j
    simp only [J3, J2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hopt_ge2 j; have := hopt_le3 j; omega
  have hJ_cards : J3.card = 2 ∧ J2.card = 2 := by
    have h1 : J3.card + J2.card = 4 := by
      rw [← Finset.card_union_of_disjoint hJ_disj, hJ_union]; simp
    have hsum_cards : ∑ j : Fin 4, (F.opt.bundle j).card = 3 * J3.card + 2 * J2.card := by
      rw [← hJ_union, Finset.sum_union hJ_disj]
      have hs3 : ∑ j ∈ J3, (F.opt.bundle j).card = 3 * J3.card := by
        rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.1 hj).2,
          Finset.sum_const, smul_eq_mul, mul_comm]
      have hs2 : ∑ j ∈ J2, (F.opt.bundle j).card = 2 * J2.card := by
        rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.1 hj).2,
          Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    rw [Fin.sum_univ_four] at hsum_cards
    omega
  obtain ⟨j₁, j₂, hj12, hJ3_eq⟩ := Finset.card_eq_two.1 hJ_cards.1
  obtain ⟨j₃, j₄, hj34, hJ2_eq⟩ := Finset.card_eq_two.1 hJ_cards.2
  have hj₁3 : (F.opt.bundle j₁).card = 3 :=
    (Finset.mem_filter.1 (by rw [hJ3_eq]; simp : j₁ ∈ J3)).2
  have hj₂3 : (F.opt.bundle j₂).card = 3 :=
    (Finset.mem_filter.1 (by rw [hJ3_eq]; simp : j₂ ∈ J3)).2
  have hj₃2 : (F.opt.bundle j₃).card = 2 :=
    (Finset.mem_filter.1 (by rw [hJ2_eq]; simp : j₃ ∈ J2)).2
  have hj₄2 : (F.opt.bundle j₄).card = 2 :=
    (Finset.mem_filter.1 (by rw [hJ2_eq]; simp : j₄ ∈ J2)).2
  have hxmin_le_third : F.v gmin ≤ 1 / 3 := by
    have h1 : 3 * F.v gmin ≤ F.cost (F.opt.bundle j₁) := by
      calc
        3 * F.v gmin = ∑ _g ∈ F.opt.bundle j₁, F.v gmin := by simp [hj₁3]
        _ ≤ ∑ g ∈ F.opt.bundle j₁, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
        _ = F.cost (F.opt.bundle j₁) := rfl
    have hopt : F.cost (F.opt.bundle j₁) ≤ 1 := F.opt_le_one j₁
    linarith
  let Big3 : Finset (Fin m) := F.opt.bundle j₁ ∪ F.opt.bundle j₂
  let Small2 : Finset (Fin m) := F.opt.bundle j₃ ∪ F.opt.bundle j₄
  let S6 : Finset (Fin m) := F.bin.bundle 0 ∪ F.bin.bundle 1 ∪ F.bin.bundle 2
  have hpart : ∀ z : Fin m, z ∈ Big3 ∨ z ∈ Small2 := by
    intro z
    obtain ⟨j, hj⟩ := F.opt_complete z
    have hj_mem : j ∈ J3 ∪ J2 := by rw [hJ_union]; exact Finset.mem_univ j
    rcases Finset.mem_union.1 hj_mem with h3 | h2
    · rw [hJ3_eq] at h3
      rcases Finset.mem_insert.1 h3 with rfl | h3'
      · exact Or.inl (Finset.mem_union_left _ hj)
      · rw [Finset.mem_singleton.1 h3'] at hj; exact Or.inl (Finset.mem_union_right _ hj)
    · rw [hJ2_eq] at h2
      rcases Finset.mem_insert.1 h2 with rfl | h2'
      · exact Or.inr (Finset.mem_union_left _ hj)
      · rw [Finset.mem_singleton.1 h2'] at hj; exact Or.inr (Finset.mem_union_right _ hj)
  have hBig3_le : ∀ z ∈ Big3, F.v z ≤ 1 - 2 * F.v gmin := by
    intro z hz
    have hfrom : ∀ {j : Fin 4}, (F.opt.bundle j).card = 3 → z ∈ F.opt.bundle j →
        F.v z ≤ 1 - 2 * F.v gmin := by
      intro j hj3 hzj
      have hsplit : F.cost (F.opt.bundle j) = F.v z + F.cost ((F.opt.bundle j).erase z) :=
        F.cost_add_erase hzj
      have her : ((F.opt.bundle j).erase z).card = 2 := by
        rw [Finset.card_erase_of_mem hzj, hj3]
      have h2 : 2 * F.v gmin ≤ F.cost ((F.opt.bundle j).erase z) := by
        calc
          2 * F.v gmin = ∑ _g ∈ (F.opt.bundle j).erase z, F.v gmin := by simp [her]
          _ ≤ ∑ g ∈ (F.opt.bundle j).erase z, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
          _ = F.cost ((F.opt.bundle j).erase z) := rfl
      have hopt : F.cost (F.opt.bundle j) ≤ 1 := F.opt_le_one j
      linarith
    rcases Finset.mem_union.1 hz with h1 | h2
    · exact hfrom hj₁3 h1
    · exact hfrom hj₂3 h2
  -- Key pair bound on `S6 ∩ Big3`: any distinct `u, v ∈ S6 ∩ Big3` satisfy `u + v < 20/17 - xmin`.
  have hBig3_pair_lt : ∀ u ∈ S6 ∩ Big3, ∀ v ∈ S6 ∩ Big3, u ≠ v →
      F.v u + F.v v < 20 / 17 - F.v gmin := by
    intro u hu v hv huv
    let U := Big3 \ {u, v}
    have huv_sub : ({u, v} : Finset (Fin m)) ⊆ Big3 :=
      Finset.insert_subset_iff.2
        ⟨(Finset.mem_inter.1 hu).2, Finset.singleton_subset_iff.2 (Finset.mem_inter.1 hv).2⟩
    have hBig3_card : Big3.card = 6 := by
      rw [Finset.card_union_of_disjoint (F.opt.pairwiseDisjoint hj12), hj₁3, hj₂3]
    have hU_card : U.card = 4 := by
      rw [Finset.card_sdiff_of_subset huv_sub, hBig3_card, Finset.card_pair huv]
    have hU_ge_last : F.cost (F.bin.bundle 3) ≤ F.cost U := by
      let I := U ∩ F.bin.bundle 3
      let Uout := U \ F.bin.bundle 3
      let Bout := F.bin.bundle 3 \ U
      have hcard_le : Bout.card ≤ Uout.card := by
        have h1 : Uout.card + I.card = U.card := Finset.card_sdiff_add_card_inter U (F.bin.bundle 3)
        have h2 : Bout.card + I.card = (F.bin.bundle 3).card := by
          have := Finset.card_sdiff_add_card_inter (F.bin.bundle 3) U
          rwa [Finset.inter_comm] at this
        omega
      have hBout_le : F.cost Bout ≤ (Bout.card : ℝ) * F.v x₁ := by
        calc
          F.cost Bout ≤ ∑ _g ∈ Bout, F.v x₁ :=
            Finset.sum_le_sum fun g hg ↦
              F.antitone (Finset.min'_le _ g (Finset.mem_sdiff.1 hg).1)
          _ = (Bout.card : ℝ) * F.v x₁ := by simp
      have hUout_ge : (Uout.card : ℝ) * F.v x₁ ≤ F.cost Uout := by
        calc
          (Uout.card : ℝ) * F.v x₁ = ∑ _g ∈ Uout, F.v x₁ := by simp
          _ ≤ ∑ g ∈ Uout, F.v g :=
            Finset.sum_le_sum fun g hg ↦ hall_ge_x1 g (Finset.mem_sdiff.1 hg).2
          _ = F.cost Uout := rfl
      have hU_split : F.cost U = F.cost Uout + F.cost I := by
        dsimp only [Uout, I]
        rw [← F.cost_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right),
          Finset.sdiff_union_inter]
      have hB_split : F.cost (F.bin.bundle 3) = F.cost Bout + F.cost I := by
        dsimp only [Bout, I]
        rw [← F.cost_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_left),
          Finset.inter_comm (s₁ := U), Finset.sdiff_union_inter]
      have hcard_cast : (Bout.card : ℝ) ≤ (Uout.card : ℝ) := by exact_mod_cast hcard_le
      nlinarith [F.nonneg x₁]
    have hBig3_cost : F.v u + F.v v + F.cost U ≤ 2 := by
      have h1 : F.cost Big3 = F.cost U + F.cost {u, v} := by
        rw [← F.cost_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset huv_sub]
      rw [F.cost_union (F.opt.pairwiseDisjoint hj12)] at h1
      have h2 : F.cost {u, v} = F.v u + F.v v := F.cost_pair huv
      have hopt1 : F.cost (F.opt.bundle j₁) ≤ 1 := F.opt_le_one j₁
      have hopt2 : F.cost (F.opt.bundle j₂) ≤ 1 := F.opt_le_one j₂
      linarith
    linarith
  have ha₁S : a₁ ∈ S6 :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [hB0_eq]; simp))
  have ha₂S : a₂ ∈ S6 :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [hB0_eq]; simp))
  have hb₁S : b₁ ∈ S6 :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [hB1_eq]; simp))
  have hb₂S : b₂ ∈ S6 :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [hB1_eq]; simp))
  have hc₁S : c₁ ∈ S6 := Finset.mem_union_right _ (by rw [hB2_eq]; simp)
  have hc₂S : c₂ ∈ S6 := Finset.mem_union_right _ (by rw [hB2_eq]; simp)
  have hbin_disj : ∀ {r s : Fin 4}, r ≠ s → ∀ x ∈ F.bin.bundle r, ∀ y ∈ F.bin.bundle s,
      x ≠ y := fun hrs x hx y hy heq ↦ hrs (F.bin.eq_of_mem_bundle hx (heq ▸ hy))
  have ha_gt : (20 : ℝ) / 17 < F.v a₁ + F.v a₂ + F.v gmin := by
    have h := F.skip_full (k := 0) (r := 3) (by decide) hgmin
    rwa [hB0_eq, F.cost_pair ha12.ne] at h
  have hb_gt : (20 : ℝ) / 17 < F.v b₁ + F.v b₂ + F.v gmin := by
    have h := F.skip_full (k := 1) (r := 3) (by decide) hgmin
    rwa [hB1_eq, F.cost_pair hb12.ne] at h
  have hc_gt : (20 : ℝ) / 17 < F.v c₁ + F.v c₂ + F.v gmin := by
    have h := F.skip_full (k := 2) (r := 3) (by decide) hgmin
    rwa [hB2_eq, F.cost_pair hc12.ne] at h
  have hstraddle : ∀ {k : Fin 4}, k < 2 → ∀ {y₁ y₂ : Fin m},
      F.bin.bundle k = {y₁, y₂} → c₁ < y₂ → y₁ < c₁ ∧ (20 : ℝ) / 17 < F.v y₁ + F.v c₁ := by
    intro k hk y₁ y₂ hBk hc1_lt
    have hy1_lt : y₁ < c₁ := by
      by_contra hnot
      have hemp : (F.bin.bundle k).filter (· < c₁) = ∅ := by
        ext z
        simp only [hBk, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hzlt⟩
        · exact hnot hzlt
        · exact not_lt_of_gt hc1_lt hzlt
      have hsk := F.skip hk c₁ (by rw [hB2_eq]; simp)
      rw [hemp, Finset.sum_empty, zero_add] at hsk
      linarith [F.v_le_one c₁]
    have hfilt : (F.bin.bundle k).filter (· < c₁) = {y₁} := by
      ext z
      simp only [hBk, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzlt⟩
        · rfl
        · exact (not_lt_of_gt hc1_lt hzlt).elim
      · rintro rfl; exact ⟨Or.inl rfl, hy1_lt⟩
    have hsk := F.skip hk c₁ (by rw [hB2_eq]; simp)
    rw [hfilt, Finset.sum_singleton] at hsk
    exact ⟨hy1_lt, hsk⟩
  -- 4-way split on `a₂ < c₁` and `b₂ < c₁`.
  by_cases ha2_c1 : a₂ < c₁
  · by_cases hb2_c1 : b₂ < c₁
    · -- Case 1: `a₂ < c₁` and `b₂ < c₁`.
      have hS6_card : S6.card = 6 := by
        have hd01 := F.bin.pairwiseDisjoint (by decide : (0 : Fin 4) ≠ 1)
        have hd02 := F.bin.pairwiseDisjoint (by decide : (0 : Fin 4) ≠ 2)
        have hd12 := F.bin.pairwiseDisjoint (by decide : (1 : Fin 4) ≠ 2)
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd02, hd12⟩),
          Finset.card_union_of_disjoint hd01, hc0, hc1, hc2]
      have hSmall2_card : Small2.card = 4 := by
        rw [Finset.card_union_of_disjoint (F.opt.pairwiseDisjoint hj34), hj₃2, hj₄2]
      have hS6_big_ge2 : 2 ≤ (S6 ∩ Big3).card := by
        have hsub : S6 ⊆ (S6 ∩ Big3) ∪ (S6 ∩ Small2) := by
          intro z hz
          rcases hpart z with hb | hs
          · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hz, hb⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hz, hs⟩)
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (S6 ∩ Big3) (S6 ∩ Small2)
        have h3 : (S6 ∩ Small2).card ≤ Small2.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (by omega : 1 < (S6 ∩ Big3).card)
      have hS6_ge_c1 : ∀ z ∈ S6, z ≠ c₂ → F.v c₁ ≤ F.v z := by
        intro z hz hzne
        rcases Finset.mem_union.1 hz with hz01 | hz2
        · rcases Finset.mem_union.1 hz01 with hz0 | hz1
          · rw [hB0_eq] at hz0
            rcases Finset.mem_insert.1 hz0 with rfl | hz0'
            · exact F.antitone (ha12.trans ha2_c1).le
            · rw [Finset.mem_singleton.1 hz0']; exact F.antitone ha2_c1.le
          · rw [hB1_eq] at hz1
            rcases Finset.mem_insert.1 hz1 with rfl | hz1'
            · exact F.antitone (hb12.trans hb2_c1).le
            · rw [Finset.mem_singleton.1 hz1']; exact F.antitone hb2_c1.le
        · rw [hB2_eq] at hz2
          rcases Finset.mem_insert.1 hz2 with rfl | hz2'
          · exact le_rfl
          · exact (hzne (Finset.mem_singleton.1 hz2')).elim
      have hS6_ge_c2 : ∀ z ∈ S6, F.v c₂ ≤ F.v z := by
        intro z hz
        by_cases hzc2 : z = c₂
        · subst hzc2; exact le_rfl
        · exact (F.antitone hc12.le).trans (hS6_ge_c1 z hz hzc2)
      have hlt := hBig3_pair_lt u hu v hv huv
      by_cases hu_c2 : u = c₂
      · have hv_ne : v ≠ c₂ := fun h ↦ huv (hu_c2.trans h.symm)
        linarith [hS6_ge_c2 u (Finset.mem_inter.1 hu).1,
          hS6_ge_c1 v (Finset.mem_inter.1 hv).1 hv_ne]
      · linarith [hS6_ge_c1 u (Finset.mem_inter.1 hu).1 hu_c2,
          hS6_ge_c2 v (Finset.mem_inter.1 hv).1]
    · -- Case 4: `a₂ < c₁` and `c₁ < b₂`.
      have hc1_lt_b2 : c₁ < b₂ := lt_of_le_of_ne (le_of_not_gt hb2_c1)
        (hbin_disj (by decide : (2 : Fin 4) ≠ 1) c₁ (by rw [hB2_eq]; simp)
          b₂ (by rw [hB1_eq]; simp))
      have ⟨_, hb1_c1_gt⟩ := hstraddle (k := 1) (by decide) hB1_eq hc1_lt_b2
      refine case_2224_mixed F hxmin_417 hj34 hj₃2 hj₄2 rfl hpart hBig3_le hBig3_pair_lt
        ha₁S ha₂S hc₁S hc₂S ha12 ha2_c1 hc12 hb1_c1_gt hc_gt ?_
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact hbin_disj (by decide : (1 : Fin 4) ≠ 0) b₁ (by rw [hB1_eq]; simp)
          y (by rw [hB0_eq]; simp)
      · rcases Finset.mem_insert.1 hy' with rfl | hy''
        · exact hbin_disj (by decide : (1 : Fin 4) ≠ 0) b₁ (by rw [hB1_eq]; simp)
            y (by rw [hB0_eq]; simp)
        · rw [Finset.mem_singleton.1 hy'']
          exact hbin_disj (by decide : (1 : Fin 4) ≠ 2) b₁ (by rw [hB1_eq]; simp)
            c₁ (by rw [hB2_eq]; simp)
  · have hc1_lt_a2 : c₁ < a₂ := lt_of_le_of_ne (le_of_not_gt ha2_c1)
      (hbin_disj (by decide : (2 : Fin 4) ≠ 0) c₁ (by rw [hB2_eq]; simp)
        a₂ (by rw [hB0_eq]; simp))
    have ⟨_, ha1_c1_gt⟩ := hstraddle (k := 0) (by decide) hB0_eq hc1_lt_a2
    by_cases hb2_c1 : b₂ < c₁
    · -- Case 3: `c₁ < a₂` and `b₂ < c₁`.
      refine case_2224_mixed F hxmin_417 hj34 hj₃2 hj₄2 rfl hpart hBig3_le hBig3_pair_lt
        hb₁S hb₂S hc₁S hc₂S hb12 hb2_c1 hc12 ha1_c1_gt hc_gt ?_
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact hbin_disj (by decide : (0 : Fin 4) ≠ 1) a₁ (by rw [hB0_eq]; simp)
          y (by rw [hB1_eq]; simp)
      · rcases Finset.mem_insert.1 hy' with rfl | hy''
        · exact hbin_disj (by decide : (0 : Fin 4) ≠ 1) a₁ (by rw [hB0_eq]; simp)
            y (by rw [hB1_eq]; simp)
        · rw [Finset.mem_singleton.1 hy'']
          exact hbin_disj (by decide : (0 : Fin 4) ≠ 2) a₁ (by rw [hB0_eq]; simp)
            c₁ (by rw [hB2_eq]; simp)
    · -- Case 2: `c₁ < a₂` and `c₁ < b₂`.
      have hc1_lt_b2 : c₁ < b₂ := lt_of_le_of_ne (le_of_not_gt hb2_c1)
        (hbin_disj (by decide : (2 : Fin 4) ≠ 1) c₁ (by rw [hB2_eq]; simp)
          b₂ (by rw [hB1_eq]; simp))
      have ⟨hb1_lt_c1, hb1_c1_gt⟩ := hstraddle (k := 1) (by decide) hB1_eq hc1_lt_b2
      have ha1_b1_gt : (20 : ℝ) / 17 < F.v a₁ + F.v b₁ := by
        linarith [F.antitone hb1_lt_c1.le]
      have hne_ab : a₁ ≠ b₁ := hbin_disj (by decide : (0 : Fin 4) ≠ 1) a₁
        (by rw [hB0_eq]; simp) b₁ (by rw [hB1_eq]; simp)
      have hne_ac : a₁ ≠ c₁ := hbin_disj (by decide : (0 : Fin 4) ≠ 2) a₁
        (by rw [hB0_eq]; simp) c₁ (by rw [hB2_eq]; simp)
      have hne_bc : b₁ ≠ c₁ := hbin_disj (by decide : (1 : Fin 4) ≠ 2) b₁
        (by rw [hB1_eq]; simp) c₁ (by rw [hB2_eq]; simp)
      have hkill_one_big : ∀ (z z₂ w₁ w₂ : Fin m),
          z ∈ S6 → z₂ ∈ S6 → z ≠ z₂ → z₂ ≠ w₁ → z₂ ≠ w₂ → w₁ ≠ w₂ →
          z ∈ Big3 →
          (20 : ℝ) / 17 < F.v z + F.v z₂ + F.v gmin →
          (20 : ℝ) / 17 < F.v z + F.v w₁ →
          (20 : ℝ) / 17 < F.v z + F.v w₂ →
          (20 : ℝ) / 17 < F.v w₁ + F.v w₂ → False := by
        intro z z₂ w₁ w₂ hzS hz2S hzz2 hz2w1 hz2w2 hw12 hz_big hzz2_gt hzw1 hzw2 hw12_gt
        have hz_le : F.v z ≤ 1 - 2 * F.v gmin := hBig3_le z hz_big
        have hw1_small : w₁ ∈ Small2 := (hpart w₁).resolve_left fun hb ↦ by
          linarith [hBig3_le w₁ hb]
        have hw2_small : w₂ ∈ Small2 := (hpart w₂).resolve_left fun hb ↦ by
          linarith [hBig3_le w₂ hb]
        have hz2_small : z₂ ∈ Small2 := (hpart z₂).resolve_left fun hb ↦ by
          linarith [hBig3_pair_lt z (Finset.mem_inter.2 ⟨hzS, hz_big⟩)
            z₂ (Finset.mem_inter.2 ⟨hz2S, hb⟩) hzz2]
        have hnot_same : ∀ j : Fin 4, ¬ (w₁ ∈ F.opt.bundle j ∧ w₂ ∈ F.opt.bundle j) := by
          rintro j ⟨h1, h2⟩
          have hsub : ({w₁, w₂} : Finset (Fin m)) ⊆ F.opt.bundle j :=
            Finset.insert_subset_iff.2 ⟨h1, Finset.singleton_subset_iff.2 h2⟩
          have hle1 : F.v w₁ + F.v w₂ ≤ 1 := by
            calc
              F.v w₁ + F.v w₂ = F.cost {w₁, w₂} := (F.cost_pair hw12).symm
              _ ≤ F.cost (F.opt.bundle j) := F.cost_mono hsub
              _ ≤ 1 := F.opt_le_one j
          linarith
        have hz2_share : (∃ j : Fin 4, z₂ ∈ F.opt.bundle j ∧ w₁ ∈ F.opt.bundle j) ∨
            (∃ j : Fin 4, z₂ ∈ F.opt.bundle j ∧ w₂ ∈ F.opt.bundle j) := by
          rcases Finset.mem_union.1 hw1_small with h13 | h14 <;>
          rcases Finset.mem_union.1 hw2_small with h23 | h24
          · exact (hnot_same j₃ ⟨h13, h23⟩).elim
          · rcases Finset.mem_union.1 hz2_small with hz3 | hz4
            · exact Or.inl ⟨j₃, hz3, h13⟩
            · exact Or.inr ⟨j₄, hz4, h24⟩
          · rcases Finset.mem_union.1 hz2_small with hz3 | hz4
            · exact Or.inr ⟨j₃, hz3, h23⟩
            · exact Or.inl ⟨j₄, hz4, h14⟩
          · exact (hnot_same j₄ ⟨h14, h24⟩).elim
        rcases hz2_share with ⟨j, hzj, hwj⟩ | ⟨j, hzj, hwj⟩
        · have hsub : ({z₂, w₁} : Finset (Fin m)) ⊆ F.opt.bundle j :=
            Finset.insert_subset_iff.2 ⟨hzj, Finset.singleton_subset_iff.2 hwj⟩
          have hle1 : F.v z₂ + F.v w₁ ≤ 1 := by
            calc
              F.v z₂ + F.v w₁ = F.cost {z₂, w₁} := (F.cost_pair hz2w1).symm
              _ ≤ F.cost (F.opt.bundle j) := F.cost_mono hsub
              _ ≤ 1 := F.opt_le_one j
          linarith
        · have hsub : ({z₂, w₂} : Finset (Fin m)) ⊆ F.opt.bundle j :=
            Finset.insert_subset_iff.2 ⟨hzj, Finset.singleton_subset_iff.2 hwj⟩
          have hle1 : F.v z₂ + F.v w₂ ≤ 1 := by
            calc
              F.v z₂ + F.v w₂ = F.cost {z₂, w₂} := (F.cost_pair hz2w2).symm
              _ ≤ F.cost (F.opt.bundle j) := F.cost_mono hsub
              _ ≤ 1 := F.opt_le_one j
          linarith
      have hnot_all_small : a₁ ∈ Big3 ∨ b₁ ∈ Big3 ∨ c₁ ∈ Big3 := by
        by_contra hnone; push Not at hnone
        have ha_s := (hpart a₁).resolve_left hnone.1
        have hb_s := (hpart b₁).resolve_left hnone.2.1
        have hc_s := (hpart c₁).resolve_left hnone.2.2
        have hno_pair : ∀ (x y : Fin m), x ≠ y → (20 : ℝ) / 17 < F.v x + F.v y →
            ∀ j : Fin 4, ¬ (x ∈ F.opt.bundle j ∧ y ∈ F.opt.bundle j) := by
          rintro x y hxy hgt j ⟨hx, hy⟩
          have hsub : ({x, y} : Finset (Fin m)) ⊆ F.opt.bundle j :=
            Finset.insert_subset_iff.2 ⟨hx, Finset.singleton_subset_iff.2 hy⟩
          have hle1 : F.v x + F.v y ≤ 1 := by
            calc
              F.v x + F.v y = F.cost {x, y} := (F.cost_pair hxy).symm
              _ ≤ F.cost (F.opt.bundle j) := F.cost_mono hsub
              _ ≤ 1 := F.opt_le_one j
          linarith
        rcases Finset.mem_union.1 ha_s with ha3 | ha4 <;>
        rcases Finset.mem_union.1 hb_s with hb3 | hb4 <;>
        rcases Finset.mem_union.1 hc_s with hc3 | hc4
        · exact hno_pair a₁ b₁ hne_ab ha1_b1_gt j₃ ⟨ha3, hb3⟩
        · exact hno_pair a₁ b₁ hne_ab ha1_b1_gt j₃ ⟨ha3, hb3⟩
        · exact hno_pair a₁ c₁ hne_ac ha1_c1_gt j₃ ⟨ha3, hc3⟩
        · exact hno_pair b₁ c₁ hne_bc hb1_c1_gt j₄ ⟨hb4, hc4⟩
        · exact hno_pair b₁ c₁ hne_bc hb1_c1_gt j₃ ⟨hb3, hc3⟩
        · exact hno_pair a₁ c₁ hne_ac ha1_c1_gt j₄ ⟨ha4, hc4⟩
        · exact hno_pair a₁ b₁ hne_ab ha1_b1_gt j₄ ⟨ha4, hb4⟩
        · exact hno_pair a₁ b₁ hne_ab ha1_b1_gt j₄ ⟨ha4, hb4⟩
      rcases hnot_all_small with ha_big | hb_big | hc_big
      · exact hkill_one_big a₁ a₂ b₁ c₁ ha₁S ha₂S ha12.ne
          (hbin_disj (by decide : (0 : Fin 4) ≠ 1) a₂ (by rw [hB0_eq]; simp)
            b₁ (by rw [hB1_eq]; simp))
          (hbin_disj (by decide : (0 : Fin 4) ≠ 2) a₂ (by rw [hB0_eq]; simp)
            c₁ (by rw [hB2_eq]; simp))
          hne_bc ha_big ha_gt ha1_b1_gt ha1_c1_gt hb1_c1_gt
      · exact hkill_one_big b₁ b₂ a₁ c₁ hb₁S hb₂S hb12.ne
          (hbin_disj (by decide : (1 : Fin 4) ≠ 0) b₂ (by rw [hB1_eq]; simp)
            a₁ (by rw [hB0_eq]; simp))
          (hbin_disj (by decide : (1 : Fin 4) ≠ 2) b₂ (by rw [hB1_eq]; simp)
            c₁ (by rw [hB2_eq]; simp))
          hne_ac hb_big hb_gt (by linarith) hb1_c1_gt ha1_c1_gt
      · exact hkill_one_big c₁ c₂ a₁ b₁ hc₁S hc₂S hc12.ne
          (hbin_disj (by decide : (2 : Fin 4) ≠ 0) c₂ (by rw [hB2_eq]; simp)
            a₁ (by rw [hB0_eq]; simp))
          (hbin_disj (by decide : (2 : Fin 4) ≠ 1) c₂ (by rw [hB2_eq]; simp)
            b₁ (by rw [hB1_eq]; simp))
          hne_ab hc_big hc_gt (by linarith) (by linarith) ha1_b1_gt

/-! ### Main 4-Agent FFD Theorem (`n = 4`, `α = 20 / 17`) -/

/-- Single-agent relaxed FFD theorem for `n = 4` and `α = 20 / 17`: the fourth bin has total cost
at most `20 / 17`. -/
theorem relaxedFFD_four_le {m : ℕ} (F : RelaxedFFD 4 m (20 / 17)) :
    F.cost (F.bin.bundle 3) ≤ 20 / 17 := by
  classical
  by_contra hover
  push Not at hover
  have hα1 : (1 : ℝ) < 20 / 17 := by norm_num
  obtain ⟨m', F', hm', hgmin, hmin, hover'⟩ := F.exists_pruned_overflow (by decide) hα1 hover
  revert m' F' hm' hgmin hmin hover'
  clear F hover m
  intro m F hm' hgmin hmin hover'
  let gmin : Fin m := ⟨m - 1, Nat.sub_lt hm' Nat.one_pos⟩
  change gmin ∈ F.bin.bundle 3 at hgmin
  change ∀ g : Fin m, F.v gmin ≤ F.v g at hmin
  change (20 : ℝ) / 17 < F.cost (F.bin.bundle 3) at hover'
  have hxmin_417 : (4 : ℝ) / 17 < F.v gmin := by
    have h := F.xmin_gt (by decide) hgmin hover'
    norm_num at h
    linarith
  -- Step 1: `3 ≤ |B_3| ≤ 4`.
  have hcard_ge3 : 3 ≤ (F.bin.bundle 3).card := F.three_le_card_last (by decide) hα1 hover'
  have hcard_le4 : (F.bin.bundle 3).card ≤ 4 := by
    by_contra h5
    have hge5 : (5 : ℝ) ≤ ((F.bin.bundle 3).card : ℝ) := by
      exact_mod_cast (by omega : 5 ≤ (F.bin.bundle 3).card)
    have hB3_ge : 5 * F.v gmin ≤ F.cost (F.bin.bundle 3) := by
      have h1 : ((F.bin.bundle 3).card : ℝ) * F.v gmin ≤ F.cost (F.bin.bundle 3) := by
        calc
          ((F.bin.bundle 3).card : ℝ) * F.v gmin = ∑ _g ∈ F.bin.bundle 3, F.v gmin := by simp
          _ ≤ ∑ g ∈ F.bin.bundle 3, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
          _ = F.cost (F.bin.bundle 3) := rfl
      nlinarith [F.nonneg gmin]
    have hsum := F.sum_bins_le
    rw [Fin.sum_univ_four] at hsum
    norm_num at hsum
    have h0 := F.skip_full (k := 0) (r := 3) (by decide) hgmin
    have h1 := F.skip_full (k := 1) (r := 3) (by decide) hgmin
    have h2 := F.skip_full (k := 2) (r := 3) (by decide) hgmin
    linarith
  -- Step 2: `F.cost (B_k) ≤ 20 / 17` for `k < 3`.
  have hbin_le_α : ∀ k : Fin 4, k < 3 → F.cost (F.bin.bundle k) ≤ 20 / 17 := by
    intro k hk
    by_contra hgt
    push Not at hgt
    have hsum := F.sum_bins_le
    rw [Fin.sum_univ_four] at hsum
    norm_num at hsum
    have hxmin_617 : (6 : ℝ) / 17 < F.v gmin := by
      match k with
      | 0 =>
        have h1 := F.skip_full (k := 1) (r := 3) (by decide) hgmin
        have h2 := F.skip_full (k := 2) (r := 3) (by decide) hgmin
        linarith
      | 1 =>
        have h0 := F.skip_full (k := 0) (r := 3) (by decide) hgmin
        have h2 := F.skip_full (k := 2) (r := 3) (by decide) hgmin
        linarith
      | 2 =>
        have h0 := F.skip_full (k := 0) (r := 3) (by decide) hgmin
        have h1 := F.skip_full (k := 1) (r := 3) (by decide) hgmin
        linarith
      | 3 => exact (lt_irrefl _ hk).elim
    rcases (by omega : (F.bin.bundle 3).card = 4 ∨ (F.bin.bundle 3).card ≤ 3) with h4 | h3le
    · have hB3_ge4 : 4 * F.v gmin ≤ F.cost (F.bin.bundle 3) := by
        calc
          4 * F.v gmin = ∑ _g ∈ F.bin.bundle 3, F.v gmin := by simp [h4]
          _ ≤ ∑ g ∈ F.bin.bundle 3, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
          _ = F.cost (F.bin.bundle 3) := rfl
      match k with
      | 0 =>
        have h1 := F.skip_full (k := 1) (r := 3) (by decide) hgmin
        have h2 := F.skip_full (k := 2) (r := 3) (by decide) hgmin
        linarith
      | 1 =>
        have h0 := F.skip_full (k := 0) (r := 3) (by decide) hgmin
        have h2 := F.skip_full (k := 2) (r := 3) (by decide) hgmin
        linarith
      | 2 =>
        have h0 := F.skip_full (k := 0) (r := 3) (by decide) hgmin
        have h1 := F.skip_full (k := 1) (r := 3) (by decide) hgmin
        linarith
      | 3 => exact (lt_irrefl _ hk).elim
    · have hc3 : (F.bin.bundle ⟨4 - 1, Nat.sub_lt (by decide) Nat.one_pos⟩).card = 3 := by
        change (F.bin.bundle 3).card = 3; omega
      have hle3 := F.xmin_le_third_of_card_three (by decide) hα1 hmin hgmin hc3
      linarith
  -- Step 3: `2 ≤ |B_k| ≤ 3` for all `k < 3`.
  have hcard_ge1 : ∀ k : Fin 4, k < 3 → 1 ≤ (F.bin.bundle k).card := by
    intro k hk
    by_contra h0
    have hemp : F.bin.bundle k = ∅ := Finset.card_eq_zero.1 (by omega)
    have hsk := F.skip_full hk hgmin
    rw [hemp, F.cost_empty, zero_add] at hsk
    linarith [F.v_le_one gmin]
  have hcard_ge2 : ∀ k : Fin 4, k < 3 → 2 ≤ (F.bin.bundle k).card := by
    intro k hk
    by_contra hlt2
    have hk1 : (F.bin.bundle k).card = 1 := by have := hcard_ge1 k hk; omega
    obtain ⟨m₂, F₂, hF₂⟩ := F.reduce_singleton_bin (by decide) hα1 hmin hgmin hk hk1
    change F₂.cost (F₂.bin.bundle 2) = F.cost (F.bin.bundle 3) at hF₂
    have hle := relaxedFFD_three_le (by norm_num : (15 : ℝ) / 13 ≤ 20 / 17) F₂
    linarith
  have hcard_le3 : ∀ k : Fin 4, k < 3 → (F.bin.bundle k).card ≤ 3 := by
    intro k hk
    by_contra h4
    have hge4 : (4 : ℝ) ≤ ((F.bin.bundle k).card : ℝ) := by
      exact_mod_cast (by omega : 4 ≤ (F.bin.bundle k).card)
    have hBk_ge : 4 * F.v gmin ≤ F.cost (F.bin.bundle k) := by
      have h1 : ((F.bin.bundle k).card : ℝ) * F.v gmin ≤ F.cost (F.bin.bundle k) := by
        calc
          ((F.bin.bundle k).card : ℝ) * F.v gmin = ∑ _g ∈ F.bin.bundle k, F.v gmin := by simp
          _ ≤ ∑ g ∈ F.bin.bundle k, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
          _ = F.cost (F.bin.bundle k) := rfl
      nlinarith [F.nonneg gmin]
    have hsum := F.sum_bins_le
    rw [Fin.sum_univ_four] at hsum
    norm_num at hsum
    match k with
    | 0 =>
      have h1 := F.skip_full (k := 1) (r := 3) (by decide) hgmin
      have h2 := F.skip_full (k := 2) (r := 3) (by decide) hgmin
      linarith
    | 1 =>
      have h0 := F.skip_full (k := 0) (r := 3) (by decide) hgmin
      have h2 := F.skip_full (k := 2) (r := 3) (by decide) hgmin
      linarith
    | 2 =>
      have h0 := F.skip_full (k := 0) (r := 3) (by decide) hgmin
      have h1 := F.skip_full (k := 1) (r := 3) (by decide) hgmin
      linarith
    | 3 => exact (lt_irrefl _ hk).elim
  have hmargin_24 : (4 : ℝ) ≤ ((4 - 1 : ℕ) : ℝ) * (20 / 17) + ((6 - 4 : ℕ) : ℝ) * F.v gmin := by
    norm_num; linarith
  -- Split on `|B_3| = 3` vs `|B_3| = 4`.
  rcases (by omega : (F.bin.bundle 3).card = 4 ∨ (F.bin.bundle 3).card ≤ 3) with hcard4 | hcard3_le
  · -- **CASE `|B_3| = 4`**
    have hall_lt_x1 := F.slast4_all_lt_x1 (by decide) (by decide) hmin hgmin hcard4 hmargin_24
    let x₁ : Fin m := (F.bin.bundle 3).min' (Finset.card_pos.1 (by omega))
    have hall_ge_x1 : ∀ c : Fin m, c ∉ F.bin.bundle 3 → F.v x₁ ≤ F.v c := by
      intro c hc
      obtain ⟨k, hck⟩ := F.bin_complete c
      have hklt : k < 3 := Fin.lt_def.2 (by
        have hkne : k ≠ 3 := fun h ↦ hc (h ▸ hck)
        have := k.isLt; have : k.val ≠ 3 := fun h ↦ hkne (Fin.ext h); omega)
      exact F.antitone (hall_lt_x1 k hklt c hck).le
    have hopt_le4 : ∀ j : Fin 4, (F.opt.bundle j).card ≤ 4 := by
      intro j; by_contra h5
      have hge5 : (5 : ℝ) ≤ ((F.opt.bundle j).card : ℝ) := by
        exact_mod_cast (by omega : 5 ≤ (F.opt.bundle j).card)
      have h1 : ((F.opt.bundle j).card : ℝ) * F.v gmin ≤ F.cost (F.opt.bundle j) := by
        calc
          ((F.opt.bundle j).card : ℝ) * F.v gmin = ∑ _g ∈ F.opt.bundle j, F.v gmin := by simp
          _ ≤ ∑ g ∈ F.opt.bundle j, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
          _ = F.cost (F.opt.bundle j) := rfl
      have hopt : F.cost (F.opt.bundle j) ≤ 1 := F.opt_le_one j
      nlinarith
    have h4bin_no_big : ∀ j : Fin 4, (F.opt.bundle j).card = 4 →
        ∀ c ∈ F.opt.bundle j, F.v x₁ ≤ F.v c → False := by
      intro j hj4 c hc hc_ge
      have hcard_er : ((F.opt.bundle j).erase c).card = 3 := by
        rw [Finset.card_erase_of_mem hc, hj4]
      have h1 : F.v x₁ + 3 * F.v gmin ≤ 1 := by
        have hsplit : F.cost (F.opt.bundle j) = F.v c + F.cost ((F.opt.bundle j).erase c) :=
          F.cost_add_erase hc
        have h2 : 3 * F.v gmin ≤ F.cost ((F.opt.bundle j).erase c) := by
          calc
            3 * F.v gmin = ∑ _g ∈ (F.opt.bundle j).erase c, F.v gmin := by simp [hcard_er]
            _ ≤ ∑ g ∈ (F.opt.bundle j).erase c, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
            _ = F.cost ((F.opt.bundle j).erase c) := rfl
        have hopt : F.cost (F.opt.bundle j) ≤ 1 := F.opt_le_one j
        linarith
      have hB3_le : F.cost (F.bin.bundle 3) ≤ 3 * F.v x₁ + F.v gmin := by
        have hcard_er : ((F.bin.bundle 3).erase gmin).card = 3 := by
          rw [Finset.card_erase_of_mem hgmin, hcard4]
        have hsplit : F.cost (F.bin.bundle 3) = F.v gmin + F.cost ((F.bin.bundle 3).erase gmin) :=
          F.cost_add_erase hgmin
        have h2 : F.cost ((F.bin.bundle 3).erase gmin) ≤ 3 * F.v x₁ := by
          calc
            F.cost ((F.bin.bundle 3).erase gmin)
                ≤ ∑ _g ∈ (F.bin.bundle 3).erase gmin, F.v x₁ :=
                  Finset.sum_le_sum fun g hg ↦
                    F.antitone (Finset.min'_le _ g (Finset.mem_of_mem_erase hg))
            _ = 3 * F.v x₁ := by simp [hcard_er]
        linarith
      linarith
    have hopt_le3 : ∀ j : Fin 4, (F.opt.bundle j).card ≤ 3 := by
      intro j
      by_contra h4
      have hj4 : (F.opt.bundle j).card = 4 := by have := hopt_le4 j; omega
      have hsub : F.opt.bundle j ⊆ (F.bin.bundle 3).erase x₁ := by
        intro c hc
        by_cases hc3 : c ∈ F.bin.bundle 3
        · refine Finset.mem_erase.2 ⟨fun heq ↦ h4bin_no_big j hj4 c hc (heq ▸ le_rfl), hc3⟩
        · exact (h4bin_no_big j hj4 c hc (hall_ge_x1 c hc3)).elim
      have hle := Finset.card_le_card hsub
      rw [hj4, Finset.card_erase_of_mem (Finset.min'_mem _ _), hcard4] at hle
      omega
    have htot_eq := F.sum_card_bins_eq_sum_card_opt
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at htot_eq
    have hsum_le12 : (F.bin.bundle 0).card + (F.bin.bundle 1).card +
        (F.bin.bundle 2).card + (F.bin.bundle 3).card ≤ 12 := by
      linarith [hopt_le3 0, hopt_le3 1, hopt_le3 2, hopt_le3 3]
    set S : ℕ := (F.bin.bundle 0).card + (F.bin.bundle 1).card + (F.bin.bundle 2).card
    have hS_bounds : 6 ≤ S ∧ S ≤ 8 := by
      have := hcard_ge2 0 (by decide); have := hcard_ge2 1 (by decide)
      have := hcard_ge2 2 (by decide); omega
    have hpair_ord : ∀ k : Fin 4, (F.bin.bundle k).card = 2 →
        ∃ p q : Fin m, p < q ∧ F.bin.bundle k = {p, q} := fun k hk2 ↦ by
      obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.1 hk2
      rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨u, v, h, heq⟩
      · exact ⟨v, u, h, by rw [heq, Finset.pair_comm]⟩
    have hbin2_not_both3 : ∀ {k : Fin 4}, k < 3 → (F.bin.bundle k).card = 2 →
        ∀ u v : Fin m, u ≠ v → F.bin.bundle k = {u, v} →
        ∀ j₁ j₂ : Fin 4, u ∈ F.opt.bundle j₁ → v ∈ F.opt.bundle j₂ →
        3 ≤ (F.opt.bundle j₁).card → 3 ≤ (F.opt.bundle j₂).card → False := by
      intro k hklt _ u v huv hkeq j₁ j₂ hju hjv hj1 hj2
      have huv_gt : (20 : ℝ) / 17 < F.v u + F.v v + F.v gmin := by
        have h := F.skip_full hklt hgmin
        rwa [hkeq, F.cost_pair huv] at h
      have hu_not : u ∉ F.bin.bundle 3 := fun hm ↦
        hklt.ne (F.bin.eq_of_mem_bundle (by rw [hkeq]; simp) hm)
      have hv_not : v ∉ F.bin.bundle 3 := fun hm ↦
        hklt.ne (F.bin.eq_of_mem_bundle (by rw [hkeq]; simp) hm)
      exact F.pair_in_three_item_opt_false (by decide) (by norm_num) hmin hcard4 hover'
        hall_ge_x1 huv hu_not hv_not huv_gt hju hjv hj1 hj2
    by_cases hS8 : S = 8
    · -- Subcase `S = 8`: all 4 optimal bins have size 3.
      have hall3 : ∀ j : Fin 4, (F.opt.bundle j).card = 3 := by
        intro j
        have := hopt_le3 0; have := hopt_le3 1; have := hopt_le3 2; have := hopt_le3 3
        match j with | 0 | 1 | 2 | 3 => omega
      have hex2 : ∃ k : Fin 4, k < 3 ∧ (F.bin.bundle k).card = 2 := by
        have := hcard_ge2 0 (by decide); have := hcard_ge2 1 (by decide)
        have := hcard_ge2 2 (by decide)
        by_cases h0 : (F.bin.bundle 0).card = 2
        · exact ⟨0, by decide, h0⟩
        · by_cases h1 : (F.bin.bundle 1).card = 2
          · exact ⟨1, by decide, h1⟩
          · exact ⟨2, by decide, by omega⟩
      obtain ⟨k, hklt, hk2⟩ := hex2
      obtain ⟨u, v, huv, hkeq⟩ := hpair_ord k hk2
      obtain ⟨ju, hju⟩ := F.opt_complete u
      obtain ⟨jv, hjv⟩ := F.opt_complete v
      exact hbin2_not_both3 hklt hk2 u v huv.ne hkeq ju jv hju hjv (hall3 ju).ge (hall3 jv).ge
    · by_cases hS7 : S = 7
      · -- Subcase `S = 7`: optimal bin sizes `(3, 3, 3, 2)`; two size-2 FFD bins.
        have hex_j2 : ∃ j₂ : Fin 4, (F.opt.bundle j₂).card = 2 ∧
            ∀ j : Fin 4, j ≠ j₂ → (F.opt.bundle j).card = 3 := by
          have := hopt_le3 0; have := hopt_le3 1; have := hopt_le3 2; have := hopt_le3 3
          by_cases h0 : (F.opt.bundle 0).card = 2
          · exact ⟨0, h0, fun j hj ↦ by
              match j with | 0 => exact (hj rfl).elim | 1 | 2 | 3 => omega⟩
          · by_cases h1 : (F.opt.bundle 1).card = 2
            · exact ⟨1, h1, fun j hj ↦ by
                match j with | 1 => exact (hj rfl).elim | 0 | 2 | 3 => omega⟩
            · by_cases h2 : (F.opt.bundle 2).card = 2
              · exact ⟨2, h2, fun j hj ↦ by
                  match j with | 2 => exact (hj rfl).elim | 0 | 1 | 3 => omega⟩
              · exact ⟨3, by omega, fun j hj ↦ by
                  match j with | 3 => exact (hj rfl).elim | 0 | 1 | 2 => omega⟩
        obtain ⟨j₂, hj₂_card, hother3⟩ := hex_j2
        have hex_pq : ∃ p q : Fin 4, p < q ∧ q < 3 ∧
            (F.bin.bundle p).card = 2 ∧ (F.bin.bundle q).card = 2 := by
          have := hcard_ge2 0 (by decide); have := hcard_ge2 1 (by decide)
          have := hcard_ge2 2 (by decide)
          have := hcard_le3 0 (by decide); have := hcard_le3 1 (by decide)
          have := hcard_le3 2 (by decide)
          by_cases h0 : (F.bin.bundle 0).card = 3
          · exact ⟨1, 2, by decide, by decide, by omega, by omega⟩
          · by_cases h1 : (F.bin.bundle 1).card = 3
            · exact ⟨0, 2, by decide, by decide, by omega, by omega⟩
            · exact ⟨0, 1, by decide, by decide, by omega, by omega⟩
        obtain ⟨p, q, hpq, hq3, hcp, hcq⟩ := hex_pq
        have hp3 : p < 3 := hpq.trans hq3
        obtain ⟨a₁, a₂, ha12, hBp_eq⟩ := hpair_ord p hcp
        obtain ⟨b₁, b₂, hb12, hBq_eq⟩ := hpair_ord q hcq
        have ha_not3 : ∀ x ∈ ({a₁, a₂} : Finset (Fin m)), x ∉ F.bin.bundle 3 := fun x hx hm ↦
          hp3.ne (F.bin.eq_of_mem_bundle (hBp_eq ▸ hx) hm)
        have hb_not3 : ∀ x ∈ ({b₁, b₂} : Finset (Fin m)), x ∉ F.bin.bundle 3 := fun x hx hm ↦
          hq3.ne (F.bin.eq_of_mem_bundle (hBq_eq ▸ hx) hm)
        have ha_gt : (20 : ℝ) / 17 < F.v a₁ + F.v a₂ + F.v gmin := by
          have h := F.skip_full hp3 hgmin
          rwa [hBp_eq, F.cost_pair ha12.ne] at h
        have hb_gt : (20 : ℝ) / 17 < F.v b₁ + F.v b₂ + F.v gmin := by
          have h := F.skip_full hq3 hgmin
          rwa [hBq_eq, F.cost_pair hb12.ne] at h
        have hnot_j2_le : ∀ z : Fin m, z ∉ F.opt.bundle j₂ → F.v z ≤ 1 - 2 * F.v gmin := by
          intro z hz
          obtain ⟨j, hj⟩ := F.opt_complete z
          have hj3 := hother3 j (fun h ↦ hz (h ▸ hj))
          have hsplit : F.cost (F.opt.bundle j) = F.v z + F.cost ((F.opt.bundle j).erase z) :=
            F.cost_add_erase hj
          have her : ((F.opt.bundle j).erase z).card = 2 := by rw [Finset.card_erase_of_mem hj, hj3]
          have h2 : 2 * F.v gmin ≤ F.cost ((F.opt.bundle j).erase z) := by
            calc
              2 * F.v gmin = ∑ _g ∈ (F.opt.bundle j).erase z, F.v gmin := by simp [her]
              _ ≤ ∑ g ∈ (F.opt.bundle j).erase z, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
              _ = F.cost ((F.opt.bundle j).erase z) := rfl
          have hopt : F.cost (F.opt.bundle j) ≤ 1 := F.opt_le_one j
          linarith
        have ha_hits : a₁ ∈ F.opt.bundle j₂ ∨ a₂ ∈ F.opt.bundle j₂ := by
          by_contra hnone; push Not at hnone
          obtain ⟨j1, hj1⟩ := F.opt_complete a₁
          obtain ⟨j2', hj2'⟩ := F.opt_complete a₂
          exact hbin2_not_both3 hp3 hcp a₁ a₂ ha12.ne hBp_eq j1 j2' hj1 hj2'
            (hother3 j1 fun h ↦ hnone.1 (h ▸ hj1)).ge (hother3 j2' fun h ↦ hnone.2 (h ▸ hj2')).ge
        have hb_hits : b₁ ∈ F.opt.bundle j₂ ∨ b₂ ∈ F.opt.bundle j₂ := by
          by_contra hnone; push Not at hnone
          obtain ⟨j1, hj1⟩ := F.opt_complete b₁
          obtain ⟨j2', hj2'⟩ := F.opt_complete b₂
          exact hbin2_not_both3 hq3 hcq b₁ b₂ hb12.ne hBq_eq j1 j2' hj1 hj2'
            (hother3 j1 fun h ↦ hnone.1 (h ▸ hj1)).ge (hother3 j2' fun h ↦ hnone.2 (h ▸ hj2')).ge
        have hab_disj : ∀ x ∈ ({a₁, a₂} : Finset (Fin m)),
            ∀ y ∈ ({b₁, b₂} : Finset (Fin m)), x ≠ y := fun x hx y hy heq ↦
          hpq.ne (F.bin.eq_of_mem_bundle (hBp_eq ▸ hx) (heq ▸ hBq_eq ▸ hy))
        by_cases ha2_b1 : a₂ < b₁
        · obtain ⟨u, huA, hu_not⟩ : ∃ u ∈ ({a₁, a₂} : Finset (Fin m)), u ∉ F.opt.bundle j₂ := by
            by_contra hall; push Not at hall
            have hsub : ({a₁, a₂} : Finset (Fin m)) ⊆ F.opt.bundle j₂ :=
              Finset.insert_subset_iff.2 ⟨hall a₁ (by simp),
                Finset.singleton_subset_iff.2 (hall a₂ (by simp))⟩
            have heq := Finset.eq_of_subset_of_card_le hsub
              (by rw [hj₂_card, Finset.card_pair ha12.ne])
            rcases hb_hits with h | h <;> rw [← heq] at h
            · exact hab_disj _ h b₁ (by simp) rfl
            · exact hab_disj _ h b₂ (by simp) rfl
          obtain ⟨v, hvB, hv_not⟩ : ∃ v ∈ ({b₁, b₂} : Finset (Fin m)), v ∉ F.opt.bundle j₂ := by
            by_contra hall; push Not at hall
            have hsub : ({b₁, b₂} : Finset (Fin m)) ⊆ F.opt.bundle j₂ :=
              Finset.insert_subset_iff.2 ⟨hall b₁ (by simp),
                Finset.singleton_subset_iff.2 (hall b₂ (by simp))⟩
            have heq := Finset.eq_of_subset_of_card_le hsub
              (by rw [hj₂_card, Finset.card_pair hb12.ne])
            rcases ha_hits with h | h <;> rw [← heq] at h
            · exact hab_disj a₁ (by simp) _ h rfl
            · exact hab_disj a₂ (by simp) _ h rfl
          have hu_ge : F.v b₁ ≤ F.v u := by
            rcases Finset.mem_insert.1 huA with rfl | h
            · exact F.antitone (ha12.trans ha2_b1).le
            · rw [Finset.mem_singleton.1 h]; exact F.antitone ha2_b1.le
          have hv_ge : F.v b₂ ≤ F.v v := by
            rcases Finset.mem_insert.1 hvB with rfl | h
            · exact F.antitone hb12.le
            · rw [Finset.mem_singleton.1 h]
          obtain ⟨ju, hju⟩ := F.opt_complete u
          obtain ⟨jv, hjv⟩ := F.opt_complete v
          exact F.pair_in_three_item_opt_false (by decide) (by norm_num) hmin hcard4 hover'
            hall_ge_x1 (hab_disj u huA v hvB) (ha_not3 u huA) (hb_not3 v hvB) (by linarith)
            hju hjv (hother3 ju fun h ↦ hu_not (h ▸ hju)).ge
            (hother3 jv fun h ↦ hv_not (h ▸ hjv)).ge
        · have hb1_lt_a2 : b₁ < a₂ :=
            lt_of_le_of_ne (le_of_not_gt ha2_b1) (hab_disj a₂ (by simp) b₁ (by simp)).symm
          have ha1_lt_b1 : a₁ < b₁ := by
            by_contra hnot
            have hemp : (F.bin.bundle p).filter (· < b₁) = ∅ := by
              ext c
              simp only [hBp_eq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false]
              rintro ⟨rfl | rfl, hclt⟩
              · exact hnot hclt
              · exact not_lt_of_gt hb1_lt_a2 hclt
            have hsk := F.skip hpq b₁ (by rw [hBq_eq]; simp)
            rw [hemp, Finset.sum_empty, zero_add] at hsk
            linarith [F.v_le_one b₁]
          have ha1_b1_gt : (20 : ℝ) / 17 < F.v a₁ + F.v b₁ := by
            have hfilt : (F.bin.bundle p).filter (· < b₁) = {a₁} := by
              ext c
              simp only [hBp_eq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hclt⟩
                · rfl
                · exact (not_lt_of_gt hb1_lt_a2 hclt).elim
              · rintro rfl; exact ⟨Or.inl rfl, ha1_lt_b1⟩
            have hsk := F.skip hpq b₁ (by rw [hBq_eq]; simp)
            rw [hfilt, Finset.sum_singleton] at hsk
            exact hsk
          have hnot_both : a₁ ∉ F.opt.bundle j₂ ∨ b₁ ∉ F.opt.bundle j₂ := by
            by_contra hboth; push Not at hboth
            have hsub : ({a₁, b₁} : Finset (Fin m)) ⊆ F.opt.bundle j₂ :=
              Finset.insert_subset_iff.2 ⟨hboth.1, Finset.singleton_subset_iff.2 hboth.2⟩
            have hle1 : F.v a₁ + F.v b₁ ≤ 1 := by
              calc
                F.v a₁ + F.v b₁ = F.cost {a₁, b₁} :=
                  (F.cost_pair (hab_disj a₁ (by simp) b₁ (by simp))).symm
                _ ≤ F.cost (F.opt.bundle j₂) := F.cost_mono hsub
                _ ≤ 1 := F.opt_le_one j₂
            linarith
          rcases hnot_both with ha1_out | hb1_out
          · have ha1_le : F.v a₁ ≤ 1 - 2 * F.v gmin := hnot_j2_le a₁ ha1_out
            have ha2_in : a₂ ∈ F.opt.bundle j₂ := ha_hits.resolve_left ha1_out
            have hb1_in : b₁ ∈ F.opt.bundle j₂ := by
              by_contra hb1_out'
              have hb1_le := hnot_j2_le b₁ hb1_out'
              linarith
            have hsub : ({b₁, a₂} : Finset (Fin m)) ⊆ F.opt.bundle j₂ :=
              Finset.insert_subset_iff.2 ⟨hb1_in, Finset.singleton_subset_iff.2 ha2_in⟩
            have hle1 : F.v b₁ + F.v a₂ ≤ 1 := by
              calc
                F.v b₁ + F.v a₂ = F.cost {b₁, a₂} :=
                  (F.cost_pair (hab_disj a₂ (by simp) b₁ (by simp)).symm).symm
                _ ≤ F.cost (F.opt.bundle j₂) := F.cost_mono hsub
                _ ≤ 1 := F.opt_le_one j₂
            linarith
          · have hb1_le : F.v b₁ ≤ 1 - 2 * F.v gmin := hnot_j2_le b₁ hb1_out
            have hb2_in : b₂ ∈ F.opt.bundle j₂ := hb_hits.resolve_left hb1_out
            have ha1_in : a₁ ∈ F.opt.bundle j₂ := by
              by_contra ha1_out'
              have ha1_le := hnot_j2_le a₁ ha1_out'
              linarith
            have hsub : ({a₁, b₂} : Finset (Fin m)) ⊆ F.opt.bundle j₂ :=
              Finset.insert_subset_iff.2 ⟨ha1_in, Finset.singleton_subset_iff.2 hb2_in⟩
            have hle1 : F.v a₁ + F.v b₂ ≤ 1 := by
              calc
                F.v a₁ + F.v b₂ = F.cost {a₁, b₂} :=
                  (F.cost_pair (hab_disj a₁ (by simp) b₂ (by simp))).symm
                _ ≤ F.cost (F.opt.bundle j₂) := F.cost_mono hsub
                _ ≤ 1 := F.opt_le_one j₂
            linarith
      · -- Subcase `S = 6`: `(2, 2, 2, 4)` handled by `relaxedFFD_four_case_2224`.
        have hc0 : (F.bin.bundle 0).card = 2 := by
          have := hcard_ge2 0 (by decide); have := hcard_ge2 1 (by decide)
          have := hcard_ge2 2 (by decide); omega
        have hc1 : (F.bin.bundle 1).card = 2 := by
          have := hcard_ge2 0 (by decide); have := hcard_ge2 1 (by decide)
          have := hcard_ge2 2 (by decide); omega
        have hc2 : (F.bin.bundle 2).card = 2 := by
          have := hcard_ge2 0 (by decide); have := hcard_ge2 1 (by decide)
          have := hcard_ge2 2 (by decide); omega
        exact relaxedFFD_four_case_2224 F hgmin hmin hover' hxmin_417 hcard4
          hall_ge_x1 hopt_le3 hc0 hc1 hc2
  · -- **CASE `|B_3| = 3`**
    have hcard3 : (F.bin.bundle 3).card = 3 := by omega
    have hbin_le2 := F.slast3_bin_card_le_two (by decide) (by decide) hmin hgmin hcard3 hover'
      hbin_le_α hmargin_24
    have hall2 : ∀ k : Fin 4, k < 3 → (F.bin.bundle k).card = 2 := fun k hk ↦ by
      have := hcard_ge2 k hk; have := hbin_le2 k hk; omega
    exact F.slast3_all_card_two_false (by decide) hα1 hmin hgmin hcard3 hover' hall2
      (by linarith) (by linarith)

/-- **4-agent symmetric `20/17`-MMS guarantee** ([HuangSegalHalevi2023]): for `4` agents with equal
entitlements `(1/4, 1/4, 1/4, 1/4)`, there always exists a `20/17`-`WMMS` assignment. -/
theorem exists_four_uniform_wmms {m : ℕ} (V : AdditiveValuation 4 m ℝ) :
    ∃ A : BundleAllocation 4 m, IsAlphaWMMS (Entitlements.uniform 4 (by decide)) V (20 / 17) A :=
  multiAgentFFD_reduction (by decide) (by norm_num) (fun F ↦ relaxedFFD_four_le F) V

/-- `bestApprox (Entitlements.uniform 4 _) ≤ 20 / 17`. -/
theorem bestApprox_four_uniform_le :
    bestApprox (Entitlements.uniform 4 (by decide)) ≤ 20 / 17 :=
  bestApprox_le (mem_achievableFactors_iff.2 fun _ V ↦ exists_four_uniform_wmms V)

end Papers.arxiv_2510_10698
