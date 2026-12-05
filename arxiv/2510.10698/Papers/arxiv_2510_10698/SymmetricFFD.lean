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


public import Papers.arxiv_2510_10698.RelaxedFFDHelpers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric 3-Agent `15/13`-MMS Guarantee

This module proves the `15/13`-MMS bound for `3` symmetric agents ([HuangSegalHalevi2023]) via the
single-agent relaxed FFD framework, stated for all `α ≥ 15 / 13` so that the singleton-bin
reduction for `4` agents at `α = 20 / 17` reduces directly to it.

## Main results

* `Papers.arxiv_2510_10698.relaxedFFD_three_le`: for `n = 3` and any `α ≥ 15 / 13`, the last
  bin of any `RelaxedFFD 3 m α` has total cost at most `α`.
* `Papers.arxiv_2510_10698.exists_three_uniform_wmms`: every symmetric `3`-agent chore division
  instance admits a `15/13`-`WMMS` assignment.
* `Papers.arxiv_2510_10698.bestApprox_three_uniform_le`:
  `bestApprox (Entitlements.uniform 3 _) ≤ 15 / 13`.
-/

public section

namespace Papers.arxiv_2510_10698

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Main 3-Agent FFD Theorem (`n = 3`, all `α ≥ 15 / 13`) -/

/-- Single-agent relaxed FFD theorem for `n = 3` and any `α ≥ 15 / 13`: the third bin has total
cost at most `α`. -/
theorem relaxedFFD_three_le {m : ℕ} {α : ℝ} (hα : 15 / 13 ≤ α) (F : RelaxedFFD 3 m α) :
    F.cost (F.bin.bundle 2) ≤ α := by
  classical
  by_contra hover
  push Not at hover
  have hα1 : 1 < α := by linarith
  -- Prune items strictly after the last item of `B_2`.
  obtain ⟨m', F', hm', hgmin, hmin, hover'⟩ := F.exists_pruned_overflow (by decide) hα1 hover
  revert m' F' hm' hgmin hmin hover'
  clear F hover m
  intro m F hm' hgmin hmin hover'
  let gmin : Fin m := ⟨m - 1, Nat.sub_lt hm' Nat.one_pos⟩
  change gmin ∈ F.bin.bundle 2 at hgmin
  change ∀ g : Fin m, F.v gmin ≤ F.v g at hmin
  change α < F.cost (F.bin.bundle 2) at hover'
  have hxmin_gt : (3 * α - 3) / 2 < F.v gmin := by
    have h := F.xmin_gt (by decide) hgmin hover'
    norm_num at h
    linarith
  have hxmin_313 : (3 : ℝ) / 13 < F.v gmin := by linarith
  -- Step 1: `3 ≤ |B_2| ≤ 4`.
  have hcard_ge3 : 3 ≤ (F.bin.bundle 2).card := F.three_le_card_last (by decide) hα1 hover'
  have hcard_le4 : (F.bin.bundle 2).card ≤ 4 := by
    by_contra h5
    have hge5 : (5 : ℝ) ≤ ((F.bin.bundle 2).card : ℝ) := by
      exact_mod_cast (by omega : 5 ≤ (F.bin.bundle 2).card)
    have hB2_ge : 5 * F.v gmin ≤ F.cost (F.bin.bundle 2) := by
      have h1 : ((F.bin.bundle 2).card : ℝ) * F.v gmin ≤ F.cost (F.bin.bundle 2) := by
        calc
          ((F.bin.bundle 2).card : ℝ) * F.v gmin = ∑ _g ∈ F.bin.bundle 2, F.v gmin := by simp
          _ ≤ ∑ g ∈ F.bin.bundle 2, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
          _ = F.cost (F.bin.bundle 2) := rfl
      nlinarith [F.nonneg gmin]
    have hsum := F.sum_bins_le
    rw [Fin.sum_univ_three] at hsum
    have h0 := F.skip_full (k := 0) (r := 2) (by decide) hgmin
    have h1 := F.skip_full (k := 1) (r := 2) (by decide) hgmin
    norm_num at hsum
    linarith
  -- Step 2: `F.cost (B_0) ≤ α` and `F.cost (B_1) ≤ α`!
  have hbin_le_α : ∀ k : Fin 3, k < 2 → F.cost (F.bin.bundle k) ≤ α := by
    intro k hk
    by_contra hgt
    push Not at hgt
    have hsum := F.sum_bins_le
    rw [Fin.sum_univ_three] at hsum
    norm_num at hsum
    have hB2_ge3 : 3 * F.v gmin ≤ F.cost (F.bin.bundle 2) := by
      have h1 : ((F.bin.bundle 2).card : ℝ) * F.v gmin ≤ F.cost (F.bin.bundle 2) := by
        calc
          ((F.bin.bundle 2).card : ℝ) * F.v gmin = ∑ _g ∈ F.bin.bundle 2, F.v gmin := by simp
          _ ≤ ∑ g ∈ F.bin.bundle 2, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
          _ = F.cost (F.bin.bundle 2) := rfl
      have h3 : (3 : ℝ) ≤ ((F.bin.bundle 2).card : ℝ) := by exact_mod_cast hcard_ge3
      nlinarith [F.nonneg gmin]
    match k with
    | 0 =>
      have h1 := F.skip_full (k := 1) (r := 2) (by decide) hgmin
      linarith
    | 1 =>
      have h0 := F.skip_full (k := 0) (r := 2) (by decide) hgmin
      linarith
    | 2 => exact (lt_irrefl _ hk).elim
  -- Step 3: `|B_0|, |B_1| ∈ {1, 2, 3}`.
  have hcard_ge1 : ∀ k : Fin 3, k < 2 → 1 ≤ (F.bin.bundle k).card := by
    intro k hk
    by_contra h0
    have hemp : F.bin.bundle k = ∅ := Finset.card_eq_zero.1 (by omega)
    have hsk := F.skip_full hk hgmin
    rw [hemp, F.cost_empty, zero_add] at hsk
    linarith [F.v_le_one gmin]
  have hcard_le3 : ∀ k : Fin 3, k < 2 → (F.bin.bundle k).card ≤ 3 := by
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
    rw [Fin.sum_univ_three] at hsum
    norm_num at hsum
    match k with
    | 0 =>
      have h1 := F.skip_full (k := 1) (r := 2) (by decide) hgmin
      linarith
    | 1 =>
      have h0 := F.skip_full (k := 0) (r := 2) (by decide) hgmin
      linarith
    | 2 => exact (lt_irrefl _ hk).elim
  have hmargin_23 : (3 : ℝ) ≤ ((3 - 1 : ℕ) : ℝ) * α + ((6 - 3 : ℕ) : ℝ) * F.v gmin := by
    norm_num; linarith
  -- Split on `|B_2| = 3` vs `|B_2| = 4`!
  rcases (by omega : (F.bin.bundle 2).card = 4 ∨ (F.bin.bundle 2).card ≤ 3) with hcard4 | hcard3_le
  · -- **CASE `|B_2| = 4`**
    have hall_lt_x1 := F.slast4_all_lt_x1 (by decide) (by decide) hmin hgmin hcard4 hmargin_23
    let x₁ : Fin m := (F.bin.bundle 2).min' (Finset.card_pos.1 (by omega))
    have hall_ge_x1 : ∀ c : Fin m, c ∉ F.bin.bundle 2 → F.v x₁ ≤ F.v c := by
      intro c hc
      obtain ⟨k, hck⟩ := F.bin_complete c
      have hklt : k < 2 := Fin.lt_def.2 (by
        have hkne : k ≠ 2 := fun h ↦ hc (h ▸ hck)
        have := k.isLt; have : k.val ≠ 2 := fun h ↦ hkne (Fin.ext h); omega)
      exact F.antitone (hall_lt_x1 k hklt c hck).le
    -- Neither `B_0` nor `B_1` can have size 1!
    have hcard_ge2 : ∀ k : Fin 3, k < 2 → 2 ≤ (F.bin.bundle k).card := by
      intro k hk
      by_contra hlt2
      have hk1 : (F.bin.bundle k).card = 1 := by have := hcard_ge1 k hk; omega
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hk1
      have hsk_a := F.skip_full hk hgmin
      rw [ha_eq, F.cost_singleton] at hsk_a
      obtain ⟨j₀, hj₀⟩ := F.opt_complete a
      have hopt_j₀ : F.opt.bundle j₀ = {a} := by
        ext g; simp only [Finset.mem_singleton]
        constructor
        · intro hg; by_contra hga
          have hsub : ({a, g} : Finset (Fin m)) ⊆ F.opt.bundle j₀ := by
            intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz'
            · exact hj₀
            · exact (Finset.mem_singleton.1 hz') ▸ hg
          have hle : F.v a + F.v g ≤ 1 := by
            calc
              F.v a + F.v g = F.cost {a, g} :=
                (F.cost_pair (Ne.symm hga)).symm
              _ ≤ F.cost (F.opt.bundle j₀) := F.cost_mono hsub
              _ ≤ 1 := F.opt_le_one j₀
          linarith [hmin g]
        · rintro rfl; exact hj₀
      -- Remaining 2 optimal bins hold `B_other ∪ B_2` (total cost ≤ 2).
      have hsum_rem : ∑ r ∈ Finset.univ.erase k, F.cost (F.bin.bundle r) ≤ 2 := by
        have h1 := F.sum_bins_eq_sum_opt
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ha_eq, hopt_j₀] at h1
        have h2 : ∑ j ∈ Finset.univ.erase j₀, F.cost (F.opt.bundle j) ≤ 2 := by
          calc
            ∑ j ∈ Finset.univ.erase j₀, F.cost (F.opt.bundle j)
                ≤ ∑ _j ∈ Finset.univ.erase j₀, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ F.opt_le_one j
            _ = 2 := by simp [Finset.card_erase_of_mem]
        linarith
      have hother_lt : ∀ r : Fin 3, r ≠ k → r ≠ 2 →
          F.cost (F.bin.bundle r) + F.cost (F.bin.bundle 2) ≤ 2 := by
        intro r hrk hr2
        have hsub : ({r, 2} : Finset (Fin 3)) ⊆ Finset.univ.erase k := by
          intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact Finset.mem_erase.2 ⟨hrk, Finset.mem_univ _⟩
          · rw [Finset.mem_singleton.1 hx']; exact Finset.mem_erase.2 ⟨hk.ne', Finset.mem_univ _⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ F.cost (F.bin.bundle x))
          hsub fun x _ _ ↦ F.cost_nonneg (F.bin.bundle x)
        rw [Finset.sum_pair hr2] at hle
        linarith
      have hrem_x4 : 2 * α - 2 < F.v gmin := by
        match k with
        | 0 => linarith [hother_lt 1 (by decide) (by decide),
            F.skip_full (k := 1) (r := 2) (by decide) hgmin]
        | 1 => linarith [hother_lt 0 (by decide) (by decide),
            F.skip_full (k := 0) (r := 2) (by decide) hgmin]
        | 2 => exact (lt_irrefl _ hk).elim
      have hB2_ge4 : 4 * F.v gmin ≤ F.cost (F.bin.bundle 2) := by
        calc
          4 * F.v gmin = ∑ _g ∈ F.bin.bundle 2, F.v gmin := by simp [hcard4]
          _ ≤ ∑ g ∈ F.bin.bundle 2, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
          _ = F.cost (F.bin.bundle 2) := rfl
      match k with
      | 0 => linarith [hother_lt 1 (by decide) (by decide),
          F.skip_full (k := 1) (r := 2) (by decide) hgmin]
      | 1 => linarith [hother_lt 0 (by decide) (by decide),
          F.skip_full (k := 0) (r := 2) (by decide) hgmin]
      | 2 => exact (lt_irrefl _ hk).elim
    -- Every optimal bin holds `≤ 4` items (`5 * xmin > 15/13 > 1`).
    have hopt_le4 : ∀ j : Fin 3, (F.opt.bundle j).card ≤ 4 := by
      intro j; by_contra h5
      have hge5 : (5 : ℝ) ≤ ((F.opt.bundle j).card : ℝ) := by
        exact_mod_cast (by omega : 5 ≤ (F.opt.bundle j).card)
      have h1 : ((F.opt.bundle j).card : ℝ) * F.v gmin ≤ F.cost (F.opt.bundle j) := by
        calc ((F.opt.bundle j).card : ℝ) * F.v gmin = ∑ _g ∈ F.opt.bundle j, F.v gmin := by simp
        _ ≤ ∑ g ∈ F.opt.bundle j, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
        _ = F.cost (F.opt.bundle j) := rfl
      have hopt : F.cost (F.opt.bundle j) ≤ 1 := F.opt_le_one j
      nlinarith
    -- Helper: if ANY optimal bin of size 4 contains an item `≥ v x₁`, then `v x₁ + 3*xmin ≤ 1`,
    -- which gives `α < 3 * v x₁ + xmin ≤ 3 - 8 * xmin`, contradicting `xmin > (3α - 3) / 2` (for `α
    -- ≥ 15/13`)!
    have h4bin_no_big : ∀ j : Fin 3, (F.opt.bundle j).card = 4 →
        ∀ c ∈ F.opt.bundle j, F.v x₁ ≤ F.v c → False := by
      intro j hj4 c hc hc_ge
      have hcard_er : ((F.opt.bundle j).erase c).card = 3 := by
        rw [Finset.card_erase_of_mem hc, hj4]
      have h1 : F.v x₁ + 3 * F.v gmin ≤ 1 := by
        have hsplit : F.cost (F.opt.bundle j) = F.v c + F.cost ((F.opt.bundle j).erase c) :=
          F.cost_add_erase hc
        have h2 : 3 * F.v gmin ≤ F.cost ((F.opt.bundle j).erase c) := by
          calc 3 * F.v gmin = ∑ _g ∈ (F.opt.bundle j).erase c, F.v gmin := by simp [hcard_er]
          _ ≤ ∑ g ∈ (F.opt.bundle j).erase c, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
          _ = F.cost ((F.opt.bundle j).erase c) := rfl
        have hopt : F.cost (F.opt.bundle j) ≤ 1 := F.opt_le_one j
        linarith
      have hB2_le : F.cost (F.bin.bundle 2) ≤ 3 * F.v x₁ + F.v gmin := by
        have hcard_er : ((F.bin.bundle 2).erase gmin).card = 3 := by
          rw [Finset.card_erase_of_mem hgmin, hcard4]
        have hsplit : F.cost (F.bin.bundle 2) =
          F.v gmin + F.cost ((F.bin.bundle 2).erase gmin) :=
          F.cost_add_erase hgmin
        have h2 : F.cost ((F.bin.bundle 2).erase gmin) ≤ 3 * F.v x₁ := by
          calc F.cost ((F.bin.bundle 2).erase gmin)
              ≤ ∑ _g ∈ (F.bin.bundle 2).erase gmin, F.v x₁ :=
                Finset.sum_le_sum fun g hg ↦
                  F.antitone (Finset.min'_le _ g (Finset.mem_of_mem_erase hg))
            _ = 3 * F.v x₁ := by simp [hcard_er]
        linarith
      linarith
    -- Every optimal bin of size 4 must therefore be contained in `(B_2).erase x₁` (only 3 items!),
    -- IMPOSSIBLE!
    have hopt_le3 : ∀ j : Fin 3, (F.opt.bundle j).card ≤ 3 := by
      intro j
      by_contra h4
      have hj4 : (F.opt.bundle j).card = 4 := by have := hopt_le4 j; omega
      have hsub : F.opt.bundle j ⊆ (F.bin.bundle 2).erase x₁ := by
        intro c hc
        by_cases hc2 : c ∈ F.bin.bundle 2
        · refine Finset.mem_erase.2 ⟨fun heq ↦ h4bin_no_big j hj4 c hc (heq ▸ le_rfl), hc2⟩
        · exact (h4bin_no_big j hj4 c hc (hall_ge_x1 c hc2)).elim
      have hle := Finset.card_le_card hsub
      rw [hj4, Finset.card_erase_of_mem (Finset.min'_mem _ _), hcard4] at hle
      omega
    -- NOW `|O_0|, |O_1|, |O_2| ≤ 3`! So TOTAL ITEMS `≤ 9`, which IMMEDIATELY kills `(3, 3, 4)` (10
    -- items)!
    have htot_eq := F.sum_card_bins_eq_sum_card_opt
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at htot_eq
    have hsum_le9 : (F.bin.bundle 0).card + (F.bin.bundle 1).card + (F.bin.bundle 2).card ≤ 9 := by
      linarith [hopt_le3 0, hopt_le3 1, hopt_le3 2]
    -- Helper: if some `k < 2` has `|B_k| = 2` and BOTH items lie in 3-item optimal bins, DEAD by
    -- `pair_in_three_item_opt_false`!
    -- Check `s0 + s1 = 5` (so total = 9 → ALL 3 optimal bins have size 3!) vs `s0 = s1 = 2` (total
    -- = 8 → sizes `(3, 3, 2)`)!
    by_cases hsum5 : (F.bin.bundle 0).card + (F.bin.bundle 1).card = 5
    · -- `(2, 3, 4)` or `(3, 2, 4)`: total = 9, so `|O_0| = |O_1| = |O_2| = 3`!
      have hall3 : ∀ j : Fin 3, (F.opt.bundle j).card = 3 := by
        intro j; have := hopt_le3 0; have := hopt_le3 1; have := hopt_le3 2
        match j with | 0 | 1 | 2 => omega
      have hex2 : ∃ k : Fin 3, k < 2 ∧ (F.bin.bundle k).card = 2 := by
        have h0 := hcard_ge2 0 (by decide); have h1 := hcard_ge2 1 (by decide)
        by_cases hc0 : (F.bin.bundle 0).card = 2
        · exact ⟨0, by decide, hc0⟩
        · exact ⟨1, by decide, by omega⟩
      obtain ⟨k, hklt, hk2⟩ := hex2
      obtain ⟨u, v, huv, hkeq⟩ := Finset.card_eq_two.1 hk2
      obtain ⟨ju, hju⟩ := F.opt_complete u
      obtain ⟨jv, hjv⟩ := F.opt_complete v
      have huv_gt : α < F.v u + F.v v + F.v gmin := by
        have h := F.skip_full hklt hgmin
        rwa [hkeq, F.cost_pair huv] at h
      have hu_not : u ∉ F.bin.bundle 2 := fun hm ↦
        hklt.ne (F.bin.eq_of_mem_bundle (by rw [hkeq]; simp) hm)
      have hv_not : v ∉ F.bin.bundle 2 := fun hm ↦
        hklt.ne (F.bin.eq_of_mem_bundle (by rw [hkeq]; simp) hm)
      exact F.pair_in_three_item_opt_false (by decide) (by linarith) hmin hcard4 hover'
        hall_ge_x1 huv hu_not hv_not huv_gt hju hjv (hall3 ju).ge (hall3 jv).ge
    · -- **`(2, 2, 4)`**: total = 8, so optimal bin sizes are a permutation of `(3, 3, 2)`!
      have hc0 : (F.bin.bundle 0).card = 2 := by
        have := hcard_ge2 0 (by decide); have := hcard_ge2 1 (by decide); omega
      have hc1 : (F.bin.bundle 1).card = 2 := by
        have := hcard_ge2 0 (by decide); have := hcard_ge2 1 (by decide); omega
      -- Find the unique optimal bin `j2` of size 2; the other two bins have size 3!
      have hex_j2 : ∃ j₂ : Fin 3, (F.opt.bundle j₂).card = 2 ∧
          ∀ j : Fin 3, j ≠ j₂ → (F.opt.bundle j).card = 3 := by
        have h0 := hopt_le3 0; have h1 := hopt_le3 1; have h2 := hopt_le3 2
        by_cases h02 : (F.opt.bundle 0).card = 2
        · exact ⟨0, h02, fun j hj ↦ by match j with | 0 => exact (hj rfl).elim | 1 | 2 => omega⟩
        · by_cases h12 : (F.opt.bundle 1).card = 2
          · exact ⟨1, h12, fun j hj ↦ by match j with | 1 => exact (hj rfl).elim | 0 | 2 => omega⟩
          · exact ⟨2, by omega,
              fun j hj ↦ by match j with | 2 => exact (hj rfl).elim | 0 | 1 => omega⟩
      obtain ⟨j₂, hj₂_card, hother3⟩ := hex_j2
      -- Extract `B_0 = {a₁, a₂}` (`a₁ < a₂`) and `B_1 = {b₁, b₂}` (`b₁ < b₂`).
      have hpair_ord : ∀ k : Fin 3, (F.bin.bundle k).card = 2 →
          ∃ p q : Fin m, p < q ∧ F.bin.bundle k = {p, q} := fun k hk2 ↦ by
        obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.1 hk2
        rcases lt_or_gt_of_ne huv with h | h
        · exact ⟨u, v, h, heq⟩
        · exact ⟨v, u, h, by rw [heq, Finset.pair_comm]⟩
      obtain ⟨a₁, a₂, ha12, hB0_eq⟩ := hpair_ord 0 hc0
      obtain ⟨b₁, b₂, hb12, hB1_eq⟩ := hpair_ord 1 hc1
      have ha_not2 : ∀ x ∈ ({a₁, a₂} : Finset (Fin m)), x ∉ F.bin.bundle 2 := fun x hx hm ↦
        (by decide : (0 : Fin 3) ≠ 2) (F.bin.eq_of_mem_bundle (hB0_eq ▸ hx) hm)
      have hb_not2 : ∀ x ∈ ({b₁, b₂} : Finset (Fin m)), x ∉ F.bin.bundle 2 := fun x hx hm ↦
        (by decide : (1 : Fin 3) ≠ 2) (F.bin.eq_of_mem_bundle (hB1_eq ▸ hx) hm)
      have ha_gt : α < F.v a₁ + F.v a₂ + F.v gmin := by
        have h := F.skip_full (k := 0) (r := 2) (by decide) hgmin
        rwa [hB0_eq, F.cost_pair ha12.ne] at h
      have hb_gt : α < F.v b₁ + F.v b₂ + F.v gmin := by
        have h := F.skip_full (k := 1) (r := 2) (by decide) hgmin
        rwa [hB1_eq, F.cost_pair hb12.ne] at h
      -- Any item outside `O_{j₂}` lies in a 3-item optimal bin, hence has `v ≤ 1 - 2*xmin`.
      have hnot_j2_le : ∀ z : Fin m, z ∉ F.opt.bundle j₂ → F.v z ≤ 1 - 2 * F.v gmin := by
        intro z hz
        obtain ⟨j, hj⟩ := F.opt_complete z
        have hne : j ≠ j₂ := fun heq ↦ hz (heq ▸ hj)
        have hj3 := hother3 j hne
        have hsplit : F.cost (F.opt.bundle j) = F.v z + F.cost ((F.opt.bundle j).erase z) :=
          F.cost_add_erase hj
        have her : ((F.opt.bundle j).erase z).card = 2 := by rw [Finset.card_erase_of_mem hj, hj3]
        have h2 : 2 * F.v gmin ≤ F.cost ((F.opt.bundle j).erase z) := by
          calc 2 * F.v gmin = ∑ _g ∈ (F.opt.bundle j).erase z, F.v gmin := by simp [her]
          _ ≤ ∑ g ∈ (F.opt.bundle j).erase z, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
          _ = F.cost ((F.opt.bundle j).erase z) := rfl
        have hopt : F.cost (F.opt.bundle j) ≤ 1 := F.opt_le_one j
        linarith
      -- Also neither `{a₁, a₂}` nor `{b₁, b₂}` can be completely disjoint from `O_{j₂}`!
      have ha_hits : a₁ ∈ F.opt.bundle j₂ ∨ a₂ ∈ F.opt.bundle j₂ := by
        by_contra hnone; push Not at hnone
        obtain ⟨j1, hj1⟩ := F.opt_complete a₁
        obtain ⟨j2', hj2'⟩ := F.opt_complete a₂
        exact F.pair_in_three_item_opt_false (by decide) (by linarith) hmin hcard4 hover'
          hall_ge_x1 ha12.ne (ha_not2 a₁ (by simp)) (ha_not2 a₂ (by simp)) ha_gt hj1 hj2'
          (hother3 j1 fun h ↦ hnone.1 (h ▸ hj1)).ge (hother3 j2' fun h ↦ hnone.2 (h ▸ hj2')).ge
      have hb_hits : b₁ ∈ F.opt.bundle j₂ ∨ b₂ ∈ F.opt.bundle j₂ := by
        by_contra hnone; push Not at hnone
        obtain ⟨j1, hj1⟩ := F.opt_complete b₁
        obtain ⟨j2', hj2'⟩ := F.opt_complete b₂
        exact F.pair_in_three_item_opt_false (by decide) (by linarith) hmin hcard4 hover'
          hall_ge_x1 hb12.ne (hb_not2 b₁ (by simp)) (hb_not2 b₂ (by simp)) hb_gt hj1 hj2'
          (hother3 j1 fun h ↦ hnone.1 (h ▸ hj1)).ge (hother3 j2' fun h ↦ hnone.2 (h ▸ hj2')).ge
      -- Since `|O_{j₂}| = 2` and `{a₁, a₂}` and `{b₁, b₂}` are disjoint, `O_{j₂}` contains EXACTLY
      -- one of `{a₁, a₂}` and EXACTLY one of `{b₁, b₂}`!
      have hab_disj : ∀ x ∈ ({a₁, a₂} : Finset (Fin m)), ∀ y ∈ ({b₁, b₂} : Finset (Fin m)), x ≠ y :=
        fun x hx y hy heq ↦ (by decide : (0 : Fin 3) ≠ 1)
          (F.bin.eq_of_mem_bundle (hB0_eq ▸ hx) (heq ▸ hB1_eq ▸ hy))
      -- Compare `a₂` vs `b₁`!
      by_cases ha2_b1 : a₂ < b₁
      · -- Case `a₁ < a₂ < b₁ < b₂`: one of `{a₁, a₂, b₁}` is outside `O_{j₂}`,
        -- hence `F.v b₁ ≤ 1 - 2 * xmin`, so `α < F.v b₁ + F.v b₂ + xmin ≤ 2 - 3 * xmin`.
        -- Meanwhile `O_other1 ∪ O_other2` has the other `a_i` and `b_j` (with `a_i ≥ a₂ ≥ b₁` and
        -- `b_j ≥ b₂`),
        -- so `a_i + b_j ≥ b₁ + b₂ > α - xmin`, contradicting `pair_in_three_item_opt_false`!
        have hb1_le : F.v b₁ ≤ 1 - 2 * F.v gmin := by
          by_cases h1 : a₁ ∈ F.opt.bundle j₂
          · by_cases h2 : a₂ ∈ F.opt.bundle j₂
            · have heq : F.opt.bundle j₂ = {a₁, a₂} :=
                (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.2 ⟨h1,
                  Finset.singleton_subset_iff.2 h2⟩) (by rw [hj₂_card,
                    Finset.card_pair ha12.ne])).symm
              exact hnot_j2_le b₁ (by rw [heq]; simp [hab_disj a₁ (by simp) b₁ (by simp) |>.symm,
                hab_disj a₂ (by simp) b₁ (by simp) |>.symm])
            · exact (F.antitone ha2_b1.le).trans (hnot_j2_le a₂ h2)
          · exact (F.antitone (ha12.trans ha2_b1).le).trans (hnot_j2_le a₁ h1)
        -- Pick the elements of `{a₁, a₂}` and `{b₁, b₂}` NOT in `O_{j₂}`!
        obtain ⟨u, huA, hu_not⟩ : ∃ u ∈ ({a₁, a₂} : Finset (Fin m)), u ∉ F.opt.bundle j₂ := by
          by_contra hall; push Not at hall
          have hsub : ({a₁, a₂} : Finset (Fin m)) ⊆ F.opt.bundle j₂ :=
            Finset.insert_subset_iff.2 ⟨hall a₁ (by simp),
              Finset.singleton_subset_iff.2 (hall a₂ (by simp))⟩
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hj₂_card,
            Finset.card_pair ha12.ne])
          rcases hb_hits with h | h <;> rw [← heq] at h
          · exact hab_disj _ h b₁ (by simp) rfl
          · exact hab_disj _ h b₂ (by simp) rfl
        obtain ⟨v, hvB, hv_not⟩ : ∃ v ∈ ({b₁, b₂} : Finset (Fin m)), v ∉ F.opt.bundle j₂ := by
          by_contra hall; push Not at hall
          have hsub : ({b₁, b₂} : Finset (Fin m)) ⊆ F.opt.bundle j₂ :=
            Finset.insert_subset_iff.2 ⟨hall b₁ (by simp),
              Finset.singleton_subset_iff.2 (hall b₂ (by simp))⟩
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hj₂_card,
            Finset.card_pair hb12.ne])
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
        exact F.pair_in_three_item_opt_false (by decide) (by linarith) hmin hcard4 hover'
          hall_ge_x1 (hab_disj u huA v hvB) (ha_not2 u huA) (hb_not2 v hvB) (by linarith)
          hju hjv (hother3 ju fun h ↦ hu_not (h ▸ hju)).ge (hother3 jv fun h ↦ hv_not (h ▸ hjv)).ge
      · -- Case `b₁ < a₂` (since `a₂ ≠ b₁`): by FFD skip of `b₁` on `B_0`, `a₁ + b₁ > α > 1`!
        have hb1_lt_a2 : b₁ < a₂ :=
          lt_of_le_of_ne (le_of_not_gt ha2_b1) (hab_disj a₂ (by simp) b₁ (by simp)).symm
        have ha1_lt_b1 : a₁ < b₁ := by
          by_contra hnot
          have hemp : (F.bin.bundle 0).filter (· < b₁) = ∅ := by
            ext c; simp only [hB0_eq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false]
            rintro ⟨rfl | rfl, hclt⟩
            · exact hnot hclt
            · exact not_lt_of_gt hb1_lt_a2 hclt
          have hsk := F.skip (k := 0) (r := 1) (by decide) b₁ (by rw [hB1_eq]; simp)
          rw [hemp, Finset.sum_empty, zero_add] at hsk
          linarith [F.v_le_one b₁]
        have ha1_b1_gt : α < F.v a₁ + F.v b₁ := by
          have hfilt : (F.bin.bundle 0).filter (· < b₁) = {a₁} := by
            ext c; simp only [hB0_eq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hclt⟩
              · rfl
              · exact (not_lt_of_gt hb1_lt_a2 hclt).elim
            · rintro rfl; exact ⟨Or.inl rfl, ha1_lt_b1⟩
          have hsk := F.skip (k := 0) (r := 1) (by decide) b₁ (by rw [hB1_eq]; simp)
          rw [hfilt, Finset.sum_singleton] at hsk
          exact hsk
        -- `a₁` and `b₁` cannot both lie in `O_{j₂}` (since `a₁ + b₁ > α > 1`)!
        have hnot_both : a₁ ∉ F.opt.bundle j₂ ∨ b₁ ∉ F.opt.bundle j₂ := by
          by_contra hboth; push Not at hboth
          have hsub : ({a₁, b₁} : Finset (Fin m)) ⊆ F.opt.bundle j₂ :=
            Finset.insert_subset_iff.2 ⟨hboth.1, Finset.singleton_subset_iff.2 hboth.2⟩
          have hle1 : F.v a₁ + F.v b₁ ≤ 1 := by
            calc F.v a₁ + F.v b₁ = F.cost {a₁, b₁} :=
                  (F.cost_pair (hab_disj a₁ (by simp) b₁ (by simp))).symm
              _ ≤ F.cost (F.opt.bundle j₂) := F.cost_mono hsub
              _ ≤ 1 := F.opt_le_one j₂
          linarith
        rcases hnot_both with ha1_out | hb1_out
        · -- `a₁ ∉ O_{j₂}` gives `a₁ ≤ 1 - 2*xmin`, so `b₁ > 1 - 2*xmin`, hence `b₁ ∈ O_{j₂}`!
          -- And `a₂ ∈ O_{j₂}` (by `ha_hits`), so `O_{j₂} = {b₁, a₂}` gives `b₁ + a₂ ≤ 1`,
          -- hence `a₁ + a₂ + xmin < (1 - 2*xmin) + (1 - (α - 1 + 2*xmin)) + xmin = 3 - α - 3*xmin`,
          -- giving `3*xmin < 3 - 2*α` which contradicts `xmin > (3α - 3) / 2` for `α ≥ 15/13`!!
          have ha1_le : F.v a₁ ≤ 1 - 2 * F.v gmin := hnot_j2_le a₁ ha1_out
          have ha2_in : a₂ ∈ F.opt.bundle j₂ := ha_hits.resolve_left ha1_out
          have hb1_in : b₁ ∈ F.opt.bundle j₂ := by
            by_contra hb1_out'
            have hb1_le := hnot_j2_le b₁ hb1_out'
            linarith
          have hsub : ({b₁, a₂} : Finset (Fin m)) ⊆ F.opt.bundle j₂ :=
            Finset.insert_subset_iff.2 ⟨hb1_in, Finset.singleton_subset_iff.2 ha2_in⟩
          have hle1 : F.v b₁ + F.v a₂ ≤ 1 := by
            calc F.v b₁ + F.v a₂ = F.cost {b₁, a₂} :=
                  (F.cost_pair (hab_disj a₂ (by simp) b₁ (by simp)).symm).symm
              _ ≤ F.cost (F.opt.bundle j₂) := F.cost_mono hsub
              _ ≤ 1 := F.opt_le_one j₂
          linarith
        · -- Symmetric: `b₁ ∉ O_{j₂}` gives `b₁ ≤ 1 - 2*xmin`, `a₁, b₂ ∈ O_{j₂}`, `a₁ + b₂ ≤ 1`!
          have hb1_le : F.v b₁ ≤ 1 - 2 * F.v gmin := hnot_j2_le b₁ hb1_out
          have hb2_in : b₂ ∈ F.opt.bundle j₂ := hb_hits.resolve_left hb1_out
          have ha1_in : a₁ ∈ F.opt.bundle j₂ := by
            by_contra ha1_out'
            have ha1_le := hnot_j2_le a₁ ha1_out'
            linarith
          have hsub : ({a₁, b₂} : Finset (Fin m)) ⊆ F.opt.bundle j₂ :=
            Finset.insert_subset_iff.2 ⟨ha1_in, Finset.singleton_subset_iff.2 hb2_in⟩
          have hle1 : F.v a₁ + F.v b₂ ≤ 1 := by
            calc F.v a₁ + F.v b₂ = F.cost {a₁, b₂} :=
                  (F.cost_pair (hab_disj a₁ (by simp) b₂ (by simp))).symm
              _ ≤ F.cost (F.opt.bundle j₂) := F.cost_mono hsub
              _ ≤ 1 := F.opt_le_one j₂
          linarith
  · -- **CASE `|B_2| = 3`**
    have hcard3 : (F.bin.bundle 2).card = 3 := by omega
    have hbin_le2 := F.slast3_bin_card_le_two (by decide) (by decide) hmin hgmin hcard3 hover'
      hbin_le_α hmargin_23
    -- If both `|B_0| = 2` and `|B_1| = 2`, apply our Unified `slast = 3` Theorem!
    by_cases hall2 : ∀ k : Fin 3, k < 2 → (F.bin.bundle k).card = 2
    · exact F.slast3_all_card_two_false (by decide) hα1 hmin hgmin hcard3 hover' hall2
        (by linarith) (by linarith)
    -- Otherwise, some `k₀ < 2` has `|B_{k₀}| = 1`! Remove `B_{k₀}` and its optimal bin!
    push Not at hall2
    obtain ⟨k₀, hk₀, hne2⟩ := hall2
    have hk₀_1 : (F.bin.bundle k₀).card = 1 := by
      have := hcard_ge1 k₀ hk₀; have := hbin_le2 k₀ hk₀; omega
    obtain ⟨m₂, F₂, hF₂_cost⟩ := F.reduce_singleton_bin (by decide) hα1 hmin hgmin hk₀ hk₀_1
    -- Now `F₂` is a `RelaxedFFD 2 m₂ α` with `F₂.cost (F₂.bin.bundle 1) > α`, `|B_1| = 3`,
    -- `|B_0| ≤ 2`, and `xmin ≤ 1 / 3`! Wait: check `F₂` directly in 10 lines!
    change F₂.cost (F₂.bin.bundle 1) = F.cost (F.bin.bundle 2) at hF₂_cost
    have hF₂_over : α < F₂.cost (F₂.bin.bundle 1) := by rw [hF₂_cost]; exact hover'
    obtain ⟨m₃, F₃, hm₃, hgmin₃, hmin₃, hover₃⟩ :=
      F₂.exists_pruned_overflow (by decide) hα1 hF₂_over
    let gmin₃ : Fin m₃ := ⟨m₃ - 1, Nat.sub_lt hm₃ Nat.one_pos⟩
    change gmin₃ ∈ F₃.bin.bundle 1 at hgmin₃
    change ∀ g : Fin m₃, F₃.v gmin₃ ≤ F₃.v g at hmin₃
    change α < F₃.cost (F₃.bin.bundle 1) at hover₃
    have hxmin₃_gt : 2 * α - 2 < F₃.v gmin₃ := by
      have h := F₃.xmin_gt (by decide) hgmin₃ hover₃
      norm_num at h; linarith
    have hc3_ge3 : 3 ≤ (F₃.bin.bundle 1).card := F₃.three_le_card_last (by decide) hα1 hover₃
    have hc3_le3 : (F₃.bin.bundle 1).card ≤ 3 := by
      by_contra h4
      have hge4 : (4 : ℝ) ≤ ((F₃.bin.bundle 1).card : ℝ) := by
        exact_mod_cast (by omega : 4 ≤ (F₃.bin.bundle 1).card)
      have hB1 : 4 * F₃.v gmin₃ ≤ F₃.cost (F₃.bin.bundle 1) := by
        have h1 : ((F₃.bin.bundle 1).card : ℝ) * F₃.v gmin₃ ≤ F₃.cost (F₃.bin.bundle 1) := by
          calc
            ((F₃.bin.bundle 1).card : ℝ) * F₃.v gmin₃ = ∑ _g ∈ F₃.bin.bundle 1, F₃.v gmin₃ := by
              simp
            _ ≤ ∑ g ∈ F₃.bin.bundle 1, F₃.v g := Finset.sum_le_sum fun g _ ↦ hmin₃ g
            _ = F₃.cost (F₃.bin.bundle 1) := rfl
        nlinarith [F₃.nonneg gmin₃]
      have hsum := F₃.sum_bins_le
      rw [Fin.sum_univ_two] at hsum; norm_num at hsum
      linarith [F₃.skip_full (k := 0) (r := 1) (by decide) hgmin₃]
    have hc3_eq3 : (F₃.bin.bundle 1).card = 3 := by omega
    have hxmin₃_le : F₃.v gmin₃ ≤ 1 / 3 :=
      F₃.xmin_le_third_of_card_three (by decide) hα1 hmin₃ hgmin₃ hc3_eq3
    -- Check `|B_0|` in `F₃`: cannot be `0`, cannot be `1` (else `B_1 > α > 1` in 1 opt bin!),
    -- cannot be `≥ 3` (`3 * xmin₃ + α > 2`), so `|B_0| = 2`!
    have hB0_ge1 : 1 ≤ (F₃.bin.bundle 0).card := by
      by_contra h0
      have hemp : F₃.bin.bundle 0 = ∅ := Finset.card_eq_zero.1 (by omega)
      have hsk := F₃.skip_full (k := 0) (r := 1) (by decide) hgmin₃
      rw [hemp, F₃.cost_empty, zero_add] at hsk
      linarith [F₃.v_le_one gmin₃]
    have hB0_ne1 : (F₃.bin.bundle 0).card ≠ 1 := by
      intro h1
      obtain ⟨m₄, F₄, hF₄⟩ := F₃.reduce_singleton_bin (by decide) hα1 hmin₃ hgmin₃ (k₀ := 0)
        (by decide) h1
      change F₄.cost (F₄.bin.bundle 0) = F₃.cost (F₃.bin.bundle 1) at hF₄
      have hsum4 := F₄.sum_bins_le
      rw [Fin.sum_univ_one] at hsum4; norm_num at hsum4
      linarith
    have hB0_le2 : (F₃.bin.bundle 0).card ≤ 2 := by
      by_contra h3
      have hge3 : (3 : ℝ) ≤ ((F₃.bin.bundle 0).card : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ (F₃.bin.bundle 0).card)
      have hB0_ge : 3 * F₃.v gmin₃ ≤ F₃.cost (F₃.bin.bundle 0) := by
        have h1 : ((F₃.bin.bundle 0).card : ℝ) * F₃.v gmin₃ ≤ F₃.cost (F₃.bin.bundle 0) := by
          calc
            ((F₃.bin.bundle 0).card : ℝ) * F₃.v gmin₃ = ∑ _g ∈ F₃.bin.bundle 0, F₃.v gmin₃ := by
              simp
            _ ≤ ∑ g ∈ F₃.bin.bundle 0, F₃.v g := Finset.sum_le_sum fun g _ ↦ hmin₃ g
            _ = F₃.cost (F₃.bin.bundle 0) := rfl
        nlinarith [F₃.nonneg gmin₃]
      have hsum := F₃.sum_bins_le
      rw [Fin.sum_univ_two] at hsum; norm_num at hsum
      linarith
    -- Now `F₃` has `n = 2`, `|B_0| = 2`, `|B_1| = 3`, and `(α - 1) + 2*xmin₃ > 10/13 > 1/2`,
    -- `(α - 1) + 4*xmin₃ > 18/13 > 1` → Unified `slast = 3` Theorem kills `F₃` in 1 line!!
    exact F₃.slast3_all_card_two_false (by decide) hα1 hmin₃ hgmin₃ hc3_eq3 hover₃
      (fun k hk ↦ by match k with | 0 => omega | 1 => exact (lt_irrefl _ hk).elim)
      (by linarith) (by linarith)

/-- **3-agent symmetric `15/13`-MMS guarantee** ([HuangSegalHalevi2023]): for `3` agents with equal
entitlements `(1/3, 1/3, 1/3)`, there always exists a `15/13`-`WMMS` assignment. -/
theorem exists_three_uniform_wmms {m : ℕ} (V : AdditiveValuation 3 m ℝ) :
    ∃ A : BundleAllocation 3 m, IsAlphaWMMS (Entitlements.uniform 3 (by decide)) V (15 / 13) A :=
  multiAgentFFD_reduction (by decide) (by norm_num) (fun F ↦ relaxedFFD_three_le le_rfl F) V

/-- `bestApprox (Entitlements.uniform 3 _) ≤ 15 / 13`. -/
theorem bestApprox_three_uniform_le :
    bestApprox (Entitlements.uniform 3 (by decide)) ≤ 15 / 13 :=
  bestApprox_le (mem_achievableFactors_iff.2 fun _ V ↦ exists_three_uniform_wmms V)

end Papers.arxiv_2510_10698
