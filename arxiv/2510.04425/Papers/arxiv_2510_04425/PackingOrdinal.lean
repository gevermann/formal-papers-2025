module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Ankang Sun, Zunyu Wang, Yu Zhou,
   "Bin Packing and Covering: Pushing the Frontier on the Maximin Share Fairness",
   arXiv:2510.04425, https://arxiv.org/abs/2510.04425. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04425.PackingOrdinalAlg

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 5 and Theorem 3 (`4 / 3`-OMMS for Bin Packing)

This module completes Section 5 (`sec::chore`) of Bo Li, Ankang Sun, Zunyu Wang, and Yu Zhou,
*Bin Packing and Covering: Pushing the Frontier on the Maximin Share Fairness* (`arXiv:2510.04425`).

## Main results

* `packCost_bundle_heavy_le`: Lemma 5 (`lem::ak-llllast-1`, `main.tex:883-900`), bounding the bin
  packing cost of heavy items in each Algorithm 3 bundle by `κ_i + 2`.
* `packingOrdinalAlloc_is_four_thirds_packingOMMS`: Theorem 3 on IDO instances via Step 1–2,
  reassignment, and extra 3-item small bins.
* `exists_four_thirds_packingOMMS`: Theorem 3 (`thm::4/3-chore`, `main.tex:808-811`), lifting
  `(4 / 3, 4 / 3)`-OMMS existence to arbitrary bin packing instances via Lemma 1.
-/

public section

namespace Papers.arxiv_2510_04425

open Cslib.GameTheory.FairDivision.Indivisible

section PackingTheorem3

variable {n m : ℕ}

/-- **Lemma 5** (`lem::ak-llllast-1`, `main.tex:883-900`): for every agent `i`, the heavy items in
her bundle `A_i ∩ H_i` can be packed into at most `κ_i + 2` unit bins. -/
theorem packCost_bundle_heavy_le {I : FairAllocationInstance n m} (hn : 0 < n) (hido : I.IsIDO)
    (i : Fin n) :
    I.packCost i ((packingOrdinalAlloc I hn hido).bundle i ∩ heavySet I i) ≤
      I.packMMS hn i + 2 := by
  classical
  let j := roundOfAgent I hn hido i
  have hsub_col : (packingOrdinalAlloc I hn hido).bundle i ∩ heavySet I i ⊆
      choreCol hn j ∩ heavySet I i := fun e he =>
    Finset.mem_inter.2 ⟨bundle_heavy_subset_choreCol hn hido i he, (Finset.mem_inter.1 he).2⟩
  refine (I.packCost_mono i hsub_col).trans ?_
  -- Pack `choreCol hn j ∩ heavySet I i` into `κ_i + 2` bins via
  -- `exists_prefix_singleton_suffix_paired`
  -- and Observation 1 (`paired_antitone_sum_le_one`)!
  let κ := I.packMMS hn i
  let q := (heavySet I i).card
  have hqm : q ≤ m := by
    calc q ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := Finset.card_fin m
  have hH_eq : heavySet I i = largeSet I i ∪ mediumSet I i := by
    ext e
    simp only [mem_heavySet, Finset.mem_union, mem_largeSet, mem_mediumSet]
    constructor
    · intro h
      by_cases h2 : (1 / 2 : ℝ) < I.size i e
      · exact Or.inl h2
      · exact Or.inr ⟨h, not_lt.1 h2⟩
    · rintro (h | ⟨h, _⟩) <;> linarith
  have hprefix : heavySet I i = Finset.univ.filter fun e : Fin m => e.val < q := by
    have h1 := largeUnionMedium_eq_prefix_of_ido hido i
    ext e
    rw [hH_eq, h1]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, q, hH_eq]
  let w : Fin q → ℝ := fun x => I.size i ⟨x.val, lt_of_lt_of_le x.isLt hqm⟩
  have hw_anti : Antitone w := fun a b hab => hido i hab
  have hw_gt : ∀ x : Fin q, (1 / 3 : ℝ) < w x := fun x =>
    (mem_heavySet I i _).1 (by rw [hprefix]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x.isLt⟩)
  have hpack_univ : CanPack 1 (I.size i) (heavySet I i) (n * κ) :=
    (I.packCost_le_iff i (heavySet I i) (n * κ)).1
      ((I.packCost_mono i (Finset.subset_univ _)).trans (I.packCost_univ_le_packMMS_mul hn i))
  obtain ⟨B0, hB0cov, _, hB0disj, hB0val⟩ := hpack_univ
  let emb : Fin q ↪ Fin m := ⟨fun x => ⟨x.val, lt_of_lt_of_le x.isLt hqm⟩,
    fun a b h => Fin.ext (congrArg (Fin.val (n := m)) h)⟩
  have hpack_q : ∃ Bq : Fin (n * κ) → Finset (Fin q),
      (∀ x : Fin q, ∃ r, x ∈ Bq r) ∧ Pairwise (fun a b => Disjoint (Bq a) (Bq b)) ∧
      ∀ r, ∑ x ∈ Bq r, w x ≤ 1 := by
    refine ⟨fun r => Finset.univ.filter fun x : Fin q => emb x ∈ B0 r, ?_, ?_, ?_⟩
    · intro x
      have hxH : emb x ∈ heavySet I i := by
        rw [hprefix]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x.isLt⟩
      obtain ⟨r, hr⟩ := hB0cov (emb x) hxH
      exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩⟩
    · intro a b hab
      refine Finset.disjoint_left.2 fun x ha hb =>
        Finset.disjoint_left.1 (hB0disj hab) (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
    · intro r
      have hsub : (Finset.univ.filter fun x : Fin q => emb x ∈ B0 r).map emb ⊆ B0 r := by
        intro e he
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 he
        exact (Finset.mem_filter.1 hx).2
      calc ∑ x ∈ Finset.univ.filter (fun x : Fin q => emb x ∈ B0 r), w x
          = ∑ e ∈ (Finset.univ.filter fun x : Fin q => emb x ∈ B0 r).map emb, I.size i e :=
            (Finset.sum_map _ emb (I.size i)).symm
        _ ≤ ∑ e ∈ B0 r, I.size i e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => I.size_nonneg i e
        _ ≤ 1 := hB0val r
  obtain ⟨f, p, hfp, hfp_le, σ, hpair⟩ :=
    exists_prefix_singleton_suffix_paired hw_anti hw_gt hpack_q
  let S := choreCol hn j ∩ heavySet I i
  let H' := S.filter fun e => e.val < f
  let Hstar := S.filter fun e => f ≤ e.val
  have hdisjHH : Disjoint H' Hstar := by
    refine Finset.disjoint_left.2 fun e h1 h2 => ?_
    have := (Finset.mem_filter.1 h1).2
    have := (Finset.mem_filter.1 h2).2
    omega
  have hunionHH : H' ∪ Hstar = S := by
    ext e; simp only [H', Hstar, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : e.val < f
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, not_lt.1 hlt⟩
  -- Bound `H'.card`: `n * H'.card ≤ f + n - 1`.
  have hcard_H' : n * H'.card ≤ f + n - 1 := by
    by_cases h0 : H'.card = 0
    · rw [h0, mul_zero]; omega
    · have hne : H'.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      let eMax := H'.max' hne
      have heMax : eMax ∈ H' := Finset.max'_mem H' hne
      have heMax_lt : eMax.val < f := (Finset.mem_filter.1 heMax).2
      have hsub : H'.image (fun e => e.val / n) ⊆ Finset.range (eMax.val / n + 1) := by
        intro v hv
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
        have hle : e ≤ eMax := Finset.le_max' H' e he
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
      have hinj : Set.InjOn (fun e : Fin m => e.val / n) H' := by
        intro a ha b hb hEq
        dsimp only at hEq
        have hma : a.val % n = j.val :=
          mem_choreCol.1 (Finset.mem_inter.1 (Finset.mem_filter.1 ha).1).1
        have hmb : b.val % n = j.val :=
          mem_choreCol.1 (Finset.mem_inter.1 (Finset.mem_filter.1 hb).1).1
        exact Fin.ext (by
          rw [← Nat.div_add_mod a.val n, ← Nat.div_add_mod b.val n, hEq, hma, hmb])
      have hcard_le : H'.card ≤ eMax.val / n + 1 := by
        calc H'.card = (H'.image (fun e => e.val / n)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (eMax.val / n + 1)).card := Finset.card_le_card hsub
          _ = eMax.val / n + 1 := Finset.card_range _
      have hdiv := Nat.div_add_mod eMax.val n
      have hmul : n * (H'.card - 1) ≤ n * (eMax.val / n) :=
        Nat.mul_le_mul_left n (by omega)
      have hmul2 : n * H'.card = n * (H'.card - 1) + n := by
        have hpos : 1 ≤ H'.card := Nat.pos_of_ne_zero h0
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (by nlinarith)]
      omega
  -- Bound `Hstar.card` and pack `Hstar` into `Hstar.card / 2 + 1` bins (or `0` when empty).
  by_cases hHs0 : Hstar.card = 0
  · have hHse : Hstar = ∅ := Finset.card_eq_zero.1 hHs0
    have hSe : S = H' := by rw [← hunionHH, hHse, Finset.union_empty]
    change I.packCost i S ≤ κ + 2
    rw [hSe]
    have hcost : I.packCost i H' ≤ H'.card := I.packCost_le_card i H'
    have hbound : H'.card ≤ κ + 2 := by
      have hmul : n * H'.card ≤ n * (κ + 1) := by
        have : n * (κ + 1) = n * κ + n := by ring
        omega
      exact (Nat.le_of_mul_le_mul_left hmul hn).trans (by omega)
    exact hcost.trans hbound
  · have hHs_ne : Hstar.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hHs0)
    let iso : Fin Hstar.card ≃o Hstar := Finset.orderIsoOfFin Hstar rfl
    let t := Hstar.card
    have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero hHs0
    have hmod_sub : ∀ x y : ℕ, y ≤ x → x % n = j.val → y % n = j.val → (x - y) % n = 0 := by
      intro x y hyx hxm hym
      have hdx := Nat.div_add_mod x n
      have hdy := Nat.div_add_mod y n
      have hdiv_le : y / n ≤ x / n := Nat.div_le_div_right hyx
      have hsub : x - y = n * (x / n - y / n) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub, Nat.mul_mod_right]
    -- Elements of `Hstar` form an arithmetic progression with step `n`!
    have hstep : ∀ r : Fin t, (iso r).1.val = (iso ⟨0, ht_pos⟩).1.val + r.val * n := by
      intro r
      have hmem_col : ∀ u : Fin t, (iso u).1.val % n = j.val := fun u =>
        mem_choreCol.1 (Finset.mem_inter.1 (Finset.mem_filter.1 (iso u).2).1).1
      have hmem_rng : ∀ u : Fin t, f ≤ (iso u).1.val ∧ (iso u).1.val < q := fun u =>
        ⟨(Finset.mem_filter.1 (iso u).2).2, by
          have := (Finset.mem_inter.1 (Finset.mem_filter.1 (iso u).2).1).2
          rw [hprefix] at this; exact (Finset.mem_filter.1 this).2⟩
      -- Every `v = (iso 0).val + k * n` with `v ≤ (iso r).val` lies in `Hstar`!
      have hmod0 := hmem_col ⟨0, ht_pos⟩
      have hmodr := hmem_col r
      have hle0r : (iso ⟨0, ht_pos⟩).1.val ≤ (iso r).1.val := iso.monotone (Nat.zero_le r.val)
      have hmod_r : ((iso r).1.val - (iso ⟨0, ht_pos⟩).1.val) % n = 0 :=
        hmod_sub _ _ hle0r hmodr hmod0
      -- Count elements of `Hstar` strictly below `iso r`: equals `r.val` AND equals `(iso r - iso
      -- 0)/n`.
      let below := Hstar.filter fun e => e < (iso r).1
      have hbelow1 : below.card = r.val := by
        have hbij : below.card = (Finset.range r.val).card := by
          refine Finset.card_bij (fun e he => (iso.symm ⟨e, (Finset.mem_filter.1 he).1⟩).val)
            ?_ ?_ ?_
          · intro e he
            have hlt : (iso (iso.symm ⟨e, (Finset.mem_filter.1 he).1⟩)).1 < (iso r).1 := by
              simpa using (Finset.mem_filter.1 he).2
            exact Finset.mem_range.2 (iso.lt_iff_lt.1 hlt)
          · intro a ha b hb hEq
            have h1 := iso.symm.injective (Fin.ext hEq)
            exact congrArg Subtype.val h1
          · intro k hk
            have hk_lt : k < r.val := Finset.mem_range.1 hk
            have hk_t : k < t := lt_trans hk_lt r.isLt
            refine ⟨(iso ⟨k, hk_t⟩).1, Finset.mem_filter.2 ⟨(iso ⟨k, hk_t⟩).2,
              iso.strictMono hk_lt⟩, ?_⟩
            simp
        rw [hbij, Finset.card_range]
      have hbelow2 : below.card = ((iso r).1.val - (iso ⟨0, ht_pos⟩).1.val) / n := by
        let d := ((iso r).1.val - (iso ⟨0, ht_pos⟩).1.val) / n
        have hbij : below.card = (Finset.range d).card := by
          refine Finset.card_bij (fun e _ => (e.val - (iso ⟨0, ht_pos⟩).1.val) / n) ?_ ?_ ?_
          · intro e he
            have heH := (Finset.mem_filter.1 he).1
            have helt := (Finset.mem_filter.1 he).2
            have he_ge : (iso ⟨0, ht_pos⟩).1 ≤ e := by
              have h0le : (⟨0, ht_pos⟩ : Fin t) ≤ iso.symm ⟨e, heH⟩ := Nat.zero_le _
              have hmono : iso ⟨0, ht_pos⟩ ≤ ⟨e, heH⟩ := by simpa using iso.monotone h0le
              exact hmono
            have hme : e.val % n = j.val :=
              mem_choreCol.1 (Finset.mem_inter.1 (Finset.mem_filter.1 heH).1).1
            have hsub_lt : e.val - (iso ⟨0, ht_pos⟩).1.val < (iso r).1.val -
              (iso ⟨0, ht_pos⟩).1.val := by
              change (iso ⟨0, ht_pos⟩).1.val ≤ e.val at he_ge
              change e.val < (iso r).1.val at helt
              omega
            have hdiv_lt : (e.val - (iso ⟨0, ht_pos⟩).1.val) / n < d := by
              dsimp [d]
              have hmod_e : (e.val - (iso ⟨0, ht_pos⟩).1.val) % n = 0 :=
                hmod_sub _ _ he_ge hme hmod0
              have h1 := Nat.div_add_mod (e.val - (iso ⟨0, ht_pos⟩).1.val) n
              have h2 := Nat.div_add_mod ((iso r).1.val - (iso ⟨0, ht_pos⟩).1.val) n
              nlinarith
            exact Finset.mem_range.2 hdiv_lt
          · intro a ha b hb hEq
            have haH := (Finset.mem_filter.1 ha).1
            have hbH := (Finset.mem_filter.1 hb).1
            have ha_ge : (iso ⟨0, ht_pos⟩).1.val ≤ a.val := by
              have h0le : (⟨0, ht_pos⟩ : Fin t) ≤ iso.symm ⟨a, haH⟩ := Nat.zero_le _
              have hmono : iso ⟨0, ht_pos⟩ ≤ ⟨a, haH⟩ := by simpa using iso.monotone h0le
              exact hmono
            have hb_ge : (iso ⟨0, ht_pos⟩).1.val ≤ b.val := by
              have h0le : (⟨0, ht_pos⟩ : Fin t) ≤ iso.symm ⟨b, hbH⟩ := Nat.zero_le _
              have hmono : iso ⟨0, ht_pos⟩ ≤ ⟨b, hbH⟩ := by simpa using iso.monotone h0le
              exact hmono
            have hma : a.val % n = j.val :=
              mem_choreCol.1 (Finset.mem_inter.1 (Finset.mem_filter.1 haH).1).1
            have hmb : b.val % n = j.val :=
              mem_choreCol.1 (Finset.mem_inter.1 (Finset.mem_filter.1 hbH).1).1
            have h1 := Nat.div_add_mod (a.val - (iso ⟨0, ht_pos⟩).1.val) n
            have h2 := Nat.div_add_mod (b.val - (iso ⟨0, ht_pos⟩).1.val) n
            have hmod1 : (a.val - (iso ⟨0, ht_pos⟩).1.val) % n = 0 := hmod_sub _ _ ha_ge hma hmod0
            have hmod2 : (b.val - (iso ⟨0, ht_pos⟩).1.val) % n = 0 := hmod_sub _ _ hb_ge hmb hmod0
            have hsubEq : a.val - (iso ⟨0, ht_pos⟩).1.val = b.val - (iso ⟨0, ht_pos⟩).1.val := by
              rw [← h1, ← h2, hEq, hmod1, hmod2]
            exact Fin.ext (by omega)
          · intro k hk
            have hkd : k < d := Finset.mem_range.1 hk
            have hd_mul : n * d = (iso r).1.val - (iso ⟨0, ht_pos⟩).1.val := by
              have h2 := Nat.div_add_mod ((iso r).1.val - (iso ⟨0, ht_pos⟩).1.val) n
              dsimp [d]; omega
            have hkn_lt : k * n < (iso r).1.val - (iso ⟨0, ht_pos⟩).1.val := by
              have hkn : k * n < d * n := Nat.mul_lt_mul_of_pos_right hkd hn
              rw [mul_comm] at hd_mul; omega
            have hkv_lt : (iso ⟨0, ht_pos⟩).1.val + k * n < (iso r).1.val := by omega
            let e : Fin m := ⟨(iso ⟨0, ht_pos⟩).1.val + k * n, lt_trans hkv_lt (iso r).1.isLt⟩
            have heCol : e ∈ choreCol hn j := by
              rw [mem_choreCol]; change ((iso ⟨0, ht_pos⟩).1.val + k * n) % n = j.val
              rw [Nat.add_mul_mod_self_right, hmod0]
            have heH : e ∈ heavySet I i := by
              rw [hprefix]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
                lt_trans hkv_lt (hmem_rng r).2⟩
            have heHs : e ∈ Hstar := Finset.mem_filter.2
              ⟨Finset.mem_inter.2 ⟨heCol, heH⟩, le_trans (hmem_rng ⟨0,
                ht_pos⟩).1 (by dsimp [e]; omega)⟩
            refine ⟨e, Finset.mem_filter.2 ⟨heHs, hkv_lt⟩, ?_⟩
            dsimp [e]
            rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hn]
        rw [hbij, Finset.card_range]
      have hdiv_diff := Nat.div_add_mod ((iso r).1.val - (iso ⟨0, ht_pos⟩).1.val) n
      have hreq : r.val = ((iso r).1.val - (iso ⟨0, ht_pos⟩).1.val) / n :=
        hbelow1.symm.trans hbelow2
      rw [← hreq, hmod_r, add_zero, mul_comm] at hdiv_diff
      omega
    -- Check the two endpoint inequalities: `f ≤ (iso 0).val` and `q ≤ (iso (t - 1)).val + n`!
    have h0_ge : f ≤ (iso ⟨0, ht_pos⟩).1.val := (Finset.mem_filter.1 (iso ⟨0, ht_pos⟩).2).2
    have hlast_ge : q ≤ (iso ⟨t - 1, by omega⟩).1.val + n := by
      by_contra hlt_q
      have hlt_m : (iso ⟨t - 1, by omega⟩).1.val + n < m :=
        lt_of_lt_of_le (Nat.lt_of_not_ge hlt_q) hqm
      let eNext : Fin m := ⟨(iso ⟨t - 1, by omega⟩).1.val + n, hlt_m⟩
      have heNext_col : eNext ∈ choreCol hn j := by
        rw [mem_choreCol]
        have hm := mem_choreCol.1 (Finset.mem_inter.1 (Finset.mem_filter.1 (iso ⟨t -
          1, by omega⟩).2).1).1
        change ((iso ⟨t - 1, by omega⟩).1.val + n) % n = j.val
        rw [Nat.add_mod_right, hm]
      have heNext_H : eNext ∈ heavySet I i := by
        rw [hprefix]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt_q⟩
      have heNext_Hs : eNext ∈ Hstar := Finset.mem_filter.2
        ⟨Finset.mem_inter.2 ⟨heNext_col, heNext_H⟩,
         le_trans (Finset.mem_filter.1 (iso ⟨t - 1, by omega⟩).2).2 (by dsimp [eNext]; omega)⟩
      have hle_last : eNext ≤ (iso ⟨t - 1, by omega⟩).1 := by
        have hidx : iso.symm ⟨eNext, heNext_Hs⟩ ≤ ⟨t - 1, by omega⟩ := by
          have := (iso.symm ⟨eNext, heNext_Hs⟩).isLt; change _ ≤ t - 1; omega
        have hmono : ⟨eNext, heNext_Hs⟩ ≤ iso ⟨t - 1, by omega⟩ := by simpa using iso.monotone hidx
        exact hmono
      change (iso ⟨t - 1, by omega⟩).1.val + n ≤ (iso ⟨t - 1, by omega⟩).1.val at hle_last
      omega
    -- Hence `n * t ≤ 2 * p + n - 1`!
    have hcard_Hs : n * t ≤ 2 * p + n - 1 := by
      have hst := hstep ⟨t - 1, by omega⟩
      dsimp only at hst
      have hlast_lt : (iso ⟨t - 1, by omega⟩).1.val < q := by
        have := (Finset.mem_inter.1 (Finset.mem_filter.1 (iso ⟨t - 1, by omega⟩).2).1).2
        rw [hprefix] at this; exact (Finset.mem_filter.1 this).2
      have hmul : n * t = (t - 1) * n + n := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]; ring
      omega
    -- Pack `Hstar` into `t / 2 + 1` bins: bin `0` gets `{iso 0}`, and for `1 ≤ k ≤ t / 2`, bin `k`
    -- gets `{iso k, iso (t - k)}` (which collapses to a singleton when `2 * k = t`)!
    have hpack_Hs : I.packCost i Hstar ≤ t / 2 + 1 := by
      rw [I.packCost_le_iff]
      let B : Fin (t / 2 + 1) → Finset (Fin m) := fun k =>
        if hk0 : k.val = 0 then {(iso ⟨0, ht_pos⟩).1}
        else {(iso ⟨k.val, by have := k.isLt; omega⟩).1,
          (iso ⟨t - k.val, by have := k.isLt; omega⟩).1}
      refine ⟨B, ?_, ?_, ?_, ?_⟩
      · intro e he
        let r := iso.symm ⟨e, he⟩
        have hr_eq : (iso r).1 = e := congrArg Subtype.val (iso.apply_symm_apply ⟨e, he⟩)
        by_cases hr0 : r.val = 0
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simp only [B, ↓reduceDIte, Finset.mem_singleton]
          rw [← hr_eq]; congr 2; exact Fin.ext hr0
        · by_cases hrle : r.val ≤ t / 2
          · refine ⟨⟨r.val, by omega⟩, ?_⟩
            simp only [B, dite_eq_right hr0, Finset.mem_insert, Finset.mem_singleton]
            left; exact hr_eq.symm
          · refine ⟨⟨t - r.val, by omega⟩, ?_⟩
            have hne0 : t - r.val ≠ 0 := by have := r.isLt; omega
            simp only [B, dite_eq_right hne0, Finset.mem_insert, Finset.mem_singleton]
            right
            refine hr_eq.symm.trans ?_
            congr 2; apply Fin.ext; dsimp; omega
      · intro k
        simp only [B]; split_ifs
        · exact Finset.singleton_subset_iff.2 (iso _).2
        · exact Finset.insert_subset_iff.2 ⟨(iso _).2, Finset.singleton_subset_iff.2 (iso _).2⟩
      · intro a b hab
        have hne_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
        dsimp only [B]
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
        · exact (hne_val (ha.trans hb.symm)).elim
        · rw [dite_eq_left ha, dite_eq_right hb]
          refine Finset.disjoint_singleton_left.2 fun hmem => ?_
          rcases Finset.mem_insert.1 hmem with h1 | h2
          · have := congrArg Fin.val (iso.injective (Subtype.ext h1)); dsimp at this; omega
          · have := congrArg Fin.val (iso.injective (Subtype.ext (Finset.mem_singleton.1 h2)))
            dsimp at this; have := b.isLt; omega
        · rw [dite_eq_right ha, dite_eq_left hb]
          refine Finset.disjoint_singleton_right.2 fun hmem => ?_
          rcases Finset.mem_insert.1 hmem with h1 | h2
          · have := congrArg Fin.val (iso.injective (Subtype.ext h1)); dsimp at this; omega
          · have := congrArg Fin.val (iso.injective (Subtype.ext (Finset.mem_singleton.1 h2)))
            dsimp at this; have := a.isLt; omega
        · rw [dite_eq_right ha, dite_eq_right hb]
          refine Finset.disjoint_left.2 fun e h1 h2 => ?_
          have hal := a.isLt; have hbl := b.isLt
          have h1' : e = (iso ⟨a.val, by omega⟩).1 ∨ e = (iso ⟨t - a.val, by omega⟩).1 := by
            simpa using h1
          have h2' : e = (iso ⟨b.val, by omega⟩).1 ∨ e = (iso ⟨t - b.val, by omega⟩).1 := by
            simpa using h2
          rcases h1' with rfl | rfl <;> rcases h2' with hEq | hEq <;>
            (have := congrArg Fin.val (iso.injective (Subtype.ext hEq)); dsimp at this; omega)
      · intro k
        simp only [B]
        split_ifs with hk0
        · rw [Finset.sum_singleton]; exact I.size_le_one i _
        · have hkl := k.isLt
          by_cases hmid : k.val = t - k.val
          · have hEq : (iso ⟨k.val, by omega⟩).1 = (iso ⟨t - k.val, by omega⟩).1 := by
              congr 2; exact Fin.ext hmid
            rw [hEq, Finset.pair_eq_singleton, Finset.sum_singleton]
            exact I.size_le_one i _
          · have hne : (iso ⟨k.val, by omega⟩).1 ≠ (iso ⟨t - k.val, by omega⟩).1 := fun h =>
              hmid (by have := congrArg Fin.val (iso.injective (Subtype.ext h)); exact this)
            rw [Finset.sum_pair hne]
            let a := (iso ⟨k.val, by omega⟩).1
            let b := (iso ⟨t - k.val, by omega⟩).1
            have ha_mem : a ∈ Hstar := (iso ⟨k.val, by omega⟩).2
            have hb_mem : b ∈ Hstar := (iso ⟨t - k.val, by omega⟩).2
            have ha_rng : f ≤ a.val ∧ a.val < q :=
              ⟨(Finset.mem_filter.1 ha_mem).2, by
                have := (Finset.mem_inter.1 (Finset.mem_filter.1 ha_mem).1).2
                rw [hprefix] at this; exact (Finset.mem_filter.1 this).2⟩
            have hb_rng : f ≤ b.val ∧ b.val < q :=
              ⟨(Finset.mem_filter.1 hb_mem).2, by
                have := (Finset.mem_inter.1 (Finset.mem_filter.1 hb_mem).1).2
                rw [hprefix] at this; exact (Finset.mem_filter.1 this).2⟩
            have hsum_ab : 2 * f + 2 * p ≤ a.val + b.val := by
              have h1 := hstep ⟨k.val, by have := k.isLt; omega⟩
              have h2 := hstep ⟨t - k.val, by have := k.isLt; omega⟩
              have h3 := hstep ⟨t - 1, by omega⟩
              dsimp only at h1 h2 h3
              dsimp only [a, b]
              rw [h1, h2]
              have hkl : k.val + (t - k.val) = (t - 1) + 1 := by have := k.isLt; omega
              have hmul : k.val * n + (t - k.val) * n = (t - 1) * n + n := by
                rw [← Nat.add_mul, hkl, Nat.add_mul, one_mul]
              omega
            let ra : Fin (2 * p) := ⟨a.val - f, by omega⟩
            let rb : Fin (2 * p) := ⟨b.val - f, by omega⟩
            let wh : Fin (2 * p) → ℝ := fun x => w ⟨f + x.val, by omega⟩
            have hwh_anti : Antitone wh := fun x y hxy =>
              hw_anti (by change f + x.val ≤ f + y.val; omega)
            have hobs := paired_antitone_sum_le_one hwh_anti hpair (r := ra) (r' := rb) (by
              dsimp [ra, rb]; omega)
            have hwa : wh ra = I.size i a := by
              dsimp [wh, w, ra]; congr 1; apply Fin.ext; dsimp; omega
            have hwb : wh rb = I.size i b := by
              dsimp [wh, w, rb]; congr 1; apply Fin.ext; dsimp; omega
            linarith
    have hcost_S : I.packCost i S ≤ H'.card + (t / 2 + 1) := by
      rw [← hunionHH]
      exact (I.packCost_union_le i hdisjHH).trans
        (Nat.add_le_add (I.packCost_le_card i H') hpack_Hs)
    have htotal_bound : H'.card + (t / 2 + 1) ≤ κ + 2 := by
      have h1 : 2 * n * H'.card + 2 ≤ 2 * f + 2 * n := by
        rw [mul_assoc]
        have := Nat.mul_le_mul_left 2 hcard_H'
        omega
      have hHs' : n * t + 1 ≤ 2 * p + n := by omega
      have h2 : 2 * n * (t / 2) ≤ n * t := by
        have ht2 : 2 * (t / 2) ≤ t := Nat.mul_div_le t 2
        calc 2 * n * (t / 2) = n * (2 * (t / 2)) := by ring
          _ ≤ n * t := Nat.mul_le_mul_left n ht2
      have h3 : 2 * n * (H'.card + (t / 2 + 1)) < 2 * n * (κ + 3) := by
        nlinarith
      have h4 : H'.card + (t / 2 + 1) < κ + 3 := Nat.lt_of_mul_lt_mul_left h3
      omega
    exact hcost_S.trans htotal_bound

/-! ### Step 1–2, Reassignment Loop, and Theorem 3 (`thm::4/3-chore`) -/

/-- Any finset `E` of small items (`s e ≤ 1 / 3`) can be packed into `(E.card + 2) / 3` unit bins
(at most `3` items per bin). -/
private theorem canPack_small_by_threes {m : ℕ} {s : Fin m → ℝ} {E : Finset (Fin m)}
    (hs : ∀ e ∈ E, s e ≤ 1 / 3) : CanPack 1 s E ((E.card + 2) / 3) := by
  classical
  let eEq := E.equivFin
  let k := (E.card + 2) / 3
  let B : Fin k → Finset (Fin m) := fun r =>
    E.filter fun e => ∃ he : e ∈ E, (eEq ⟨e, he⟩).val / 3 = r.val
  refine ⟨B, ?_, fun _ => Finset.filter_subset _ E, ?_, ?_⟩
  · intro e he
    have hlt : (eEq ⟨e, he⟩).val / 3 < k := by
      have := (eEq ⟨e, he⟩).isLt; dsimp [k]; omega
    exact ⟨⟨(eEq ⟨e, he⟩).val / 3, hlt⟩, Finset.mem_filter.2 ⟨he, he, rfl⟩⟩
  · intro a b hab
    refine Finset.disjoint_left.2 fun e ha hb => ?_
    obtain ⟨_, h1⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨_, h2⟩ := (Finset.mem_filter.1 hb).2
    exact hab (Fin.ext (h1.symm.trans h2))
  · intro r
    have hcard : (B r).card ≤ 3 := by
      let f : Fin m → ℕ := fun e => if he : e ∈ E then (eEq ⟨e, he⟩).val % 3 else 0
      have hsub : (B r).image f ⊆ Finset.range 3 := by
        intro v hv
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
        have heE : e ∈ E := (Finset.mem_filter.1 he).1
        simp only [f, dite_eq_left heE]
        exact Finset.mem_range.2 (Nat.mod_lt _ (by omega))
      have hinj : Set.InjOn f (B r) := by
        intro a ha b hb hEq
        obtain ⟨haE, _, haDiv⟩ := Finset.mem_filter.1 ha
        obtain ⟨hbE, _, hbDiv⟩ := Finset.mem_filter.1 hb
        simp only [f, dite_eq_left haE, dite_eq_left hbE] at hEq
        have hv : (eEq ⟨a, haE⟩).val = (eEq ⟨b, hbE⟩).val := by
          rw [← Nat.div_add_mod (eEq ⟨a, haE⟩).val 3, ← Nat.div_add_mod (eEq ⟨b, hbE⟩).val 3,
            haDiv, hbDiv, hEq]
        exact congrArg Subtype.val (eEq.injective (Fin.ext hv))
      calc (B r).card = ((B r).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range 3).card := Finset.card_le_card hsub
        _ = 3 := Finset.card_range 3
    calc ∑ e ∈ B r, s e
        ≤ ∑ _e ∈ B r, (1 / 3 : ℝ) := Finset.sum_le_sum fun e he => hs e (Finset.mem_filter.1 he).1
      _ = ((B r).card : ℝ) * (1 / 3 : ℝ) := by simp
      _ ≤ (3 : ℝ) * (1 / 3 : ℝ) := by
          have : ((B r).card : ℝ) ≤ 3 := Nat.cast_le.2 hcard
          linarith
      _ = 1 := by norm_num

/-- **Theorem 3 (IDO case)**: on an IDO bin packing instance, Algorithm 3 produces a complete
`(4 / 3, 4 / 3)`-OMMS allocation. -/
theorem packingOrdinalAlloc_is_four_thirds_packingOMMS {I : FairAllocationInstance n m}
    (hn : 0 < n) (hido : I.IsIDO) :
    I.IsPackingOMMS hn (4 / 3) (4 / 3) (packingOrdinalAlloc I hn hido) := by
  classical
  refine ⟨packingOrdinalAlloc_isComplete hn hido, fun i => ?_⟩
  let A := (packingOrdinalAlloc I hn hido).bundle i
  let κ := I.packMMS hn i
  -- Edge case 1: `κ = 0` forces `m = 0` (`A = ∅`).
  by_cases hκ0 : κ = 0
  · have htot := I.totalSize_le_packMMS_mul hn i
    rw [show I.packMMS hn i = 0 from hκ0] at htot
    have hAempty : A = ∅ := by
      by_contra hne
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hpos : 0 < I.bundleSize i Finset.univ := by
        have hle : I.size i e ≤ I.bundleSize i Finset.univ := by
          rw [← I.bundleSize_singleton]
          exact I.bundleSize_mono i (Finset.singleton_subset_iff.2 (Finset.mem_univ e))
        linarith [I.size_pos i e]
      simp at htot; linarith
    change (I.packCost i A : ℝ) ≤ (4 / 3 : ℝ) * (κ : ℝ) + 4 / 3
    rw [hAempty, I.packCost_empty, hκ0]; norm_num
  -- Split on whether `A` contains any small item for `i`.
  by_cases hnoSmall : A ∩ smallSet I i = ∅
  · have hsubH : A ⊆ heavySet I i := by
      intro e he
      have hmemU : e ∈ heavySet I i ∪ smallSet I i := by
        rw [heavy_union_small]; exact Finset.mem_univ e
      rcases Finset.mem_union.1 hmemU with hH | hS
      · exact hH
      · exfalso
        have : e ∈ A ∩ smallSet I i := Finset.mem_inter.2 ⟨he, hS⟩
        rw [hnoSmall] at this; exact Finset.notMem_empty e this
    have hAeq : A ∩ heavySet I i = A := Finset.inter_eq_left.2 hsubH
    by_cases hκ1 : κ = 1
    · -- For `κ = 1` with no small items: `|H_i| ≤ 2 * n`, so `|col_j ∩ H_i| ≤ 2` (`c_i(A) ≤ 2`).
      have hHcard : (heavySet I i).card ≤ 2 * n := by
        have hpack : CanPack 1 (I.size i) (heavySet I i) n := by
          have h1 := (I.packCost_mono i (Finset.subset_univ (heavySet I i))).trans
            (I.packCost_univ_le_packMMS_mul hn i)
          rw [show I.packMMS hn i = 1 from hκ1, mul_one] at h1
          exact (I.packCost_le_iff i _ n).1 h1
        obtain ⟨B, hcov, hsub, hdisj, hval⟩ := hpack
        have hB2 : ∀ r : Fin n, (B r).card ≤ 2 := by
          intro r
          by_contra hgt
          have h3 : 3 ≤ (B r).card := by omega
          have hne : (B r).Nonempty := Finset.card_pos.1 (by omega)
          have hsum : (1 : ℝ) < ∑ e ∈ B r, I.size i e := by
            calc (1 : ℝ) = 3 * (1 / 3 : ℝ) := by norm_num
              _ ≤ ((B r).card : ℝ) * (1 / 3 : ℝ) := by
                  have : (3 : ℝ) ≤ ((B r).card : ℝ) := Nat.cast_le.2 h3; linarith
              _ = ∑ _e ∈ B r, (1 / 3 : ℝ) := by simp
              _ < ∑ e ∈ B r, I.size i e :=
                  Finset.sum_lt_sum_of_nonempty hne fun e he => (mem_heavySet I i e).1 (hsub r he)
          linarith [hval r]
        have hunion : Finset.univ.biUnion B = heavySet I i := by
          ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨r, hr⟩ => hsub r hr, hcov e⟩
        calc (heavySet I i).card = (Finset.univ.biUnion B).card := by rw [hunion]
          _ = ∑ r : Fin n, (B r).card := Finset.card_biUnion (fun a _ b _ hab => hdisj hab)
          _ ≤ ∑ _r : Fin n, 2 := Finset.sum_le_sum fun r _ => hB2 r
          _ = 2 * n := by simp [mul_comm]
      let j := roundOfAgent I hn hido i
      have hAsub_col : A ⊆ choreCol hn j ∩ heavySet I i := fun e he =>
        Finset.mem_inter.2 ⟨bundle_heavy_subset_choreCol hn hido i
          (Finset.mem_inter.2 ⟨he, hsubH he⟩), hsubH he⟩
      have hAcard : A.card ≤ 2 := by
        have hH_eq : heavySet I i = largeSet I i ∪ mediumSet I i := by
          ext e
          simp only [mem_heavySet, Finset.mem_union, mem_largeSet, mem_mediumSet]
          constructor
          · intro h
            by_cases h2 : (1 / 2 : ℝ) < I.size i e
            · exact Or.inl h2
            · exact Or.inr ⟨h, not_lt.1 h2⟩
          · rintro (h | ⟨h, _⟩) <;> linarith
        have hpref := largeUnionMedium_eq_prefix_of_ido hido i
        have hsub_rng : A.image (fun e => e.val / n) ⊆ Finset.range 2 := by
          intro v hv
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
          have heH : e ∈ heavySet I i := hsubH he
          rw [hH_eq, hpref] at heH
          have hlt : e.val < 2 * n := by
            have h1 := (Finset.mem_filter.1 heH).2
            rw [← hH_eq] at h1
            exact lt_of_lt_of_le h1 hHcard
          exact Finset.mem_range.2 (Nat.div_lt_of_lt_mul (by linarith))
        have hinj : Set.InjOn (fun e : Fin m => e.val / n) A := by
          intro a ha b hb hEq
          dsimp only at hEq
          have hma : a.val % n = j.val := mem_choreCol.1 (Finset.mem_inter.1 (hAsub_col ha)).1
          have hmb : b.val % n = j.val := mem_choreCol.1 (Finset.mem_inter.1 (hAsub_col hb)).1
          exact Fin.ext (by
            rw [← Nat.div_add_mod a.val n, ← Nat.div_add_mod b.val n, hEq, hma, hmb])
        calc A.card = (A.image (fun e => e.val / n)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range 2).card := Finset.card_le_card hsub_rng
          _ = 2 := Finset.card_range 2
      have hcost : I.packCost i A ≤ 2 := (I.packCost_le_card i A).trans hAcard
      have hcast : (I.packCost i A : ℝ) ≤ 2 := Nat.cast_le.2 hcost
      change (I.packCost i A : ℝ) ≤ (4 / 3 : ℝ) * (κ : ℝ) + 4 / 3
      rw [hκ1]; norm_num; linarith
    · -- `κ ≥ 2` with no small items: Lemma 5 gives `c_i(A) ≤ κ + 2 ≤ (4 / 3) * κ + 4 / 3`!
      have hκ2 : 2 ≤ κ := by omega
      have hlem5 := packCost_bundle_heavy_le hn hido i
      change I.packCost i (A ∩ heavySet I i) ≤ κ + 2 at hlem5
      rw [hAeq] at hlem5
      have hcast1 : (I.packCost i A : ℝ) ≤ (κ : ℝ) + 2 := by exact_mod_cast hlem5
      have hcast2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.cast_le.2 hκ2
      change (I.packCost i A : ℝ) ≤ (4 / 3 : ℝ) * (κ : ℝ) + 4 / 3
      linarith
  · -- `A` contains at least one small item for `i`!
    have hAS_ne : (A ∩ smallSet I i).Nonempty := Finset.nonempty_iff_ne_empty.2 hnoSmall
    obtain ⟨eStar, heStar_mem, _, heStar_bd⟩ :=
      exists_small_witness_of_inter_nonempty hn hido i hAS_ne
    have htot_le : I.bundleSize i (A \ {eStar}) ≤ (κ : ℝ) := by
      have h1 := I.totalSize_le_packMMS_mul hn i
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      have hdiv : (1 / (n : ℝ)) * I.bundleSize i Finset.univ ≤ (κ : ℝ) := by
        have hmul : (n : ℝ) * ((1 / (n : ℝ)) * I.bundleSize i Finset.univ) ≤ (n : ℝ) * (κ : ℝ) := by
          have hinv : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
          rw [← mul_assoc, hinv, one_mul]
          exact h1
        exact le_of_mul_le_mul_left hmul hn_pos
      exact heStar_bd.trans hdiv
    -- Edge case 2: `κ = 1` with small items: `A \ {eStar}` fits in 1 bin, `{eStar}` in 1 bin!
    by_cases hκ1 : κ = 1
    · have hpack1 : CanPack 1 (I.size i) (A \ {eStar}) 1 :=
        ⟨fun _ => A \ {eStar}, fun _ _ => ⟨⟨0, by omega⟩, by assumption⟩,
          fun _ => Finset.Subset.rfl, fun a b hab => (hab (Subsingleton.elim a b)).elim,
          fun _ => by
            change I.bundleSize i (A \ {eStar}) ≤ 1
            rw [hκ1] at htot_le; simpa using htot_le⟩
      have hpack2 : CanPack 1 (I.size i) {eStar} 1 :=
        ⟨fun _ => {eStar}, fun _ _ => ⟨⟨0, by omega⟩, by assumption⟩,
          fun _ => Finset.Subset.rfl, fun a b hab => (hab (Subsingleton.elim a b)).elim,
          fun _ => by rw [Finset.sum_singleton]; exact I.size_le_one i eStar⟩
      have hunion : (A \ {eStar}) ∪ {eStar} = A :=
        Finset.sdiff_union_of_subset
          (Finset.singleton_subset_iff.2 (Finset.mem_inter.1 heStar_mem).1)
      have hcost : I.packCost i A ≤ 2 := by
        rw [I.packCost_le_iff, ← hunion]
        exact canPack_union_add Finset.sdiff_disjoint hpack1 hpack2
      have hcast : (I.packCost i A : ℝ) ≤ 2 := Nat.cast_le.2 hcost
      change (I.packCost i A : ℝ) ≤ (4 / 3 : ℝ) * (κ : ℝ) + 4 / 3
      rw [hκ1]; norm_num; linarith
    -- Main case `κ ≥ 2`: `s_i(A) ≤ κ + 1 / 3`!
    have hκ2 : 2 ≤ κ := by omega
    have hA_size : I.bundleSize i A ≤ (κ : ℝ) + 1 / 3 := by
      have hdisj : Disjoint (A \ {eStar}) {eStar} := Finset.sdiff_disjoint
      have hunion : (A \ {eStar}) ∪ {eStar} = A :=
        Finset.sdiff_union_of_subset
          (Finset.singleton_subset_iff.2 (Finset.mem_inter.1 heStar_mem).1)
      rw [← hunion, I.bundleSize_union_of_disjoint i hdisj, I.bundleSize_singleton]
      linarith [(mem_smallSet I i eStar).1 (Finset.mem_inter.1 heStar_mem).2]
    -- Step 1: pack `A ∩ heavySet I i` into `κ + 2` bins via Lemma 5.
    have hstep1 : CanPack 1 (I.size i) (A ∩ heavySet I i) (κ + 2) :=
      (I.packCost_le_iff i _ (κ + 2)).1 (packCost_bundle_heavy_le hn hido i)
    obtain ⟨B0, hB0cov, hB0sub, hB0disj, hB0val⟩ := hstep1
    let S := A ∩ smallSet I i
    have hdisjHS : Disjoint (A ∩ heavySet I i) S :=
      (disjoint_heavy_small I i).mono Finset.inter_subset_right Finset.inter_subset_right
    have hunionHS : (A ∩ heavySet I i) ∪ S = A := by
      rw [← Finset.inter_union_distrib_left, heavy_union_small, Finset.inter_univ]
    -- Step 2: greedily insert all items of `S` into bins of size `≤ 1`, maintaining:
    -- `∀ r, s(B r) ≤ 1 ∨ ∃ e ∈ B r ∩ S, s(B r \ {e}) ≤ 1`.
    let GoodBin (B : Fin (κ + 2) → Finset (Fin m)) : Prop :=
      ∀ r : Fin (κ + 2), I.bundleSize i (B r) ≤ 1 ∨
        ∃ e ∈ B r ∩ S, I.bundleSize i (B r \ {e}) ≤ 1
    have hstep2 : ∃ B : Fin (κ + 2) → Finset (Fin m),
        Finset.univ.biUnion B = A ∧
        Pairwise (fun a b => Disjoint (B a) (B b)) ∧
        GoodBin B := by
      have hrec : ∀ (N : ℕ) (Srem : Finset (Fin m)), Srem.card = N →
          Srem ⊆ S →
          ∀ B : Fin (κ + 2) → Finset (Fin m),
            Finset.univ.biUnion B = A \ Srem →
            Pairwise (fun a b => Disjoint (B a) (B b)) →
            GoodBin B →
            ∃ B' : Fin (κ + 2) → Finset (Fin m),
              Finset.univ.biUnion B' = A ∧
              Pairwise (fun a b => Disjoint (B' a) (B' b)) ∧ GoodBin B' := by
        intro N
        induction N with
        | zero =>
          intro Srem hN _ B hBu hBdisj hBgood
          have hSe : Srem = ∅ := Finset.card_eq_zero.1 hN
          rw [hSe, Finset.sdiff_empty] at hBu
          exact ⟨B, hBu, hBdisj, hBgood⟩
        | succ N ih =>
          intro Srem hN hSsub B hBu hBdisj hBgood
          obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 (by omega : 0 < Srem.card)
          -- There MUST exist some bin `r₀` with `I.bundleSize i (B r₀) ≤ 1`!
          have hex_le1 : ∃ r₀ : Fin (κ + 2), I.bundleSize i (B r₀) ≤ 1 := by
            by_contra hall
            push Not at hall
            have hsum_gt : ((κ + 2 : ℕ) : ℝ) < I.bundleSize i A := by
              have hsubA : Finset.univ.biUnion B ⊆ A := hBu ▸ Finset.sdiff_subset
              calc ((κ + 2 : ℕ) : ℝ) = ∑ _r : Fin (κ + 2), (1 : ℝ) := by simp
                _ < ∑ r : Fin (κ + 2), I.bundleSize i (B r) :=
                    Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                      fun r _ => hall r
                _ = I.bundleSize i (Finset.univ.biUnion B) :=
                    (I.bundleSize_biUnion_of_pairwiseDisjoint i Finset.univ B
                      (fun a _ b _ hab => hBdisj hab)).symm
                _ ≤ I.bundleSize i A := I.bundleSize_mono i hsubA
            push_cast at hsum_gt; linarith
          obtain ⟨r₀, hr₀⟩ := hex_le1
          have he₀A : e₀ ∈ A := (Finset.mem_inter.1 (hSsub he₀)).1
          have he₀_notB : ∀ r, e₀ ∉ B r := fun r hr => by
            have hmem : e₀ ∈ Finset.univ.biUnion B :=
              Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, hr⟩
            rw [hBu] at hmem; exact (Finset.mem_sdiff.1 hmem).2 he₀
          let B₁ : Fin (κ + 2) → Finset (Fin m) := fun r => if r = r₀ then insert e₀ (B r) else B r
          refine ih (Srem.erase e₀) (by rw [Finset.card_erase_of_mem he₀, hN]; omega)
            ((Finset.erase_subset _ _).trans hSsub) B₁ ?_ ?_ ?_
          · ext e
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B₁, Finset.mem_sdiff,
              Finset.mem_erase]
            have hiff : (∃ r, e ∈ B r) ↔ e ∈ A ∧ e ∉ Srem := by
              have := Finset.ext_iff.1 hBu e
              simpa [Finset.mem_biUnion, Finset.mem_sdiff] using this
            constructor
            · rintro ⟨r, hr⟩
              split_ifs at hr with hrr
              · rcases Finset.mem_insert.1 hr with rfl | hrB
                · exact ⟨he₀A, fun h => h.1 rfl⟩
                · have := hiff.1 ⟨r, hrB⟩; exact ⟨this.1, fun h => this.2 h.2⟩
              · have := hiff.1 ⟨r, hr⟩; exact ⟨this.1, fun h => this.2 h.2⟩
            · rintro ⟨heA, hnot⟩
              by_cases hEq : e = e₀
              · subst hEq; exact ⟨r₀, by simp⟩
              · have hnotS : e ∉ Srem := fun h => hnot ⟨hEq, h⟩
                obtain ⟨r, hr⟩ := hiff.2 ⟨heA, hnotS⟩
                refine ⟨r, ?_⟩
                split_ifs
                · exact Finset.mem_insert_of_mem hr
                · exact hr
          · intro a b hab
            simp only [B₁]; split_ifs with ha hb
            · exact (hab (ha.trans hb.symm)).elim
            · exact Finset.disjoint_insert_left.2 ⟨he₀_notB b, hBdisj hab⟩
            · exact Finset.disjoint_insert_right.2 ⟨he₀_notB a, hBdisj hab⟩
            · exact hBdisj hab
          · intro r
            simp only [B₁]; split_ifs with hr
            · subst hr
              right
              refine ⟨e₀, Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _, hSsub he₀⟩, ?_⟩
              have hEq : insert e₀ (B r) \ {e₀} = B r := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2,
                  fun hx => ⟨Or.inr hx, fun h => he₀_notB r (h ▸ hx)⟩⟩
              rw [hEq]; exact hr₀
            · exact hBgood r
      have hB0union : Finset.univ.biUnion B0 = A \ S := by
        have h1 : Finset.univ.biUnion B0 = A ∩ heavySet I i := by
          ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨r, hr⟩ => hB0sub r hr, hB0cov e⟩
        calc Finset.univ.biUnion B0 = A ∩ heavySet I i := h1
          _ = (A ∩ heavySet I i ∪ S) \ S := (Finset.union_sdiff_cancel_right hdisjHS).symm
          _ = A \ S := by rw [hunionHS]
      exact hrec S.card S rfl Finset.Subset.rfl B0 hB0union hB0disj fun r => Or.inl (hB0val r)
    -- Reassignment loop: reduce the number of bins with size `> 1` while any bin has size `≤ 2 /
    -- 3`.
    have hreassign : ∃ B : Fin (κ + 2) → Finset (Fin m),
        Finset.univ.biUnion B = A ∧
        Pairwise (fun a b => Disjoint (B a) (B b)) ∧
        GoodBin B ∧
        ((∀ r, I.bundleSize i (B r) ≤ 1) ∨ (∀ r, (2 / 3 : ℝ) < I.bundleSize i (B r))) := by
      have hloop : ∀ (k : ℕ) (B : Fin (κ + 2) → Finset (Fin m)),
          (Finset.univ.filter fun r => (1 : ℝ) < I.bundleSize i (B r)).card = k →
          Finset.univ.biUnion B = A →
          Pairwise (fun a b => Disjoint (B a) (B b)) →
          GoodBin B →
          ∃ B' : Fin (κ + 2) → Finset (Fin m),
            Finset.univ.biUnion B' = A ∧
            Pairwise (fun a b => Disjoint (B' a) (B' b)) ∧
            GoodBin B' ∧
            ((∀ r, I.bundleSize i (B' r) ≤ 1) ∨ (∀ r, (2 / 3 : ℝ) < I.bundleSize i (B' r))) := by
        intro k
        induction k with
        | zero =>
          intro B hk hBu hBdisj hBgood
          refine ⟨B, hBu, hBdisj, hBgood, Or.inl fun r => ?_⟩
          by_contra hgt
          have hmem : r ∈ Finset.univ.filter fun r => (1 : ℝ) < I.bundleSize i (B r) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hgt⟩
          rw [Finset.card_eq_zero.1 hk] at hmem; exact Finset.notMem_empty r hmem
        | succ k ih =>
          intro B hk hBu hBdisj hBgood
          by_cases hgt23 : ∀ r, (2 / 3 : ℝ) < I.bundleSize i (B r)
          · exact ⟨B, hBu, hBdisj, hBgood, Or.inr hgt23⟩
          · push Not at hgt23
            obtain ⟨r_lo, hr_lo⟩ := hgt23
            obtain ⟨r_hi, hr_hi_mem⟩ := Finset.card_pos.1 (by omega :
              0 < (Finset.univ.filter fun r => (1 : ℝ) < I.bundleSize i (B r)).card)
            have hr_hi : (1 : ℝ) < I.bundleSize i (B r_hi) := (Finset.mem_filter.1 hr_hi_mem).2
            have hne_r : r_hi ≠ r_lo := fun hEq => by subst hEq; linarith
            obtain ⟨e, he_mem, he_le1⟩ := (hBgood r_hi).resolve_left (not_le.2 hr_hi)
            obtain ⟨he_hi, he_S⟩ := Finset.mem_inter.1 he_mem
            have he_not_lo : e ∉ B r_lo := Finset.disjoint_left.1 (hBdisj hne_r) he_hi
            let B₁ : Fin (κ + 2) → Finset (Fin m) := fun r =>
              if r = r_hi then B r \ {e} else if r = r_lo then insert e (B r) else B r
            have hB₁_hi : I.bundleSize i (B₁ r_hi) ≤ 1 := by
              simp only [B₁, ↓reduceIte]; exact he_le1
            have hB₁_lo : I.bundleSize i (B₁ r_lo) ≤ 1 := by
              simp only [B₁, ite_eq_right hne_r.symm, ↓reduceIte, I.bundleSize_eq_sum,
                Finset.sum_insert he_not_lo]
              change I.size i e + I.bundleSize i (B r_lo) ≤ 1
              linarith [(mem_smallSet I i e).1 (Finset.mem_inter.1 he_S).2]
            have hfilt_eq : (Finset.univ.filter fun r => (1 : ℝ) < I.bundleSize i (B₁ r)) =
                (Finset.univ.filter fun r => (1 : ℝ) < I.bundleSize i (B r)).erase r_hi := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases h1 : r = r_hi
              · subst h1; simp [not_lt.2 hB₁_hi]
              · by_cases h2 : r = r_lo
                · subst h2
                  simp [h1, not_lt.2 hB₁_lo, not_lt.2 (show I.bundleSize i (B r) ≤ 1 by linarith)]
                · simp [B₁, h1, h2]
            refine ih B₁ (by rw [hfilt_eq, Finset.card_erase_of_mem hr_hi_mem, hk]; omega)
              ?_ ?_ ?_
            · rw [← hBu]
              ext x
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B₁]
              constructor
              · rintro ⟨r, hr⟩
                split_ifs at hr with h1 h2
                · exact ⟨r, (Finset.mem_sdiff.1 hr).1⟩
                · rcases Finset.mem_insert.1 hr with rfl | hr'
                  · exact ⟨r_hi, he_hi⟩
                  · exact ⟨r, hr'⟩
                · exact ⟨r, hr⟩
              · rintro ⟨r, hr⟩
                by_cases hxe : x = e
                · subst hxe; exact ⟨r_lo, by simp [hne_r.symm]⟩
                · refine ⟨r, ?_⟩
                  split_ifs
                  · exact Finset.mem_sdiff.2 ⟨hr, by simp [hxe]⟩
                  · exact Finset.mem_insert_of_mem hr
                  · exact hr
            · intro a b hab
              have he_not_other : ∀ r, r ≠ r_hi → e ∉ B r := fun r hr =>
                Finset.disjoint_left.1 (hBdisj hr.symm) he_hi
              dsimp only [B₁]
              by_cases ha1 : a = r_hi <;> by_cases hb1 : b = r_hi
              · exact (hab (ha1.trans hb1.symm)).elim
              · rw [ite_eq_left ha1, ite_eq_right hb1]
                by_cases hb2 : b = r_lo
                · rw [ite_eq_left hb2]
                  exact Finset.disjoint_insert_right.2
                    ⟨by simp, (hBdisj hab).mono_left Finset.sdiff_subset⟩
                · rw [ite_eq_right hb2]
                  exact (hBdisj hab).mono_left Finset.sdiff_subset
              · rw [ite_eq_right ha1, ite_eq_left hb1]
                by_cases ha2 : a = r_lo
                · rw [ite_eq_left ha2]
                  exact Finset.disjoint_insert_left.2
                    ⟨by simp, (hBdisj hab).mono_right Finset.sdiff_subset⟩
                · rw [ite_eq_right ha2]
                  exact (hBdisj hab).mono_right Finset.sdiff_subset
              · rw [ite_eq_right ha1, ite_eq_right hb1]
                by_cases ha2 : a = r_lo <;> by_cases hb2 : b = r_lo
                · exact (hab (ha2.trans hb2.symm)).elim
                · rw [ite_eq_left ha2, ite_eq_right hb2]
                  exact Finset.disjoint_insert_left.2 ⟨he_not_other b hb1, hBdisj hab⟩
                · rw [ite_eq_right ha2, ite_eq_left hb2]
                  exact Finset.disjoint_insert_right.2 ⟨he_not_other a ha1, hBdisj hab⟩
                · rw [ite_eq_right ha2, ite_eq_right hb2]
                  exact hBdisj hab
            · intro r
              by_cases h1 : r = r_hi
              · subst h1; exact Or.inl hB₁_hi
              · by_cases h2 : r = r_lo
                · subst h2; exact Or.inl hB₁_lo
                · simp only [B₁, ite_eq_right h1, ite_eq_right h2]; exact hBgood r
      obtain ⟨B, hBu, hBdisj, hBgood⟩ := hstep2
      exact hloop _ B rfl hBu hBdisj hBgood
    obtain ⟨B, hBu, hBdisj, hBgood, hcase⟩ := hreassign
    rcases hcase with hall_le1 | hall_gt23
    · have hcost : I.packCost i A ≤ κ + 2 := by
        rw [I.packCost_le_iff]
        refine ⟨B, fun e he => ?_, fun r e he => hBu ▸ Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _,
          he⟩,
          hBdisj, hall_le1⟩
        rw [← hBu] at he
        obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 he
        exact ⟨r, hr⟩
      have hcast1 : (I.packCost i A : ℝ) ≤ (κ : ℝ) + 2 := by exact_mod_cast hcost
      have hcast2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.cast_le.2 hκ2
      change (I.packCost i A : ℝ) ≤ (4 / 3 : ℝ) * (κ : ℝ) + 4 / 3
      linarith
    · -- Case (ii): every bin has `s_i(B r) > 2 / 3`; let `Over = {r | 1 < s_i(B r)}`.
      let Over : Finset (Fin (κ + 2)) := Finset.univ.filter fun r => (1 : ℝ) < I.bundleSize i (B r)
      by_cases hOver0 : Over.card = 0
      · have hall_le1 : ∀ r, I.bundleSize i (B r) ≤ 1 := by
          intro r; by_contra hgt
          have hmem : r ∈ Over := Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hgt⟩
          rw [Finset.card_eq_zero.1 hOver0] at hmem; exact Finset.notMem_empty r hmem
        have hcost : I.packCost i A ≤ κ + 2 := by
          rw [I.packCost_le_iff]
          refine ⟨B, fun e he => ?_, fun r e he => hBu ▸ Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _,
            he⟩,
            hBdisj, hall_le1⟩
          rw [← hBu] at he
          obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 he; exact ⟨r, hr⟩
        have hcast1 : (I.packCost i A : ℝ) ≤ (κ : ℝ) + 2 := by exact_mod_cast hcost
        have hcast2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.cast_le.2 hκ2
        change (I.packCost i A : ℝ) ≤ (4 / 3 : ℝ) * (κ : ℝ) + 4 / 3
        linarith
      · -- `Over` is nonempty: prove `Over.card + 4 ≤ κ` by summing `s_i(B r)`!
        have hOver_ne : Over.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hOver0)
        have hOver_le_tot : Over.card ≤ κ + 2 := by
          calc Over.card ≤ (Finset.univ : Finset (Fin (κ + 2))).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = κ + 2 := Finset.card_fin _
        have hOver_lt : Over.card + 4 ≤ κ := by
          have hsum_A : ∑ r : Fin (κ + 2), I.bundleSize i (B r) = I.bundleSize i A := by
            rw [← I.bundleSize_biUnion_of_pairwiseDisjoint i Finset.univ B
              (fun a _ b _ hab => hBdisj hab), hBu]
          have hsplit : ∑ r : Fin (κ + 2), I.bundleSize i (B r) =
              ∑ r ∈ Over, I.bundleSize i (B r) +
                ∑ r ∈ Finset.univ \ Over, I.bundleSize i (B r) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset (Finset.subset_univ _)]
          have h1 : (Over.card : ℝ) < ∑ r ∈ Over, I.bundleSize i (B r) := by
            calc (Over.card : ℝ) = ∑ _r ∈ Over, (1 : ℝ) := by simp
              _ < ∑ r ∈ Over, I.bundleSize i (B r) :=
                  Finset.sum_lt_sum_of_nonempty hOver_ne fun r hr => (Finset.mem_filter.1 hr).2
          have h2 : (((κ + 2) - Over.card : ℕ) : ℝ) * (2 / 3 : ℝ) ≤
              ∑ r ∈ Finset.univ \ Over, I.bundleSize i (B r) := by
            have hcard_c : (Finset.univ \ Over).card = κ + 2 - Over.card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
            calc (((κ + 2) - Over.card : ℕ) : ℝ) * (2 / 3 : ℝ)
                = ∑ _r ∈ Finset.univ \ Over, (2 / 3 : ℝ) := by rw [Finset.sum_const, hcard_c]; simp
              _ ≤ ∑ r ∈ Finset.univ \ Over, I.bundleSize i (B r) :=
                  Finset.sum_le_sum fun r _ => (hall_gt23 r).le
          have hcast_c : (((κ + 2) - Over.card : ℕ) : ℝ) = (κ : ℝ) + 2 - (Over.card : ℝ) := by
            rw [Nat.cast_sub hOver_le_tot]; push_cast; ring
          rw [hcast_c] at h2
          have hlt_real : (Over.card : ℝ) + 3 < (κ : ℝ) := by linarith
          have hlt_nat : Over.card + 3 < κ := by exact_mod_cast hlt_real
          omega
        -- Remove one witness small item `remOf r ∈ B r ∩ S` from each `r ∈ Over`.
        have hex_wit : ∀ r ∈ Over, ∃ e ∈ B r ∩ S, I.bundleSize i (B r \ {e}) ≤ 1 := fun r hr =>
          (hBgood r).resolve_left (not_le.2 (Finset.mem_filter.1 hr).2)
        let E_rem : Finset (Fin m) := Over.attach.image fun r => (hex_wit r.1 r.2).choose
        let B' : Fin (κ + 2) → Finset (Fin m) := fun r =>
          if hr : r ∈ Over then B r \ {(hex_wit r hr).choose} else B r
        have hE_card : E_rem.card ≤ Over.card := by
          calc E_rem.card ≤ Over.attach.card := Finset.card_image_le
            _ = Over.card := Finset.card_attach
        have hE_small : ∀ e ∈ E_rem, I.size i e ≤ 1 / 3 := by
          intro e he
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 he
          exact (mem_smallSet I i _).1
            (Finset.mem_inter.1 (Finset.mem_inter.1 (hex_wit r.1 r.2).choose_spec.1).2).2
        have hE_subA : E_rem ⊆ A := by
          intro e he
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 he
          exact (Finset.mem_inter.1 (Finset.mem_inter.1 (hex_wit r.1 r.2).choose_spec.1).2).1
        have hB'_pack : CanPack 1 (I.size i) (A \ E_rem) (κ + 2) := by
          refine ⟨B', ?_, ?_, ?_, ?_⟩
          · intro e he
            obtain ⟨heA, henotE⟩ := Finset.mem_sdiff.1 he
            rw [← hBu] at heA
            obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 heA
            refine ⟨r, ?_⟩
            simp only [B']
            split_ifs with hrO
            · refine Finset.mem_sdiff.2 ⟨hr, fun hEq => henotE ?_⟩
              rw [Finset.mem_singleton.1 hEq]
              exact Finset.mem_image.2 ⟨⟨r, hrO⟩, Finset.mem_attach _ _, rfl⟩
            · exact hr
          · intro r e he
            have heA : e ∈ A := by
              rw [← hBu]
              refine Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, ?_⟩
              simp only [B'] at he; split_ifs at he
              · exact (Finset.mem_sdiff.1 he).1
              · exact he
            refine Finset.mem_sdiff.2 ⟨heA, fun heE => ?_⟩
            obtain ⟨r', _, hr'Eq⟩ := Finset.mem_image.1 heE
            have hr'B : (hex_wit r'.1 r'.2).choose ∈ B r'.1 :=
              (Finset.mem_inter.1 (hex_wit r'.1 r'.2).choose_spec.1).1
            simp only [B'] at he
            by_cases hrr : r = r'.1
            · subst hrr
              rw [dite_eq_left r'.2] at he
              exact (Finset.mem_sdiff.1 he).2 (Finset.mem_singleton.2 hr'Eq.symm)
            · have heB : e ∈ B r := by
                split_ifs at he
                · exact (Finset.mem_sdiff.1 he).1
                · exact he
              exact Finset.disjoint_left.1 (hBdisj hrr) heB (hr'Eq ▸ hr'B)
          · intro a b hab
            have hsub : ∀ r, B' r ⊆ B r := fun r => by
              simp only [B']; split_ifs
              · exact Finset.sdiff_subset
              · exact Finset.Subset.rfl
            exact (hBdisj hab).mono (hsub a) (hsub b)
          · intro r
            simp only [B']; split_ifs with hrO
            · exact (hex_wit r hrO).choose_spec.2
            · exact not_lt.1 fun hgt => hrO (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩)
        have hE_pack : CanPack 1 (I.size i) E_rem ((E_rem.card + 2) / 3) :=
          canPack_small_by_threes hE_small
        have hunion_AE : (A \ E_rem) ∪ E_rem = A := Finset.sdiff_union_of_subset hE_subA
        have hcost : I.packCost i A ≤ (κ + 2) + (E_rem.card + 2) / 3 := by
          rw [I.packCost_le_iff, ← hunion_AE]
          exact canPack_union_add Finset.sdiff_disjoint hB'_pack hE_pack
        have h3mul : 3 * ((κ + 2) + (E_rem.card + 2) / 3) ≤ 4 * κ + 4 := by
          have hdiv : 3 * ((E_rem.card + 2) / 3) ≤ E_rem.card + 2 := Nat.mul_div_le _ 3
          omega
        have hcast : (3 : ℝ) * (I.packCost i A : ℝ) ≤ 4 * (κ : ℝ) + 4 := by
          exact_mod_cast (Nat.mul_le_mul_left 3 hcost).trans h3mul
        change (I.packCost i A : ℝ) ≤ (4 / 3 : ℝ) * (κ : ℝ) + 4 / 3
        linarith

/-- **Theorem 3** (`thm::4/3-chore`, `main.tex:808-811`): for any bin packing instance with `n > 0`
agents, a `(4 / 3, 4 / 3)`-OMMS allocation exists. -/
theorem exists_four_thirds_packingOMMS {n m : ℕ} (I : FairAllocationInstance n m) (hn : 0 < n) :
    ∃ A : BundleAllocation n m, I.IsPackingOMMS hn (4 / 3) (4 / 3) A :=
  exists_packingOMMS_of_ido I hn
    ⟨packingOrdinalAlloc (idoInstance I) hn (isIDO_idoInstance I),
      packingOrdinalAlloc_is_four_thirds_packingOMMS hn (isIDO_idoInstance I)⟩

end PackingTheorem3

end Papers.arxiv_2510_04425

