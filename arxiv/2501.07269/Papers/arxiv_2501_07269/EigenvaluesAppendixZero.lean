module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.EigenvaluesAppendixBlocks

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Non-Divisible `b_{l,0}` and `b_{l,l}` Formulas

This module formalizes the `j = 0` and `j = l` cases of Appendix A (`\label{ap:coefficients}`,
`main.tex:718, 720, 727, 731`) of Jan Petr and Pavel Turek, *The wreath matrix*
(`arXiv:2501.07269`), for `2 ≤ l ≤ k`, `2 * k ≤ n`, and `¬ k ∣ n`.

## Main declarations

* `bCoeff_of_not_dvd_zero`: `b_{l,0}` formula (`main.tex:718, 727`).
* `bCoeff_of_not_dvd_self`: `b_{l,l}` formula (`main.tex:720, 731`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Appendix A
(`\label{ap:coefficients}`, lines 711–733).

## Formalization Notes

None in this module. (The standing hypothesis `2 * k ≤ n` / `k < n / 2` from Section 1 and
Section 3 excludes `k > n / 2`.)
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2501_07269

/-- **Appendix A (`j = 0`)** (`main.tex:718, 727`): when `2 ≤ l ≤ k`, `2 * k ≤ n`, `¬ k ∣ n`,
and `g = gcd n k`, `b_{l,0}` equals `c_{l,0}` times the double-difference sum over
`1 ≤ d ≤ k / g`. -/
theorem bCoeff_of_not_dvd_zero {n k l : ℕ} [NeZero n] (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (h2k : 2 * k ≤ n) (hndvd : ¬ k ∣ n) :
    let g := Nat.gcd n k
    (bCoeff n k l 0 : ℝ) =
      ((k.factorial : ℝ) * ((n - k - l).factorial : ℝ) * (l.factorial : ℝ) /
          (2 * (g.factorial : ℝ) ^ (n / g))) *
        ∑ d ∈ Finset.Icc 1 (k / g),
          (((n - k) / g : ℝ) - (d : ℝ) + 1) * ((k / g : ℝ) - (d : ℝ) + 1) *
            (((d * g).choose l : ℝ) - 2 * ((d * g - g).choose l : ℝ) +
              ((d * g - 2 * g).choose l : ℝ)) := by
  intro g
  have hk1 : 1 ≤ k := by omega
  obtain ⟨_, hg, hgk, hr2, h2r, _, _⟩ := not_dvd_bounds hk1 h2k hndvd
  set m := n / g
  set r := k / g
  let _ : NeZero m := ⟨(div_pos_of_dvd hg).ne'⟩
  have hg_pos : 0 < g := dvd_pos_of_neZero hg
  have hgR_ne : (g : ℝ) ≠ 0 := (Nat.cast_pos.mpr hg_pos).ne'
  have hr_div : (k : ℝ) / (g : ℝ) = (r : ℝ) := by
    rw [div_eq_iff hgR_ne]; exact_mod_cast (Nat.div_mul_cancel hgk).symm
  have hnk_div : ((n : ℝ) - (k : ℝ)) / (g : ℝ) = ((m - r : ℕ) : ℝ) := by
    rw [div_eq_iff hgR_ne]
    have hm_mul : (m - r) * g = n - k := by
      rw [Nat.sub_mul, Nat.div_mul_cancel hg, Nat.div_mul_cancel hgk]
    have hsubR : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    rw [← hsubR]
    exact_mod_cast hm_mul.symm
  have hmul := mul_bCoeff_eq_sum_pairs hk1 h2k hndvd (Nat.zero_le l) hlk (j := 0)
  dsimp only at hmul
  rw [Finset.powersetCard_zero, Finset.sum_singleton, Nat.sub_zero, Nat.factorial_zero, one_mul,
    Nat.add_zero] at hmul
  have hU_eq : Finset.univ \ (baseInterval n k (by omega)).1 = blkUnion n k r (m - 1) :=
    univ_sdiff_baseInterval_eq_blkUnion hk1 h2k
  have hmulR : (2 * (g.factorial : ℝ) ^ m) * (bCoeff n k l 0 : ℝ) =
      (l.factorial : ℝ) * (k.factorial : ℝ) * ((n - k - l).factorial : ℝ) *
        ∑ C ∈ (blkUnion n k r (m - 1)).powersetCard l,
          (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ) := by
    have h' : ((2 * g.factorial ^ m * bCoeff n k l 0 : ℕ) : ℝ) =
        ((l.factorial * k.factorial * (n - k - l).factorial *
          ∑ C ∈ (Finset.univ \ (baseInterval n k (by omega)).1).powersetCard l,
            #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
              ∅ ∪ C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℕ) :
          ℝ) :=
      congrArg (fun z : ℕ ↦ (z : ℝ)) hmul
    push_cast at h'
    simpa only [Finset.empty_union, hU_eq] using h'
  let occ : Finset (ZMod n) → Finset ℕ := fun C ↦ C.image (fun x ↦ (blockEquiv n g hg x).1.val)
  have hC_props : ∀ C ∈ (blkUnion n k r (m - 1)).powersetCard l,
      ∃ hOne : (occ C).Nonempty, occ C ⊆ Finset.Icc r (m - 1) ∧
        (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ) =
          if (occ C).max' hOne - (occ C).min' hOne + 1 ≤ r then
            (r - ((occ C).max' hOne - (occ C).min' hOne + 1) + 1 : ℕ)
          else 0 := by
    intro C hC
    obtain ⟨hCU, hCc⟩ := Finset.mem_powersetCard.mp hC
    have hCne : C.Nonempty := Finset.card_pos.mp (by rw [hCc]; omega)
    have hOne : (occ C).Nonempty := Finset.image_nonempty.mpr hCne
    have hbm_lt : m - 1 < n / Nat.gcd n k := by change m - 1 < m; omega
    have hOsub : occ C ⊆ Finset.Icc r (m - 1) := by
      intro u hu
      obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hu
      exact (mem_blkUnion_iff_val_mem_Icc hbm_lt x).mp (hCU hxC)
    refine ⟨hOne, hOsub, ?_⟩
    set a := (occ C).min' hOne
    set b := (occ C).max' hOne
    have ha : (occ C).min' hOne = a := rfl
    have hb : (occ C).max' hOne = b := rfl
    have ha_mem : a ∈ occ C := Finset.min'_mem _ hOne
    have hb_mem : b ∈ occ C := Finset.max'_mem _ hOne
    obtain ⟨hra, ham⟩ := Finset.mem_Icc.mp (hOsub ha_mem)
    obtain ⟨hrb, hbm⟩ := Finset.mem_Icc.mp (hOsub hb_mem)
    have hab : a ≤ b := Finset.min'_le _ _ hb_mem
    have hiff : ∀ i : ZMod m,
        (C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) ↔
          (b - a + 1 ≤ r ∧ i.val ∈ Finset.Icc (b + 1 - r) a) := by
      intro i
      have hsub_iff :
          (C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) ↔
            ∀ x ∈ C, ∃ q < r, (blockEquiv n g hg x).1 = i + (q : ZMod m) :=
        subset_cyclicShiftBlock_iff_blocks C i
      rw [hsub_iff]
      constructor
      · intro hi
        obtain ⟨xa, hxaC, hxa_val⟩ := Finset.mem_image.mp ha_mem
        obtain ⟨xb, hxbC, hxb_val⟩ := Finset.mem_image.mp hb_mem
        obtain ⟨qa, hqa, hqa_eq⟩ := hi xa hxaC
        obtain ⟨qb, hqb, hqb_eq⟩ := hi xb hxbC
        have hma : i.val + qa < m := by
          by_contra! hge
          have hval : (a : ZMod m).val = (i + (qa : ZMod m)).val := by
            congr 1; rw [← hxa_val, ZMod.natCast_zmod_val, hqa_eq]
          have h1 : (i + (qa : ZMod m)).val = (i.val + qa) % m := by
            have : i + (qa : ZMod m) = ((i.val + qa : ℕ) : ZMod m) := by push_cast; simp
            rw [this, ZMod.val_natCast]
          have hi_lt : i.val < m := ZMod.val_lt i
          have hlt_m : i.val + qa - m < r := by omega
          have hmod : (i.val + qa) % m = i.val + qa - m := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          rw [ZMod.val_natCast_of_lt (by omega), h1, hmod] at hval
          omega
        have hmb : i.val + qb < m := by
          by_contra! hge
          have hval : (b : ZMod m).val = (i + (qb : ZMod m)).val := by
            congr 1; rw [← hxb_val, ZMod.natCast_zmod_val, hqb_eq]
          have h1 : (i + (qb : ZMod m)).val = (i.val + qb) % m := by
            have : i + (qb : ZMod m) = ((i.val + qb : ℕ) : ZMod m) := by push_cast; simp
            rw [this, ZMod.val_natCast]
          have hi_lt : i.val < m := ZMod.val_lt i
          have hlt_m : i.val + qb - m < r := by omega
          have hmod : (i.val + qb) % m = i.val + qb - m := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          rw [ZMod.val_natCast_of_lt (by omega), h1, hmod] at hval
          omega
        have ha_eq : a = i.val + qa := by
          have h1 : (a : ZMod m) = ((i.val + qa : ℕ) : ZMod m) := by
            rw [← hxa_val, ZMod.natCast_zmod_val, hqa_eq]; push_cast; simp
          have h2 := congrArg ZMod.val h1
          rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hma] at h2
        have hb_eq : b = i.val + qb := by
          have h1 : (b : ZMod m) = ((i.val + qb : ℕ) : ZMod m) := by
            rw [← hxb_val, ZMod.natCast_zmod_val, hqb_eq]; push_cast; simp
          have h2 := congrArg ZMod.val h1
          rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hmb] at h2
        refine ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · rintro ⟨hdr, hi_icc⟩ x hxC
        obtain ⟨hia, hib⟩ := Finset.mem_Icc.mp hi_icc
        have hu_mem : (blockEquiv n g hg x).1.val ∈ occ C :=
          Finset.mem_image.mpr ⟨x, hxC, rfl⟩
        have hua : a ≤ (blockEquiv n g hg x).1.val := ha ▸ Finset.min'_le _ _ hu_mem
        have hub : (blockEquiv n g hg x).1.val ≤ b := hb ▸ Finset.le_max' _ _ hu_mem
        refine ⟨(blockEquiv n g hg x).1.val - i.val, by omega, ?_⟩
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
    by_cases hdr : b - a + 1 ≤ r
    · rw [ite_eq_left hdr]
      have hcard_i : #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) =
          #(Finset.Icc (b + 1 - r) a) := by
        refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_)
          (fun i₁ _ i₂ _ h ↦ ZMod.val_injective m h) (fun v hv ↦ ?_)
        · exact ((hiff i).mp (Finset.mem_filter.mp hi).2).2
        · obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv
          refine ⟨(v : ZMod m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr
            ⟨hdr, by rwa [ZMod.val_natCast_of_lt (by omega)]⟩⟩,
            ZMod.val_natCast_of_lt (by omega)⟩
      rw [hcard_i, Nat.card_Icc]
      congr 1; omega
    · rw [ite_eq_right hdr]
      have hem : (Finset.univ.filter fun i : ZMod m ↦
          C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hsub
        exact hdr ((hiff i).mp hsub).1
      rw [hem, Finset.card_empty, Nat.cast_zero]
  let spanPair : Finset (ZMod n) → ℕ × ℕ := fun C ↦
    if h : (occ C).Nonempty then
      ((occ C).max' h - (occ C).min' h + 1, (occ C).min' h)
    else (0, 0)
  let Tpair := (Finset.Icc 1 (m - r)).biUnion (fun d ↦
    (Finset.Icc r (m - d)).image (fun a ↦ (d, a)))
  have hTmem : ∀ C ∈ (blkUnion n k r (m - 1)).powersetCard l, spanPair C ∈ Tpair := by
    intro C hC
    obtain ⟨hOne, hOsub, _⟩ := hC_props C hC
    dsimp only [spanPair]
    rw [dite_eq_left hOne]
    have ha_mem := Finset.min'_mem _ hOne
    have hb_mem := Finset.max'_mem _ hOne
    obtain ⟨hra, _⟩ := Finset.mem_Icc.mp (hOsub ha_mem)
    obtain ⟨_, hbm⟩ := Finset.mem_Icc.mp (hOsub hb_mem)
    have hab : (occ C).min' hOne ≤ (occ C).max' hOne := Finset.min'_le _ _ hb_mem
    refine Finset.mem_biUnion.mpr ⟨(occ C).max' hOne - (occ C).min' hOne + 1,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_image.mpr
        ⟨(occ C).min' hOne, Finset.mem_Icc.mpr ⟨hra, by omega⟩, rfl⟩⟩
  have hsum_part := sum_Icc_filter_fiber ((blkUnion n k r (m - 1)).powersetCard l) Tpair
    spanPair hTmem fun C ↦
      (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
        C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)
  have hfib_eval : ∀ d ∈ Finset.Icc 1 r, ∀ a ∈ Finset.Icc r (m - d),
      (∑ C ∈ ((blkUnion n k r (m - 1)).powersetCard l).filter (fun C ↦ spanPair C = (d, a)),
        (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)) =
        (((r - d + 1 : ℕ) : ℝ)) * (((d * g).choose l : ℝ) -
          2 * ((d * g - g).choose l : ℝ) + ((d * g - 2 * g).choose l : ℝ)) := by
    intro d hd a ha
    obtain ⟨hd1, hdr⟩ := Finset.mem_Icc.mp hd
    obtain ⟨har, ham⟩ := Finset.mem_Icc.mp ha
    let b := a + d - 1
    have hab : a ≤ b := by omega
    have hbm : b < m := by omega
    have hbm_lt : b < n / Nat.gcd n k := hbm
    have hm1_lt : m - 1 < n / Nat.gcd n k := by change m - 1 < m; omega
    have hconst : ∀ C ∈ ((blkUnion n k r (m - 1)).powersetCard l).filter
        (fun C ↦ spanPair C = (d, a)),
        (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ) =
          ((r - d + 1 : ℕ) : ℝ) := by
      intro C hC
      obtain ⟨hCm, hsp⟩ := Finset.mem_filter.mp hC
      obtain ⟨hOne, _, hw⟩ := hC_props C hCm
      dsimp only [spanPair] at hsp
      rw [dite_eq_left hOne] at hsp
      have hmin : (occ C).min' hOne = a := congrArg Prod.snd hsp
      have hmax : (occ C).max' hOne = b := by
        have h1 := congrArg Prod.fst hsp
        have hle := Finset.min'_le _ _ (Finset.max'_mem _ hOne)
        omega
      rw [hw, hmin, hmax, ite_eq_left (by omega : b - a + 1 ≤ r), show b - a + 1 = d by omega]
    have hfilt_eq : ((blkUnion n k r (m - 1)).powersetCard l).filter
        (fun C ↦ spanPair C = (d, a)) =
        ((blkUnion n k a b).powersetCard l |>.filter fun C ↦
          ¬ Disjoint C (gBlock n g (a : ZMod m)) ∧ ¬ Disjoint C (gBlock n g (b : ZMod m))) := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hCU, hCc⟩, hsp⟩
        have hCne : C.Nonempty := Finset.card_pos.mp (by rw [hCc]; omega)
        have hOne : (occ C).Nonempty := Finset.image_nonempty.mpr hCne
        dsimp only [spanPair] at hsp
        rw [dite_eq_left hOne] at hsp
        have hmin : (occ C).min' hOne = a := congrArg Prod.snd hsp
        have hmax : (occ C).max' hOne = b := by
          have h1 := congrArg Prod.fst hsp
          have hle := Finset.min'_le _ _ (Finset.max'_mem _ hOne)
          omega
        refine ⟨⟨fun x hxC ↦ (mem_blkUnion_iff_val_mem_Icc hbm_lt x).mpr ?_, hCc⟩, ?_, ?_⟩
        · have hx_occ : (blockEquiv n g hg x).1.val ∈ occ C := Finset.mem_image.mpr ⟨x, hxC, rfl⟩
          exact Finset.mem_Icc.mpr ⟨hmin ▸ Finset.min'_le _ _ hx_occ,
            hmax ▸ Finset.le_max' _ _ hx_occ⟩
        · exact (not_disjoint_gBlock_iff_mem_image hg C (by omega)).mpr
            (hmin ▸ Finset.min'_mem _ hOne)
        · exact (not_disjoint_gBlock_iff_mem_image hg C (by omega)).mpr
            (hmax ▸ Finset.max'_mem _ hOne)
      · rintro ⟨⟨hCU, hCc⟩, hda, hdb⟩
        have ha_occ : a ∈ occ C := (not_disjoint_gBlock_iff_mem_image hg C (by omega)).mp hda
        have hb_occ : b ∈ occ C := (not_disjoint_gBlock_iff_mem_image hg C (by omega)).mp hdb
        have hOne : (occ C).Nonempty := ⟨a, ha_occ⟩
        have hmin : (occ C).min' hOne = a := le_antisymm
          (Finset.min'_le _ _ ha_occ) (Finset.le_min' (occ C) hOne a fun u hu ↦ by
            obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hu
            exact (Finset.mem_Icc.mp ((mem_blkUnion_iff_val_mem_Icc hbm_lt x).mp (hCU hxC))).1)
        have hmax : (occ C).max' hOne = b := le_antisymm
          (Finset.max'_le (occ C) hOne b fun u hu ↦ by
            obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hu
            exact (Finset.mem_Icc.mp ((mem_blkUnion_iff_val_mem_Icc hbm_lt x).mp (hCU hxC))).2)
          (Finset.le_max' _ _ hb_occ)
        refine ⟨⟨fun x hxC ↦ (mem_blkUnion_iff_val_mem_Icc hm1_lt x).mpr ?_, hCc⟩, ?_⟩
        · have hx_ab := Finset.mem_Icc.mp ((mem_blkUnion_iff_val_mem_Icc hbm_lt x).mp (hCU hxC))
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · dsimp only [spanPair]
          rw [dite_eq_left hOne, hmin, hmax]
          exact Prod.ext (by omega) rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, hfilt_eq,
      card_powersetCard_blkUnion_meet_two hab hbm_lt (by omega)]
    rw [show b + 1 - a = d by omega, show b - a = d - 1 by omega,
      show d - 1 - 1 = d - 2 by omega, Nat.sub_mul, Nat.sub_mul, one_mul]
  have hT_split : ∑ p ∈ Tpair,
      (∑ C ∈ ((blkUnion n k r (m - 1)).powersetCard l).filter (fun C ↦ spanPair C = p),
        (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)) =
      ∑ d ∈ Finset.Icc 1 r,
        (((n - k) / g : ℝ) - (d : ℝ) + 1) * ((r : ℝ) - (d : ℝ) + 1) *
          (((d * g).choose l : ℝ) - 2 * ((d * g - g).choose l : ℝ) +
            ((d * g - 2 * g).choose l : ℝ)) := by
    have hdisj_T : ((Finset.Icc 1 (m - r)) : Set ℕ).PairwiseDisjoint
        (fun d ↦ (Finset.Icc r (m - d)).image (fun a ↦ (d, a))) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨a₂, _, hEq⟩ := Finset.mem_image.mp hp₂
      exact hne (congrArg Prod.fst hEq).symm
    dsimp only [Tpair]
    rw [Finset.sum_biUnion hdisj_T]
    have hIcc_split : Finset.Icc 1 (m - r) = Finset.Icc 1 r ∪ Finset.Icc (r + 1) (m - r) := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hIcc_disj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) (m - r)) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hIcc_split, Finset.sum_union hIcc_disj]
    have htail : ∑ d ∈ Finset.Icc (r + 1) (m - r),
        ∑ p ∈ (Finset.Icc r (m - d)).image (fun a ↦ (d, a)),
          ∑ C ∈ ((blkUnion n k r (m - 1)).powersetCard l).filter (fun C ↦ spanPair C = p),
            (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
              C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ Finset.sum_eq_zero fun p hp ↦
        Finset.sum_eq_zero fun C hC ↦ ?_
      obtain ⟨hCm, hsp'⟩ := Finset.mem_filter.mp hC
      obtain ⟨hOne, _, hw⟩ := hC_props C hCm
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp
      dsimp only [spanPair] at hsp'
      rw [dite_eq_left hOne] at hsp'
      have hdr : ¬ ((occ C).max' hOne - (occ C).min' hOne + 1 ≤ r) := by
        have h1 := congrArg Prod.fst hsp'
        have h2 := (Finset.mem_Icc.mp hd).1
        omega
      rw [hw, ite_eq_right hdr, Nat.cast_zero]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.sum_image (fun a₁ _ a₂ _ h ↦ congrArg Prod.snd h)]
    have hterm_a : ∀ a ∈ Finset.Icc r (m - d),
        ∑ C ∈ ((blkUnion n k r (m - 1)).powersetCard l).filter (fun C ↦ spanPair C = (d, a)),
          (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ) =
          ((r - d + 1 : ℕ) : ℝ) * (((d * g).choose l : ℝ) -
            2 * ((d * g - g).choose l : ℝ) + ((d * g - 2 * g).choose l : ℝ)) := fun a ha ↦
      hfib_eval d hd a ha
    rw [Finset.sum_congr rfl hterm_a, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    obtain ⟨hd1, hdr⟩ := Finset.mem_Icc.mp hd
    have hcast1 : ((m - d + 1 - r : ℕ) : ℝ) = ((n : ℝ) - (k : ℝ)) / (g : ℝ) - (d : ℝ) + 1 := by
      rw [hnk_div]
      have : d ≤ m - r := by omega
      rw [show m - d + 1 - r = m - r - d + 1 by omega, Nat.cast_add, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)]
      ring
    have hcast2 : ((r - d + 1 : ℕ) : ℝ) = (r : ℝ) - (d : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hdr]
      ring
    rw [hcast1, hcast2]
    ring
  rw [hsum_part, hT_split] at hmulR
  have hden_ne : (2 * (g.factorial : ℝ) ^ m) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero g)))
  have hS_rew : (∑ d ∈ Finset.Icc 1 r,
      (((n - k) / g : ℝ) - (d : ℝ) + 1) * ((k / g : ℝ) - (d : ℝ) + 1) *
        (((d * g).choose l : ℝ) - 2 * ((d * g - g).choose l : ℝ) +
          ((d * g - 2 * g).choose l : ℝ))) =
      ∑ d ∈ Finset.Icc 1 r,
        (((n - k) / g : ℝ) - (d : ℝ) + 1) * ((r : ℝ) - (d : ℝ) + 1) *
          (((d * g).choose l : ℝ) - 2 * ((d * g - g).choose l : ℝ) +
            ((d * g - 2 * g).choose l : ℝ)) :=
    Finset.sum_congr rfl fun d _ ↦ by rw [hr_div]
  rw [hS_rew, div_mul_eq_mul_div, eq_div_iff hden_ne]
  linarith

/-- **Appendix A (`j = l`)** (`main.tex:720, 731`): when `2 ≤ l ≤ k`, `2 * k ≤ n`, `¬ k ∣ n`,
and `g = gcd n k`, `b_{l,l}` equals `c_{l,l}` times the sum with `(k / g - d + 1)^2`. -/
theorem bCoeff_of_not_dvd_self {n k l : ℕ} [NeZero n] (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (h2k : 2 * k ≤ n) (hndvd : ¬ k ∣ n) :
    let g := Nat.gcd n k
    (bCoeff n k l l : ℝ) =
      (((n - k).factorial : ℝ) * ((k - l).factorial : ℝ) * (l.factorial : ℝ) /
          (2 * (g.factorial : ℝ) ^ (n / g))) *
        ∑ d ∈ Finset.Icc 1 (k / g),
          ((k / g : ℝ) - (d : ℝ) + 1) ^ 2 *
            (((d * g).choose l : ℝ) - 2 * ((d * g - g).choose l : ℝ) +
              ((d * g - 2 * g).choose l : ℝ)) := by
  intro g
  have hk1 : 1 ≤ k := by omega
  obtain ⟨_, hg, hgk, hr2, h2r, _, _⟩ := not_dvd_bounds hk1 h2k hndvd
  set m := n / g
  set r := k / g
  let _ : NeZero m := ⟨(div_pos_of_dvd hg).ne'⟩
  have hg_pos : 0 < g := dvd_pos_of_neZero hg
  have hgR_ne : (g : ℝ) ≠ 0 := (Nat.cast_pos.mpr hg_pos).ne'
  have hr_div : (k : ℝ) / (g : ℝ) = (r : ℝ) := by
    rw [div_eq_iff hgR_ne]; exact_mod_cast (Nat.div_mul_cancel hgk).symm
  have hsub_nkl : n - k - l + l = n - k := by omega
  have hmul := mul_bCoeff_eq_sum_pairs hk1 h2k hndvd le_rfl hlk (j := l)
  dsimp only at hmul
  simp only [Nat.sub_self, Finset.powersetCard_zero, Finset.sum_singleton, Nat.factorial_zero,
    mul_one, Finset.union_empty, hsub_nkl] at hmul
  have hmul' : 2 * g.factorial ^ m * bCoeff n k l l =
      l.factorial * (k - l).factorial * (n - k).factorial *
        ∑ C ∈ (baseInterval n k (by omega)).1.powersetCard l,
          #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) := hmul
  have hB₀_eq : (baseInterval n k (by omega)).1 = blkUnion n k 0 (r - 1) :=
    baseInterval_eq_blkUnion hk1 (by omega)
  have hmulR : (2 * (g.factorial : ℝ) ^ m) * (bCoeff n k l l : ℝ) =
      (l.factorial : ℝ) * ((k - l).factorial : ℝ) * ((n - k).factorial : ℝ) *
        ∑ C ∈ (blkUnion n k 0 (r - 1)).powersetCard l,
          (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ) := by
    have h' := congrArg (fun z : ℕ ↦ (z : ℝ)) hmul'
    push_cast at h'
    simpa only [hB₀_eq] using h'
  let occ : Finset (ZMod n) → Finset ℕ := fun C ↦ C.image (fun x ↦ (blockEquiv n g hg x).1.val)
  have hr1_lt : r - 1 < n / Nat.gcd n k := by change r - 1 < m; omega
  have hC_props : ∀ C ∈ (blkUnion n k 0 (r - 1)).powersetCard l,
      ∃ hOne : (occ C).Nonempty, occ C ⊆ Finset.Icc 0 (r - 1) ∧
        (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ) =
          (r - ((occ C).max' hOne - (occ C).min' hOne + 1) + 1 : ℕ) := by
    intro C hC
    obtain ⟨hCU, hCc⟩ := Finset.mem_powersetCard.mp hC
    have hCne : C.Nonempty := Finset.card_pos.mp (by rw [hCc]; omega)
    have hOne : (occ C).Nonempty := Finset.image_nonempty.mpr hCne
    have hOsub : occ C ⊆ Finset.Icc 0 (r - 1) := by
      intro u hu
      obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hu
      exact (mem_blkUnion_iff_val_mem_Icc hr1_lt x).mp (hCU hxC)
    refine ⟨hOne, hOsub, ?_⟩
    set a := (occ C).min' hOne
    set b := (occ C).max' hOne
    have ha : (occ C).min' hOne = a := rfl
    have hb : (occ C).max' hOne = b := rfl
    have ha_mem : a ∈ occ C := Finset.min'_mem _ hOne
    have hb_mem : b ∈ occ C := Finset.max'_mem _ hOne
    obtain ⟨_, har⟩ := Finset.mem_Icc.mp (hOsub ha_mem)
    obtain ⟨_, hbr⟩ := Finset.mem_Icc.mp (hOsub hb_mem)
    have hab : a ≤ b := Finset.min'_le _ _ hb_mem
    have hiff : ∀ i : ZMod m,
        (C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) ↔
          ((a : ZMod m) - i).val ≤ r - (b - a + 1) := by
      intro i
      have hsub_iff :
          (C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) ↔
            ∀ x ∈ C, ∃ q < r, (blockEquiv n g hg x).1 = i + (q : ZMod m) :=
        subset_cyclicShiftBlock_iff_blocks C i
      rw [hsub_iff]
      constructor
      · intro hi
        obtain ⟨xa, hxaC, hxa_val⟩ := Finset.mem_image.mp ha_mem
        obtain ⟨xb, hxbC, hxb_val⟩ := Finset.mem_image.mp hb_mem
        obtain ⟨qa, hqa, hqa_eq⟩ := hi xa hxaC
        obtain ⟨qb, hqb, hqb_eq⟩ := hi xb hxbC
        have hta : ((a : ZMod m) - i) = (qa : ZMod m) := by
          rw [← hxa_val, ZMod.natCast_zmod_val, hqa_eq, add_sub_cancel_left]
        have ht_val : ((a : ZMod m) - i).val = qa := by
          rw [hta, ZMod.val_natCast_of_lt (by omega)]
        have htb : ((b : ZMod m) - i) = (qb : ZMod m) := by
          rw [← hxb_val, ZMod.natCast_zmod_val, hqb_eq, add_sub_cancel_left]
        have htb_val : ((b : ZMod m) - i).val = qb := by
          rw [htb, ZMod.val_natCast_of_lt (by omega)]
        have htb_add : ((b : ZMod m) - i) = ((qa + (b - a) : ℕ) : ZMod m) := by
          push_cast [Nat.cast_sub hab]
          rw [← hta]
          ring
        have htb_val2 : ((b : ZMod m) - i).val = qa + (b - a) := by
          rw [htb_add, ZMod.val_natCast_of_lt (by omega)]
        rw [ht_val]
        omega
      · intro hti x hxC
        let t := ((a : ZMod m) - i).val
        have hu_mem : (blockEquiv n g hg x).1.val ∈ occ C :=
          Finset.mem_image.mpr ⟨x, hxC, rfl⟩
        have hua : a ≤ (blockEquiv n g hg x).1.val := ha ▸ Finset.min'_le _ _ hu_mem
        have hub : (blockEquiv n g hg x).1.val ≤ b := hb ▸ Finset.le_max' _ _ hu_mem
        refine ⟨t + ((blockEquiv n g hg x).1.val - a), by omega, ?_⟩
        have ht_eq : (t : ZMod m) = (a : ZMod m) - i := ZMod.natCast_zmod_val _
        push_cast [Nat.cast_sub hua]
        rw [ht_eq, ZMod.natCast_zmod_val]
        ring
    have hcard_i : #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
        C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) =
        #(Finset.Icc 0 (r - (b - a + 1))) := by
      refine Finset.card_bij (fun i _ ↦ ((a : ZMod m) - i).val)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, (hiff i).mp (Finset.mem_filter.mp hi).2⟩)
        (fun i₁ _ i₂ _ h ↦ by
          have h1 := ZMod.val_injective m h
          have h2 : (a : ZMod m) - i₁ = (a : ZMod m) - i₂ := h1
          exact neg_injective (add_left_cancel (a := (a : ZMod m))
            (by simpa [sub_eq_add_neg] using h2)))
        (fun t ht ↦ by
          have ht_le : t ≤ r - (b - a + 1) := (Finset.mem_Icc.mp ht).2
          have ht_m : t < m := by omega
          refine ⟨(a : ZMod m) - (t : ZMod m), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hiff _).mpr ?_⟩, ?_⟩
          · rw [show (a : ZMod m) - ((a : ZMod m) - (t : ZMod m)) = (t : ZMod m) by ring,
              ZMod.val_natCast_of_lt ht_m]
            exact ht_le
          · rw [show (a : ZMod m) - ((a : ZMod m) - (t : ZMod m)) = (t : ZMod m) by ring,
              ZMod.val_natCast_of_lt ht_m])
    rw [hcard_i, Nat.card_Icc, Nat.sub_zero]
  let spanPair : Finset (ZMod n) → ℕ × ℕ := fun C ↦
    if h : (occ C).Nonempty then
      ((occ C).max' h - (occ C).min' h + 1, (occ C).min' h)
    else (0, 0)
  let Tpair := (Finset.Icc 1 r).biUnion (fun d ↦ (Finset.Icc 0 (r - d)).image (fun a ↦ (d, a)))
  have hTmem : ∀ C ∈ (blkUnion n k 0 (r - 1)).powersetCard l, spanPair C ∈ Tpair := by
    intro C hC
    obtain ⟨hOne, hOsub, _⟩ := hC_props C hC
    dsimp only [spanPair]
    rw [dite_eq_left hOne]
    have hbm := (Finset.mem_Icc.mp (hOsub (Finset.max'_mem _ hOne))).2
    have hab := Finset.min'_le _ _ (Finset.max'_mem _ hOne)
    refine Finset.mem_biUnion.mpr ⟨(occ C).max' hOne - (occ C).min' hOne + 1,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_image.mpr
        ⟨(occ C).min' hOne, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, rfl⟩⟩
  have hsum_part := sum_Icc_filter_fiber ((blkUnion n k 0 (r - 1)).powersetCard l) Tpair
    spanPair hTmem fun C ↦
      (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
        C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)
  have hdisj_T : ((Finset.Icc 1 r) : Set ℕ).PairwiseDisjoint
      (fun d ↦ (Finset.Icc 0 (r - d)).image (fun a ↦ (d, a))) := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨a₂, _, hEq⟩ := Finset.mem_image.mp hp₂
    exact hne (congrArg Prod.fst hEq).symm
  have hT_eval : ∑ p ∈ Tpair,
      (∑ C ∈ ((blkUnion n k 0 (r - 1)).powersetCard l).filter (fun C ↦ spanPair C = p),
        (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)) =
      ∑ d ∈ Finset.Icc 1 r, ((r : ℝ) - (d : ℝ) + 1) ^ 2 *
        (((d * g).choose l : ℝ) - 2 * ((d * g - g).choose l : ℝ) +
          ((d * g - 2 * g).choose l : ℝ)) := by
    dsimp only [Tpair]
    rw [Finset.sum_biUnion hdisj_T]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hd1, hdr⟩ := Finset.mem_Icc.mp hd
    rw [Finset.sum_image (fun a₁ _ a₂ _ h ↦ congrArg Prod.snd h)]
    have hterm_a : ∀ a ∈ Finset.Icc 0 (r - d),
        (∑ C ∈ ((blkUnion n k 0 (r - 1)).powersetCard l).filter (fun C ↦ spanPair C = (d, a)),
          (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)) =
          ((r - d + 1 : ℕ) : ℝ) * (((d * g).choose l : ℝ) -
            2 * ((d * g - g).choose l : ℝ) + ((d * g - 2 * g).choose l : ℝ)) := by
      intro a ha
      obtain ⟨_, har⟩ := Finset.mem_Icc.mp ha
      let b := a + d - 1
      have hab : a ≤ b := by omega
      have hbm : b < m := by omega
      have hbm_lt : b < n / Nat.gcd n k := hbm
      have hconst : ∀ C ∈ ((blkUnion n k 0 (r - 1)).powersetCard l).filter
          (fun C ↦ spanPair C = (d, a)),
          (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ) =
            ((r - d + 1 : ℕ) : ℝ) := by
        intro C hC
        obtain ⟨hCm, hsp⟩ := Finset.mem_filter.mp hC
        obtain ⟨hOne, _, hw⟩ := hC_props C hCm
        dsimp only [spanPair] at hsp
        rw [dite_eq_left hOne] at hsp
        have hmin : (occ C).min' hOne = a := congrArg Prod.snd hsp
        have hmax : (occ C).max' hOne = b := by
          have h1 := congrArg Prod.fst hsp
          have hle := Finset.min'_le _ _ (Finset.max'_mem _ hOne)
          omega
        rw [hw, hmin, hmax, show b - a + 1 = d by omega]
      have hfilt_eq : ((blkUnion n k 0 (r - 1)).powersetCard l).filter
          (fun C ↦ spanPair C = (d, a)) =
          ((blkUnion n k a b).powersetCard l |>.filter fun C ↦
            ¬ Disjoint C (gBlock n g (a : ZMod m)) ∧ ¬ Disjoint C (gBlock n g (b : ZMod m))) := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hCU, hCc⟩, hsp⟩
          have hCne : C.Nonempty := Finset.card_pos.mp (by rw [hCc]; omega)
          have hOne : (occ C).Nonempty := Finset.image_nonempty.mpr hCne
          dsimp only [spanPair] at hsp
          rw [dite_eq_left hOne] at hsp
          have hmin : (occ C).min' hOne = a := congrArg Prod.snd hsp
          have hmax : (occ C).max' hOne = b := by
            have h1 := congrArg Prod.fst hsp
            have hle := Finset.min'_le _ _ (Finset.max'_mem _ hOne)
            omega
          refine ⟨⟨fun x hxC ↦ (mem_blkUnion_iff_val_mem_Icc hbm_lt x).mpr ?_, hCc⟩, ?_, ?_⟩
          · have hx_occ : (blockEquiv n g hg x).1.val ∈ occ C := Finset.mem_image.mpr ⟨x, hxC, rfl⟩
            exact Finset.mem_Icc.mpr ⟨hmin ▸ Finset.min'_le _ _ hx_occ,
              hmax ▸ Finset.le_max' _ _ hx_occ⟩
          · exact (not_disjoint_gBlock_iff_mem_image hg C (by omega)).mpr
              (hmin ▸ Finset.min'_mem _ hOne)
          · exact (not_disjoint_gBlock_iff_mem_image hg C (by omega)).mpr
              (hmax ▸ Finset.max'_mem _ hOne)
        · rintro ⟨⟨hCU, hCc⟩, hda, hdb⟩
          have ha_occ : a ∈ occ C := (not_disjoint_gBlock_iff_mem_image hg C (by omega)).mp hda
          have hb_occ : b ∈ occ C := (not_disjoint_gBlock_iff_mem_image hg C (by omega)).mp hdb
          have hOne : (occ C).Nonempty := ⟨a, ha_occ⟩
          have hmin : (occ C).min' hOne = a := le_antisymm
            (Finset.min'_le _ _ ha_occ) (Finset.le_min' (occ C) hOne a fun u hu ↦ by
              obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hu
              exact (Finset.mem_Icc.mp ((mem_blkUnion_iff_val_mem_Icc hbm_lt x).mp (hCU hxC))).1)
          have hmax : (occ C).max' hOne = b := le_antisymm
            (Finset.max'_le (occ C) hOne b fun u hu ↦ by
              obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hu
              exact (Finset.mem_Icc.mp ((mem_blkUnion_iff_val_mem_Icc hbm_lt x).mp (hCU hxC))).2)
            (Finset.le_max' _ _ hb_occ)
          refine ⟨⟨fun x hxC ↦ (mem_blkUnion_iff_val_mem_Icc hr1_lt x).mpr ?_, hCc⟩, ?_⟩
          · have hx_ab := Finset.mem_Icc.mp ((mem_blkUnion_iff_val_mem_Icc hbm_lt x).mp (hCU hxC))
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · dsimp only [spanPair]
            rw [dite_eq_left hOne, hmin, hmax]
            exact Prod.ext (by omega) rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, hfilt_eq,
        card_powersetCard_blkUnion_meet_two hab hbm_lt (by omega)]
      rw [show b + 1 - a = d by omega, show b - a = d - 1 by omega,
        show d - 1 - 1 = d - 2 by omega, Nat.sub_mul, Nat.sub_mul, one_mul]
    rw [Finset.sum_congr rfl hterm_a, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
    have hcast : ((r - d + 1 : ℕ) : ℝ) = (r : ℝ) - (d : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hdr]; ring
    rw [hcast]
    ring
  rw [hsum_part, hT_eval] at hmulR
  have hden_ne : (2 * (g.factorial : ℝ) ^ m) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero g)))
  have hS_rew : (∑ d ∈ Finset.Icc 1 r,
      ((k / g : ℝ) - (d : ℝ) + 1) ^ 2 *
        (((d * g).choose l : ℝ) - 2 * ((d * g - g).choose l : ℝ) +
          ((d * g - 2 * g).choose l : ℝ))) =
      ∑ d ∈ Finset.Icc 1 r,
        ((r : ℝ) - (d : ℝ) + 1) ^ 2 *
          (((d * g).choose l : ℝ) - 2 * ((d * g - g).choose l : ℝ) +
            ((d * g - 2 * g).choose l : ℝ)) :=
    Finset.sum_congr rfl fun d _ ↦ by rw [hr_div]
  rw [hS_rew, div_mul_eq_mul_div, eq_div_iff hden_ne]
  linarith

end Papers.arxiv_2501_07269
