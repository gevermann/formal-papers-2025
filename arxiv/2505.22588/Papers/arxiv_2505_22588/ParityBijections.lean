module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, James A. Sellers,
   "Overpartitions and Kaur, Rana, and Eyyunni's mex sequences", arXiv:2505.22588,
   https://arxiv.org/abs/2505.22588. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22588.ClassicalMaps
public import Papers.arxiv_2505_22588.MexBijection

import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Parity-Dependent Bijections Between Restricted Overpartitions and `P_e^{>r}(n)` and
  `P_{o,2}^{>r}(n)`

This module formalizes the two parity-dependent bijections in Section 2 of Brian Hopkins and
James A. Sellers, *Overpartitions and Kaur, Rana, and Eyyunni's Mex Sequences* (`arXiv:2505.22588`),
their concrete examples and verification tables for `r = 2, 3`, and the resulting bijective proof
of Kaur, Rana, and Eyyunni's combinatorial interpretation (`Corollary \label{needcomb}` /
`\label{cor:kre_comb_interpretation}`).

## Main declarations

- `Papers.arxiv_2505_22588.mem_noEvenLtPartitions_cast`,
  `Papers.arxiv_2505_22588.noEvenLtPartitions_one`,
  `Papers.arxiv_2505_22588.noEvenLtPartitions_two`,
  `Papers.arxiv_2505_22588.noEvenLtCount_two`: structural characterizations of `P_e^{>r}(n)`.
- `Papers.arxiv_2505_22588.oddROverpartitionEquiv`,
  `Papers.arxiv_2505_22588.restrictedOverpartitionCount_eq_noEvenLtCount_of_odd`,
  `Papers.arxiv_2505_22588.table_r3ex`: bijection `\overline{P}_r(n) ≃ P_e^{>r}(n)` for odd
  `r` (`Proposition \ref{rodd}`) and all 11 correspondences of Table `\ref{r3ex}` (`n = 8, r = 3`).
- `Papers.arxiv_2505_22588.oddTwoColorSplitEquiv`,
  `Papers.arxiv_2505_22588.evenROverpartitionEquiv`,
  `Papers.arxiv_2505_22588.restrictedOverpartitionCount_eq_oddTwoColorCount_of_even`,
  `Papers.arxiv_2505_22588.oddTwoColorCount_two_six`,
  `Papers.arxiv_2505_22588.oddTwoColorCount_two_six_ne_noEvenLtCount`,
  `Papers.arxiv_2505_22588.table_r2ex`: bijection `\overline{P}_r(n) ≃ P_{o,2}^{>r}(n)` for
  even `r` (`Proposition \ref{reven}`), the `p_{o,2}^{>2}(6) = 8` example separating the even and
  odd parity families, and all 8 correspondences of Table `\ref{r2ex}` (`n = 6, r = 2`).
- `Papers.arxiv_2505_22588.mexPartitionCount_eq_noEvenLtCount_of_odd`,
  `Papers.arxiv_2505_22588.mexPartitionCount_eq_oddTwoColorCount_of_even`,
  `Papers.arxiv_2505_22588.kre_comb_interpretation`: bijective proof of Corollary
  `\ref{needcomb}`, identifying `p_r^{\mathrm{mex}}(n)`
  with `p_e^{>r}(n)` for odd `r` and `p_{o,2}^{>r}(n)` for even `r ≥ 1`.

## Source correspondence

Source file: `HS_KaurRanaEyyunni_0526.tex` (`arXiv:2505.22588`):
- Section 1, Example (`L127-129`): `oddTwoColorCount_two_six`,
  `oddTwoColorCount_two_six_ne_noEvenLtCount`.
- Section 1, Corollary (`\label{needcomb}` / `\label{cor:kre_comb_interpretation}`, `L133-136`)
  and Section 2 (`L331`, `L361`): `mexPartitionCount_eq_noEvenLtCount_of_odd`,
  `mexPartitionCount_eq_oddTwoColorCount_of_even`, `kre_comb_interpretation`.
- Section 2, Proposition (`\label{rodd}`, `L303-317`): `oddROverpartitionEquiv`,
  `restrictedOverpartitionCount_eq_noEvenLtCount_of_odd`, `oddROverpartitionEquiv_one_eq`.
- Section 2, Table (`\label{r3ex}`, `L321-329`): `table_r3ex`.
- Section 2, Proposition (`\label{reven}`, `L335-347`): `oddTwoColorSplitEquiv`,
  `evenROverpartitionEquiv`, `restrictedOverpartitionCount_eq_oddTwoColorCount_of_even`.
- Section 2, Table (`\label{r2ex}`, `L351-359`): `table_r2ex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_22588

open Nat.Partition

private theorem sigma_sub_prod_ext {α : Type*} {f g : α → ℕ}
    {P : ∀ a, Nat.Partition (f a) → Prop} {Q : ∀ a, Nat.Partition (g a) → Prop}
    {x y : Σ a : α, {p : Nat.Partition (f a) // P a p} × {q : Nat.Partition (g a) // Q a q}}
    (h1 : x.1 = y.1) (h2 : x.2.1.1.parts = y.2.1.1.parts)
    (h3 : x.2.2.1.parts = y.2.2.1.parts) : x = y := by
  obtain ⟨a₁, ⟨p₁, _⟩, ⟨q₁, _⟩⟩ := x
  obtain ⟨a₂, ⟨p₂, _⟩, ⟨q₂, _⟩⟩ := y
  dsimp at h1 h2 h3
  subst h1
  exact congrArg (Sigma.mk a₁)
    (Prod.ext (Subtype.ext (Nat.Partition.ext h2)) (Subtype.ext (Nat.Partition.ext h3)))

/-! ### Odd `r`: Bijection Between `P_e^{>r}(n)` and `\overline{P}_r(n)` -/

private theorem even_and_ge_iff_of_odd {r a : ℕ} (hr : Odd r) :
    (Even a ∧ r ≤ a) ↔ (r < a ∧ a % 2 = (r + 1) % 2) := by
  obtain ⟨k, rfl⟩ := hr
  rw [Nat.even_iff]
  omega

/-- Membership criterion in `noEvenLtPartitions r n` for a cast list partition. -/
theorem mem_noEvenLtPartitions_cast {r n : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, 0 < a)
    (hsum : l.sum = n) (hnoev : ∀ a ∈ l, Even a → r ≤ a) :
    Equiv.cast (congrArg Nat.Partition hsum) (partitionOfList l hl) ∈
      noEvenLtPartitions r n := by
  rw [mem_noEvenLtPartitions, TauCeti.parts_equivCast hsum, partitionOfList_parts]
  exact fun a ha ↦ hnoev a (Multiset.mem_coe.mp ha)

/-- For `r = 1`, `noEvenLtPartitions 1 n` is the set of all partitions of `n`. -/
@[simp]
theorem noEvenLtPartitions_one (n : ℕ) :
    noEvenLtPartitions 1 n = (Finset.univ : Finset (Nat.Partition n)) := by
  ext p
  simp only [mem_noEvenLtPartitions, Finset.mem_univ, iff_true]
  intro a ha _
  exact p.parts_pos ha

/-- For `r = 2`, `noEvenLtPartitions 2 n` is the set of all partitions of `n` (since every part is
positive, no even part can be strictly less than `2`). -/
@[simp]
theorem noEvenLtPartitions_two (n : ℕ) :
    noEvenLtPartitions 2 n = (Finset.univ : Finset (Nat.Partition n)) := by
  ext p
  simp only [mem_noEvenLtPartitions, Finset.mem_univ, iff_true]
  intro a ha hev
  have hpos := p.parts_pos ha
  rw [Nat.even_iff] at hev
  omega

/-- For `r = 2`, `noEvenLtCount 2 n` equals the unrestricted partition function `p(n)`. -/
theorem noEvenLtCount_two (n : ℕ) :
    noEvenLtCount 2 n = Fintype.card (Nat.Partition n) := by
  rw [noEvenLtCount_def, noEvenLtPartitions_two, Finset.card_univ]

private def noEvenLtSplitEquiv {r : ℕ} (hr : Odd r) (n : ℕ) :
    {p // p ∈ noEvenLtPartitions r n} ≃
      Σ k : Fin (n + 1),
        {o // o ∈ Nat.Partition.odds k.1} ×
          {q // q ∈ Nat.Partition.restricted (n - k.1)
            (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)} where
  toFun p :=
    let y := paritySplitEquiv n p.1
    ⟨y.1, y.2.1, ⟨y.2.2.1, by
      simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha
      have hev : Even a := by
        have hy := y.2.2.2
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hy a ha
      have ha_p : a ∈ p.1.parts := by
        have hpart : y.2.2.1.parts = p.1.parts.filter Even :=
          paritySplitEquiv_apply_snd_snd_parts n p.1
        rw [hpart] at ha
        exact (Multiset.mem_filter.mp ha).1
      exact (even_and_ge_iff_of_odd hr).mp ⟨hev, (mem_noEvenLtPartitions.mp p.2) a ha_p hev⟩⟩⟩
  invFun z :=
    let y : Σ k : Fin (n + 1),
        {o // o ∈ Nat.Partition.odds k.1} ×
          {e // e ∈ Nat.Partition.restricted (n - k.1) Even} :=
      ⟨z.1, z.2.1, ⟨z.2.2.1, by
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a ha
        have hz := z.2.2.2
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact ((even_and_ge_iff_of_odd hr).mpr (hz a ha)).1⟩⟩
    ⟨(paritySplitEquiv n).symm y, by
      rw [mem_noEvenLtPartitions, paritySplitEquiv_symm_apply_parts]
      intro a ha hev
      rcases Multiset.mem_add.mp ha with ha_o | ha_e
      · have ho := z.2.1.2
        simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
          true_and, Nat.not_even_iff_odd] at ho
        exact absurd hev (Nat.not_even_iff_odd.mpr (ho a ha_o))
      · have hz := z.2.2.2
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact (hz a ha_e).1.le⟩
  left_inv p := by
    apply Subtype.ext
    dsimp only
    let y := paritySplitEquiv n p.1
    have hmem : y.2.2.1 ∈ Nat.Partition.restricted (n - y.1.1) Even := y.2.2.2
    change (paritySplitEquiv n).symm ⟨y.1, y.2.1, ⟨y.2.2.1, hmem⟩⟩ = p.1
    have hy : (⟨y.1, y.2.1, ⟨y.2.2.1, hmem⟩⟩ :
        Σ k : Fin (n + 1),
          {o // o ∈ Nat.Partition.odds k.1} ×
            {e // e ∈ Nat.Partition.restricted (n - k.1) Even}) = y :=
      sigma_sub_prod_ext rfl rfl rfl
    rw [hy]
    exact (paritySplitEquiv n).symm_apply_apply p.1
  right_inv z := by
    obtain ⟨k, ⟨o, ho⟩, ⟨q, hq⟩⟩ := z
    dsimp only
    let y : Σ k : Fin (n + 1),
        {o // o ∈ Nat.Partition.odds k.1} ×
          {e // e ∈ Nat.Partition.restricted (n - k.1) Even} :=
      ⟨k, ⟨o, ho⟩, ⟨q, by
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact fun a ha ↦ ((even_and_ge_iff_of_odd hr).mpr (hq a ha)).1⟩⟩
    have h := (paritySplitEquiv n).apply_symm_apply y
    have h1 : ((paritySplitEquiv n) ((paritySplitEquiv n).symm y)).1 = k :=
      congrArg Sigma.fst h
    have h2 : ((paritySplitEquiv n) ((paritySplitEquiv n).symm y)).2.1.1.parts = o.parts :=
      congrArg (fun w ↦ w.2.1.1.parts) h
    have h3 : ((paritySplitEquiv n) ((paritySplitEquiv n).symm y)).2.2.1.parts = q.parts :=
      congrArg (fun w ↦ w.2.2.1.parts) h
    exact sigma_sub_prod_ext h1 h2 h3

/-- For odd `r`, explicit bijection between `noEvenLtPartitions r n` (`P_e^{>r}(n)`) and
`restrictedOverpartitions r n` (`\overline{P}_r(n)`), applying Glaisher's inverse map to odd parts
(becoming overlined distinct parts) while leaving even parts (`≥ r`, hence `> r`) non-overlined. -/
def oddROverpartitionEquiv {r : ℕ} (hr : Odd r) (n : ℕ) :
    {p // p ∈ noEvenLtPartitions r n} ≃ {x // x ∈ restrictedOverpartitions r n} :=
  ((noEvenLtSplitEquiv hr n).trans
    (Equiv.sigmaCongrRight fun k ↦
      Equiv.prodCongr (glaisherEquiv k.1).symm (Equiv.refl _))).trans
    (restrictedOverpartitionsEquiv r n).symm

@[simp]
theorem oddROverpartitionEquiv_apply_fst_parts {r : ℕ} (hr : Odd r) (n : ℕ)
    (p : {p // p ∈ noEvenLtPartitions r n}) :
    (oddROverpartitionEquiv hr n p).1.1.parts =
      ((glaisherEquiv (paritySplitEquiv n p.1).1.1).symm
        (paritySplitEquiv n p.1).2.1).1.parts +
        p.1.parts.filter Even := by
  dsimp [oddROverpartitionEquiv]
  rw [restrictedOverpartitionsEquiv_symm_apply_fst_parts]
  change ((glaisherEquiv (paritySplitEquiv n p.1).1.1).symm
      (paritySplitEquiv n p.1).2.1).1.parts +
    (paritySplitEquiv n p.1).2.2.1.parts = _
  rw [paritySplitEquiv_apply_snd_snd_parts]

@[simp]
theorem oddROverpartitionEquiv_apply_snd {r : ℕ} (hr : Odd r) (n : ℕ)
    (p : {p // p ∈ noEvenLtPartitions r n}) :
    (oddROverpartitionEquiv hr n p).1.2 =
      ((glaisherEquiv (paritySplitEquiv n p.1).1.1).symm
        (paritySplitEquiv n p.1).2.1).1.parts.toFinset := by
  dsimp [oddROverpartitionEquiv]
  rw [restrictedOverpartitionsEquiv_symm_apply_snd]
  rfl

@[simp]
theorem oddROverpartitionEquiv_symm_apply_parts {r : ℕ} (hr : Odd r) (n : ℕ)
    (x : {x // x ∈ restrictedOverpartitions r n}) :
    ((oddROverpartitionEquiv hr n).symm x).1.parts =
      (glaisherEquiv (restrictedOverpartitionsEquiv r n x).1.1
        (restrictedOverpartitionsEquiv r n x).2.1).1.parts +
        (x.1.1.parts - x.1.2.val) := by
  dsimp [oddROverpartitionEquiv, noEvenLtSplitEquiv]
  rw [paritySplitEquiv_symm_apply_parts]
  change (glaisherEquiv (restrictedOverpartitionsEquiv r n x).1.1
      (restrictedOverpartitionsEquiv r n x).2.1).1.parts +
    (restrictedOverpartitionsEquiv r n x).2.2.1.parts = _
  rw [restrictedOverpartitionsEquiv_apply_snd_snd_parts]

/-- For `r = 1`, `oddROverpartitionEquiv` coincides with `rOneOverpartitionEquiv`. -/
theorem oddROverpartitionEquiv_one_eq (n : ℕ) (p : Nat.Partition n) :
    (oddROverpartitionEquiv (by decide : Odd 1) n
      ⟨p, by rw [noEvenLtPartitions_one]; exact Finset.mem_univ p⟩).1 =
      (rOneOverpartitionEquiv n p).1 := by
  ext1
  · ext1
    rw [oddROverpartitionEquiv_apply_fst_parts, rOneOverpartitionEquiv_apply_fst_parts,
      paritySplitEquiv_apply_snd_snd_parts]
  · rw [oddROverpartitionEquiv_apply_snd, rOneOverpartitionEquiv_apply_snd]

/-- For every odd `r`, `\overline{p}_r(n) = p_e^{>r}(n)`. -/
theorem restrictedOverpartitionCount_eq_noEvenLtCount_of_odd {r : ℕ} (hr : Odd r) (n : ℕ) :
    restrictedOverpartitionCount r n = noEvenLtCount r n := by
  rw [restrictedOverpartitionCount_def, noEvenLtCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (oddROverpartitionEquiv hr n)).symm

/-! ### Table for `n = 8, r = 3` -/

private theorem oddR_eq_of_lists {p_list o_list d_list e_list : List ℕ}
    (hp : ∀ a ∈ p_list, 0 < a) (hnoev : ∀ a ∈ p_list, Even a → 3 ≤ a)
    (hd : ∀ a ∈ d_list, 0 < a) (he : ∀ a ∈ e_list, 0 < a)
    (hsum_p : p_list.sum = 8) (hsum_split : d_list.sum + e_list.sum = 8)
    (hpo : p_list.filter (fun a ↦ decide (Odd a)) = o_list)
    (hpe : p_list.filter (fun a ↦ decide (Even a)) = e_list)
    (hcnt : o_list.count 1 % 2 = d_list.count 1 ∧
      (o_list.count 1 / 2) % 2 = d_list.count 2 ∧
      o_list.count 3 % 2 = d_list.count 3 ∧
      (o_list.count 1 / 4) % 2 = d_list.count 4 ∧
      o_list.count 5 % 2 = d_list.count 5 ∧
      (o_list.count 3 / 2) % 2 = d_list.count 6 ∧
      o_list.count 7 % 2 = d_list.count 7 ∧
      (o_list.count 1 / 8) % 2 = d_list.count 8) :
    let κ : {p // p ∈ noEvenLtPartitions 3 8} :=
      ⟨Equiv.cast (congrArg Nat.Partition hsum_p) (partitionOfList p_list hp),
        mem_noEvenLtPartitions_cast hp hsum_p hnoev⟩
    (oddROverpartitionEquiv (by decide : Odd 3) 8 κ).1 =
      (⟨(d_list : Multiset ℕ) + (e_list : Multiset ℕ),
        fun ha ↦ (Multiset.mem_add.mp ha).elim
          (fun h ↦ hd _ (Multiset.mem_coe.mp h)) (fun h ↦ he _ (Multiset.mem_coe.mp h)),
        by simpa [Multiset.sum_coe] using hsum_split⟩, d_list.toFinset) := by
  dsimp only
  let κ0 : Nat.Partition 8 := Equiv.cast (congrArg Nat.Partition hsum_p) (partitionOfList p_list hp)
  have hκ : κ0.parts = (p_list : Multiset ℕ) := by
    rw [TauCeti.parts_equivCast hsum_p, partitionOfList_parts]
  have hf2 : (paritySplitEquiv 8 κ0).2.1.1.parts = (o_list : Multiset ℕ) := by
    rw [paritySplitEquiv_apply_snd_fst_parts, hκ, Multiset.filter_coe, hpo]
  have hf3 : κ0.parts.filter Even = (e_list : Multiset ℕ) := by
    rw [hκ, Multiset.filter_coe, hpe]
  let m := (paritySplitEquiv 8 κ0).1.1
  let dPart := ((glaisherEquiv m).symm (paritySplitEquiv 8 κ0).2.1).1
  have hd_cnt : ∀ {c : ℕ}, Odd c → ∀ e : ℕ,
      dPart.parts.count (2 ^ e * c) = (o_list.count c / 2 ^ e) % 2 := by
    intro c hc e
    have h0 := count_parts_glaisherEquiv_symm_two_pow_mul (paritySplitEquiv 8 κ0).2.1 hc e
    rwa [hf2, Multiset.coe_count] at h0
  have hgl : dPart.parts = (d_list : Multiset ℕ) := by
    have hq_parts : dPart.parts = (partitionOfList d_list hd).parts := by
      refine Nat.Partition.parts_eq_of_count_succ fun k ↦ ?_
      rw [partitionOfList_parts, Multiset.coe_count]
      by_cases hle : k + 1 ≤ 8
      · have hle' : k ≤ 7 := by omega
        interval_cases k
        · have h0 := hd_cnt (⟨0, rfl⟩ : Odd 1) 0
          rw [pow_zero, one_mul, Nat.div_one] at h0
          exact h0.trans hcnt.1
        · have h0 := hd_cnt (⟨0, rfl⟩ : Odd 1) 1
          rw [pow_one, mul_one] at h0
          exact h0.trans hcnt.2.1
        · have h0 := hd_cnt (⟨1, rfl⟩ : Odd 3) 0
          rw [pow_zero, one_mul, Nat.div_one] at h0
          exact h0.trans hcnt.2.2.1
        · have h0 := hd_cnt (⟨0, rfl⟩ : Odd 1) 2
          rw [show (2 : ℕ) ^ 2 * 1 = 4 by decide] at h0
          exact h0.trans hcnt.2.2.2.1
        · have h0 := hd_cnt (⟨2, rfl⟩ : Odd 5) 0
          rw [pow_zero, one_mul, Nat.div_one] at h0
          exact h0.trans hcnt.2.2.2.2.1
        · have h0 := hd_cnt (⟨1, rfl⟩ : Odd 3) 1
          rw [show (2 : ℕ) ^ 1 * 3 = 6 by decide, pow_one] at h0
          exact h0.trans hcnt.2.2.2.2.2.1
        · have h0 := hd_cnt (⟨3, rfl⟩ : Odd 7) 0
          rw [pow_zero, one_mul, Nat.div_one] at h0
          exact h0.trans hcnt.2.2.2.2.2.2.1
        · have h0 := hd_cnt (⟨0, rfl⟩ : Odd 1) 3
          rw [show (2 : ℕ) ^ 3 * 1 = 8 by decide] at h0
          exact h0.trans hcnt.2.2.2.2.2.2.2
      · have hnot1 : k + 1 ∉ dPart.parts := fun hmem ↦ by
          have := dPart.le_of_mem_parts hmem
          omega
        have hnot2 : k + 1 ∉ d_list := fun hmem ↦ by
          have := List.le_sum_of_mem hmem
          omega
        rw [Multiset.count_eq_zero.mpr hnot1, List.count_eq_zero.mpr hnot2]
    simpa [partitionOfList_parts] using hq_parts
  ext1
  · ext1
    rw [oddROverpartitionEquiv_apply_fst_parts]
    change dPart.parts + κ0.parts.filter Even = (d_list : Multiset ℕ) + e_list
    rw [hgl, hf3]
  · rw [oddROverpartitionEquiv_apply_snd]
    change dPart.parts.toFinset = d_list.toFinset
    rw [hgl]
    simp

private theorem oddR_pair_check {p_list o_list d_list e_list : List ℕ}
    (hp : ∀ a ∈ p_list, 0 < a) (hnoev : ∀ a ∈ p_list, Even a → 3 ≤ a)
    (hd : ∀ a ∈ d_list, 0 < a) (he : ∀ a ∈ e_list, 0 < a)
    (hsum_p : p_list.sum = 8) (hsum_split : d_list.sum + e_list.sum = 8)
    (hpo : p_list.filter (fun a ↦ decide (Odd a)) = o_list)
    (hpe : p_list.filter (fun a ↦ decide (Even a)) = e_list)
    (hcnt : o_list.count 1 % 2 = d_list.count 1 ∧
      (o_list.count 1 / 2) % 2 = d_list.count 2 ∧
      o_list.count 3 % 2 = d_list.count 3 ∧
      (o_list.count 1 / 4) % 2 = d_list.count 4 ∧
      o_list.count 5 % 2 = d_list.count 5 ∧
      (o_list.count 3 / 2) % 2 = d_list.count 6 ∧
      o_list.count 7 % 2 = d_list.count 7 ∧
      (o_list.count 1 / 8) % 2 = d_list.count 8) :
    let κ : {p // p ∈ noEvenLtPartitions 3 8} :=
      ⟨Equiv.cast (congrArg Nat.Partition hsum_p) (partitionOfList p_list hp),
        mem_noEvenLtPartitions_cast hp hsum_p hnoev⟩
    (oddROverpartitionEquiv (by decide : Odd 3) 8 κ).1.1.parts = (d_list : Multiset ℕ) + e_list ∧
      (oddROverpartitionEquiv (by decide : Odd 3) 8 κ).1.2 = d_list.toFinset := by
  have h := oddR_eq_of_lists hp hnoev hd he hsum_p hsum_split hpo hpe hcnt
  exact ⟨congrArg (fun x ↦ x.1.parts) h, congrArg Prod.snd h⟩

/-- Verifies all 11 correspondences between `P_e^{>3}(8)` and `\overline{P}_3(8)` under
`oddROverpartitionEquiv`. -/
theorem table_r3ex :
    let overEq (p_list d_list e_list : List ℕ) (hp : ∀ a ∈ p_list, 0 < a)
        (hnoev : ∀ a ∈ p_list, Even a → 3 ≤ a) (hsum : p_list.sum = 8) : Prop :=
      let κ : {p // p ∈ noEvenLtPartitions 3 8} :=
        ⟨Equiv.cast (congrArg Nat.Partition hsum) (partitionOfList p_list hp),
          mem_noEvenLtPartitions_cast hp hsum hnoev⟩
      (oddROverpartitionEquiv (by decide : Odd 3) 8 κ).1.1.parts =
          (d_list : Multiset ℕ) + e_list ∧
        (oddROverpartitionEquiv (by decide : Odd 3) 8 κ).1.2 = d_list.toFinset
    overEq [8] [] [8] (by decide) (by decide) rfl ∧
      overEq [7, 1] [7, 1] [] (by decide) (by decide) rfl ∧
      overEq [6, 1, 1] [2] [6] (by decide) (by decide) rfl ∧
      overEq [5, 3] [5, 3] [] (by decide) (by decide) rfl ∧
      overEq [5, 1, 1, 1] [5, 2, 1] [] (by decide) (by decide) rfl ∧
      overEq [4, 4] [] [4, 4] (by decide) (by decide) rfl ∧
      overEq [4, 3, 1] [3, 1] [4] (by decide) (by decide) rfl ∧
      overEq [4, 1, 1, 1, 1] [4] [4] (by decide) (by decide) rfl ∧
      overEq [3, 3, 1, 1] [6, 2] [] (by decide) (by decide) rfl ∧
      overEq [3, 1, 1, 1, 1, 1] [4, 3, 1] [] (by decide) (by decide) rfl ∧
      overEq [1, 1, 1, 1, 1, 1, 1, 1] [8] [] (by decide) (by decide) rfl := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact oddR_pair_check (o_list := []) (by decide) (by decide) (by decide) (by decide) rfl rfl
      rfl rfl (by decide)
  · exact oddR_pair_check (o_list := [7, 1]) (by decide) (by decide) (by decide) (by decide) rfl
      rfl rfl rfl (by decide)
  · exact oddR_pair_check (o_list := [1, 1]) (by decide) (by decide) (by decide) (by decide) rfl
      rfl rfl rfl (by decide)
  · exact oddR_pair_check (o_list := [5, 3]) (by decide) (by decide) (by decide) (by decide) rfl
      rfl rfl rfl (by decide)
  · exact oddR_pair_check (o_list := [5, 1, 1, 1]) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl (by decide)
  · exact oddR_pair_check (o_list := []) (by decide) (by decide) (by decide) (by decide) rfl rfl
      rfl rfl (by decide)
  · exact oddR_pair_check (o_list := [3, 1]) (by decide) (by decide) (by decide) (by decide) rfl
      rfl rfl rfl (by decide)
  · exact oddR_pair_check (o_list := [1, 1, 1, 1]) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl (by decide)
  · exact oddR_pair_check (o_list := [3, 3, 1, 1]) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl (by decide)
  · exact oddR_pair_check (o_list := [3, 1, 1, 1, 1, 1]) (by decide) (by decide) (by decide)
      (by decide) rfl rfl rfl rfl (by decide)
  · exact oddR_pair_check (o_list := [1, 1, 1, 1, 1, 1, 1, 1]) (by decide) (by decide) (by decide)
      (by decide) rfl rfl rfl rfl (by decide)

/-! ### Even `r`: Bijection Between `P_{o,2}^{>r}(n)` and `\overline{P}_r(n)` -/

private theorem oddTwoColor_mem_parts_prop {r n : ℕ} {ν : OddTwoColorPartition r n}
    {p : ℕ × ℕ} (hp : p ∈ ν.parts) :
    Odd p.1 ∧ p.2 < 2 ∧ (p.2 = 1 → r < p.1) := by
  have hc := ν.parts_color hp
  by_cases ho : Odd p.1
  · by_cases hgt : r < p.1
    · rw [oddTwoColorWeight_of_odd_gt ho hgt] at hc
      exact ⟨ho, hc, fun _ ↦ hgt⟩
    · rw [oddTwoColorWeight_of_odd_le ho (Nat.not_lt.mp hgt)] at hc
      exact ⟨ho, by omega, fun h1 ↦ by omega⟩
  · have hev : Even p.1 := Nat.not_odd_iff_even.mp ho
    rw [oddTwoColorWeight_of_even hev] at hc
    omega

private theorem odd_and_gt_iff_of_even {r a : ℕ} (hr : Even r) :
    (Odd a ∧ r < a) ↔ (r < a ∧ a % 2 = (r + 1) % 2) := by
  obtain ⟨k, rfl⟩ := hr
  rw [Nat.odd_iff]
  omega

private theorem filter_snd_add_eq {r n : ℕ} (ν : OddTwoColorPartition r n) :
    ν.parts.filter (fun p ↦ p.2 = 0) + ν.parts.filter (fun p ↦ p.2 = 1) = ν.parts := by
  have h := Multiset.filter_add_not (fun p : ℕ × ℕ ↦ p.2 = 0) ν.parts
  have hcongr : ν.parts.filter (fun p : ℕ × ℕ ↦ ¬ p.2 = 0) = ν.parts.filter (fun p ↦ p.2 = 1) :=
    Multiset.filter_congr fun p hp ↦ by
      have hlt := (oddTwoColor_mem_parts_prop hp).2.1
      omega
  rwa [hcongr] at h

private theorem map_fst_filter_snd_cancel {s : Multiset (ℕ × ℕ)} (c : ℕ) :
    ((s.filter (fun p ↦ p.2 = c)).map Prod.fst).map (fun a ↦ (a, c)) =
      s.filter (fun p ↦ p.2 = c) := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id (s.filter (fun p ↦ p.2 = c))]
  refine Multiset.map_congr rfl fun p hp ↦ ?_
  have hpc : p.2 = c := (Multiset.mem_filter.mp hp).2
  ext <;> simp [hpc]

private theorem map_fst_map_pair (s : Multiset ℕ) (c : ℕ) :
    (s.map (fun a ↦ (a, c))).map Prod.fst = s := by
  rw [Multiset.map_map]
  exact Multiset.map_id' s

/-- Canonical splitting of a two-colored odd-part partition `ν : OddTwoColorPartition r n`
(for even `r`) into color-`0` odd parts `π` (summing to `k ≤ n`) and color-`1` odd parts `ρ`
(summing to `n - k` and satisfying `r < a` and `a % 2 = (r + 1) % 2`). -/
def oddTwoColorSplitEquiv {r : ℕ} (hr : Even r) (n : ℕ) :
    OddTwoColorPartition r n ≃
      Σ k : Fin (n + 1),
        {o // o ∈ Nat.Partition.odds k.1} ×
          {q // q ∈ Nat.Partition.restricted (n - k.1)
            (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)} where
  toFun ν :=
    let p0 := (ν.parts.filter (fun p ↦ p.2 = 0)).map Prod.fst
    let p1 := (ν.parts.filter (fun p ↦ p.2 = 1)).map Prod.fst
    have hsplit : p0 + p1 = ν.parts.map Prod.fst := by
      rw [← Multiset.map_add, filter_snd_add_eq ν]
    have hsum : p0.sum + p1.sum = n := by
      rw [← Multiset.sum_add, hsplit, ν.parts_sum]
    let k : Fin (n + 1) := ⟨p0.sum, Nat.lt_succ_of_le (by omega)⟩
    let o : Nat.Partition k.1 :=
      ⟨p0, fun {a} ha ↦ by
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
          exact ν.parts_pos (Multiset.mem_of_mem_filter hp),
        rfl⟩
    let q : Nat.Partition (n - k.1) :=
      ⟨p1, fun {a} ha ↦ by
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
          exact ν.parts_pos (Multiset.mem_of_mem_filter hp),
        by change p1.sum = n - p0.sum; omega⟩
    ⟨k, ⟨o, by
        simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
          true_and, Nat.not_even_iff_odd]
        intro a ha
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
        exact (oddTwoColor_mem_parts_prop (Multiset.mem_of_mem_filter hp)).1⟩,
      ⟨q, by
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a ha
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
        have hmem := Multiset.mem_of_mem_filter hp
        have hpc := (Multiset.mem_filter.mp hp).2
        have hprop := oddTwoColor_mem_parts_prop hmem
        exact (odd_and_gt_iff_of_even hr).mp ⟨hprop.1, hprop.2.2 hpc⟩⟩⟩
  invFun y :=
    { parts := y.2.1.1.parts.map (fun a ↦ (a, 0)) + y.2.2.1.parts.map (fun a ↦ (a, 1))
      parts_pos := fun {p} hp ↦ by
        rcases Multiset.mem_add.mp hp with hp0 | hp1
        · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp0
          exact y.2.1.1.parts_pos ha
        · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp1
          exact y.2.2.1.parts_pos ha
      parts_color := fun {p} hp ↦ by
        rcases Multiset.mem_add.mp hp with hp0 | hp1
        · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp0
          have ho : Odd a := by
            have hy := y.2.1.2
            simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
              Finset.mem_univ, true_and, Nat.not_even_iff_odd] at hy
            exact hy a ha
          by_cases hgt : r < a
          · rw [oddTwoColorWeight_of_odd_gt ho hgt]; dsimp; omega
          · rw [oddTwoColorWeight_of_odd_le ho (Nat.not_lt.mp hgt)]; dsimp; omega
        · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp1
          have hq : r < a ∧ a % 2 = (r + 1) % 2 := by
            have hy := y.2.2.2
            simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            exact hy a ha
          have ho : Odd a := ((odd_and_gt_iff_of_even hr).mpr hq).1
          rw [oddTwoColorWeight_of_odd_gt ho hq.1]; dsimp; omega
      parts_sum := by
        rw [Multiset.map_add, Multiset.sum_add, map_fst_map_pair, map_fst_map_pair,
          y.2.1.1.parts_sum, y.2.2.1.parts_sum]
        have hk : y.1.1 ≤ n := Nat.lt_succ_iff.mp y.1.2
        omega }
  left_inv ν := by
    ext1
    dsimp only
    rw [map_fst_filter_snd_cancel 0, map_fst_filter_snd_cancel 1, filter_snd_add_eq ν]
  right_inv y := by
    obtain ⟨k, ⟨o, ho⟩, ⟨q, hq⟩⟩ := y
    have hf0 :
        ((o.parts.map (fun a ↦ (a, 0)) + q.parts.map (fun a ↦ (a, 1))).filter
          (fun p : ℕ × ℕ ↦ p.2 = 0)).map Prod.fst = o.parts := by
      have hfil0 : (o.parts.map (fun a ↦ (a, 0))).filter (fun p : ℕ × ℕ ↦ p.2 = 0) =
          o.parts.map (fun a ↦ (a, 0)) :=
        Multiset.filter_eq_self.mpr fun (p : ℕ × ℕ) hp ↦ by
          obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp; rfl
      have hfil1 : (q.parts.map (fun a ↦ (a, 1))).filter (fun p : ℕ × ℕ ↦ p.2 = 0) = 0 :=
        Multiset.filter_eq_nil.mpr fun (p : ℕ × ℕ) hp ↦ by
          obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp; simp
      rw [Multiset.filter_add, hfil0, hfil1, add_zero, map_fst_map_pair]
    have hf1 :
        ((o.parts.map (fun a ↦ (a, 0)) + q.parts.map (fun a ↦ (a, 1))).filter
          (fun p : ℕ × ℕ ↦ p.2 = 1)).map Prod.fst = q.parts := by
      have hfil0 : (o.parts.map (fun a ↦ (a, 0))).filter (fun p : ℕ × ℕ ↦ p.2 = 1) = 0 :=
        Multiset.filter_eq_nil.mpr fun (p : ℕ × ℕ) hp ↦ by
          obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp; simp
      have hfil1 : (q.parts.map (fun a ↦ (a, 1))).filter (fun p : ℕ × ℕ ↦ p.2 = 1) =
          q.parts.map (fun a ↦ (a, 1)) :=
        Multiset.filter_eq_self.mpr fun (p : ℕ × ℕ) hp ↦ by
          obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp; rfl
      rw [Multiset.filter_add, hfil0, hfil1, zero_add, map_fst_map_pair]
    refine sigma_sub_prod_ext (Fin.ext ?_) hf0 hf1
    dsimp only
    rw [hf0, o.parts_sum]

@[simp]
theorem oddTwoColorSplitEquiv_apply_fst_val {r : ℕ} (hr : Even r) (n : ℕ)
    (ν : OddTwoColorPartition r n) :
    (oddTwoColorSplitEquiv hr n ν).1.1 =
      ((ν.parts.filter (fun p ↦ p.2 = 0)).map Prod.fst).sum := by
  dsimp [oddTwoColorSplitEquiv]

@[simp]
theorem oddTwoColorSplitEquiv_apply_snd_fst_parts {r : ℕ} (hr : Even r) (n : ℕ)
    (ν : OddTwoColorPartition r n) :
    (oddTwoColorSplitEquiv hr n ν).2.1.1.parts =
      (ν.parts.filter (fun p ↦ p.2 = 0)).map Prod.fst := by
  dsimp [oddTwoColorSplitEquiv]

@[simp]
theorem oddTwoColorSplitEquiv_apply_snd_snd_parts {r : ℕ} (hr : Even r) (n : ℕ)
    (ν : OddTwoColorPartition r n) :
    (oddTwoColorSplitEquiv hr n ν).2.2.1.parts =
      (ν.parts.filter (fun p ↦ p.2 = 1)).map Prod.fst := by
  dsimp [oddTwoColorSplitEquiv]

@[simp]
theorem oddTwoColorSplitEquiv_symm_apply_parts {r : ℕ} (hr : Even r) (n : ℕ)
    (y : Σ k : Fin (n + 1),
      {o // o ∈ Nat.Partition.odds k.1} ×
        {q // q ∈ Nat.Partition.restricted (n - k.1)
          (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)}) :
    ((oddTwoColorSplitEquiv hr n).symm y).parts =
      y.2.1.1.parts.map (fun a ↦ (a, 0)) + y.2.2.1.parts.map (fun a ↦ (a, 1)) := by
  dsimp [oddTwoColorSplitEquiv]

/-- For even `r`, explicit bijection between two-colored odd-part partitions
`OddTwoColorPartition r n` (`P_{o,2}^{>r}(n)`) and restricted overpartitions
`restrictedOverpartitions r n` (`\overline{P}_r(n)`), applying Glaisher's inverse map to
color-`0` odd parts (becoming overlined distinct parts) while leaving color-`1` odd parts
(necessarily `> r`) non-overlined. -/
def evenROverpartitionEquiv {r : ℕ} (hr : Even r) (n : ℕ) :
    OddTwoColorPartition r n ≃ {x // x ∈ restrictedOverpartitions r n} :=
  ((oddTwoColorSplitEquiv hr n).trans
    (Equiv.sigmaCongrRight fun k ↦
      Equiv.prodCongr (glaisherEquiv k.1).symm (Equiv.refl _))).trans
    (restrictedOverpartitionsEquiv r n).symm

@[simp]
theorem evenROverpartitionEquiv_apply_fst_parts {r : ℕ} (hr : Even r) (n : ℕ)
    (ν : OddTwoColorPartition r n) :
    (evenROverpartitionEquiv hr n ν).1.1.parts =
      ((glaisherEquiv (oddTwoColorSplitEquiv hr n ν).1.1).symm
        (oddTwoColorSplitEquiv hr n ν).2.1).1.parts +
        (ν.parts.filter (fun p ↦ p.2 = 1)).map Prod.fst := by
  dsimp [evenROverpartitionEquiv]
  rw [restrictedOverpartitionsEquiv_symm_apply_fst_parts]
  change ((glaisherEquiv (oddTwoColorSplitEquiv hr n ν).1.1).symm
      (oddTwoColorSplitEquiv hr n ν).2.1).1.parts +
    (oddTwoColorSplitEquiv hr n ν).2.2.1.parts = _
  rw [oddTwoColorSplitEquiv_apply_snd_snd_parts]

@[simp]
theorem evenROverpartitionEquiv_apply_snd {r : ℕ} (hr : Even r) (n : ℕ)
    (ν : OddTwoColorPartition r n) :
    (evenROverpartitionEquiv hr n ν).1.2 =
      ((glaisherEquiv (oddTwoColorSplitEquiv hr n ν).1.1).symm
        (oddTwoColorSplitEquiv hr n ν).2.1).1.parts.toFinset := by
  dsimp [evenROverpartitionEquiv]
  rw [restrictedOverpartitionsEquiv_symm_apply_snd]
  rfl

@[simp]
theorem evenROverpartitionEquiv_symm_apply_parts {r : ℕ} (hr : Even r) (n : ℕ)
    (x : {x // x ∈ restrictedOverpartitions r n}) :
    ((evenROverpartitionEquiv hr n).symm x).parts =
      (glaisherEquiv (restrictedOverpartitionsEquiv r n x).1.1
        (restrictedOverpartitionsEquiv r n x).2.1).1.parts.map (fun a ↦ (a, 0)) +
        (x.1.1.parts - x.1.2.val).map (fun a ↦ (a, 1)) := by
  dsimp [evenROverpartitionEquiv]
  rw [oddTwoColorSplitEquiv_symm_apply_parts]
  change (glaisherEquiv (restrictedOverpartitionsEquiv r n x).1.1
      (restrictedOverpartitionsEquiv r n x).2.1).1.parts.map (fun a ↦ (a, 0)) +
    (restrictedOverpartitionsEquiv r n x).2.2.1.parts.map (fun a ↦ (a, 1)) = _
  rw [restrictedOverpartitionsEquiv_apply_snd_snd_parts]

/-- For every even `r`, `\overline{p}_r(n) = p_{o,2}^{>r}(n)`. -/
theorem restrictedOverpartitionCount_eq_oddTwoColorCount_of_even {r : ℕ} (hr : Even r) (n : ℕ) :
    restrictedOverpartitionCount r n = oddTwoColorCount r n := by
  rw [restrictedOverpartitionCount_def, oddTwoColorCount_def, ← Fintype.card_coe]
  exact (Fintype.card_congr (evenROverpartitionEquiv hr n)).symm

/-! ### Examples and Table for `n = 6, r = 2` -/

/-- Helper constructor building an `OddTwoColorPartition r (l.map Prod.fst).sum` from a list of
`(size, color)` pairs. -/
def oddTwoColorPartitionOfList (r : ℕ) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, 0 < p.1 ∧ p.2 < oddTwoColorWeight r p.1) :
    OddTwoColorPartition r (l.map Prod.fst).sum where
  parts := l
  parts_pos hp := (hl _ (Multiset.mem_coe.mp hp)).1
  parts_color hp := (hl _ (Multiset.mem_coe.mp hp)).2
  parts_sum := by rw [Multiset.map_coe, Multiset.sum_coe]

@[simp]
theorem oddTwoColorPartitionOfList_parts (r : ℕ) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, 0 < p.1 ∧ p.2 < oddTwoColorWeight r p.1) :
    (oddTwoColorPartitionOfList r l hl).parts = (l : Multiset (ℕ × ℕ)) := by
  dsimp [oddTwoColorPartitionOfList]

private theorem oddTwoColor_two_six_mem {p : ℕ × ℕ} {ν : OddTwoColorPartition 2 6}
    (hp : p ∈ ν.parts) :
    p ∈ ({(5, 0), (5, 1), (3, 0), (3, 1), (1, 0)} : Finset (ℕ × ℕ)) := by
  rcases p with ⟨m, c⟩
  have hmpos : 0 < m := ν.parts_pos hp
  have hmle : m ≤ 6 := ν.le_of_mem_parts hp
  have hprop := oddTwoColor_mem_parts_prop hp
  interval_cases m
  · have hlt := ν.parts_color hp
    rw [oddTwoColorWeight_of_odd_le (⟨0, rfl⟩ : Odd 1) (by decide)] at hlt
    have : c = 0 := by omega
    subst this; simp
  · exfalso; exact (Nat.not_even_iff_odd.mpr hprop.1) (⟨1, rfl⟩ : Even 2)
  · rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> simp
  · exfalso; exact (Nat.not_even_iff_odd.mpr hprop.1) (⟨2, rfl⟩ : Even 4)
  · rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> simp
  · exfalso; exact (Nat.not_even_iff_odd.mpr hprop.1) (⟨3, rfl⟩ : Even 6)

private theorem multiset_eq_sum_replicate_of_subset {α : Type*} [DecidableEq α]
    (s : Multiset α) (F : Finset α) (hs : ∀ x ∈ s, x ∈ F) :
    s = ∑ x ∈ F, Multiset.replicate (s.count x) x := by
  ext a
  rw [Multiset.count_sum']
  by_cases ha : a ∈ F
  · rw [Finset.sum_eq_single a (fun x _ hne ↦ by simp [Multiset.count_replicate, hne])
      (fun h ↦ absurd ha h), Multiset.count_replicate_self]
  · have h0 : s.count a = 0 := Multiset.count_eq_zero.mpr fun hmem ↦ ha (hs a hmem)
    rw [h0, eq_comm]
    exact Finset.sum_eq_zero fun x hx ↦ by
      simp [Multiset.count_replicate, show x ≠ a from fun heq ↦ ha (heq ▸ hx)]

private theorem oddTwoColorTwoSix_parts_cases (ν : OddTwoColorPartition 2 6) :
    ν.parts = ([(5, 0), (1, 0)] : List (ℕ × ℕ)) ∨
    ν.parts = ([(5, 1), (1, 0)] : List (ℕ × ℕ)) ∨
    ν.parts = ([(3, 0), (3, 0)] : List (ℕ × ℕ)) ∨
    ν.parts = ([(3, 0), (3, 1)] : List (ℕ × ℕ)) ∨
    ν.parts = ([(3, 1), (3, 1)] : List (ℕ × ℕ)) ∨
    ν.parts = ([(3, 0), (1, 0), (1, 0), (1, 0)] : List (ℕ × ℕ)) ∨
    ν.parts = ([(3, 1), (1, 0), (1, 0), (1, 0)] : List (ℕ × ℕ)) ∨
    ν.parts = ([(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)] : List (ℕ × ℕ)) := by
  let F : Finset (ℕ × ℕ) := {(5, 0), (5, 1), (3, 0), (3, 1), (1, 0)}
  have hrecon : ν.parts = ∑ x ∈ F, Multiset.replicate (ν.parts.count x) x :=
    multiset_eq_sum_replicate_of_subset ν.parts F (fun _ hx ↦ oddTwoColor_two_six_mem hx)
  have hFsum_raw :
      ν.parts = Multiset.replicate (ν.parts.count (5, 0)) (5, 0) +
        Multiset.replicate (ν.parts.count (5, 1)) (5, 1) +
        Multiset.replicate (ν.parts.count (3, 0)) (3, 0) +
        Multiset.replicate (ν.parts.count (3, 1)) (3, 1) +
        Multiset.replicate (ν.parts.count (1, 0)) (1, 0) := by
    conv_lhs => rw [hrecon]
    dsimp [F]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ac_rfl
  have hsum_map :
      6 = 5 * ν.parts.count (5, 0) + 5 * ν.parts.count (5, 1) +
        3 * ν.parts.count (3, 0) + 3 * ν.parts.count (3, 1) + ν.parts.count (1, 0) := by
    have h1 : (ν.parts.map Prod.fst).sum = 6 := ν.parts_sum
    conv_lhs at h1 => rw [hFsum_raw]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      smul_eq_mul] at h1
    omega
  set a50 := ν.parts.count (5, 0)
  set a51 := ν.parts.count (5, 1)
  set a30 := ν.parts.count (3, 0)
  set a31 := ν.parts.count (3, 1)
  set a10 := ν.parts.count (1, 0)
  have ha50 : a50 ≤ 1 := by omega
  have ha51 : a51 ≤ 1 := by omega
  have ha30 : a30 ≤ 2 := by omega
  have ha31 : a31 ≤ 2 := by omega
  have hFsum :
      ν.parts = Multiset.replicate a50 (5, 0) + Multiset.replicate a51 (5, 1) +
        Multiset.replicate a30 (3, 0) + Multiset.replicate a31 (3, 1) +
        Multiset.replicate a10 (1, 0) :=
    hFsum_raw
  interval_cases a50
  · interval_cases a51
    · interval_cases a30
      · interval_cases a31
        · have ha10 : a10 = 6 := by omega
          rw [ha10] at hFsum
          simp only [Multiset.replicate_zero, zero_add, add_zero] at hFsum
          right; right; right; right; right; right; right
          rw [hFsum]; decide
        · have ha10 : a10 = 3 := by omega
          rw [ha10] at hFsum
          simp only [Multiset.replicate_zero, zero_add] at hFsum
          right; right; right; right; right; right; left
          rw [hFsum]; decide
        · have ha10 : a10 = 0 := by omega
          rw [ha10] at hFsum
          simp only [Multiset.replicate_zero, zero_add, add_zero] at hFsum
          right; right; right; right; left
          rw [hFsum]; decide
      · interval_cases a31
        · have ha10 : a10 = 3 := by omega
          rw [ha10] at hFsum
          simp only [Multiset.replicate_zero, zero_add, add_zero] at hFsum
          right; right; right; right; right; left
          rw [hFsum]; decide
        · have ha10 : a10 = 0 := by omega
          rw [ha10] at hFsum
          simp only [Multiset.replicate_zero, zero_add, add_zero] at hFsum
          right; right; right; left
          rw [hFsum]; decide
        · omega
      · have ha31_0 : a31 = 0 := by omega
        have ha10_0 : a10 = 0 := by omega
        rw [ha31_0, ha10_0] at hFsum
        simp only [Multiset.replicate_zero, zero_add, add_zero] at hFsum
        right; right; left
        rw [hFsum]; decide
    · have ha30_0 : a30 = 0 := by omega
      have ha31_0 : a31 = 0 := by omega
      have ha10_1 : a10 = 1 := by omega
      rw [ha30_0, ha31_0, ha10_1] at hFsum
      simp only [Multiset.replicate_zero, zero_add, add_zero] at hFsum
      right; left
      rw [hFsum]; decide
  · have ha51_0 : a51 = 0 := by omega
    have ha30_0 : a30 = 0 := by omega
    have ha31_0 : a31 = 0 := by omega
    have ha10_1 : a10 = 1 := by omega
    rw [ha51_0, ha30_0, ha31_0, ha10_1] at hFsum
    simp only [Multiset.replicate_zero, add_zero] at hFsum
    left
    rw [hFsum]; decide

private def mkTwoSix (l : List (ℕ × ℕ)) (hsum : (l.map Prod.fst).sum = 6)
    (hl : ∀ p ∈ l, 0 < p.1 ∧ p.2 < oddTwoColorWeight 2 p.1) : OddTwoColorPartition 2 6 where
  parts := l
  parts_pos hp := (hl _ (Multiset.mem_coe.mp hp)).1
  parts_color hp := (hl _ (Multiset.mem_coe.mp hp)).2
  parts_sum := by rw [Multiset.map_coe, Multiset.sum_coe, hsum]

private theorem mkTwoSix_parts (l : List (ℕ × ℕ)) (hsum : (l.map Prod.fst).sum = 6)
    (hl : ∀ p ∈ l, 0 < p.1 ∧ p.2 < oddTwoColorWeight 2 p.1) :
    (mkTwoSix l hsum hl).parts = (l : Multiset (ℕ × ℕ)) := rfl

private def twoSixList : Fin 8 → List (ℕ × ℕ)
  | 0 => [(5, 0), (1, 0)]
  | 1 => [(5, 1), (1, 0)]
  | 2 => [(3, 0), (3, 0)]
  | 3 => [(3, 0), (3, 1)]
  | 4 => [(3, 1), (3, 1)]
  | 5 => [(3, 0), (1, 0), (1, 0), (1, 0)]
  | 6 => [(3, 1), (1, 0), (1, 0), (1, 0)]
  | 7 => [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]

private theorem twoSixList_sum (i : Fin 8) : ((twoSixList i).map Prod.fst).sum = 6 := by
  fin_cases i <;> rfl

private theorem twoSixList_valid (i : Fin 8) :
    ∀ p ∈ twoSixList i, 0 < p.1 ∧ p.2 < oddTwoColorWeight 2 p.1 := by
  fin_cases i <;> decide

private theorem twoSixList_inv_eq (i : Fin 8) :
    (if (twoSixList i : Multiset (ℕ × ℕ)).count (5, 0) = 1 then (0 : Fin 8)
    else if (twoSixList i : Multiset (ℕ × ℕ)).count (5, 1) = 1 then 1
    else if (twoSixList i : Multiset (ℕ × ℕ)).count (3, 0) = 2 then 2
    else if (twoSixList i : Multiset (ℕ × ℕ)).count (3, 0) = 1 ∧
        (twoSixList i : Multiset (ℕ × ℕ)).count (3, 1) = 1 then 3
    else if (twoSixList i : Multiset (ℕ × ℕ)).count (3, 1) = 2 then 4
    else if (twoSixList i : Multiset (ℕ × ℕ)).count (3, 0) = 1 then 5
    else if (twoSixList i : Multiset (ℕ × ℕ)).count (3, 1) = 1 then 6
    else 7) = i := by
  simp only [Multiset.coe_count]
  fin_cases i <;> decide

private def oddTwoColorTwoSixEquiv : Fin 8 ≃ OddTwoColorPartition 2 6 where
  toFun i := mkTwoSix (twoSixList i) (twoSixList_sum i) (twoSixList_valid i)
  invFun ν :=
    if ν.parts.count (5, 0) = 1 then 0
    else if ν.parts.count (5, 1) = 1 then 1
    else if ν.parts.count (3, 0) = 2 then 2
    else if ν.parts.count (3, 0) = 1 ∧ ν.parts.count (3, 1) = 1 then 3
    else if ν.parts.count (3, 1) = 2 then 4
    else if ν.parts.count (3, 0) = 1 then 5
    else if ν.parts.count (3, 1) = 1 then 6
    else 7
  left_inv i := by
    dsimp only
    rw [mkTwoSix_parts]
    exact twoSixList_inv_eq i
  right_inv ν := by
    rcases oddTwoColorTwoSix_parts_cases ν with
      h | h | h | h | h | h | h | h
    · change ν.parts = (twoSixList 0 : Multiset (ℕ × ℕ)) at h
      ext1; dsimp only; rw [mkTwoSix_parts, h, twoSixList_inv_eq]
    · change ν.parts = (twoSixList 1 : Multiset (ℕ × ℕ)) at h
      ext1; dsimp only; rw [mkTwoSix_parts, h, twoSixList_inv_eq]
    · change ν.parts = (twoSixList 2 : Multiset (ℕ × ℕ)) at h
      ext1; dsimp only; rw [mkTwoSix_parts, h, twoSixList_inv_eq]
    · change ν.parts = (twoSixList 3 : Multiset (ℕ × ℕ)) at h
      ext1; dsimp only; rw [mkTwoSix_parts, h, twoSixList_inv_eq]
    · change ν.parts = (twoSixList 4 : Multiset (ℕ × ℕ)) at h
      ext1; dsimp only; rw [mkTwoSix_parts, h, twoSixList_inv_eq]
    · change ν.parts = (twoSixList 5 : Multiset (ℕ × ℕ)) at h
      ext1; dsimp only; rw [mkTwoSix_parts, h, twoSixList_inv_eq]
    · change ν.parts = (twoSixList 6 : Multiset (ℕ × ℕ)) at h
      ext1; dsimp only; rw [mkTwoSix_parts, h, twoSixList_inv_eq]
    · change ν.parts = (twoSixList 7 : Multiset (ℕ × ℕ)) at h
      ext1; dsimp only; rw [mkTwoSix_parts, h, twoSixList_inv_eq]

/-- Explicit count `p_{o,2}^{>2}(6) = 8`. -/
theorem oddTwoColorCount_two_six : oddTwoColorCount 2 6 = 8 := by
  rw [oddTwoColorCount_def, ← Fintype.card_congr oddTwoColorTwoSixEquiv, Fintype.card_fin]

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem image_sort_parts_six :
    (Finset.univ : Finset (Nat.Partition 6)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[6], [5, 1], [4, 2], [4, 1, 1], [3, 3], [3, 2, 1], [3, 1, 1, 1],
        [2, 2, 2], [2, 2, 1, 1], [2, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨μ, rfl⟩
    have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
    have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ μ.parts_pos (by simpa using hx)
    have hsum : (μ.parts.sort (· ≥ ·)).sum = 6 := Nat.Partition.sum_sort_parts μ
    generalize μ.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
    rcases l with _ | ⟨a, l₁⟩
    · simp at hsum
    · have ha0 : 0 < a := hp a (by simp)
      have hale : a ≤ 6 := by simp only [List.sum_cons] at hsum; omega
      have hl₁_pos : ∀ x ∈ l₁, 0 < x := fun x hx ↦ hp x (by simp [hx])
      have hl₁_le : ∀ x ∈ l₁, x ≤ a := (List.pairwise_cons.mp hs).1
      have hl₁_pw : l₁.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hs).2
      have hl₁_sum : l₁.sum = 6 - a := by simp only [List.sum_cons] at hsum; omega
      interval_cases a
      · have h5 : l₁.sum = 5 := hl₁_sum
        let q : Nat.Partition 5 :=
          Equiv.cast (congrArg Nat.Partition h5) (partitionOfList l₁ hl₁_pos)
        have hq : q.parts.sort (· ≥ ·) = l₁ := by
          rw [TauCeti.parts_equivCast h5, partitionOfList_parts]
          exact sort_coe_of_pairwise hl₁_pw
        have hcases := Nat.Partition.sort_parts_five q
        rw [hq] at hcases
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (hl₁_le 5 (by simp)) (by decide)
        · exact absurd (hl₁_le 4 (by simp)) (by decide)
        · exact absurd (hl₁_le 3 (by simp)) (by decide)
        · exact absurd (hl₁_le 3 (by simp)) (by decide)
        · exact absurd (hl₁_le 2 (by simp)) (by decide)
        · exact absurd (hl₁_le 2 (by simp)) (by decide)
        · simp
      · have h4 : l₁.sum = 4 := hl₁_sum
        let q : Nat.Partition 4 :=
          Equiv.cast (congrArg Nat.Partition h4) (partitionOfList l₁ hl₁_pos)
        have hq : q.parts.sort (· ≥ ·) = l₁ := by
          rw [TauCeti.parts_equivCast h4, partitionOfList_parts]
          exact sort_coe_of_pairwise hl₁_pw
        have hcases := Nat.Partition.sort_parts_four q
        rw [hq] at hcases
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · exact absurd (hl₁_le 4 (by simp)) (by decide)
        · exact absurd (hl₁_le 3 (by simp)) (by decide)
        · simp
        · simp
        · simp
      · rcases l₁ with _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩
        · simp at hl₁_sum
        · simp only [List.sum_cons, List.sum_nil, add_zero] at hl₁_sum
          subst hl₁_sum; simp
        · simp only [List.sum_cons, List.sum_nil, add_zero, List.mem_cons,
            List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl₁_sum hl₁_pos hl₁_le
          have hbc : c ≤ b := (List.pairwise_cons.mp hl₁_pw).1 c (by simp)
          have : b = 2 ∧ c = 1 := by omega
          obtain ⟨rfl, rfl⟩ := this; simp
        · have hb0 : 0 < b := hl₁_pos b (by simp)
          have hc0 : 0 < c := hl₁_pos c (by simp)
          have hd0 : 0 < d := hl₁_pos d (by simp)
          have htsum : t.sum = 0 := by simp only [List.sum_cons] at hl₁_sum; omega
          have htnil : t = [] := by
            cases t with
            | nil => rfl
            | cons x xs =>
              have hx := hl₁_pos x (by simp)
              simp only [List.sum_cons] at htsum; omega
          subst htnil
          have : b = 1 ∧ c = 1 ∧ d = 1 := by
            simp only [List.sum_cons, List.sum_nil] at hl₁_sum; omega
          obtain ⟨rfl, rfl, rfl⟩ := this; simp
      · rcases l₁ with _ | ⟨b, _ | ⟨c, t⟩⟩
        · simp at hl₁_sum
        · simp only [List.sum_cons, List.sum_nil, add_zero] at hl₁_sum
          subst hl₁_sum; simp
        · have hb0 : 0 < b := hl₁_pos b (by simp)
          have hc0 : 0 < c := hl₁_pos c (by simp)
          have htsum : t.sum = 0 := by simp only [List.sum_cons] at hl₁_sum; omega
          have htnil : t = [] := by
            cases t with
            | nil => rfl
            | cons x xs =>
              have hx := hl₁_pos x (by simp)
              simp only [List.sum_cons] at htsum; omega
          subst htnil
          have : b = 1 ∧ c = 1 := by simp only [List.sum_cons, List.sum_nil] at hl₁_sum; omega
          obtain ⟨rfl, rfl⟩ := this; simp
      · rcases l₁ with _ | ⟨b, t⟩
        · simp at hl₁_sum
        · have hb0 : 0 < b := hl₁_pos b (by simp)
          have htsum : t.sum = 0 := by simp only [List.sum_cons] at hl₁_sum; omega
          have htnil : t = [] := by
            cases t with
            | nil => rfl
            | cons x xs =>
              have hx := hl₁_pos x (by simp)
              simp only [List.sum_cons] at htsum; omega
          subst htnil
          have : b = 1 := by simp only [List.sum_cons, List.sum_nil] at hl₁_sum; omega
          subst this; simp
      · have hnil : l₁ = [] := by
          cases l₁ with
          | nil => rfl
          | cons x xs =>
            have hx := hl₁_pos x (by simp)
            simp only [List.sum_cons] at hl₁_sum; omega
        subst hnil; simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨partitionOfList [6] (by decide), sort_coe_of_pairwise (by decide)⟩
    · exact ⟨partitionOfList [5, 1] (by decide), sort_coe_of_pairwise (by decide)⟩
    · exact ⟨partitionOfList [4, 2] (by decide), sort_coe_of_pairwise (by decide)⟩
    · exact ⟨partitionOfList [4, 1, 1] (by decide), sort_coe_of_pairwise (by decide)⟩
    · exact ⟨partitionOfList [3, 3] (by decide), sort_coe_of_pairwise (by decide)⟩
    · exact ⟨partitionOfList [3, 2, 1] (by decide), sort_coe_of_pairwise (by decide)⟩
    · exact ⟨partitionOfList [3, 1, 1, 1] (by decide), sort_coe_of_pairwise (by decide)⟩
    · exact ⟨partitionOfList [2, 2, 2] (by decide), sort_coe_of_pairwise (by decide)⟩
    · exact ⟨partitionOfList [2, 2, 1, 1] (by decide), sort_coe_of_pairwise (by decide)⟩
    · exact ⟨partitionOfList [2, 1, 1, 1, 1] (by decide), sort_coe_of_pairwise (by decide)⟩
    · exact ⟨partitionOfList [1, 1, 1, 1, 1, 1] (by decide), sort_coe_of_pairwise (by decide)⟩

/-- For `n = 6, r = 2`, `p_e^{>2}(6) = p(6) = 11`. -/
theorem noEvenLtCount_two_six : noEvenLtCount 2 6 = 11 := by
  rw [noEvenLtCount_two, ← Finset.card_univ,
    ← Finset.card_image_of_injective Finset.univ (Nat.Partition.sort_parts_injective (n := 6)),
    image_sort_parts_six]
  decide

/-- Witness separating the even and odd parity cases: `p_{o,2}^{>2}(6) = 8 ≠ 11 = p_e^{>2}(6)`. -/
theorem oddTwoColorCount_two_six_ne_noEvenLtCount :
    oddTwoColorCount 2 6 ≠ noEvenLtCount 2 6 := by
  rw [oddTwoColorCount_two_six, noEvenLtCount_two_six]
  decide

private theorem evenR_eq_of_lists {l : List (ℕ × ℕ)}
    (hl : ∀ p ∈ l, 0 < p.1 ∧ p.2 < oddTwoColorWeight 2 p.1)
    {o_list d_list e_list : List ℕ}
    (hd : ∀ a ∈ d_list, 0 < a) (he : ∀ a ∈ e_list, 0 < a)
    (hsum_l : (l.map Prod.fst).sum = 6) (hsum_split : d_list.sum + e_list.sum = 6)
    (hpo : (l.filter (fun p ↦ decide (p.2 = 0))).map Prod.fst = o_list)
    (hpe : (l.filter (fun p ↦ decide (p.2 = 1))).map Prod.fst = e_list)
    (hcnt : o_list.count 1 % 2 = d_list.count 1 ∧
      (o_list.count 1 / 2) % 2 = d_list.count 2 ∧
      o_list.count 3 % 2 = d_list.count 3 ∧
      (o_list.count 1 / 4) % 2 = d_list.count 4 ∧
      o_list.count 5 % 2 = d_list.count 5 ∧
      (o_list.count 3 / 2) % 2 = d_list.count 6) :
    let ν : OddTwoColorPartition 2 6 :=
      Combinatorics.ColoredPartition.cast hsum_l (oddTwoColorPartitionOfList 2 l hl)
    (evenROverpartitionEquiv (by decide : Even 2) 6 ν).1 =
      (⟨(d_list : Multiset ℕ) + (e_list : Multiset ℕ),
        fun ha ↦ (Multiset.mem_add.mp ha).elim
          (fun h ↦ hd _ (Multiset.mem_coe.mp h)) (fun h ↦ he _ (Multiset.mem_coe.mp h)),
        by simpa [Multiset.sum_coe] using hsum_split⟩, d_list.toFinset) := by
  dsimp only
  let ν : OddTwoColorPartition 2 6 :=
    Combinatorics.ColoredPartition.cast hsum_l (oddTwoColorPartitionOfList 2 l hl)
  have hν : ν.parts = (l : Multiset (ℕ × ℕ)) := by
    rw [Combinatorics.ColoredPartition.cast_parts, oddTwoColorPartitionOfList_parts]
  have hf2 : (oddTwoColorSplitEquiv (by decide : Even 2) 6 ν).2.1.1.parts =
      (o_list : Multiset ℕ) := by
    rw [oddTwoColorSplitEquiv_apply_snd_fst_parts, hν, Multiset.filter_coe, Multiset.map_coe, hpo]
  have hf3 : (ν.parts.filter (fun p ↦ p.2 = 1)).map Prod.fst = (e_list : Multiset ℕ) := by
    rw [hν, Multiset.filter_coe, Multiset.map_coe, hpe]
  let m := (oddTwoColorSplitEquiv (by decide : Even 2) 6 ν).1.1
  let dPart := ((glaisherEquiv m).symm (oddTwoColorSplitEquiv (by decide : Even 2) 6 ν).2.1).1
  have hd_cnt : ∀ {c : ℕ}, Odd c → ∀ e : ℕ,
      dPart.parts.count (2 ^ e * c) = (o_list.count c / 2 ^ e) % 2 := by
    intro c hc e
    have h0 := count_parts_glaisherEquiv_symm_two_pow_mul
      (oddTwoColorSplitEquiv (by decide : Even 2) 6 ν).2.1 hc e
    rwa [hf2, Multiset.coe_count] at h0
  have hgl : dPart.parts = (d_list : Multiset ℕ) := by
    have hq_parts : dPart.parts = (partitionOfList d_list hd).parts := by
      refine Nat.Partition.parts_eq_of_count_succ fun k ↦ ?_
      rw [partitionOfList_parts, Multiset.coe_count]
      by_cases hle : k + 1 ≤ 6
      · have hle' : k ≤ 5 := by omega
        interval_cases k
        · have h0 := hd_cnt (⟨0, rfl⟩ : Odd 1) 0
          rw [pow_zero, one_mul, Nat.div_one] at h0
          exact h0.trans hcnt.1
        · have h0 := hd_cnt (⟨0, rfl⟩ : Odd 1) 1
          rw [pow_one, mul_one] at h0
          exact h0.trans hcnt.2.1
        · have h0 := hd_cnt (⟨1, rfl⟩ : Odd 3) 0
          rw [pow_zero, one_mul, Nat.div_one] at h0
          exact h0.trans hcnt.2.2.1
        · have h0 := hd_cnt (⟨0, rfl⟩ : Odd 1) 2
          rw [show (2 : ℕ) ^ 2 * 1 = 4 by decide] at h0
          exact h0.trans hcnt.2.2.2.1
        · have h0 := hd_cnt (⟨2, rfl⟩ : Odd 5) 0
          rw [pow_zero, one_mul, Nat.div_one] at h0
          exact h0.trans hcnt.2.2.2.2.1
        · have h0 := hd_cnt (⟨1, rfl⟩ : Odd 3) 1
          rw [show (2 : ℕ) ^ 1 * 3 = 6 by decide, pow_one] at h0
          exact h0.trans hcnt.2.2.2.2.2
      · have hnot1 : k + 1 ∉ dPart.parts := fun hmem ↦ by
          have := dPart.le_of_mem_parts hmem
          omega
        have hnot2 : k + 1 ∉ d_list := fun hmem ↦ by
          have := List.le_sum_of_mem hmem
          omega
        rw [Multiset.count_eq_zero.mpr hnot1, List.count_eq_zero.mpr hnot2]
    simpa [partitionOfList_parts] using hq_parts
  ext1
  · ext1
    rw [evenROverpartitionEquiv_apply_fst_parts]
    change dPart.parts + (ν.parts.filter (fun p ↦ p.2 = 1)).map Prod.fst =
      (d_list : Multiset ℕ) + e_list
    rw [hgl, hf3]
  · rw [evenROverpartitionEquiv_apply_snd]
    change dPart.parts.toFinset = d_list.toFinset
    rw [hgl]
    simp

private theorem evenR_pair_check {l : List (ℕ × ℕ)}
    (hl : ∀ p ∈ l, 0 < p.1 ∧ p.2 < oddTwoColorWeight 2 p.1)
    {o_list d_list e_list : List ℕ}
    (hd : ∀ a ∈ d_list, 0 < a) (he : ∀ a ∈ e_list, 0 < a)
    (hsum_l : (l.map Prod.fst).sum = 6) (hsum_split : d_list.sum + e_list.sum = 6)
    (hpo : (l.filter (fun p ↦ decide (p.2 = 0))).map Prod.fst = o_list)
    (hpe : (l.filter (fun p ↦ decide (p.2 = 1))).map Prod.fst = e_list)
    (hcnt : o_list.count 1 % 2 = d_list.count 1 ∧
      (o_list.count 1 / 2) % 2 = d_list.count 2 ∧
      o_list.count 3 % 2 = d_list.count 3 ∧
      (o_list.count 1 / 4) % 2 = d_list.count 4 ∧
      o_list.count 5 % 2 = d_list.count 5 ∧
      (o_list.count 3 / 2) % 2 = d_list.count 6) :
    let ν : OddTwoColorPartition 2 6 :=
      Combinatorics.ColoredPartition.cast hsum_l (oddTwoColorPartitionOfList 2 l hl)
    (evenROverpartitionEquiv (by decide : Even 2) 6 ν).1.1.parts =
        (d_list : Multiset ℕ) + e_list ∧
      (evenROverpartitionEquiv (by decide : Even 2) 6 ν).1.2 = d_list.toFinset := by
  have h := evenR_eq_of_lists hl hd he hsum_l hsum_split hpo hpe hcnt
  exact ⟨congrArg (fun x ↦ x.1.parts) h, congrArg Prod.snd h⟩

/-- Verifies all 8 correspondences between `P_{o,2}^{>2}(6)` and `\overline{P}_2(6)` under
`evenROverpartitionEquiv`. -/
theorem table_r2ex :
    let overEq (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.1 ∧ p.2 < oddTwoColorWeight 2 p.1)
        (hsum : (l.map Prod.fst).sum = 6) (d_list e_list : List ℕ) : Prop :=
      let ν : OddTwoColorPartition 2 6 :=
        Combinatorics.ColoredPartition.cast hsum (oddTwoColorPartitionOfList 2 l hl)
      (evenROverpartitionEquiv (by decide : Even 2) 6 ν).1.1.parts =
          (d_list : Multiset ℕ) + e_list ∧
        (evenROverpartitionEquiv (by decide : Even 2) 6 ν).1.2 = d_list.toFinset
    overEq [(5, 0), (1, 0)] (by decide) rfl [5, 1] [] ∧
      overEq [(5, 1), (1, 0)] (by decide) rfl [1] [5] ∧
      overEq [(3, 0), (3, 0)] (by decide) rfl [6] [] ∧
      overEq [(3, 0), (3, 1)] (by decide) rfl [3] [3] ∧
      overEq [(3, 1), (3, 1)] (by decide) rfl [] [3, 3] ∧
      overEq [(3, 0), (1, 0), (1, 0), (1, 0)] (by decide) rfl [3, 2, 1] [] ∧
      overEq [(3, 1), (1, 0), (1, 0), (1, 0)] (by decide) rfl [2, 1] [3] ∧
      overEq [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)] (by decide) rfl [4, 2] [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact evenR_pair_check (o_list := [5, 1]) (by decide) (by decide) (by decide) rfl rfl
      rfl rfl (by decide)
  · exact evenR_pair_check (o_list := [1]) (by decide) (by decide) (by decide) rfl rfl
      rfl rfl (by decide)
  · exact evenR_pair_check (o_list := [3, 3]) (by decide) (by decide) (by decide) rfl rfl
      rfl rfl (by decide)
  · exact evenR_pair_check (o_list := [3]) (by decide) (by decide) (by decide) rfl rfl
      rfl rfl (by decide)
  · exact evenR_pair_check (o_list := []) (by decide) (by decide) (by decide) rfl rfl
      rfl rfl (by decide)
  · exact evenR_pair_check (o_list := [3, 1, 1, 1]) (by decide) (by decide) (by decide) rfl rfl
      rfl rfl (by decide)
  · exact evenR_pair_check (o_list := [1, 1, 1]) (by decide) (by decide) (by decide) rfl rfl
      rfl rfl (by decide)
  · exact evenR_pair_check (o_list := [1, 1, 1, 1, 1, 1]) (by decide) (by decide) (by decide) rfl
      rfl rfl rfl (by decide)

/-! ### Kaur–Rana–Eyyunni Combinatorial Interpretation (`Corollary \ref{needcomb}`) -/

/-- For every odd `r`, `p_r^{\mathrm{mex}}(n) = p_e^{>r}(n)`. -/
theorem mexPartitionCount_eq_noEvenLtCount_of_odd {r : ℕ} (hr : Odd r) (n : ℕ) :
    mexPartitionCount r n = noEvenLtCount r n := by
  rw [← restrictedOverpartitionCount_eq_mexPartitionCount hr.pos n,
    restrictedOverpartitionCount_eq_noEvenLtCount_of_odd hr n]

/-- For every even `r ≥ 1`, `p_r^{\mathrm{mex}}(n) = p_{o,2}^{>r}(n)`. -/
theorem mexPartitionCount_eq_oddTwoColorCount_of_even {r : ℕ} (hr : Even r) (hr1 : 1 ≤ r)
    (n : ℕ) : mexPartitionCount r n = oddTwoColorCount r n := by
  rw [← restrictedOverpartitionCount_eq_mexPartitionCount hr1 n,
    restrictedOverpartitionCount_eq_oddTwoColorCount_of_even hr n]

/-- Combinatorial interpretation of `p_r^{\mathrm{mex}}(n)`: for every `r ≥ 1` and `n : ℕ`,
`p_r^{\mathrm{mex}}(n)` equals `p_e^{>r}(n)` when `r` is odd and `p_{o,2}^{>r}(n)` when `r` is
even. -/
theorem kre_comb_interpretation {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    mexPartitionCount r n = if Odd r then noEvenLtCount r n else oddTwoColorCount r n := by
  by_cases hodd : Odd r
  · simp [hodd, mexPartitionCount_eq_noEvenLtCount_of_odd hodd n]
  · have hev : Even r := Nat.not_odd_iff_even.mp hodd
    simp [hodd, mexPartitionCount_eq_oddTwoColorCount_of_even hev hr n]

end Papers.arxiv_2505_22588
