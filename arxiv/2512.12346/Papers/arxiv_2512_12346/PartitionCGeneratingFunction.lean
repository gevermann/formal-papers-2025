module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Aritram Dhar, "On
   Glaisher's Partition Theorem", arXiv:2512.12346, https://arxiv.org/abs/2512.12346. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2512_12346.Partitions

import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Lin--Zang Theorem and Generating Function for C_m(n)

This module formalizes the Lin--Zang partition theorem, the
formal power series generating function (2.1) for `glaisherC`, the first
equality chain of Theorem 1.7, and small evaluations of
`glaisherC 3` from George E. Andrews and Aritram Dhar, *On Glaisher's Partition Theorem*
(`arXiv:2512.12346v3`).

## Main declarations

* `glaisherBMod_pred_eq_glaisherC_succ`: the Lin--Zang identity $B_m^{(m-1)}(n) = C_m(n+1)$.
* `glaisherC_eq_sum_range_coeff`, `hasSum_glaisherC_powerSeries`, `summable_glaisherC_powerSeries`,
  `powerSeries_glaisherC_eq`: generating series (2.1) for `glaisherC m` in `ℤ⟦X⟧`.
* `glaisherA_eq_sum_glaisherBMod_add_glaisherC_succ`: first equality chain of Theorem 1.7.
* `glaisherC_three_three`, `glaisherC_three_four`: concrete `glaisherC 3` evaluations.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_12346

open Finset
open scoped PowerSeries PowerSeries.WithPiTopology

private def bModRemFinset (m j k : ℕ) : Finset k.Partition :=
  Nat.Partition.restricted k fun x ↦ ¬ m ∣ x ∧ x ≤ m * j

private def cRemFinset (m j k : ℕ) : Finset k.Partition :=
  Finset.univ.filter fun q ↦
    (∀ x ∈ q.parts, x ≤ m * j) ∧ ∀ x ∈ q.parts, x ≤ j → q.parts.count x < m

private theorem parts_ne_zero_of_pos {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) : p.parts ≠ 0 := by
  intro h0
  have hsum := p.parts_sum
  rw [h0, Multiset.sum_zero] at hsum
  omega

private theorem card_largestPart_peel {d L : ℕ} (hL₁ : 1 ≤ L) (hLd : L ≤ d)
    (S : Finset d.Partition) (T : Finset (d - L).Partition)
    (hfwd : ∀ (p : d.Partition) (h : L ∈ p.parts),
      p ∈ S → p.largestPart = L → Nat.Partition.partitionWithPartEquiv hL₁ hLd ⟨p, h⟩ ∈ T)
    (hbwd : ∀ q ∈ T, (∀ x ∈ q.parts, x ≤ L) ∧
      ((Nat.Partition.partitionWithPartEquiv hL₁ hLd).symm q).1 ∈ S) :
    #(S.filter fun p ↦ p.largestPart = L) = #T := by
  let e := Nat.Partition.partitionWithPartEquiv (n := d) (a := L) hL₁ hLd
  have hmem : ∀ p ∈ S.filter (fun p ↦ p.largestPart = L), L ∈ p.parts := fun p hp ↦ by
    rw [← (Finset.mem_filter.mp hp).2]
    exact Nat.Partition.largestPart_mem_parts (lt_of_lt_of_le hL₁ hLd) p
  refine Finset.card_bij' (fun p hp ↦ e ⟨p, hmem p hp⟩) (fun q _ ↦ (e.symm q).1) ?_ ?_ ?_ ?_
  · intro p hp
    exact hfwd p (hmem p hp) (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  · intro q hq
    obtain ⟨hq_le, hqS⟩ := hbwd q hq
    refine Finset.mem_filter.mpr ⟨hqS, ?_⟩
    rw [Nat.Partition.largestPart_eq_iff hL₁, show (e.symm q).1.parts = L ::ₘ q.parts by simp [e]]
    exact ⟨Multiset.mem_cons_self _ _,
      fun x hx ↦ (Multiset.mem_cons.mp hx).elim (fun h ↦ h.le) (hq_le x)⟩
  · intro p hp
    exact congrArg Subtype.val (e.symm_apply_apply ⟨p, hmem p hp⟩)
  · intro q _
    exact e.apply_symm_apply q

private theorem glaisherBMod_pred_eq_sum_Icc {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    glaisherBMod m (m - 1) n =
      ∑ j ∈ Finset.Icc 1 ((n + 1) / m), #(bModRemFinset m j (n + 1 - m * j)) := by
  rw [glaisherBMod_def]
  have hmaps : ∀ p ∈ glaisherBModFinset m (m - 1) n,
      p.largestPart / m + 1 ∈ Finset.Icc 1 ((n + 1) / m) := fun p hp ↦ by
    rw [mem_glaisherBModFinset] at hp
    have hdiv := Nat.div_add_mod p.largestPart m
    have hlp_le := Nat.Partition.largestPart_le p
    have hmul_eq : m * (p.largestPart / m + 1) = p.largestPart + 1 := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    refine Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ?_⟩
    refine (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt hm)).mpr ?_
    rw [mul_comm]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hjm : m * j ≤ n + 1 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt hm)).mp hj.2
  have h1 : m * j - 1 = m * (j - 1) + (m - 1) := by
    have hmj : m * j = m * (j - 1) + m := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    omega
  have hmod_a : (m * j - 1) % m = m - 1 := by
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hndvd_a : ¬ m ∣ m * j - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, hmod_a]
    omega
  have hfib : ((glaisherBModFinset m (m - 1) n).filter fun p ↦ p.largestPart / m + 1 = j) =
      (glaisherBModFinset m (m - 1) n).filter fun p ↦ p.largestPart = m * j - 1 := by
    refine Finset.filter_congr fun p hp ↦ ?_
    rw [mem_glaisherBModFinset] at hp
    have hdiv := Nat.div_add_mod p.largestPart m
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hmj : m * j = m * (p.largestPart / m) + m := by rw [← heq, Nat.mul_add, Nat.mul_one]
      omega
    · rw [heq, h1, Nat.mul_add_div (Nat.zero_lt_of_lt hm), Nat.div_eq_of_lt (by omega)]
      omega
  have ha₁ : 1 ≤ m * j - 1 := by
    have h2 : 2 ≤ m * j := le_trans hm (Nat.le_mul_of_pos_right m hj.1)
    omega
  rw [hfib, show n + 1 - m * j = n - (m * j - 1) by omega]
  refine card_largestPart_peel ha₁ (by omega) _ _ (fun p h hpB hlp ↦ ?_) (fun q hq ↦ ?_)
  · rw [mem_glaisherBModFinset] at hpB
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
    rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hx
    have hx' := Multiset.mem_of_mem_erase hx
    exact ⟨hpB.1 x hx', (Nat.Partition.le_largestPart_of_mem hx').trans
      (hlp.le.trans (Nat.sub_le _ 1))⟩
  · have hq' := (Finset.mem_filter.mp hq).2
    have hle : ∀ x ∈ q.parts, x ≤ m * j - 1 := fun x hx ↦ by
      obtain ⟨hnd, hl⟩ := hq' x hx
      have hne : x ≠ m * j := fun h ↦ hnd (h ▸ dvd_mul_right m j)
      omega
    refine ⟨hle, mem_glaisherBModFinset.mpr ⟨fun x hx ↦ ?_, parts_ne_zero_of_pos (by omega) _, ?_⟩⟩
    · rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts] at hx
      exact (Multiset.mem_cons.mp hx).elim (fun h ↦ h ▸ hndvd_a) fun hx' ↦ (hq' x hx').1
    · have hlp : ((Nat.Partition.partitionWithPartEquiv ha₁ (by omega)).symm q).1.largestPart =
          m * j - 1 := by
        rw [Nat.Partition.largestPart_eq_iff ha₁,
          Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
        exact ⟨Multiset.mem_cons_self _ _,
          fun x hx ↦ (Multiset.mem_cons.mp hx).elim (fun h ↦ h.le) (hle x)⟩
      rw [hlp, hmod_a]

private theorem glaisherC_eq_sum_Icc {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) :
    glaisherC m d = ∑ j ∈ Finset.Icc 1 (d / m), #(cRemFinset m j (d - m * j)) := by
  rw [glaisherC_def]
  have hmaps : ∀ p ∈ glaisherCFinset m d, p.largestPart / m ∈ Finset.Icc 1 (d / m) := fun p hp ↦
    Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (Nat.Partition.largestPart_pos hd p)
          (mem_glaisherCFinset.mp hp).1) (Nat.zero_lt_of_lt hm),
        Nat.div_le_div_right (Nat.Partition.largestPart_le p)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hjd : m * j ≤ d := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt hm)).mp hj.2
  have ha₁ : 1 ≤ m * j := Nat.mul_pos (by omega) hj.1
  have hj_lt : j < m * j := by
    calc j = 1 * j := (one_mul j).symm
      _ < m * j := Nat.mul_lt_mul_of_pos_right hm hj.1
  have hdiv_mj : m * j / m = j := Nat.mul_div_right j (Nat.zero_lt_of_lt hm)
  have hfib : ((glaisherCFinset m d).filter fun p ↦ p.largestPart / m = j) =
      (glaisherCFinset m d).filter fun p ↦ p.largestPart = m * j :=
    Finset.filter_congr fun p hp ↦
      ⟨fun h ↦ by rw [← h, Nat.mul_div_cancel' (mem_glaisherCFinset.mp hp).1],
        fun h ↦ by rw [h, hdiv_mj]⟩
  rw [hfib]
  refine card_largestPart_peel ha₁ hjd _ _ (fun p h hpC hlp ↦ ?_) (fun q hq ↦ ?_)
  · rw [mem_glaisherCFinset] at hpC
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_, fun x hx hxj ↦ ?_⟩
    · rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hx
      exact (Nat.Partition.le_largestPart_of_mem (Multiset.mem_of_mem_erase hx)).trans hlp.le
    · rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hx ⊢
      rw [Multiset.count_erase_of_ne (by omega)]
      exact hpC.2 x (Multiset.mem_of_mem_erase hx) (by rwa [hlp, hdiv_mj])
  · obtain ⟨_, hq_le, hq_cnt⟩ := Finset.mem_filter.mp hq
    have hlp : ((Nat.Partition.partitionWithPartEquiv ha₁ hjd).symm q).1.largestPart = m * j := by
      rw [Nat.Partition.largestPart_eq_iff ha₁,
        Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
      exact ⟨Multiset.mem_cons_self _ _,
        fun x hx ↦ (Multiset.mem_cons.mp hx).elim (fun h ↦ h.le) (hq_le x)⟩
    refine ⟨hq_le, mem_glaisherCFinset.mpr
      ⟨by
        rw [hlp]
        exact dvd_mul_right m j, fun x hx hxj ↦ ?_⟩⟩
    rw [hlp, hdiv_mj] at hxj
    have hne : x ≠ m * j := by omega
    rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts] at hx ⊢
    rw [Multiset.count_cons_of_ne hne]
    exact hq_cnt x ((Multiset.mem_cons.mp hx).resolve_left hne) hxj

private theorem tsum_one_geom_mul_one_sub_X_pow (a : ℕ) :
    ((1 : ℤ⟦X⟧) + ∑' c : ℕ, (1 : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ ((a + 1) * (c + 1))) *
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + 1)) = 1 := by
  have hsm : Summable fun c : ℕ ↦ ((PowerSeries.X : ℤ⟦X⟧) ^ (a + 1)) ^ c :=
    PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp)
  have hsum : (1 : ℤ⟦X⟧) + ∑' c : ℕ, (1 : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ ((a + 1) * (c + 1)) =
      ∑' c : ℕ, ((PowerSeries.X : ℤ⟦X⟧) ^ (a + 1)) ^ c := by
    rw [hsm.tsum_eq_zero_add]
    simp only [pow_zero, one_smul, pow_mul]
  rw [hsum]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

private theorem tsum_lt_geom_act {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    (1 : ℤ⟦X⟧) + ∑' c : ℕ,
        (if c + 1 < m then (1 : ℤ) else 0) • (PowerSeries.X : ℤ⟦X⟧) ^ (s * (c + 1)) =
      ∑ r ∈ Finset.range m, (PowerSeries.X : ℤ⟦X⟧) ^ (s * r) := by
  rw [Finset.sum_range_eq_add_Ico _ hm, Finset.sum_Ico_eq_sum_range, mul_zero, pow_zero]
  congr 1
  rw [tsum_eq_sum (s := Finset.range (m - 1))]
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcm : c + 1 < m := by
      rw [Finset.mem_range] at hc
      omega
    simp [hcm, add_comm 1 c]
  · intro c hc
    have hncm : ¬ c + 1 < m := by
      rw [Finset.mem_range, not_lt] at hc
      omega
    simp [hncm]

private theorem powerSeriesMk_filter_eq_qPochhammer (m j : ℕ)
    (P : ℕ → ℕ → Prop) [∀ i c, Decidable (P i c)] (hgt : ∀ i c : ℕ, m * j < i → ¬ P i c)
    (hprod : (∏ i ∈ Finset.range (m * j),
        (((1 : ℤ⟦X⟧) + ∑' c : ℕ, (if P (i + 1) (c + 1) then (1 : ℤ) else 0) •
          (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (c + 1))) *
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)))) =
      ∏ r ∈ Finset.range j, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m * (r + 1)))) :
    (PowerSeries.mk fun k ↦
      (#(Finset.univ.filter fun p : k.Partition ↦ ∀ x ∈ p.parts, P x (p.parts.count x)) : ℤ)) =
      TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ m) (PowerSeries.X ^ m) j *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (m * j)) 1 := by
  let f : ℕ → ℕ → ℤ := fun i c ↦ if P i c then 1 else 0
  have hgen : (PowerSeries.mk fun k ↦
      (#(Finset.univ.filter fun p : k.Partition ↦ ∀ x ∈ p.parts, P x (p.parts.count x)) : ℤ)) =
      Nat.Partition.genFun f := by
    ext k
    simp only [PowerSeries.coeff_mk, Nat.Partition.coeff_genFun, Finset.card_filter,
      Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [f, Finset.prod_boole]
  let g : ℕ → ℤ⟦X⟧ := fun i ↦
    1 + ∑' c : ℕ, f (i + 1) (c + 1) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (c + 1))
  have htprod : Nat.Partition.genFun f = ∏ i ∈ Finset.range (m * j), g i := by
    rw [Nat.Partition.genFun_eq_tprod]
    refine tprod_eq_prod (s := Finset.range (m * j)) fun i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    have hf0 : ∀ c, f (i + 1) (c + 1) = 0 := fun c ↦ by simp [f, hgt (i + 1) (c + 1) (by omega)]
    simp [hf0, PowerSeries.smul_eq_C_mul]
  have hqX : TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (m * j) =
      ∏ i ∈ Finset.range (m * j), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) := by
    rw [TauCeti.qPochhammer_def]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm, ← pow_succ]
  have hqm : TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ m) (PowerSeries.X ^ m) j =
      ∏ r ∈ Finset.range j, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m * (r + 1))) := by
    rw [TauCeti.qPochhammer_def]
    exact Finset.prod_congr rfl fun r _ ↦ by
      rw [mul_comm ((PowerSeries.X : ℤ⟦X⟧) ^ m), ← pow_succ, ← pow_mul]
  have hconst : PowerSeries.constantCoeff
      (TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (m * j)) = 1 := by
    rw [TauCeti.map_qPochhammer, PowerSeries.constantCoeff_X, TauCeti.qPochhammer_zero_left]
  have hmul : (∏ i ∈ Finset.range (m * j), g i) *
      TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (m * j) =
      TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ m) (PowerSeries.X ^ m) j := by
    rw [hqX, hqm, ← Finset.prod_mul_distrib]
    exact hprod
  rw [hgen, htprod, ← hmul, mul_assoc, PowerSeries.mul_invOfUnit _ 1 (by simpa using hconst),
    mul_one]

private theorem powerSeriesMk_bModRemFinset {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (PowerSeries.mk fun k ↦ (#(bModRemFinset m j k) : ℤ)) =
      TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ m) (PowerSeries.X ^ m) j *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (m * j)) 1 := by
  refine powerSeriesMk_filter_eq_qPochhammer m j (fun x _ ↦ ¬ m ∣ x ∧ x ≤ m * j)
    (fun _ _ hi h ↦ by omega) ?_
  have hsimp : ∏ i ∈ Finset.range (m * j),
        (((1 : ℤ⟦X⟧) + ∑' c : ℕ, (if ¬ m ∣ i + 1 ∧ i + 1 ≤ m * j then (1 : ℤ) else 0) •
          (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (c + 1))) *
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1))) =
      ∏ i ∈ Finset.range (m * j),
        if m ∣ i + 1 then (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) else 1 := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hle : i + 1 ≤ m * j := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    by_cases hdvd : m ∣ i + 1
    · simp [hdvd]
    · simp only [hdvd, not_false_eq_true, hle, and_self, ↓reduceIte]
      exact tsum_one_geom_mul_one_sub_X_pow i
  rw [hsimp, ← Finset.prod_filter]
  refine Finset.prod_bij' (fun i _ ↦ (i + 1) / m - 1) (fun r _ ↦ m * (r + 1) - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi_lt, k, hk⟩ := Finset.mem_filter.mp hi
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
    have hkj : k ≤ j := le_of_mul_le_mul_left (by
      have hlt := Finset.mem_range.mp hi_lt
      omega) hm
    rw [hk, Nat.mul_div_right k hm, Finset.mem_range]
    omega
  · intro r hr
    have hr' : r + 1 ≤ j := by
      rw [Finset.mem_range] at hr
      omega
    have hpos : 1 ≤ m * (r + 1) := Nat.mul_pos hm (Nat.succ_pos r)
    have hle : m * (r + 1) ≤ m * j := Nat.mul_le_mul_left m hr'
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hpos]
    exact dvd_mul_right m (r + 1)
  · intro i hi
    obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp hi
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
    rw [hk, Nat.mul_div_right k hm, Nat.sub_add_cancel hk_pos, ← hk, add_tsub_cancel_right]
  · intro r _
    rw [Nat.sub_add_cancel (Nat.mul_pos hm (Nat.succ_pos r)),
      Nat.mul_div_right (r + 1) hm, Nat.add_sub_cancel]
  · intro i hi
    obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp hi
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
    rw [hk, Nat.mul_div_right k hm, Nat.sub_add_cancel hk_pos]

private theorem powerSeriesMk_cRemFinset {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (PowerSeries.mk fun k ↦ (#(cRemFinset m j k) : ℤ)) =
      TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ m) (PowerSeries.X ^ m) j *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (m * j)) 1 := by
  have heq : ∀ k, cRemFinset m j k = Finset.univ.filter
      (fun p : k.Partition ↦ ∀ x ∈ p.parts, x ≤ m * j ∧ (x ≤ j → p.parts.count x < m)) := by
    intro k
    ext p
    simp [cRemFinset, forall_and]
  simp_rw [heq]
  refine powerSeriesMk_filter_eq_qPochhammer m j (fun x c ↦ x ≤ m * j ∧ (x ≤ j → c < m))
    (fun _ _ hi h ↦ by omega) ?_
  have hj_le : j ≤ m * j := Nat.le_mul_of_pos_left j hm
  have hsimp : ∏ i ∈ Finset.range (m * j),
        (((1 : ℤ⟦X⟧) + ∑' c : ℕ, (if i + 1 ≤ m * j ∧ (i + 1 ≤ j → c + 1 < m) then (1 : ℤ) else 0) •
          (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (c + 1))) *
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1))) =
      ∏ i ∈ Finset.range (m * j),
        if i < j then (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m * (i + 1))) else 1 := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hle : i + 1 ≤ m * j := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    by_cases hij : i < j
    · have hij' : i + 1 ≤ j := by omega
      simp only [hle, hij', forall_true_left, true_and, hij, ↓reduceIte]
      rw [tsum_lt_geom_act hm (i + 1)]
      have hpow : ∑ r ∈ Finset.range m, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * r) =
          ∑ r ∈ Finset.range m, ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ r :=
        Finset.sum_congr rfl fun r _ ↦ by rw [pow_mul]
      rw [hpow, geom_sum_mul_neg, ← pow_mul, mul_comm (i + 1) m]
    · have hij' : ¬ i + 1 ≤ j := by omega
      simp only [hle, hij', IsEmpty.forall_iff, and_true, ↓reduceIte, hij]
      exact tsum_one_geom_mul_one_sub_X_pow i
  rw [hsimp, ← Finset.prod_filter]
  have hfilt : (Finset.range (m * j)).filter (· < j) = Finset.range j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]

/-- **Lin--Zang partition theorem**: for every integer $m \ge 2$ and positive integer $n \ge 1$,
$B_m^{(m-1)}(n) = C_m(n + 1)$. -/
theorem glaisherBMod_pred_eq_glaisherC_succ {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    glaisherBMod m (m - 1) n = glaisherC m (n + 1) := by
  have hm₁ : 1 ≤ m := by omega
  rw [glaisherBMod_pred_eq_sum_Icc hm n, glaisherC_eq_sum_Icc hm (Nat.add_pos_left hn 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq := (powerSeriesMk_bModRemFinset hm₁ j).trans (powerSeriesMk_cRemFinset hm₁ j).symm
  simpa using congrArg (PowerSeries.coeff (n + 1 - m * j)) heq

private theorem hasSum_powerSeries_of_range_coeff {m : ℕ} (hm : 2 ≤ m)
    (F : ℕ → ℤ⟦X⟧) (c : ℕ → ℤ) (hdvd : ∀ j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ (m * j) ∣ F j)
    (hsum : ∀ d : ℕ, c d = ∑ j ∈ Finset.range (d / m + 1), PowerSeries.coeff d (F j)) :
    HasSum F (PowerSeries.mk c) := by
  rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  refine fun d ↦ tendsto_atTop_of_eventually_const (i₀ := Finset.range (d / m + 1)) fun s hs ↦ ?_
  rw [PowerSeries.coeff_mk, map_sum, hsum d]
  refine (Finset.sum_subset hs fun j _ hj ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hj
  have hgt : d + 1 ≤ m * j := by
    have hdiv := Nat.div_add_mod d m
    have hmod := Nat.mod_lt d (Nat.zero_lt_of_lt hm)
    have hmul := Nat.mul_le_mul_left m hj
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  exact (PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow _ hgt).trans (hdvd j))) d (Nat.lt_succ_self d)

/-- Degree-`d` finite sum truncation of the generating series of `glaisherC m` in `ℤ⟦X⟧`. -/
theorem glaisherC_eq_sum_range_coeff {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    (glaisherC m d : ℤ) = ∑ j ∈ Finset.range (d / m + 1), PowerSeries.coeff d
      (TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ m) (PowerSeries.X ^ m) j *
        (PowerSeries.X : ℤ⟦X⟧) ^ (m * j) *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (m * j)) 1) := by
  have hm₁ : 1 ≤ m := by omega
  have hterm : ∀ j : ℕ, TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ m) (PowerSeries.X ^ m) j *
      (PowerSeries.X : ℤ⟦X⟧) ^ (m * j) * PowerSeries.invOfUnit
        (TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (m * j)) 1 =
      (PowerSeries.X : ℤ⟦X⟧) ^ (m * j) * PowerSeries.mk fun k ↦ (#(cRemFinset m j k) : ℤ) :=
    fun j ↦ by
      rw [powerSeriesMk_cRemFinset hm₁ j]
      ring
  simp_rw [hterm, PowerSeries.coeff_X_pow_mul']
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, mul_zero,
      le_refl, ↓reduceIte, PowerSeries.coeff_mk, glaisherC_zero, Nat.cast_one]
    have h0 : cRemFinset m 0 0 = Finset.univ := by
      ext q
      simp [cRemFinset]
    change 1 = (#(cRemFinset m 0 0) : ℤ)
    rw [h0, Finset.card_univ, Fintype.card_unique, Nat.cast_one]
  · rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _), mul_zero, tsub_zero]
    have hj0 : #(cRemFinset m 0 d) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have hpos := Nat.Partition.largestPart_pos hd q
      have hle := (Finset.mem_filter.mp hq).2.1 _ (Nat.Partition.largestPart_mem_parts hd q)
      omega
    have hIco : Finset.Ico 1 (d / m + 1) = Finset.Icc 1 (d / m) := rfl
    simp only [Nat.zero_le, ↓reduceIte, PowerSeries.coeff_mk, hj0, Nat.cast_zero, zero_add, hIco]
    rw [glaisherC_eq_sum_Icc hm hd, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hmj : m * j ≤ d := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt hm)).mp (Finset.mem_Icc.mp hj).2
    simp [hmj]

/-- `HasSum` form of the formal power series generating function for `glaisherC m` in `ℤ⟦X⟧`. -/
theorem hasSum_glaisherC_powerSeries {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun j : ℕ ↦ TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ m) (PowerSeries.X ^ m) j *
        (PowerSeries.X : ℤ⟦X⟧) ^ (m * j) * PowerSeries.invOfUnit
          (TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (m * j)) 1)
      (PowerSeries.mk fun n ↦ (glaisherC m n : ℤ)) :=
  hasSum_powerSeries_of_range_coeff hm _ _
    (fun _ ↦ dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (glaisherC_eq_sum_range_coeff hm)

/-- Summability of the formal power series summands for `glaisherC m` in `ℤ⟦X⟧`. -/
theorem summable_glaisherC_powerSeries {m : ℕ} (hm : 2 ≤ m) :
    Summable fun j : ℕ ↦ TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ m) (PowerSeries.X ^ m) j *
      (PowerSeries.X : ℤ⟦X⟧) ^ (m * j) * PowerSeries.invOfUnit
        (TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (m * j)) 1 :=
  (hasSum_glaisherC_powerSeries hm).summable

/-- Formal power series generating function for `glaisherC m` in `ℤ⟦X⟧` ($m \ge 2$). -/
theorem powerSeries_glaisherC_eq {m : ℕ} (hm : 2 ≤ m) :
    (PowerSeries.mk fun n ↦ (glaisherC m n : ℤ)) = ∑' j : ℕ,
      TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ m) (PowerSeries.X ^ m) j *
        (PowerSeries.X : ℤ⟦X⟧) ^ (m * j) * PowerSeries.invOfUnit
          (TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (m * j)) 1 :=
  (hasSum_glaisherC_powerSeries hm).tsum_eq.symm

@[simp, grind =]
theorem glaisherC_three_three : glaisherC 3 3 = 1 := by
  rw [glaisherC_eq_sum_Icc (by omega) (by omega), show 3 / 3 = 1 from rfl, Finset.Icc_self,
    Finset.sum_singleton]
  have h0 : cRemFinset 3 1 0 = Finset.univ := by
    ext q
    simp [cRemFinset]
  rw [show 3 - 3 * 1 = 0 from rfl, h0, Finset.card_univ, Fintype.card_unique]

@[simp, grind =]
theorem glaisherC_three_four : glaisherC 3 4 = 1 := by
  rw [glaisherC_eq_sum_Icc (by omega) (by omega), show 4 / 3 = 1 from rfl, Finset.Icc_self,
    Finset.sum_singleton]
  have h1 : cRemFinset 3 1 1 = Finset.univ := by
    ext q
    simp only [cRemFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [Nat.Partition.partition_one_parts q]
    decide
  rw [show 4 - 3 * 1 = 1 from rfl, h1, Finset.card_univ, Fintype.card_unique]

/-- First equality chain of Theorem 1.7: for all $m \ge 2$
and $n \ge 1$,
$$A_m(n) = B_m(n) = \sum_{k=1}^{m-2} B_m^{(k)}(n) + C_m(n + 1).$$ -/
theorem glaisherA_eq_sum_glaisherBMod_add_glaisherC_succ {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    glaisherA m n = glaisherB m n ∧
      glaisherB m n =
        (∑ k ∈ Finset.Icc 1 (m - 2), glaisherBMod m k n) + glaisherC m (n + 1) := by
  refine ⟨glaisherA_eq_glaisherB hm n, ?_⟩
  rw [glaisherB_eq_sum_glaisherBMod hm hn, ← glaisherBMod_pred_eq_glaisherC_succ hm hn]
  have hm1 : m - 1 = (m - 2) + 1 := by omega
  rw [hm1, Finset.sum_Icc_succ_top (by omega)]

end Papers.arxiv_2512_12346
