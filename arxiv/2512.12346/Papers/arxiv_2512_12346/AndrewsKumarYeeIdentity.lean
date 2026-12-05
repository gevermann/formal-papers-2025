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

public import Papers.arxiv_2512_12346.Partitions
public import Papers.arxiv_2512_12346.PartitionCGeneratingFunction

/-!
# Andrews--Kumar--Yee Companion Partition Identity at m = 2

This module formalizes the $m = 2$ Andrews--Kumar--Yee companion partition identity for all $n
\ge 1$ from George E. Andrews and Aritram Dhar,
*On Glaisher's Partition Theorem* (`arXiv:2512.12346v3`).

## Main declarations

* `glaisherB_two_eq_glaisherC_two_succ`: $B_2(n) = C_2(n + 1)$ for $n \ge 1$.
* `two_mul_glaisherA_two_eq_glaisherD_two_succ`: $2 A_2(n) = D_2(n + 1)$ for $n \ge 1$.
* `two_mul_glaisherC_two_succ_eq_glaisherD_two_succ`: $2 C_2(n + 1) = D_2(n + 1)$ for $n \ge 1$.
* `andrews_kumar_yee_identity`: $A(n) = B(n) = C(n + 1) = \frac{1}{2} D(n + 1)$ for $n \ge 1$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_12346

open Finset

private def dRemFinset (m j k : ℕ) : Finset k.Partition :=
  (Nat.Partition.countRestricted k m).filter fun p ↦ ∀ x ∈ p.parts, j < x

/-- At $m = 2$, for every $n \ge 1$, `glaisherB 2 n = glaisherC 2 (n + 1)`. -/
theorem glaisherB_two_eq_glaisherC_two_succ {n : ℕ} (hn : 1 ≤ n) :
    glaisherB 2 n = glaisherC 2 (n + 1) := by
  rw [glaisherB_eq_sum_glaisherBMod (m := 2) le_rfl hn]
  change ∑ j ∈ Finset.Icc 1 1, glaisherBMod 2 j n = glaisherC 2 (n + 1)
  rw [Finset.Icc_self, Finset.sum_singleton]
  exact glaisherBMod_pred_eq_glaisherC_succ (m := 2) le_rfl hn

private theorem card_distincts_mem_one (k : ℕ) :
    #((Nat.Partition.distincts (k + 1)).filter fun p ↦ 1 ∈ p.parts) =
      #((Nat.Partition.distincts k).filter fun q ↦ 1 ∉ q.parts) := by
  let e := Nat.Partition.partitionWithPartEquiv (n := k + 1) (a := 1) le_rfl (by omega)
  refine Finset.card_bij' (fun p hp ↦ e ⟨p, (Finset.mem_filter.mp hp).2⟩)
    (fun q _ ↦ (e.symm q).1) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
    (fun p hp ↦ congrArg Subtype.val (e.symm_apply_apply ⟨p, (Finset.mem_filter.mp hp).2⟩))
    (fun q _ ↦ e.apply_symm_apply q)
  · obtain ⟨hp_d, h1⟩ := Finset.mem_filter.mp hp
    have hnod := (Finset.mem_filter.mp hp_d).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [e, Nat.Partition.partitionWithPartEquiv_apply_parts]
      exact hnod.erase 1
    · simp only [e, Nat.Partition.partitionWithPartEquiv_apply_parts, ← Multiset.count_eq_zero,
        Multiset.count_erase_self, Multiset.count_eq_one_of_mem hnod h1]
  · obtain ⟨hq_d, h1⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [e, Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
      exact Multiset.nodup_cons.mpr ⟨h1, (Finset.mem_filter.mp hq_d).2⟩
    · simp only [e, Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
      exact Multiset.mem_cons_self _ _

private theorem card_distincts_notMem_one {n : ℕ} (hn : 1 ≤ n) :
    #((Nat.Partition.distincts (n + 1)).filter fun p ↦ 1 ∉ p.parts) =
      #((Nat.Partition.distincts n).filter fun q ↦ q.smallestPart + 1 ∉ q.parts) := by
  have hge2 : ∀ p : (n + 1).Partition, 1 ∉ p.parts → 2 ≤ p.smallestPart := fun p h1 ↦ by
    have hm := Nat.Partition.smallestPart_mem_parts (by omega) p
    have hpos := p.parts_pos hm
    have hne : p.smallestPart ≠ 1 := fun h ↦ by
      rw [h] at hm
      exact h1 hm
    omega
  let dec (p : (n + 1).Partition) (h1 : 1 ∉ p.parts) : n.Partition :=
    ⟨(p.smallestPart - 1) ::ₘ p.parts.erase p.smallestPart,
      fun hx ↦ (Multiset.mem_cons.mp hx).elim
        (fun _ ↦ by
          have hg := hge2 p h1
          omega)
        fun hx' ↦ p.parts_pos (Multiset.mem_of_mem_erase hx'), by
        have hs := congrArg Multiset.sum
          (Multiset.cons_erase (Nat.Partition.smallestPart_mem_parts (by omega) p))
        have hg := hge2 p h1
        rw [Multiset.sum_cons, p.parts_sum] at hs
        rw [Multiset.sum_cons]
        omega⟩
  let inc (q : n.Partition) : (n + 1).Partition :=
    ⟨(q.smallestPart + 1) ::ₘ q.parts.erase q.smallestPart,
      fun hx ↦ (Multiset.mem_cons.mp hx).elim (by omega)
        fun hx' ↦ q.parts_pos (Multiset.mem_of_mem_erase hx'), by
        have hs := congrArg Multiset.sum
          (Multiset.cons_erase (Nat.Partition.smallestPart_mem_parts hn q))
        rw [Multiset.sum_cons, q.parts_sum] at hs
        rw [Multiset.sum_cons]
        omega⟩
  have hmd : ∀ p h1, (dec p h1).smallestPart = p.smallestPart - 1 := fun p h1 ↦ by
    have hg := hge2 p h1
    rw [Nat.Partition.smallestPart_eq_iff (by omega)]
    exact ⟨Multiset.mem_cons_self _ _, fun x hx ↦ (Multiset.mem_cons.mp hx).elim (fun h ↦ h.ge)
      fun hx' ↦ (Nat.sub_le _ 1).trans
        (Nat.Partition.smallestPart_le_of_mem (Multiset.mem_of_mem_erase hx'))⟩
  refine Finset.card_bij' (fun p hp ↦ dec p (Finset.mem_filter.mp hp).2) (fun q _ ↦ inc q)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
  · obtain ⟨hp_d, h1⟩ := Finset.mem_filter.mp hp
    have hnod := (Finset.mem_filter.mp hp_d).2
    have hg := hge2 p h1
    have hne1 : p.smallestPart - 1 ∉ p.parts.erase p.smallestPart := fun h ↦ by
      have hle := Nat.Partition.smallestPart_le_of_mem (Multiset.mem_of_mem_erase h)
      omega
    have hne0 : p.smallestPart ∉ p.parts.erase p.smallestPart := by
      rw [← Multiset.count_eq_zero, Multiset.count_erase_self,
        Multiset.count_eq_one_of_mem hnod (Nat.Partition.smallestPart_mem_parts (by omega) p)]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Multiset.nodup_cons.mpr ⟨hne1, hnod.erase _⟩⟩, ?_⟩
    rw [hmd p h1, show p.smallestPart - 1 + 1 = p.smallestPart by omega]
    simp only [dec, Multiset.mem_cons, not_or]
    exact ⟨by omega, hne0⟩
  · obtain ⟨hq_d, hnot⟩ := Finset.mem_filter.mp hq
    have hnod := (Finset.mem_filter.mp hq_d).2
    have hpos := Nat.Partition.smallestPart_pos hn q
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Multiset.nodup_cons.mpr ⟨fun h ↦ hnot (Multiset.mem_of_mem_erase h), hnod.erase _⟩⟩, ?_⟩
    simp only [inc, Multiset.mem_cons, not_or]
    refine ⟨by omega, fun h1 ↦ ?_⟩
    have hle := Nat.Partition.smallestPart_le_of_mem (Multiset.mem_of_mem_erase h1)
    have hb1 : q.smallestPart = 1 := by omega
    have hne0 : q.smallestPart ∉ q.parts.erase q.smallestPart := by
      rw [← Multiset.count_eq_zero, Multiset.count_erase_self,
        Multiset.count_eq_one_of_mem hnod (Nat.Partition.smallestPart_mem_parts hn q)]
    rw [hb1] at h1 hne0
    exact hne0 h1
  · obtain ⟨_, h1⟩ := Finset.mem_filter.mp hp
    have hg := hge2 p h1
    ext1
    dsimp only [inc, dec]
    rw [hmd p h1, show p.smallestPart - 1 + 1 = p.smallestPart by omega,
      Multiset.erase_cons_head,
      Multiset.cons_erase (Nat.Partition.smallestPart_mem_parts (by omega) p)]
  · have hnod := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    have hbm := Nat.Partition.smallestPart_mem_parts hn q
    have hmi : (inc q).smallestPart = q.smallestPart + 1 := by
      rw [Nat.Partition.smallestPart_eq_iff (by omega)]
      refine ⟨Multiset.mem_cons_self _ _, fun x hx ↦ (Multiset.mem_cons.mp hx).elim
        (fun h ↦ h.ge) fun hx' ↦ ?_⟩
      have hle := Nat.Partition.smallestPart_le_of_mem (Multiset.mem_of_mem_erase hx')
      have hne : x ≠ q.smallestPart := fun h ↦ by
        rw [h, ← Multiset.count_pos, Multiset.count_erase_self,
          Multiset.count_eq_one_of_mem hnod hbm] at hx'
        omega
      omega
    ext1
    dsimp only [dec, inc]
    rw [hmi, Nat.add_sub_cancel, Multiset.erase_cons_head, Multiset.cons_erase hbm]

/-- For every positive integer $n \ge 1$, `2 * glaisherA 2 n = glaisherD 2 (n + 1)`. -/
theorem two_mul_glaisherA_two_eq_glaisherD_two_succ {n : ℕ} (hn : 1 ≤ n) :
    2 * glaisherA 2 n = glaisherD 2 (n + 1) := by
  rw [glaisherA_two, glaisherD_eq_sum_range (by omega) (n + 1)]
  change 2 * #(Nat.Partition.distincts n) =
    ∑ j ∈ Finset.range ((n + 1) / 2 + 1), #(dRemFinset 2 j (n + 1 - 2 * j))
  have hdiv : 1 ≤ (n + 1) / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hsp : Finset.range ((n + 1) / 2 + 1) = insert 0 (insert 1 (Finset.Icc 2 ((n + 1) / 2))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    show n + 1 - 2 * 0 = n + 1 by omega, show n + 1 - 2 * 1 = n - 1 by omega]
  have hd0 : #(dRemFinset 2 0 (n + 1)) =
      #((Nat.Partition.distincts n).filter fun q ↦ 1 ∉ q.parts) +
        #((Nat.Partition.distincts n).filter fun q ↦ q.smallestPart + 1 ∉ q.parts) := by
    have he0 : dRemFinset 2 0 (n + 1) = Nat.Partition.distincts (n + 1) := by
      rw [dRemFinset, Nat.Partition.countRestricted_two]
      exact Finset.filter_true_of_mem fun p _ _ hx ↦ p.parts_pos hx
    rw [he0, ← Finset.card_filter_add_card_filter_not (fun p : (n + 1).Partition ↦ 1 ∈ p.parts),
      card_distincts_mem_one n, card_distincts_notMem_one hn]
  have hd1 : #(dRemFinset 2 1 (n - 1)) =
      #((Nat.Partition.distincts n).filter fun q ↦ 1 ∈ q.parts) := by
    have he1 : dRemFinset 2 1 (n - 1) =
        (Nat.Partition.distincts (n - 1)).filter fun p ↦ 1 ∉ p.parts := by
      rw [dRemFinset, Nat.Partition.countRestricted_two]
      exact Finset.filter_congr fun p _ ↦ ⟨fun h h1 ↦ (lt_irrefl 1) (h 1 h1),
        fun h x hx ↦ lt_of_le_of_ne (p.parts_pos hx) fun heq ↦ h (heq ▸ hx)⟩
    rw [he1, ← card_distincts_mem_one (n - 1), Nat.sub_add_cancel hn]
  have hsum : ∑ j ∈ Finset.Icc 2 ((n + 1) / 2), #(dRemFinset 2 j (n + 1 - 2 * j)) =
      #((Nat.Partition.distincts n).filter fun q ↦ q.smallestPart + 1 ∈ q.parts) := by
    symm
    let S := (Nat.Partition.distincts n).filter fun q ↦ q.smallestPart + 1 ∈ q.parts
    have hmaps : ∀ q ∈ S, q.smallestPart + 1 ∈ Finset.Icc 2 ((n + 1) / 2) := fun q hq ↦ by
      have hpos := Nat.Partition.smallestPart_pos hn q
      have hs1 := congrArg Multiset.sum
        (Multiset.cons_erase (Nat.Partition.smallestPart_mem_parts hn q))
      have hs2 := congrArg Multiset.sum (Multiset.cons_erase ((Multiset.mem_erase_of_ne
        (b := q.smallestPart) (by omega)).mpr (Finset.mem_filter.mp hq).2))
      rw [Multiset.sum_cons, q.parts_sum] at hs1
      rw [Multiset.sum_cons] at hs2
      exact Finset.mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have h2j : 2 * j ≤ n + 1 := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega)).mp hj.2
    let dr (q : n.Partition) (hq : q ∈ S.filter fun q ↦ q.smallestPart + 1 = j) :
        (n + 1 - 2 * j).Partition :=
      ⟨(q.parts.erase (j - 1)).erase j,
        fun hx ↦ q.parts_pos (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx)), by
          obtain ⟨hqS, hmj⟩ := Finset.mem_filter.mp hq
          have hj1 : j - 1 ∈ q.parts :=
            (by omega : q.smallestPart = j - 1) ▸ Nat.Partition.smallestPart_mem_parts hn q
          have hs1 := congrArg Multiset.sum (Multiset.cons_erase hj1)
          have hs2 := congrArg Multiset.sum (Multiset.cons_erase
            ((Multiset.mem_erase_of_ne (b := j - 1) (by omega)).mpr
              (hmj ▸ (Finset.mem_filter.mp hqS).2)))
          rw [Multiset.sum_cons, q.parts_sum] at hs1
          rw [Multiset.sum_cons] at hs2
          omega⟩
    let ad (p : (n + 1 - 2 * j).Partition) : n.Partition :=
      ⟨(j - 1) ::ₘ j ::ₘ p.parts, fun hx ↦ (Multiset.mem_cons.mp hx).elim (by omega)
        fun hx' ↦ (Multiset.mem_cons.mp hx').elim (by omega) p.parts_pos, by
        simp only [Multiset.sum_cons, p.parts_sum]
        omega⟩
    refine Finset.card_bij' dr (fun p _ ↦ ad p) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
      (fun q hq ↦ ?_) (fun p _ ↦ by
        ext1
        simp [dr, ad])
    · obtain ⟨hqS, hmj⟩ := Finset.mem_filter.mp hq
      have hnod := (Finset.mem_filter.mp (Finset.mem_filter.mp hqS).1).2
      refine Finset.mem_filter.mpr ⟨?_, fun x hx ↦ ?_⟩
      · rw [Nat.Partition.countRestricted_two, Nat.Partition.distincts, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hnod.erase (j - 1)).erase j⟩
      · simp only [dr] at hx
        have hx1 := Multiset.mem_of_mem_erase hx
        have hj1_m : j - 1 ∈ q.parts :=
          (by omega : q.smallestPart = j - 1) ▸ Nat.Partition.smallestPart_mem_parts hn q
        have hj_m : j ∈ q.parts.erase (j - 1) :=
          (Multiset.mem_erase_of_ne (by omega)).mpr (hmj ▸ (Finset.mem_filter.mp hqS).2)
        have hne1 : x ≠ j - 1 := fun h ↦ by
          rw [h, ← Multiset.count_pos, Multiset.count_erase_self,
            Multiset.count_eq_one_of_mem hnod hj1_m] at hx1
          omega
        have hne2 : x ≠ j := fun h ↦ by
          rw [h, ← Multiset.count_pos, Multiset.count_erase_self,
            Multiset.count_eq_one_of_mem (hnod.erase (j - 1)) hj_m] at hx
          omega
        have hle := Nat.Partition.smallestPart_le_of_mem (Multiset.mem_of_mem_erase hx1)
        omega
    · obtain ⟨hp_c, hp_gt⟩ := Finset.mem_filter.mp hp
      rw [Nat.Partition.countRestricted_two, Nat.Partition.distincts, Finset.mem_filter] at hp_c
      have hnod_a : (ad p).parts.Nodup :=
        Multiset.nodup_cons.mpr ⟨by
          simp only [Multiset.mem_cons, not_or]
          exact ⟨by omega, fun h ↦ by
            have hgt := hp_gt (j - 1) h
            omega⟩,
          Multiset.nodup_cons.mpr ⟨fun h ↦ (lt_irrefl j) (hp_gt j h), hp_c.2⟩⟩
      have hma : (ad p).smallestPart = j - 1 := by
        rw [Nat.Partition.smallestPart_eq_iff (by omega)]
        exact ⟨Multiset.mem_cons_self _ _, fun x hx ↦ (Multiset.mem_cons.mp hx).elim (fun h ↦ h.ge)
          fun hx' ↦ (Multiset.mem_cons.mp hx').elim (by omega)
            fun hx'' ↦ by
              have hgt := hp_gt x hx''
              omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnod_a⟩, ?_⟩, by omega⟩
      rw [hma, show j - 1 + 1 = j by omega]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    · obtain ⟨hqS, hmj⟩ := Finset.mem_filter.mp hq
      have hj1 : j - 1 ∈ q.parts :=
        (by omega : q.smallestPart = j - 1) ▸ Nat.Partition.smallestPart_mem_parts hn q
      have hje : j ∈ q.parts.erase (j - 1) :=
        (Multiset.mem_erase_of_ne (by omega)).mpr (hmj ▸ (Finset.mem_filter.mp hqS).2)
      ext1
      simp only [ad, dr, Multiset.cons_erase hje, Multiset.cons_erase hj1]
  rw [hd0, hd1, hsum]
  have hc1 := Finset.card_filter_add_card_filter_not
    (s := Nat.Partition.distincts n) (fun q : n.Partition ↦ 1 ∈ q.parts)
  have hc2 := Finset.card_filter_add_card_filter_not
    (s := Nat.Partition.distincts n) (fun q : n.Partition ↦ q.smallestPart + 1 ∈ q.parts)
  omega

/-- For every positive integer $n \ge 1$, `2 * glaisherC 2 (n + 1) = glaisherD 2 (n + 1)`. -/
theorem two_mul_glaisherC_two_succ_eq_glaisherD_two_succ {n : ℕ} (hn : 1 ≤ n) :
    2 * glaisherC 2 (n + 1) = glaisherD 2 (n + 1) := by
  rw [← glaisherB_two_eq_glaisherC_two_succ hn, ← glaisherA_two_eq_glaisherB_two n,
    two_mul_glaisherA_two_eq_glaisherD_two_succ hn]

/-- **Andrews--Kumar--Yee companion partition identity**: for every positive integer $n \ge 1$,
$A(n) = B(n) = C(n + 1) = \frac{1}{2} D(n + 1)$. -/
theorem andrews_kumar_yee_identity {n : ℕ} (hn : 1 ≤ n) :
    (#(Nat.Partition.distincts n) : ℚ) = #(Nat.Partition.odds n) ∧
      (#(Nat.Partition.odds n) : ℚ) = glaisherC 2 (n + 1) ∧
      (glaisherC 2 (n + 1) : ℚ) = (glaisherD 2 (n + 1) : ℚ) / 2 := by
  refine ⟨by exact_mod_cast (Nat.Partition.card_odds_eq_card_distincts n).symm,
    by exact_mod_cast (glaisherB_two n).symm.trans (glaisherB_two_eq_glaisherC_two_succ hn), ?_⟩
  have : (2 : ℚ) * (glaisherC 2 (n + 1) : ℚ) = (glaisherD 2 (n + 1) : ℚ) := by
    exact_mod_cast two_mul_glaisherC_two_succ_eq_glaisherD_two_succ hn
  linarith

end Papers.arxiv_2512_12346
