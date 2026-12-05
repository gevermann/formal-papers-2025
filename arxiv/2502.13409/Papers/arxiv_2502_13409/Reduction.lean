module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, Yang Zhao, "On Bass' conjecture of the small Davenport constant", arXiv:2502.13409,
https://arxiv.org/abs/2502.13409 (DOI: https://doi.org/10.1016/j.jnt.2025.06.009).
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2502_13409.Group
public import PaperLib.Combinatorics.Additive.SmallDavenport

import PaperLib.Combinatorics.Additive.IteratedKneser

/-!
# Kneser Coset Reduction for Extremal Product-One-Free Sequences

This module formalizes the combinatorial decomposition and Kneser-stabilizer reduction steps in the
characterization of extremal product-one-free sequences over the split metacyclic group $G_{m,n}$
under the prime-divisor order hypothesis $\mathrm{ord}_q(s) = m$ for all primes $q \mid n$:

1. **Off-subgroup multiplicity bound and $(3, 2, \ldots, 2)$ square-free factorization**:
   every product-one-free multiset over $G_{m,n}$ contains any element outside
   $N = \langle y \rangle$ with multiplicity at most $m - 1$, and any multiset of cardinality
   $2m - 1$ ($m \ge 2$) whose multiplicities are bounded by $m - 1$ decomposes into one
   square-free triple and $m - 2$ square-free pairs.
2. **Kneser reduction on a $(2m - 1)$-term coset sequence**:
   if $T_0$ is a multiset of $2m - 1$ elements in a single coset $x^a N$ ($\gcd(a, m) = 1$,
   $m \ge 2$) with multiplicities at most $m - 1$ and $|\Sigma_m(T_0)| \le m$, Kneser's theorem in
   $N \cong C_n$ forces trivial stabilizer, $m = 2$, $s \equiv -1 \pmod n$, $3 \mid n$, $T_0$
   square-free, and $\Sigma_2(T_0) = H \setminus \{1\}$ for an order-$3$ subgroup $H \le N$.
3. **Elimination of $n > 3$ and exceptional witness identification**:
   combining disjoint $3$-term subsequences against uniqueness of the order-$3$ subgroup of the
   cyclic subgroup $N$ rules out $n > 3$, forcing $m = 2$, $n = 3$, $k = 1$, and
   $W = \{x, xy, xy^2\}$, together with a concrete non-vacuity verification on $G_{2,3}$.

## Main declarations

* `BassMetacyclicGroup.count_le_sub_one_of_isProdOneFree_notMem_normalSubgroup`: multiplicity bound
  $\mathsf{v}_g(S) \le m - 1$ for $g \notin N$ in a product-one-free sequence $S$.
* `BassMetacyclicGroup.exists_nodup_triple_add_pairs_of_count_le`: decomposition of a multiset of
  cardinality $2m - 1$ ($m \ge 2$) and maximum multiplicity at most $m - 1$ into a `Nodup` triple
  and $m - 2$ `Nodup` pairs.
* `BassMetacyclicGroup.eq_two_of_coset_subseqProdSetOfCard_le`: Kneser reduction forcing $m = 2$,
  $s \equiv -1 \pmod n$, $3 \mid n$, and $\Sigma_2(T_0) = H \setminus \{1\}$ with $|H| = 3$.
* `BassMetacyclicGroup.eq_three_of_isProdOneFree_coset_two`: elimination of $n > 3$ when $m = 2$,
  forcing $n = 3$, $k = 1$, and $W = \{x, xy, xy^2\}$.
* `BassMetacyclicGroup.eq_two_and_three_of_isProdOneFree_coset`: combined coset reduction forcing
  $m = 2$, $n = 3$, $k = 1$, $s \equiv -1 \pmod n$, and $W = \{x, xy, xy^2\}$.
* `BassMetacyclicGroup.isProdOneFree_G23_coset`,
  `BassMetacyclicGroup.witness_G23_coset_reduction`: product-one-freeness of $\{x, xy, xy^2\}$ in
  $G_{2,3}$ and joint non-vacuity verification of the coset reduction hypotheses.

## Source correspondence

* Guoqing Wang, Yang Zhao, *On Bass' conjecture of the small Davenport constant*,
  `arXiv:2502.13409`:
  * `\label{equation T0=A1dotsAm-1}`:
    `BassMetacyclicGroup.count_le_sub_one_of_isProdOneFree_notMem_normalSubgroup`,
    `BassMetacyclicGroup.exists_nodup_triple_add_pairs_of_count_le`.
  * `\label{equation card product leq m}`, `\label{equation |B1|geq 2}`,
    `\label{equation |Bi|geq 2}`, `\label{equation three equations}`,
    `\label{equation three equations two}`, `\label{equation instant 1}`,
    `\label{equation instant 2}`, `\label{equation last T0=A1}`,
    `\label{equuation pi2(T0)=Hsetminus1}`, `\label{equuation 3 subgroup}`:
    `BassMetacyclicGroup.eq_two_of_coset_subseqProdSetOfCard_le`.
  * `\label{equuation pi2(L0)=Hsetminus2}`:
    `BassMetacyclicGroup.eq_three_of_isProdOneFree_coset_two`,
    `BassMetacyclicGroup.eq_two_and_three_of_isProdOneFree_coset`.
-/

public section

open scoped Pointwise Finset

namespace Papers.arxiv_2502_13409

namespace BassMetacyclicGroup

/-! ### 1. Multiplicity Bound and `(3, 2, ..., 2)` Square-Free Factorization -/

section Partition

private lemma exists_ne_mem_of_count_lt_card {α : Type*} [DecidableEq α] {T : Multiset α} {a : α}
    (h : T.count a < T.card) : ∃ b ∈ T, b ≠ a := by
  by_contra hall
  push Not at hall
  have hrep : T = Multiset.replicate T.card a := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
  have hcnt : T.count a = T.card := by conv_lhs => rw [hrep]; simp
  omega

private lemma count_three_distinct_le_card {α : Type*} [DecidableEq α] (T : Multiset α)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    T.count a + T.count b + T.count c ≤ T.card := by
  have hle : Multiset.replicate (T.count a) a + Multiset.replicate (T.count b) b +
      Multiset.replicate (T.count c) c ≤ T := by
    rw [Multiset.le_iff_count]
    intro g
    simp only [Multiset.count_add, Multiset.count_replicate]
    by_cases hga : a = g
    · subst hga
      simp [hab.symm, hac.symm]
    · by_cases hgb : b = g
      · subst hgb
        simp [hga, hbc.symm]
      · by_cases hgc : c = g
        · subst hgc
          simp [hga, hgb]
        · simp [hga, hgb, hgc]
  simpa using Multiset.card_le_card hle

private lemma exists_nodup_pair_split_of_count_le {α : Type*} [DecidableEq α] {r : ℕ} (hr : 2 ≤ r)
    (T₀ : Multiset α) (hcard : T₀.card = 2 * r + 1) (hcount : ∀ g : α, T₀.count g ≤ r) :
    ∃ (B T' : Multiset α),
      B.Nodup ∧ B.card = 2 ∧ T'.card = 2 * r - 1 ∧
      (∀ g : α, T'.count g ≤ r - 1) ∧ T₀ = T' + B := by
  by_cases hex : ∃ a : α, T₀.count a = r
  · obtain ⟨a, ha_cnt⟩ := hex
    have ha_mem : a ∈ T₀ := Multiset.count_pos.mp (by omega)
    let T₁ : Multiset α := T₀.erase a
    have hT₁_card : T₁.card = 2 * r := by
      rw [Multiset.card_erase_of_mem ha_mem, hcard, Nat.pred_eq_sub_one]
      omega
    have hT₁_cnt_a : T₁.count a = r - 1 := by
      rw [Multiset.count_erase_self, ha_cnt]
    by_cases hex₂ : ∃ b : α, T₁.count b = r
    · obtain ⟨b, hb_cnt⟩ := hex₂
      have hab : a ≠ b := by
        intro hEq
        rw [hEq, hb_cnt] at hT₁_cnt_a
        omega
      have hb_mem : b ∈ T₁ := Multiset.count_pos.mp (by omega)
      have hb_cnt₀ : T₀.count b = r := by
        rwa [Multiset.count_erase_of_ne hab.symm] at hb_cnt
      let T' : Multiset α := T₁.erase b
      refine ⟨a ::ₘ b ::ₘ 0, T', ?_, by simp, ?_, ?_, ?_⟩
      · simp [hab]
      · rw [Multiset.card_erase_of_mem hb_mem, hT₁_card, Nat.pred_eq_sub_one]
      · intro g
        by_cases hga : g = a
        · subst hga
          exact (Multiset.count_le_of_le g (Multiset.erase_le b T₁)).trans_eq hT₁_cnt_a
        · by_cases hgb : g = b
          · subst hgb
            rw [Multiset.count_erase_self, hb_cnt]
          · have h3 := count_three_distinct_le_card T₀ hab (Ne.symm hga) (Ne.symm hgb)
            have hg_le : T₀.count g ≤ 1 := by omega
            have hT'T₀ : T' ≤ T₀ := (Multiset.erase_le b T₁).trans (Multiset.erase_le a T₀)
            have := Multiset.count_le_of_le g hT'T₀
            omega
      · calc T₀ = a ::ₘ T₁ := (Multiset.cons_erase ha_mem).symm
          _ = a ::ₘ b ::ₘ T' := by rw [Multiset.cons_erase hb_mem]
          _ = (a ::ₘ b ::ₘ 0) + T' := by simp
          _ = T' + (a ::ₘ b ::ₘ 0) := add_comm _ _
    · push Not at hex₂
      have hT₁_le : ∀ g : α, T₁.count g ≤ r - 1 := by
        intro g
        have hle : T₁.count g ≤ r := (Multiset.count_le_of_le g (Multiset.erase_le a T₀)).trans
          (hcount g)
        have hne : T₁.count g ≠ r := hex₂ g
        omega
      obtain ⟨b, hb_mem, hba⟩ := exists_ne_mem_of_count_lt_card (T := T₁) (a := a) (by omega)
      let T' : Multiset α := T₁.erase b
      refine ⟨a ::ₘ b ::ₘ 0, T', ?_, by simp, ?_, ?_, ?_⟩
      · simp [hba.symm]
      · rw [Multiset.card_erase_of_mem hb_mem, hT₁_card, Nat.pred_eq_sub_one]
      · intro g
        exact (Multiset.count_le_of_le g (Multiset.erase_le b T₁)).trans (hT₁_le g)
      · calc T₀ = a ::ₘ T₁ := (Multiset.cons_erase ha_mem).symm
          _ = a ::ₘ b ::ₘ T' := by rw [Multiset.cons_erase hb_mem]
          _ = (a ::ₘ b ::ₘ 0) + T' := by simp
          _ = T' + (a ::ₘ b ::ₘ 0) := add_comm _ _
  · push Not at hex
    have hT₀_le : ∀ g : α, T₀.count g ≤ r - 1 := by
      intro g
      have hle := hcount g
      have hne := hex g
      omega
    obtain ⟨a, ha_mem⟩ :=
      Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < T₀.card))
    let T₁ : Multiset α := T₀.erase a
    have hT₁_card : T₁.card = 2 * r := by
      rw [Multiset.card_erase_of_mem ha_mem, hcard, Nat.pred_eq_sub_one]
      omega
    have hT₁_cnt_a : T₁.count a ≤ r - 1 :=
      (Multiset.count_le_of_le a (Multiset.erase_le a T₀)).trans (hT₀_le a)
    obtain ⟨b, hb_mem, hba⟩ := exists_ne_mem_of_count_lt_card (T := T₁) (a := a) (by omega)
    let T' : Multiset α := T₁.erase b
    refine ⟨a ::ₘ b ::ₘ 0, T', ?_, by simp, ?_, ?_, ?_⟩
    · simp [hba.symm]
    · rw [Multiset.card_erase_of_mem hb_mem, hT₁_card, Nat.pred_eq_sub_one]
    · intro g
      exact (Multiset.count_le_of_le g
        ((Multiset.erase_le b T₁).trans (Multiset.erase_le a T₀))).trans (hT₀_le g)
    · calc T₀ = a ::ₘ T₁ := (Multiset.cons_erase ha_mem).symm
        _ = a ::ₘ b ::ₘ T' := by rw [Multiset.cons_erase hb_mem]
        _ = (a ::ₘ b ::ₘ 0) + T' := by simp
        _ = T' + (a ::ₘ b ::ₘ 0) := add_comm _ _

/-- Any multiset `T₀` of cardinality `2 * m - 1` (`2 ≤ m`) in which every element has multiplicity
at most `m - 1` decomposes as `A₁ + As.sum`, where `A₁` is a duplicate-free multiset of cardinality
`3` and `As` is a list of `m - 2` duplicate-free multisets of cardinality `2`. -/
theorem exists_nodup_triple_add_pairs_of_count_le {α : Type*} [DecidableEq α] {m : ℕ}
    (hm : 2 ≤ m) (T₀ : Multiset α) (hcard : T₀.card = 2 * m - 1)
    (hcount : ∀ g : α, T₀.count g ≤ m - 1) :
    ∃ (A₁ : Multiset α) (As : List (Multiset α)),
      A₁.Nodup ∧ A₁.card = 3 ∧ As.length = m - 2 ∧
      (∀ B ∈ As, B.Nodup ∧ B.card = 2) ∧ T₀ = A₁ + As.sum := by
  induction m, hm using Nat.le_induction generalizing T₀ with
  | base =>
    refine ⟨T₀, [], Multiset.nodup_iff_count_le_one.mpr hcount, hcard, rfl, ?_, (add_zero T₀).symm⟩
    intro B hB
    cases hB
  | succ m hm ih =>
    have hcard' : T₀.card = 2 * m + 1 := by omega
    have hcount' : ∀ g : α, T₀.count g ≤ m := fun g ↦ by simpa using hcount g
    obtain ⟨B₀, T', hB₀_nodup, hB₀_card, hT'_card, hT'_cnt, hT₀_eq⟩ :=
      exists_nodup_pair_split_of_count_le hm T₀ hcard' hcount'
    obtain ⟨A₁, As, hA₁_nodup, hA₁_card, hAs_len, hAs_mem, hT'_eq⟩ := ih T' hT'_card hT'_cnt
    refine ⟨A₁, B₀ :: As, hA₁_nodup, hA₁_card, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hAs_len]
      omega
    · intro B hB
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · exact ⟨hB₀_nodup, hB₀_card⟩
      · exact hAs_mem B hB_tl
    · rw [hT₀_eq, hT'_eq, List.sum_cons]
      ac_rfl

/-- Under the prime-divisor order hypothesis, any element `g` outside `normalSubgroup m n s hs`
appears with multiplicity at most `m - 1` in any product-one-free multiset `S`. -/
theorem count_le_sub_one_of_isProdOneFree_notMem_normalSubgroup {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {S : Multiset (BassMetacyclicGroup m n s hs)} (hS : S.IsProdOneFree)
    {g : BassMetacyclicGroup m n s hs} (hg : g ∉ normalSubgroup m n s hs) :
    S.count g ≤ m - 1 := by
  have hm_pos : 0 < m := NeZero.pos m
  by_contra hgt
  have hm_le : m ≤ S.count g := by omega
  have hrep_le : Multiset.replicate m g ≤ S := Multiset.le_count_iff_replicate_le.mp hm_le
  have hrep_ne : Multiset.replicate m g ≠ 0 := by
    intro h0
    have hc := congrArg Multiset.card h0
    simp only [Multiset.card_replicate, Multiset.card_zero] at hc
    exact NeZero.ne m hc
  have hrep_one : (Multiset.replicate m g).IsProdOne :=
    Multiset.isProdOne_replicate.mpr (pow_m_eq_one_of_notMem_normalSubgroup hord_q hg)
  exact Multiset.isProdOneFree_iff_forall_subseq.mp hS _ hrep_le hrep_ne hrep_one

private lemma notMem_normalSubgroup_of_coset_coprime {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} (hm : 2 ≤ m) {a : ℕ} (ha : Nat.Coprime a m)
    {h : BassMetacyclicGroup m n s hs} (hh : h ∈ normalSubgroup m n s hs) :
    x m n s hs ^ a * h ∉ normalSubgroup m n s hs := by
  intro hmem
  have hxa : x m n s hs ^ a ∈ normalSubgroup m n s hs := by
    have hprod := (normalSubgroup m n s hs).mul_mem hmem ((normalSubgroup m n s hs).inv_mem hh)
    rwa [mul_inv_cancel_right] at hprod
  have hq : (quotientHom m n s hs (x m n s hs)) ^ a = 1 := by
    rw [← map_pow, quotientHom_eq_one_iff]
    exact hxa
  have hdvd : m ∣ a := by
    rw [← orderOf_quotientHom_x m n s hs]
    exact orderOf_dvd_of_pow_eq_one hq
  have hm1 : m ∣ 1 := by
    rw [← ha.gcd_eq_one]
    exact Nat.dvd_gcd hdvd ( dvd_refl m )
  have := Nat.le_of_dvd Nat.one_pos hm1
  omega

end Partition

/-! ### 2. Kneser Reduction on a `(2m - 1)`-Term Coset Sequence -/

section KneserReduction

private def inlHom (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    Multiplicative (ZMod n) →* BassMetacyclicGroup m n s hs :=
  (normalSubgroup m n s hs).subtype.comp (normalSubgroupMulEquiv m n s hs).symm.toMonoidHom

private lemma inlHom_injective (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    Function.Injective (inlHom m n s hs) :=
  (normalSubgroup m n s hs).subtype_injective.comp (normalSubgroupMulEquiv m n s hs).symm.injective

private lemma inlHom_mem_normalSubgroup {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    (z : Multiplicative (ZMod n)) :
    inlHom m n s hs z ∈ normalSubgroup m n s hs :=
  ((normalSubgroupMulEquiv m n s hs).symm z).2

private lemma exists_inlHom_eq_of_mem_normalSubgroup {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} {h : BassMetacyclicGroup m n s hs}
    (hh : h ∈ normalSubgroup m n s hs) :
    ∃ z : Multiplicative (ZMod n), inlHom m n s hs z = h :=
  ⟨normalSubgroupMulEquiv m n s hs ⟨h, hh⟩,
    congrArg Subtype.val ((normalSubgroupMulEquiv m n s hs).symm_apply_apply ⟨h, hh⟩)⟩

private lemma zpow_pow_injective_zmod {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    (k : ℕ) :
    Function.Injective (fun z : Multiplicative (ZMod n) ↦ z ^ (s ^ k)) := by
  intro z₁ z₂ heq
  dsimp only at heq
  apply inlHom_injective m n s hs
  apply zpow_pow_injOn_normalSubgroup k (inlHom_mem_normalSubgroup z₁)
    (inlHom_mem_normalSubgroup z₂)
  change (inlHom m n s hs z₁) ^ (s ^ k) = (inlHom m n s hs z₂) ^ (s ^ k)
  rw [← map_zpow, ← map_zpow, heq]

private lemma card_mulStabilizer_eq_one_of_le {m n : ℕ} {s : ℤ} [NeZero m]
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {S : Finset (Multiplicative (ZMod n))} (hS : S.Nonempty) (hle : #S ≤ m) :
    #S.mulStabilizer = 1 := by
  have hpos : 0 < #S.mulStabilizer := Finset.card_mulStabilizer_pos hS
  by_contra hne1
  let d : ℕ := #S.mulStabilizer
  have hd_le : d ≤ #S := Nat.le_of_dvd hS.card_pos (Finset.card_mulStabilizer_dvd_card hS)
  have hd_nat : d = Nat.card (MulAction.stabilizer (Multiplicative (ZMod n)) S) :=
    Finset.card_mulStabilizer_eq_natCard hS
  have hd_dvd_n : d ∣ n := by
    rw [hd_nat]
    have hdvd := Subgroup.card_subgroup_dvd_card
      (MulAction.stabilizer (Multiplicative (ZMod n)) S)
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hdvd
  let q : ℕ := d.minFac
  have hq : q.Prime := Nat.minFac_prime hne1
  have hqd : q ∣ d := Nat.minFac_dvd d
  have hqn : q ∣ n := dvd_trans hqd hd_dvd_n
  have hm_lt_q : m < q := lt_prime_of_ord_prime hord_q hq hqn
  have hq_le_d : q ≤ d := Nat.le_of_dvd hpos hqd
  omega

private lemma list_prod_nonempty_of_forall {G : Type*} [Group G] [DecidableEq G]
    {Bs : List (Finset G)} (hBs : ∀ B ∈ Bs, B.Nonempty) :
    Bs.prod.Nonempty := by
  induction Bs with
  | nil => simp
  | cons B Bs' ih =>
    rw [List.prod_cons]
    exact (hBs B List.mem_cons_self).mul (ih fun C hC ↦ hBs C (List.mem_cons_of_mem B hC))

private lemma two_mul_length_le_sum_map_card {G : Type*} [CommGroup G] [DecidableEq G]
    {K : Finset G} (hK : K.Nonempty) {Bs : List (Finset G)} (hBs : ∀ B ∈ Bs, #B = 2) :
    2 * Bs.length ≤ (Bs.map fun B ↦ #(B * K)).sum := by
  induction Bs with
  | nil => simp
  | cons B Bs' ih =>
    have hB2 : #B = 2 := hBs B List.mem_cons_self
    have hBs' : ∀ C ∈ Bs', #C = 2 := fun C hC ↦ hBs C (List.mem_cons_of_mem B hC)
    obtain ⟨k, hk⟩ := hK
    have hB_ge : 2 ≤ #(B * K) := by
      calc 2 = #B := hB2.symm
        _ = #(k • B) := (Finset.card_smul_finset k B).symm
        _ ≤ #(B * K) := Finset.card_le_card fun z hz ↦ by
            obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hz
            exact Finset.mem_mul.mpr ⟨b, hb, k, hk, mul_comm b k⟩
    have ih' := ih hBs'
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private lemma card_mul_list_pairs_ge {m n : ℕ} {s : ℤ} [NeZero m]
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {X : Finset (Multiplicative (ZMod n))} (hX : X.Nonempty)
    {Bs : List (Finset (Multiplicative (ZMod n)))} (hBs : ∀ B ∈ Bs, #B = 2)
    (hle : #(X * Bs.prod) ≤ m) :
    #X + Bs.length ≤ #(X * Bs.prod) := by
  have hL_ne : ∀ A ∈ (X :: Bs), A.Nonempty := by
    intro A hA
    rcases List.mem_cons.mp hA with rfl | hB
    · exact hX
    · exact Finset.card_pos.mp (by have := hBs A hB; omega)
  have hprod_ne : (X * Bs.prod).Nonempty := by
    rw [← List.prod_cons]
    exact list_prod_nonempty_of_forall hL_ne
  let K : Finset (Multiplicative (ZMod n)) := (X * Bs.prod).mulStabilizer
  have hK_ne : K.Nonempty := Finset.mulStabilizer_nonempty hprod_ne
  have hstab : #K = 1 := card_mulStabilizer_eq_one_of_le hord_q hprod_ne hle
  have hkneser := Finset.kneser_list_mul (List.cons_ne_nil X Bs) hL_ne
  simp only [List.prod_cons, List.length_cons, Nat.add_sub_cancel] at hkneser
  change ((X :: Bs).map fun A ↦ #(A * K)).sum - Bs.length * #K ≤ #(X * Bs.prod) at hkneser
  rw [hstab, mul_one, List.map_cons, List.sum_cons] at hkneser
  obtain ⟨k, hk⟩ := hK_ne
  have hX_ge : #X ≤ #(X * K) := by
    calc #X = #(k • X) := (Finset.card_smul_finset k X).symm
      _ ≤ #(X * K) := Finset.card_le_card fun z hz ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_smul_finset.mp hz
          exact Finset.mem_mul.mpr ⟨a, ha, k, hk, mul_comm a k⟩
  have hBs_ge : 2 * Bs.length ≤ (Bs.map fun B ↦ #(B * K)).sum :=
    two_mul_length_le_sum_map_card ⟨k, hk⟩ hBs
  omega

private lemma exists_pair_of_nodup_card_two {α : Type*} {A : Multiset α}
    (hnodup : A.Nodup) (hcard : A.card = 2) :
    ∃ g₁ g₂ : α, g₁ ≠ g₂ ∧ A = g₁ ::ₘ g₂ ::ₘ 0 := by
  obtain ⟨g₁, hg₁⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < A.card))
  obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem hg₁
  rw [Multiset.card_cons] at hcard
  obtain ⟨g₂, rfl⟩ := Multiset.card_eq_one.mp (Nat.succ.inj hcard)
  rw [Multiset.nodup_cons, Multiset.mem_singleton] at hnodup
  exact ⟨g₁, g₂, hnodup.1, rfl⟩

private lemma exists_triple_of_nodup_card_three {α : Type*} {A : Multiset α}
    (hnodup : A.Nodup) (hcard : A.card = 3) :
    ∃ g₁ g₂ g₃ : α, g₁ ≠ g₂ ∧ g₁ ≠ g₃ ∧ g₂ ≠ g₃ ∧ A = g₁ ::ₘ g₂ ::ₘ g₃ ::ₘ 0 := by
  obtain ⟨g₁, hg₁⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < A.card))
  obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem hg₁
  rw [Multiset.card_cons] at hcard
  rw [Multiset.nodup_cons] at hnodup
  obtain ⟨g₂, g₃, hg₂₃, rfl⟩ := exists_pair_of_nodup_card_two hnodup.2 (Nat.succ.inj hcard)
  exact ⟨g₁, g₂, g₃, fun h ↦ hnodup.1 (by simp [h]), fun h ↦ hnodup.1 (by simp [h]), hg₂₃, rfl⟩

private lemma exists_tail_coset_finsets {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    (a : ℕ) (As : List (Multiset (BassMetacyclicGroup m n s hs)))
    (hAs_pair : ∀ A ∈ As, A.Nodup ∧ A.card = 2)
    (hAs_coset : ∀ A ∈ As, ∀ g ∈ A,
      ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h) :
    ∃ Bs : List (Finset (Multiplicative (ZMod n))),
      Bs.length = As.length ∧ (∀ B ∈ Bs, #B = 2) ∧
      ∀ c ∈ Bs.prod, ∃ hs_tail : List (BassMetacyclicGroup m n s hs),
        hs_tail.length = As.length ∧
        (∀ h ∈ hs_tail, h ∈ normalSubgroup m n s hs) ∧
        ((hs_tail.map fun h ↦ x m n s hs ^ a * h) :
          Multiset (BassMetacyclicGroup m n s hs)) ≤ As.sum ∧
        inlHom m n s hs c =
          (hs_tail.zipIdx.map fun p ↦ p.1 ^ (s ^ ((As.length - 1 - p.2) * a))).prod := by
  induction As with
  | nil =>
    refine ⟨[], rfl, ?_, ?_⟩
    · intro B hB; cases hB
    · intro c hc
      rw [List.prod_nil, Finset.mem_one] at hc
      subst hc
      refine ⟨[], rfl, ?_, Multiset.zero_le _, map_one _⟩
      intro h hh
      cases hh
  | cons A As' ih =>
    obtain ⟨hA_nodup, hA_card⟩ := hAs_pair A List.mem_cons_self
    obtain ⟨g₀, g₁, hg_ne, hA_eq⟩ := exists_pair_of_nodup_card_two hA_nodup hA_card
    obtain ⟨h₀, hh₀, hg₀_eq⟩ := hAs_coset A List.mem_cons_self g₀
      (by rw [hA_eq]; exact Multiset.mem_cons_self _ _)
    obtain ⟨h₁, hh₁, hg₁_eq⟩ := hAs_coset A List.mem_cons_self g₁
      (by rw [hA_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    obtain ⟨w₀, rfl⟩ := exists_inlHom_eq_of_mem_normalSubgroup hh₀
    obtain ⟨w₁, rfl⟩ := exists_inlHom_eq_of_mem_normalSubgroup hh₁
    have hw_ne : w₀ ≠ w₁ := fun hEq ↦ hg_ne (by rw [hg₀_eq, hg₁_eq, hEq])
    obtain ⟨Bs', hBs'_len, hBs'_card, hBs'_prod⟩ := ih
      (fun C hC ↦ hAs_pair C (List.mem_cons_of_mem A hC))
      (fun C hC ↦ hAs_coset C (List.mem_cons_of_mem A hC))
    let exp : ℕ := As'.length * a
    let B : Finset (Multiplicative (ZMod n)) := {w₀ ^ (s ^ exp), w₁ ^ (s ^ exp)}
    have hB_card : #B = 2 :=
      Finset.card_pair fun hEq ↦ hw_ne (zpow_pow_injective_zmod (hs := hs) exp hEq)
    refine ⟨B :: Bs', by simp [hBs'_len], ?_, ?_⟩
    · intro C hC
      rcases List.mem_cons.mp hC with rfl | hC_tl
      · exact hB_card
      · exact hBs'_card C hC_tl
    · intro c hc
      rw [List.prod_cons, Finset.mem_mul] at hc
      obtain ⟨b, hbB, c', hc'Bs', rfl⟩ := hc
      obtain ⟨hs', hhs'_len, hhs'_mem, hhs'_le, hhs'_eq⟩ := hBs'_prod c' hc'Bs'
      have hb_choice : ∃ w : Multiplicative (ZMod n),
          b = w ^ (s ^ exp) ∧ (x m n s hs ^ a * inlHom m n s hs w) ∈ A := by
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hbB
        rcases hbB with rfl | rfl
        · exact ⟨w₀, rfl, by rw [hA_eq, ← hg₀_eq]; exact Multiset.mem_cons_self _ _⟩
        · exact ⟨w₁, rfl, by
            rw [hA_eq, ← hg₁_eq]
            exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩
      obtain ⟨w, rfl, hwA⟩ := hb_choice
      refine ⟨inlHom m n s hs w :: hs', by simp [hhs'_len], ?_, ?_, ?_⟩
      · intro h hh
        rcases List.mem_cons.mp hh with rfl | hh_tl
        · exact inlHom_mem_normalSubgroup w
        · exact hhs'_mem h hh_tl
      · rw [List.map_cons, ← Multiset.cons_coe, List.sum_cons, ← Multiset.singleton_add]
        exact add_le_add (Multiset.singleton_le.mpr hwA) hhs'_le
      · rw [map_mul, map_zpow, hhs'_eq, List.zipIdx_cons, List.map_cons, List.prod_cons,
          List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.zipIdx_succ, List.map_map]
        congr 3
        funext p
        simp only [Function.comp_apply]
        have hidx : As'.length - (p.2 + 1) = As'.length - 1 - p.2 := by omega
        rw [hidx]

private lemma six_prods_card_two_eq {Z : Type*} [CommGroup Z] [DecidableEq Z]
    {u₁ u₂ u₃ v₁ v₂ v₃ : Z}
    (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃) (hu₂₃ : u₂ ≠ u₃)
    (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (hcard : #({u₁ * v₂, u₁ * v₃, u₂ * v₁, u₂ * v₃, u₃ * v₁, u₃ * v₂} : Finset Z) = 2) :
    ({u₁ * v₂, u₁ * v₃, u₂ * v₁, u₂ * v₃, u₃ * v₁, u₃ * v₂} : Finset Z) =
        {u₁ * v₂, u₂ * v₁} ∧
      u₂ * v₃ = u₁ * v₂ ∧ u₃ * v₁ = u₁ * v₂ ∧
      u₁ * v₃ = u₂ * v₁ ∧ u₃ * v₂ = u₂ * v₁ := by
  set B₁ : Finset Z := {u₁ * v₂, u₁ * v₃, u₂ * v₁, u₂ * v₃, u₃ * v₁, u₃ * v₂}
  have hαβ_ne : u₁ * v₂ ≠ u₁ * v₃ := fun h ↦ hv₂₃ (mul_left_cancel h)
  have hsub : ({u₁ * v₂, u₁ * v₃} : Finset Z) ⊆ B₁ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [B₁]
  have hB₁_eq : ({u₁ * v₂, u₁ * v₃} : Finset Z) = B₁ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hαβ_ne])
  have hmem : ∀ z ∈ B₁, z = u₁ * v₂ ∨ z = u₁ * v₃ := by
    intro z hz
    rw [← hB₁_eq, Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz
  have hu₂v₃ : u₂ * v₃ = u₁ * v₂ := by
    rcases hmem (u₂ * v₃) (by simp [B₁]) with h | h
    · exact h
    · exact absurd (mul_right_cancel h).symm hu₁₂
  have hu₂v₁ : u₂ * v₁ = u₁ * v₃ := by
    rcases hmem (u₂ * v₁) (by simp [B₁]) with h | h
    · exact absurd (mul_left_cancel (h.trans hu₂v₃.symm)) hv₁₃
    · exact h
  have hu₃v₂ : u₃ * v₂ = u₂ * v₁ := by
    rcases hmem (u₃ * v₂) (by simp [B₁]) with h | h
    · exact absurd (mul_right_cancel h).symm hu₁₃
    · exact h.trans hu₂v₁.symm
  have hu₃v₁ : u₃ * v₁ = u₁ * v₂ := by
    rcases hmem (u₃ * v₁) (by simp [B₁]) with h | h
    · exact h
    · exact absurd (mul_right_cancel (h.trans hu₂v₁.symm)).symm hu₂₃
  refine ⟨?_, hu₂v₃, hu₃v₁, hu₂v₁.symm, hu₃v₂⟩
  rw [← hB₁_eq, hu₂v₁]

private lemma m_eq_two_and_s_eq_neg_one_of_triple_eq {m n : ℕ} {s : ℤ} [NeZero m]
    (hm : 2 ≤ m) (hs : (s : ZMod n) ^ m = 1)
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {a : ℕ} (ha : Nat.Coprime a m) {c₁ c₂ c₃ : ZMod n} (hc₁₂ : c₁ ≠ c₂)
    (heq₁ : (s : ZMod n) ^ ((m - 1) * a) * c₂ + (s : ZMod n) ^ ((m - 2) * a) * c₃ =
      (s : ZMod n) ^ ((m - 1) * a) * c₁ + (s : ZMod n) ^ ((m - 2) * a) * c₂)
    (heq₂ : (s : ZMod n) ^ ((m - 1) * a) * c₃ + (s : ZMod n) ^ ((m - 2) * a) * c₂ =
      (s : ZMod n) ^ ((m - 1) * a) * c₂ + (s : ZMod n) ^ ((m - 2) * a) * c₁)
    (heq₃ : (s : ZMod n) ^ ((m - 1) * a) * c₃ + (s : ZMod n) ^ ((m - 2) * a) * c₁ =
      (s : ZMod n) ^ ((m - 1) * a) * c₁ + (s : ZMod n) ^ ((m - 2) * a) * c₂) :
    m = 2 ∧ (s : ZMod n) = -1 ∧ 3 * (c₂ - c₁) = 0 ∧ c₃ - c₁ = -(c₂ - c₁) := by
  set σ : ZMod n := (s : ZMod n)
  have hσ_m1 : σ ^ ((m - 1) * a) * σ ^ (2 * a) = σ ^ a := by
    rw [← pow_add]
    have hexp : (m - 1) * a + 2 * a = m * a + a := by
      have : (m - 1) + 2 = m + 1 := by omega
      calc (m - 1) * a + 2 * a = ((m - 1) + 2) * a := (add_mul _ _ _).symm
        _ = (m + 1) * a := by rw [this]
        _ = m * a + a := by ring
    rw [hexp, pow_add, pow_mul, hs, one_pow, one_mul]
  have hσ_m2 : σ ^ ((m - 2) * a) * σ ^ (2 * a) = 1 := by
    rw [← pow_add]
    have hexp : (m - 2) * a + 2 * a = m * a := by
      have : (m - 2) + 2 = m := by omega
      calc (m - 2) * a + 2 * a = ((m - 2) + 2) * a := (add_mul _ _ _).symm
        _ = m * a := by rw [this]
    rw [hexp, pow_mul, hs, one_pow]
  have hinst₁ : c₃ - c₂ = σ ^ a * (c₁ - c₂) := by
    have hmul := congrArg (· * σ ^ (2 * a)) heq₁
    have hlhs : (σ ^ ((m - 1) * a) * c₂ + σ ^ ((m - 2) * a) * c₃) * σ ^ (2 * a) =
        σ ^ a * c₂ + c₃ := by
      calc (σ ^ ((m - 1) * a) * c₂ + σ ^ ((m - 2) * a) * c₃) * σ ^ (2 * a)
          = (σ ^ ((m - 1) * a) * σ ^ (2 * a)) * c₂ +
              (σ ^ ((m - 2) * a) * σ ^ (2 * a)) * c₃ := by ring
        _ = σ ^ a * c₂ + c₃ := by rw [hσ_m1, hσ_m2, one_mul]
    have hrhs : (σ ^ ((m - 1) * a) * c₁ + σ ^ ((m - 2) * a) * c₂) * σ ^ (2 * a) =
        σ ^ a * c₁ + c₂ := by
      calc (σ ^ ((m - 1) * a) * c₁ + σ ^ ((m - 2) * a) * c₂) * σ ^ (2 * a)
          = (σ ^ ((m - 1) * a) * σ ^ (2 * a)) * c₁ +
              (σ ^ ((m - 2) * a) * σ ^ (2 * a)) * c₂ := by ring
        _ = σ ^ a * c₁ + c₂ := by rw [hσ_m1, hσ_m2, one_mul]
    rw [hlhs, hrhs] at hmul
    linear_combination hmul
  have hinst₂ : c₁ - c₂ = σ ^ a * (c₃ - c₂) := by
    have hmul := congrArg (· * σ ^ (2 * a)) heq₂
    have hlhs : (σ ^ ((m - 1) * a) * c₃ + σ ^ ((m - 2) * a) * c₂) * σ ^ (2 * a) =
        σ ^ a * c₃ + c₂ := by
      calc (σ ^ ((m - 1) * a) * c₃ + σ ^ ((m - 2) * a) * c₂) * σ ^ (2 * a)
          = (σ ^ ((m - 1) * a) * σ ^ (2 * a)) * c₃ +
              (σ ^ ((m - 2) * a) * σ ^ (2 * a)) * c₂ := by ring
        _ = σ ^ a * c₃ + c₂ := by rw [hσ_m1, hσ_m2, one_mul]
    have hrhs : (σ ^ ((m - 1) * a) * c₂ + σ ^ ((m - 2) * a) * c₁) * σ ^ (2 * a) =
        σ ^ a * c₂ + c₁ := by
      calc (σ ^ ((m - 1) * a) * c₂ + σ ^ ((m - 2) * a) * c₁) * σ ^ (2 * a)
          = (σ ^ ((m - 1) * a) * σ ^ (2 * a)) * c₂ +
              (σ ^ ((m - 2) * a) * σ ^ (2 * a)) * c₁ := by ring
        _ = σ ^ a * c₂ + c₁ := by rw [hσ_m1, hσ_m2, one_mul]
    rw [hlhs, hrhs] at hmul
    linear_combination -hmul
  have hzero : (σ ^ (2 * a) - 1) * (c₁ - c₂) = 0 := by
    have hsub : c₁ - c₂ = σ ^ (2 * a) * (c₁ - c₂) := by
      conv_lhs => rw [hinst₂, hinst₁]
      ring
    linear_combination -hsub
  have hdvd_2a : m ∣ 2 * a := by
    by_contra hndvd
    have hndvd_int : ¬ (m : ℤ) ∣ ((2 * a : ℕ) : ℤ) :=
      fun h ↦ hndvd (Int.natCast_dvd_natCast.mp h)
    have hunit := isUnit_zpow_sub_one hs hord_q (2 * a : ℕ) hndvd_int
    rw [zpow_natCast, Units.val_pow_eq_pow_val, val_unitMod] at hunit
    exact hc₁₂ (sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hzero))
  have hm_dvd_2 : m ∣ 2 := ha.symm.dvd_of_dvd_mul_right hdvd_2a
  have hm2 : m = 2 := by
    have := Nat.le_of_dvd (by decide) hm_dvd_2
    omega
  subst hm2
  have hσ_neg : σ = -1 := by
    have hndvd1 : ¬ ((2 : ℕ) : ℤ) ∣ (1 : ℤ) := by decide
    have hunit1 := isUnit_zpow_sub_one hs hord_q 1 hndvd1
    rw [zpow_one, val_unitMod] at hunit1
    have hprod0 : (σ - 1) * (σ + 1) = 0 := by
      calc (σ - 1) * (σ + 1) = σ ^ 2 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hs
    have hplus0 : σ + 1 = 0 := hunit1.mul_right_eq_zero.mp hprod0
    linear_combination hplus0
  have ha_odd : Odd a := by
    rw [Nat.odd_iff]
    by_contra hne
    have hmod : a % 2 = 0 := by omega
    have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero hmod
    have : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd h2a (dvd_refl 2)
    rw [ha.gcd_eq_one] at this
    omega
  have hσa : σ ^ a = -1 := by
    rw [hσ_neg]
    exact ha_odd.neg_one_pow
  have h21 : (2 - 1) * a = a := one_mul a
  have h22 : (2 - 2) * a = 0 := zero_mul a
  rw [h21, h22, hσa, pow_zero, one_mul, one_mul] at heq₁ heq₃
  refine ⟨rfl, hσ_neg, ?_, ?_⟩
  · linear_combination -(heq₁ + heq₃)
  · linear_combination -heq₃

private lemma le_list_sum_of_mem {α : Type*} {A : Multiset α} {As : List (Multiset α)}
    (hA : A ∈ As) : A ≤ As.sum := by
  induction As with
  | nil => cases hA
  | cons C Cs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hA with rfl | htl
    · exact Multiset.le_add_right A Cs.sum
    · exact (ih htl).trans (Multiset.le_add_left Cs.sum C)

private lemma image_mul_tail_subset_subseqProdSetOfCard {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} (hm : 2 ≤ m) {a : ℕ}
    {T₀ A₁ : Multiset (BassMetacyclicGroup m n s hs)}
    {As : List (Multiset (BassMetacyclicGroup m n s hs))}
    (hAs_len : As.length = m - 2) (hT₀_decomp : T₀ = A₁ + As.sum)
    {z₁ z₂ z₃ : Multiplicative (ZMod n)}
    (hA₁_eq : A₁ = (x m n s hs ^ a * inlHom m n s hs z₁) ::ₘ
      (x m n s hs ^ a * inlHom m n s hs z₂) ::ₘ
      (x m n s hs ^ a * inlHom m n s hs z₃) ::ₘ 0)
    {Bs : List (Finset (Multiplicative (ZMod n)))}
    (hBs_prod : ∀ c ∈ Bs.prod, ∃ hs_tail : List (BassMetacyclicGroup m n s hs),
      hs_tail.length = As.length ∧
      (∀ h ∈ hs_tail, h ∈ normalSubgroup m n s hs) ∧
      ((hs_tail.map fun h ↦ x m n s hs ^ a * h) :
        Multiset (BassMetacyclicGroup m n s hs)) ≤ As.sum ∧
      inlHom m n s hs c =
        (hs_tail.zipIdx.map fun p ↦ p.1 ^ (s ^ ((As.length - 1 - p.2) * a))).prod) :
    let u₁ := z₁ ^ (s ^ ((m - 1) * a))
    let u₂ := z₂ ^ (s ^ ((m - 1) * a))
    let u₃ := z₃ ^ (s ^ ((m - 1) * a))
    let v₁ := z₁ ^ (s ^ ((m - 2) * a))
    let v₂ := z₂ ^ (s ^ ((m - 2) * a))
    let v₃ := z₃ ^ (s ^ ((m - 2) * a))
    let B₁ : Finset (Multiplicative (ZMod n)) :=
      {u₁ * v₂, u₁ * v₃, u₂ * v₁, u₂ * v₃, u₃ * v₁, u₃ * v₂}
    inlHom m n s hs '' ((B₁ * Bs.prod : Finset _) : Set _) ⊆ T₀.subseqProdSetOfCard m := by
  intro u₁ u₂ u₃ v₁ v₂ v₃ B₁
  set g₁ := x m n s hs ^ a * inlHom m n s hs z₁
  set g₂ := x m n s hs ^ a * inlHom m n s hs z₂
  set g₃ := x m n s hs ^ a * inlHom m n s hs z₃
  rintro _ ⟨p, hp, rfl⟩
  rw [Finset.mem_coe, Finset.mem_mul] at hp
  obtain ⟨b₁, hb₁, c, hc, rfl⟩ := hp
  obtain ⟨hs_tail, hhs_len, hhs_mem, hhs_le, hhs_eq⟩ := hBs_prod c hc
  have hb₁_pair : ∃ za zb : Multiplicative (ZMod n),
      b₁ = za ^ (s ^ ((m - 1) * a)) * zb ^ (s ^ ((m - 2) * a)) ∧
      ((x m n s hs ^ a * inlHom m n s hs za) ::ₘ
        (x m n s hs ^ a * inlHom m n s hs zb) ::ₘ 0) ≤ A₁ := by
    simp only [B₁, Finset.mem_insert, Finset.mem_singleton] at hb₁
    rcases hb₁ with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨z₁, z₂, rfl, ?_⟩
      rw [hA₁_eq]
      exact Multiset.cons_le_cons g₁ (Multiset.cons_le_cons g₂ (Multiset.zero_le _))
    · refine ⟨z₁, z₃, rfl, ?_⟩
      rw [hA₁_eq]
      exact Multiset.cons_le_cons g₁
        ((Multiset.cons_le_cons g₃ (Multiset.zero_le _)).trans (Multiset.le_cons_self _ g₂))
    · refine ⟨z₂, z₁, rfl, ?_⟩
      have hperm : g₁ ::ₘ g₂ ::ₘ g₃ ::ₘ 0 = g₂ ::ₘ g₁ ::ₘ g₃ ::ₘ 0 := Multiset.cons_swap g₁ g₂ _
      rw [hA₁_eq, hperm]
      exact Multiset.cons_le_cons g₂ (Multiset.cons_le_cons g₁ (Multiset.zero_le _))
    · refine ⟨z₂, z₃, rfl, ?_⟩
      rw [hA₁_eq]
      exact (Multiset.cons_le_cons g₂ (Multiset.cons_le_cons g₃ (Multiset.zero_le _))).trans
        (Multiset.le_cons_self _ g₁)
    · refine ⟨z₃, z₁, rfl, ?_⟩
      have hperm : g₁ ::ₘ g₂ ::ₘ g₃ ::ₘ 0 = g₃ ::ₘ g₁ ::ₘ g₂ ::ₘ 0 := by
        rw [Multiset.cons_swap g₂ g₃, Multiset.cons_swap g₁ g₃]
      rw [hA₁_eq, hperm]
      exact Multiset.cons_le_cons g₃ (Multiset.cons_le_cons g₁ (Multiset.zero_le _))
    · refine ⟨z₃, z₂, rfl, ?_⟩
      have hperm : g₁ ::ₘ g₂ ::ₘ g₃ ::ₘ 0 = g₃ ::ₘ g₂ ::ₘ g₁ ::ₘ 0 := by
        rw [Multiset.cons_swap g₂ g₃, Multiset.cons_swap g₁ g₃, Multiset.cons_swap g₁ g₂]
      rw [hA₁_eq, hperm]
      exact Multiset.cons_le_cons g₃ (Multiset.cons_le_cons g₂ (Multiset.zero_le _))
  obtain ⟨za, zb, rfl, hpair_le⟩ := hb₁_pair
  let Lh : List (BassMetacyclicGroup m n s hs) :=
    inlHom m n s hs za :: inlHom m n s hs zb :: hs_tail
  have hLh_len : Lh.length = m := by
    simp only [Lh, List.length_cons, hhs_len, hAs_len]
    omega
  have hLh_mem : ∀ h ∈ Lh, h ∈ normalSubgroup m n s hs := by
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hh'
    · exact inlHom_mem_normalSubgroup za
    · rcases List.mem_cons.mp hh' with rfl | hh''
      · exact inlHom_mem_normalSubgroup zb
      · exact hhs_mem h hh''
  let Lg : List (BassMetacyclicGroup m n s hs) := Lh.map fun h ↦ x m n s hs ^ a * h
  have hLg_le : (Lg : Multiset (BassMetacyclicGroup m n s hs)) ≤ T₀ := by
    let M_tail : Multiset (BassMetacyclicGroup m n s hs) :=
      (hs_tail.map fun h ↦ x m n s hs ^ a * h : List _)
    have hLg_split : (Lg : Multiset (BassMetacyclicGroup m n s hs)) =
        ((x m n s hs ^ a * inlHom m n s hs za) ::ₘ
          (x m n s hs ^ a * inlHom m n s hs zb) ::ₘ 0) + M_tail := by
      simp [Lg, Lh, M_tail]
    rw [hT₀_decomp, hLg_split]
    exact add_le_add hpair_le hhs_le
  have hLg_card : (Lg : Multiset (BassMetacyclicGroup m n s hs)).card = m := by
    simpa [Lg] using hLh_len
  have hLg_prod : Lg.prod = inlHom m n s hs
      (za ^ (s ^ ((m - 1) * a)) * zb ^ (s ^ ((m - 2) * a)) * c) := by
    rw [prod_coset_list a Lh hLh_mem, hLh_len, pow_mul, x_pow_m, one_pow, one_mul]
    simp only [Lh, List.zipIdx_cons, List.map_cons, List.prod_cons, Nat.sub_zero,
      List.zipIdx_succ, List.map_map]
    have hm2 : m - 1 - 1 = m - 2 := by omega
    rw [hm2, map_mul, map_mul, map_zpow, map_zpow, hhs_eq, mul_assoc]
    congr 4
    funext p
    simp only [Function.comp_apply, hAs_len]
    have hidx : m - 1 - (p.2 + 1 + 1) = m - 2 - 1 - p.2 := by omega
    rw [hidx]
  exact Multiset.mem_subseqProdSetOfCard.mpr
    ⟨(Lg : Multiset _), hLg_le, hLg_card, Lg, rfl, hLg_prod⟩

private lemma zpowers_sdiff_singleton_one_of_cube {G : Type*} [Group G] {h₀ : G}
    (hh₀_ne1 : h₀ ≠ 1) (hh₀_cube : h₀ ^ 3 = 1) :
    ((Subgroup.zpowers h₀ : Subgroup G) : Set G) \ {1} = {h₀, h₀⁻¹} := by
  ext g
  simp only [Set.mem_sdiff, SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_singleton_iff,
    Set.mem_insert_iff]
  constructor
  · rintro ⟨⟨k, hk⟩, hg1⟩
    subst hk
    have hmod0 : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
    have hmod_lt : k % 3 < 3 := Int.emod_lt_of_pos k (by decide)
    set r : ℕ := (k % 3).toNat
    have hr_int : (r : ℤ) = k % 3 := Int.toNat_of_nonneg hmod0
    have hh₀_z3 : h₀ ^ (3 : ℤ) = 1 := by simpa using hh₀_cube
    have hk_eq : h₀ ^ k = h₀ ^ r := by
      conv_lhs => rw [← Int.mul_ediv_add_emod k (3 : ℤ)]
      rw [zpow_add, zpow_mul, hh₀_z3, one_zpow, one_mul, ← hr_int, zpow_natCast]
    rw [hk_eq] at hg1 ⊢
    have hr_lt : r < 3 := by omega
    interval_cases r
    · exact absurd (pow_zero h₀) hg1
    · left; exact pow_one h₀
    · right
      apply mul_left_cancel (a := h₀)
      rw [← pow_succ', hh₀_cube, mul_inv_cancel]
  · rintro (rfl | rfl)
    · exact ⟨⟨1, zpow_one g⟩, hh₀_ne1⟩
    · exact ⟨⟨-1, zpow_neg_one h₀⟩, inv_ne_one.mpr hh₀_ne1⟩

private lemma exists_subgroup_three_subseqProdSetOfCard_two {n : ℕ} {s : ℤ}
    {hs : (s : ZMod n) ^ 2 = 1} (hs_neg : (s : ZMod n) = -1)
    {a : ℕ} (ha : Nat.Coprime a 2)
    {z₁ z₂ z₃ : Multiplicative (ZMod n)}
    (hc₁₂ : Multiplicative.toAdd z₁ ≠ Multiplicative.toAdd z₂)
    (h3d : 3 * (Multiplicative.toAdd z₂ - Multiplicative.toAdd z₁) = 0)
    (hB₁_pair : ({z₁ ^ (s ^ ((2 - 1) * a)) * z₂ ^ (s ^ ((2 - 2) * a)),
      z₁ ^ (s ^ ((2 - 1) * a)) * z₃ ^ (s ^ ((2 - 2) * a)),
      z₂ ^ (s ^ ((2 - 1) * a)) * z₁ ^ (s ^ ((2 - 2) * a)),
      z₂ ^ (s ^ ((2 - 1) * a)) * z₃ ^ (s ^ ((2 - 2) * a)),
      z₃ ^ (s ^ ((2 - 1) * a)) * z₁ ^ (s ^ ((2 - 2) * a)),
      z₃ ^ (s ^ ((2 - 1) * a)) * z₂ ^ (s ^ ((2 - 2) * a))} :
        Finset (Multiplicative (ZMod n))) =
      {z₁ ^ (s ^ ((2 - 1) * a)) * z₂ ^ (s ^ ((2 - 2) * a)),
       z₂ ^ (s ^ ((2 - 1) * a)) * z₁ ^ (s ^ ((2 - 2) * a))})
    {T₀ : Multiset (BassMetacyclicGroup 2 n s hs)} (hT₀_nodup : T₀.Nodup)
    (hT₀_eq : T₀ = (x 2 n s hs ^ a * inlHom 2 n s hs z₁) ::ₘ
      (x 2 n s hs ^ a * inlHom 2 n s hs z₂) ::ₘ
      (x 2 n s hs ^ a * inlHom 2 n s hs z₃) ::ₘ 0) :
    3 ∣ n ∧
      ∃ H : Subgroup (BassMetacyclicGroup 2 n s hs),
        H ≤ normalSubgroup 2 n s hs ∧ Nat.card H = 3 ∧
        T₀.subseqProdSetOfCard 2 = (H : Set (BassMetacyclicGroup 2 n s hs)) \ {1} := by
  let u₁ : Multiplicative (ZMod n) := z₁ ^ (s ^ ((2 - 1) * a))
  let u₂ : Multiplicative (ZMod n) := z₂ ^ (s ^ ((2 - 1) * a))
  let u₃ : Multiplicative (ZMod n) := z₃ ^ (s ^ ((2 - 1) * a))
  let v₁ : Multiplicative (ZMod n) := z₁ ^ (s ^ ((2 - 2) * a))
  let v₂ : Multiplicative (ZMod n) := z₂ ^ (s ^ ((2 - 2) * a))
  let v₃ : Multiplicative (ZMod n) := z₃ ^ (s ^ ((2 - 2) * a))
  let B₁ : Finset (Multiplicative (ZMod n)) :=
    {u₁ * v₂, u₁ * v₃, u₂ * v₁, u₂ * v₃, u₃ * v₁, u₃ * v₂}
  set g₁ := x 2 n s hs ^ a * inlHom 2 n s hs z₁
  set g₂ := x 2 n s hs ^ a * inlHom 2 n s hs z₂
  set g₃ := x 2 n s hs ^ a * inlHom 2 n s hs z₃
  let c₁ : ZMod n := Multiplicative.toAdd z₁
  let c₂ : ZMod n := Multiplicative.toAdd z₂
  have ha_odd : Odd a := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
    have : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd h2a (dvd_refl 2)
    rw [ha.gcd_eq_one] at this
    omega
  have hσa : (s : ZMod n) ^ a = -1 := by rw [hs_neg]; exact ha_odd.neg_one_pow
  have h21 : (2 - 1) * a = a := one_mul a
  have h22 : (2 - 2) * a = 0 := zero_mul a
  have htoAdd_uv : ∀ za zb : Multiplicative (ZMod n),
      Multiplicative.toAdd (za ^ (s ^ ((2 - 1) * a)) * zb ^ (s ^ ((2 - 2) * a))) =
        (s : ZMod n) ^ ((2 - 1) * a) * Multiplicative.toAdd za +
          (s : ZMod n) ^ ((2 - 2) * a) * Multiplicative.toAdd zb := by
    intro za zb
    simp [zsmul_eq_mul]
  let w₀ : Multiplicative (ZMod n) := u₁ * v₂
  have hw₀_toAdd : Multiplicative.toAdd w₀ = c₂ - c₁ := by
    change Multiplicative.toAdd (z₁ ^ (s ^ ((2 - 1) * a)) * z₂ ^ (s ^ ((2 - 2) * a))) = c₂ - c₁
    rw [htoAdd_uv, h21, h22, hσa, pow_zero]
    ring
  have hw₀_inv : u₂ * v₁ = w₀⁻¹ := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_inv, hw₀_toAdd]
    change Multiplicative.toAdd (z₂ ^ (s ^ ((2 - 1) * a)) * z₁ ^ (s ^ ((2 - 2) * a))) = -(c₂ - c₁)
    rw [htoAdd_uv, h21, h22, hσa, pow_zero]
    ring
  have hw₀_ne1 : w₀ ≠ 1 := by
    intro hw1
    have h0 := congrArg Multiplicative.toAdd hw1
    rw [hw₀_toAdd, toAdd_one] at h0
    exact hc₁₂ (sub_eq_zero.mp h0).symm
  have hw₀_cube : w₀ ^ 3 = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, hw₀_toAdd, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat]
    exact h3d
  let h₀ : BassMetacyclicGroup 2 n s hs := inlHom 2 n s hs w₀
  have hh₀_mem : h₀ ∈ normalSubgroup 2 n s hs := inlHom_mem_normalSubgroup w₀
  have hh₀_ne1 : h₀ ≠ 1 := fun h ↦ hw₀_ne1 (inlHom_injective 2 n s hs (h.trans (map_one _).symm))
  have hh₀_cube : h₀ ^ 3 = 1 := by rw [← map_pow, hw₀_cube, map_one]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord_h₀ : orderOf h₀ = 3 := orderOf_eq_prime hh₀_cube hh₀_ne1
  let H : Subgroup (BassMetacyclicGroup 2 n s hs) := Subgroup.zpowers h₀
  have hH_le : H ≤ normalSubgroup 2 n s hs := Subgroup.zpowers_le.mpr hh₀_mem
  have hH_card : Nat.card H = 3 := by rw [Nat.card_zpowers, hord_h₀]
  have h3_dvd_n : 3 ∣ n := by
    have hord_sub : orderOf (⟨h₀, hh₀_mem⟩ : normalSubgroup 2 n s hs) = 3 := by
      rw [← orderOf_injective (normalSubgroup 2 n s hs).subtype
        (normalSubgroup 2 n s hs).subtype_injective]
      exact hord_h₀
    rw [← natCard_normalSubgroup 2 n s hs, ← hord_sub]
    exact orderOf_dvd_natCard _
  refine ⟨h3_dvd_n, H, hH_le, hH_card, ?_⟩
  rw [zpowers_sdiff_singleton_one_of_cube hh₀_ne1 hh₀_cube]
  have hprod_pair : ∀ za zb : Multiplicative (ZMod n),
      (x 2 n s hs ^ a * inlHom 2 n s hs za) * (x 2 n s hs ^ a * inlHom 2 n s hs zb) =
        inlHom 2 n s hs (za ^ (s ^ ((2 - 1) * a)) * zb ^ (s ^ ((2 - 2) * a))) := by
    intro za zb
    have hx2a : x 2 n s hs ^ (2 * a) = 1 := by rw [pow_mul, x_pow_m, one_pow]
    calc (x 2 n s hs ^ a * inlHom 2 n s hs za) * (x 2 n s hs ^ a * inlHom 2 n s hs zb)
        = x 2 n s hs ^ a * (inlHom 2 n s hs za * x 2 n s hs ^ a) * inlHom 2 n s hs zb := by group
      _ = x 2 n s hs ^ a * (x 2 n s hs ^ a * (inlHom 2 n s hs za) ^ (s ^ a)) *
            inlHom 2 n s hs zb := by
          rw [mul_x_pow_eq (inlHom_mem_normalSubgroup za) a]
      _ = x 2 n s hs ^ (2 * a) * ((inlHom 2 n s hs za) ^ (s ^ a) * inlHom 2 n s hs zb) := by
          rw [two_mul, pow_add]; group
      _ = inlHom 2 n s hs (za ^ (s ^ ((2 - 1) * a)) * zb ^ (s ^ ((2 - 2) * a))) := by
          rw [hx2a, one_mul, h21, h22, pow_zero, zpow_one, map_mul, map_zpow]
  ext g
  simp only [Multiset.mem_subseqProdSetOfCard, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨T, hTT₀, hT_card, l, rfl, rfl⟩
    have hl_nodup : l.Nodup := Multiset.coe_nodup.mp (Multiset.nodup_of_le hTT₀ hT₀_nodup)
    have hl_len : l.length = 2 := hT_card
    obtain ⟨p₁, p₂, rfl⟩ := List.length_eq_two.mp hl_len
    have hp_ne : p₁ ≠ p₂ := fun h ↦ (List.nodup_cons.mp hl_nodup).1 (by simp [h])
    have hp₁ : p₁ = g₁ ∨ p₁ = g₂ ∨ p₁ = g₃ := by
      have := Multiset.mem_of_le hTT₀ (Multiset.mem_coe.mpr List.mem_cons_self)
      rw [hT₀_eq] at this
      simpa using this
    have hp₂ : p₂ = g₁ ∨ p₂ = g₂ ∨ p₂ = g₃ := by
      have := Multiset.mem_of_le hTT₀
        (Multiset.mem_coe.mpr (List.mem_cons_of_mem p₁ List.mem_cons_self))
      rw [hT₀_eq] at this
      simpa using this
    simp only [List.prod_cons, List.prod_nil, mul_one]
    have hmem_pair : ∀ u : Multiplicative (ZMod n), u ∈ B₁ →
        inlHom 2 n s hs u = h₀ ∨ inlHom 2 n s hs u = h₀⁻¹ := by
      intro u hu
      change u ∈ ({u₁ * v₂, u₁ * v₃, u₂ * v₁, u₂ * v₃, u₃ * v₁, u₃ * v₂} : Finset _) at hu
      rw [hB₁_pair, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · left; rfl
      · right; rw [hw₀_inv, map_inv]
    rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl
    · exact absurd rfl hp_ne
    · rw [hprod_pair]; exact hmem_pair (u₁ * v₂) (by simp [B₁])
    · rw [hprod_pair]; exact hmem_pair (u₁ * v₃) (by simp [B₁])
    · rw [hprod_pair]; exact hmem_pair (u₂ * v₁) (by simp [B₁])
    · exact absurd rfl hp_ne
    · rw [hprod_pair]; exact hmem_pair (u₂ * v₃) (by simp [B₁])
    · rw [hprod_pair]; exact hmem_pair (u₃ * v₁) (by simp [B₁])
    · rw [hprod_pair]; exact hmem_pair (u₃ * v₂) (by simp [B₁])
    · exact absurd rfl hp_ne
  · rintro (rfl | rfl)
    · refine ⟨g₁ ::ₘ g₂ ::ₘ 0, ?_, by simp, [g₁, g₂], rfl, ?_⟩
      · rw [hT₀_eq]
        exact Multiset.cons_le_cons g₁ (Multiset.cons_le_cons g₂ (Multiset.zero_le _))
      · simp only [List.prod_cons, List.prod_nil, mul_one, g₁, g₂, hprod_pair]
        rfl
    · refine ⟨g₂ ::ₘ g₁ ::ₘ 0, ?_, by simp, [g₂, g₁], rfl, ?_⟩
      · have hperm : g₁ ::ₘ g₂ ::ₘ g₃ ::ₘ 0 = g₂ ::ₘ g₁ ::ₘ g₃ ::ₘ 0 := Multiset.cons_swap g₁ g₂ _
        rw [hT₀_eq, hperm]
        exact Multiset.cons_le_cons g₂ (Multiset.cons_le_cons g₁ (Multiset.zero_le _))
      · simp only [List.prod_cons, List.prod_nil, mul_one, g₁, g₂, hprod_pair]
        change inlHom 2 n s hs (u₂ * v₁) = (inlHom 2 n s hs w₀)⁻¹
        rw [hw₀_inv, map_inv]

/-- **Kneser reduction on a `(2 * m - 1)`-term coset sequence**: if `T₀` is a multiset of
`2 * m - 1` elements (`2 ≤ m`) from a single coset `x ^ a * N` (`Nat.Coprime a m`) with
multiplicities at most `m - 1` and `(T₀.subseqProdSetOfCard m).ncard ≤ m`, then `m = 2`,
`(s : ZMod n) = -1`, `3 ∣ n`, `T₀` is duplicate-free, and `T₀.subseqProdSetOfCard m = H \ {1}`
for a subgroup `H ≤ normalSubgroup m n s hs` of cardinality `3`. -/
theorem eq_two_of_coset_subseqProdSetOfCard_le {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    (hm : 2 ≤ m) {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {a : ℕ} (ha : Nat.Coprime a m)
    {T₀ : Multiset (BassMetacyclicGroup m n s hs)}
    (hcard : T₀.card = 2 * m - 1)
    (hcoset : ∀ g ∈ T₀, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h)
    (hcount : ∀ g, T₀.count g ≤ m - 1)
    (hprod_le : (T₀.subseqProdSetOfCard m).ncard ≤ m) :
    m = 2 ∧ (s : ZMod n) = -1 ∧ 3 ∣ n ∧ T₀.Nodup ∧
      ∃ H : Subgroup (BassMetacyclicGroup m n s hs),
        H ≤ normalSubgroup m n s hs ∧ Nat.card H = 3 ∧
        T₀.subseqProdSetOfCard m = (H : Set (BassMetacyclicGroup m n s hs)) \ {1} := by
  obtain ⟨A₁, As, hA₁_nodup, hA₁_card, hAs_len, hAs_pair, hT₀_decomp⟩ :=
    exists_nodup_triple_add_pairs_of_count_le hm T₀ hcard hcount
  obtain ⟨g₁, g₂, g₃, hg₁₂, hg₁₃, hg₂₃, hA₁_eq⟩ :=
    exists_triple_of_nodup_card_three hA₁_nodup hA₁_card
  have hg_mem_T₀ : ∀ g ∈ A₁, g ∈ T₀ := fun g hg ↦
    Multiset.mem_of_le (by rw [hT₀_decomp]; exact Multiset.le_add_right A₁ As.sum) hg
  obtain ⟨h₁, hh₁, hg₁_eq⟩ := hcoset g₁
    (hg_mem_T₀ g₁ (by rw [hA₁_eq]; exact Multiset.mem_cons_self _ _))
  obtain ⟨h₂, hh₂, hg₂_eq⟩ := hcoset g₂
    (hg_mem_T₀ g₂ (by rw [hA₁_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  obtain ⟨h₃, hh₃, hg₃_eq⟩ := hcoset g₃
    (hg_mem_T₀ g₃ (by
      rw [hA₁_eq]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
  obtain ⟨z₁, hz₁⟩ := exists_inlHom_eq_of_mem_normalSubgroup hh₁
  obtain ⟨z₂, hz₂⟩ := exists_inlHom_eq_of_mem_normalSubgroup hh₂
  obtain ⟨z₃, hz₃⟩ := exists_inlHom_eq_of_mem_normalSubgroup hh₃
  have hz₁₂ : z₁ ≠ z₂ := fun h ↦ hg₁₂ (by rw [hg₁_eq, hg₂_eq, ← hz₁, ← hz₂, h])
  have hz₁₃ : z₁ ≠ z₃ := fun h ↦ hg₁₃ (by rw [hg₁_eq, hg₃_eq, ← hz₁, ← hz₃, h])
  have hz₂₃ : z₂ ≠ z₃ := fun h ↦ hg₂₃ (by rw [hg₂_eq, hg₃_eq, ← hz₂, ← hz₃, h])
  have hA₁_coset : A₁ = (x m n s hs ^ a * inlHom m n s hs z₁) ::ₘ
      (x m n s hs ^ a * inlHom m n s hs z₂) ::ₘ
      (x m n s hs ^ a * inlHom m n s hs z₃) ::ₘ 0 := by
    rw [hA₁_eq, hg₁_eq, hg₂_eq, hg₃_eq, hz₁, hz₂, hz₃]
  let u₁ : Multiplicative (ZMod n) := z₁ ^ (s ^ ((m - 1) * a))
  let u₂ : Multiplicative (ZMod n) := z₂ ^ (s ^ ((m - 1) * a))
  let u₃ : Multiplicative (ZMod n) := z₃ ^ (s ^ ((m - 1) * a))
  let v₁ : Multiplicative (ZMod n) := z₁ ^ (s ^ ((m - 2) * a))
  let v₂ : Multiplicative (ZMod n) := z₂ ^ (s ^ ((m - 2) * a))
  let v₃ : Multiplicative (ZMod n) := z₃ ^ (s ^ ((m - 2) * a))
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hz₁₂ (zpow_pow_injective_zmod (hs := hs) ((m - 1) * a) h)
  have hu₁₃ : u₁ ≠ u₃ := fun h ↦ hz₁₃ (zpow_pow_injective_zmod (hs := hs) ((m - 1) * a) h)
  have hu₂₃ : u₂ ≠ u₃ := fun h ↦ hz₂₃ (zpow_pow_injective_zmod (hs := hs) ((m - 1) * a) h)
  have hv₁₃ : v₁ ≠ v₃ := fun h ↦ hz₁₃ (zpow_pow_injective_zmod (hs := hs) ((m - 2) * a) h)
  have hv₂₃ : v₂ ≠ v₃ := fun h ↦ hz₂₃ (zpow_pow_injective_zmod (hs := hs) ((m - 2) * a) h)
  let B₁ : Finset (Multiplicative (ZMod n)) :=
    {u₁ * v₂, u₁ * v₃, u₂ * v₁, u₂ * v₃, u₃ * v₁, u₃ * v₂}
  have hB₁_ge : 2 ≤ #B₁ := by
    have hne : u₁ * v₂ ≠ u₁ * v₃ := fun h ↦ hv₂₃ (mul_left_cancel h)
    calc 2 = #({u₁ * v₂, u₁ * v₃} : Finset (Multiplicative (ZMod n))) :=
          (Finset.card_pair hne).symm
      _ ≤ #B₁ := Finset.card_le_card fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [B₁]
  have hAs_coset : ∀ A ∈ As, ∀ g ∈ A,
      ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h := by
    intro A hA g hg
    refine hcoset g (Multiset.mem_of_le ?_ hg)
    rw [hT₀_decomp]
    exact (le_list_sum_of_mem hA).trans (Multiset.le_add_left As.sum A₁)
  obtain ⟨Bs, hBs_len, hBs_card, hBs_prod⟩ := exists_tail_coset_finsets a As hAs_pair hAs_coset
  have hsub_P : inlHom m n s hs '' ((B₁ * Bs.prod : Finset _) : Set _) ⊆
      T₀.subseqProdSetOfCard m :=
    image_mul_tail_subset_subseqProdSetOfCard hm hAs_len hT₀_decomp hA₁_coset hBs_prod
  have hfin_G : Finite (BassMetacyclicGroup m n s hs) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card]; exact mul_ne_zero (NeZero.ne m) (NeZero.ne n))
  have hP_le : #(B₁ * Bs.prod) ≤ m := by
    have hncard := Set.ncard_le_ncard hsub_P (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ (inlHom_injective m n s hs), Set.ncard_coe_finset] at hncard
    exact hncard.trans hprod_le
  have hB₁_ne : B₁.Nonempty := Finset.card_pos.mp (by omega)
  have hkneser := card_mul_list_pairs_ge hord_q hB₁_ne hBs_card hP_le
  rw [hBs_len, hAs_len] at hkneser
  have hB₁_card : #B₁ = 2 := by omega
  obtain ⟨hB₁_pair, hu₂v₃, hu₃v₁, -, hu₃v₂⟩ :=
    six_prods_card_two_eq hu₁₂ hu₁₃ hu₂₃ hv₁₃ hv₂₃ hB₁_card
  let c₁ : ZMod n := Multiplicative.toAdd z₁
  let c₂ : ZMod n := Multiplicative.toAdd z₂
  let c₃ : ZMod n := Multiplicative.toAdd z₃
  have hc₁₂ : c₁ ≠ c₂ := fun h ↦ hz₁₂ (Multiplicative.toAdd.injective h)
  have htoAdd_uv : ∀ za zb : Multiplicative (ZMod n),
      Multiplicative.toAdd (za ^ (s ^ ((m - 1) * a)) * zb ^ (s ^ ((m - 2) * a))) =
        (s : ZMod n) ^ ((m - 1) * a) * Multiplicative.toAdd za +
          (s : ZMod n) ^ ((m - 2) * a) * Multiplicative.toAdd zb := by
    intro za zb
    simp [zsmul_eq_mul]
  have heq₁ : (s : ZMod n) ^ ((m - 1) * a) * c₂ + (s : ZMod n) ^ ((m - 2) * a) * c₃ =
      (s : ZMod n) ^ ((m - 1) * a) * c₁ + (s : ZMod n) ^ ((m - 2) * a) * c₂ := by
    have := congrArg Multiplicative.toAdd hu₂v₃
    simpa only [u₁, u₂, v₂, v₃, c₁, c₂, c₃, htoAdd_uv] using this
  have heq₂ : (s : ZMod n) ^ ((m - 1) * a) * c₃ + (s : ZMod n) ^ ((m - 2) * a) * c₂ =
      (s : ZMod n) ^ ((m - 1) * a) * c₂ + (s : ZMod n) ^ ((m - 2) * a) * c₁ := by
    have := congrArg Multiplicative.toAdd hu₃v₂
    simpa only [u₂, u₃, v₁, v₂, c₁, c₂, c₃, htoAdd_uv] using this
  have heq₃ : (s : ZMod n) ^ ((m - 1) * a) * c₃ + (s : ZMod n) ^ ((m - 2) * a) * c₁ =
      (s : ZMod n) ^ ((m - 1) * a) * c₁ + (s : ZMod n) ^ ((m - 2) * a) * c₂ := by
    have := congrArg Multiplicative.toAdd hu₃v₁
    simpa only [u₁, u₃, v₁, v₂, c₁, c₂, c₃, htoAdd_uv] using this
  obtain ⟨hm2, hs_neg, h3d, -⟩ :=
    m_eq_two_and_s_eq_neg_one_of_triple_eq hm hs hord_q ha hc₁₂ heq₁ heq₂ heq₃
  subst hm2
  have hAs_nil : As = [] := List.length_eq_zero_iff.mp (by omega)
  have hT₀_eq_A₁ : T₀ = A₁ := by rw [hT₀_decomp, hAs_nil, List.sum_nil, add_zero]
  have hT₀_nodup : T₀.Nodup := hT₀_eq_A₁ ▸ hA₁_nodup
  obtain ⟨h3_dvd_n, H, hH_le, hH_card, hT₀_pi2⟩ :=
    exists_subgroup_three_subseqProdSetOfCard_two hs_neg ha hc₁₂ h3d hB₁_pair hT₀_nodup
      (hT₀_eq_A₁.trans hA₁_coset)
  exact ⟨rfl, hs_neg, h3_dvd_n, hT₀_nodup, H, hH_le, hH_card, hT₀_pi2⟩

end KneserReduction

/-! ### 3. Eliminating `n > 3` and Unique Coset Witness Identification -/

section Elimination

private lemma exists_submultiset_of_le_card {α : Type*} {S : Multiset α} {k : ℕ}
    (hk : k ≤ S.card) : ∃ T ≤ S, T.card = k := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep S
  have hkl : k ≤ l.length := hk
  exact ⟨(l.take k : List α), Multiset.coe_le.mpr ((List.take_sublist k l).subperm),
    by simp [List.length_take, Nat.min_eq_left hkl]⟩

private lemma unique_subgroup_card_three_of_le_normalSubgroup {m n : ℕ} {s : ℤ}
    [NeZero m] [NeZero n] {hs : (s : ZMod n) ^ m = 1} (hdvd : 3 ∣ n)
    {H₁ H₂ : Subgroup (BassMetacyclicGroup m n s hs)}
    (hH₁ : H₁ ≤ normalSubgroup m n s hs) (hH₂ : H₂ ≤ normalSubgroup m n s hs)
    (hcard₁ : Nat.card H₁ = 3) (hcard₂ : Nat.card H₂ = 3) :
    H₁ = H₂ := by
  obtain ⟨t, ht_eq⟩ := hdvd
  have ht_pos : 0 < t := by
    have hn_pos : 0 < n := NeZero.pos n
    omega
  let I₃ : Finset ℕ := {0, t, 2 * t}
  let S₃ : Finset (BassMetacyclicGroup m n s hs) :=
    I₃.image (fun r : ℕ ↦ inlHom m n s hs (Multiplicative.ofAdd (r : ZMod n)))
  have hS₃_card : #S₃ ≤ 3 := by
    calc #S₃ ≤ #I₃ := Finset.card_image_le
      _ ≤ #({t, 2 * t} : Finset ℕ) + 1 := Finset.card_insert_le _ _
      _ ≤ #({2 * t} : Finset ℕ) + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  have hsub_eq : ∀ H : Subgroup (BassMetacyclicGroup m n s hs),
      H ≤ normalSubgroup m n s hs → Nat.card H = 3 →
      (H : Set (BassMetacyclicGroup m n s hs)) = (S₃ : Set (BassMetacyclicGroup m n s hs)) := by
    intro H hH hcardH
    have hfinH : Finite H := Nat.finite_of_card_ne_zero (by omega)
    have hsub : (H : Set (BassMetacyclicGroup m n s hs)) ⊆ (S₃ : Set _) := by
      intro g hgH
      have hg_cube : g ^ 3 = 1 := by
        have hsub_pow : (⟨g, hgH⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
        rw [hcardH] at hsub_pow
        exact congrArg Subtype.val hsub_pow
      obtain ⟨z, rfl⟩ := exists_inlHom_eq_of_mem_normalSubgroup (hH hgH)
      let c : ZMod n := Multiplicative.toAdd z
      have hz_cube : z ^ 3 = 1 :=
        inlHom_injective m n s hs (by rw [map_pow, hg_cube, map_one])
      have hc3 : 3 * c = 0 := by
        have := congrArg Multiplicative.toAdd hz_cube
        simpa [c, nsmul_eq_mul] using this
      let cv : ℕ := c.val
      have hcast0 : ((3 * cv : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
        exact hc3
      have hn_dvd : n ∣ 3 * cv := (ZMod.natCast_eq_zero_iff (3 * cv) n).mp hcast0
      rw [ht_eq] at hn_dvd
      have ht_dvd : t ∣ cv := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hn_dvd
      obtain ⟨q, hq⟩ := ht_dvd
      have hval_lt : cv < 3 * t := ht_eq ▸ ZMod.val_lt c
      have hq_lt : q < 3 := by nlinarith
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨cv, ?_, ?_⟩
      · simp only [I₃, Finset.mem_insert, Finset.mem_singleton]
        interval_cases q
        · left; omega
        · right; left; omega
        · right; right; omega
      · simp only [cv, ZMod.natCast_zmod_val]
        rfl
    apply Set.eq_of_subset_of_ncard_le hsub
    rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    change #S₃ ≤ Nat.card H
    omega
  exact SetLike.ext' ((hsub_eq H₁ hH₁ hcard₁).trans (hsub_eq H₂ hH₂ hcard₂).symm)

private lemma eq_coset_triple_of_nodup_card_three {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    {hs : (s : ZMod n) ^ m = 1} (hm2 : m = 2) (hn3 : n = 3)
    {a : ℕ} (ha : Nat.Coprime a m)
    {W : Multiset (BassMetacyclicGroup m n s hs)}
    (hW_nodup : W.Nodup) (hW_card : W.card = 3)
    (hcoset : ∀ g ∈ W, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h) :
    W = x m n s hs ::ₘ (x m n s hs * y m n s hs) ::ₘ (x m n s hs * y m n s hs ^ 2) ::ₘ 0 := by
  let gx : BassMetacyclicGroup m n s hs := x m n s hs
  let gy : BassMetacyclicGroup m n s hs := y m n s hs
  have hxa : gx ^ a = gx := by
    have ha_mod : a % 2 = 1 := by
      rw [hm2] at ha
      by_contra hne
      have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
      have : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd h2a (dvd_refl 2)
      rw [ha.gcd_eq_one] at this
      omega
    have hx2 : gx ^ 2 = 1 := hm2 ▸ x_pow_m m n s hs
    conv_lhs => rw [← Nat.div_add_mod a 2]
    rw [pow_add, pow_mul, hx2, one_pow, one_mul, ha_mod, pow_one]
  let C : Multiset (BassMetacyclicGroup m n s hs) :=
    gx ::ₘ (gx * gy) ::ₘ (gx * gy ^ 2) ::ₘ 0
  have hWC : W ≤ C := by
    rw [Multiset.le_iff_subset hW_nodup]
    intro g hgW
    obtain ⟨h, hh, rfl⟩ := hcoset g hgW
    rw [hxa]
    let c : ℕ := (Multiplicative.toAdd h.left).val
    have hc_lt : c < 3 := hn3 ▸ (Multiplicative.toAdd h.left).val_lt
    have hyc : gy ^ c = h := by
      rw [y_pow_eq_inl]
      exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [c]))
        ((mem_normalSubgroup_iff h).mp hh).symm
    rw [← hyc]
    simp only [C, Multiset.mem_cons, Multiset.notMem_zero, or_false]
    interval_cases c
    · left; simp
    · right; left; simp
    · right; right; rfl
  exact Multiset.eq_of_le_of_card_le hWC (by rw [hW_card]; simp)

/-- **Eliminating `n > 3` when `m = 2`**: if `W` is a product-one-free multiset over
`BassMetacyclicGroup 2 n s hs` of cardinality `2 * k + 1` (`1 ≤ k`, `n = 2 * k + 1`) contained in a
single coset `x ^ a * N` (`Nat.Coprime a 2`) such that every `3`-element submultiset `T₀ ≤ W` has
`(T₀.subseqProdSetOfCard 2).ncard ≤ 2`, then `n = 3`, `k = 1`, `(s : ZMod n) = -1`, `W` is
duplicate-free, and `W = {x, x * y, x * y ^ 2}`. -/
theorem eq_three_of_isProdOneFree_coset_two {n : ℕ} {s : ℤ} [NeZero n]
    {hs : (s : ZMod n) ^ 2 = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = 2)
    {a k : ℕ} (ha : Nat.Coprime a 2) (hk : 1 ≤ k) (hn : n = 2 * k + 1)
    {W : Multiset (BassMetacyclicGroup 2 n s hs)}
    (hW : W.IsProdOneFree) (hcard : W.card = 2 * k + 1)
    (hcoset : ∀ g ∈ W, ∃ h ∈ normalSubgroup 2 n s hs, g = x 2 n s hs ^ a * h)
    (hpi2 : ∀ T₀ ≤ W, T₀.card = 3 → (T₀.subseqProdSetOfCard 2).ncard ≤ 2) :
    n = 3 ∧ k = 1 ∧ (s : ZMod n) = -1 ∧ W.Nodup ∧
      W = x 2 n s hs ::ₘ (x 2 n s hs * y 2 n s hs) ::ₘ (x 2 n s hs * y 2 n s hs ^ 2) ::ₘ 0 := by
  have hW_cnt : ∀ g, W.count g ≤ 1 := by
    intro g
    by_cases hgN : g ∈ normalSubgroup 2 n s hs
    · have hg_notW : g ∉ W := by
        intro hgW
        obtain ⟨h, hh, rfl⟩ := hcoset g hgW
        exact notMem_normalSubgroup_of_coset_coprime le_rfl ha hh hgN
      rw [Multiset.count_eq_zero.mpr hg_notW]
      exact Nat.zero_le 1
    · exact count_le_sub_one_of_isProdOneFree_notMem_normalSubgroup hord_q hW hgN
  obtain ⟨T₀, hT₀_le, hT₀_card⟩ := exists_submultiset_of_le_card (S := W) (k := 3) (by omega)
  have hT₀_coset : ∀ g ∈ T₀, ∃ h ∈ normalSubgroup 2 n s hs, g = x 2 n s hs ^ a * h :=
    fun g hg ↦ hcoset g (Multiset.mem_of_le hT₀_le hg)
  have hT₀_cnt : ∀ g, T₀.count g ≤ 2 - 1 :=
    fun g ↦ (Multiset.count_le_of_le g hT₀_le).trans (hW_cnt g)
  obtain ⟨-, hs_neg, h3_dvd_n, -, H₁, hH₁_le, hH₁_card, hT₀_pi2⟩ :=
    eq_two_of_coset_subseqProdSetOfCard_le le_rfl hord_q ha hT₀_card hT₀_coset hT₀_cnt
      (hpi2 T₀ hT₀_le hT₀_card)
  have hn3 : n = 3 := by
    by_contra hne3
    obtain ⟨t, ht⟩ := id h3_dvd_n
    have hW_ge6 : 6 ≤ W.card := by omega
    have hrem_ge3 : 3 ≤ (W - T₀).card := by
      rw [Multiset.card_sub hT₀_le, hT₀_card]
      omega
    obtain ⟨L₀, hL₀_rem, hL₀_card⟩ := exists_submultiset_of_le_card hrem_ge3
    have hTL_le : T₀ + L₀ ≤ W := by
      calc T₀ + L₀ ≤ T₀ + (W - T₀) := add_le_add_right hL₀_rem T₀
        _ = W := add_tsub_cancel_of_le hT₀_le
    have hL₀_le : L₀ ≤ W := (Multiset.le_add_left L₀ T₀).trans hTL_le
    have hL₀_coset : ∀ g ∈ L₀, ∃ h ∈ normalSubgroup 2 n s hs, g = x 2 n s hs ^ a * h :=
      fun g hg ↦ hcoset g (Multiset.mem_of_le hL₀_le hg)
    have hL₀_cnt : ∀ g, L₀.count g ≤ 2 - 1 :=
      fun g ↦ (Multiset.count_le_of_le g hL₀_le).trans (hW_cnt g)
    obtain ⟨-, -, -, -, H₂, hH₂_le, hH₂_card, hL₀_pi2⟩ :=
      eq_two_of_coset_subseqProdSetOfCard_le le_rfl hord_q ha hL₀_card hL₀_coset hL₀_cnt
        (hpi2 L₀ hL₀_le hL₀_card)
    have hH_eq : H₁ = H₂ :=
      unique_subgroup_card_three_of_le_normalSubgroup h3_dvd_n hH₁_le hH₂_le hH₁_card hH₂_card
    have hex_u : ∃ u ∈ H₁, u ≠ 1 := by
      by_contra hall
      push Not at hall
      have hbot : H₁ = ⊥ := by
        ext g
        simp only [Subgroup.mem_bot]
        exact ⟨hall g, fun hg ↦ hg.symm ▸ H₁.one_mem⟩
      rw [hbot, Subgroup.card_bot] at hH₁_card
      omega
    obtain ⟨u, huH₁, hu_ne1⟩ := hex_u
    have hu_mem : u ∈ T₀.subseqProdSet := by
      apply Multiset.subseqProdSetOfCard_subset_subseqProdSet (by decide : 1 ≤ 2)
      rw [hT₀_pi2]
      exact ⟨huH₁, hu_ne1⟩
    have huinv_mem : u⁻¹ ∈ L₀.subseqProdSet := by
      apply Multiset.subseqProdSetOfCard_subset_subseqProdSet (by decide : 1 ≤ 2)
      rw [hL₀_pi2, ← hH_eq]
      exact ⟨H₁.inv_mem huH₁, inv_ne_one.mpr hu_ne1⟩
    have h1_mem : (1 : BassMetacyclicGroup 2 n s hs) ∈ (T₀ + L₀).subseqProdSet := by
      rw [← mul_inv_cancel u]
      exact Multiset.mul_mem_subseqProdSet_add hu_mem huinv_mem
    exact Multiset.isProdOneFree_iff.mp hW (Multiset.subseqProdSet_mono hTL_le h1_mem)
  have hk1 : k = 1 := by omega
  have hW_nodup : W.Nodup := Multiset.nodup_iff_count_le_one.mpr hW_cnt
  have hW_card3 : W.card = 3 := by omega
  exact ⟨hn3, hk1, hs_neg, hW_nodup,
    eq_coset_triple_of_nodup_card_three rfl hn3 ha hW_nodup hW_card3 hcoset⟩

/-- **Combined Kneser coset reduction**: if `W` is a product-one-free multiset over
`BassMetacyclicGroup m n s hs` (`2 ≤ m`) of cardinality `(k + 1) * m - 1` (`1 ≤ k`,
`n = k * m + 1`) contained in a single coset `x ^ a * N` (`Nat.Coprime a m`) such that every
`(2 * m - 1)`-element submultiset `T₀ ≤ W` satisfies `(T₀.subseqProdSetOfCard m).ncard ≤ m`, then
`m = 2`, `n = 3`, `k = 1`, `(s : ZMod n) = -1`, `W` is duplicate-free, and
`W = {x, x * y, x * y ^ 2}`. -/
theorem eq_two_and_three_of_isProdOneFree_coset {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    (hm : 2 ≤ m) {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {a k : ℕ} (ha : Nat.Coprime a m) (hk : 1 ≤ k) (hn : n = k * m + 1)
    {W : Multiset (BassMetacyclicGroup m n s hs)}
    (hW : W.IsProdOneFree) (hcard : W.card = (k + 1) * m - 1)
    (hcoset : ∀ g ∈ W, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h)
    (hpi : ∀ T₀ ≤ W, T₀.card = 2 * m - 1 → (T₀.subseqProdSetOfCard m).ncard ≤ m) :
    m = 2 ∧ n = 3 ∧ k = 1 ∧ (s : ZMod n) = -1 ∧ W.Nodup ∧
      W = x m n s hs ::ₘ (x m n s hs * y m n s hs) ::ₘ (x m n s hs * y m n s hs ^ 2) ::ₘ 0 := by
  have hle_W : 2 * m - 1 ≤ W.card := by
    rw [hcard]
    have : 2 * m ≤ (k + 1) * m := Nat.mul_le_mul_right m (by omega)
    omega
  obtain ⟨T₀, hT₀_le, hT₀_card⟩ := exists_submultiset_of_le_card hle_W
  have hW_cnt : ∀ g, W.count g ≤ m - 1 := by
    intro g
    by_cases hgN : g ∈ normalSubgroup m n s hs
    · have hg_notW : g ∉ W := by
        intro hgW
        obtain ⟨h, hh, rfl⟩ := hcoset g hgW
        exact notMem_normalSubgroup_of_coset_coprime hm ha hh hgN
      rw [Multiset.count_eq_zero.mpr hg_notW]
      exact Nat.zero_le _
    · exact count_le_sub_one_of_isProdOneFree_notMem_normalSubgroup hord_q hW hgN
  have hT₀_coset : ∀ g ∈ T₀, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h :=
    fun g hg ↦ hcoset g (Multiset.mem_of_le hT₀_le hg)
  have hT₀_cnt : ∀ g, T₀.count g ≤ m - 1 :=
    fun g ↦ (Multiset.count_le_of_le g hT₀_le).trans (hW_cnt g)
  obtain ⟨hm2, -, -, -, -⟩ :=
    eq_two_of_coset_subseqProdSetOfCard_le hm hord_q ha hT₀_card hT₀_coset hT₀_cnt
      (hpi T₀ hT₀_le hT₀_card)
  subst hm2
  have hn' : n = 2 * k + 1 := by omega
  have hcard' : W.card = 2 * k + 1 := by omega
  obtain ⟨hn3, hk1, hs_neg, hW_nodup, hW_eq⟩ :=
    eq_three_of_isProdOneFree_coset_two hord_q ha hk hn' hW hcard' hcoset hpi
  exact ⟨rfl, hn3, hk1, hs_neg, hW_nodup, hW_eq⟩

end Elimination

/-! ### 4. Concrete Intended-Domain Non-Vacuity Check on $G_{2,3}$ -/

section WitnessG23

/-- The exceptional coset triple `{x, x * y, x * y ^ 2}` in `G23` is product-one-free. -/
theorem isProdOneFree_G23_coset :
    (x 2 3 (-1) (by decide) ::ₘ
      (x 2 3 (-1) (by decide) * y 2 3 (-1) (by decide)) ::ₘ
      (x 2 3 (-1) (by decide) * y 2 3 (-1) (by decide) ^ 2) ::ₘ 0 :
        Multiset G23).IsProdOneFree := by
  rw [← Multiset.isProdOneFree_map_mulEquiv_iff g23MulEquivDihedralThree]
  simp only [Multiset.map_cons, Multiset.map_zero, map_mul, map_pow,
    g23MulEquivDihedralThree_x, g23MulEquivDihedralThree_y]
  have h1 : DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.r 1 = DihedralGroup.sr 1 := by decide
  have h2 : DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.r 1 ^ 2 = DihedralGroup.sr 2 := by
    decide
  rw [h1, h2]
  exact Multiset.isProdOneFree_dihedral_three_reflections

/-- Intended-domain non-vacuity check on `G23`: the coset triple `{x, x * y, x * y ^ 2}` jointly
satisfies all hypotheses of `eq_two_and_three_of_isProdOneFree_coset` (and
`eq_two_of_coset_subseqProdSetOfCard_le`) with `(m, n, s, a, k) = (2, 3, -1, 1, 1)` and exact
`2`-product cardinality `(W.subseqProdSetOfCard 2).ncard = 2`. -/
theorem witness_G23_coset_reduction :
    ∃ W : Multiset G23,
      W.IsProdOneFree ∧ W.card = 3 ∧
      (∀ g ∈ W, ∃ h : G23, h ∈ normalSubgroup 2 3 (-1) (by decide) ∧
        g = x 2 3 (-1) (by decide) ^ 1 * h) ∧
      (∀ T₀ ≤ W, T₀.card = 3 → (T₀.subseqProdSetOfCard 2).ncard = 2) := by
  have hfin : Finite G23 := Nat.finite_of_card_ne_zero (by rw [nat_card]; decide)
  let gx : G23 := x 2 3 (-1) (by decide)
  let gy : G23 := y 2 3 (-1) (by decide)
  let N : Subgroup G23 := normalSubgroup 2 3 (-1) (by decide)
  let W : Multiset G23 := gx ::ₘ (gx * gy) ::ₘ (gx * gy ^ 2) ::ₘ 0
  have hW_free : W.IsProdOneFree := isProdOneFree_G23_coset
  have hW_coset : ∀ g ∈ W, ∃ h : G23, h ∈ N ∧ g = gx ^ 1 * h := by
    intro g hg
    simp only [W, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨1, N.one_mem, by simp⟩
    · exact ⟨gy, y_mem_normalSubgroup 2 3 (-1) (by decide), by simp⟩
    · exact ⟨gy ^ 2, N.pow_mem (y_mem_normalSubgroup 2 3 (-1) (by decide)) 2, by simp⟩
  have hsub_N : W.subseqProdSetOfCard 2 ⊆ (N : Set G23) \ {1} := by
    intro g hg
    have hg_ne1 : g ≠ 1 := fun h1 ↦
      Multiset.isProdOneFree_iff.mp hW_free
        (Multiset.subseqProdSetOfCard_subset_subseqProdSet (by decide : 1 ≤ 2) W (h1 ▸ hg))
    obtain ⟨T, hTW, hT_card, l, rfl, rfl⟩ := Multiset.mem_subseqProdSetOfCard.mp hg
    have hl_len : l.length = 2 := hT_card
    obtain ⟨p₁, p₂, rfl⟩ := List.length_eq_two.mp hl_len
    obtain ⟨h₁, hh₁, hp₁⟩ :=
      hW_coset p₁ (Multiset.mem_of_le hTW (Multiset.mem_coe.mpr List.mem_cons_self))
    obtain ⟨h₂, hh₂, hp₂⟩ := hW_coset p₂
      (Multiset.mem_of_le hTW
        (Multiset.mem_coe.mpr (List.mem_cons_of_mem p₁ List.mem_cons_self)))
    refine ⟨?_, hg_ne1⟩
    rw [SetLike.mem_coe, ← quotientHom_eq_one_iff, List.prod_cons, List.prod_cons, List.prod_nil,
      mul_one, hp₁, hp₂, pow_one]
    have hq₁ : quotientHom 2 3 (-1) (by decide) h₁ = 1 := (quotientHom_eq_one_iff h₁).mpr hh₁
    have hq₂ : quotientHom 2 3 (-1) (by decide) h₂ = 1 := (quotientHom_eq_one_iff h₂).mpr hh₂
    simp only [map_mul, hq₁, hq₂, mul_one, ← sq]
    rw [← map_pow, x_pow_m, map_one]
  have hN_diff_card : ((N : Set G23) \ {1}).ncard = 2 := by
    have hN_card : (N : Set G23).ncard = 3 := by
      rw [← Nat.card_coe_set_eq]
      exact natCard_normalSubgroup 2 3 (-1) (by decide)
    rw [Set.ncard_sdiff_singleton_of_mem (show (1 : G23) ∈ (N : Set G23) from N.one_mem), hN_card]
  have hpi2_le : (W.subseqProdSetOfCard 2).ncard ≤ 2 :=
    (Set.ncard_le_ncard hsub_N (Set.toFinite _)).trans_eq hN_diff_card
  have hW_cnt : ∀ g, W.count g ≤ 2 - 1 := by
    intro g
    by_cases hgN : g ∈ N
    · have hg_notW : g ∉ W := by
        intro hgW
        obtain ⟨h, hh, rfl⟩ := hW_coset g hgW
        exact notMem_normalSubgroup_of_coset_coprime le_rfl (by decide) hh hgN
      rw [Multiset.count_eq_zero.mpr hg_notW]
      exact Nat.zero_le _
    · exact count_le_sub_one_of_isProdOneFree_notMem_normalSubgroup witness23_orderOf_prime
        hW_free hgN
  obtain ⟨-, -, -, -, H, -, hH_card, hW_pi2⟩ :=
    eq_two_of_coset_subseqProdSetOfCard_le le_rfl witness23_orderOf_prime (by decide)
      (show W.card = 2 * 2 - 1 by simp [W]) hW_coset hW_cnt hpi2_le
  have hpi2_eq : (W.subseqProdSetOfCard 2).ncard = 2 := by
    rw [hW_pi2, Set.ncard_sdiff_singleton_of_mem (show (1 : G23) ∈ (H : Set G23) from H.one_mem),
      ← Nat.card_coe_set_eq]
    change Nat.card H - 1 = 2
    rw [hH_card]
  refine ⟨W, hW_free, by simp [W], hW_coset, fun T₀ hT₀ hT₀_card ↦ ?_⟩
  have hEq : T₀ = W := Multiset.eq_of_le_of_card_le hT₀ (by simp [W, hT₀_card])
  rwa [hEq]

end WitnessG23

end BassMetacyclicGroup

end Papers.arxiv_2502_13409

end
