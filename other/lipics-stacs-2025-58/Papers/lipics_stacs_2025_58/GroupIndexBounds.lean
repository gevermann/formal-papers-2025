module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kawałek and Armin Weiß, "Violating
   Constant Degree Hypothesis Requires Breaking Symmetry", lipics-stacs-2025-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.NormNum.Prime
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Factorial, Imprimitive, and Primitive Permutation-Group Index Bounds

This file provides the permutation-group index bounds underlying Lemma 10 of `lipics-stacs-2025-58`:
- factorial and binomial endpoint estimates (`prod_factorial_le_endpoint_of_all_le`,
  `pow_lt_choose_succ_of_eight_mul_lt`),
- elementary Sylow `p`-subgroup + Jordan prime-cycle + Chebyshev primorial index lower bounds
  (`pow_lt_index_of_isPreprimitive_not_alt`, `list_prod_le_index_of_isPreprimitive_not_alt`) for
  primitive permutation groups not containing `alternatingGroup C`,
- imprimitive block-partition index lower bounds
  (`pow_div_four_le_index_of_isPretransitive_not_isPreprimitive`).
-/

public section

namespace Papers.lipics_stacs_2025_58

section FactorialBounds

private theorem prod_factorial_dvd_factorial_sum {ι : Type*}
    (s : Finset ι) (k : ι → ℕ) :
    (∏ i ∈ s, Nat.factorial (k i)) ∣ Nat.factorial (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Nat.mul_dvd_mul_left _ ih).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (k a) (∑ i ∈ s, k i))

private theorem prod_factorial_le_factorial_sum {ι : Type*}
    (s : Finset ι) (k : ι → ℕ) :
    (∏ i ∈ s, Nat.factorial (k i)) ≤ Nat.factorial (∑ i ∈ s, k i) :=
  Nat.le_of_dvd (Nat.factorial_pos _) (prod_factorial_dvd_factorial_sum s k)

private theorem factorial_mul_factorial_succ_le {n a : ℕ} (ha : 2 * a + 1 ≤ n) :
    Nat.factorial (a + 1) * Nat.factorial (n - (a + 1)) ≤
      Nat.factorial a * Nat.factorial (n - a) := by
  have h1 : n - a = (n - (a + 1)) + 1 := by omega
  rw [Nat.factorial_succ a, h1, Nat.factorial_succ (n - (a + 1))]
  calc
    (a + 1) * Nat.factorial a * Nat.factorial (n - (a + 1))
        ≤ (n - (a + 1) + 1) * Nat.factorial a * Nat.factorial (n - (a + 1)) := by
      gcongr; omega
    _ = Nat.factorial a * ((n - (a + 1) + 1) * Nat.factorial (n - (a + 1))) := by ring

private theorem factorial_mul_factorial_le_of_le_half {n a b : ℕ} (hab : a ≤ b)
    (hb : 2 * b ≤ n) :
    Nat.factorial b * Nat.factorial (n - b) ≤ Nat.factorial a * Nat.factorial (n - a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 2 * (a + k) + 1 ≤ n := by omega
    exact (factorial_mul_factorial_succ_le hk).trans (ih (by omega))

private theorem factorial_mul_factorial_le_endpoint {n a M : ℕ}
    (ha1 : n - M ≤ a) (ha2 : a ≤ M) (hMn : M ≤ n) :
    Nat.factorial a * Nat.factorial (n - a) ≤ Nat.factorial M * Nat.factorial (n - M) := by
  by_cases hhalf : 2 * a ≤ n
  · have h3 : Nat.factorial (n - M) * Nat.factorial (n - (n - M)) =
        Nat.factorial M * Nat.factorial (n - M) := by
      rw [Nat.sub_sub_self hMn, mul_comm]
    rw [← h3]
    exact factorial_mul_factorial_le_of_le_half ha1 hhalf
  · have h1 : n - M ≤ n - a := by omega
    have h2 : 2 * (n - a) ≤ n := by omega
    have h3 : Nat.factorial (n - M) * Nat.factorial (n - (n - M)) =
        Nat.factorial M * Nat.factorial (n - M) := by
      rw [Nat.sub_sub_self hMn, mul_comm]
    have h4 : Nat.factorial (n - a) * Nat.factorial (n - (n - a)) =
        Nat.factorial a * Nat.factorial (n - a) := by
      rw [Nat.sub_sub_self (ha2.trans hMn), mul_comm]
    rw [← h3, ← h4]
    exact factorial_mul_factorial_le_of_le_half h1 h2

private theorem exists_subset_sum_between {ι : Type*}
    (s : Finset ι) (k : ι → ℕ) {B : ℕ} (hB : 0 < B) (hk : ∀ i ∈ s, k i < B)
    (hsum : B ≤ ∑ i ∈ s, k i) :
    ∃ u ⊆ s, B ≤ ∑ i ∈ u, k i ∧ ∑ i ∈ u, k i < 2 * B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty] at hsum
    omega
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum
    by_cases hs : B ≤ ∑ i ∈ s, k i
    · obtain ⟨u, hu, hu1, hu2⟩ :=
        ih (fun i hi ↦ hk i (Finset.mem_insert_of_mem hi)) hs
      exact ⟨u, hu.trans (Finset.subset_insert a s), hu1, hu2⟩
    · refine ⟨insert a s, Finset.Subset.rfl, ?_, ?_⟩
      · rw [Finset.sum_insert ha]; exact hsum
      · have hs_lt : ∑ i ∈ s, k i < B := Nat.lt_of_not_ge hs
        have hka := hk a (Finset.mem_insert_self a s)
        rw [Finset.sum_insert ha]
        omega

theorem prod_factorial_le_endpoint_of_all_le {ι : Type*}
    (s : Finset ι) (k : ι → ℕ) {n M : ℕ} (hsum : ∑ i ∈ s, k i = n)
    (hle : ∀ i ∈ s, k i ≤ M) (hMn : M < n) (hgap : 2 * (n - M) ≤ M) :
    (∏ i ∈ s, Nat.factorial (k i)) ≤ Nat.factorial M * Nat.factorial (n - M) := by
  classical
  by_cases hex : ∃ i ∈ s, n - M ≤ k i
  · obtain ⟨i₀, hi₀, hi₀ge⟩ := hex
    have hprod : ∏ i ∈ s, Nat.factorial (k i) =
        Nat.factorial (k i₀) * ∏ i ∈ s.erase i₀, Nat.factorial (k i) := by
      rw [← Finset.mul_prod_erase s (fun i ↦ Nat.factorial (k i)) hi₀]
    have hrest : ∏ i ∈ s.erase i₀, Nat.factorial (k i) ≤ Nat.factorial (n - k i₀) := by
      have hs : ∑ i ∈ s.erase i₀, k i = n - k i₀ := by
        have h := Finset.add_sum_erase s k hi₀
        omega
      rw [← hs]
      exact prod_factorial_le_factorial_sum _ _
    have h1 := Nat.mul_le_mul_left (Nat.factorial (k i₀)) hrest
    rw [← hprod] at h1
    exact h1.trans (factorial_mul_factorial_le_endpoint hi₀ge (hle i₀ hi₀) hMn.le)
  · have hlt : ∀ i ∈ s, k i < n - M := fun i hi ↦
      lt_of_not_ge fun hge ↦ hex ⟨i, hi, hge⟩
    obtain ⟨u, hu, hu1, hu2⟩ := exists_subset_sum_between s k (by omega) hlt (by omega)
    let a := ∑ i ∈ u, k i
    have haM : a ≤ M := by omega
    have hsplit_prod :
        ∏ i ∈ s, Nat.factorial (k i) =
          (∏ i ∈ u, Nat.factorial (k i)) * (∏ i ∈ s \ u, Nat.factorial (k i)) := by
      rw [← Finset.prod_sdiff hu, mul_comm]
    have hsplit_sum : ∑ i ∈ s \ u, k i = n - a := by
      have h := Finset.sum_sdiff hu (f := k)
      omega
    have hp1 : ∏ i ∈ u, Nat.factorial (k i) ≤ Nat.factorial a :=
      prod_factorial_le_factorial_sum u k
    have hp2 : ∏ i ∈ s \ u, Nat.factorial (k i) ≤ Nat.factorial (n - a) := by
      rw [← hsplit_sum]
      exact prod_factorial_le_factorial_sum (s \ u) k
    rw [hsplit_prod]
    exact (Nat.mul_le_mul hp1 hp2).trans (factorial_mul_factorial_le_endpoint hu1 haM hMn.le)

theorem pow_lt_choose_succ_of_eight_mul_lt {n t : ℕ} (hn : 13 ≤ n) (ht : 8 * t < n) :
    2 ^ t < n.choose (t + 1) := by
  by_cases ht0 : t = 0
  · subst ht0; simpa using by omega
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
  have hstep : ∀ j ≤ t + 1, 4 ^ j * Nat.factorial j ≤ n.descFactorial j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Nat.factorial_succ, Nat.descFactorial_succ]
      have hij := ih (Nat.le_of_succ_le hj)
      have hfac : 4 * (j + 1) ≤ n - j := by omega
      calc
        4 * 4 ^ j * ((j + 1) * Nat.factorial j)
            = (4 * (j + 1)) * (4 ^ j * Nat.factorial j) := by ring
        _ ≤ (n - j) * n.descFactorial j := Nat.mul_le_mul hfac hij
  have hmain := hstep (t + 1) le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (4 ^ (t + 1))] at hmain
  have hpos : 0 < Nat.factorial (t + 1) := Nat.factorial_pos (t + 1)
  have h4 : 4 ^ (t + 1) ≤ n.choose (t + 1) := Nat.le_of_mul_le_mul_left hmain hpos
  have h24 : 2 ^ t < 4 ^ (t + 1) := by
    calc
      2 ^ t < 2 ^ (2 * (t + 1)) := Nat.pow_lt_pow_right (by omega) (by omega)
      _ = (2 ^ 2) ^ (t + 1) := by rw [pow_mul]
      _ = 4 ^ (t + 1) := by norm_num
  exact h24.trans_le h4

private theorem factorial_add_eq_factorial_mul_prod (a b : ℕ) :
    Nat.factorial (a + b) = Nat.factorial a * ∏ j ∈ Finset.Ico 1 (b + 1), (a + j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, ih, show b + 1 + 1 = (b + 1) + 1 from rfl,
      Finset.prod_Ico_succ_top (by omega : 1 ≤ b + 1)]
    ring

private theorem two_pow_mul_factorial_pow_mul_factorial_le (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    2 ^ ((m - 1) * (r - 1)) * Nat.factorial m ^ r * Nat.factorial r ≤ Nat.factorial (m * r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; simp
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hih := ih hr1
    have hprod_ge : ∀ k ≤ m - 1,
        2 ^ k * Nat.factorial k ≤ ∏ j ∈ Finset.Ico 1 (k + 1), (m * r + j) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.prod_Ico_succ_top (by omega), pow_succ', Nat.factorial_succ]
        have hk1 : 2 * (k + 1) ≤ m * r + (k + 1) := by
          have : k + 1 ≤ m := by omega
          have : m ≤ m * r := Nat.le_mul_of_pos_right m hr1
          omega
        calc
          2 * 2 ^ k * ((k + 1) * Nat.factorial k)
              = (2 * (k + 1)) * (2 ^ k * Nat.factorial k) := by ring
          _ ≤ (m * r + (k + 1)) * ∏ j ∈ Finset.Ico 1 (k + 1), (m * r + j) :=
            Nat.mul_le_mul hk1 (ihk (Nat.le_of_succ_le hk))
          _ = (∏ j ∈ Finset.Ico 1 (k + 1), (m * r + j)) * (m * r + (k + 1)) := by ring
    have hfac_split :
        Nat.factorial (m * (r + 1)) =
          Nat.factorial (m * r) * ∏ j ∈ Finset.Ico 1 (m + 1), (m * r + j) := by
      rw [show m * (r + 1) = m * r + m by ring]
      exact factorial_add_eq_factorial_mul_prod (m * r) m
    have hico :
        ∏ j ∈ Finset.Ico 1 (m + 1), (m * r + j) =
          (∏ j ∈ Finset.Ico 1 ((m - 1) + 1), (m * r + j)) * (m * (r + 1)) := by
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
      rw [hm1, Finset.prod_Ico_succ_top (by omega)]
      congr 1
    have hstep_fac :
        2 ^ (m - 1) * Nat.factorial m * (r + 1) ≤
          ∏ j ∈ Finset.Ico 1 (m + 1), (m * r + j) := by
      rw [hico]
      have hm_fac : Nat.factorial m = m * Nat.factorial (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, Nat.factorial_succ]
        congr 1
        exact Nat.sub_add_cancel hm
      calc
        2 ^ (m - 1) * Nat.factorial m * (r + 1)
            = (2 ^ (m - 1) * Nat.factorial (m - 1)) * (m * (r + 1)) := by rw [hm_fac]; ring
        _ ≤ (∏ j ∈ Finset.Ico 1 ((m - 1) + 1), (m * r + j)) * (m * (r + 1)) :=
          Nat.mul_le_mul_right _ (hprod_ge (m - 1) le_rfl)
    have hexp : (m - 1) * r = (m - 1) + (m - 1) * (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr1]
      ring
    rw [hfac_split]
    calc
      2 ^ ((m - 1) * (r + 1 - 1)) * Nat.factorial m ^ (r + 1) * Nat.factorial (r + 1)
          = 2 ^ ((m - 1) * r) * (Nat.factorial m * Nat.factorial m ^ r) *
              ((r + 1) * Nat.factorial r) := by
        rw [Nat.add_sub_cancel, pow_succ', Nat.factorial_succ]
      _ = (2 ^ (m - 1) * Nat.factorial m * (r + 1)) *
            (2 ^ ((m - 1) * (r - 1)) * Nat.factorial m ^ r * Nat.factorial r) := by
        rw [hexp, pow_add]; ring
      _ ≤ (∏ j ∈ Finset.Ico 1 (m + 1), (m * r + j)) * Nat.factorial (m * r) :=
        Nat.mul_le_mul hstep_fac hih
      _ = Nat.factorial (m * r) * ∏ j ∈ Finset.Ico 1 (m + 1), (m * r + j) := mul_comm _ _

end FactorialBounds

section SylowJordan

private theorem multiset_sum_eq_card_mul {s : Multiset ℕ} {p : ℕ}
    (hs : ∀ c ∈ s, c = p) : s.sum = s.card * p := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, hs a (Multiset.mem_cons_self a s),
      ih (fun c hc ↦ hs c (Multiset.mem_cons_of_mem hc)), Nat.add_one_mul, add_comm]

private theorem perm_isCycle_of_orderOf_eq_prime_of_card_support_le
    {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ} (hp : p.Prime)
    {σ : Equiv.Perm α} (hord : orderOf σ = p) (hsupp : σ.support.card ≤ p) :
    σ.IsCycle ∧ σ.support.card = p := by
  have hne : σ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    exact hp.ne_one hord.symm
  have hpos : 0 < σ.cycleType.card := Equiv.Perm.card_cycleType_pos.2 hne
  have hmem_eq : ∀ c ∈ σ.cycleType, c = p := by
    intro c hc
    have h2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
    have hdvd : c ∣ p := by
      rw [← hord, ← Equiv.Perm.lcm_cycleType]
      exact Multiset.dvd_lcm hc
    exact (hp.eq_one_or_self_of_dvd c hdvd).resolve_left (by omega)
  have hsum : σ.cycleType.sum = σ.cycleType.card * p :=
    multiset_sum_eq_card_mul hmem_eq
  have hcard_le : σ.cycleType.card * p ≤ p := by
    rw [← hsum, Equiv.Perm.sum_cycleType]
    exact hsupp
  have hcard_one : σ.cycleType.card = 1 := by
    have : σ.cycleType.card ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa using hcard_le) hp.pos
    omega
  refine ⟨Equiv.Perm.card_cycleType_eq_one.1 hcard_one, ?_⟩
  rw [← Equiv.Perm.sum_cycleType, hsum, hcard_one, one_mul]

private theorem factorization_prime_factorial {p : ℕ} (hp : p.Prime) :
    (Nat.factorial p).factorization p = 1 := by
  have hlt : Nat.log p p < 2 := by
    rw [Nat.log_lt_iff_lt_pow hp.one_lt hp.ne_zero, pow_two]
    nlinarith [hp.two_le]
  rw [Nat.factorization_factorial hp hlt]
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton, pow_one, Nat.div_self hp.pos]

private theorem prime_dvd_index_of_isPreprimitive_not_alt
    {C : Type*} [Fintype C] [DecidableEq C]
    {H : Subgroup (Equiv.Perm C)} [MulAction.IsPreprimitive H C]
    (hnot : ¬ alternatingGroup C ≤ H)
    {p : ℕ} (hp : p.Prime) (hsq : Fintype.card C < p ^ 2)
    (h3 : p + 3 ≤ Fintype.card C) :
    p ∣ H.index := by
  classical
  by_contra hndvd
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p H := (inferInstance : Nonempty (Sylow p H)).some
  let Q : Subgroup (Equiv.Perm C) := (P : Subgroup H).map H.subtype
  have hQ_card : Nat.card Q = Nat.card P :=
    Nat.card_congr (Equiv.Set.imageOfInjOn H.subtype (P : Subgroup H)
      (fun _ _ _ _ h ↦ H.subtype_injective h)).symm
  have hmul : Nat.card H * H.index = Nat.factorial (Fintype.card C) := by
    rw [Subgroup.card_mul_index, Nat.card_perm, Nat.card_eq_fintype_card]
  have hH_fact :
      (Nat.card H).factorization p = (Nat.factorial (Fintype.card C)).factorization p := by
    have hH0 : Nat.card H ≠ 0 := Nat.card_pos.ne'
    have hI0 : H.index ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact (Nat.factorial_ne_zero _) hmul.symm
    have h := congrArg (fun m ↦ m.factorization p) hmul
    rw [Nat.factorization_mul hH0 hI0, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero] at h
    exact h
  let r := Fintype.card C / p
  have hr1 : 1 ≤ r := Nat.div_pos (by omega) hp.pos
  have hrp : r < p := by
    rw [Nat.div_lt_iff_lt_mul hp.pos]
    simpa [pow_two] using hsq
  have hfac_fact : (Nat.factorial (Fintype.card C)).factorization p = r := by
    have hlog : Nat.log p (Fintype.card C) < 2 := by
      rw [Nat.log_lt_iff_lt_pow hp.one_lt (by omega)]
      exact hsq
    rw [Nat.factorization_factorial hp hlog]
    have hico : Finset.Ico 1 2 = {1} := by decide
    rw [hico, Finset.sum_singleton, pow_one]
  have hP_card : Nat.card Q = p ^ r := by
    rw [hQ_card, P.card_eq_multiplicity, hH_fact, hfac_fact]
  have horb_size : ∀ c : C,
      (MulAction.orbit Q c).toFinset.card = 1 ∨ (MulAction.orbit Q c).toFinset.card = p := by
    intro c
    have hdvd : Nat.card (MulAction.orbit Q c) ∣ p ^ r := by
      rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer Q c),
        ← @Subgroup.index_eq_card ↥Q _ (MulAction.stabilizer Q c), ← hP_card]
      exact @Subgroup.index_dvd_card ↥Q _ (MulAction.stabilizer Q c)
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    have hcard_fin : Nat.card (MulAction.orbit Q c) = (MulAction.orbit Q c).toFinset.card := by
      rw [Nat.card_eq_fintype_card, Set.toFinset_card]
    have hle : (MulAction.orbit Q c).toFinset.card ≤ Fintype.card C :=
      Finset.card_le_univ _
    rw [hcard_fin] at ha
    have hapow : p ^ a < p ^ 2 := by omega
    have ha2 : a < 2 := (Nat.pow_lt_pow_iff_right hp.one_lt).1 hapow
    interval_cases a
    · left; simpa using ha
    · right; simpa using ha
  let bigOrbits : Finset (Finset C) :=
    (Finset.univ.image fun c : C ↦ (MulAction.orbit Q c).toFinset).filter fun O ↦ O.card = p
  have hdisj : (bigOrbits : Set (Finset C)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hO₁ hO₂
    obtain ⟨⟨c₁, _, rfl⟩, hc₁⟩ := hO₁
    obtain ⟨⟨c₂, _, rfl⟩, hc₂⟩ := hO₂
    rcases MulAction.orbit.eq_or_disjoint (G := Q) c₁ c₂ with heq | hdisj'
    · exfalso; exact hne (by simpa [Set.toFinset_inj] using heq)
    · rw [Function.onFun, Finset.disjoint_left]
      intro x hx hy
      rw [id_eq, Set.mem_toFinset] at hx hy
      exact Set.disjoint_left.1 hdisj' hx hy
  have hsum_big : bigOrbits.card * p ≤ Fintype.card C := by
    calc
      bigOrbits.card * p = ∑ O ∈ bigOrbits, O.card := by
        rw [Finset.sum_congr rfl fun O hO ↦ (Finset.mem_filter.1 hO).2, Finset.sum_const,
          smul_eq_mul]
      _ = (bigOrbits.biUnion id).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card C := Finset.card_le_univ _
  have hbig_le_r : bigOrbits.card ≤ r := (Nat.le_div_iff_mul_le hp.pos).2 hsum_big
  have horb_inv : ∀ (O : bigOrbits) (g : Q) (x : C),
      x ∈ (O : Finset C) → (g : Equiv.Perm C) x ∈ (O : Finset C) := by
    rintro ⟨O, hO⟩ g x hx
    obtain ⟨hc, _⟩ := Finset.mem_filter.1 hO
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hc
    rw [Set.mem_toFinset] at hx ⊢
    rcases hx with ⟨h, rfl⟩
    exact ⟨g * h, mul_smul _ _ _⟩
  let res (O : bigOrbits) : Q →* Equiv.Perm { x : C // x ∈ (O : Finset C) } :=
    { toFun := fun g ↦
        { toFun := fun x ↦ ⟨(g : Equiv.Perm C) x.1, horb_inv O g x.1 x.2⟩
          invFun := fun x ↦ ⟨(g⁻¹ : Equiv.Perm C) x.1, horb_inv O g⁻¹ x.1 x.2⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simp)
          right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simp) }
      map_one' := by ext ⟨x, _⟩; rfl
      map_mul' := fun g₁ g₂ ↦ by ext ⟨x, _⟩; rfl }
  have hres_card : ∀ O : bigOrbits, Nat.card (res O).range ∣ p := by
    intro O
    have hO_card : Fintype.card { x : C // x ∈ (O : Finset C) } = p := by
      simpa using (Finset.mem_filter.1 O.2).2
    have hdvdQ : Nat.card (res O).range ∣ Nat.card Q := Subgroup.card_range_dvd (res O)
    have hdvdP : Nat.card (res O).range ∣ Nat.factorial p := by
      refine (Subgroup.card_dvd_of_le (le_top : (res O).range ≤ (⊤ : Subgroup _))).trans ?_
      rw [Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card, hO_card]
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).1 (hdvdQ.trans (dvd_of_eq hP_card))
    have hb1 : b ≤ 1 := by
      have hb_dvd : p ^ b ∣ Nat.factorial p := hb ▸ hdvdP
      rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero p),
        factorization_prime_factorial hp] at hb_dvd
      exact hb_dvd
    interval_cases b
    · rw [hb, pow_zero]; exact one_dvd p
    · rw [hb, pow_one]
  let Φ : Q →* ∀ O : bigOrbits, (res O).range :=
    MonoidHom.pi (fun O ↦ (res O).rangeRestrict)
  have hΦ_inj : Function.Injective Φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    ext x
    rcases horb_size x with hx1 | hxp
    · have hmem1 : x ∈ (MulAction.orbit Q x).toFinset :=
        Set.mem_toFinset.2 (MulAction.mem_orbit_self x)
      have hmem2 : (g : Equiv.Perm C) x ∈ (MulAction.orbit Q x).toFinset :=
        Set.mem_toFinset.2 ⟨g, rfl⟩
      exact Finset.card_le_one.1 hx1.le _ hmem2 _ hmem1
    · let O : bigOrbits :=
        ⟨(MulAction.orbit Q x).toFinset,
          Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), hxp⟩⟩
      have hgx :
          (((Φ g O : (res O).range) : Equiv.Perm { y // y ∈ (O : Finset C) })
            ⟨x, Set.mem_toFinset.2 (MulAction.mem_orbit_self x)⟩).1 = x := by
        have h1 := congrArg (fun f : ∀ O : bigOrbits, (res O).range ↦
          ((f O : (res O).range) : Equiv.Perm { y // y ∈ (O : Finset C) })
            ⟨x, Set.mem_toFinset.2 (MulAction.mem_orbit_self x)⟩) hg
        exact congrArg Subtype.val h1
      simpa [Φ, res] using hgx
  have hcod_card : Nat.card (∀ O : bigOrbits, (res O).range) ≤ p ^ bigOrbits.card := by
    rw [Nat.card_pi]
    calc
      ∏ O : bigOrbits, Nat.card (res O).range ≤ ∏ _O : bigOrbits, p :=
        Finset.prod_le_prod fun O _ ↦ Nat.le_of_dvd hp.pos (hres_card O)
      _ = p ^ bigOrbits.card := by simp
  have hQ_le : p ^ r ≤ p ^ bigOrbits.card := by
    have hcard_inj : Nat.card Q ≤ Nat.card (∀ O : bigOrbits, (res O).range) :=
      Nat.card_le_card_of_injective Φ hΦ_inj
    rw [hP_card] at hcard_inj
    exact hcard_inj.trans hcod_card
  have hr_le_big : r ≤ bigOrbits.card := (Nat.pow_le_pow_iff_right hp.one_lt).1 hQ_le
  have hbig_eq_r : bigOrbits.card = r := le_antisymm hbig_le_r hr_le_big
  have hres_eq_p : ∀ O : bigOrbits, Nat.card (res O).range = p := by
    intro O₀
    by_contra hO₀
    have hlt : Nat.card (res O₀).range < p :=
      lt_of_le_of_ne (Nat.le_of_dvd hp.pos (hres_card O₀)) hO₀
    have hprod_lt : ∏ O : bigOrbits, Nat.card (res O).range < p ^ bigOrbits.card := by
      have hpos_prod : 0 < ∏ O ∈ Finset.univ.erase O₀, Nat.card (res O).range :=
        Finset.prod_pos fun _ _ ↦ Nat.card_pos
      have hprod_le : ∏ O ∈ Finset.univ.erase O₀, Nat.card (res O).range ≤
          ∏ _O ∈ Finset.univ.erase O₀, p :=
        Finset.prod_le_prod fun O _ ↦ Nat.le_of_dvd hp.pos (hres_card O)
      calc
        ∏ O : bigOrbits, Nat.card (res O).range
            = Nat.card (res O₀).range *
                ∏ O ∈ Finset.univ.erase O₀, Nat.card (res O).range := by
          rw [← Finset.mul_prod_erase Finset.univ (fun O ↦ Nat.card (res O).range)
            (Finset.mem_univ O₀)]
        _ < p * ∏ O ∈ Finset.univ.erase O₀, Nat.card (res O).range :=
          Nat.mul_lt_mul_of_pos_right hlt hpos_prod
        _ ≤ p * ∏ _O ∈ Finset.univ.erase O₀, p := Nat.mul_le_mul_left p hprod_le
        _ = p ^ bigOrbits.card := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ O₀),
            Finset.card_univ, Fintype.card_coe, ← pow_succ']
          congr 1
          have hpos_big : 0 < bigOrbits.card := by omega
          omega
    rw [← Nat.card_pi, hbig_eq_r, ← hP_card] at hprod_lt
    have hle := Nat.card_le_card_of_injective Φ hΦ_inj
    omega
  have hcard_eq : Nat.card Q = Nat.card (∀ O : bigOrbits, (res O).range) := by
    refine le_antisymm (Nat.card_le_card_of_injective Φ hΦ_inj) ?_
    calc
      Nat.card (∀ O : bigOrbits, (res O).range) ≤ p ^ bigOrbits.card := hcod_card
      _ = Nat.card Q := by rw [hbig_eq_r, hP_card]
  have hΦ_surj : Function.Surjective Φ := by
    have hcard_fin : Fintype.card Q = Fintype.card (∀ O : bigOrbits, (res O).range) := by
      simpa only [Nat.card_eq_fintype_card] using hcard_eq
    exact (Fintype.bijective_iff_injective_and_card Φ).2 ⟨hΦ_inj, hcard_fin⟩ |>.2
  have hbig_ne : bigOrbits.Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨O₀, hO₀⟩ := hbig_ne
  let O₀_sub : bigOrbits := ⟨O₀, hO₀⟩
  have hnontriv : Nontrivial (res O₀_sub).range := by
    rw [← Finite.one_lt_card_iff_nontrivial, hres_eq_p O₀_sub]
    exact hp.one_lt
  obtain ⟨y₀, hy₀⟩ := exists_ne (1 : (res O₀_sub).range)
  let f : ∀ O : bigOrbits, (res O).range := fun O ↦ if h : O = O₀_sub then h ▸ y₀ else 1
  obtain ⟨g, hg⟩ := hΦ_surj f
  let σ : Equiv.Perm C := (g : Equiv.Perm C)
  have hσ_mem : σ ∈ H := by
    obtain ⟨h, _, hh⟩ := g.2
    exact (congrArg (· ∈ H) hh).mp h.2
  have hσ_pow : σ ^ p = 1 := by
    have hfp : f ^ p = 1 := by
      ext1 O
      simp only [Pi.pow_apply, Pi.one_apply, f]
      split_ifs with h
      · subst h
        have hy_pow : y₀ ^ p = 1 := by
          have := pow_card_eq_one (x := y₀)
          rw [← Nat.card_eq_fintype_card, hres_eq_p O₀_sub] at this
          exact this
        exact hy_pow
      · exact one_pow p
    have hΦ_pow : Φ (g ^ p) = 1 := by
      rw [map_pow, hg, hfp]
    have hg_pow : g ^ p = 1 := hΦ_inj (hΦ_pow.trans (map_one Φ).symm)
    exact congrArg (fun z : Q ↦ (z : Equiv.Perm C)) hg_pow
  have hσ_ne : σ ≠ 1 := by
    intro h1
    have hg1 : g = 1 := Subtype.ext h1
    have hf1 : f = 1 := by rw [← hg, hg1, map_one]
    have hy1 : y₀ = 1 := by
      have := congrArg (fun z ↦ z O₀_sub) hf1
      simpa [f] using this
    exact hy₀ hy1
  have hσ_ord : orderOf σ = p := orderOf_eq_prime hσ_pow hσ_ne
  have hσ_supp : σ.support ⊆ O₀ := by
    intro x hx
    rw [Equiv.Perm.mem_support] at hx
    by_contra hxO
    rcases horb_size x with hx1 | hxp
    · have hmem1 : x ∈ (MulAction.orbit Q x).toFinset :=
        Set.mem_toFinset.2 (MulAction.mem_orbit_self x)
      have hmem2 : σ x ∈ (MulAction.orbit Q x).toFinset :=
        Set.mem_toFinset.2 ⟨g, rfl⟩
      exact hx (Finset.card_le_one.1 hx1.le _ hmem2 _ hmem1)
    · let Oₓ : bigOrbits :=
        ⟨(MulAction.orbit Q x).toFinset,
          Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), hxp⟩⟩
      have hneO : Oₓ ≠ O₀_sub := by
        intro heq
        have heq' : Oₓ.1 = O₀ := congrArg Subtype.val heq
        exact hxO (heq' ▸ Set.mem_toFinset.2 (MulAction.mem_orbit_self x))
      have hgx : res Oₓ g = 1 := by
        have h1 := congrArg (fun z ↦ (z Oₓ : (res Oₓ).range).1) hg
        dsimp only [Φ, MonoidHom.pi_apply, MonoidHom.coe_rangeRestrict, f] at h1
        rw [dite_eq_right (fun h ↦ absurd h hneO)] at h1
        exact h1
      have hfix : σ x = x := by
        have h := congrArg (fun p : Equiv.Perm { y // y ∈ Oₓ.1 } ↦
          (p ⟨x, Set.mem_toFinset.2 (MulAction.mem_orbit_self x)⟩).1) hgx
        simpa [res] using h
      exact hx hfix
  have hO₀_card : O₀.card = p := (Finset.mem_filter.1 hO₀).2
  obtain ⟨hcyc, hcard_supp⟩ :=
    perm_isCycle_of_orderOf_eq_prime_of_card_support_le hp hσ_ord
      ((Finset.card_le_card hσ_supp).trans hO₀_card.le)
  have halt : alternatingGroup C ≤ H :=
    TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem
      inferInstance hp (by rwa [Nat.card_eq_fintype_card]) hcyc hcard_supp hσ_mem
  exact hnot halt

private theorem finset_prod_dvd_of_coprime {S : Finset ℕ} {m : ℕ}
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) (hdvd : ∀ p ∈ S, p ∣ m) :
    (∏ p ∈ S, p) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_s : (s : Set ℕ).Pairwise Nat.Coprime :=
      fun x hx y hy hxy ↦ hcop (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hxy
    have hs_dvd : (∏ p ∈ s, p) ∣ m := ih hcop_s (fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp))
    have ha_cop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      exact hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hp) (fun h ↦ ha (h ▸ hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s)) hs_dvd

private theorem prime_window_prod_le_index_of_isPreprimitive_not_alt
    {C : Type*} [Fintype C] [DecidableEq C]
    {H : Subgroup (Equiv.Perm C)} [MulAction.IsPreprimitive H C]
    (hnot : ¬ alternatingGroup C ≤ H) :
    ∏ p ∈ (Finset.Icc 1 (Fintype.card C - 3)).filter
      (fun p ↦ p.Prime ∧ Fintype.card C < p ^ 2), p ≤ H.index := by
  let S := (Finset.Icc 1 (Fintype.card C - 3)).filter
    (fun p ↦ p.Prime ∧ Fintype.card C < p ^ 2)
  have hcop : (S : Set ℕ).Pairwise Nat.Coprime := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact (Nat.coprime_primes hp.2.1 hq.2.1).2 hpq
  have hdvd : (∏ p ∈ S, p) ∣ H.index := by
    refine finset_prod_dvd_of_coprime hcop fun p hp ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have hle : p + 3 ≤ Fintype.card C := by
      have hp2 : 2 ≤ p := hp.2.1.two_le
      omega
    exact prime_dvd_index_of_isPreprimitive_not_alt hnot hp.2.1 hp.2.2 hle
  have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  exact Nat.le_of_dvd hpos hdvd

private theorem list_prod_eq_toFinset_prod {L : List ℕ} (hnodup : L.Nodup) :
    L.prod = ∏ p ∈ L.toFinset, p := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hnodup
    have hna : a ∉ L.toFinset := by simpa [List.mem_toFinset] using hnodup.1
    rw [List.prod_cons, List.toFinset_cons, Finset.prod_insert hna, ih hnodup.2]

theorem list_prod_le_index_of_isPreprimitive_not_alt
    {C : Type*} [Fintype C] [DecidableEq C]
    {H : Subgroup (Equiv.Perm C)} [MulAction.IsPreprimitive H C]
    (hnot : ¬ alternatingGroup C ≤ H)
    (L : List ℕ) (hnodup : L.Nodup)
    (hmem : ∀ p ∈ L, p.Prime ∧ Fintype.card C < p ^ 2 ∧ p + 3 ≤ Fintype.card C) :
    L.prod ≤ H.index := by
  let S := (Finset.Icc 1 (Fintype.card C - 3)).filter
    (fun p ↦ p.Prime ∧ Fintype.card C < p ^ 2)
  have hsub : L.toFinset ⊆ S := by
    intro p hp
    rw [List.mem_toFinset] at hp
    obtain ⟨hp_prime, hsq, h3⟩ := hmem p hp
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp_prime.one_le, by omega⟩, hp_prime, hsq⟩
  have hprod_le : L.prod ≤ ∏ p ∈ S, p := by
    rw [list_prod_eq_toFinset_prod hnodup]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦
      (Finset.mem_filter.1 hp).2.1.one_le
  exact hprod_le.trans (prime_window_prod_le_index_of_isPreprimitive_not_alt hnot)

private theorem list_prod_ge_pow_length (L : List ℕ) {b : ℕ} (hb : ∀ p ∈ L, b ≤ p) :
    b ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (hb x (by simp)) (ih fun p hp ↦ hb p (by simp [hp]))

private theorem prime_window_prod_eq_div_primorial (k : ℕ) (hk : 6 ≤ k) :
    primorial (Nat.sqrt k) *
      ∏ p ∈ (Finset.Icc 1 (k - 3)).filter (fun p ↦ p.Prime ∧ k < p ^ 2), p =
        primorial (k - 3) := by
  let S := (Finset.Icc 1 (k - 3)).filter (fun p ↦ p.Prime ∧ k < p ^ 2)
  let A := (Finset.range (Nat.sqrt k + 1)).filter Nat.Prime
  let B := (Finset.range (k - 3 + 1)).filter Nat.Prime
  have hsqrt_le : Nat.sqrt k ≤ k - 3 := by
    have hsq : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
    have hksub : k - 3 + 3 = k := by omega
    by_cases h3 : Nat.sqrt k ≤ 3
    · omega
    · nlinarith
  have hAB : A ⊆ B := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hS_eq : B \ A = S := by
    ext p
    simp only [B, A, S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hlt, hp⟩, hnot⟩
      have hge : Nat.sqrt k + 1 ≤ p := by
        by_contra hlt2
        exact hnot ⟨by omega, hp⟩
      have hsq : k < p ^ 2 := by
        have h1 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
        have h2 : (Nat.sqrt k + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hge 2
        nlinarith
      exact ⟨⟨hp.one_le, by omega⟩, hp, hsq⟩
    · rintro ⟨⟨_, hle⟩, hp, hsq⟩
      refine ⟨⟨by omega, hp⟩, fun ⟨hlt, _⟩ ↦ ?_⟩
      have hle2 : p ≤ Nat.sqrt k := by omega
      have h2 : p ^ 2 ≤ (Nat.sqrt k) ^ 2 := Nat.pow_le_pow_left hle2 2
      have h3 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
      nlinarith
  calc
    primorial (Nat.sqrt k) * ∏ p ∈ S, p = (∏ p ∈ A, p) * ∏ p ∈ B \ A, p := by
      rw [hS_eq]; rfl
    _ = (∏ p ∈ B \ A, p) * ∏ p ∈ A, p := mul_comm _ _
    _ = ∏ p ∈ B, p := Finset.prod_sdiff hAB
    _ = primorial (k - 3) := rfl

private theorem chebyshev_large_bound (k : ℕ) (hk : 1024 ≤ k) :
    2 ^ (k / 7) < ∏ p ∈ (Finset.Icc 1 (k - 3)).filter (fun p ↦ p.Prime ∧ k < p ^ 2), p := by
  let S := (Finset.Icc 1 (k - 3)).filter (fun p ↦ p.Prime ∧ k < p ^ 2)
  have hprod_pos : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp ↦ (Finset.mem_filter.1 hp).2.1.pos
  have hfac : primorial (Nat.sqrt k) * ∏ p ∈ S, p = primorial (k - 3) :=
    prime_window_prod_eq_div_primorial k (by omega)
  have hlog_eq :
      Real.log ((∏ p ∈ S, p : ℕ) : ℝ) =
        Chebyshev.theta ((k - 3 : ℕ) : ℝ) - Chebyshev.theta ((Nat.sqrt k : ℕ) : ℝ) := by
    have hp1 : (primorial (Nat.sqrt k) : ℝ) ≠ 0 := mod_cast (primorial_pos _).ne'
    have hp2 : ((∏ p ∈ S, p : ℕ) : ℝ) ≠ 0 := mod_cast hprod_pos.ne'
    have hlog1 :
        Chebyshev.theta ((k - 3 : ℕ) : ℝ) = Real.log (primorial (k - 3) : ℝ) := by
      simpa using Chebyshev.theta_eq_log_primorial ((k - 3 : ℕ) : ℝ)
    have hlog2 :
        Chebyshev.theta ((Nat.sqrt k : ℕ) : ℝ) = Real.log (primorial (Nat.sqrt k) : ℝ) := by
      simpa using Chebyshev.theta_eq_log_primorial ((Nat.sqrt k : ℕ) : ℝ)
    rw [hlog1, hlog2, ← hfac, Nat.cast_mul, Real.log_mul hp1 hp2]
    ring
  have hpsi_ge : ((k - 3 : ℕ) : ℝ) * Real.log 2 ≤ Chebyshev.psi ((k - 3 : ℕ) : ℝ) := by
    simpa using Chebyshev.psi_ge_of_seven_le (by omega : 7 ≤ k - 3)
  have hpsi_sub :
      Chebyshev.psi ((k - 3 : ℕ) : ℝ) - Chebyshev.theta ((k - 3 : ℕ) : ℝ) ≤
        3 * (Real.log 4 + 4) * Real.sqrt ((k - 3 : ℕ) : ℝ) := by
    have hm : ∀ m : ℕ, 2 ≤ m →
        Chebyshev.psi (((k - 3 : ℕ) : ℝ) ^ (1 / (m : ℝ))) ≤
          (Real.log 4 + 4) * Real.sqrt ((k - 3 : ℕ) : ℝ) := by
      intro m hm2
      have hk3_ge1 : (1 : ℝ) ≤ ((k - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 3)
      have hexp_le : (1 : ℝ) / (m : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm2)
      calc
        Chebyshev.psi (((k - 3 : ℕ) : ℝ) ^ (1 / (m : ℝ)))
            ≤ (Real.log 4 + 4) * ((k - 3 : ℕ) : ℝ) ^ (1 / (m : ℝ)) :=
          Chebyshev.psi_le_const_mul_self (by positivity)
        _ ≤ (Real.log 4 + 4) * ((k - 3 : ℕ) : ℝ) ^ (1 / (2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk3_ge1 hexp_le) ?_
          positivity
        _ = (Real.log 4 + 4) * Real.sqrt ((k - 3 : ℕ) : ℝ) := by rw [← Real.sqrt_eq_rpow]
    have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi ((k - 3 : ℕ) : ℝ)
    have h2 := hm 2 le_rfl
    have h3 := hm 3 (by omega)
    have h5 := hm 5 (by omega)
    simp only [one_div] at h2 h3 h5
    linarith
  have hsqrt_le_k : Real.sqrt ((k - 3 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.sub_le k 3
  have htheta_sqrt :
      Chebyshev.theta ((Nat.sqrt k : ℕ) : ℝ) ≤ Real.log 4 * Real.sqrt (k : ℝ) := by
    have h1 := Chebyshev.theta_le_log4_mul_x (x := (Nat.sqrt k : ℝ)) (by positivity)
    have h2 : ((Nat.sqrt k : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hsq : Nat.sqrt k ^ 2 ≤ k := by
        rw [sq]
        exact Nat.sqrt_le k
      exact_mod_cast hsq
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.log_nonneg (by norm_num)))
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (0.694 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hsqrt32 : (32 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast (show 32 ^ 2 ≤ k by omega)
  have hdiv_le : ((k / 7 : ℕ) : ℝ) ≤ (k : ℝ) / 7 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self k 7
  have hmain_real : Real.log ((2 ^ (k / 7) : ℕ) : ℝ) < Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [hlog_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have h1 : ((k / 7 : ℕ) : ℝ) * Real.log 2 ≤ ((k : ℝ) / 7) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hdiv_le (Real.log_nonneg (by norm_num))
    have hkm3 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hsq_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hslack :
        ((k : ℝ) / 7) * Real.log 2 <
          ((k : ℝ) - 3) * Real.log 2 - (3 * (Real.log 4 + 4) + Real.log 4) * Real.sqrt (k : ℝ) := by
      rw [hlog4]
      nlinarith [hlog2_lo, hlog2_hi, hsqrt32, hsq_sq]
    nlinarith [hpsi_ge, hpsi_sub, htheta_sqrt, hsqrt_le_k, hkm3]
  have hpow_pos : (0 : ℝ) < ((2 ^ (k / 7) : ℕ) : ℝ) := by positivity
  exact_mod_cast (Real.log_lt_log_iff hpow_pos (by exact_mod_cast hprod_pos)).1 hmain_real

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (a < b) && strictlyInc (b :: xs)

private theorem lt_of_strictlyInc : ∀ {a : ℕ} {ys : List ℕ},
    strictlyInc (a :: ys) = true → ∀ x ∈ ys, a < x
  | a, [], _, _, hx => by cases hx
  | a, b :: xs, h, x, hx => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hx with rfl | hmem
    · exact h.1
    · exact lt_trans h.1 (lt_of_strictlyInc h.2 x hmem)

private theorem nodup_of_strictlyInc : ∀ L : List ℕ, strictlyInc L = true → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: xs, h => by
    have h' := h
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h'
    refine List.nodup_cons.2 ⟨fun hmem ↦ ?_, nodup_of_strictlyInc (b :: xs) h'.2⟩
    exact lt_irrefl a (lt_of_strictlyInc h a hmem)

theorem pow_lt_index_of_isPreprimitive_not_alt
    {C : Type*} [Fintype C] [DecidableEq C]
    {H : Subgroup (Equiv.Perm C)} [MulAction.IsPreprimitive H C]
    (hnot : ¬ alternatingGroup C ≤ H) (hk : 12 ≤ Fintype.card C) :
    2 ^ (Fintype.card C / 7) < H.index := by
  let k := Fintype.card C
  by_cases h1 : k ≤ 23
  · have hprod := list_prod_le_index_of_isPreprimitive_not_alt hnot [5, 7] (by decide)
      (fun p hp ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> refine ⟨by decide, by nlinarith, by omega⟩)
    have hlt : 2 ^ (k / 7) < ([5, 7] : List ℕ).prod := by
      have : k / 7 ≤ 3 := by omega
      calc
        2 ^ (k / 7) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) this
        _ < ([5, 7] : List ℕ).prod := by decide
    exact hlt.trans_le hprod
  by_cases h2 : k ≤ 47
  · have hprod := list_prod_le_index_of_isPreprimitive_not_alt hnot [7, 11, 13] (by decide)
      (fun p hp ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> refine ⟨by decide, by nlinarith, by omega⟩)
    have hlt : 2 ^ (k / 7) < ([7, 11, 13] : List ℕ).prod := by
      have : k / 7 ≤ 6 := by omega
      calc
        2 ^ (k / 7) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) this
        _ < ([7, 11, 13] : List ℕ).prod := by decide
    exact hlt.trans_le hprod
  by_cases h3 : k ≤ 119
  · have hprod := list_prod_le_index_of_isPreprimitive_not_alt hnot [11, 13, 17, 19, 23]
      (by decide) (fun p hp ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by nlinarith, by omega⟩)
    have hlt : 2 ^ (k / 7) < ([11, 13, 17, 19, 23] : List ℕ).prod := by
      have : k / 7 ≤ 17 := by omega
      calc
        2 ^ (k / 7) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) this
        _ < ([11, 13, 17, 19, 23] : List ℕ).prod := by decide
    exact hlt.trans_le hprod
  by_cases h4 : k ≤ 360
  · let L : List ℕ := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]
    have hinc : strictlyInc L = true := by decide
    have hlen : L.length = 14 := by decide
    have hprimes : ∀ p ∈ L, p.Prime ∧ 19 ≤ p ∧ p ≤ 73 := by
      intro p hp
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;>
        exact ⟨by norm_num, by omega, by omega⟩
    have hprod := list_prod_le_index_of_isPreprimitive_not_alt hnot L (nodup_of_strictlyInc L hinc)
      fun p hp ↦ by
        obtain ⟨hp1, hp2, hp3⟩ := hprimes p hp
        exact ⟨hp1, by nlinarith, by omega⟩
    have hpow := list_prod_ge_pow_length L (b := 16) fun p hp ↦ by
      have := (hprimes p hp).2.1; omega
    rw [hlen] at hpow
    have hlt : 2 ^ (k / 7) < 16 ^ 14 := by
      have : k / 7 ≤ 51 := by omega
      calc
        2 ^ (k / 7) ≤ 2 ^ 51 := Nat.pow_le_pow_right (by omega) this
        _ < 16 ^ 14 := by decide
    exact hlt.trans_le (hpow.trans hprod)
  by_cases h5 : k ≤ 1023
  · let L : List ℕ :=
      [37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
       103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]
    have hinc : strictlyInc L = true := by decide
    have hlen : L.length = 30 := by decide
    have hprimes : ∀ p ∈ L, p.Prime ∧ 37 ≤ p ∧ p ≤ 179 := by
      intro p hp
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by norm_num, by omega, by omega⟩
    have hprod := list_prod_le_index_of_isPreprimitive_not_alt hnot L (nodup_of_strictlyInc L hinc)
      fun p hp ↦ by
        obtain ⟨hp1, hp2, hp3⟩ := hprimes p hp
        exact ⟨hp1, by nlinarith, by omega⟩
    have hpow := list_prod_ge_pow_length L (b := 32) fun p hp ↦ by
      have := (hprimes p hp).2.1; omega
    rw [hlen] at hpow
    have hlt : 2 ^ (k / 7) < 32 ^ 30 := by
      have : k / 7 ≤ 146 := by omega
      calc
        2 ^ (k / 7) ≤ 2 ^ 146 := Nat.pow_le_pow_right (by omega) this
        _ < 32 ^ 30 := by decide
    exact hlt.trans_le (hpow.trans hprod)
  exact (chebyshev_large_bound k (by omega)).trans_le
    (prime_window_prod_le_index_of_isPreprimitive_not_alt hnot)

end SylowJordan

section ImprimitiveBounds

open scoped Pointwise

theorem pow_div_four_le_index_of_isPretransitive_not_isPreprimitive
    {C : Type*} [Fintype C]
    {H : Subgroup (Equiv.Perm C)} [MulAction.IsPretransitive H C]
    (hnp : ¬ MulAction.IsPreprimitive H C) :
    2 ^ (Fintype.card C / 4) ≤ H.index ∧
      (∀ t : ℕ, 4 * t < Fintype.card C → Fintype.card C ≥ 2 →
        ∃ m r : ℕ, 2 ≤ m ∧ 2 ≤ r ∧ m * r = Fintype.card C ∧
          2 ^ ((m - 1) * (r - 1)) ≤ H.index) := by
  classical
  have hblock : ∃ B : Set C, MulAction.IsBlock H B ∧ ¬ B.Subsingleton ∧ B ≠ Set.univ := by
    by_contra hex
    apply hnp
    refine ⟨fun {B} hB ↦ ?_⟩
    by_cases hsub : B.Subsingleton
    · exact Or.inl hsub
    · by_cases huniv : B = Set.univ
      · exact Or.inr huniv
      · exact False.elim (hex ⟨B, hB, hsub, huniv⟩)
  obtain ⟨B, hB, hB_ns, hB_ne_univ⟩ := hblock
  have hB_ne : B.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hB_ns (h ▸ Set.subsingleton_empty)
  let m := B.ncard
  let O := MulAction.orbit H B
  let r := O.ncard
  have hmr : m * r = Fintype.card C := by
    have h1 := hB.ncard_block_mul_ncard_orbit_eq hB_ne
    rwa [Nat.card_eq_fintype_card] at h1
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : B.ncard ≤ 1 := by omega
    rw [Set.ncard_le_one_iff] at hm1
    exact hB_ns fun x hx y hy ↦ hm1 hx hy
  have hr2 : 2 ≤ r := by
    by_contra hr_lt
    have hr0 : r ≠ 0 := by
      have hneO : O.Nonempty := ⟨B, MulAction.mem_orbit_self B⟩
      exact (Set.ncard_pos).2 hneO |>.ne'
    have hr1 : r = 1 := by omega
    have hcard_univ : Nat.card C ≤ B.ncard := by
      have h1 : B.ncard = Nat.card C := by
        simpa [m, r, hr1] using hmr
      omega
    have huniv_ncard : (Set.univ : Set C).ncard ≤ B.ncard := by
      rw [Set.ncard_univ]
      exact hcard_univ
    exact hB_ne_univ (Set.eq_of_subset_of_ncard_le (Set.subset_univ B) huniv_ncard)
  have hO_inv : ∀ (g : H) (B' : O), g • B'.1 ∈ O := by
    rintro g ⟨B', hB'⟩
    rcases hB' with ⟨h, rfl⟩
    exact ⟨g * h, mul_smul _ _ _⟩
  let φ : H →* Equiv.Perm O :=
    { toFun := fun g ↦
        { toFun := fun B' ↦ ⟨g • B'.1, hO_inv g B'⟩
          invFun := fun B' ↦ ⟨g⁻¹ • B'.1, hO_inv g⁻¹ B'⟩
          left_inv := fun ⟨B', _⟩ ↦ Subtype.ext (inv_smul_smul g B')
          right_inv := fun ⟨B', _⟩ ↦ Subtype.ext (smul_inv_smul g B') }
      map_one' := by ext ⟨B', _⟩; simp
      map_mul' := fun g₁ g₂ ↦ by ext ⟨B', _⟩; simp [mul_smul] }
  have hker_inv : ∀ (g : φ.ker) (B' : O) (x : C), x ∈ B'.1 → (g.1 : Equiv.Perm C) x ∈ B'.1 := by
    intro g B' x hx
    have hgB : g.1 • B'.1 = B'.1 := by
      have h := congrArg (fun p : Equiv.Perm O ↦ (p B').1) (MonoidHom.mem_ker.1 g.2)
      simpa [φ] using h
    rw [← hgB]
    exact Set.smul_mem_smul_set hx
  let ψ : φ.ker →* ∀ B' : O, Equiv.Perm B'.1 :=
    { toFun := fun g B' ↦
        { toFun := fun x ↦ ⟨(g.1 : Equiv.Perm C) x.1, hker_inv g B' x.1 x.2⟩
          invFun := fun x ↦ ⟨(g.1⁻¹ : Equiv.Perm C) x.1, hker_inv g⁻¹ B' x.1 x.2⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simp)
          right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simp) }
      map_one' := by ext B' ⟨x, _⟩; rfl
      map_mul' := fun g₁ g₂ ↦ by ext B' ⟨x, _⟩; rfl }
  have hψ_inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    ext x
    obtain ⟨b, hb⟩ := hB_ne
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H b x
    let B' : O := ⟨h • B, MulAction.mem_orbit B h⟩
    have hxB : x ∈ B'.1 := Set.mem_smul_set.2 ⟨b, hb, hh⟩
    have hgx := congrArg (fun f ↦ ((f B') ⟨x, hxB⟩).1) hg
    simpa [ψ] using hgx
  have hblock_card : ∀ B' : O, Nat.card B'.1 = m := by
    rintro ⟨B', h, rfl⟩
    change Nat.card (h • B : Set C) = B.ncard
    have hsm : (h • B).ncard = B.ncard := by
      rw [← Set.image_smul]
      exact Set.ncard_image_of_injective B (MulAction.injective h)
    rw [Nat.card_coe_set_eq, hsm]
  have hker_le : Nat.card φ.ker ≤ Nat.factorial m ^ r := by
    have h1 := Nat.card_le_card_of_injective ψ hψ_inj
    rw [Nat.card_pi] at h1
    have h2 : ∏ B' : O, Nat.card (Equiv.Perm B'.1) = Nat.factorial m ^ r := by
      calc
        ∏ B' : O, Nat.card (Equiv.Perm B'.1)
            = ∏ B' : O, Nat.factorial m := by
          refine Finset.prod_congr rfl fun B' _ ↦ ?_
          rw [Nat.card_perm, hblock_card B']
        _ = Nat.factorial m ^ Fintype.card O := by simp
        _ = Nat.factorial m ^ r := by
          congr 1
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact h1.trans_eq h2
  have hrange_le : Nat.card φ.range ≤ Nat.factorial r := by
    have h1 : Nat.card φ.range ≤ Nat.card (Equiv.Perm O) := by
      simpa [Subgroup.card_top] using
        (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le (le_top : φ.range ≤ (⊤ : Subgroup _))))
    rw [Nat.card_perm, Nat.card_coe_set_eq] at h1
    exact h1
  have hH_le : Nat.card H ≤ Nat.factorial m ^ r * Nat.factorial r := by
    have hmul := Subgroup.card_ker_mul_card_range φ
    rw [← hmul]
    exact Nat.mul_le_mul hker_le hrange_le
  have hidx_ge : 2 ^ ((m - 1) * (r - 1)) ≤ H.index := by
    have hperm : Nat.card H * H.index = Nat.factorial (m * r) := by
      rw [Subgroup.card_mul_index, Nat.card_perm, Nat.card_eq_fintype_card, hmr]
    have hpow := two_pow_mul_factorial_pow_mul_factorial_le m r (by omega) (by omega)
    have h1 : Nat.card H * 2 ^ ((m - 1) * (r - 1)) ≤ Nat.card H * H.index := by
      calc
        Nat.card H * 2 ^ ((m - 1) * (r - 1))
            ≤ (Nat.factorial m ^ r * Nat.factorial r) * 2 ^ ((m - 1) * (r - 1)) :=
          Nat.mul_le_mul_right _ hH_le
        _ = 2 ^ ((m - 1) * (r - 1)) * Nat.factorial m ^ r * Nat.factorial r := by ring
        _ ≤ Nat.factorial (m * r) := hpow
        _ = Nat.card H * H.index := hperm.symm
    exact Nat.le_of_mul_le_mul_left h1 Nat.card_pos
  have hmr4 : Fintype.card C ≤ 4 * ((m - 1) * (r - 1)) := by
    have h2m : m ≤ 2 * (m - 1) := by omega
    have h2r : r ≤ 2 * (r - 1) := by omega
    calc
      Fintype.card C = m * r := hmr.symm
      _ ≤ (2 * (m - 1)) * (2 * (r - 1)) := Nat.mul_le_mul h2m h2r
      _ = 4 * ((m - 1) * (r - 1)) := by ring
  refine ⟨?_, fun _ _ _ ↦ ⟨m, r, hm2, hr2, hmr, hidx_ge⟩⟩
  have hdiv : Fintype.card C / 4 ≤ (m - 1) * (r - 1) := by omega
  exact (Nat.pow_le_pow_right (by omega) hdiv).trans hidx_ge

end ImprimitiveBounds

end Papers.lipics_stacs_2025_58
