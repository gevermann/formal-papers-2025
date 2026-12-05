module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnathan Cai, Ryan Diehl, William Gasarch,
   Ian Kim, Rohan Sinha, "Estimating the Number of Primes In Unusual Domains",
   arXiv:2510.15255 (v1), https://arxiv.org/abs/2510.15255. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2510_15255.CongruenceMonoid

import PaperLib.NumberTheory.SelbergDelange.Applications
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Asymptotics of Congruence-Monoid Primes and Disproof of Open Problem 1

This module proves the prime-factor multiplicity bound $\Omega(p) \le d$ for
$\mathbb{A}_d$-primes, deduces the exact $d = 2$ asymptotic
$\pi_2(\lfloor x \rfloor) \sim x / \ln x$ from the Prime Number Theorem, and refutes Open
Problem 1 for every $d \ge 2$ from Johnathan Cai, Ryan Diehl, William Gasarch, Ian Kim, and
Rohan Sinha, "Estimating the Number of Primes In Unusual Domains" (`arXiv:2510.15255v1`,
`modprimes.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.15255».cardFactors_le_of_isCongruenceMonoidPrime`: every $\mathbb{A}_d$-prime
  for $d \ge 2$ satisfies $\Omega(p) \le d$.
- `Papers.«arxiv-2510.15255».isCongruenceMonoidPrime_two_iff`,
  `Papers.«arxiv-2510.15255».congruencePrimeCount_two_eq_primeCounting_sub`,
  `Papers.«arxiv-2510.15255».nat_primeCounting_isEquivalent`,
  `Papers.«arxiv-2510.15255».congruencePrimeCount_two_isEquivalent`: exact characterization of
  $\mathbb{A}_2$-primes as odd rational primes, $\pi_2(n) = \pi(n) - 1$ for $n \ge 2$, and the
  replacement asymptotic $\pi_2(\lfloor x \rfloor) \sim x / \ln x$ deduced from the prime number
  theorem.
- `Papers.«arxiv-2510.15255».congruencePrimeCount_le_sum_pow_bigOmega`,
  `Papers.«arxiv-2510.15255».tendsto_congruencePrimeRatio_zero`,
  `Papers.«arxiv-2510.15255».not_congruencePrimeCount_isEquivalent`,
  `Papers.«arxiv-2510.15255».not_congruencePrimeCount_nat_isEquivalent`: upper bound via
  $\sum_{n \le x} (1/4)^{\Omega(n)}$ and disproof of Open Problem 1, showing $R_d(x) \to 0$ as
  $x \to \infty$ and $\pi_d(x) \not\sim x / (d (\ln x)^{1/d})$ (both over `ℝ` and over `ℕ`) for
  all $d \ge 2$.

## Source correspondence

- `modprimes.tex`, Section 2.2 (lines 386--438) and Section 6
  (lines 723--726): exact $d = 2$ asymptotic and disproof of Open Problem 1.
-/

public section

namespace Papers.arxiv_2510_15255

open scoped ArithmeticFunction.Omega Asymptotics

/-! ### Disproof of Open Problem 1 and Exact `d = 2` Asymptotic -/

private lemma list_take_add {α : Type*} (L : List α) (j m : ℕ) :
    L.take (j + m) = L.take j ++ (L.drop j).take m := by
  induction j generalizing L with
  | zero => simp
  | succ j ih =>
    cases L with
    | nil => simp
    | cons x xs =>
      rw [Nat.succ_add, List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons, ih,
        List.cons_append]

private lemma one_lt_prod_of_ne_nil_of_forall_two_le {L : List ℕ} (hne : L ≠ [])
    (hge : ∀ q ∈ L, 2 ≤ q) : 1 < L.prod := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons q qs =>
    have hq : 2 ≤ q := hge q (by simp)
    have hqs : 1 ≤ qs.prod :=
      List.one_le_prod_of_one_le fun x hx ↦ le_trans (by decide : 1 ≤ 2) (hge x (by simp [hx]))
    calc
      1 < q := by omega
      _ = q * 1 := (mul_one q).symm
      _ ≤ q * qs.prod := Nat.mul_le_mul_left q hqs
      _ = (q :: qs).prod := (List.prod_cons).symm

/-- Every congruence monoid prime in `𝔸_d` (`2 ≤ d`) has at most `d` prime factors counted with
multiplicity (`Ω p ≤ d`). -/
theorem cardFactors_le_of_isCongruenceMonoidPrime {d p : ℕ} (hd : 2 ≤ d)
    (hp : IsCongruenceMonoidPrime d p) : Ω p ≤ d := by
  classical
  rcases hp with ⟨hp_mem, hp_ne, hp_mul⟩
  have hp_mod : p % d = 1 := hp_mem
  have hp0 : p ≠ 0 := fun h ↦ zero_notMem_congruenceMonoid d (h ▸ hp_mem)
  let L : List ℕ := p.primeFactorsList
  have hL_prod : L.prod = p := Nat.prod_primeFactorsList hp0
  have hL_ge : ∀ q ∈ L, 2 ≤ q := fun q hq ↦ (Nat.prime_of_mem_primeFactorsList hq).two_le
  rw [ArithmeticFunction.cardFactors_apply]
  change L.length ≤ d
  by_contra hlt
  have hd_lt : d < L.length := Nat.lt_of_not_le hlt
  let pref : ℕ → ℕ := fun k ↦ (L.take k).prod
  have hpref_dvd : ∀ k, pref k ∣ p := fun k ↦ by
    refine ⟨(L.drop k).prod, ?_⟩
    rw [← hL_prod, ← List.prod_append, List.take_append_drop]
  have hpref_coprime : ∀ k, Nat.Coprime d (pref k) := fun k ↦ by
    refine Nat.coprime_of_dvd fun q hq hqd hqpk ↦ ?_
    have hqp : q ∣ p := hqpk.trans (hpref_dvd k)
    have hq1 : q ∣ 1 := by
      have hdiv : q ∣ d * (p / d) := hqd.trans (dvd_mul_right d (p / d))
      have hsum : d * (p / d) + 1 = p := by
        have h := Nat.div_add_mod p d
        omega
      rw [← hsum] at hqp
      exact (Nat.dvd_add_right hdiv).mp hqp
    exact hq.not_dvd_one hq1
  have hmaps : Set.MapsTo (fun k ↦ pref k % d) (Finset.Icc 1 d : Set ℕ)
      (Finset.Ico 2 d : Set ℕ) := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    rw [Finset.mem_coe, Finset.mem_Ico]
    dsimp only
    have hk_lt_len : k < L.length := lt_of_le_of_lt hk.2 hd_lt
    have hmod_lt : pref k % d < d := Nat.mod_lt _ (by omega)
    have hmod_ne0 : pref k % d ≠ 0 := by
      intro h0
      have hd_dvd : d ∣ pref k := Nat.dvd_of_mod_eq_zero h0
      have hd1 : d ∣ 1 :=
        (Nat.dvd_gcd (dvd_refl d) hd_dvd).trans (by rw [hpref_coprime k])
      exact absurd (Nat.le_of_dvd one_pos hd1) (by omega)
    have hmod_ne1 : pref k % d ≠ 1 := by
      intro h1
      have htake_ne : L.take k ≠ [] := by
        intro he
        have := congrArg List.length he
        simp only [List.length_take, List.length_nil] at this
        omega
      have hdrop_ne : L.drop k ≠ [] := by
        intro he
        have := congrArg List.length he
        simp only [List.length_drop, List.length_nil] at this
        omega
      have hpref_gt1 : 1 < pref k := one_lt_prod_of_ne_nil_of_forall_two_le htake_ne
        fun q hq ↦ hL_ge q (List.mem_of_mem_take hq)
      have hdrop_gt1 : 1 < (L.drop k).prod := one_lt_prod_of_ne_nil_of_forall_two_le hdrop_ne
        fun q hq ↦ hL_ge q (List.mem_of_mem_drop hq)
      have hsplit : p = pref k * (L.drop k).prod := by
        rw [← hL_prod, ← List.prod_append, List.take_append_drop]
      have hmem_pref : pref k ∈ congruenceMonoid d := h1
      have hmem_drop : (L.drop k).prod ∈ congruenceMonoid d :=
        cofactor_mem_congruenceMonoid hmem_pref (hsplit ▸ hp_mem)
      rcases hp_mul (pref k) hmem_pref (L.drop k).prod hmem_drop hsplit with h_eq | h_eq
      · omega
      · omega
    exact ⟨by omega, hmod_lt⟩
  have hcard : (Finset.Ico 2 d).card < (Finset.Icc 1 d).card := by
    simp only [Nat.card_Ico, Nat.card_Icc]
    omega
  obtain ⟨j, hj, k, hk, hjk_ne, hmod_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  wlog hjk : j < k generalizing j k
  · exact this k hk j hj hjk_ne.symm hmod_eq.symm (lt_of_le_of_ne (not_lt.mp hjk) hjk_ne.symm)
  rw [Finset.mem_Icc] at hj hk
  let slice : List ℕ := (L.drop j).take (k - j)
  let M : ℕ := slice.prod
  let N : ℕ := (L.take j ++ L.drop k).prod
  have htake_eq : L.take k = L.take j ++ slice := by
    have hkj : j + (k - j) = k := Nat.add_sub_cancel' hjk.le
    simpa only [slice, hkj] using list_take_add L j (k - j)
  have hpref_k : pref k = pref j * M := by
    change (L.take k).prod = (L.take j).prod * slice.prod
    rw [htake_eq, List.prod_append]
  have hmodeq : pref j * M ≡ pref j * 1 [MOD d] := by
    rw [mul_one, ← hpref_k]
    exact hmod_eq.symm
  have hM_modEq : M ≡ 1 [MOD d] :=
    Nat.ModEq.cancel_left_of_coprime (hpref_coprime j) hmodeq
  have hM_mem : M ∈ congruenceMonoid d :=
    (mem_congruenceMonoid_iff_modEq hd).mpr hM_modEq
  have hM_gt1 : 1 < M := by
    have hslice_ne : slice ≠ [] := by
      intro he
      have hlen := congrArg List.length he
      have hk_le : k ≤ L.length := (lt_of_le_of_lt hk.2 hd_lt).le
      simp only [slice, List.length_take, List.length_drop, List.length_nil] at hlen
      omega
    refine one_lt_prod_of_ne_nil_of_forall_two_le hslice_ne fun q hq ↦ hL_ge q ?_
    exact List.mem_of_mem_drop (List.mem_of_mem_take hq)
  have hMN : p = M * N := by
    calc
      p = L.prod := hL_prod.symm
      _ = (L.take k ++ L.drop k).prod := by rw [List.take_append_drop]
      _ = pref k * (L.drop k).prod := by rw [List.prod_append]
      _ = pref j * M * (L.drop k).prod := by rw [hpref_k]
      _ = M * (pref j * (L.drop k).prod) := by ring
      _ = M * N := by dsimp only [N]; rw [List.prod_append]
  have hN_mem : N ∈ congruenceMonoid d :=
    cofactor_mem_congruenceMonoid hM_mem (hMN ▸ hp_mem)
  have hN_gt1 : 1 < N := by
    have htakej_ne : L.take j ≠ [] := by
      intro he
      have hlen := congrArg List.length he
      have hj_le : j ≤ L.length := (lt_of_le_of_lt hj.2 hd_lt).le
      simp only [List.length_take, List.length_nil] at hlen
      omega
    have hprefj_gt1 : 1 < pref j := one_lt_prod_of_ne_nil_of_forall_two_le htakej_ne
      fun q hq ↦ hL_ge q (List.mem_of_mem_take hq)
    have hdropk_ge1 : 1 ≤ (L.drop k).prod :=
      List.one_le_prod_of_one_le fun q hq ↦
        le_trans (by decide : 1 ≤ 2) (hL_ge q (List.mem_of_mem_drop hq))
    have hN_eq : N = pref j * (L.drop k).prod := List.prod_append
    rw [hN_eq]
    calc
      1 < pref j := hprefj_gt1
      _ = pref j * 1 := (mul_one _).symm
      _ ≤ pref j * (L.drop k).prod := Nat.mul_le_mul_left _ hdropk_ge1
  rcases hp_mul M hM_mem N hN_mem hMN with hM1 | hN1
  · omega
  · omega

/-- In `𝔸_2` (the odd positive integers), the congruence-monoid primes are precisely the odd
ordinary primes `p ≠ 2`. -/
theorem isCongruenceMonoidPrime_two_iff (p : ℕ) :
    IsCongruenceMonoidPrime 2 p ↔ p.Prime ∧ p ≠ 2 := by
  constructor
  · intro hp
    have hp_mem : p % 2 = 1 := hp.1
    have hp_ne1 : p ≠ 1 := hp.2.1
    have hp0 : p ≠ 0 := by omega
    have hp_ne2 : p ≠ 2 := by omega
    have hΩ : Ω p ≤ 2 := cardFactors_le_of_isCongruenceMonoidPrime (by decide : 2 ≤ 2) hp
    rw [ArithmeticFunction.cardFactors_apply] at hΩ
    have hprod : p.primeFactorsList.prod = p := Nat.prod_primeFactorsList hp0
    match hlist : p.primeFactorsList with
    | [] =>
      rw [hlist, List.prod_nil] at hprod
      exact absurd hprod.symm hp_ne1
    | [q] =>
      rw [hlist, List.prod_singleton] at hprod
      have hq : q.Prime :=
        Nat.prime_of_mem_primeFactorsList (hlist ▸ List.mem_singleton_self q)
      exact ⟨hprod ▸ hq, hp_ne2⟩
    | [q₁, q₂] =>
      rw [hlist, List.prod_cons, List.prod_singleton] at hprod
      have hmem₁ : q₁ ∈ p.primeFactorsList := by simp [hlist]
      have hmem₂ : q₂ ∈ p.primeFactorsList := by simp [hlist]
      have hq₁ : q₁.Prime := Nat.prime_of_mem_primeFactorsList hmem₁
      have hq₂ : q₂.Prime := Nat.prime_of_mem_primeFactorsList hmem₂
      have hq₁_odd : q₁ ∈ congruenceMonoid 2 := by
        rw [mem_congruenceMonoid_iff]
        have hlt : q₁ % 2 < 2 := Nat.mod_lt q₁ (by decide)
        have hne0 : q₁ % 2 ≠ 0 := fun h0 ↦ by
          have : (q₁ * q₂) % 2 = 0 := by simp [Nat.mul_mod, h0]
          omega
        omega
      have hq₂_odd : q₂ ∈ congruenceMonoid 2 := by
        rw [mem_congruenceMonoid_iff]
        have hlt : q₂ % 2 < 2 := Nat.mod_lt q₂ (by decide)
        have hne0 : q₂ % 2 ≠ 0 := fun h0 ↦ by
          have : (q₁ * q₂) % 2 = 0 := by simp [Nat.mul_mod, h0]
          omega
        omega
      rcases hp.2.2 q₁ hq₁_odd q₂ hq₂_odd hprod.symm with h1 | h1
      · exact absurd h1 hq₁.ne_one
      · exact absurd h1 hq₂.ne_one
    | q₁ :: q₂ :: q₃ :: rest =>
      rw [hlist] at hΩ
      simp at hΩ
  · rintro ⟨hp, hp2⟩
    refine isCongruenceMonoidPrime_of_prime hp ?_
    rw [mem_congruenceMonoid_iff]
    have hlt : p % 2 < 2 := Nat.mod_lt p (by decide)
    have hne0 : p % 2 ≠ 0 := fun h0 ↦ by
      rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
      · omega
      · exact hp2 h2.symm
    omega

/-- For `n ≥ 2`, `π_2(n) = π(n) - 1`. -/
theorem congruencePrimeCount_two_eq_primeCounting_sub {n : ℕ} (hn : 2 ≤ n) :
    congruencePrimeCount 2 n = Nat.primeCounting n - 1 := by
  have hfilter :
      (Finset.Icc 1 n).filter (fun p ↦ IsCongruenceMonoidPrime 2 p) =
        ((Finset.Icc 1 n).filter Nat.Prime).erase 2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase,
      isCongruenceMonoidPrime_two_iff]
    tauto
  have h2mem : 2 ∈ (Finset.Icc 1 n).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hn⟩, Nat.prime_two⟩
  rw [congruencePrimeCount_def, hfilter, Finset.card_erase_of_mem h2mem,
    ← primeCounting_def, primeCounting_eq_nat_primeCounting]

private theorem tauCeti_primeCount_rat_eq_nat_primeCounting {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.primeCount ℚ Set.univ x = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  classical
  rw [TauCeti.primeCount_eq_card, ← primeCounting_eq_nat_primeCounting, primeCounting_def]
  congr 1
  refine Finset.card_bij (fun v _ ↦ Ideal.absNorm v.asIdeal) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, TauCeti.mem_normLE] at hv
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hx]
    have hp : (Ideal.absNorm v.asIdeal).Prime := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ) v).2
    exact ⟨⟨hp.one_lt.le, hv.1⟩, hp⟩
  · intro v₁ _ v₂ _ hnorm
    have hgen :
        Rat.HeightOneSpectrum.natGenerator v₁ = Rat.HeightOneSpectrum.natGenerator v₂ := by
      rw [← Rat.HeightOneSpectrum.absNorm_asIdeal, ← Rat.HeightOneSpectrum.absNorm_asIdeal,
        hnorm]
    refine IsDedekindDomain.HeightOneSpectrum.ext ?_
    rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator,
      Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, hgen]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hx] at hp
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp.2
    refine ⟨v, ?_, hv⟩
    simp only [Finset.mem_filter, TauCeti.mem_normLE, hv]
    exact ⟨hp.1.2, Set.mem_univ v⟩

/-- The Prime Number Theorem for `Nat.primeCounting`: `π(⌊x⌋₊) ~ x / log x` as `x → ∞`. -/
theorem nat_primeCounting_isEquivalent :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[Filter.atTop] fun x ↦ x / Real.log x := by
  refine (TauCeti.primeCount_univ_isEquivalent_div_log ℚ).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Pi.sub_apply]
  rw [tauCeti_primeCount_rat_eq_nat_primeCounting hx]

/-- Replacement asymptotic for `d = 2` in Open Problem 1: `π_2(⌊x⌋₊) ~ x / log x` as `x → ∞`. -/
theorem congruencePrimeCount_two_isEquivalent :
    (fun x : ℝ ↦ (congruencePrimeCount 2 ⌊x⌋₊ : ℝ)) ~[Filter.atTop] fun x ↦ x / Real.log x := by
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =o[Filter.atTop] fun x : ℝ ↦ x / Real.log x := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hlog := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
      refine hlog.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : x ≠ 0 := by linarith
      have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      simp only [Real.rpow_one]
      field_simp [hx0, hlog0]
    · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx hzero
      have hpos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos hx)
      exact absurd hzero hpos.ne'
  refine (nat_primeCounting_isEquivalent.sub_isLittleO h1).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have hx2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hpos : 1 ≤ Nat.primeCounting ⌊x⌋₊ := by
    rw [← primeCounting_eq_nat_primeCounting, primeCounting_def]
    refine Finset.card_pos.mpr ⟨2, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hx2⟩, Nat.prime_two⟩
  simp only [Pi.sub_apply]
  rw [congruencePrimeCount_two_eq_primeCounting_sub hx2, Nat.cast_sub hpos, Nat.cast_one]

/-- Upper bound for `congruencePrimeCount d x` in terms of `∑_{1 ≤ n ≤ x} (1 / 4) ^ Ω(n)`. -/
theorem congruencePrimeCount_le_sum_pow_bigOmega {d : ℕ} (hd : 2 ≤ d) (x : ℕ) :
    (congruencePrimeCount d x : ℝ) ≤ (4 : ℝ) ^ d * ∑ n ∈ Finset.Icc 1 x, (1 / 4 : ℝ) ^ Ω n := by
  let S := (Finset.Icc 1 x).filter (fun p ↦ IsCongruenceMonoidPrime d p)
  have hcard : (congruencePrimeCount d x : ℝ) = ∑ _p ∈ S, (1 : ℝ) := by
    simp [congruencePrimeCount_def, S]
  rw [hcard]
  have hle_sum : ∑ _p ∈ S, (1 : ℝ) ≤ ∑ p ∈ S, (4 : ℝ) ^ d * (1 / 4 : ℝ) ^ Ω p := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_cmp : IsCongruenceMonoidPrime d p := (Finset.mem_filter.mp hp).2
    have hΩ : Ω p ≤ d := cardFactors_le_of_isCongruenceMonoidPrime hd hp_cmp
    have hpow : (1 / 4 : ℝ) ^ d ≤ (1 / 4 : ℝ) ^ Ω p :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hΩ
    calc
      (1 : ℝ) = (4 : ℝ) ^ d * (1 / 4 : ℝ) ^ d := by
        rw [← mul_pow]
        norm_num
      _ ≤ (4 : ℝ) ^ d * (1 / 4 : ℝ) ^ Ω p := mul_le_mul_of_nonneg_left hpow (by positivity)
  refine hle_sum.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity

/-- **Disproof of Open Problem 1 (ratio form)**: for every `d ≥ 2`, the normalized ratio
`R_d(x) = π_d(⌊x⌋₊) / (x / (d * (ln x) ^ (1 / d)))` tends to `0` as `x → ∞`. -/
theorem tendsto_congruencePrimeRatio_zero {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (congruencePrimeRatio d) Filter.atTop (nhds 0) := by
  have hSD := ArithmeticFunction.tendsto_sum_Icc_pow_bigOmega (r := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_pos : 0 < (3 / 4 : ℝ) - (1 : ℝ) / d := by
    have h1d : (1 : ℝ) / d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd_ge2
    linarith
  have hlog_pow : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ (-((3 / 4 : ℝ) - (1 : ℝ) / d)))
      Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hexp_pos).comp Real.tendsto_log_atTop
  have hupper_lim : Filter.Tendsto (fun x : ℝ ↦
      ((4 : ℝ) ^ d * (d : ℝ)) * (Real.log x) ^ (-((3 / 4 : ℝ) - (1 : ℝ) / d)) *
        ((x * Real.log x ^ ((1 / 4 : ℝ) - 1))⁻¹ *
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / 4 : ℝ) ^ Ω n))
      Filter.atTop (nhds 0) := by
    have h1 := ((hlog_pow.const_mul ((4 : ℝ) ^ d * (d : ℝ))).mul hSD)
    simpa [mul_assoc] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    exact congruencePrimeRatio_nonneg d (by linarith)
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hpow_ne : Real.log x ^ ((1 / 4 : ℝ) - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos hlog_pos _).ne'
    have hcount := congruencePrimeCount_le_sum_pow_bigOmega hd ⌊x⌋₊
    rw [congruencePrimeRatio_def, congruencePrimeEstimate_def, div_div_eq_mul_div]
    calc
      (congruencePrimeCount d ⌊x⌋₊ : ℝ) * ((d : ℝ) * Real.log x ^ ((1 : ℝ) / d)) / x
          ≤ ((4 : ℝ) ^ d * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / 4 : ℝ) ^ Ω n) *
              ((d : ℝ) * Real.log x ^ ((1 : ℝ) / d)) / x := by
            gcongr
      _ = ((4 : ℝ) ^ d * (d : ℝ)) * (Real.log x) ^ (-((3 / 4 : ℝ) - (1 : ℝ) / d)) *
            ((x * Real.log x ^ ((1 / 4 : ℝ) - 1))⁻¹ *
              ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / 4 : ℝ) ^ Ω n) := by
            have hadd : -((3 / 4 : ℝ) - (1 : ℝ) / d) =
                (1 : ℝ) / d + ((1 / 4 : ℝ) - 1) := by ring
            rw [hadd, Real.rpow_add hlog_pos, mul_inv]
            field_simp [hx_pos.ne', hpow_ne]

/-- **Disproof of Open Problem 1 (asymptotic-equivalence form)**: for every `d ≥ 2`, the
congruence-monoid prime count `π_d(⌊x⌋₊)` is not asymptotically equivalent to
`x / (d * (ln x) ^ (1 / d))` as `x → ∞`. -/
theorem not_congruencePrimeCount_isEquivalent {d : ℕ} (hd : 2 ≤ d) :
    ¬ ((fun x : ℝ ↦ (congruencePrimeCount d ⌊x⌋₊ : ℝ)) ~[Filter.atTop]
        congruencePrimeEstimate d) := by
  intro heq
  have hne : ∀ᶠ x in Filter.atTop, congruencePrimeEstimate d x ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    exact (congruencePrimeEstimate_pos (by omega) (by linarith)).ne'
  have h_one : Filter.Tendsto (congruencePrimeRatio d) Filter.atTop (nhds 1) :=
    ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq).congr fun x ↦
      (congruencePrimeRatio_def d x).symm
  have h_zero : Filter.Tendsto (congruencePrimeRatio d) Filter.atTop (nhds 0) :=
    tendsto_congruencePrimeRatio_zero hd
  exact one_ne_zero (tendsto_nhds_unique h_one h_zero)

/-- **Disproof of Open Problem 1 (integer-argument form)**: for every `d ≥ 2`, `π_d(n)` is not
asymptotically equivalent to `n / (d * (ln n) ^ (1 / d))` as `n → ∞` over `ℕ`. -/
theorem not_congruencePrimeCount_nat_isEquivalent {d : ℕ} (hd : 2 ≤ d) :
    ¬ ((fun n : ℕ ↦ (congruencePrimeCount d n : ℝ)) ~[Filter.atTop]
        fun n : ℕ ↦ congruencePrimeEstimate d n) := by
  intro heq
  have hne : ∀ᶠ n : ℕ in Filter.atTop, congruencePrimeEstimate d n ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact (congruencePrimeEstimate_pos (by omega) hn1).ne'
  have h_one :
      Filter.Tendsto (fun n : ℕ ↦ congruencePrimeRatio d n) Filter.atTop (nhds 1) := by
    have h1 := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
    refine h1.congr fun n ↦ ?_
    rw [Pi.div_apply, congruencePrimeRatio_def, Nat.floor_natCast]
  have h_zero :
      Filter.Tendsto (fun n : ℕ ↦ congruencePrimeRatio d n) Filter.atTop (nhds 0) :=
    (tendsto_congruencePrimeRatio_zero hd).comp tendsto_natCast_atTop_atTop
  exact one_ne_zero (tendsto_nhds_unique h_one h_zero)

end Papers.arxiv_2510_15255
