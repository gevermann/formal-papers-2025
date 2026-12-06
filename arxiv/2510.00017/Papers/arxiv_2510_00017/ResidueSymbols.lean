module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "The Exponential
   Congruence Symbol", arXiv:2510.00017 (v1), https://arxiv.org/abs/2510.00017. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2510_00017.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Relations with Legendre and Jacobi Symbols, Orders, and Power Residues

This module formalizes Sections 3 and 4 of Es-said En-naoui, *The Exponential Congruence Symbol*
(`arXiv:2510.00017v1`).

## Main declarations

- `Papers.«arxiv-2510.00017».expCongSym_eq_legendreSym` and `expCongSym_eq_legendreSym_cases`:
  for an odd prime `p` and `k = (p - 1) / 2`, `(a / p)_k = legendreSym p a` for all `a : ℤ`.
- `Papers.«arxiv-2510.00017».expCongSym_phi_div_two_mem`, `expCongSym_phi_div_two_prime`,
  `expCongSym_phi_div_two_primePow`, `expCongSym_phi_div_two_primePow_odd`, and
  `expCongSym_phi_div_two_mem_pm_one`: relations with the Jacobi symbol `jacobiSym a n` and
  `{1, -1}` membership for odd `n` and `k = Nat.totient n / 2`.
- `Papers.«arxiv-2510.00017».expCongSym_eq_one_iff_orderOf_dvd`, `expCongSym_orderOf_cases`,
  `expCongSym_eq_neg_one_iff_orderOf_primePow`, and `expCongSym_orderOf_primePow_cases`:
  classification of `(a / n)_k` via multiplicative order `orderOf (a : ZMod n)`.
- `Papers.«arxiv-2510.00017».expCongSym_mul_of_kSign_left` and `expCongSym_neg`: restricted
  multiplicativity and sign symmetry `(-a / n)_k = (-1)^k (a / n)_k` (`3 ≤ n`).
- `Papers.«arxiv-2510.00017».expCongSym_solvability_iff` and
  `not_modEq_pm_one_of_expCongSym_eq_zero`: solvability and insolubility criteria for
  `a ^ k ≡ ±1 [ZMOD n]`.
- `Papers.«arxiv-2510.00017».resPos`, `resNeg`, `resZero`, `resPart_pairwiseDisjoint`,
  `resPart_union`: partition of `(ZMod n)ˣ` into `R_1`, `R_{-1}`, and `R_0`.
- `Papers.«arxiv-2510.00017».expCongSym_eq_one_iff_isNthPower_prime` and
  `expCongSym_eq_one_iff_isNthPower_prime_modEq`: characterization of `m`-th power residues
  modulo a prime `p ≡ 1 (mod m)` via `k = (p - 1) / m`.

## Source correspondence

- Theorem 3.1 (`Connection with the Legendre Symbol`, `New_symbol.tex`, lines 298–318) and
  Theorem 4.4 (`Quadratic Residues`, lines 470–481)
- Corollary 3.1 (`Jacobi Relation`, lines 320–333)
- Theorem 3.2 (`Symbol and Multiplicative Order`, lines 338–354) and Theorem 4.2
  (`Connection with Orders`, lines 427–445)
- Theorem 3.3 (`Multiplicativity in a`, lines 359–369)
- Theorem 3.4 (`Symmetry Property`, lines 371–387)
- Theorem 4.1 (`Symbol and Solvability of a^k ≡ ±1`, lines 397–412) and Corollary 4.1
  (`Criterion for Insolubility`, lines 414–422)
- Theorem 4.3 (`Partition of Residue Classes`, lines 447–465)
- Theorem 4.5 (`Cubic and Higher Residues`, lines 483–497) and Corollary 4.2
  (`Generalized Residue Testing`, lines 499–502)
-/

public section

namespace Papers.arxiv_2510_00017

open scoped NumberTheorySymbols

private lemma zmod_one_ne_neg_one' {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have h11 : ((2 : ℕ) : ZMod n) = (1 : ZMod n) + 1 := by norm_num
    rw [h11]
    conv_lhs => arg 1; rw [h]
    exact neg_add_cancel 1
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-! ### Relations with Legendre and Jacobi Symbols -/

/-- For an odd prime `p` and `k = (p - 1) / 2`, `(a / p)_k = legendreSym p a` for all `a : ℤ`. -/
theorem expCongSym_eq_legendreSym (p : ℕ) [Fact p.Prime] (hp : Odd p) (a : ℤ) :
    expCongSym a p ((p - 1) / 2) = legendreSym p a := by
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := (@Fact.out (Nat.Prime p) _).two_le
    obtain ⟨m, rfl⟩ := hp
    omega
  have hdiv : (p - 1) / 2 = p / 2 := by
    obtain ⟨m, rfl⟩ := hp
    omega
  rw [hdiv]
  by_cases ha : (a : ZMod p) = 0
  · have hleg0 : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr ha
    rw [hleg0, expCongSym_eq_zero_iff, ha,
      zero_pow (Nat.div_pos (@Fact.out (Nat.Prime p) _).two_le (by decide)).ne']
    refine ⟨(zero_ne_one : (0 : ZMod p) ≠ 1), ?_⟩
    intro h0
    apply zmod_one_ne_neg_one' hp3
    calc
      (1 : ZMod p) = -(-1 : ZMod p) := (neg_neg 1).symm
      _ = -(0 : ZMod p) := by rw [← h0]
      _ = -1 := by rw [neg_zero]; exact h0
  · have heul : (legendreSym p a : ZMod p) = (a : ZMod p) ^ (p / 2) := legendreSym.eq_pow p a
    rcases legendreSym.eq_one_or_neg_one p ha with h1 | hneg
    · rw [h1, expCongSym_eq_one_iff]
      rw [h1, Int.cast_one] at heul
      exact heul.symm
    · rw [hneg, expCongSym_eq_neg_one_iff a hp3 (p / 2)]
      rw [hneg, Int.cast_neg, Int.cast_one] at heul
      exact heul.symm

/-- Explicit three-branch piecewise formulation of Theorem 3.1 (`Connection with the Legendre
Symbol`): for an odd prime `p` and `k = (p - 1) / 2`, `(a / p)_k` equals `1` if
`legendreSym p a = 1`, `-1` if `legendreSym p a = -1`, and `0` otherwise. -/
theorem expCongSym_eq_legendreSym_cases (p : ℕ) [Fact p.Prime] (hp : Odd p) (a : ℤ) :
    expCongSym a p ((p - 1) / 2) =
      if legendreSym p a = 1 then 1
      else if legendreSym p a = -1 then -1
      else 0 := by
  rw [expCongSym_eq_legendreSym p hp a]
  by_cases ha : (a : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p a).mpr ha]
    decide
  · rcases legendreSym.eq_one_or_neg_one p ha with h1 | hneg
    · rw [h1]
      decide
    · rw [hneg]
      decide

/-- For any modulus `n` and `k = Nat.totient n / 2`, `(a / n)_k ∈ {-1, 0, 1}`. -/
theorem expCongSym_phi_div_two_mem (n : ℕ) (a : ℤ) :
    expCongSym a n (Nat.totient n / 2) = 1 ∨
      expCongSym a n (Nat.totient n / 2) = -1 ∨
      expCongSym a n (Nat.totient n / 2) = 0 :=
  expCongSym_mem_trichotomy a n (Nat.totient n / 2)

/-- For an odd prime `p` and `k = Nat.totient p / 2`, `(a / p)_k = jacobiSym a p` for all
`a : ℤ`. -/
theorem expCongSym_phi_div_two_prime (p : ℕ) [Fact p.Prime] (hp : Odd p) (a : ℤ) :
    expCongSym a p (Nat.totient p / 2) = J(a | p) := by
  rw [Nat.totient_prime (@Fact.out (Nat.Prime p) _), expCongSym_eq_legendreSym p hp a,
    jacobiSym.legendreSym.to_jacobiSym]

/-- For an odd prime `p` and `1 ≤ e`, `(a / p^e)_{φ(p^e)/2} = legendreSym p a`, which coincides
with `J(a | p^e)` whenever `e` is odd or `legendreSym p a = 1`. -/
theorem expCongSym_phi_div_two_primePow (p : ℕ) [Fact p.Prime] (hp : Odd p) {e : ℕ} (he : 1 ≤ e)
    (a : ℤ) :
    expCongSym a (p ^ e) (Nat.totient (p ^ e) / 2) = legendreSym p a := by
  have hp_prime : Nat.Prime p := @Fact.out (Nat.Prime p) _
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp_prime.two_le
    obtain ⟨m, rfl⟩ := hp
    omega
  have hpe3 : 3 ≤ p ^ e := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hphi : Nat.totient (p ^ e) / 2 = p ^ (e - 1) * ((p - 1) / 2) := by
    rw [Nat.totient_prime_pow hp_prime (by omega)]
    have heven : 2 ∣ p - 1 := even_iff_two_dvd.mp (hp.tsub_odd odd_one)
    exact Nat.mul_div_assoc (p ^ (e - 1)) heven
  rw [hphi]
  by_cases ha : (a : ZMod p) = 0
  · have hdvd_p : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
    have hleg0 : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr ha
    rw [hleg0, expCongSym_eq_zero_iff]
    have hnot_cop : ¬ IsCoprime a (p ^ e) := by
      rintro ⟨u, v, huv⟩
      obtain ⟨c, rfl⟩ := hdvd_p
      have hpe_eq : ((p : ℤ) ^ e) = (p : ℤ) * (p : ℤ) ^ (e - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
      rw [hpe_eq] at huv
      have h1 : (p : ℤ) * (u * c + v * (p : ℤ) ^ (e - 1)) = 1 := by linear_combination huv
      have hp_dvd_1 : (p : ℤ) ∣ 1 := ⟨u * c + v * (p : ℤ) ^ (e - 1), h1.symm⟩
      have hp_le : p ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) hp_dvd_1)
      omega
    have hk_pos : 1 ≤ p ^ (e - 1) * ((p - 1) / 2) := by
      have h1 : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hp_prime.pos
      have h2 : 1 ≤ (p - 1) / 2 := Nat.div_pos (by omega) (by decide)
      exact Nat.mul_pos h1 h2
    refine ⟨?_, ?_⟩
    · intro h1
      have hsym1 : expCongSym a (p ^ e) (p ^ (e - 1) * ((p - 1) / 2)) = 1 :=
        (expCongSym_eq_one_iff _ _ _).mpr h1
      exact hnot_cop (isCoprime_of_expCongSym_ne_zero hk_pos (by omega))
    · intro hneg
      have hsym_neg : expCongSym a (p ^ e) (p ^ (e - 1) * ((p - 1) / 2)) = -1 :=
        (expCongSym_eq_neg_one_iff a hpe3 _).mpr hneg
      exact hnot_cop (isCoprime_of_expCongSym_ne_zero hk_pos (by omega))
  · have heul : (legendreSym p a : ZMod p) = (a : ZMod p) ^ (p / 2) := legendreSym.eq_pow p a
    have hdiv : (p - 1) / 2 = p / 2 := by
      obtain ⟨m, rfl⟩ := hp
      omega
    rw [hdiv]
    have hmod_p : a ^ (p / 2) ≡ legendreSym p a [ZMOD p] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, heul]
    have hlift : ∀ m : ℕ, a ^ (p ^ m * (p / 2)) ≡ legendreSym p a [ZMOD p ^ (m + 1)] := by
      intro m
      induction m with
      | zero =>
        simpa using hmod_p
      | succ m ih =>
        obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp ih.symm
        have ha_eq : a ^ (p ^ m * (p / 2)) = legendreSym p a + ((p ^ (m + 1) : ℕ) : ℤ) * q := by
          rw [Nat.cast_pow]
          linear_combination hq
        have hp_pow_eq : a ^ (p ^ (m + 1) * (p / 2)) = (a ^ (p ^ m * (p / 2))) ^ p := by
          rw [← pow_mul]
          congr 1
          ring
        rw [hp_pow_eq, ha_eq]
        have hs_pow : (legendreSym p a) ^ p = legendreSym p a := by
          rcases legendreSym.eq_one_or_neg_one p ha with h1 | hneg
          · rw [h1, one_pow]
          · rw [hneg, hp.neg_one_pow]
        have hbin : (legendreSym p a + ((p ^ (m + 1) : ℕ) : ℤ) * q) ^ p =
            ∑ j ∈ Finset.range (p + 1),
              (legendreSym p a) ^ j * (((p ^ (m + 1) : ℕ) : ℤ) * q) ^ (p - j) * (p.choose j : ℤ) :=
          add_pow _ _ _
        rw [Int.modEq_iff_dvd, hbin]
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
        rw [hs_pow, sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub, dvd_neg]
        refine Finset.dvd_sum fun j hj ↦ ?_
        have hj_lt : j < p := Finset.mem_range.mp hj
        rcases eq_or_ne j (p - 1) with rfl | hne_last
        · have hp_sub : p - (p - 1) = 1 := by omega
          rw [hp_sub, pow_one]
          have hch : (p : ℤ) ∣ (p.choose (p - 1) : ℤ) := by
            rw [Nat.choose_symm (by omega), Nat.choose_one_right]
          obtain ⟨c, hc⟩ := hch
          refine ⟨(legendreSym p a) ^ (p - 1) * q * c, ?_⟩
          rw [pow_succ, Nat.cast_mul, Nat.cast_pow, hc]
          ring
        · have hge2 : 2 ≤ p - j := by omega
          have hdvd_pow :
              ((p ^ (m + 1 + 1) : ℕ) : ℤ) ∣ (((p ^ (m + 1) : ℕ) : ℤ) * q) ^ (p - j) := by
            rw [mul_pow]
            refine dvd_mul_of_dvd_left ?_ _
            have h1 : ((p ^ (m + 1 + 1) : ℕ) : ℤ) ∣ ((p ^ ((m + 1) * (p - j)) : ℕ) : ℤ) := by
              refine Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p ?_)
              nlinarith
            simpa [pow_mul, Nat.cast_pow] using h1
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_pow _) _
    have hfinal := hlift (e - 1)
    have he_eq : e - 1 + 1 = e := Nat.sub_add_cancel he
    rw [he_eq] at hfinal
    rcases legendreSym.eq_one_or_neg_one p ha with h1 | hneg
    · rw [h1] at hfinal ⊢
      exact (expCongSym_eq_one_iff_modEq a (p ^ e) _).mpr hfinal
    · rw [hneg] at hfinal ⊢
      exact (expCongSym_eq_neg_one_iff_modEq a hpe3 _).mpr hfinal

/-- Corollary 3.1 (`Jacobi Relation`, odd prime-power case): for an odd prime `p` and an odd
exponent `e`, `(a / p^e)_{φ(p^e)/2} = J(a | p^e)` for all `a : ℤ`. -/
theorem expCongSym_phi_div_two_primePow_odd (p : ℕ) [Fact p.Prime] (hp : Odd p)
    {e : ℕ} (he : Odd e) (a : ℤ) :
    expCongSym a (p ^ e) (Nat.totient (p ^ e) / 2) = J(a | p ^ e) := by
  have he1 : 1 ≤ e := by
    obtain ⟨m, rfl⟩ := he
    omega
  rw [expCongSym_phi_div_two_primePow p hp he1 a, jacobiSym.pow_right,
    ← jacobiSym.legendreSym.to_jacobiSym p a]
  by_cases ha : (a : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p a).mpr ha, zero_pow (by omega)]
  · rcases legendreSym.eq_one_or_neg_one p ha with h1 | hneg
    · rw [h1, one_pow]
    · rw [hneg, he.neg_one_pow]

/-- Corollary 3.1 (`Jacobi Relation`, unit value membership): for any odd modulus `n ≥ 3` and
integer `a` coprime to `n`, `(a / n)_{φ(n)/2} ∈ {1, -1}`. -/
theorem expCongSym_phi_div_two_mem_pm_one {n : ℕ} (hn : 3 ≤ n) (hn_odd : Odd n)
    {a : ℤ} (ha : IsCoprime a n) :
    expCongSym a n (Nat.totient n / 2) = 1 ∨
      expCongSym a n (Nat.totient n / 2) = -1 := by
  let p := n.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_odd : Odd p := by
    obtain ⟨k, hk⟩ := hp_dvd
    rw [hk] at hn_odd
    exact (Nat.odd_mul.mp hn_odd).1
  let e := n.factorization p
  have he : 1 ≤ e := (hp_prime.dvd_iff_one_le_factorization (by omega)).mp hp_dvd
  let m₁ := ordProj[p] n
  let m₂ := ordCompl[p] n
  have hm₁_eq : m₁ = p ^ e := rfl
  have hm_prod : m₁ * m₂ = n := Nat.ordProj_mul_ordCompl_eq_self n p
  by_cases hm₂ : m₂ = 1
  · have hn_eq : n = p ^ e := by
      rw [← hm_prod, hm₂, mul_one, hm₁_eq]
    have : Fact p.Prime := ⟨hp_prime⟩
    rw [hn_eq, expCongSym_phi_div_two_primePow p hp_odd he a]
    have haz : (a : ZMod p) ≠ 0 := by
      intro hz
      have hdvd_p : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz
      obtain ⟨x, y, hxy⟩ := ha
      obtain ⟨c, rfl⟩ := hdvd_p
      obtain ⟨d, hd⟩ := hp_dvd
      have hn_z : (n : ℤ) = (p : ℤ) * (d : ℤ) := by exact_mod_cast hd
      have h1 : (p : ℤ) * (x * c + y * d) = 1 := by linear_combination hxy - y * hn_z
      have hp_le : p ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) ⟨_, h1.symm⟩)
      have hp2 : 2 ≤ p := hp_prime.two_le
      omega
    exact legendreSym.eq_one_or_neg_one p haz
  · have hp3 : 3 ≤ p := by
      have hp2 : 2 ≤ p := hp_prime.two_le
      obtain ⟨k, hk⟩ := hp_odd
      omega
    have hm₁_ge : 3 ≤ m₁ := by
      rw [hm₁_eq]
      exact le_trans hp3 (Nat.le_self_pow (by omega) p)
    have hm₂_pos : 0 < m₂ := Nat.ordCompl_pos p (by omega)
    have hm₂_dvd : m₂ ∣ n := Nat.ordCompl_dvd n p
    have hm₂_odd : Odd m₂ := by
      obtain ⟨k, hk⟩ := hm₂_dvd
      rw [hk] at hn_odd
      exact (Nat.odd_mul.mp hn_odd).1
    have hm₂_ge : 3 ≤ m₂ := by
      obtain ⟨k, hk⟩ := hm₂_odd
      omega
    have hcop_pm₂ : Nat.Coprime p m₂ := Nat.coprime_ordCompl hp_prime (by omega)
    have hcop : Nat.Coprime m₁ m₂ := by
      rw [hm₁_eq]
      exact hcop_pm₂.pow_left e
    have htot_mul : Nat.totient n = Nat.totient m₁ * Nat.totient m₂ := by
      rw [← hm_prod, Nat.totient_mul hcop]
    obtain ⟨k₁, hk₁⟩ := even_iff_two_dvd.mp (Nat.totient_even (by omega : 2 < m₁))
    obtain ⟨k₂, hk₂⟩ := even_iff_two_dvd.mp (Nat.totient_even (by omega : 2 < m₂))
    have hhalf : Nat.totient n / 2 = 2 * (k₁ * k₂) := by
      rw [htot_mul, hk₁, hk₂]
      have hmul : 2 * k₁ * (2 * k₂) = 2 * (2 * (k₁ * k₂)) := by ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    have hpow_tot : ∀ {m : ℕ}, m ∣ n → (a : ZMod m) ^ Nat.totient m = 1 := by
      intro m hm_dvd
      have hunit : IsUnit (a : ZMod m) := by
        obtain ⟨x, y, hxy⟩ := ha
        refine IsUnit.of_mul_eq_one (x : ZMod m) ?_
        have hcast : ((x * a + y * (n : ℤ) : ℤ) : ZMod m) = ((1 : ℤ) : ZMod m) := by
          rw [hxy]
        push_cast at hcast
        have hn0 : ((n : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff n m).mpr hm_dvd
        rw [hn0, mul_zero, add_zero, mul_comm] at hcast
        exact hcast
      have hu := ZMod.pow_totient hunit.unit
      have hval := congr_arg Units.val hu
      rw [Units.val_pow_eq_pow_val, hunit.unit_spec, Units.val_one] at hval
      exact hval
    have h1 : a ^ (Nat.totient n / 2) ≡ 1 [ZMOD m₁] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one, hhalf]
      have hexp : 2 * (k₁ * k₂) = Nat.totient m₁ * k₂ := by
        rw [hk₁]
        ring
      rw [hexp, pow_mul, hpow_tot (Nat.ordProj_dvd n p), one_pow]
    have h2 : a ^ (Nat.totient n / 2) ≡ 1 [ZMOD m₂] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one, hhalf]
      have hexp : 2 * (k₁ * k₂) = Nat.totient m₂ * k₁ := by
        rw [hk₂]
        ring
      rw [hexp, pow_mul, hpow_tot hm₂_dvd, one_pow]
    have hn_mod : a ^ (Nat.totient n / 2) ≡ 1 [ZMOD n] := by
      have hmul_mod : a ^ (Nat.totient n / 2) ≡ 1 [ZMOD m₁ * m₂] :=
        (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop)).mp ⟨h1, h2⟩
      have hm_prod_z : (m₁ : ℤ) * (m₂ : ℤ) = (n : ℤ) := by exact_mod_cast hm_prod
      rwa [hm_prod_z] at hmul_mod
    exact Or.inl ((expCongSym_eq_one_iff_modEq a n _).mpr hn_mod)

/-! ### Multiplicative Order Characterization -/

/-- `(a / n)_k = 1` iff `orderOf (a : ZMod n) ∣ k`. -/
theorem expCongSym_eq_one_iff_orderOf_dvd (a : ℤ) (n k : ℕ) :
    expCongSym a n k = 1 ↔ orderOf (a : ZMod n) ∣ k := by
  rw [expCongSym_eq_one_iff, orderOf_dvd_iff_pow_eq_one]

/-- Necessary order condition for `-1`: for `3 ≤ n`, if `(a / n)_k = -1` then
`orderOf (a : ZMod n) ∣ 2 * k` and `¬ orderOf (a : ZMod n) ∣ k`. -/
theorem orderOf_dvd_two_mul_and_not_dvd_of_expCongSym_eq_neg_one {a : ℤ} {n k : ℕ} (hn : 3 ≤ n)
    (h : expCongSym a n k = -1) :
    orderOf (a : ZMod n) ∣ 2 * k ∧ ¬ orderOf (a : ZMod n) ∣ k := by
  rw [expCongSym_eq_neg_one_iff a hn k] at h
  refine ⟨?_, ?_⟩
  · rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, h]
    norm_num
  · rw [orderOf_dvd_iff_pow_eq_one, h]
    exact (zmod_one_ne_neg_one' hn).symm

/-- Theorem 3.2 (`Symbol and Multiplicative Order`): full three-branch classification of
`(a / n)_k` in terms of `orderOf (a : ZMod n)` for `3 ≤ n`. -/
theorem expCongSym_orderOf_cases {a : ℤ} {n k : ℕ} (hn : 3 ≤ n) :
    expCongSym a n k =
      if orderOf (a : ZMod n) ∣ k then 1
      else if orderOf (a : ZMod n) ∣ 2 * k ∧ (a : ZMod n) ^ k = -1 then -1
      else 0 := by
  by_cases h1 : orderOf (a : ZMod n) ∣ k
  · have hpow1 : (a : ZMod n) ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp h1
    have hsym1 : expCongSym a n k = 1 := (expCongSym_eq_one_iff a n k).mpr hpow1
    simp only [h1, hsym1, ↓reduceIte]
  · by_cases hneg : (a : ZMod n) ^ k = -1
    · have hsym_neg : expCongSym a n k = -1 := (expCongSym_eq_neg_one_iff a hn k).mpr hneg
      have hd2 : orderOf (a : ZMod n) ∣ 2 * k :=
        (orderOf_dvd_two_mul_and_not_dvd_of_expCongSym_eq_neg_one hn hsym_neg).1
      simp only [h1, hneg, hd2, hsym_neg, and_self, ↓reduceIte]
    · have hpow_ne1 : (a : ZMod n) ^ k ≠ 1 := by
        rwa [ne_eq, ← orderOf_dvd_iff_pow_eq_one]
      have hsym0 : expCongSym a n k = 0 :=
        (expCongSym_eq_zero_iff a n k).mpr ⟨hpow_ne1, hneg⟩
      simp only [h1, hneg, hsym0, and_false, ↓reduceIte]

/-- Exact order criterion for odd prime-power moduli: for an odd prime `p` and `1 ≤ e`,
`(a / p^e)_k = -1` iff `orderOf (a : ZMod (p^e)) ∣ 2 * k` and `¬ orderOf (a : ZMod (p^e)) ∣ k`. -/
theorem expCongSym_eq_neg_one_iff_orderOf_primePow (p : ℕ) [Fact p.Prime] (hp : Odd p)
    {e : ℕ} (he : 1 ≤ e) (a : ℤ) (k : ℕ) :
    expCongSym a (p ^ e) k = -1 ↔
      orderOf (a : ZMod (p ^ e)) ∣ 2 * k ∧ ¬ orderOf (a : ZMod (p ^ e)) ∣ k := by
  have hp_prime : Nat.Prime p := @Fact.out (Nat.Prime p) _
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp_prime.two_le
    obtain ⟨m, rfl⟩ := hp
    omega
  have hpe3 : 3 ≤ p ^ e := le_trans hp3 (Nat.le_self_pow (by omega) p)
  refine ⟨orderOf_dvd_two_mul_and_not_dvd_of_expCongSym_eq_neg_one hpe3, ?_⟩
  rintro ⟨hd2k, hnot_dk⟩
  rw [expCongSym_eq_neg_one_iff a hpe3 k]
  have hsq : ((a : ZMod (p ^ e)) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, ← orderOf_dvd_iff_pow_eq_one]
    exact hd2k
  have hne1 : (a : ZMod (p ^ e)) ^ k ≠ 1 := by
    rwa [ne_eq, ← orderOf_dvd_iff_pow_eq_one]
  set x : ZMod (p ^ e) := (a : ZMod (p ^ e)) ^ k
  have hmul0 : (x - 1) * (x + 1) = 0 := by linear_combination hsq
  have hor : x - 1 = 0 ∨ x + 1 = 0 := by
    by_cases hx1 : IsUnit (x - 1)
    · right
      exact hx1.mul_right_eq_zero.mp hmul0
    · have hx2 : IsUnit (x + 1) := by
        have : NeZero (p ^ e) := ⟨by omega⟩
        rw [← ZMod.natCast_zmod_val (x - 1), ZMod.isUnit_iff_coprime] at hx1
        rw [← ZMod.natCast_zmod_val (x + 1), ZMod.isUnit_iff_coprime]
        have hdvd_p1 : p ∣ (x - 1).val := by
          by_contra hnd
          exact hx1 ((hp_prime.coprime_iff_not_dvd.mpr hnd).symm.pow_right e)
        refine (hp_prime.coprime_iff_not_dvd.mpr ?_).symm.pow_right e
        intro hdvd_p2
        have hdiff : ((x + 1) - (x - 1) : ZMod (p ^ e)) = ((2 : ℕ) : ZMod (p ^ e)) := by
          push_cast
          ring
        have hp_dvd_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
        have hz1 : (((x - 1).val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_p1
        have hz2 : (((x + 1).val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_p2
        have hcast : ZMod.castHom hp_dvd_pe (ZMod p) ((x + 1) - (x - 1)) = 0 := by
          rw [map_sub]
          have hc1 : ZMod.castHom hp_dvd_pe (ZMod p) (x - 1) = 0 := by
            simpa [ZMod.natCast_zmod_val] using hz1
          have hc2 : ZMod.castHom hp_dvd_pe (ZMod p) (x + 1) = 0 := by
            simpa [ZMod.natCast_zmod_val] using hz2
          rw [hc2, hc1, sub_self]
        rw [hdiff, map_natCast] at hcast
        have hp_dvd_2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hcast
        have hle := Nat.le_of_dvd (by decide) hp_dvd_2
        omega
      left
      exact hx2.mul_left_eq_zero.mp hmul0
  rcases hor with h1 | h2
  · exact False.elim (hne1 (sub_eq_zero.mp h1))
  · exact eq_neg_of_add_eq_zero_left h2

/-- Theorem 4.2 (`Connection with Orders`, odd prime-power moduli): full three-branch
classification of `(a / p^e)_k` via `orderOf (a : ZMod (p^e))` for an odd prime `p` and `1 ≤ e`. -/
theorem expCongSym_orderOf_primePow_cases (p : ℕ) [Fact p.Prime] (hp : Odd p)
    {e : ℕ} (he : 1 ≤ e) (a : ℤ) (k : ℕ) :
    expCongSym a (p ^ e) k =
      if orderOf (a : ZMod (p ^ e)) ∣ k then 1
      else if orderOf (a : ZMod (p ^ e)) ∣ 2 * k ∧ ¬ orderOf (a : ZMod (p ^ e)) ∣ k then -1
      else 0 := by
  by_cases h1 : orderOf (a : ZMod (p ^ e)) ∣ k
  · simp only [h1, ↓reduceIte]
    exact (expCongSym_eq_one_iff_orderOf_dvd a (p ^ e) k).mpr h1
  · by_cases h2 : orderOf (a : ZMod (p ^ e)) ∣ 2 * k
    · simp only [h1, h2, ↓reduceIte]
      exact (expCongSym_eq_neg_one_iff_orderOf_primePow p hp he a k).mpr ⟨h2, h1⟩
    · simp only [h1, h2, ↓reduceIte]
      rcases expCongSym_mem_trichotomy a (p ^ e) k with h | h | h
      · exact False.elim (h1 ((expCongSym_eq_one_iff_orderOf_dvd a (p ^ e) k).mp h))
      · exact False.elim
          (h2 ((expCongSym_eq_neg_one_iff_orderOf_primePow p hp he a k).mp h).1)
      · exact h

/-! ### Multiplicativity and Negation Symmetry (Section 3.4) -/

/-- Theorem 3.3 (`Multiplicativity in a`, repaired domain): if at least one of `a`, `b` satisfies
`a ^ k ≡ ±1 (mod n)`, then `(a * b / n)_k = (a / n)_k * (b / n)_k`. -/
theorem expCongSym_mul_of_kSign_left {a b : ℤ} {n : ℕ} (k : ℕ)
    (ha : (a : ZMod n) ^ k = 1 ∨ (a : ZMod n) ^ k = -1) :
    expCongSym (a * b) n k = expCongSym a n k * expCongSym b n k := by
  rcases ha with ha1 | haneg
  · have hsym_a : expCongSym a n k = 1 := (expCongSym_eq_one_iff a n k).mpr ha1
    rw [hsym_a, one_mul, expCongSym_def, expCongSym_def, Int.cast_mul, mul_pow, ha1, one_mul]
  · by_cases h1 : (1 : ZMod n) = -1
    · have ha1 : (a : ZMod n) ^ k = 1 := haneg.trans h1.symm
      have hsym_a : expCongSym a n k = 1 := (expCongSym_eq_one_iff a n k).mpr ha1
      rw [hsym_a, one_mul, expCongSym_def, expCongSym_def, Int.cast_mul, mul_pow, ha1, one_mul]
    · have hsym_a : expCongSym a n k = -1 := by
        simp [expCongSym_def, haneg, Ne.symm h1]
      rw [hsym_a, neg_one_mul]
      rcases expCongSym_mem_trichotomy b n k with hb1 | hbneg | hb0
      · have hb1' : (b : ZMod n) ^ k = 1 := (expCongSym_eq_one_iff b n k).mp hb1
        rw [hb1]
        simp [expCongSym_def, Int.cast_mul, mul_pow, haneg, hb1', Ne.symm h1]
      · have hbneg' : (b : ZMod n) ^ k = -1 := by
          rw [expCongSym_def] at hbneg
          by_cases h1b : (b : ZMod n) ^ k = 1
          · simp [h1b] at hbneg
          · by_cases hnegb : (b : ZMod n) ^ k = -1
            · exact hnegb
            · simp [h1b, hnegb] at hbneg
        rw [hbneg, neg_neg, expCongSym_eq_one_iff, Int.cast_mul, mul_pow, haneg, hbneg',
          neg_mul_neg, mul_one]
      · obtain ⟨hb1', hbneg'⟩ := (expCongSym_eq_zero_iff b n k).mp hb0
        rw [hb0, neg_zero, expCongSym_eq_zero_iff, Int.cast_mul, mul_pow, haneg, neg_one_mul]
        exact ⟨fun h ↦ hbneg' (neg_eq_iff_eq_neg.mp h), fun h ↦ hb1' (neg_inj.mp h)⟩

/-- Theorem 3.3 (`Multiplicativity in a`, symmetric right-factor form). -/
theorem expCongSym_mul_of_kSign_right {a b : ℤ} {n : ℕ} (k : ℕ)
    (hb : (b : ZMod n) ^ k = 1 ∨ (b : ZMod n) ^ k = -1) :
    expCongSym (a * b) n k = expCongSym a n k * expCongSym b n k := by
  rw [mul_comm a b, mul_comm (expCongSym a n k) (expCongSym b n k)]
  exact expCongSym_mul_of_kSign_left k hb

/-- Theorem 3.4 (`Symmetry Property`): for `3 ≤ n` and any `a : ℤ`,
`(-a / n)_k = (a / n)_k` if `Even k` and `-(a / n)_k` if `¬ Even k`. -/
theorem expCongSym_neg {n : ℕ} (hn : 3 ≤ n) (a : ℤ) (k : ℕ) :
    expCongSym (-a) n k = if Even k then expCongSym a n k else -expCongSym a n k := by
  rcases Nat.even_or_odd k with hev | hodd
  · simp only [hev, ↓reduceIte]
    rw [expCongSym_def, expCongSym_def, Int.cast_neg, neg_pow, hev.neg_one_pow, one_mul]
  · have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
    simp only [hnot, ↓reduceIte]
    rcases expCongSym_mem_trichotomy a n k with ha1 | haneg | ha0
    · have ha1' : (a : ZMod n) ^ k = 1 := (expCongSym_eq_one_iff a n k).mp ha1
      rw [ha1, expCongSym_eq_neg_one_iff (-a) hn k, Int.cast_neg, neg_pow, hodd.neg_one_pow,
        ha1', mul_one]
    · have haneg' : (a : ZMod n) ^ k = -1 := (expCongSym_eq_neg_one_iff a hn k).mp haneg
      rw [haneg, neg_neg, expCongSym_eq_one_iff, Int.cast_neg, neg_pow, hodd.neg_one_pow, haneg',
        neg_mul_neg, mul_one]
    · obtain ⟨ha1', haneg'⟩ := (expCongSym_eq_zero_iff a n k).mp ha0
      rw [ha0, neg_zero, expCongSym_eq_zero_iff, Int.cast_neg, neg_pow, hodd.neg_one_pow,
        neg_one_mul]
      exact ⟨fun h ↦ haneg' (neg_eq_iff_eq_neg.mp h), fun h ↦ ha1' (neg_inj.mp h)⟩

/-! ### Congruence Solvability, Residue Partition, and Higher Power Residues (Section 4) -/

/-- Theorem 4.1 (`Symbol and Solvability of a^k ≡ ±1`): for `3 ≤ n`, `1 ≤ k`, and `a` coprime
to `n`, `a ^ k ≡ 1 [ZMOD n]` holds iff `(a / n)_k = 1`, and `a ^ k ≡ -1 [ZMOD n]` holds iff
`(a / n)_k = -1`. -/
theorem expCongSym_solvability_iff {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    {a : ℤ} (ha : IsCoprime a n) :
    (a ^ k ≡ 1 [ZMOD n] ↔ expCongSym a n k = 1) ∧
      (a ^ k ≡ -1 [ZMOD n] ↔ expCongSym a n k = -1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨x, y, hxy⟩ := ha
  have hax : (a : ZMod n) * (x : ZMod n) = 1 := by
    have hcast : ((x * a + y * (n : ℤ) : ℤ) : ZMod n) = ((1 : ℤ) : ZMod n) := by rw [hxy]
    push_cast at hcast
    rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm] at hcast
    exact hcast
  let u : (ZMod n)ˣ :=
    ⟨(a : ZMod n), (x : ZMod n), hax, mul_comm (a : ZMod n) (x : ZMod n) ▸ hax⟩
  have hsym : expCongSym a n (m + 1) = unitExpCongSym u (m + 1) :=
    expCongSym_eq_unitExpCongSym a u rfl (m + 1)
  rw [hsym, unitExpCongSym_eq_one_iff, unitExpCongSym_eq_neg_one_iff hn]
  have hpow1 : a ^ (m + 1) ≡ 1 [ZMOD n] ↔ u ^ (m + 1) = 1 := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one, ← Units.val_inj,
      Units.val_pow_eq_pow_val, Units.val_one]
  have hpow_neg : a ^ (m + 1) ≡ -1 [ZMOD n] ↔ u ^ (m + 1) = -1 := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_neg, Int.cast_one,
      ← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  exact ⟨hpow1, hpow_neg⟩

/-- Corollary 4.1 (`Criterion for Insolubility`): if `(a / n)_k = 0`, then neither
`a ^ k ≡ 1 [ZMOD n]` nor `a ^ k ≡ -1 [ZMOD n]` holds. -/
theorem not_modEq_pm_one_of_expCongSym_eq_zero {a : ℤ} {n k : ℕ} (h : expCongSym a n k = 0) :
    ¬ (a ^ k ≡ 1 [ZMOD n]) ∧ ¬ (a ^ k ≡ -1 [ZMOD n]) := by
  rw [expCongSym_eq_zero_iff] at h
  refine ⟨?_, ?_⟩
  · intro hm
    apply h.1
    exact_mod_cast (ZMod.intCast_eq_intCast_iff (a ^ k) 1 n).mpr hm
  · intro hm
    apply h.2
    exact_mod_cast (ZMod.intCast_eq_intCast_iff (a ^ k) (-1) n).mpr hm

/-- Theorem 4.3 (`Partition of Residue Classes`): the subset `R_1` of `(ZMod n)ˣ` where
`unitExpCongSym u k = 1`. -/
def resPos (n k : ℕ) [NeZero n] : Finset (ZMod n)ˣ :=
  Finset.univ.filter fun u ↦ unitExpCongSym u k = 1

/-- Theorem 4.3 (`Partition of Residue Classes`): the subset `R_{-1}` of `(ZMod n)ˣ` where
`unitExpCongSym u k = -1`. -/
def resNeg (n k : ℕ) [NeZero n] : Finset (ZMod n)ˣ :=
  Finset.univ.filter fun u ↦ unitExpCongSym u k = -1

/-- Theorem 4.3 (`Partition of Residue Classes`): the subset `R_0` of `(ZMod n)ˣ` where
`unitExpCongSym u k = 0`. -/
def resZero (n k : ℕ) [NeZero n] : Finset (ZMod n)ˣ :=
  Finset.univ.filter fun u ↦ unitExpCongSym u k = 0

@[simp]
theorem mem_resPos_iff {n k : ℕ} [NeZero n] {u : (ZMod n)ˣ} :
    u ∈ resPos n k ↔ unitExpCongSym u k = 1 := by
  simp [resPos]

@[simp]
theorem mem_resNeg_iff {n k : ℕ} [NeZero n] {u : (ZMod n)ˣ} :
    u ∈ resNeg n k ↔ unitExpCongSym u k = -1 := by
  simp [resNeg]

@[simp]
theorem mem_resZero_iff {n k : ℕ} [NeZero n] {u : (ZMod n)ˣ} :
    u ∈ resZero n k ↔ unitExpCongSym u k = 0 := by
  simp [resZero]

/-- Theorem 4.3 (`Partition of Residue Classes`): `R_1`, `R_{-1}`, and `R_0` are pairwise
disjoint and partition `(ZMod n)ˣ`. -/
theorem resPart_pairwiseDisjoint (n k : ℕ) [NeZero n] :
    Disjoint (resPos n k) (resNeg n k) ∧
      Disjoint (resPos n k) (resZero n k) ∧
      Disjoint (resNeg n k) (resZero n k) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [Finset.disjoint_left] <;>
    intro u hu1 hu2 <;>
    simp only [mem_resPos_iff, mem_resNeg_iff, mem_resZero_iff] at hu1 hu2 <;>
    omega

/-- Theorem 4.3 (`Partition of Residue Classes`): `R_1 ∪ R_{-1} ∪ R_0 = Finset.univ`. -/
theorem resPart_union (n k : ℕ) [NeZero n] :
    resPos n k ∪ resNeg n k ∪ resZero n k = Finset.univ := by
  ext u
  simp only [Finset.mem_union, mem_resPos_iff, mem_resNeg_iff, mem_resZero_iff, Finset.mem_univ,
    iff_true]
  rcases unitExpCongSym_mem_trichotomy u k with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- Theorem 4.5 (`Cubic and Higher Residues`) & Corollary 4.2 (`Generalized Residue Testing`):
for a prime `p`, `m ≥ 1` dividing `p - 1`, `k = (p - 1) / m`, and `¬ ((p : ℤ) ∣ a)`,
`(a / p)_k = 1` iff `a` is an `m`-th power residue modulo `p`. -/
theorem expCongSym_eq_one_iff_isNthPower_prime (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m)
    (hmp : m ∣ p - 1) {a : ℤ} (ha : ¬ ((p : ℤ) ∣ a)) :
    expCongSym a p ((p - 1) / m) = 1 ↔ ∃ b : ℤ, a ≡ b ^ m [ZMOD p] := by
  have hp_prime : Nat.Prime p := @Fact.out (Nat.Prime p) _
  have haz : (a : ZMod p) ≠ 0 := by
    intro hz
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz)
  rw [expCongSym_eq_one_iff]
  constructor
  · intro hpow
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
    let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) haz
    have hu_pow : u ^ ((p - 1) / m) = 1 := by
      ext
      simpa [u] using hpow
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hr_pow : g ^ (r * (((p - 1) / m : ℕ) : ℤ)) = 1 := by
      rw [zpow_mul, hr, zpow_natCast, hu_pow]
    have hdvd_p1 : ((p - 1 : ℕ) : ℤ) ∣ r * (((p - 1) / m : ℕ) : ℤ) := by
      have hmod := zpow_eq_zpow_iff_modEq.mp (hr_pow.trans (zpow_zero g).symm)
      rw [hord, Int.modEq_zero_iff_dvd] at hmod
      exact hmod
    have hp1_fac : ((p - 1 : ℕ) : ℤ) = (m : ℤ) * (((p - 1) / m : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hmp).symm
    have hdiv_pos : 0 < (p - 1) / m :=
      Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hp_prime.one_lt) hmp) (by omega)
    have hm_dvd_r : (m : ℤ) ∣ r := by
      rw [hp1_fac] at hdvd_p1
      obtain ⟨q, hq⟩ := hdvd_p1
      refine ⟨q, ?_⟩
      have hne : (((p - 1) / m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hdiv_pos.ne'
      apply mul_right_cancel₀ hne
      calc
        r * (((p - 1) / m : ℕ) : ℤ) = ((m : ℤ) * (((p - 1) / m : ℕ) : ℤ)) * q := hq
        _ = ((m : ℤ) * q) * (((p - 1) / m : ℕ) : ℤ) := by ring
    obtain ⟨q, rfl⟩ := hm_dvd_r
    let v : (ZMod p)ˣ := g ^ q
    refine ⟨(v.val.val : ℤ), ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hv_pow : v ^ m = u := by
      dsimp [v]
      rw [← zpow_natCast, ← zpow_mul, mul_comm q (m : ℤ), hr]
    have hval := congr_arg Units.val hv_pow
    simpa [u] using hval.symm
  · rintro ⟨b, hb⟩
    have hbz : (a : ZMod p) = (b : ZMod p) ^ m := by
      exact_mod_cast (ZMod.intCast_eq_intCast_iff a (b ^ m) p).mpr hb
    have hb_ne : (b : ZMod p) ≠ 0 := by
      intro hb0
      rw [hb0, zero_pow (by omega)] at hbz
      exact haz hbz
    rw [hbz, ← pow_mul, Nat.mul_div_cancel' hmp]
    exact ZMod.pow_card_sub_one_eq_one hb_ne

/-- Theorem 4.5 (`Cubic and Higher Residues`) & Corollary 4.2 (`Generalized Residue Testing`,
congruence hypothesis `p ≡ 1 [MOD m]`): for a prime `p`, `m ≥ 1` with `p ≡ 1 [MOD m]`, and
`¬ ((p : ℤ) ∣ a)`, `(a / p)_{(p - 1) / m} = 1` iff `a` is an `m`-th power residue modulo `p`. -/
theorem expCongSym_eq_one_iff_isNthPower_prime_modEq (p : ℕ) [Fact p.Prime] {m : ℕ}
    (hm : 1 ≤ m) (hpm : p ≡ 1 [MOD m]) {a : ℤ} (ha : ¬ ((p : ℤ) ∣ a)) :
    expCongSym a p ((p - 1) / m) = 1 ↔ ∃ b : ℤ, a ≡ b ^ m [ZMOD p] := by
  have hp_prime : Nat.Prime p := @Fact.out (Nat.Prime p) _
  have hmp : m ∣ p - 1 := (Nat.modEq_iff_dvd' hp_prime.one_lt.le).mp hpm.symm
  exact expCongSym_eq_one_iff_isNthPower_prime p hm hmp ha

end Papers.arxiv_2510_00017
