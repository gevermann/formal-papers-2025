module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen Cung, Son Duong Hong, "On the
   largest prime divisor of polynomial and related problem", arXiv:2503.07793,
   https://arxiv.org/abs/2503.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Pell
public import Papers.arxiv_2503_07793.DivisibilityLemmas

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequence Factorial Divisibility and Pell Solution Modular Periodicity

This module supplies two reusable tools needed for the cubic and quartic theorems of Cung and
Duong Hong (`arXiv:2503.07793v1`), proved under standard Lean axioms:

1. **Sequence-based factorial divisibility (Lemma 3.1 along general sequences)**: if
   $m_n(i)$ ($i \in s$) are nonzero integer sequences bounded by $C_1 w_n^d$ with $w_n \to \infty$,
   and $M_n \ge c_2 w_n^{d+1}$ (optionally together with an extra factor $1 \le q_n < M_n$), then
   $q_n \prod_{i \in s} m_n(i) \mid |M_n|!$ for all sufficiently large $n$. We also derive
   corresponding `Nat.maxPrimeFac` ($P^+$) upper bounds.
2. **Pell solution sequences and modular periodicity**: for a positive non-square integer $D$, we
   define the Pell solution sequences `pellR` ($r_n$) and `pellS` ($s_n$) via Mathlib's
   `Pell.Solution₁ D`, establish their monotonicity, growth bounds, and second-order linear
   recurrences $r_{n+2} = 2 r_1 r_{n+1} - r_n$ and $s_{n+2} = 2 r_1 s_{n+1} - s_n$, and prove by
   the pigeonhole principle on $(s_i, s_{i+1}) \bmod M$ that every modulus $M \ge 1$ divides
   $s_n$ for infinitely many positive indices $n$.

## Main declarations

- `Papers.arxiv_2503_07793.mul_lt_prod_seq_dvd_factorial_of_poly_bound`: sequence version of
  Lemma 3.1 including an additional positive factor $q_n < M_n$.
- `Papers.arxiv_2503_07793.prod_seq_dvd_factorial_of_poly_bound`: sequence version of Lemma 3.1
  for products $\prod_{i \in s} m_n(i)$.
- `Papers.arxiv_2503_07793.maxPrimeFac_mul_prod_seq_lt_const_mul_pow`: real-valued $P^+$ bound
  for divisors of bounded sequence products.
- `Papers.arxiv_2503_07793.pellFund`, `Papers.arxiv_2503_07793.pellR`,
  `Papers.arxiv_2503_07793.pellS`: Pell solution sequences $(r_n, s_n)$ for $r^2 - D s^2 = 1$.
- `Papers.arxiv_2503_07793.exists_infinite_pellS_dvd`,
  `Papers.arxiv_2503_07793.infinite_pellS_dvd`: modular periodicity giving infinitely many
  $n \ge 1$ with $(M : \mathbb{Z}) \mid s_n$.

## Source correspondence

- `main.tex`, Section 3, Lemma 3.1 (lines 104–121) and Section 3.2
  (lines 214–217): `prod_seq_dvd_factorial_of_poly_bound`,
  `maxPrimeFac_mul_prod_seq_lt_const_mul_pow`.
- `main.tex`, Section 3.3, Case 1 (lines 240–252) and Case 2
  (lines 271–281): `mul_lt_prod_seq_dvd_factorial_of_poly_bound`, `pellR`, `pellS`,
  `pellR_add_two`, `pellS_add_two`, `exists_infinite_pellS_dvd`.
-/

open scoped BigOperators
open Finset

namespace Papers.arxiv_2503_07793

/-! ### 1. Sequence-Based Factorial Divisibility and Largest Prime Factor Bounds -/

private lemma div_le_factorization_factorial {m p : ℕ} (hp : p.Prime) :
    m / p ≤ m.factorial.factorization p := by
  set q := m / p
  have hdvd : (p * q).factorial ∣ m.factorial :=
    Nat.factorial_dvd_factorial (Nat.mul_div_le m p)
  have hle : (p * q).factorial.factorization ≤ m.factorial.factorization :=
    (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr hdvd
  have hval := hle p
  rw [Nat.factorization_factorial_mul hp] at hval
  omega

private lemma natAbs_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.prod_cons, Finset.prod_cons, Int.natAbs_mul, ih]

private lemma sq_le_two_pow_of_five_le : ∀ n : ℕ, 5 ≤ n → n ^ 2 ≤ 2 ^ n
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, h => absurd h (by omega)
  | 3, h => absurd h (by omega)
  | 4, h => absurd h (by omega)
  | 5, _ => by norm_num
  | n + 6, _ => by
    have ih := sq_le_two_pow_of_five_le (n + 5) (by omega)
    have hpow : 2 ^ (n + 6) = 2 * 2 ^ (n + 5) := by ring
    nlinarith

private lemma exists_nat_mul_pow_lt_two_pow_div (C A d : ℕ) (hC : 1 ≤ C) (hA : 1 ≤ A) :
    ∃ N : ℕ, ∀ n ≥ N, C * n ^ d < 2 ^ (n / A) := by
  set B : ℕ := C * (2 * A) ^ d + 1
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have htend : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ d / (2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  have hev := htend.eventually (gt_mem_nhds (inv_pos.mpr hB_pos))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨max A (A * M), fun n hn ↦ ?_⟩
  set m : ℕ := n / A
  have hm_ge_M : M ≤ m := by
    have hAM : M * A ≤ n := by
      have := le_of_max_le_right hn
      linarith
    exact (Nat.le_div_iff_mul_le hA).mpr hAM
  have hn_le : n ≤ 2 * A * m := by
    have hm_ge_one : 1 ≤ m := (Nat.le_div_iff_mul_le hA).mpr (by omega)
    have hlt : n < A * (m + 1) := Nat.lt_mul_div_succ n hA
    nlinarith
  have hBm : B * m ^ d < 2 ^ m := by
    have hreal : (m : ℝ) ^ d / (2 : ℝ) ^ m < ((B : ℝ))⁻¹ := hM m hm_ge_M
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [div_lt_iff₀ h2pos, inv_eq_one_div, div_mul_eq_mul_div, lt_div_iff₀ hB_pos] at hreal
    have hcast : ((B * m ^ d : ℕ) : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hcast
  calc C * n ^ d
    _ ≤ C * (2 * A * m) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn_le d)
    _ = C * (2 * A) ^ d * m ^ d := by ring
    _ ≤ B * m ^ d := Nat.mul_le_mul_right (m ^ d) (Nat.le_succ _)
    _ < 2 ^ m := hBm

private lemma exists_nat_mul_pow_lt_two_pow (C d : ℕ) (hC : 1 ≤ C) :
    ∃ E : ℕ, ∀ e ≥ E, C * e ^ d < 2 ^ e := by
  obtain ⟨E, hE⟩ := exists_nat_mul_pow_lt_two_pow_div C 1 d hC le_rfl
  exact ⟨E, fun e he ↦ by simpa using hE e he⟩

public section

/-- Sequence-based Lemma 3.1 with an additional sublinear factor `1 ≤ q n < M n`:
if `m n i` (`i ∈ s`) are nonzero and bounded by `C₁ * (w n) ^ d` with `w n → ∞`, while
`c₂ * (w n) ^ (d + 1) ≤ M n` and `1 ≤ q n < M n`, then `q n * ∏ i ∈ s, m n i` divides
`|M n|!` for all sufficiently large `n`. -/
theorem mul_lt_prod_seq_dvd_factorial_of_poly_bound {ι : Type*} (s : Finset ι)
    (m : ℕ → ι → ℤ) (q M : ℕ → ℤ) (w : ℕ → ℕ) (N₀ d C₁ c₂ : ℕ)
    (hC₁ : 0 < C₁) (hc₂ : 0 < c₂)
    (hwt : ∀ B : ℕ, ∃ K : ℕ, ∀ n ≥ K, B ≤ w n)
    (hm : ∀ n ≥ N₀, ∀ i ∈ s, m n i ≠ 0 ∧ (m n i).natAbs ≤ C₁ * w n ^ d)
    (hq : ∀ n ≥ N₀, 1 ≤ q n ∧ q n < M n)
    (hM : ∀ n ≥ N₀, ((c₂ * w n ^ (d + 1) : ℕ) : ℤ) ≤ M n) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < M n ∧ (q n * ∏ i ∈ s, m n i) ∣ ((M n).natAbs.factorial : ℤ) := by
  classical
  set A : ℕ := 2 * C₁ * (s.card + 1)
  have hA : 1 ≤ A := by
    have : 1 ≤ 2 * C₁ := by omega
    have : 1 ≤ s.card + 1 := Nat.le_add_left 1 _
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨W_exp, hW_exp⟩ := exists_nat_mul_pow_lt_two_pow_div C₁ A d hC₁ hA
  obtain ⟨E₀, hE₀⟩ := exists_nat_mul_pow_lt_two_pow ((2 * C₁) ^ (d + 1)) (d + 1)
    (Nat.pow_pos (by omega))
  set W : ℕ := max 16 (max W_exp (2 * C₁ * E₀))
  obtain ⟨K, hK⟩ := hwt W
  refine ⟨max N₀ K, fun n hn ↦ ?_⟩
  have hn₀ : N₀ ≤ n := le_trans (le_max_left N₀ K) hn
  have hnK : K ≤ n := le_trans (le_max_right N₀ K) hn
  have hw_ge : W ≤ w n := hK n hnK
  have hq_ge : 1 ≤ q n := (hq n hn₀).1
  have hq_lt : q n < M n := (hq n hn₀).2
  have hM_pos : 0 < M n := by linarith
  refine ⟨hM_pos, ?_⟩
  set u : ℕ := w n
  set Mₙ : ℕ := (M n).natAbs
  set Q : ℕ := (q n).natAbs
  set a : ι → ℕ := fun i ↦ (m n i).natAbs
  have hu16 : 16 ≤ u := le_trans (le_max_left _ _) hw_ge
  have hu1 : 1 ≤ u := by omega
  have hu_exp : W_exp ≤ u :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw_ge
  have hu_E₀ : 2 * C₁ * E₀ ≤ u :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw_ge
  have hQ_ne : Q ≠ 0 := by
    have : (1 : ℤ) ≤ q n := hq_ge
    omega
  have hQ_lt_Mₙ : Q < Mₙ := by
    have h1 : (Q : ℤ) = q n := Int.natAbs_of_nonneg (by omega)
    have h2 : (Mₙ : ℤ) = M n := Int.natAbs_of_nonneg hM_pos.le
    omega
  have hu_pow_le_M : u ^ (d + 1) ≤ Mₙ := by
    have hM_cast : (Mₙ : ℤ) = M n := Int.natAbs_of_nonneg hM_pos.le
    have hle1 : u ^ (d + 1) ≤ c₂ * u ^ (d + 1) := Nat.le_mul_of_pos_left _ hc₂
    have hle2 : ((c₂ * u ^ (d + 1) : ℕ) : ℤ) ≤ (Mₙ : ℤ) := by
      rw [hM_cast]
      exact hM n hn₀
    exact hle1.trans (Int.ofNat_le.mp hle2)
  have hM16 : 16 ≤ Mₙ := by
    have : u ≤ u ^ (d + 1) := Nat.le_self_pow (Nat.succ_ne_zero d) u
    omega
  have ha_ne : ∀ i ∈ s, a i ≠ 0 := fun i hi ↦ Int.natAbs_ne_zero.mpr (hm n hn₀ i hi).1
  have ha_le : ∀ i ∈ s, a i ≤ C₁ * u ^ d := fun i hi ↦ (hm n hn₀ i hi).2
  suffices hdvd_nat : (Q * ∏ i ∈ s, a i) ∣ Mₙ.factorial by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul, natAbs_finset_prod]
    exact hdvd_nat
  have hprod_ne : (∏ i ∈ s, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr ha_ne
  rw [← Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hQ_ne hprod_ne) (Nat.factorial_ne_zero Mₙ)]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul hQ_ne hprod_ne, Finsupp.add_apply, Nat.factorization_prod_apply ha_ne]
    refine le_trans ?_ (div_le_factorization_factorial hp)
    refine (Nat.le_div_iff_mul_le hp.pos).mpr ?_
    rw [mul_comm]
    set eQ : ℕ := Q.factorization p
    by_cases hsum0 : ∑ i ∈ s, (a i).factorization p = 0
    · rw [hsum0, add_zero]
      by_cases heQ0 : eQ = 0
      · simp [heQ0]
      · by_cases heQ1 : eQ = 1
        · have hpQ : p ≤ Q := by
            calc p = p ^ 1 := (pow_one p).symm
              _ = p ^ eQ := by rw [heQ1]
              _ ≤ Q := Nat.ordProj_le p hQ_ne
          rw [heQ1, mul_one]
          omega
        · have heQ2 : 2 ≤ eQ := by omega
          have hpeQ : p ^ eQ ≤ Q := Nat.ordProj_le p hQ_ne
          have hp2 : p ^ 2 ≤ Mₙ :=
            (Nat.pow_le_pow_right hp.pos heQ2).trans (hpeQ.trans hQ_lt_Mₙ.le)
          have h2e : 2 ^ eQ ≤ Mₙ :=
            (Nat.pow_le_pow_left hp.two_le eQ).trans (hpeQ.trans hQ_lt_Mₙ.le)
          have he2 : eQ ^ 2 ≤ Mₙ := by
            by_cases he4 : eQ ≤ 4
            · calc eQ ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left he4 2
                _ = 16 := by norm_num
                _ ≤ Mₙ := hM16
            · exact (sq_le_two_pow_of_five_le eQ (by omega)).trans h2e
          have hsq : (p * eQ) ^ 2 ≤ Mₙ ^ 2 := by
            calc (p * eQ) ^ 2 = p ^ 2 * eQ ^ 2 := by ring
              _ ≤ Mₙ * Mₙ := Nat.mul_le_mul hp2 he2
              _ = Mₙ ^ 2 := by ring
          exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hsq
    · obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum0
      have hp_le : p ≤ C₁ * u ^ d := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ ((a i₀).factorization p) :=
            Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.mpr hi₀_ne)
          _ ≤ a i₀ := Nat.ordProj_le p (ha_ne i₀ hi₀_mem)
          _ ≤ C₁ * u ^ d := ha_le i₀ hi₀_mem
      have hQ_part : 2 * p * eQ ≤ Mₙ := by
        have hC_part : 2 * C₁ * u ^ d * eQ ≤ Mₙ := by
          by_cases heQ_lt : eQ < E₀
          · calc 2 * C₁ * u ^ d * eQ
              _ ≤ 2 * C₁ * u ^ d * E₀ := Nat.mul_le_mul_left _ heQ_lt.le
              _ = (2 * C₁ * E₀) * u ^ d := by ring
              _ ≤ u * u ^ d := Nat.mul_le_mul_right _ hu_E₀
              _ = u ^ (d + 1) := by rw [pow_succ']
              _ ≤ Mₙ := hu_pow_le_M
          · have h2e : 2 ^ eQ ≤ Mₙ := by
              calc 2 ^ eQ ≤ p ^ eQ := Nat.pow_le_pow_left hp.two_le eQ
                _ ≤ Q := Nat.ordProj_le p hQ_ne
                _ ≤ Mₙ := hQ_lt_Mₙ.le
            have hpow_le : (2 * C₁ * u ^ d * eQ) ^ (d + 1) ≤ Mₙ ^ (d + 1) := by
              calc (2 * C₁ * u ^ d * eQ) ^ (d + 1)
                _ = ((2 * C₁) ^ (d + 1) * eQ ^ (d + 1)) * (u ^ (d + 1)) ^ d := by ring
                _ ≤ 2 ^ eQ * Mₙ ^ d :=
                  Nat.mul_le_mul (hE₀ eQ (by omega)).le (Nat.pow_le_pow_left hu_pow_le_M d)
                _ ≤ Mₙ * Mₙ ^ d := Nat.mul_le_mul_right _ h2e
                _ = Mₙ ^ (d + 1) := by ring
            exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero d)).mp hpow_le
        calc 2 * p * eQ ≤ 2 * (C₁ * u ^ d) * eQ := by gcongr
          _ = 2 * C₁ * u ^ d * eQ := by ring
          _ ≤ Mₙ := hC_part
      have hsum_part : 2 * p * ∑ i ∈ s, (a i).factorization p ≤ Mₙ := by
        have he_le : ∀ i ∈ s, (a i).factorization p ≤ u / A := by
          intro i hi
          have h2pow : 2 ^ ((a i).factorization p) < 2 ^ (u / A) := by
            calc 2 ^ ((a i).factorization p)
              _ ≤ p ^ ((a i).factorization p) := Nat.pow_le_pow_left hp.two_le _
              _ ≤ a i := Nat.ordProj_le p (ha_ne i hi)
              _ ≤ C₁ * u ^ d := ha_le i hi
              _ < 2 ^ (u / A) := hW_exp u hu_exp
          exact le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2pow)
        have hsum_le : ∑ i ∈ s, (a i).factorization p ≤ s.card * (u / A) := by
          calc ∑ i ∈ s, (a i).factorization p
            _ ≤ ∑ _i ∈ s, (u / A) := Finset.sum_le_sum he_le
            _ = s.card * (u / A) := by simp
        have h2C_sum : 2 * C₁ * ∑ i ∈ s, (a i).factorization p ≤ u := by
          calc 2 * C₁ * ∑ i ∈ s, (a i).factorization p
            _ ≤ 2 * C₁ * (s.card * (u / A)) := Nat.mul_le_mul_left _ hsum_le
            _ ≤ 2 * C₁ * ((s.card + 1) * (u / A)) := by gcongr; omega
            _ = A * (u / A) := by simp only [A]; ring
            _ ≤ u := Nat.mul_div_le u A
        calc 2 * p * ∑ i ∈ s, (a i).factorization p
          _ ≤ 2 * (C₁ * u ^ d) * ∑ i ∈ s, (a i).factorization p := by gcongr
          _ = u ^ d * (2 * C₁ * ∑ i ∈ s, (a i).factorization p) := by ring
          _ ≤ u ^ d * u := Nat.mul_le_mul_left _ h2C_sum
          _ = u ^ (d + 1) := by rw [pow_succ]
          _ ≤ Mₙ := hu_pow_le_M
      rw [mul_add]
      linarith
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Sequence-based Lemma 3.1: if `m n i` (`i ∈ s`) are nonzero integer sequences bounded in
absolute value by `C₁ * (w n) ^ d` with `w n → ∞`, and `c₂ * (w n) ^ (d + 1) ≤ M n`, then
`∏ i ∈ s, m n i` divides `|M n|!` for all sufficiently large `n`. -/
theorem prod_seq_dvd_factorial_of_poly_bound {ι : Type*} (s : Finset ι)
    (m : ℕ → ι → ℤ) (M : ℕ → ℤ) (w : ℕ → ℕ) (N₀ d C₁ c₂ : ℕ)
    (hC₁ : 0 < C₁) (hc₂ : 0 < c₂)
    (hwt : ∀ B : ℕ, ∃ K : ℕ, ∀ n ≥ K, B ≤ w n)
    (hm : ∀ n ≥ N₀, ∀ i ∈ s, m n i ≠ 0 ∧ (m n i).natAbs ≤ C₁ * w n ^ d)
    (hM : ∀ n ≥ N₀, ((c₂ * w n ^ (d + 1) : ℕ) : ℤ) ≤ M n) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < M n ∧ (∏ i ∈ s, m n i) ∣ ((M n).natAbs.factorial : ℤ) := by
  obtain ⟨K₂, hK₂⟩ := hwt 2
  have hM_gt : ∀ n ≥ max N₀ K₂, (1 : ℤ) < M n := by
    intro n hn
    have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn₂ : K₂ ≤ n := le_trans (le_max_right _ _) hn
    have hw2 : 2 ≤ w n := hK₂ n hn₂
    have hpow : (2 : ℕ) ≤ c₂ * w n ^ (d + 1) := by
      calc 2 ≤ w n := hw2
        _ ≤ w n ^ (d + 1) := Nat.le_self_pow (Nat.succ_ne_zero d) (w n)
        _ ≤ c₂ * w n ^ (d + 1) := Nat.le_mul_of_pos_left _ hc₂
    have hcast : (2 : ℤ) ≤ ((c₂ * w n ^ (d + 1) : ℕ) : ℤ) := by exact_mod_cast hpow
    have hMn := hM n hn₀
    linarith
  obtain ⟨N, hN⟩ := mul_lt_prod_seq_dvd_factorial_of_poly_bound s m (fun _ ↦ 1) M w
    (max N₀ K₂) d C₁ c₂ hC₁ hc₂ hwt
    (fun n hn i hi ↦ hm n (le_trans (le_max_left _ _) hn) i hi)
    (fun n hn ↦ ⟨le_rfl, hM_gt n hn⟩)
    (fun n hn ↦ hM n (le_trans (le_max_left _ _) hn))
  refine ⟨N, fun n hn ↦ ?_⟩
  simpa using hN n hn

/-- Monotonicity of `Nat.maxPrimeFac` under divisibility of nonzero natural numbers. -/
theorem maxPrimeFac_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) :
    a.maxPrimeFac ≤ b.maxPrimeFac := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have ha_le : a.maxPrimeFac ≤ 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha1 with rfl | rfl <;> simp
    exact ha_le.trans (Nat.one_le_maxPrimeFac_iff.mpr (Nat.one_le_iff_ne_zero.mpr hb))
  · exact (Nat.maxPrimeFac_le_iff ha1).mpr fun p hp hpa ↦
      Nat.le_maxPrimeFac hb hp (hpa.trans hdvd)

private lemma exists_dvd_of_dvd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdvd) (not_le.mpr hp.one_lt)
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpt
    · exact ⟨a, Finset.mem_insert_self a t, hpa⟩
    · obtain ⟨i, hi, hpi⟩ := ih hpt
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- If every factor `f i` (`i ∈ s`) is nonzero and bounded by `B ≥ 1`, then the largest prime
factor of `∏ i ∈ s, f i` is at most `B`. -/
theorem maxPrimeFac_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) {B : ℕ} (hB : 1 ≤ B)
    (hf : ∀ i ∈ s, f i ≠ 0 ∧ f i ≤ B) :
    (∏ i ∈ s, f i).maxPrimeFac ≤ B := by
  by_cases h1 : ∏ i ∈ s, f i ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
    · simp [h0]
    · simp [h1', hB]
  · refine (Nat.maxPrimeFac_le_iff (by omega)).mpr fun p hp hdvd ↦ ?_
    obtain ⟨i, hi, hpi⟩ := exists_dvd_of_dvd_finset_prod s f hp hdvd
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (hf i hi).1) hpi).trans (hf i hi).2

/-- Any integer dividing a product `∏ i ∈ s, m i` whose factors are nonzero and bounded in
`natAbs` by `C₁ * w ^ d` satisfies `z.natAbs.maxPrimeFac ≤ C₁ * w ^ d`. -/
theorem maxPrimeFac_dvd_prod_seq_le {ι : Type*} (s : Finset ι) (m : ι → ℤ) {z : ℤ}
    (hdvd : z ∣ ∏ i ∈ s, m i) {w d C₁ : ℕ} (hC₁ : 0 < C₁) (hw : 1 ≤ w)
    (hm : ∀ i ∈ s, m i ≠ 0 ∧ (m i).natAbs ≤ C₁ * w ^ d) :
    z.natAbs.maxPrimeFac ≤ C₁ * w ^ d := by
  have hprod_ne : (∏ i ∈ s, (m i).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ Int.natAbs_ne_zero.mpr (hm i hi).1
  have hdvd_nat : z.natAbs ∣ ∏ i ∈ s, (m i).natAbs := by
    rw [← natAbs_finset_prod]
    exact Int.natAbs_dvd_natAbs.mpr hdvd
  have hB : 1 ≤ C₁ * w ^ d := Nat.mul_pos hC₁ (Nat.pow_pos hw)
  have hz_le := maxPrimeFac_le_of_dvd hprod_ne hdvd_nat
  have hprod_le := maxPrimeFac_prod_le s (fun i ↦ (m i).natAbs) hB
    (fun i hi ↦ ⟨Int.natAbs_ne_zero.mpr (hm i hi).1, (hm i hi).2⟩)
  exact hz_le.trans hprod_le

/-- Real-valued `Nat.maxPrimeFac` bound for divisors of a bounded product sequence. -/
theorem maxPrimeFac_mul_prod_seq_lt_const_mul_pow {ι : Type*} (s : Finset ι) (m : ι → ℤ) {z : ℤ}
    (hdvd : z ∣ ∏ i ∈ s, m i) {w d C₁ : ℕ} (hC₁ : 0 < C₁) (hw : 1 ≤ w)
    (hm : ∀ i ∈ s, m i ≠ 0 ∧ (m i).natAbs ≤ C₁ * w ^ d) :
    (z.natAbs.maxPrimeFac : ℝ) < ((C₁ : ℝ) + 1) * (w : ℝ) ^ d := by
  have hle : (z.natAbs.maxPrimeFac : ℝ) ≤ (C₁ : ℝ) * (w : ℝ) ^ d := by
    exact_mod_cast maxPrimeFac_dvd_prod_seq_le s m hdvd hC₁ hw hm
  have hw_pos : (0 : ℝ) < (w : ℝ) ^ d := pow_pos (by exact_mod_cast hw) d
  linarith

/-! ### 2. Pell Solution Sequences and Modular Periodicity -/

/-- A fixed positive solution `a₁ : Pell.Solution₁ D` (with `1 < a₁.x` and `0 < a₁.y`) for a
positive non-square integer `D`. -/
noncomputable def pellFund (D : ℤ) (hD_pos : 0 < D) (hD_ns : ¬ IsSquare D) :
    Pell.Solution₁ D :=
  (Pell.Solution₁.exists_pos_of_not_isSquare hD_pos hD_ns).choose

/-- The `x`-coordinate of `pellFund D hD_pos hD_ns` exceeds `1`. -/
theorem pellFund_one_lt_x {D : ℤ} (hD_pos : 0 < D) (hD_ns : ¬ IsSquare D) :
    1 < (pellFund D hD_pos hD_ns).x :=
  (Pell.Solution₁.exists_pos_of_not_isSquare hD_pos hD_ns).choose_spec.1

/-- The `x`-coordinate of `pellFund D hD_pos hD_ns` is positive. -/
theorem pellFund_x_pos {D : ℤ} (hD_pos : 0 < D) (hD_ns : ¬ IsSquare D) :
    0 < (pellFund D hD_pos hD_ns).x :=
  lt_trans zero_lt_one (pellFund_one_lt_x hD_pos hD_ns)

/-- The `y`-coordinate of `pellFund D hD_pos hD_ns` is positive. -/
theorem pellFund_y_pos {D : ℤ} (hD_pos : 0 < D) (hD_ns : ¬ IsSquare D) :
    0 < (pellFund D hD_pos hD_ns).y :=
  (Pell.Solution₁.exists_pos_of_not_isSquare hD_pos hD_ns).choose_spec.2

/-- The Pell `r_n` sequence generated by `a₁ : Pell.Solution₁ D`, defined as `(a₁ ^ n).x`. -/
@[expose] def pellR {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) : ℤ :=
  (a₁ ^ n).x

/-- The Pell `s_n` sequence generated by `a₁ : Pell.Solution₁ D`, defined as `(a₁ ^ n).y`. -/
@[expose] def pellS {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) : ℤ :=
  (a₁ ^ n).y

/-- Definitional characterization of `pellR`. -/
theorem pellR_def {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) :
    pellR a₁ n = (a₁ ^ n).x :=
  rfl

/-- Definitional characterization of `pellS`. -/
theorem pellS_def {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) :
    pellS a₁ n = (a₁ ^ n).y :=
  rfl

/-- Every pair `(pellR a₁ n, pellS a₁ n)` satisfies the Pell equation `r ^ 2 - D * s ^ 2 = 1`. -/
theorem pellR_sq_sub_mul_pellS_sq {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) :
    (pellR a₁ n) ^ 2 - D * (pellS a₁ n) ^ 2 = 1 :=
  (a₁ ^ n).prop

@[simp]
theorem pellR_zero {D : ℤ} (a₁ : Pell.Solution₁ D) : pellR a₁ 0 = 1 := by
  rw [pellR_def, pow_zero, Pell.Solution₁.x_one]

@[simp]
theorem pellS_zero {D : ℤ} (a₁ : Pell.Solution₁ D) : pellS a₁ 0 = 0 := by
  rw [pellS_def, pow_zero, Pell.Solution₁.y_one]

@[simp]
theorem pellR_one {D : ℤ} (a₁ : Pell.Solution₁ D) : pellR a₁ 1 = a₁.x := by
  rw [pellR_def, pow_one]

@[simp]
theorem pellS_one {D : ℤ} (a₁ : Pell.Solution₁ D) : pellS a₁ 1 = a₁.y := by
  rw [pellS_def, pow_one]

/-- One-step multiplication formula for `pellR`. -/
theorem pellR_succ {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) :
    pellR a₁ (n + 1) = pellR a₁ n * a₁.x + D * (pellS a₁ n * a₁.y) := by
  rw [pellR_def, pow_succ, Pell.Solution₁.x_mul, pellR_def, pellS_def]

/-- One-step multiplication formula for `pellS`. -/
theorem pellS_succ {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) :
    pellS a₁ (n + 1) = pellR a₁ n * a₁.y + pellS a₁ n * a₁.x := by
  rw [pellS_def, pow_succ, Pell.Solution₁.y_mul, pellR_def, pellS_def]

/-- Positivity of `pellR a₁ n` for all `n : ℕ` when `0 < a₁.x`. -/
theorem pellR_pos {D : ℤ} {a₁ : Pell.Solution₁ D} (hax : 0 < a₁.x) (n : ℕ) :
    0 < pellR a₁ n :=
  Pell.Solution₁.x_pow_pos hax n

/-- Positivity of `pellR a₁ (n + 1)` when `0 < a₁.x`. -/
theorem pellR_succ_pos {D : ℤ} {a₁ : Pell.Solution₁ D} (hax : 0 < a₁.x) (n : ℕ) :
    0 < pellR a₁ (n + 1) :=
  pellR_pos hax (n + 1)

/-- Positivity of `pellS a₁ (n + 1)` when `0 < a₁.x` and `0 < a₁.y`. -/
theorem pellS_succ_pos {D : ℤ} {a₁ : Pell.Solution₁ D} (hax : 0 < a₁.x) (hay : 0 < a₁.y)
    (n : ℕ) : 0 < pellS a₁ (n + 1) :=
  Pell.Solution₁.y_pow_succ_pos hax hay n

/-- Positivity of `pellS a₁ n` for all `0 < n` when `0 < a₁.x` and `0 < a₁.y`. -/
theorem pellS_pos {D : ℤ} {a₁ : Pell.Solution₁ D} (hax : 0 < a₁.x) (hay : 0 < a₁.y)
    {n : ℕ} (hn : 0 < n) : 0 < pellS a₁ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact pellS_succ_pos hax hay k

/-- Lower bound `1 ≤ pellR a₁ n` when `0 < a₁.x`. -/
theorem pellR_ge_one {D : ℤ} {a₁ : Pell.Solution₁ D} (hax : 0 < a₁.x) (n : ℕ) :
    1 ≤ pellR a₁ n :=
  pellR_pos hax n

/-- Nonnegativity of `pellS a₁ n` for all `n : ℕ` when `0 < a₁.x` and `0 < a₁.y`. -/
theorem pellS_nonneg {D : ℤ} {a₁ : Pell.Solution₁ D} (hax : 0 < a₁.x) (hay : 0 < a₁.y)
    (n : ℕ) : 0 ≤ pellS a₁ n := by
  cases n with
  | zero => simp
  | succ k => exact (pellS_succ_pos hax hay k).le

/-- Strict monotonicity of `pellS a₁` when `1 < a₁.x` and `0 < a₁.y`. -/
theorem pellS_strictMono {D : ℤ} {a₁ : Pell.Solution₁ D} (hax : 1 < a₁.x) (hay : 0 < a₁.y) :
    StrictMono (pellS a₁) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hr : 1 ≤ pellR a₁ n := pellR_ge_one (lt_trans zero_lt_one hax) n
  have hs : 0 ≤ pellS a₁ n := pellS_nonneg (lt_trans zero_lt_one hax) hay n
  rw [pellS_succ]
  nlinarith

/-- Strict monotonicity of `pellR a₁` when `0 ≤ D`, `1 < a₁.x`, and `0 < a₁.y`. -/
theorem pellR_strictMono {D : ℤ} (hD : 0 ≤ D) {a₁ : Pell.Solution₁ D} (hax : 1 < a₁.x)
    (hay : 0 < a₁.y) : StrictMono (pellR a₁) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hr : 1 ≤ pellR a₁ n := pellR_ge_one (lt_trans zero_lt_one hax) n
  have hs : 0 ≤ pellS a₁ n := pellS_nonneg (lt_trans zero_lt_one hax) hay n
  rw [pellR_succ]
  have hmul : 0 ≤ D * (pellS a₁ n * a₁.y) := mul_nonneg hD (mul_nonneg hs hay.le)
  nlinarith

/-- Linear lower bound `(n : ℤ) ≤ pellS a₁ n` for `1 < a₁.x` and `0 < a₁.y`. -/
theorem pellS_ge_nat {D : ℤ} {a₁ : Pell.Solution₁ D} (hax : 1 < a₁.x) (hay : 0 < a₁.y)
    (n : ℕ) : (n : ℤ) ≤ pellS a₁ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hlt : pellS a₁ k < pellS a₁ (k + 1) := pellS_strictMono hax hay (Nat.lt_succ_self k)
    push_cast
    omega

/-- Upper bound `pellR a₁ n ≤ (D + 1) * pellS a₁ n` for `n ≥ 1` when `0 ≤ D`, `0 < a₁.x`, and
`0 < a₁.y`. -/
theorem pellR_le_mul_pellS {D : ℤ} (hD : 0 ≤ D) {a₁ : Pell.Solution₁ D} (hax : 0 < a₁.x)
    (hay : 0 < a₁.y) {n : ℕ} (hn : 1 ≤ n) : pellR a₁ n ≤ (D + 1) * pellS a₁ n := by
  have hr_pos : 0 < pellR a₁ n := pellR_pos hax n
  have hs_pos : 0 < pellS a₁ n := pellS_pos hax hay hn
  have hprop : (pellR a₁ n) ^ 2 = 1 + D * (pellS a₁ n) ^ 2 := by
    linarith [pellR_sq_sub_mul_pellS_sq a₁ n]
  have hsq : (pellR a₁ n) ^ 2 ≤ ((D + 1) * pellS a₁ n) ^ 2 := by
    nlinarith [sq_nonneg D, sq_nonneg (pellS a₁ n)]
  have hnonneg : 0 ≤ (D + 1) * pellS a₁ n := mul_nonneg (by linarith) hs_pos.le
  nlinarith

/-- Second-order linear recurrence for `pellR`: `r_{n+2} = 2 * a₁.x * r_{n+1} - r_n`. -/
theorem pellR_add_two {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) :
    pellR a₁ (n + 2) = 2 * a₁.x * pellR a₁ (n + 1) - pellR a₁ n := by
  rw [show n + 2 = (n + 1) + 1 from rfl, pellR_succ, pellR_succ, pellS_succ]
  linear_combination -pellR a₁ n * a₁.prop

/-- Second-order linear recurrence for `pellS`: `s_{n+2} = 2 * a₁.x * s_{n+1} - s_n`. -/
theorem pellS_add_two {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) :
    pellS a₁ (n + 2) = 2 * a₁.x * pellS a₁ (n + 1) - pellS a₁ n := by
  rw [show n + 2 = (n + 1) + 1 from rfl, pellS_succ, pellR_succ, pellS_succ]
  linear_combination -pellS a₁ n * a₁.prop

private lemma dvd_y_pow {D : ℤ} (a : Pell.Solution₁ D) : ∀ t : ℕ, a.y ∣ (a ^ t).y
  | 0 => by simp [Pell.Solution₁.y_one]
  | t + 1 => by
    rw [pow_succ, Pell.Solution₁.y_mul]
    exact dvd_add (dvd_mul_left a.y _) (dvd_mul_of_dvd_left (dvd_y_pow a t) a.x)

/-- Divisibility along multiples of an index: `pellS a₁ p ∣ pellS a₁ (t * p)`. -/
theorem pellS_dvd_pellS_mul {D : ℤ} (a₁ : Pell.Solution₁ D) (t p : ℕ) :
    pellS a₁ p ∣ pellS a₁ (t * p) := by
  rw [pellS_def, pellS_def, mul_comm, pow_mul]
  exact dvd_y_pow (a₁ ^ p) t

/-- Pigeonhole modular periodicity for `pellS`: for every modulus `M ≥ 1` and threshold `N`,
there exists a positive index `n ≥ N` such that `(M : ℤ) ∣ pellS a₁ n`. -/
theorem exists_infinite_pellS_dvd {D : ℤ} (a₁ : Pell.Solution₁ D) {M : ℕ} (hM : 1 ≤ M)
    (N : ℕ) : ∃ n ≥ N, 1 ≤ n ∧ (M : ℤ) ∣ pellS a₁ n := by
  have : NeZero M := ⟨by omega⟩
  let f : Fin (M ^ 2 + 1) → ZMod M × ZMod M :=
    fun i ↦ ((pellS a₁ i.1 : ZMod M), (pellS a₁ (i.1 + 1) : ZMod M))
  have hcard : Fintype.card (ZMod M × ZMod M) < Fintype.card (Fin (M ^ 2 + 1)) := by
    simp [ZMod.card, pow_two]
  obtain ⟨u, v, huv, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hvals : ∃ i₁ i₂ : ℕ, i₁ < i₂ ∧
      (pellS a₁ i₁ : ZMod M) = (pellS a₁ i₂ : ZMod M) ∧
      (pellS a₁ (i₁ + 1) : ZMod M) = (pellS a₁ (i₂ + 1) : ZMod M) := by
    have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨u.1, v.1, hlt, congrArg Prod.fst hfeq, congrArg Prod.snd hfeq⟩
    · exact ⟨v.1, u.1, hgt, (congrArg Prod.fst hfeq).symm, (congrArg Prod.snd hfeq).symm⟩
  obtain ⟨i₁, i₂, hi_lt, h0, h1⟩ := hvals
  set p : ℕ := i₂ - i₁
  have hp_pos : 1 ≤ p := by omega
  have hshift : ∀ k : ℕ, k ≤ i₁ →
      (pellS a₁ (i₁ - k) : ZMod M) = (pellS a₁ (i₁ - k + p) : ZMod M) ∧
      (pellS a₁ (i₁ - k + 1) : ZMod M) = (pellS a₁ (i₁ - k + 1 + p) : ZMod M) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      have heq0 : i₁ + p = i₂ := by omega
      have heq1 : i₁ + 1 + p = i₂ + 1 := by omega
      rw [heq0, heq1]
      exact ⟨h0, h1⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      set j : ℕ := i₁ - (k + 1)
      have hj1 : j + 1 = i₁ - k := by omega
      have hj2 : j + 2 = i₁ - k + 1 := by omega
      have hj1p : j + 1 + p = i₁ - k + p := by omega
      have hj2p : j + 2 + p = i₁ - k + 1 + p := by omega
      have hrec1 : pellS a₁ j = 2 * a₁.x * pellS a₁ (j + 1) - pellS a₁ (j + 2) := by
        linarith [pellS_add_two a₁ j]
      have hrec2 : pellS a₁ (j + p) =
          2 * a₁.x * pellS a₁ (j + 1 + p) - pellS a₁ (j + 2 + p) := by
        have hstep := pellS_add_two a₁ (j + p)
        have hidx1 : j + p + 1 = j + 1 + p := by omega
        have hidx2 : j + p + 2 = j + 2 + p := by omega
        rw [hidx1, hidx2] at hstep
        linarith
      refine ⟨?_, ?_⟩
      · have hc1 : (pellS a₁ j : ZMod M) =
            2 * (a₁.x : ZMod M) * (pellS a₁ (j + 1) : ZMod M) - (pellS a₁ (j + 2) : ZMod M) := by
          have := congr_arg (Int.cast : ℤ → ZMod M) hrec1
          push_cast at this
          exact this
        have hc2 : (pellS a₁ (j + p) : ZMod M) =
            2 * (a₁.x : ZMod M) * (pellS a₁ (j + 1 + p) : ZMod M) -
              (pellS a₁ (j + 2 + p) : ZMod M) := by
          have := congr_arg (Int.cast : ℤ → ZMod M) hrec2
          push_cast at this
          exact this
        rw [hc1, hc2, hj1p, hj2p, hj1, hj2, ih0, ih1]
      · rw [hj1p, hj1]
        exact ih0
  have hp_zmod : (pellS a₁ p : ZMod M) = 0 := by
    have hz := (hshift i₁ le_rfl).1
    rw [Nat.sub_self, zero_add, pellS_zero, Int.cast_zero] at hz
    exact hz.symm
  have hp_dvd : (M : ℤ) ∣ pellS a₁ p := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hp_zmod
  set t : ℕ := max 1 N
  refine ⟨t * p, ?_, ?_, dvd_trans hp_dvd (pellS_dvd_pellS_mul a₁ t p)⟩
  · calc N ≤ t := le_max_right 1 N
      _ = t * 1 := (mul_one t).symm
      _ ≤ t * p := Nat.mul_le_mul_left t hp_pos
  · calc 1 ≤ t := le_max_left 1 N
      _ = t * 1 := (mul_one t).symm
      _ ≤ t * p := Nat.mul_le_mul_left t hp_pos

/-- Infinitude of indices `n` for which `(M : ℤ) ∣ pellS a₁ n`, for any `M ≥ 1`. -/
theorem infinite_pellS_dvd {D : ℤ} (a₁ : Pell.Solution₁ D) {M : ℕ} (hM : 1 ≤ M) :
    Set.Infinite {n : ℕ | (M : ℤ) ∣ pellS a₁ n} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hnN, _, hdvd⟩ := exists_infinite_pellS_dvd a₁ hM (N + 1)
  exact ⟨n, hdvd, by omega⟩

end

end Papers.arxiv_2503_07793
