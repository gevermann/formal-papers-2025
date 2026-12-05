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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Papers.arxiv_2503_07793.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07793.DivisibilityLemmas
import Papers.arxiv_2503_07793.PellDivisibility
import Papers.arxiv_2503_07793.Preliminaries

/-!
# Section 3.3, Case 2: Quadratic Times Quadratic Quartic Witness Construction

This module formalizes Case 2 of Theorem 3.6 in Cung and Duong Hong (`arXiv:2503.07793v1`),
under standard Lean axioms: for $P = P_1 P_2$ with $\deg P_1 = \deg P_2 = 2$ and strictly
positive coefficients on both factors, rescaling $x = c_1 z$ produces $c_1 R(z) Q(z)$ with
$R(0) = 1$, choosing a prime $p > a d f Q(f)$ and $l \ge 6$ with $\nu_p(l Q(f) + 1) = 1$ yields a
non-square discriminant $a d f^2 l v$, and the coupled Pell sequence $n_m = (k_m + f) + l f
Q(k_m + f) = u_m + v f R(u_m)$ produces five factors each bounded by $n_m / 5$.

## Main declarations

- `Papers.arxiv_2503_07793.quartic_quad_pair_posCoeffs_witnesses`: Case 2 witness family for
  positive-coefficient quadratic-times-quadratic quartics.

## Source correspondence

- `main.tex`, Section 3.3, Case 2 (lines 254–282).

## Formalization notes

- In `main.tex` lines 262–281, the paper swaps $(a, b)$ with $(d, e)$ in equation (3.6) and $Q_2$,
  omits $f$ on the right-hand side $u + v f R(u)$, gives inconsistent formulas for $Q_2, R_2$, and
  asserts $R_2(0) > \mathrm{lc}(R_2)$ (which fails when $f = 1, a > 1$). The formalization proves
  the repaired identities with $l \ge 6, v = l Q(f) + 1 \ge 7$ and the $n / 5$ valuation bound.
-/

open scoped BigOperators Polynomial
open Polynomial Finset

namespace Papers.arxiv_2503_07793

private lemma exists_nat_forall_ge_eval_pos_c2 {Q : ℤ[X]} (hlead : 0 < Q.leadingCoeff) :
    ∃ Y : ℕ, ∀ y ≥ Y, 0 < Q.eval (y : ℤ) := by
  set m := Q.natDegree
  set B : ℤ := ∑ j ∈ Finset.range m, |Q.coeff j|
  refine ⟨B.toNat + 1, fun y hy ↦ ?_⟩
  have hy_pos : (0 : ℤ) < (y : ℤ) := by exact_mod_cast (by omega : 0 < y)
  have hy_gt_B : B < (y : ℤ) := by
    linarith [Int.self_le_toNat B, (by exact_mod_cast hy : (B.toNat : ℤ) + 1 ≤ y)]
  rw [eval_eq_sum_range, Finset.sum_range_succ]
  have hlow : -((y : ℤ) ^ m) < ∑ j ∈ Finset.range m, Q.coeff j * (y : ℤ) ^ j := by
    have habs : |∑ j ∈ Finset.range m, Q.coeff j * (y : ℤ) ^ j| ≤ B * (y : ℤ) ^ (m - 1) := by
      calc |∑ j ∈ Finset.range m, Q.coeff j * (y : ℤ) ^ j|
        _ ≤ ∑ j ∈ Finset.range m, |Q.coeff j * (y : ℤ) ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range m, |Q.coeff j| * (y : ℤ) ^ j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (pow_nonneg hy_pos.le j)]
        _ ≤ ∑ j ∈ Finset.range m, |Q.coeff j| * (y : ℤ) ^ (m - 1) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ y))
              (by have := Finset.mem_range.mp hj; omega)) (abs_nonneg _)
        _ = B * (y : ℤ) ^ (m - 1) := by rw [← Finset.sum_mul]
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0]; simp
    · have hpow_gt : B * (y : ℤ) ^ (m - 1) < (y : ℤ) ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        exact mul_lt_mul_of_pos_right hy_gt_B (pow_pos hy_pos (m - 1))
      linarith [(abs_le.mp habs).1]
  have htop : (y : ℤ) ^ m ≤ Q.leadingCoeff * (y : ℤ) ^ m := by
    have h1 : (1 : ℤ) ≤ Q.leadingCoeff := hlead
    nlinarith [pow_pos hy_pos m]
  change -((y : ℤ) ^ m) < _ at hlow
  change 0 < (∑ x ∈ Finset.range m, Q.coeff x * (y : ℤ) ^ x) + Q.leadingCoeff * (y : ℤ) ^ m
  linarith

private lemma mul_le_pow_self {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) : p * e ≤ p ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    rcases eq_or_ne e 0 with rfl | he0
    · simp
    · have ih' := ih (by omega)
      have hpow : p ≤ p ^ e := le_self_pow₀ (by omega) he0
      calc p * (e + 1) = p * e + p := by ring
        _ ≤ p ^ e + p ^ e := by omega
        _ = 2 * p ^ e := by ring
        _ ≤ p * p ^ e := Nat.mul_le_mul_right _ hp
        _ = p ^ (e + 1) := by rw [pow_succ']

private lemma prime_mul_factorization_le {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    p * m.factorization p ≤ m := by
  by_cases he : m.factorization p = 0
  · simp [he]
  · exact (mul_le_pow_self hp.two_le (Nat.one_le_iff_ne_zero.mpr he)).trans (Nat.ordProj_le p hm)

private lemma const_mul_four_lt_div_five_dvd_factorial {K₀ f₁ f₂ f₃ f₄ n : ℕ}
    (hK₀ : 1 ≤ K₀) (hf₁ : 1 ≤ f₁) (hf₂ : 1 ≤ f₂) (hf₃ : 1 ≤ f₃) (hf₄ : 1 ≤ f₄)
    (hKn : 5 * K₀ ≤ n) (hf₁n : 5 * f₁ ≤ n) (hf₂n : 5 * f₂ ≤ n)
    (hf₃n : 5 * f₃ ≤ n) (hf₄n : 5 * f₄ ≤ n) :
    K₀ * f₁ * f₂ * f₃ * f₄ ∣ n.factorial ∧
      Nat.maxPrimeFac (K₀ * f₁ * f₂ * f₃ * f₄) < n := by
  have hK₀_ne : K₀ ≠ 0 := by omega
  have hf₁_ne : f₁ ≠ 0 := by omega
  have hf₂_ne : f₂ ≠ 0 := by omega
  have hf₃_ne : f₃ ≠ 0 := by omega
  have hf₄_ne : f₄ ≠ 0 := by omega
  have hprod_ne : K₀ * f₁ * f₂ * f₃ * f₄ ≠ 0 := by positivity
  have hdvd : K₀ * f₁ * f₂ * f₃ * f₄ ∣ n.factorial := by
    rw [← Nat.factorization_le_iff_dvd hprod_ne (Nat.factorial_ne_zero n)]
    intro p
    by_cases hp : p.Prime
    · have h0 := prime_mul_factorization_le hp hK₀_ne
      have h1 := prime_mul_factorization_le hp hf₁_ne
      have h2 := prime_mul_factorization_le hp hf₂_ne
      have h3 := prime_mul_factorization_le hp hf₃_ne
      have h4 := prime_mul_factorization_le hp hf₄_ne
      have hsum : p * (K₀.factorization p + f₁.factorization p + f₂.factorization p +
          f₃.factorization p + f₄.factorization p) ≤ n := by
        have h5 : 5 * (p * (K₀.factorization p + f₁.factorization p + f₂.factorization p +
            f₃.factorization p + f₄.factorization p)) ≤ 5 * n := by
          linarith
        omega
      have hdiv : K₀.factorization p + f₁.factorization p + f₂.factorization p +
          f₃.factorization p + f₄.factorization p ≤ n / p :=
        (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
      rw [Nat.factorization_mul (by positivity) hf₄_ne,
        Nat.factorization_mul (by positivity) hf₃_ne,
        Nat.factorization_mul (by positivity) hf₂_ne,
        Nat.factorization_mul hK₀_ne hf₁_ne]
      simpa [Finsupp.coe_add, Pi.add_apply] using hdiv.trans (div_le_factorization_factorial hp)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hlt : Nat.maxPrimeFac (K₀ * f₁ * f₂ * f₃ * f₄) < n := by
    have hn5 : 5 ≤ n := by omega
    by_cases h1 : K₀ * f₁ * f₂ * f₃ * f₄ = 1
    · rw [h1, Nat.maxPrimeFac_one]; omega
    · have hm2 : 1 < K₀ * f₁ * f₂ * f₃ * f₄ := by omega
      have hmp : (Nat.maxPrimeFac (K₀ * f₁ * f₂ * f₃ * f₄)).Prime :=
        Nat.prime_maxPrimeFac_of_one_lt hm2
      have hmdvd : Nat.maxPrimeFac (K₀ * f₁ * f₂ * f₃ * f₄) ∣ K₀ * f₁ * f₂ * f₃ * f₄ :=
        Nat.maxPrimeFac_dvd
      rcases hmp.dvd_mul.mp hmdvd with h | hf₄_dvd
      · rcases hmp.dvd_mul.mp h with h | hf₃_dvd
        · rcases hmp.dvd_mul.mp h with h | hf₂_dvd
          · rcases hmp.dvd_mul.mp h with hK₀_dvd | hf₁_dvd
            · exact lt_of_le_of_lt (Nat.le_of_dvd hK₀ hK₀_dvd) (by omega)
            · exact lt_of_le_of_lt (Nat.le_of_dvd hf₁ hf₁_dvd) (by omega)
          · exact lt_of_le_of_lt (Nat.le_of_dvd hf₂ hf₂_dvd) (by omega)
        · exact lt_of_le_of_lt (Nat.le_of_dvd hf₃ hf₃_dvd) (by omega)
      · exact lt_of_le_of_lt (Nat.le_of_dvd hf₄ hf₄_dvd) (by omega)
  exact ⟨hdvd, hlt⟩

private lemma case2_exists_lv {a d e f : ℤ} (ha : 0 < a) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    ∃ l v : ℤ, 6 ≤ l ∧ 7 ≤ v ∧ v = l * (d * f ^ 2 + e * f + f) + 1 ∧
      ¬ IsSquare (a * d * f ^ 2 * l * v) := by
  set Qf : ℤ := d * f ^ 2 + e * f + f
  have hQf_ge3 : 3 ≤ Qf := by dsimp only [Qf]; nlinarith only [hd, he, hf]
  have hQf_pos : 0 < Qf := by omega
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes ((a * d * f * Qf).natAbs + 1)
  have hprod_lt_p : (a * d * f * Qf).natAbs < p := by omega
  have ha_nat : 0 < a.natAbs := Int.natAbs_pos.mpr ha.ne'
  have hd_nat : 0 < d.natAbs := Int.natAbs_pos.mpr hd.ne'
  have hf_nat : 0 < f.natAbs := Int.natAbs_pos.mpr hf.ne'
  have hQf_nat : 0 < Qf.natAbs := Int.natAbs_pos.mpr hQf_pos.ne'
  have ha_lt_p : a.natAbs < p := by
    have h1 : a.natAbs ≤ (a * d * f * Qf).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, mul_assoc, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hd_nat (Nat.mul_pos hf_nat hQf_nat))
    omega
  have hd_lt_p : d.natAbs < p := by
    have h1 : d.natAbs ≤ (a * d * f * Qf).natAbs := by
      have hpos : 0 < a.natAbs * (f.natAbs * Qf.natAbs) :=
        Nat.mul_pos ha_nat (Nat.mul_pos hf_nat hQf_nat)
      calc d.natAbs ≤ d.natAbs * (a.natAbs * (f.natAbs * Qf.natAbs)) :=
            Nat.le_mul_of_pos_right _ hpos
        _ = (a * d * f * Qf).natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]; ring
    omega
  have hf_lt_p : f.natAbs < p := by
    have h1 : f.natAbs ≤ (a * d * f * Qf).natAbs := by
      have hpos : 0 < a.natAbs * (d.natAbs * Qf.natAbs) :=
        Nat.mul_pos ha_nat (Nat.mul_pos hd_nat hQf_nat)
      calc f.natAbs ≤ f.natAbs * (a.natAbs * (d.natAbs * Qf.natAbs)) :=
            Nat.le_mul_of_pos_right _ hpos
        _ = (a * d * f * Qf).natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]; ring
    omega
  have hQf_lt_p : Qf.natAbs < p := by
    have h1 : Qf.natAbs ≤ (a * d * f * Qf).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos ha_nat hd_nat) hf_nat)
    omega
  have hcop : Nat.Coprime (p ^ 2) Qf.natAbs :=
    (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hQf_lt_p)).pow_left 2
  have hp2_ne : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp_prime.ne_zero⟩
  have hunit : IsUnit ((Qf.natAbs : ℕ) : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime Qf.natAbs (p ^ 2)).mpr hcop.symm
  set uQf : (ZMod (p ^ 2))ˣ := hunit.unit
  set x_z : ZMod (p ^ 2) := ((p : ZMod (p ^ 2)) - 1) * ((uQf⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2))
  set l₀ : ℕ := x_z.val
  set l : ℤ := (l₀ : ℤ) + 6 * (p : ℤ) ^ 2
  set v : ℤ := l * Qf + 1
  have hl_ge6 : 6 ≤ l := by
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_prime.two_le
    have hl0 : (0 : ℤ) ≤ (l₀ : ℤ) := Int.natCast_nonneg l₀
    dsimp only [l]
    nlinarith only [hp2, hl0]
  have hv_ge7 : 7 ≤ v := by
    dsimp only [v]
    nlinarith only [hl_ge6, hQf_ge3]
  have hv_zmod : (v : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
    have hl0 : ((l₀ : ℤ) : ZMod (p ^ 2)) = x_z := by
      rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val x_z
    have hQf_z : (Qf : ZMod (p ^ 2)) = (uQf : ZMod (p ^ 2)) := by
      have h1 : (Qf : ZMod (p ^ 2)) = ((Qf.natAbs : ℕ) : ZMod (p ^ 2)) := by
        conv_lhs => rw [← Int.natAbs_of_nonneg hQf_pos.le]
        simp
      exact h1.trans (IsUnit.unit_spec hunit).symm
    calc (v : ZMod (p ^ 2))
      _ = ((l₀ : ZMod (p ^ 2)) + 6 * (p : ZMod (p ^ 2)) ^ 2) * (Qf : ZMod (p ^ 2)) + 1 := by
          simp only [v, l]; push_cast; ring
      _ = x_z * (uQf : ZMod (p ^ 2)) + 1 := by
          have hp2z : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
            rw [← Nat.cast_pow, ZMod.natCast_self]
          rw [Int.cast_natCast] at hl0; rw [hl0, hQf_z, hp2z, mul_zero, add_zero]
      _ = ((p : ZMod (p ^ 2)) - 1) *
            (((uQf⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * (uQf : ZMod (p ^ 2))) + 1 := by
          simp only [x_z]; ring
      _ = (p : ZMod (p ^ 2)) := by
          have hinv : ((uQf⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * (uQf : ZMod (p ^ 2)) = 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          rw [hinv, mul_one, sub_add_cancel]
  have hp2_dvd_sub : (p : ℤ) ^ 2 ∣ v - (p : ℤ) := by
    have h0 : ((v - (p : ℤ) : ℤ) : ZMod (p ^ 2)) = 0 := by
      push_cast; rw [hv_zmod, sub_self]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (v - (p : ℤ)) (p ^ 2)).mp h0
  have hp_dvd_v : p ∣ v.natAbs := by
    have h1 : (p : ℤ) ∣ v := by
      obtain ⟨t, ht⟩ := hp2_dvd_sub
      exact ⟨1 + (p : ℤ) * t, by linarith⟩
    exact Int.ofNat_dvd.mp (by rwa [Int.natAbs_of_nonneg (by omega)])
  have hp2_ndvd_v : ¬ p ^ 2 ∣ v.natAbs := by
    intro hdiv
    have h1 : (p : ℤ) ^ 2 ∣ v := by
      have := Int.ofNat_dvd.mpr hdiv
      rwa [Int.natAbs_of_nonneg (by omega), Nat.cast_pow] at this
    have hp2_p : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
      simpa using dvd_sub h1 hp2_dvd_sub
    have hp_z : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp_prime.pos
    have hle := Int.le_of_dvd hp_z hp2_p
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_prime.two_le
    nlinarith only [hle, hp2]
  have hp_ndvd_l : ¬ p ∣ l.natAbs := by
    intro hdiv
    have h1 : (p : ℤ) ∣ l := by
      have := Int.ofNat_dvd.mpr hdiv
      rwa [Int.natAbs_of_nonneg (by omega)] at this
    have h2 : (p : ℤ) ∣ v := Int.ofNat_dvd.mpr hp_dvd_v |> fun h ↦ by
      rwa [Int.natAbs_of_nonneg (by omega)] at h
    have hp_one : (p : ℤ) ∣ 1 := by
      have : (1 : ℤ) = v - l * Qf := by simp only [v]; ring
      rw [this]
      exact dvd_sub h2 (dvd_mul_of_dvd_left h1 Qf)
    exact absurd (Int.le_of_dvd zero_lt_one hp_one) (by have := hp_prime.two_le; omega)
  have hAC_nsq : ¬ IsSquare (a * d * f ^ 2 * l * v) := by
    rintro ⟨z, hz⟩
    have hpos_prod : 0 < a * d * f ^ 2 * l * v := by positivity
    have hnat_eq : a.natAbs * d.natAbs * f.natAbs ^ 2 * l.natAbs * v.natAbs = z.natAbs ^ 2 := by
      have h1 := congr_arg Int.natAbs hz
      rw [← sq] at h1
      simpa [Int.natAbs_mul, Int.natAbs_pow, sq] using h1
    have hv_fact : v.natAbs.factorization p = 1 := by
      have h1 : 1 ≤ v.natAbs.factorization p :=
        (hp_prime.dvd_iff_one_le_factorization (by omega)).mp hp_dvd_v
      have h2 : ¬ 2 ≤ v.natAbs.factorization p :=
        mt (hp_prime.pow_dvd_iff_le_factorization (by omega)).mpr hp2_ndvd_v
      omega
    have ha_fact : a.natAbs.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) ha_lt_p)
    have hd_fact : d.natAbs.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) hd_lt_p)
    have hf_fact : f.natAbs.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) hf_lt_p)
    have hl_fact : l.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd_l
    have hfac := congr_arg (fun m : ℕ ↦ m.factorization p) hnat_eq
    have hz_ne : z.natAbs ≠ 0 := by
      intro hz0
      rw [hz0, zero_pow (by norm_num)] at hnat_eq
      have : 0 < a.natAbs * d.natAbs * f.natAbs ^ 2 * l.natAbs * v.natAbs := by positivity
      omega
    rw [Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_mul (by positivity) (pow_ne_zero 2 (by omega)),
      Nat.factorization_mul (by omega) (by omega),
      Nat.factorization_pow, Nat.factorization_pow] at hfac
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ha_fact, hd_fact, hf_fact, hl_fact, hv_fact] at hfac
    omega
  exact ⟨l, v, hl_ge6, hv_ge7, rfl, hAC_nsq⟩

private lemma quad_natDegree_le_two (A B C₀ : ℤ) :
    (C A * X ^ 2 + C B * X + C C₀).natDegree ≤ 2 := by
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · simp

private lemma case2_Q_diff_leadingCoeff_pos {d e f l cq : ℤ}
    (hd : 0 < d) (hl : 6 ≤ l) (hf : 0 < f) (hcq_gt : 5 * d * l * f < cq) :
    let Q : ℤ[X] := C d * X ^ 2 + C e * X + C f
    let Q₁ : ℤ[X] := Q.comp (X + C f)
    let Q₂ : ℤ[X] := 1 + C (l * f) * (C (2 * d) * (X + C f) + C e) + C (d * l ^ 2 * f ^ 2) * Q₁
    0 < (C cq * (X + C f + C (l * f) * Q₁) - C 5 * Q₂).leadingCoeff := by
  intro Q Q₁ Q₂
  set Qf : ℤ := d * f ^ 2 + e * f + f
  have hQ₁_poly : Q₁ = C d * X ^ 2 + C (2 * d * f + e) * X + C Qf := by
    simp only [Q₁, Q, Qf, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_add, map_mul,
      map_pow, map_ofNat]
    ring
  set Q_diff : ℤ[X] := C cq * (X + C f + C (l * f) * Q₁) - C 5 * Q₂
  have hQd_poly : Q_diff = C (d * l * f * (cq - 5 * d * l * f)) * X ^ 2 +
      C (cq * (1 + l * f * (2 * d * f + e)) -
        5 * (l * f * (2 * d) + d * l ^ 2 * f ^ 2 * (2 * d * f + e))) * X +
      C (cq * (f + l * f * Qf) -
        5 * (1 + l * f * (2 * d * f + e) + d * l ^ 2 * f ^ 2 * Qf)) := by
    simp only [Q_diff, Q₂, hQ₁_poly, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    ring
  have hdeg_le : Q_diff.natDegree ≤ 2 := hQd_poly ▸ quad_natDegree_le_two _ _ _
  have hcoeff2 : Q_diff.coeff 2 = d * l * f * (cq - 5 * d * l * f) := by
    rw [hQd_poly]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc2_pos : 0 < Q_diff.coeff 2 := by
    rw [hcoeff2]
    exact mul_pos (mul_pos (mul_pos hd (by linarith only [hl])) hf) (by linarith only [hcq_gt])
  have hdeg_eq : Q_diff.natDegree = 2 :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero hc2_pos.ne')
  rwa [leadingCoeff, hdeg_eq]

private lemma case2_R_diff_leadingCoeff_pos {a b f v cr : ℤ}
    (ha : 0 < a) (hv : 7 ≤ v) (hf : 0 < f) (hcr_gt : 5 * a * v * f < cr) :
    let R : ℤ[X] := C a * X ^ 2 + C b * X + 1
    let R₂ : ℤ[X] := 1 + C (v * f) * (C (2 * a) * X + C b) + C (a * v ^ 2 * f ^ 2) * R
    0 < (C cr * (X + C (v * f) * R) - C 5 * R₂).leadingCoeff := by
  intro R R₂
  set R_diff : ℤ[X] := C cr * (X + C (v * f) * R) - C 5 * R₂
  have hRd_poly : R_diff = C (a * v * f * (cr - 5 * a * v * f)) * X ^ 2 +
      C (cr * (1 + v * f * b) -
        5 * (v * f * (2 * a) + a * v ^ 2 * f ^ 2 * b)) * X +
      C (cr * (v * f) -
        5 * (1 + v * f * b + a * v ^ 2 * f ^ 2)) := by
    simp only [R_diff, R₂, R, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    ring
  have hdeg_le : R_diff.natDegree ≤ 2 := hRd_poly ▸ quad_natDegree_le_two _ _ _
  have hcoeff2 : R_diff.coeff 2 = a * v * f * (cr - 5 * a * v * f) := by
    rw [hRd_poly]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc2_pos : 0 < R_diff.coeff 2 := by
    rw [hcoeff2]
    exact mul_pos (mul_pos (mul_pos ha (by linarith only [hv])) hf) (by linarith only [hcr_gt])
  have hdeg_eq : R_diff.natDegree = 2 :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero hc2_pos.ne')
  rwa [leadingCoeff, hdeg_eq]

private lemma case2_pell_coupling_eq {a b d e f l v r s : ℤ}
    (hv_eq : v = l * (d * f ^ 2 + e * f + f) + 1)
    (hpell : r ^ 2 - (d * l * f) * (a * v * f) * s ^ 2 = 1) :
    let A₂ := d * l * f
    let B₂ := 2 * d * l * f ^ 2 + e * l * f + 1
    let C₂ := a * v * f
    let D₂ := b * v * f + 1
    let k := B₂ * C₂ * s ^ 2 + D₂ * r * s
    let u := B₂ * r * s + A₂ * D₂ * s ^ 2
    (k + f) + l * f * (d * (k + f) ^ 2 + e * (k + f) + f) =
      u + v * f * (a * u ^ 2 + b * u + 1) := by
  intro A₂ B₂ C₂ D₂ k u
  have hdiff : ((k + f) + l * f * (d * (k + f) ^ 2 + e * (k + f) + f)) -
      (u + v * f * (a * u ^ 2 + b * u + 1)) =
      (A₂ * D₂ ^ 2 - B₂ ^ 2 * C₂) * s ^ 2 * (r ^ 2 - A₂ * C₂ * s ^ 2 - 1) := by
    dsimp only [k, u, A₂, B₂, C₂, D₂]; rw [hv_eq]; ring
  have hp0 : r ^ 2 - A₂ * C₂ * s ^ 2 - 1 = 0 := by
    dsimp only [A₂, C₂]; linarith only [hpell]
  rw [hp0, mul_zero] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma case2_dvd_and_pos_Q2 {d e f l cq k : ℤ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hl : 6 ≤ l) (hk : 0 ≤ k)
    (hcq_eq : cq = 1 + l * f * (2 * d * f + e) + d * l ^ 2 * f ^ 2 * (d * f ^ 2 + e * f + f))
    (hcq_dvd_k : cq ∣ k) :
    let Q : ℤ[X] := C d * X ^ 2 + C e * X + C f
    let Q₁ : ℤ[X] := Q.comp (X + C f)
    let Q₂ : ℤ[X] := 1 + C (l * f) * (C (2 * d) * (X + C f) + C e) + C (d * l ^ 2 * f ^ 2) * Q₁
    0 < Q₁.eval k ∧ cq ∣ Q₂.eval k ∧ cq ≤ Q₂.eval k := by
  intro Q Q₁ Q₂
  have hQ₁_ev : Q₁.eval k = d * (k + f) ^ 2 + e * (k + f) + f := by
    simp only [Q₁, Q, eval_comp, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have hkf : 0 ≤ k + f := by linarith only [hk, hf]
  have hQ₁_pos : 0 < Q₁.eval k := by
    rw [hQ₁_ev]
    have h1 : 0 ≤ d * (k + f) ^ 2 := mul_nonneg hd.le (sq_nonneg _)
    have h2 : 0 ≤ e * (k + f) := mul_nonneg he.le hkf
    linarith only [h1, h2, hf]
  have hcq0 : Q₂.eval 0 = cq := by
    simp only [Q₂, Q₁, Q, eval_comp, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one,
      hcq_eq]
    ring
  have hcq_dvd : cq ∣ Q₂.eval k := by
    have hk_sub : k ∣ Q₂.eval k - cq := by simpa [hcq0] using sub_dvd_eval_sub k 0 Q₂
    obtain ⟨z, hz⟩ := dvd_trans hcq_dvd_k hk_sub
    exact ⟨z + 1, by linarith only [hz]⟩
  have hQ₁_ge : d * f ^ 2 + e * f + f ≤ Q₁.eval k := by
    have hid : Q₁.eval k = (d * f ^ 2 + e * f + f) + (d * k ^ 2 + (2 * d * f + e) * k) := by
      rw [hQ₁_ev]; ring
    have h1 : 0 ≤ d * k ^ 2 := mul_nonneg hd.le (sq_nonneg k)
    have h2 : 0 ≤ (2 * d * f + e) * k :=
      mul_nonneg (by have := mul_pos hd hf; linarith only [this, he]) hk
    linarith only [hid, h1, h2]
  have hQ₂_ge : cq ≤ Q₂.eval k := by
    have hQ₂_ev : Q₂.eval k = 1 + l * f * (2 * d * (k + f) + e) +
        d * l ^ 2 * f ^ 2 * Q₁.eval k := by
      simp only [Q₂, eval_add, eval_mul, eval_C, eval_X, eval_one]
    rw [hQ₂_ev, hcq_eq]
    have hlf_nn : 0 ≤ l * f := mul_nonneg (by linarith only [hl]) hf.le
    have hdk : 0 ≤ 2 * d * k := mul_nonneg (mul_nonneg (by norm_num) hd.le) hk
    have ht1 : l * f * (2 * d * f + e) ≤ l * f * (2 * d * (k + f) + e) :=
      mul_le_mul_of_nonneg_left (by linarith only [hdk]) hlf_nn
    have ht2 : d * l ^ 2 * f ^ 2 * (d * f ^ 2 + e * f + f) ≤ d * l ^ 2 * f ^ 2 * Q₁.eval k :=
      mul_le_mul_of_nonneg_left hQ₁_ge (mul_nonneg (mul_nonneg hd.le (sq_nonneg l)) (sq_nonneg f))
    linarith only [ht1, ht2]
  exact ⟨hQ₁_pos, hcq_dvd, hQ₂_ge⟩

private lemma case2_dvd_and_pos_R2 {a b f v cr u : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hf : 0 < f) (hv : 7 ≤ v) (hu : 0 ≤ u)
    (hcr_eq : cr = 1 + v * f * b + a * v ^ 2 * f ^ 2)
    (hcr_dvd_u : cr ∣ u) :
    let R : ℤ[X] := C a * X ^ 2 + C b * X + 1
    let R₂ : ℤ[X] := 1 + C (v * f) * (C (2 * a) * X + C b) + C (a * v ^ 2 * f ^ 2) * R
    0 < R.eval u ∧ cr ∣ R₂.eval u ∧ cr ≤ R₂.eval u := by
  intro R R₂
  have hR_ev : R.eval u = a * u ^ 2 + b * u + 1 := by
    simp only [R, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  have hR_ge1 : 1 ≤ R.eval u := by
    rw [hR_ev]
    have h1 : 0 ≤ a * u ^ 2 := mul_nonneg ha.le (sq_nonneg u)
    have h2 : 0 ≤ b * u := mul_nonneg hb.le hu
    linarith only [h1, h2]
  have hcr0 : R₂.eval 0 = cr := by
    simp only [R₂, R, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, hcr_eq]
    ring
  have hcr_dvd : cr ∣ R₂.eval u := by
    have hu_sub : u ∣ R₂.eval u - cr := by simpa [hcr0] using sub_dvd_eval_sub u 0 R₂
    obtain ⟨z, hz⟩ := dvd_trans hcr_dvd_u hu_sub
    exact ⟨z + 1, by linarith only [hz]⟩
  have hR₂_ge : cr ≤ R₂.eval u := by
    have hR₂_ev : R₂.eval u = 1 + v * f * (2 * a * u + b) + a * v ^ 2 * f ^ 2 * R.eval u := by
      simp only [R₂, eval_add, eval_mul, eval_C, eval_X, eval_one]
    rw [hR₂_ev, hcr_eq]
    have hvf_nn : 0 ≤ v * f := mul_nonneg (by linarith only [hv]) hf.le
    have hau : 0 ≤ 2 * a * u := mul_nonneg (mul_nonneg (by norm_num) ha.le) hu
    have ht1 : v * f * b ≤ v * f * (2 * a * u + b) :=
      mul_le_mul_of_nonneg_left (by linarith only [hau]) hvf_nn
    have ht2 : a * v ^ 2 * f ^ 2 ≤ a * v ^ 2 * f ^ 2 * R.eval u := by
      simpa using mul_le_mul_of_nonneg_left hR_ge1
        (mul_nonneg (mul_nonneg ha.le (sq_nonneg v)) (sq_nonneg f))
    linarith only [ht1, ht2]
  exact ⟨by linarith only [hR_ge1], hcr_dvd, hR₂_ge⟩

private lemma ediv_ge_one_of_le_dvd {c q : ℤ} (hc : 0 < c) (hq : c ≤ q) (hdvd : c ∣ q) :
    1 ≤ q / c := by
  have hmul : c * (q / c) = q := Int.mul_ediv_cancel' hdvd
  by_contra hlt
  have hle0 : q / c ≤ 0 := by linarith only [hlt]
  have hprod0 : c * (q / c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hle0
  linarith only [hmul, hprod0, hq, hc]

private lemma five_mul_ediv_le_of_diff_pos {c q m : ℤ}
    (hc : 0 < c) (hdvd : c ∣ q) (hdiff : 0 < c * m - 5 * q) : 5 * (q / c) ≤ m := by
  have hmul : c * (q / c) = q := Int.mul_ediv_cancel' hdvd
  have hfac : 0 < c * (m - 5 * (q / c)) := by
    have hid : c * (m - 5 * (q / c)) = c * m - 5 * (c * (q / c)) := by ring
    rw [hid, hmul]
    exact hdiff
  have hsub : 0 < m - 5 * (q / c) := pos_of_mul_pos_right hfac hc.le
  linarith only [hsub]

public section

/-- Case 2 of Theorem 3.6: if `P₁, P₂ : ℤ[X]` both have degree `2` and strictly positive
coefficients, then there exist infinitely many `n ≥ 1` with `(P₁ * P₂).eval n ≠ 0`,
`(P₁ * P₂).eval n ∣ n!`, and `Nat.maxPrimeFac ((P₁ * P₂).eval n).natAbs < n`. -/
theorem quartic_quad_pair_posCoeffs_witnesses {P₁ P₂ : ℤ[X]} (h1d : P₁.natDegree = 2)
    (h2d : P₂.natDegree = 2) (h1p : HasPositiveCoeffs P₁) (h2p : HasPositiveCoeffs P₂) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ (P₁ * P₂).eval (n : ℤ) ≠ 0 ∧
      (P₁ * P₂).eval (n : ℤ) ∣ (n.factorial : ℤ) ∧
      Nat.maxPrimeFac ((P₁ * P₂).eval (n : ℤ)).natAbs < n := by
  set a₁ : ℤ := P₁.coeff 2; set b₁ : ℤ := P₁.coeff 1; set c₁ : ℤ := P₁.coeff 0
  set a₂ : ℤ := P₂.coeff 2; set b₂ : ℤ := P₂.coeff 1; set c₂ : ℤ := P₂.coeff 0
  have ha₁ : 0 < a₁ := h1p.2 2 (by omega)
  have hb₁ : 0 < b₁ := h1p.2 1 (by omega)
  have hc₁ : 0 < c₁ := h1p.2 0 (by omega)
  have ha₂ : 0 < a₂ := h2p.2 2 (by omega)
  have hb₂ : 0 < b₂ := h2p.2 1 (by omega)
  have hc₂ : 0 < c₂ := h2p.2 0 (by omega)
  have hP₁_eq : P₁ = C a₁ * X ^ 2 + C b₁ * X + C c₁ := by
    ext i
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases i with _ | _ | _ | i
    · simp [c₁]
    · simp [b₁]
    · simp [a₁]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hP₂_eq : P₂ = C a₂ * X ^ 2 + C b₂ * X + C c₂ := by
    ext i
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases i with _ | _ | _ | i
    · simp [c₂]
    · simp [b₂]
    · simp [a₂]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  set a : ℤ := a₁ * c₁; set b : ℤ := b₁
  set d : ℤ := a₂ * c₁ ^ 2; set e : ℤ := b₂ * c₁; set f : ℤ := c₂
  have ha : 0 < a := mul_pos ha₁ hc₁
  have hb : 0 < b := hb₁
  have hd : 0 < d := mul_pos ha₂ (pow_pos hc₁ 2)
  have he : 0 < e := mul_pos hb₂ hc₁
  have hf : 0 < f := hc₂
  set R : ℤ[X] := C a * X ^ 2 + C b * X + 1
  set Q : ℤ[X] := C d * X ^ 2 + C e * X + C f
  have hP_scale : ∀ z : ℤ, (P₁ * P₂).eval (c₁ * z) = c₁ * R.eval z * Q.eval z := by
    intro z
    rw [eval_mul, hP₁_eq, hP₂_eq]
    simp only [R, Q, a, b, d, e, f, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    ring
  set Qf : ℤ := d * f ^ 2 + e * f + f
  have hQf_ge3 : 3 ≤ Qf := by dsimp only [Qf]; nlinarith only [hd, he, hf]
  obtain ⟨l, v, hl_ge6, hv_ge7, hv_eq, hAC_nsq⟩ := case2_exists_lv ha hd he hf
  set A₂ : ℤ := d * l * f; set B₂ : ℤ := 2 * d * l * f ^ 2 + e * l * f + 1
  set C₂ : ℤ := a * v * f; set D₂ : ℤ := b * v * f + 1
  have hA₂ : 0 < A₂ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  have hD₂ : 0 < D₂ := by positivity
  have hAC_pos : 0 < A₂ * C₂ := mul_pos hA₂ hC₂
  have hAC_eq : A₂ * C₂ = a * d * f ^ 2 * l * v := by simp only [A₂, C₂]; ring
  set a₁_pell : Pell.Solution₁ (A₂ * C₂) := pellFund (A₂ * C₂) hAC_pos (hAC_eq ▸ hAC_nsq)
  set Q₁ : ℤ[X] := Q.comp (X + C f)
  set Q₂ : ℤ[X] := 1 + C (l * f) * (C (2 * d) * (X + C f) + C e) + C (d * l ^ 2 * f ^ 2) * Q₁
  set R₂ : ℤ[X] := 1 + C (v * f) * (C (2 * a) * X + C b) + C (a * v ^ 2 * f ^ 2) * R
  have hQ_fac : ∀ k : ℤ, Q.eval ((k + f) + l * f * Q.eval (k + f)) = Q₁.eval k * Q₂.eval k := by
    intro k
    simp only [Q₁, Q₂, Q, eval_comp, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    ring
  have hR_fac : ∀ u : ℤ, R.eval (u + v * f * R.eval u) = R.eval u * R₂.eval u := by
    intro u
    simp only [R₂, R, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    ring
  set cq : ℤ := 1 + l * f * (2 * d * f + e) + d * l ^ 2 * f ^ 2 * Qf
  set cr : ℤ := 1 + v * f * b + a * v ^ 2 * f ^ 2
  have hcq_pos : 0 < cq := by dsimp only [cq]; positivity
  have hcr_pos : 0 < cr := by dsimp only [cr]; positivity
  have hcq_gt : 5 * d * l * f < cq := by
    have h1 : 18 * (d * l * f) ≤ d * l ^ 2 * f ^ 2 * Qf := by
      have hl6 : (6 : ℤ) ≤ l := hl_ge6
      have hfq : (3 : ℤ) ≤ f * Qf := by
        simpa using mul_le_mul (hf : (1 : ℤ) ≤ f) hQf_ge3 (by norm_num) hf.le
      have hlfq : (18 : ℤ) ≤ l * (f * Qf) := by
        calc (18 : ℤ) = 6 * 3 := by norm_num
          _ ≤ l * (f * Qf) := mul_le_mul hl6 hfq (by norm_num) (by linarith only [hl6])
      have hdlf_nn : 0 ≤ d * l * f := mul_nonneg (mul_nonneg hd.le (by linarith only [hl6])) hf.le
      calc 18 * (d * l * f) ≤ (l * (f * Qf)) * (d * l * f) :=
            mul_le_mul_of_nonneg_right hlfq hdlf_nn
        _ = d * l ^ 2 * f ^ 2 * Qf := by ring
    have h2 : 0 ≤ l * f * (2 * d * f + e) := by positivity
    have hdlf_pos : 0 < d * l * f := by positivity
    have hcq_eq : cq = 1 + l * f * (2 * d * f + e) + d * l ^ 2 * f ^ 2 * Qf := rfl
    linarith only [h1, h2, hdlf_pos, hcq_eq]
  have hcr_gt : 5 * a * v * f < cr := by
    have hvf_nn : 0 ≤ v * f := mul_nonneg (by linarith only [hv_ge7]) hf.le
    have h1 : 7 * (a * v * f) ≤ a * v ^ 2 * f ^ 2 := by
      have hv_ge : (7 : ℤ) ≤ v * f := by
        simpa using mul_le_mul hv_ge7 (hf : (1 : ℤ) ≤ f) zero_le_one (by linarith only [hv_ge7])
      have havf_nn : 0 ≤ a * v * f :=
        mul_nonneg (mul_nonneg ha.le (by linarith only [hv_ge7])) hf.le
      calc 7 * (a * v * f) ≤ (v * f) * (a * v * f) := mul_le_mul_of_nonneg_right hv_ge havf_nn
        _ = a * v ^ 2 * f ^ 2 := by ring
    have h2 : 0 ≤ v * f * b := mul_nonneg hvf_nn hb.le
    have havf_pos : 0 < a * v * f := mul_pos (mul_pos ha (by linarith only [hv_ge7])) hf
    dsimp only [cr]; linarith only [h1, h2, havf_pos]
  have hcqcr_pos : 1 ≤ (cq * cr).natAbs := by
    have h1 : 1 ≤ cq * cr := mul_pos hcq_pos hcr_pos
    exact Int.ofNat_le.mp
      (by rw [Int.natCast_natAbs, abs_of_pos (mul_pos hcq_pos hcr_pos)]; exact h1)
  obtain ⟨p₀, _, hp₀_pos, hp₀_dvd⟩ :=
    exists_infinite_pellS_dvd a₁_pell hcqcr_pos 1
  have hcqcr_dvd_p₀ : cq * cr ∣ pellS a₁_pell p₀ := by
    rwa [Int.natAbs_of_nonneg (mul_pos hcq_pos hcr_pos).le] at hp₀_dvd
  obtain ⟨K_Q, hK_Q⟩ := exists_nat_forall_ge_eval_pos_c2
    (case2_Q_diff_leadingCoeff_pos (e := e) hd hl_ge6 hf hcq_gt)
  obtain ⟨K_R, hK_R⟩ := exists_nat_forall_ge_eval_pos_c2
    (case2_R_diff_leadingCoeff_pos (b := b) ha hv_ge7 hf hcr_gt)
  have ha₁_x1 : 1 < a₁_pell.x := pellFund_one_lt_x hAC_pos (hAC_eq ▸ hAC_nsq)
  have ha₁_x : 0 < a₁_pell.x := pellFund_x_pos hAC_pos (hAC_eq ▸ hAC_nsq)
  have ha₁_y : 0 < a₁_pell.y := pellFund_y_pos hAC_pos (hAC_eq ▸ hAC_nsq)
  intro N
  set t : ℕ := max N (max K_Q (max K_R (5 * c₁.natAbs * cq.natAbs * cr.natAbs)))
  set m : ℕ := (t + 1) * p₀
  set r_t : ℤ := pellR a₁_pell m
  set s_t : ℤ := pellS a₁_pell m
  set k_t : ℤ := B₂ * C₂ * s_t ^ 2 + D₂ * r_t * s_t
  set u_t : ℤ := B₂ * r_t * s_t + A₂ * D₂ * s_t ^ 2
  set n_int : ℤ := (k_t + f) + l * f * Q.eval (k_t + f)
  have hr_pos : 1 ≤ r_t := pellR_ge_one ha₁_x m
  have hs_ge_t : (t + 1 : ℤ) ≤ s_t :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_right (t + 1) hp₀_pos)
      (pellS_ge_nat ha₁_x1 ha₁_y m)
  have hs_pos : 1 ≤ s_t := by linarith only [hs_ge_t, Int.natCast_nonneg t]
  have hk_ge_s : s_t ≤ k_t := by
    have hDr : 1 ≤ D₂ * r_t :=
      by simpa using mul_le_mul (hD₂ : 1 ≤ D₂) hr_pos zero_le_one (by linarith only [hD₂])
    have h1 : s_t ≤ D₂ * r_t * s_t := le_mul_of_one_le_left (by linarith only [hs_pos]) hDr
    have h2 : 0 ≤ B₂ * C₂ * s_t ^ 2 := mul_nonneg (mul_nonneg hB₂.le hC₂.le) (sq_nonneg s_t)
    dsimp only [k_t]; linarith only [h1, h2]
  have hu_ge_s : s_t ≤ u_t := by
    have hBr : 1 ≤ B₂ * r_t :=
      by simpa using mul_le_mul (hB₂ : 1 ≤ B₂) hr_pos zero_le_one (by linarith only [hB₂])
    have h1 : s_t ≤ B₂ * r_t * s_t := le_mul_of_one_le_left (by linarith only [hs_pos]) hBr
    have h2 : 0 ≤ A₂ * D₂ * s_t ^ 2 := mul_nonneg (mul_nonneg hA₂.le hD₂.le) (sq_nonneg s_t)
    dsimp only [u_t]; linarith only [h1, h2]
  have hk_nn : 0 ≤ k_t := by linarith only [hk_ge_s, hs_pos]
  have hu_nn : 0 ≤ u_t := by linarith only [hu_ge_s, hs_pos]
  have hn_eq_u : n_int = u_t + v * f * R.eval u_t := by
    have hQ_ev : Q.eval (k_t + f) = d * (k_t + f) ^ 2 + e * (k_t + f) + f := by
      simp only [Q, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    have hR_ev : R.eval u_t = a * u_t ^ 2 + b * u_t + 1 := by
      simp only [R, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    have hpell : r_t ^ 2 - (d * l * f) * (a * v * f) * s_t ^ 2 = 1 := by
      simpa only [A₂, C₂] using pellR_sq_sub_mul_pellS_sq a₁_pell m
    dsimp only [n_int]; rw [hQ_ev, hR_ev]
    exact case2_pell_coupling_eq hv_eq hpell
  have hcqcr_dvd_s : cq * cr ∣ s_t :=
    dvd_trans hcqcr_dvd_p₀ (pellS_dvd_pellS_mul a₁_pell (t + 1) p₀)
  have hcq_dvd_k : cq ∣ k_t :=
    dvd_trans (dvd_mul_right cq cr) (dvd_trans hcqcr_dvd_s ⟨B₂ * C₂ * s_t + D₂ * r_t, by
      simp only [k_t]; ring⟩)
  have hcr_dvd_u : cr ∣ u_t :=
    dvd_trans (dvd_mul_left cr cq) (dvd_trans hcqcr_dvd_s ⟨B₂ * r_t + A₂ * D₂ * s_t, by
      simp only [u_t]; ring⟩)
  obtain ⟨hQ₁_pos, hcq_dvd_Q₂, hQ₂_ge_cq⟩ :=
    case2_dvd_and_pos_Q2 hd he hf hl_ge6 hk_nn rfl hcq_dvd_k
  obtain ⟨hR₁_pos, hcr_dvd_R₂, hR₂_ge_cr⟩ :=
    case2_dvd_and_pos_R2 ha hb hf hv_ge7 hu_nn rfl hcr_dvd_u
  have hn_ge_k : k_t < n_int := by
    have hQ_ev : Q.eval (k_t + f) = Q₁.eval k_t := by simp [Q₁]
    have hlf_pos : 0 < l * f * Q.eval (k_t + f) :=
      mul_pos (mul_pos (by linarith only [hl_ge6]) hf) (hQ_ev ▸ hQ₁_pos)
    dsimp only [n_int]; linarith only [hf, hlf_pos]
  set n_nat : ℕ := n_int.natAbs
  have hn_nat_cast : (n_nat : ℤ) = n_int :=
    Int.natAbs_of_nonneg (by linarith only [hn_ge_k, hk_nn])
  set f₁ : ℕ := (Q₁.eval k_t).natAbs
  set f₂ : ℕ := (Q₂.eval k_t / cq).natAbs
  set f₃ : ℕ := (R.eval u_t).natAbs
  set f₄ : ℕ := (R₂.eval u_t / cr).natAbs
  set K₀ : ℕ := c₁.natAbs * cq.natAbs * cr.natAbs
  have hf₁_cast : (f₁ : ℤ) = Q₁.eval k_t := Int.natAbs_of_nonneg hQ₁_pos.le
  have hf₂_cast : (f₂ : ℤ) = Q₂.eval k_t / cq :=
    Int.natAbs_of_nonneg (Int.ediv_nonneg (by linarith only [hQ₂_ge_cq, hcq_pos]) hcq_pos.le)
  have hf₃_cast : (f₃ : ℤ) = R.eval u_t := Int.natAbs_of_nonneg hR₁_pos.le
  have hf₄_cast : (f₄ : ℤ) = R₂.eval u_t / cr :=
    Int.natAbs_of_nonneg (Int.ediv_nonneg (by linarith only [hR₂_ge_cr, hcr_pos]) hcr_pos.le)
  have hf₁_ge1 : 1 ≤ f₁ := Int.ofNat_le.mp (by rw [hf₁_cast]; exact hQ₁_pos)
  have hf₂_ge1 : 1 ≤ f₂ :=
    Int.ofNat_le.mp (by rw [hf₂_cast]; exact ediv_ge_one_of_le_dvd hcq_pos hQ₂_ge_cq hcq_dvd_Q₂)
  have hf₃_ge1 : 1 ≤ f₃ := Int.ofNat_le.mp (by rw [hf₃_cast]; exact hR₁_pos)
  have hf₄_ge1 : 1 ≤ f₄ :=
    Int.ofNat_le.mp (by rw [hf₄_cast]; exact ediv_ge_one_of_le_dvd hcr_pos hR₂_ge_cr hcr_dvd_R₂)
  have hc₁_ge1 : 1 ≤ c₁.natAbs :=
    Int.ofNat_le.mp (by rw [Int.natAbs_of_nonneg hc₁.le]; exact hc₁)
  have hcq_ge1 : 1 ≤ cq.natAbs :=
    Int.ofNat_le.mp (by rw [Int.natAbs_of_nonneg hcq_pos.le]; exact hcq_pos)
  have hcr_ge1 : 1 ≤ cr.natAbs :=
    Int.ofNat_le.mp (by rw [Int.natAbs_of_nonneg hcr_pos.le]; exact hcr_pos)
  have hK₀_ge1 : 1 ≤ K₀ := Nat.mul_pos (Nat.mul_pos hc₁_ge1 hcq_ge1) hcr_ge1
  have h5f₁ : 5 * f₁ ≤ n_nat := by
    have hQ₁_ev : Q₁.eval k_t = Q.eval (k_t + f) := by simp [Q₁]
    have hlf : 6 ≤ l * f := by
      simpa using mul_le_mul hl_ge6 (hf : (1 : ℤ) ≤ f) zero_le_one (by linarith only [hl_ge6])
    have hkf : 0 ≤ k_t + f := by linarith only [hk_nn, hf]
    have hmul5 : 5 * Q.eval (k_t + f) ≤ l * f * Q.eval (k_t + f) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlf]) (hQ₁_ev ▸ hQ₁_pos).le
    have hle : 5 * Q₁.eval k_t ≤ n_int := by dsimp only [n_int]; linarith only [hQ₁_ev, hkf, hmul5]
    exact Int.ofNat_le.mp (by push_cast [hf₁_cast, hn_nat_cast]; exact hle)
  have h5f₃ : 5 * f₃ ≤ n_nat := by
    have hvf : 7 ≤ v * f := by
      simpa using mul_le_mul hv_ge7 (hf : (1 : ℤ) ≤ f) zero_le_one (by linarith only [hv_ge7])
    have hmul5 : 5 * R.eval u_t ≤ v * f * R.eval u_t :=
      mul_le_mul_of_nonneg_right (by linarith only [hvf]) hR₁_pos.le
    have hle : 5 * R.eval u_t ≤ n_int := by rw [hn_eq_u]; linarith only [hu_nn, hmul5]
    exact Int.ofNat_le.mp (by push_cast [hf₃_cast, hn_nat_cast]; exact hle)
  have h5f₂ : 5 * f₂ ≤ n_nat := by
    have hk_eq : (k_t.natAbs : ℤ) = k_t := Int.natAbs_of_nonneg hk_nn
    have hK_Q_le : K_Q ≤ k_t.natAbs := by
      have h1 : (K_Q : ℤ) ≤ (t + 1 : ℤ) := by
        exact_mod_cast (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans (Nat.le_succ t)
      have h2 : (K_Q : ℤ) ≤ k_t := h1.trans (hs_ge_t.trans hk_ge_s)
      exact Int.ofNat_le.mp (hk_eq.symm ▸ h2)
    have hpos := hK_Q k_t.natAbs hK_Q_le
    rw [hk_eq, eval_sub, eval_mul, eval_C, eval_mul, eval_C, eval_add, eval_add, eval_X, eval_C,
      eval_mul, eval_C] at hpos
    have hdiff : 0 < cq * n_int - 5 * Q₂.eval k_t := by
      have hQ₁_ev : Q₁.eval k_t = Q.eval (k_t + f) := by simp [Q₁]
      change 0 < cq * (k_t + f + l * f * Q₁.eval k_t) - 5 * Q₂.eval k_t at hpos
      change 0 < cq * (k_t + f + l * f * Q.eval (k_t + f)) - 5 * Q₂.eval k_t
      rwa [← hQ₁_ev]
    have hle := five_mul_ediv_le_of_diff_pos hcq_pos hcq_dvd_Q₂ hdiff
    exact Int.ofNat_le.mp (by push_cast [hf₂_cast, hn_nat_cast]; exact hle)
  have h5f₄ : 5 * f₄ ≤ n_nat := by
    have hu_eq : (u_t.natAbs : ℤ) = u_t := Int.natAbs_of_nonneg hu_nn
    have hK_R_le : K_R ≤ u_t.natAbs := by
      have h1 : (K_R : ℤ) ≤ (t + 1 : ℤ) := by
        exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_max_right _ _))) |>.trans (Nat.le_succ t)
      have h2 : (K_R : ℤ) ≤ u_t := h1.trans (hs_ge_t.trans hu_ge_s)
      exact Int.ofNat_le.mp (hu_eq.symm ▸ h2)
    have hpos := hK_R u_t.natAbs hK_R_le
    rw [hu_eq, eval_sub, eval_mul, eval_C, eval_mul, eval_C, eval_add, eval_X, eval_mul,
      eval_C] at hpos
    have hdiff : 0 < cr * n_int - 5 * R₂.eval u_t := by
      change 0 < cr * (u_t + v * f * R.eval u_t) - 5 * R₂.eval u_t at hpos
      rwa [hn_eq_u]
    have hle := five_mul_ediv_le_of_diff_pos hcr_pos hcr_dvd_R₂ hdiff
    exact Int.ofNat_le.mp (by push_cast [hf₄_cast, hn_nat_cast]; exact hle)
  have h5K₀ : 5 * K₀ ≤ n_nat := by
    have ht_le : 5 * c₁.natAbs * cq.natAbs * cr.natAbs ≤ t :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hK₀_eq : 5 * K₀ = 5 * c₁.natAbs * cq.natAbs * cr.natAbs := by dsimp only [K₀]; ring
    have h1 : (t : ℤ) ≤ n_int := by linarith only [hs_ge_t, hk_ge_s, hn_ge_k]
    exact Int.ofNat_le.mp
      (by rw [hn_nat_cast]; exact le_trans (by exact_mod_cast hK₀_eq ▸ ht_le) h1)
  obtain ⟨hdvd_n, hmax_n⟩ := const_mul_four_lt_div_five_dvd_factorial
    hK₀_ge1 hf₁_ge1 hf₂_ge1 hf₃_ge1 hf₄_ge1 h5K₀ h5f₁ h5f₂ h5f₃ h5f₄
  set n : ℕ := c₁.natAbs * n_nat
  have hc₁_cast : (c₁.natAbs : ℤ) = c₁ := Int.natAbs_of_nonneg hc₁.le
  have hn_cast : (n : ℤ) = c₁ * n_int := by
    simp only [n, Nat.cast_mul, hc₁_cast, hn_nat_cast]
  have hP_eval : (P₁ * P₂).eval (n : ℤ) = ((K₀ * f₁ * f₂ * f₃ * f₄ : ℕ) : ℤ) := by
    rw [hn_cast, hP_scale n_int, hQ_fac k_t, show R.eval n_int = R.eval u_t * R₂.eval u_t from
      hn_eq_u ▸ hR_fac u_t]
    rw [← Int.mul_ediv_cancel' hcq_dvd_Q₂, ← Int.mul_ediv_cancel' hcr_dvd_R₂]
    push_cast [K₀, hc₁_cast, Int.natAbs_of_nonneg hcq_pos.le, Int.natAbs_of_nonneg hcr_pos.le,
      hf₁_cast, hf₂_cast, hf₃_cast, hf₄_cast]
    ring
  have hn_ge_n_nat : n_nat ≤ n := Nat.le_mul_of_pos_left n_nat hc₁_ge1
  have hN_le_n : N ≤ n := by
    have h1 : (N : ℤ) ≤ (t : ℤ) := by exact_mod_cast le_max_left N _
    have h2 : (N : ℤ) ≤ (n_nat : ℤ) :=
      h1.trans (by linarith only [hs_ge_t, hk_ge_s, hn_ge_k, hn_nat_cast])
    exact (Int.ofNat_le.mp h2).trans hn_ge_n_nat
  have hn_ge1 : 1 ≤ n := (le_trans (by omega : 1 ≤ 5 * K₀) h5K₀).trans hn_ge_n_nat
  have hP_ne : (P₁ * P₂).eval (n : ℤ) ≠ 0 := by
    rw [hP_eval, Nat.cast_ne_zero]
    positivity
  have hP_dvd : (P₁ * P₂).eval (n : ℤ) ∣ (n.factorial : ℤ) := by
    rw [hP_eval]
    exact Int.ofNat_dvd.mpr (hdvd_n.trans (Nat.factorial_dvd_factorial hn_ge_n_nat))
  have hP_max : Nat.maxPrimeFac ((P₁ * P₂).eval (n : ℤ)).natAbs < n := by
    rw [hP_eval, Int.natAbs_natCast]
    exact lt_of_lt_of_le hmax_n hn_ge_n_nat
  exact ⟨n, hN_le_n, hn_ge1, hP_ne, hP_dvd, hP_max⟩

end

end Papers.arxiv_2503_07793
