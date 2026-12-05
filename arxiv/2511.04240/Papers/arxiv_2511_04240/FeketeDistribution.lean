/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P\'eter P. Varj\'u, Max Wenqiang Xu, "A
   random polynomial with multiplicative coefficients is almost surely irreducible",
   arXiv:2511.04240 (v2), https://arxiv.org/abs/2511.04240 (DOI:
   https://doi.org/10.1093/imrn/rnag178). Original paper copyright (c) 2025-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.Dedekind
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2511_04240.Models

import PaperLib.NumberTheory.ClassFieldHecke.CyclotomicRiemannHypothesis
import PaperLib.NumberTheory.LFunctions.GranvilleSoundararajan
import Mathlib.NumberTheory.Bertrand

/-!
# Fekete Polynomials and Legendre-to-Rademacher Distribution Comparison

Formalization of the Fekete polynomial definitions (`eq:Fekete-def`) and Section 6 comparison
theorem (`sc:proof-cor`) relating uniformly sampled primes $p \in (d, N]$ to `multCoeff` under
`DedekindRiemannHypothesis`, from Péter P. Varjú and Max Wenqiang Xu, *A random polynomial with
multiplicative coefficients is almost surely irreducible* (`arXiv:2511.04240`,
`Fekete_Polynomial.tex`).

## Main declarations

* `Papers.arxiv_2511_04240.feketePoly`, `Papers.arxiv_2511_04240.feketeShiftPoly`,
  `Papers.arxiv_2511_04240.feketePoly_eq_X_mul_feketeShiftPoly`: $F_{d,p}(x)$ and $F_{d,p}(x)/x$.
* `legendreSample`, `jacobiSym_eq_multCoeff_legendreSample`,
  `feketeShiftPoly_eq_randShiftPoly`, `feketePoly_eq_randPoly`.
* `Papers.arxiv_2511_04240.primesInRange`, `Papers.arxiv_2511_04240.primesInRange_nonempty`,
  `Papers.arxiv_2511_04240.card_primesInRange_ge`: primes in $(d, N]$ and Chebyshev lower bound.
* `Papers.arxiv_2511_04240.two_pow_primeCounting_mul_add_log_sq_div_sqrt_le`,
  `Papers.arxiv_2511_04240.exists_sum_log_prime_legendreSym_div_le`: growth and GS bounds under DRH.
* `Papers.arxiv_2511_04240.extendSignPattern`,
  `Papers.arxiv_2511_04240.toReal_multMeasure_randShiftPoly_event_eq`,
  `Papers.arxiv_2511_04240.exists_fekete_event_prob_le_multMeasure`: Section 6 comparison theorem.
* `Papers.arxiv_2511_04240.fekete_model_match_witness`: benchmark witness at $d = 2, p = 3, N = 65$.

## Source correspondence

* `Fekete_Polynomial.tex`: `\label{eq:Fekete-def}` (181–230) and
  `\label{sc:proof-cor}` (1032–1080).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal

namespace Papers.arxiv_2511_04240

/-! ### Fekete Polynomials and Exact Rademacher Model Match -/

section FeketeDefinitions

/-- The Fekete polynomial $F_{d,p}(x) = \sum_{a=1}^d \left(\frac{a}{p}\right) x^a$ in
$\mathbb{Z}[x]$. -/
def feketePoly (d p : ℕ) : ℤ[X] :=
  ∑ a ∈ Finset.Icc 1 d, Polynomial.C (jacobiSym (a : ℤ) p) * Polynomial.X ^ a

/-- Definitional unfolding of `feketePoly`. -/
theorem feketePoly_def (d p : ℕ) : feketePoly d p =
    ∑ a ∈ Finset.Icc 1 d, Polynomial.C (jacobiSym (a : ℤ) p) * Polynomial.X ^ a := rfl

/-- The shifted Fekete polynomial $F_{d,p}(x) / x =
\sum_{a=1}^d \left(\frac{a}{p}\right) x^{a-1}$ in $\mathbb{Z}[x]$. -/
def feketeShiftPoly (d p : ℕ) : ℤ[X] :=
  ∑ a ∈ Finset.Icc 1 d, Polynomial.C (jacobiSym (a : ℤ) p) * Polynomial.X ^ (a - 1)

/-- Definitional unfolding of `feketeShiftPoly`. -/
theorem feketeShiftPoly_def (d p : ℕ) : feketeShiftPoly d p =
    ∑ a ∈ Finset.Icc 1 d, Polynomial.C (jacobiSym (a : ℤ) p) * Polynomial.X ^ (a - 1) := rfl

@[simp]
theorem feketePoly_coeff (d p k : ℕ) :
    (feketePoly d p).coeff k = if 1 ≤ k ∧ k ≤ d then jacobiSym (k : ℤ) p else 0 := by
  classical
  rw [feketePoly_def, ← Polynomial.lcoeff_apply, map_sum]; simp

@[simp]
theorem feketeShiftPoly_coeff (d p k : ℕ) :
    (feketeShiftPoly d p).coeff k = if k + 1 ≤ d then jacobiSym ((k + 1 : ℕ) : ℤ) p else 0 := by
  classical
  rw [feketeShiftPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hkd : k + 1 ≤ d
  · rw [Finset.sum_eq_single_of_mem (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hkd⟩) fun b hb hne ↦ by
      rw [Finset.mem_Icc] at hb; exact ite_eq_right_iff.mpr fun _ ↦ absurd (by omega) hne]
    simp [hkd]
  · rw [Finset.sum_eq_zero fun b hb ↦ by
        rw [Finset.mem_Icc] at hb; exact ite_eq_right_iff.mpr fun _ ↦ absurd (by omega) hkd]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hkd).symm

/-- Fundamental factorization $F_{d,p}(x) = x \cdot (F_{d,p}(x) / x)$ in $\mathbb{Z}[x]$. -/
theorem feketePoly_eq_X_mul_feketeShiftPoly (d p : ℕ) :
    feketePoly d p = Polynomial.X * feketeShiftPoly d p := by
  ext k; cases k with | zero => simp | succ k => simp [Polynomial.coeff_X_mul]

/-- The Rademacher sample `SampleSpace` encoding `(r / p) = 1` at each `r : ℕ`. -/
def legendreSample (p : ℕ) : SampleSpace := fun (r : ℕ) ↦ decide (jacobiSym (r : ℤ) p = 1)

/-- Definitional unfolding of `legendreSample`. -/
theorem legendreSample_def (p : ℕ) :
    legendreSample p = fun (r : ℕ) ↦ decide (jacobiSym (r : ℤ) p = 1) := rfl

@[simp]
theorem legendreSample_apply (p r : ℕ) :
    legendreSample p r = decide (jacobiSym (r : ℤ) p = 1) := rfl

private lemma jacobiSym_eq_primeSign_of_lt {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hrp : r < p) : jacobiSym (r : ℤ) p = primeSign (legendreSample p) r := by
  have hcop : Int.gcd (r : ℤ) p = 1 := by
    rw [Int.gcd_natCast_natCast]; exact (Nat.coprime_primes hr hp).mpr hrp.ne
  rcases jacobiSym.eq_one_or_neg_one hcop with h | h
  · rw [h, primeSign_true (by simp [h])]
  · rw [h, primeSign_false (by simp [h])]

private lemma jacobiSym_finset_prod_left {ι : Type*} (s : Finset ι) (f : ι → ℕ) (p : ℕ) :
    jacobiSym ((∏ i ∈ s, f i : ℕ) : ℤ) p = ∏ i ∈ s, jacobiSym (f i : ℤ) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Int.natCast_mul, jacobiSym.mul_left, Finset.prod_insert hi, ih]

/-- For a prime `p` and every `1 ≤ a < p`, the Jacobi/Legendre symbol `(a / p)` equals the
completely multiplicative Rademacher coefficient `multCoeff (legendreSample p) a`. -/
theorem jacobiSym_eq_multCoeff_legendreSample {p a : ℕ} (hp : Nat.Prime p)
    (ha1 : 1 ≤ a) (hap : a < p) :
    jacobiSym (a : ℤ) p = multCoeff (legendreSample p) a := by
  have ha0 : a ≠ 0 := by omega
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ha0, Finsupp.prod, Nat.support_factorization]
  rw [jacobiSym_finset_prod_left, multCoeff_eq_prod_primeFactors _ ha1]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hrlt : r < p := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hr)).trans_lt hap
  rw [Int.natCast_pow, jacobiSym.pow_left,
    jacobiSym_eq_primeSign_of_lt hp (Nat.prime_of_mem_primeFactors hr) hrlt]

/-- Exact model match for `feketeShiftPoly`: when `1 ≤ d < p` and `p` is prime,
`feketeShiftPoly d p = randShiftPoly multCoeff (d - 1) (legendreSample p)`. -/
theorem feketeShiftPoly_eq_randShiftPoly {d p : ℕ} (hd : 1 ≤ d) (hp : Nat.Prime p)
    (hdp : d < p) :
    feketeShiftPoly d p = randShiftPoly multCoeff (d - 1) (legendreSample p) := by
  ext k; rw [feketeShiftPoly_coeff, randShiftPoly_coeff]
  by_cases hk : k + 1 ≤ d
  · simp only [hk, ↓reduceIte, (by omega : k ≤ d - 1)]
    exact jacobiSym_eq_multCoeff_legendreSample hp (by omega) (hk.trans_lt hdp)
  · simp only [hk, ↓reduceIte]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm

/-- Exact model match for `feketePoly`: when `d < p` and `p` is prime,
`feketePoly d p = randPoly multCoeff d (legendreSample p)`. -/
theorem feketePoly_eq_randPoly {d p : ℕ} (hp : Nat.Prime p) (hdp : d < p) :
    feketePoly d p = randPoly multCoeff d (legendreSample p) := by
  ext k; rw [feketePoly_coeff, randPoly_coeff]
  split_ifs with hk
  · exact jacobiSym_eq_multCoeff_legendreSample hp hk.1 (hk.2.trans_lt hdp)
  · rfl

end FeketeDefinitions

/-! ### Prime Sampling Range and Chebyshev Lower Bound -/

section PrimeRange

/-- The finite set of primes in the half-open interval `(d, N]`. -/
def primesInRange (d N : ℕ) : Finset ℕ := (Finset.Ioc d N).filter Nat.Prime

/-- Definitional unfolding of `primesInRange`. -/
theorem primesInRange_def (d N : ℕ) :
    primesInRange d N = (Finset.Ioc d N).filter Nat.Prime := rfl

@[simp]
theorem mem_primesInRange {d N p : ℕ} :
    p ∈ primesInRange d N ↔ d < p ∧ p ≤ N ∧ Nat.Prime p := by
  simp only [primesInRange, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

private lemma d_pow_four_lt {d N : ℕ} (hN : 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < N) :
    d ^ 4 < N :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) hN

private lemma two_mul_le_of_growth {d N : ℕ} (hd : 1 ≤ d)
    (hN : 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < N) : 2 * d ≤ N := by
  have hd4 := d_pow_four_lt hN
  rcases eq_or_lt_of_le hd with rfl | hd2
  · omega
  · have h4 : 4 ≤ d ^ 3 := le_trans (by decide : 4 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega) 3)
    have h2d : 2 * d ≤ d ^ 4 :=
      (Nat.mul_le_mul_right d (by omega : 2 ≤ d ^ 3)).trans_eq (by ring)
    omega

/-- Nonemptiness of `primesInRange d N` via Bertrand's postulate whenever `1 ≤ d` and
`2 ^ (2 * Nat.primeCounting d) * d ^ 4 < N`. -/
theorem primesInRange_nonempty {d N : ℕ} (hd : 1 ≤ d)
    (hN : 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < N) : (primesInRange d N).Nonempty := by
  obtain ⟨p, hp, hdp, hp2d⟩ := Nat.exists_prime_lt_and_le_two_mul d (by omega)
  exact ⟨p, mem_primesInRange.mpr ⟨hdp, hp2d.trans (two_mul_le_of_growth hd hN), hp⟩⟩

private lemma log_le_k_mul_rpow_inv {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    Real.log x ≤ (k : ℝ) * x ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ((1 : ℝ) / (k : ℝ)))
  rw [Real.log_rpow hx] at h1
  have h3 := mul_le_mul_of_nonneg_left
    (by linarith : (1 : ℝ) / (k : ℝ) * Real.log x ≤ x ^ ((1 : ℝ) / (k : ℝ))) hk_pos.le
  rwa [← mul_assoc, mul_one_div_cancel hk_pos.ne', one_mul] at h3

private lemma le_rpow_inv_of_pow_le {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 0 < (n : ℝ)) (h : a ^ n ≤ b) : a ≤ b ^ (1 / (n : ℝ)) := by
  rw [one_div]
  exact (Real.le_rpow_inv_iff_of_pos ha hb hn).mpr (by simpa [Real.rpow_natCast] using h)

private lemma primeCounting_le_self (d : ℕ) : (Nat.primeCounting d : ℝ) ≤ (d : ℝ) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact_mod_cast (Finset.card_le_card fun p hp ↦ Finset.mem_Icc.mpr
    ⟨(Nat.prime_of_mem_primesLE hp).one_le, Nat.le_of_mem_primesLE hp⟩).trans_eq (by simp)

private lemma N_ge_256_and_log_pos {d N : ℕ} (hd : 4 ≤ d)
    (hN : 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < N) :
    256 ≤ N ∧ (0 : ℝ) < (N : ℝ) ∧ 0 < Real.log (N : ℝ) := by
  have h256 : 256 ≤ N :=
    lt_of_le_of_lt (by have := Nat.pow_le_pow_left hd 4; omega) (d_pow_four_lt hN) |>.le
  exact ⟨h256, by positivity, Real.log_pos (by exact_mod_cast (by omega : 1 < N))⟩

/-- Unconditional Chebyshev lower bound on the number of primes in `(d, N]` for `d ≥ 4` and
`2 ^ (2 * Nat.primeCounting d) * d ^ 4 < N`. -/
theorem card_primesInRange_ge {d N : ℕ} (hd : 4 ≤ d)
    (hN : 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < N) :
    (N : ℝ) / (4 * Real.log (N : ℝ)) ≤ ((primesInRange d N).card : ℝ) := by
  have hdN : d ≤ N := le_trans (by omega : d ≤ 2 * d) (two_mul_le_of_growth (by omega) hN)
  obtain ⟨hN_ge256, hN_pos, hlogN_pos⟩ := N_ge_256_and_log_pos hd hN
  have hcard_eq : (primesInRange d N).card = Nat.primeCounting N - Nat.primeCounting d := by
    have hdisj : Disjoint (Nat.primesLE d) (primesInRange d N) :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have := Nat.le_of_mem_primesLE h1; have := (mem_primesInRange.mp h2).1; omega
    have hunion : Nat.primesLE N = Nat.primesLE d ∪ primesInRange d N := by
      ext p; simp only [Finset.mem_union, Nat.mem_primesLE, mem_primesInRange]
      refine ⟨fun ⟨hpN, hp⟩ ↦ ?_, by rintro (⟨_, _⟩ | ⟨_, _, _⟩) <;> exact ⟨by omega, ‹_›⟩⟩
      rcases le_or_gt p d with h | h
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨h, hpN, hp⟩
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting] at hc; omega
  have hpiN : (N : ℝ) / (2 * Real.log (N : ℝ)) ≤ (Nat.primeCounting N : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), Real.log_inv (2 : ℝ)]
    refine le_trans ?_ (Chebyshev.pi_ge_of_four_le (by omega : 4 ≤ N))
    rw [div_le_div_iff₀ (by positivity) hlogN_pos]; nlinarith [mul_nonneg hN_pos.le hlogN_pos.le]
  have hpid := primeCounting_le_self d
  have hd_le_div : (d : ℝ) ≤ (N : ℝ) / (4 * Real.log (N : ℝ)) := by
    have hd_root : (d : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      simpa using le_rpow_inv_of_pow_le (Nat.cast_nonneg d) hN_pos.le (n := 4) (by norm_num)
        (by exact_mod_cast (d_pow_four_lt hN).le)
    have h16_sqrt : (16 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      simpa using le_rpow_inv_of_pow_le (by norm_num) hN_pos.le (n := 2) (by norm_num)
        (by exact_mod_cast hN_ge256)
    have hlogN_bd : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      simpa using log_le_k_mul_rpow_inv hN_pos (k := 4) (by omega)
    have hq : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have hs : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    rw [le_div_iff₀ (by positivity)]
    have h4 : (d : ℝ) * (4 * Real.log (N : ℝ)) ≤
        (N : ℝ) ^ (1 / 4 : ℝ) * (4 * (4 * (N : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right h16_sqrt (by positivity : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ))]
  have hpi_mono : Nat.primeCounting d ≤ Nat.primeCounting N := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card (Nat.primesLE_mono hdN)
  rw [hcard_eq, Nat.cast_sub hpi_mono]
  linarith [show (N : ℝ) / (2 * Real.log (N : ℝ)) - (N : ℝ) / (4 * Real.log (N : ℝ)) =
    (N : ℝ) / (4 * Real.log (N : ℝ)) by ring]

end PrimeRange

/-! ### Granville–Soundararajan Growth Bound and Conditional Sum Estimate -/

section GrowthAndGranvilleSoundararajan

/-- Key elementary growth bound: whenever `1 ≤ d` and `2 ^ (2 * Nat.primeCounting d) * d ^ 4 < x`,
`2 ^ π(d) * (d + log x)^2 / x ^ (1/2) ≤ 200`. -/
theorem two_pow_primeCounting_mul_add_log_sq_div_sqrt_le {d x : ℕ} (hd : 1 ≤ d)
    (hx : 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < x) :
    (2 : ℝ) ^ (Nat.primeCounting d) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 /
        (x : ℝ) ^ (1 / 2 : ℝ) ≤ 200 := by
  set k := Nat.primeCounting d
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx_pos : (0 : ℝ) < x :=
    by exact_mod_cast (Nat.mul_pos (Nat.pow_pos (by decide)) (pow_pos hd 4)).trans hx
  set D : ℝ := (2 : ℝ) ^ (2 * k) * (d : ℝ) ^ 4
  set t : ℝ := (x : ℝ) / D
  have hD_pos : 0 < D := by positivity
  have ht1 : 1 ≤ t := (one_le_div hD_pos).mpr (by dsimp only [D]; exact_mod_cast hx.le)
  have ht_pos : 0 < t := by positivity
  have hx_eq : (x : ℝ) = t * D := (div_mul_cancel₀ (x : ℝ) hD_pos.ne').symm
  have hsqrt_x : (x : ℝ) ^ (1 / 2 : ℝ) = t ^ (1 / 2 : ℝ) * (2 : ℝ) ^ k * (d : ℝ) ^ 2 := by
    have h2 : ((2 : ℝ) ^ (2 * k)) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast (2 : ℝ) (2 * k), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (2 : ℝ) k]; congr 1; push_cast; ring
    have hd_r : ((d : ℝ) ^ 4) ^ (1 / 2 : ℝ) = (d : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (d : ℝ) 4, ← Real.rpow_mul hd_pos.le,
        ← Real.rpow_natCast (d : ℝ) 2]; congr 1; norm_num
    rw [hx_eq, Real.mul_rpow ht_pos.le hD_pos.le]
    dsimp only [D]; rw [Real.mul_rpow (by positivity) (by positivity), h2, hd_r, mul_assoc]
  have hk_le_d := primeCounting_le_self d
  have hlogx_le : Real.log (x : ℝ) ≤ Real.log t + 6 * (d : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
        (Real.log_exp 1)
    have hlogd : Real.log (d : ℝ) ≤ (d : ℝ) := by linarith [Real.log_le_sub_one_of_pos hd_pos]
    have hlogx_eq : Real.log (x : ℝ) =
        Real.log t + (2 * (k : ℝ)) * Real.log 2 + 4 * Real.log (d : ℝ) := by
      rw [hx_eq, Real.log_mul ht_pos.ne' hD_pos.ne']; dsimp only [D]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ 2 * (k : ℝ))]
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hsq_le : ((d : ℝ) + Real.log (x : ℝ)) ^ 2 ≤ 98 * (d : ℝ) ^ 2 + 2 * (Real.log t) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) (by linarith : (d : ℝ) + Real.log (x : ℝ) ≤
      7 * (d : ℝ) + Real.log t) 2
    nlinarith [sq_nonneg (7 * (d : ℝ) - Real.log t)]
  have hlogt_sq : (Real.log t) ^ 2 ≤ 16 * t ^ (1 / 2 : ℝ) := by
    have hlogt_le : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
      simpa using log_le_k_mul_rpow_inv ht_pos (k := 4) (by omega)
    have hpow := pow_le_pow_left₀ hlogt_nn hlogt_le 2
    have hhalf : t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) = t ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    linarith
  have ht_half : (1 : ℝ) ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
  have hd_sq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  have hnum_le : ((d : ℝ) + Real.log (x : ℝ)) ^ 2 ≤ 130 * (d : ℝ) ^ 2 * t ^ (1 / 2 : ℝ) := by
    nlinarith [le_mul_of_one_le_right (by positivity : 0 ≤ 98 * (d : ℝ) ^ 2) ht_half,
      show 32 * t ^ (1 / 2 : ℝ) ≤ 32 * (d : ℝ) ^ 2 * t ^ (1 / 2 : ℝ) by nlinarith]
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hx_pos _), hsqrt_x]
  nlinarith [mul_le_mul_of_nonneg_left hnum_le (by positivity : 0 ≤ (2 : ℝ) ^ k),
    show (0 : ℝ) ≤ (2 : ℝ) ^ k * (d : ℝ) ^ 2 * t ^ (1 / 2 : ℝ) by positivity]

/-- Conditional Granville–Soundararajan log-prime sum upper bound under
`DedekindRiemannHypothesis`, normalized by `x` when `2 ^ (2 * Nat.primeCounting d) * d ^ 4 < x`. -/
theorem exists_sum_log_prime_legendreSym_div_le :
    ∃ C : ℝ, 0 < C ∧
      (DedekindRiemannHypothesis →
        ∀ (d x : ℕ), 1 ≤ d → 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < x →
          ∀ (ω : ℕ → ℤ), (∀ r : ℕ, Nat.Prime r → r ≤ d → ω r = 1 ∨ ω r = -1) →
            ((Finset.Icc 1 x).filter fun p : ℕ ↦
                Nat.Prime p ∧ ∀ r ∈ Nat.primesLE d, jacobiSym (r : ℤ) p = ω r).sum
                (fun p ↦ Real.log (p : ℝ)) / (x : ℝ) ≤
              C / (2 : ℝ) ^ (Nat.primeCounting d)) := by
  obtain ⟨C_gs, hC_gs, hgs⟩ := DirichletCharacter.exists_sum_log_prime_legendreSym_eq_le
  refine ⟨1 + 200 * C_gs, by positivity, fun hDRH d x hd hx ω hω ↦ ?_⟩
  have hx1 : 1 ≤ x := (Nat.mul_pos (Nat.pow_pos (by decide)) (pow_pos hd 4)).trans hx
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx1
  have hd_le_sqrt : (d : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
    simpa using le_rpow_inv_of_pow_le (Nat.cast_nonneg d) hx_pos.le (n := 2) (by norm_num)
      (by exact_mod_cast (Nat.pow_le_pow_right hd (by omega : 2 ≤ 4)).trans (d_pow_four_lt hx).le)
  have hgs_app := hgs hDRH.generalizedRiemannHypothesis x d hx1 hd hd_le_sqrt ω hω
  set S : ℝ := ((Finset.Icc 1 x).filter fun p : ℕ ↦
    Nat.Prime p ∧ ∀ r ∈ Nat.primesLE d, jacobiSym (r : ℤ) p = ω r).sum
      (fun p ↦ Real.log (p : ℝ))
  have hsqrt_pos : 0 < (x : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have herr_div : C_gs * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 / (x : ℝ) ≤
      200 * C_gs / (2 : ℝ) ^ (Nat.primeCounting d) := by
    have hg := two_pow_primeCounting_mul_add_log_sq_div_sqrt_le hd hx
    rw [div_le_iff₀ hsqrt_pos] at hg; rw [div_le_div_iff₀ hx_pos (by positivity)]
    calc _ = C_gs * (x : ℝ) ^ (1 / 2 : ℝ) *
            ((2 : ℝ) ^ (Nat.primeCounting d) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2) := by ring
      _ ≤ C_gs * (x : ℝ) ^ (1 / 2 : ℝ) * (200 * (x : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hg (mul_nonneg hC_gs.le hsqrt_pos.le)
      _ = 200 * C_gs * ((x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 200 * C_gs * (x : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
  calc S / (x : ℝ)
      ≤ ((x : ℝ) / (2 : ℝ) ^ (Nat.primeCounting d) +
          C_gs * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2) / (x : ℝ) := by
          gcongr; linarith [(abs_le.mp hgs_app).2]
    _ = 1 / (2 : ℝ) ^ (Nat.primeCounting d) +
          C_gs * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 / (x : ℝ) := by
          rw [add_div, div_div_cancel_left₀ hx_pos.ne', ← one_div]
    _ ≤ (1 + 200 * C_gs) / (2 : ℝ) ^ (Nat.primeCounting d) := by rw [add_div]; linarith

end GrowthAndGranvilleSoundararajan

/-! ### Cylinder Partition and Section 6 Comparison Theorem -/

section ComparisonTheorem

/-- Extend a Boolean sign assignment on `Nat.primesLE d` to `SampleSpace` by `false` outside
`Nat.primesLE d`. -/
def extendSignPattern (d : ℕ) (ε : Nat.primesLE d → Bool) : SampleSpace :=
  fun r ↦ if hr : r ∈ Nat.primesLE d then ε ⟨r, hr⟩ else false

/-- Definitional unfolding of `extendSignPattern`. -/
theorem extendSignPattern_def (d : ℕ) (ε : Nat.primesLE d → Bool) :
    extendSignPattern d ε = fun r ↦ if hr : r ∈ Nat.primesLE d then ε ⟨r, hr⟩ else false := rfl

@[simp]
theorem extendSignPattern_apply_mem {d : ℕ} (ε : Nat.primesLE d → Bool)
    {r : ℕ} (hr : r ∈ Nat.primesLE d) :
    extendSignPattern d ε r = ε ⟨r, hr⟩ := by
  simp [extendSignPattern, hr]

private lemma randShiftPoly_eq_of_eq_on_primesLE {d : ℕ} (hd : 1 ≤ d) {ω₁ ω₂ : SampleSpace}
    (hω : ∀ r ∈ Nat.primesLE d, ω₁ r = ω₂ r) :
    randShiftPoly multCoeff (d - 1) ω₁ = randShiftPoly multCoeff (d - 1) ω₂ := by
  ext k; rw [randShiftPoly_coeff, randShiftPoly_coeff]
  split_ifs with hk
  · rw [multCoeff_eq_prod_primeFactors ω₁ (by omega), multCoeff_eq_prod_primeFactors ω₂ (by omega)]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrP : r ∈ Nat.primesLE d := Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hr)).trans (by omega),
        Nat.prime_of_mem_primeFactors hr⟩
    cases h1 : ω₁ r <;> simp [h1, (hω r hrP).symm]
  · rfl

/-- Exact finite-cylinder formula for any event depending on `randShiftPoly multCoeff (d - 1) ω`:
its `multMeasure.toReal` equals the fraction of sign patterns on `Nat.primesLE d` satisfying `E`.
-/
theorem toReal_multMeasure_randShiftPoly_event_eq {d : ℕ} (hd : 1 ≤ d)
    (E : ℤ[X] → Prop) [DecidablePred E] :
    (multMeasure {ω : SampleSpace | E (randShiftPoly multCoeff (d - 1) ω)}).toReal =
      ((Finset.univ.filter fun ε : Nat.primesLE d → Bool ↦
        E (randShiftPoly multCoeff (d - 1) (extendSignPattern d ε))).card : ℝ) /
        (2 : ℝ) ^ (Nat.primeCounting d) := by
  classical
  let G : Finset (Nat.primesLE d → Bool) :=
    Finset.univ.filter fun ε ↦ E (randShiftPoly multCoeff (d - 1) (extendSignPattern d ε))
  let cyl : (Nat.primesLE d → Bool) → Set SampleSpace := fun ε ↦
    {ω : SampleSpace | ∀ r ∈ Nat.primesLE d, ω r = extendSignPattern d ε r}
  have hset : {ω : SampleSpace | E (randShiftPoly multCoeff (d - 1) ω)} = ⋃ ε ∈ G, cyl ε := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, G, Finset.mem_filter,
      Finset.mem_univ, true_and, cyl]
    refine ⟨fun hω ↦ ⟨fun r ↦ ω r.1, ?_, fun r hr ↦ by simp [hr]⟩, fun ⟨ε, hε, hc⟩ ↦ ?_⟩
    · rwa [← randShiftPoly_eq_of_eq_on_primesLE hd fun r hr ↦
        (extendSignPattern_apply_mem (fun r ↦ ω r.1) hr).symm]
    · rwa [randShiftPoly_eq_of_eq_on_primesLE hd hc]
  have hdisj : Set.PairwiseDisjoint (G : Set (Nat.primesLE d → Bool)) cyl := by
    intro ε₁ _ ε₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω hω₁ hω₂; apply hne
    ext r; have h1 := hω₁ r.1 r.2; have h2 := hω₂ r.1 r.2
    simp only [extendSignPattern_apply_mem _ r.2] at h1 h2; exact h1.symm.trans h2
  have hmeas_cyl : ∀ ε ∈ G, MeasurableSet (cyl ε) := fun ε _ ↦ by
    have hpi : cyl ε = (Nat.primesLE d : Set ℕ).pi fun r ↦ ({extendSignPattern d ε r} : Set Bool) :=
      by ext ω; simp [cyl]
    rw [hpi]; exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton _
  have hmeas_eq : multMeasure {ω : SampleSpace | E (randShiftPoly multCoeff (d - 1) ω)} =
      ∑ _ε ∈ G, (1 / 2 : ENNReal) ^ (Nat.primeCounting d) := by
    rw [hset, measure_biUnion_finset hdisj hmeas_cyl]
    exact Finset.sum_congr rfl fun ε _ ↦ by
      rw [multMeasure_cylinder_eq, Nat.primesLE_card_eq_primeCounting]
  rw [hmeas_eq, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow]; simp [G, div_eq_mul_inv]

private lemma card_filter_le_of_four_le {d N : ℕ} (hd : 4 ≤ d)
    (hN : 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < N)
    (F : Finset ℕ) (hFN : F ⊆ primesInRange d N) :
    ((F.filter fun p ↦ p ≤ ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊).card : ℝ) /
        ((primesInRange d N).card : ℝ) ≤ 40 * (d : ℝ) ^ (-(9 / 10 : ℝ)) := by
  obtain ⟨_, hN_pos, hlogN_pos⟩ := N_ge_256_and_log_pos hd hN
  have hflo_card : ((F.filter fun p ↦ p ≤ ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊).card : ℝ) ≤
      (N : ℝ) ^ (1 / 10 : ℝ) := by
    have hM_sub : F.filter (fun p ↦ p ≤ ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊) ⊆
        Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊ := fun p hp ↦ Finset.mem_Icc.mpr
      ⟨(mem_primesInRange.mp (hFN (Finset.mem_filter.mp hp).1)).2.2.one_le,
        (Finset.mem_filter.mp hp).2⟩
    exact (Nat.cast_le.mpr ((Finset.card_le_card hM_sub).trans_eq (by simp))).trans
      (Nat.floor_le (by positivity))
  have hlogN_le : Real.log (N : ℝ) ≤ 10 * (N : ℝ) ^ (1 / 10 : ℝ) := by
    simpa using log_le_k_mul_rpow_inv hN_pos (k := 10) (by omega)
  have hstep1 : ((F.filter fun p ↦ p ≤ ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊).card : ℝ) /
      ((primesInRange d N).card : ℝ) ≤ 40 * (N : ℝ) ^ (-(4 / 5 : ℝ)) :=
    calc _ ≤ (N : ℝ) ^ (1 / 10 : ℝ) / ((N : ℝ) / (4 * Real.log (N : ℝ))) :=
          div_le_div₀ (by positivity) hflo_card (div_pos hN_pos (by positivity))
            (card_primesInRange_ge hd hN)
      _ = 4 * (N : ℝ) ^ (1 / 10 : ℝ) * Real.log (N : ℝ) / (N : ℝ) := by
          field_simp [hN_pos.ne', hlogN_pos.ne']
      _ ≤ 4 * (N : ℝ) ^ (1 / 10 : ℝ) * (10 * (N : ℝ) ^ (1 / 10 : ℝ)) / (N : ℝ) := by gcongr
      _ = 40 * ((N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = 40 * (N : ℝ) ^ (-(4 / 5 : ℝ)) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
  have hN_pow_le : (N : ℝ) ^ (-(4 / 5 : ℝ)) ≤ (d : ℝ) ^ (-(9 / 10 : ℝ)) :=
    calc (N : ℝ) ^ (-(4 / 5 : ℝ))
        ≤ ((d : ℝ) ^ (4 : ℕ)) ^ (-(4 / 5 : ℝ)) := Real.rpow_le_rpow_of_nonpos
          (by positivity) (by exact_mod_cast (d_pow_four_lt hN).le) (by norm_num)
      _ = (d : ℝ) ^ (-(16 / 5 : ℝ)) := by
          rw [← Real.rpow_natCast (d : ℝ) 4, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (d : ℝ) ^ (-(9 / 10 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ d)) (by norm_num)
  linarith

private lemma card_filter_gt_le_of_four_le {C_gs : ℝ} {d N : ℕ} (hd : 4 ≤ d)
    (hN : 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < N)
    (hgs : ∀ (ω : ℕ → ℤ), (∀ r : ℕ, Nat.Prime r → r ≤ d → ω r = 1 ∨ ω r = -1) →
      ((Finset.Icc 1 N).filter fun p : ℕ ↦
        Nat.Prime p ∧ ∀ r ∈ Nat.primesLE d, jacobiSym (r : ℤ) p = ω r).sum
        (fun p ↦ Real.log (p : ℝ)) / (N : ℝ) ≤ C_gs / (2 : ℝ) ^ (Nat.primeCounting d))
    (E : ℤ[X] → Prop) [DecidablePred E] :
    (((primesInRange d N).filter fun p ↦ E (feketeShiftPoly d p)).filter
        fun p ↦ ¬ p ≤ ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊).card / ((primesInRange d N).card : ℝ) ≤
      40 * C_gs *
        (multMeasure {ω : SampleSpace | E (randShiftPoly multCoeff (d - 1) ω)}).toReal := by
  classical
  have hd1 : 1 ≤ d := by omega
  obtain ⟨_, hN_pos, hlogN_pos⟩ := N_ge_256_and_log_pos hd hN
  set F : Finset ℕ := (primesInRange d N).filter fun p ↦ E (feketeShiftPoly d p)
  set F_hi : Finset ℕ := F.filter fun p ↦ ¬ p ≤ ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊
  have hlog_nn : ∀ p : ℕ, 0 ≤ Real.log (p : ℝ) := fun p ↦
    if hp : p = 0 then by simp [hp] else Real.log_nonneg (by norm_cast; omega)
  have hhi_log : (F_hi.card : ℝ) ≤ ∑ p ∈ F_hi, 10 * Real.log (p : ℝ) / Real.log (N : ℝ) := by
    rw [← mul_one (F_hi.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpow : (N : ℝ) ^ (1 / 10 : ℝ) < (p : ℝ) := by
      have := (Finset.mem_filter.mp hp).2
      by_contra hle; push Not at hle; exact absurd (Nat.le_floor hle) (by omega)
    have hlog_ge : (1 / 10 : ℝ) * Real.log (N : ℝ) ≤ Real.log (p : ℝ) := by
      rw [← Real.log_rpow hN_pos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hpow.le
    rw [le_div_iff₀ hlogN_pos]; linarith
  have hhi_div : (F_hi.card : ℝ) / ((primesInRange d N).card : ℝ) ≤
      40 * ((∑ p ∈ F_hi, Real.log (p : ℝ)) / (N : ℝ)) := by
    calc _ ≤ (∑ p ∈ F_hi, 10 * Real.log (p : ℝ) / Real.log (N : ℝ)) /
            ((N : ℝ) / (4 * Real.log (N : ℝ))) := div_le_div₀
          (Finset.sum_nonneg fun p _ ↦ div_nonneg (mul_nonneg (by norm_num) (hlog_nn p))
            hlogN_pos.le) hhi_log (div_pos hN_pos (by positivity)) (card_primesInRange_ge hd hN)
      _ = 40 * ((∑ p ∈ F_hi, Real.log (p : ℝ)) / (N : ℝ)) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]; field_simp [hN_pos.ne', hlogN_pos.ne']; ring
  let G : Finset (Nat.primesLE d → Bool) :=
    Finset.univ.filter fun ε ↦ E (randShiftPoly multCoeff (d - 1) (extendSignPattern d ε))
  let P_eps : (Nat.primesLE d → Bool) → Finset ℕ := fun ε ↦ (Finset.Icc 1 N).filter fun p ↦
    Nat.Prime p ∧ ∀ r ∈ Nat.primesLE d, jacobiSym (r : ℤ) p = primeSign (extendSignPattern d ε) r
  have hFhi_sub : F_hi ⊆ G.biUnion P_eps := fun p hp ↦ by
    have hpF := (Finset.mem_filter.mp hp).1
    obtain ⟨hdp, hpN, hpp⟩ := mem_primesInRange.mp (Finset.mem_filter.mp hpF).1
    let ε_p : Nat.primesLE d → Bool := fun r ↦ legendreSample p r.1
    have hmatch :
        randShiftPoly multCoeff (d - 1) (extendSignPattern d ε_p) = feketeShiftPoly d p := by
      rw [feketeShiftPoly_eq_randShiftPoly hd1 hpp hdp]
      exact randShiftPoly_eq_of_eq_on_primesLE hd1 fun r hr ↦ extendSignPattern_apply_mem ε_p hr
    refine Finset.mem_biUnion.mpr ⟨ε_p,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch.symm ▸ (Finset.mem_filter.mp hpF).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hpN⟩, hpp, fun r hr ↦ ?_⟩⟩
    rw [jacobiSym_eq_primeSign_of_lt hpp (Nat.prime_of_mem_primesLE hr)
      ((Nat.le_of_mem_primesLE hr).trans_lt hdp)]
    have hmem := extendSignPattern_apply_mem ε_p hr
    cases hl : legendreSample p r
    · rw [primeSign_false hl, primeSign_false (hmem.trans hl)]
    · rw [primeSign_true hl, primeSign_true (hmem.trans hl)]
  have hsum_biUnion : ∑ p ∈ G.biUnion P_eps, Real.log (p : ℝ) ≤
      ∑ ε ∈ G, ∑ p ∈ P_eps ε, Real.log (p : ℝ) := by
    induction G using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      linarith [Finset.sum_union_inter (s₁ := P_eps a) (s₂ := s.biUnion P_eps)
        (f := fun b ↦ Real.log (b : ℝ)), Finset.sum_nonneg fun b
          (_ : b ∈ P_eps a ∩ s.biUnion P_eps) ↦ hlog_nn b]
  have hhi_sum_div : (∑ p ∈ F_hi, Real.log (p : ℝ)) / (N : ℝ) ≤
      (G.card : ℝ) * (C_gs / (2 : ℝ) ^ (Nat.primeCounting d)) :=
    calc _ ≤ (∑ ε ∈ G, ∑ p ∈ P_eps ε, Real.log (p : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg hFhi_sub
            fun p _ _ ↦ hlog_nn p).trans hsum_biUnion) hN_pos.le
      _ = ∑ ε ∈ G, (∑ p ∈ P_eps ε, Real.log (p : ℝ)) / (N : ℝ) := Finset.sum_div _ _ _
      _ ≤ ∑ _ε ∈ G, C_gs / (2 : ℝ) ^ (Nat.primeCounting d) := Finset.sum_le_sum fun ε _ ↦
          hgs (fun r ↦ primeSign (extendSignPattern d ε) r)
            (fun r _ _ ↦ primeSign_eq_one_or_neg_one _ r)
      _ = (G.card : ℝ) * (C_gs / (2 : ℝ) ^ (Nat.primeCounting d)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ 40 * ((∑ p ∈ F_hi, Real.log (p : ℝ)) / (N : ℝ)) := hhi_div
    _ ≤ 40 * ((G.card : ℝ) * (C_gs / (2 : ℝ) ^ (Nat.primeCounting d))) := by gcongr
    _ = 40 * C_gs * ((G.card : ℝ) / (2 : ℝ) ^ (Nat.primeCounting d)) := by ring
    _ = 40 * C_gs * (multMeasure {ω | E (randShiftPoly multCoeff (d - 1) ω)}).toReal := by
        rw [← toReal_multMeasure_randShiftPoly_event_eq hd1 E]

/-- **Section 6 Comparison Theorem**: under `DedekindRiemannHypothesis`, there exist absolute
constants `C₀ > 0` and `C₁ > 0` such that for all `d ≥ 1`, all `N > 2 ^ (2 * π(d)) * d ^ 4`,
and every property `E : ℤ[X] → Prop`, the uniform prime frequency of `E (feketeShiftPoly d p)`
for primes `p ∈ (d, N]` is at most
`C₀ * (multMeasure {ω | E (randShiftPoly multCoeff (d - 1) ω)}).toReal + C₁ * d ^ (-9 / 10)`. -/
theorem exists_fekete_event_prob_le_multMeasure :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      (DedekindRiemannHypothesis →
        ∀ (d N : ℕ), 1 ≤ d → 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < N →
          ∀ (E : ℤ[X] → Prop) [DecidablePred E],
            (((primesInRange d N).filter fun p ↦ E (feketeShiftPoly d p)).card : ℝ) /
              ((primesInRange d N).card : ℝ) ≤
              C₀ * (multMeasure {ω : SampleSpace | E (randShiftPoly multCoeff (d - 1) ω)}).toReal +
                C₁ * (d : ℝ) ^ (-(9 / 10 : ℝ))) := by
  obtain ⟨C_gs, hC_gs, hgs⟩ := exists_sum_log_prime_legendreSym_div_le
  refine ⟨40 * C_gs, 40, by positivity, by norm_num, fun hDRH d N hd hN E _ ↦ ?_⟩
  classical
  have hden_pos : (0 : ℝ) < ((primesInRange d N).card : ℝ) :=
    Nat.cast_pos.mpr (primesInRange_nonempty hd hN).card_pos
  set F : Finset ℕ := (primesInRange d N).filter fun p ↦ E (feketeShiftPoly d p)
  have hF_sub : F ⊆ primesInRange d N := Finset.filter_subset _ _
  by_cases hd4 : d < 4
  · have hLHS : (F.card : ℝ) / ((primesInRange d N).card : ℝ) ≤ 1 :=
      (div_le_one hden_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hF_sub))
    have hpow_ge : (1 / 3 : ℝ) ≤ (d : ℝ) ^ (-(9 / 10 : ℝ)) :=
      calc (1 / 3 : ℝ) = (3 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (3 : ℝ) ^ (-(9 / 10 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ (d : ℝ) ^ (-(9 / 10 : ℝ)) := Real.rpow_le_rpow_of_nonpos
            (by positivity) (by exact_mod_cast (by omega : d ≤ 3)) (by norm_num)
    linarith [mul_nonneg (by positivity : 0 ≤ 40 * C_gs)
      (ENNReal.toReal_nonneg : 0 ≤ (multMeasure
        {ω : SampleSpace | E (randShiftPoly multCoeff (d - 1) ω)}).toReal)]
  · push Not at hd4
    have hsplit : (F.card : ℝ) / ((primesInRange d N).card : ℝ) =
        ((F.filter fun p ↦ p ≤ ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊).card : ℝ) /
          ((primesInRange d N).card : ℝ) +
        ((F.filter fun p ↦ ¬ p ≤ ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊).card : ℝ) /
          ((primesInRange d N).card : ℝ) := by
      rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]
    have hlo_bd := card_filter_le_of_four_le hd4 hN F hF_sub
    have hhi_bd := card_filter_gt_le_of_four_le hd4 hN (hgs hDRH d N hd hN) E
    linarith

end ComparisonTheorem

/-! ### Benchmark Witness -/

section Witnesses

/-- Concrete benchmark witness at `d = 2, p = 3, N = 65`:
`2 ^ (2 * π(2)) * 2 ^ 4 = 64 < 65`, `3 ∈ primesInRange 2 65`,
and `feketeShiftPoly 2 3 = randShiftPoly multCoeff 1 (legendreSample 3) = 1 - X`. -/
theorem fekete_model_match_witness :
    2 ^ (2 * Nat.primeCounting 2) * 2 ^ 4 < 65 ∧
      3 ∈ primesInRange 2 65 ∧
      feketeShiftPoly 2 3 = randShiftPoly multCoeff 1 (legendreSample 3) ∧
      feketeShiftPoly 2 3 = 1 - Polynomial.X := by
  have hpi2 : Nat.primeCounting 2 = 1 := by decide
  have hpoly : feketeShiftPoly 2 3 = 1 - Polynomial.X := by
    ext k; rw [feketeShiftPoly_coeff]
    rcases k with _ | _ | k
    · simp [Polynomial.coeff_X]
    · have h23 : jacobiSym 2 3 = -1 := by rw [jacobiSym.at_two (by decide)]; decide
      simp [h23, Polynomial.coeff_one, Polynomial.coeff_X]
    · simp [Polynomial.coeff_one, Polynomial.coeff_X]
  exact ⟨by rw [hpi2]; norm_num, mem_primesInRange.mpr ⟨by decide, by decide, by decide⟩,
    feketeShiftPoly_eq_randShiftPoly (by decide) (by decide) (by decide), hpoly⟩

end Witnesses

end Papers.arxiv_2511_04240

end
