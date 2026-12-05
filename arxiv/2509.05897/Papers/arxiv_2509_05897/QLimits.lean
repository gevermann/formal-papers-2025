module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "$q$-analogues of
   $\pi$-formulas due to Ramanujan and Guillera", arXiv:2509.05897,
   https://arxiv.org/abs/2509.05897v1. Original paper copyright (c) 2025 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.ClassicalLimit
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2509_05897.Defs
public import Papers.arxiv_2509_05897.RamanujanCarlson
public import Papers.arxiv_2509_05897.GuilleraTheorems
public import Papers.arxiv_2509_05897.QGeneratorOne
public import Papers.arxiv_2509_05897.QGeneratorTwo

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Classical $q \to 1^-$ Limits of the $q$-Analogues (Sections 1.1, 1.2, 3, 4, and 5)

Formalization of the classical $q \to 1^-$ limits along `𝓝[<] (1 : ℝ)` for John M. Campbell's
paper *$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera* (`arXiv:2509.05897`), proved
under standard Lean axioms.

## Main declarations

* Section 1.1: `tendsto_qPochhammer_cpow_nhdsLT_one`,
  `tendsto_qPochhammer_zpow_base_pow_nhdsLT_one`,
  `tendsto_qPochhammer_neg_zpow_base_pow_nhdsLT_one`, `tendsto_qGamma_nhdsLT_one`,
  `tendsto_qGamma_sq_one_half_nhdsLT_one`, `tendsto_rhsRatioTwo_nhdsLT_one`,
  `tendsto_rhsRatioThree_nhdsLT_one`.
* Theorem 5: `qGenOneIntermediateLimitTerm`, `halfRamanujanTerm`,
  `qGenOneIntermediateLimitTerm_eq_halfRamanujanTerm`, `tendsto_qGenOneTerm_div_nhdsLT_one`,
  `tendsto_qGenOne_rhs_div_nhdsLT_one`.
* Theorem 1: `ramanujanNegQuartClassicalTerm`, `tendsto_ramanujanNegQuartTerm_div_nhdsLT_one`,
  `tendsto_ramanujanNegQuart_rhs_div_nhdsLT_one`.
* Theorem 2: `ramanujan64ClassicalTerm`, `tendsto_ramanujan64Term_mul_nhdsLT_one`,
  `tendsto_ramanujan64_rhs_mul_nhdsLT_one`.
* Theorem 3: `guilleraFirstClassicalTerm`, `tendsto_guilleraFirstTerm_mul_nhdsLT_one`,
  `tendsto_guilleraFirst_rhs_mul_nhdsLT_one`.
* Theorem 4: `guilleraSecondClassicalTerm`, `tendsto_guilleraSecondTerm_div_nhdsLT_one`,
  `tendsto_guilleraSecond_rhs_div_nhdsLT_one`.
* Theorem 6: `tendsto_qGenTwoTerm_div_nhdsLT_one`, `tendsto_qGenTwo_rhs_div_nhdsLT_one`.

## Source correspondence

* Section 1.1 (`\eqref{limitqPochhammer}`, `\eqref{limitqGammaGamma}`):
  `tendsto_qPochhammer_cpow_nhdsLT_one`, `tendsto_qPochhammer_zpow_base_pow_nhdsLT_one`,
  `tendsto_qPochhammer_neg_zpow_base_pow_nhdsLT_one`, `tendsto_qGamma_nhdsLT_one`.
* Section 1.2 (lines 217--238, `\eqref{halfRamanujan}`): `qGenOneIntermediateLimitTerm`,
  `halfRamanujanTerm`, `qGenOneIntermediateLimitTerm_eq_halfRamanujanTerm`,
  `tendsto_qGenOneTerm_div_nhdsLT_one`, `tendsto_qGenOne_rhs_div_nhdsLT_one`.
* Section 3 (lines 848--854, `\eqref{closedqGamma}`, `\eqref{Ramanujannegquart}`):
  `tendsto_qGamma_sq_one_half_nhdsLT_one`, `ramanujanNegQuartClassicalTerm`,
  `tendsto_ramanujanNegQuartTerm_div_nhdsLT_one`, `tendsto_ramanujanNegQuart_rhs_div_nhdsLT_one`.
* Section 3 (lines 899--906, `\eqref{Ramanujan1over64}`): `ramanujan64ClassicalTerm`,
  `tendsto_ramanujan64Term_mul_nhdsLT_one`, `tendsto_ramanujan64_rhs_mul_nhdsLT_one`.
* Section 4 (lines 989--994, `\eqref{Guillera16squared}`): `guilleraFirstClassicalTerm`,
  `tendsto_guilleraFirstTerm_mul_nhdsLT_one`, `tendsto_guilleraFirst_rhs_mul_nhdsLT_one`.
* Section 4 (lines 996--1012, `\eqref{firstGuillera}`): `guilleraSecondClassicalTerm`,
  `tendsto_guilleraSecondTerm_div_nhdsLT_one`, `tendsto_guilleraSecond_rhs_div_nhdsLT_one`.
* Section 5: `tendsto_qGenTwoTerm_div_nhdsLT_one`,
  `tendsto_qGenTwo_rhs_div_nhdsLT_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Polynomial
open scoped Topology

/-! ### Section 1.1: Fundamental $q \to 1^-$ Limits -/

section FundamentalQLimits

private lemma ofReal_ne_zero_Ioo {q : ℝ} (hq : q ∈ Set.Ioo 0 1) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq.1.ne'

private lemma one_sub_ofReal_ne_zero_Ioo {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    (1 : ℂ) - (q : ℂ) ≠ 0 :=
  sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq.2.ne).symm

private lemma tendsto_ofReal_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
  (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds

private lemma tendsto_pow_nhdsLT_one {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun q : ℝ ↦ q ^ d) (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa only [one_pow] using
      ((continuous_pow d).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  exact pow_lt_one₀ hq.1.le hq.2 (by omega)

private lemma tendsto_one_sub_zpow_div_one_sub_nhdsLT_one (m : ℤ) :
    Tendsto (fun q : ℝ ↦ (1 - (q : ℂ) ^ m) / (1 - (q : ℂ))) (𝓝[<] 1) (𝓝 (m : ℂ)) := by
  refine (QCalculus.tendsto_one_sub_cpow_div_one_sub_nhdsLT_one (m : ℂ)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q _; rw [Complex.cpow_intCast]

private lemma tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (k : ℕ) :
    Tendsto (fun q : ℝ ↦ (1 - (q : ℂ) ^ k) / (1 - (q : ℂ))) (𝓝[<] 1) (𝓝 (k : ℂ)) := by
  simpa using tendsto_one_sub_zpow_div_one_sub_nhdsLT_one (k : ℤ)

private lemma tendsto_one_sub_mul_div_one_sub_sq (a b : ℕ) :
    Tendsto (fun q : ℝ ↦ ((1 - (q : ℂ) ^ a) / (1 - (q : ℂ))) *
      ((1 - (q : ℂ) ^ b) / (1 - (q : ℂ)))) (𝓝[<] 1) (𝓝 ((a : ℂ) * (b : ℂ))) :=
  (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one a).mul
    (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one b)

private lemma tendsto_sub_natPow_div_one_sub_nhdsLT_one (k : ℕ) :
    Tendsto (fun q : ℝ ↦ ((q : ℂ) - (q : ℂ) ^ k) / (1 - (q : ℂ)))
      (𝓝[<] 1) (𝓝 ((k : ℂ) - 1)) := by
  refine ((tendsto_one_sub_natPow_div_one_sub_nhdsLT_one k).sub_const (1 : ℂ)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have h1q := one_sub_ofReal_ne_zero_Ioo hq
  field_simp [h1q]; ring

private lemma tendsto_nhdsLT_one_of_Ioo {f g : ℝ → ℂ} {L T : ℂ} (n : ℕ)
    (hf : Tendsto f (𝓝[<] 1) (𝓝 L)) (hL : L = T)
    (hfg : ∀ q ∈ Set.Ioo (0 : ℝ) 1, (1 - (q : ℂ)) ^ n ≠ 0 → f q = g q) :
    Tendsto g (𝓝[<] 1) (𝓝 T) := by
  rw [hL] at hf
  refine hf.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  exact hfg q hq (pow_ne_zero n (one_sub_ofReal_ne_zero_Ioo hq))

/-- Fundamental $q$-Pochhammer limit `\eqref{limitqPochhammer}` (Section 1.1):
$\lim_{q \to 1^-} (q^a; q)_n / (1 - q)^n = (a)_n$. -/
theorem tendsto_qPochhammer_cpow_nhdsLT_one (a : ℂ) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer ((q : ℂ) ^ a) (q : ℂ) n / (1 - (q : ℂ)) ^ n)
      (𝓝[<] 1) (𝓝 ((ascPochhammer ℂ n).eval a)) :=
  QCalculus.tendsto_qPochhammer_cpow_div_one_sub_pow_nhdsLT_one a n

/-- Base-power $q$-Pochhammer limit for $q \to 1^-$ with base $q^d$ ($1 \le d$) and integer
exponent $m \in \mathbb{Z}$:
$\lim_{q \to 1^-} (q^m; q^d)_n / (1 - q)^n = d^n (m / d)_n$. -/
theorem tendsto_qPochhammer_zpow_base_pow_nhdsLT_one (m : ℤ) (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer ((q : ℂ) ^ m) ((q : ℂ) ^ d) n / (1 - (q : ℂ)) ^ n)
      (𝓝[<] 1) (𝓝 ((d : ℂ) ^ n * (ascPochhammer ℂ n).eval ((m : ℂ) / (d : ℂ)))) := by
  have hscale :
      Tendsto (fun q : ℝ ↦ ((1 - (q : ℂ) ^ d) / (1 - (q : ℂ))) ^ n)
        (𝓝[<] 1) (𝓝 ((d : ℂ) ^ n)) :=
    (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one d).pow n
  have hbase :=
    (QCalculus.tendsto_qPochhammer_cpow_div_one_sub_pow_nhdsLT_one ((m : ℂ) / (d : ℂ)) n).comp
      (tendsto_pow_nhdsLT_one hd)
  refine (hscale.mul hbase).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  dsimp only [Function.comp_apply]
  have hqd_pos : 0 < q ^ d := pow_pos hq.1 d
  have hqd_lt : q ^ d < 1 := pow_lt_one₀ hq.1.le hq.2 (by omega)
  have hqc_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.1.ne'
  have hqd_ne : ((q ^ d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqd_pos.ne'
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow_eq : ((q ^ d : ℝ) : ℂ) ^ ((m : ℂ) / (d : ℂ)) = (q : ℂ) ^ m := by
    rw [Complex.cpow_def_of_ne_zero hqd_ne, ← Complex.ofReal_log hqd_pos.le, Real.log_pow,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_log hq.1.le,
      show (d : ℂ) * Complex.log (q : ℂ) * ((m : ℂ) / (d : ℂ)) =
        Complex.log (q : ℂ) * (m : ℂ) by field_simp [hd_ne],
      ← Complex.cpow_def_of_ne_zero hqc_ne, Complex.cpow_intCast]
  have h1q : (1 : ℂ) - (q : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq.2.ne).symm
  have h1qd : (1 : ℂ) - ((q ^ d : ℝ) : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hqd_lt.ne).symm
  rw [hcpow_eq, Complex.ofReal_pow]
  rw [Complex.ofReal_pow] at h1qd
  rw [div_pow, div_mul_div_comm, mul_comm ((1 - (q : ℂ) ^ d) ^ n),
    mul_div_mul_right _ _ (pow_ne_zero n h1qd)]

/-- Negative-sign $q$-Pochhammer limit for $q \to 1^-$:
$\lim_{q \to 1^-} (-q^m; q^d)_n = 2^n$ for all $m \in \mathbb{Z}$ and $d, n \in \mathbb{N}$. -/
theorem tendsto_qPochhammer_neg_zpow_base_pow_nhdsLT_one (m : ℤ) (d n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer (-((q : ℂ) ^ m)) ((q : ℂ) ^ d) n)
      (𝓝[<] 1) (𝓝 ((2 : ℂ) ^ n)) := by
  have hprod :
      Tendsto (fun q : ℝ ↦ ∏ k ∈ range n, (1 - (-((q : ℂ) ^ m)) * ((q : ℂ) ^ d) ^ k))
        (𝓝[<] 1) (𝓝 (∏ _k ∈ range n, (2 : ℂ))) := by
    refine tendsto_finsetProd (range n) fun k _ ↦ ?_
    have hm : Tendsto (fun q : ℝ ↦ (q : ℂ) ^ m) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
      simpa only [one_zpow] using tendsto_ofReal_nhdsLT_one.zpow₀ m (Or.inl one_ne_zero)
    have hd : Tendsto (fun q : ℝ ↦ ((q : ℂ) ^ d) ^ k) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
      simpa only [one_pow] using (tendsto_ofReal_nhdsLT_one.pow d).pow k
    have hfac := (tendsto_const_nhds (x := (1 : ℂ))).sub (hm.neg.mul hd)
    simpa only [neg_mul, one_mul, sub_neg_eq_add, one_add_one_eq_two] using hfac
  simp only [prod_const, card_range] at hprod
  exact hprod.congr fun q ↦ (TauCeti.qPochhammer_def _ _ n).symm

/-- Classical $q$-Gamma limit `\eqref{limitqGammaGamma}` (Section 1.1):
$\lim_{q \to 1^-} \Gamma_q(z) = \Gamma(z)$ for $\mathrm{Re}(z) > 0$. -/
theorem tendsto_qGamma_nhdsLT_one {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun q : ℝ ↦ QCalculus.qGamma q z) (𝓝[<] 1) (𝓝 (Complex.Gamma z)) :=
  QCalculus.tendsto_qGamma hz

private lemma complex_gamma_one_half_eq_sqrt_pi :
    Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
  have h := Complex.Gamma_mul_Gamma_add_half (1 / 2)
  have h1 : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
  have h2 : (2 : ℂ) * (1 / 2) = 1 := by norm_num
  rw [h1, h2, sub_self, Complex.Gamma_one, Complex.cpow_zero, mul_one, one_mul, one_mul] at h
  exact h

/-- Closed-form $q$-Gamma limit `\eqref{closedqGamma}` (Section 3, line 853):
$\lim_{q \to 1^-} \Gamma_{q^2}(1/2) = \sqrt{\pi}$. -/
theorem tendsto_qGamma_sq_one_half_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ QCalculus.qGamma (q ^ 2) (1 / 2))
      (𝓝[<] 1) (𝓝 (Real.sqrt Real.pi : ℂ)) := by
  have hlim := (QCalculus.tendsto_qGamma (by norm_num : 0 < ((1 / 2 : ℂ)).re)).comp
    (tendsto_pow_nhdsLT_one (d := 2) (by norm_num))
  simpa only [Function.comp_def, complex_gamma_one_half_eq_sqrt_pi] using hlim

/-- Classical $q \to 1^-$ limit of the two-parameter half-order $q$-Pochhammer ratio:
$\lim_{q \to 1^-} \mathrm{rhsRatioTwo}(q) = \frac{1}{\pi}$. -/
theorem tendsto_rhsRatioTwo_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ rhsRatioTwo (q : ℂ)) (𝓝[<] 1) (𝓝 ((1 / Real.pi : ℝ) : ℂ)) := by
  have hne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlim := (tendsto_qGamma_sq_one_half_nhdsLT_one.inv₀ hne).pow 2
  have hval : ((Real.sqrt Real.pi : ℂ)⁻¹) ^ 2 = ((1 / Real.pi : ℝ) : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    push_cast; rw [one_div]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  exact (rhsRatioTwo_ofReal_eq_inv_qGamma_sq hq.1 hq.2).symm

/-- Classical $q \to 1^-$ limit of the three-parameter half-order $q$-Pochhammer ratio:
$\lim_{q \to 1^-} \mathrm{rhsRatioThree}(q) = \frac{2}{\pi^2}$. -/
theorem tendsto_rhsRatioThree_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ rhsRatioThree (q : ℂ)) (𝓝[<] 1) (𝓝 ((2 / Real.pi ^ 2 : ℝ) : ℂ)) := by
  have hne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlim := ((tendsto_const_nhds (x := (1 : ℂ))).add tendsto_ofReal_nhdsLT_one).mul
    ((tendsto_qGamma_sq_one_half_nhdsLT_one.inv₀ hne).pow 4)
  have hval : ((1 : ℂ) + 1) * ((Real.sqrt Real.pi : ℂ)⁻¹) ^ 4 = ((2 / Real.pi ^ 2 : ℝ) : ℂ) := by
    have hsq : ((Real.sqrt Real.pi : ℂ)⁻¹) ^ 4 = (((Real.sqrt Real.pi : ℂ)⁻¹) ^ 2) ^ 2 := by ring
    rw [hsq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    push_cast; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  exact (rhsRatioThree_ofReal_eq_qGamma hq.1 hq.2).symm

end FundamentalQLimits

/-! ### Pochhammer Reduction Helpers -/

section PochhammerHelpers

private lemma ascPochhammer_eval_complex_ofReal (n : ℕ) (x : ℝ) :
    (ascPochhammer ℂ n).eval (x : ℂ) = (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring

private lemma tendsto_qPochhammer_zpow_real (m : ℤ) (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer ((q : ℂ) ^ m) ((q : ℂ) ^ d) n / (1 - (q : ℂ)) ^ n)
      (𝓝[<] 1) (𝓝 (((d : ℝ) ^ n * (ascPochhammer ℝ n).eval ((m : ℝ) / (d : ℝ)) : ℝ) : ℂ)) := by
  have h := tendsto_qPochhammer_zpow_base_pow_nhdsLT_one m d hd n
  have hval :
      (d : ℂ) ^ n * (ascPochhammer ℂ n).eval ((m : ℂ) / (d : ℂ)) =
        (((d : ℝ) ^ n * (ascPochhammer ℝ n).eval ((m : ℝ) / (d : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ascPochhammer_eval_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rwa [hval] at h

private lemma tendsto_qPochhammer_sq_zpow (m : ℤ) (x : ℝ) (hx : (m : ℝ) / 2 = x) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer ((q : ℂ) ^ m) ((q : ℂ) ^ 2) n / (1 - (q : ℂ)) ^ n)
      (𝓝[<] 1) (𝓝 (((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval x : ℝ) : ℂ)) := by
  simpa only [Nat.cast_ofNat, hx] using tendsto_qPochhammer_zpow_real m 2 (by norm_num) n

private lemma tendsto_qPochhammer_sq_nat (k : ℕ) (x : ℝ) (hx : (k : ℝ) / 2 = x) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer ((q : ℂ) ^ k) ((q : ℂ) ^ 2) n / (1 - (q : ℂ)) ^ n)
      (𝓝[<] 1) (𝓝 (((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval x : ℝ) : ℂ)) := by
  simpa only [zpow_natCast] using tendsto_qPochhammer_sq_zpow (k : ℤ) x (by simpa) n

private lemma tendsto_qPochhammer_fourth_nat (k : ℕ) (x : ℝ) (hx : (k : ℝ) / 4 = x) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer ((q : ℂ) ^ k) ((q : ℂ) ^ 4) n / (1 - (q : ℂ)) ^ n)
      (𝓝[<] 1) (𝓝 (((4 : ℝ) ^ n * (ascPochhammer ℝ n).eval x : ℝ) : ℂ)) := by
  simpa only [zpow_natCast, Int.cast_natCast, Nat.cast_ofNat, hx] using
    tendsto_qPochhammer_zpow_real (k : ℤ) 4 (by norm_num) n

private lemma tendsto_qPochhammer_inv_real (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer ((q : ℂ)⁻¹) ((q : ℂ) ^ d) n / (1 - (q : ℂ)) ^ n)
      (𝓝[<] 1) (𝓝 (((d : ℝ) ^ n * (ascPochhammer ℝ n).eval (-1 / (d : ℝ)) : ℝ) : ℂ)) := by
  simpa only [zpow_neg_one, Int.cast_neg, Int.cast_one] using
    tendsto_qPochhammer_zpow_real (-1) d hd n

private lemma tendsto_qPochhammer_neg_sq (k n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer (-((q : ℂ) ^ k)) ((q : ℂ) ^ 2) n)
      (𝓝[<] 1) (𝓝 (((2 : ℝ) ^ n : ℝ) : ℂ)) := by
  have h := tendsto_qPochhammer_neg_zpow_base_pow_nhdsLT_one (k : ℤ) 2 n
  have hval : (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
  simpa only [zpow_natCast, hval] using h

private lemma tendsto_qPochhammer_neg_one (d n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer (-1 : ℂ) ((q : ℂ) ^ d) n)
      (𝓝[<] 1) (𝓝 ((2 : ℂ) ^ n)) := by
  simpa only [zpow_zero] using tendsto_qPochhammer_neg_zpow_base_pow_nhdsLT_one 0 d n

private lemma tendsto_qPochhammer_sq_1 (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) n / (1 - (q : ℂ)) ^ n)
      (𝓝[<] 1) (𝓝 (((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2) : ℝ) : ℂ)) := by
  simpa only [pow_one] using tendsto_qPochhammer_sq_nat 1 (1 / 2) (by norm_num) n

private lemma tendsto_qPochhammer_sq_2 (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) n / (1 - (q : ℂ)) ^ n)
      (𝓝[<] 1) (𝓝 (((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval 1 : ℝ) : ℂ)) :=
  tendsto_qPochhammer_sq_nat 2 1 (by norm_num) n

private lemma tendsto_qPochhammer_sq_inv (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer (q : ℂ)⁻¹ ((q : ℂ) ^ 2) n / (1 - (q : ℂ)) ^ n)
      (𝓝[<] 1) (𝓝 (((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (-1 / 2) : ℝ) : ℂ)) := by
  simpa only [Nat.cast_ofNat] using tendsto_qPochhammer_inv_real 2 (by norm_num) n

private lemma tendsto_qPochhammer_fourth_1 (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 4) n / (1 - (q : ℂ)) ^ n)
      (𝓝[<] 1) (𝓝 (((4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 4) : ℝ) : ℂ)) := by
  simpa only [pow_one] using tendsto_qPochhammer_fourth_nat 1 (1 / 4) (by norm_num) n

private lemma tendsto_qPochhammer_fourth_3 (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer ((q : ℂ) ^ 3) ((q : ℂ) ^ 4) n / (1 - (q : ℂ)) ^ n)
      (𝓝[<] 1) (𝓝 (((4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (3 / 4) : ℝ) : ℂ)) :=
  tendsto_qPochhammer_fourth_nat 3 (3 / 4) (by norm_num) n

private lemma tendsto_qPochhammer_fourth_inv (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer (q : ℂ)⁻¹ ((q : ℂ) ^ 4) n / (1 - (q : ℂ)) ^ n)
      (𝓝[<] 1) (𝓝 (((4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (-1 / 4) : ℝ) : ℂ)) := by
  simpa only [Nat.cast_ofNat] using tendsto_qPochhammer_inv_real 4 (by norm_num) n

private lemma two_pow_ne_zero (n : ℕ) : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero

private lemma four_pow_ne_zero (n : ℕ) : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)

private lemma four_pow_eq_two_pow_sq (n : ℕ) : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma ascPochhammer_eval_pos_ne_zero (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (ascPochhammer ℝ n).eval x ≠ 0 :=
  (ascPochhammer_pos n x hx).ne'

private lemma eval_half_ne (n : ℕ) : (ascPochhammer ℝ n).eval (1 / 2) ≠ 0 :=
  ascPochhammer_eval_pos_ne_zero n (by norm_num)

private lemma eval_one_ne (n : ℕ) : (ascPochhammer ℝ n).eval 1 ≠ 0 :=
  ascPochhammer_eval_pos_ne_zero n one_pos

private lemma eval_two_ne (n : ℕ) : (ascPochhammer ℝ n).eval 2 ≠ 0 :=
  ascPochhammer_eval_pos_ne_zero n (by norm_num)

private lemma eval_three_halves_ne (n : ℕ) : (ascPochhammer ℝ n).eval (3 / 2) ≠ 0 :=
  ascPochhammer_eval_pos_ne_zero n (by norm_num)

private lemma two_mul_nat_sub_one_ne_zero (n : ℕ) : 2 * (n : ℝ) - 1 ≠ 0 := by
  intro h
  have hcast : ((2 * n : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
  have hnat : 2 * n = 1 := Nat.cast_injective hcast
  omega

private lemma ascPochhammer_eval_one_half_sub_nat (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 - (n : ℝ)) =
      (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2) := by
  have h := ascPochhammer_eval_neg_eq_descPochhammer ℝ ((n : ℝ) - 1 / 2) n
  rw [show -((n : ℝ) - 1 / 2) = 1 / 2 - (n : ℝ) by ring, descPochhammer_eval_eq_ascPochhammer,
    show (n : ℝ) - 1 / 2 - (n : ℝ) + 1 = 1 / 2 by ring] at h
  exact h

private lemma ascPochhammer_eval_three_halves_sub_two_mul (n : ℕ) :
    (ascPochhammer ℝ n).eval (3 / 2 - 2 * (n : ℝ)) =
      (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval ((n : ℝ) - 1 / 2) := by
  have h := ascPochhammer_eval_neg_eq_descPochhammer ℝ (2 * (n : ℝ) - 3 / 2) n
  rw [show -(2 * (n : ℝ) - 3 / 2) = 3 / 2 - 2 * (n : ℝ) by ring,
    descPochhammer_eval_eq_ascPochhammer,
    show 2 * (n : ℝ) - 3 / 2 - (n : ℝ) + 1 = (n : ℝ) - 1 / 2 by ring] at h
  exact h

private lemma ascPochhammer_eval_nat_sub_half_ne_zero (n : ℕ) :
    (ascPochhammer ℝ n).eval ((n : ℝ) - 1 / 2) ≠ 0 := by
  cases n with
  | zero => simp
  | succ m => exact ascPochhammer_eval_pos_ne_zero (m + 1) (by push_cast; linarith)

private lemma ascPochhammer_eval_three_halves_sub_two_mul_ne_zero (n : ℕ) :
    (ascPochhammer ℝ n).eval (3 / 2 - 2 * (n : ℝ)) ≠ 0 := by
  rw [ascPochhammer_eval_three_halves_sub_two_mul]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) (ascPochhammer_eval_nat_sub_half_ne_zero n)

private lemma two_mul_sub_one_mul_ascPochhammer_neg_one_half (n : ℕ) :
    (2 * (n : ℝ) - 1) * (ascPochhammer ℝ n).eval (-1 / 2) = -(ascPochhammer ℝ n).eval (1 / 2) := by
  have h := ascPochhammer_eval_succ n (-1 / 2 : ℝ)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  linarith

private lemma ascPochhammer_eval_one_add_nat (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 + (n : ℝ)) = (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2) := by
  have h2n : (ascPochhammer ℝ (2 * n)).eval 1 =
      (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval 1 * (ascPochhammer ℝ n).eval (1 / 2) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval m (1 : ℝ),
        ascPochhammer_succ_eval m (1 / 2 : ℝ)]
      push_cast; ring
  have hmul : (ascPochhammer ℝ n).eval 1 * (ascPochhammer ℝ n).eval (1 + (n : ℝ)) =
      (ascPochhammer ℝ (2 * n)).eval 1 := by
    have hp := congrArg (Polynomial.eval (1 : ℝ)) (ascPochhammer_mul ℝ n n)
    simpa [show n + n = 2 * n by ring] using hp
  rw [h2n] at hmul
  exact mul_left_cancel₀ (ascPochhammer_eval_pos_ne_zero n one_pos) (by linear_combination hmul)

private lemma ascPochhammer_eval_two_mul_nat_add_two (n : ℕ) :
    (ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ n).eval (2 + (n : ℝ)) =
      (2 * (n : ℝ) + 1) * (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval 1 *
        (ascPochhammer ℝ n).eval (1 / 2) := by
  have h2 : (ascPochhammer ℝ n).eval 2 = ((n : ℝ) + 1) * (ascPochhammer ℝ n).eval 1 := by
    have h := ascPochhammer_eval_succ n (1 : ℝ)
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h; linarith
  have h2n : ((n : ℝ) + 1) * (ascPochhammer ℝ n).eval (2 + (n : ℝ)) =
      (2 * (n : ℝ) + 1) * (ascPochhammer ℝ n).eval (1 + (n : ℝ)) := by
    have h := ascPochhammer_eval_succ n (1 + (n : ℝ))
    rw [show 1 + (n : ℝ) + 1 = 2 + (n : ℝ) by ring,
      show 1 + (n : ℝ) + (n : ℝ) = 2 * (n : ℝ) + 1 by ring] at h; linarith
  calc
    (ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ n).eval (2 + (n : ℝ))
        = (ascPochhammer ℝ n).eval 1 *
            (((n : ℝ) + 1) * (ascPochhammer ℝ n).eval (2 + (n : ℝ))) := by rw [h2]; ring
    _ = (ascPochhammer ℝ n).eval 1 *
          ((2 * (n : ℝ) + 1) * (ascPochhammer ℝ n).eval (1 + (n : ℝ))) := by rw [h2n]
    _ = _ := by rw [ascPochhammer_eval_one_add_nat]; ring

private lemma neg_quarter_mul_pos_quarter_ascPochhammer (n : ℕ) :
    -(2 * (n : ℝ) - 1) * (4 : ℝ) ^ n *
        ((ascPochhammer ℝ n).eval (-1 / 4) * (ascPochhammer ℝ n).eval (1 / 4)) =
      (ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval ((n : ℝ) - 1 / 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hshift : ((m : ℝ) - 1 / 2) *
        (ascPochhammer ℝ (m + 1)).eval (((m + 1 : ℕ) : ℝ) - 1 / 2) =
        (ascPochhammer ℝ m).eval ((m : ℝ) - 1 / 2) *
          (2 * (m : ℝ) - 1 / 2) * (2 * (m : ℝ) + 1 / 2) := by
      have h1 := ascPochhammer_eval_succ m ((m : ℝ) - 1 / 2)
      rw [show ((m : ℝ) - 1 / 2) + 1 = ((m + 1 : ℕ) : ℝ) - 1 / 2 by push_cast; ring,
        show ((m : ℝ) - 1 / 2) + (m : ℝ) = 2 * (m : ℝ) - 1 / 2 by ring] at h1
      rw [ascPochhammer_succ_eval,
        show (((m + 1 : ℕ) : ℝ) - 1 / 2) + (m : ℝ) = 2 * (m : ℝ) + 1 / 2 by push_cast; ring]
      linear_combination (2 * (m : ℝ) + 1 / 2) * h1
    have hmul : (2 * (m : ℝ) - 1) * (-(2 * ((m + 1 : ℕ) : ℝ) - 1) * (4 : ℝ) ^ (m + 1) *
        ((ascPochhammer ℝ (m + 1)).eval (-1 / 4) * (ascPochhammer ℝ (m + 1)).eval (1 / 4))) =
        (2 * (m : ℝ) - 1) * ((ascPochhammer ℝ (m + 1)).eval (1 / 2) *
          (ascPochhammer ℝ (m + 1)).eval (((m + 1 : ℕ) : ℝ) - 1 / 2)) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval m (1 / 2 : ℝ),
        pow_succ]
      push_cast
      calc
        _ = (2 * (m : ℝ) + 1) * (-(2 * (m : ℝ) - 1) * (4 : ℝ) ^ m *
              ((ascPochhammer ℝ m).eval (-1 / 4) * (ascPochhammer ℝ m).eval (1 / 4))) *
              (4 * (-1 / 4 + (m : ℝ)) * (1 / 4 + (m : ℝ))) := by ring
        _ = (2 * (m : ℝ) + 1) * ((ascPochhammer ℝ m).eval (1 / 2) *
              (ascPochhammer ℝ m).eval ((m : ℝ) - 1 / 2)) *
              ((2 * (m : ℝ) - 1 / 2) * (2 * (m : ℝ) + 1 / 2)) := by rw [ih]; ring
        _ = 2 * (1 / 2 + (m : ℝ)) * (ascPochhammer ℝ m).eval (1 / 2) *
              (((m : ℝ) - 1 / 2) *
                (ascPochhammer ℝ (m + 1)).eval (((m + 1 : ℕ) : ℝ) - 1 / 2)) := by rw [hshift]; ring
        _ = _ := by push_cast; ring
    exact mul_left_cancel₀ (two_mul_nat_sub_one_ne_zero m) hmul

private lemma neg_quarter_mul_pos_quarter_eq (n : ℕ) :
    (ascPochhammer ℝ n).eval (-1 / 4) * (ascPochhammer ℝ n).eval (1 / 4) =
      -((ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval ((n : ℝ) - 1 / 2)) /
        ((2 * (n : ℝ) - 1) * ((2 : ℝ) ^ n) ^ 2) := by
  rw [← four_pow_eq_two_pow_sq]
  apply eq_div_of_mul_eq (mul_ne_zero (two_mul_nat_sub_one_ne_zero n) (four_pow_ne_zero n))
  linear_combination -neg_quarter_mul_pos_quarter_ascPochhammer n

end PochhammerHelpers

/-! ### Section 1.2 / Theorem 5: $q \to 1^-$ Limit -/

section Theorem5QLimit

/-- Intermediate classical hypergeometric summand obtained by taking the termwise $q \to 1^-$ limit
of `qGenOneTerm n q / (1 - q) ^ 2` (Section 1.2, lines 221--224). -/
noncomputable def qGenOneIntermediateLimitTerm (n : ℕ) : ℝ :=
  (-1 / 2 : ℝ) * (-1 : ℝ) ^ n * (2 * (n : ℝ) - 1) * (6 * (n : ℝ) + 1) *
    (((ascPochhammer ℝ n).eval (-1 / 2) * (ascPochhammer ℝ n).eval (1 / 2) ^ 4) /
      ((ascPochhammer ℝ n).eval 1 ^ 3 * (ascPochhammer ℝ n).eval (1 / 2 - (n : ℝ)) *
        (ascPochhammer ℝ n).eval (1 + (n : ℝ))))

/-- Definitional expansion of `qGenOneIntermediateLimitTerm`. -/
theorem qGenOneIntermediateLimitTerm_def (n : ℕ) :
    qGenOneIntermediateLimitTerm n =
      (-1 / 2 : ℝ) * (-1 : ℝ) ^ n * (2 * (n : ℝ) - 1) * (6 * (n : ℝ) + 1) *
        (((ascPochhammer ℝ n).eval (-1 / 2) * (ascPochhammer ℝ n).eval (1 / 2) ^ 4) /
          ((ascPochhammer ℝ n).eval 1 ^ 3 * (ascPochhammer ℝ n).eval (1 / 2 - (n : ℝ)) *
            (ascPochhammer ℝ n).eval (1 + (n : ℝ)))) := by
  rfl

/-- Classical Ramanujan summand in `\eqref{halfRamanujan}` (Section 1.2, lines 227--230). -/
noncomputable def halfRamanujanTerm (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n *
    ((ascPochhammer ℝ n).eval (1 / 2) ^ 3 / (ascPochhammer ℝ n).eval 1 ^ 3) *
    (6 * (n : ℝ) + 1)

/-- Definitional expansion of `halfRamanujanTerm`. -/
theorem halfRamanujanTerm_def (n : ℕ) :
    halfRamanujanTerm n =
      (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n *
        ((ascPochhammer ℝ n).eval (1 / 2) ^ 3 / (ascPochhammer ℝ n).eval 1 ^ 3) *
        (6 * (n : ℝ) + 1) := by
  rfl

/-- Simplification of the intermediate limit summand in Section 1.2 to `\eqref{halfRamanujan}`. -/
theorem qGenOneIntermediateLimitTerm_eq_halfRamanujanTerm (n : ℕ) :
    qGenOneIntermediateLimitTerm n = halfRamanujanTerm n := by
  rw [qGenOneIntermediateLimitTerm_def, halfRamanujanTerm_def,
    ascPochhammer_eval_one_half_sub_nat, ascPochhammer_eval_one_add_nat]
  have hneg := two_mul_sub_one_mul_ascPochhammer_neg_one_half n
  have h12 := eval_half_ne n
  have h1 := eval_one_ne n
  have h2m1 := two_mul_nat_sub_one_ne_zero n
  have hsign : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h4 := four_pow_ne_zero n
  generalize (ascPochhammer ℝ n).eval (1 / 2) = e12,
    (ascPochhammer ℝ n).eval (-1 / 2) = em12,
    (ascPochhammer ℝ n).eval 1 = e1 at hneg h12 h1 ⊢
  have he : em12 = -e12 / (2 * (n : ℝ) - 1) := eq_div_of_mul_eq h2m1 (by linear_combination hneg)
  rw [he, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow]
  field_simp [h12, h1, hsign, h4, h2m1]

/-- Termwise $q \to 1^-$ limit for Section 1.2 / Theorem 5:
$\lim_{q \to 1^-} \frac{\mathrm{qGenOneTerm}(n, q)}{(1 - q)^2} = \mathrm{halfRamanujanTerm}(n)$. -/
theorem tendsto_qGenOneTerm_div_nhdsLT_one (n : ℕ) :
    Tendsto (fun q : ℝ ↦ qGenOneTerm n (q : ℂ) / (1 - (q : ℂ)) ^ 2)
      (𝓝[<] 1) (𝓝 ((halfRamanujanTerm n : ℂ))) := by
  let L₁ : ℝ := 2 * (n : ℝ) - 1
  let L₂ : ℝ := -(6 * (n : ℝ) + 1)
  let P₁ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (-1 / 2)
  let P₂ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2)
  let P₃ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval 1
  let P₄ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2 - (n : ℝ))
  let P₅ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 + (n : ℝ))
  have hqpow : Tendsto (fun q : ℝ ↦ (-1 : ℂ) ^ n * (q : ℂ) ^ (n ^ 2))
      (𝓝[<] 1) (𝓝 ((-1 : ℂ) ^ n)) := by
    simpa only [one_pow, mul_one] using
      (tendsto_const_nhds (x := ((-1 : ℂ) ^ n))).mul (tendsto_ofReal_nhdsLT_one.pow (n ^ 2))
  have hf1 : Tendsto (fun q : ℝ ↦ (1 - (q : ℂ) ^ (-1 + 2 * (n : ℤ))) / (1 - (q : ℂ)))
      (𝓝[<] 1) (𝓝 (L₁ : ℂ)) := by
    have h := tendsto_one_sub_zpow_div_one_sub_nhdsLT_one (-1 + 2 * (n : ℤ))
    rwa [show ((-1 + 2 * (n : ℤ) : ℤ) : ℂ) = (L₁ : ℂ) by dsimp only [L₁]; push_cast; ring] at h
  have hf2 : Tendsto (fun q : ℝ ↦
      (2 * (q : ℂ) ^ (1 + 4 * n) - (q : ℂ) ^ (1 + 2 * n) - 1) / (1 - (q : ℂ)))
      (𝓝[<] 1) (𝓝 (L₂ : ℂ)) := by
    have hlin := (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (1 + 2 * n)).sub
      ((tendsto_const_nhds (x := (2 : ℂ))).mul
        (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (1 + 4 * n)))
    rw [show ((1 + 2 * n : ℕ) : ℂ) - 2 * ((1 + 4 * n : ℕ) : ℂ) = (L₂ : ℂ) by
      dsimp only [L₂]; push_cast; ring] at hlin
    exact hlin.congr fun q ↦ by ring
  have hf3 : Tendsto (fun q : ℝ ↦ 1 + (q : ℂ) ^ (1 + 2 * n)) (𝓝[<] 1) (𝓝 (2 : ℂ)) := by
    simpa only [one_pow, one_add_one_eq_two] using
      (tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_ofReal_nhdsLT_one.pow (1 + 2 * n))
  have hp4 := tendsto_qPochhammer_sq_zpow (1 - 2 * (n : ℤ)) (1 / 2 - (n : ℝ))
    (by push_cast; ring) n
  have hp5 := tendsto_qPochhammer_sq_nat (2 + 2 * n) (1 + (n : ℝ)) (by push_cast; ring) n
  have h_b : (ascPochhammer ℝ n).eval (1 / 2 - (n : ℝ)) ≠ 0 := by
    rw [ascPochhammer_eval_one_half_sub_nat]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) (eval_half_ne n)
  have h_c : (ascPochhammer ℝ n).eval (1 + (n : ℝ)) ≠ 0 := by
    rw [ascPochhammer_eval_one_add_nat]
    exact mul_ne_zero (four_pow_ne_zero n) (eval_half_ne n)
  have hden_ne : (P₃ : ℂ) ^ 3 * (P₄ : ℂ) * (P₅ : ℂ) ≠ 0 := by
    simp only [P₃, P₄, P₅, ne_eq, mul_eq_zero, pow_eq_zero_iff', Complex.ofReal_eq_zero,
      eval_one_ne, h_b, h_c]
    norm_num
  have hrat := (hqpow.mul ((hf1.mul hf2).div hf3 two_ne_zero)).mul
    (((tendsto_qPochhammer_sq_inv n).mul ((tendsto_qPochhammer_sq_1 n).pow 4)).div
      ((((tendsto_qPochhammer_sq_2 n).pow 3).mul hp4).mul hp5) hden_ne)
  have hlim_real : (-1 : ℝ) ^ n * (L₁ * L₂ / 2) * (P₁ * P₂ ^ 4 / (P₃ ^ 3 * P₄ * P₅)) =
      halfRamanujanTerm n := by
    rw [← qGenOneIntermediateLimitTerm_eq_halfRamanujanTerm n, qGenOneIntermediateLimitTerm_def]
    dsimp only [L₁, L₂, P₁, P₂, P₃, P₄, P₅]
    field_simp [two_pow_ne_zero n, eval_one_ne n, h_b, h_c]
  refine tendsto_nhdsLT_one_of_Ioo n hrat (by
    rw [← hlim_real]; dsimp only [L₁, L₂, P₁, P₂, P₃, P₄, P₅]; push_cast; rfl) fun q _ h1q_n ↦ ?_
  dsimp only [Pi.mul_apply, Pi.div_apply]
  rw [qGenOneTerm_def]
  have hfac1 :
      (1 - (q : ℂ) ^ (-1 + 2 * (n : ℤ))) / (1 - (q : ℂ)) *
        ((2 * (q : ℂ) ^ (1 + 4 * n) - (q : ℂ) ^ (1 + 2 * n) - 1) / (1 - (q : ℂ))) /
        (1 + (q : ℂ) ^ (1 + 2 * n)) =
      ((1 - (q : ℂ) ^ (-1 + 2 * (n : ℤ))) *
          (2 * (q : ℂ) ^ (1 + 4 * n) - (q : ℂ) ^ (1 + 2 * n) - 1) /
        (1 + (q : ℂ) ^ (1 + 2 * n))) / (1 - (q : ℂ)) ^ 2 := by
    rw [div_mul_div_comm, ← sq, div_right_comm]
  generalize TauCeti.qPochhammer (q : ℂ)⁻¹ ((q : ℂ) ^ 2) n = q1,
    TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) n = q2,
    TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) n = q3,
    TauCeti.qPochhammer ((q : ℂ) ^ (1 - 2 * (n : ℤ))) ((q : ℂ) ^ 2) n = q4,
    TauCeti.qPochhammer ((q : ℂ) ^ (2 + 2 * n)) ((q : ℂ) ^ 2) n = q5
  set U := (1 - (q : ℂ)) ^ n
  have hfac2 : (q1 / U * (q2 / U) ^ 4) / ((q3 / U) ^ 3 * (q4 / U) * (q5 / U)) =
      q1 * q2 ^ 4 / (q3 ^ 3 * q4 * q5) := by
    have hnum : q1 / U * (q2 / U) ^ 4 = (q1 * q2 ^ 4) / U ^ 5 := by
      rw [div_pow, div_mul_div_comm, show U * U ^ 4 = U ^ 5 by ring]
    have hden : (q3 / U) ^ 3 * (q4 / U) * (q5 / U) = (q3 ^ 3 * q4 * q5) / U ^ 5 := by
      rw [div_pow]; ring
    rw [hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero 5 h1q_n)]
  rw [hfac1, hfac2]; ring

/-- Right-hand side $q \to 1^-$ limit for Section 1.2 / Theorem 5:
$\lim_{q \to 1^-} \frac{((1 - q)^2 (1 + q) / q)\,\mathrm{rhsRatioTwo}(q)}{(1 - q)^2} =
\frac{2}{\pi}$. -/
theorem tendsto_qGenOne_rhs_div_nhdsLT_one :
    Tendsto
      (fun q : ℝ ↦
        (((1 - (q : ℂ)) ^ 2 * (1 + (q : ℂ)) / (q : ℂ)) * rhsRatioTwo (q : ℂ)) /
          (1 - (q : ℂ)) ^ 2)
      (𝓝[<] 1) (𝓝 (((2 / Real.pi : ℝ) : ℂ))) := by
  have hfrac : Tendsto (fun q : ℝ ↦ (1 + (q : ℂ)) / (q : ℂ)) (𝓝[<] 1) (𝓝 (2 : ℂ)) := by
    simpa only [Pi.div_def, one_add_one_eq_two, div_one] using
      ((tendsto_const_nhds (x := (1 : ℂ))).add tendsto_ofReal_nhdsLT_one).div
        tendsto_ofReal_nhdsLT_one one_ne_zero
  have hlim := hfrac.mul tendsto_rhsRatioTwo_nhdsLT_one
  rw [show (2 : ℂ) * ((1 / Real.pi : ℝ) : ℂ) = ((2 / Real.pi : ℝ) : ℂ) by push_cast; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have hqc := ofReal_ne_zero_Ioo hq
  have h1q := one_sub_ofReal_ne_zero_Ioo hq
  field_simp [hqc, h1q]

end Theorem5QLimit

/-! ### Section 3 / Theorem 1: $q \to 1^-$ Limit -/

section Theorem1QLimit

/-- Classical Ramanujan summand in `\eqref{Ramanujannegquart}` (Section 3, line 330). -/
noncomputable def ramanujanNegQuartClassicalTerm (n : ℕ) : ℝ :=
  (-1 / 4 : ℝ) ^ n *
    (((ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (1 / 2) *
        (ascPochhammer ℝ n).eval (3 / 4)) /
      (ascPochhammer ℝ n).eval 1 ^ 3) *
    (20 * (n : ℝ) + 3)

/-- Definitional expansion of `ramanujanNegQuartClassicalTerm`. -/
theorem ramanujanNegQuartClassicalTerm_def (n : ℕ) :
    ramanujanNegQuartClassicalTerm n =
      (-1 / 4 : ℝ) ^ n *
        (((ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (1 / 2) *
            (ascPochhammer ℝ n).eval (3 / 4)) /
          (ascPochhammer ℝ n).eval 1 ^ 3) *
        (20 * (n : ℝ) + 3) := by
  rfl

/-- Termwise $q \to 1^-$ limit for Theorem 1 (`\label{qnegquarttheorem}`, lines 848--850):
$\lim_{q \to 1^-} \frac{\mathrm{ramanujanNegQuartTerm}(n, q)}{q - 1} =
\mathrm{ramanujanNegQuartClassicalTerm}(n)$. -/
theorem tendsto_ramanujanNegQuartTerm_div_nhdsLT_one (n : ℕ) :
    Tendsto (fun q : ℝ ↦ ramanujanNegQuartTerm n (q : ℂ) / ((q : ℂ) - 1))
      (𝓝[<] 1) (𝓝 ((ramanujanNegQuartClassicalTerm n : ℂ))) := by
  let P₁ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2)
  let P₂ : ℝ := (2 : ℝ) ^ n
  let P₃ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval 1
  let P₅ : ℝ := (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 4)
  let P₆ : ℝ := (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (3 / 4)
  let Lpoly : ℝ := 20 * (n : ℝ) + 3
  have hpre : Tendsto (fun q : ℝ ↦ (-1 : ℂ) ^ n * (q : ℂ) ^ (3 * ((n : ℤ) - 1) * ((n : ℤ) + 1)))
      (𝓝[<] 1) (𝓝 ((-1 : ℂ) ^ n)) := by
    simpa only [one_zpow, mul_one] using (tendsto_const_nhds (x := ((-1 : ℂ) ^ n))).mul
      (tendsto_ofReal_nhdsLT_one.zpow₀ (3 * ((n : ℤ) - 1) * ((n : ℤ) + 1)) (Or.inl one_ne_zero))
  have hpoly : Tendsto (fun q : ℝ ↦ ramanujanNegQuartPoly n (q : ℂ) / ((q : ℂ) - 1))
      (𝓝[<] 1) (𝓝 (Lpoly : ℂ)) := by
    have ht1 := (tendsto_const_nhds (x := (2 : ℂ))).mul
      (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (2 * n + 1))
    have hsum := (((((ht1.sub (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (4 * n + 1))).add
      (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (4 * n + 2))).sub
      (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (6 * n + 1))).sub
      (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (8 * n + 2))).sub
      (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (10 * n + 3))).neg
    rw [show -(2 * ((2 * n + 1 : ℕ) : ℂ) - ((4 * n + 1 : ℕ) : ℂ) +
        ((4 * n + 2 : ℕ) : ℂ) - ((6 * n + 1 : ℕ) : ℂ) -
        ((8 * n + 2 : ℕ) : ℂ) - ((10 * n + 3 : ℕ) : ℂ)) = (Lpoly : ℂ) by
      dsimp only [Lpoly]; push_cast; ring] at hsum
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
    have h1q := one_sub_ofReal_ne_zero_Ioo hq
    have hq1 : (q : ℂ) - 1 ≠ 0 := neg_ne_zero.mp (by rw [neg_sub]; exact h1q)
    rw [ramanujanNegQuartPoly_def]; field_simp [h1q, hq1]; ring
  have hden_ne : (P₂ : ℂ) ^ 2 * (P₃ : ℂ) ^ 3 * (P₂ : ℂ) ^ 2 ≠ 0 := by
    simp only [P₂, P₃, ne_eq, mul_eq_zero, pow_eq_zero_iff', Complex.ofReal_eq_zero, eval_one_ne]
    norm_num
  have hcomb := (hpre.mul (((tendsto_qPochhammer_sq_1 n).div
      ((((tendsto_qPochhammer_neg_sq 2 n).pow 2).mul ((tendsto_qPochhammer_sq_2 n).pow 3)).mul
        ((tendsto_qPochhammer_neg_sq 3 n).pow 2)) hden_ne).mul
      ((tendsto_qPochhammer_fourth_1 n).mul (tendsto_qPochhammer_fourth_3 n)))).mul hpoly
  have hlim_real : (-1 : ℝ) ^ n * ((P₁ / (P₂ ^ 2 * P₃ ^ 3 * P₂ ^ 2)) * (P₅ * P₆)) * Lpoly =
      ramanujanNegQuartClassicalTerm n := by
    rw [ramanujanNegQuartClassicalTerm_def,
      show (-1 / 4 : ℝ) ^ n = (-1 : ℝ) ^ n / (4 : ℝ) ^ n by rw [← div_pow]]
    dsimp only [P₁, P₂, P₃, P₅, P₆, Lpoly]
    rw [four_pow_eq_two_pow_sq]
    field_simp [two_pow_ne_zero n, eval_one_ne n]
  refine tendsto_nhdsLT_one_of_Ioo n hcomb (by
    rw [← hlim_real]; dsimp only [P₁, P₂, P₃, P₅, P₆, Lpoly]; push_cast; rfl) fun q _ h1q_n ↦ ?_
  dsimp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  rw [ramanujanNegQuartTerm_def]
  generalize TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) n = q1,
    TauCeti.qPochhammer (-((q : ℂ) ^ 2)) ((q : ℂ) ^ 2) n = q2,
    TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) n = q3,
    TauCeti.qPochhammer (-((q : ℂ) ^ 3)) ((q : ℂ) ^ 2) n = q4,
    TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 4) n = q5,
    TauCeti.qPochhammer ((q : ℂ) ^ 3) ((q : ℂ) ^ 4) n = q6
  set U := (1 - (q : ℂ)) ^ n
  have h1 : (q1 / U) / (q2 ^ 2 * (q3 / U) ^ 3 * q4 ^ 2) * (q5 / U * (q6 / U)) =
      q1 / (q2 ^ 2 * q3 ^ 3 * q4 ^ 2) * (q5 * q6) := by
    have hL : q1 / U = (q1 * U ^ 2) / U ^ 3 := by
      rw [show U ^ 3 = U * U ^ 2 by ring, mul_div_mul_right _ _ (pow_ne_zero 2 h1q_n)]
    have hD : q2 ^ 2 * (q3 / U) ^ 3 * q4 ^ 2 = (q2 ^ 2 * q3 ^ 3 * q4 ^ 2) / U ^ 3 := by
      rw [div_pow]; ring
    have hR : q5 / U * (q6 / U) = (q5 * q6) / U ^ 2 := by rw [div_mul_div_comm, ← sq]
    rw [hL, hD, div_div_div_cancel_right₀ (pow_ne_zero 3 h1q_n), hR, div_mul_div_comm,
      mul_right_comm q1 (U ^ 2) (q5 * q6), mul_div_mul_right _ _ (pow_ne_zero 2 h1q_n),
      ← div_mul_eq_mul_div]
  rw [h1]; ring

/-- Right-hand side $q \to 1^-$ limit for Theorem 1 (`\label{qnegquarttheorem}`, line 850):
$\lim_{q \to 1^-} \frac{((q - 1)(q + 1)^3 / q^3)\,\mathrm{rhsRatioTwo}(q)}{q - 1} =
\frac{8}{\pi}$. -/
theorem tendsto_ramanujanNegQuart_rhs_div_nhdsLT_one :
    Tendsto
      (fun q : ℝ ↦
        (((q : ℂ) - 1) * ((q : ℂ) + 1) ^ 3 / (q : ℂ) ^ 3 * rhsRatioTwo (q : ℂ)) /
          ((q : ℂ) - 1))
      (𝓝[<] 1) (𝓝 (((8 / Real.pi : ℝ) : ℂ))) := by
  have hfrac : Tendsto (fun q : ℝ ↦ ((q : ℂ) + 1) ^ 3 / (q : ℂ) ^ 3) (𝓝[<] 1) (𝓝 (8 : ℂ)) := by
    simpa only [Pi.div_def, one_add_one_eq_two, one_pow, div_one,
        show (2 : ℂ) ^ 3 = 8 by norm_num] using
      ((tendsto_ofReal_nhdsLT_one.add (tendsto_const_nhds (x := (1 : ℂ)))).pow 3).div
        (tendsto_ofReal_nhdsLT_one.pow 3) (by norm_num)
  have hlim := hfrac.mul tendsto_rhsRatioTwo_nhdsLT_one
  rw [show (8 : ℂ) * ((1 / Real.pi : ℝ) : ℂ) = ((8 / Real.pi : ℝ) : ℂ) by push_cast; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have hqc := ofReal_ne_zero_Ioo hq
  have hq1 : (q : ℂ) - 1 ≠ 0 :=
    neg_ne_zero.mp (by rw [neg_sub]; exact one_sub_ofReal_ne_zero_Ioo hq)
  field_simp [hqc, hq1]

end Theorem1QLimit

/-! ### Section 3 / Theorem 2: $q \to 1^-$ Limit -/

section Theorem2QLimit

/-- Classical Ramanujan summand in `\eqref{Ramanujan1over64}` (Section 3, line 904). -/
noncomputable def ramanujan64ClassicalTerm (n : ℕ) : ℝ :=
  (1 / 64 : ℝ) ^ n *
    ((ascPochhammer ℝ n).eval (1 / 2) ^ 3 / (ascPochhammer ℝ n).eval 1 ^ 3) *
    (42 * (n : ℝ) + 5)

/-- Definitional expansion of `ramanujan64ClassicalTerm`. -/
theorem ramanujan64ClassicalTerm_def (n : ℕ) :
    ramanujan64ClassicalTerm n =
      (1 / 64 : ℝ) ^ n *
        ((ascPochhammer ℝ n).eval (1 / 2) ^ 3 / (ascPochhammer ℝ n).eval 1 ^ 3) *
        (42 * (n : ℝ) + 5) := by
  rfl

/-- Termwise $q \to 1^-$ limit for Theorem 2 (`\label{q64theorem}`, lines 899--905):
$\lim_{q \to 1^-} \frac{q (q + 1)^2}{(1 - q)^2} \mathrm{ramanujan64Term}(n, q) =
\mathrm{ramanujan64ClassicalTerm}(n)$. -/
theorem tendsto_ramanujan64Term_mul_nhdsLT_one (n : ℕ) :
    Tendsto
      (fun q : ℝ ↦
        ((q : ℂ) * ((q : ℂ) + 1) ^ 2 / (1 - (q : ℂ)) ^ 2) * ramanujan64Term n (q : ℂ))
      (𝓝[<] 1) (𝓝 ((ramanujan64ClassicalTerm n : ℂ))) := by
  let P₁ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2)
  let P₂ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (3 / 2)
  let P₃ : ℝ := (2 : ℝ) ^ n
  let P₄ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval 1
  let P₅ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (3 / 2 - 2 * (n : ℝ))
  let P₆ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 + (n : ℝ))
  let Q₁ : ℝ := (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (-1 / 4)
  let Q₂ : ℝ := (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 4)
  let Q₃ : ℝ := (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2)
  let Q₄ : ℝ := (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (3 / 2)
  let Lfac : ℝ := 2 * (n : ℝ) - 1
  let Lpoly : ℝ := -(42 * (n : ℝ) + 5)
  have hpre : Tendsto (fun q : ℝ ↦
      (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) - 1) * (3 * (n : ℤ) + 5)) *
        ((q : ℂ) * ((q : ℂ) + 1) ^ 2)) (𝓝[<] 1) (𝓝 ((-1 : ℂ) ^ n * 4)) := by
    have hq := tendsto_ofReal_nhdsLT_one.zpow₀ (((n : ℤ) - 1) * (3 * (n : ℤ) + 5))
      (Or.inl one_ne_zero)
    have hq2 := tendsto_ofReal_nhdsLT_one.mul
      ((tendsto_ofReal_nhdsLT_one.add (tendsto_const_nhds (x := (1 : ℂ)))).pow 2)
    simpa only [one_zpow, mul_one, one_mul, one_add_one_eq_two,
      show (2 : ℂ) ^ 2 = 4 by norm_num] using
      ((tendsto_const_nhds (x := ((-1 : ℂ) ^ n))).mul hq).mul hq2
  have hnum1 : Tendsto (fun q : ℝ ↦ (1 - (q : ℂ) ^ (2 * (n : ℤ) - 1)) / (1 - (q : ℂ)))
      (𝓝[<] 1) (𝓝 (Lfac : ℂ)) := by
    have h := tendsto_one_sub_zpow_div_one_sub_nhdsLT_one (2 * (n : ℤ) - 1)
    rwa [show ((2 * (n : ℤ) - 1 : ℤ) : ℂ) = (Lfac : ℂ) by dsimp only [Lfac]; push_cast; ring] at h
  have hnum2 : Tendsto (fun q : ℝ ↦
      (3 * (q : ℂ) ^ (10 * n + 3) + 3 * (q : ℂ) ^ (8 * n + 2) - (q : ℂ) ^ (6 * n + 3) +
        2 * (q : ℂ) ^ (6 * n + 1) - 3 * (q : ℂ) ^ (4 * n + 2) -
        3 * (q : ℂ) ^ (2 * n + 1) - 1) / (1 - (q : ℂ))) (𝓝[<] 1) (𝓝 (Lpoly : ℂ)) := by
    have t1 := (tendsto_const_nhds (x := (-3 : ℂ))).mul
      (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (10 * n + 3))
    have t2 := (tendsto_const_nhds (x := (3 : ℂ))).mul
      (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (8 * n + 2))
    have t4 := (tendsto_const_nhds (x := (2 : ℂ))).mul
      (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (6 * n + 1))
    have t5 := (tendsto_const_nhds (x := (3 : ℂ))).mul
      (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (4 * n + 2))
    have t6 := (tendsto_const_nhds (x := (3 : ℂ))).mul
      (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (2 * n + 1))
    have hsum := ((((t1.sub t2).add
      (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (6 * n + 3))).sub t4).add t5).add t6
    rw [show (-3 : ℂ) * ((10 * n + 3 : ℕ) : ℂ) - 3 * ((8 * n + 2 : ℕ) : ℂ) +
        ((6 * n + 3 : ℕ) : ℂ) - 2 * ((6 * n + 1 : ℕ) : ℂ) +
        3 * ((4 * n + 2 : ℕ) : ℂ) + 3 * ((2 * n + 1 : ℕ) : ℂ) = (Lpoly : ℂ) by
      dsimp only [Lpoly]; push_cast; ring] at hsum
    exact hsum.congr fun q ↦ by ring
  have hden : Tendsto (fun q : ℝ ↦ ramanujan64DenPoly n (q : ℂ)) (𝓝[<] 1) (𝓝 (4 : ℂ)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℂ))).add
      (tendsto_ofReal_nhdsLT_one.pow (2 * n + 1))).pow 2
    rw [show ((1 : ℂ) + (1 : ℂ) ^ (2 * n + 1)) ^ 2 = 4 by norm_num] at h
    exact h.congr fun q ↦ (ramanujan64DenPoly_def n (q : ℂ)).symm
  have hp2 := tendsto_qPochhammer_sq_nat 3 (3 / 2) (by norm_num) n
  have hp5 := tendsto_qPochhammer_sq_zpow (3 - 4 * (n : ℤ)) (3 / 2 - 2 * (n : ℝ))
    (by push_cast; ring) n
  have hp6 := tendsto_qPochhammer_sq_nat (2 * n + 2) (1 + (n : ℝ)) (by push_cast; ring) n
  have hq3 := tendsto_qPochhammer_fourth_nat 2 (1 / 2) (by norm_num) n
  have hq4 := tendsto_qPochhammer_fourth_nat 6 (3 / 2) (by norm_num) n
  have h1n_ne : (ascPochhammer ℝ n).eval (1 + (n : ℝ)) ≠ 0 := by
    rw [ascPochhammer_eval_one_add_nat]; exact mul_ne_zero (four_pow_ne_zero n) (eval_half_ne n)
  have hdenA_ne : (P₃ : ℂ) ^ 2 * (P₄ : ℂ) ^ 3 * (P₅ : ℂ) * (P₆ : ℂ) ≠ 0 := by
    simp only [P₃, P₄, P₅, P₆, ne_eq, mul_eq_zero, pow_eq_zero_iff', Complex.ofReal_eq_zero,
      eval_one_ne, ascPochhammer_eval_three_halves_sub_two_mul_ne_zero, h1n_ne]
    norm_num
  have hdenB_ne : (Q₃ : ℂ) * (Q₄ : ℂ) ≠ 0 := by
    simp only [Q₃, Q₄, ne_eq, mul_eq_zero, pow_eq_zero_iff', Complex.ofReal_eq_zero,
      eval_half_ne, eval_three_halves_ne]
    norm_num
  have hcomb := ((hpre.mul ((((tendsto_qPochhammer_sq_1 n).pow 4).mul hp2).div
      ((((tendsto_qPochhammer_neg_sq 2 n).pow 2).mul ((tendsto_qPochhammer_sq_2 n).pow 3)).mul
        hp5 |>.mul hp6) hdenA_ne)).mul
    (((tendsto_qPochhammer_fourth_inv n).mul (tendsto_qPochhammer_fourth_1 n)).div
      (hq3.mul hq4) hdenB_ne)).mul ((hnum1.mul hnum2).div hden (by norm_num))
  have hlim_real : (-1 : ℝ) ^ n * 4 * (P₁ ^ 4 * P₂ / (P₃ ^ 2 * P₄ ^ 3 * P₅ * P₆)) *
      (Q₁ * Q₂ / (Q₃ * Q₄)) * (Lfac * Lpoly / 4) = ramanujan64ClassicalTerm n := by
    rw [ramanujan64ClassicalTerm_def]
    dsimp only [P₁, P₂, P₃, P₄, P₅, P₆, Q₁, Q₂, Q₃, Q₄, Lfac, Lpoly]
    have h64 : (1 / 64 : ℝ) ^ n = 1 / ((2 : ℝ) ^ n) ^ 6 := by
      rw [one_div, inv_pow, show (64 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 6 by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num, ← one_div]
    rw [ascPochhammer_eval_three_halves_sub_two_mul, ascPochhammer_eval_one_add_nat,
      h64, four_pow_eq_two_pow_sq,
      mul_mul_mul_comm (((2 : ℝ) ^ n) ^ 2) _ (((2 : ℝ) ^ n) ^ 2), neg_quarter_mul_pos_quarter_eq]
    have h12 := eval_half_ne n; have h32 := eval_three_halves_ne n
    have h1 := eval_one_ne n; have hm12 := ascPochhammer_eval_nat_sub_half_ne_zero n
    have h2n := two_pow_ne_zero n; have h2m1 := two_mul_nat_sub_one_ne_zero n
    have hsign : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    generalize (ascPochhammer ℝ n).eval (1 / 2) = e12,
      (ascPochhammer ℝ n).eval (3 / 2) = e32, (ascPochhammer ℝ n).eval 1 = e1,
      (ascPochhammer ℝ n).eval ((n : ℝ) - 1 / 2) = em12 at h12 h32 h1 hm12 ⊢
    field_simp [h2n, h1, h12, h32, hm12, hsign, h2m1]
  refine tendsto_nhdsLT_one_of_Ioo n hcomb (by
    rw [← hlim_real]; dsimp only [P₁, P₂, P₃, P₄, P₅, P₆, Q₁, Q₂, Q₃, Q₄, Lfac, Lpoly]
    push_cast; rfl) fun q _ h1q_n ↦ ?_
  dsimp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  rw [ramanujan64Term_def, ramanujan64NumPoly_def]
  have hpoly_q :
      ((1 - (q : ℂ) ^ (2 * (n : ℤ) - 1)) / (1 - (q : ℂ)) *
          ((3 * (q : ℂ) ^ (10 * n + 3) + 3 * (q : ℂ) ^ (8 * n + 2) - (q : ℂ) ^ (6 * n + 3) +
            2 * (q : ℂ) ^ (6 * n + 1) - 3 * (q : ℂ) ^ (4 * n + 2) -
            3 * (q : ℂ) ^ (2 * n + 1) - 1) / (1 - (q : ℂ)))) / ramanujan64DenPoly n (q : ℂ) =
        ((1 - (q : ℂ) ^ (2 * (n : ℤ) - 1)) *
          (3 * (q : ℂ) ^ (10 * n + 3) + 3 * (q : ℂ) ^ (8 * n + 2) - (q : ℂ) ^ (6 * n + 3) +
            2 * (q : ℂ) ^ (6 * n + 1) - 3 * (q : ℂ) ^ (4 * n + 2) -
            3 * (q : ℂ) ^ (2 * n + 1) - 1) / ramanujan64DenPoly n (q : ℂ)) /
          (1 - (q : ℂ)) ^ 2 := by rw [div_mul_div_comm, ← sq, div_right_comm]
  generalize TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) n = p1,
    TauCeti.qPochhammer ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) n = p2,
    TauCeti.qPochhammer (-((q : ℂ) ^ 2)) ((q : ℂ) ^ 2) n = p3,
    TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) n = p4,
    TauCeti.qPochhammer ((q : ℂ) ^ (3 - 4 * (n : ℤ))) ((q : ℂ) ^ 2) n = p5,
    TauCeti.qPochhammer ((q : ℂ) ^ (2 * n + 2)) ((q : ℂ) ^ 2) n = p6,
    TauCeti.qPochhammer (q : ℂ)⁻¹ ((q : ℂ) ^ 4) n = r1,
    TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 4) n = r2,
    TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 4) n = r3,
    TauCeti.qPochhammer ((q : ℂ) ^ 6) ((q : ℂ) ^ 4) n = r4
  set U := (1 - (q : ℂ)) ^ n
  have hA : (p1 / U) ^ 4 * (p2 / U) / (p3 ^ 2 * (p4 / U) ^ 3 * (p5 / U) * (p6 / U)) =
      p1 ^ 4 * p2 / (p3 ^ 2 * p4 ^ 3 * p5 * p6) := by
    have hnum : (p1 / U) ^ 4 * (p2 / U) = (p1 ^ 4 * p2) / U ^ 5 := by
      rw [div_pow, div_mul_div_comm, show U ^ 4 * U = U ^ 5 by ring]
    have hden : p3 ^ 2 * (p4 / U) ^ 3 * (p5 / U) * (p6 / U) =
        (p3 ^ 2 * p4 ^ 3 * p5 * p6) / U ^ 5 := by rw [div_pow]; ring
    rw [hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero 5 h1q_n)]
  have hB : (r1 / U * (r2 / U)) / (r3 / U * (r4 / U)) = r1 * r2 / (r3 * r4) := by
    rw [div_mul_div_comm, div_mul_div_comm, ← sq, div_div_div_cancel_right₀ (pow_ne_zero 2 h1q_n)]
  rw [hpoly_q, hA, hB]; ring

/-- Right-hand side $q \to 1^-$ limit for Theorem 2 (`\label{q64theorem}`, lines 899--906):
$\lim_{q \to 1^-} \frac{q (q + 1)^2}{(1 - q)^2} \frac{(q - 1)^2 (q + 1)^2}{q^6}
\mathrm{rhsRatioTwo}(q) = \frac{16}{\pi}$. -/
theorem tendsto_ramanujan64_rhs_mul_nhdsLT_one :
    Tendsto
      (fun q : ℝ ↦
        ((q : ℂ) * ((q : ℂ) + 1) ^ 2 / (1 - (q : ℂ)) ^ 2) *
          (((q : ℂ) - 1) ^ 2 * ((q : ℂ) + 1) ^ 2 / (q : ℂ) ^ 6 * rhsRatioTwo (q : ℂ)))
      (𝓝[<] 1) (𝓝 (((16 / Real.pi : ℝ) : ℂ))) := by
  have hfrac : Tendsto (fun q : ℝ ↦ ((q : ℂ) + 1) ^ 4 / (q : ℂ) ^ 5) (𝓝[<] 1) (𝓝 (16 : ℂ)) := by
    simpa only [Pi.div_def, one_add_one_eq_two, one_pow, div_one,
        show (2 : ℂ) ^ 4 = 16 by norm_num] using
      ((tendsto_ofReal_nhdsLT_one.add (tendsto_const_nhds (x := (1 : ℂ)))).pow 4).div
        (tendsto_ofReal_nhdsLT_one.pow 5) (by norm_num)
  have hlim := hfrac.mul tendsto_rhsRatioTwo_nhdsLT_one
  rw [show (16 : ℂ) * ((1 / Real.pi : ℝ) : ℂ) = ((16 / Real.pi : ℝ) : ℂ) by push_cast; ring]
    at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have hqc := ofReal_ne_zero_Ioo hq
  have h1q := one_sub_ofReal_ne_zero_Ioo hq
  field_simp [hqc, h1q]; ring

end Theorem2QLimit

/-! ### Section 4 / Theorem 3: $q \to 1^-$ Limit -/

section Theorem3QLimit

/-- Classical Guillera summand in `\eqref{Guillera16squared}` (Section 4, line 991). -/
noncomputable def guilleraFirstClassicalTerm (n : ℕ) : ℝ :=
  (1 / 16 : ℝ) ^ n *
    (((ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (1 / 2) ^ 3 *
        (ascPochhammer ℝ n).eval (3 / 4)) /
      (ascPochhammer ℝ n).eval 1 ^ 5) *
    (120 * (n : ℝ) ^ 2 + 34 * (n : ℝ) + 3)

/-- Definitional expansion of `guilleraFirstClassicalTerm`. -/
theorem guilleraFirstClassicalTerm_def (n : ℕ) :
    guilleraFirstClassicalTerm n =
      (1 / 16 : ℝ) ^ n *
        (((ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (1 / 2) ^ 3 *
            (ascPochhammer ℝ n).eval (3 / 4)) /
          (ascPochhammer ℝ n).eval 1 ^ 5) *
        (120 * (n : ℝ) ^ 2 + 34 * (n : ℝ) + 3) := by
  rfl

/-- Termwise $q \to 1^-$ limit for Theorem 3 (`\label{qGuillerafirst}`, lines 989--992):
$\lim_{q \to 1^-} \frac{(1 + q)^2}{4 (1 - q)^2 q^2} \mathrm{guilleraFirstTerm}(n, q) =
\mathrm{guilleraFirstClassicalTerm}(n)$. -/
theorem tendsto_guilleraFirstTerm_mul_nhdsLT_one (n : ℕ) :
    Tendsto
      (fun q : ℝ ↦
        ((1 + (q : ℂ)) ^ 2 / (4 * (1 - (q : ℂ)) ^ 2 * (q : ℂ) ^ 2)) *
          guilleraFirstTerm n (q : ℂ))
      (𝓝[<] 1) (𝓝 ((guilleraFirstClassicalTerm n : ℂ))) := by
  let P₁ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2)
  let P₂ : ℝ := (2 : ℝ) ^ n
  let P₃ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval 1
  let Q₁ : ℝ := (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 4)
  let Q₂ : ℝ := (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (3 / 4)
  let Lpoly : ℝ := 120 * (n : ℝ) ^ 2 + 34 * (n : ℝ) + 3
  have hpre : Tendsto (fun q : ℝ ↦ ((1 + (q : ℂ)) ^ 2 / (4 * (q : ℂ) ^ 2)) * (q : ℂ) ^ (2 * n ^ 2))
      (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
    have hfrac := (((tendsto_const_nhds (x := (1 : ℂ))).add tendsto_ofReal_nhdsLT_one).pow 2).div
      ((tendsto_const_nhds (x := (4 : ℂ))).mul (tendsto_ofReal_nhdsLT_one.pow 2)) (by norm_num)
    simpa only [Pi.mul_def, Pi.div_def, one_add_one_eq_two, one_pow, mul_one,
        show (2 : ℂ) ^ 2 / 4 = 1 by norm_num] using
      hfrac.mul (tendsto_ofReal_nhdsLT_one.pow (2 * n ^ 2))
  have hpoly : Tendsto (fun q : ℝ ↦ guilleraFirstPoly n (q : ℂ) / (1 - (q : ℂ)) ^ 2)
      (𝓝[<] 1) (𝓝 (Lpoly : ℂ)) := by
    have t1 := (tendsto_const_nhds (x := (-3 : ℂ))).mul
      (tendsto_one_sub_mul_div_one_sub_sq (2 * n + 1) (12 * n + 3))
    have t2 := (tendsto_const_nhds (x := (3 : ℂ))).mul
      (tendsto_one_sub_mul_div_one_sub_sq (4 * n + 1) (10 * n + 3))
    have t3 := (tendsto_const_nhds (x := (3 : ℂ))).mul
      (tendsto_one_sub_mul_div_one_sub_sq (4 * n + 2) (10 * n + 2))
    have t4 := (tendsto_const_nhds (x := (2 : ℂ))).mul
      (tendsto_one_sub_mul_div_one_sub_sq (6 * n + 1) (8 * n + 3))
    have t5 := (tendsto_const_nhds (x := (3 : ℂ))).mul
      (tendsto_one_sub_mul_div_one_sub_sq (6 * n + 2) (8 * n + 2))
    have hsum := ((((t1.add t2).sub t3).add t4).add t5).sub
      (tendsto_one_sub_mul_div_one_sub_sq (6 * n + 3) (8 * n + 1))
    rw [show (-3 : ℂ) * (((2 * n + 1 : ℕ) : ℂ) * ((12 * n + 3 : ℕ) : ℂ)) +
        3 * (((4 * n + 1 : ℕ) : ℂ) * ((10 * n + 3 : ℕ) : ℂ)) -
        3 * (((4 * n + 2 : ℕ) : ℂ) * ((10 * n + 2 : ℕ) : ℂ)) +
        2 * (((6 * n + 1 : ℕ) : ℂ) * ((8 * n + 3 : ℕ) : ℂ)) +
        3 * (((6 * n + 2 : ℕ) : ℂ) * ((8 * n + 2 : ℕ) : ℂ)) -
        ((6 * n + 3 : ℕ) : ℂ) * ((8 * n + 1 : ℕ) : ℂ) = (Lpoly : ℂ) by
      dsimp only [Lpoly]; push_cast; ring] at hsum
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
    have h1q := one_sub_ofReal_ne_zero_Ioo hq
    have hpoly_id : guilleraFirstPoly n (q : ℂ) =
        -3 * (1 - (q : ℂ) ^ (2 * n + 1)) * (1 - (q : ℂ) ^ (12 * n + 3)) +
          3 * (1 - (q : ℂ) ^ (4 * n + 1)) * (1 - (q : ℂ) ^ (10 * n + 3)) -
          3 * (1 - (q : ℂ) ^ (4 * n + 2)) * (1 - (q : ℂ) ^ (10 * n + 2)) +
          2 * (1 - (q : ℂ) ^ (6 * n + 1)) * (1 - (q : ℂ) ^ (8 * n + 3)) +
          3 * (1 - (q : ℂ) ^ (6 * n + 2)) * (1 - (q : ℂ) ^ (8 * n + 2)) -
          (1 - (q : ℂ) ^ (6 * n + 3)) * (1 - (q : ℂ) ^ (8 * n + 1)) := by
      rw [guilleraFirstPoly_def]
      have hp : ∀ a b : ℕ, (q : ℂ) ^ a * (q : ℂ) ^ b = (q : ℂ) ^ (a + b) := fun a b ↦
        (pow_add (q : ℂ) a b).symm
      simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hp]
      rw [show 2 * n + 1 + (12 * n + 3) = 14 * n + 4 by omega,
        show 4 * n + 1 + (10 * n + 3) = 14 * n + 4 by omega,
        show 4 * n + 2 + (10 * n + 2) = 14 * n + 4 by omega,
        show 6 * n + 1 + (8 * n + 3) = 14 * n + 4 by omega,
        show 6 * n + 2 + (8 * n + 2) = 14 * n + 4 by omega,
        show 6 * n + 3 + (8 * n + 1) = 14 * n + 4 by omega]
      ring
    rw [hpoly_id]; field_simp [h1q]
  have hden_ne : (P₂ : ℂ) ^ 3 * (P₃ : ℂ) ^ 5 * (P₂ : ℂ) ^ 3 ≠ 0 := by
    simp only [P₂, P₃, ne_eq, mul_eq_zero, pow_eq_zero_iff', Complex.ofReal_eq_zero, eval_one_ne]
    norm_num
  have hcomb := (hpre.mul ((((tendsto_qPochhammer_sq_1 n).pow 3).div
      ((((tendsto_qPochhammer_neg_sq 2 n).pow 3).mul ((tendsto_qPochhammer_sq_2 n).pow 5)).mul
        ((tendsto_qPochhammer_neg_sq 3 n).pow 3)) hden_ne).mul
      ((tendsto_qPochhammer_fourth_1 n).mul (tendsto_qPochhammer_fourth_3 n)))).mul hpoly
  have hlim_real : 1 * ((P₁ ^ 3 / (P₂ ^ 3 * P₃ ^ 5 * P₂ ^ 3)) * (Q₁ * Q₂)) * Lpoly =
      guilleraFirstClassicalTerm n := by
    rw [guilleraFirstClassicalTerm_def]
    dsimp only [P₁, P₂, P₃, Q₁, Q₂, Lpoly]
    have h16 : (1 / 16 : ℝ) ^ n = 1 / ((2 : ℝ) ^ n) ^ 4 := by
      rw [one_div, inv_pow, show (16 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 4 by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num, ← one_div]
    rw [h16, four_pow_eq_two_pow_sq]
    field_simp [two_pow_ne_zero n, eval_one_ne n]
  refine tendsto_nhdsLT_one_of_Ioo n hcomb (by
    rw [← hlim_real]; dsimp only [P₁, P₂, P₃, Q₁, Q₂, Lpoly]; push_cast; rfl) fun q _ h1q_n ↦ ?_
  dsimp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  rw [guilleraFirstTerm_def]
  generalize TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) n = p1,
    TauCeti.qPochhammer (-((q : ℂ) ^ 2)) ((q : ℂ) ^ 2) n = p2,
    TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) n = p3,
    TauCeti.qPochhammer (-((q : ℂ) ^ 3)) ((q : ℂ) ^ 2) n = p4,
    TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 4) n = r1,
    TauCeti.qPochhammer ((q : ℂ) ^ 3) ((q : ℂ) ^ 4) n = r2
  set U := (1 - (q : ℂ)) ^ n
  have hA : (p1 / U) ^ 3 / (p2 ^ 3 * (p3 / U) ^ 5 * p4 ^ 3) * (r1 / U * (r2 / U)) =
      p1 ^ 3 / (p2 ^ 3 * p3 ^ 5 * p4 ^ 3) * (r1 * r2) := by
    have hL : (p1 / U) ^ 3 = (p1 ^ 3 * U ^ 2) / U ^ 5 := by
      rw [div_pow, show U ^ 5 = U ^ 3 * U ^ 2 by ring,
        mul_div_mul_right _ _ (pow_ne_zero 2 h1q_n)]
    have hD : p2 ^ 3 * (p3 / U) ^ 5 * p4 ^ 3 = (p2 ^ 3 * p3 ^ 5 * p4 ^ 3) / U ^ 5 := by
      rw [div_pow]; ring
    have hR : r1 / U * (r2 / U) = (r1 * r2) / U ^ 2 := by rw [div_mul_div_comm, ← sq]
    rw [hL, hD, div_div_div_cancel_right₀ (pow_ne_zero 5 h1q_n), hR, div_mul_div_comm,
      mul_right_comm (p1 ^ 3) (U ^ 2) (r1 * r2), mul_div_mul_right _ _ (pow_ne_zero 2 h1q_n),
      ← div_mul_eq_mul_div]
  rw [hA]
  calc
    (1 + (q : ℂ)) ^ 2 / (4 * (q : ℂ) ^ 2) * (q : ℂ) ^ (2 * n ^ 2) *
        (p1 ^ 3 / (p2 ^ 3 * p3 ^ 5 * p4 ^ 3) * (r1 * r2)) *
        (guilleraFirstPoly n (q : ℂ) / (1 - (q : ℂ)) ^ 2)
      = ((1 + (q : ℂ)) ^ 2 / (4 * (q : ℂ) ^ 2) / (1 - (q : ℂ)) ^ 2) *
          ((q : ℂ) ^ (2 * n ^ 2) * (p1 ^ 3 / (p2 ^ 3 * p3 ^ 5 * p4 ^ 3)) * (r1 * r2) *
            guilleraFirstPoly n (q : ℂ)) := by ring
    _ = _ := by
        rw [div_div, show 4 * (q : ℂ) ^ 2 * (1 - (q : ℂ)) ^ 2 =
          4 * (1 - (q : ℂ)) ^ 2 * (q : ℂ) ^ 2 by ring]

/-- Right-hand side $q \to 1^-$ limit for Theorem 3 (`\label{qGuillerafirst}`, lines 989--994):
$\lim_{q \to 1^-} \frac{(1 + q)^2}{4 (1 - q)^2 q^2} (q - 1)^2 (q + 1)^4 \mathrm{rhsRatioThree}(q)
= \frac{32}{\pi^2}$. -/
theorem tendsto_guilleraFirst_rhs_mul_nhdsLT_one :
    Tendsto
      (fun q : ℝ ↦
        ((1 + (q : ℂ)) ^ 2 / (4 * (1 - (q : ℂ)) ^ 2 * (q : ℂ) ^ 2)) *
          (((q : ℂ) - 1) ^ 2 * ((q : ℂ) + 1) ^ 4 * rhsRatioThree (q : ℂ)))
      (𝓝[<] 1) (𝓝 (((32 / Real.pi ^ 2 : ℝ) : ℂ))) := by
  have hfrac :
      Tendsto (fun q : ℝ ↦ (1 + (q : ℂ)) ^ 6 / (4 * (q : ℂ) ^ 2)) (𝓝[<] 1) (𝓝 (16 : ℂ)) := by
    simpa only [Pi.div_def, one_add_one_eq_two, one_pow, mul_one,
        show (2 : ℂ) ^ 6 / 4 = 16 by norm_num] using
      (((tendsto_const_nhds (x := (1 : ℂ))).add tendsto_ofReal_nhdsLT_one).pow 6).div
        ((tendsto_const_nhds (x := (4 : ℂ))).mul (tendsto_ofReal_nhdsLT_one.pow 2)) (by norm_num)
  have hlim := hfrac.mul tendsto_rhsRatioThree_nhdsLT_one
  rw [show (16 : ℂ) * ((2 / Real.pi ^ 2 : ℝ) : ℂ) = ((32 / Real.pi ^ 2 : ℝ) : ℂ) by push_cast; ring]
    at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have hqc := ofReal_ne_zero_Ioo hq
  have h1q := one_sub_ofReal_ne_zero_Ioo hq
  field_simp [hqc, h1q]; ring

end Theorem3QLimit

/-! ### Section 4 / Theorem 4: $q \to 1^-$ Limit -/

section Theorem4QLimit

/-- Classical Guillera summand in `\eqref{firstGuillera}` (Section 4, lines 1005--1012). -/
noncomputable def guilleraSecondClassicalTerm (n : ℕ) : ℝ :=
  (-1 / 1024 : ℝ) ^ n *
    ((ascPochhammer ℝ n).eval (1 / 2) ^ 5 / (ascPochhammer ℝ n).eval 1 ^ 5) *
    (820 * (n : ℝ) ^ 2 + 180 * (n : ℝ) + 13)

/-- Definitional expansion of `guilleraSecondClassicalTerm`. -/
theorem guilleraSecondClassicalTerm_def (n : ℕ) :
    guilleraSecondClassicalTerm n =
      (-1 / 1024 : ℝ) ^ n *
        ((ascPochhammer ℝ n).eval (1 / 2) ^ 5 / (ascPochhammer ℝ n).eval 1 ^ 5) *
        (820 * (n : ℝ) ^ 2 + 180 * (n : ℝ) + 13) := by
  rfl

private noncomputable def guilleraSecondDiagAux (q X : ℂ) : ℂ :=
  -3 * q * X ^ 6 - 3 * q ^ 2 * X ^ 8 + q * X ^ 10 - 2 * q ^ 3 * X ^ 10 +
    3 * q ^ 2 * X ^ 12 + 3 * q ^ 3 * X ^ 14 + q ^ 4 * X ^ 16 +
    3 * q * X ^ 2 + 3 * q ^ 2 * X ^ 4 - 2 * q * X ^ 6 + q ^ 3 * X ^ 6 -
    3 * q ^ 2 * X ^ 8 - 3 * q ^ 3 * X ^ 10 + 1

private lemma guilleraSecondNumPoly_factor_eq (n : ℕ) (q : ℂ) :
    guilleraSecondNumPoly n q =
      q ^ (2 * n ^ 2) * (q - (q ^ n) ^ 4) *
        (-q ^ 3 * (q ^ n) ^ 10 * (1 - q * (q ^ n) ^ 2) ^ 4 * (q - (q ^ n) ^ 2) -
          q * (q ^ n) ^ 2 * (1 - q ^ 2 * (q ^ n) ^ 4) ^ 2 * (q - (q ^ n) ^ 2) *
            guilleraSecondDiagAux q (q ^ n)) := by
  have hsplit : ∀ a b : ℕ,
      q ^ (2 * n ^ 2 + a * n + b) = q ^ (2 * n ^ 2) * q ^ b * (q ^ n) ^ a := fun a b ↦ by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  rw [guilleraSecondNumPoly_def, guilleraSecondDiagAux,
    show 2 * (n + 1) ^ 2 = 2 * n ^ 2 + 4 * n + 2 by ring,
    show 2 * (n + 1) * (n + 3) = 2 * n ^ 2 + 8 * n + 6 by ring]
  simp only [hsplit]
  generalize q ^ (2 * n ^ 2) = P, q ^ n = X
  ring

private lemma guilleraSecondDiagAux_eq (n : ℕ) (q : ℂ) :
    guilleraSecondDiagAux q (q ^ n) =
      -3 * (1 - q ^ (2 * n + 1)) * (1 - q ^ (14 * n + 3)) -
        3 * (1 - q ^ (4 * n + 2)) * (1 - q ^ (12 * n + 2)) +
        5 * (1 - q ^ (6 * n + 1)) * (1 - q ^ (10 * n + 3)) -
        (1 - q ^ (6 * n + 3)) * (1 - q ^ (10 * n + 1)) +
        3 * (1 - q ^ (8 * n + 2)) ^ 2 := by
  rw [guilleraSecondDiagAux]
  have hp : ∀ a b : ℕ, q ^ (a * n + b) = q ^ b * (q ^ n) ^ a := fun a b ↦ by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [hp 2 1, hp 14 3, hp 4 2, hp 12 2, hp 6 1, hp 10 3, hp 6 3, hp 10 1, hp 8 2]
  ring

private lemma guilleraSecondDenPoly_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    guilleraSecondDenPoly n (q : ℂ) ≠ 0 := by
  rw [guilleraSecondDenPoly_def]; intro h
  have hr : q ^ (4 * (n : ℤ) - 1) = 1 :=
    Complex.ofReal_injective (by rw [Complex.ofReal_zpow]; exact (sub_eq_zero.mp h).symm)
  cases n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_sub, zpow_neg_one] at hr; linarith [inv_eq_one.mp hr]
  | succ m =>
    rw [show 4 * ((m + 1 : ℕ) : ℤ) - 1 = ((4 * m + 3 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      at hr
    exact (pow_lt_one₀ hq0.le hq1 (by omega)).ne hr

private lemma tendsto_guilleraSecondDiagAux_div (n : ℕ) :
    Tendsto (fun q : ℝ ↦ guilleraSecondDiagAux (q : ℂ) ((q : ℂ) ^ n) / (1 - (q : ℂ)) ^ 2)
      (𝓝[<] 1) (𝓝 ((204 * (n : ℝ) ^ 2 + 44 * (n : ℝ) + 3 : ℝ) : ℂ)) := by
  have t1 := (tendsto_const_nhds (x := (-3 : ℂ))).mul
    (tendsto_one_sub_mul_div_one_sub_sq (2 * n + 1) (14 * n + 3))
  have t2 := (tendsto_const_nhds (x := (3 : ℂ))).mul
    (tendsto_one_sub_mul_div_one_sub_sq (4 * n + 2) (12 * n + 2))
  have t3 := (tendsto_const_nhds (x := (5 : ℂ))).mul
    (tendsto_one_sub_mul_div_one_sub_sq (6 * n + 1) (10 * n + 3))
  have t5 := (tendsto_const_nhds (x := (3 : ℂ))).mul
    ((tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (8 * n + 2)).pow 2)
  have hsum := (((t1.sub t2).add t3).sub
    (tendsto_one_sub_mul_div_one_sub_sq (6 * n + 3) (10 * n + 1))).add t5
  rw [show (-3 : ℂ) * (((2 * n + 1 : ℕ) : ℂ) * ((14 * n + 3 : ℕ) : ℂ)) -
      3 * (((4 * n + 2 : ℕ) : ℂ) * ((12 * n + 2 : ℕ) : ℂ)) +
      5 * (((6 * n + 1 : ℕ) : ℂ) * ((10 * n + 3 : ℕ) : ℂ)) -
      ((6 * n + 3 : ℕ) : ℂ) * ((10 * n + 1 : ℕ) : ℂ) + 3 * ((8 * n + 2 : ℕ) : ℂ) ^ 2 =
      ((204 * (n : ℝ) ^ 2 + 44 * (n : ℝ) + 3 : ℝ) : ℂ) by push_cast; ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have h1q := one_sub_ofReal_ne_zero_Ioo hq
  rw [guilleraSecondDiagAux_eq]; field_simp [h1q]

/-- Termwise $q \to 1^-$ limit for Theorem 4 (`\label{qGuillerasecond}`, lines 1005--1012):
$\lim_{q \to 1^-} \frac{\mathrm{guilleraSecondTerm}(n, q)}{(1 - q)^5} =
\mathrm{guilleraSecondClassicalTerm}(n)$. -/
theorem tendsto_guilleraSecondTerm_div_nhdsLT_one (n : ℕ) :
    Tendsto (fun q : ℝ ↦ guilleraSecondTerm n (q : ℂ) / (1 - (q : ℂ)) ^ 5)
      (𝓝[<] 1) (𝓝 ((guilleraSecondClassicalTerm n : ℂ))) := by
  let P₁ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2)
  let P₂ : ℝ := (2 : ℝ) ^ n
  let P₃ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval 1
  let P₄ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval 2
  let P₅ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (3 / 2 - 2 * (n : ℝ))
  let P₆ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (2 + (n : ℝ))
  let Q₁ : ℝ := (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (-1 / 4)
  let Q₂ : ℝ := (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 4)
  let Lpoly : ℝ := -(2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1) ^ 2 *
    (820 * (n : ℝ) ^ 2 + 180 * (n : ℝ) + 13)
  have hpoly :
      Tendsto (fun q : ℝ ↦ guilleraSecondNumPoly n (q : ℂ) /
          (guilleraSecondDenPoly n (q : ℂ) * (1 - (q : ℂ)) ^ 5))
        (𝓝[<] 1) (𝓝 (Lpoly : ℂ)) := by
    have htA := ((tendsto_ofReal_nhdsLT_one.pow (10 * n + 3)).neg.mul
      ((tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (2 * n + 1)).pow 4)).mul
      (tendsto_sub_natPow_div_one_sub_nhdsLT_one (2 * n))
    have htB := (((tendsto_ofReal_nhdsLT_one.pow (2 * n + 1)).mul
      ((tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (4 * n + 2)).pow 2)).mul
      (tendsto_sub_natPow_div_one_sub_nhdsLT_one (2 * n))).mul
      (tendsto_guilleraSecondDiagAux_div n)
    have hM := (tendsto_ofReal_nhdsLT_one.pow (2 * n ^ 2 + 1)).mul (htA.sub htB)
    rw [show (1 : ℂ) ^ (2 * n ^ 2 + 1) *
        (-(1 : ℂ) ^ (10 * n + 3) * ((2 * n + 1 : ℕ) : ℂ) ^ 4 * (((2 * n : ℕ) : ℂ) - 1) -
          (1 : ℂ) ^ (2 * n + 1) * ((4 * n + 2 : ℕ) : ℂ) ^ 2 * (((2 * n : ℕ) : ℂ) - 1) *
            ((204 * (n : ℝ) ^ 2 + 44 * (n : ℝ) + 3 : ℝ) : ℂ)) = (Lpoly : ℂ) by
      dsimp only [Lpoly]; push_cast; ring] at hM
    refine hM.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
    have hqc := ofReal_ne_zero_Ioo hq
    have h1q := one_sub_ofReal_ne_zero_Ioo hq
    have hd_ne := guilleraSecondDenPoly_ne_zero hq.1 hq.2 n
    have hden_fac : (q : ℂ) - ((q : ℂ) ^ n) ^ 4 = (q : ℂ) * guilleraSecondDenPoly n (q : ℂ) := by
      rw [guilleraSecondDenPoly_def, mul_sub, mul_one, ← zpow_one_add₀ hqc,
        show 1 + (4 * (n : ℤ) - 1) = ((4 * n : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, mul_comm 4 n, pow_mul]
    rw [guilleraSecondNumPoly_factor_eq, hden_fac,
      show ((q : ℂ) ^ n) ^ 10 = (q : ℂ) ^ (10 * n) by rw [← pow_mul, mul_comm],
      show ((q : ℂ) ^ n) ^ 2 = (q : ℂ) ^ (2 * n) by rw [← pow_mul, mul_comm],
      show ((q : ℂ) ^ n) ^ 4 = (q : ℂ) ^ (4 * n) by rw [← pow_mul, mul_comm],
      show (q : ℂ) * (q : ℂ) ^ (2 * n) = (q : ℂ) ^ (2 * n + 1) by ring,
      show (q : ℂ) ^ 2 * (q : ℂ) ^ (4 * n) = (q : ℂ) ^ (4 * n + 2) by ring,
      show -(q : ℂ) ^ 3 * (q : ℂ) ^ (10 * n) = -(q : ℂ) ^ (10 * n + 3) by ring]
    field_simp [h1q, hd_ne]; ring
  have hp4 := (tendsto_qPochhammer_sq_nat 4 2 (by norm_num) n).pow 2
  have hp5 := tendsto_qPochhammer_sq_zpow (3 - 4 * (n : ℤ)) (3 / 2 - 2 * (n : ℝ))
    (by push_cast; ring) n
  have hp6 := (tendsto_qPochhammer_sq_nat (4 + 2 * n) (2 + (n : ℝ)) (by push_cast; ring) n).pow 2
  have h2pn_ne : (ascPochhammer ℝ n).eval (2 + (n : ℝ)) ≠ 0 :=
    ascPochhammer_eval_pos_ne_zero n (by positivity)
  have hden_ne : (P₂ : ℂ) ^ 3 * (P₃ : ℂ) ^ 3 * (P₂ : ℂ) ^ 3 * (P₄ : ℂ) ^ 2 *
      (P₅ : ℂ) * (P₆ : ℂ) ^ 2 ≠ 0 := by
    simp only [P₂, P₃, P₄, P₅, P₆, ne_eq, mul_eq_zero, pow_eq_zero_iff', Complex.ofReal_eq_zero,
      eval_one_ne, eval_two_ne, ascPochhammer_eval_three_halves_sub_two_mul_ne_zero, h2pn_ne]
    norm_num
  have hden_t :=
    (((((tendsto_qPochhammer_neg_sq 2 n).pow 3).mul ((tendsto_qPochhammer_sq_2 n).pow 3)).mul
      ((tendsto_qPochhammer_neg_sq 3 n).pow 3)).mul hp4).mul hp5 |>.mul hp6
  have hcomb :=
    ((((tendsto_qPochhammer_sq_1 n).pow 6).div hden_t hden_ne).mul
      ((tendsto_qPochhammer_fourth_inv n).mul (tendsto_qPochhammer_fourth_1 n))).mul hpoly
  have hlim_real :
      (P₁ ^ 6 / (P₂ ^ 3 * P₃ ^ 3 * P₂ ^ 3 * P₄ ^ 2 * P₅ * P₆ ^ 2)) * (Q₁ * Q₂) * Lpoly =
        guilleraSecondClassicalTerm n := by
    rw [guilleraSecondClassicalTerm_def]
    dsimp only [P₁, P₂, P₃, P₄, P₅, P₆, Q₁, Q₂, Lpoly]
    have h1024 : (-1 / 1024 : ℝ) ^ n = (-1 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ 10 := by
      rw [show (-1 / 1024 : ℝ) = (-1 : ℝ) / (1024 : ℝ) by norm_num, div_pow,
        show (1024 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 10 by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    have h2add := ascPochhammer_eval_two_mul_nat_add_two n
    rw [four_pow_eq_two_pow_sq] at h2add
    rw [ascPochhammer_eval_three_halves_sub_two_mul, h1024, four_pow_eq_two_pow_sq,
      mul_mul_mul_comm (((2 : ℝ) ^ n) ^ 2) _ (((2 : ℝ) ^ n) ^ 2), neg_quarter_mul_pos_quarter_eq]
    have h12 := eval_half_ne n; have h1 := eval_one_ne n
    have hm12 := ascPochhammer_eval_nat_sub_half_ne_zero n
    have h2n := two_pow_ne_zero n; have h2m1 := two_mul_nat_sub_one_ne_zero n
    have h2p1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have hsign : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    generalize (ascPochhammer ℝ n).eval (1 / 2) = e12, (ascPochhammer ℝ n).eval 1 = e1,
      (ascPochhammer ℝ n).eval 2 = e2, (ascPochhammer ℝ n).eval ((n : ℝ) - 1 / 2) = em12,
      (ascPochhammer ℝ n).eval (2 + (n : ℝ)) = e2n at h12 h1 hm12 h2pn_ne h2add ⊢
    rw [eq_div_of_mul_eq h2pn_ne h2add]
    field_simp [h2n, h1, h12, hm12, h2pn_ne, hsign, h2m1, h2p1]
    ring
    rw [mul_comm, pow_mul]
    norm_num
  refine tendsto_nhdsLT_one_of_Ioo n hcomb (by
    rw [← hlim_real]; dsimp only [P₁, P₂, P₃, P₄, P₅, P₆, Q₁, Q₂, Lpoly]; push_cast; rfl)
    fun q _ h1q_n ↦ ?_
  dsimp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  rw [guilleraSecondTerm_def]
  generalize TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) n = p1,
    TauCeti.qPochhammer (-((q : ℂ) ^ 2)) ((q : ℂ) ^ 2) n = p2,
    TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) n = p3,
    TauCeti.qPochhammer (-((q : ℂ) ^ 3)) ((q : ℂ) ^ 2) n = p4,
    TauCeti.qPochhammer ((q : ℂ) ^ 4) ((q : ℂ) ^ 2) n = p5,
    TauCeti.qPochhammer ((q : ℂ) ^ (3 - 4 * (n : ℤ))) ((q : ℂ) ^ 2) n = p6,
    TauCeti.qPochhammer ((q : ℂ) ^ (4 + 2 * n)) ((q : ℂ) ^ 2) n = p7,
    TauCeti.qPochhammer (q : ℂ)⁻¹ ((q : ℂ) ^ 4) n = r1,
    TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 4) n = r2
  set U := (1 - (q : ℂ)) ^ n
  have hA :
      (p1 / U) ^ 6 /
          (p2 ^ 3 * (p3 / U) ^ 3 * p4 ^ 3 * (p5 / U) ^ 2 * (p6 / U) * (p7 / U) ^ 2) *
          (r1 / U * (r2 / U)) =
        p1 ^ 6 / (p2 ^ 3 * p3 ^ 3 * p4 ^ 3 * p5 ^ 2 * p6 * p7 ^ 2) * (r1 * r2) := by
    have hL : (p1 / U) ^ 6 = (p1 ^ 6 * U ^ 2) / U ^ 8 := by
      rw [div_pow, show U ^ 8 = U ^ 6 * U ^ 2 by ring,
        mul_div_mul_right _ _ (pow_ne_zero 2 h1q_n)]
    have hD :
        p2 ^ 3 * (p3 / U) ^ 3 * p4 ^ 3 * (p5 / U) ^ 2 * (p6 / U) * (p7 / U) ^ 2 =
          (p2 ^ 3 * p3 ^ 3 * p4 ^ 3 * p5 ^ 2 * p6 * p7 ^ 2) / U ^ 8 := by
      simp only [div_pow]; ring
    have hR : r1 / U * (r2 / U) = (r1 * r2) / U ^ 2 := by rw [div_mul_div_comm, ← sq]
    rw [hL, hD, div_div_div_cancel_right₀ (pow_ne_zero 8 h1q_n), hR, div_mul_div_comm,
      mul_right_comm (p1 ^ 6) (U ^ 2) (r1 * r2), mul_div_mul_right _ _ (pow_ne_zero 2 h1q_n),
      ← div_mul_eq_mul_div]
  rw [hA, mul_div_assoc', mul_div_assoc', div_div]

/-- Right-hand side $q \to 1^-$ limit for Theorem 4 (`\label{qGuillerasecond}`, lines 1005--1110):
$\lim_{q \to 1^-} \frac{(1 - q)^3 q^2 (q + 1)^4 (1 - q^2)^2\,\mathrm{rhsRatioThree}(q)}{(1 - q)^5}
= \frac{128}{\pi^2}$. -/
theorem tendsto_guilleraSecond_rhs_div_nhdsLT_one :
    Tendsto
      (fun q : ℝ ↦
        ((1 - (q : ℂ)) ^ 3 * (q : ℂ) ^ 2 * ((q : ℂ) + 1) ^ 4 * (1 - (q : ℂ) ^ 2) ^ 2 *
            rhsRatioThree (q : ℂ)) / (1 - (q : ℂ)) ^ 5)
      (𝓝[<] 1) (𝓝 (((128 / Real.pi ^ 2 : ℝ) : ℂ))) := by
  have hfrac : Tendsto (fun q : ℝ ↦ (q : ℂ) ^ 2 * ((q : ℂ) + 1) ^ 6) (𝓝[<] 1) (𝓝 (64 : ℂ)) := by
    simpa only [Pi.mul_def, one_pow, one_mul, one_add_one_eq_two,
        show (2 : ℂ) ^ 6 = 64 by norm_num] using
      (tendsto_ofReal_nhdsLT_one.pow 2).mul
        ((tendsto_ofReal_nhdsLT_one.add (tendsto_const_nhds (x := (1 : ℂ)))).pow 6)
  have hlim := hfrac.mul tendsto_rhsRatioThree_nhdsLT_one
  rw [show (64 : ℂ) * ((2 / Real.pi ^ 2 : ℝ) : ℂ) = ((128 / Real.pi ^ 2 : ℝ) : ℂ) by
    push_cast; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have h1q := one_sub_ofReal_ne_zero_Ioo hq
  field_simp [h1q]; ring

end Theorem4QLimit

/-! ### Section 5 / Theorem 6: $q \to 1^-$ Limit -/

section Theorem6QLimit

/-- Termwise $q \to 1^-$ limit for Theorem 6 (`\label{Theoremposquart2}`, lines 1146--1158):
$\lim_{q \to 1^-} \frac{\mathrm{qGenTwoTerm}(n, q)}{(1 - q)^2} =
\frac{1}{2}\,\mathrm{halfRamanujanTerm}(n)$. -/
theorem tendsto_qGenTwoTerm_div_nhdsLT_one (n : ℕ) :
    Tendsto (fun q : ℝ ↦ qGenTwoTerm n (q : ℂ) / (1 - (q : ℂ)) ^ 2)
      (𝓝[<] 1) (𝓝 (((1 / 2 : ℝ) * halfRamanujanTerm n : ℂ))) := by
  let L₁ : ℝ := 2 * (n : ℝ) - 1
  let L₂ : ℝ := -(6 * (n : ℝ) + 1)
  let P₁ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (-1 / 2)
  let P₂ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2)
  let P₃ : ℝ := (2 : ℝ) ^ n
  let P₄ : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval 1
  have hf1 : Tendsto (fun q : ℝ ↦ ((q : ℂ) - (q : ℂ) ^ (2 * n)) / (1 - (q : ℂ)))
      (𝓝[<] 1) (𝓝 (L₁ : ℂ)) := by
    have h := tendsto_sub_natPow_div_one_sub_nhdsLT_one (2 * n)
    rwa [show ((2 * n : ℕ) : ℂ) - 1 = (L₁ : ℂ) by dsimp only [L₁]; push_cast; ring] at h
  have hf2 : Tendsto (fun q : ℝ ↦
      (2 * (q : ℂ) ^ (1 + 4 * n) - (q : ℂ) ^ (1 + 2 * n) - 1) / (1 - (q : ℂ)))
      (𝓝[<] 1) (𝓝 (L₂ : ℂ)) := by
    have hlin := (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (1 + 2 * n)).sub
      ((tendsto_const_nhds (x := (2 : ℂ))).mul
        (tendsto_one_sub_natPow_div_one_sub_nhdsLT_one (1 + 4 * n)))
    rw [show ((1 + 2 * n : ℕ) : ℂ) - 2 * ((1 + 4 * n : ℕ) : ℂ) = (L₂ : ℂ) by
      dsimp only [L₂]; push_cast; ring] at hlin
    exact hlin.congr fun q ↦ by ring
  have hf3 : Tendsto (fun q : ℝ ↦ (1 + (q : ℂ) ^ (2 * n)) * (1 + (q : ℂ) ^ (1 + 2 * n)))
      (𝓝[<] 1) (𝓝 (4 : ℂ)) := by
    simpa only [Pi.mul_def, one_pow, one_add_one_eq_two, show (2 : ℂ) * 2 = 4 by norm_num] using
      ((tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_ofReal_nhdsLT_one.pow (2 * n))).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_ofReal_nhdsLT_one.pow (1 + 2 * n)))
  have hp_neg1 : Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer (-1 : ℂ) ((q : ℂ) ^ 2) n)
      (𝓝[<] 1) (𝓝 (P₃ : ℂ)) := by
    have h := tendsto_qPochhammer_neg_one 2 n
    rwa [show (2 : ℂ) ^ n = (P₃ : ℂ) by dsimp only [P₃]; push_cast; rfl] at h
  have hden_ne : (P₃ : ℂ) * (P₃ : ℂ) * (P₄ : ℂ) ^ 3 ≠ 0 := by
    simp only [P₃, P₄, ne_eq, mul_eq_zero, pow_eq_zero_iff', Complex.ofReal_eq_zero, eval_one_ne]
    norm_num
  have hrat :=
    ((by simpa only [one_pow] using tendsto_ofReal_nhdsLT_one.pow (2 * n ^ 2) :
        Tendsto (fun q : ℝ ↦ (q : ℂ) ^ (2 * n ^ 2)) (𝓝[<] 1) (𝓝 1)).mul
      ((hf1.mul hf2).div hf3 (by norm_num))).mul
      (((tendsto_qPochhammer_sq_inv n).mul ((tendsto_qPochhammer_sq_1 n).pow 2)).div
        ((hp_neg1.mul (tendsto_qPochhammer_neg_sq 1 n)).mul ((tendsto_qPochhammer_sq_2 n).pow 3))
        hden_ne)
  have hlim_real :
      1 * (L₁ * L₂ / 4) * (P₁ * P₂ ^ 2 / (P₃ * P₃ * P₄ ^ 3)) =
        (1 / 2 : ℝ) * halfRamanujanTerm n := by
    rw [halfRamanujanTerm_def]
    dsimp only [L₁, L₂, P₁, P₂, P₃, P₄]
    have hneg := two_mul_sub_one_mul_ascPochhammer_neg_one_half n
    rw [show (1 / 4 : ℝ) ^ n = 1 / ((2 : ℝ) ^ n) ^ 2 by
        rw [one_div, inv_pow, four_pow_eq_two_pow_sq, ← one_div]]
    have h1 := eval_one_ne n; have h2n := two_pow_ne_zero n
    have h2m1 := two_mul_nat_sub_one_ne_zero n
    generalize (ascPochhammer ℝ n).eval (-1 / 2) = em12,
      (ascPochhammer ℝ n).eval (1 / 2) = e12, (ascPochhammer ℝ n).eval 1 = e1 at hneg h1 ⊢
    rw [eq_div_of_mul_eq h2m1 (show em12 * (2 * (n : ℝ) - 1) = -e12 by linear_combination hneg)]
    field_simp [h2n, h1, h2m1]; ring
  refine tendsto_nhdsLT_one_of_Ioo n hrat (by
    rw [← Complex.ofReal_mul (1 / 2 : ℝ) (halfRamanujanTerm n), ← hlim_real]
    dsimp only [L₁, L₂, P₁, P₂, P₃, P₄]; push_cast; rfl) fun q _ h1q_n ↦ ?_
  dsimp only [Pi.mul_apply, Pi.div_apply]
  rw [qGenTwoTerm_def]
  simp only [pow_one]
  have hfac1 :
      ((q : ℂ) - (q : ℂ) ^ (2 * n)) / (1 - (q : ℂ)) *
        ((2 * (q : ℂ) ^ (1 + 4 * n) - (q : ℂ) ^ (1 + 2 * n) - 1) / (1 - (q : ℂ))) /
        ((1 + (q : ℂ) ^ (2 * n)) * (1 + (q : ℂ) ^ (1 + 2 * n))) =
      (((q : ℂ) - (q : ℂ) ^ (2 * n)) *
          (2 * (q : ℂ) ^ (1 + 4 * n) - (q : ℂ) ^ (1 + 2 * n) - 1) /
        ((1 + (q : ℂ) ^ (2 * n)) * (1 + (q : ℂ) ^ (1 + 2 * n)))) / (1 - (q : ℂ)) ^ 2 := by
    rw [div_mul_div_comm, ← sq, div_right_comm]
  generalize TauCeti.qPochhammer (q : ℂ)⁻¹ ((q : ℂ) ^ 2) n = q1,
    TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) n = q2,
    TauCeti.qPochhammer (-1 : ℂ) ((q : ℂ) ^ 2) n = q3,
    TauCeti.qPochhammer (-(q : ℂ)) ((q : ℂ) ^ 2) n = q4,
    TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) n = q5
  set U := (1 - (q : ℂ)) ^ n
  have hfac2 :
      (q1 / U * (q2 / U) ^ 2) / (q3 * q4 * (q5 / U) ^ 3) =
        q1 * q2 ^ 2 / (q3 * q4 * q5 ^ 3) := by
    have hnum : q1 / U * (q2 / U) ^ 2 = (q1 * q2 ^ 2) / U ^ 3 := by
      rw [div_pow, div_mul_div_comm, show U * U ^ 2 = U ^ 3 by ring]
    have hden : q3 * q4 * (q5 / U) ^ 3 = (q3 * q4 * q5 ^ 3) / U ^ 3 := by rw [div_pow]; ring
    rw [hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero 3 h1q_n)]
  rw [hfac1, hfac2]; ring

/-- Right-hand side $q \to 1^-$ limit for Theorem 6 (`\label{Theoremposquart2}`, lines 1153--1158):
$\lim_{q \to 1^-} \frac{((1 - q)^2 (1 + q) / 2)\,\mathrm{rhsRatioTwo}(q)}{(1 - q)^2} =
\frac{1}{\pi}$. -/
theorem tendsto_qGenTwo_rhs_div_nhdsLT_one :
    Tendsto
      (fun q : ℝ ↦
        (((1 - (q : ℂ)) ^ 2 * (1 + (q : ℂ)) / 2) * rhsRatioTwo (q : ℂ)) / (1 - (q : ℂ)) ^ 2)
      (𝓝[<] 1) (𝓝 (((1 / Real.pi : ℝ) : ℂ))) := by
  have hfrac : Tendsto (fun q : ℝ ↦ (1 + (q : ℂ)) / 2) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
    simpa only [one_add_one_eq_two, div_self (by norm_num : (2 : ℂ) ≠ 0)] using
      ((tendsto_const_nhds (x := (1 : ℂ))).add tendsto_ofReal_nhdsLT_one).div_const (2 : ℂ)
  have hlim := hfrac.mul tendsto_rhsRatioTwo_nhdsLT_one
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have h1q := one_sub_ofReal_ne_zero_Ioo hq
  field_simp [h1q]

end Theorem6QLimit

end Papers.arxiv_2509_05897
