module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartosh Singh Bal, "Constancy of an
   Infinite Cyclotomic Product via Ramanujan Sums", arXiv:2511.16975 (v2),
   https://arxiv.org/abs/2511.16975v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16975.CyclotomicLogSeries

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Zeta-Function Cyclotomic Products and Quotients (Theorem 2.2, Remark 2.3 & Remark 2.4)

This module formalizes Theorem 2.2 and Remarks 2.3–2.4 of Hartosh Singh Bal,
*"Constancy of an Infinite Cyclotomic Product via Ramanujan Sums"* (`arXiv:2511.16975v2`):

1. **Theorem 2.2 (unconditional Euler–cyclotomic product for real $s > 1$)**:
   For every real $s > 1$ and $|z| < 1$,
   $$\sum_{i=1}^{\infty} \frac{1}{i^s} \log(1 - z^i)
   = \zeta(s) \sum_{i=1}^{\infty} \frac{1}{i^s} \log \hat{\Phi}_i(z),$$
   and in infinite-product form
   $$\prod_{i=1}^{\infty} (1 - z^i)^{-1/i^s}
   = \prod_{i=1}^{\infty} \hat{\Phi}_i(z)^{-\zeta(s)/i^s}.$$
2. **Remark 2.3 (branch convention)**:
   Holomorphic branches of $\log \hat{\Phi}_i(z)$ normalized at $z = 0$ and complex powers via
   $\hat{\Phi}_i(z)^a = \exp(a \log \hat{\Phi}_i(z))$ (implemented via `logPhiHat` and
   `phiHatRpow`).
3. **Remark 2.4 (cyclotomic quotient representation for $\zeta(s+1)$)**:
   For real $s > 0$ ($s + 1 > 1$) and $|z| < 1$ (including non-vanishing of the denominator
   for real $z \in (0, 1)$),
   $$\zeta(s + 1) = \frac{\sum_{i=1}^{\infty} \frac{1}{i^{s+1}} \log(1 - z^i)}
     {\log(1 - z) + \sum_{i=2}^{\infty} \frac{1}{i^{s+1}} \log \Phi_i(z)}.$$

## Main declarations

- `Papers.arxiv_2511_16975.riemannZeta_ofReal_pos`,
  `Papers.arxiv_2511_16975.ofReal_riemannZeta_re`: Reality and positivity of $\zeta(s)$ for
  real $s > 1$.
- `Papers.arxiv_2511_16975.tsum_rpow_log_one_sub_pow_eq`,
  `Papers.arxiv_2511_16975.tsum_rpow_log_phiHat_eq`: Unconditional Dirichlet-divisor and
  Ramanujan-sum series identities for real $s > 1$ and $|z| < 1$.
- `Papers.arxiv_2511_16975.theorem_2_2_log_identity`,
  `Papers.arxiv_2511_16975.theorem_2_2_prod_identity`,
  `Papers.arxiv_2511_16975.theorem_2_2_prod_identity_ofReal`: Theorem 2.2 in logarithmic and
  infinite-product forms (both partial-product convergence and `∏'`).
- `Papers.arxiv_2511_16975.zetaCyclotomicDenominator`,
  `Papers.arxiv_2511_16975.zetaCyclotomicDenominator_def`,
  `Papers.arxiv_2511_16975.remark_2_4_zeta_succ_mul`,
  `Papers.arxiv_2511_16975.remark_2_4_denominator_ne_zero_of_Ioo`,
  `Papers.arxiv_2511_16975.remark_2_4_zeta_succ_eq_div`,
  `Papers.arxiv_2511_16975.remark_2_4_zeta_succ_eq_div_ofReal`: Remark 2.4 and
  non-vanishing of the denominator on $(0, 1)$.

## Source correspondence

- `arxivupdate__1_.tex` (`arXiv:2511.16975v2`):
  - Section 2, Theorem 2.2 (lines 233–271): `theorem_2_2_log_identity`,
    `theorem_2_2_prod_identity`, `theorem_2_2_prod_identity_ofReal`.
  - Section 2, Remark 2.3 (Branch convention, lines 273–286): implemented via `logPhiHat` and
    `phiHatRpow`.
  - Section 2, Remark 2.4 ($\zeta(s + 1)$ quotient identity, lines 289–298):
    `zetaCyclotomicDenominator`, `remark_2_4_zeta_succ_mul`,
    `remark_2_4_denominator_ne_zero_of_Ioo`, `remark_2_4_zeta_succ_eq_div`,
    `remark_2_4_zeta_succ_eq_div_ofReal`.
-/

open Filter Topology

namespace Papers.arxiv_2511_16975

public section

/-- For real `s > 1`, `riemannZeta (s : ℂ)` has strictly positive real part and zero imaginary
part. -/
theorem riemannZeta_ofReal_pos {s : ℝ} (hs : 1 < s) :
    0 < (riemannZeta (s : ℂ)).re ∧ (riemannZeta (s : ℂ)).im = 0 := by
  refine ⟨riemannZeta_re_pos_of_one_lt hs, ?_⟩
  have hre : 1 < (s : ℂ).re := by simpa using hs
  rw [zeta_eq_tsum_one_div_nat_cpow hre]
  have hcast :
      (∑' n : ℕ, 1 / (n : ℂ) ^ (s : ℂ)) =
        ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ s : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
      ← Complex.ofReal_one, ← Complex.ofReal_div]
  rw [hcast, Complex.ofReal_im]

/-- For real `s > 1`, `((riemannZeta (s : ℂ)).re : ℂ) = riemannZeta (s : ℂ)`. -/
theorem ofReal_riemannZeta_re {s : ℝ} (hs : 1 < s) :
    ((riemannZeta (s : ℂ)).re : ℂ) = riemannZeta (s : ℂ) :=
  Complex.ext rfl (riemannZeta_ofReal_pos hs).2.symm

private lemma norm_pow_succ_le_of_lt_one {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    ‖z ^ (n + 1)‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero n)

private lemma one_sub_pow_succ_ne_zero {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    1 - z ^ (n + 1) ≠ 0 := by
  intro h0
  have h1 : z ^ (n + 1) = 1 := (sub_eq_zero.mp h0).symm
  have hnorm := norm_pow_succ_le_of_lt_one hz n
  rw [h1, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma sigma_divisor_mk_eq {n₁ n₂ d₁ d₂ : ℕ}
    {h₁ : d₁ ∈ (n₁ + 1).divisors} {h₂ : d₂ ∈ (n₂ + 1).divisors}
    (hn : n₁ = n₂) (hd : d₁ = d₂) :
    (⟨n₁, ⟨d₁, h₁⟩⟩ : Σ n : ℕ, { d : ℕ // d ∈ (n + 1).divisors }) = ⟨n₂, ⟨d₂, h₂⟩⟩ := by
  subst hn hd
  rfl

private lemma summable_double_divisor_series {s : ℝ} (hs : 1 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦
      ((1 : ℂ) / (((p.1 + 1 : ℕ) : ℝ) ^ s : ℝ)) *
        (-(z ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ)))) := by
  have hp_summ : Summable (fun a : ℕ ↦ (1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ s) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
  have hg_summ : Summable (fun k : ℕ ↦ ‖z‖ ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg z) hz)
  have hprod : Summable (fun p : ℕ × ℕ ↦
      ((1 : ℝ) / ((p.1 + 1 : ℕ) : ℝ) ^ s) * ‖z‖ ^ (p.2 + 1)) :=
    hp_summ.mul_of_nonneg hg_summ
      (fun a ↦ by positivity) (fun k ↦ pow_nonneg (norm_nonneg z) (k + 1))
  refine Summable.of_norm_bounded hprod fun ⟨a, k⟩ ↦ ?_
  have ha_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) ^ s := by positivity
  have hk_one : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos k)
  have hpow_le : ‖z‖ ^ ((a + 1) * (k + 1)) ≤ ‖z‖ ^ (k + 1) :=
    pow_le_pow_of_le_one (norm_nonneg z) hz.le (Nat.le_mul_of_pos_left (k + 1) (Nat.succ_pos a))
  rw [norm_mul, norm_neg, norm_div, norm_div, norm_one, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ha_pos.le, Complex.norm_natCast]
  calc ((1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ s) * (‖z‖ ^ ((a + 1) * (k + 1)) / ((k + 1 : ℕ) : ℝ))
      ≤ ((1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ s) * (‖z‖ ^ (k + 1) / 1) := by gcongr
    _ = ((1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ s) * ‖z‖ ^ (k + 1) := by rw [div_one]

private def divisorSigmaEquiv : ℕ × ℕ ≃ Σ n : ℕ, { d : ℕ // d ∈ (n + 1).divisors } where
  toFun p :=
    ⟨(p.1 + 1) * (p.2 + 1) - 1,
      ⟨p.1 + 1, Nat.mem_divisors.mpr ⟨⟨p.2 + 1, by
        have h1 : 1 ≤ (p.1 + 1) * (p.2 + 1) :=
          Nat.mul_pos (Nat.succ_pos p.1) (Nat.succ_pos p.2)
        omega⟩, Nat.succ_ne_zero _⟩⟩⟩
  invFun q := (q.2.1 - 1, (q.1 + 1) / q.2.1 - 1)
  left_inv := fun ⟨a, k⟩ ↦ by
    have h1 : 1 ≤ (a + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos k)
    have hsub : (a + 1) * (k + 1) - 1 + 1 = (a + 1) * (k + 1) := by omega
    ext <;> simp [hsub, Nat.mul_div_cancel_left _ (Nat.succ_pos a)]
  right_inv := fun ⟨n, ⟨d, hd⟩⟩ ↦ by
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hq_pos : 0 < (n + 1) / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) hd_pos
    have hmul : d * ((n + 1) / d) = n + 1 := Nat.mul_div_cancel' hdvd
    have hd1 : d - 1 + 1 = d := by omega
    have hq1 : (n + 1) / d - 1 + 1 = (n + 1) / d := by omega
    refine sigma_divisor_mk_eq ?_ hd1
    rw [hd1, hq1, hmul, Nat.add_sub_cancel]

private lemma mul_log_one_sub_pow_succ_eq_tsum (c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (i : ℕ) :
    c * Complex.log (1 - z ^ (i + 1)) =
      ∑' k : ℕ, c * (-(z ^ ((i + 1) * (k + 1)) / ((k + 1 : ℕ) : ℂ))) := by
  have hlog := (Complex.hasSum_taylorSeries_neg_log' (norm_pow_succ_le_of_lt_one hz i)).neg
  rw [neg_neg] at hlog
  rw [← hlog.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← pow_mul]
  push_cast
  rfl

private lemma summable_rpow_log_one_sub_pow {s : ℝ} (hs : 1 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun i : ℕ ↦
      ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) * Complex.log (1 - z ^ (i + 1))) := by
  simp_rw [mul_log_one_sub_pow_succ_eq_tsum _ hz]
  exact (summable_double_divisor_series hs hz).prod

/-- Unconditional divisor expansion for `s > 1` and `‖z‖ < 1`:
`∑_{i ≥ 1} (1 / i^s) log(1 - z^i) = -∑_{n ≥ 1} (σ_{1-s}(n) / n) z^n`. -/
theorem tsum_rpow_log_one_sub_pow_eq {s : ℝ} (hs : 1 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' i : ℕ, ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) * Complex.log (1 - z ^ (i + 1))) =
      -∑' n : ℕ,
        ((∑ d ∈ (n + 1).divisors, (d : ℝ) ^ (1 - s) : ℝ) / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) := by
  simp_rw [mul_log_one_sub_pow_succ_eq_tsum _ hz]
  have hdouble := summable_double_divisor_series hs hz
  rw [← hdouble.tsum_prod]
  let e := divisorSigmaEquiv
  have hre : ∀ p : ℕ × ℕ,
      ((1 : ℂ) / (((p.1 + 1 : ℕ) : ℝ) ^ s : ℝ)) *
        (-(z ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ))) =
      ((1 : ℂ) / ((((e p).2.1 : ℕ) : ℝ) ^ s : ℝ)) *
        (-(z ^ ((e p).1 + 1) / ((((e p).1 + 1) / (e p).2.1 : ℕ) : ℂ))) := by
    rintro ⟨a, k⟩
    have h1 : 1 ≤ (a + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos k)
    have hsub : (a + 1) * (k + 1) - 1 + 1 = (a + 1) * (k + 1) := by omega
    dsimp only [e, divisorSigmaEquiv, Equiv.coe_fn_mk]
    simp [hsub, Nat.mul_div_cancel_left _ (Nat.succ_pos a)]
  have hreindex :
      (∑' p : ℕ × ℕ,
        ((1 : ℂ) / (((p.1 + 1 : ℕ) : ℝ) ^ s : ℝ)) *
          (-(z ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ)))) =
      ∑' q : Σ n : ℕ, { d : ℕ // d ∈ (n + 1).divisors },
        ((1 : ℂ) / (((q.2.1 : ℕ) : ℝ) ^ s : ℝ)) *
          (-(z ^ (q.1 + 1) / (((q.1 + 1) / q.2.1 : ℕ) : ℂ))) := by
    rw [← e.tsum_eq]
    exact tsum_congr hre
  have hdouble_sigma :
      Summable (fun q : Σ n : ℕ, { d : ℕ // d ∈ (n + 1).divisors } ↦
        ((1 : ℂ) / (((q.2.1 : ℕ) : ℝ) ^ s : ℝ)) *
          (-(z ^ (q.1 + 1) / (((q.1 + 1) / q.2.1 : ℕ) : ℂ)))) := by
    rw [← e.summable_iff]
    exact hdouble.congr hre
  rw [hreindex, hdouble_sigma.tsum_sigma, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, Finset.sum_coe_sort (n + 1).divisors (fun d ↦
    ((1 : ℂ) / (((d : ℕ) : ℝ) ^ s : ℝ)) * (-(z ^ (n + 1) / (((n + 1) / d : ℕ) : ℂ))))]
  have hterm : ∀ d ∈ (n + 1).divisors,
      ((1 : ℂ) / (((d : ℕ) : ℝ) ^ s : ℝ)) * (-(z ^ (n + 1) / (((n + 1) / d : ℕ) : ℂ))) =
      -(((d : ℝ) ^ (1 - s) : ℝ) / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) := by
    intro d hd
    have hdvd : d ∣ n + 1 := Nat.dvd_of_mem_divisors hd
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
    have hqpos : (0 : ℝ) < (((n + 1) / d : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd)
        (Nat.pos_of_mem_divisors hd))
    have hmul : ((n + 1 : ℕ) : ℂ) = (d : ℂ) * (((n + 1) / d : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    have hrpow : (((d : ℝ) ^ (1 - s) : ℝ) : ℂ) =
        (d : ℂ) * (((d : ℝ) ^ s : ℝ) : ℂ)⁻¹ := by
      rw [Real.rpow_sub hdpos, Real.rpow_one, div_eq_mul_inv, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hmul, hrpow]
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have hq0 : (((n + 1) / d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
    have hds0 : (((d : ℝ) ^ s : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos hdpos s).ne'
    field_simp [hd0, hq0, hds0]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← Complex.ofReal_sum, neg_mul]

private lemma abs_ramanujanSum_cast_le_sq (m a : ℕ) :
    |(ArithmeticFunction.ramanujanSum (m + 1) (a + 1) : ℝ)| ≤
      ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
  have hnat : (ArithmeticFunction.ramanujanSum (m + 1) (a + 1)).natAbs ≤
      (m + 1) * (m + 1) := by
    refine (ArithmeticFunction.natAbs_ramanujanSum_le_sum_divisors
      (Nat.succ_pos m) (a + 1)).trans ?_
    calc ∑ d ∈ (m + 1).divisors, d
        ≤ ∑ _d ∈ (m + 1).divisors, (m + 1) :=
          Finset.sum_le_sum fun d hd ↦
            Nat.le_of_dvd (Nat.succ_pos m) (Nat.dvd_of_mem_divisors hd)
      _ = (m + 1).divisors.card * (m + 1) := by simp
      _ ≤ (m + 1) * (m + 1) := by
          gcongr
          have hsub : (m + 1).divisors ⊆ Finset.Icc 1 (m + 1) := by
            intro d hd
            rw [Finset.mem_Icc]
            exact ⟨Nat.pos_of_mem_divisors hd,
              Nat.le_of_dvd (Nat.succ_pos m) (Nat.dvd_of_mem_divisors hd)⟩
          calc (m + 1).divisors.card ≤ (Finset.Icc 1 (m + 1)).card := Finset.card_le_card hsub
            _ = m + 1 := by simp
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast hnat

private lemma summable_double_ramanujan_series {s : ℝ} (hs : 1 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦
      ((1 : ℂ) / (((p.1 + 1 : ℕ) : ℝ) ^ s : ℝ)) *
        (-((ArithmeticFunction.ramanujanSum (p.2 + 1) (p.1 + 1) : ℂ) /
          ((p.2 + 1 : ℕ) : ℂ)) * z ^ (p.2 + 1))) := by
  have hp_summ : Summable (fun a : ℕ ↦ (1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ s) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
  have hz1 : ‖‖z‖‖ < 1 := by rwa [norm_norm]
  have hg_summ : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖z‖ ^ (m + 1)) := by
    have h1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 1 * ‖z‖ ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hz1
    refine ((summable_nat_add_iff 1).mpr h1).congr fun m ↦ ?_
    rw [pow_one]
  have hprod : Summable (fun p : ℕ × ℕ ↦
      ((1 : ℝ) / ((p.1 + 1 : ℕ) : ℝ) ^ s) * (((p.2 + 1 : ℕ) : ℝ) * ‖z‖ ^ (p.2 + 1))) :=
    hp_summ.mul_of_nonneg hg_summ
      (fun a ↦ by positivity) (fun m ↦ by positivity)
  refine Summable.of_norm_bounded hprod fun ⟨a, m⟩ ↦ ?_
  have ha_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) ^ s := by positivity
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hram_le := abs_ramanujanSum_cast_le_sq m a
  rw [norm_mul, norm_mul, norm_neg, norm_div, norm_div, norm_one, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ha_pos.le, Complex.norm_intCast, Complex.norm_natCast]
  have hstep1 :
      |(ArithmeticFunction.ramanujanSum (m + 1) (a + 1) : ℝ)| / ((m + 1 : ℕ) : ℝ) *
          ‖z‖ ^ (m + 1) ≤
        ((m + 1 : ℕ) : ℝ) * ‖z‖ ^ (m + 1) := by
    have hdiv :
        |(ArithmeticFunction.ramanujanSum (m + 1) (a + 1) : ℝ)| / ((m + 1 : ℕ) : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hm_pos]
      exact hram_le
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  exact mul_le_mul_of_nonneg_left hstep1 (by positivity)

private lemma rpow_mul_logPhiHat_eq_tsum (s : ℝ) {z : ℂ} (hz : ‖z‖ < 1) (i : ℕ) :
    ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) * logPhiHat (i + 1) z =
      ∑' n : ℕ,
        ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) *
          (-((ArithmeticFunction.ramanujanSum (n + 1) (i + 1) : ℂ) /
            ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)) := by
  have hsum := ((summable_ramanujanSum_div_mul_pow (Nat.succ_pos i) hz).hasSum.neg.mul_left
    ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ))).tsum_eq.symm
  rw [logPhiHat_def]
  refine hsum.trans (tsum_congr fun n ↦ ?_)
  ring

private lemma summable_rpow_logPhiHat {s : ℝ} (hs : 1 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun i : ℕ ↦ ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) * logPhiHat (i + 1) z) := by
  simp_rw [rpow_mul_logPhiHat_eq_tsum s hz]
  exact (summable_double_ramanujan_series hs hz).prod

/-- Unconditional cyclotomic logarithmic expansion for `s > 1` and `‖z‖ < 1`:
`ζ(s) * ∑_{i ≥ 1} (1 / i^s) logPhiHat i z = -∑_{n ≥ 1} (σ_{1-s}(n) / n) z^n`. -/
theorem tsum_rpow_log_phiHat_eq {s : ℝ} (hs : 1 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    riemannZeta (s : ℂ) *
      (∑' i : ℕ, ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) * logPhiHat (i + 1) z) =
      -∑' n : ℕ,
        ((∑ d ∈ (n + 1).divisors, (d : ℝ) ^ (1 - s) : ℝ) / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) := by
  simp_rw [rpow_mul_logPhiHat_eq_tsum s hz]
  have hdouble := summable_double_ramanujan_series hs hz
  rw [hdouble.tsum_comm.symm, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have hinner :
      (∑' i : ℕ,
        ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) *
          (-((ArithmeticFunction.ramanujanSum (n + 1) (i + 1) : ℂ) /
            ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1))) =
      -(((∑' i : ℕ,
        (ArithmeticFunction.ramanujanSum (n + 1) (i + 1) : ℝ) /
          ((i + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) := by
    have hterm_i : ∀ i : ℕ,
        ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) *
          (-((ArithmeticFunction.ramanujanSum (n + 1) (i + 1) : ℂ) /
            ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)) =
        (((ArithmeticFunction.ramanujanSum (n + 1) (i + 1) : ℝ) /
          ((i + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ) * (-(z ^ (n + 1) / ((n + 1 : ℕ) : ℂ))) := by
      intro i
      push_cast
      ring
    simp_rw [hterm_i, tsum_mul_right, ← Complex.ofReal_tsum]
    ring
  rw [hinner, ← ofReal_riemannZeta_re hs]
  have hzeta : ((riemannZeta (s : ℂ)).re : ℂ) *
      (((∑' i : ℕ,
        (ArithmeticFunction.ramanujanSum (n + 1) (i + 1) : ℝ) /
          ((i + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ)) =
      ((∑ d ∈ (n + 1).divisors, (d : ℝ) ^ (1 - s) : ℝ) : ℂ) := by
    exact_mod_cast ArithmeticFunction.riemannZeta_re_mul_tsum_ramanujanSum_div_rpow
      hs (Nat.succ_pos n)
  calc ((riemannZeta (s : ℂ)).re : ℂ) *
        (-(((∑' i : ℕ,
          (ArithmeticFunction.ramanujanSum (n + 1) (i + 1) : ℝ) /
            ((i + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1))
      = -((((riemannZeta (s : ℂ)).re : ℂ) *
          (((∑' i : ℕ,
            (ArithmeticFunction.ramanujanSum (n + 1) (i + 1) : ℝ) /
              ((i + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ))) / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) := by
        ring
    _ = -(((∑ d ∈ (n + 1).divisors, (d : ℝ) ^ (1 - s) : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ) *
          z ^ (n + 1)) := by
        rw [hzeta]
        ring

/-- **Theorem 2.2 (logarithmic form)**: For every real `s > 1` and `|z| < 1`,
`∑_{i ≥ 1} (1 / i^s) log(1 - z^i) = ζ(s) * ∑_{i ≥ 1} (1 / i^s) logPhiHat i z`. -/
theorem theorem_2_2_log_identity {s : ℝ} (hs : 1 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' i : ℕ, ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) * Complex.log (1 - z ^ (i + 1))) =
      riemannZeta (s : ℂ) *
        (∑' i : ℕ, ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) * logPhiHat (i + 1) z) :=
  (tsum_rpow_log_one_sub_pow_eq hs hz).trans (tsum_rpow_log_phiHat_eq hs hz).symm

/-- **Theorem 2.2 (infinite product form)**: For every real `s > 1` and `|z| < 1`, the Euler
product `∏_{i ≥ 1} (1 - z^i)^{-1 / i^s}` and the cyclotomic product
`∏_{i ≥ 1} Φ̂_i(z)^{-ζ(s) / i^s}` converge to the exact same complex number, both as limits of
partial products and as `∏'`. -/
theorem theorem_2_2_prod_identity {s : ℝ} (hs : 1 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ L : ℂ,
      Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range N,
        (1 - z ^ (i + 1)) ^ (-((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)))) atTop (𝓝 L) ∧
      Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range N,
        phiHatRpow (i + 1) (-((riemannZeta (s : ℂ)).re / ((i + 1 : ℕ) : ℝ) ^ s)) z)
        atTop (𝓝 L) ∧
      (∏' i : ℕ, (1 - z ^ (i + 1)) ^ (-((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)))) =
        ∏' i : ℕ, phiHatRpow (i + 1) (-((riemannZeta (s : ℂ)).re / ((i + 1 : ℕ) : ℝ) ^ s)) z := by
  let S₁ := ∑' i : ℕ, ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) * Complex.log (1 - z ^ (i + 1))
  let S₂ := riemannZeta (s : ℂ) *
    (∑' i : ℕ, ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) * logPhiHat (i + 1) z)
  have hS : S₁ = S₂ := theorem_2_2_log_identity hs hz
  have hprod1 : HasProd
      (fun i : ℕ ↦ (1 - z ^ (i + 1)) ^ (-((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ))))
      (Complex.exp (-S₁)) := by
    have hsum1 := (summable_rpow_log_one_sub_pow hs hz).hasSum.neg.cexp
    have hfun : Complex.exp ∘ (fun i : ℕ ↦
        -(((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) * Complex.log (1 - z ^ (i + 1)))) =
        fun i : ℕ ↦ (1 - z ^ (i + 1)) ^ (-((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ))) := by
      funext i
      dsimp only [Function.comp_apply]
      rw [Complex.cpow_def_of_ne_zero (one_sub_pow_succ_ne_zero hz i)]
      congr 1
      ring
    rwa [hfun] at hsum1
  have hprod2 : HasProd
      (fun i : ℕ ↦ phiHatRpow (i + 1) (-((riemannZeta (s : ℂ)).re / ((i + 1 : ℕ) : ℝ) ^ s)) z)
      (Complex.exp (-S₁)) := by
    have hsum2 := (((summable_rpow_logPhiHat hs hz).hasSum.mul_left
      (riemannZeta (s : ℂ))).neg).cexp
    have hfun : Complex.exp ∘ (fun i : ℕ ↦
        -(riemannZeta (s : ℂ) *
          (((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) * logPhiHat (i + 1) z))) =
        fun i : ℕ ↦
          phiHatRpow (i + 1) (-((riemannZeta (s : ℂ)).re / ((i + 1 : ℕ) : ℝ) ^ s)) z := by
      funext i
      dsimp only [Function.comp_apply]
      rw [phiHatRpow_eq_exp_mul_logPhiHat, Complex.ofReal_neg, Complex.ofReal_div,
        ofReal_riemannZeta_re hs]
      congr 1
      ring
    rw [hfun] at hsum2
    rw [hS]
    exact hsum2
  exact ⟨Complex.exp (-S₁), hprod1.tendsto_prod_nat, hprod2.tendsto_prod_nat,
    hprod1.tprod_eq.trans hprod2.tprod_eq.symm⟩

/-- **Theorem 2.2 (infinite product form on `x ∈ (-1, 1)`)**: For real `s > 1` and real
`x ∈ (-1, 1)`, the Euler product and the cyclotomic product with principal complex powers
`Φ̂_i(x)^{-ζ(s)/i^s}` converge to the exact same limit and have equal `∏'`. -/
theorem theorem_2_2_prod_identity_ofReal {s : ℝ} (hs : 1 < s) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ L : ℂ,
      Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range N,
        (1 - (x : ℂ) ^ (i + 1)) ^ (-((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ))))
        atTop (𝓝 L) ∧
      Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range N,
        (phiHat (i + 1) (x : ℂ)) ^ (-riemannZeta (s : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)))
        atTop (𝓝 L) ∧
      (∏' i : ℕ, (1 - (x : ℂ) ^ (i + 1)) ^ (-((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)))) =
        ∏' i : ℕ,
          (phiHat (i + 1) (x : ℂ)) ^ (-riemannZeta (s : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_lt.mpr hx
  have hcpow : ∀ i : ℕ,
      phiHatRpow (i + 1) (-((riemannZeta (s : ℂ)).re / ((i + 1 : ℕ) : ℝ) ^ s)) (x : ℂ) =
        (phiHat (i + 1) (x : ℂ)) ^ (-riemannZeta (s : ℂ) / (((i + 1 : ℕ) : ℝ) ^ s : ℝ)) := by
    intro i
    rw [phiHatRpow_ofReal_eq_cpow (Nat.succ_pos i) _ hx, Complex.ofReal_neg, Complex.ofReal_div,
      ofReal_riemannZeta_re hs, neg_div]
  simpa only [hcpow] using theorem_2_2_prod_identity hs hx_norm

/-- The cyclotomic denominator series in Remark 2.4:
`log(1 - z) + ∑_{i ≥ 2} (1 / i^{s+1}) logPhiHat i z`. -/
noncomputable def zetaCyclotomicDenominator (s : ℝ) (z : ℂ) : ℂ :=
  Complex.log (1 - z) +
    ∑' i : ℕ, ((1 : ℂ) / (((i + 2 : ℕ) : ℝ) ^ (s + 1) : ℝ)) * logPhiHat (i + 2) z

/-- Definitional formula for `zetaCyclotomicDenominator`. -/
theorem zetaCyclotomicDenominator_def (s : ℝ) (z : ℂ) :
    zetaCyclotomicDenominator s z =
      Complex.log (1 - z) +
        ∑' i : ℕ, ((1 : ℂ) / (((i + 2 : ℕ) : ℝ) ^ (s + 1) : ℝ)) * logPhiHat (i + 2) z :=
  by rfl

/-- **Remark 2.4 (cross-multiplied identity for `s > 0` and `|z| < 1`)**:
`ζ(s + 1) * zetaCyclotomicDenominator s z = ∑_{i ≥ 1} (1 / i^{s+1}) log(1 - z^i)`. -/
theorem remark_2_4_zeta_succ_mul {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    riemannZeta ((s + 1 : ℝ) : ℂ) * zetaCyclotomicDenominator s z =
      ∑' i : ℕ, ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ (s + 1) : ℝ)) *
        Complex.log (1 - z ^ (i + 1)) := by
  have hs1 : 1 < s + 1 := by linarith
  have hthm := (theorem_2_2_log_identity hs1 hz).symm
  have hsumm := summable_rpow_logPhiHat hs1 hz
  rw [hsumm.tsum_eq_zero_add] at hthm
  simp only [zero_add, Nat.cast_one, Real.one_rpow, Complex.ofReal_one, div_one, one_mul,
    logPhiHat_one hz] at hthm
  exact hthm

/-- **Remark 2.4 (non-vanishing of the denominator on `z ∈ (0, 1)`)**: For every real `s > 0`
and real `x ∈ (0, 1)`, `zetaCyclotomicDenominator s x` is strictly nonzero. -/
theorem remark_2_4_denominator_ne_zero_of_Ioo {s : ℝ} (hs : 0 < s) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    zetaCyclotomicDenominator s (x : ℂ) ≠ 0 := by
  intro hden0
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    exact hx.2
  have hmul := remark_2_4_zeta_succ_mul hs hx_norm
  rw [hden0, mul_zero] at hmul
  have hs1 : 1 < s + 1 := by linarith
  have hC := summable_rpow_log_one_sub_pow hs1 hx_norm
  have hcast : ∀ i : ℕ,
      ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ (s + 1) : ℝ)) * Complex.log (1 - (x : ℂ) ^ (i + 1)) =
        ((((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ (s + 1)) * Real.log (1 - x ^ (i + 1)) : ℝ) : ℂ) := by
    intro i
    have hpos : 0 < 1 - x ^ (i + 1) := by
      have : x ^ (i + 1) < 1 := pow_lt_one₀ hx.1.le hx.2 (Nat.succ_ne_zero i)
      linarith
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_log hpos.le, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  have hsummR : Summable (fun i : ℕ ↦
      ((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ (s + 1)) * Real.log (1 - x ^ (i + 1))) := by
    refine (Complex.reCLM.summable hC).congr fun i ↦ ?_
    rw [hcast i]
    exact Complex.ofReal_re _
  have hnonpos : ∀ i : ℕ,
      ((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ (s + 1)) * Real.log (1 - x ^ (i + 1)) ≤ 0 := by
    intro i
    have hpos : 0 < 1 - x ^ (i + 1) := by
      have : x ^ (i + 1) < 1 := pow_lt_one₀ hx.1.le hx.2 (Nat.succ_ne_zero i)
      linarith
    have hle1 : 1 - x ^ (i + 1) ≤ 1 := by
      have : 0 < x ^ (i + 1) := pow_pos hx.1 (i + 1)
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos hpos.le hle1)
  have h0_neg :
      ((1 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ (s + 1)) * Real.log (1 - x ^ (0 + 1)) < 0 := by
    have hpos : 0 < 1 - x := by linarith [hx.2]
    have hlt1 : 1 - x < 1 := by linarith [hx.1]
    simpa using Real.log_neg hpos hlt1
  have hnum_neg :
      ∑' i : ℕ, ((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ (s + 1)) * Real.log (1 - x ^ (i + 1)) < 0 := by
    have hpos := hsummR.neg.tsum_pos (fun i ↦ neg_nonneg.mpr (hnonpos i)) 0 (neg_pos.mpr h0_neg)
    rw [tsum_neg, neg_pos] at hpos
    exact hpos
  have hre :
      (∑' i : ℕ, ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ (s + 1) : ℝ)) *
        Complex.log (1 - (x : ℂ) ^ (i + 1))).re =
      ∑' i : ℕ, ((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ (s + 1)) * Real.log (1 - x ^ (i + 1)) := by
    rw [Complex.re_tsum hC]
    exact tsum_congr fun i ↦ by rw [hcast i, Complex.ofReal_re]
  have h0re := congrArg Complex.re hmul
  rw [Complex.zero_re, hre] at h0re
  linarith

/-- **Remark 2.4 (quotient formula for `ζ(s + 1)`)**: For `s > 0` and `|z| < 1`, whenever
`zetaCyclotomicDenominator s z ≠ 0` (such as for every `z ∈ (0, 1)`),
`ζ(s + 1) = (∑_{i ≥ 1} (1 / i^{s+1}) log(1 - z^i)) / zetaCyclotomicDenominator s z`. -/
theorem remark_2_4_zeta_succ_eq_div {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ < 1)
    (hden : zetaCyclotomicDenominator s z ≠ 0) :
    riemannZeta ((s + 1 : ℝ) : ℂ) =
      (∑' i : ℕ, ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ (s + 1) : ℝ)) *
        Complex.log (1 - z ^ (i + 1))) / zetaCyclotomicDenominator s z :=
  eq_div_of_mul_eq hden (remark_2_4_zeta_succ_mul hs hz)

/-- **Remark 2.4 (quotient formula on `x ∈ (0, 1)` with `Polynomial.cyclotomic`)**: For `s > 0`
and real `x ∈ (0, 1)`,
`ζ(s + 1) = (∑_{i ≥ 1} (1 / i^{s+1}) log(1 - x^i)) /`
`(log(1 - x) + ∑_{i ≥ 2} (1 / i^{s+1}) log(Φ_i(x)))`. -/
theorem remark_2_4_zeta_succ_eq_div_ofReal {s : ℝ} (hs : 0 < s) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    riemannZeta ((s + 1 : ℝ) : ℂ) =
      (∑' i : ℕ, ((1 : ℂ) / (((i + 1 : ℕ) : ℝ) ^ (s + 1) : ℝ)) *
        Complex.log (1 - (x : ℂ) ^ (i + 1))) /
      (Complex.log (1 - (x : ℂ)) +
        ∑' i : ℕ, ((1 : ℂ) / (((i + 2 : ℕ) : ℝ) ^ (s + 1) : ℝ)) *
          Complex.log ((Polynomial.cyclotomic (i + 2) ℂ).eval (x : ℂ))) := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    exact hx.2
  have hx_oo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hdiv := remark_2_4_zeta_succ_eq_div hs hx_norm
    (remark_2_4_denominator_ne_zero_of_Ioo hs hx)
  rw [zetaCyclotomicDenominator_def] at hdiv
  refine hdiv.trans ?_
  congr 2
  refine tsum_congr fun i ↦ ?_
  rw [logPhiHat_ofReal_eq_log_cyclotomic (by omega : 2 ≤ i + 2) hx_oo]

end

end Papers.arxiv_2511_16975
