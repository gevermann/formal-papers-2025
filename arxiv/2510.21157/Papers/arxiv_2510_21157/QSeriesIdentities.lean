module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, Avi Mukhopadhyay,
   "Transformation of Third Order Mock Theta Functions and New $q$-Series Identities",
   arXiv:2510.21157, https://arxiv.org/abs/2510.21157. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21157.Defs
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.Summation
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.QTheta
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Dedekind Eta, Euler Product, and Classical $q$-Series Identities

Formalization of the Dedekind eta, Euler product, Jacobi triple product, crank generating
function, and Watson bilateral mock theta identities from Section 2 of Frank Garvan and Avi
Mukhopadhyay, *Transformation of third order mock theta functions and new $q$-series identities*
(`arXiv:2510.21157`).

## Main declarations

* `Papers.arxiv_2510_21157.dedekindEta_eq_exp_mul_eulerProd`,
  `Papers.arxiv_2510_21157.dedekindEta_neg_one_div`: product formula and modular
  $S$-transformation of $\eta(\tau)$ on $\mathbb{H}$.
* `Papers.arxiv_2510_21157.eulerProd_ne_zero`, `Papers.arxiv_2510_21157.eulerProd_neg_eq`,
  `Papers.arxiv_2510_21157.eulerProd_odd_eq`, `Papers.arxiv_2510_21157.eulerProd_neg_odd_eq`:
  nonvanishing and parity splittings of Euler's product $E(q) = (q; q)_\infty$.
* `Papers.arxiv_2510_21157.jacobi_triple_product_qPochhammer`: Jacobi's triple product identity
  in $(q^2, qz, q/z; q^2)_\infty$ form.
* `Papers.arxiv_2510_21157.crank_generating_identity`: Andrews–Garvan / Ekin crank generating
  function bilateral identity.
* `Papers.arxiv_2510_21157.watson_omega_identity`, `Papers.arxiv_2510_21157.watson_f_identity`:
  Watson's bilateral series identities for $\omega(q)$ and $f(q)$.

## Source correspondence

Corresponds to Section 2 (`sec:prelim`, `eq:Etatrans`, `eq:JTP`, `subsec:someqids`, `eq:CRANK`,
`eq:OMEGAWATSON`, `eq:fidWAT`) of `MockThetaWWatson.tex`
(`arXiv:2510.21157`).

## Formalization Notes

* Equation `eq:fidWAT` (line 511 of `MockThetaWWatson.tex`,
  `arXiv:2510.21157`) omits the leading factor of $2$ in Watson's bilateral series identity
  $f(q) = \frac{2}{(q; q)_\infty} \sum_{n=-\infty}^{\infty} \frac{(-1)^n q^{n(3n+1)/2}}{1 + q^n}$.
  See `Papers.arxiv_2510_21157.watson_f_identity` for the repaired identity and
  `Papers.arxiv_2510_21157.watson_f_identity_unrepaired_false` for a witness at $q = 1 / 2$.
-/

public section

open Complex Polynomial
open scoped Real ModularForm

namespace Papers.arxiv_2510_21157

/-! ### 1. Dedekind Eta, Euler Product, and Jacobi Triple Product Identities -/

private lemma norm_pow_lt_one_of_pos {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma csqrt_I_inv_mul_csqrt_eq {τ : ℂ} (hτ : 0 < τ.im) :
    (Complex.sqrt I)⁻¹ * Complex.sqrt τ = Complex.sqrt (-I * τ) := by
  set x := (Complex.sqrt I)⁻¹ * Complex.sqrt τ
  set y := Complex.sqrt (-I * τ)
  have hx2 : x ^ 2 = -I * τ := by simp only [x, mul_pow, inv_pow, Complex.sq_sqrt, inv_I]
  have hy2 : y ^ 2 = -I * τ := Complex.sq_sqrt _
  rcases mul_eq_zero.mp (show (x - y) * (x + y) = 0 by linear_combination hx2 - hy2) with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hy_re : 0 < y.re :=
      (Complex.sqrt_re_pos_iff (-I * τ)).mpr (Complex.mem_slitPlane_iff.mpr (Or.inl (by
        simpa [mul_comm] using hτ)))
    have hI_sq : Complex.sqrt I ^ 2 = I := Complex.sq_sqrt I
    have hI_re_im : (Complex.sqrt I).re ^ 2 - (Complex.sqrt I).im ^ 2 = 0 ∧
        2 * (Complex.sqrt I).re * (Complex.sqrt I).im = 1 := by
      have hre := congrArg Complex.re hI_sq
      have him := congrArg Complex.im hI_sq
      simp only [sq, mul_re, mul_im, I_re, I_im] at hre him
      exact ⟨by linarith, by linarith⟩
    have ha_pos : 0 < (Complex.sqrt I).re := by
      by_contra hle
      have ha0 := le_antisymm (not_lt.mp hle) (Complex.sqrt_re_nonneg I)
      rw [ha0] at hI_re_im
      linarith [hI_re_im.2]
    have hb_eq : (Complex.sqrt I).im = (Complex.sqrt I).re := by
      rcases mul_eq_zero.mp (show ((Complex.sqrt I).im - (Complex.sqrt I).re) *
          ((Complex.sqrt I).im + (Complex.sqrt I).re) = 0 by
            linear_combination -hI_re_im.1) with h1 | h1
      · exact sub_eq_zero.mp h1
      · exfalso
        have hneg : (Complex.sqrt I).im = -(Complex.sqrt I).re := eq_neg_of_add_eq_zero_left h1
        rw [hneg] at hI_re_im
        nlinarith [sq_nonneg (Complex.sqrt I).re, hI_re_im.2]
    have hnorm : Complex.normSq (Complex.sqrt I) = 1 := by
      rw [Complex.normSq_apply, hb_eq]
      nlinarith [hI_re_im.2]
    have hI_inv : (Complex.sqrt I)⁻¹ =
        ((Complex.sqrt I).re : ℂ) - ((Complex.sqrt I).re : ℂ) * I := by
      rw [Complex.inv_def, hnorm]
      simp [Complex.ext_iff, hb_eq]
    have hτ_ne : Complex.sqrt τ ≠ 0 := fun hsq0 ↦ by
      have hsq : Complex.sqrt τ ^ 2 = 0 := by rw [hsq0]; ring
      rw [Complex.sq_sqrt] at hsq
      simp [hsq] at hτ
    have hτ_pos : 0 < (Complex.sqrt τ).re + (Complex.sqrt τ).im := by
      by_contra hle
      have hre0 : (Complex.sqrt τ).re = 0 := by
        linarith [Complex.sqrt_re_nonneg τ, Complex.sqrt_im_nonneg hτ.le]
      have him0 : (Complex.sqrt τ).im = 0 := by
        linarith [Complex.sqrt_re_nonneg τ, Complex.sqrt_im_nonneg hτ.le]
      exact hτ_ne (Complex.ext hre0 him0)
    have hx_re : 0 < x.re := by
      have hx_eq : x.re =
          (Complex.sqrt I).re * ((Complex.sqrt τ).re + (Complex.sqrt τ).im) := by
        simp only [x, hI_inv, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
        ring
      rw [hx_eq]
      exact mul_pos ha_pos hτ_pos
    have hsum_re : (x + y).re = 0 := by rw [h, zero_re]
    simp only [add_re] at hsum_re
    linarith

/-- Product formula $\eta(\tau) = e^{2\pi i \tau / 24} E(e^{2\pi i \tau})$ for
$\tau \in \mathbb{H}$. -/
theorem dedekindEta_eq_exp_mul_eulerProd {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta τ =
      Complex.exp (2 * π * I * τ / 24) * eulerProd (Complex.exp (2 * π * I * τ)) := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, eulerProd_def,
    QSeries.qPochhammerInf_self_eq_tprod (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩)]

/-- Modular $S$-transformation $\eta(-1/\tau) = \sqrt{-i\tau}\,\eta(\tau)$ for
$\tau \in \mathbb{H}$. -/
theorem dedekindEta_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (-1 / τ) = Complex.sqrt (-I * τ) * ModularForm.eta τ := by
  have h := _root_.ModularForm.eta_comp_eq_csqrt_I_inv hτ
  dsimp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  rw [h, ← mul_assoc, csqrt_I_inv_mul_csqrt_eq hτ]

/-- Nonvanishing of Euler's product $E(q) = (q; q)_\infty$ on the open unit disk
$\lVert q \rVert < 1$. -/
theorem eulerProd_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : eulerProd q ≠ 0 := by
  rw [eulerProd_def]
  exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq

/-- Alternating Euler product identity $E(-q) = E(q^2)^3 / (E(q) E(q^4))$ for
$\lVert q \rVert < 1$. -/
theorem eulerProd_neg_eq {q : ℂ} (hq : ‖q‖ < 1) :
    eulerProd (-q) = eulerProd (q ^ 2) ^ 3 / (eulerProd q * eulerProd (q ^ 4)) := by
  have hnq : ‖-q‖ < 1 := by rwa [norm_neg]
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_pos
  have h1 := QCalculus.qPochhammerInf_sq_eq_mul_neg (-q) hnq
  rw [neg_sq, neg_neg] at h1
  have h2 := QCalculus.qPochhammerInf_eq_mul_even_odd q hnq
  rw [neg_sq, show q * -q = -q ^ 2 by ring] at h2
  have h3 := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  rw [show q * q = q ^ 2 by ring] at h3
  have h4 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h4
  have hne : eulerProd q * eulerProd (q ^ 4) ≠ 0 :=
    mul_ne_zero (eulerProd_ne_zero hq)
      (eulerProd_ne_zero (norm_pow_lt_one_of_pos hq (by decide : 0 < 4)))
  rw [eq_div_iff hne, eulerProd_def, eulerProd_def, eulerProd_def, eulerProd_def]
  calc
    TauCeti.qPochhammerInf (-q) (-q) *
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))
        = (TauCeti.qPochhammerInf (-q) (-q) *
            (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2))) *
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by
          rw [h3, h4]
          ring
    _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 := by
          rw [← h2, ← h1]
          ring

/-- Odd-power Euler product identity $\prod_{n=0}^{\infty} (1 - q^{2n+1}) = E(q) / E(q^2)$ for
$\lVert q \rVert < 1$. -/
theorem eulerProd_odd_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (2 * n + 1))) = eulerProd q / eulerProd (q ^ 2) := by
  have hq2 := norm_pow_lt_one_of_pos hq two_pos
  rw [eq_div_iff (eulerProd_ne_zero hq2), eulerProd_def, eulerProd_def,
    QSeries.qPochhammerInf_self_eq_tprod hq, QSeries.qPochhammerInf_self_eq_tprod hq2,
    TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq]

/-- Alternating odd-power Euler product identity
$\prod_{n=0}^{\infty} (1 + q^{2n+1}) = E(q^2)^2 / (E(q) E(q^4))$ for $\lVert q \rVert < 1$. -/
theorem eulerProd_neg_odd_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 + q ^ (2 * n + 1))) =
      eulerProd (q ^ 2) ^ 2 / (eulerProd q * eulerProd (q ^ 4)) := by
  have hnq : ‖-q‖ < 1 := by rwa [norm_neg]
  have hq2 := norm_pow_lt_one_of_pos hq two_pos
  have hq4 := norm_pow_lt_one_of_pos hq (by decide : 0 < 4)
  have hodd : (∏' n : ℕ, (1 + q ^ (2 * n + 1))) = ∏' n : ℕ, (1 - (-q) ^ (2 * n + 1)) :=
    tprod_congr fun n ↦ (TauCeti.one_sub_neg_pow_odd q n).symm
  rw [hodd, eulerProd_odd_eq hnq, neg_sq, eulerProd_neg_eq hq]
  field_simp [eulerProd_ne_zero hq, eulerProd_ne_zero hq2, eulerProd_ne_zero hq4]

/-- Jacobi's triple product identity
$(q^2, qz, q/z; q^2)_\infty = \sum_{n=-\infty}^{\infty} (-1)^n z^n q^{n^2}$ for
$\lVert q \rVert < 1$ and $z \ne 0$. -/
theorem jacobi_triple_product_qPochhammer {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q * z) (q ^ 2) *
        TauCeti.qPochhammerInf (q / z) (q ^ 2) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * z ^ n * q ^ (n ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
      TauCeti.qPochhammerInf_zero_left, mul_one]
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro n hn
      have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
      rw [zero_zpow _ hn2, mul_zero]
  · have hq2 := norm_pow_lt_one_of_pos hq two_pos
    have hqz : q * z ≠ 0 := mul_ne_zero hq0 hz
    have hjtp := QCalculus.tsum_jacobi_triple_product hq2 hqz
    have hdiv : q ^ 2 / (q * z) = q / z := by field_simp [hq0, hz]
    rw [hdiv] at hjtp
    rw [← hjtp]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨k, hk⟩ := (Int.even_mul_pred_self n).two_dvd
    have hdiv2 : n * (n - 1) / 2 = k := by omega
    have hexp : 2 * k + n = n ^ 2 := by linear_combination -hk
    rw [hdiv2, ← zpow_natCast q 2, ← zpow_mul, mul_zpow, mul_comm (q ^ n) (z ^ n)]
    calc
      (-1 : ℂ) ^ n * q ^ ((2 : ℤ) * k) * (z ^ n * q ^ n)
          = (-1 : ℂ) ^ n * z ^ n * (q ^ ((2 : ℤ) * k) * q ^ n) := by ring
      _ = (-1 : ℂ) ^ n * z ^ n * q ^ (n ^ 2) := by rw [← zpow_add₀ hq0, hexp]

/-! ### 2. Master Partial Fraction Identity, Crank Generating Function, and Watson Identities -/

private lemma qPochhammer_self_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer q q n ≠ 0 := by
  have h := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n] at h
  exact left_ne_zero_of_mul h

private lemma prod_Icc_one_sub_zpow_eval_at_neg_zpow {q : ℂ} (hq0 : q ≠ 0)
    (M N : ℕ) {m : ℤ} (hm1 : -(M : ℤ) ≤ m) (hm2 : m ≤ N) :
    (∏ k ∈ (Finset.Icc (-(M : ℤ)) N).erase m, (1 - q ^ (k - m))) =
      (-1 : ℂ) ^ (M + m).toNat *
        q ^ (-(((M + m).toNat * ((M + m).toNat + 1) / 2 : ℕ) : ℤ)) *
        TauCeti.qPochhammer q q (N - m).toNat * TauCeti.qPochhammer q q (M + m).toNat := by
  set a : ℕ := (N - m).toNat
  set b : ℕ := (M + m).toNat
  have ha : (a : ℤ) = N - m := Int.toNat_of_nonneg (by omega)
  have hb : (b : ℤ) = M + m := Int.toNat_of_nonneg (by omega)
  have hsplit : (Finset.Icc (-(M : ℤ)) N).erase m =
      (Finset.range a).image (fun j : ℕ ↦ m + (j + 1 : ℕ)) ∪
        (Finset.range b).image (fun i : ℕ ↦ m - (i + 1 : ℕ)) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨hkne, hkl, hku⟩
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · right
        refine ⟨(m - k - 1).toNat, by omega, by omega⟩
      · left
        refine ⟨(k - m - 1).toNat, by omega, by omega⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩) <;> constructor <;> omega
  have hdisj : Disjoint ((Finset.range a).image (fun j : ℕ ↦ m + (j + 1 : ℕ)))
      ((Finset.range b).image (fun i : ℕ ↦ m - (i + 1 : ℕ))) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_range]
    rintro _ ⟨j, _, rfl⟩ ⟨i, _, h⟩
    omega
  rw [hsplit, Finset.prod_union hdisj,
    Finset.prod_image (fun j₁ _ j₂ _ h ↦ by omega),
    Finset.prod_image (fun i₁ _ i₂ _ h ↦ by omega)]
  have hpos : (∏ j ∈ Finset.range a, (1 - q ^ (m + ↑(j + 1) - m))) =
      TauCeti.qPochhammer q q a := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hexp : m + ↑(j + 1) - m = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_natCast, pow_succ']
  have hneg : (∏ i ∈ Finset.range b, (1 - q ^ (m - ↑(i + 1) - m))) =
      (-1 : ℂ) ^ b * q ^ (-((b * (b + 1) / 2 : ℕ) : ℤ)) * TauCeti.qPochhammer q q b := by
    rw [TauCeti.qPochhammer_def]
    have hterm : ∀ i ∈ Finset.range b, (1 - q ^ (m - ↑(i + 1) - m)) =
        (-q ^ (-((i + 1 : ℕ) : ℤ))) * (1 - q * q ^ i) := fun i _ ↦ by
      have hexp : m - ↑(i + 1) - m = -((i + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, zpow_neg, zpow_natCast, ← pow_succ']
      field_simp [pow_ne_zero (i + 1) hq0]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
    congr 1
    have hpow_prod : (∏ i ∈ Finset.range b, (-q ^ (-((i + 1 : ℕ) : ℤ)))) =
        (-1 : ℂ) ^ b * q ^ (-((b * (b + 1) / 2 : ℕ) : ℤ)) := by
      induction b with
      | zero => simp
      | succ b ih =>
        rw [Finset.prod_range_succ, ih, pow_succ (-1 : ℂ)]
        have htri : (b + 1) * (b + 1 + 1) / 2 = b * (b + 1) / 2 + (b + 1) := by
          obtain ⟨u, hu⟩ := (Nat.even_mul_succ_self b).two_dvd
          have h2 : (b + 1) * (b + 1 + 1) = 2 * (u + (b + 1)) := by linarith
          omega
        calc
          (-1 : ℂ) ^ b * q ^ (-((b * (b + 1) / 2 : ℕ) : ℤ)) * (-q ^ (-((b + 1 : ℕ) : ℤ)))
              = (-1 : ℂ) ^ b * -1 *
                  (q ^ (-((b * (b + 1) / 2 : ℕ) : ℤ)) * q ^ (-((b + 1 : ℕ) : ℤ))) := by ring
          _ = (-1 : ℂ) ^ b * -1 * q ^ (-(((b + 1) * (b + 1 + 1) / 2 : ℕ) : ℤ)) := by
                rw [← zpow_add₀ hq0]; congr 2; push_cast [htri]; ring
    exact hpow_prod
  rw [hpos, hneg]
  ring

private lemma master_partial_fraction {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0)
    (M N : ℕ) (hzq : ∀ k ∈ Finset.Icc (-(M : ℤ)) N, z * q ^ k ≠ 1) :
    TauCeti.qPochhammer q q M * TauCeti.qPochhammer q q N /
        (TauCeti.qPochhammer z q (N + 1) * TauCeti.qPochhammer (z⁻¹ * q) q M) =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) N,
        (TauCeti.qPochhammer q q M * TauCeti.qPochhammer q q N /
          (TauCeti.qPochhammer q q (N - n).toNat * TauCeti.qPochhammer q q (M + n).toNat)) *
          ((-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - z * q ^ n)) := by
  let S := Finset.Icc (-(M : ℤ)) N
  have hprod_id : TauCeti.qPochhammer z q (N + 1) * TauCeti.qPochhammer (z⁻¹ * q) q M =
      (-1 : ℂ) ^ M * z ^ (-((M : ℤ))) * q ^ (((M * (M + 1) / 2 : ℕ) : ℤ)) *
        ∏ k ∈ S, (1 - z * q ^ k) := by
    have hS : S = Finset.Icc (0 : ℤ) N ∪ Finset.Icc (-(M : ℤ)) (-1) := by
      ext k; simp only [S, Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (0 : ℤ) N) (Finset.Icc (-(M : ℤ)) (-1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hS, Finset.prod_union hdisj]
    have hp1 : (∏ k ∈ Finset.Icc (0 : ℤ) N, (1 - z * q ^ k)) =
        TauCeti.qPochhammer z q (N + 1) := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_nbij' Int.toNat (fun j : ℕ ↦ (j : ℤ))
        (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega)
        (fun _ _ ↦ Int.toNat_natCast _)
        (fun k hk ↦ by
          simp only [Finset.mem_Icc] at hk
          rw [← zpow_natCast q, Int.toNat_of_nonneg hk.1])
    have hp2 : (-1 : ℂ) ^ M * z ^ (-((M : ℤ))) * q ^ (((M * (M + 1) / 2 : ℕ) : ℤ)) *
        (∏ k ∈ Finset.Icc (-(M : ℤ)) (-1), (1 - z * q ^ k)) =
        TauCeti.qPochhammer (z⁻¹ * q) q M := by
      rw [TauCeti.qPochhammer_def]
      have hbij : (∏ k ∈ Finset.Icc (-(M : ℤ)) (-1), (1 - z * q ^ k)) =
          ∏ i ∈ Finset.range M, (1 - z * q ^ (-((i + 1 : ℕ) : ℤ))) :=
        Finset.prod_nbij' (fun k : ℤ ↦ (-k - 1).toNat) (fun i : ℕ ↦ -((i + 1 : ℕ) : ℤ))
          (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
          (fun i hi ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega)
          (fun i _ ↦ by omega)
          (fun k hk ↦ by
            simp only [Finset.mem_Icc] at hk
            have hexp : -(((-k - 1).toNat + 1 : ℕ) : ℤ) = k := by
              have hcast : (((-k - 1).toNat : ℕ) : ℤ) = -k - 1 := Int.toNat_of_nonneg (by omega)
              push_cast; linarith
            rw [hexp])
      rw [hbij]
      have hterm : ∀ i ∈ Finset.range M, (1 - z * q ^ (-((i + 1 : ℕ) : ℤ))) =
          (-z * q ^ (-((i + 1 : ℕ) : ℤ))) * (1 - z⁻¹ * q * q ^ i) := fun i _ ↦ by
        rw [zpow_neg, zpow_natCast, pow_succ' q i]
        field_simp [hz, pow_ne_zero (i + 1) hq0]
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
      have hpow_prod : (∏ i ∈ Finset.range M, (-z * q ^ (-((i + 1 : ℕ) : ℤ)))) =
          (-1 : ℂ) ^ M * z ^ (M : ℤ) * q ^ (-(((M * (M + 1) / 2 : ℕ) : ℤ))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, neg_eq_neg_one_mul,
          mul_pow, zpow_natCast]
        congr 1
        clear hzq S hS hdisj hp1 hbij hterm
        induction M with
        | zero => simp
        | succ K ih =>
          rw [Finset.prod_range_succ, ih, ← zpow_add₀ hq0]
          congr 1
          have htri : (K + 1) * (K + 1 + 1) / 2 = K * (K + 1) / 2 + (K + 1) := by
            obtain ⟨u, hu⟩ := (Nat.even_mul_succ_self K).two_dvd
            have h2 : (K + 1) * (K + 1 + 1) = 2 * (u + (K + 1)) := by linarith
            omega
          push_cast [htri]; ring
      rw [hpow_prod, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp [pow_ne_zero M hz, pow_ne_zero (M * (M + 1) / 2) hq0]
      rw [← pow_mul, mul_comm M 2, pow_mul, neg_one_sq, one_pow]
      ring
    rw [hp1, ← hp2]
    ring
  let P : ℂ[X] := C ((-1 : ℂ) ^ M * q ^ (-(((M * (M + 1) / 2 : ℕ) : ℤ)))) * X ^ M
  let Q : ℂ[X] := ∑ n ∈ S,
    C ((-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) /
      (TauCeti.qPochhammer q q (N - n).toNat * TauCeti.qPochhammer q q (M + n).toNat)) *
      ∏ k ∈ S.erase n, (1 - C (q ^ k) * X)
  have hP_deg : P.natDegree ≤ M + N :=
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le M).trans (Nat.le_add_right M N))
  have hQ_deg : Q.natDegree ≤ M + N := by
    refine (natDegree_sum_le S _).trans (Finset.sup_le fun n hn ↦ ?_)
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    have hcard : (S.erase n).card = M + N := by
      rw [Finset.card_erase_of_mem hn]
      simp only [S, Int.card_Icc]
      omega
    calc
      ∑ k ∈ S.erase n, (1 - C (q ^ k) * X).natDegree
          ≤ ∑ _ ∈ S.erase n, 1 := (S.erase n).sum_le_sum
            (f := fun k ↦ (1 - C (q ^ k) * X).natDegree) fun k _ ↦
            (natDegree_sub_le _ _).trans (max_le (by simp)
              ((natDegree_C_mul_le _ _).trans (natDegree_X_le)))
      _ = M + N := by simp [hcard]
  let pts : Fin (M + N + 1) → ℂ := fun i ↦ q ^ ((M : ℤ) - (i : ℕ))
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    have haux : ∀ a b : Fin (M + N + 1), pts a = pts b → (a : ℕ) ≤ (b : ℕ) → a = b := by
      intro a b hab hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Fin.ext heq
      · exfalso
        have h1 : q ^ (((b : ℕ) - (a : ℕ) : ℕ)) = 1 := by
          have hmul := congrArg (· * q ^ (-((M : ℤ) - (b : ℕ)))) hab
          dsimp only [pts] at hmul
          rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero] at hmul
          have hexp : ((M : ℤ) - (a : ℕ)) + -((M : ℤ) - (b : ℕ)) =
              (((b : ℕ) - (a : ℕ) : ℕ) : ℤ) := by omega
          rw [hexp, zpow_natCast] at hmul
          exact hmul
        have hnorm : ‖q ^ (((b : ℕ) - (a : ℕ) : ℕ))‖ < 1 :=
          norm_pow_lt_one_of_pos hq (by omega)
        rw [h1, norm_one] at hnorm
        exact lt_irrefl 1 hnorm
    rcases le_total (i : ℕ) (j : ℕ) with hle | hle
    · exact haux i j hij hle
    · exact (haux j i hij.symm hle).symm
  have heval : ∀ i : Fin (M + N + 1), P.eval (pts i) = Q.eval (pts i) := by
    rintro ⟨ival, hival⟩
    set m : ℤ := -((M : ℤ) - (ival : ℕ))
    have hm_mem : m ∈ S := by
      simp only [S, Finset.mem_Icc, m]
      exact ⟨by omega, by omega⟩
    have hpts_eq : pts ⟨ival, hival⟩ = q ^ (-m) := by
      dsimp only [pts, m]; ring_nf
    have hP_val : P.eval (pts ⟨ival, hival⟩) =
        (-1 : ℂ) ^ M * q ^ (-(((M * (M + 1) / 2 : ℕ) : ℤ)) - M * m) := by
      rw [hpts_eq]
      simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, ← zpow_natCast (q ^ (-m)) M, ← zpow_mul]
      rw [mul_assoc, ← zpow_add₀ hq0]
      congr 2
      ring
    have hQ_val : Q.eval (pts ⟨ival, hival⟩) =
        (-1 : ℂ) ^ m * q ^ (m * (m + 1) / 2) * (-1 : ℂ) ^ (M + m).toNat *
          q ^ (-(((M + m).toNat * ((M + m).toNat + 1) / 2 : ℕ) : ℤ)) := by
      dsimp only [Q]
      change (Polynomial.evalRingHom (pts ⟨ival, hival⟩)) _ = _
      rw [map_sum, Finset.sum_eq_single m]
      · rw [hpts_eq]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
          ← zpow_add₀ hq0, ← sub_eq_add_neg]
        have hne1 : TauCeti.qPochhammer q q (N - m).toNat ≠ 0 :=
          qPochhammer_self_ne_zero_of_norm_lt_one hq _
        have hne2 : TauCeti.qPochhammer q q (M + m).toNat ≠ 0 :=
          qPochhammer_self_ne_zero_of_norm_lt_one hq _
        dsimp only [S]
        rw [prod_Icc_one_sub_zpow_eval_at_neg_zpow hq0 M N
          (by dsimp only [m]; omega) (by dsimp only [m]; omega)]
        field_simp [hne1, hne2]
      · intro n hn hnm
        have hm_in : m ∈ S.erase n := Finset.mem_erase.mpr ⟨hnm.symm, hm_mem⟩
        have hzero : Polynomial.eval (pts ⟨ival, hival⟩)
            (∏ k ∈ S.erase n, (1 - C (q ^ k) * X)) = 0 := by
          rw [Polynomial.eval_prod]
          refine Finset.prod_eq_zero hm_in ?_
          rw [hpts_eq]
          simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero,
            sub_self]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, hzero, mul_zero]
      · intro hnot
        exact absurd hm_mem hnot
    rw [hP_val, hQ_val]
    have hbm : (((M + m).toNat : ℕ) : ℤ) = M + m := Int.toNat_of_nonneg (by omega)
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (M + m).toNat = (-1 : ℂ) ^ M := by
      rw [← zpow_natCast (-1 : ℂ) (M + m).toNat, hbm, ← zpow_add₀ (by norm_num),
        ← zpow_natCast (-1 : ℂ) M]
      have h2m : m + (M + m) = (M : ℤ) + 2 * m := by ring
      rw [h2m, zpow_add₀ (by norm_num), zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow,
        mul_one]
    have hexp : m * (m + 1) / 2 + (-(((M + m).toNat * ((M + m).toNat + 1) / 2 : ℕ) : ℤ)) =
        -(((M * (M + 1) / 2 : ℕ) : ℤ)) - M * m := by
      obtain ⟨u, hu⟩ := (Int.even_mul_succ_self m).two_dvd
      obtain ⟨w, hw⟩ := (Nat.even_mul_succ_self (M + m).toNat).two_dvd
      obtain ⟨v, hv⟩ := (Nat.even_mul_succ_self M).two_dvd
      have h1 : (M + m).toNat * ((M + m).toNat + 1) / 2 = w := by omega
      have h2 : M * (M + 1) / 2 = v := by omega
      rw [h1, h2]
      zify at hw hv
      rw [hbm] at hw
      have h3 : m * (m + 1) / 2 = u := by omega
      rw [h3]
      nlinarith
    calc
      (-1 : ℂ) ^ M * q ^ (-(((M * (M + 1) / 2 : ℕ) : ℤ)) - M * m)
          = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (M + m).toNat) *
              q ^ (m * (m + 1) / 2 + (-(((M + m).toNat * ((M + m).toNat + 1) / 2 : ℕ) : ℤ))) := by
            rw [hsign, hexp]
      _ = _ := by rw [zpow_add₀ hq0]; ring
  have hPQ : P = Q :=
    eq_of_natDegree_lt_card_of_eval_eq P Q hpts_inj heval
      (by simp only [Fintype.card_fin]; omega)
  have hPQz := congrArg (Polynomial.evalRingHom z) hPQ
  simp only [P, Q, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at hPQz
  have hprod_ne : (∏ k ∈ S, (1 - z * q ^ k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr (hzq k hk).symm
  have hM_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq M
  have hN_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq N
  rw [hprod_id]
  have hdiv := congrArg (· * (TauCeti.qPochhammer q q M * TauCeti.qPochhammer q q N /
      (∏ k ∈ S, (1 - z * q ^ k)))) hPQz
  rw [Finset.sum_mul] at hdiv
  calc
    TauCeti.qPochhammer q q M * TauCeti.qPochhammer q q N /
        ((-1 : ℂ) ^ M * z ^ (-((M : ℤ))) * q ^ (((M * (M + 1) / 2 : ℕ) : ℤ)) *
          ∏ k ∈ S, (1 - z * q ^ k))
        = ((-1 : ℂ) ^ M * q ^ (-(((M * (M + 1) / 2 : ℕ) : ℤ))) * z ^ M) *
            (TauCeti.qPochhammer q q M * TauCeti.qPochhammer q q N /
              (∏ k ∈ S, (1 - z * q ^ k))) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          field_simp [hprod_ne, pow_ne_zero M hz,
            pow_ne_zero (M * (M + 1) / 2) hq0]
          rw [← pow_mul, mul_comm M 2, pow_mul, neg_one_sq, one_pow]
    _ = ∑ n ∈ S,
          (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) /
            (TauCeti.qPochhammer q q (N - n).toNat * TauCeti.qPochhammer q q (M + n).toNat) *
            eval z (∏ k ∈ S.erase n, (1 - C (q ^ k) * X)) *
            (TauCeti.qPochhammer q q M * TauCeti.qPochhammer q q N /
              (∏ k ∈ S, (1 - z * q ^ k))) := hdiv
    _ = _ := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          have h1n : 1 - z * q ^ n ≠ 0 := sub_ne_zero.mpr (hzq n hn).symm
          have hsplit_n : (∏ k ∈ S, (1 - z * q ^ k)) =
              (1 - z * q ^ n) * ∏ k ∈ S.erase n, (1 - z * q ^ k) :=
            (Finset.mul_prod_erase S _ hn).symm
          rw [hsplit_n]
          have herase_ne : (∏ k ∈ S.erase n, (1 - z * q ^ k)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun k hk ↦
              sub_ne_zero.mpr (hzq k (Finset.mem_of_mem_erase hk)).symm
          have ha_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq (N - n).toNat
          have hb_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq (M + n).toNat
          have hcomm : (∏ x ∈ S.erase n, (1 - q ^ x * z)) =
              ∏ x ∈ S.erase n, (1 - z * q ^ x) :=
            Finset.prod_congr rfl fun x _ ↦ by ring
          rw [hcomm]
          field_simp [h1n, herase_ne, ha_ne, hb_ne]

private lemma exists_bound_qPochhammer_self {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ,
      C₁ ≤ ‖TauCeti.qPochhammer q q n‖ ∧ ‖TauCeti.qPochhammer q q n‖ ≤ C₂ := by
  have hne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((TauCeti.tendsto_qPochhammer hq q).eventually
      (Metric.ball_mem_nhds (TauCeti.qPochhammerInf q q)
        (half_pos (norm_pos_iff.mpr hne))))
  let S := Finset.range (N + 1)
  have hneS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  let m₁ := S.inf' hneS fun k ↦ ‖TauCeti.qPochhammer q q k‖
  let m₂ := S.sup' hneS fun k ↦ ‖TauCeti.qPochhammer q q k‖
  have hm₁ : 0 < m₁ := (Finset.lt_inf'_iff hneS).mpr fun k _ ↦
    norm_pos_iff.mpr (qPochhammer_self_ne_zero_of_norm_lt_one hq k)
  refine ⟨min m₁ (‖TauCeti.qPochhammerInf q q‖ / 2), max m₂ (2 * ‖TauCeti.qPochhammerInf q q‖),
    lt_min hm₁ (half_pos (norm_pos_iff.mpr hne)),
    lt_of_lt_of_le (mul_pos two_pos (norm_pos_iff.mpr hne)) (le_max_right _ _), fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · exact ⟨(min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hn)),
      (Finset.le_sup'_of_le (fun k ↦ ‖TauCeti.qPochhammer q q k‖)
        (Finset.mem_range.mpr hn) le_rfl).trans (le_max_left _ _)⟩
  · have hb := hN n (by omega)
    rw [dist_eq_norm] at hb
    have htri1 := norm_sub_norm_le (TauCeti.qPochhammerInf q q) (TauCeti.qPochhammer q q n)
    have htri2 := norm_sub_norm_le (TauCeti.qPochhammer q q n) (TauCeti.qPochhammerInf q q)
    rw [norm_sub_rev] at htri1
    have hpos_inf : 0 < ‖TauCeti.qPochhammerInf q q‖ := norm_pos_iff.mpr hne
    exact ⟨(min_le_right _ _).trans (by linarith), (le_max_right _ _).trans' (by linarith)⟩

private lemma exists_lower_bound_one_sub_mul_zpow {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hz : z ≠ 0) (hzq : ∀ n : ℤ, z * q ^ n ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℤ, δ ≤ ‖1 - z * q ^ n‖ := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ ‖1 - z * q ^ n‖) Filter.atTop (nhds 1) := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ 1 - z * q ^ n) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
        (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq))
    simpa using ht.norm
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (h1.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)))
  have h2 : Filter.Tendsto (fun n : ℕ ↦ ‖1 - z * q ^ (-((n : ℤ)))‖) Filter.atTop Filter.atTop := by
    have hinv : 1 < ‖q⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hq0)).mpr hq
    have hpow : Filter.Tendsto (fun n : ℕ ↦ ‖z‖ * ‖q⁻¹‖ ^ n) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (norm_pos_iff.mpr hz)
        (tendsto_pow_atTop_atTop_of_one_lt hinv)
    refine Filter.tendsto_atTop_mono (fun n ↦ ?_) (hpow.atTop_add (tendsto_const_nhds (x := -1)))
    have hle := norm_sub_norm_le (z * q ^ (-((n : ℤ)))) 1
    simp only [norm_sub_rev, zpow_neg, zpow_natCast, norm_mul, norm_inv, norm_pow, norm_one,
      inv_pow] at hle ⊢
    linarith
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (h2.eventually_ge_atTop (1 / 2))
  let N := max N₁ N₂
  let S := Finset.Icc (-(N : ℤ)) N
  have hneS : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let m := S.inf' hneS fun n ↦ ‖1 - z * q ^ n‖
  have hm : 0 < m := (Finset.lt_inf'_iff hneS).mpr fun n _ ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (hzq n).symm)
  refine ⟨min m (1 / 2), lt_min hm (by norm_num), fun n ↦ ?_⟩
  by_cases hn : n ∈ S
  · exact (min_le_left _ _).trans (Finset.inf'_le _ hn)
  · refine (min_le_right _ _).trans ?_
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with hlt | hgt
    · have hk : N₂ ≤ (-n).toNat := by omega
      have h := hN₂ (-n).toNat hk
      have hcast : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      rwa [hcast, neg_neg] at h
    · have hk : N₁ ≤ n.toNat := by omega
      have h := hN₁ n.toNat hk
      have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
      rw [Real.dist_eq, abs_lt] at h
      rw [← zpow_natCast, hcast] at h
      linarith

private lemma summable_norm_crank_rhs {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0)
    (hzq : ∀ n : ℤ, z * q ^ n ≠ 1) :
    Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - z * q ^ n)‖ := by
  obtain ⟨δ, hδ, hlow⟩ := exists_lower_bound_one_sub_mul_zpow hq0 hq hz hzq
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hgeo := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hjtp : Summable fun n : ℤ ↦ ‖q‖ ^ (n * (n + 1) / 2) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨hgeo.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
        rw [← zpow_natCast ‖q‖ n]
        refine zpow_le_zpow_right_of_le_one₀ hq_pos hq.le ?_
        obtain ⟨k, hk⟩ := (Nat.even_mul_succ_self n).two_dvd
        zify at hk
        rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]
        nlinarith,
      (hgeo.mul_left ‖q‖⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
        rw [← zpow_neg_one, ← zpow_natCast ‖q‖ n, ← zpow_add₀ hq_pos.ne']
        refine zpow_le_zpow_right_of_le_one₀ hq_pos hq.le ?_
        by_cases hn0 : n = 0
        · subst hn0; simp
        · obtain ⟨k, hk⟩ := (Nat.even_mul_pred_self n).two_dvd
          zify at hk
          have h1 : (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 := Int.ofNat_sub (by omega)
          rw [h1] at hk
          have h2 : -(n : ℤ) * (-(n : ℤ) + 1) = 2 * (k : ℤ) := by linarith
          rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
          have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
          nlinarith⟩
  refine (hjtp.mul_left δ⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hlow n)) (by positivity)

/-- Andrews–Garvan / Ekin crank generating function identity: for $0 < \lVert q \rVert < 1$,
$z \ne 0$, and $z q^n \ne 1$ for all $n \in \mathbb{Z}$,
$\frac{E(q)}{(z q; q)_\infty (z^{-1} q; q)_\infty} =
\frac{1 - z}{E(q)} \sum_{n=-\infty}^{\infty} \frac{(-1)^n q^{n(n+1)/2}}{1 - z q^n}$. -/
theorem crank_generating_identity {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0)
    (hzq : ∀ n : ℤ, z * q ^ n ≠ 1) :
    eulerProd q /
        (TauCeti.qPochhammerInf (z * q) q * TauCeti.qPochhammerInf (z⁻¹ * q) q) =
      (1 - z) / eulerProd q *
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - z * q ^ n) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbounds⟩ := exists_bound_qPochhammer_self hq
  let term : ℕ → ℤ → ℂ := fun N n ↦
    if n ∈ Finset.Icc (-(N : ℤ)) N then
      (TauCeti.qPochhammer q q N ^ 2 /
        (TauCeti.qPochhammer q q (N - n).toNat * TauCeti.qPochhammer q q (N + n).toNat)) *
        ((-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - z * q ^ n))
    else 0
  have hlim_rhs : Filter.Tendsto (fun N : ℕ ↦ ∑' n : ℤ, term N n) Filter.atTop
      (nhds (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - z * q ^ n))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_norm_crank_rhs hq0 hq hz hzq).mul_left (C₂ ^ 2 / C₁ ^ 2)) ?_
      (Filter.Eventually.of_forall fun N n ↦ ?_)
    · intro n
      have hev : ∀ᶠ N : ℕ in Filter.atTop, n ∈ Finset.Icc (-(N : ℤ)) N := by
        filter_upwards [Filter.eventually_ge_atTop n.natAbs] with N hN
        simp only [Finset.mem_Icc]
        omega
      have hlim_ratio : Filter.Tendsto (fun N : ℕ ↦
          TauCeti.qPochhammer q q N ^ 2 /
            (TauCeti.qPochhammer q q (N - n).toNat * TauCeti.qPochhammer q q (N + n).toNat))
          Filter.atTop (nhds 1) := by
        have hnum := (TauCeti.tendsto_qPochhammer hq q).pow 2
        have hd1 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer q q (N - n).toNat)
            Filter.atTop (nhds (TauCeti.qPochhammerInf q q)) :=
          (TauCeti.tendsto_qPochhammer hq q).comp
            (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega)
              fun b ↦ ⟨b + n.natAbs, by omega⟩)
        have hd2 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer q q (N + n).toNat)
            Filter.atTop (nhds (TauCeti.qPochhammerInf q q)) :=
          (TauCeti.tendsto_qPochhammer hq q).comp
            (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega)
              fun b ↦ ⟨b + n.natAbs, by omega⟩)
        have hden := hd1.mul hd2
        have hne_inf := pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
        rw [← sq] at hden
        have hq_lim : Filter.Tendsto (fun N : ℕ ↦
            TauCeti.qPochhammer q q N ^ 2 /
              (TauCeti.qPochhammer q q (N - n).toNat * TauCeti.qPochhammer q q (N + n).toNat))
            Filter.atTop (nhds (TauCeti.qPochhammerInf q q ^ 2 / TauCeti.qPochhammerInf q q ^ 2)) :=
          hnum.div hden hne_inf
        rwa [div_self hne_inf] at hq_lim
      rw [← one_mul ((-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - z * q ^ n))]
      refine (hlim_ratio.mul_const _).congr' ?_
      filter_upwards [hev] with N hN
      simp only [term, hN, ↓reduceIte]
    · dsimp only [term]
      split_ifs with hN
      · rw [norm_mul, norm_div, norm_pow, norm_mul]
        have h1 := (hbounds N).2
        have h2 := (hbounds (N - n).toNat).1
        have h3 := (hbounds (N + n).toNat).1
        have hquo : ‖TauCeti.qPochhammer q q N‖ ^ 2 /
            (‖TauCeti.qPochhammer q q (N - n).toNat‖ *
              ‖TauCeti.qPochhammer q q (N + n).toNat‖) ≤ C₂ ^ 2 / C₁ ^ 2 := by
          rw [sq C₁]
          exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) h1 2)
            (mul_pos hC₁ hC₁) (mul_le_mul h2 h3 hC₁.le (norm_nonneg _))
        exact mul_le_mul_of_nonneg_right hquo (norm_nonneg _)
      · simp only [norm_zero]
        positivity
  have hlim_lhs : Filter.Tendsto
      (fun N : ℕ ↦ TauCeti.qPochhammer q q N ^ 2 /
        (TauCeti.qPochhammer z q (N + 1) * TauCeti.qPochhammer (z⁻¹ * q) q N))
      Filter.atTop
      (nhds (eulerProd q ^ 2 /
        ((1 - z) * TauCeti.qPochhammerInf (z * q) q * TauCeti.qPochhammerInf (z⁻¹ * q) q))) := by
    have hnum := (TauCeti.tendsto_qPochhammer hq q).pow 2
    have hd1 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer z q (N + 1)) Filter.atTop
        (nhds ((1 - z) * TauCeti.qPochhammerInf (z * q) q)) := by
      have h := ((TauCeti.tendsto_qPochhammer hq (z * q)).const_mul (1 - z)).congr
        fun N ↦ (TauCeti.qPochhammer_succ_left z q N).symm
      exact h
    have hd2 := TauCeti.tendsto_qPochhammer hq (z⁻¹ * q)
    have hden_ne : (1 - z) * TauCeti.qPochhammerInf (z * q) q *
        TauCeti.qPochhammerInf (z⁻¹ * q) q ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ?_) ?_) ?_
      · simpa using (hzq 0).symm
      · refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ hzq (k + 1 : ℕ) ?_
        rw [zpow_natCast, pow_succ']; linear_combination hk
      · refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ hzq (-((k + 1 : ℕ) : ℤ)) ?_
        rw [zpow_neg, zpow_natCast, pow_succ']
        have hqk : q * q ^ k = z := by
          calc q * q ^ k = (z * z⁻¹) * (q * q ^ k) := by rw [mul_inv_cancel₀ hz, one_mul]
            _ = z * (z⁻¹ * q * q ^ k) := by ring
            _ = z := by rw [hk, mul_one]
        rw [hqk, mul_inv_cancel₀ hz]
    rw [eulerProd_def]
    refine (hnum.div (hd1.mul hd2) hden_ne).congr' (Filter.Eventually.of_forall fun N ↦ ?_)
    simp only [Pi.div_apply]
  have heq_N : ∀ N : ℕ,
      TauCeti.qPochhammer q q N ^ 2 /
        (TauCeti.qPochhammer z q (N + 1) * TauCeti.qPochhammer (z⁻¹ * q) q N) =
      ∑' n : ℤ, term N n := fun N ↦ by
    rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N)
        (fun n hn ↦ by dsimp only [term]; exact ite_eq_right fun h ↦ absurd h hn),
      sq, master_partial_fraction hq0 hq hz N N fun k _ ↦ hzq k]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [term, hn, ↓reduceIte, sq]
  have huniq := tendsto_nhds_unique (hlim_lhs.congr heq_N) hlim_rhs
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (by simpa using (hzq 0).symm)
  have hden_ne : TauCeti.qPochhammerInf (z * q) q * TauCeti.qPochhammerInf (z⁻¹ * q) q ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ hzq (k + 1 : ℕ) ?_
      rw [zpow_natCast, pow_succ']; linear_combination hk
    · refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ hzq (-((k + 1 : ℕ) : ℤ)) ?_
      rw [zpow_neg, zpow_natCast, pow_succ']
      have hqk : q * q ^ k = z := by
        calc q * q ^ k = (z * z⁻¹) * (q * q ^ k) := by rw [mul_inv_cancel₀ hz, one_mul]
          _ = z * (z⁻¹ * q * q ^ k) := by ring
          _ = z := by rw [hk, mul_one]
      rw [hqk, mul_inv_cancel₀ hz]
  rw [← huniq]
  field_simp [eulerProd_ne_zero hq, h1z, hden_ne]

private lemma summable_norm_watson_omega {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hq_odd : ∀ n : ℤ, q ^ (2 * n + 1) ≠ 1) :
    Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * q ^ (3 * n * (n + 1)) / (1 - q ^ (2 * n + 1))‖ := by
  have hq2 := norm_pow_lt_one_of_pos hq two_pos
  obtain ⟨δ, hδ, hlow⟩ := exists_lower_bound_one_sub_mul_zpow (pow_ne_zero 2 hq0) hq2 hq0
    fun n h ↦ hq_odd n (by
      nth_rw 1 [← zpow_one q] at h
      rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0] at h
      simpa [add_comm 1 (2 * n)] using h)
  have hjtp := QCalculus.summable_norm_jacobi_triple_product hq (by norm_num : (-1 : ℂ) ≠ 0)
  have hq_norm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  refine (hjtp.mul_left (δ⁻¹ * ‖q‖⁻¹)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
    div_eq_inv_mul]
  have hlow' : δ ≤ ‖1 - q ^ (2 * n + 1)‖ := by
    have h := hlow n
    nth_rw 1 [← zpow_one q] at h
    rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0] at h
    simpa [add_comm 1 (2 * n)] using h
  have hpow_le : ‖q‖ ^ (3 * n * (n + 1)) ≤ ‖q‖⁻¹ * ‖q‖ ^ (n * (n - 1) / 2) := by
    rw [← zpow_neg_one, ← zpow_add₀ hq_norm_pos.ne']
    refine zpow_le_zpow_right_of_le_one₀ hq_norm_pos hq.le ?_
    obtain ⟨a, ha⟩ := (Int.even_mul_pred_self n).two_dvd
    rw [ha, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hquad : 2 * a ≤ 2 * (3 * n * (n + 1)) + 2 := by
      rcases le_or_gt 0 n with hn | hn
      · nlinarith
      · have : n ≤ -1 := by omega
        nlinarith
    omega
  calc ‖1 - q ^ (2 * n + 1)‖⁻¹ * ‖q‖ ^ (3 * n * (n + 1))
      ≤ δ⁻¹ * (‖q‖⁻¹ * ‖q‖ ^ (n * (n - 1) / 2)) :=
        mul_le_mul (inv_anti₀ hδ hlow') hpow_le (by positivity) (inv_nonneg.mpr hδ.le)
    _ = δ⁻¹ * ‖q‖⁻¹ * ‖(-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * (-1 : ℂ) ^ n‖ := by
        simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, mul_one]; ring

private lemma summable_norm_watson_f {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hq_neg : ∀ n : ℤ, q ^ n ≠ -1) :
    Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 + q ^ n)‖ := by
  obtain ⟨δ, hδ, hlow⟩ := exists_lower_bound_one_sub_mul_zpow hq0 hq (by norm_num : (-1 : ℂ) ≠ 0)
    fun n h ↦ hq_neg n (by linear_combination -h)
  have hjtp := QCalculus.summable_norm_jacobi_triple_product hq (by norm_num : (-1 : ℂ) ≠ 0)
  refine (hjtp.mul_left δ⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
    div_eq_inv_mul]
  have hlow' : δ ≤ ‖1 + q ^ n‖ := by simpa [sub_eq_add_neg] using hlow n
  refine mul_le_mul (inv_anti₀ hδ hlow') ?_ (by positivity) (inv_nonneg.mpr hδ.le)
  simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  have hexp : n * (n - 1) / 2 ≤ n * (3 * n + 1) / 2 := by
    obtain ⟨a, ha⟩ := (Int.even_mul_pred_self n).two_dvd
    have : 2 ∣ n * (3 * n + 1) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (3 * (k + k) + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
    obtain ⟨c, hc⟩ := this
    have : n * (n - 1) ≤ n * (3 * n + 1) := by nlinarith [sq_nonneg (n + 1)]
    omega
  exact (zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr hq0) hq.le hexp).trans_eq
    (mul_one _).symm

private lemma tsum_durfee_shift {Q : ℂ} (hQ : ‖Q‖ < 1) (r : ℕ) :
    (∑' k : ℕ, Q ^ (k * (k + r)) /
        (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer Q Q (k + r))) =
      1 / TauCeti.qPochhammerInf Q Q := by
  have hQr : ‖Q ^ (r + 1)‖ < 1 := norm_pow_lt_one_of_pos hQ (Nat.succ_pos r)
  have hz : TauCeti.qPochhammerInf (Q ^ (r + 1)) Q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQr
  have hr_ne : TauCeti.qPochhammer Q Q r ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hQ r
  have hdur := congrArg (· / TauCeti.qPochhammer Q Q r) (QCalculus.tsum_durfee hQ hz)
  rw [← tsum_div_const] at hdur
  have hrhs : (1 / TauCeti.qPochhammerInf (Q ^ (r + 1)) Q) / TauCeti.qPochhammer Q Q r =
      1 / TauCeti.qPochhammerInf Q Q := by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ Q r, ← pow_succ']
    field_simp [hr_ne, hz]
  rw [hrhs] at hdur
  rw [← hdur]
  refine tsum_congr fun k ↦ ?_
  have hexp : k * (k - 1) + (r + 1) * k = k * (k + r) := by
    cases k with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have hpoch : TauCeti.qPochhammer Q Q (k + r) =
      TauCeti.qPochhammer Q Q r * TauCeti.qPochhammer (Q ^ (r + 1)) Q k := by
    rw [Nat.add_comm, TauCeti.qPochhammer_add, ← pow_succ']
  rw [← pow_mul, ← pow_add, hexp, hpoch]
  have hk_ne : TauCeti.qPochhammer Q Q k ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hQ k
  have hzk_ne : TauCeti.qPochhammer (Q ^ (r + 1)) Q k ≠ 0 := by
    intro hpoch0
    have hinf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ (Q ^ (r + 1)) k
    rw [hpoch0, zero_mul] at hinf
    exact hz hinf
  field_simp [hr_ne, hk_ne, hzk_ne]

private lemma tsum_durfee_bilateral {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {a : ℕ} (ha_le : a ≤ 1)
    (n : ℤ) :
    (∑' N : ℕ, if n ∈ Finset.Icc (-((N + a : ℕ) : ℤ)) N then
      Q ^ ((N : ℤ) * (N + a)) /
        (TauCeti.qPochhammer Q Q (N - n).toNat *
          TauCeti.qPochhammer Q Q ((N + a : ℕ) + n).toNat)
    else 0) = Q ^ (n * (n + a)) / TauCeti.qPochhammerInf Q Q := by
  by_cases hn : 0 ≤ n
  · set m : ℕ := n.toNat
    set r : ℕ := 2 * m + a
    have hm : (m : ℤ) = n := Int.toNat_of_nonneg hn
    have hshift : (∑' N : ℕ, if n ∈ Finset.Icc (-((N + a : ℕ) : ℤ)) N then
        Q ^ ((N : ℤ) * (N + a)) /
          (TauCeti.qPochhammer Q Q (N - n).toNat *
            TauCeti.qPochhammer Q Q ((N + a : ℕ) + n).toNat)
      else 0) =
      ∑' k : ℕ, Q ^ (((m + k : ℕ) : ℤ) * ((m + k : ℕ) + a)) /
        (TauCeti.qPochhammer Q Q ((m + k : ℕ) - n).toNat *
          TauCeti.qPochhammer Q Q ((m + k + a : ℕ) + n).toNat) := by
      have htsum := (add_right_injective m).tsum_eq
        (f := fun N : ℕ ↦
          if n ∈ Finset.Icc (-((N + a : ℕ) : ℤ)) N then
            Q ^ ((N : ℤ) * (N + a)) /
              (TauCeti.qPochhammer Q Q (N - n).toNat *
                TauCeti.qPochhammer Q Q ((N + a : ℕ) + n).toNat)
          else 0)
        (fun N hN ↦ ?_)
      · rw [← htsum]
        refine tsum_congr fun k ↦ ?_
        have hmem : n ∈ Finset.Icc (-((m + k + a : ℕ) : ℤ)) (m + k) := by
          simp only [Finset.mem_Icc]; omega
        exact ite_eq_left hmem
      · rw [Function.mem_support] at hN
        have hmem : n ∈ Finset.Icc (-((N + a : ℕ) : ℤ)) N := by
          by_contra hnot
          exact hN (ite_eq_right fun h ↦ absurd h hnot)
        simp only [Finset.mem_Icc] at hmem
        exact ⟨N - m, by dsimp only; omega⟩
    rw [hshift]
    have hterm : (fun k : ℕ ↦ Q ^ (((m + k : ℕ) : ℤ) * ((m + k : ℕ) + a)) /
        (TauCeti.qPochhammer Q Q ((m + k : ℕ) - n).toNat *
          TauCeti.qPochhammer Q Q ((m + k + a : ℕ) + n).toNat)) =
      fun k : ℕ ↦ Q ^ (n * (n + a)) * (Q ^ (k * (k + r)) /
        (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer Q Q (k + r))) := by
      ext k
      have ha : ((m + k : ℕ) - n).toNat = k := by omega
      have hb : ((m + k + a : ℕ) + n).toNat = k + r := by omega
      have hexp : ((m + k : ℕ) : ℤ) * ((m + k : ℕ) + a) =
          n * (n + a) + ((k * (k + r) : ℕ) : ℤ) := by
        push_cast [← hm, r]; ring
      rw [ha, hb, hexp, zpow_add₀ hQ0, zpow_natCast, mul_div_assoc]
    rw [hterm, tsum_mul_left, tsum_durfee_shift hQ r, mul_one_div]
  · set m : ℕ := (-n - a).toNat
    set r : ℕ := 2 * m + a
    have hm : (m : ℤ) = -n - a := Int.toNat_of_nonneg (by omega)
    have hshift : (∑' N : ℕ, if n ∈ Finset.Icc (-((N + a : ℕ) : ℤ)) N then
        Q ^ ((N : ℤ) * (N + a)) /
          (TauCeti.qPochhammer Q Q (N - n).toNat *
            TauCeti.qPochhammer Q Q ((N + a : ℕ) + n).toNat)
      else 0) =
      ∑' k : ℕ, Q ^ (((m + k : ℕ) : ℤ) * ((m + k : ℕ) + a)) /
        (TauCeti.qPochhammer Q Q ((m + k : ℕ) - n).toNat *
          TauCeti.qPochhammer Q Q ((m + k + a : ℕ) + n).toNat) := by
      have htsum := (add_right_injective m).tsum_eq
        (f := fun N : ℕ ↦
          if n ∈ Finset.Icc (-((N + a : ℕ) : ℤ)) N then
            Q ^ ((N : ℤ) * (N + a)) /
              (TauCeti.qPochhammer Q Q (N - n).toNat *
                TauCeti.qPochhammer Q Q ((N + a : ℕ) + n).toNat)
          else 0)
        (fun N hN ↦ ?_)
      · rw [← htsum]
        refine tsum_congr fun k ↦ ?_
        have hmem : n ∈ Finset.Icc (-((m + k + a : ℕ) : ℤ)) (m + k) := by
          simp only [Finset.mem_Icc]; omega
        exact ite_eq_left hmem
      · rw [Function.mem_support] at hN
        have hmem : n ∈ Finset.Icc (-((N + a : ℕ) : ℤ)) N := by
          by_contra hnot
          exact hN (ite_eq_right fun h ↦ absurd h hnot)
        simp only [Finset.mem_Icc] at hmem
        exact ⟨N - m, by dsimp only; omega⟩
    rw [hshift]
    have hterm : (fun k : ℕ ↦ Q ^ (((m + k : ℕ) : ℤ) * ((m + k : ℕ) + a)) /
        (TauCeti.qPochhammer Q Q ((m + k : ℕ) - n).toNat *
          TauCeti.qPochhammer Q Q ((m + k + a : ℕ) + n).toNat)) =
      fun k : ℕ ↦ Q ^ (n * (n + a)) * (Q ^ (k * (k + r)) /
        (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer Q Q (k + r))) := by
      ext k
      have ha : ((m + k : ℕ) - n).toNat = k + r := by omega
      have hb : ((m + k + a : ℕ) + n).toNat = k := by omega
      have hn_eq : n = -(m : ℤ) - a := by omega
      have hexp : ((m + k : ℕ) : ℤ) * ((m + k : ℕ) + a) =
          n * (n + a) + ((k * (k + r) : ℕ) : ℤ) := by
        push_cast [hn_eq, r]; ring
      rw [ha, hb, mul_comm (TauCeti.qPochhammer Q Q (k + r)), hexp,
        zpow_add₀ hQ0, zpow_natCast, mul_div_assoc]
    rw [hterm, tsum_mul_left, tsum_durfee_shift hQ r, mul_one_div]

private noncomputable def bilateralDurfeeTerm (Q : ℂ) (a : ℕ) (w : ℤ → ℂ) (n : ℤ) (N : ℕ) : ℂ :=
  if n ∈ Finset.Icc (-((N + a : ℕ) : ℤ)) N then
    w n * Q ^ ((N : ℤ) * (N + a)) /
      (TauCeti.qPochhammer Q Q (N - n).toNat *
        TauCeti.qPochhammer Q Q ((N + a : ℕ) + n).toNat)
  else 0

private noncomputable def bilateralDurfeeBound (Q : ℂ) (a : ℕ) (w : ℤ → ℂ) (C₁ : ℝ)
    (p : ℤ × ℕ) : ℝ :=
  if p.1 ∈ Finset.Icc (-((p.2 + a : ℕ) : ℤ)) p.2 then
    C₁⁻¹ ^ 2 * ‖Q‖ ^ ((p.2 : ℤ) * (p.2 + a)) * ‖w p.1‖
  else 0

private lemma summable_bilateralDurfeeBound_col {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (a : ℕ) (w : ℤ → ℂ) (C₁ : ℝ) (n : ℤ) :
    Summable fun N : ℕ ↦ bilateralDurfeeBound Q a w C₁ (n, N) := by
  refine ((summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left
    (C₁⁻¹ ^ 2 * ‖w n‖)).of_nonneg_of_le
    (fun N ↦ by dsimp only [bilateralDurfeeBound]; split_ifs <;> positivity) fun N ↦ ?_
  dsimp only [bilateralDurfeeBound]
  split_ifs
  · have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have hexp : (N : ℤ) ≤ (N : ℤ) * (N + a) := by
      rcases eq_or_lt_of_le hN0 with hN0' | hNpos
      · simp [← hN0']
      · have : (0 : ℤ) ≤ (N : ℤ) * ((N : ℤ) + (a : ℤ) - 1) := mul_nonneg hN0 (by omega)
        linarith
    have hle := zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr hQ0) hQ.le hexp
    rw [zpow_natCast] at hle
    calc C₁⁻¹ ^ 2 * ‖Q‖ ^ ((N : ℤ) * (N + a)) * ‖w n‖
        ≤ C₁⁻¹ ^ 2 * ‖Q‖ ^ N * ‖w n‖ := by gcongr
      _ = C₁⁻¹ ^ 2 * ‖w n‖ * ‖Q‖ ^ N := by ring
  · positivity

private lemma summable_bilateralDurfeeBound {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (a : ℕ) (ha_le : a ≤ 1) (w : ℤ → ℂ) (C₁ : ℝ)
    (hw_sum : Summable fun n : ℤ ↦ ‖w n * Q ^ (n * (n + a))‖) :
    Summable (bilateralDurfeeBound Q a w C₁) := by
  refine (summable_prod_of_nonneg fun p ↦ by
    dsimp only [bilateralDurfeeBound]; split_ifs <;> positivity).mpr
    ⟨summable_bilateralDurfeeBound_col hQ0 hQ a w C₁, ?_⟩
  refine (hw_sum.mul_left (C₁⁻¹ ^ 2 * (1 - ‖Q‖)⁻¹)).of_nonneg_of_le
    (fun n ↦ tsum_nonneg fun N ↦ by
      dsimp only [bilateralDurfeeBound]; split_ifs <;> positivity) fun n ↦ ?_
  set m : ℕ := max n.toNat ((-n - a).toNat)
  have htsum_le : (∑' N : ℕ, bilateralDurfeeBound Q a w C₁ (n, N)) ≤
      ∑' k : ℕ, C₁⁻¹ ^ 2 * (‖Q‖ ^ (n * (n + a)) * ‖Q‖ ^ k) * ‖w n‖ := by
    have hshift_g : (∑' N : ℕ, bilateralDurfeeBound Q a w C₁ (n, N)) =
        ∑' k : ℕ, bilateralDurfeeBound Q a w C₁ (n, m + k) := by
      have htsum := (add_right_injective m).tsum_eq
        (f := fun N : ℕ ↦ bilateralDurfeeBound Q a w C₁ (n, N))
        (fun N hN ↦ ?_)
      · exact htsum.symm
      · rw [Function.mem_support] at hN
        have hmem : n ∈ Finset.Icc (-(((N + a) : ℕ) : ℤ)) N := by
          by_contra hnot
          exact hN (ite_eq_right fun h ↦ absurd h hnot)
        simp only [Finset.mem_Icc] at hmem
        have hm_le : m ≤ N := max_le (by omega) (by omega)
        exact ⟨N - m, Nat.add_sub_of_le hm_le⟩
    rw [hshift_g]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      ((summable_bilateralDurfeeBound_col hQ0 hQ a w C₁ n).comp_injective (add_right_injective m))
      (((summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left
        (‖Q‖ ^ (n * (n + a)))).mul_left (C₁⁻¹ ^ 2) |>.mul_right ‖w n‖)
    dsimp only [bilateralDurfeeBound]
    split_ifs
    · have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
      have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
      have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
      have hexp : n * (n + a) + (k : ℤ) ≤
          ((m + k : ℕ) : ℤ) * ((m + k : ℕ) + a) := by
        push_cast
        have hnm : n * (n + a) ≤ (m : ℤ) * (m + a) := by
          rcases le_or_gt 0 n with hn | hn
          · have hm_ge : n ≤ (m : ℤ) := by
              have : (n.toNat : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr (le_max_left _ _)
              linarith [Int.toNat_of_nonneg hn]
            nlinarith
          · have hm_ge : -n - (a : ℤ) ≤ (m : ℤ) := by
              have : ((-n - a).toNat : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr (le_max_right _ _)
              have ha1 : (a : ℤ) ≤ 1 := Nat.cast_le.mpr ha_le
              have hnonneg : (0 : ℤ) ≤ -n - (a : ℤ) := by omega
              linarith [Int.toNat_of_nonneg hnonneg]
            nlinarith [show (0 : ℤ) ≤ (m : ℤ) + n + (a : ℤ) by omega]
        have hk_quad : (k : ℤ) ≤ 2 * (m : ℤ) * (k : ℤ) + (k : ℤ) ^ 2 + (a : ℤ) * (k : ℤ) := by
          rcases eq_or_lt_of_le hk0 with hk0' | hkpos
          · simp [← hk0']
          · nlinarith
        linarith [show ((m : ℤ) + (k : ℤ)) * ((m : ℤ) + (k : ℤ) + (a : ℤ)) =
          (m : ℤ) * ((m : ℤ) + (a : ℤ)) +
            (2 * (m : ℤ) * (k : ℤ) + (k : ℤ) ^ 2 + (a : ℤ) * (k : ℤ)) by ring]
      have hle := zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr hQ0) hQ.le hexp
      rw [zpow_add₀ (norm_ne_zero_iff.mpr hQ0), zpow_natCast] at hle
      gcongr
    · positivity
  refine htsum_le.trans ?_
  rw [tsum_mul_right, tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one (norm_nonneg Q) hQ, norm_mul, norm_zpow]
  ring_nf
  exact le_rfl

private lemma tsum_bilateral_durfee_fubini {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    {a : ℕ} (ha_le : a ≤ 1) (w : ℤ → ℂ)
    (hw_sum : Summable fun n : ℤ ↦ ‖w n * Q ^ (n * (n + a))‖) :
    (∑' N : ℕ, ∑ n ∈ Finset.Icc (-((N + a : ℕ) : ℤ)) N,
      w n * Q ^ ((N : ℤ) * (N + a)) /
        (TauCeti.qPochhammer Q Q (N - n).toNat *
          TauCeti.qPochhammer Q Q ((N + a : ℕ) + n).toNat)) =
      (1 / TauCeti.qPochhammerInf Q Q) * ∑' n : ℤ, w n * Q ^ (n * (n + a)) := by
  obtain ⟨C₁, _, hC₁, _, hbounds⟩ := exists_bound_qPochhammer_self hQ
  have hf_sum : Summable (Function.uncurry (bilateralDurfeeTerm Q a w)) := by
    refine Summable.of_norm
      ((summable_bilateralDurfeeBound hQ0 hQ a ha_le w C₁ hw_sum).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
    dsimp only [Function.uncurry_def, bilateralDurfeeTerm, bilateralDurfeeBound]
    split_ifs
    · rw [norm_div, norm_mul, norm_zpow, norm_mul, div_eq_inv_mul]
      have h1 := (hbounds (p.2 - p.1).toNat).1
      have h2 := (hbounds ((p.2 + a : ℕ) + p.1).toNat).1
      have hden : C₁ ^ 2 ≤
          ‖TauCeti.qPochhammer Q Q (p.2 - p.1).toNat‖ *
            ‖TauCeti.qPochhammer Q Q ((p.2 + a : ℕ) + p.1).toNat‖ := by
        rw [sq]
        exact mul_le_mul h1 h2 hC₁.le (norm_nonneg _)
      have hinv : (‖TauCeti.qPochhammer Q Q (p.2 - p.1).toNat‖ *
          ‖TauCeti.qPochhammer Q Q ((p.2 + a : ℕ) + p.1).toNat‖)⁻¹ ≤ C₁⁻¹ ^ 2 :=
        (inv_anti₀ (sq_pos_of_pos hC₁) hden).trans_eq (inv_pow C₁ 2).symm
      calc (‖TauCeti.qPochhammer Q Q (p.2 - p.1).toNat‖ *
              ‖TauCeti.qPochhammer Q Q ((p.2 + a : ℕ) + p.1).toNat‖)⁻¹ *
              (‖w p.1‖ * ‖Q‖ ^ ((p.2 : ℤ) * (p.2 + a)))
          ≤ C₁⁻¹ ^ 2 * (‖w p.1‖ * ‖Q‖ ^ ((p.2 : ℤ) * (p.2 + a))) := by gcongr
        _ = C₁⁻¹ ^ 2 * ‖Q‖ ^ ((p.2 : ℤ) * (p.2 + a)) * ‖w p.1‖ := by ring
    · simp
  have hrow : (∑' N : ℕ, ∑' n : ℤ, bilateralDurfeeTerm Q a w n N) =
      ∑' N : ℕ, ∑ n ∈ Finset.Icc (-((N + a : ℕ) : ℤ)) N,
        w n * Q ^ ((N : ℤ) * (N + a)) /
          (TauCeti.qPochhammer Q Q (N - n).toNat *
            TauCeti.qPochhammer Q Q ((N + a : ℕ) + n).toNat) :=
    tsum_congr fun N ↦ by
      dsimp only [bilateralDurfeeTerm]
      rw [tsum_eq_sum (s := Finset.Icc (-((N + a : ℕ) : ℤ)) N) fun n hn ↦
        ite_eq_right fun h ↦ absurd h hn]
      exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn
  have hcol : (∑' n : ℤ, ∑' N : ℕ, bilateralDurfeeTerm Q a w n N) =
      (1 / TauCeti.qPochhammerInf Q Q) * ∑' n : ℤ, w n * Q ^ (n * (n + a)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hfactor : (fun N : ℕ ↦ bilateralDurfeeTerm Q a w n N) = fun N : ℕ ↦
        w n * (if n ∈ Finset.Icc (-((N + a : ℕ) : ℤ)) N then
          Q ^ ((N : ℤ) * (N + a)) /
            (TauCeti.qPochhammer Q Q (N - n).toNat *
              TauCeti.qPochhammer Q Q ((N + a : ℕ) + n).toNat)
        else 0) := by
      ext N
      dsimp only [bilateralDurfeeTerm]
      split_ifs <;> ring
    rw [hfactor, tsum_mul_left, tsum_durfee_bilateral hQ0 hQ ha_le n]
    ring
  rw [← hrow, ← hcol]
  exact hf_sum.tsum_comm

/-- Watson's bilateral series identity for $\omega(q)$: for $0 < \lVert q \rVert < 1$ with
$q^{2n+1} \ne 1$ for all $n \in \mathbb{Z}$,
$\omega(q) = \frac{1}{E(q^2)} \sum_{n=-\infty}^{\infty} \frac{(-1)^n q^{3n(n+1)}}{1 - q^{2n+1}}$. -/
theorem watson_omega_identity {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hq_odd : ∀ n : ℤ, q ^ (2 * n + 1) ≠ 1) :
    mockThetaOmega q =
      (1 / eulerProd (q ^ 2)) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1)) / (1 - q ^ (2 * n + 1)) := by
  have hq2 := norm_pow_lt_one_of_pos hq two_pos
  have hq2_0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have h1q : q⁻¹ * q ^ 2 = q := by field_simp [hq0]
  have hfin : ∀ N : ℕ,
      1 / TauCeti.qPochhammer q (q ^ 2) (N + 1) ^ 2 =
        ∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) N,
          (-1 : ℂ) ^ n * q ^ (n * (n + 1)) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N - n).toNat *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N + 1 : ℕ) + n).toNat *
              (1 - q ^ (2 * n + 1))) := by
    intro N
    have hpf := master_partial_fraction (q := q ^ 2) (z := q) hq2_0 hq2 hq0 (N + 1) N
      fun k _ hk ↦ by
        nth_rw 1 [← zpow_one q] at hk
        rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0] at hk
        exact hq_odd k (by simpa [add_comm 1 (2 * k)] using hk)
    rw [h1q, ← sq] at hpf
    have hnum1 := qPochhammer_self_ne_zero_of_norm_lt_one hq2 (N + 1)
    have hnum2 := qPochhammer_self_ne_zero_of_norm_lt_one hq2 N
    have hnum_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N + 1) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) N ≠ 0 := mul_ne_zero hnum1 hnum2
    have hdiv := congrArg (· / (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N + 1) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) N)) hpf
    have hlhs : (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N + 1) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) N) /
        TauCeti.qPochhammer q (q ^ 2) (N + 1) ^ 2 /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N + 1) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) N) =
        1 / TauCeti.qPochhammer q (q ^ 2) (N + 1) ^ 2 := by
      field_simp [hnum1, hnum2]
    rw [hlhs, Finset.sum_div] at hdiv
    rw [hdiv]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp1 : (q ^ 2) ^ (n * (n + 1) / 2) = q ^ (n * (n + 1)) := by
      obtain ⟨k, hk⟩ := (Int.even_mul_succ_self n).two_dvd
      have hdk : n * (n + 1) / 2 = k := by omega
      rw [hdk, ← zpow_natCast q 2, ← zpow_mul, hk]
      norm_num
    have hexp2 : q * (q ^ 2) ^ n = q ^ (2 * n + 1) := by
      nth_rw 1 [← zpow_one q]
      rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0]
      congr 1
      ring
    have ha_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq2 (N - n).toNat
    have hb_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq2 ((N + 1 : ℕ) + n).toNat
    rw [hexp1, hexp2]
    field_simp [hnum1, hnum2, ha_ne, hb_ne]
  have hfub := tsum_bilateral_durfee_fubini hq2_0 hq2 le_rfl
    (fun n ↦ (-1 : ℂ) ^ n * q ^ (n * (n + 1)) / (1 - q ^ (2 * n + 1))) ?_
  · have hrow_eq : mockThetaOmega q =
        ∑' N : ℕ, ∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) N,
          ((-1 : ℂ) ^ n * q ^ (n * (n + 1)) / (1 - q ^ (2 * n + 1))) *
            (q ^ 2) ^ ((N : ℤ) * (N + (1 : ℕ))) /
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N - n).toNat *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N + 1 : ℕ) + n).toNat) := by
      rw [mockThetaOmega_def]
      refine tsum_congr fun N ↦ ?_
      have hN_pow : q ^ (2 * N * (N + 1)) = (q ^ 2) ^ ((N : ℤ) * (N + (1 : ℕ))) := by
        rw [← zpow_natCast, ← zpow_natCast q 2, ← zpow_mul]
        congr 1
        push_cast
        ring
      rw [hN_pow, div_eq_mul_one_div, hfin N, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have ha_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq2 (N - n).toNat
      have hb_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq2 ((N + 1 : ℕ) + n).toNat
      have h1n : 1 - q ^ (2 * n + 1) ≠ 0 := sub_ne_zero.mpr (hq_odd n).symm
      field_simp [ha_ne, hb_ne, h1n]
    rw [hrow_eq, hfub, eulerProd_def]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [div_mul_eq_mul_div, mul_assoc ((-1 : ℂ) ^ n), ← zpow_natCast q 2, ← zpow_mul,
      ← zpow_add₀ hq0]
    congr 3
    push_cast
    ring
  · refine (summable_norm_watson_omega hq0 hq hq_odd).congr fun n ↦ ?_
    simp only [norm_div, norm_mul, norm_zpow, norm_pow]
    rw [div_mul_eq_mul_div, mul_assoc (‖(-1 : ℂ)‖ ^ n), ← zpow_natCast ‖q‖ 2, ← zpow_mul,
      ← zpow_add₀ (norm_ne_zero_iff.mpr hq0)]
    congr 3
    push_cast
    ring

/-- Watson's bilateral series identity for $f(q)$ (repaired from `eq:fidWAT` of
`arXiv:2510.21157`, which omits the leading factor of $2$): for $0 < \lVert q \rVert < 1$ with
$q^n \ne -1$ for all $n \in \mathbb{Z}$,
$f(q) = \frac{2}{E(q)} \sum_{n=-\infty}^{\infty} \frac{(-1)^n q^{n(3n+1)/2}}{1 + q^n}$. -/
theorem watson_f_identity {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hq_neg : ∀ n : ℤ, q ^ n ≠ -1) :
    mockThetaF q =
      (2 / eulerProd q) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 + q ^ n) := by
  have hfin : ∀ N : ℕ,
      1 / TauCeti.qPochhammer (-q) q N ^ 2 =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          2 * (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) /
            (TauCeti.qPochhammer q q (N - n).toNat *
              TauCeti.qPochhammer q q (N + n).toNat *
              (1 + q ^ n)) := by
    intro N
    have hpf := master_partial_fraction hq0 hq (by norm_num : (-1 : ℂ) ≠ 0) N N
      fun k _ hk ↦ hq_neg k (by linear_combination -hk)
    have h1q : (-1 : ℂ)⁻¹ * q = -q := by norm_num
    have hsucc : TauCeti.qPochhammer (-1 : ℂ) q (N + 1) = 2 * TauCeti.qPochhammer (-q) q N := by
      rw [TauCeti.qPochhammer_succ_left]
      norm_num
    rw [h1q, hsucc, mul_assoc, ← sq] at hpf
    have hN_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq N
    have hdiv := congrArg (· * (2 / (TauCeti.qPochhammer q q N * TauCeti.qPochhammer q q N))) hpf
    have hlhs : TauCeti.qPochhammer q q N ^ 2 /
          (2 * (TauCeti.qPochhammer (-q) q N * TauCeti.qPochhammer (-q) q N)) *
        (2 / (TauCeti.qPochhammer q q N * TauCeti.qPochhammer q q N)) =
        1 / TauCeti.qPochhammer (-q) q N ^ 2 := by
      field_simp [hN_ne]
    rw [Finset.sum_mul, hlhs] at hdiv
    rw [hdiv]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have ha_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq (N - n).toNat
    have hb_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq (N + n).toNat
    have h1n : 1 - (-1 : ℂ) * q ^ n = 1 + q ^ n := by ring
    rw [h1n]
    field_simp [hN_ne, ha_ne, hb_ne]
  have hexp_f : ∀ n : ℤ, n * (n + 1) / 2 + n * (n + (0 : ℕ)) = n * (3 * n + 1) / 2 := by
    intro n
    obtain ⟨u, hu⟩ := (Int.even_mul_succ_self n).two_dvd
    have : 2 ∣ n * (3 * n + 1) := ⟨n ^ 2 + u, by linear_combination hu⟩
    obtain ⟨v, hv⟩ := this
    have hlin : n * (n + 1) + 2 * (n * (n + (0 : ℕ))) = n * (3 * n + 1) := by push_cast; ring
    omega
  have hfub := tsum_bilateral_durfee_fubini hq0 hq (Nat.zero_le 1)
    (fun n ↦ 2 * (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 + q ^ n)) ?_
  · have hrow_eq : mockThetaF q =
        ∑' N : ℕ, ∑ n ∈ Finset.Icc (-((N + (0 : ℕ) : ℕ) : ℤ)) N,
          (2 * (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 + q ^ n)) *
            q ^ ((N : ℤ) * (N + (0 : ℕ))) /
              (TauCeti.qPochhammer q q (N - n).toNat *
                TauCeti.qPochhammer q q ((N + (0 : ℕ) : ℕ) + n).toNat) := by
      rw [mockThetaF_def]
      refine tsum_congr fun N ↦ ?_
      have hN_pow : q ^ (N ^ 2) = q ^ ((N : ℤ) * (N + (0 : ℕ))) := by
        rw [← zpow_natCast]
        congr 1
        push_cast
        ring
      rw [hN_pow, div_eq_mul_one_div, hfin N, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Nat.cast_zero, add_zero]
      have ha_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq (N - n).toNat
      have hb_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq (N + n).toNat
      have h1n : 1 + q ^ n ≠ 0 := fun h ↦ hq_neg n (by linear_combination h)
      field_simp [ha_ne, hb_ne, h1n]
    have hpull : (∑' n : ℤ, 2 * (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 + q ^ n) *
          q ^ (n * (n + (0 : ℕ)))) =
        2 * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 + q ^ n) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [div_mul_eq_mul_div, mul_assoc (2 : ℂ), mul_assoc (2 : ℂ), mul_assoc ((-1 : ℂ) ^ n),
        ← zpow_add₀ hq0, hexp_f n]
      ring
    rw [hrow_eq, hfub, hpull, eulerProd_def]
    ring
  · refine ((summable_norm_watson_f hq0 hq hq_neg).mul_left 2).congr fun n ↦ ?_
    simp only [norm_div, norm_mul, norm_zpow, Complex.norm_ofNat]
    rw [div_mul_eq_mul_div, mul_assoc (2 : ℝ), mul_assoc (2 : ℝ), mul_assoc (‖(-1 : ℂ)‖ ^ n),
      ← zpow_add₀ (norm_ne_zero_iff.mpr hq0), hexp_f n]
    ring

/-- Witness showing that the unscaled formula in `eq:fidWAT` of `arXiv:2510.21157` fails at
$q = 1 / 2$ due to the omitted leading factor of $2$. -/
theorem watson_f_identity_unrepaired_false :
    mockThetaF (1 / 2) ≠
      (1 / eulerProd (1 / 2)) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n * (3 * n + 1) / 2) /
          (1 + (1 / 2 : ℂ) ^ n) := by
  have hq0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq_neg : ∀ n : ℤ, (1 / 2 : ℂ) ^ n ≠ -1 := by
    intro n h
    have hre := congrArg Complex.re h
    have hcast : ((1 / 2 : ℂ) ^ n).re = (1 / 2 : ℝ) ^ n := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_zpow, ofReal_re]
    rw [hcast] at hre
    have hpos : 0 < (1 / 2 : ℝ) ^ n := zpow_pos (by norm_num) n
    linarith [show (-1 : ℂ).re = -1 by norm_num]
  have hid := watson_f_identity hq0 hq hq_neg
  intro hfalse
  have h2 : mockThetaF (1 / 2) = 2 * mockThetaF (1 / 2) := by
    calc mockThetaF (1 / 2)
        = (2 / eulerProd (1 / 2)) *
            ∑' n : ℤ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n * (3 * n + 1) / 2) /
              (1 + (1 / 2 : ℂ) ^ n) := hid
      _ = 2 * ((1 / eulerProd (1 / 2)) *
            ∑' n : ℤ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n * (3 * n + 1) / 2) /
              (1 + (1 / 2 : ℂ) ^ n)) := by ring
      _ = 2 * mockThetaF (1 / 2) := by rw [← hfalse]
  have hf0 : mockThetaF (1 / 2) = 0 := by linear_combination -h2
  let b : ℕ → ℝ := fun n ↦
    (1 / 2 : ℝ) ^ (n ^ 2) / TauCeti.qPochhammer (-(1 / 2 : ℝ)) (1 / 2 : ℝ) n ^ 2
  have hterm_cast : ∀ n : ℕ,
      (1 / 2 : ℂ) ^ (n ^ 2) / TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2 : ℂ) n ^ 2 =
        (b n : ℂ) := by
    intro n
    dsimp only [b]
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
    push_cast
    rfl
  have hpoch_ge_one : ∀ n : ℕ, 1 ≤ TauCeti.qPochhammer (-(1 / 2 : ℝ)) (1 / 2 : ℝ) n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [TauCeti.qPochhammer_succ]
      have hfac : 1 ≤ 1 - -(1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
        have : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
        linarith
      nlinarith
  have hb_sum : Summable b := by
    refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).of_nonneg_of_le
      (fun n ↦ div_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _)) fun n ↦ ?_
    have h1 : (1 / 2 : ℝ) ^ (n ^ 2) ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_self_pow two_ne_zero n)
    have hden : 1 ≤ TauCeti.qPochhammer (-(1 / 2 : ℝ)) (1 / 2 : ℝ) n ^ 2 :=
      one_le_pow₀ (hpoch_ge_one n)
    exact (div_le_self (pow_nonneg (by norm_num) _) hden).trans h1
  have hre_ge : 1 ≤ (mockThetaF (1 / 2)).re := by
    have hsum_cast : mockThetaF (1 / 2) = ((∑' n : ℕ, b n : ℝ) : ℂ) := by
      rw [mockThetaF_def, ofReal_tsum]
      exact tsum_congr hterm_cast
    rw [hsum_cast, ofReal_re]
    have hb0 : b 0 = 1 := by simp [b]
    rw [← hb0]
    exact hb_sum.le_tsum 0 fun n _ ↦ div_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _)
  rw [hf0, zero_re] at hre_ge
  linarith

end Papers.arxiv_2510_21157
