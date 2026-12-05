module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Poggioni, Didier Clamond, Yves
   D'Angelo, "A new class of finite difference methods: The zigzag schemes", arXiv:2505.17969
   (v1), https://arxiv.org/abs/2505.17969v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17969.ZigzagSeries

/-!
# Infinite-Order Zigzag $\sigma$-Factor Series and $N \to \infty$ Limit

Formalization of the infinite-series representation and $N \to \infty$ convergence of the
forward-first zigzag $\sigma$-factor in Section 4.2 (`zigzag.tex`, Equation (29)) of Lorenzo
Poggioni, Didier Clamond, and Yves D'Angelo, *"A new class of finite difference methods: The
zigzag schemes"*, `arXiv:2505.17969v1` (2025), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_17969.zigzagSigmaInfTerm`,
  `Papers.arxiv_2505_17969.zigzagSigmaInfTerm_def`: general `j`-th term of the infinite-order
  forward-first zigzag $\sigma$-factor series.
* `Papers.arxiv_2505_17969.hasSum_zigzagSigmaInf`: infinite-series identity
  $\sum_{j=1}^\infty Z_\infty^j [\mathrm{sinc}(j \pi k / k_{\max}) - (-1)^j i
  (1 - \cos(j \pi k / k_{\max})) / (j \pi k / k_{\max})] = \sigma_Z(k, \infty)$ for all
  $k_{\max} \ne 0$ and $k \ne 0$.
* `Papers.arxiv_2505_17969.tendsto_zigzagSigma`: convergence $\sigma_Z(k, N) \to
  \sigma_Z(k, \infty)$ as $N \to \infty$ for all $k_{\max} \ne 0$ and $k \in \mathbb{R}$.

## Source correspondence

`zigzag.tex` (`arXiv:2505.17969v1`):
* Section 4.2 (Equation (29), lines 494–505): `zigzagSigmaInfTerm`, `zigzagSigmaInfTerm_def`,
  `hasSum_zigzagSigmaInf`, `tendsto_zigzagSigma`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2505_17969

/-! ### Infinite-Order Zigzag $\sigma$-Factor Series and $N \to \infty$ Limit -/

/-- The `j`-th term (`j ≥ 1`, `0` at `j = 0`) of the infinite-order forward-first zigzag
$\sigma$-factor series
`\sum_{j=1}^\infty Z_\infty^j [\mathrm{sinc}(j \pi k / k_{\max})`
`- (-1)^j i (1 - \cos(j \pi k / k_{\max})) / (j \pi k / k_{\max})]`. -/
noncomputable def zigzagSigmaInfTerm (kmax k : ℝ) (j : ℕ) : ℂ :=
  if j = 0 then 0
  else
    ((zigzagCoeffInf j : ℝ) : ℂ) *
      ((Real.sinc ((j : ℝ) * Real.pi * k / kmax) : ℂ) -
        ((-1 : ℂ) ^ j) * Complex.I *
          (((1 - Real.cos ((j : ℝ) * Real.pi * k / kmax)) /
            ((j : ℝ) * Real.pi * k / kmax) : ℝ) : ℂ))

/-- Definitional unfolding of `zigzagSigmaInfTerm`. -/
theorem zigzagSigmaInfTerm_def (kmax k : ℝ) (j : ℕ) :
    zigzagSigmaInfTerm kmax k j =
      if j = 0 then 0
      else
        ((zigzagCoeffInf j : ℝ) : ℂ) *
          ((Real.sinc ((j : ℝ) * Real.pi * k / kmax) : ℂ) -
            ((-1 : ℂ) ^ j) * Complex.I *
              (((1 - Real.cos ((j : ℝ) * Real.pi * k / kmax)) /
                ((j : ℝ) * Real.pi * k / kmax) : ℝ) : ℂ)) := rfl

private lemma complex_log_div_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.log (a / b) = Complex.log a - Complex.log b := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  have harga : |a.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have hargb : |b.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have him_lo : -Real.pi < (Complex.log a - Complex.log b).im := by
    rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    linarith [abs_lt.mp harga, abs_lt.mp hargb]
  have him_hi : (Complex.log a - Complex.log b).im ≤ Real.pi := by
    rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    linarith [abs_lt.mp harga, abs_lt.mp hargb]
  rw [← Complex.log_exp him_lo him_hi, Complex.exp_sub, Complex.exp_log ha0, Complex.exp_log hb0]

private lemma zigzagSigmaInfTerm_odd_eq {kmax k : ℝ} (hkmax : kmax ≠ 0) (hk0 : k ≠ 0)
    {l : ℕ} (hl : 1 ≤ l) :
    zigzagSigmaInfTerm kmax k (2 * l - 1) =
      ((kmax : ℂ) / (Complex.I * Real.pi * (k : ℂ))) *
        (zigzagArsinhTermC l (Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))) -
          zigzagArsinhTermC l 1) := by
  have hj_ne : 2 * l - 1 ≠ 0 := by omega
  simp only [zigzagSigmaInfTerm_def, hj_ne, ↓reduceIte]
  have hodd_pow : ((-1 : ℂ) ^ (2 * l - 1)) = -1 := by
    have : 2 * l - 1 = 2 * (l - 1) + 1 := by omega
    rw [this, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have htrig :
      ((Real.sinc (((2 * l - 1 : ℕ) : ℝ) * Real.pi * k / kmax) : ℂ) -
        ((-1 : ℂ) ^ (2 * l - 1)) * Complex.I *
          (((1 - Real.cos (((2 * l - 1 : ℕ) : ℝ) * Real.pi * k / kmax)) /
            (((2 * l - 1 : ℕ) : ℝ) * Real.pi * k / kmax) : ℝ) : ℂ)) =
      (Complex.exp (((2 * l - 1 : ℕ) : ℂ) * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) - 1) /
        (((2 * l - 1 : ℕ) : ℂ) * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) := by
    have harg_ne : ((2 * l - 1 : ℕ) : ℝ) * Real.pi * k / kmax ≠ 0 :=
      div_ne_zero
        (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hj_ne) Real.pi_ne_zero) hk0) hkmax
    rw [hodd_pow, neg_one_mul, neg_mul, sub_neg_eq_add]
    simp only [Real.sinc_of_ne_zero harg_ne, Complex.ofReal_div, Complex.ofReal_sin,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos]
    have hexp :
        Complex.exp (((2 * l - 1 : ℕ) : ℂ) * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) =
          Complex.exp (((((2 * l - 1 : ℕ) : ℝ) * Real.pi * k / kmax : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hjc : ((2 * l - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj_ne
    have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
    have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    field_simp [hjc, hpic, hkc, hkmaxc]
    ring_nf
    rw [hI2]
    ring
  rw [htrig]
  have hcoeff :
      ((zigzagCoeffInf (2 * l - 1) : ℝ) : ℂ) = centralBinomC (l - 1) := by
    by_cases hl1 : l = 1
    · subst hl1
      simp [zigzagCoeffInf_def, centralBinomC_def]
    · have hj_gt1 : 2 * l - 1 ≠ 1 := by omega
      simp only [zigzagCoeffInf_def, hj_ne, hj_gt1, ↓reduceIte, centralBinomC_def]
      have hdiv : (2 * l - 1) / 2 = l - 1 := by omega
      have hmod : (2 * l - 1) % 2 = 1 := by omega
      have hpow : (-1 : ℝ) ^ (l - 1 + 1 + 1) = (-1 : ℝ) ^ (l - 1) := by
        rw [show l - 1 + 1 + 1 = (l - 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
      rw [hdiv, hmod, hpow]
      push_cast
      rfl
  rw [hcoeff]
  simp only [zigzagArsinhTermC_def, Nat.ne_of_gt hl, ↓reduceIte, ← Complex.exp_nat_mul]
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  have hjc : ((2 * l - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj_ne
  have harg_eq :
      ((2 * l - 1 : ℕ) : ℂ) * (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) =
        ((2 * l - 1 : ℕ) : ℂ) * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ) := by ring
  rw [harg_eq]
  field_simp [hpic, hkc, hkmaxc, hjc]
  ring

private lemma zigzagSigmaInfTerm_even_eq {kmax k : ℝ} (hkmax : kmax ≠ 0) (hk0 : k ≠ 0)
    {l : ℕ} (hl : 1 ≤ l) :
    zigzagSigmaInfTerm kmax k (2 * l) =
      -((kmax : ℂ) / (Complex.I * Real.pi * (k : ℂ))) *
        (zigzagLogHalfTermC l (Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))) -
          zigzagLogHalfTermC l 1) := by
  have hj_ne : 2 * l ≠ 0 := by omega
  simp only [zigzagSigmaInfTerm_def, hj_ne, ↓reduceIte]
  have heven_pow : ((-1 : ℂ) ^ (2 * l)) = 1 := by
    rw [pow_mul, neg_one_sq, one_pow]
  have htrig :
      ((Real.sinc (((2 * l : ℕ) : ℝ) * Real.pi * k / kmax) : ℂ) -
        ((-1 : ℂ) ^ (2 * l)) * Complex.I *
          (((1 - Real.cos (((2 * l : ℕ) : ℝ) * Real.pi * k / kmax)) /
            (((2 * l : ℕ) : ℝ) * Real.pi * k / kmax) : ℝ) : ℂ)) =
      (Complex.exp (-((2 * l : ℕ) : ℂ) * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) - 1) /
        (-((2 * l : ℕ) : ℂ) * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) := by
    have harg_ne : ((2 * l : ℕ) : ℝ) * Real.pi * k / kmax ≠ 0 :=
      div_ne_zero
        (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hj_ne) Real.pi_ne_zero) hk0) hkmax
    rw [heven_pow, one_mul]
    simp only [Real.sinc_of_ne_zero harg_ne, Complex.ofReal_div, Complex.ofReal_sin,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos]
    have hexp :
        Complex.exp (-((2 * l : ℕ) : ℂ) * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) =
          Complex.exp (((-((2 * l : ℕ) : ℝ) * Real.pi * k / kmax : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have hcos_neg :
        Complex.cos (((-((2 * l : ℕ) : ℝ) * Real.pi * k / kmax : ℝ) : ℂ)) =
          (Real.cos (((2 * l : ℕ) : ℝ) * Real.pi * k / kmax) : ℂ) := by
      rw [← Complex.ofReal_cos,
        show -((2 * l : ℕ) : ℝ) * Real.pi * k / kmax = -(((2 * l : ℕ) : ℝ) * Real.pi * k / kmax)
          by ring,
        Real.cos_neg]
    have hsin_neg :
        Complex.sin (((-((2 * l : ℕ) : ℝ) * Real.pi * k / kmax : ℝ) : ℂ)) =
          -(Real.sin (((2 * l : ℕ) : ℝ) * Real.pi * k / kmax) : ℂ) := by
      rw [← Complex.ofReal_sin,
        show -((2 * l : ℕ) : ℝ) * Real.pi * k / kmax = -(((2 * l : ℕ) : ℝ) * Real.pi * k / kmax)
          by ring,
        Real.sin_neg, Complex.ofReal_neg]
    rw [hexp, Complex.exp_mul_I, hcos_neg, hsin_neg]
    have hjc : ((2 * l : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj_ne
    have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
    have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    field_simp [hjc, hpic, hkc, hkmaxc]
    ring_nf
    rw [hI2]
    ring
  rw [htrig]
  have hcoeff :
      ((zigzagCoeffInf (2 * l) : ℝ) : ℂ) = -centralBinomC l := by
    have hj_gt1 : 2 * l ≠ 1 := by omega
    simp only [zigzagCoeffInf_def, hj_ne, hj_gt1, ↓reduceIte, centralBinomC_def]
    have hdiv : (2 * l) / 2 = l := by omega
    have hmod : (2 * l) % 2 = 0 := by omega
    rw [hdiv, hmod, add_zero, pow_succ]
    push_cast
    ring
  rw [hcoeff]
  simp only [zigzagLogHalfTermC_def, Nat.ne_of_gt hl, ↓reduceIte, ← Complex.exp_nat_mul]
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  have hjc : ((2 * l : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj_ne
  have harg_eq :
      ((2 * l : ℕ) : ℂ) * (-Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) =
        -((2 * l : ℕ) : ℂ) * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ) := by ring
  rw [harg_eq]
  field_simp [hpic, hkc, hkmaxc, hjc]
  ring

private lemma norm_zigzagSigmaInfTerm_le {kmax k : ℝ} (hkmax : kmax ≠ 0) (hk0 : k ≠ 0) (j : ℕ) :
    ‖zigzagSigmaInfTerm kmax k j‖ ≤
      if j = 0 then 0
      else (2 * |kmax| / (Real.pi * |k|)) *
        (‖centralBinomC ((j - 1) / 2)‖ / ((((j - 1) / 2 : ℕ) : ℝ) + 1)) := by
  by_cases hj : j = 0
  · simp [zigzagSigmaInfTerm_def, hj]
  · simp only [hj, ↓reduceIte]
    have hk_pos : 0 < Real.pi * |k| := mul_pos Real.pi_pos (abs_pos.mpr hk0)
    have hkmax_pos : 0 < |kmax| := abs_pos.mpr hkmax
    rcases Nat.even_or_odd j with ⟨l, hl⟩ | ⟨l, rfl⟩
    · rw [← two_mul] at hl
      subst hl
      have hl1 : 1 ≤ l := by omega
      rw [zigzagSigmaInfTerm_even_eq hkmax hk0 hl1, norm_mul, norm_neg]
      have hpref :
          ‖(kmax : ℂ) / (Complex.I * Real.pi * (k : ℂ))‖ = |kmax| / (Real.pi * |k|) := by
        simp [abs_of_pos Real.pi_pos, mul_assoc]
      have hz_norm : ‖Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))‖ ≤ 1 := by
        have harg :
            -Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ) =
              ((-(Real.pi * k / kmax) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have hdiff :
          ‖zigzagLogHalfTermC l (Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))) -
            zigzagLogHalfTermC l 1‖ ≤
            2 * (‖centralBinomC l‖ / ((l : ℝ) + 1)) := by
        calc
          ‖zigzagLogHalfTermC l (Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))) -
              zigzagLogHalfTermC l 1‖ ≤
            ‖zigzagLogHalfTermC l (Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)))‖ +
              ‖zigzagLogHalfTermC l 1‖ := norm_sub_le _ _
          _ ≤ (‖centralBinomC l‖ / ((l : ℝ) + 1)) + (‖centralBinomC l‖ / ((l : ℝ) + 1)) := by
              have h1 := norm_zigzagLogHalfTermC_le hz_norm l
              have h2 := norm_zigzagLogHalfTermC_le (by simp : ‖(1 : ℂ)‖ ≤ 1) l
              simp only [Nat.ne_of_gt hl1, ↓reduceIte] at h1 h2
              exact add_le_add h1 h2
          _ = 2 * (‖centralBinomC l‖ / ((l : ℝ) + 1)) := by ring
      have hdiv_eq : (2 * l - 1) / 2 = l - 1 := by omega
      have hl_succ : (((l - 1 : ℕ) : ℝ) + 1) = (l : ℝ) := by
        rw [Nat.cast_sub hl1]; push_cast; ring
      have hbin_le :
          ‖centralBinomC l‖ / ((l : ℝ) + 1) ≤
            ‖centralBinomC (l - 1)‖ / (((l - 1 : ℕ) : ℝ) + 1) := by
        rw [hl_succ]
        have hrel : centralBinomC l =
            centralBinomC (l - 1) *
              (-(2 * ((l - 1 : ℕ) : ℂ) + 1) / (2 * ((l - 1 : ℕ) : ℂ) + 2)) := by
          have : l = (l - 1) + 1 := by omega
          conv_lhs => rw [this]
          simp only [centralBinomC_def]
          have hfac2 : (Nat.factorial (2 * ((l - 1) + 1)) : ℂ) =
              (2 * ((l - 1 : ℕ) : ℂ) + 2) * (2 * ((l - 1 : ℕ) : ℂ) + 1) *
                (Nat.factorial (2 * (l - 1)) : ℂ) := by
            rw [show 2 * ((l - 1) + 1) = (2 * (l - 1) + 1) + 1 by omega,
              Nat.factorial_succ, Nat.factorial_succ]
            push_cast; ring
          have hfac1 : (Nat.factorial ((l - 1) + 1) : ℂ) =
              (((l - 1 : ℕ) : ℂ) + 1) * (Nat.factorial (l - 1) : ℂ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hpow4 : (4 : ℂ) ^ ((l - 1) + 1) = 4 * (4 : ℂ) ^ (l - 1) := pow_succ' 4 (l - 1)
          have hp1 : ((4 : ℂ) ^ (l - 1) * ((Nat.factorial (l - 1) : ℂ) ^ 2)) ≠ 0 := by
            refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero 2 ?_)
            exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hp2 : (((l - 1 : ℕ) : ℂ) + 1) ≠ 0 := by
            exact_mod_cast (Nat.succ_ne_zero (l - 1))
          rw [hfac2, hfac1, hpow4, pow_succ']
          field_simp [hp1, hp2]
          ring
        have hnorm_le : ‖centralBinomC l‖ ≤ ‖centralBinomC (l - 1)‖ := by
          rw [hrel, norm_mul, norm_div, norm_neg]
          have hnum_le : ‖2 * ((l - 1 : ℕ) : ℂ) + 1‖ ≤ ‖2 * ((l - 1 : ℕ) : ℂ) + 2‖ := by
            have h1 : 2 * ((l - 1 : ℕ) : ℂ) + 1 = ((2 * ((l - 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) := by
              push_cast; rfl
            have h2 : 2 * ((l - 1 : ℕ) : ℂ) + 2 = ((2 * ((l - 1 : ℕ) : ℝ) + 2 : ℝ) : ℂ) := by
              push_cast; rfl
            rw [h1, h2, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
            linarith
          have hden_pos : 0 < ‖2 * ((l - 1 : ℕ) : ℂ) + 2‖ := by
            have h2 : 2 * ((l - 1 : ℕ) : ℂ) + 2 = ((2 * ((l - 1 : ℕ) : ℝ) + 2 : ℝ) : ℂ) := by
              push_cast; rfl
            rw [h2, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            positivity
          exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hden_pos).mpr hnum_le)
        have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
        calc
          ‖centralBinomC l‖ / ((l : ℝ) + 1) ≤ ‖centralBinomC l‖ / (l : ℝ) :=
            div_le_div_of_nonneg_left (norm_nonneg _) hl_pos (by linarith)
          _ ≤ ‖centralBinomC (l - 1)‖ / (l : ℝ) :=
            div_le_div_of_nonneg_right hnorm_le hl_pos.le
      rw [hpref, hdiv_eq]
      calc
        (|kmax| / (Real.pi * |k|)) *
            ‖zigzagLogHalfTermC l (Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))) -
              zigzagLogHalfTermC l 1‖ ≤
          (|kmax| / (Real.pi * |k|)) * (2 * (‖centralBinomC l‖ / ((l : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ ≤ (2 * |kmax| / (Real.pi * |k|)) *
            (‖centralBinomC (l - 1)‖ / (((l - 1 : ℕ) : ℝ) + 1)) := by
          have : (|kmax| / (Real.pi * |k|)) * (2 * (‖centralBinomC l‖ / ((l : ℝ) + 1))) =
              (2 * |kmax| / (Real.pi * |k|)) * (‖centralBinomC l‖ / ((l : ℝ) + 1)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hbin_le (by positivity)
    · have hl1 : 1 ≤ l + 1 := by omega
      have hidx : 2 * (l + 1) - 1 = 2 * l + 1 := by omega
      rw [← hidx, zigzagSigmaInfTerm_odd_eq hkmax hk0 hl1, norm_mul]
      have hpref :
          ‖(kmax : ℂ) / (Complex.I * Real.pi * (k : ℂ))‖ = |kmax| / (Real.pi * |k|) := by
        simp [abs_of_pos Real.pi_pos, mul_assoc]
      have hz_norm : ‖Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))‖ ≤ 1 := by
        have harg :
            Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ) =
              (((Real.pi * k / kmax : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have hdiff :
          ‖zigzagArsinhTermC (l + 1) (Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))) -
            zigzagArsinhTermC (l + 1) 1‖ ≤
            2 * (‖centralBinomC l‖ / ((l : ℝ) + 1)) := by
        calc
          ‖zigzagArsinhTermC (l + 1) (Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))) -
              zigzagArsinhTermC (l + 1) 1‖ ≤
            ‖zigzagArsinhTermC (l + 1) (Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)))‖ +
              ‖zigzagArsinhTermC (l + 1) 1‖ := norm_sub_le _ _
          _ ≤ (‖centralBinomC l‖ / ((l : ℝ) + 1)) + (‖centralBinomC l‖ / ((l : ℝ) + 1)) := by
              have h1 := norm_zigzagArsinhTermC_le hz_norm (l + 1)
              have h2 := norm_zigzagArsinhTermC_le (by simp : ‖(1 : ℂ)‖ ≤ 1) (l + 1)
              simp only [Nat.ne_of_gt hl1, Nat.add_sub_cancel, ↓reduceIte] at h1 h2
              exact add_le_add h1 h2
          _ = 2 * (‖centralBinomC l‖ / ((l : ℝ) + 1)) := by ring
      have hdiv_eq : (2 * (l + 1) - 1 - 1) / 2 = l := by omega
      rw [hpref, hdiv_eq]
      calc
        (|kmax| / (Real.pi * |k|)) *
            ‖zigzagArsinhTermC (l + 1) (Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))) -
              zigzagArsinhTermC (l + 1) 1‖ ≤
          (|kmax| / (Real.pi * |k|)) * (2 * (‖centralBinomC l‖ / ((l : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = (2 * |kmax| / (Real.pi * |k|)) * (‖centralBinomC l‖ / ((l : ℝ) + 1)) := by ring

private lemma summable_zigzagSigmaInfTerm {kmax k : ℝ} (hkmax : kmax ≠ 0) (hk0 : k ≠ 0) :
    Summable (zigzagSigmaInfTerm kmax k) := by
  have hmaj :
      Summable (fun j : ℕ ↦
        if j = 0 then (0 : ℝ)
        else (2 * |kmax| / (Real.pi * |k|)) *
          (‖centralBinomC ((j - 1) / 2)‖ / ((((j - 1) / 2 : ℕ) : ℝ) + 1))) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦ le_rfl) ?_
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have hc := summable_iff_vanishing_norm.mp (summable_centralBinomC_div.mul_left
      (2 * |kmax| / (Real.pi * |k|))) (ε / 2) (half_pos hε)
    obtain ⟨s, hs⟩ := hc
    refine ⟨s.biUnion (fun l ↦ {2 * l, 2 * l + 1}), fun t ht ↦ ?_⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    let u : Finset ℕ := t.image (fun m ↦ m / 2)
    have hu_disj : Disjoint u s := by
      rw [Finset.disjoint_left]
      intro l hlu hls
      obtain ⟨m, hmt, rfl⟩ := Finset.mem_image.mp hlu
      have hm_in : m ∈ s.biUnion (fun l ↦ {2 * l, 2 * l + 1}) := by
        refine Finset.mem_biUnion.mpr ⟨m / 2, hls, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact Finset.disjoint_left.mp ht hmt hm_in
    have hsum_le :
        ∑ m ∈ t, (2 * |kmax| / (Real.pi * |k|)) *
          (‖centralBinomC (m / 2)‖ / (((m / 2 : ℕ) : ℝ) + 1)) ≤
        2 * ∑ l ∈ u, (2 * |kmax| / (Real.pi * |k|)) *
          (‖centralBinomC l‖ / ((l : ℝ) + 1)) := by
      have hfib :
          ∑ m ∈ t, (2 * |kmax| / (Real.pi * |k|)) *
            (‖centralBinomC (m / 2)‖ / (((m / 2 : ℕ) : ℝ) + 1)) =
          ∑ l ∈ u, ∑ m ∈ t with m / 2 = l,
            (2 * |kmax| / (Real.pi * |k|)) *
              (‖centralBinomC (m / 2)‖ / (((m / 2 : ℕ) : ℝ) + 1)) := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext m
          simp only [u, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
          constructor
          · intro hm; exact ⟨m / 2, ⟨m, hm, rfl⟩, hm, rfl⟩
          · rintro ⟨_, _, hm, _⟩; exact hm
        · intro a _ b _ hab
          rw [Function.onFun, Finset.disjoint_left]
          intro m hma hmb
          simp only [Finset.mem_filter] at hma hmb
          exact hab (hma.2.symm.trans hmb.2)
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hcard : (t.filter (fun m ↦ m / 2 = l)).card ≤ 2 := by
        have hsub : t.filter (fun m ↦ m / 2 = l) ⊆ {2 * l, 2 * l + 1} := by
          intro m hm
          simp only [Finset.mem_filter] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        calc
          (t.filter (fun m ↦ m / 2 = l)).card ≤ ({2 * l, 2 * l + 1} : Finset ℕ).card :=
            Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      have hcongr :
          ∑ m ∈ t with m / 2 = l,
            (2 * |kmax| / (Real.pi * |k|)) *
              (‖centralBinomC (m / 2)‖ / (((m / 2 : ℕ) : ℝ) + 1)) =
          ((t.filter (fun m ↦ m / 2 = l)).card : ℝ) *
            ((2 * |kmax| / (Real.pi * |k|)) * (‖centralBinomC l‖ / ((l : ℝ) + 1))) := by
        have h1 :
            ∑ m ∈ t with m / 2 = l,
              (2 * |kmax| / (Real.pi * |k|)) *
                (‖centralBinomC (m / 2)‖ / (((m / 2 : ℕ) : ℝ) + 1)) =
            ∑ _m ∈ t with _m / 2 = l,
              (2 * |kmax| / (Real.pi * |k|)) * (‖centralBinomC l‖ / ((l : ℝ) + 1)) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [(Finset.mem_filter.mp hm).2]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have hs_bound := hs u hu_disj
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hs_bound
    linarith
  exact Summable.of_norm_bounded hmaj (norm_zigzagSigmaInfTerm_le hkmax hk0)

/-- Infinite-series representation of the infinite-order forward-first zigzag $\sigma$-factor
`\sigma_Z(k, \infty)` for `k_{\max} ≠ 0` and `k ≠ 0`:
`\sum_{j=1}^\infty Z_\infty^j [\mathrm{sinc}(j \pi k / k_{\max})`
`- (-1)^j i (1 - \cos(j \pi k / k_{\max})) / (j \pi k / k_{\max})] = \sigma_Z(k, \infty)`. -/
theorem hasSum_zigzagSigmaInf {kmax k : ℝ} (hkmax : kmax ≠ 0) (hk0 : k ≠ 0) :
    HasSum (zigzagSigmaInfTerm kmax k) (zigzagSigmaInf kmax k) := by
  have hsumm := summable_zigzagSigmaInfTerm hkmax hk0
  rw [hsumm.hasSum_iff]
  have hsumm1 : Summable (fun m : ℕ ↦ zigzagSigmaInfTerm kmax k (m + 1)) :=
    (summable_nat_add_iff 1).mpr hsumm
  have hodd : Summable (fun l : ℕ ↦ zigzagSigmaInfTerm kmax k (2 * l + 1)) := by
    have := hsumm1.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)
    simpa [Function.comp_def, add_right_comm] using this
  have heven : Summable (fun l : ℕ ↦ zigzagSigmaInfTerm kmax k (2 * l + 2)) := by
    have := hsumm1.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)
    simpa [Function.comp_def] using this
  have htsum_odd_even :
      (∑' j : ℕ, zigzagSigmaInfTerm kmax k j) =
        ∑' l : ℕ,
          (zigzagSigmaInfTerm kmax k (2 * l + 1) + zigzagSigmaInfTerm kmax k (2 * l + 2)) := by
    have hsp0 := hsumm.sum_add_tsum_nat_add 1
    have hz0 : zigzagSigmaInfTerm kmax k 0 = 0 := by simp [zigzagSigmaInfTerm_def]
    rw [Finset.sum_range_one, hz0, zero_add] at hsp0
    rw [← hsp0]
    have hpartial : ∀ N : ℕ,
        ∑ l ∈ range N,
          (zigzagSigmaInfTerm kmax k (2 * l + 1) + zigzagSigmaInfTerm kmax k (2 * l + 2)) =
        ∑ m ∈ range (2 * N), zigzagSigmaInfTerm kmax k (m + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
    have ht := hsumm1.hasSum.tendsto_sum_nat.comp h2N
    simp only [Function.comp_def, ← hpartial] at ht
    exact tendsto_nhds_unique ht (hodd.add heven).hasSum.tendsto_sum_nat
  let θ : ℝ := Real.pi * k / kmax
  let z : ℂ := Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))
  let zinv : ℂ := Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))
  have hz_exp : z = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [z, θ]; congr 1; push_cast; ring
  have hzinv_exp : zinv = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    dsimp [zinv, θ]; congr 1; push_cast; ring
  have hz_norm : ‖z‖ = 1 := by
    rw [hz_exp, Complex.norm_exp_ofReal_mul_I]
  have hzinv_norm : ‖zinv‖ = 1 := by
    rw [hzinv_exp, Complex.norm_exp_ofReal_mul_I]
  have hz_sq : z ^ 2 = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hz_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hzinv_sq : zinv ^ 2 = Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I) := by
    rw [hzinv_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hodd_sum :
      (∑' l : ℕ, zigzagSigmaInfTerm kmax k (2 * l + 1)) =
        ((kmax : ℂ) / (Complex.I * Real.pi * (k : ℂ))) *
          (Complex.log (z + (1 + z ^ 2) ^ ((1 : ℂ) / 2)) -
            Complex.log (1 + (1 + (1 : ℂ) ^ 2) ^ ((1 : ℂ) / 2))) := by
    have hterm_eq : ∀ l : ℕ,
        zigzagSigmaInfTerm kmax k (2 * l + 1) =
          ((kmax : ℂ) / (Complex.I * Real.pi * (k : ℂ))) *
            (zigzagArsinhTermC (l + 1) z - zigzagArsinhTermC (l + 1) 1) := by
      intro l
      have h1 := zigzagSigmaInfTerm_odd_eq hkmax hk0 (show 1 ≤ l + 1 by omega)
      rw [show 2 * l + 1 = 2 * (l + 1) - 1 by omega]
      exact h1
    simp_rw [hterm_eq]
    rw [tsum_mul_left]
    congr 1
    have hs1 : Summable (fun l : ℕ ↦ zigzagArsinhTermC (l + 1) z) :=
      (summable_nat_add_iff 1).mpr (summable_zigzagArsinhTermC hz_norm.le)
    have hs2 : Summable (fun l : ℕ ↦ zigzagArsinhTermC (l + 1) 1) :=
      (summable_nat_add_iff 1).mpr (summable_zigzagArsinhTermC (by simp))
    have hsp1 := (summable_zigzagArsinhTermC hz_norm.le).sum_add_tsum_nat_add 1
    have hsp2 := (summable_zigzagArsinhTermC (by simp : ‖(1 : ℂ)‖ ≤ 1)).sum_add_tsum_nat_add 1
    have hz0_a : ∀ w : ℂ, zigzagArsinhTermC 0 w = 0 := fun w ↦ by simp [zigzagArsinhTermC_def]
    rw [Finset.sum_range_one, hz0_a, zero_add] at hsp1 hsp2
    rw [hs1.tsum_sub hs2, hsp1, hsp2,
      tsum_zigzagArsinhTermC_eq_of_closedBall hz_norm.le,
      tsum_zigzagArsinhTermC_eq_of_closedBall (by simp)]
  have heven_sum :
      (∑' l : ℕ, zigzagSigmaInfTerm kmax k (2 * l + 2)) =
        -((kmax : ℂ) / (Complex.I * Real.pi * (k : ℂ))) *
          (Complex.log ((1 + (1 + zinv ^ 2) ^ ((1 : ℂ) / 2)) / 2) -
            Complex.log ((1 + (1 + (1 : ℂ) ^ 2) ^ ((1 : ℂ) / 2)) / 2)) := by
    have hterm_eq : ∀ l : ℕ,
        zigzagSigmaInfTerm kmax k (2 * l + 2) =
          -((kmax : ℂ) / (Complex.I * Real.pi * (k : ℂ))) *
            (zigzagLogHalfTermC (l + 1) zinv - zigzagLogHalfTermC (l + 1) 1) := by
      intro l
      have h1 := zigzagSigmaInfTerm_even_eq hkmax hk0 (show 1 ≤ l + 1 by omega)
      rw [show 2 * l + 2 = 2 * (l + 1) by omega]
      exact h1
    simp_rw [hterm_eq]
    rw [tsum_mul_left]
    congr 1
    have hs1 : Summable (fun l : ℕ ↦ zigzagLogHalfTermC (l + 1) zinv) :=
      (summable_nat_add_iff 1).mpr (summable_zigzagLogHalfTermC hzinv_norm.le)
    have hs2 : Summable (fun l : ℕ ↦ zigzagLogHalfTermC (l + 1) 1) :=
      (summable_nat_add_iff 1).mpr (summable_zigzagLogHalfTermC (by simp))
    have hsp1 := (summable_zigzagLogHalfTermC hzinv_norm.le).sum_add_tsum_nat_add 1
    have hsp2 := (summable_zigzagLogHalfTermC (by simp : ‖(1 : ℂ)‖ ≤ 1)).sum_add_tsum_nat_add 1
    have hz0_l : ∀ w : ℂ, zigzagLogHalfTermC 0 w = 0 := fun w ↦ by simp [zigzagLogHalfTermC_def]
    rw [Finset.sum_range_one, hz0_l, zero_add] at hsp1 hsp2
    rw [hs1.tsum_sub hs2, hsp1, hsp2,
      tsum_zigzagLogHalfTermC_eq_of_closedBall hzinv_norm.le,
      tsum_zigzagLogHalfTermC_eq_of_closedBall (by simp)]
  rw [htsum_odd_even, hodd.tsum_add heven, hodd_sum, heven_sum]
  simp only [zigzagSigmaInf_def, hk0, ↓reduceIte]
  have hu_one_re : 0 < (1 + (1 : ℂ) ^ 2).re := by norm_num
  have hlog_one_re : 0 < ((1 : ℂ) + (1 + (1 : ℂ) ^ 2) ^ ((1 : ℂ) / 2)).re := by
    rw [Complex.add_re, Complex.one_re]
    exact add_pos zero_lt_one (cpow_half_re_pos_of_re_pos hu_one_re)
  have hlog_half_one :
      Complex.log ((1 + (1 + (1 : ℂ) ^ 2) ^ ((1 : ℂ) / 2)) / 2) =
        Complex.log (1 + (1 + (1 : ℂ) ^ 2) ^ ((1 : ℂ) / 2)) - Complex.log 2 :=
    complex_log_div_of_re_pos hlog_one_re (by norm_num)
  have hlogs :
      Complex.log ((1 + (1 + zinv ^ 2) ^ ((1 : ℂ) / 2)) / 2) =
          Complex.log (1 + (1 + zinv ^ 2) ^ ((1 : ℂ) / 2)) - Complex.log 2 ∧
        Complex.log ((z + (1 + z ^ 2) ^ ((1 : ℂ) / 2)) / (1 + (1 + zinv ^ 2) ^ ((1 : ℂ) / 2))) =
          Complex.log (z + (1 + z ^ 2) ^ ((1 : ℂ) / 2)) -
            Complex.log (1 + (1 + zinv ^ 2) ^ ((1 : ℂ) / 2)) := by
    by_cases hcos : Real.cos θ = 0
    · have hcos2 : Real.cos (2 * θ) = -1 := by rw [Real.cos_two_mul, hcos]; norm_num
      have hsin2 : Real.sin (2 * θ) = 0 := by rw [Real.sin_two_mul, hcos]; ring
      have hz2_zero : 1 + z ^ 2 = 0 := by
        rw [hz_sq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos2, hsin2]
        norm_num
      have hzinv2_zero : 1 + zinv ^ 2 = 0 := by
        rw [hzinv_sq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg, hcos2, hsin2]
        norm_num
      rw [hz2_zero, hzinv2_zero, Complex.zero_cpow (by norm_num), add_zero]
      exact ⟨complex_log_div_of_re_pos zero_lt_one (by norm_num), by simp⟩
    · have hcos_sq_pos : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hcos
      have hu_z_re_eq : (1 + z ^ 2).re = 2 * Real.cos θ ^ 2 := by
        rw [hz_sq, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul]
        ring
      have hu_z_re : 0 < (1 + z ^ 2).re := by linarith [hu_z_re_eq, hcos_sq_pos]
      have hu_zinv_re : 0 < (1 + zinv ^ 2).re := by
        rw [hzinv_sq, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
          Real.cos_two_mul]
        linarith [hcos_sq_pos]
      set s : ℂ := (1 + z ^ 2) ^ ((1 : ℂ) / 2)
      have hs_re_pos : 0 < s.re := cpow_half_re_pos_of_re_pos hu_z_re
      have hs_sq : s ^ 2 = 1 + z ^ 2 := by
        dsimp [s]; rw [← Complex.cpow_nat_mul]; norm_num
      have hs_re_sq : s.re ^ 2 - s.im ^ 2 = 2 * Real.cos θ ^ 2 := by
        have hre := congrArg Complex.re hs_sq
        rw [sq, Complex.mul_re, hu_z_re_eq] at hre
        linarith
      have hz_re_eq : z.re = Real.cos θ := by rw [hz_exp, Complex.exp_ofReal_mul_I_re]
      have hlog_z_re : 0 < (z + s).re := by
        rw [Complex.add_re, hz_re_eq]
        nlinarith [sq_nonneg s.im]
      have hlog_zinv_re : 0 < (1 + (1 + zinv ^ 2) ^ ((1 : ℂ) / 2)).re := by
        rw [Complex.add_re, Complex.one_re]
        exact add_pos zero_lt_one (cpow_half_re_pos_of_re_pos hu_zinv_re)
      exact ⟨complex_log_div_of_re_pos hlog_zinv_re (by norm_num),
        complex_log_div_of_re_pos hlog_z_re hlog_zinv_re⟩
  rw [hlogs.1, hlog_half_one, hlogs.2]
  ring

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma factorial_add_two_mul_div (N m : ℕ) :
    (Nat.factorial (N + 2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial N : ℝ)) =
      ∏ r ∈ range m,
        (((N : ℝ) + 2 * (r : ℝ) + 1) / 2) * (((N : ℝ) + 2 * (r : ℝ) + 2) / 2) := by
  induction m with
  | zero => simp [Nat.factorial_ne_zero]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hfac2 : (Nat.factorial (N + 2 * (m + 1)) : ℝ) =
        ((N : ℝ) + 2 * (m : ℝ) + 2) * ((N : ℝ) + 2 * (m : ℝ) + 1) *
          (Nat.factorial (N + 2 * m) : ℝ) := by
      rw [show N + 2 * (m + 1) = (N + 2 * m + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hpow4 : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := pow_succ' 4 m
    have hp : (4 : ℝ) ^ m * (Nat.factorial N : ℝ) ≠ 0 := by positivity
    rw [hfac2, hpow4]
    field_simp [hp]
    ring

private lemma abs_zigzagCoeff_le_abs_zigzagCoeffInf (N j : ℕ) :
    |(zigzagCoeff N j : ℝ)| ≤ |zigzagCoeffInf j| := by
  by_cases hj0 : j = 0
  · subst hj0; simp [zigzagCoeff_def, zigzagCoeffInf_def]
  by_cases hjN : N < j
  · simp [zigzagCoeff_def, show ¬ (1 ≤ j ∧ j ≤ N) by omega]
  have hj1 : 1 ≤ j := by omega
  by_cases hj1_eq : j = 1
  · subst hj1_eq
    have hinf : zigzagCoeffInf 1 = 1 := by simp [zigzagCoeffInf_def]
    rw [hinf, abs_one, zigzagCoeff_eq_closedForm]
    simp only [zigzagCoeffClosedForm_def, one_ne_zero, false_or, hjN, ↓reduceIte,
      Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_intCast,
      Nat.factorial_succ]
    push_cast
    have hfacN : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfacN, hN1]
    have hlo : (0 : ℤ) ≤ 2 * floorDiv2 ((N : ℤ) + 1) := by rw [floorDiv2_def]; omega
    have hhi : 2 * floorDiv2 ((N : ℤ) + 1) ≤ (N : ℤ) + 1 := by rw [floorDiv2_def]; omega
    have hlor : (0 : ℝ) ≤ 2 * (floorDiv2 ((N : ℤ) + 1) : ℝ) := by exact_mod_cast hlo
    have hhir : 2 * (floorDiv2 ((N : ℤ) + 1) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hhi
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  rcases Nat.even_or_odd j with ⟨l, hl⟩ | ⟨l, rfl⟩
  · rw [← two_mul] at hl
    subst hl
    have hl1 : 1 ≤ l := by omega
    by_cases hl1_eq : l = 1
    · subst hl1_eq
      have hN2 : ¬ N < 2 := by omega
      rw [zigzagCoeff_eq_closedForm]
      simp only [zigzagCoeffClosedForm_def, mul_one, hN2, ↓reduceIte, zigzagCoeffInf_def]
      norm_num
      have hf0 : (0 : ℤ) ≤ floorDiv2 (N : ℤ) := by rw [floorDiv2_def]; omega
      have hc0 : (0 : ℤ) ≤ ceilDiv2 ((N : ℤ) + 1) := by rw [ceilDiv2_def]; omega
      have hf_le : 2 * floorDiv2 (N : ℤ) ≤ (N : ℤ) := by rw [floorDiv2_def]; omega
      have hc_le : 2 * ceilDiv2 ((N : ℤ) + 1) ≤ (N : ℤ) + 2 := by rw [ceilDiv2_def]; omega
      have hfac2 : (Nat.factorial (N + 2) : ℝ) =
          ((N : ℝ) + 2) * ((N : ℝ) + 1) * (Nat.factorial N : ℝ) := by
        rw [show N + 2 = (N + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hfr : (0 : ℝ) ≤ (floorDiv2 (N : ℤ) : ℝ) := by exact_mod_cast hf0
      have hcr : (0 : ℝ) ≤ (ceilDiv2 ((N : ℤ) + 1) : ℝ) := by exact_mod_cast hc0
      rw [hfac2, abs_of_nonneg (by positivity), abs_of_nonneg hfr, abs_of_nonneg hcr,
        div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hfr_le : 2 * (floorDiv2 (N : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hf_le
      have hcr_le : 2 * (ceilDiv2 ((N : ℤ) + 1) : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast hc_le
      have hfacN_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := by positivity
      have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hprod_le :
          (2 * (floorDiv2 (N : ℤ) : ℝ)) * (2 * (ceilDiv2 ((N : ℤ) + 1) : ℝ)) ≤
            (N : ℝ) * ((N : ℝ) + 2) :=
        mul_le_mul hfr_le hcr_le (by positivity) hN_nonneg
      nlinarith
    · have hj2 : 2 * l ≠ 2 := by omega
      rw [zigzagCoeff_eq_closedForm]
      simp only [zigzagCoeffClosedForm_def, hj0, false_or, hjN, hj1_eq, hj2,
        Nat.not_odd_iff_even.mpr ⟨l, two_mul l⟩, ↓reduceIte, zigzagCoeffInf_def]
      have hdiv : 2 * l / 2 = l := by omega
      have hmod : (2 * l) % 2 = 0 := by omega
      rw [hdiv, hmod, add_zero]
      push_cast
      simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      norm_num
      have hprod_bound :
          |∏ r ∈ range l,
            ((floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) : ℝ) *
              (ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) : ℝ))| ≤
            (Nat.factorial (N + 2 * l) : ℝ) / ((4 : ℝ) ^ l * (Nat.factorial N : ℝ)) := by
        have hnonneg : ∀ r ∈ range l,
            0 ≤ (floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) : ℝ) *
              (ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) : ℝ) := by
          intro r hr
          have hr_lt : r < l := mem_range.mp hr
          have hf : (0 : ℤ) ≤ floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) := by rw [floorDiv2_def]; omega
          have hc : (0 : ℤ) ≤ ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) := by rw [ceilDiv2_def]; omega
          exact mul_nonneg (by exact_mod_cast hf) (by exact_mod_cast hc)
        rw [abs_of_nonneg (Finset.prod_nonneg hnonneg), factorial_add_two_mul_div N l]
        refine finset_prod_le_prod_of_nonneg (range l) _ _ hnonneg fun r hr ↦ ?_
        have hr_lt : r < l := mem_range.mp hr
        have hf0 : (0 : ℤ) ≤ floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) := by rw [floorDiv2_def]; omega
        have hc0 : (0 : ℤ) ≤ ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) := by rw [ceilDiv2_def]; omega
        have hf_le : 2 * floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) ≤ (N : ℤ) + 2 * (r : ℤ) + 1 := by
          rw [floorDiv2_def]; omega
        have hc_le : 2 * ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) ≤ (N : ℤ) + 2 * (r : ℤ) + 2 := by
          rw [ceilDiv2_def]; omega
        have hf_r :
            (floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) : ℝ) ≤ ((N : ℝ) + 2 * (r : ℝ) + 1) / 2 := by
          have : 2 * (floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) : ℝ) ≤ (N : ℝ) + 2 * (r : ℝ) + 1 := by
            exact_mod_cast hf_le
          linarith
        have hc_r :
            (ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) : ℝ) ≤ ((N : ℝ) + 2 * (r : ℝ) + 2) / 2 := by
          have : 2 * (ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) : ℝ) ≤ (N : ℝ) + 2 * (r : ℝ) + 2 := by
            exact_mod_cast hc_le
          linarith
        exact mul_le_mul hf_r hc_r (by exact_mod_cast hc0) (by positivity)
      have hnum_le :
          ((Nat.factorial (2 * l) : ℝ) * (Nat.factorial N : ℝ) /
            (((Nat.factorial l : ℝ) ^ 2) * (Nat.factorial (N + 2 * l) : ℝ))) *
            |∏ r ∈ range l,
              ((floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) : ℝ) *
                (ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) : ℝ))| ≤
          ((Nat.factorial (2 * l) : ℝ) * (Nat.factorial N : ℝ) /
            (((Nat.factorial l : ℝ) ^ 2) * (Nat.factorial (N + 2 * l) : ℝ))) *
            ((Nat.factorial (N + 2 * l) : ℝ) / ((4 : ℝ) ^ l * (Nat.factorial N : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod_bound (by positivity)
      refine hnum_le.trans_eq ?_
      have hp1 : ((Nat.factorial l : ℝ) ^ 2) ≠ 0 := by positivity
      have hp2 : (Nat.factorial (N + 2 * l) : ℝ) ≠ 0 := by positivity
      have hp3 : (Nat.factorial N : ℝ) ≠ 0 := by positivity
      have hp4 : (4 : ℝ) ^ l ≠ 0 := by positivity
      field_simp [hp1, hp2, hp3, hp4]
  · have hl1 : 1 ≤ l := by omega
    have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl1
    rw [zigzagCoeff_eq_closedForm]
    simp only [zigzagCoeffClosedForm_def, hj0, false_or, hjN, hj1_eq,
      show ¬ 2 * l + 1 = 2 by omega, show Odd (2 * l + 1) from ⟨l, rfl⟩, ↓reduceIte,
      zigzagCoeffInf_def]
    have hdiv1 : (2 * l + 1 - 1) / 2 = l := by omega
    have hdiv2 : (2 * l + 1) / 2 = l := by omega
    have hmod : (2 * l + 1) % 2 = 1 := by omega
    have hsub2 : 2 * l + 1 - 2 = 2 * l - 1 := by omega
    rw [hdiv1, hdiv2, hmod, hsub2]
    push_cast
    simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    norm_num
    have hfac2l : (Nat.factorial (2 * l) : ℝ) =
        (2 * (l : ℝ)) * (Nat.factorial (2 * l - 1) : ℝ) := by
      have : 2 * l = (2 * l - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2 * l)]
      push_cast; ring
    have hfacl : (Nat.factorial l : ℝ) = (l : ℝ) * (Nat.factorial (l - 1) : ℝ) := by
      have : l = (l - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ l)]
      push_cast; ring
    have hpow4 : (4 : ℝ) ^ l = 4 * (4 : ℝ) ^ (l - 1) := by
      have : l = (l - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hpref_bound :
        |2 * (N : ℝ) + (2 * (l : ℝ) + 1) - 2 - ((2 * (l : ℝ) + 1) + 2) * (-1 : ℝ) ^ N| ≤
          2 * ((N : ℝ) + (2 * (l : ℝ) + 1)) := by
      rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h1 : (-1 : ℝ) ^ (m + m) = 1 := by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        rw [h1, mul_one, abs_le]
        push_cast
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
      · have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
          rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
        rw [h2, abs_le]
        push_cast
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    have hf0_bound : |(floorDiv2 (N : ℤ) : ℝ)| ≤ ((N : ℝ) + 1) / 2 := by
      have hf0 : (0 : ℤ) ≤ floorDiv2 (N : ℤ) := by rw [floorDiv2_def]; omega
      have hf_le : 2 * floorDiv2 (N : ℤ) ≤ (N : ℤ) + 1 := by rw [floorDiv2_def]; omega
      rw [abs_of_nonneg (by exact_mod_cast hf0)]
      have : 2 * (floorDiv2 (N : ℤ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hf_le
      linarith
    have hc0_bound : |(ceilDiv2 ((N : ℤ) + 1) : ℝ)| ≤ ((N : ℝ) + 2) / 2 := by
      have hc0 : (0 : ℤ) ≤ ceilDiv2 ((N : ℤ) + 1) := by rw [ceilDiv2_def]; omega
      have hc_le : 2 * ceilDiv2 ((N : ℤ) + 1) ≤ (N : ℤ) + 2 := by rw [ceilDiv2_def]; omega
      rw [abs_of_nonneg (by exact_mod_cast hc0)]
      have : 2 * (ceilDiv2 ((N : ℤ) + 1) : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast hc_le
      linarith
    have hprod_bound :
        |∏ m ∈ Icc 1 (l - 1),
          ((floorDiv2 ((N : ℤ) - 2 * (m : ℤ) - 1) : ℝ) *
            (ceilDiv2 ((N : ℤ) + 2 * (m : ℤ) + 1) : ℝ))| ≤
          (Nat.factorial (N + (2 * l + 1)) : ℝ) /
            ((4 : ℝ) ^ (l - 1) * (Nat.factorial N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) *
              ((N : ℝ) + (2 * (l : ℝ) + 1))) := by
      have hnonneg : ∀ m ∈ Icc 1 (l - 1),
          0 ≤ (floorDiv2 ((N : ℤ) - 2 * (m : ℤ) - 1) : ℝ) *
            (ceilDiv2 ((N : ℤ) + 2 * (m : ℤ) + 1) : ℝ) := by
        intro m hm
        obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
        have hf : (0 : ℤ) ≤ floorDiv2 ((N : ℤ) - 2 * (m : ℤ) - 1) := by rw [floorDiv2_def]; omega
        have hc : (0 : ℤ) ≤ ceilDiv2 ((N : ℤ) + 2 * (m : ℤ) + 1) := by rw [ceilDiv2_def]; omega
        exact mul_nonneg (by exact_mod_cast hf) (by exact_mod_cast hc)
      rw [abs_of_nonneg (Finset.prod_nonneg hnonneg)]
      have hfac_prod :
          (Nat.factorial (N + (2 * l + 1)) : ℝ) /
            ((4 : ℝ) ^ (l - 1) * (Nat.factorial N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) *
              ((N : ℝ) + (2 * (l : ℝ) + 1))) =
          ∏ m ∈ Icc 1 (l - 1),
            (((N : ℝ) + 2 * (m : ℝ) + 1) / 2) * (((N : ℝ) + 2 * (m : ℝ) + 2) / 2) := by
        have hrew : N + (2 * l + 1) = (N + 2) + 2 * (l - 1) + 1 := by omega
        rw [hrew, Nat.factorial_succ]
        push_cast
        have hN2 : (Nat.factorial (N + 2) : ℝ) =
            (Nat.factorial N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) := by
          rw [show N + 2 = (N + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hlast : (N : ℝ) + 2 + 2 * ((l - 1 : ℕ) : ℝ) + 1 =
            (N : ℝ) + (2 * (l : ℝ) + 1) := by
          have hnat : (N + 2) + 2 * (l - 1) + 1 = N + (2 * l + 1) := by omega
          have hcast : (((N + 2) + 2 * (l - 1) + 1 : ℕ) : ℝ) = ((N + (2 * l + 1) : ℕ) : ℝ) :=
            congrArg Nat.cast hnat
          push_cast at hcast
          linarith
        have hbij :
            (∏ r ∈ range (l - 1),
              ((((N + 2 : ℕ) : ℝ) + 2 * (r : ℝ) + 1) / 2) *
                ((((N + 2 : ℕ) : ℝ) + 2 * (r : ℝ) + 2) / 2)) =
            ∏ m ∈ Icc 1 (l - 1),
              (((N : ℝ) + 2 * (m : ℝ) + 1) / 2) * (((N : ℝ) + 2 * (m : ℝ) + 2) / 2) := by
          refine Finset.prod_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
          · intro r hr; simp only [mem_range] at hr; exact mem_Icc.mpr ⟨by omega, by omega⟩
          · intro a _ b _ hEq; omega
          · intro m hm; simp only [mem_Icc] at hm; exact ⟨m - 1, mem_range.mpr (by omega), by omega⟩
          · intro r _; push_cast; ring
        rw [← hbij, ← factorial_add_two_mul_div (N + 2) (l - 1), hN2, hlast]
        have hp1 : (4 : ℝ) ^ (l - 1) ≠ 0 := by positivity
        have hp2 : (Nat.factorial N : ℝ) ≠ 0 := by positivity
        have hp3 : ((N : ℝ) + 1) ≠ 0 := by positivity
        have hp4 : ((N : ℝ) + 2) ≠ 0 := by positivity
        have hp5 : ((N : ℝ) + (2 * (l : ℝ) + 1)) ≠ 0 := by positivity
        field_simp [hp1, hp2, hp3, hp4, hp5]
      rw [hfac_prod]
      refine finset_prod_le_prod_of_nonneg (Icc 1 (l - 1)) _ _ hnonneg fun m hm ↦ ?_
      obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
      have hf : (0 : ℤ) ≤ floorDiv2 ((N : ℤ) - 2 * (m : ℤ) - 1) := by rw [floorDiv2_def]; omega
      have hc : (0 : ℤ) ≤ ceilDiv2 ((N : ℤ) + 2 * (m : ℤ) + 1) := by rw [ceilDiv2_def]; omega
      have hf_le : 2 * floorDiv2 ((N : ℤ) - 2 * (m : ℤ) - 1) ≤ (N : ℤ) + 2 * (m : ℤ) + 1 := by
        rw [floorDiv2_def]; omega
      have hc_le : 2 * ceilDiv2 ((N : ℤ) + 2 * (m : ℤ) + 1) ≤ (N : ℤ) + 2 * (m : ℤ) + 2 := by
        rw [ceilDiv2_def]; omega
      exact mul_le_mul
        (by
          have : 2 * (floorDiv2 ((N : ℤ) - 2 * (m : ℤ) - 1) : ℝ) ≤ (N : ℝ) + 2 * (m : ℝ) + 1 := by
            exact_mod_cast hf_le
          linarith)
        (by
          have : 2 * (ceilDiv2 ((N : ℤ) + 2 * (m : ℤ) + 1) : ℝ) ≤ (N : ℝ) + 2 * (m : ℝ) + 2 := by
            exact_mod_cast hc_le
          linarith)
        (by exact_mod_cast hc) (by positivity)
    calc
      (|2 * (N : ℝ) + (2 * (l : ℝ) + 1) - 2 - ((2 * (l : ℝ) + 1) + 2) * (-1 : ℝ) ^ N| /
          ((Nat.factorial l : ℝ) * (Nat.factorial (N + (2 * l + 1)) : ℝ))) *
        ((Nat.factorial (2 * l - 1) : ℝ) * (Nat.factorial N : ℝ) /
          (Nat.factorial (l - 1) : ℝ)) *
        |(floorDiv2 (N : ℤ) : ℝ)| * |(ceilDiv2 ((N : ℤ) + 1) : ℝ)| *
        |∏ m ∈ Icc 1 (l - 1),
          ((floorDiv2 ((N : ℤ) - 2 * (m : ℤ) - 1) : ℝ) *
            (ceilDiv2 ((N : ℤ) + 2 * (m : ℤ) + 1) : ℝ))| ≤
      (2 * ((N : ℝ) + (2 * (l : ℝ) + 1)) /
          ((Nat.factorial l : ℝ) * (Nat.factorial (N + (2 * l + 1)) : ℝ))) *
        ((Nat.factorial (2 * l - 1) : ℝ) * (Nat.factorial N : ℝ) /
          (Nat.factorial (l - 1) : ℝ)) *
        (((N : ℝ) + 1) / 2) * (((N : ℝ) + 2) / 2) *
        ((Nat.factorial (N + (2 * l + 1)) : ℝ) /
          ((4 : ℝ) ^ (l - 1) * (Nat.factorial N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) *
            ((N : ℝ) + (2 * (l : ℝ) + 1)))) := by
        gcongr
      _ = (Nat.factorial (2 * l - 1) : ℝ) /
          (2 * (4 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) * (Nat.factorial (l - 1) : ℝ)) := by
        have hp1 : (Nat.factorial l : ℝ) ≠ 0 := by positivity
        have hp2 : (Nat.factorial (N + (2 * l + 1)) : ℝ) ≠ 0 := by positivity
        have hp3 : (Nat.factorial (l - 1) : ℝ) ≠ 0 := by positivity
        have hp4 : (4 : ℝ) ^ (l - 1) ≠ 0 := by positivity
        have hp5 : (Nat.factorial N : ℝ) ≠ 0 := by positivity
        have hp6 : ((N : ℝ) + 1) ≠ 0 := by positivity
        have hp7 : ((N : ℝ) + 2) ≠ 0 := by positivity
        have hp8 : ((N : ℝ) + (2 * (l : ℝ) + 1)) ≠ 0 := by positivity
        field_simp [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
      _ ≤ (Nat.factorial (2 * l) : ℝ) / ((4 : ℝ) ^ l * ((Nat.factorial l : ℝ) ^ 2)) := by
        rw [hfac2l, hfacl, hpow4]
        have hp1 : (Nat.factorial (l - 1) : ℝ) ≠ 0 := by positivity
        have hp2 : (l : ℝ) ≠ 0 := by positivity
        have hp3 : (4 : ℝ) ^ (l - 1) ≠ 0 := by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos (2 * l - 1)),
          Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos (l - 1)),
          pow_pos (by norm_num : (0 : ℝ) < 4) (l - 1)]

private lemma tendsto_sum_Icc_zero {M : ℕ} {f : ℕ → ℕ → ℂ}
    (hf : ∀ j ∈ Icc 1 M, Tendsto (fun N ↦ f N j) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ j ∈ Icc 1 M, f N j) atTop (𝓝 0) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    simp_rw [hsplit, Finset.sum_insert (by simp : M + 1 ∉ Icc 1 M)]
    simpa using (hf (M + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)).add
      (ih fun j hj ↦ by
        have hj' := mem_Icc.mp hj
        exact hf j (mem_Icc.mpr ⟨hj'.1, by omega⟩))

/-- Convergence of the finite-order forward-first zigzag $\sigma$-factor to its closed-form
infinite-order limit as `N → ∞` for `k_{\max} ≠ 0` and all wavenumbers `k : ℝ`:
`\lim_{N \to \infty} \sigma_Z(k, N) = \sigma_Z(k, \infty)`. -/
theorem tendsto_zigzagSigma {kmax : ℝ} (hkmax : kmax ≠ 0) (k : ℝ) :
    Tendsto (fun N : ℕ ↦ zigzagSigma 1 kmax k N) atTop (𝓝 (zigzagSigmaInf kmax k)) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [zigzagSigmaInf_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (zigzagSigma_zero 1 kmax hN).symm
  let term (N j : ℕ) : ℂ :=
    ((zigzagCoeff N j : ℝ) : ℂ) *
      ((Real.sinc ((j : ℝ) * Real.pi * k / kmax) : ℂ) -
        ((-1 : ℂ) ^ j) * Complex.I *
          (((1 - Real.cos ((j : ℝ) * Real.pi * k / kmax)) /
            ((j : ℝ) * Real.pi * k / kmax) : ℝ) : ℂ))
  let diffTerm (N j : ℕ) : ℂ :=
    (((zigzagCoeff N j : ℝ) - zigzagCoeffInf j : ℝ) : ℂ) *
      ((Real.sinc ((j : ℝ) * Real.pi * k / kmax) : ℂ) -
        ((-1 : ℂ) ^ j) * Complex.I *
          (((1 - Real.cos ((j : ℝ) * Real.pi * k / kmax)) /
            ((j : ℝ) * Real.pi * k / kmax) : ℝ) : ℂ))
  have hsum := hasSum_zigzagSigmaInf hkmax hk0
  have hsumm := hsum.summable
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_ev : ∀ᶠ M : ℕ in atTop,
      ‖(∑' j : ℕ, zigzagSigmaInfTerm kmax k j) -
        ∑ j ∈ range (M + 1), zigzagSigmaInfTerm kmax k j‖ < ε / 3 := by
    have ht := Metric.tendsto_atTop.mp hsum.tendsto_sum_nat (ε / 3) (by linarith)
    obtain ⟨M₀, hM₀⟩ := ht
    refine Filter.eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩
    have h1 := hM₀ (M + 1) (by omega)
    rw [dist_eq_norm, norm_sub_rev, ← hsum.tsum_eq] at h1
    exact h1
  have htail_norm_summ : Summable (fun j : ℕ ↦ ‖zigzagSigmaInfTerm kmax k j‖) := hsumm.norm
  have htail_bound_ev : ∀ᶠ M : ℕ in atTop,
      2 * (∑' j : ℕ, ‖zigzagSigmaInfTerm kmax k (j + (M + 1))‖) < ε / 3 := by
    have ht := Metric.tendsto_atTop.mp htail_norm_summ.hasSum.tendsto_sum_nat (ε / 6) (by linarith)
    obtain ⟨M₀, hM₀⟩ := ht
    refine Filter.eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩
    have h1 := hM₀ (M + 1) (by omega)
    have hsp := htail_norm_summ.sum_add_tsum_nat_add (M + 1)
    have heq_tail :
        (∑' j : ℕ, ‖zigzagSigmaInfTerm kmax k (j + (M + 1))‖) =
          (∑' j : ℕ, ‖zigzagSigmaInfTerm kmax k j‖) -
            ∑ j ∈ range (M + 1), ‖zigzagSigmaInfTerm kmax k j‖ := by linarith
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (heq_tail ▸ tsum_nonneg fun _ ↦ norm_nonneg _), ← heq_tail] at h1
    linarith
  obtain ⟨M, hM1, hM2⟩ := (htail_ev.and htail_bound_ev).exists
  have hhead_tendsto :
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Icc 1 M, diffTerm N j) atTop (𝓝 0) := by
    refine tendsto_sum_Icc_zero fun j _ ↦ ?_
    have hsub : Tendsto (fun N : ℕ ↦ (zigzagCoeff N j : ℝ) - zigzagCoeffInf j)
        atTop (𝓝 (zigzagCoeffInf j - zigzagCoeffInf j)) :=
      (tendsto_zigzagCoeff j).sub tendsto_const_nhds
    rw [sub_self] at hsub
    have hc : Tendsto (fun N : ℕ ↦ (((zigzagCoeff N j : ℝ) - zigzagCoeffInf j : ℝ) : ℂ))
        atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp hsub
    rw [Complex.ofReal_zero] at hc
    simpa [diffTerm] using hc.mul tendsto_const_nhds
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hhead_tendsto (ε / 3) (by linarith)
  refine ⟨max N₀ M, fun N hN ↦ ?_⟩
  have hN_ge_N₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_M : M ≤ N := le_trans (le_max_right _ _) hN
  rw [dist_eq_norm, ← hsum.tsum_eq]
  have hsigma_eq : zigzagSigma 1 kmax k N = ∑ j ∈ Icc 1 N, term N j := by
    rw [zigzagSigma_def]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ratCast, term]
  have hrange_split :
      ∑ j ∈ range (M + 1), zigzagSigmaInfTerm kmax k j =
        ∑ j ∈ Icc 1 M, zigzagSigmaInfTerm kmax k j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M + 1)]
    simp only [zigzagSigmaInfTerm_def, ↓reduceIte, zero_add]
    rfl
  have hIcc_split : Icc 1 N = Icc 1 M ∪ Icc (M + 1) N := by
    ext j
    simp only [mem_Icc, mem_union]
    omega
  have hIcc_disj : Disjoint (Icc 1 M) (Icc (M + 1) N) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [mem_Icc] at hj1 hj2
    omega
  have hhead_sub :
      (∑ j ∈ Icc 1 M, term N j) - (∑ j ∈ Icc 1 M, zigzagSigmaInfTerm kmax k j) =
        ∑ j ∈ Icc 1 M, diffTerm N j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    simp only [term, diffTerm, zigzagSigmaInfTerm_def, show j ≠ 0 by omega, ↓reduceIte,
      Complex.ofReal_sub]
    ring
  have hdiff_split :
      zigzagSigma 1 kmax k N - ∑' j : ℕ, zigzagSigmaInfTerm kmax k j =
        (∑ j ∈ Icc 1 M, diffTerm N j) +
        (∑ j ∈ Icc (M + 1) N, term N j) +
        ((∑ j ∈ range (M + 1), zigzagSigmaInfTerm kmax k j) -
          ∑' j : ℕ, zigzagSigmaInfTerm kmax k j) := by
    rw [hsigma_eq, hIcc_split, Finset.sum_union hIcc_disj, hrange_split, ← hhead_sub]
    abel
  have hA_bound : ‖∑ j ∈ Icc 1 M, diffTerm N j‖ < ε / 3 := by
    simpa [dist_zero_right] using hN₀ N hN_ge_N₀
  have htail_shift_summ :
      Summable (fun r : ℕ ↦ ‖zigzagSigmaInfTerm kmax k (r + (M + 1))‖) :=
    (summable_nat_add_iff (M + 1)).mpr htail_norm_summ
  have hB_bound : ‖∑ j ∈ Icc (M + 1) N, term N j‖ < ε / 6 := by
    have hsum_le :
        ‖∑ j ∈ Icc (M + 1) N, term N j‖ ≤
          ∑ j ∈ Icc (M + 1) N, ‖zigzagSigmaInfTerm kmax k j‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hj_mem := mem_Icc.mp hj
      have hj1 : 1 ≤ j := by omega
      simp only [term, zigzagSigmaInfTerm_def, show j ≠ 0 by omega, ↓reduceIte, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_zigzagCoeff_le_abs_zigzagCoeffInf N j) (norm_nonneg _)
    have hreindex :
        ∑ j ∈ Icc (M + 1) N, ‖zigzagSigmaInfTerm kmax k j‖ =
          ∑ r ∈ range (N - M), ‖zigzagSigmaInfTerm kmax k (r + (M + 1))‖ := by
      refine Finset.sum_bij (fun j _ ↦ j - (M + 1)) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Icc] at hj; exact mem_range.mpr (by omega)
      · intro a ha b hb hEq; simp only [mem_Icc] at ha hb; omega
      · intro r hr; simp only [mem_range] at hr
        exact ⟨r + (M + 1), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        simp only [mem_Icc] at hj
        have hsub_add : j - (M + 1) + (M + 1) = j := by omega
        rw [hsub_add]
    have htsum_le :
        ∑ r ∈ range (N - M), ‖zigzagSigmaInfTerm kmax k (r + (M + 1))‖ ≤
          ∑' r : ℕ, ‖zigzagSigmaInfTerm kmax k (r + (M + 1))‖ :=
      htail_shift_summ.sum_le_tsum (range (N - M)) (fun _ _ ↦ norm_nonneg _)
    linarith
  have hC_bound :
      ‖(∑ j ∈ range (M + 1), zigzagSigmaInfTerm kmax k j) -
        ∑' j : ℕ, zigzagSigmaInfTerm kmax k j‖ < ε / 3 := by
    rw [norm_sub_rev]
    exact hM1
  rw [hdiff_split]
  calc
    ‖(∑ j ∈ Icc 1 M, diffTerm N j) +
      (∑ j ∈ Icc (M + 1) N, term N j) +
      ((∑ j ∈ range (M + 1), zigzagSigmaInfTerm kmax k j) -
        ∑' j : ℕ, zigzagSigmaInfTerm kmax k j)‖ ≤
      ‖(∑ j ∈ Icc 1 M, diffTerm N j) +
        (∑ j ∈ Icc (M + 1) N, term N j)‖ +
      ‖(∑ j ∈ range (M + 1), zigzagSigmaInfTerm kmax k j) -
        ∑' j : ℕ, zigzagSigmaInfTerm kmax k j‖ := norm_add_le _ _
    _ ≤
      ‖∑ j ∈ Icc 1 M, diffTerm N j‖ +
      ‖∑ j ∈ Icc (M + 1) N, term N j‖ +
      ‖(∑ j ∈ range (M + 1), zigzagSigmaInfTerm kmax k j) -
        ∑' j : ℕ, zigzagSigmaInfTerm kmax k j‖ := by
      gcongr
      exact norm_add_le _ _
    _ < ε / 3 + ε / 6 + ε / 3 := by linarith
    _ < ε := by linarith

end Papers.arxiv_2505_17969
