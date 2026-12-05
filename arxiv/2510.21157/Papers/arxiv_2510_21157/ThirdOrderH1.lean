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

public import Papers.arxiv_2510_21157.ThirdOrderH0
import PaperLib.Analysis.QCalculus.QGauss
import TauCeti.Analysis.Complex.Sqrt

/-!
# Section 4.2: $h_1$ $S$-Transform, Appell–Lerch Form of $h_1$, and New $f$ Identity

Formalization of Section 4.2 (`subsec:idfq`) and the second $S$-transformation (`eq:Stransh1`)
of Frank Garvan and Avi Mukhopadhyay, *Transformation of third order mock theta functions and new
$q$-series identities* (`arXiv:2510.21157`):

- Modular $S$-transformation $(1 / \sqrt{-i\tau})\, h_1(-1/\tau) = h_0(\tau)$, deduced directly
  from `h0_neg_one_div`.
- Appell–Lerch and completed-$\widetilde{\mu}$ representations of $f_1(\tau)$ and $h_1(\tau)$.
- The new identity for $f(q^3)$ in Appell–Lerch $\mu$ and Dedekind $\eta$-quotient forms, together
  with a counterexample at $\tau = i$ disproving the printed sign and denominator $1 + q^{2n}$ in
  the introduction.

## Main declarations

* `Papers.arxiv_2510_21157.h1_neg_one_div`: modular $S$-transformation of $h_1$.
* `Papers.arxiv_2510_21157.F1_eq_eta_sub_mu`,
  `Papers.arxiv_2510_21157.h1_eq_eta_sub_completedMu`: Appell–Lerch and
  completed-$\widetilde{\mu}$ representations of $f_1$ and $h_1$.
* `Papers.arxiv_2510_21157.new_f_identity_mu`,
  `Papers.arxiv_2510_21157.new_f_identity_eta`,
  `Papers.arxiv_2510_21157.new_f_identity_unrepaired_false`: new $f$ identity and counterexample
  to its printed form in the introduction.

## Source correspondence

Corresponds to Section 1 (`eq:NEWF`), Section 4 (`eq:Stransh1`), and Section 4.2 (`subsec:idfq`)
of `MockThetaWWatson.tex` (`arXiv:2510.21157`).

## Formalization Notes

- In Section 4.2, the displayed equation for $h_1(\tau)$ duplicates the holomorphic $\mu$-term
  alongside $\widetilde{\mu}$; the repaired identity is `h1_eq_eta_sub_completedMu`.
- The introduction's $\eta$-quotient form of the $f$ identity prints $-4/3$ and denominator
  $1 + q^{2n}$ instead of $+4/3$ and $1 + q^n$; disproved at $\tau = i$ in
  `new_f_identity_unrepaired_false` and proved in repaired form in `new_f_identity_eta`.
-/

public section

open Complex Filter Topology
open scoped Real ModularForm

namespace Papers.arxiv_2510_21157

/-! ### 1. Private Algebraic Helpers -/

private lemma norm_pow_lt_one_pos {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma exp_neg_pi_I_div_two : Complex.exp (-π * I / 2) = -I := by
  rw [show -π * I / 2 = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]; simp

private lemma sqrt_three_ne_zero' : (Real.sqrt 3 : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma sqrt_three_sq' : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma neg_one_zpow_neg'' (n : ℤ) : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma two_mul_tri_div' (n : ℤ) : 2 * (n * (n + 1) / 2) = n ^ 2 + n := by
  obtain ⟨k, hk⟩ := (Int.even_mul_succ_self n).two_dvd
  have hdiv : n * (n + 1) / 2 = k := by omega
  rw [hdiv]; linarith [show n * (n + 1) = n ^ 2 + n by ring]

private lemma zpow_ne_neg_one_of_lt_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℤ) :
    q ^ n ≠ -1 := by
  intro heq
  rcases lt_trichotomy n 0 with hlt | rfl | hgt
  · have hn := congrArg norm heq; rw [norm_zpow, norm_neg, norm_one] at hn
    have := (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq).mpr hlt
    rw [zpow_zero] at this; linarith
  · norm_num at heq
  · have hn := congrArg norm heq; rw [norm_zpow, norm_neg, norm_one] at hn
    have := (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq).mpr hgt
    rw [zpow_zero] at this; linarith

private lemma zpow_odd_ne_one_of_lt_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℤ) :
    q ^ (2 * n + 1) ≠ 1 := by
  intro heq
  have hn := congrArg norm heq; rw [norm_zpow, norm_one] at hn
  rcases lt_trichotomy (2 * n + 1) 0 with hlt | heq0 | hgt
  · have := (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq).mpr hlt
    rw [zpow_zero] at this; linarith
  · omega
  · have := (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq).mpr hgt
    rw [zpow_zero] at this; linarith

/-! ### 2. Modular $S$-Transformation of $h_1(\tau)$ -/

/-- Modular $S$-transformation of $h_1$: for $\tau \in \mathbb{H}$,
$$
\frac{1}{\sqrt{-i\tau}}\, h_1\!\left(\frac{-1}{\tau}\right) = h_0(\tau).
$$ -/
theorem h1_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    (1 / Complex.sqrt (-I * τ)) * h1 (-1 / τ) = h0 τ := by
  have hτ0 : τ ≠ 0 := fun hz ↦ by simp [hz] at hτ
  have hinv_im : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have hfrom0 := h0_neg_one_div hinv_im
  rw [show -1 / (-1 / τ) = τ by field_simp [hτ0]] at hfrom0
  have hprod := csqrt_neg_I_mul_neg_one_div_mul hτ
  have hsq1 := csqrt_neg_I_mul_ne_zero hinv_im
  have hsq2 := csqrt_neg_I_mul_ne_zero hτ
  rw [← hfrom0]
  calc (1 / Complex.sqrt (-I * τ)) * ((1 / Complex.sqrt (-I * (-1 / τ))) * h0 τ)
      = (1 / (Complex.sqrt (-I * (-1 / τ)) * Complex.sqrt (-I * τ))) * h0 τ := by
          field_simp [hsq1, hsq2]
    _ = h0 τ := by rw [hprod, div_one, one_mul]

/-! ### 3. Appell–Lerch Representation of $f_1(\tau)$ and $h_1(\tau)$ -/

/-- Representation of $f_1(\tau) = 2 q^{1/3} \omega(q^{1/2})$ as a Dedekind $\eta$-quotient minus
an Appell–Lerch $\mu$-function: for $\tau \in \mathbb{H}$,
$$
f_1(\tau) = 2 \frac{\eta(3\tau)^4}{\eta(\tau)\,\eta(3\tau/2)^2}
  - 4i e^{-2\pi i \tau / 24} \mu\!\left(\tfrac{3\tau}{2}, \tau; 3\tau\right).
$$ -/
theorem F1_eq_eta_sub_mu {τ : ℂ} (hτ : 0 < τ.im) :
    F1 τ =
      2 * (ModularForm.eta (3 * τ) ^ 4 / (ModularForm.eta τ * ModularForm.eta (3 * τ / 2) ^ 2)) -
        4 * I * Complex.exp (-2 * π * I * τ / 24) * appellLerchMu (3 * τ / 2) τ (3 * τ) := by
  set w : ℂ := Complex.exp (π * I * τ)
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hw : ‖w‖ < 1 := by
    have hhalf : 0 < (τ / 2).im := by rw [div_ofNat_im]; positivity
    simpa [w, show 2 * π * I * (τ / 2) = π * I * τ by ring] using norm_exp_two_pi_I_lt_one hhalf
  have hw2 : ‖w ^ 2‖ < 1 := norm_pow_lt_one_pos hw two_pos
  have hw3 : ‖w ^ 3‖ < 1 := norm_pow_lt_one_pos hw (by norm_num)
  have hw6 : ‖w ^ 6‖ < 1 := norm_pow_lt_one_pos hw (by norm_num)
  have hw6_0 : w ^ 6 ≠ 0 := pow_ne_zero 6 hw0
  have h3τ : 0 < (3 * τ).im := by simp [hτ]
  have h3τ2 : 0 < (3 * τ / 2).im := by rw [div_ofNat_im]; simp [hτ]
  have hu_lat : ∀ m l : ℤ, 3 * τ / 2 ≠ m * (3 * τ) + l := by
    intro m l heq
    have him := congrArg Complex.im heq
    simp only [div_ofNat_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, add_im,
      intCast_re, intCast_im] at him
    have hmul : (1 : ℝ) = 2 * (m : ℝ) := by nlinarith
    have hint : (1 : ℤ) = 2 * m := by exact_mod_cast hmul
    omega
  let s0 : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * w ^ (3 * n * (n + 1)) / (1 - w ^ (6 * n + 3))
  let s1 : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * w ^ (3 * n * (n + 1) + 2 * n + 1) / (1 - w ^ (6 * n + 3))
  let s2 : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * w ^ (3 * n * (n + 1) + 4 * n + 2) / (1 - w ^ (6 * n + 3))
  have hs_match : ∀ (k : ℤ),
      (fun n : ℤ ↦ (-1 : ℂ) ^ n * w ^ (3 * n * (n + 1) + 2 * k * n) / (1 - w ^ (6 * n + 3))) =
      fun n : ℤ ↦ (-1 : ℂ) ^ n *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (3 * τ) + 2 * π * I * n * ((k : ℂ) * τ)) /
        (1 - Complex.exp (2 * π * I * n * (3 * τ) + 2 * π * I * (3 * τ / 2))) := by
    intro k; funext n
    have hnum : w ^ (3 * n * (n + 1) + 2 * k * n) =
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (3 * τ) + 2 * π * I * n * ((k : ℂ) * τ)) := by
      dsimp only [w]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
    have hden : w ^ (6 * n + 3) =
        Complex.exp (2 * π * I * n * (3 * τ) + 2 * π * I * (3 * τ / 2)) := by
      dsimp only [w]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
    rw [hnum, hden]
  have hs0_sum : Summable s0 := by
    have h := summable_appell_exp_term (v := (0 : ℤ) * τ) h3τ hu_lat
    rw [← hs_match 0] at h; exact h.congr fun n ↦ by dsimp only [s0]; simp
  have hs1_sum : Summable s1 := by
    have h := summable_appell_exp_term (v := (1 : ℤ) * τ) h3τ hu_lat
    rw [← hs_match 1] at h
    exact (h.mul_left w).congr fun n ↦ by
      dsimp only [s1]
      rw [mul_div_assoc', mul_left_comm w ((-1 : ℂ) ^ n),
        show w * w ^ (3 * n * (n + 1) + 2 * 1 * n) = w ^ (3 * n * (n + 1) + 2 * n + 1) by
          nth_rw 1 [← zpow_one w]; rw [← zpow_add₀ hw0]; congr 1; ring]
  have hs2_sum : Summable s2 := by
    have h := summable_appell_exp_term (v := (2 : ℤ) * τ) h3τ hu_lat
    rw [← hs_match 2] at h
    exact (h.mul_left (w ^ 2)).congr fun n ↦ by
      dsimp only [s2]
      rw [mul_div_assoc', mul_left_comm (w ^ 2) ((-1 : ℂ) ^ n),
        show w ^ 2 * w ^ (3 * n * (n + 1) + 2 * 2 * n) = w ^ (3 * n * (n + 1) + 4 * n + 2) by
          rw [← zpow_natCast w 2, ← zpow_add₀ hw0]; congr 1; ring]
  have hsplit_wat :
      (∑' n : ℤ, (-1 : ℂ) ^ n * w ^ (3 * n * (n + 1)) / (1 - w ^ (2 * n + 1))) =
        (∑' n : ℤ, s0 n) + (∑' n : ℤ, s1 n) + (∑' n : ℤ, s2 n) := by
    have hpt : ∀ n : ℤ,
        (-1 : ℂ) ^ n * w ^ (3 * n * (n + 1)) / (1 - w ^ (2 * n + 1)) = s0 n + s1 n + s2 n := by
      intro n
      have hd1 : 1 - w ^ (2 * n + 1) ≠ 0 :=
        sub_ne_zero.mpr (zpow_odd_ne_one_of_lt_one hw0 hw n).symm
      have hd3 : 1 - w ^ (6 * n + 3) ≠ 0 := by
        rw [show 6 * n + 3 = 2 * (3 * n + 1) + 1 by ring]
        exact sub_ne_zero.mpr (zpow_odd_ne_one_of_lt_one hw0 hw (3 * n + 1)).symm
      have hcube : 1 - w ^ (6 * n + 3) =
          (1 - w ^ (2 * n + 1)) * (1 + w ^ (2 * n + 1) + (w ^ (2 * n + 1)) ^ 2) := by
        have hpow : w ^ (6 * n + 3) = (w ^ (2 * n + 1)) ^ 3 := by
          rw [← zpow_natCast _ 3, ← zpow_mul]; congr 1; ring
        rw [hpow]; ring
      have hp1 : w ^ (3 * n * (n + 1) + 2 * n + 1) = w ^ (3 * n * (n + 1)) * w ^ (2 * n + 1) := by
        rw [← zpow_add₀ hw0]; congr 1; ring
      have hp2 : w ^ (3 * n * (n + 1) + 4 * n + 2) =
          w ^ (3 * n * (n + 1)) * (w ^ (2 * n + 1)) ^ 2 := by
        rw [← zpow_natCast _ 2, ← zpow_mul, ← zpow_add₀ hw0]; congr 1; ring
      dsimp only [s0, s1, s2]
      rw [hp1, hp2]
      field_simp [hd1, hd3]
      rw [hcube]
    rw [tsum_congr hpt, (hs0_sum.add hs1_sum).tsum_add hs2_sum, hs0_sum.tsum_add hs1_sum]
  have hs2_eq_s1 : (∑' n : ℤ, s2 n) = ∑' n : ℤ, s1 n := by
    rw [← ((Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))).tsum_eq s1]
    refine tsum_congr fun n ↦ ?_
    simp only [s1, s2, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    have hsign : (-1 : ℂ) ^ (-n + -1 : ℤ) = -((-1 : ℂ) ^ n) := by
      rw [zpow_add₀ (by norm_num), zpow_neg_one, neg_one_zpow_neg'']; ring
    have hden_neg : 1 - w ^ (6 * (-n + -1) + 3) =
        -w ^ (-(6 * n + 3)) * (1 - w ^ (6 * n + 3)) := by
      rw [show 6 * (-n + -1) + 3 = -(6 * n + 3) by ring, mul_sub, mul_one, neg_mul,
        ← zpow_add₀ hw0, neg_add_cancel, zpow_zero]; ring
    have hexp_eq : w ^ (3 * (-n + -1) * (-n + -1 + 1) + 2 * (-n + -1) + 1) =
        w ^ (-(6 * n + 3)) * w ^ (3 * n * (n + 1) + 4 * n + 2) := by
      rw [← zpow_add₀ hw0]; congr 1; ring
    have hw_ne : w ^ (-(6 * n + 3)) ≠ 0 := zpow_ne_zero _ hw0
    have hd3 : 1 - w ^ (6 * n + 3) ≠ 0 := by
      rw [show 6 * n + 3 = 2 * (3 * n + 1) + 1 by ring]
      exact sub_ne_zero.mpr (zpow_odd_ne_one_of_lt_one hw0 hw (3 * n + 1)).symm
    rw [hsign, hden_neg, hexp_eq]
    field_simp [hw_ne, hd3]
  have hs0_eq : (∑' n : ℤ, s0 n) = eulerProd (w ^ 6) ^ 4 / eulerProd (w ^ 3) ^ 2 := by
    have hcrank := crank_generating_identity (q := w ^ 6) (z := w ^ 3) hw6_0 hw6
      (pow_ne_zero 3 hw0) fun n hz ↦ by
        have hpow : w ^ 3 * (w ^ 6) ^ n = w ^ (2 * (3 * n + 1) + 1) := by
          rw [← zpow_natCast w 3, ← zpow_natCast w 6, ← zpow_mul, ← zpow_add₀ hw0]
          congr 1; ring
        rw [hpow] at hz
        exact zpow_odd_ne_one_of_lt_one hw0 hw (3 * n + 1) hz
    have hsum_eq :
        (∑' n : ℤ, (-1 : ℂ) ^ n * (w ^ 6) ^ (n * (n + 1) / 2) / (1 - w ^ 3 * (w ^ 6) ^ n)) =
          ∑' n : ℤ, s0 n := by
      refine tsum_congr fun n ↦ ?_
      dsimp only [s0]
      have h1 : (w ^ 6) ^ (n * (n + 1) / 2) = w ^ (3 * n * (n + 1)) := by
        rw [← zpow_natCast w 6, ← zpow_mul]
        congr 1
        have htri := two_mul_tri_div' n
        norm_num; linarith [show n * (n + 1) = n ^ 2 + n by ring]
      have h2 : w ^ 3 * (w ^ 6) ^ n = w ^ (6 * n + 3) := by
        rw [← zpow_natCast w 3, ← zpow_natCast w 6, ← zpow_mul, ← zpow_add₀ hw0]
        congr 1; ring
      rw [h1, h2]
    rw [hsum_eq] at hcrank
    have hq36 : TauCeti.qPochhammerInf (w ^ 3) (w ^ 6) = eulerProd (w ^ 3) / eulerProd (w ^ 6) := by
      have hsp := QCalculus.qPochhammerInf_eq_mul_even_odd (w ^ 3) hw3
      rw [show w ^ 3 * w ^ 3 = w ^ 6 by ring, show (w ^ 3) ^ 2 = w ^ 6 by ring] at hsp
      rw [eq_div_iff (eulerProd_ne_zero hw6), eulerProd_def, eulerProd_def, ← hsp]
    have hshift_qp : (1 - w ^ 3) * TauCeti.qPochhammerInf (w ^ 3 * w ^ 6) (w ^ 6) =
        TauCeti.qPochhammerInf (w ^ 3) (w ^ 6) :=
      (TauCeti.qPochhammerInf_eq_mul_shift hw6 (w ^ 3)).symm
    have hinv_qp : (w ^ 3)⁻¹ * w ^ 6 = w ^ 3 := by field_simp [hw0]
    rw [hinv_qp] at hcrank
    have h1w3 : 1 - w ^ 3 ≠ 0 := sub_ne_zero.mpr (by
      have := zpow_odd_ne_one_of_lt_one hw0 hw 1; simpa using this.symm)
    have hE3 := eulerProd_ne_zero hw3
    have hE6 := eulerProd_ne_zero hw6
    have hqp9 : TauCeti.qPochhammerInf (w ^ 3 * w ^ 6) (w ^ 6) =
        eulerProd (w ^ 3) / ((1 - w ^ 3) * eulerProd (w ^ 6)) := by
      rw [eq_div_iff (mul_ne_zero h1w3 hE6)]
      calc TauCeti.qPochhammerInf (w ^ 3 * w ^ 6) (w ^ 6) * ((1 - w ^ 3) * eulerProd (w ^ 6))
          = ((1 - w ^ 3) * TauCeti.qPochhammerInf (w ^ 3 * w ^ 6) (w ^ 6)) * eulerProd (w ^ 6) :=
            by ring
        _ = eulerProd (w ^ 3) := by rw [hshift_qp, hq36, div_mul_cancel₀ _ hE6]
    rw [hqp9, hq36] at hcrank
    field_simp [h1w3, hE3, hE6] at hcrank ⊢
    linear_combination -hcrank
  have hmu_eq :
      -4 * I * Complex.exp (-2 * π * I * τ / 24) * appellLerchMu (3 * τ / 2) τ (3 * τ) =
        4 * Complex.exp (2 * π * I * τ / 3) / eulerProd (w ^ 2) * ∑' n : ℤ, s1 n := by
    rw [appellLerchMu_def, jacobiThetaZwegers_tau_three_mul hτ,
      show Complex.exp (2 * π * I * τ) = w ^ 2 by
        dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    have hsum :
        (∑' n : ℤ, (-1 : ℂ) ^ n *
          Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (3 * τ) + 2 * π * I * n * τ) /
          (1 - Complex.exp (2 * π * I * n * (3 * τ) + 2 * π * I * (3 * τ / 2)))) =
        w⁻¹ * ∑' n : ℤ, s1 n := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [s1]
      have hnum : Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (3 * τ) + 2 * π * I * n * τ) =
          w⁻¹ * w ^ (3 * n * (n + 1) + 2 * n + 1) := by
        dsimp only [w]
        rw [← Complex.exp_neg, ← Complex.exp_int_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hden : Complex.exp (2 * π * I * n * (3 * τ) + 2 * π * I * (3 * τ / 2)) =
          w ^ (6 * n + 3) := by
        dsimp only [w]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
      rw [hnum, hden]; ring
    rw [hsum, ← mul_assoc, ← mul_assoc]
    congr 1
    have hE2 := eulerProd_ne_zero hw2
    have he_ne : Complex.exp (-π * I * τ / 4) ≠ 0 := Complex.exp_ne_zero _
    have hexp_comb :
        Complex.exp (-2 * π * I * τ / 24) * Complex.exp (π * I * (3 * τ / 2)) * w⁻¹ =
          Complex.exp (2 * π * I * τ / 3) * Complex.exp (-π * I * τ / 4) := by
      dsimp only [w]
      rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    calc -4 * I * Complex.exp (-2 * π * I * τ / 24) *
          (Complex.exp (π * I * (3 * τ / 2)) /
            (-I * Complex.exp (-π * I * τ / 4) * eulerProd (w ^ 2))) * w⁻¹
        = -4 * I * (Complex.exp (-2 * π * I * τ / 24) * Complex.exp (π * I * (3 * τ / 2)) * w⁻¹) /
            (-I * Complex.exp (-π * I * τ / 4) * eulerProd (w ^ 2)) := by ring
      _ = -4 * I * (Complex.exp (2 * π * I * τ / 3) * Complex.exp (-π * I * τ / 4)) /
            (-I * Complex.exp (-π * I * τ / 4) * eulerProd (w ^ 2)) := by rw [hexp_comb]
      _ = 4 * Complex.exp (2 * π * I * τ / 3) / eulerProd (w ^ 2) := by
            field_simp [I_ne_zero, he_ne, hE2]
  have heta_eq :
      2 * (ModularForm.eta (3 * τ) ^ 4 / (ModularForm.eta τ * ModularForm.eta (3 * τ / 2) ^ 2)) =
        2 * Complex.exp (2 * π * I * τ / 3) *
          (eulerProd (w ^ 6) ^ 4 / (eulerProd (w ^ 2) * eulerProd (w ^ 3) ^ 2)) := by
    rw [dedekindEta_eq_exp_mul_eulerProd h3τ, dedekindEta_eq_exp_mul_eulerProd hτ,
      dedekindEta_eq_exp_mul_eulerProd h3τ2,
      show Complex.exp (2 * π * I * (3 * τ)) = w ^ 6 by
        dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      show Complex.exp (2 * π * I * τ) = w ^ 2 by
        dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      show Complex.exp (2 * π * I * (3 * τ / 2)) = w ^ 3 by
        dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    have hexp_rat :
        Complex.exp (2 * π * I * (3 * τ) / 24) ^ 4 /
          (Complex.exp (2 * π * I * τ / 24) * Complex.exp (2 * π * I * (3 * τ / 2) / 24) ^ 2) =
        Complex.exp (2 * π * I * τ / 3) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]
      congr 1; push_cast; ring
    rw [← hexp_rat]; ring
  rw [F1_def, watson_omega_identity hw0 hw (zpow_odd_ne_one_of_lt_one hw0 hw), hsplit_wat,
    hs2_eq_s1, hs0_eq, heta_eq]
  linear_combination -hmu_eq

/-- Completed-$\widetilde{\mu}$ representation of $h_1(\tau)$ (repaired from the duplicated
$\mu$-term in Section 4.2): for $\tau \in \mathbb{H}$,
$$
h_1(\tau) = 2 \frac{\eta(3\tau)^4}{\eta(\tau)\,\eta(3\tau/2)^2}
  - 4i e^{-2\pi i \tau / 24} \widetilde{\mu}\!\left(\tfrac{3\tau}{2}, \tau; 3\tau\right).
$$ -/
theorem h1_eq_eta_sub_completedMu {τ : ℂ} (hτ : 0 < τ.im) :
    h1 τ =
      2 * (ModularForm.eta (3 * τ) ^ 4 / (ModularForm.eta τ * ModularForm.eta (3 * τ / 2) ^ 2)) -
        4 * I * Complex.exp (-2 * π * I * τ / 24) * completedMu (3 * τ / 2) τ (3 * τ) := by
  have h3τ : 0 < (3 * τ).im := by simp [hτ]
  have hG1 : G1 τ = -2 * Complex.exp (-2 * π * I * τ / 24) * zwegersR (τ / 2) (3 * τ) := by
    rw [G1_def,
      show g0 = fun z ↦ Complex.exp (-π * I / 3) * unaryTheta (1 / 3) (1 / 2) (3 * z) from
        funext g0_eq_unaryTheta,
      eichlerIntegral_const_mul, eichlerIntegral_comp_three_mul (unaryTheta (1 / 3) (1 / 2)) hτ]
    have hEich := eichlerIntegral_unaryTheta_half_add (a := -(1 / 6 : ℝ)) (b := (0 : ℝ))
      (by norm_num) (by norm_num) h3τ
    push_cast at hEich
    rw [show -(1 / 6 : ℂ) + 1 / 2 = 1 / 3 by norm_num,
      show (0 : ℂ) + 1 / 2 = 1 / 2 by norm_num] at hEich
    rw [hEich, show -(1 / 6 : ℂ) * (3 * τ) - 0 = -(τ / 2) by ring, zwegersR_neg (τ / 2) h3τ]
    have hexp :
        Complex.exp (-π * I / 3) *
          Complex.exp (-π * I * (-(1 / 6 : ℂ)) ^ 2 * (3 * τ) +
            2 * π * I * -(1 / 6 : ℂ) * (1 / 2)) =
        -I * Complex.exp (-2 * π * I * τ / 24) := by
      rw [show -I * Complex.exp (-2 * π * I * τ / 24) =
        Complex.exp (-π * I / 2) * Complex.exp (-2 * π * I * τ / 24) by rw [exp_neg_pi_I_div_two],
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hsq3 := sqrt_three_ne_zero'
    calc 2 * I * (Real.sqrt 3 : ℂ) *
          (Complex.exp (-π * I / 3) *
            ((1 / (Real.sqrt 3 : ℂ)) *
              (-Complex.exp (-π * I * (-(1 / 6 : ℂ)) ^ 2 * (3 * τ) +
                  2 * π * I * -(1 / 6 : ℂ) * (1 / 2)) *
                zwegersR (τ / 2) (3 * τ))))
        = -2 * I * ((Real.sqrt 3 : ℂ) / (Real.sqrt 3 : ℂ)) *
            (Complex.exp (-π * I / 3) *
              Complex.exp (-π * I * (-(1 / 6 : ℂ)) ^ 2 * (3 * τ) +
                2 * π * I * -(1 / 6 : ℂ) * (1 / 2))) *
            zwegersR (τ / 2) (3 * τ) := by ring
      _ = -2 * I * (-I * Complex.exp (-2 * π * I * τ / 24)) * zwegersR (τ / 2) (3 * τ) := by
            rw [div_self hsq3, mul_one, hexp]
      _ = -2 * Complex.exp (-2 * π * I * τ / 24) * zwegersR (τ / 2) (3 * τ) := by
            ring_nf; simp [I_sq]
  rw [h1_def, F1_eq_eta_sub_mu hτ, hG1, completedMu_def,
    show 3 * τ / 2 - τ = τ / 2 by ring]
  ring_nf; simp [I_sq]

/-! ### 4. New Identity for $f(q)$ and Counterexample to Its Printed Form -/

/-- New $f(q)$ identity in Appell–Lerch $\mu$ form: for $\tau \in \mathbb{H}$,
$$
e^{-2\pi i \tau / 24} f(e^{2\pi i \tau}) =
  \frac{\eta(\tau/3)^4}{3 \eta(\tau)\,\eta(2\tau/3)^2}
  + \frac{4i}{\sqrt{3}} \mu\!\left(-\tfrac{1}{2}, -\tfrac{1}{3}; \tfrac{\tau}{3}\right).
$$ -/
theorem new_f_identity_mu {τ : ℂ} (hτ : 0 < τ.im) :
    Complex.exp (-2 * π * I * τ / 24) * mockThetaF (Complex.exp (2 * π * I * τ)) =
      ModularForm.eta (τ / 3) ^ 4 / (3 * ModularForm.eta τ * ModularForm.eta (2 * τ / 3) ^ 2) +
        (4 * I / (Real.sqrt 3 : ℂ)) * appellLerchMu (-1 / 2) (-1 / 3) (τ / 3) := by
  have hτ0 : τ ≠ 0 := fun hz ↦ by simp [hz] at hτ
  have hinv_im : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have hτ3 : 0 < (τ / 3).im := by rw [div_ofNat_im]; positivity
  have h2τ3 : 0 < (2 * τ / 3).im := by rw [div_ofNat_im]; simp [hτ]
  have hsq_ne : Complex.sqrt (-I * τ) ≠ 0 := csqrt_neg_I_mul_ne_zero hτ
  have hsq3 := sqrt_three_ne_zero'
  have hsq3_sq := sqrt_three_sq'
  have hsq23_sq : ((Real.sqrt (2 / 3) : ℂ)) ^ 2 = 2 / 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hS := h1_neg_one_div hτ
  rw [h1_eq_eta_sub_completedMu hinv_im, mul_sub] at hS
  have heta_trans :
      (1 / Complex.sqrt (-I * τ)) *
        (2 * (ModularForm.eta (3 * (-1 / τ)) ^ 4 /
          (ModularForm.eta (-1 / τ) * ModularForm.eta (3 * (-1 / τ) / 2) ^ 2))) =
      ModularForm.eta (τ / 3) ^ 4 / (3 * ModularForm.eta τ * ModularForm.eta (2 * τ / 3) ^ 2) := by
    have hs3 : Complex.sqrt (-I * (τ / 3)) = Complex.sqrt (-I * τ) / (Real.sqrt 3 : ℂ) := by
      simpa using csqrt_neg_I_mul_div_ofReal (by norm_num : (0 : ℝ) < 3) hτ
    have hs23 : Complex.sqrt (-I * (2 * τ / 3)) =
        (Real.sqrt (2 / 3) : ℂ) * Complex.sqrt (-I * τ) := by
      have h := csqrt_neg_I_mul_ofReal_mul (by norm_num : (0 : ℝ) < 2 / 3) hτ
      rwa [show ((2 / 3 : ℝ) : ℂ) * τ = 2 * τ / 3 by push_cast; ring] at h
    rw [show 3 * (-1 / τ) / 2 = -1 / (2 * τ / 3) by field_simp [hτ0],
      show 3 * (-1 / τ) = -1 / (τ / 3) by field_simp [hτ0],
      dedekindEta_neg_one_div hτ3, dedekindEta_neg_one_div hτ, dedekindEta_neg_one_div h2τ3,
      hs3, hs23]
    have hpow4 : (Complex.sqrt (-I * τ) / (Real.sqrt 3 : ℂ)) ^ 4 =
        Complex.sqrt (-I * τ) ^ 4 / 9 := by
      rw [div_pow, show (Real.sqrt 3 : ℂ) ^ 4 = ((Real.sqrt 3 : ℂ) ^ 2) ^ 2 by ring, hsq3_sq]
      norm_num
    have hpow2 : ((Real.sqrt (2 / 3) : ℂ) * Complex.sqrt (-I * τ)) ^ 2 =
        (2 / 3 : ℂ) * Complex.sqrt (-I * τ) ^ 2 := by
      rw [mul_pow, hsq23_sq]
    rw [mul_pow, hpow4, mul_pow, hpow2]
    set s := Complex.sqrt (-I * τ)
    have hs_ne : s ≠ 0 := hsq_ne
    calc (1 / s) * (2 * (s ^ 4 / 9 * ModularForm.eta (τ / 3) ^ 4 /
          (s * ModularForm.eta τ * ((2 / 3 : ℂ) * s ^ 2 * ModularForm.eta (2 * τ / 3) ^ 2))))
        = (s ^ 4 / s ^ 4) * (ModularForm.eta (τ / 3) ^ 4 /
            (3 * ModularForm.eta τ * ModularForm.eta (2 * τ / 3) ^ 2)) := by ring
      _ = _ := by rw [div_self (pow_ne_zero 4 hs_ne), one_mul]
  have hu_lat : ∀ m l : ℤ, (-1 / 2 : ℂ) ≠ m * (τ / 3) + l := by
    have hreal : ∀ l : ℤ, (-1 / 2 : ℝ) ≠ l := fun l hl ↦ by
      have : (-1 : ℝ) = (2 * l : ℤ) := by push_cast; linarith
      have : (-1 : ℤ) = 2 * l := by exact_mod_cast this
      omega
    simpa using not_int_lattice_of_real_not_int hreal hτ3
  have hv_lat : ∀ m l : ℤ, (-1 / 3 : ℂ) ≠ m * (τ / 3) + l := by
    have hreal : ∀ l : ℤ, (-1 / 3 : ℝ) ≠ l := fun l hl ↦ by
      have : (-1 : ℝ) = (3 * l : ℤ) := by push_cast; linarith
      have : (-1 : ℤ) = 3 * l := by exact_mod_cast this
      omega
    simpa using not_int_lattice_of_real_not_int hreal hτ3
  have hmu_trans :
      (1 / Complex.sqrt (-I * τ)) *
        (4 * I * Complex.exp (-2 * π * I * (-1 / τ) / 24) *
          completedMu (3 * (-1 / τ) / 2) (-1 / τ) (3 * (-1 / τ))) =
      -(4 * I / (Real.sqrt 3 : ℂ)) * completedMu (-1 / 2) (-1 / 3) (τ / 3) := by
    have hcm := completedMu_neg_one_div hτ3 hu_lat hv_lat
    rw [show (-1 / 2 : ℂ) / (τ / 3) = 3 * (-1 / τ) / 2 by field_simp [hτ0],
      show (-1 / 3 : ℂ) / (τ / 3) = -1 / τ by field_simp [hτ0],
      show (-1 : ℂ) / (τ / 3) = 3 * (-1 / τ) by field_simp [hτ0]] at hcm
    have hs3 : Complex.sqrt (-I * (τ / 3)) = Complex.sqrt (-I * τ) / (Real.sqrt 3 : ℂ) := by
      simpa using csqrt_neg_I_mul_div_ofReal (by norm_num : (0 : ℝ) < 3) hτ
    rw [hcm, hs3]
    have hexp_cancel :
        Complex.exp (-2 * π * I * (-1 / τ) / 24) *
          Complex.exp (-π * I * (-1 / 2 - -1 / 3) ^ 2 / (τ / 3)) = 1 := by
      rw [← Complex.exp_add,
        show -2 * π * I * (-1 / τ) / 24 + -π * I * (-1 / 2 - -1 / 3) ^ 2 / (τ / 3) = 0 by
          field_simp [hτ0]; ring,
        Complex.exp_zero]
    calc _ = -(4 * I / (Real.sqrt 3 : ℂ)) * (Complex.sqrt (-I * τ) / Complex.sqrt (-I * τ)) *
            (Complex.exp (-2 * π * I * (-1 / τ) / 24) *
              Complex.exp (-π * I * (-1 / 2 - -1 / 3) ^ 2 / (τ / 3))) *
            completedMu (-1 / 2) (-1 / 3) (τ / 3) := by ring
      _ = _ := by rw [div_self hsq_ne, mul_one, hexp_cancel, mul_one]
  have hR_eval :
      zwegersR ((-1 / 2 : ℂ) - (-1 / 3)) (τ / 3) = 3 * I * eichlerIntegral g1 τ := by
    have hEich := eichlerIntegral_unaryTheta_half_add (a := (0 : ℝ)) (b := (1 / 6 : ℝ))
      (by norm_num) (by norm_num) hτ3
    push_cast at hEich
    rw [show (0 : ℂ) + 1 / 2 = 1 / 2 by norm_num,
      show (1 / 6 : ℂ) + 1 / 2 = 2 / 3 by norm_num] at hEich
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, zero_add, Complex.exp_zero,
      zero_sub, neg_one_mul] at hEich
    have hsc := eichlerIntegral_comp_div_three (unaryTheta (1 / 2) (2 / 3)) hτ
    have hcongr : eichlerIntegral (fun z ↦ unaryTheta (1 / 2) (2 / 3) (z / 3)) τ =
        (-I * 3 * (Real.sqrt 3 : ℂ)) * eichlerIntegral g1 τ := by
      rw [← eichlerIntegral_const_mul]
      exact eichlerIntegral_congr_im_pos hτ fun z hz ↦ unaryTheta_half_two_thirds_div_three hz
    rw [hcongr] at hsc
    have hEich_val : eichlerIntegral (unaryTheta (1 / 2) (2 / 3)) (τ / 3) =
        -3 * I * eichlerIntegral g1 τ := by
      have h := congrArg (· / (Real.sqrt 3 : ℂ)) hsc
      field_simp [hsq3] at h ⊢
      linear_combination -h
    rw [show (-1 / 2 : ℂ) - (-1 / 3) = -(1 / 6 : ℂ) by ring]
    linear_combination hEich - hEich_val
  rw [heta_trans, hmu_trans, completedMu_def, hR_eval, h0_def, F0_def, G0_def] at hS
  have hcorr :
      (4 * I / (Real.sqrt 3 : ℂ)) * (I / 2 * (3 * I * eichlerIntegral g1 τ)) =
        -2 * I * (Real.sqrt 3 : ℂ) * eichlerIntegral g1 τ := by
    field_simp [hsq3]
    rw [hsq3_sq]; ring_nf; simp [I_sq]
  linear_combination -hS + hcorr

/-- Dedekind $\eta$-quotient form of the new $f(q^3)$ identity (repaired with $+4/3$ and
denominator $1 + q^n$): for $\tau \in \mathbb{H}$ with $q = e^{2\pi i \tau}$,
$$
e^{-2\pi i \tau / 8} f(q^3) =
  \frac{1}{3} \frac{\eta(\tau)^4}{\eta(3\tau)\,\eta(2\tau)^2}
  + \frac{4}{3} \frac{e^{-2\pi i \tau / 8}}{E(q^3)}
    \sum_{n \in \mathbb{Z}} \frac{(-1)^n \zeta_3^n q^{(n^2 + n) / 2}}{1 + q^n}.
$$ -/
theorem new_f_identity_eta {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (2 * π * I * τ)
    Complex.exp (-2 * π * I * τ / 8) * mockThetaF (q ^ 3) =
      (1 / 3) * (ModularForm.eta τ ^ 4 /
        (ModularForm.eta (3 * τ) * ModularForm.eta (2 * τ) ^ 2)) +
        (4 / 3) * (Complex.exp (-2 * π * I * τ / 8) / eulerProd (q ^ 3)) *
          ∑' n : ℤ, (-1 : ℂ) ^ n * rootOfUnity 3 ^ n * q ^ ((n ^ 2 + n) / 2) / (1 + q ^ n) := by
  intro q
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one hτ
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_pos hq (by norm_num)
  have h3τ : 0 < (3 * τ).im := by simp [hτ]
  have hbase := new_f_identity_mu h3τ
  rw [show -2 * π * I * (3 * τ) / 24 = -2 * π * I * τ / 8 by ring,
    show Complex.exp (2 * π * I * (3 * τ)) = q ^ 3 by
      dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
    show 3 * τ / 3 = τ by ring, show 2 * (3 * τ) / 3 = 2 * τ by ring] at hbase
  rw [hbase]
  have heta_eq :
      ModularForm.eta τ ^ 4 / (3 * ModularForm.eta (3 * τ) * ModularForm.eta (2 * τ) ^ 2) =
        (1 / 3) * (ModularForm.eta τ ^ 4 /
          (ModularForm.eta (3 * τ) * ModularForm.eta (2 * τ) ^ 2)) := by ring
  rw [heta_eq]
  congr 1
  rw [appellLerchMu_def, show (-1 / 3 : ℂ) = -(1 / 3 : ℂ) by ring,
    jacobiThetaZwegers_neg (1 / 3) τ, jacobiThetaZwegers_one_third hτ,
    show Complex.exp (6 * π * I * τ) = q ^ 3 by
      dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
  have hsum :
      (∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * -(1 / 3)) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * (-1 / 2)))) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * rootOfUnity 3 ^ n * q ^ ((n ^ 2 + n) / 2) / (1 + q ^ n) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply]
    have htri_neg : (2 : ℂ) * ((((-n) ^ 2 + -n) / 2 : ℤ) : ℂ) = ((-n : ℤ) : ℂ) ^ 2 + (-n : ℤ) := by
      have h := two_mul_tri_div' (-n)
      have h' : (-n) * (-n + 1) = (-n) ^ 2 + -n := by ring
      rw [h'] at h; exact_mod_cast h
    have hnum : Complex.exp (π * I * (((-n : ℤ) : ℂ) ^ 2 + (-n : ℤ)) * τ +
          2 * π * I * (-n : ℤ) * -(1 / 3)) =
        rootOfUnity 3 ^ n * q ^ (((-n) ^ 2 + -n) / 2) := by
      dsimp only [q]
      rw [rootOfUnity_def, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
      congr 1
      have htri_neg' : (2 : ℂ) * ((((-n) ^ 2 + -n) / 2 : ℤ) : ℂ) = (n : ℂ) ^ 2 - (n : ℂ) := by
        push_cast at htri_neg; linear_combination htri_neg
      push_cast; linear_combination -(π * I * τ) * htri_neg'
    have hden : 1 - Complex.exp (2 * π * I * (-n : ℤ) * τ + 2 * π * I * (-1 / 2)) =
        q ^ (-n) * (1 + q ^ n) := by
      have hexp : Complex.exp (2 * π * I * (-n : ℤ) * τ + 2 * π * I * (-1 / 2)) = -(q ^ (-n)) := by
        dsimp only [q]
        rw [show 2 * π * I * ((-n : ℤ) : ℂ) * τ + 2 * π * I * (-1 / 2) =
              ((-n : ℤ) : ℂ) * (2 * π * I * τ) + -(π * I) by push_cast; ring,
          Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, Complex.exp_int_mul]; ring
      rw [hexp, sub_neg_eq_add, mul_add, mul_one, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
      ring
    have hq_shift : q ^ (((-n) ^ 2 + -n) / 2) = q ^ (-n) * q ^ ((n ^ 2 + n) / 2) := by
      rw [← zpow_add₀ hq0]
      congr 1
      have h1 := two_mul_tri_div' (-n)
      have h2 := two_mul_tri_div' n
      have h1' : (-n) * (-n + 1) = (-n) ^ 2 + -n := by ring
      have h2' : n * (n + 1) = n ^ 2 + n := by ring
      rw [h1'] at h1; rw [h2'] at h2
      linarith [show (-n) ^ 2 + -n = n ^ 2 + n - 2 * n by ring]
    have hqn_ne : q ^ (-n) ≠ 0 := zpow_ne_zero _ hq0
    have hd_ne : 1 + q ^ n ≠ 0 := fun hz ↦
      zpow_ne_neg_one_of_lt_one hq0 hq n (by linear_combination hz)
    rw [neg_one_zpow_neg'', hnum, hden, hq_shift]
    field_simp [hqn_ne, hd_ne]
  rw [hsum, ← mul_assoc]
  congr 1
  have hsq3 := sqrt_three_ne_zero'
  have hsq3_sq := sqrt_three_sq'
  have hE3 := eulerProd_ne_zero hq3
  have he_ne : Complex.exp (π * I * τ / 4) ≠ 0 := Complex.exp_ne_zero _
  have hexp_inv : (Complex.exp (π * I * τ / 4))⁻¹ = Complex.exp (-2 * π * I * τ / 8) := by
    rw [← Complex.exp_neg]; congr 1; ring
  rw [show π * I * (-1 / 2 : ℂ) = -π * I / 2 by ring, exp_neg_pi_I_div_two]
  calc (4 * I / (Real.sqrt 3 : ℂ)) *
        (-I / -(-(Real.sqrt 3 : ℂ) * Complex.exp (π * I * τ / 4) * eulerProd (q ^ 3)))
      = 4 / ((Real.sqrt 3 : ℂ) ^ 2 * Complex.exp (π * I * τ / 4) * eulerProd (q ^ 3)) := by
          field_simp [hsq3, he_ne, hE3]; ring_nf; simp [I_sq]
    _ = (4 / 3) * ((Complex.exp (π * I * τ / 4))⁻¹ / eulerProd (q ^ 3)) := by
          rw [hsq3_sq]; field_simp [he_ne, hE3]
    _ = (4 / 3) * (Complex.exp (-2 * π * I * τ / 8) / eulerProd (q ^ 3)) := by rw [hexp_inv]

/-- Counterexample at $\tau = i$ disproving the unrepaired form of the $f(q^3)$ identity printed
in the introduction (sign $-4/3$ and denominator $1 + q^{2n}$). -/
theorem new_f_identity_unrepaired_false :
    ¬ (∀ {τ : ℂ}, 0 < τ.im →
      let q := Complex.exp (2 * π * I * τ)
      Complex.exp (-2 * π * I * τ / 8) * mockThetaF (q ^ 3) =
        (1 / 3) * (ModularForm.eta τ ^ 4 /
          (ModularForm.eta (3 * τ) * ModularForm.eta (2 * τ) ^ 2)) -
          (4 / 3) * (Complex.exp (-2 * π * I * τ / 8) / eulerProd (q ^ 3)) *
            ∑' n : ℤ, (-1 : ℂ) ^ n * rootOfUnity 3 ^ n * q ^ ((n ^ 2 + n) / 2) /
              (1 + q ^ (2 * n))) := by
  intro hall
  have hI : 0 < (I : ℂ).im := by simp
  have hwrong := hall hI
  have htrue := new_f_identity_eta hI
  dsimp only at hwrong htrue
  set q : ℂ := Complex.exp (2 * π * I * I)
  let f1 : ℤ → ℂ := fun n ↦
    (-1 : ℂ) ^ n * rootOfUnity 3 ^ n * q ^ ((n ^ 2 + n) / 2) / (1 + q ^ n)
  let f2 : ℤ → ℂ := fun n ↦
    (-1 : ℂ) ^ n * rootOfUnity 3 ^ n * q ^ ((n ^ 2 + n) / 2) / (1 + q ^ (2 * n))
  have hq_real : q = ((Real.exp (-2 * π) : ℝ) : ℂ) := by
    dsimp only [q]; rw [ofReal_exp]; congr 1
    calc 2 * π * I * I = 2 * π * I ^ 2 := by ring
      _ = ((-2 * π : ℝ) : ℂ) := by rw [I_sq]; push_cast; ring
  set r : ℝ := Real.exp (-2 * π)
  have hr0 : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 / 10 := exp_neg_two_pi_lt_one_tenth
  have hr1 : r < 1 := by linarith
  have hq_norm : ‖q‖ = r := by rw [hq_real, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_pos (by rw [hq_norm]; exact hr1) (by norm_num)
  have hzero :
      (4 / 3 : ℂ) * (Complex.exp (-2 * π * I * I / 8) / eulerProd (q ^ 3)) *
        ((∑' n : ℤ, f1 n) + ∑' n : ℤ, f2 n) = 0 := by
    linear_combination hwrong - htrue
  have hpref_ne :
      (4 / 3 : ℂ) * (Complex.exp (-2 * π * I * I / 8) / eulerProd (q ^ 3)) ≠ 0 :=
    mul_ne_zero (by norm_num) (div_ne_zero (Complex.exp_ne_zero _) (eulerProd_ne_zero hq3))
  have hsum0 : (∑' n : ℤ, f1 n) + ∑' n : ℤ, f2 n = 0 := (mul_eq_zero.mp hzero).resolve_left hpref_ne
  have hζ_norm : ‖rootOfUnity 3‖ = 1 := by
    rw [rootOfUnity_def,
      show 2 * π * I / ((3 : ℕ) : ℂ) = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hden_pos_ge : ∀ (k : ℕ) (n : ℤ), 1 ≤ k →
      (1 + q ^ ((k : ℤ) * n)) = ((1 + r ^ ((k : ℤ) * n) : ℝ) : ℂ) := fun k n _ ↦ by
    rw [hq_real, ← ofReal_zpow, ofReal_add, ofReal_one]
  have hbound_gen : ∀ (k : ℕ) (hk : 1 ≤ k) (n : ℤ), n ≠ 0 →
      ‖(-1 : ℂ) ^ n * rootOfUnity 3 ^ n * q ^ ((n ^ 2 + n) / 2) / (1 + q ^ ((k : ℤ) * n))‖ ≤
        1 * r ^ n.natAbs := by
    intro k hk n hn
    rw [one_mul, hden_pos_ge k n hk, norm_div, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one,
      one_zpow, one_mul, norm_zpow, hζ_norm, one_zpow, one_mul, norm_zpow, hq_norm,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have hden_ge : r ^ ((k : ℤ) * n) ≤ 1 + r ^ ((k : ℤ) * n) := by linarith
      calc r ^ ((n ^ 2 + n) / 2) / (1 + r ^ ((k : ℤ) * n))
          ≤ r ^ ((n ^ 2 + n) / 2) / r ^ ((k : ℤ) * n) :=
            div_le_div_of_nonneg_left (zpow_nonneg hr0.le _) (zpow_pos hr0 _) hden_ge
        _ = r ^ ((n ^ 2 + n) / 2 - (k : ℤ) * n) := (zpow_sub₀ hr0.ne' _ _).symm
        _ ≤ r ^ n.natAbs := by
            rw [← zpow_natCast]
            refine zpow_le_zpow_right_of_le_one₀ hr0 hr1.le ?_
            have habs : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hneg.le
            have htri := two_mul_tri_div' n
            have htri' : n * (n + 1) = n ^ 2 + n := by ring
            rw [htri'] at htri
            have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
            rw [habs]; nlinarith
    · have hden_ge : (1 : ℝ) ≤ 1 + r ^ ((k : ℤ) * n) := by linarith [zpow_pos hr0 ((k : ℤ) * n)]
      calc r ^ ((n ^ 2 + n) / 2) / (1 + r ^ ((k : ℤ) * n))
          ≤ r ^ ((n ^ 2 + n) / 2) / 1 :=
            div_le_div_of_nonneg_left (zpow_nonneg hr0.le _) zero_lt_one hden_ge
        _ = r ^ ((n ^ 2 + n) / 2) := div_one _
        _ ≤ r ^ n.natAbs := by
            rw [← zpow_natCast]
            refine zpow_le_zpow_right_of_le_one₀ hr0 hr1.le ?_
            have habs : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hpos.le
            have htri := two_mul_tri_div' n
            have htri' : n * (n + 1) = n ^ 2 + n := by ring
            rw [htri'] at htri
            rw [habs]; nlinarith
  have hb1 : ∀ n : ℤ, n ≠ 0 → ‖f1 n‖ ≤ 1 * r ^ n.natAbs := fun n hn ↦ by
    simpa [f1] using hbound_gen 1 le_rfl n hn
  have hb2 : ∀ n : ℤ, n ≠ 0 → ‖f2 n‖ ≤ 1 * r ^ n.natAbs := fun n hn ↦ by
    simpa [f2] using hbound_gen 2 (by norm_num) n hn
  have hs1 := (tsum_ne_zero_le_two_mul_geom hr0.le hr1 zero_le_one hb1).1
  have hs2 := (tsum_ne_zero_le_two_mul_geom hr0.le hr1 zero_le_one hb2).1
  have hb12 : ∀ n : ℤ, n ≠ 0 → ‖f1 n + f2 n‖ ≤ 2 * r ^ n.natAbs := fun n hn ↦ by
    calc ‖f1 n + f2 n‖ ≤ ‖f1 n‖ + ‖f2 n‖ := norm_add_le _ _
      _ ≤ 1 * r ^ n.natAbs + 1 * r ^ n.natAbs := add_le_add (hb1 n hn) (hb2 n hn)
      _ = 2 * r ^ n.natAbs := by ring
  have hlow := (tsum_ne_zero_le_two_mul_geom hr0.le hr1 (by norm_num) hb12).2
  rw [hs1.tsum_add hs2, hsum0, norm_zero] at hlow
  have hf0 : f1 0 + f2 0 = 1 := by dsimp only [f1, f2]; norm_num
  rw [hf0, norm_one] at hlow
  have hbad : 2 * 2 * r / (1 - r) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

end Papers.arxiv_2510_21157
