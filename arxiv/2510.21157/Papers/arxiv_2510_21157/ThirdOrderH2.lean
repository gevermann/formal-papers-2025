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

public import Papers.arxiv_2510_21157.CompletedMuModular
public import Papers.arxiv_2510_21157.NewOmegaIdentity
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.Sqrt

/-!
# Completed Third-Order Component $h_2(\tau)$ and its $S$-Transformation

Formalization of Sections 3.1 and 3.2 of Frank Garvan and Avi Mukhopadhyay, *Transformation of
third order mock theta functions and new $q$-series identities* (`arXiv:2510.21157`), proved
under standard Lean axioms:

- Period integral representation of the Eichler integral of $g_2$ in terms of Zwegers'
  non-holomorphic series $R(-\tau/2 + 1/2; 3\tau)$.
- Holomorphic component formula expressing $f_2(\tau) = 2 q^{1/3} \omega(-q^{1/2})$ via a
  Dedekind $\eta$-quotient and the Appell–Lerch series $\mu(-3\tau/2 + 1/2, -\tau; 3\tau)$.
- Completed representation of $h_2(\tau)$ in terms of Zwegers' completed function
  $\widetilde{\mu}(-3\tau/2 + 1/2, -\tau; 3\tau)$, together with a counterexample at
  $\tau = i$ showing that the uncompleted $\mu(3\tau/2 + 1/2, \tau; 3\tau)$ formula as printed
  in the theorem statement does not hold.
- The modular $S$-transformation $-\frac{1}{\sqrt{-i\tau}} h_2(-1/\tau) = h_2(\tau)$ on the
  upper half-plane.

## Main declarations

* `Papers.arxiv_2510_21157.eichlerIntegral_g2_eq_zwegersR`: Eichler integral of $g_2$ via
  $R(-\tau/2 + 1/2; 3\tau)$.
* `Papers.arxiv_2510_21157.F2_eq_eta_sub_mu`: $f_2(\tau)$ as an $\eta$-quotient minus
  $4 q^{-1/24} \mu(-3\tau/2 + 1/2, -\tau; 3\tau)$.
* `Papers.arxiv_2510_21157.h2_eq_eta_sub_completedMu`: completed $h_2(\tau)$ formula via
  $\widetilde{\mu}(-3\tau/2 + 1/2, -\tau; 3\tau)$.
* `Papers.arxiv_2510_21157.h2_neg_one_div`: modular $S$-transformation
  $-(1 / \sqrt{-i\tau}) h_2(-1/\tau) = h_2(\tau)$.
* `Papers.arxiv_2510_21157.h2_thm_unrepaired_false`: counterexample at $\tau = i$ to the
  uncompleted printed formula for $h_2(\tau)$.

## Source correspondence

Corresponds to Sections 3.1 (`subsec:h2andmutilde`, `thm:h2thm`, `eq:h2mutilde`) and 3.2
(`subsec:transh2andomega`, `eq:3rdocomptrans`) of
`MockThetaWWatson.tex` (`arXiv:2510.21157`).

## Formalization Notes

In `thm:h2thm`, the displayed equation prints the uncompleted Appell–Lerch series
$\mu(3\tau/2 + 1/2, \tau; 3\tau)$ in place of $\widetilde{\mu}(-3\tau/2 + 1/2, -\tau; 3\tau)$,
which is derived in `eq:h2mutilde` of the proof. `h2_thm_unrepaired_false` refutes the printed
statement at $\tau = i$ using $h_2(i) = 0$.
-/

public section

open Complex MeasureTheory
open scoped Real ModularForm

namespace Papers.arxiv_2510_21157

/-! ### 1. Auxiliary Lemmas -/

private lemma norm_exp_pi_I_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp]
  have hre : (π * I * τ).re = -(π * τ.im) := by
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  rw [hre]
  exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])

private lemma norm_pow_lt_one_pos {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma zpow_ne_one_of_norm_lt_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k : ℤ}
    (hk : k ≠ 0) : q ^ k ≠ 1 := by
  intro heq
  have hnorm : ‖q‖ ^ k = 1 := by
    rw [← norm_zpow, heq, norm_one]
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  rcases lt_or_gt_of_ne hk with hklt | hkgt
  · have hpos : 0 < (-k).toNat := by omega
    have hlt : ‖q‖ ^ (-k).toNat < 1 := pow_lt_one₀ hqpos.le hq hpos.ne'
    have hinv : ‖q‖ ^ k = (‖q‖ ^ (-k).toNat)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]
      congr 1
      omega
    rw [hinv] at hnorm
    have hgt : 1 < (‖q‖ ^ (-k).toNat)⁻¹ := (one_lt_inv₀ (pow_pos hqpos _)).mpr hlt
    linarith
  · have hpos : 0 < k.toNat := by omega
    have hlt : ‖q‖ ^ k.toNat < 1 := pow_lt_one₀ hqpos.le hq hpos.ne'
    have hcast : ‖q‖ ^ k = ‖q‖ ^ k.toNat := by
      rw [← zpow_natCast]
      congr 1
      omega
    rw [hcast] at hnorm
    linarith

private lemma zpow_ne_neg_one_of_norm_lt_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k : ℤ}
    (hk : k ≠ 0) : q ^ k ≠ -1 := by
  intro heq
  have hsq : q ^ (2 * k) = 1 := by
    rw [mul_comm, zpow_mul, heq]
    norm_num
  exact zpow_ne_one_of_norm_lt_one hq0 hq (by omega) hsq

private lemma qPochhammerInf_neg_odd_eq_div {Q : ℂ} (hQ : ‖Q‖ < 1) :
    TauCeti.qPochhammerInf (-Q) (Q ^ 2) =
      eulerProd (Q ^ 2) ^ 2 / (eulerProd Q * eulerProd (Q ^ 4)) := by
  have hne1 := eulerProd_ne_zero hQ
  have hne2 := eulerProd_ne_zero (norm_pow_lt_one_pos hQ two_pos)
  have hne4 := eulerProd_ne_zero (norm_pow_lt_one_pos hQ (by decide : 0 < 4))
  have hsplit := QCalculus.qPochhammerInf_eq_mul_even_odd (-Q) (by simpa using hQ : ‖-Q‖ < 1)
  rw [neg_sq, show (-Q) * (-Q) = Q ^ 2 by ring, ← eulerProd_def (-Q),
    ← eulerProd_def (Q ^ 2), eulerProd_neg_eq hQ] at hsplit
  field_simp [hne1, hne2, hne4] at hsplit ⊢
  linear_combination -hsplit

private lemma jacobiThetaZwegers_tau_three_tau {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaZwegers τ (3 * τ) =
      -I * Complex.exp (-π * I * τ / 4) * eulerProd (Complex.exp (2 * π * I * τ)) := by
  have hτ3 : 0 < (3 * τ).im := by
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
    positivity
  set q : ℂ := Complex.exp (2 * π * I * τ)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one hτ
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq3_eq : Complex.exp (2 * π * I * (3 * τ)) = q ^ 3 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_pos hq (by decide : 0 < 3)
  rw [jacobiThetaZwegers_eq_mul_qTheta τ hτ3, hq3_eq,
    TauCeti.qTheta_eq_qPochhammerInf_mul hq3 q,
    show q ^ 3 * q⁻¹ = q ^ 2 by field_simp [hq0],
    show π * I * (3 * τ) / 4 - π * I * τ = -π * I * τ / 4 by ring]
  have hcube := QCalculus.qPochhammerInf_eq_mul_cube q hq
  rw [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring,
    ← eulerProd_def q, ← eulerProd_def (q ^ 3)] at hcube
  rw [mul_assoc (-I * Complex.exp (-π * I * τ / 4)),
    show eulerProd (q ^ 3) * (TauCeti.qPochhammerInf q (q ^ 3) *
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 3)) =
      TauCeti.qPochhammerInf q (q ^ 3) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 3) *
        eulerProd (q ^ 3) by ring,
    ← hcube]

private lemma summable_omega_split_term {τ : ℂ} (hτ : 0 < τ.im) (a b : ℤ) :
    Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * Complex.exp (π * I * τ) ^ (3 * n * (n + 1) + a * n + b) /
        (1 + Complex.exp (π * I * τ) ^ (6 * n + 3)) := by
  set s : ℂ := Complex.exp (π * I * τ)
  have hs0 : s ≠ 0 := Complex.exp_ne_zero _
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hs_lt : ‖s‖ < 1 := norm_exp_pi_I_lt_one hτ
  have hs_norm : ‖s‖ = Real.exp (-π * τ.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  set δ : ℝ := min (1 - ‖s‖ ^ 3) ((‖s‖ ^ 3)⁻¹ - 1)
  have hδ : 0 < δ := by
    have hlt3 : ‖s‖ ^ 3 < 1 := pow_lt_one₀ hs_pos.le hs_lt (by decide)
    have hinv3 : 1 < (‖s‖ ^ 3)⁻¹ := (one_lt_inv₀ (pow_pos hs_pos 3)).mpr hlt3
    exact lt_min (by linarith) (by linarith)
  have hlow : ∀ n : ℤ, δ ≤ ‖1 + s ^ (6 * n + 3)‖ := by
    intro n
    rcases le_or_gt 0 n with hn | hn
    · have hk : 3 ≤ (6 * n + 3).toNat := by omega
      have hcast : ‖s ^ (6 * n + 3)‖ = ‖s‖ ^ (6 * n + 3).toNat := by
        rw [norm_zpow, ← zpow_natCast]
        congr 1
        omega
      have hle : ‖s ^ (6 * n + 3)‖ ≤ ‖s‖ ^ 3 := by
        rw [hcast]
        exact pow_le_pow_of_le_one hs_pos.le hs_lt.le hk
      have htri : 1 - ‖s ^ (6 * n + 3)‖ ≤ ‖1 + s ^ (6 * n + 3)‖ := by
        have hsub := norm_sub_norm_le (1 : ℂ) (-(s ^ (6 * n + 3)))
        rw [norm_one, norm_neg, sub_neg_eq_add] at hsub
        exact hsub
      exact (min_le_left _ _).trans (by linarith)
    · have hk : 3 ≤ (-(6 * n + 3)).toNat := by omega
      have hcast : ‖s ^ (6 * n + 3)‖ = (‖s‖ ^ (-(6 * n + 3)).toNat)⁻¹ := by
        rw [norm_zpow, ← zpow_natCast, ← zpow_neg]
        congr 1
        omega
      have hle : ‖s‖ ^ (-(6 * n + 3)).toNat ≤ ‖s‖ ^ 3 :=
        pow_le_pow_of_le_one hs_pos.le hs_lt.le hk
      have hge : (‖s‖ ^ 3)⁻¹ ≤ ‖s ^ (6 * n + 3)‖ := by
        rw [hcast]
        exact inv_anti₀ (pow_pos hs_pos _) hle
      have htri : ‖s ^ (6 * n + 3)‖ - 1 ≤ ‖1 + s ^ (6 * n + 3)‖ := by
        have hsub := norm_sub_norm_le (s ^ (6 * n + 3)) (-1 : ℂ)
        rw [norm_neg, norm_one, sub_neg_eq_add, add_comm (s ^ (6 * n + 3)) 1] at hsub
        exact hsub
      exact (min_le_right _ _).trans (by linarith)
  set α : ℝ := ((3 + (a : ℝ)) / 6)
  set C : ℝ := δ⁻¹ * Real.exp (-π * τ.im * ((b : ℝ) - (3 + (a : ℝ)) ^ 2 / 12))
  have hsum_maj : Summable fun n : ℤ ↦
      C * Real.exp (-(3 * π * τ.im) * ((n : ℝ) + α) ^ 2) :=
    (summable_exp_neg_mul_int_add_sq (by nlinarith [Real.pi_pos] : 0 < 3 * π * τ.im) α).mul_left C
  refine hsum_maj.of_norm_bounded fun n ↦ ?_
  rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow, hs_norm,
    div_eq_inv_mul]
  have hrexp : Real.exp (-π * τ.im) ^ (3 * n * (n + 1) + a * n + b) =
      Real.exp (((3 * n * (n + 1) + a * n + b : ℤ) : ℝ) * (-π * τ.im)) := by
    rw [← Real.rpow_intCast, ← Real.exp_mul, mul_comm]
  have hinv_le : ‖1 + s ^ (6 * n + 3)‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (hlow n)
  have hexp_eq : ((3 * n * (n + 1) + a * n + b : ℤ) : ℝ) * (-π * τ.im) =
      (-π * τ.im * ((b : ℝ) - (3 + (a : ℝ)) ^ 2 / 12)) +
        (-(3 * π * τ.im) * ((n : ℝ) + α) ^ 2) := by
    dsimp only [α]
    push_cast
    ring
  rw [hrexp, hexp_eq, Real.exp_add]
  calc ‖1 + s ^ (6 * n + 3)‖⁻¹ *
        (Real.exp (-π * τ.im * ((b : ℝ) - (3 + (a : ℝ)) ^ 2 / 12)) *
          Real.exp (-(3 * π * τ.im) * ((n : ℝ) + α) ^ 2))
      ≤ δ⁻¹ * (Real.exp (-π * τ.im * ((b : ℝ) - (3 + (a : ℝ)) ^ 2 / 12)) *
          Real.exp (-(3 * π * τ.im) * ((n : ℝ) + α) ^ 2)) :=
        mul_le_mul_of_nonneg_right hinv_le (by positivity)
    _ = C * Real.exp (-(3 * π * τ.im) * ((n : ℝ) + α) ^ 2) := by
        dsimp only [C]
        ring

private lemma csqrt_neg_I_mul_pos {c : ℝ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    Complex.sqrt (-I * ((c : ℂ) * τ)) = (Real.sqrt c : ℂ) * Complex.sqrt (-I * τ) := by
  set x : ℂ := (Real.sqrt c : ℂ) * Complex.sqrt (-I * τ)
  set y : ℂ := Complex.sqrt (-I * ((c : ℂ) * τ))
  have hsq : x ^ 2 = y ^ 2 := by
    dsimp only [x, y]
    rw [mul_pow, Complex.sq_sqrt, Complex.sq_sqrt, ← ofReal_pow, Real.sq_sqrt hc.le]
    ring
  rcases mul_eq_zero.mp (by linear_combination hsq : (x - y) * (x + y) = 0) with hsub | hadd
  · exact (sub_eq_zero.mp hsub).symm
  · exfalso
    have hre_y : 0 < y.re :=
      (Complex.sqrt_re_pos_iff _).mpr (Complex.mem_slitPlane_iff.mpr (Or.inl (by
        simp only [neg_mul, neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_neg,
          mul_im, ofReal_re, ofReal_im, add_zero]
        positivity)))
    have hre_τ : 0 < (Complex.sqrt (-I * τ)).re :=
      (Complex.sqrt_re_pos_iff _).mpr (Complex.mem_slitPlane_iff.mpr (Or.inl (by
        simp only [neg_mul, neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_neg]
        exact hτ)))
    have hre_x : 0 < x.re := by
      dsimp only [x]
      rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      exact mul_pos (Real.sqrt_pos.mpr hc) hre_τ
    have hsum_re : (x + y).re = 0 := by rw [hadd, zero_re]
    rw [add_re] at hsum_re
    linarith

private lemma csqrt_neg_I_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : Complex.sqrt (-I * τ) ≠ 0 := by
  intro hz
  have hsq : -I * τ = 0 := by
    rw [← Complex.sq_sqrt (-I * τ), hz]
    ring
  have him : (-I * τ).re = 0 := by rw [hsq, zero_re]
  simp only [neg_mul, neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_neg] at him
  linarith

private lemma dedekindEta_ne_zero_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta τ ≠ 0 := by
  rw [dedekindEta_eq_exp_mul_eulerProd hτ]
  exact mul_ne_zero (Complex.exp_ne_zero _) (eulerProd_ne_zero (norm_exp_two_pi_I_lt_one hτ))

private lemma exp_pi_I_div_two_local : Complex.exp (π * I / 2) = I := by
  rw [show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-! ### 2. Eichler Integral of $g_2$ and Representation of $f_2(\tau)$ and $h_2(\tau)$ -/

/-- The Eichler period integral of $g_2$ expressed via Zwegers' non-holomorphic function
$R(-\tau/2 + 1/2; 3\tau)$ for $\tau \in \mathbb{H}$. -/
theorem eichlerIntegral_g2_eq_zwegersR {τ : ℂ} (hτ : 0 < τ.im) :
    eichlerIntegral g2 τ =
      -(1 / (Real.sqrt 3 : ℂ)) * Complex.exp (-2 * π * I * τ / 24) *
        zwegersR (-τ / 2 + 1 / 2) (3 * τ) := by
  have hg2_fun : g2 = fun z ↦ unaryTheta (1 / 3) 0 (3 * z) := funext g2_eq_unaryTheta
  have hτ3 : 0 < (3 * τ).im := by
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
    positivity
  have hthm := eichlerIntegral_unaryTheta_half_add (a := (-1 / 6 : ℝ))
    (by norm_num) (by norm_num) (-1 / 2 : ℝ) hτ3
  rw [show ((-1 / 6 : ℝ) : ℂ) + 1 / 2 = 1 / 3 by push_cast; ring,
    show ((-1 / 2 : ℝ) : ℂ) + 1 / 2 = 0 by push_cast; ring] at hthm
  rw [hg2_fun, eichlerIntegral_comp_three_mul (unaryTheta (1 / 3) 0) hτ, hthm]
  have hexp : -π * I * ((-1 / 6 : ℝ) : ℂ) ^ 2 * (3 * τ) +
      2 * π * I * ((-1 / 6 : ℝ) : ℂ) * 0 = -2 * π * I * τ / 24 := by
    push_cast
    ring
  have harg : ((-1 / 6 : ℝ) : ℂ) * (3 * τ) - ((-1 / 2 : ℝ) : ℂ) = -τ / 2 + 1 / 2 := by
    push_cast
    ring
  rw [hexp, harg]
  ring

/-- Holomorphic component identity expressing $f_2(\tau) = 2 q^{1/3} \omega(-q^{1/2})$ via a
Dedekind $\eta$-quotient and the Appell–Lerch series $\mu(-3\tau/2 + 1/2, -\tau; 3\tau)$ for
$\tau \in \mathbb{H}$. -/
theorem F2_eq_eta_sub_mu {τ : ℂ} (hτ : 0 < τ.im) :
    F2 τ =
      2 * (ModularForm.eta (6 * τ) ^ 2 * ModularForm.eta (3 * τ / 2) ^ 2 /
        (ModularForm.eta (3 * τ) ^ 2 * ModularForm.eta τ)) -
      4 * Complex.exp (-2 * π * I * τ / 24) *
        appellLerchMu (-3 * τ / 2 + 1 / 2) (-τ) (3 * τ) := by
  set s : ℂ := Complex.exp (π * I * τ)
  set q : ℂ := Complex.exp (2 * π * I * τ)
  have hs0 : s ≠ 0 := Complex.exp_ne_zero _
  have hns0 : -s ≠ 0 := neg_ne_zero.mpr hs0
  have hs_lt : ‖s‖ < 1 := norm_exp_pi_I_lt_one hτ
  have hns_lt : ‖-s‖ < 1 := by simpa using hs_lt
  have hs2 : s ^ 2 = q := by
    dsimp only [s, q]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq_lt : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one hτ
  have hns_odd : ∀ n : ℤ, (-s) ^ (2 * n + 1) ≠ 1 :=
    fun n ↦ zpow_ne_one_of_norm_lt_one hns0 hns_lt (by omega)
  have hwat := watson_omega_identity hns0 hns_lt hns_odd
  rw [neg_sq, hs2] at hwat
  let T0 : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * s ^ (3 * n * (n + 1)) / (1 + s ^ (6 * n + 3))
  let T1 : ℤ → ℂ := fun n ↦
    (-1 : ℂ) ^ n * s ^ (3 * n * (n + 1) + 2 * n + 1) / (1 + s ^ (6 * n + 3))
  let T2 : ℤ → ℂ := fun n ↦
    (-1 : ℂ) ^ n * s ^ (3 * n * (n + 1) + 4 * n + 2) / (1 + s ^ (6 * n + 3))
  have hT0_sum : Summable T0 := by
    simpa [T0, s] using summable_omega_split_term hτ 0 0
  have hT1_sum : Summable T1 := by
    simpa [T1, s, add_assoc] using summable_omega_split_term hτ 2 1
  have hT2_sum : Summable T2 := by
    simpa [T2, s, add_assoc] using summable_omega_split_term hτ 4 2
  have hsplit_term : ∀ n : ℤ,
      (-1 : ℂ) ^ n * (-s) ^ (3 * n * (n + 1)) / (1 - (-s) ^ (2 * n + 1)) =
        T0 n - T1 n + T2 n := by
    intro n
    have heven : Even (3 * n * (n + 1)) := by
      obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
      exact ⟨3 * k, by linear_combination 3 * hk⟩
    have hnum_eq : (-s) ^ (3 * n * (n + 1)) = s ^ (3 * n * (n + 1)) := by
      obtain ⟨k, hk⟩ := heven
      have hk2 : 3 * n * (n + 1) = 2 * k := by omega
      rw [hk2, zpow_mul, zpow_mul, zpow_two, zpow_two, neg_mul_neg]
    have hden_odd : (-s) ^ (2 * n + 1) = -(s ^ (2 * n + 1)) := by
      rw [zpow_add₀ hns0, zpow_add₀ hs0, zpow_one, zpow_one, zpow_mul, zpow_mul,
        zpow_two, zpow_two, neg_mul_neg]
      ring
    have h1_ne : 1 + s ^ (2 * n + 1) ≠ 0 := by
      intro hzero
      exact zpow_ne_neg_one_of_norm_lt_one hs0 hs_lt (k := 2 * n + 1) (by omega)
        (by linear_combination hzero)
    have h3_ne : 1 + s ^ (6 * n + 3) ≠ 0 := by
      intro hzero
      exact zpow_ne_neg_one_of_norm_lt_one hs0 hs_lt (k := 6 * n + 3) (by omega)
        (by linear_combination hzero)
    have hcube_fac : (1 + s ^ (2 * n + 1)) * (1 - s ^ (2 * n + 1) + s ^ (4 * n + 2)) =
        1 + s ^ (6 * n + 3) := by
      have hp2 : s ^ (2 * n + 1) * s ^ (2 * n + 1) = s ^ (4 * n + 2) := by
        rw [← zpow_add₀ hs0]
        congr 1
        omega
      have hp3 : s ^ (2 * n + 1) * s ^ (4 * n + 2) = s ^ (6 * n + 3) := by
        rw [← zpow_add₀ hs0]
        congr 1
        omega
      linear_combination -hp2 + hp3
    have hpow1 : s ^ (3 * n * (n + 1)) * s ^ (2 * n + 1) = s ^ (3 * n * (n + 1) + 2 * n + 1) := by
      rw [← zpow_add₀ hs0]
      congr 1
      omega
    have hpow2 : s ^ (3 * n * (n + 1)) * s ^ (4 * n + 2) = s ^ (3 * n * (n + 1) + 4 * n + 2) := by
      rw [← zpow_add₀ hs0]
      congr 1
      omega
    rw [hnum_eq, hden_odd, sub_neg_eq_add]
    dsimp only [T0, T1, T2]
    field_simp [h1_ne, h3_ne]
    rw [← hcube_fac, ← hpow1, ← hpow2]
    ring
  have hsum_split :
      (∑' n : ℤ, (-1 : ℂ) ^ n * (-s) ^ (3 * n * (n + 1)) / (1 - (-s) ^ (2 * n + 1))) =
        (∑' n : ℤ, T0 n) - (∑' n : ℤ, T1 n) + (∑' n : ℤ, T2 n) := by
    rw [tsum_congr hsplit_term, (hT0_sum.sub hT1_sum).tsum_add hT2_sum, hT0_sum.tsum_sub hT1_sum]
  -- Evaluate the first sum `∑' n, T0 n` using `crank_generating_identity` at `Q = s^6`, `z = -s^3`.
  have hT0_eq :
      (∑' n : ℤ, T0 n) =
        eulerProd (s ^ 12) ^ 2 * eulerProd (s ^ 3) ^ 2 / eulerProd (s ^ 6) ^ 2 := by
    have hs3_lt : ‖s ^ 3‖ < 1 := norm_pow_lt_one_pos hs_lt (by decide : 0 < 3)
    have hs6_lt : ‖s ^ 6‖ < 1 := norm_pow_lt_one_pos hs_lt (by decide : 0 < 6)
    have hs12_lt : ‖s ^ 12‖ < 1 := norm_pow_lt_one_pos hs_lt (by decide : 0 < 12)
    have hs3_0 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs0
    have hs6_0 : s ^ 6 ≠ 0 := pow_ne_zero 6 hs0
    have hzq : ∀ n : ℤ, (-s ^ 3) * (s ^ 6) ^ n ≠ 1 := by
      intro n heq
      have hrew : (-s ^ 3) * (s ^ 6) ^ n = -(s ^ (6 * n + 3)) := by
        rw [← zpow_natCast s 3, ← zpow_natCast s 6, ← zpow_mul, neg_mul, ← zpow_add₀ hs0]
        congr 2
        omega
      rw [hrew] at heq
      exact zpow_ne_neg_one_of_norm_lt_one hs0 hs_lt (k := 6 * n + 3) (by omega)
        (by linear_combination -heq)
    have hcrank := crank_generating_identity (q := s ^ 6) (z := -s ^ 3) hs6_0 hs6_lt
      (neg_ne_zero.mpr hs3_0) hzq
    have hsum_eq :
        (∑' n : ℤ, (-1 : ℂ) ^ n * (s ^ 6) ^ (n * (n + 1) / 2) / (1 - -s ^ 3 * (s ^ 6) ^ n)) =
          ∑' n : ℤ, T0 n := by
      refine tsum_congr fun n ↦ ?_
      dsimp only [T0]
      obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
      have hdiv : n * (n + 1) / 2 = k := by omega
      have hp1 : (s ^ 6) ^ (n * (n + 1) / 2) = s ^ (3 * n * (n + 1)) := by
        rw [hdiv, ← zpow_natCast s 6, ← zpow_mul]
        congr 1
        linear_combination -3 * hk
      have hp2 : -s ^ 3 * (s ^ 6) ^ n = -(s ^ (6 * n + 3)) := by
        rw [← zpow_natCast s 3, ← zpow_natCast s 6, ← zpow_mul, neg_mul, ← zpow_add₀ hs0]
        congr 2
        omega
      rw [hp1, hp2, sub_neg_eq_add]
    rw [hsum_eq] at hcrank
    have h9 : -s ^ 3 * s ^ 6 = -s ^ 9 := by ring
    have hshift : (1 - -s ^ 3) * TauCeti.qPochhammerInf (-s ^ 9) (s ^ 6) =
        TauCeti.qPochhammerInf (-s ^ 3) (s ^ 6) := by
      rw [← h9]
      exact (TauCeti.qPochhammerInf_eq_mul_shift hs6_lt (-s ^ 3)).symm
    have hinv_z : (-s ^ 3)⁻¹ * s ^ 6 = -s ^ 3 := by
      field_simp [hs3_0]
    have hpoch_odd : TauCeti.qPochhammerInf (-s ^ 3) (s ^ 6) =
        eulerProd (s ^ 6) ^ 2 / (eulerProd (s ^ 3) * eulerProd (s ^ 12)) := by
      have hodd := qPochhammerInf_neg_odd_eq_div (Q := s ^ 3) hs3_lt
      rw [show (s ^ 3) ^ 2 = s ^ 6 by ring, show (s ^ 3) ^ 4 = s ^ 12 by ring] at hodd
      exact hodd
    have hpoch_ne : TauCeti.qPochhammerInf (-s ^ 3) (s ^ 6) ≠ 0 := by
      rw [hpoch_odd]
      exact div_ne_zero (pow_ne_zero 2 (eulerProd_ne_zero hs6_lt))
        (mul_ne_zero (eulerProd_ne_zero hs3_lt) (eulerProd_ne_zero hs12_lt))
    have hp1_ne : TauCeti.qPochhammerInf (-s ^ 9) (s ^ 6) ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hshift
      exact hpoch_ne hshift.symm
    have he6_ne := eulerProd_ne_zero hs6_lt
    have he3_ne := eulerProd_ne_zero hs3_lt
    have he12_ne := eulerProd_ne_zero hs12_lt
    rw [hinv_z, h9] at hcrank
    have hT0_poch : (∑' n : ℤ, T0 n) =
        eulerProd (s ^ 6) ^ 2 / TauCeti.qPochhammerInf (-s ^ 3) (s ^ 6) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hpoch_ne)]
      rw [div_eq_iff (mul_ne_zero hp1_ne hpoch_ne)] at hcrank
      have hcrank' := congrArg (· * eulerProd (s ^ 6)) hcrank
      have hmul : eulerProd (s ^ 6) ^ 2 =
          ((1 - -s ^ 3) * TauCeti.qPochhammerInf (-s ^ 9) (s ^ 6)) *
            TauCeti.qPochhammerInf (-s ^ 3) (s ^ 6) * ∑' n : ℤ, T0 n := by
        field_simp [he6_ne] at hcrank'
        linear_combination hcrank'
      rw [hshift] at hmul
      linear_combination -hmul
    rw [hT0_poch, hpoch_odd]
    field_simp [he6_ne, he3_ne, he12_ne]
  -- Combine `-∑' n, T1 n + ∑' n, T2 n` via `n ↦ -n` in `T1` and `n ↦ n - 1` in `T2`.
  let M : ℤ → ℂ := fun n ↦
    (-1 : ℂ) ^ n * s ^ (3 * n * (n + 1) - 2 * n) / (1 + s ^ (6 * n - 3))
  have hT1_eq : (∑' n : ℤ, T1 n) = s ^ (-2 : ℤ) * ∑' n : ℤ, M n := by
    rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [T1, M, Equiv.neg_apply]
    have hsign : (-1 : ℂ) ^ (-n : ℤ) = (-1 : ℂ) ^ n := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hden_eq : 1 + s ^ (6 * (-n) + 3) = s ^ (-(6 * n - 3)) * (1 + s ^ (6 * n - 3)) := by
      rw [mul_add, mul_one, ← zpow_add₀ hs0, neg_add_cancel, zpow_zero, add_comm (1 : ℂ)]
      congr 2
      omega
    have hden_ne : 1 + s ^ (6 * n - 3) ≠ 0 := by
      intro hzero
      exact zpow_ne_neg_one_of_norm_lt_one hs0 hs_lt (k := 6 * n - 3) (by omega)
        (by linear_combination hzero)
    have hpow_ne : s ^ (-(6 * n - 3)) ≠ 0 := zpow_ne_zero _ hs0
    have hnum_eq : s ^ (3 * (-n) * (-n + 1) + 2 * (-n) + 1) =
        s ^ (-2 : ℤ) * s ^ (3 * n * (n + 1) - 2 * n) * s ^ (-(6 * n - 3)) := by
      rw [← zpow_add₀ hs0, ← zpow_add₀ hs0]
      congr 1
      ring
    rw [hsign, hden_eq, hnum_eq]
    field_simp [hden_ne, hpow_ne]
  have hT2_eq : (∑' n : ℤ, T2 n) = -(s ^ (-2 : ℤ) * ∑' n : ℤ, M n) := by
    rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq, ← neg_mul, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [T2, M, Equiv.coe_addRight]
    have hsign : (-1 : ℂ) ^ (n + -1 : ℤ) = -((-1 : ℂ) ^ n) := by
      rw [zpow_add₀ (by norm_num), zpow_neg_one]
      ring
    have hnum_eq : s ^ (3 * (n + -1) * (n + -1 + 1) + 4 * (n + -1) + 2) =
        s ^ (-2 : ℤ) * s ^ (3 * n * (n + 1) - 2 * n) := by
      rw [← zpow_add₀ hs0]
      congr 1
      ring
    have hden_eq : 6 * (n + -1) + 3 = 6 * n - 3 := by omega
    rw [hsign, hnum_eq, hden_eq]
    ring
  -- Express `appellLerchMu (-3*τ/2 + 1/2) (-τ) (3*τ)` via `M`.
  have hmu_eq :
      -4 * Complex.exp (-2 * π * I * τ / 24) *
          appellLerchMu (-3 * τ / 2 + 1 / 2) (-τ) (3 * τ) =
        -4 * Complex.exp (2 * π * I * τ / 3) * (1 / eulerProd q) *
          (s ^ (-2 : ℤ) * ∑' n : ℤ, M n) := by
    rw [appellLerchMu_def, jacobiThetaZwegers_neg, jacobiThetaZwegers_tau_three_tau hτ]
    have hM_eq :
        (∑' n : ℤ, (-1 : ℂ) ^ n *
            Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (3 * τ) + 2 * π * I * n * (-τ)) /
            (1 - Complex.exp (2 * π * I * n * (3 * τ) + 2 * π * I * (-3 * τ / 2 + 1 / 2)))) =
          ∑' n : ℤ, M n := by
      refine tsum_congr fun n ↦ ?_
      dsimp only [M, s]
      have hnum : Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (3 * τ) + 2 * π * I * n * (-τ)) =
          Complex.exp (π * I * τ) ^ (3 * n * (n + 1) - 2 * n) := by
        rw [← Complex.exp_int_mul]
        congr 1
        push_cast
        ring
      have hden : 1 - Complex.exp (2 * π * I * n * (3 * τ) + 2 * π * I * (-3 * τ / 2 + 1 / 2)) =
          1 + Complex.exp (π * I * τ) ^ (6 * n - 3) := by
        have hexp : 2 * π * I * n * (3 * τ) + 2 * π * I * (-3 * τ / 2 + 1 / 2) =
            ((6 * n - 3 : ℤ) : ℂ) * (π * I * τ) + π * I := by
          push_cast
          ring
        rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul]
        ring
      rw [hnum, hden]
    rw [hM_eq]
    have hpre_u : Complex.exp (π * I * (-3 * τ / 2 + 1 / 2)) =
        I * Complex.exp (-3 * π * I * τ / 2) := by
      rw [show π * I * (-3 * τ / 2 + 1 / 2) = π * I / 2 + (-3 * π * I * τ / 2) by ring,
        Complex.exp_add, exp_pi_I_div_two_local]
    have hs_neg2 : s ^ (-2 : ℤ) = Complex.exp (-2 * π * I * τ) := by
      dsimp only [s]
      rw [← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    have heq_ne : eulerProd q ≠ 0 := eulerProd_ne_zero hq_lt
    rw [hpre_u, hs_neg2]
    set e1 : ℂ := Complex.exp (-2 * π * I * τ / 24)
    set e2 : ℂ := Complex.exp (-3 * π * I * τ / 2)
    set e3 : ℂ := Complex.exp (2 * π * I * τ / 3)
    set e4 : ℂ := Complex.exp (-2 * π * I * τ)
    set e5 : ℂ := Complex.exp (-π * I * τ / 4)
    have he5_ne : e5 ≠ 0 := Complex.exp_ne_zero _
    have hexp_lhs : e1 * e2 = e3 * e4 * e5 := by
      dsimp only [e1, e2, e3, e4, e5]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    have hpre : -4 * e1 * (I * e2 / -(-I * e5 * eulerProd q)) =
        -4 * e3 * (1 / eulerProd q) * e4 := by
      field_simp [heq_ne, he5_ne, I_ne_zero]
      linear_combination -hexp_lhs
    change -4 * e1 * (I * e2 / -(-I * e5 * eulerProd q) * ∑' n : ℤ, M n) =
      -4 * e3 * (1 / eulerProd q) * (e4 * ∑' n : ℤ, M n)
    calc -4 * e1 * (I * e2 / -(-I * e5 * eulerProd q) * ∑' n : ℤ, M n)
        = (-4 * e1 * (I * e2 / -(-I * e5 * eulerProd q))) * ∑' n : ℤ, M n := by ring
      _ = (-4 * e3 * (1 / eulerProd q) * e4) * ∑' n : ℤ, M n := by rw [hpre]
      _ = _ := by ring
  -- Rewrite the eta-quotient in terms of Euler products at `s^12, s^3, s^6, s^2 = q`.
  have heta_eq :
      2 * (ModularForm.eta (6 * τ) ^ 2 * ModularForm.eta (3 * τ / 2) ^ 2 /
          (ModularForm.eta (3 * τ) ^ 2 * ModularForm.eta τ)) =
        2 * Complex.exp (2 * π * I * τ / 3) *
          (1 / eulerProd q *
            (eulerProd (s ^ 12) ^ 2 * eulerProd (s ^ 3) ^ 2 / eulerProd (s ^ 6) ^ 2)) := by
    have h6 : 0 < (6 * τ).im := by
      simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; positivity
    have h32 : 0 < (3 * τ / 2).im := by
      simp only [div_ofNat_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; positivity
    have h3 : 0 < (3 * τ).im := by
      simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; positivity
    rw [dedekindEta_eq_exp_mul_eulerProd h6, dedekindEta_eq_exp_mul_eulerProd h32,
      dedekindEta_eq_exp_mul_eulerProd h3, dedekindEta_eq_exp_mul_eulerProd hτ]
    have hp12 : Complex.exp (2 * π * I * (6 * τ)) = s ^ 12 := by
      dsimp only [s]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hp3 : Complex.exp (2 * π * I * (3 * τ / 2)) = s ^ 3 := by
      dsimp only [s]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hp6 : Complex.exp (2 * π * I * (3 * τ)) = s ^ 6 := by
      dsimp only [s]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hp12, hp3, hp6]
    set ea : ℂ := Complex.exp (2 * π * I * (6 * τ) / 24)
    set eb : ℂ := Complex.exp (2 * π * I * (3 * τ / 2) / 24)
    set ec : ℂ := Complex.exp (2 * π * I * (3 * τ) / 24)
    set ed : ℂ := Complex.exp (2 * π * I * τ / 24)
    set ee : ℂ := Complex.exp (2 * π * I * τ / 3)
    have hexp_fac : ea ^ 2 * eb ^ 2 = ee * (ec ^ 2 * ed) := by
      dsimp only [ea, eb, ec, ed, ee]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hs6_ne := eulerProd_ne_zero (norm_pow_lt_one_pos hs_lt (by decide : 0 < 6))
    have hq_ne := eulerProd_ne_zero hq_lt
    have hec_ne : ec ≠ 0 := Complex.exp_ne_zero _
    have hed_ne : ed ≠ 0 := Complex.exp_ne_zero _
    change 2 * ((ea * eulerProd (s ^ 12)) ^ 2 * (eb * eulerProd (s ^ 3)) ^ 2 /
        ((ec * eulerProd (s ^ 6)) ^ 2 * (ed * eulerProd q))) =
      2 * ee * (1 / eulerProd q *
        (eulerProd (s ^ 12) ^ 2 * eulerProd (s ^ 3) ^ 2 / eulerProd (s ^ 6) ^ 2))
    field_simp [hs6_ne, hq_ne, hec_ne, hed_ne]
    linear_combination eulerProd (s ^ 12) ^ 2 * eulerProd (s ^ 3) ^ 2 * hexp_fac
  -- Assemble `F2 τ`.
  rw [F2_def, hwat, hsum_split, hT0_eq, hT1_eq, hT2_eq, heta_eq]
  linear_combination -hmu_eq

/-- Completed representation of $h_2(\tau)$ via a Dedekind $\eta$-quotient and Zwegers' completed
Appell–Lerch function $\widetilde{\mu}(-3\tau/2 + 1/2, -\tau; 3\tau)$ for $\tau \in \mathbb{H}$. -/
theorem h2_eq_eta_sub_completedMu {τ : ℂ} (hτ : 0 < τ.im) :
    h2 τ =
      2 * (ModularForm.eta (6 * τ) ^ 2 * ModularForm.eta (3 * τ / 2) ^ 2 /
        (ModularForm.eta (3 * τ) ^ 2 * ModularForm.eta τ)) -
      4 * Complex.exp (-2 * π * I * τ / 24) *
        completedMu (-3 * τ / 2 + 1 / 2) (-τ) (3 * τ) := by
  have hsq3 : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [h2_def, F2_eq_eta_sub_mu hτ, G2_def, eichlerIntegral_g2_eq_zwegersR hτ, completedMu_def,
    show -3 * τ / 2 + 1 / 2 - -τ = -τ / 2 + 1 / 2 by ring]
  field_simp [hsq3]
  ring

/-! ### 3. Modular $S$-Transformation of $h_2(\tau)$ -/

/-- Modular $S$-transformation of Zwegers' third-order completed mock modular component $h_2$:
$-(1 / \sqrt{-i\tau}) h_2(-1/\tau) = h_2(\tau)$ for $\tau \in \mathbb{H}$. -/
theorem h2_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    -(1 / Complex.sqrt (-I * τ)) * h2 (-1 / τ) = h2 τ := by
  have hτ_ne : τ ≠ 0 := fun hzero ↦ by rw [hzero, zero_im] at hτ; exact lt_irrefl 0 hτ
  have hinv_im : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have hτ6_im : 0 < (τ / 6).im := by rw [div_ofNat_im]; positivity
  have hτ3_im : 0 < (τ / 3).im := by rw [div_ofNat_im]; positivity
  have h2τ3_im : 0 < (2 * τ / 3).im := by
    rw [div_ofNat_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
    positivity
  have hsq_ne : Complex.sqrt (-I * τ) ≠ 0 := csqrt_neg_I_ne_zero hτ
  have hsq3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  -- Step 1: Transform the four Dedekind eta factors in `h2 (-1 / τ)`.
  have heta_trans :
      2 * (ModularForm.eta (6 * (-1 / τ)) ^ 2 * ModularForm.eta (3 * (-1 / τ) / 2) ^ 2 /
          (ModularForm.eta (3 * (-1 / τ)) ^ 2 * ModularForm.eta (-1 / τ))) =
        (2 / 3 : ℂ) * Complex.sqrt (-I * τ) *
          (ModularForm.eta (τ / 6) ^ 2 * ModularForm.eta (2 * τ / 3) ^ 2 /
            (ModularForm.eta (τ / 3) ^ 2 * ModularForm.eta τ)) := by
    have he6 : ModularForm.eta (6 * (-1 / τ)) =
        (Real.sqrt (1 / 6) : ℂ) * Complex.sqrt (-I * τ) * ModularForm.eta (τ / 6) := by
      rw [show 6 * (-1 / τ) = -1 / (τ / 6) by field_simp [hτ_ne],
        dedekindEta_neg_one_div hτ6_im,
        show -I * (τ / 6) = -I * (((1 / 6 : ℝ) : ℂ) * τ) by push_cast; ring,
        csqrt_neg_I_mul_pos (by norm_num : (0 : ℝ) < 1 / 6) hτ]
    have he32 : ModularForm.eta (3 * (-1 / τ) / 2) =
        (Real.sqrt (2 / 3) : ℂ) * Complex.sqrt (-I * τ) * ModularForm.eta (2 * τ / 3) := by
      rw [show 3 * (-1 / τ) / 2 = -1 / (2 * τ / 3) by field_simp [hτ_ne],
        dedekindEta_neg_one_div h2τ3_im,
        show -I * (2 * τ / 3) = -I * (((2 / 3 : ℝ) : ℂ) * τ) by push_cast; ring,
        csqrt_neg_I_mul_pos (by norm_num : (0 : ℝ) < 2 / 3) hτ]
    have he3 : ModularForm.eta (3 * (-1 / τ)) =
        (Real.sqrt (1 / 3) : ℂ) * Complex.sqrt (-I * τ) * ModularForm.eta (τ / 3) := by
      rw [show 3 * (-1 / τ) = -1 / (τ / 3) by field_simp [hτ_ne],
        dedekindEta_neg_one_div hτ3_im,
        show -I * (τ / 3) = -I * (((1 / 3 : ℝ) : ℂ) * τ) by push_cast; ring,
        csqrt_neg_I_mul_pos (by norm_num : (0 : ℝ) < 1 / 3) hτ]
    have he1 : ModularForm.eta (-1 / τ) = Complex.sqrt (-I * τ) * ModularForm.eta τ :=
      dedekindEta_neg_one_div hτ
    rw [he6, he32, he3, he1]
    have hsq16 : (Real.sqrt (1 / 6) : ℂ) ^ 2 = 1 / 6 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    have hsq23 : (Real.sqrt (2 / 3) : ℂ) ^ 2 = 2 / 3 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    have hsq13 : (Real.sqrt (1 / 3) : ℂ) ^ 2 = 1 / 3 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    have he3_ne := dedekindEta_ne_zero_of_im_pos hτ3_im
    have he1_ne := dedekindEta_ne_zero_of_im_pos hτ
    have hsq13_ne : (Real.sqrt (1 / 3) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    field_simp [hsq_ne, hsq13_ne, he3_ne, he1_ne]
    rw [hsq16, hsq23, hsq13]
    ring
  -- Step 2: Transform `completedMu` via `completedMu_neg_one_div` at `τ / 3`.
  have hu_nlat : ∀ m l : ℤ, τ / 6 + 1 / 2 ≠ (m : ℂ) * (τ / 3) + (l : ℂ) := by
    intro m l heq
    have him := congrArg Complex.im heq
    simp only [add_im, div_ofNat_im, one_im, zero_div, add_zero, mul_im, intCast_re, intCast_im,
      zero_mul] at him
    have h2m : (1 : ℝ) = 2 * (m : ℝ) := by
      have : (1 - 2 * (m : ℝ)) * τ.im = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hτ.ne')
    have h2mZ : (1 : ℤ) = 2 * m := by exact_mod_cast h2m
    omega
  have hv_nlat : ∀ m l : ℤ, (1 / 3 : ℂ) ≠ (m : ℂ) * (τ / 3) + (l : ℂ) := by
    intro m l heq
    have him := congrArg Complex.im heq
    simp only [div_ofNat_im, one_im, zero_div, add_im, mul_im, intCast_re, intCast_im, zero_mul,
      add_zero] at him
    have hm0 : m = 0 := by
      have hmR : (m : ℝ) = 0 := by
        have : (m : ℝ) * (τ.im / 3) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right (by positivity)
      exact_mod_cast hmR
    subst hm0
    have hre := congrArg Complex.re heq
    simp only [div_ofNat_re, one_re, Int.cast_zero, zero_mul, zero_add, intCast_re] at hre
    have h3l : (1 : ℝ) = 3 * (l : ℝ) := by linarith
    have h3lZ : (1 : ℤ) = 3 * l := by exact_mod_cast h3l
    omega
  have hmu_trans :
      -4 * Complex.exp (-2 * π * I * (-1 / τ) / 24) *
          completedMu (-3 * (-1 / τ) / 2 + 1 / 2) (-(-1 / τ)) (3 * (-1 / τ)) =
        (4 / (Real.sqrt 3 : ℂ)) * Complex.sqrt (-I * τ) *
          Complex.exp (-π * I * τ / 12 - π * I / 6) *
          completedMu (τ / 6 + 1 / 2) (1 / 3) (τ / 3) := by
    have hS := completedMu_neg_one_div hτ3_im hu_nlat hv_nlat
    rw [show (τ / 6 + 1 / 2) / (τ / 3) = -3 * (-1 / τ) / 2 + 1 / 2 by field_simp [hτ_ne]; ring,
      show (1 / 3 : ℂ) / (τ / 3) = -(-1 / τ) by field_simp [hτ_ne],
      show -1 / (τ / 3) = 3 * (-1 / τ) by field_simp [hτ_ne]] at hS
    have hsq3_fac : Complex.sqrt (-I * (τ / 3)) =
        (1 / (Real.sqrt 3 : ℂ)) * Complex.sqrt (-I * τ) := by
      rw [show -I * (τ / 3) = -I * (((1 / 3 : ℝ) : ℂ) * τ) by push_cast; ring,
        csqrt_neg_I_mul_pos (by norm_num : (0 : ℝ) < 1 / 3) hτ,
        Real.sqrt_div (by norm_num), Real.sqrt_one, ofReal_div, ofReal_one]
    have hexp_comb :
        Complex.exp (-2 * π * I * (-1 / τ) / 24) *
            Complex.exp (-π * I * (τ / 6 + 1 / 2 - 1 / 3) ^ 2 / (τ / 3)) =
          Complex.exp (-π * I * τ / 12 - π * I / 6) := by
      rw [← Complex.exp_add]
      congr 1
      field_simp [hτ_ne]
      ring
    rw [hS, hsq3_fac]
    linear_combination 4 * (1 / (Real.sqrt 3 : ℂ)) * Complex.sqrt (-I * τ) *
      completedMu (τ / 6 + 1 / 2) (1 / 3) (τ / 3) * hexp_comb
  -- Step 3: Rewrite `zwegersR` via `zwegersR_neg_half_div_two_sub (1/6)` into `-2i/√3 - G2 τ`.
  have hR_trans :
      -(2 * I / (Real.sqrt 3 : ℂ)) * Complex.exp (-π * I * τ / 12 - π * I / 6) *
          zwegersR (τ / 6 + 1 / 6) (τ / 3) =
        -2 * I / (Real.sqrt 3 : ℂ) - G2 τ := by
    have hRneg : zwegersR (τ / 6 + 1 / 6) (τ / 3) =
        zwegersR (-(τ / 3) / 2 - ((1 / 6 : ℝ) : ℂ)) (τ / 3) := by
      rw [← zwegersR_neg _ hτ3_im]
      congr 1
      push_cast
      ring
    rw [hRneg, zwegersR_neg_half_div_two_sub (1 / 6 : ℝ) hτ3_im]
    have hexp1 : Complex.exp (-π * I * τ / 12 - π * I / 6) *
        Complex.exp (π * I * (τ / 3) / 4 + π * I * ((1 / 6 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : -π * I * τ / 12 - π * I / 6 + (π * I * (τ / 3) / 4 + π * I * ((1 / 6 : ℝ) : ℂ)) =
          0 := by push_cast; ring
      rw [this, Complex.exp_zero]
    have hexp2 : Complex.exp (-π * I * τ / 12 - π * I / 6) *
        Complex.exp (π * I * (τ / 3) / 4 + π * I * (((1 / 6 : ℝ) : ℂ) + 1 / 2)) = I := by
      rw [← Complex.exp_add]
      have : -π * I * τ / 12 - π * I / 6 +
          (π * I * (τ / 3) / 4 + π * I * (((1 / 6 : ℝ) : ℂ) + 1 / 2)) = π * I / 2 := by
        push_cast; ring
      rw [this, exp_pi_I_div_two_local]
    have heich : eichlerIntegral (unaryTheta 0 (((1 / 6 : ℝ) : ℂ) + 1 / 2)) (τ / 3) =
        -3 * I * eichlerIntegral g2 τ := by
      have hcast : (((1 / 6 : ℝ) : ℂ) + 1 / 2) = 2 / 3 := by push_cast; ring
      rw [hcast]
      have hsc := eichlerIntegral_comp_div_three (unaryTheta 0 (2 / 3)) hτ
      have hcongr : eichlerIntegral (fun z ↦ unaryTheta 0 (2 / 3) (z / 3)) τ =
          -I * 3 * (Real.sqrt 3 : ℂ) * eichlerIntegral g2 τ := by
        rw [eichlerIntegral_def, eichlerIntegral_def, mul_left_comm (-I * 3 * (Real.sqrt 3 : ℂ)) I,
          ← MeasureTheory.integral_const_mul (-I * 3 * (Real.sqrt 3 : ℂ))]
        congr 1
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun (v : ℝ) hv ↦ ?_
        have hzv : 0 < (-τ + I * (v : ℂ)).im := by
          simp only [Set.mem_Ioi] at hv
          simp only [add_im, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, one_mul, mul_zero]
          linarith
        rw [unaryTheta_zero_two_thirds_div_three hzv]
        ring
      rw [hcongr] at hsc
      exact mul_left_cancel₀ hsq3_ne (by linear_combination -hsc)
    rw [mul_sub, mul_assoc (-(2 * I / (Real.sqrt 3 : ℂ))), hexp1, mul_one,
      mul_assoc (-(2 * I / (Real.sqrt 3 : ℂ))), ← mul_assoc (Complex.exp _), hexp2, heich, G2_def]
    have hsq3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hcancel : -(2 * I / (Real.sqrt 3 : ℂ)) * (I * (-3 * I * eichlerIntegral g2 τ)) =
        -2 * I * (Real.sqrt 3 : ℂ) * eichlerIntegral g2 τ := by
      have hI2 : I * (-3 * I * eichlerIntegral g2 τ) = 3 * eichlerIntegral g2 τ := by
        linear_combination -3 * eichlerIntegral g2 τ * I_sq
      rw [hI2, ← hsq3_sq]
      field_simp [hsq3_ne]
    linear_combination -hcancel
  -- Step 4: Assemble all pieces and apply `new_omega_identity_mu_div_six hτ`.
  have homega := new_omega_identity_mu_div_six hτ
  rw [← F2_def] at homega
  have hneg_mu :
      -(4 * Complex.exp (-2 * π * I * (-1 / τ) / 24) *
          completedMu (-3 * (-1 / τ) / 2 + 1 / 2) (-(-1 / τ)) (3 * (-1 / τ))) =
        (4 / (Real.sqrt 3 : ℂ)) * Complex.sqrt (-I * τ) *
          Complex.exp (-π * I * τ / 12 - π * I / 6) *
          completedMu (τ / 6 + 1 / 2) (1 / 3) (τ / 3) := by
    simpa [neg_mul] using hmu_trans
  rw [h2_eq_eta_sub_completedMu hinv_im, heta_trans, sub_eq_add_neg, hneg_mu, completedMu_def,
    show τ / 6 + 1 / 2 - 1 / 3 = τ / 6 + 1 / 6 by ring]
  have hstep :
      -(1 / Complex.sqrt (-I * τ)) *
          ((2 / 3 : ℂ) * Complex.sqrt (-I * τ) *
              (ModularForm.eta (τ / 6) ^ 2 * ModularForm.eta (2 * τ / 3) ^ 2 /
                (ModularForm.eta (τ / 3) ^ 2 * ModularForm.eta τ)) +
            4 / (Real.sqrt 3 : ℂ) * Complex.sqrt (-I * τ) *
              Complex.exp (-π * I * τ / 12 - π * I / 6) *
              (appellLerchMu (τ / 6 + 1 / 2) (1 / 3) (τ / 3) +
                I / 2 * zwegersR (τ / 6 + 1 / 6) (τ / 3))) =
        -(2 / 3 : ℂ) *
            (ModularForm.eta (τ / 6) ^ 2 * ModularForm.eta (2 * τ / 3) ^ 2 /
              (ModularForm.eta (τ / 3) ^ 2 * ModularForm.eta τ)) -
          (4 / (Real.sqrt 3 : ℂ)) * Complex.exp (-π * I * τ / 12 - π * I / 6) *
            appellLerchMu (τ / 6 + 1 / 2) (1 / 3) (τ / 3) +
          (-(2 * I / (Real.sqrt 3 : ℂ)) * Complex.exp (-π * I * τ / 12 - π * I / 6) *
            zwegersR (τ / 6 + 1 / 6) (τ / 3)) := by
    set sqτ : ℂ := Complex.sqrt (-I * τ)
    field_simp [hsq_ne, hsq3_ne]
    ring
  rw [hstep, hR_trans, h2_def, homega]
  ring

/-! ### 4. Counterexample to the Unrepaired Printed Statement at $\tau = i$ -/

private lemma eulerProd_real_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2) :
    1 - r / (1 - r) ≤ (eulerProd (r : ℂ)).re ∧ (eulerProd (r : ℂ)).re ≤ 1 ∧
      (eulerProd (r : ℂ)).im = 0 := by
  have hnorm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0]
    linarith
  have hreal_part : ∀ N : ℕ,
      TauCeti.qPochhammer (r : ℂ) (r : ℂ) N = ((TauCeti.qPochhammer r r N : ℝ) : ℂ) := by
    intro N
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
    push_cast
    rfl
  have hfin_bounds : ∀ N : ℕ,
      1 - (∑ k ∈ Finset.range N, r ^ (k + 1)) ≤ TauCeti.qPochhammer r r N ∧
        TauCeti.qPochhammer r r N ≤ 1 ∧ 0 ≤ TauCeti.qPochhammer r r N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [TauCeti.qPochhammer_succ, Finset.sum_range_succ, ← pow_succ']
      have hrN_nn : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
      have hrN_le : r ^ (N + 1) ≤ 1 := pow_le_one₀ hr0 (by linarith)
      have hfac_nn : 0 ≤ 1 - r ^ (N + 1) := by linarith
      have hfac_le : 1 - r ^ (N + 1) ≤ 1 := by linarith
      refine ⟨?_, ?_, mul_nonneg ih.2.2 hfac_nn⟩
      · nlinarith [ih.1, ih.2.1]
      · nlinarith [ih.2.1, ih.2.2]
  have hlimC : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (r : ℂ) (r : ℂ) N)
      Filter.atTop (nhds (eulerProd (r : ℂ))) := by
    rw [eulerProd_def]
    exact TauCeti.tendsto_qPochhammer hnorm (r : ℂ)
  have hlim_re : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer r r N)
      Filter.atTop (nhds (eulerProd (r : ℂ)).re) := by
    have hcomp := (Complex.continuous_re.tendsto _).comp hlimC
    exact hcomp.congr fun N ↦ by simp [Function.comp_apply, hreal_part N]
  have hlim_im : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ))
      Filter.atTop (nhds (eulerProd (r : ℂ)).im) := by
    have hcomp := (Complex.continuous_im.tendsto _).comp hlimC
    exact hcomp.congr fun N ↦ by simp [Function.comp_apply, hreal_part N]
  have him0 : (eulerProd (r : ℂ)).im = 0 := tendsto_nhds_unique hlim_im tendsto_const_nhds
  have hle1 : (eulerProd (r : ℂ)).re ≤ 1 :=
    le_of_tendsto hlim_re (Filter.Eventually.of_forall fun N ↦ (hfin_bounds N).2.1)
  have hge : 1 - r / (1 - r) ≤ (eulerProd (r : ℂ)).re := by
    refine ge_of_tendsto hlim_re (Filter.Eventually.of_forall fun N ↦ ?_)
    have hsum_le : (∑ k ∈ Finset.range N, r ^ (k + 1)) ≤ r / (1 - r) := by
      have hgeom : (∑ k ∈ Finset.range N, r ^ k) ≤ (1 - r)⁻¹ := by
        have hlt1 : r < 1 := by linarith
        exact ((summable_geometric_of_lt_one hr0 hlt1).sum_le_tsum (Finset.range N)
          (fun _ _ ↦ pow_nonneg hr0 _)).trans_eq (tsum_geometric_of_lt_one hr0 hlt1)
      calc ∑ k ∈ Finset.range N, r ^ (k + 1)
          = r * ∑ k ∈ Finset.range N, r ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [pow_succ']
        _ ≤ r * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom hr0
        _ = r / (1 - r) := by rw [div_eq_mul_inv]
    linarith [(hfin_bounds N).1]
  exact ⟨hge, hle1, him0⟩

/-- Refutation at $\tau = i$ of the uncompleted printed formula for $h_2(\tau)$: by the
$S$-transformation, $h_2(i) = 0$, whereas the printed right-hand side with
$\mu(3i/2 + 1/2, i; 3i)$ has strictly positive real part. -/
theorem h2_thm_unrepaired_false :
    ¬ ∀ τ : ℂ, 0 < τ.im →
      h2 τ =
        2 * (ModularForm.eta (6 * τ) ^ 2 * ModularForm.eta (3 * τ / 2) ^ 2 /
          (ModularForm.eta (3 * τ) ^ 2 * ModularForm.eta τ)) -
        4 * Complex.exp (-2 * π * I * τ / 24) *
          appellLerchMu (3 * τ / 2 + 1 / 2) τ (3 * τ) := by
  intro hall
  have hI_im : 0 < I.im := by simp
  have hbad := hall I hI_im
  -- First, `h2 I = 0` directly from `h2_neg_one_div` at `τ = I`.
  have hh2_I : h2 I = 0 := by
    have hS := h2_neg_one_div hI_im
    have hinvI : -1 / I = I := by
      field_simp [I_ne_zero]
      simp
    have hprodI : -I * I = 1 := by simp
    rw [hinvI, hprodI, Complex.sqrt_one] at hS
    linear_combination -(1 / 2 : ℂ) * hS
  -- Relate the printed `μ(3i/2 + 1/2, i; 3i)` to `-μ(-3i/2 + 1/2, -i; 3i)`.
  have hmu_flip :
      appellLerchMu (3 * I / 2 + 1 / 2) I (3 * I) =
        -appellLerchMu (-3 * I / 2 + 1 / 2) (-I) (3 * I) := by
    rw [← appellLerchMu_neg,
      show -(3 * I / 2 + 1 / 2) = (-3 * I / 2 + 1 / 2) - 1 by ring]
    have hshift := appellLerchMu_add_one_left (-3 * I / 2 + 1 / 2 - 1) (-I) (3 * I)
    rw [sub_add_cancel] at hshift
    linear_combination hshift
  -- Combine with `F2_eq_eta_sub_mu` at `τ = I`: `2 * Eη = F2 I`.
  set Eη : ℂ :=
    2 * (ModularForm.eta (6 * I) ^ 2 * ModularForm.eta (3 * I / 2) ^ 2 /
      (ModularForm.eta (3 * I) ^ 2 * ModularForm.eta I))
  have hF2_I := F2_eq_eta_sub_mu hI_im
  change F2 I = Eη - 4 * Complex.exp (-2 * π * I * I / 24) *
    appellLerchMu (-3 * I / 2 + 1 / 2) (-I) (3 * I) at hF2_I
  have h2E_eq_F2 : 2 * Eη = F2 I := by
    rw [hh2_I, hmu_flip] at hbad
    linear_combination -(hbad + hF2_I)
  -- Express both `Eη` and `F2 I` in terms of `r = Real.exp (-π) < 1 / 8`.
  set r : ℝ := Real.exp (-π)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 / 8 := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have he3 : (8 : ℝ) < Real.exp π := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he2 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ < Real.exp π := Real.exp_lt_exp.mpr hpi3
    rw [show r = (Real.exp π)⁻¹ from Real.exp_neg π]
    exact ((inv_lt_inv₀ (Real.exp_pos π) (by norm_num)).mpr he3).trans_eq (by norm_num)
  have hscale_pos : 0 < 2 * Real.exp (-2 * π / 3) := by positivity
  have hexp_pi : Complex.exp (π * I * I) = (r : ℂ) := by
    rw [mul_assoc, I_mul_I, mul_neg_one, ← ofReal_neg, Complex.ofReal_exp]
  have hexp_2pi3 : Complex.exp (2 * π * I * I / 3) = (Real.exp (-2 * π / 3) : ℂ) := by
    rw [show 2 * π * I * I / 3 = ((-2 * π / 3 : ℝ) : ℂ) by
      push_cast; linear_combination (2 * (π : ℂ) / 3) * I_sq, Complex.ofReal_exp]
  -- Upper bound `(F2 I).re ≤ 2 * exp(-2π/3) * (1 - r)⁻¹`.
  have hF2_re_le : (F2 I).re ≤ 2 * Real.exp (-2 * π / 3) * (1 - r)⁻¹ := by
    rw [F2_def, hexp_pi, hexp_2pi3, mockThetaOmega_def]
    let b : ℕ → ℝ := fun n ↦
      (-r) ^ (2 * n * (n + 1)) / TauCeti.qPochhammer (-r) ((-r) ^ 2) (n + 1) ^ 2
    have hterm_cast : ∀ n : ℕ,
        (-(r : ℂ)) ^ (2 * n * (n + 1)) /
            TauCeti.qPochhammer (-(r : ℂ)) ((-(r : ℂ)) ^ 2) (n + 1) ^ 2 = (b n : ℂ) := by
      intro n
      dsimp only [b]
      rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
      push_cast
      rfl
    have hpoch_ge1 : ∀ n : ℕ, 1 ≤ TauCeti.qPochhammer (-r) ((-r) ^ 2) (n + 1) := by
      intro n
      suffices ∀ m : ℕ, 1 ≤ TauCeti.qPochhammer (-r) ((-r) ^ 2) m from this (n + 1)
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [TauCeti.qPochhammer_succ]
        have hfac : 1 ≤ 1 - -r * ((-r) ^ 2) ^ m := by
          have : 0 ≤ r * ((-r) ^ 2) ^ m := mul_nonneg hr_pos.le (pow_nonneg (sq_nonneg _) _)
          linarith
        nlinarith
    have hb_le : ∀ n : ℕ, b n ≤ r ^ n := by
      intro n
      dsimp only [b]
      have heven : (-r) ^ (2 * n * (n + 1)) = r ^ (2 * n * (n + 1)) := by
        rw [show 2 * n * (n + 1) = 2 * (n * (n + 1)) by ring, pow_mul, neg_sq, ← pow_mul]
      rw [heven]
      have hden : 1 ≤ TauCeti.qPochhammer (-r) ((-r) ^ 2) (n + 1) ^ 2 :=
        one_le_pow₀ (hpoch_ge1 n)
      have hpow_le : r ^ (2 * n * (n + 1)) ≤ r ^ n :=
        pow_le_pow_of_le_one hr_pos.le (by linarith) (by nlinarith)
      exact (div_le_self (pow_nonneg hr_pos.le _) hden).trans hpow_le
    have hb_nn : ∀ n : ℕ, 0 ≤ b n := by
      intro n
      dsimp only [b]
      have heven : (-r) ^ (2 * n * (n + 1)) = r ^ (2 * n * (n + 1)) := by
        rw [show 2 * n * (n + 1) = 2 * (n * (n + 1)) by ring, pow_mul, neg_sq, ← pow_mul]
      rw [heven]
      exact div_nonneg (pow_nonneg hr_pos.le _) (sq_nonneg _)
    have hgeom_sum : Summable fun n : ℕ ↦ r ^ n :=
      summable_geometric_of_lt_one hr_pos.le (by linarith)
    have hb_sum : Summable b := hgeom_sum.of_nonneg_of_le hb_nn hb_le
    have htsum_le : (∑' n : ℕ, b n) ≤ (1 - r)⁻¹ :=
      (hb_sum.tsum_le_tsum hb_le hgeom_sum).trans_eq
        (tsum_geometric_of_lt_one hr_pos.le (by linarith))
    have hcast :
        2 * (Real.exp (-2 * π / 3) : ℂ) *
            (∑' n : ℕ, (-(r : ℂ)) ^ (2 * n * (n + 1)) /
              TauCeti.qPochhammer (-(r : ℂ)) ((-(r : ℂ)) ^ 2) (n + 1) ^ 2) =
          ((2 * Real.exp (-2 * π / 3) * ∑' n : ℕ, b n : ℝ) : ℂ) := by
      rw [tsum_congr hterm_cast, ← ofReal_tsum]
      push_cast
      rfl
    rw [hcast, ofReal_re]
    exact mul_le_mul_of_nonneg_left htsum_le hscale_pos.le
  -- Lower bound `(2 * Eη).re > 2 * exp(-2π/3) * (1 - r)⁻¹`.
  have hEη_eq :
      Eη = 2 * (Real.exp (-2 * π / 3) : ℂ) *
        (eulerProd ((r ^ 12 : ℝ) : ℂ) ^ 2 * eulerProd ((r ^ 3 : ℝ) : ℂ) ^ 2 /
          (eulerProd ((r ^ 6 : ℝ) : ℂ) ^ 2 * eulerProd ((r ^ 2 : ℝ) : ℂ))) := by
    have h6 : 0 < (6 * I).im := by simp
    have h32 : 0 < (3 * I / 2).im := by simp [div_ofNat_im]
    have h3 : 0 < (3 * I).im := by simp
    dsimp only [Eη]
    rw [dedekindEta_eq_exp_mul_eulerProd h6, dedekindEta_eq_exp_mul_eulerProd h32,
      dedekindEta_eq_exp_mul_eulerProd h3, dedekindEta_eq_exp_mul_eulerProd hI_im]
    have hpow : ∀ m : ℕ, Complex.exp ((m : ℂ) * (π * I * I)) = ((r ^ m : ℝ) : ℂ) := by
      intro m
      rw [Complex.exp_nat_mul, hexp_pi, ofReal_pow]
    have hp12 : Complex.exp (2 * π * I * (6 * I)) = ((r ^ 12 : ℝ) : ℂ) := by
      rw [show 2 * π * I * (6 * I) = (12 : ℕ) * (π * I * I) by push_cast; ring, hpow 12]
    have hp3 : Complex.exp (2 * π * I * (3 * I / 2)) = ((r ^ 3 : ℝ) : ℂ) := by
      rw [show 2 * π * I * (3 * I / 2) = (3 : ℕ) * (π * I * I) by push_cast; ring, hpow 3]
    have hp6 : Complex.exp (2 * π * I * (3 * I)) = ((r ^ 6 : ℝ) : ℂ) := by
      rw [show 2 * π * I * (3 * I) = (6 : ℕ) * (π * I * I) by push_cast; ring, hpow 6]
    have hp2 : Complex.exp (2 * π * I * I) = ((r ^ 2 : ℝ) : ℂ) := by
      rw [show 2 * π * I * I = (2 : ℕ) * (π * I * I) by push_cast; ring, hpow 2]
    rw [hp12, hp3, hp6, hp2]
    set ea : ℂ := Complex.exp (2 * π * I * (6 * I) / 24)
    set eb : ℂ := Complex.exp (2 * π * I * (3 * I / 2) / 24)
    set ec : ℂ := Complex.exp (2 * π * I * (3 * I) / 24)
    set ed : ℂ := Complex.exp (2 * π * I * I / 24)
    set ee : ℂ := (Real.exp (-2 * π / 3) : ℂ)
    have hexp_fac : ea ^ 2 * eb ^ 2 = ee * (ec ^ 2 * ed) := by
      dsimp only [ea, eb, ec, ed]
      rw [← hexp_2pi3, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have he6_ne := eulerProd_ne_zero (by
      rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr_pos.le 6)]
      exact pow_lt_one₀ hr_pos.le (by linarith) (by decide) : ‖((r ^ 6 : ℝ) : ℂ)‖ < 1)
    have he2_ne := eulerProd_ne_zero (by
      rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr_pos.le 2)]
      exact pow_lt_one₀ hr_pos.le (by linarith) (by decide) : ‖((r ^ 2 : ℝ) : ℂ)‖ < 1)
    have hec_ne : ec ≠ 0 := Complex.exp_ne_zero _
    have hed_ne : ed ≠ 0 := Complex.exp_ne_zero _
    change 2 * ((ea * eulerProd ((r ^ 12 : ℝ) : ℂ)) ^ 2 *
          (eb * eulerProd ((r ^ 3 : ℝ) : ℂ)) ^ 2 /
        ((ec * eulerProd ((r ^ 6 : ℝ) : ℂ)) ^ 2 * (ed * eulerProd ((r ^ 2 : ℝ) : ℂ)))) =
      2 * ee * (eulerProd ((r ^ 12 : ℝ) : ℂ) ^ 2 * eulerProd ((r ^ 3 : ℝ) : ℂ) ^ 2 /
        (eulerProd ((r ^ 6 : ℝ) : ℂ) ^ 2 * eulerProd ((r ^ 2 : ℝ) : ℂ)))
    field_simp [he6_ne, he2_ne, hec_ne, hed_ne]
    linear_combination eulerProd ((r ^ 12 : ℝ) : ℂ) ^ 2 *
      eulerProd ((r ^ 3 : ℝ) : ℂ) ^ 2 * hexp_fac
  have hr12_lt : r ^ 12 < 1 / 2 :=
    (pow_lt_pow_left₀ hr_lt hr_pos.le (by decide)).trans (by norm_num)
  have hr3_lt : r ^ 3 < 1 / 2 := (pow_lt_pow_left₀ hr_lt hr_pos.le (by decide)).trans (by norm_num)
  have hr6_lt : r ^ 6 < 1 / 2 := (pow_lt_pow_left₀ hr_lt hr_pos.le (by decide)).trans (by norm_num)
  have hr2_lt : r ^ 2 < 1 / 2 := (pow_lt_pow_left₀ hr_lt hr_pos.le (by decide)).trans (by norm_num)
  obtain ⟨hb12_lo, _, hb12_im⟩ := eulerProd_real_bounds (pow_nonneg hr_pos.le 12) hr12_lt
  obtain ⟨hb3_lo, _, hb3_im⟩ := eulerProd_real_bounds (pow_nonneg hr_pos.le 3) hr3_lt
  obtain ⟨hb6_lo, hb6_hi, hb6_im⟩ := eulerProd_real_bounds (pow_nonneg hr_pos.le 6) hr6_lt
  obtain ⟨hb2_lo, hb2_hi, hb2_im⟩ := eulerProd_real_bounds (pow_nonneg hr_pos.le 2) hr2_lt
  set a12 : ℝ := (eulerProd ((r ^ 12 : ℝ) : ℂ)).re
  set a3 : ℝ := (eulerProd ((r ^ 3 : ℝ) : ℂ)).re
  set a6 : ℝ := (eulerProd ((r ^ 6 : ℝ) : ℂ)).re
  set a2 : ℝ := (eulerProd ((r ^ 2 : ℝ) : ℂ)).re
  have hE12_gt : (9 / 10 : ℝ) ≤ a12 := by
    have h12 : r ^ 12 < 1 / 100 :=
      (pow_lt_pow_left₀ hr_lt hr_pos.le (by decide)).trans (by norm_num)
    have hdiv : r ^ 12 / (1 - r ^ 12) ≤ 1 / 10 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hE3_gt : (9 / 10 : ℝ) ≤ a3 := by
    have h3 : r ^ 3 < 1 / 100 :=
      (pow_lt_pow_left₀ hr_lt hr_pos.le (by decide)).trans (by norm_num)
    have hdiv : r ^ 3 / (1 - r ^ 3) ≤ 1 / 10 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hE6_pos : 0 < a6 := by
    have h6 : r ^ 6 < 1 / 100 :=
      (pow_lt_pow_left₀ hr_lt hr_pos.le (by decide)).trans (by norm_num)
    have hdiv : r ^ 6 / (1 - r ^ 6) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hE2_pos : 0 < a2 := by
    have hr2_small : r ^ 2 < 1 / 64 :=
      (pow_lt_pow_left₀ hr_lt hr_pos.le (by decide)).trans_eq (by norm_num)
    have hdiv : r ^ 2 / (1 - r ^ 2) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hEη_re : Eη.re = 2 * Real.exp (-2 * π / 3) * (a12 ^ 2 * a3 ^ 2 / (a6 ^ 2 * a2)) := by
    have hof : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz ↦ Complex.ext rfl (by simpa using hz)
    rw [hEη_eq, hof _ hb12_im, hof _ hb3_im, hof _ hb6_im, hof _ hb2_im]
    norm_cast
  have hquot_ge : (9 / 10 : ℝ) ^ 4 ≤ a12 ^ 2 * a3 ^ 2 / (a6 ^ 2 * a2) := by
    have hden_pos : 0 < a6 ^ 2 * a2 := mul_pos (sq_pos_of_pos hE6_pos) hE2_pos
    have hden_le : a6 ^ 2 * a2 ≤ 1 := by
      have hsq6 : a6 ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hnum_ge : (9 / 10 : ℝ) ^ 4 ≤ a12 ^ 2 * a3 ^ 2 := by
      have h12sq : (9 / 10 : ℝ) ^ 2 ≤ a12 ^ 2 := by nlinarith
      have h3sq : (9 / 10 : ℝ) ^ 2 ≤ a3 ^ 2 := by nlinarith
      calc (9 / 10 : ℝ) ^ 4 = (9 / 10 : ℝ) ^ 2 * (9 / 10 : ℝ) ^ 2 := by ring
        _ ≤ a12 ^ 2 * a3 ^ 2 := mul_le_mul h12sq h3sq (by positivity) (sq_nonneg a12)
    rw [le_div_iff₀ hden_pos]
    calc (9 / 10 : ℝ) ^ 4 * (a6 ^ 2 * a2)
        ≤ (9 / 10 : ℝ) ^ 4 * 1 := mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ ≤ a12 ^ 2 * a3 ^ 2 := by linarith
  have hinv_lt : (1 - r)⁻¹ < 2 * (9 / 10 : ℝ) ^ 4 := by
    have h1r : (7 / 8 : ℝ) < 1 - r := by linarith
    have hinv : (1 - r)⁻¹ < 8 / 7 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hre_eq : 2 * Eη.re = (F2 I).re := by
    have := congrArg Complex.re h2E_eq_F2
    simpa using this
  have hlt_contra : (F2 I).re < 2 * Eη.re := by
    calc (F2 I).re
        ≤ 2 * Real.exp (-2 * π / 3) * (1 - r)⁻¹ := hF2_re_le
      _ < 2 * Real.exp (-2 * π / 3) * (2 * (9 / 10 : ℝ) ^ 4) :=
        mul_lt_mul_of_pos_left hinv_lt hscale_pos
      _ = 2 * (2 * Real.exp (-2 * π / 3) * (9 / 10 : ℝ) ^ 4) := by ring
      _ ≤ 2 * Eη.re := by
        rw [hEη_re]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquot_ge hscale_pos.le)
          (by norm_num)
  linarith

end Papers.arxiv_2510_21157
