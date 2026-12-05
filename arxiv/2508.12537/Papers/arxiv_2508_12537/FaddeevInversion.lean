module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On algebraic structures
   underlying the rational Kashiwara-Miwa-type models", arXiv:2508.12537 (v1),
   https://arxiv.org/abs/2508.12537v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12537.FaddeevDilog
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dedekind $\eta$ Ratio, Faddeev Dilogarithm Inversion & Eq. (6.24) Erratum (Section 6.4)

Formalization of the modular inversion identity for Faddeev's quantum dilogarithm and the Case-1
source discrepancy in eq. (6.24) of Sergey Sergeev, *On algebraic structures underlying the
rational Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean axioms:

- Modular ratio $(\overline{q}^2; \overline{q}^2)_\infty / (q^2; q^2)_\infty$ via Mathlib's
  Dedekind $\eta$ transformation (`ModularForm.eta_comp_eq_csqrt_I_inv`).
- Inversion identity `faddeevDilog_inversion` via `thetaH_jacobi_transform`.
- Case-1 counterexample (`errata_eq_6_24_counterexample`) and sharp repair (`modPhiZeroSq_eq_eta`)
  for eq. (6.24) (`Notes_on_q-oscillator_algebra_v5.tex:1939`): $(q / \overline{q})^{1/12} =
  \exp(-i \pi \eta^2 / 3 - i \pi / 6)$ rather than $\exp(-i \pi \eta^2 / 6 - i \pi / 12)$.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti ModularForm Function
open UpperHalfPlane hiding I

section Inversion

private lemma csqrt_I_eq : Complex.sqrt I = exp (Real.pi * I / 4) := by
  have hlog : Complex.log I = ((Real.pi / 2 : ℝ) : ℂ) * I := by
    conv_lhs =>
      rw [show (I : ℂ) = exp (((Real.pi / 2 : ℝ) : ℂ) * I) by
        push_cast; exact exp_pi_div_two_mul_I.symm]
    exact log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])
  rw [sqrt_eq_exp I_ne_zero, hlog]
  congr 1; push_cast; ring

private lemma csqrt_sq_eq {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) :
    Complex.sqrt (b ^ 2) = b := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  have hnorm : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have him_lt : |b.im| < ‖b‖ := by
    have hns : b.re ^ 2 + b.im ^ 2 = ‖b‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have habs : |b.im| ^ 2 < ‖b‖ ^ 2 := by
      simpa [sq_abs] using (show b.im ^ 2 < ‖b‖ ^ 2 by nlinarith [sq_pos_of_pos hbre])
    nlinarith [abs_nonneg b.im, norm_nonneg b]
  have harg_eq : b.arg = Real.arcsin (b.im / ‖b‖) := by
    rw [Complex.arg, ite_eq_left_iff.mpr (fun h => absurd hbre.le h)]
  have harg_lt : b.arg < Real.pi / 2 := by
    rw [harg_eq]
    exact Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hnorm).mpr (lt_of_le_of_lt (le_abs_self _)
      him_lt))
  have harg_gt : -(Real.pi / 2) < b.arg := by
    rw [harg_eq]
    exact Real.neg_pi_div_two_lt_arcsin.mpr ((lt_div_iff₀ hnorm).mpr (by
      linarith [(abs_lt.mp him_lt).1]))
  have hlog : Complex.log (b * b) = Complex.log b + Complex.log b :=
    (Complex.log_mul_eq_add_log_iff hb0 hb0).mpr ⟨by linarith, by linarith⟩
  rw [sqrt_eq_exp (pow_ne_zero 2 hb0), sq, hlog,
    show (Complex.log b + Complex.log b) / 2 = Complex.log b by ring,
    Complex.exp_log hb0]

/-- Dedekind $\eta$ modular transformation ratio:
$(\overline{q}^2; \overline{q}^2)_\infty / (q^2; q^2)_\infty = e^{-i\pi/4} b
\exp(i\pi(b^2 + b^{-2})/12)$. -/
theorem qPochhammerInf_modQBar_div_modQ {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) :
    qPochhammerInf (modQBar b ^ 2) (modQBar b ^ 2) / qPochhammerInf (modQ b ^ 2) (modQ b ^ 2) =
      exp (-I * Real.pi / 4) * b * exp (I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 12) := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  have hτ : b ^ 2 ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (b ^ 2).im; rw [sq, mul_im]; nlinarith
  have heta := ModularForm.eta_comp_eq_csqrt_I_inv hτ
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    csqrt_I_eq, csqrt_sq_eq hbre hbim] at heta
  have hq : exp (2 * Real.pi * I * b ^ 2) = modQ b ^ 2 := by
    rw [modQ_def, ← exp_nat_mul]; congr 1; push_cast; ring
  have hqb : exp (2 * Real.pi * I * (-1 / b ^ 2)) = modQBar b ^ 2 := by
    rw [modQBar_def, ← exp_nat_mul]; congr 1; push_cast; field_simp [hb0]
  have heta_q : ModularForm.eta (b ^ 2) = exp (I * Real.pi * b ^ 2 / 12) *
      qPochhammerInf (modQ b ^ 2) (modQ b ^ 2) := by
    rw [ModularForm.eta, QSeries.qPochhammerInf_self_eq_tprod (norm_modQ_sq_lt_one hbre hbim)]
    congr 1
    · rw [Periodic.qParam]; congr 1; norm_num; ring
    · refine tprod_congr fun n => ?_
      rw [ModularForm.eta_q_eq_pow, hq]
  have heta_qb : ModularForm.eta (-1 / b ^ 2) = exp (-I * Real.pi * b⁻¹ ^ 2 / 12) *
      qPochhammerInf (modQBar b ^ 2) (modQBar b ^ 2) := by
    rw [ModularForm.eta, QSeries.qPochhammerInf_self_eq_tprod (norm_modQBar_sq_lt_one hbre hbim)]
    congr 1
    · rw [Periodic.qParam]; congr 1; push_cast; field_simp [hb0]; ring
    · refine tprod_congr fun n => ?_
      rw [ModularForm.eta_q_eq_pow, hqb]
  have hne : qPochhammerInf (modQ b ^ 2) (modQ b ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (norm_modQ_sq_lt_one hbre hbim)
      (norm_modQ_sq_lt_one hbre hbim)
  rw [heta_qb, heta_q] at heta
  have heta' : qPochhammerInf (modQBar b ^ 2) (modQBar b ^ 2) =
      exp (I * Real.pi * b⁻¹ ^ 2 / 12) *
        ((exp (Real.pi * I / 4))⁻¹ * (b * (exp (I * Real.pi * b ^ 2 / 12) *
          qPochhammerInf (modQ b ^ 2) (modQ b ^ 2)))) := by
    have hm := congrArg (exp (I * Real.pi * b⁻¹ ^ 2 / 12) * ·) heta
    rwa [← mul_assoc, ← exp_add, show I * Real.pi * b⁻¹ ^ 2 / 12 + -I * Real.pi * b⁻¹ ^ 2 / 12 = 0
      by ring, exp_zero, one_mul] at hm
  rw [heta', div_eq_iff hne]
  have h1 : (exp (Real.pi * I / 4))⁻¹ = exp (-I * Real.pi / 4) := by
    rw [← exp_neg]; congr 1; ring
  have h2 : exp (I * Real.pi * b⁻¹ ^ 2 / 12) * exp (I * Real.pi * b ^ 2 / 12) =
      exp (I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 12) := by
    rw [← exp_add]; congr 1; ring
  linear_combination (qPochhammerInf (modQ b ^ 2) (modQ b ^ 2) * b *
    exp (I * Real.pi * b ^ 2 / 12) * exp (I * Real.pi * b⁻¹ ^ 2 / 12)) * h1 +
    (qPochhammerInf (modQ b ^ 2) (modQ b ^ 2) * exp (-I * Real.pi / 4) * b) * h2

/-- Inversion relation for Faddeev's quantum dilogarithm (eq. 6.24 repaired):
$\varphi(x) \varphi(-x) = \exp(i\pi x^2 + i\pi(b^2 + b^{-2})/12)$. -/
theorem faddeevDilog_inversion {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (x : ℂ)
    (hx : faddeevDilogDen b x ≠ 0) (hxneg : faddeevDilogDen b (-x) ≠ 0) :
    faddeevDilog b x * faddeevDilog b (-x) =
      exp (I * Real.pi * x ^ 2 + I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 12) := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  set y : ℂ := x + I * (b - b⁻¹) / 2
  have hu2 : modU b y ^ 2 = -modQ b * exp (2 * Real.pi * b * x) := by
    rw [modU_def, modQ_def, ← exp_nat_mul,
      show -exp (I * Real.pi * b ^ 2) * exp (2 * Real.pi * b * x) =
        exp (-(Real.pi * I)) * exp (I * Real.pi * b ^ 2) * exp (2 * Real.pi * b * x) by
        rw [exp_neg, exp_pi_mul_I, inv_neg, inv_one, neg_one_mul],
      ← exp_add, ← exp_add]
    congr 1; dsimp only [y]; push_cast; field_simp [hb0]; ring
  have hqu2 : modQ b ^ 2 * (modU b y)⁻¹ ^ 2 = -modQ b * exp (2 * Real.pi * b * (-x)) := by
    have hexp : (-modQ b * exp (2 * Real.pi * b * x))⁻¹ =
        -(modQ b)⁻¹ * exp (2 * Real.pi * b * (-x)) := by
      rw [neg_mul, inv_neg, mul_inv_rev, ← exp_neg]
      have hn : -(2 * Real.pi * b * x) = 2 * Real.pi * b * (-x) := by ring
      rw [hn]; ring
    rw [inv_pow, hu2, hexp]
    field_simp [modQ_ne_zero b]
  have hub2 : modUBar b y ^ 2 = -modQBar b * exp (2 * Real.pi * b⁻¹ * x) := by
    rw [modUBar_def, modQBar_def, ← exp_nat_mul,
      show -exp (-I * Real.pi * b⁻¹ ^ 2) * exp (2 * Real.pi * b⁻¹ * x) =
        exp (Real.pi * I) * exp (-I * Real.pi * b⁻¹ ^ 2) * exp (2 * Real.pi * b⁻¹ * x) by
        rw [exp_pi_mul_I, neg_one_mul],
      ← exp_add, ← exp_add]
    congr 1; dsimp only [y]; push_cast; field_simp [hb0]; ring
  have hqbu2 : modQBar b ^ 2 * (modUBar b y)⁻¹ ^ 2 =
      -modQBar b * exp (2 * Real.pi * b⁻¹ * (-x)) := by
    have hexp : (-modQBar b * exp (2 * Real.pi * b⁻¹ * x))⁻¹ =
        -(modQBar b)⁻¹ * exp (2 * Real.pi * b⁻¹ * (-x)) := by
      rw [neg_mul, inv_neg, mul_inv_rev, ← exp_neg]
      have hn : -(2 * Real.pi * b⁻¹ * x) = 2 * Real.pi * b⁻¹ * (-x) := by ring
      rw [hn]; ring
    rw [inv_pow, hub2, hexp]
    field_simp [modQBar_ne_zero b]
  have htheta_num : faddeevDilogNum b x * faddeevDilogNum b (-x) *
      qPochhammerInf (modQ b ^ 2) (modQ b ^ 2) = modU b y * thetaH (modQ b) (modU b y) := by
    rw [faddeevDilogNum_eq hb0 x, faddeevDilogNum_eq hb0 (-x), ← hu2, ← hqu2, thetaH_def]
    have hU0 := modU_ne_zero b y
    field_simp [hU0]
  have htheta_den : faddeevDilogDen b x * faddeevDilogDen b (-x) *
      qPochhammerInf (modQBar b ^ 2) (modQBar b ^ 2) =
      modUBar b y * thetaH (modQBar b) (modUBar b y) := by
    rw [faddeevDilogDen_eq hb0 x, faddeevDilogDen_eq hb0 (-x), ← hub2, ← hqbu2, thetaH_def]
    have hUb0 := modUBar_ne_zero b y
    field_simp [hUb0]
  have hqb_ne : qPochhammerInf (modQBar b ^ 2) (modQBar b ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (norm_modQBar_sq_lt_one hbre hbim)
      (norm_modQBar_sq_lt_one hbre hbim)
  have hq_ne : qPochhammerInf (modQ b ^ 2) (modQ b ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (norm_modQ_sq_lt_one hbre hbim)
      (norm_modQ_sq_lt_one hbre hbim)
  have hHb_ne : thetaH (modQBar b) (modUBar b y) ≠ 0 := by
    intro h0
    have hprod : faddeevDilogDen b x * faddeevDilogDen b (-x) *
        qPochhammerInf (modQBar b ^ 2) (modQBar b ^ 2) = 0 := by
      rw [htheta_den, h0, mul_zero]
    exact mul_ne_zero (mul_ne_zero hx hxneg) hqb_ne hprod
  have hjac := thetaH_jacobi_transform hbre hbim y
  dsimp only at hjac
  rw [← modQ_def, ← modQBar_def, ← modU_def, ← modUBar_def, ← modQQtr_def, ← modQBarQtr_def] at hjac
  have hH_ratio : thetaH (modQ b) (modU b y) / thetaH (modQBar b) (modUBar b y) =
      (modQQtr b)⁻¹ * modQBarQtr b * exp (3 * Real.pi * I / 4 + I * Real.pi * y ^ 2) * b⁻¹ := by
    rw [div_eq_iff hHb_ne]
    calc thetaH (modQ b) (modU b y)
        = (modQQtr b)⁻¹ * (modQQtr b * thetaH (modQ b) (modU b y)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (modQQtr_ne_zero b), one_mul]
      _ = (modQQtr b)⁻¹ * (exp (3 * Real.pi * I / 4 + I * Real.pi * y ^ 2) * b⁻¹ *
            modQBarQtr b * thetaH (modQBar b) (modUBar b y)) := by rw [hjac]
      _ = _ := by ring
  have hprod : faddeevDilog b x * faddeevDilog b (-x) =
      (modU b y * (modUBar b y)⁻¹) *
        (thetaH (modQ b) (modU b y) / thetaH (modQBar b) (modUBar b y)) *
        (qPochhammerInf (modQBar b ^ 2) (modQBar b ^ 2) /
          qPochhammerInf (modQ b ^ 2) (modQ b ^ 2)) := by
    rw [faddeevDilog_def, faddeevDilog_def, div_mul_div_comm]
    have hden_eq : faddeevDilogDen b x * faddeevDilogDen b (-x) =
        modUBar b y * thetaH (modQBar b) (modUBar b y) *
          (qPochhammerInf (modQBar b ^ 2) (modQBar b ^ 2))⁻¹ := by
      rw [← htheta_den, mul_assoc, mul_inv_cancel₀ hqb_ne, mul_one]
    have hnum_eq : faddeevDilogNum b x * faddeevDilogNum b (-x) =
        modU b y * thetaH (modQ b) (modU b y) * (qPochhammerInf (modQ b ^ 2) (modQ b ^ 2))⁻¹ := by
      rw [← htheta_num, mul_assoc, mul_inv_cancel₀ hq_ne, mul_one]
    rw [hnum_eq, hden_eq]
    field_simp [modUBar_ne_zero b y, hHb_ne, hq_ne, hqb_ne]
  rw [hprod, hH_ratio, qPochhammerInf_modQBar_div_modQ hbre hbim]
  have hU_ratio : modU b y * (modUBar b y)⁻¹ = exp (Real.pi * (b - b⁻¹) * y) := by
    rw [modU_def, modUBar_def, ← exp_neg, ← exp_add]; congr 1; ring
  have hQ_ratio : (modQQtr b)⁻¹ * modQBarQtr b = exp (-I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 4) := by
    rw [modQQtr_def, modQBarQtr_def, ← exp_neg, ← exp_add]; congr 1; ring
  rw [hU_ratio, hQ_ratio]
  have hcombine : exp (Real.pi * (b - b⁻¹) * y) *
      (exp (-I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 4) *
        exp (3 * Real.pi * I / 4 + I * Real.pi * y ^ 2) * b⁻¹) *
      (exp (-I * Real.pi / 4) * b * exp (I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 12)) =
      (b * b⁻¹) * exp (Real.pi * (b - b⁻¹) * y + (-I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 4) +
        (3 * Real.pi * I / 4 + I * Real.pi * y ^ 2) + (-I * Real.pi / 4) +
        (I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 12)) := by
    simp only [exp_add]; ring
  rw [hcombine, mul_inv_cancel₀ hb0, one_mul]
  congr 1; dsimp only [y]; field_simp [hb0]; ring_nf; simp only [I_sq, I_pow_three]; ring

/-- Corrected constant $\phi_0^2 = (q / \overline{q})^{1/12} = \exp(i\pi(b^2 + b^{-2})/12)$
(eq. 6.24 repaired). -/
noncomputable def modPhiZeroSq (b : ℂ) : ℂ :=
  exp (I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 12)

theorem modPhiZeroSq_def (b : ℂ) :
    modPhiZeroSq b = exp (I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 12) := by rfl

theorem modPhiZeroSq_ne_zero (b : ℂ) : modPhiZeroSq b ≠ 0 := exp_ne_zero _

/-- Sharp repair of eq. (6.24): $(q / \overline{q})^{1/12} = \exp(i \pi (b^2 + b^{-2}) / 12) =
\exp(-i \pi \eta^2 / 3 - i \pi / 6)$. -/
theorem modPhiZeroSq_eq_eta {b : ℂ} (hb0 : b ≠ 0) :
    modPhiZeroSq b = exp (-I * Real.pi * modEta b ^ 2 / 3 - I * Real.pi / 6) := by
  rw [modPhiZeroSq_def]; congr 1
  rw [modEta_def]
  have hη : (I * (b + b⁻¹) / 2) ^ 2 = -(b ^ 2 + b⁻¹ ^ 2 + 2) / 4 := by
    rw [mul_div_assoc, mul_pow, I_sq, div_pow]; field_simp [hb0]; ring
  rw [hη]; ring

theorem faddeevDilog_inversion_eta {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (x : ℂ)
    (hx : faddeevDilogDen b x ≠ 0) (hxneg : faddeevDilogDen b (-x) ≠ 0) :
    faddeevDilog b x * faddeevDilog b (-x) =
      exp (I * Real.pi * x ^ 2 - I * Real.pi * modEta b ^ 2 / 3 - I * Real.pi / 6) := by
  have hsplit : exp (I * Real.pi * x ^ 2 + I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 12) =
      exp (I * Real.pi * x ^ 2) * modPhiZeroSq b := by
    rw [modPhiZeroSq_def, ← exp_add]
  rw [faddeevDilog_inversion hbre hbim x hx hxneg, hsplit,
    modPhiZeroSq_eq_eta (mod_b_ne_zero_of_pos hbre), ← exp_add]
  congr 1; ring

/-- Case-1 counterexample to printed eq. (6.24) (`Notes_on_q-oscillator_algebra_v5.tex:1939`):
at $b = 1 + i$, the true value $(q / \overline{q})^{1/12} = \exp(i\pi(b^2 + b^{-2})/12) =
e^{-\pi/8}$ differs from the printed expression $\exp(-i\pi\eta^2/6 - i\pi/12) = e^{-\pi/16}$. -/
theorem errata_eq_6_24_counterexample :
    let b : ℂ := 1 + I
    exp (I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 12) ≠
      exp (-I * Real.pi * modEta b ^ 2 / 6 - I * Real.pi / 12) := by
  intro b
  have hb0 : b ≠ 0 := by intro h; simpa [b] using congrArg Complex.re h
  have hbinv : b⁻¹ = (1 - I) / 2 := by
    rw [inv_eq_one_div, div_eq_div_iff hb0 two_ne_zero]; dsimp only [b]; linear_combination I_sq
  have hsum : b ^ 2 + b⁻¹ ^ 2 = 3 * I / 2 := by
    dsimp only [b] at hbinv ⊢; rw [hbinv]; ring_nf; simp only [I_sq]; ring
  have hexpL : I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 12 = ((-(Real.pi / 8) : ℝ) : ℂ) := by
    rw [hsum]; push_cast; ring_nf; simp only [I_sq]; ring
  have hη : modEta b ^ 2 = -(3 * I / 2 + 2) / 4 := by
    have h1 : modEta b = (-1 + 3 * I) / 4 := by
      rw [modEta_def]; dsimp only [b] at hbinv ⊢; rw [hbinv]; ring_nf; simp only [I_sq]; ring
    rw [h1]; ring_nf; simp only [I_sq]; ring
  have hexpR : -I * Real.pi * modEta b ^ 2 / 6 - I * Real.pi / 12 =
      ((-(Real.pi / 16) : ℝ) : ℂ) := by
    rw [hη]; push_cast; ring_nf; simp only [I_sq]; ring
  rw [hexpL, hexpR, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  intro heq
  have hreal : Real.exp (-(Real.pi / 8)) = Real.exp (-(Real.pi / 16)) :=
    Complex.ofReal_injective heq
  have hlt : -(Real.pi / 8) < -(Real.pi / 16) := by linarith [Real.pi_pos]
  exact (Real.exp_strictMono hlt).ne hreal

end Inversion

end Papers.arxiv_2508_12537
