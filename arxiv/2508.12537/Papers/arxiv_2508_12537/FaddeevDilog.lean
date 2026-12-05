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

public import Papers.arxiv_2508_12537.ModularEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Faddeev's Quantum Dilogarithm: Product Representation, Shifts & Analyticity (Section 6.4)

Formalization of the first part of Section 6.4 of Sergey Sergeev, *On algebraic structures
underlying the rational Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean
axioms:

- Faddeev's dilogarithm $\varphi(x)$ (`faddeevDilog`) via its $q$-Pochhammer product
  representation (eq. 6.18, correcting the printed RHS dummy variable $z \mapsto x$).
- Difference equations for both $b$ and $b^{-1}$ (eq. 6.17).
- Entire complex-differentiability of numerator and denominator (`faddeevDilogNum_differentiable`,
  `faddeevDilogDen_differentiable`), differentiability on `{x | faddeevDilogDen b x ≠ 0}`,
  and exact strip zero equivalence `faddeevDilogNum_eq_zero_iff_den_eq_zero_in_strip` inside
  $|\mathrm{Im}(x)| < \mathrm{Im}(\eta)$ (which covers $-\mathrm{Re}(b) < \mathrm{Im}(x) <
  \mathrm{Re}(b)$ in the strong-coupling regime $|b| = 1$).
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti Filter Topology

/-! ### Product Definition, Difference Equations (eq. 6.17–6.18) & Analyticity -/

section FaddeevDilog

/-- Numerator $(e^{2\pi(x+\eta)b}; q^2)_\infty$ of Faddeev's quantum dilogarithm (eq. 6.18). -/
noncomputable def faddeevDilogNum (b x : ℂ) : ℂ :=
  qPochhammerInf (exp (2 * Real.pi * (x + modEta b) * b)) (modQ b ^ 2)

theorem faddeevDilogNum_def (b x : ℂ) :
    faddeevDilogNum b x = qPochhammerInf (exp (2 * Real.pi * (x + modEta b) * b)) (modQ b ^ 2) :=
  by rfl

/-- Denominator $(e^{2\pi(x-\eta)/b}; \overline{q}^2)_\infty$ of Faddeev's quantum dilogarithm
(eq. 6.18). -/
noncomputable def faddeevDilogDen (b x : ℂ) : ℂ :=
  qPochhammerInf (exp (2 * Real.pi * (x - modEta b) / b)) (modQBar b ^ 2)

theorem faddeevDilogDen_def (b x : ℂ) :
    faddeevDilogDen b x =
      qPochhammerInf (exp (2 * Real.pi * (x - modEta b) / b)) (modQBar b ^ 2) := by rfl

/-- Faddeev's quantum dilogarithm $\varphi(x)$ via its $q$-Pochhammer product representation
(Section 6.4, eq. 6.18). -/
noncomputable def faddeevDilog (b x : ℂ) : ℂ :=
  faddeevDilogNum b x / faddeevDilogDen b x

theorem faddeevDilog_def (b x : ℂ) :
    faddeevDilog b x = faddeevDilogNum b x / faddeevDilogDen b x := by rfl

theorem norm_modQ_sq_lt_one {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) :
    ‖modQ b ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg (modQ b), norm_modQ_lt_one hbre hbim]

theorem norm_modQBar_sq_lt_one {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) :
    ‖modQBar b ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg (modQBar b), norm_modQBar_lt_one hbre hbim]

theorem faddeevDilogNum_eq {b : ℂ} (hb0 : b ≠ 0) (x : ℂ) :
    faddeevDilogNum b x = qPochhammerInf (-modQ b * exp (2 * Real.pi * b * x)) (modQ b ^ 2) := by
  rw [faddeevDilogNum_def, modQ_def]
  congr 1
  rw [show -exp (I * Real.pi * b ^ 2) * exp (2 * Real.pi * b * x) =
      exp (Real.pi * I) * exp (I * Real.pi * b ^ 2) * exp (2 * Real.pi * b * x) by
      rw [exp_pi_mul_I, neg_one_mul],
    ← exp_add, ← exp_add]
  congr 1; rw [modEta_def]; field_simp [hb0]; ring

theorem faddeevDilogDen_eq {b : ℂ} (hb0 : b ≠ 0) (x : ℂ) :
    faddeevDilogDen b x =
      qPochhammerInf (-modQBar b * exp (2 * Real.pi * b⁻¹ * x)) (modQBar b ^ 2) := by
  rw [faddeevDilogDen_def, modQBar_def]
  congr 1
  rw [show -exp (-I * Real.pi * b⁻¹ ^ 2) * exp (2 * Real.pi * b⁻¹ * x) =
      exp (-(Real.pi * I)) * exp (-I * Real.pi * b⁻¹ ^ 2) * exp (2 * Real.pi * b⁻¹ * x) by
      rw [exp_neg, exp_pi_mul_I, inv_neg, inv_one, neg_one_mul],
    ← exp_add, ← exp_add]
  congr 1; rw [modEta_def]; field_simp [hb0]; ring

theorem faddeevDilogNum_shift_b {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (x : ℂ) :
    faddeevDilogNum b (x - I * b / 2) =
      (1 + exp (2 * Real.pi * b * x)) * faddeevDilogNum b (x + I * b / 2) := by
  have hb0 : b ≠ 0 := mod_b_ne_zero_of_pos hbre
  have hq2 := norm_modQ_sq_lt_one hbre hbim
  rw [faddeevDilogNum_eq hb0, faddeevDilogNum_eq hb0]
  have hm : -modQ b * exp (2 * Real.pi * b * (x - I * b / 2)) = -exp (2 * Real.pi * b * x) := by
    rw [modQ_def, neg_mul, ← exp_add]; congr 2; ring
  have hp : -modQ b * exp (2 * Real.pi * b * (x + I * b / 2)) =
      (-exp (2 * Real.pi * b * x)) * modQ b ^ 2 := by
    rw [modQ_def, neg_mul, neg_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
    congr 2; push_cast; ring
  rw [hm, hp, qPochhammerInf_eq_mul_shift hq2 (-exp (2 * Real.pi * b * x)), sub_neg_eq_add]

theorem faddeevDilogDen_shift_b {b : ℂ} (hb0 : b ≠ 0) (x : ℂ) :
    faddeevDilogDen b (x - I * b / 2) = faddeevDilogDen b (x + I * b / 2) := by
  rw [faddeevDilogDen_eq hb0, faddeevDilogDen_eq hb0]
  congr 2
  rw [show 2 * Real.pi * b⁻¹ * (x + I * b / 2) =
      2 * Real.pi * b⁻¹ * (x - I * b / 2) + 2 * Real.pi * I by
      field_simp [hb0]; ring,
    exp_add, exp_two_pi_mul_I, mul_one]

/-- First Faddeev dilogarithm difference equation (eq. 6.17, exponent $-1$), cleared of
denominators. -/
theorem faddeevDilog_diff_b_mul {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (x : ℂ) :
    faddeevDilog b (x - I * b / 2) =
      (1 + exp (2 * Real.pi * b * x)) * faddeevDilog b (x + I * b / 2) := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  rw [faddeevDilog_def, faddeevDilog_def, faddeevDilogNum_shift_b hbre hbim x,
    faddeevDilogDen_shift_b hb0 x, mul_div_assoc]

/-- First Faddeev dilogarithm difference equation (Section 6.4, eq. 6.17, exponent $-1$):
$\varphi(x - i b / 2) / \varphi(x + i b / 2) = 1 + e^{2\pi x b}$. -/
theorem faddeevDilog_diff_b {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (x : ℂ)
    (hx : faddeevDilog b (x + I * b / 2) ≠ 0) :
    faddeevDilog b (x - I * b / 2) / faddeevDilog b (x + I * b / 2) =
      1 + exp (2 * Real.pi * b * x) :=
  div_eq_of_eq_mul hx (faddeevDilog_diff_b_mul hbre hbim x)

theorem faddeevDilogNum_shift_bInv {b : ℂ} (hb0 : b ≠ 0) (x : ℂ) :
    faddeevDilogNum b (x - I * b⁻¹ / 2) = faddeevDilogNum b (x + I * b⁻¹ / 2) := by
  rw [faddeevDilogNum_eq hb0, faddeevDilogNum_eq hb0]
  congr 2
  rw [show 2 * Real.pi * b * (x + I * b⁻¹ / 2) =
      2 * Real.pi * b * (x - I * b⁻¹ / 2) + 2 * Real.pi * I by
      field_simp [hb0]; ring,
    exp_add, exp_two_pi_mul_I, mul_one]

theorem faddeevDilogDen_shift_bInv {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (x : ℂ) :
    faddeevDilogDen b (x + I * b⁻¹ / 2) =
      (1 + exp (2 * Real.pi * b⁻¹ * x)) * faddeevDilogDen b (x - I * b⁻¹ / 2) := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  have hqb2 := norm_modQBar_sq_lt_one hbre hbim
  rw [faddeevDilogDen_eq hb0, faddeevDilogDen_eq hb0]
  have hp : -modQBar b * exp (2 * Real.pi * b⁻¹ * (x + I * b⁻¹ / 2)) =
      -exp (2 * Real.pi * b⁻¹ * x) := by
    rw [modQBar_def, neg_mul, ← exp_add]; congr 2; ring
  have hm : -modQBar b * exp (2 * Real.pi * b⁻¹ * (x - I * b⁻¹ / 2)) =
      (-exp (2 * Real.pi * b⁻¹ * x)) * modQBar b ^ 2 := by
    calc -modQBar b * exp (2 * Real.pi * b⁻¹ * (x - I * b⁻¹ / 2))
        = -(exp (-I * Real.pi * b⁻¹ ^ 2) * exp (2 * Real.pi * b⁻¹ * (x - I * b⁻¹ / 2))) := by
          rw [modQBar_def, neg_mul]
      _ = -(exp (2 * Real.pi * b⁻¹ * x) * exp ((2 : ℕ) * (-I * Real.pi * b⁻¹ ^ 2))) := by
          rw [← exp_add, ← exp_add]; congr 2; push_cast; ring
      _ = (-exp (2 * Real.pi * b⁻¹ * x)) * modQBar b ^ 2 := by
          rw [modQBar_def, ← exp_nat_mul]; ring
  rw [hp, hm, qPochhammerInf_eq_mul_shift hqb2 (-exp (2 * Real.pi * b⁻¹ * x)), sub_neg_eq_add]

/-- Second Faddeev dilogarithm difference equation (eq. 6.17, exponent $+1$), cleared of
denominators. -/
theorem faddeevDilog_diff_bInv_mul {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (x : ℂ)
    (hx : 1 + exp (2 * Real.pi * b⁻¹ * x) ≠ 0) :
    faddeevDilog b (x - I * b⁻¹ / 2) =
      (1 + exp (2 * Real.pi * b⁻¹ * x)) * faddeevDilog b (x + I * b⁻¹ / 2) := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  rw [faddeevDilog_def, faddeevDilog_def, faddeevDilogNum_shift_bInv hb0 x,
    faddeevDilogDen_shift_bInv hbre hbim x, ← mul_div_assoc, mul_div_mul_left _ _ hx]

/-- Second Faddeev dilogarithm difference equation (Section 6.4, eq. 6.17, exponent $+1$):
$\varphi(x - i b^{-1} / 2) / \varphi(x + i b^{-1} / 2) = 1 + e^{2\pi x b^{-1}}$. -/
theorem faddeevDilog_diff_bInv {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (x : ℂ)
    (hx : faddeevDilog b (x + I * b⁻¹ / 2) ≠ 0) :
    faddeevDilog b (x - I * b⁻¹ / 2) / faddeevDilog b (x + I * b⁻¹ / 2) =
      1 + exp (2 * Real.pi * b⁻¹ * x) := by
  have hne : 1 + exp (2 * Real.pi * b⁻¹ * x) ≠ 0 := by
    intro h0
    apply hx
    rw [faddeevDilog_def, faddeevDilogDen_shift_bInv hbre hbim x, h0, zero_mul, div_zero]
  exact div_eq_of_eq_mul hx (faddeevDilog_diff_bInv_mul hbre hbim x hne)

theorem faddeevDilogNum_differentiable {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) :
    Differentiable ℂ (faddeevDilogNum b) := by
  rw [show faddeevDilogNum b = fun x =>
      qPochhammerInf (exp (2 * Real.pi * (x + modEta b) * b)) (modQ b ^ 2) from
    funext (faddeevDilogNum_def b)]
  exact (TauCeti.differentiable_qPochhammerInf_left (norm_modQ_sq_lt_one hbre hbim)).comp
    (by fun_prop)

theorem faddeevDilogDen_differentiable {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) :
    Differentiable ℂ (faddeevDilogDen b) := by
  rw [show faddeevDilogDen b = fun x =>
      qPochhammerInf (exp (2 * Real.pi * (x - modEta b) / b)) (modQBar b ^ 2) from
    funext (faddeevDilogDen_def b)]
  exact (TauCeti.differentiable_qPochhammerInf_left (norm_modQBar_sq_lt_one hbre hbim)).comp
    (by fun_prop)

/-- Faddeev's dilogarithm is complex-differentiable on the open complement of the denominator
zero locus. -/
theorem faddeevDilog_differentiableOn {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) :
    DifferentiableOn ℂ (faddeevDilog b) {x : ℂ | faddeevDilogDen b x ≠ 0} :=
  (faddeevDilogNum_differentiable hbre hbim).differentiableOn.div
    (faddeevDilogDen_differentiable hbre hbim).differentiableOn (fun _ hx => hx)

theorem faddeevDilogNum_zero_ne_zero {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) :
    faddeevDilogNum b 0 ≠ 0 := by
  rw [faddeevDilogNum_eq (mod_b_ne_zero_of_pos hbre) 0, mul_zero, exp_zero, mul_one]
  exact qPochhammerInf_ne_zero_of_norm_lt_one (norm_modQ_sq_lt_one hbre hbim)
    (by simpa using norm_modQ_lt_one hbre hbim)

theorem faddeevDilogDen_zero_ne_zero {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) :
    faddeevDilogDen b 0 ≠ 0 := by
  rw [faddeevDilogDen_eq (mod_b_ne_zero_of_pos hbre) 0, mul_zero, exp_zero, mul_one]
  exact qPochhammerInf_ne_zero_of_norm_lt_one (norm_modQBar_sq_lt_one hbre hbim)
    (by simpa using norm_modQBar_lt_one hbre hbim)

theorem faddeevDilog_zero_ne_zero {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) :
    faddeevDilog b 0 ≠ 0 :=
  div_ne_zero (faddeevDilogNum_zero_ne_zero hbre hbim) (faddeevDilogDen_zero_ne_zero hbre hbim)

theorem faddeevDilogNum_neg_eta_eq_zero (b : ℂ) : faddeevDilogNum b (-modEta b) = 0 := by
  rw [faddeevDilogNum_def, neg_add_cancel, mul_zero, zero_mul, exp_zero, qPochhammerInf_one_left]

theorem faddeevDilogDen_eta_eq_zero (b : ℂ) : faddeevDilogDen b (modEta b) = 0 := by
  rw [faddeevDilogDen_def, sub_self, mul_zero, zero_div, exp_zero, qPochhammerInf_one_left]

private lemma qPochhammerInf_eq_zero_of_mul_pow {a q : ℂ} (hq : ‖q‖ < 1) {n : ℕ}
    (hn : a * q ^ n = 1) : qPochhammerInf a q = 0 := by
  rw [qPochhammerInf_eq_qPochhammer_mul hq a (n + 1),
    qPochhammer_eq_zero_iff.mpr ⟨n, Nat.lt_succ_self n, hn⟩, zero_mul]

private lemma exists_pow_eq_one_of_qPochhammerInf_eq_zero {a q : ℂ} (hq : ‖q‖ < 1)
    (h0 : qPochhammerInf a q = 0) : ∃ n : ℕ, a * q ^ n = 1 := by
  by_contra h
  push Not at h
  exact qPochhammerInf_ne_zero hq h h0

private lemma modEta_im {b : ℂ} : (modEta b).im = (b.re + (b⁻¹).re) / 2 := by
  rw [modEta_def, show I * (b + b⁻¹) / 2 = ((1 / 2 : ℝ) : ℂ) * ((b + b⁻¹) * I) by
      push_cast; ring,
    Complex.im_ofReal_mul, Complex.mul_I_im, Complex.add_re]
  ring

private lemma inv_re_pos_of_re_pos {b : ℂ} (hbre : 0 < b.re) : 0 < (b⁻¹).re := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  rw [inv_re]; exact div_pos hbre (Complex.normSq_pos.mpr hb0)

private lemma im_half_I_linear (α β : ℝ) (u v : ℂ) :
    ((I / 2) * ((α : ℂ) * u + (β : ℂ) * v)).im = (α * u.re + β * v.re) / 2 := by
  rw [show (I / 2) * ((α : ℂ) * u + (β : ℂ) * v) =
      ((1 / 2 : ℝ) : ℂ) * (((α : ℂ) * u + (β : ℂ) * v) * I) by push_cast; ring,
    Complex.im_ofReal_mul, Complex.mul_I_im, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

/-- Strip pole-cancellation (eq. 6.17–6.18): inside $\mathrm{Im}(x) < \mathrm{Im}(\eta) =
(\mathrm{Re}(b) + \mathrm{Re}(b^{-1})) / 2$, every zero of the denominator `faddeevDilogDen b x`
is simultaneously a zero of the numerator `faddeevDilogNum b x`. -/
theorem faddeevDilogDen_zero_implies_num_zero_in_strip {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {x : ℂ} (hx : x.im < (modEta b).im) (hden : faddeevDilogDen b x = 0) :
    faddeevDilogNum b x = 0 := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  rw [faddeevDilogDen_eq hb0] at hden
  obtain ⟨n, hn⟩ := exists_pow_eq_one_of_qPochhammerInf_eq_zero (norm_modQBar_sq_lt_one hbre hbim)
    hden
  have hexp : exp (2 * Real.pi * b⁻¹ * x - (2 * (n : ℂ) + 1) * I * Real.pi * b⁻¹ ^ 2 -
      I * Real.pi) = 1 := by
    calc exp (2 * Real.pi * b⁻¹ * x - (2 * (n : ℂ) + 1) * I * Real.pi * b⁻¹ ^ 2 - I * Real.pi)
        = exp (-(Real.pi * I)) * exp (-I * Real.pi * b⁻¹ ^ 2) * exp (2 * Real.pi * b⁻¹ * x) *
            exp ((n : ℕ) * ((2 : ℕ) * (-I * Real.pi * b⁻¹ ^ 2))) := by
          rw [← exp_add, ← exp_add, ← exp_add]; congr 1; push_cast; ring
      _ = -modQBar b * exp (2 * Real.pi * b⁻¹ * x) * (modQBar b ^ 2) ^ n := by
          rw [exp_neg, exp_pi_mul_I, inv_neg, inv_one, neg_one_mul,
            modQBar_def, ← exp_nat_mul, ← exp_nat_mul]
      _ = 1 := hn
  obtain ⟨k, hk⟩ := exp_eq_one_iff.mp hexp
  have hx_eq : x = (I / 2) * ((2 * (k : ℂ) + 1) * b + (2 * (n : ℂ) + 1) * b⁻¹) := by
    have hmul : 2 * Real.pi * b⁻¹ * x =
        2 * Real.pi * b⁻¹ * ((I / 2) * ((2 * (k : ℂ) + 1) * b + (2 * (n : ℂ) + 1) * b⁻¹)) := by
      rw [show 2 * Real.pi * b⁻¹ * x =
          (2 * (k : ℂ) + 1) * (Real.pi * I) + (2 * (n : ℂ) + 1) * I * Real.pi * b⁻¹ ^ 2 by
          linear_combination hk]
      field_simp [hb0]
    exact mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
        (inv_ne_zero hb0)) hmul
  have hx_im : x.im = ((2 * (k : ℝ) + 1) * b.re + (2 * (n : ℝ) + 1) * (b⁻¹).re) / 2 := by
    rw [hx_eq]
    simpa [Int.cast_ofNat] using im_half_I_linear (2 * (k : ℝ) + 1) (2 * (n : ℝ) + 1) b b⁻¹
  have hbrei : 0 < (b⁻¹).re := inv_re_pos_of_re_pos hbre
  have hk_neg : k < 0 := by
    by_contra hk0
    push Not at hk0
    have hk_r : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      linarith
    have hn_r : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hge : (modEta b).im ≤ x.im := by
      rw [modEta_im, hx_im]; nlinarith
    linarith
  set m : ℕ := (-k - 1).toNat
  have hm_eq : -(2 * (m : ℂ) + 1) = 2 * (k : ℂ) + 1 := by
    have hm_int : (m : ℤ) = -k - 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast (show -(2 * (m : ℤ) + 1) = 2 * k + 1 by omega)
  rw [faddeevDilogNum_eq hb0]
  refine qPochhammerInf_eq_zero_of_mul_pow (norm_modQ_sq_lt_one hbre hbim) (n := m) ?_
  have hpow : exp (I * Real.pi * b ^ 2) * exp (2 * Real.pi * b * x) *
      exp ((m : ℕ) * ((2 : ℕ) * (I * Real.pi * b ^ 2))) =
      exp (((2 * n + 1 : ℕ) : ℂ) * (Real.pi * I)) := by
    rw [← exp_add, ← exp_add]
    congr 1; rw [hx_eq, ← hm_eq]; push_cast; field_simp [hb0]; ring
  have hodd : ((-1 : ℂ)) ^ (2 * n + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  calc -modQ b * exp (2 * Real.pi * b * x) * (modQ b ^ 2) ^ m
      = -(exp (I * Real.pi * b ^ 2) * exp (2 * Real.pi * b * x) *
          exp ((m : ℕ) * ((2 : ℕ) * (I * Real.pi * b ^ 2)))) := by
        rw [modQ_def, ← exp_nat_mul, ← exp_nat_mul]; ring
    _ = -exp (((2 * n + 1 : ℕ) : ℂ) * (Real.pi * I)) := by rw [hpow]
    _ = -((-1 : ℂ) ^ (2 * n + 1)) := by rw [exp_nat_mul, exp_pi_mul_I]
    _ = 1 := by rw [hodd, neg_neg]

/-- Strip zero-cancellation (eq. 6.17–6.18): inside $-\mathrm{Im}(\eta) < \mathrm{Im}(x)$,
every zero of the numerator `faddeevDilogNum b x` is simultaneously a zero of the denominator
`faddeevDilogDen b x`. -/
theorem faddeevDilogNum_zero_implies_den_zero_in_strip {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {x : ℂ} (hx : -(modEta b).im < x.im) (hnum : faddeevDilogNum b x = 0) :
    faddeevDilogDen b x = 0 := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  rw [faddeevDilogNum_eq hb0] at hnum
  obtain ⟨m, hm⟩ := exists_pow_eq_one_of_qPochhammerInf_eq_zero (norm_modQ_sq_lt_one hbre hbim)
    hnum
  have hexp : exp (2 * Real.pi * b * x + (2 * (m : ℂ) + 1) * I * Real.pi * b ^ 2 +
      I * Real.pi) = 1 := by
    calc exp (2 * Real.pi * b * x + (2 * (m : ℂ) + 1) * I * Real.pi * b ^ 2 + I * Real.pi)
        = exp (Real.pi * I) * exp (I * Real.pi * b ^ 2) * exp (2 * Real.pi * b * x) *
            exp ((m : ℕ) * ((2 : ℕ) * (I * Real.pi * b ^ 2))) := by
          rw [← exp_add, ← exp_add, ← exp_add]; congr 1; push_cast; ring
      _ = -modQ b * exp (2 * Real.pi * b * x) * (modQ b ^ 2) ^ m := by
          rw [exp_pi_mul_I, neg_one_mul, modQ_def, ← exp_nat_mul, ← exp_nat_mul]
      _ = 1 := hm
  obtain ⟨k, hk⟩ := exp_eq_one_iff.mp hexp
  have hx_eq : x = (I / 2) * (-(2 * (m : ℂ) + 1) * b + (2 * (k : ℂ) - 1) * b⁻¹) := by
    have hmul : 2 * Real.pi * b * x =
        2 * Real.pi * b * ((I / 2) * (-(2 * (m : ℂ) + 1) * b + (2 * (k : ℂ) - 1) * b⁻¹)) := by
      rw [show 2 * Real.pi * b * x =
          (2 * (k : ℂ) - 1) * (Real.pi * I) - (2 * (m : ℂ) + 1) * I * Real.pi * b ^ 2 by
          linear_combination hk]
      field_simp [hb0]; ring
    exact mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) hb0) hmul
  have hx_im : x.im = (-(2 * (m : ℝ) + 1) * b.re + (2 * (k : ℝ) - 1) * (b⁻¹).re) / 2 := by
    rw [hx_eq]
    simpa [Int.cast_ofNat] using im_half_I_linear (-(2 * (m : ℝ) + 1)) (2 * (k : ℝ) - 1) b b⁻¹
  have hbrei : 0 < (b⁻¹).re := inv_re_pos_of_re_pos hbre
  have hk_pos : 0 < k := by
    by_contra hk0
    push Not at hk0
    have hk_r : 2 * (k : ℝ) - 1 ≤ -1 := by
      have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      linarith
    have hm_r : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hle : x.im ≤ -(modEta b).im := by
      rw [modEta_im, hx_im]; nlinarith
    linarith
  set n : ℕ := (k - 1).toNat
  have hn_eq : (2 * (n : ℂ) + 1) = 2 * (k : ℂ) - 1 := by
    have hn_int : (n : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast (show (2 * (n : ℤ) + 1) = 2 * k - 1 by omega)
  rw [faddeevDilogDen_eq hb0]
  refine qPochhammerInf_eq_zero_of_mul_pow (norm_modQBar_sq_lt_one hbre hbim) (n := n) ?_
  have hpow : exp (-I * Real.pi * b⁻¹ ^ 2) * exp (2 * Real.pi * b⁻¹ * x) *
      exp ((n : ℕ) * ((2 : ℕ) * (-I * Real.pi * b⁻¹ ^ 2))) =
      exp (-(((2 * m + 1 : ℕ) : ℂ) * (Real.pi * I))) := by
    rw [← exp_add, ← exp_add]
    congr 1; rw [hx_eq, ← hn_eq]; push_cast; field_simp [hb0]; ring
  have hodd : ((-1 : ℂ)) ^ (2 * m + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  calc -modQBar b * exp (2 * Real.pi * b⁻¹ * x) * (modQBar b ^ 2) ^ n
      = -(exp (-I * Real.pi * b⁻¹ ^ 2) * exp (2 * Real.pi * b⁻¹ * x) *
          exp ((n : ℕ) * ((2 : ℕ) * (-I * Real.pi * b⁻¹ ^ 2)))) := by
        rw [modQBar_def, ← exp_nat_mul, ← exp_nat_mul]; ring
    _ = -exp (-(((2 * m + 1 : ℕ) : ℂ) * (Real.pi * I))) := by rw [hpow]
    _ = -(((-1 : ℂ) ^ (2 * m + 1))⁻¹) := by rw [exp_neg, exp_nat_mul, exp_pi_mul_I]
    _ = 1 := by rw [hodd, inv_neg, inv_one, neg_neg]

/-- Inside the strip $|\mathrm{Im}(x)| < \mathrm{Im}(\eta)$, numerator and denominator zeros of
Faddeev's quantum dilogarithm coincide identically. -/
theorem faddeevDilogNum_eq_zero_iff_den_eq_zero_in_strip {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {x : ℂ} (hx : |x.im| < (modEta b).im) :
    faddeevDilogNum b x = 0 ↔ faddeevDilogDen b x = 0 :=
  ⟨faddeevDilogNum_zero_implies_den_zero_in_strip hbre hbim (neg_lt_of_abs_lt hx),
   faddeevDilogDen_zero_implies_num_zero_in_strip hbre hbim (lt_of_abs_lt hx)⟩

theorem modEta_strongCoupling_im {θ : ℝ} :
    (modEta (exp (I * θ))).im = (exp (I * θ)).re := by
  have hinv : (exp (I * θ))⁻¹ = star (exp (I * θ)) := (star_strongCoupling_b θ).symm
  rw [modEta_im, hinv, Complex.star_def, Complex.conj_re]; ring

/-- In the strong-coupling regime $b = e^{i\theta}$ ($0 < \theta < \pi / 2$), the analyticity
strip $|\mathrm{Im}(x)| < \mathrm{Re}(b)$ coincides with $|\mathrm{Im}(x)| < \mathrm{Im}(\eta)$
(eq. 6.17–6.18), so every denominator zero cancels against the numerator. -/
theorem faddeevDilogDen_zero_implies_num_zero_strongCoupling {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2) {x : ℂ} (hx : |x.im| < (exp (I * θ)).re) :
    faddeevDilogNum (exp (I * θ)) x = 0 ↔ faddeevDilogDen (exp (I * θ)) x = 0 :=
  faddeevDilogNum_eq_zero_iff_den_eq_zero_in_strip (strongCoupling_re_pos hθ0 hθpi)
    (strongCoupling_im_pos hθ0 hθpi) (by rwa [modEta_strongCoupling_im])

end FaddeevDilog

end Papers.arxiv_2508_12537
