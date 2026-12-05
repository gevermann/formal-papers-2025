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

public import Papers.arxiv_2508_12537.Defs
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modular Representations of the Generalised $q$-Oscillator Algebra (Section 6.1)

Formalization of Section 6.1 (`M-Section`) of Sergey Sergeev, *On algebraic structures underlying
the rational Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean axioms:

- Modular parameters (`M1`, `S`, $\eta$) and domain bounds $\|q\|, \|\overline{q}\| < 1$ for
  $\mathrm{Re}(b) > 0, \mathrm{Im}(b) > 0$.
- Strong-coupling conjugation $b = e^{i\theta}$ ($0 < \theta < \pi/2$, `star_strongCoupling_b`),
  relating primary and dual parameters and modular representations.
- Faddeev's modular double $\mathcal{W}_{q,\overline{q}}$ (eq. `genmod`) and commutation laws.
- Primary and dual modular representations `MF` (`modRepMF`, `modRepMFBar`, eq. 6.5) and `MV`
  (`modRepMV`, eq. 6.7) as `GenQOscillator.RepTuple`s, with non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex GenQOscillator

/-! ## Section 6.1: Modular Parameters and Strong-Coupling Regime -/

section ModularParams

/-- Primary modular deformation parameter $q = \exp(i \pi b^2)$ (eq. `M1`). -/
noncomputable def modQ (b : ℂ) : ℂ := exp (I * Real.pi * b ^ 2)
theorem modQ_def (b : ℂ) : modQ b = exp (I * Real.pi * b ^ 2) := by rfl

/-- Dual modular deformation parameter $\overline{q} = \exp(-i \pi b^{-2})$ (eq. `M1`). -/
noncomputable def modQBar (b : ℂ) : ℂ := exp (-I * Real.pi * b⁻¹ ^ 2)
theorem modQBar_def (b : ℂ) : modQBar b = exp (-I * Real.pi * b⁻¹ ^ 2) := by rfl

/-- Half-exponent $q^{1/2} = \exp(i \pi b^2 / 2)$. -/
noncomputable def modQHalf (b : ℂ) : ℂ := exp (I * Real.pi * b ^ 2 / 2)
theorem modQHalf_def (b : ℂ) : modQHalf b = exp (I * Real.pi * b ^ 2 / 2) := by rfl

/-- Dual half-exponent $\overline{q}^{1/2} = \exp(-i \pi b^{-2} / 2)$. -/
noncomputable def modQBarHalf (b : ℂ) : ℂ := exp (-I * Real.pi * b⁻¹ ^ 2 / 2)
theorem modQBarHalf_def (b : ℂ) : modQBarHalf b = exp (-I * Real.pi * b⁻¹ ^ 2 / 2) := by rfl

/-- Quarter-exponent $q^{1/4} = \exp(i \pi b^2 / 4)$. -/
noncomputable def modQQtr (b : ℂ) : ℂ := exp (I * Real.pi * b ^ 2 / 4)
theorem modQQtr_def (b : ℂ) : modQQtr b = exp (I * Real.pi * b ^ 2 / 4) := by rfl

/-- Dual quarter-exponent $\overline{q}^{1/4} = \exp(-i \pi b^{-2} / 4)$. -/
noncomputable def modQBarQtr (b : ℂ) : ℂ := exp (-I * Real.pi * b⁻¹ ^ 2 / 4)
theorem modQBarQtr_def (b : ℂ) : modQBarQtr b = exp (-I * Real.pi * b⁻¹ ^ 2 / 4) := by rfl

/-- Primary spectral exponential $u(x) = \exp(\pi b x)$ (eq. `M1`). -/
noncomputable def modU (b x : ℂ) : ℂ := exp (Real.pi * b * x)
theorem modU_def (b x : ℂ) : modU b x = exp (Real.pi * b * x) := by rfl

/-- Dual spectral exponential $\overline{u}(x) = \exp(\pi b^{-1} x)$ (eq. `M1`). -/
noncomputable def modUBar (b x : ℂ) : ℂ := exp (Real.pi * b⁻¹ * x)
theorem modUBar_def (b x : ℂ) : modUBar b x = exp (Real.pi * b⁻¹ * x) := by rfl

/-- Primary eigenvalue parameter $k(\sigma) = -q^{1/2} \exp(\pi b \sigma)$ (eq. `M1`). -/
noncomputable def modK (b σ : ℂ) : ℂ := -modQHalf b * exp (Real.pi * b * σ)
theorem modK_def (b σ : ℂ) : modK b σ = -modQHalf b * exp (Real.pi * b * σ) := by rfl

/-- Dual eigenvalue parameter $\overline{k}(\sigma) = -\overline{q}^{1/2} \exp(\pi b^{-1}\sigma)$
(eq. `M1`). -/
noncomputable def modKBar (b σ : ℂ) : ℂ := -modQBarHalf b * exp (Real.pi * b⁻¹ * σ)
theorem modKBar_def (b σ : ℂ) : modKBar b σ = -modQBarHalf b * exp (Real.pi * b⁻¹ * σ) := by rfl

/-- Primary $\chi$-parameter $z(\sigma) = \exp(-2 \pi b \sigma)$ (eq. `M1`). -/
noncomputable def modZ (b σ : ℂ) : ℂ := exp (-2 * Real.pi * b * σ)
theorem modZ_def (b σ : ℂ) : modZ b σ = exp (-2 * Real.pi * b * σ) := by rfl

/-- Dual $\chi$-parameter $\overline{z}(\sigma) = \exp(-2 \pi b^{-1} \sigma)$ (eq. `M1`). -/
noncomputable def modZBar (b σ : ℂ) : ℂ := exp (-2 * Real.pi * b⁻¹ * σ)
theorem modZBar_def (b σ : ℂ) : modZBar b σ = exp (-2 * Real.pi * b⁻¹ * σ) := by rfl

/-- Modular measure factor $S(x) = 2 \sinh(\pi b x) \sinh(\pi b^{-1} x)$ (eq. `S`). -/
noncomputable def modS (b x : ℂ) : ℂ := 2 * sinh (Real.pi * b * x) * sinh (Real.pi * b⁻¹ * x)
theorem modS_def (b x : ℂ) :
    modS b x = 2 * sinh (Real.pi * b * x) * sinh (Real.pi * b⁻¹ * x) := by rfl

/-- Modular crossing parameter $\eta = i (b + b^{-1}) / 2$ (eq. 6.19). -/
noncomputable def modEta (b : ℂ) : ℂ := I * (b + b⁻¹) / 2
theorem modEta_def (b : ℂ) : modEta b = I * (b + b⁻¹) / 2 := by rfl

theorem modQ_ne_zero (b : ℂ) : modQ b ≠ 0 := exp_ne_zero _
theorem modQBar_ne_zero (b : ℂ) : modQBar b ≠ 0 := exp_ne_zero _
theorem modQHalf_ne_zero (b : ℂ) : modQHalf b ≠ 0 := exp_ne_zero _
theorem modQBarHalf_ne_zero (b : ℂ) : modQBarHalf b ≠ 0 := exp_ne_zero _
theorem modQQtr_ne_zero (b : ℂ) : modQQtr b ≠ 0 := exp_ne_zero _
theorem modQBarQtr_ne_zero (b : ℂ) : modQBarQtr b ≠ 0 := exp_ne_zero _
theorem modU_ne_zero (b x : ℂ) : modU b x ≠ 0 := exp_ne_zero _
theorem modUBar_ne_zero (b x : ℂ) : modUBar b x ≠ 0 := exp_ne_zero _
theorem modZ_ne_zero (b σ : ℂ) : modZ b σ ≠ 0 := exp_ne_zero _
theorem modZBar_ne_zero (b σ : ℂ) : modZBar b σ ≠ 0 := exp_ne_zero _
theorem modK_ne_zero (b σ : ℂ) : modK b σ ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (modQHalf_ne_zero b)) (exp_ne_zero _)
theorem modKBar_ne_zero (b σ : ℂ) : modKBar b σ ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (modQBarHalf_ne_zero b)) (exp_ne_zero _)

private lemma exp_half_sq (z : ℂ) : exp (z / 2) ^ 2 = exp z := by
  rw [← exp_nat_mul]; congr 1; push_cast; ring
theorem modQHalf_sq (b : ℂ) : modQHalf b ^ 2 = modQ b := exp_half_sq _
theorem modQBarHalf_sq (b : ℂ) : modQBarHalf b ^ 2 = modQBar b := exp_half_sq _
theorem modQQtr_sq (b : ℂ) : modQQtr b ^ 2 = modQHalf b := by
  rw [modQQtr_def, modQHalf_def, ← exp_nat_mul]; congr 1; push_cast; ring
theorem modQBarQtr_sq (b : ℂ) : modQBarQtr b ^ 2 = modQBarHalf b := by
  rw [modQBarQtr_def, modQBarHalf_def, ← exp_nat_mul]; congr 1; push_cast; ring

theorem mod_b_ne_zero_of_pos {b : ℂ} (hbre : 0 < b.re) : b ≠ 0 :=
  fun h => lt_irrefl (0 : ℝ) (by rwa [h, zero_re] at hbre)
private lemma b_sq_im_pos {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) : 0 < (b ^ 2).im := by
  rw [sq, mul_im]; nlinarith
private lemma norm_exp_I_pi_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖exp (I * Real.pi * τ)‖ < 1 := by
  rw [Complex.norm_exp, show (I * Real.pi * τ).re = -(Real.pi * τ.im) by
    rw [show I * (Real.pi : ℂ) * τ = ((Real.pi : ℂ) * τ) * I by ring, mul_I_re, im_ofReal_mul],
    Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

/-- In the standard modular regime $\mathrm{Re}(b) > 0, \mathrm{Im}(b) > 0$, $\|q\| < 1$. -/
theorem norm_modQ_lt_one {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) : ‖modQ b‖ < 1 :=
  norm_exp_I_pi_lt_one (b_sq_im_pos hbre hbim)

/-- In the standard modular regime $\mathrm{Re}(b) > 0, \mathrm{Im}(b) > 0$,
$\|\overline{q}\| < 1$. -/
theorem norm_modQBar_lt_one {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) : ‖modQBar b‖ < 1 := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  rw [modQBar_def, show -I * Real.pi * b⁻¹ ^ 2 = I * Real.pi * (-b⁻¹ ^ 2) by ring]
  refine norm_exp_I_pi_lt_one ?_
  rw [show -b⁻¹ ^ 2 = -1 / b ^ 2 by field_simp [hb0], neg_div, neg_im, one_div, inv_im, neg_div,
    neg_neg]
  exact div_pos (b_sq_im_pos hbre hbim) (normSq_pos.mpr (pow_ne_zero 2 hb0))

/-- Relation $z = q / k^2$ (eq. `M1`). -/
theorem modZ_eq (b σ : ℂ) : modZ b σ = modQ b / modK b σ ^ 2 := by
  rw [modZ_def, modK_def, mul_pow, neg_sq, modQHalf_sq, ← exp_nat_mul, div_mul_eq_div_div,
    div_self (modQ_ne_zero b), one_div, ← exp_neg]; congr 1; push_cast; ring

/-- Relation $\overline{z} = \overline{q} / \overline{k}^2$ (eq. `M1`). -/
theorem modZBar_eq (b σ : ℂ) : modZBar b σ = modQBar b / modKBar b σ ^ 2 := by
  rw [modZBar_def, modKBar_def, mul_pow, neg_sq, modQBarHalf_sq, ← exp_nat_mul,
    div_mul_eq_div_div, div_self (modQBar_ne_zero b), one_div, ← exp_neg]
  congr 1; push_cast; ring

theorem two_mul_sinh_modU (b x : ℂ) :
    2 * sinh (Real.pi * b * x) = modU b x - (modU b x)⁻¹ := by
  rw [two_sinh, modU_def, exp_neg]
theorem two_mul_sinh_modUBar (b x : ℂ) :
    2 * sinh (Real.pi * b⁻¹ * x) = modUBar b x - (modUBar b x)⁻¹ := by
  rw [two_sinh, modUBar_def, exp_neg]
theorem modU_neg (b x : ℂ) : modU b (-x) = (modU b x)⁻¹ := by
  rw [modU_def, modU_def, ← exp_neg]; congr 1; ring
theorem modUBar_neg (b x : ℂ) : modUBar b (-x) = (modUBar b x)⁻¹ := by
  rw [modUBar_def, modUBar_def, ← exp_neg]; congr 1; ring
theorem modU_add_I_mul (b x : ℂ) : modU b (x + I * b) = modQ b * modU b x := by
  rw [modU_def, modQ_def, modU_def, ← exp_add]; congr 1; ring
theorem modU_sub_I_mul (b x : ℂ) : modU b (x - I * b) = (modQ b)⁻¹ * modU b x := by
  rw [modU_def, modQ_def, modU_def, ← exp_neg, ← exp_add]; congr 1; ring
theorem modU_add_I_div {b : ℂ} (hb : b ≠ 0) (x : ℂ) : modU b (x + I * b⁻¹) = -modU b x := by
  rw [modU_def, modU_def, show Real.pi * b * (x + I * b⁻¹) = Real.pi * b * x + Real.pi * I by
    field_simp [hb], exp_add, exp_pi_mul_I, mul_neg_one]
theorem modU_sub_I_div {b : ℂ} (hb : b ≠ 0) (x : ℂ) : modU b (x - I * b⁻¹) = -modU b x := by
  have h := modU_add_I_div hb (x - I * b⁻¹); rw [sub_add_cancel] at h; rw [h, neg_neg]
theorem modUBar_sub_I_div (b x : ℂ) : modUBar b (x - I * b⁻¹) = modQBar b * modUBar b x := by
  rw [modUBar_def, modQBar_def, modUBar_def, ← exp_add]; congr 1; ring
theorem modUBar_add_I_div (b x : ℂ) : modUBar b (x + I * b⁻¹) = (modQBar b)⁻¹ * modUBar b x := by
  rw [modUBar_def, modQBar_def, modUBar_def, ← exp_neg, ← exp_add]; congr 1; ring
theorem modUBar_add_I_mul {b : ℂ} (hb : b ≠ 0) (x : ℂ) :
    modUBar b (x + I * b) = -modUBar b x := by
  rw [modUBar_def, modUBar_def, show Real.pi * b⁻¹ * (x + I * b) = Real.pi * b⁻¹ * x + Real.pi * I
    by field_simp [hb], exp_add, exp_pi_mul_I, mul_neg_one]
theorem modUBar_sub_I_mul {b : ℂ} (hb : b ≠ 0) (x : ℂ) :
    modUBar b (x - I * b) = -modUBar b x := by
  have h := modUBar_add_I_mul hb (x - I * b); rw [sub_add_cancel] at h; rw [h, neg_neg]
theorem modK_add_I_mul (b σ : ℂ) : modK b (σ + I * b) = modQ b * modK b σ := by
  rw [modK_def, modK_def, modQ_def, mul_left_comm, ← exp_add]; congr 2; ring
theorem modK_sub_I_mul (b σ : ℂ) : modK b (σ - I * b) = (modQ b)⁻¹ * modK b σ := by
  rw [modK_def, modK_def, modQ_def, mul_left_comm, ← exp_neg, ← exp_add]; congr 2; ring
theorem modKBar_sub_I_div (b σ : ℂ) : modKBar b (σ - I * b⁻¹) = modQBar b * modKBar b σ := by
  rw [modKBar_def, modKBar_def, modQBar_def, mul_left_comm, ← exp_add]; congr 2; ring
theorem modKBar_add_I_div (b σ : ℂ) : modKBar b (σ + I * b⁻¹) = (modQBar b)⁻¹ * modKBar b σ := by
  rw [modKBar_def, modKBar_def, modQBar_def, mul_left_comm, ← exp_neg, ← exp_add]; congr 2; ring
theorem modZ_add_I_mul (b σ : ℂ) : modZ b (σ + I * b) = (modQ b)⁻¹ ^ 2 * modZ b σ := by
  rw [modZ_def, modZ_def, modQ_def, inv_pow, ← exp_nat_mul, ← exp_neg, ← exp_add]
  congr 1; push_cast; ring
theorem modZ_sub_I_mul (b σ : ℂ) : modZ b (σ - I * b) = modQ b ^ 2 * modZ b σ := by
  rw [modZ_def, modZ_def, modQ_def, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
theorem modZBar_add_I_mul {b : ℂ} (hb : b ≠ 0) (σ : ℂ) : modZBar b (σ + I * b) = modZBar b σ := by
  rw [modZBar_def, modZBar_def, show -2 * Real.pi * b⁻¹ * (σ + I * b) =
    -2 * Real.pi * b⁻¹ * σ + -(2 * Real.pi * I) by field_simp [hb]; ring,
    exp_add, exp_neg, exp_two_pi_mul_I, inv_one, mul_one]
theorem modZBar_sub_I_mul {b : ℂ} (hb : b ≠ 0) (σ : ℂ) : modZBar b (σ - I * b) = modZBar b σ := by
  have h := modZBar_add_I_mul hb (σ - I * b); rw [sub_add_cancel] at h; exact h.symm
theorem modZBar_add_I_div (b σ : ℂ) : modZBar b (σ + I * b⁻¹) = modQBar b ^ 2 * modZBar b σ := by
  rw [modZBar_def, modZBar_def, modQBar_def, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
theorem modZBar_sub_I_div (b σ : ℂ) :
    modZBar b (σ - I * b⁻¹) = (modQBar b)⁻¹ ^ 2 * modZBar b σ := by
  rw [modZBar_def, modZBar_def, modQBar_def, inv_pow, ← exp_nat_mul, ← exp_neg, ← exp_add]
  congr 1; push_cast; ring

/-! ### Strong-coupling regime $b = e^{i\theta}$ ($0 < \theta < \pi / 2$) -/

section StrongCoupling
theorem strongCoupling_re_pos {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2) :
    0 < (exp (I * θ)).re := by
  rw [mul_comm I (θ : ℂ), exp_mul_I]
  simp only [add_re, cos_ofReal_re, mul_re, sin_ofReal_re, sin_ofReal_im, I_re, I_im, mul_zero]
  linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩]
theorem strongCoupling_im_pos {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2) :
    0 < (exp (I * θ)).im := by
  rw [mul_comm I (θ : ℂ), exp_mul_I, add_im, cos_ofReal_im, mul_im, sin_ofReal_re,
    sin_ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero, zero_add]
  exact Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
private lemma star_exp_eq (z : ℂ) : star (exp z) = exp (star z) := (exp_conj z).symm
theorem star_strongCoupling_b (θ : ℝ) : star (exp (I * θ)) = (exp (I * θ))⁻¹ := by
  rw [star_exp_eq, ← exp_neg]; congr 1; simp [mul_comm]
theorem star_modQ_strongCoupling (θ : ℝ) : star (modQ (exp (I * θ))) = modQBar (exp (I * θ)) := by
  rw [modQ_def, modQBar_def, star_exp_eq]; congr 1; simp [star_strongCoupling_b]
theorem star_modQHalf_strongCoupling (θ : ℝ) :
    star (modQHalf (exp (I * θ))) = modQBarHalf (exp (I * θ)) := by
  rw [modQHalf_def, modQBarHalf_def, star_exp_eq]; congr 1; simp [star_strongCoupling_b]
theorem star_modQQtr_strongCoupling (θ : ℝ) :
    star (modQQtr (exp (I * θ))) = modQBarQtr (exp (I * θ)) := by
  rw [modQQtr_def, modQBarQtr_def, star_exp_eq]; congr 1; simp [star_strongCoupling_b]
theorem star_modU_strongCoupling (θ x : ℝ) :
    star (modU (exp (I * θ)) x) = modUBar (exp (I * θ)) x := by
  rw [modU_def, modUBar_def, star_exp_eq]; congr 1; simp [star_strongCoupling_b]
theorem star_modZ_strongCoupling (θ σ : ℝ) :
    star (modZ (exp (I * θ)) σ) = modZBar (exp (I * θ)) σ := by
  rw [modZ_def, modZBar_def, star_exp_eq]; congr 1; simp [star_strongCoupling_b]
theorem star_modK_strongCoupling (θ σ : ℝ) :
    star (modK (exp (I * θ)) σ) = modKBar (exp (I * θ)) σ := by
  rw [modK_def, modKBar_def, star_mul, mul_comm, star_neg, star_modQHalf_strongCoupling,
    star_exp_eq]; congr 2; simp [star_strongCoupling_b]
end StrongCoupling

/-! ### Faddeev's Modular Double $\mathcal{W}_{q,\overline{q}}$ (eq. `genmod`) -/

section ModularDouble

/-- Multiplication operator $\mathbf{u}$ in Faddeev's modular double (eq. `genmod`). -/
noncomputable def modWeylU (b : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := modU b x * f x
  map_add' _ _ := (by ext x; simp [mul_add]); map_smul' _ _ := (by ext x; simp; ring)
/-- Shift operator $\mathbf{v}$ in Faddeev's modular double: $f(x) \mapsto f(x + i b)$
(eq. `genmod`). -/
def modWeylV (b : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := f (x + I * b); map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Inverse shift operator $\mathbf{v}^{-1}$: $f(x) \mapsto f(x - i b)$. -/
def modWeylVInv (b : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := f (x - I * b); map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Dual multiplication operator $\overline{\mathbf{u}}$ in Faddeev's modular double
(eq. `genmod`). -/
noncomputable def modWeylUBar (b : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := modUBar b x * f x
  map_add' _ _ := (by ext x; simp [mul_add]); map_smul' _ _ := (by ext x; simp; ring)
/-- Dual shift operator $\overline{\mathbf{v}}$ in Faddeev's modular double:
$f(x) \mapsto f(x - i b^{-1})$ (eq. `genmod`). -/
noncomputable def modWeylVBar (b : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := f (x - I * b⁻¹); map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Inverse dual shift operator $\overline{\mathbf{v}}^{-1}$: $f(x) \mapsto f(x + i b^{-1})$. -/
noncomputable def modWeylVBarInv (b : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := f (x + I * b⁻¹); map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem modWeylU_apply (b : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    modWeylU b f x = modU b x * f x := by rfl
@[simp] theorem modWeylV_apply (b : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    modWeylV b f x = f (x + I * b) := by rfl
@[simp] theorem modWeylVInv_apply (b : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    modWeylVInv b f x = f (x - I * b) := by rfl
@[simp] theorem modWeylUBar_apply (b : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    modWeylUBar b f x = modUBar b x * f x := by rfl
@[simp] theorem modWeylVBar_apply (b : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    modWeylVBar b f x = f (x - I * b⁻¹) := by rfl
@[simp] theorem modWeylVBarInv_apply (b : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    modWeylVBarInv b f x = f (x + I * b⁻¹) := by rfl

theorem modWeylV_mul_modWeylVInv (b : ℂ) : modWeylV b * modWeylVInv b = 1 := by
  ext f x; simp [mul_apply_eq_comp]
theorem modWeylVInv_mul_modWeylV (b : ℂ) : modWeylVInv b * modWeylV b = 1 := by
  ext f x; simp [mul_apply_eq_comp]
theorem modWeylVBar_mul_modWeylVBarInv (b : ℂ) : modWeylVBar b * modWeylVBarInv b = 1 := by
  ext f x; simp [mul_apply_eq_comp]
theorem modWeylVBarInv_mul_modWeylVBar (b : ℂ) : modWeylVBarInv b * modWeylVBar b = 1 := by
  ext f x; simp [mul_apply_eq_comp]
theorem modWeylV_mul_modWeylU (b : ℂ) :
    modWeylV b * modWeylU b = modQ b • (modWeylU b * modWeylV b) := by
  ext f x; simp [mul_apply_eq_comp, modU_add_I_mul]; ring
theorem modWeylU_mul_modWeylVInv (b : ℂ) :
    modWeylU b * modWeylVInv b = modQ b • (modWeylVInv b * modWeylU b) := by
  ext f x; simp [mul_apply_eq_comp, modU_sub_I_mul]; field_simp [modQ_ne_zero b]
theorem modWeylVBar_mul_modWeylUBar (b : ℂ) :
    modWeylVBar b * modWeylUBar b = modQBar b • (modWeylUBar b * modWeylVBar b) := by
  ext f x; simp [mul_apply_eq_comp, modUBar_sub_I_div]; ring
theorem modWeylUBar_mul_modWeylVBarInv (b : ℂ) :
    modWeylUBar b * modWeylVBarInv b = modQBar b • (modWeylVBarInv b * modWeylUBar b) := by
  ext f x; simp [mul_apply_eq_comp, modUBar_add_I_div]; field_simp [modQBar_ne_zero b]
theorem modWeylU_mul_modWeylUBar (b : ℂ) :
    modWeylU b * modWeylUBar b = modWeylUBar b * modWeylU b := by
  ext f x; simp [mul_apply_eq_comp]; ring
theorem modWeylV_mul_modWeylVBar (b : ℂ) :
    modWeylV b * modWeylVBar b = modWeylVBar b * modWeylV b := by
  ext f x; simp [mul_apply_eq_comp]; ring_nf
theorem modWeylU_mul_modWeylVBar {b : ℂ} (hb : b ≠ 0) :
    modWeylU b * modWeylVBar b = -(modWeylVBar b * modWeylU b) := by
  ext f x; simp [mul_apply_eq_comp, modU_sub_I_div hb]
theorem modWeylUBar_mul_modWeylV {b : ℂ} (hb : b ≠ 0) :
    modWeylUBar b * modWeylV b = -(modWeylV b * modWeylUBar b) := by
  ext f x; simp [mul_apply_eq_comp, modUBar_add_I_mul hb]
private lemma end_sq_comm {A B : Module.End ℂ (ℂ → ℂ)} (h : A * B = -(B * A)) :
    A ^ 2 * B = B * A ^ 2 := by
  rw [sq, mul_assoc, h, show A * -(B * A) = -(A * (B * A)) by
      ext f x; exact congrFun (A.map_neg (B (A f))) x,
    ← mul_assoc, h, show -(B * A) * A = -(B * A * A) by ext f x; rfl, neg_neg, mul_assoc]
theorem modWeylU_sq_mul_modWeylVBar {b : ℂ} (hb : b ≠ 0) :
    modWeylU b ^ 2 * modWeylVBar b = modWeylVBar b * modWeylU b ^ 2 :=
  end_sq_comm (modWeylU_mul_modWeylVBar hb)
theorem modWeylUBar_sq_mul_modWeylV {b : ℂ} (hb : b ≠ 0) :
    modWeylUBar b ^ 2 * modWeylV b = modWeylV b * modWeylUBar b ^ 2 :=
  end_sq_comm (modWeylUBar_mul_modWeylV hb)

end ModularDouble

/-! ### Modular Representations `MF` (eq. 6.5), Dual Partner, and `MV` (eq. 6.7) -/

section ModularReps

/-- Generator $\phi_{\omega,\lambda}(\mathcal{K})$ of representation `MF` on $\mathbb{C} \to
\mathbb{C}$ (eq. 6.5). -/
noncomputable def modRepMFK (b ω : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f σ := modK b σ * exp (2 * Real.pi * b * ω) * f σ
  map_add' _ _ := (by ext σ; simp [mul_add]); map_smul' _ _ := (by ext σ; simp; ring)
/-- Generator $\phi_{\omega,\lambda}(\mathcal{K}')$ of representation `MF` (eq. 6.5). -/
noncomputable def modRepMFKPrime (b ω : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f σ := modK b σ * exp (-2 * Real.pi * b * ω) * f σ
  map_add' _ _ := (by ext σ; simp [mul_add]); map_smul' _ _ := (by ext σ; simp; ring)
/-- Generator $\phi_{\omega,\lambda}(\mathcal{E}^+)$ of representation `MF` (eq. 6.5). -/
noncomputable def modRepMFEPlus (b lam : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f σ := (-modQ b * modK b (σ - I * b)) * exp (-2 * Real.pi * b * lam) * f (σ - I * b)
  map_add' _ _ := (by ext σ; simp [mul_add]); map_smul' _ _ := (by ext σ; simp; ring)
/-- Generator $\phi_{\omega,\lambda}(\mathcal{E}^-)$ of representation `MF` (eq. 6.5). -/
noncomputable def modRepMFEMinus (b lam : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f σ := ((modQ b)⁻¹ * modK b (σ + I * b) - (modK b (σ + I * b))⁻¹) *
    exp (2 * Real.pi * b * lam) * f (σ + I * b)
  map_add' _ _ := (by ext σ; simp [mul_add]); map_smul' _ _ := (by ext σ; simp; ring)

@[simp] theorem modRepMFK_apply (b ω : ℂ) (f : ℂ → ℂ) (σ : ℂ) :
    modRepMFK b ω f σ = modK b σ * exp (2 * Real.pi * b * ω) * f σ := by rfl
@[simp] theorem modRepMFKPrime_apply (b ω : ℂ) (f : ℂ → ℂ) (σ : ℂ) :
    modRepMFKPrime b ω f σ = modK b σ * exp (-2 * Real.pi * b * ω) * f σ := by rfl
@[simp] theorem modRepMFEPlus_apply (b lam : ℂ) (f : ℂ → ℂ) (σ : ℂ) :
    modRepMFEPlus b lam f σ =
      (-modQ b * modK b (σ - I * b)) * exp (-2 * Real.pi * b * lam) * f (σ - I * b) := by rfl
@[simp] theorem modRepMFEMinus_apply (b lam : ℂ) (f : ℂ → ℂ) (σ : ℂ) :
    modRepMFEMinus b lam f σ = ((modQ b)⁻¹ * modK b (σ + I * b) - (modK b (σ + I * b))⁻¹) *
      exp (2 * Real.pi * b * lam) * f (σ + I * b) := by rfl

/-- The modular representation `MF` (Section 6.1, eq. 6.5) as a `GenQOscillator.RepTuple`
on $\mathbb{C} \to \mathbb{C}$ with parameter $q = \exp(i \pi b^2)$. -/
noncomputable def modRepMF (b ω lam : ℂ) :
    RepTuple (Units.mk0 (modQ b) (modQ_ne_zero b)) (Module.End ℂ (ℂ → ℂ)) where
  ep := modRepMFEPlus b lam; em := modRepMFEMinus b lam
  k := modRepMFK b ω; kp := modRepMFKPrime b ω
  k_ep := by ext f σ; simp [mul_apply_eq_comp, modK_sub_I_mul]; field_simp [modQ_ne_zero b]
  k_em := by ext f σ; simp [mul_apply_eq_comp, modK_add_I_mul]; field_simp [modQ_ne_zero b]
  kp_ep := by ext f σ; simp [mul_apply_eq_comp, modK_sub_I_mul]; field_simp [modQ_ne_zero b]
  kp_em := by ext f σ; simp [mul_apply_eq_comp, modK_add_I_mul]; field_simp [modQ_ne_zero b]
  k_kp := by ext f σ; simp [mul_apply_eq_comp]; ring
  ep_em := by
    ext f σ; simp [mul_apply_eq_comp, modK_sub_I_mul, exp_neg]
    field_simp [modQ_ne_zero b, modK_ne_zero b σ, exp_ne_zero _]; ring
  em_ep := by
    ext f σ; simp [mul_apply_eq_comp, modK_add_I_mul, exp_neg]
    field_simp [modQ_ne_zero b, modK_ne_zero b σ, exp_ne_zero _]; ring

/-- Algebra homomorphism $\phi_{\omega,\lambda} : \mathcal{O}_q[\mathcal{K}, \mathcal{K}']
\to \mathrm{End}_{\mathbb{C}}(\mathbb{C} \to \mathbb{C})$ for representation `MF`. -/
noncomputable def modRepMFHom (b ω lam : ℂ) :
    GenQOscillator ℂ (Units.mk0 (modQ b) (modQ_ne_zero b)) →ₐ[ℂ] Module.End ℂ (ℂ → ℂ) :=
  GenQOscillator.lift (modRepMF b ω lam)
theorem modRepMFHom_def (b ω lam : ℂ) :
    modRepMFHom b ω lam = GenQOscillator.lift (modRepMF b ω lam) := by rfl

/-- Modular partner $\overline{\phi}_{\omega,\lambda}(\mathcal{K})$ for $\overline{q} =
\exp(-i \pi b^{-2})$ (Section 6.1, L1812). -/
noncomputable def modRepMFBarK (b ω : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f σ := modKBar b σ * exp (2 * Real.pi * b⁻¹ * ω) * f σ
  map_add' _ _ := (by ext σ; simp [mul_add]); map_smul' _ _ := (by ext σ; simp; ring)
/-- Modular partner $\overline{\phi}_{\omega,\lambda}(\mathcal{K}')$ (Section 6.1, L1812). -/
noncomputable def modRepMFBarKPrime (b ω : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f σ := modKBar b σ * exp (-2 * Real.pi * b⁻¹ * ω) * f σ
  map_add' _ _ := (by ext σ; simp [mul_add]); map_smul' _ _ := (by ext σ; simp; ring)
/-- Modular partner $\overline{\phi}_{\omega,\lambda}(\mathcal{E}^+)$ (Section 6.1, L1812). -/
noncomputable def modRepMFBarEPlus (b lam : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f σ :=
    (-modQBar b * modKBar b (σ + I * b⁻¹)) * exp (-2 * Real.pi * b⁻¹ * lam) * f (σ + I * b⁻¹)
  map_add' _ _ := (by ext σ; simp [mul_add]); map_smul' _ _ := (by ext σ; simp; ring)
/-- Modular partner $\overline{\phi}_{\omega,\lambda}(\mathcal{E}^-)$ (Section 6.1, L1812). -/
noncomputable def modRepMFBarEMinus (b lam : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f σ :=
    ((modQBar b)⁻¹ * modKBar b (σ - I * b⁻¹) - (modKBar b (σ - I * b⁻¹))⁻¹) *
      exp (2 * Real.pi * b⁻¹ * lam) * f (σ - I * b⁻¹)
  map_add' _ _ := (by ext σ; simp [mul_add]); map_smul' _ _ := (by ext σ; simp; ring)

@[simp] theorem modRepMFBarK_apply (b ω : ℂ) (f : ℂ → ℂ) (σ : ℂ) :
    modRepMFBarK b ω f σ = modKBar b σ * exp (2 * Real.pi * b⁻¹ * ω) * f σ := by rfl
@[simp] theorem modRepMFBarKPrime_apply (b ω : ℂ) (f : ℂ → ℂ) (σ : ℂ) :
    modRepMFBarKPrime b ω f σ = modKBar b σ * exp (-2 * Real.pi * b⁻¹ * ω) * f σ := by rfl
@[simp] theorem modRepMFBarEPlus_apply (b lam : ℂ) (f : ℂ → ℂ) (σ : ℂ) :
    modRepMFBarEPlus b lam f σ =
      (-modQBar b * modKBar b (σ + I * b⁻¹)) * exp (-2 * Real.pi * b⁻¹ * lam) *
        f (σ + I * b⁻¹) := by rfl
@[simp] theorem modRepMFBarEMinus_apply (b lam : ℂ) (f : ℂ → ℂ) (σ : ℂ) :
    modRepMFBarEMinus b lam f σ =
      ((modQBar b)⁻¹ * modKBar b (σ - I * b⁻¹) - (modKBar b (σ - I * b⁻¹))⁻¹) *
        exp (2 * Real.pi * b⁻¹ * lam) * f (σ - I * b⁻¹) := by rfl

/-- The dual modular representation $\overline{\mathrm{MF}}$ with deformation parameter
$\overline{q} = \exp(-i\pi b^{-2})$ (Section 6.1, L1812). -/
noncomputable def modRepMFBar (b ω lam : ℂ) :
    RepTuple (Units.mk0 (modQBar b) (modQBar_ne_zero b)) (Module.End ℂ (ℂ → ℂ)) where
  ep := modRepMFBarEPlus b lam; em := modRepMFBarEMinus b lam
  k := modRepMFBarK b ω; kp := modRepMFBarKPrime b ω
  k_ep := by ext f σ; simp [mul_apply_eq_comp, modKBar_add_I_div]; field_simp [modQBar_ne_zero b]
  k_em := by ext f σ; simp [mul_apply_eq_comp, modKBar_sub_I_div]; field_simp [modQBar_ne_zero b]
  kp_ep := by ext f σ; simp [mul_apply_eq_comp, modKBar_add_I_div]; field_simp [modQBar_ne_zero b]
  kp_em := by ext f σ; simp [mul_apply_eq_comp, modKBar_sub_I_div]; field_simp [modQBar_ne_zero b]
  k_kp := by ext f σ; simp [mul_apply_eq_comp]; ring
  ep_em := by
    ext f σ; simp [mul_apply_eq_comp, modKBar_add_I_div, exp_neg]
    field_simp [modQBar_ne_zero b, modKBar_ne_zero b σ, exp_ne_zero _]; ring
  em_ep := by
    ext f σ; simp [mul_apply_eq_comp, modKBar_sub_I_div, exp_neg]
    field_simp [modQBar_ne_zero b, modKBar_ne_zero b σ, exp_ne_zero _]; ring

/-- In the strong-coupling regime $b = e^{i\theta}$ with real $\omega, \lambda, \sigma$,
complex conjugation transforms `modRepMF` into its modular partner `modRepMFBar`
(Section 6.1, L1812). -/
theorem star_modRepMF_strongCoupling (θ ω lam σ : ℝ) (f g : ℂ → ℂ)
    (hg : ∀ z : ℂ, star (f (star z)) = g z) :
    let b : ℂ := exp (I * θ)
    star (modRepMFK b ω f σ) = modRepMFBarK b ω g σ ∧
    star (modRepMFKPrime b ω f σ) = modRepMFBarKPrime b ω g σ ∧
    star (modRepMFEPlus b lam f σ) = modRepMFBarEPlus b lam g σ ∧
    star (modRepMFEMinus b lam f σ) = modRepMFBarEMinus b lam g σ := by
  intro b
  have hstarb : star b = b⁻¹ := star_strongCoupling_b θ
  have hq0 : star (modQ b) = modQBar b := star_modQ_strongCoupling θ
  have hk0 : star (modK b σ) = modKBar b σ := star_modK_strongCoupling θ σ
  have hexp (x : ℝ) : star (exp (2 * Real.pi * b * x)) = exp (2 * Real.pi * b⁻¹ * x) := by
    rw [star_exp_eq]; congr 1; simp [hstarb, mul_comm]
  have hexpNeg (x : ℝ) : star (exp (-2 * Real.pi * b * x)) = exp (-2 * Real.pi * b⁻¹ * x) := by
    rw [star_exp_eq]; congr 1; simp [hstarb]
  have hg0 : star (f (σ : ℂ)) = g (σ : ℂ) := by simpa using hg (σ : ℂ)
  have hg1 : star (f ((σ : ℂ) - I * b)) = g ((σ : ℂ) + I * b⁻¹) := by
    rw [← hg]; congr 2; simp [hstarb, sub_eq_add_neg]
  have hg2 : star (f ((σ : ℂ) + I * b)) = g ((σ : ℂ) - I * b⁻¹) := by
    rw [← hg]; congr 2; simp [hstarb]
  have hk1 : star (modK b ((σ : ℂ) - I * b)) = modKBar b ((σ : ℂ) + I * b⁻¹) := by
    rw [modK_sub_I_mul, modKBar_add_I_div, star_mul, star_inv₀, hq0, hk0, mul_comm]
  have hk2 : star (modK b ((σ : ℂ) + I * b)) = modKBar b ((σ : ℂ) - I * b⁻¹) := by
    rw [modK_add_I_mul, modKBar_sub_I_div, star_mul, hq0, hk0, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [modRepMFK_apply, modRepMFBarK_apply, star_mul, hk0, hexp, hg0]; ring
  · simp only [modRepMFKPrime_apply, modRepMFBarKPrime_apply, star_mul, hk0, hexpNeg, hg0]; ring
  · simp only [modRepMFEPlus_apply, modRepMFBarEPlus_apply, star_mul, star_neg, hq0, hk1,
      hexpNeg, hg1]; ring
  · simp only [modRepMFEMinus_apply, modRepMFBarEMinus_apply, star_mul, star_sub, star_inv₀, hq0,
      hk2, hexp, hg2]; ring

/-- Generic locus on which all shifted denominators $2 \sinh(\pi b (x + k i b))$ are nonzero. -/
@[ext] structure ModRegLocus (b : ℂ) : Type where
  /-- Underlying complex coordinate. -/
  val : ℂ
  /-- Nonvanishing of shifted hyperbolic denominators at every integer step. -/
  prop : ∀ k : ℤ, sinh (Real.pi * b * (val + (k : ℂ) * I * b)) ≠ 0

theorem modRegLocus_ne_zero {b : ℂ} (x : ModRegLocus b) (k : ℤ) :
    sinh (Real.pi * b * (x.val + (k : ℂ) * I * b)) ≠ 0 := x.prop k

private lemma sinh_eq_zero_iff_exists_int (z : ℂ) :
    sinh z = 0 ↔ ∃ k : ℤ, z = k * (Real.pi * I) := by
  refine ⟨fun hz => ?_, fun ⟨k, hk⟩ => ?_⟩
  · obtain ⟨k, hk⟩ := exp_eq_one_iff.mp (show exp (2 * z) = 1 by
      have h2 := sub_eq_zero.mp (by rw [← two_sinh, hz]; ring)
      rw [two_mul, exp_add]; nth_rw 2 [h2]; rw [← exp_add]; simp)
    exact ⟨k, by linear_combination (1 / 2 : ℂ) * hk⟩
  · rw [hk, ← mul_eq_zero_iff_left (two_ne_zero (α := ℂ)), two_sinh,
      show -((k : ℂ) * (Real.pi * I)) = ((-k : ℤ) : ℂ) * (Real.pi * I) by push_cast; ring,
      exp_int_mul, exp_int_mul, exp_pi_mul_I, zpow_neg, ← inv_zpow, inv_neg, inv_one, sub_self]

/-- Non-vacuity of `ModRegLocus`: at $b = 1 + i$, $x = 1 / 3$ avoids every singular line. -/
theorem modRegLocus_one_add_I_nonempty : Nonempty (ModRegLocus (1 + I)) := by
  refine ⟨⟨1 / 3, fun k hk => ?_⟩⟩
  obtain ⟨m, hm⟩ := (sinh_eq_zero_iff_exists_int _).mp hk
  have hb0 : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hre := congrArg Complex.re (show ((1 / 3 : ℂ) + (k : ℂ) * I * (1 + I)) * 6 =
      (m : ℂ) * (I / (1 + I)) * 6 by
    congr 1; apply mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hb0)
    rw [hm]; field_simp [hb0])
  rw [show I / (1 + I) = (1 + I) / 2 by rw [div_eq_iff hb0]; ring_nf; simp [I_sq],
    show (((1 / 3 : ℂ) + (k : ℂ) * I * (1 + I)) * 6).re = 2 - 6 * (k : ℝ) by simp [mul_re]; ring,
    show ((m : ℂ) * ((1 + I) / 2) * 6).re = 3 * (m : ℝ) by simp [mul_re]; ring] at hre
  exact absurd (by exact_mod_cast hre : (2 : ℤ) - 6 * k = 3 * m) (by omega)

/-- Shift $x \mapsto x + i b$ on `ModRegLocus b`. -/
def modRegAddI {b : ℂ} (x : ModRegLocus b) : ModRegLocus b := ⟨x.val + I * b, fun k => by
  rw [show x.val + I * b + (k : ℂ) * I * b = x.val + ((k + 1 : ℤ) : ℂ) * I * b by
    push_cast; ring]; exact x.prop (k + 1)⟩
/-- Shift $x \mapsto x - i b$ on `ModRegLocus b`. -/
def modRegSubI {b : ℂ} (x : ModRegLocus b) : ModRegLocus b := ⟨x.val - I * b, fun k => by
  rw [show x.val - I * b + (k : ℂ) * I * b = x.val + ((k - 1 : ℤ) : ℂ) * I * b by
    push_cast; ring]; exact x.prop (k - 1)⟩
@[simp] theorem modRegAddI_val {b : ℂ} (x : ModRegLocus b) :
    (modRegAddI x).val = x.val + I * b := by rfl
@[simp] theorem modRegSubI_val {b : ℂ} (x : ModRegLocus b) :
    (modRegSubI x).val = x.val - I * b := by rfl
@[simp] theorem modRegAddI_subI {b : ℂ} (x : ModRegLocus b) :
    modRegAddI (modRegSubI x) = x := by ext; simp
@[simp] theorem modRegSubI_addI {b : ℂ} (x : ModRegLocus b) :
    modRegSubI (modRegAddI x) = x := by ext; simp

/-- Generator $\pi_{\omega,\mu}(\mathcal{K})$ of representation `MV` on $\mathbb{C} \to
\mathbb{C}$ (eq. 6.7 / eq. `Hom2`). -/
noncomputable def modRepMVK (b ω : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := exp (2 * Real.pi * b * ω) *
    (f (x - I * b) / (2 * sinh (Real.pi * b * (x - I * b))) -
      f (x + I * b) / (2 * sinh (Real.pi * b * (x + I * b))))
  map_add' _ _ := (by ext x; simp [add_div, mul_sub]; ring)
  map_smul' _ _ := (by ext x; simp [mul_div_assoc]; ring)
/-- Generator $\pi_{\omega,\mu}(\mathcal{K}')$ of representation `MV` (eq. 6.7 / eq. `Hom2`). -/
noncomputable def modRepMVKPrime (b ω : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := exp (-2 * Real.pi * b * ω) *
    (f (x - I * b) / (2 * sinh (Real.pi * b * (x - I * b))) -
      f (x + I * b) / (2 * sinh (Real.pi * b * (x + I * b))))
  map_add' _ _ := (by ext x; simp [add_div, mul_sub]; ring)
  map_smul' _ _ := (by ext x; simp [mul_div_assoc]; ring)
/-- Generator $\pi_{\omega,\mu}(\mathcal{E}^+)$ of representation `MV` (eq. 6.7 / eq. `Hom2`). -/
noncomputable def modRepMVEPlus (b μ : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := exp (-2 * Real.pi * b * μ) *
    (modU b (x + I * b) * f (x + I * b) / (2 * sinh (Real.pi * b * (x + I * b))) -
      (modU b (x - I * b))⁻¹ * f (x - I * b) / (2 * sinh (Real.pi * b * (x - I * b))))
  map_add' _ _ := (by ext x; simp [mul_add, add_div]; ring)
  map_smul' _ _ := (by ext x; simp [mul_div_assoc]; ring)
/-- Generator $\pi_{\omega,\mu}(\mathcal{E}^-)$ of representation `MV` (eq. 6.7 / eq. `Hom2`). -/
noncomputable def modRepMVEMinus (b μ : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := exp (2 * Real.pi * b * μ) *
    (modU b (x - I * b) * f (x - I * b) / (2 * sinh (Real.pi * b * (x - I * b))) -
      (modU b (x + I * b))⁻¹ * f (x + I * b) / (2 * sinh (Real.pi * b * (x + I * b))))
  map_add' _ _ := (by ext x; simp [mul_add, add_div]; ring)
  map_smul' _ _ := (by ext x; simp [mul_div_assoc]; ring)

@[simp] theorem modRepMVK_apply (b ω : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    modRepMVK b ω f x = exp (2 * Real.pi * b * ω) *
      (f (x - I * b) / (2 * sinh (Real.pi * b * (x - I * b))) -
        f (x + I * b) / (2 * sinh (Real.pi * b * (x + I * b)))) := by rfl
@[simp] theorem modRepMVKPrime_apply (b ω : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    modRepMVKPrime b ω f x = exp (-2 * Real.pi * b * ω) *
      (f (x - I * b) / (2 * sinh (Real.pi * b * (x - I * b))) -
        f (x + I * b) / (2 * sinh (Real.pi * b * (x + I * b)))) := by rfl
@[simp] theorem modRepMVEPlus_apply (b μ : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    modRepMVEPlus b μ f x = exp (-2 * Real.pi * b * μ) *
      (modU b (x + I * b) * f (x + I * b) / (2 * sinh (Real.pi * b * (x + I * b))) -
        (modU b (x - I * b))⁻¹ * f (x - I * b) /
          (2 * sinh (Real.pi * b * (x - I * b)))) := by rfl
@[simp] theorem modRepMVEMinus_apply (b μ : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    modRepMVEMinus b μ f x = exp (2 * Real.pi * b * μ) *
      (modU b (x - I * b) * f (x - I * b) / (2 * sinh (Real.pi * b * (x - I * b))) -
        (modU b (x + I * b))⁻¹ * f (x + I * b) /
          (2 * sinh (Real.pi * b * (x + I * b)))) := by rfl

private lemma two_sinh_modU_div (b x : ℂ) :
    2 * sinh (Real.pi * b * x) = (modU b x ^ 2 - 1) / modU b x := by
  rw [two_mul_sinh_modU]; field_simp [modU_ne_zero b x]
private lemma two_sinh_modU_add_I (b x : ℂ) :
    2 * sinh (Real.pi * b * (x + I * b)) =
      (modQ b ^ 2 * modU b x ^ 2 - 1) / (modQ b * modU b x) := by
  rw [two_sinh_modU_div, modU_add_I_mul]; ring
private lemma two_sinh_modU_sub_I (b x : ℂ) :
    2 * sinh (Real.pi * b * (x - I * b)) =
      (modU b x ^ 2 - modQ b ^ 2) / (modQ b * modU b x) := by
  rw [two_sinh_modU_div, modU_sub_I_mul]; field_simp [modQ_ne_zero b]
private lemma two_sinh_modU_add2 (b x : ℂ) :
    2 * sinh (Real.pi * b * (x + I * b + I * b)) =
      (modQ b ^ 4 * modU b x ^ 2 - 1) / (modQ b ^ 2 * modU b x) := by
  rw [two_sinh_modU_div, modU_add_I_mul, modU_add_I_mul]; ring
private lemma two_sinh_modU_sub2 (b x : ℂ) :
    2 * sinh (Real.pi * b * (x - I * b - I * b)) =
      (modU b x ^ 2 - modQ b ^ 4) / (modQ b ^ 2 * modU b x) := by
  rw [two_sinh_modU_div, modU_sub_I_mul, modU_sub_I_mul]; field_simp [modQ_ne_zero b]

private lemma modRepMV_denom_ne {b x : ℂ}
    (hx : ∀ k : ℤ, sinh (Real.pi * b * (x + (k : ℂ) * I * b)) ≠ 0) :
    (modQ b ^ 2 * modU b x ^ 2 - 1 ≠ 0 ∧ modU b x ^ 2 - modQ b ^ 2 ≠ 0 ∧
      modU b x ^ 2 - 1 ≠ 0) ∧
    (modQ b ^ 4 * modU b x ^ 2 - 1 ≠ 0 ∧ modU b x ^ 2 - modQ b ^ 4 ≠ 0) := by
  have nz (k : ℤ) (y : ℂ) (hy : x + (k : ℂ) * I * b = y) : 2 * sinh (Real.pi * b * y) ≠ 0 :=
    mul_ne_zero two_ne_zero (hy ▸ hx k)
  exact ⟨⟨(div_ne_zero_iff.mp (two_sinh_modU_add_I b x ▸ nz 1 _ (by push_cast; ring))).1,
    (div_ne_zero_iff.mp (two_sinh_modU_sub_I b x ▸ nz (-1) _ (by push_cast; ring))).1,
    (div_ne_zero_iff.mp (two_sinh_modU_div b x ▸ nz 0 _ (by push_cast; ring))).1⟩,
    (div_ne_zero_iff.mp (two_sinh_modU_add2 b x ▸ nz 2 _ (by push_cast; ring))).1,
    (div_ne_zero_iff.mp (two_sinh_modU_sub2 b x ▸ nz (-2) _ (by push_cast; ring))).1⟩

theorem modRepMV_k_ep_at (b ω μ : ℂ) (f : ℂ → ℂ) (x : ℂ)
    (hx : ∀ k : ℤ, sinh (Real.pi * b * (x + (k : ℂ) * I * b)) ≠ 0) :
    (modRepMVK b ω * modRepMVEPlus b μ) f x =
      modQ b * (modRepMVEPlus b μ * modRepMVK b ω) f x := by
  obtain ⟨⟨hp1, hm1, h0⟩, hp2, hm2⟩ := modRepMV_denom_ne hx
  have hp1' : modU b x ^ 2 * modQ b ^ 2 - 1 ≠ 0 := by rwa [mul_comm]
  have hp2' : modU b x ^ 2 * modQ b ^ 4 - 1 ≠ 0 := by rwa [mul_comm]
  simp only [mul_apply_eq_comp, modRepMVK_apply, modRepMVEPlus_apply, sub_add_cancel,
    add_sub_cancel_right]
  rw [two_sinh_modU_add2, two_sinh_modU_sub2, two_sinh_modU_add_I, two_sinh_modU_sub_I,
    two_sinh_modU_div]; simp only [modU_add_I_mul, modU_sub_I_mul]
  field [modQ_ne_zero b, modU_ne_zero b x, hp1, hp1', hm1, h0, hp2, hp2', hm2]
theorem modRepMV_k_em_at (b ω μ : ℂ) (f : ℂ → ℂ) (x : ℂ)
    (hx : ∀ k : ℤ, sinh (Real.pi * b * (x + (k : ℂ) * I * b)) ≠ 0) :
    (modRepMVK b ω * modRepMVEMinus b μ) f x =
      (modQ b)⁻¹ * (modRepMVEMinus b μ * modRepMVK b ω) f x := by
  obtain ⟨⟨hp1, hm1, h0⟩, hp2, hm2⟩ := modRepMV_denom_ne hx
  have hp1' : modU b x ^ 2 * modQ b ^ 2 - 1 ≠ 0 := by rwa [mul_comm]
  have hp2' : modU b x ^ 2 * modQ b ^ 4 - 1 ≠ 0 := by rwa [mul_comm]
  simp only [mul_apply_eq_comp, modRepMVK_apply, modRepMVEMinus_apply, sub_add_cancel,
    add_sub_cancel_right]
  rw [two_sinh_modU_add2, two_sinh_modU_sub2, two_sinh_modU_add_I, two_sinh_modU_sub_I,
    two_sinh_modU_div]; simp only [modU_add_I_mul, modU_sub_I_mul]
  field [modQ_ne_zero b, modU_ne_zero b x, hp1, hp1', hm1, h0, hp2, hp2', hm2]
theorem modRepMV_kp_ep_at (b ω μ : ℂ) (f : ℂ → ℂ) (x : ℂ)
    (hx : ∀ k : ℤ, sinh (Real.pi * b * (x + (k : ℂ) * I * b)) ≠ 0) :
    (modRepMVKPrime b ω * modRepMVEPlus b μ) f x =
      modQ b * (modRepMVEPlus b μ * modRepMVKPrime b ω) f x := by
  simpa only [modRepMVKPrime, modRepMVK, show -2 * Real.pi * b * ω = 2 * Real.pi * b * (-ω) by
    ring] using modRepMV_k_ep_at b (-ω) μ f x hx
theorem modRepMV_kp_em_at (b ω μ : ℂ) (f : ℂ → ℂ) (x : ℂ)
    (hx : ∀ k : ℤ, sinh (Real.pi * b * (x + (k : ℂ) * I * b)) ≠ 0) :
    (modRepMVKPrime b ω * modRepMVEMinus b μ) f x =
      (modQ b)⁻¹ * (modRepMVEMinus b μ * modRepMVKPrime b ω) f x := by
  simpa only [modRepMVKPrime, modRepMVK, show -2 * Real.pi * b * ω = 2 * Real.pi * b * (-ω) by
    ring] using modRepMV_k_em_at b (-ω) μ f x hx
theorem modRepMV_k_kp_at (b ω : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    (modRepMVK b ω * modRepMVKPrime b ω) f x = (modRepMVKPrime b ω * modRepMVK b ω) f x := by
  simp only [mul_apply_eq_comp, modRepMVK_apply, modRepMVKPrime_apply]; ring
theorem modRepMV_ep_em_at (b ω μ : ℂ) (f : ℂ → ℂ) (x : ℂ)
    (hx : ∀ k : ℤ, sinh (Real.pi * b * (x + (k : ℂ) * I * b)) ≠ 0) :
    (modRepMVEPlus b μ * modRepMVEMinus b μ) f x =
      f x - (modQ b)⁻¹ * (modRepMVK b ω * modRepMVKPrime b ω) f x := by
  obtain ⟨⟨hp1, hm1, h0⟩, hp2, hm2⟩ := modRepMV_denom_ne hx
  have hp1' : modU b x ^ 2 * modQ b ^ 2 - 1 ≠ 0 := by rwa [mul_comm]
  have hp2' : modU b x ^ 2 * modQ b ^ 4 - 1 ≠ 0 := by rwa [mul_comm]
  simp only [mul_apply_eq_comp, modRepMVEPlus_apply, modRepMVEMinus_apply, modRepMVK_apply,
    modRepMVKPrime_apply, sub_add_cancel, add_sub_cancel_right]
  rw [two_sinh_modU_add2, two_sinh_modU_sub2, two_sinh_modU_add_I, two_sinh_modU_sub_I,
    two_sinh_modU_div]; simp only [modU_add_I_mul, modU_sub_I_mul, neg_mul, exp_neg]
  field [modQ_ne_zero b, modU_ne_zero b x, hp1, hp1', hm1, h0, hp2, hp2', hm2, exp_ne_zero _]
theorem modRepMV_em_ep_at (b ω μ : ℂ) (f : ℂ → ℂ) (x : ℂ)
    (hx : ∀ k : ℤ, sinh (Real.pi * b * (x + (k : ℂ) * I * b)) ≠ 0) :
    (modRepMVEMinus b μ * modRepMVEPlus b μ) f x =
      f x - modQ b * (modRepMVK b ω * modRepMVKPrime b ω) f x := by
  obtain ⟨⟨hp1, hm1, h0⟩, hp2, hm2⟩ := modRepMV_denom_ne hx
  have hp1' : modU b x ^ 2 * modQ b ^ 2 - 1 ≠ 0 := by rwa [mul_comm]
  have hp2' : modU b x ^ 2 * modQ b ^ 4 - 1 ≠ 0 := by rwa [mul_comm]
  simp only [mul_apply_eq_comp, modRepMVEMinus_apply, modRepMVEPlus_apply, modRepMVK_apply,
    modRepMVKPrime_apply, sub_add_cancel, add_sub_cancel_right]
  rw [two_sinh_modU_add2, two_sinh_modU_sub2, two_sinh_modU_add_I, two_sinh_modU_sub_I,
    two_sinh_modU_div]; simp only [modU_add_I_mul, modU_sub_I_mul, neg_mul, exp_neg]
  field [modQ_ne_zero b, modU_ne_zero b x, hp1, hp1', hm1, h0, hp2, hp2', hm2, exp_ne_zero _]

private noncomputable def extendLocus {b : ℂ} (f : ModRegLocus b → ℂ) (y : ℂ) : ℂ := by
  classical
  exact dite (∀ k : ℤ, sinh (Real.pi * b * (y + (k : ℂ) * I * b)) ≠ 0)
    (fun hy => f ⟨y, hy⟩) (fun _ => 0)
private lemma extendLocus_val {b : ℂ} (f : ModRegLocus b → ℂ) (x : ModRegLocus b) :
    extendLocus f x.val = f x := by
  classical dsimp only [extendLocus]; split_ifs with h <;> [rfl; exact (h x.prop).elim]
private noncomputable def modRepMVRestrict (b : ℂ) (T : Module.End ℂ (ℂ → ℂ))
    (hT : ∀ (f g : ℂ → ℂ) (x : ModRegLocus b),
      (∀ y : ModRegLocus b, f y.val = g y.val) → T f x.val = T g x.val) :
    Module.End ℂ (ModRegLocus b → ℂ) where
  toFun f x := T (extendLocus f) x.val
  map_add' f g := by
    ext x; rw [hT _ (extendLocus f + extendLocus g) x fun y => by simp [extendLocus_val],
      T.map_add]; rfl
  map_smul' c f := by
    ext x; rw [hT _ (c • extendLocus f) x fun y => by simp [extendLocus_val], T.map_smul]; rfl
private lemma modRepMVRestrict_mul {b : ℂ} {T₁ T₂ : Module.End ℂ (ℂ → ℂ)} {h₁ h₂}
    (f : ModRegLocus b → ℂ) (x : ModRegLocus b) :
    (modRepMVRestrict b T₁ h₁ * modRepMVRestrict b T₂ h₂) f x =
      (T₁ * T₂) (extendLocus f) x.val := by
  simp only [mul_apply_eq_comp]; dsimp only [modRepMVRestrict, LinearMap.coe_mk, AddHom.coe_mk]
  exact h₁ _ _ x fun y => extendLocus_val (fun z => T₂ (extendLocus f) z.val) y
private lemma mv_smul {b : ℂ} {T₁ T₂ T₃ T₄ : Module.End ℂ (ℂ → ℂ)} {h₁ h₂ h₃ h₄} {c : ℂ}
    (H : ∀ f (x : ModRegLocus b), (T₁ * T₂) f x.val = c * (T₃ * T₄) f x.val) :
    modRepMVRestrict b T₁ h₁ * modRepMVRestrict b T₂ h₂ =
      c • (modRepMVRestrict b T₃ h₃ * modRepMVRestrict b T₄ h₄) := by
  ext f x; rw [modRepMVRestrict_mul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    modRepMVRestrict_mul]; exact H (extendLocus f) x
private lemma mv_sub {b : ℂ} {T₁ T₂ T₃ T₄ : Module.End ℂ (ℂ → ℂ)} {h₁ h₂ h₃ h₄} {c : ℂ}
    (H : ∀ f (x : ModRegLocus b), (T₁ * T₂) f x.val = f x.val - c * (T₃ * T₄) f x.val) :
    modRepMVRestrict b T₁ h₁ * modRepMVRestrict b T₂ h₂ =
      1 - c • (modRepMVRestrict b T₃ h₃ * modRepMVRestrict b T₄ h₄) := by
  ext f x; rw [modRepMVRestrict_mul, LinearMap.sub_apply, Pi.sub_apply, one_apply_eq_self,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, modRepMVRestrict_mul,
    ← extendLocus_val f x]; exact H (extendLocus f) x

/-- The modular representation `MV` (Section 6.1, eq. 6.7) on functions `ModRegLocus b → ℂ`
as a `GenQOscillator.RepTuple` with parameter $q = \exp(i \pi b^2)$. -/
noncomputable def modRepMV (b ω μ : ℂ) :
    RepTuple (Units.mk0 (modQ b) (modQ_ne_zero b)) (Module.End ℂ (ModRegLocus b → ℂ)) where
  ep := modRepMVRestrict b (modRepMVEPlus b μ) fun _ _ x h => by
    simp only [modRepMVEPlus_apply, ← modRegSubI_val x, ← modRegAddI_val x, h _]
  em := modRepMVRestrict b (modRepMVEMinus b μ) fun _ _ x h => by
    simp only [modRepMVEMinus_apply, ← modRegSubI_val x, ← modRegAddI_val x, h _]
  k := modRepMVRestrict b (modRepMVK b ω) fun _ _ x h => by
    simp only [modRepMVK_apply, ← modRegSubI_val x, ← modRegAddI_val x, h _]
  kp := modRepMVRestrict b (modRepMVKPrime b ω) fun _ _ x h => by
    simp only [modRepMVKPrime_apply, ← modRegSubI_val x, ← modRegAddI_val x, h _]
  k_ep := by rw [Units.val_mk0]; exact mv_smul fun f x => modRepMV_k_ep_at b ω μ f x.val x.prop
  k_em := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    exact mv_smul fun f x => modRepMV_k_em_at b ω μ f x.val x.prop
  kp_ep := by rw [Units.val_mk0]; exact mv_smul fun f x => modRepMV_kp_ep_at b ω μ f x.val x.prop
  kp_em := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    exact mv_smul fun f x => modRepMV_kp_em_at b ω μ f x.val x.prop
  k_kp := by
    ext f x; rw [modRepMVRestrict_mul, modRepMVRestrict_mul]
    exact modRepMV_k_kp_at b ω _ x.val
  ep_em := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    exact mv_sub fun f x => modRepMV_ep_em_at b ω μ f x.val x.prop
  em_ep := by rw [Units.val_mk0]; exact mv_sub fun f x => modRepMV_em_ep_at b ω μ f x.val x.prop

/-- Algebra homomorphism $\pi_{\omega,\mu} : \mathcal{O}_q[\mathcal{K}, \mathcal{K}']
\to \mathrm{End}_{\mathbb{C}}(\mathrm{ModRegLocus}(b) \to \mathbb{C})$ for representation
`MV`. -/
noncomputable def modRepMVHom (b ω μ : ℂ) :
    GenQOscillator ℂ (Units.mk0 (modQ b) (modQ_ne_zero b)) →ₐ[ℂ]
      Module.End ℂ (ModRegLocus b → ℂ) :=
  GenQOscillator.lift (modRepMV b ω μ)
theorem modRepMVHom_def (b ω μ : ℂ) :
    modRepMVHom b ω μ = GenQOscillator.lift (modRepMV b ω μ) := by rfl

/-- Non-vacuity of `modRepMF` and `modRepMV`: at $b = 1 + i$ with $\omega = \lambda = \mu = 0$,
`ModRegLocus b` is nonempty and both `modRepMFHom` and `modRepMVHom` act non-trivially on
$\mathcal{K}$. -/
theorem modRepMF_modRepMV_nonvacuous :
    let b : ℂ := 1 + I
    (0 < b.re ∧ 0 < b.im) ∧
    (∃ f : ℂ → ℂ, modRepMFHom b 0 0 (kGen ℂ _) f 0 ≠ 0) ∧
    (∃ (x : ModRegLocus b) (f : ModRegLocus b → ℂ),
      modRepMVHom b 0 0 (kGen ℂ _) f x ≠ 0) := by
  refine ⟨⟨by simp, by simp⟩, ⟨fun _ => 1, ?_⟩, ?_⟩
  · simp [modRepMFHom_def, modRepMF, modK_ne_zero]
  · classical
    obtain ⟨x⟩ := modRegLocus_one_add_I_nonempty
    let f : ModRegLocus (1 + I) → ℂ := fun y => if y = modRegSubI x then 1 else 0
    refine ⟨x, f, ?_⟩
    have hne : modRegAddI x ≠ modRegSubI x := by
      intro h; have hv := congrArg ModRegLocus.val h
      simp only [modRegAddI_val, modRegSubI_val] at hv
      have h2b : 2 * I * (1 + I : ℂ) = 0 := by linear_combination hv
      have : (2 * I * (1 + I : ℂ)).im = 2 := by simp [mul_im]
      rw [h2b, zero_im] at this; norm_num at this
    have hs1 : sinh (Real.pi * (1 + I) * (x.val - I * (1 + I))) ≠ 0 := by
      simpa [sub_eq_add_neg, mul_assoc] using modRegLocus_ne_zero x (-1)
    rw [modRepMVHom_def, lift_kGen]
    change (modRepMV (1 + I) 0 0).k f x ≠ 0
    dsimp only [modRepMV, modRepMVRestrict, LinearMap.coe_mk, AddHom.coe_mk]
    rw [modRepMVK_apply, mul_zero, exp_zero, one_mul, ← modRegSubI_val x, ← modRegAddI_val x,
      extendLocus_val, extendLocus_val]
    simp [f, hne, hs1]

end ModularReps

end ModularParams

end Papers.arxiv_2508_12537
