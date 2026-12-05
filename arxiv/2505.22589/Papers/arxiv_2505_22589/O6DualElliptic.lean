module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral
public import Papers.arxiv_2505_22589.EllipticAmplitude
public import Papers.arxiv_2505_22589.GeneralizedRicciFlow
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Exact $\mathrm{O}(6)$ Dual Elliptic Solution and Pullback to $\mathrm{dual}\text{-}\mathbb{S}^5$

This module formalizes Section 3.2 (equations (3.36)–(3.40)) of Bychkov and Litvinov, *On dual
regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models* (`arXiv:2505.22589v2`), proved under
standard Lean axioms:

1. **Elliptic target-space solution**: `o6DualM`, `o6DualZ`, `o6DualPhi`, `o6DualF`,
   `o6DualFBar`, and `o6DualEllipticMetric`, together with commuting double Buscher T-duality
   `o6Dual_double_buscherTDuality` to `o6DualTDualMetric` and `o6DualTDualBField`.
2. **Coordinate pullback to $\mathrm{dual}\text{-}\mathbb{S}^5$**: the real-analytic change of
   coordinates `o6DualCoordMap`, the deformed metric `dualS5Metric` / `dualS5MetricScaled` and
   Kalb-Ramond 2-form `dualS5BField` / `dualS5BFieldScaled`, exactness and closedness of the gauge
   difference `o6ExactGaugeBField = d(o6ExactGaugeOneForm)` (`o6ExactGaugeBField_eq_extDeriv`,
   `hForm_o6ExactGaugeBField`), and the differential pullback theorem `o6Dual_coord_pullback`.
3. **Ultraviolet asymptotics**: `tendsto_o6DualPhi_atBot` showing $\phi(t) \to 1$ as
   $t \to -\infty$.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Filter Matrix Set
open scoped Topology

private lemma hasDerivAt_tan_of_ne_zero' {α : ℝ} (hc : Real.cos α ≠ 0) :
    HasDerivAt Real.tan (1 / Real.cos α ^ 2) α := by
  rw [funext Real.tan_eq_sin_div_cos]
  refine ((Real.hasDerivAt_sin α).div (Real.hasDerivAt_cos α) hc).congr_deriv ?_
  have hsc := Real.sin_sq_add_cos_sq α
  field_simp [hc]; linarith [hsc]

private lemma hasDerivAt_sin_sq' (α : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2) (2 * Real.sin α * Real.cos α) α := by
  convert (Real.hasDerivAt_sin α).mul (Real.hasDerivAt_sin α) using 1
  · ext s; simp [sq]
  · ring

private lemma hasDerivAt_two_mul_arsinh_comp' {f : ℝ → ℝ} {f' s : ℝ}
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r ↦ 2 * Real.arsinh (f r)) (2 * f' / √(1 + f s ^ 2)) s := by
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using (hf.arsinh.const_mul 2)

private lemma sinh_two_mul_arsinh' (w : ℝ) :
    Real.sinh (2 * Real.arsinh w) = 2 * w * √(1 + w ^ 2) := by
  rw [Real.sinh_two_mul, Real.sinh_arsinh, Real.cosh_arsinh]

private lemma cosh_two_mul_arsinh' (w : ℝ) :
    Real.cosh (2 * Real.arsinh w) = 1 + 2 * w ^ 2 := by
  rw [Real.cosh_two_mul, Real.cosh_arsinh, Real.sinh_arsinh, Real.sq_sqrt (by positivity)]
  ring

/-! ### 1. Exact $\mathrm{O}(6)$ Dual Solution & Pullback to $\mathrm{dual}\text{-}\mathbb{S}^5$ -/

/-- Elliptic parameter $m(t) = -1 / \sinh^2 t$ for the $\mathrm{O}(6)$ dual solution
(eq. (3.38)). -/
def o6DualM (t : ℝ) : ℝ := -1 / Real.sinh t ^ 2

theorem o6DualM_def (t : ℝ) : o6DualM t = -1 / Real.sinh t ^ 2 := by rfl

@[simp] theorem o6DualM_apply (t : ℝ) : o6DualM t = -1 / Real.sinh t ^ 2 := by rfl

/-- Negativity of `o6DualM t` for $t \neq 0$. -/
theorem o6DualM_neg {t : ℝ} (ht : t ≠ 0) : o6DualM t < 0 := by
  rw [o6DualM_apply, neg_div, neg_lt_zero]
  exact div_pos one_pos (sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr ht))

/-- Rescaled elliptic coordinate $z(x_2, t) = 2 K(m(t)) x_2 / \pi$ (eq. (3.38)). -/
def o6DualZ (t x₂ : ℝ) : ℝ := 2 * TauCeti.Real.ellipticKParam (o6DualM t) * x₂ / Real.pi

theorem o6DualZ_def (t x₂ : ℝ) :
    o6DualZ t x₂ = 2 * TauCeti.Real.ellipticKParam (o6DualM t) * x₂ / Real.pi := by rfl

@[simp] theorem o6DualZ_apply (t x₂ : ℝ) :
    o6DualZ t x₂ = 2 * TauCeti.Real.ellipticKParam (o6DualM t) * x₂ / Real.pi := by rfl

/-- Metric coefficient $\phi(t) = -(2 K(m(t)) / \pi)^2 \coth t$ (eq. (3.37)). -/
def o6DualPhi (t : ℝ) : ℝ :=
  -(2 * TauCeti.Real.ellipticKParam (o6DualM t) / Real.pi) ^ 2 * (Real.cosh t / Real.sinh t)

theorem o6DualPhi_def (t : ℝ) :
    o6DualPhi t = -(2 * TauCeti.Real.ellipticKParam (o6DualM t) / Real.pi) ^ 2 *
      (Real.cosh t / Real.sinh t) := by rfl

@[simp] theorem o6DualPhi_apply (t : ℝ) :
    o6DualPhi t = -(2 * TauCeti.Real.ellipticKParam (o6DualM t) / Real.pi) ^ 2 *
      (Real.cosh t / Real.sinh t) := by rfl

/-- Elliptic function $F(x_2 \mid t) = -t + y(m(t), z(x_2, t))$ (eq. (3.37)). -/
def o6DualF (t x₂ : ℝ) : ℝ := -t + imaginaryJacobiAm (o6DualM t) (o6DualZ t x₂)

theorem o6DualF_def (t x₂ : ℝ) :
    o6DualF t x₂ = -t + imaginaryJacobiAm (o6DualM t) (o6DualZ t x₂) := by rfl

@[simp] theorem o6DualF_apply (t x₂ : ℝ) :
    o6DualF t x₂ = -t + imaginaryJacobiAm (o6DualM t) (o6DualZ t x₂) := by rfl

/-- Reflected elliptic function $\bar F(x_2, t) = F(-x_2, t)$ (eq. (3.37)). -/
def o6DualFBar (t x₂ : ℝ) : ℝ := o6DualF t (-x₂)

theorem o6DualFBar_def (t x₂ : ℝ) : o6DualFBar t x₂ = o6DualF t (-x₂) := by rfl

@[simp] theorem o6DualFBar_eq (t x₂ : ℝ) :
    o6DualFBar t x₂ = -t - imaginaryJacobiAm (o6DualM t) (o6DualZ t x₂) := by
  rw [o6DualFBar_def, o6DualF_apply, o6DualZ_apply, mul_neg, neg_div, imaginaryJacobiAm_neg]
  rw [o6DualZ_apply]; ring

/-- Exact $\mathrm{O}(6)$ dual-regime target-space metric $G_{\mu\nu}$ (eq. (3.36)). -/
def o6DualEllipticMetric (t : ℝ) (x : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let F := o6DualF t (x 1); let Fb := o6DualFBar t (x 1)
  let cF := (Real.cosh F / Real.sinh F : ℂ); let shF := (Real.sinh F : ℂ)
  let ch1 := (Real.cosh (x 0) : ℂ); let sh1 := (Real.sinh (x 0) : ℂ)
  let cFb := (Real.cosh Fb / Real.sinh Fb : ℂ); let shFb := (Real.sinh Fb : ℂ)
  let ch3 := (Real.cosh (x 2) : ℂ); let sh3 := (Real.sinh (x 2) : ℂ)
  !![cF - ch1 / shF, 0, 0, -(Complex.I * sh1 / shF), 0;
     0, (o6DualPhi t : ℂ), 0, 0, 0;
     0, 0, cFb - ch3 / shFb, 0, -(Complex.I * sh3 / shFb);
     -(Complex.I * sh1 / shF), 0, 0, cF + ch1 / shF, 0;
     0, 0, -(Complex.I * sh3 / shFb), 0, cFb + ch3 / shFb]

theorem o6DualEllipticMetric_def (t : ℝ) (x : Fin 5 → ℝ) :
    o6DualEllipticMetric t x =
      let F := o6DualF t (x 1); let Fb := o6DualFBar t (x 1)
      let cF := (Real.cosh F / Real.sinh F : ℂ); let shF := (Real.sinh F : ℂ)
      let ch1 := (Real.cosh (x 0) : ℂ); let sh1 := (Real.sinh (x 0) : ℂ)
      let cFb := (Real.cosh Fb / Real.sinh Fb : ℂ); let shFb := (Real.sinh Fb : ℂ)
      let ch3 := (Real.cosh (x 2) : ℂ); let sh3 := (Real.sinh (x 2) : ℂ)
      !![cF - ch1 / shF, 0, 0, -(Complex.I * sh1 / shF), 0;
         0, (o6DualPhi t : ℂ), 0, 0, 0;
         0, 0, cFb - ch3 / shFb, 0, -(Complex.I * sh3 / shFb);
         -(Complex.I * sh1 / shF), 0, 0, cF + ch1 / shF, 0;
         0, 0, -(Complex.I * sh3 / shFb), 0, cFb + ch3 / shFb] := by rfl

@[simp] theorem o6DualEllipticMetric_apply (t : ℝ) (x : Fin 5 → ℝ) (mu nu : Fin 5) :
    o6DualEllipticMetric t x mu nu =
      let F := o6DualF t (x 1); let Fb := o6DualFBar t (x 1)
      let cF := (Real.cosh F / Real.sinh F : ℂ); let shF := (Real.sinh F : ℂ)
      let ch1 := (Real.cosh (x 0) : ℂ); let sh1 := (Real.sinh (x 0) : ℂ)
      let cFb := (Real.cosh Fb / Real.sinh Fb : ℂ); let shFb := (Real.sinh Fb : ℂ)
      let ch3 := (Real.cosh (x 2) : ℂ); let sh3 := (Real.sinh (x 2) : ℂ)
      (!![cF - ch1 / shF, 0, 0, -(Complex.I * sh1 / shF), 0;
          0, (o6DualPhi t : ℂ), 0, 0, 0;
          0, 0, cFb - ch3 / shFb, 0, -(Complex.I * sh3 / shFb);
          -(Complex.I * sh1 / shF), 0, 0, cF + ch1 / shF, 0;
          0, 0, -(Complex.I * sh3 / shFb), 0, cFb + ch3 / shFb] :
        Matrix (Fin 5) (Fin 5) ℂ) mu nu := by rfl

/-- Double T-dual $\mathrm{O}(6)$ metric in $(x_1, x_2, x_3, x_4, x_5)$ coordinates. -/
def o6DualTDualMetric (t : ℝ) (x : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let F := o6DualF t (x 1); let Fb := o6DualFBar t (x 1)
  let w1 := (Real.sinh F / (Real.cosh F + Real.cosh (x 0)) : ℂ)
  let w3 := (Real.sinh Fb / (Real.cosh Fb + Real.cosh (x 2)) : ℂ)
  Matrix.diagonal ![w1, (o6DualPhi t : ℂ), w3, w1, w3]

theorem o6DualTDualMetric_def (t : ℝ) (x : Fin 5 → ℝ) :
    o6DualTDualMetric t x =
      let F := o6DualF t (x 1); let Fb := o6DualFBar t (x 1)
      let w1 := (Real.sinh F / (Real.cosh F + Real.cosh (x 0)) : ℂ)
      let w3 := (Real.sinh Fb / (Real.cosh Fb + Real.cosh (x 2)) : ℂ)
      Matrix.diagonal ![w1, (o6DualPhi t : ℂ), w3, w1, w3] := by rfl

@[simp] theorem o6DualTDualMetric_apply (t : ℝ) (x : Fin 5 → ℝ) (mu nu : Fin 5) :
    o6DualTDualMetric t x mu nu =
      let F := o6DualF t (x 1); let Fb := o6DualFBar t (x 1)
      let w1 := (Real.sinh F / (Real.cosh F + Real.cosh (x 0)) : ℂ)
      let w3 := (Real.sinh Fb / (Real.cosh Fb + Real.cosh (x 2)) : ℂ)
      Matrix.diagonal ![w1, (o6DualPhi t : ℂ), w3, w1, w3] mu nu := by rfl

/-- Double T-dual $\mathrm{O}(6)$ Kalb-Ramond 2-form $B$-field. -/
def o6DualTDualBField (t : ℝ) (x : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let b1 := Complex.I * (Real.sinh (x 0) / (Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0)) : ℂ)
  let b3 :=
    Complex.I * (Real.sinh (x 2) / (Real.cosh (o6DualFBar t (x 1)) + Real.cosh (x 2)) : ℂ)
  !![0, 0, 0, b1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, b3; -b1, 0, 0, 0, 0; 0, 0, -b3, 0, 0]

theorem o6DualTDualBField_def (t : ℝ) (x : Fin 5 → ℝ) :
    o6DualTDualBField t x =
      let b1 := Complex.I *
        (Real.sinh (x 0) / (Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0)) : ℂ)
      let b3 := Complex.I *
        (Real.sinh (x 2) / (Real.cosh (o6DualFBar t (x 1)) + Real.cosh (x 2)) : ℂ)
      !![0, 0, 0, b1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, b3; -b1, 0, 0, 0, 0; 0, 0, -b3, 0, 0] := by
  rfl

@[simp] theorem o6DualTDualBField_apply (t : ℝ) (x : Fin 5 → ℝ) (mu nu : Fin 5) :
    o6DualTDualBField t x mu nu =
      let b1 := Complex.I *
        (Real.sinh (x 0) / (Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0)) : ℂ)
      let b3 := Complex.I *
        (Real.sinh (x 2) / (Real.cosh (o6DualFBar t (x 1)) + Real.cosh (x 2)) : ℂ)
      (!![0, 0, 0, b1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, b3; -b1, 0, 0, 0, 0; 0, 0, -b3, 0, 0] :
        Matrix (Fin 5) (Fin 5) ℂ) mu nu := by rfl

private lemma mat5_double_buscher (G0 B0 G1 B1 G2 B2 : Matrix (Fin 5) (Fin 5) ℂ)
    (w1 phi w3 b1 b3 : ℂ)
    (h10 : ∀ mu nu,
      (G1 mu nu = if mu = 0 ∧ nu = 0 ∨ mu = 3 ∧ nu = 3 then w1
        else if mu = 3 ∨ nu = 3 then 0 else G0 mu nu) ∧
      (B1 mu nu = if mu = 0 ∧ nu = 3 then b1
        else if mu = 3 ∧ nu = 0 then -b1 else if mu = 3 ∨ nu = 3 then 0 else B0 mu nu))
    (h20 : ∀ mu nu,
      (G2 mu nu = if mu = 2 ∧ nu = 2 ∨ mu = 4 ∧ nu = 4 then w3
        else if mu = 4 ∨ nu = 4 then 0 else G1 mu nu) ∧
      (B2 mu nu = if mu = 2 ∧ nu = 4 then b3
        else if mu = 4 ∧ nu = 2 then -b3 else if mu = 4 ∨ nu = 4 then 0 else B1 mu nu))
    (hG11 : G0 1 1 = phi)
    (hGoff : ∀ mu nu : Fin 5, mu.1 < 3 → nu.1 < 3 → mu ≠ nu → G0 mu nu = 0)
    (hB0 : B0 = 0) :
    (G2, B2) = (Matrix.diagonal ![w1, phi, w3, w1, w3],
      !![0, 0, 0, b1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, b3; -b1, 0, 0, 0, 0; 0, 0, -b3, 0, 0]) := by
  refine Prod.ext ?_ ?_ <;> ext mu nu <;> dsimp only
  · rw [(h20 mu nu).1, (h10 mu nu).1]
    fin_cases mu <;> fin_cases nu <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        one_ne_zero, zero_ne_one, and_self, and_true, and_false, or_self, ↓reduceIte, ne_eq,
        not_false_eq_true, Matrix.diagonal_apply_ne, Matrix.diagonal_apply_eq,
        Matrix.cons_val_one, Matrix.cons_val_zero] <;>
      first | rfl | exact hG11 | exact hGoff _ _ (by omega) (by omega) (by decide)
  · rw [(h20 mu nu).2, (h10 mu nu).2, hB0]
    fin_cases mu <;> fin_cases nu <;> simp

private lemma mat5_double_buscher_swap (G0 B0 G1 B1 G2 B2 : Matrix (Fin 5) (Fin 5) ℂ)
    (w1 phi w3 b1 b3 : ℂ)
    (h10 : ∀ mu nu,
      (G1 mu nu = if mu = 2 ∧ nu = 2 ∨ mu = 4 ∧ nu = 4 then w3
        else if mu = 4 ∨ nu = 4 then 0 else G0 mu nu) ∧
      (B1 mu nu = if mu = 2 ∧ nu = 4 then b3
        else if mu = 4 ∧ nu = 2 then -b3 else if mu = 4 ∨ nu = 4 then 0 else B0 mu nu))
    (h20 : ∀ mu nu,
      (G2 mu nu = if mu = 0 ∧ nu = 0 ∨ mu = 3 ∧ nu = 3 then w1
        else if mu = 3 ∨ nu = 3 then 0 else G1 mu nu) ∧
      (B2 mu nu = if mu = 0 ∧ nu = 3 then b1
        else if mu = 3 ∧ nu = 0 then -b1 else if mu = 3 ∨ nu = 3 then 0 else B1 mu nu))
    (hG11 : G0 1 1 = phi)
    (hGoff : ∀ mu nu : Fin 5, mu.1 < 3 → nu.1 < 3 → mu ≠ nu → G0 mu nu = 0)
    (hB0 : B0 = 0) :
    (G2, B2) = (Matrix.diagonal ![w1, phi, w3, w1, w3],
      !![0, 0, 0, b1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, b3; -b1, 0, 0, 0, 0; 0, 0, -b3, 0, 0]) := by
  refine Prod.ext ?_ ?_ <;> ext mu nu <;> dsimp only
  · rw [(h20 mu nu).1, (h10 mu nu).1]
    fin_cases mu <;> fin_cases nu <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        one_ne_zero, zero_ne_one, and_self, and_true, and_false, or_self, ↓reduceIte, ne_eq,
        not_false_eq_true, Matrix.diagonal_apply_ne, Matrix.diagonal_apply_eq,
        Matrix.cons_val_one, Matrix.cons_val_zero] <;>
      first | rfl | exact hG11 | exact hGoff _ _ (by omega) (by omega) (by decide)
  · rw [(h20 mu nu).2, (h10 mu nu).2, hB0]
    fin_cases mu <;> fin_cases nu <;> simp

/-- **Commuting double Buscher T-duality of the $\mathrm{O}(6)$ elliptic solution** along the
isometric directions $x_4$ (`i₀ = 3`) and $x_5$ (`i₀ = 4`) on the regular locus. -/
theorem o6Dual_double_buscherTDuality {t : ℝ} {x : Fin 5 → ℝ}
    (hshF : Real.sinh (o6DualF t (x 1)) ≠ 0)
    (hden1 : Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0) ≠ 0)
    (hshFb : Real.sinh (o6DualFBar t (x 1)) ≠ 0)
    (hden3 : Real.cosh (o6DualFBar t (x 1)) + Real.cosh (x 2) ≠ 0) :
    let gb3 := buscherTDuality 3 (o6DualEllipticMetric t x) 0
    let gb4 := buscherTDuality 4 (o6DualEllipticMetric t x) 0
    buscherTDuality 4 gb3.1 gb3.2 = (o6DualTDualMetric t x, o6DualTDualBField t x) ∧
      buscherTDuality 3 gb4.1 gb4.2 = (o6DualTDualMetric t x, o6DualTDualBField t x) := by
  intro gb3 gb4
  have h1 := buscherTDuality_ellipticBlock (j₀ := (0 : Fin 5)) (i₀ := (3 : Fin 5)) (by decide)
    (G := o6DualEllipticMetric t x) (B := 0) hshF hden1 rfl rfl rfl
    (fun mu hm0 hm3 ↦ by
      rw [o6DualEllipticMetric_apply]
      fin_cases mu <;> first | exact absurd rfl hm0 | exact absurd rfl hm3 | simp)
    (fun _ ↦ rfl)
  have h1' := buscherTDuality_ellipticBlock (j₀ := (2 : Fin 5)) (i₀ := (4 : Fin 5)) (by decide)
    (G := gb3.1) (B := gb3.2) hshFb hden3
    (by rw [buscherTDuality_fst, (h1 2 2).1, o6DualEllipticMetric_apply]; simp)
    (by rw [buscherTDuality_fst, (h1 2 4).1, o6DualEllipticMetric_apply]; simp)
    (by rw [buscherTDuality_fst, (h1 4 4).1, o6DualEllipticMetric_apply]; simp)
    (fun mu hm2 hm4 ↦ by
      rw [buscherTDuality_fst, (h1 mu 4).1, o6DualEllipticMetric_apply]
      fin_cases mu <;> first | exact absurd rfl hm2 | exact absurd rfl hm4 | simp)
    (fun mu ↦ by rw [buscherTDuality_snd, (h1 mu 4).2]; fin_cases mu <;> simp)
  have h2 := buscherTDuality_ellipticBlock (j₀ := (2 : Fin 5)) (i₀ := (4 : Fin 5)) (by decide)
    (G := o6DualEllipticMetric t x) (B := 0) hshFb hden3 rfl rfl rfl
    (fun mu hm2 hm4 ↦ by
      rw [o6DualEllipticMetric_apply]
      fin_cases mu <;> first | exact absurd rfl hm2 | exact absurd rfl hm4 | simp)
    (fun _ ↦ rfl)
  have h2' := buscherTDuality_ellipticBlock (j₀ := (0 : Fin 5)) (i₀ := (3 : Fin 5)) (by decide)
    (G := gb4.1) (B := gb4.2) hshF hden1
    (by rw [buscherTDuality_fst, (h2 0 0).1, o6DualEllipticMetric_apply]; simp)
    (by rw [buscherTDuality_fst, (h2 0 3).1, o6DualEllipticMetric_apply]; simp)
    (by rw [buscherTDuality_fst, (h2 3 3).1, o6DualEllipticMetric_apply]; simp)
    (fun mu hm0 hm3 ↦ by
      rw [buscherTDuality_fst, (h2 mu 3).1, o6DualEllipticMetric_apply]
      fin_cases mu <;> first | exact absurd rfl hm0 | exact absurd rfl hm3 | simp)
    (fun mu ↦ by rw [buscherTDuality_snd, (h2 mu 3).2]; fin_cases mu <;> simp)
  have hG11 : o6DualEllipticMetric t x 1 1 = (o6DualPhi t : ℂ) := by rfl
  have hGoff : ∀ mu nu : Fin 5, mu.1 < 3 → nu.1 < 3 → mu ≠ nu →
      o6DualEllipticMetric t x mu nu = 0 := by
    intro mu nu hmu hnu hne
    rw [o6DualEllipticMetric_apply]
    fin_cases mu <;> fin_cases nu <;> first | contradiction | omega | simp
  rw [o6DualTDualMetric_def, o6DualTDualBField_def]
  exact ⟨mat5_double_buscher (o6DualEllipticMetric t x) 0 gb3.1 gb3.2
      (buscherTDuality 4 gb3.1 gb3.2).1 (buscherTDuality 4 gb3.1 gb3.2).2 _ _ _ _ _
      (fun mu nu ↦ by simpa only [gb3, buscherTDuality_fst, buscherTDuality_snd] using h1 mu nu)
      (fun mu nu ↦ by simpa only [buscherTDuality_fst, buscherTDuality_snd] using h1' mu nu)
      hG11 hGoff rfl,
    mat5_double_buscher_swap (o6DualEllipticMetric t x) 0 gb4.1 gb4.2
      (buscherTDuality 3 gb4.1 gb4.2).1 (buscherTDuality 3 gb4.1 gb4.2).2 _ _ _ _ _
      (fun mu nu ↦ by simpa only [gb4, buscherTDuality_fst, buscherTDuality_snd] using h2 mu nu)
      (fun mu nu ↦ by simpa only [buscherTDuality_fst, buscherTDuality_snd] using h2' mu nu)
      hG11 hGoff rfl⟩

/-- Deformed $\mathrm{dual}\text{-}\mathbb{S}^5$ metric $ds^2_{\mathrm{dual}\text{-}\mathbb{S}^5}$
in $(\theta_1, \theta_2, \theta_3, \phi_2, \phi_3)$ (eq. (3.39)). -/
def dualS5Metric (κ : ℝ) (θ : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let s1 := Real.sin (θ 0) ^ 2; let s2 := Real.sin (θ 1) ^ 2; let c2 := Real.cos (θ 1) ^ 2
  let s3 := Real.sin (θ 2) ^ 2; let c3 := Real.cos (θ 2) ^ 2
  let d1 := 1 - κ ^ 2 * s1; let d2 := 1 - κ ^ 2 * s1 ^ 2 * s2
  let d3 := 1 - κ ^ 2 * s1 ^ 2 * s2 ^ 2 * s3
  Matrix.diagonal
    ![(Complex.ofReal (κ / d1)), (Complex.ofReal (κ * s1 / d2)),
      (Complex.ofReal (κ * s1 * s2 / d3)), (Complex.ofReal (κ * s1 * c2 / d2)),
      (Complex.ofReal (κ * s1 * s2 * c3 / d3))]

theorem dualS5Metric_def (κ : ℝ) (θ : Fin 5 → ℝ) :
    dualS5Metric κ θ =
      let s1 := Real.sin (θ 0) ^ 2; let s2 := Real.sin (θ 1) ^ 2; let c2 := Real.cos (θ 1) ^ 2
      let s3 := Real.sin (θ 2) ^ 2; let c3 := Real.cos (θ 2) ^ 2
      let d1 := 1 - κ ^ 2 * s1; let d2 := 1 - κ ^ 2 * s1 ^ 2 * s2
      let d3 := 1 - κ ^ 2 * s1 ^ 2 * s2 ^ 2 * s3
      Matrix.diagonal
        ![(Complex.ofReal (κ / d1)), (Complex.ofReal (κ * s1 / d2)),
          (Complex.ofReal (κ * s1 * s2 / d3)), (Complex.ofReal (κ * s1 * c2 / d2)),
          (Complex.ofReal (κ * s1 * s2 * c3 / d3))] := by rfl

@[simp] theorem dualS5Metric_apply (κ : ℝ) (θ : Fin 5 → ℝ) (mu nu : Fin 5) :
    dualS5Metric κ θ mu nu =
      let s1 := Real.sin (θ 0) ^ 2; let s2 := Real.sin (θ 1) ^ 2; let c2 := Real.cos (θ 1) ^ 2
      let s3 := Real.sin (θ 2) ^ 2; let c3 := Real.cos (θ 2) ^ 2
      let d1 := 1 - κ ^ 2 * s1; let d2 := 1 - κ ^ 2 * s1 ^ 2 * s2
      let d3 := 1 - κ ^ 2 * s1 ^ 2 * s2 ^ 2 * s3
      Matrix.diagonal
        ![(Complex.ofReal (κ / d1)), (Complex.ofReal (κ * s1 / d2)),
          (Complex.ofReal (κ * s1 * s2 / d3)), (Complex.ofReal (κ * s1 * c2 / d2)),
          (Complex.ofReal (κ * s1 * s2 * c3 / d3))] mu nu := by rfl

/-- Exact differential pullback target metric $4\,ds^2_{\mathrm{dual}\text{-}\mathbb{S}^5}$
(eq. (3.39)). -/
def dualS5MetricScaled (κ : ℝ) (θ : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  (4 : ℂ) • dualS5Metric κ θ

theorem dualS5MetricScaled_def (κ : ℝ) (θ : Fin 5 → ℝ) :
    dualS5MetricScaled κ θ = (4 : ℂ) • dualS5Metric κ θ := by rfl

@[simp] theorem dualS5MetricScaled_apply (κ : ℝ) (θ : Fin 5 → ℝ) (mu nu : Fin 5) :
    dualS5MetricScaled κ θ mu nu = 4 * dualS5Metric κ θ mu nu := by rfl

/-- Deformed $\mathrm{dual}\text{-}\mathbb{S}^5$ Kalb-Ramond 2-form
$B_{\mathrm{dual}\text{-}\mathbb{S}^5}$ in $(\theta_1, \theta_2, \theta_3, \phi_2, \phi_3)$
(eq. (3.39)). -/
def dualS5BField (κ : ℝ) (θ : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let s1 := Real.sin (θ 0) ^ 2; let s2 := Real.sin (θ 1) ^ 2; let s3 := Real.sin (θ 2) ^ 2
  let b2 := -(Complex.I * (κ : ℂ) ^ 2 / 2) *
    Complex.ofReal (s1 ^ 2 * Real.sin (2 * θ 1) / (1 - κ ^ 2 * s1 ^ 2 * s2))
  let b3 := -(Complex.I * (κ : ℂ) ^ 2 / 2) *
    Complex.ofReal (s1 ^ 2 * s2 ^ 2 * Real.sin (2 * θ 2) / (1 - κ ^ 2 * s1 ^ 2 * s2 ^ 2 * s3))
  !![0, 0, 0, 0, 0; 0, 0, 0, b2, 0; 0, 0, 0, 0, b3; 0, -b2, 0, 0, 0; 0, 0, -b3, 0, 0]

theorem dualS5BField_def (κ : ℝ) (θ : Fin 5 → ℝ) :
    dualS5BField κ θ =
      let s1 := Real.sin (θ 0) ^ 2; let s2 := Real.sin (θ 1) ^ 2; let s3 := Real.sin (θ 2) ^ 2
      let b2 := -(Complex.I * (κ : ℂ) ^ 2 / 2) *
        Complex.ofReal (s1 ^ 2 * Real.sin (2 * θ 1) / (1 - κ ^ 2 * s1 ^ 2 * s2))
      let b3 := -(Complex.I * (κ : ℂ) ^ 2 / 2) *
        Complex.ofReal (s1 ^ 2 * s2 ^ 2 * Real.sin (2 * θ 2) / (1 - κ ^ 2 * s1 ^ 2 * s2 ^ 2 * s3))
      !![0, 0, 0, 0, 0; 0, 0, 0, b2, 0; 0, 0, 0, 0, b3; 0, -b2, 0, 0, 0; 0, 0, -b3, 0, 0] := by
  rfl

@[simp] theorem dualS5BField_apply (κ : ℝ) (θ : Fin 5 → ℝ) (mu nu : Fin 5) :
    dualS5BField κ θ mu nu =
      let s1 := Real.sin (θ 0) ^ 2; let s2 := Real.sin (θ 1) ^ 2; let s3 := Real.sin (θ 2) ^ 2
      let b2 := -(Complex.I * (κ : ℂ) ^ 2 / 2) *
        Complex.ofReal (s1 ^ 2 * Real.sin (2 * θ 1) / (1 - κ ^ 2 * s1 ^ 2 * s2))
      let b3 := -(Complex.I * (κ : ℂ) ^ 2 / 2) *
        Complex.ofReal (s1 ^ 2 * s2 ^ 2 * Real.sin (2 * θ 2) / (1 - κ ^ 2 * s1 ^ 2 * s2 ^ 2 * s3))
      (!![0, 0, 0, 0, 0; 0, 0, 0, b2, 0; 0, 0, 0, 0, b3;
          0, -b2, 0, 0, 0; 0, 0, -b3, 0, 0] : Matrix (Fin 5) (Fin 5) ℂ) mu nu := by rfl

/-- Physical part of the pulled-back Kalb-Ramond 2-form
$4\,B_{\mathrm{dual}\text{-}\mathbb{S}^5}$. -/
def dualS5BFieldScaled (κ : ℝ) (θ : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  (4 : ℂ) • dualS5BField κ θ

theorem dualS5BFieldScaled_def (κ : ℝ) (θ : Fin 5 → ℝ) :
    dualS5BFieldScaled κ θ = (4 : ℂ) • dualS5BField κ θ := by rfl

@[simp] theorem dualS5BFieldScaled_apply (κ : ℝ) (θ : Fin 5 → ℝ) (mu nu : Fin 5) :
    dualS5BFieldScaled κ θ mu nu = 4 * dualS5BField κ θ mu nu := by rfl

/-- Real-analytic coordinate transformation $(\theta_1, \theta_2, \theta_3, \phi_2, \phi_3) \mapsto
(x_1, x_2, x_3, x_4, x_5)$ mapping the double T-dual $\mathrm{O}(6)$ solution to
$\mathrm{dual}\text{-}\mathbb{S}^5$ (before eq. (3.39)). -/
def o6DualCoordMap (t : ℝ) (θ : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let S := Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2
  let R := √((1 - Real.tanh t ^ 2 * S) / (1 - Real.tanh t ^ 2))
  let k := 1 / √(1 - o6DualM t); let y := t - 2 * Real.artanh (Real.tanh t * S)
  let z := k * TauCeti.Real.legendreF (-Real.arcsin (Real.tanh y / k)) k
  ![2 * Real.arsinh (Real.cos (θ 0) / (Real.sin (θ 0) * Real.cos (θ 1)) * R),
    -(Real.pi / (2 * TauCeti.Real.ellipticKParam (o6DualM t)) * z),
    2 * Real.arsinh (Real.tan (θ 2)), -2 * θ 3, 2 * θ 4]

theorem o6DualCoordMap_def (t : ℝ) (θ : Fin 5 → ℝ) :
    o6DualCoordMap t θ =
      let S := Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2
      let R := √((1 - Real.tanh t ^ 2 * S) / (1 - Real.tanh t ^ 2))
      let k := 1 / √(1 - o6DualM t); let y := t - 2 * Real.artanh (Real.tanh t * S)
      let z := k * TauCeti.Real.legendreF (-Real.arcsin (Real.tanh y / k)) k
      ![2 * Real.arsinh (Real.cos (θ 0) / (Real.sin (θ 0) * Real.cos (θ 1)) * R),
        -(Real.pi / (2 * TauCeti.Real.ellipticKParam (o6DualM t)) * z),
        2 * Real.arsinh (Real.tan (θ 2)), -2 * θ 3, 2 * θ 4] := by rfl

@[simp] theorem o6DualCoordMap_apply (t : ℝ) (θ : Fin 5 → ℝ) (i : Fin 5) :
    o6DualCoordMap t θ i =
      let S := Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2
      let R := √((1 - Real.tanh t ^ 2 * S) / (1 - Real.tanh t ^ 2))
      let k := 1 / √(1 - o6DualM t); let y := t - 2 * Real.artanh (Real.tanh t * S)
      let z := k * TauCeti.Real.legendreF (-Real.arcsin (Real.tanh y / k)) k
      (![2 * Real.arsinh (Real.cos (θ 0) / (Real.sin (θ 0) * Real.cos (θ 1)) * R),
        -(Real.pi / (2 * TauCeti.Real.ellipticKParam (o6DualM t)) * z),
        2 * Real.arsinh (Real.tan (θ 2)), -2 * θ 3, 2 * θ 4] : Fin 5 → ℝ) i := by rfl

/-- Gauge potential 1-form $\Omega_{\mathrm{gauge}}$ generating the closed exact difference
$J^\top \tilde B_{\mathrm{O}(6)} J - 4 B_{\mathrm{dual}\text{-}\mathbb{S}^5}$. -/
def o6ExactGaugeOneForm (t : ℝ) (θ : Fin 5 → ℝ) : Fin 5 → ℂ :=
  let s1 := Real.sin (θ 0) ^ 2; let s2 := Real.sin (θ 1) ^ 2
  let c2 := Real.cos (θ 1) ^ 2; let c3 := Real.cos (θ 2) ^ 2
  ![0, 0, 0, 2 * Complex.I *
    Complex.ofReal (Real.log (s1 * c2 / ((1 - s1 * s2) * (1 - Real.tanh t ^ 2 * s1 * s2)))),
    -2 * Complex.I * Complex.ofReal (Real.log c3)]

theorem o6ExactGaugeOneForm_def (t : ℝ) (θ : Fin 5 → ℝ) :
    o6ExactGaugeOneForm t θ =
      let s1 := Real.sin (θ 0) ^ 2; let s2 := Real.sin (θ 1) ^ 2
      let c2 := Real.cos (θ 1) ^ 2; let c3 := Real.cos (θ 2) ^ 2
      ![0, 0, 0, 2 * Complex.I *
        Complex.ofReal (Real.log (s1 * c2 / ((1 - s1 * s2) * (1 - Real.tanh t ^ 2 * s1 * s2)))),
        -2 * Complex.I * Complex.ofReal (Real.log c3)] := by rfl

@[simp] theorem o6ExactGaugeOneForm_apply (t : ℝ) (θ : Fin 5 → ℝ) (i : Fin 5) :
    o6ExactGaugeOneForm t θ i =
      let s1 := Real.sin (θ 0) ^ 2; let s2 := Real.sin (θ 1) ^ 2
      let c2 := Real.cos (θ 1) ^ 2; let c3 := Real.cos (θ 2) ^ 2
      (![0, 0, 0, 2 * Complex.I *
        Complex.ofReal (Real.log (s1 * c2 / ((1 - s1 * s2) * (1 - Real.tanh t ^ 2 * s1 * s2)))),
        -2 * Complex.I * Complex.ofReal (Real.log c3)] : Fin 5 → ℂ) i := by rfl

/-- Closed exact gauge 2-form $d\Omega_{\mathrm{gauge}}$ appearing in the $\mathrm{O}(6)$
coordinate pullback. -/
def o6ExactGaugeBField (t : ℝ) (θ : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let s1 := Real.sin (θ 0) ^ 2; let s2 := Real.sin (θ 1) ^ 2; let S := s1 * s2
  let κ := -Real.tanh t
  let g03 := 4 * Complex.I *
    Complex.ofReal (Real.cos (θ 0) / (Real.sin (θ 0) * (1 - S) * (1 - κ ^ 2 * S)) *
      (1 - κ ^ 2 * S ^ 2))
  let g13 := -4 * Complex.I *
    Complex.ofReal (Real.sin (θ 1) / (Real.cos (θ 1) * (1 - S) * (1 - κ ^ 2 * S)) *
      (1 - s1 - κ ^ 2 * s1 + 2 * κ ^ 2 * s1 * S - κ ^ 2 * S ^ 2))
  let g24 := 4 * Complex.I * Complex.ofReal (Real.tan (θ 2))
  !![0, 0, 0, g03, 0; 0, 0, 0, g13, 0; 0, 0, 0, 0, g24; -g03, -g13, 0, 0, 0; 0, 0, -g24, 0, 0]

theorem o6ExactGaugeBField_def (t : ℝ) (θ : Fin 5 → ℝ) :
    o6ExactGaugeBField t θ =
      let s1 := Real.sin (θ 0) ^ 2; let s2 := Real.sin (θ 1) ^ 2; let S := s1 * s2
      let κ := -Real.tanh t
      let g03 := 4 * Complex.I *
        Complex.ofReal (Real.cos (θ 0) / (Real.sin (θ 0) * (1 - S) * (1 - κ ^ 2 * S)) *
          (1 - κ ^ 2 * S ^ 2))
      let g13 := -4 * Complex.I *
        Complex.ofReal (Real.sin (θ 1) / (Real.cos (θ 1) * (1 - S) * (1 - κ ^ 2 * S)) *
          (1 - s1 - κ ^ 2 * s1 + 2 * κ ^ 2 * s1 * S - κ ^ 2 * S ^ 2))
      let g24 := 4 * Complex.I * Complex.ofReal (Real.tan (θ 2))
      !![0, 0, 0, g03, 0; 0, 0, 0, g13, 0; 0, 0, 0, 0, g24;
         -g03, -g13, 0, 0, 0; 0, 0, -g24, 0, 0] := by rfl

@[simp] theorem o6ExactGaugeBField_apply (t : ℝ) (θ : Fin 5 → ℝ) (mu nu : Fin 5) :
    o6ExactGaugeBField t θ mu nu =
      let s1 := Real.sin (θ 0) ^ 2; let s2 := Real.sin (θ 1) ^ 2; let S := s1 * s2
      let κ := -Real.tanh t
      let g03 := 4 * Complex.I *
        Complex.ofReal (Real.cos (θ 0) / (Real.sin (θ 0) * (1 - S) * (1 - κ ^ 2 * S)) *
          (1 - κ ^ 2 * S ^ 2))
      let g13 := -4 * Complex.I *
        Complex.ofReal (Real.sin (θ 1) / (Real.cos (θ 1) * (1 - S) * (1 - κ ^ 2 * S)) *
          (1 - s1 - κ ^ 2 * s1 + 2 * κ ^ 2 * s1 * S - κ ^ 2 * S ^ 2))
      let g24 := 4 * Complex.I * Complex.ofReal (Real.tan (θ 2))
      (!![0, 0, 0, g03, 0; 0, 0, 0, g13, 0; 0, 0, 0, 0, g24;
          -g03, -g13, 0, 0, 0; 0, 0, -g24, 0, 0] : Matrix (Fin 5) (Fin 5) ℂ) mu nu := by rfl

private lemma o6ExactGaugeOneForm_cd2 {t : ℝ} {θ : Fin 5 → ℝ}
    (hs1 : Real.sin (θ 0) ≠ 0) (hc2 : Real.cos (θ 1) ≠ 0) (hc3 : Real.cos (θ 2) ≠ 0)
    (h1S : 1 - Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2 ≠ 0)
    (h1κS : 1 - Real.tanh t ^ 2 * (Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2) ≠ 0) (i : Fin 5) :
    ContDiffAt ℝ 2 (fun y ↦ o6ExactGaugeOneForm t y i) θ := by
  have hpi : ∀ a : Fin 5, ContDiff ℝ 2 (fun y : Fin 5 → ℝ ↦ y a) := fun a ↦
    contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) a
  have hs1_cd : ContDiff ℝ 2 (fun y : Fin 5 → ℝ ↦ Real.sin (y 0) ^ 2) :=
    (Real.contDiff_sin.comp (hpi 0)).pow 2
  have hs2_cd : ContDiff ℝ 2 (fun y : Fin 5 → ℝ ↦ Real.sin (y 1) ^ 2) :=
    (Real.contDiff_sin.comp (hpi 1)).pow 2
  have hc2_cd : ContDiff ℝ 2 (fun y : Fin 5 → ℝ ↦ Real.cos (y 1) ^ 2) :=
    (Real.contDiff_cos.comp (hpi 1)).pow 2
  have hc3_cd : ContDiff ℝ 2 (fun y : Fin 5 → ℝ ↦ Real.cos (y 2) ^ 2) :=
    (Real.contDiff_cos.comp (hpi 2)).pow 2
  have hnum_cd : ContDiff ℝ 2 (fun y : Fin 5 → ℝ ↦ Real.sin (y 0) ^ 2 * Real.cos (y 1) ^ 2) :=
    hs1_cd.mul hc2_cd
  have hden_cd : ContDiff ℝ 2 (fun y : Fin 5 → ℝ ↦
      (1 - Real.sin (y 0) ^ 2 * Real.sin (y 1) ^ 2) *
        (1 - Real.tanh t ^ 2 * (Real.sin (y 0) ^ 2 * Real.sin (y 1) ^ 2))) :=
    (contDiff_const.sub (hs1_cd.mul hs2_cd)).mul
      (contDiff_const.sub (contDiff_const.mul (hs1_cd.mul hs2_cd)))
  fin_cases i
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · have hq : ContDiffAt ℝ 2 (fun y : Fin 5 → ℝ ↦
        (Real.sin (y 0) ^ 2 * Real.cos (y 1) ^ 2) /
          ((1 - Real.sin (y 0) ^ 2 * Real.sin (y 1) ^ 2) *
            (1 - Real.tanh t ^ 2 * (Real.sin (y 0) ^ 2 * Real.sin (y 1) ^ 2)))) θ :=
      hnum_cd.contDiffAt.div hden_cd.contDiffAt (mul_ne_zero h1S h1κS)
    have harg_ne : Real.sin (θ 0) ^ 2 * Real.cos (θ 1) ^ 2 /
        ((1 - Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2) *
          (1 - Real.tanh t ^ 2 * (Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2))) ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero 2 hs1) (pow_ne_zero 2 hc2)) (mul_ne_zero h1S h1κS)
    have hlog := Complex.ofRealCLM.contDiff.contDiffAt.comp θ (hq.log harg_ne)
    simpa [o6ExactGaugeOneForm_apply, mul_assoc] using
      (contDiffAt_const (c := 2 * Complex.I)).mul hlog
  · have hlog := Complex.ofRealCLM.contDiff.contDiffAt.comp θ
      (hc3_cd.contDiffAt.log (pow_ne_zero 2 hc3))
    simpa [o6ExactGaugeOneForm_apply, mul_assoc] using
      (contDiffAt_const (c := -2 * Complex.I)).mul hlog

private lemma skew5_eq_of_coord {g03 g13 g24 : ℂ} {D : Fin 5 → Fin 5 → ℂ}
    (h03 : D 0 3 = g03) (h13 : D 1 3 = g13) (h24 : D 2 4 = g24)
    (h0 : ∀ a b : Fin 5, ¬((a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 4)) → D a b = 0)
    (mu nu : Fin 5) :
    (!![0, 0, 0, g03, 0; 0, 0, 0, g13, 0; 0, 0, 0, 0, g24;
        -g03, -g13, 0, 0, 0; 0, 0, -g24, 0, 0] : Matrix (Fin 5) (Fin 5) ℂ) mu nu =
      D mu nu - D nu mu := by
  have hD : ∀ a b : Fin 5,
      D a b = if a = 0 ∧ b = 3 then g03 else if a = 1 ∧ b = 3 then g13
        else if a = 2 ∧ b = 4 then g24 else 0 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;>
      first | exact h03 | exact h13 | exact h24 | exact h0 _ _ (by decide)
  rw [hD mu nu, hD nu mu]
  fin_cases mu <;> fin_cases nu <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      one_ne_zero, zero_ne_one, and_self, and_true, and_false, ↓reduceIte, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    ring

/-- Exterior-derivative identity $B_{\mathrm{gauge}} = d\Omega_{\mathrm{gauge}}$ on the regular
$\mathrm{O}(6)$ open chart. -/
theorem o6ExactGaugeBField_eq_extDeriv {t : ℝ} {θ : Fin 5 → ℝ}
    (hs1 : Real.sin (θ 0) ≠ 0) (hc2 : Real.cos (θ 1) ≠ 0) (hc3 : Real.cos (θ 2) ≠ 0)
    (h1S : 1 - Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2 ≠ 0)
    (h1κS : 1 - Real.tanh t ^ 2 * (Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2) ≠ 0) (mu nu : Fin 5) :
    o6ExactGaugeBField t θ mu nu =
      coordDeriv mu (fun y ↦ o6ExactGaugeOneForm t y nu) θ -
        coordDeriv nu (fun y ↦ o6ExactGaugeOneForm t y mu) θ := by
  set s1 := Real.sin (θ 0) ^ 2
  set s2 := Real.sin (θ 1) ^ 2
  set c2 := Real.cos (θ 1) ^ 2
  set S := s1 * s2
  set κ := -Real.tanh t
  have hκ2 : Real.tanh t ^ 2 = κ ^ 2 := by dsimp only [κ]; ring
  have hd03 : coordDeriv 0 (fun y ↦ o6ExactGaugeOneForm t y 3) θ =
      4 * Complex.I * Complex.ofReal (Real.cos (θ 0) /
        (Real.sin (θ 0) * (1 - S) * (1 - κ ^ 2 * S)) * (1 - κ ^ 2 * S ^ 2)) := by
    rw [coordDeriv_apply]
    let f : ℝ → ℝ := fun s ↦ Real.sin s ^ 2 * c2 /
      ((1 - Real.sin s ^ 2 * s2) * (1 - κ ^ 2 * (Real.sin s ^ 2 * s2)))
    have hfun : (fun s : ℝ ↦ o6ExactGaugeOneForm t (Function.update θ 0 s) 3) =
        fun s ↦ 2 * Complex.I * Complex.ofReal (Real.log (f s)) := by
      ext s; simp [o6ExactGaugeOneForm_apply, f, s2, c2, hκ2, mul_assoc]
    have hfs := hasDerivAt_sin_sq' (θ 0)
    have hnum : HasDerivAt (fun s ↦ Real.sin s ^ 2 * c2)
        (2 * Real.sin (θ 0) * Real.cos (θ 0) * c2) (θ 0) := hfs.mul_const c2
    have hden1 : HasDerivAt (fun s ↦ 1 - Real.sin s ^ 2 * s2)
        (-(2 * Real.sin (θ 0) * Real.cos (θ 0) * s2)) (θ 0) :=
      (hfs.mul_const s2).const_sub 1
    have hden2 : HasDerivAt (fun s ↦ 1 - κ ^ 2 * (Real.sin s ^ 2 * s2))
        (-(κ ^ 2 * (2 * Real.sin (θ 0) * Real.cos (θ 0) * s2))) (θ 0) :=
      ((hfs.mul_const s2).const_mul (κ ^ 2)).const_sub 1
    have hf_d := hnum.fun_div (hden1.fun_mul hden2) (mul_ne_zero h1S (hκ2 ▸ h1κS))
    have hf0 : f (θ 0) ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 2 hs1) (pow_ne_zero 2 hc2))
      (mul_ne_zero h1S (hκ2 ▸ h1κS))
    have hlog := ((hf_d.log hf0).ofReal_comp).const_mul (2 * Complex.I)
    rw [hfun, hlog.deriv]
    rw [show ∀ r : ℝ, (2 : ℂ) * Complex.I * Complex.ofReal r =
        Complex.I * Complex.ofReal (2 * r) by intro r; push_cast; ring]
    rw [show ∀ r : ℝ, (4 : ℂ) * Complex.I * Complex.ofReal r =
        Complex.I * Complex.ofReal (4 * r) by intro r; push_cast; ring]
    congr 2
    have hc2_ne : c2 ≠ 0 := pow_ne_zero 2 hc2
    have hκS_ne : 1 - κ ^ 2 * S ≠ 0 := hκ2 ▸ h1κS
    dsimp only [f, S, s1, s2, c2]
    field_simp [hs1, hc2_ne, h1S, hκS_ne]; ring
  have hd13 : coordDeriv 1 (fun y ↦ o6ExactGaugeOneForm t y 3) θ =
      -4 * Complex.I * Complex.ofReal (Real.sin (θ 1) /
        (Real.cos (θ 1) * (1 - S) * (1 - κ ^ 2 * S)) *
        (1 - s1 - κ ^ 2 * s1 + 2 * κ ^ 2 * s1 * S - κ ^ 2 * S ^ 2)) := by
    rw [coordDeriv_apply]
    let f : ℝ → ℝ := fun s ↦ s1 * Real.cos s ^ 2 /
      ((1 - s1 * Real.sin s ^ 2) * (1 - κ ^ 2 * (s1 * Real.sin s ^ 2)))
    have hfun : (fun s : ℝ ↦ o6ExactGaugeOneForm t (Function.update θ 1 s) 3) =
        fun s ↦ 2 * Complex.I * Complex.ofReal (Real.log (f s)) := by
      ext s; simp [o6ExactGaugeOneForm_apply, f, s1, hκ2, mul_assoc]
    have hfs := hasDerivAt_sin_sq' (θ 1)
    have hfc : HasDerivAt (fun s : ℝ ↦ Real.cos s ^ 2) (-2 * Real.sin (θ 1) * Real.cos (θ 1))
        (θ 1) := by
      convert (Real.hasDerivAt_cos (θ 1)).mul (Real.hasDerivAt_cos (θ 1)) using 1
      · ext s; simp [sq]
      · ring
    have hnum : HasDerivAt (fun s ↦ s1 * Real.cos s ^ 2)
        (s1 * (-2 * Real.sin (θ 1) * Real.cos (θ 1))) (θ 1) := hfc.const_mul s1
    have hden1 : HasDerivAt (fun s ↦ 1 - s1 * Real.sin s ^ 2)
        (-(s1 * (2 * Real.sin (θ 1) * Real.cos (θ 1)))) (θ 1) :=
      (hfs.const_mul s1).const_sub 1
    have hden2 : HasDerivAt (fun s ↦ 1 - κ ^ 2 * (s1 * Real.sin s ^ 2))
        (-(κ ^ 2 * (s1 * (2 * Real.sin (θ 1) * Real.cos (θ 1))))) (θ 1) :=
      ((hfs.const_mul s1).const_mul (κ ^ 2)).const_sub 1
    have hf_d := hnum.fun_div (hden1.fun_mul hden2) (mul_ne_zero h1S (hκ2 ▸ h1κS))
    have hf0 : f (θ 1) ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 2 hs1) (pow_ne_zero 2 hc2))
      (mul_ne_zero h1S (hκ2 ▸ h1κS))
    have hlog := ((hf_d.log hf0).ofReal_comp).const_mul (2 * Complex.I)
    rw [hfun, hlog.deriv]
    rw [show ∀ r : ℝ, (2 : ℂ) * Complex.I * Complex.ofReal r =
        Complex.I * Complex.ofReal (2 * r) by intro r; push_cast; ring]
    rw [show ∀ r : ℝ, (-4 : ℂ) * Complex.I * Complex.ofReal r =
        Complex.I * Complex.ofReal (-4 * r) by intro r; push_cast; ring]
    congr 2
    have hs1_ne : s1 ≠ 0 := pow_ne_zero 2 hs1
    have hκS_ne : 1 - κ ^ 2 * S ≠ 0 := hκ2 ▸ h1κS
    have hc2_eq : Real.cos (θ 1) ^ 2 = 1 - s2 := by
      dsimp only [s2]; linarith [Real.sin_sq_add_cos_sq (θ 1)]
    dsimp only [f, S, s1, s2]
    field_simp [hs1_ne, hc2, h1S, hκS_ne]
    rw [hc2_eq]; ring
  have hd24 : coordDeriv 2 (fun y ↦ o6ExactGaugeOneForm t y 4) θ =
      4 * Complex.I * Complex.ofReal (Real.tan (θ 2)) := by
    rw [coordDeriv_apply]
    have hfun : (fun s : ℝ ↦ o6ExactGaugeOneForm t (Function.update θ 2 s) 4) =
        fun s ↦ -2 * Complex.I * Complex.ofReal (Real.log (Real.cos s ^ 2)) := by
      ext s; simp [o6ExactGaugeOneForm_apply]
    have hfc : HasDerivAt (fun s : ℝ ↦ Real.cos s ^ 2) (-2 * Real.sin (θ 2) * Real.cos (θ 2))
        (θ 2) := by
      convert (Real.hasDerivAt_cos (θ 2)).mul (Real.hasDerivAt_cos (θ 2)) using 1
      · ext s; simp [sq]
      · ring
    have hlog := ((hfc.log (pow_ne_zero 2 hc3)).ofReal_comp).const_mul (-2 * Complex.I)
    rw [hfun, hlog.deriv]
    rw [show ∀ r : ℝ, (-2 : ℂ) * Complex.I * Complex.ofReal r =
        Complex.I * Complex.ofReal (-2 * r) by intro r; push_cast; ring]
    rw [show ∀ r : ℝ, (4 : ℂ) * Complex.I * Complex.ofReal r =
        Complex.I * Complex.ofReal (4 * r) by intro r; push_cast; ring]
    congr 2
    rw [Real.tan_eq_sin_div_cos]; field_simp [hc3]; ring
  have hzero : ∀ a b : Fin 5, ¬((a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 4)) →
      coordDeriv a (fun y ↦ o6ExactGaugeOneForm t y b) θ = 0 := by
    intro a b hab
    fin_cases b
    · exact coordDeriv_const a 0 θ
    · exact coordDeriv_const a 0 θ
    · exact coordDeriv_const a 0 θ
    · have ha : a ≠ 0 ∧ a ≠ 1 :=
        ⟨fun h ↦ hab (Or.inl ⟨h, rfl⟩), fun h ↦ hab (Or.inr (Or.inl ⟨h, rfl⟩))⟩
      exact coordDeriv_of_indep a _ θ fun s ↦ by
        simp [o6ExactGaugeOneForm_apply,
          Function.update_of_ne ha.1.symm, Function.update_of_ne ha.2.symm]
    · have ha : a ≠ 2 := fun h ↦ hab (Or.inr (Or.inr ⟨h, rfl⟩))
      exact coordDeriv_of_indep a _ θ fun s ↦ by
        simp [o6ExactGaugeOneForm_apply, Function.update_of_ne ha.symm]
  rw [o6ExactGaugeBField_def]
  exact skew5_eq_of_coord hd03 hd13 hd24 hzero mu nu

/-- The exact gauge 2-form `o6ExactGaugeBField` is closed (`hForm = 0`) on the regular open chart.
-/
theorem hForm_o6ExactGaugeBField {t : ℝ} {θ : Fin 5 → ℝ}
    (hs1 : Real.sin (θ 0) ≠ 0) (hc2 : Real.cos (θ 1) ≠ 0) (hc3 : Real.cos (θ 2) ≠ 0)
    (h1S : 1 - Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2 ≠ 0)
    (h1κS : 1 - Real.tanh t ^ 2 * (Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2) ≠ 0)
    (lam mu nu : Fin 5) :
    hForm (fun _ y ↦ o6ExactGaugeBField t y) t θ lam mu nu = 0 := by
  have hpi : ∀ a : Fin 5, ContinuousAt (fun y : Fin 5 → ℝ ↦ y a) θ := fun a ↦
    (continuous_apply a).continuousAt
  have hev : ∀ᶠ y in 𝓝 θ,
      Real.sin (y 0) ≠ 0 ∧ Real.cos (y 1) ≠ 0 ∧ Real.cos (y 2) ≠ 0 ∧
        1 - Real.sin (y 0) ^ 2 * Real.sin (y 1) ^ 2 ≠ 0 ∧
        1 - Real.tanh t ^ 2 * (Real.sin (y 0) ^ 2 * Real.sin (y 1) ^ 2) ≠ 0 := by
    refine (((Real.continuous_sin.continuousAt.comp (hpi 0)).eventually_ne hs1).and
      (((Real.continuous_cos.continuousAt.comp (hpi 1)).eventually_ne hc2).and
        (((Real.continuous_cos.continuousAt.comp (hpi 2)).eventually_ne hc3).and
          ((((continuousAt_const.sub (((Real.continuous_sin.continuousAt.comp (hpi 0)).pow 2).mul
            ((Real.continuous_sin.continuousAt.comp (hpi 1)).pow 2)))).eventually_ne h1S).and
            ((continuousAt_const.sub (continuousAt_const.mul
              (((Real.continuous_sin.continuousAt.comp (hpi 0)).pow 2).mul
                ((Real.continuous_sin.continuousAt.comp (hpi 1)).pow 2)))).eventually_ne
                  h1κS)))))
  have hB_ev : ∀ i j, (fun y ↦ o6ExactGaugeBField t y i j) =ᶠ[𝓝 θ]
      fun y ↦ coordDeriv i (fun z ↦ o6ExactGaugeOneForm t z j) y -
        coordDeriv j (fun z ↦ o6ExactGaugeOneForm t z i) y := fun i j ↦
    hev.mono fun y ⟨hs1', hc2', hc3', h1S', h1κS'⟩ ↦
      o6ExactGaugeBField_eq_extDeriv hs1' hc2' hc3' h1S' h1κS' i j
  have hcd_diff : ∀ i j : Fin 5, ∀ k : Fin 5,
      DifferentiableAt ℝ (fun y ↦ coordDeriv i (fun z ↦ o6ExactGaugeOneForm t z j) y) θ := by
    intro i j k
    have hcd2 := o6ExactGaugeOneForm_cd2 hs1 hc2 hc3 h1S h1κS j
    have hev_cd : ∀ᶠ y in 𝓝 θ,
        coordDeriv i (fun z ↦ o6ExactGaugeOneForm t z j) y =
          fderiv ℝ (fun z ↦ o6ExactGaugeOneForm t z j) y (Pi.single i 1) :=
      ((hcd2.eventually (by simp)).mono fun y hy ↦
        hy.differentiableAt (by norm_num)).mono fun y hy ↦ coordDeriv_eq_fderiv hy i
    have hdf : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ o6ExactGaugeOneForm t z j) y
        (Pi.single i 1)) θ :=
      ((hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    exact hdf.congr_of_eventuallyEq hev_cd
  have hcomm : ∀ a b c : Fin 5,
      coordDeriv a (fun y ↦ o6ExactGaugeBField t y b c) θ =
        coordDeriv a (coordDeriv b (fun z ↦ o6ExactGaugeOneForm t z c)) θ -
          coordDeriv a (coordDeriv c (fun z ↦ o6ExactGaugeOneForm t z b)) θ := by
    intro a b c
    rw [coordDeriv_congr_nhds a (hB_ev b c)]
    exact coordDeriv_sub a
      ((Function.update_eq_self a θ ▸ hcd_diff b c a).comp (θ a)
        (hasDerivAt_update θ a).differentiableAt)
      ((Function.update_eq_self a θ ▸ hcd_diff c b a).comp (θ a)
        (hasDerivAt_update θ a).differentiableAt)
  rw [hForm_apply, hcomm lam mu nu, hcomm mu nu lam, hcomm nu lam mu,
    coordDeriv_comm_of_contDiffAt (o6ExactGaugeOneForm_cd2 hs1 hc2 hc3 h1S h1κS nu) mu lam,
    coordDeriv_comm_of_contDiffAt (o6ExactGaugeOneForm_cd2 hs1 hc2 hc3 h1S h1κS lam) nu mu,
    coordDeriv_comm_of_contDiffAt (o6ExactGaugeOneForm_cd2 hs1 hc2 hc3 h1S h1κS mu) lam nu]
  ring

private lemma o6_pullback_formulas (J : Matrix (Fin 5) (Fin 5) ℂ)
    (j00 j01 j10 j11 j22 w1 phi w3 b1 b3 : ℂ)
    (hJ : J = !![j00, j01, 0, 0, 0;
                   j10, j11, 0, 0, 0;
                   0, 0, j22, 0, 0;
                   0, 0, 0, -2, 0;
                   0, 0, 0, 0, 2]) :
    Jᵀ * Matrix.diagonal ![w1, phi, w3, w1, w3] * J =
        !![j00 * w1 * j00 + j10 * phi * j10, j00 * w1 * j01 + j10 * phi * j11, 0, 0, 0;
           j01 * w1 * j00 + j11 * phi * j10, j01 * w1 * j01 + j11 * phi * j11, 0, 0, 0;
           0, 0, j22 * w3 * j22, 0, 0;
           0, 0, 0, 4 * w1, 0;
           0, 0, 0, 0, 4 * w3] ∧
      Jᵀ * !![0, 0, 0, b1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, b3; -b1, 0, 0, 0, 0; 0, 0, -b3, 0, 0] * J =
        !![0, 0, 0, -2 * j00 * b1, 0;
           0, 0, 0, -2 * j01 * b1, 0;
           0, 0, 0, 0, 2 * j22 * b3;
           2 * j00 * b1, 2 * j01 * b1, 0, 0, 0;
           0, 0, -(2 * j22 * b3), 0, 0] := by
  subst hJ
  refine ⟨?_, ?_⟩
  · ext mu nu; fin_cases mu <;> fin_cases nu <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> ring
  · ext mu nu; fin_cases mu <;> fin_cases nu <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> ring

private lemma o6_fiber_hyperbolic {κ s1 c1 s2 c2 F x0 : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hs1_p : 0 < s1) (hc1_p : 0 < c1)
    (hs2_p : 0 < s2) (hc2_p : 0 < c2) (hsc1 : s1 + c1 = 1) (hsc2 : s2 + c2 = 1)
    (hF_th : Real.tanh (F / 2) = κ * (1 - s1 * s2) / (1 - κ ^ 2 * (s1 * s2)))
    (T : ℝ) (hT2 : T ^ 2 = c1 / (s1 * c2) * ((1 - κ ^ 2 * (s1 * s2)) / (1 - κ ^ 2)))
    (hx0_T : x0 = 2 * Real.arsinh T) :
    let S := s1 * s2
    let w1 := Real.sinh F / (Real.cosh F + Real.cosh x0)
    Real.sinh F ≠ 0 ∧ Real.cosh F + Real.cosh x0 ≠ 0 ∧
      Real.cosh F + Real.cosh x0 = 2 * (1 - S) * (1 - κ ^ 2 * S) * (1 - κ ^ 2 * s1 ^ 2 * s2) /
        ((1 - κ ^ 2) * (1 - κ ^ 2 * S ^ 2) * s1 * c2) ∧
      1 + T ^ 2 = (1 - S) * (1 - κ ^ 2 * s1) / ((1 - κ ^ 2) * s1 * c2) ∧
      Real.sinh x0 = 2 * T * √(1 + T ^ 2) ∧
      w1 = κ * s1 * c2 / (1 - κ ^ 2 * s1 ^ 2 * s2) := by
  intro S w1
  have hS_pos : 0 < S := mul_pos hs1_p hs2_p
  have h1S_pos : 0 < 1 - S := by dsimp only [S]; nlinarith
  have h1κ_pos : 0 < 1 - κ ^ 2 := by nlinarith
  have h1κS_pos : 0 < 1 - κ ^ 2 * S := by dsimp only [S]; nlinarith
  have h1κS2_pos : 0 < 1 - κ ^ 2 * S ^ 2 := by dsimp only [S]; nlinarith
  set σ := κ * (1 - S) / (1 - κ ^ 2 * S)
  have hσ_pos : 0 < σ := div_pos (mul_pos hκ0 h1S_pos) h1κS_pos
  have hσ_lt : σ < 1 := by rw [div_lt_one h1κS_pos]; nlinarith
  obtain ⟨hshF, hchF⟩ := sinh_cosh_of_tanh_half hF_th (by nlinarith)
  have h1σ2 : 1 - σ ^ 2 = (1 - κ ^ 2) * (1 - κ ^ 2 * S ^ 2) / (1 - κ ^ 2 * S) ^ 2 := by
    dsimp only [σ]; field_simp [h1κS_pos.ne']; ring
  have h1pσ2 : 1 + σ ^ 2 = ((1 - κ ^ 2 * S) ^ 2 + κ ^ 2 * (1 - S) ^ 2) / (1 - κ ^ 2 * S) ^ 2 := by
    dsimp only [σ]; field_simp [h1κS_pos.ne']
  have h1pT2 : 1 + T ^ 2 = (1 - S) * (1 - κ ^ 2 * s1) / ((1 - κ ^ 2) * s1 * c2) := by
    rw [hT2]; field_simp [h1κ_pos.ne', hs1_p.ne', hc2_p.ne']
    rw [show c1 = 1 - s1 by linarith, show c2 = 1 - s2 by linarith, show S = s1 * s2 by rfl]; ring
  have hsh0 : Real.sinh x0 = 2 * T * √(1 + T ^ 2) := by rw [hx0_T]; exact sinh_two_mul_arsinh' T
  have hch0 : Real.cosh x0 = 1 + 2 * T ^ 2 := by rw [hx0_T]; exact cosh_two_mul_arsinh' T
  have hchF_x0 : Real.cosh F + Real.cosh x0 =
      2 * (1 - S) * (1 - κ ^ 2 * S) * (1 - κ ^ 2 * s1 ^ 2 * s2) /
        ((1 - κ ^ 2) * (1 - κ ^ 2 * S ^ 2) * s1 * c2) := by
    have hchF' : Real.cosh F = ((1 - κ ^ 2 * S) ^ 2 + κ ^ 2 * (1 - S) ^ 2) /
        ((1 - κ ^ 2) * (1 - κ ^ 2 * S ^ 2)) := by
      rw [hchF, h1pσ2, h1σ2]; field_simp [h1κS_pos.ne', h1κ_pos.ne', h1κS2_pos.ne']
    have hch0' : Real.cosh x0 =
        ((1 - κ ^ 2) * s1 * c2 + 2 * c1 * (1 - κ ^ 2 * S)) / ((1 - κ ^ 2) * s1 * c2) := by
      rw [hch0, hT2]; field_simp [h1κ_pos.ne', hs1_p.ne', hc2_p.ne']; dsimp only [S]; ring
    rw [hchF', hch0']; field_simp [h1κ_pos.ne', h1κS2_pos.ne', hs1_p.ne', hc2_p.ne']
    rw [show c1 = 1 - s1 by linarith, show c2 = 1 - s2 by linarith, show S = s1 * s2 by rfl]; ring
  have hshF_pos : 0 < Real.sinh F := by
    rw [hshF, show 1 - σ ^ 2 = (1 - σ) * (1 + σ) by ring]
    exact div_pos (mul_pos two_pos hσ_pos) (mul_pos (sub_pos.mpr hσ_lt) (add_pos one_pos hσ_pos))
  have hd2_pos : 0 < 1 - κ ^ 2 * s1 ^ 2 * s2 := by nlinarith
  have hden_pos : 0 < Real.cosh F + Real.cosh x0 := by
    rw [hchF_x0]
    exact div_pos (mul_pos (mul_pos (mul_pos two_pos h1S_pos) h1κS_pos) hd2_pos)
      (mul_pos (mul_pos (mul_pos h1κ_pos h1κS2_pos) hs1_p) hc2_p)
  have hw1_eq : w1 = κ * s1 * c2 / (1 - κ ^ 2 * s1 ^ 2 * s2) := by
    have hshF' : Real.sinh F = 2 * κ * (1 - S) * (1 - κ ^ 2 * S) /
        ((1 - κ ^ 2) * (1 - κ ^ 2 * S ^ 2)) := by
      rw [hshF, h1σ2]; dsimp only [σ]
      field_simp [h1κS_pos.ne', h1κ_pos.ne', h1κS2_pos.ne']
    dsimp only [w1]; rw [hshF', hchF_x0]
    field_simp [h1κ_pos.ne', h1κS2_pos.ne', hs1_p.ne', hc2_p.ne', h1S_pos.ne', h1κS_pos.ne',
      hd2_pos.ne']
  exact ⟨hshF_pos.ne', hden_pos.ne', hchF_x0, h1pT2, hsh0, hw1_eq⟩

private lemma o6_fiber_metric {κ s1 c1 s2 c2 sin1 cos1 sin2 cos2 R T w1 : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hs1_p : 0 < s1) (hc1_p : 0 < c1)
    (hs2_p : 0 < s2) (hc2_p : 0 < c2) (hs1_d : s1 = sin1 ^ 2) (hc1_d : c1 = cos1 ^ 2)
    (hs2_d : s2 = sin2 ^ 2) (hc2_d : c2 = cos2 ^ 2) (hsc1 : s1 + c1 = 1) (hsc2 : s2 + c2 = 1)
    (hR2 : R ^ 2 = (1 - κ ^ 2 * (s1 * s2)) / (1 - κ ^ 2))
    (h1pT2 : 1 + T ^ 2 = (1 - s1 * s2) * (1 - κ ^ 2 * s1) / ((1 - κ ^ 2) * s1 * c2))
    (hw1 : w1 = κ * s1 * c2 / (1 - κ ^ 2 * s1 ^ 2 * s2)) :
    let S := s1 * s2
    let j00 := 2 * (-(1 - κ ^ 2 * s1 ^ 2 * s2) / (s1 * cos2 * (1 - κ ^ 2) * R)) / √(1 + T ^ 2)
    let j01 := 2 * (cos1 * sin2 * (1 - κ ^ 2 * s1) / (sin1 * c2 * (1 - κ ^ 2) * R)) / √(1 + T ^ 2)
    (j00 * w1 * j00 + 4 * (κ * s2 * c1 / (1 - S) / (1 - κ ^ 2 * S)) = 4 * (κ / (1 - κ ^ 2 * s1)) ∧
      j00 * w1 * j01 + 4 * (κ * sin1 * cos1 * sin2 * cos2 / (1 - S) / (1 - κ ^ 2 * S)) = 0 ∧
      j01 * w1 * j01 + 4 * (κ * s1 * c2 / (1 - S) / (1 - κ ^ 2 * S)) =
        4 * (κ * s1 / (1 - κ ^ 2 * s1 ^ 2 * s2))) := by
  intro S j00 j01
  have hs1_1 : s1 < 1 := by linarith
  have hs2_1 : s2 < 1 := by linarith
  have hs1_sq : s1 ^ 2 < 1 := by nlinarith
  have hs12_lt : s1 ^ 2 * s2 < 1 := by nlinarith
  have hS_lt : s1 * s2 < 1 := by nlinarith
  have hκ2_1 : κ ^ 2 < 1 := by nlinarith
  have h1S : 1 - s1 * s2 ≠ 0 := by linarith
  have h1κ : 1 - κ ^ 2 ≠ 0 := by linarith
  have h1κS : 1 - κ ^ 2 * (s1 * s2) ≠ 0 := by nlinarith
  have h1κs1 : 1 - κ ^ 2 * s1 ≠ 0 := by nlinarith
  have hd2 : 1 - κ ^ 2 * s1 ^ 2 * s2 ≠ 0 := by nlinarith
  have hsin1 : sin1 ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero] at hs1_d; linarith
  have hcos2 : cos2 ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero] at hc2_d; linarith
  have hR_ne : R ≠ 0 := fun h ↦ by
    rw [h, zero_pow two_ne_zero] at hR2
    have hnum : (1 - κ ^ 2 * (s1 * s2)) / (1 - κ ^ 2) > 0 :=
      div_pos (by nlinarith) (by linarith)
    linarith
  have hsq_ne : √(1 + T ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hsq2 : √(1 + T ^ 2) ^ 2 = 1 + T ^ 2 := Real.sq_sqrt (add_nonneg zero_le_one (sq_nonneg T))
  have hj00_sq : j00 * w1 * j00 =
      4 * κ * c2 * (1 - κ ^ 2 * s1 ^ 2 * s2) / ((1 - κ ^ 2 * s1) * (1 - S) * (1 - κ ^ 2 * S)) := by
    have hdiv : j00 * w1 * j00 =
        4 * (1 - κ ^ 2 * s1 ^ 2 * s2) ^ 2 * w1 /
          (s1 ^ 2 * cos2 ^ 2 * (1 - κ ^ 2) ^ 2 * R ^ 2 * √(1 + T ^ 2) ^ 2) := by
      dsimp only [j00]; field_simp [hs1_p.ne', hcos2, h1κ, hR_ne, hsq_ne]; ring
    rw [hdiv, hw1, hsq2, h1pT2, hR2, ← hc2_d]; dsimp only [S]
    field_simp [hs1_p.ne', hc2_p.ne', h1κ, h1κS, h1S, h1κs1, hd2]
  have hj01_sq : j01 * w1 * j01 =
      4 * κ * c1 * S * (1 - κ ^ 2 * s1) /
        ((1 - S) * (1 - κ ^ 2 * S) * (1 - κ ^ 2 * s1 ^ 2 * s2)) := by
    have hdiv : j01 * w1 * j01 =
        4 * cos1 ^ 2 * sin2 ^ 2 * (1 - κ ^ 2 * s1) ^ 2 * w1 /
          (sin1 ^ 2 * c2 ^ 2 * (1 - κ ^ 2) ^ 2 * R ^ 2 * √(1 + T ^ 2) ^ 2) := by
      dsimp only [j01]; field_simp [hsin1, hc2_p.ne', h1κ, hR_ne, hsq_ne]; ring
    rw [hdiv, hw1, hsq2, h1pT2, hR2, ← hs1_d, ← hc1_d, ← hs2_d]; dsimp only [S]
    field_simp [hs1_p.ne', hc2_p.ne', h1κ, h1κS, h1S, h1κs1, hd2]
  have hj00_01 : j00 * w1 * j01 =
      -4 * κ * sin1 * cos1 * sin2 * cos2 / ((1 - S) * (1 - κ ^ 2 * S)) := by
    have hdiv : j00 * w1 * j01 =
        -4 * (1 - κ ^ 2 * s1 ^ 2 * s2) * cos1 * sin2 * (1 - κ ^ 2 * s1) * w1 /
          (s1 * cos2 * sin1 * c2 * (1 - κ ^ 2) ^ 2 * R ^ 2 * √(1 + T ^ 2) ^ 2) := by
      dsimp only [j00, j01]
      field_simp [hs1_p.ne', hcos2, h1κ, hR_ne, hsq_ne, hsin1, hc2_p.ne']; ring
    rw [hdiv, hw1, hsq2, h1pT2, hR2]; dsimp only [S]
    field_simp [hs1_p.ne', hsin1, hcos2, hc2_p.ne', h1κ, h1κS, h1S, h1κs1, hd2]
    rw [hs1_d, hc2_d]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hj00_sq]; dsimp only [S]
    simp only [div_div, ← mul_div_assoc]
    rw [div_add_div _ _ (mul_ne_zero (mul_ne_zero h1κs1 h1S) h1κS) (mul_ne_zero h1S h1κS),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h1κs1 h1S) h1κS)
        (mul_ne_zero h1S h1κS)) h1κs1]
    rw [show c1 = 1 - s1 by linarith, show c2 = 1 - s2 by linarith]; ring
  · rw [hj00_01]; dsimp only [S]; field_simp [h1S, h1κS]; ring
  · rw [hj01_sq]; dsimp only [S]
    simp only [div_div, ← mul_div_assoc]
    rw [div_add_div _ _ (mul_ne_zero (mul_ne_zero h1S h1κS) hd2) (mul_ne_zero h1S h1κS),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h1S h1κS) hd2)
        (mul_ne_zero h1S h1κS)) hd2]
    rw [show c1 = 1 - s1 by linarith, show c2 = 1 - s2 by linarith]; ring

private lemma o6_fiber_bfield {κ s1 c1 s2 c2 sin1 cos1 sin2 cos2 R T b1 : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hs1_p : 0 < s1) (hc1_p : 0 < c1)
    (hs2_p : 0 < s2) (hc2_p : 0 < c2) (hs1_d : s1 = sin1 ^ 2)
    (hc1_d : c1 = cos1 ^ 2) (hc2_d : c2 = cos2 ^ 2)
    (hsc1 : s1 + c1 = 1) (hsc2 : s2 + c2 = 1)
    (hR_pos : 0 < R) (hT_eq : T = cos1 / (sin1 * cos2) * R)
    (hb1 : b1 = 2 * T * √(1 + T ^ 2) /
      (2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2)) * (1 - κ ^ 2 * s1 ^ 2 * s2) /
        ((1 - κ ^ 2) * (1 - κ ^ 2 * (s1 * s2) ^ 2) * s1 * c2))) :
    let S := s1 * s2
    let j00 := 2 * (-(1 - κ ^ 2 * s1 ^ 2 * s2) / (s1 * cos2 * (1 - κ ^ 2) * R)) / √(1 + T ^ 2)
    let j01 := 2 * (cos1 * sin2 * (1 - κ ^ 2 * s1) / (sin1 * c2 * (1 - κ ^ 2) * R)) / √(1 + T ^ 2)
    (-2 * j00 * b1 = 4 * (cos1 / (sin1 * (1 - S) * (1 - κ ^ 2 * S)) * (1 - κ ^ 2 * S ^ 2)) ∧
      -2 * j01 * b1 = -(2 * (κ ^ 2 * (s1 ^ 2 * (2 * sin2 * cos2) / (1 - κ ^ 2 * s1 ^ 2 * s2)))) -
        4 * (sin2 / (cos2 * (1 - S) * (1 - κ ^ 2 * S)) *
          (1 - s1 - κ ^ 2 * s1 + 2 * κ ^ 2 * s1 * S - κ ^ 2 * S ^ 2))) := by
  intro S j00 j01
  have hs1_1 : s1 < 1 := by linarith
  have hs2_1 : s2 < 1 := by linarith
  have hs1_sq : s1 ^ 2 < 1 := by nlinarith
  have hs12_lt : s1 ^ 2 * s2 < 1 := by nlinarith
  have hS_lt : s1 * s2 < 1 := by nlinarith
  have hS_sq : (s1 * s2) ^ 2 < 1 := by nlinarith
  have hκ2_1 : κ ^ 2 < 1 := by nlinarith
  have h1S : 1 - s1 * s2 ≠ 0 := by linarith
  have h1κ : 1 - κ ^ 2 ≠ 0 := by linarith
  have h1κS : 1 - κ ^ 2 * (s1 * s2) ≠ 0 := by nlinarith
  have h1κS2 : 1 - κ ^ 2 * (s1 * s2) ^ 2 ≠ 0 := by nlinarith
  have hd2 : 1 - κ ^ 2 * s1 ^ 2 * s2 ≠ 0 := by nlinarith
  have hsin1 : sin1 ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero] at hs1_d; linarith
  have hcos2 : cos2 ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero] at hc2_d; linarith
  have hsq_ne : √(1 + T ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hb00 : -2 * j00 * b1 =
      4 * (cos1 / (sin1 * (1 - S) * (1 - κ ^ 2 * S)) * (1 - κ ^ 2 * S ^ 2)) := by
    dsimp only [j00, S]; rw [hb1]
    have hT_cancel :
        -2 * (2 * (-(1 - κ ^ 2 * s1 ^ 2 * s2) / (s1 * cos2 * (1 - κ ^ 2) * R)) / √(1 + T ^ 2)) *
          (2 * T * √(1 + T ^ 2) /
            (2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2)) * (1 - κ ^ 2 * s1 ^ 2 * s2) /
              ((1 - κ ^ 2) * (1 - κ ^ 2 * (s1 * s2) ^ 2) * s1 * c2))) =
        4 * (1 - κ ^ 2 * s1 ^ 2 * s2) * (2 * T) * (1 - κ ^ 2) * (1 - κ ^ 2 * (s1 * s2) ^ 2) *
          s1 * c2 /
          (s1 * cos2 * (1 - κ ^ 2) * R *
            (2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2)) * (1 - κ ^ 2 * s1 ^ 2 * s2))) := by
      field_simp [hs1_p.ne', hcos2, h1κ, hR_pos.ne', hsq_ne, h1S, h1κS, hd2, hc2_p.ne', h1κS2]
      ring
    rw [hT_cancel, hT_eq]
    field_simp [hs1_p.ne', hsin1, hcos2, h1κ, hR_pos.ne', h1S, h1κS, hd2, hc2_p.ne', h1κS2]
    rw [← hc2_d]; ring
  have hb01 : -2 * j01 * b1 =
      -(2 * (κ ^ 2 * (s1 ^ 2 * (2 * sin2 * cos2) / (1 - κ ^ 2 * s1 ^ 2 * s2)))) -
        4 * (sin2 / (cos2 * (1 - S) * (1 - κ ^ 2 * S)) *
          (1 - s1 - κ ^ 2 * s1 + 2 * κ ^ 2 * s1 * S - κ ^ 2 * S ^ 2)) := by
    dsimp only [j01, S]; rw [hb1]
    have hT_cancel :
        -2 * (2 * (cos1 * sin2 * (1 - κ ^ 2 * s1) / (sin1 * c2 * (1 - κ ^ 2) * R)) /
            √(1 + T ^ 2)) *
          (2 * T * √(1 + T ^ 2) /
            (2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2)) * (1 - κ ^ 2 * s1 ^ 2 * s2) /
              ((1 - κ ^ 2) * (1 - κ ^ 2 * (s1 * s2) ^ 2) * s1 * c2))) =
        -4 * cos1 * sin2 * (1 - κ ^ 2 * s1) * (2 * T) * (1 - κ ^ 2) *
          (1 - κ ^ 2 * (s1 * s2) ^ 2) * s1 * c2 /
          (sin1 * c2 * (1 - κ ^ 2) * R *
            (2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2)) * (1 - κ ^ 2 * s1 ^ 2 * s2))) := by
      field_simp [hsin1, hc2_p.ne', h1κ, hR_pos.ne', hsq_ne, h1S, h1κS, hd2, hs1_p.ne', h1κS2]
      ring
    have hD12 : cos2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hcos2 h1S) h1κS
    have hD : cos2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2)) * (1 - κ ^ 2 * s1 ^ 2 * s2) ≠ 0 :=
      mul_ne_zero hD12 hd2
    have hLHS :
        -4 * cos1 * sin2 * (1 - κ ^ 2 * s1) * (2 * T) * (1 - κ ^ 2) *
            (1 - κ ^ 2 * (s1 * s2) ^ 2) * s1 * c2 /
            (sin1 * c2 * (1 - κ ^ 2) * R *
              (2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2)) * (1 - κ ^ 2 * s1 ^ 2 * s2))) =
          -4 * c1 * sin2 * (1 - κ ^ 2 * s1) * (1 - κ ^ 2 * (s1 * s2) ^ 2) /
            (cos2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2)) * (1 - κ ^ 2 * s1 ^ 2 * s2)) := by
      rw [hT_eq]
      field_simp [hsin1, hcos2, hc2_p.ne', h1κ, hR_pos.ne', h1S, h1κS, hd2, hs1_p.ne']
      rw [← hs1_d, ← hc1_d]; ring
    rw [hT_cancel, hLHS]
    apply mul_right_cancel₀ hD
    have hr1 : 2 * (κ ^ 2 * (s1 ^ 2 * (2 * sin2 * cos2) / (1 - κ ^ 2 * s1 ^ 2 * s2))) *
          (cos2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2)) * (1 - κ ^ 2 * s1 ^ 2 * s2)) =
        4 * κ ^ 2 * s1 ^ 2 * sin2 * c2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2)) := by
      have hd_eq : cos2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2)) * (1 - κ ^ 2 * s1 ^ 2 * s2) =
          (1 - κ ^ 2 * s1 ^ 2 * s2) * (cos2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2))) := by ring
      rw [hd_eq, show 2 * (κ ^ 2 * (s1 ^ 2 * (2 * sin2 * cos2) / (1 - κ ^ 2 * s1 ^ 2 * s2))) =
          (4 * κ ^ 2 * s1 ^ 2 * sin2 * cos2) / (1 - κ ^ 2 * s1 ^ 2 * s2) by ring,
        ← mul_assoc, div_mul_cancel₀ _ hd2, hc2_d]; ring
    have hr2 : 4 * (sin2 / (cos2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2))) *
            (1 - s1 - κ ^ 2 * s1 + 2 * κ ^ 2 * s1 * (s1 * s2) - κ ^ 2 * (s1 * s2) ^ 2)) *
          (cos2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2)) * (1 - κ ^ 2 * s1 ^ 2 * s2)) =
        4 * sin2 * (1 - s1 - κ ^ 2 * s1 + 2 * κ ^ 2 * s1 * (s1 * s2) - κ ^ 2 * (s1 * s2) ^ 2) *
          (1 - κ ^ 2 * s1 ^ 2 * s2) := by
      rw [show 4 * (sin2 / (cos2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2))) *
            (1 - s1 - κ ^ 2 * s1 + 2 * κ ^ 2 * s1 * (s1 * s2) - κ ^ 2 * (s1 * s2) ^ 2)) =
          4 * sin2 * (1 - s1 - κ ^ 2 * s1 + 2 * κ ^ 2 * s1 * (s1 * s2) - κ ^ 2 * (s1 * s2) ^ 2) /
            (cos2 * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2))) by ring,
        ← mul_assoc, div_mul_cancel₀ _ hD12]
    rw [div_mul_cancel₀ _ hD, sub_mul]; simp only [neg_mul]
    rw [hr1, hr2, show c1 = 1 - s1 by linarith, show c2 = 1 - s2 by linarith]; ring
  exact ⟨hb00, hb01⟩

private lemma o6_theta01_fiber_identities {κ s1 c1 s2 c2 sin1 cos1 sin2 cos2 F x0 : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hs1_p : 0 < s1) (hc1_p : 0 < c1)
    (hs2_p : 0 < s2) (hc2_p : 0 < c2) (hs1_d : s1 = sin1 ^ 2) (hc1_d : c1 = cos1 ^ 2)
    (hs2_d : s2 = sin2 ^ 2) (hc2_d : c2 = cos2 ^ 2) (hsc1 : s1 + c1 = 1) (hsc2 : s2 + c2 = 1)
    (hF_th : Real.tanh (F / 2) = κ * (1 - s1 * s2) / (1 - κ ^ 2 * (s1 * s2)))
    (hx0 : x0 = 2 * Real.arsinh (cos1 / (sin1 * cos2) *
      √((1 - κ ^ 2 * (s1 * s2)) / (1 - κ ^ 2)))) :
    let S := s1 * s2
    let R := √((1 - κ ^ 2 * S) / (1 - κ ^ 2))
    let T := cos1 / (sin1 * cos2) * R
    let j00 := 2 * (-(1 - κ ^ 2 * s1 ^ 2 * s2) / (s1 * cos2 * (1 - κ ^ 2) * R)) / √(1 + T ^ 2)
    let j01 := 2 * (cos1 * sin2 * (1 - κ ^ 2 * s1) / (sin1 * c2 * (1 - κ ^ 2) * R)) / √(1 + T ^ 2)
    let w1 := Real.sinh F / (Real.cosh F + Real.cosh x0)
    let b1 := Real.sinh x0 / (Real.cosh F + Real.cosh x0)
    (Real.sinh F ≠ 0 ∧ Real.cosh F + Real.cosh x0 ≠ 0 ∧
      w1 = κ * s1 * c2 / (1 - κ ^ 2 * s1 ^ 2 * s2) ∧
      j00 * w1 * j00 + 4 * (κ * s2 * c1 / (1 - S) / (1 - κ ^ 2 * S)) = 4 * (κ / (1 - κ ^ 2 * s1)) ∧
      j00 * w1 * j01 + 4 * (κ * sin1 * cos1 * sin2 * cos2 / (1 - S) / (1 - κ ^ 2 * S)) = 0 ∧
      j01 * w1 * j01 + 4 * (κ * s1 * c2 / (1 - S) / (1 - κ ^ 2 * S)) =
        4 * (κ * s1 / (1 - κ ^ 2 * s1 ^ 2 * s2)) ∧
      -2 * j00 * b1 = 4 * (cos1 / (sin1 * (1 - S) * (1 - κ ^ 2 * S)) * (1 - κ ^ 2 * S ^ 2)) ∧
      -2 * j01 * b1 = -(2 * (κ ^ 2 * (s1 ^ 2 * (2 * sin2 * cos2) / (1 - κ ^ 2 * s1 ^ 2 * s2)))) -
        4 * (sin2 / (cos2 * (1 - S) * (1 - κ ^ 2 * S)) *
          (1 - s1 - κ ^ 2 * s1 + 2 * κ ^ 2 * s1 * S - κ ^ 2 * S ^ 2))) := by
  intro S R T j00 j01 w1 b1
  have hs1_1 : s1 < 1 := by linarith
  have hs2_1 : s2 < 1 := by linarith
  have hS_lt : s1 * s2 < 1 := by nlinarith
  have hκ2_1 : κ ^ 2 < 1 := by nlinarith
  have h1κ_pos : 0 < 1 - κ ^ 2 := by linarith
  have h1κS_pos : 0 < 1 - κ ^ 2 * S := by dsimp only [S]; nlinarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos h1κS_pos h1κ_pos)
  have hR2 : R ^ 2 = (1 - κ ^ 2 * S) / (1 - κ ^ 2) := Real.sq_sqrt (div_pos h1κS_pos h1κ_pos).le
  have hT2 : T ^ 2 = c1 / (s1 * c2) * ((1 - κ ^ 2 * S) / (1 - κ ^ 2)) := by
    dsimp only [T]; rw [mul_pow, div_pow, mul_pow, ← hs1_d, ← hc1_d, ← hc2_d, hR2]
  obtain ⟨hshF_ne, hden_ne, hchF_x0, h1pT2, hsh0, hw1_eq⟩ :=
    o6_fiber_hyperbolic hκ0 hκ1 hs1_p hc1_p hs2_p hc2_p hsc1 hsc2 hF_th T hT2 hx0
  obtain ⟨hg00, hg01, hg11⟩ :=
    o6_fiber_metric hκ0 hκ1 hs1_p hc1_p hs2_p hc2_p hs1_d hc1_d hs2_d hc2_d hsc1 hsc2 hR2
      h1pT2 hw1_eq
  have hb1_eq : b1 = 2 * T * √(1 + T ^ 2) /
      (2 * (1 - S) * (1 - κ ^ 2 * S) * (1 - κ ^ 2 * s1 ^ 2 * s2) /
        ((1 - κ ^ 2) * (1 - κ ^ 2 * S ^ 2) * s1 * c2)) := by
    dsimp only [b1]; rw [hsh0, hchF_x0]
  obtain ⟨hb00, hb01⟩ :=
    o6_fiber_bfield hκ0 hκ1 hs1_p hc1_p hs2_p hc2_p hs1_d hc1_d hc2_d hsc1 hsc2 hR_pos rfl hb1_eq
  exact ⟨hshF_ne, hden_ne, hw1_eq, hg00, hg01, hg11, hb00, hb01⟩

private lemma mat5_jac_o6 (M : Matrix (Fin 5) (Fin 5) ℂ) (j00 j01 j10 j11 j22 : ℂ)
    (h00 : M 0 0 = j00) (h01 : M 0 1 = j01) (h10 : M 1 0 = j10) (h11 : M 1 1 = j11)
    (h22 : M 2 2 = j22) (h33 : M 3 3 = -2) (h44 : M 4 4 = 2)
    (h0 : ∀ a b : Fin 5, ¬((a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) ∨ (a = 4 ∧ b = 4)) → M a b = 0) :
    M = !![j00, j01, 0, 0, 0;
           j10, j11, 0, 0, 0;
           0, 0, j22, 0, 0;
           0, 0, 0, -2, 0;
           0, 0, 0, 0, 2] := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    first
      | exact h00 | exact h01 | exact h10 | exact h11 | exact h22 | exact h33 | exact h44
      | exact h0 _ _ (by decide)

private lemma mat5_metric_o6_eq {a00 a01 a10 a11 a22 a33 a44 b0 b1 b2 b3 b4 : ℂ}
    (h00 : a00 = 4 * b0) (h01 : a01 = 0) (h10 : a10 = 0) (h11 : a11 = 4 * b1)
    (h22 : a22 = 4 * b2) (h33 : a33 = 4 * b3) (h44 : a44 = 4 * b4) :
    !![a00, a01, 0, 0, 0; a10, a11, 0, 0, 0; 0, 0, a22, 0, 0;
       0, 0, 0, a33, 0; 0, 0, 0, 0, a44] =
      (4 : ℂ) • Matrix.diagonal ![b0, b1, b2, b3, b4] := by
  subst h00 h01 h10 h11 h22 h33 h44
  ext mu nu; fin_cases mu <;> fin_cases nu <;> simp

private lemma mat5_bfield_o6_eq {a03 a13 a24 a30 a31 a42 b2 b3 g03 g13 g24 : ℂ}
    (ha30 : a30 = -a03) (ha31 : a31 = -a13) (ha42 : a42 = -a24)
    (h03 : a03 = g03) (h13 : a13 = 4 * b2 + g13) (h24 : a24 = 4 * b3 + g24) :
    !![0, 0, 0, a03, 0; 0, 0, 0, a13, 0; 0, 0, 0, 0, a24;
       a30, a31, 0, 0, 0; 0, 0, a42, 0, 0] =
      (4 : ℂ) • !![0, 0, 0, 0, 0; 0, 0, 0, b2, 0; 0, 0, 0, 0, b3;
          0, -b2, 0, 0, 0; 0, 0, -b3, 0, 0] +
        !![0, 0, 0, g03, 0; 0, 0, 0, g13, 0; 0, 0, 0, 0, g24;
          -g03, -g13, 0, 0, 0; 0, 0, -g24, 0, 0] := by
  subst ha30 ha31 ha42 h03 h13 h24
  ext mu nu; fin_cases mu <;> fin_cases nu <;> simp <;> ring

/-- **Exact $\mathrm{O}(6)$ coordinate pullback** (`o6Dual_coord_pullback`, eqs. (3.39)–(3.40)):
on the regular open chart `t < 0`, `sin θ₁ ≠ 0`, `cos θ₁ ≠ 0`, `sin θ₂ ≠ 0`, `cos θ₂ ≠ 0`,
`cos θ₃ ≠ 0`, pulling back `o6DualTDualMetric t` and `o6DualTDualBField t` along
`o6DualCoordMap t` yields `4 • dualS5Metric (-tanh t) θ` and
`4 • dualS5BField (-tanh t) θ + o6ExactGaugeBField t θ`. -/
theorem o6Dual_coord_pullback {t : ℝ} (ht : t < 0) {θ : Fin 5 → ℝ}
    (hs1 : Real.sin (θ 0) ≠ 0) (hc1 : Real.cos (θ 0) ≠ 0)
    (hs2 : Real.sin (θ 1) ≠ 0) (hc2 : Real.cos (θ 1) ≠ 0) (hc3 : Real.cos (θ 2) ≠ 0) :
    let J : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.of fun a b ↦ Complex.ofReal (coordDeriv b (fun y ↦ o6DualCoordMap t y a) θ)
    let x := o6DualCoordMap t θ
    (Real.sinh (o6DualF t (x 1)) ≠ 0 ∧ Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0) ≠ 0 ∧
      Real.sinh (o6DualFBar t (x 1)) ≠ 0 ∧ Real.cosh (o6DualFBar t (x 1)) + Real.cosh (x 2) ≠ 0 ∧
      Jᵀ * o6DualTDualMetric t x * J = dualS5MetricScaled (-Real.tanh t) θ ∧
      Jᵀ * o6DualTDualBField t x * J =
        dualS5BFieldScaled (-Real.tanh t) θ + o6ExactGaugeBField t θ) := by
  intro J x
  set κ := -Real.tanh t
  set s1 := Real.sin (θ 0) ^ 2
  set c1 := Real.cos (θ 0) ^ 2
  set s2 := Real.sin (θ 1) ^ 2
  set c2 := Real.cos (θ 1) ^ 2
  set S := s1 * s2
  have hs1_p : 0 < s1 := sq_pos_of_ne_zero hs1
  have hc1_p : 0 < c1 := sq_pos_of_ne_zero hc1
  have hs2_p : 0 < s2 := sq_pos_of_ne_zero hs2
  have hc2_p : 0 < c2 := sq_pos_of_ne_zero hc2
  have hsc1 : s1 + c1 = 1 := Real.sin_sq_add_cos_sq (θ 0)
  have hsc2 : s2 + c2 = 1 := Real.sin_sq_add_cos_sq (θ 1)
  have hS_pos : 0 < S := mul_pos hs1_p hs2_p
  have hS_lt : S < 1 := by
    dsimp only [S]
    nlinarith [hs1_p, hc1_p, hs2_p, hc2_p, hsc1, hsc2]
  have h1S_pos : 0 < 1 - S := sub_pos.mpr hS_lt
  have hκ_pos : 0 < κ := by dsimp only [κ]; rw [neg_pos, Real.tanh_neg_iff]; exact ht
  have hκ_lt : κ < 1 := by dsimp only [κ]; linarith [Real.neg_one_lt_tanh t]
  obtain ⟨hF_eval, g', hg', hg'_sq⟩ := ellipticInvCoordAux_eval_and_deriv ht hS_pos hS_lt
  have hx1_eq : x 1 = -ellipticInvCoordAux t S := by
    simp [x, o6DualCoordMap_apply, ellipticInvCoordAux_apply, o6DualM_apply, S, s1, s2]
  have hFb_val : o6DualFBar t (x 1) = 2 * Real.artanh (κ * S) := by
    rw [o6DualFBar_eq, o6DualZ_apply, hx1_eq, mul_neg, neg_div, imaginaryJacobiAm_neg,
      o6DualM_apply]
    linarith [hF_eval]
  have hκS_pos : 0 < κ * S := mul_pos hκ_pos hS_pos
  have hκS_lt : κ * S < 1 := by nlinarith [hκ_pos, hκ_lt, hS_pos, hS_lt]
  have hFb_th : Real.tanh (o6DualFBar t (x 1) / 2) = κ * S := by
    rw [hFb_val, show 2 * Real.artanh (κ * S) / 2 = Real.artanh (κ * S) by ring]
    exact Real.tanh_artanh ⟨by linarith, hκS_lt⟩
  obtain ⟨hshFb_ne, hden3_ne, hw3_eq, hfib3_g, hfib3_b⟩ :=
    tanFiber_identities hFb_th hκS_pos hκS_lt hc3
  have hx2 : x 2 = 2 * Real.arsinh (Real.tan (θ 2)) := by simp [x, o6DualCoordMap_apply]
  rw [← hx2] at hden3_ne hw3_eq hfib3_g hfib3_b
  have hF_val : o6DualF t (x 1) = 2 * Real.artanh κ - 2 * Real.artanh (κ * S) := by
    have h2t : -2 * t = 2 * Real.artanh κ := by
      have h_art : Real.artanh κ = -t := by
        dsimp only [κ]; rw [Real.artanh_neg_eq_neg_artanh, Real.artanh_tanh]
      linarith
    rw [o6DualF_apply, o6DualZ_apply, hx1_eq, mul_neg, neg_div, imaginaryJacobiAm_neg,
      o6DualM_apply]
    linarith [hF_eval, h2t]
  have hF_th : Real.tanh (o6DualF t (x 1) / 2) = κ * (1 - S) / (1 - κ ^ 2 * S) := by
    have h1κS : 1 - κ ^ 2 * S ≠ 0 := by
      rw [show 1 - κ ^ 2 * S = (1 - κ * S) + κ * S * (1 - κ) by ring]
      positivity
    have hch1 : Real.cosh (Real.artanh κ) ≠ 0 := (Real.cosh_pos _).ne'
    have hch2 : Real.cosh (Real.artanh (κ * S)) ≠ 0 := (Real.cosh_pos _).ne'
    rw [hF_val, show (2 * Real.artanh κ - 2 * Real.artanh (κ * S)) / 2 =
        Real.artanh κ - Real.artanh (κ * S) by ring, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub,
      Real.cosh_sub]
    have hth1 : Real.sinh (Real.artanh κ) = κ * Real.cosh (Real.artanh κ) := by
      have ht1 := Real.tanh_artanh ⟨by linarith, hκ_lt⟩
      rw [Real.tanh_eq_sinh_div_cosh] at ht1; field_simp [hch1] at ht1; linarith
    have hth2 : Real.sinh (Real.artanh (κ * S)) = κ * S * Real.cosh (Real.artanh (κ * S)) := by
      have ht2 := Real.tanh_artanh ⟨by linarith, hκS_lt⟩
      rw [Real.tanh_eq_sinh_div_cosh] at ht2; field_simp [hch2] at ht2; linarith
    rw [hth1, hth2]; field_simp [hch1, hch2, h1κS]
  set R := √((1 - κ ^ 2 * S) / (1 - κ ^ 2))
  set T := Real.cos (θ 0) / (Real.sin (θ 0) * Real.cos (θ 1)) * R
  have hκ2 : Real.tanh t ^ 2 = κ ^ 2 := by dsimp only [κ]; ring
  have hx0_eq :
      x 0 = 2 * Real.arsinh (Real.cos (θ 0) / (Real.sin (θ 0) * Real.cos (θ 1)) * R) := by
    simp [x, o6DualCoordMap_apply, R, S, s1, s2, hκ2]
  obtain ⟨hshF_ne, hden1_ne, hw1_eq, hg00_eq, hg01_eq, hg11_eq, hb03_eq, hb13_eq⟩ :=
    o6_theta01_fiber_identities hκ_pos hκ_lt hs1_p hc1_p hs2_p hc2_p rfl rfl rfl rfl hsc1 hsc2
      hF_th hx0_eq
  set j00 : ℝ := 2 * (-(1 - κ ^ 2 * s1 ^ 2 * s2) /
    (s1 * Real.cos (θ 1) * (1 - κ ^ 2) * R)) / √(1 + T ^ 2)
  set j01 : ℝ := 2 * (Real.cos (θ 0) * Real.sin (θ 1) * (1 - κ ^ 2 * s1) /
    (Real.sin (θ 0) * c2 * (1 - κ ^ 2) * R)) / √(1 + T ^ 2)
  set j10 : ℝ := -g' * (2 * Real.sin (θ 0) * Real.cos (θ 0) * s2)
  set j11 : ℝ := -g' * (s1 * (2 * Real.sin (θ 1) * Real.cos (θ 1)))
  set j22 : ℝ := 2 / (√(1 + Real.tan (θ 2) ^ 2) * Real.cos (θ 2) ^ 2)
  have h1κ_pos : 0 < 1 - κ ^ 2 := by
    rw [show 1 - κ ^ 2 = (1 - κ) * (1 + κ) by ring]
    exact mul_pos (sub_pos.mpr hκ_lt) (add_pos one_pos hκ_pos)
  have h1κS_pos : 0 < 1 - κ ^ 2 * S := by
    have hlt1 : κ ^ 2 < 1 := by rw [← sub_pos]; exact h1κ_pos
    have hlt2 : κ ^ 2 * S < 1 := (mul_le_of_le_one_right (sq_nonneg κ) hS_lt.le).trans_lt hlt1
    exact sub_pos.mpr hlt2
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos h1κS_pos h1κ_pos)
  have hR2 : R ^ 2 = (1 - κ ^ 2 * S) / (1 - κ ^ 2) := Real.sq_sqrt (div_pos h1κS_pos h1κ_pos).le
  have hJ00 : coordDeriv 0 (fun y ↦ o6DualCoordMap t y 0) θ = j00 := by
    rw [coordDeriv_apply]
    let f : ℝ → ℝ := fun q ↦ Real.cos q / (Real.sin q * Real.cos (θ 1)) *
      √((1 - κ ^ 2 * (Real.sin q ^ 2 * s2)) / (1 - κ ^ 2))
    have hfun : (fun q ↦ o6DualCoordMap t (Function.update θ 0 q) 0) =
        fun q ↦ 2 * Real.arsinh (f q) := by
      ext q; simp [o6DualCoordMap_apply, f, s2, hκ2]
    have hq_d : HasDerivAt (fun q ↦ (1 - κ ^ 2 * (Real.sin q ^ 2 * s2)) / (1 - κ ^ 2))
        (-(κ ^ 2 * (2 * Real.sin (θ 0) * Real.cos (θ 0) * s2)) / (1 - κ ^ 2)) (θ 0) :=
      ((((hasDerivAt_sin_sq' (θ 0)).mul_const s2).const_mul (κ ^ 2)).const_sub 1).div_const _
    have hR_d : HasDerivAt (fun q ↦ √((1 - κ ^ 2 * (Real.sin q ^ 2 * s2)) / (1 - κ ^ 2)))
        ((-(κ ^ 2 * (2 * Real.sin (θ 0) * Real.cos (θ 0) * s2)) / (1 - κ ^ 2)) / (2 * R)) (θ 0) :=
      hq_d.sqrt (div_pos h1κS_pos h1κ_pos).ne'
    have hquo_d : HasDerivAt (fun q ↦ Real.cos q / (Real.sin q * Real.cos (θ 1)))
        ((-(Real.sin (θ 0) * (Real.sin (θ 0) * Real.cos (θ 1))) -
          Real.cos (θ 0) * (Real.cos (θ 0) * Real.cos (θ 1))) /
          (Real.sin (θ 0) * Real.cos (θ 1)) ^ 2) (θ 0) :=
      ((Real.hasDerivAt_cos (θ 0)).fun_div ((Real.hasDerivAt_sin (θ 0)).mul_const _)
        (mul_ne_zero hs1 hc2)).congr_deriv (by ring)
    have hf_d := hquo_d.fun_mul hR_d
    rw [hfun, (hasDerivAt_two_mul_arsinh_comp' hf_d).deriv]
    have hT : Real.cos (θ 0) / (Real.sin (θ 0) * Real.cos (θ 1)) *
        √((1 - κ ^ 2 * (Real.sin (θ 0) ^ 2 * s2)) / (1 - κ ^ 2)) = T := rfl
    rw [hT]
    have hnum : (-(Real.sin (θ 0) * (Real.sin (θ 0) * Real.cos (θ 1))) -
          Real.cos (θ 0) * (Real.cos (θ 0) * Real.cos (θ 1))) /
          (Real.sin (θ 0) * Real.cos (θ 1)) ^ 2 * R +
        Real.cos (θ 0) / (Real.sin (θ 0) * Real.cos (θ 1)) *
          ((-(κ ^ 2 * (2 * Real.sin (θ 0) * Real.cos (θ 0) * s2)) / (1 - κ ^ 2)) / (2 * R)) =
        -(1 - κ ^ 2 * s1 ^ 2 * s2) / (s1 * Real.cos (θ 1) * (1 - κ ^ 2) * R) := by
      field_simp [hs1, hc2, h1κ_pos.ne', hR_pos.ne']
      rw [hR2]; field_simp [h1κ_pos.ne']; dsimp only [S, s1, s2]
      rw [show Real.cos (θ 0) ^ 2 = 1 - Real.sin (θ 0) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq (θ 0)]]
      ring
    rw [hnum]
  have hJ01 : coordDeriv 1 (fun y ↦ o6DualCoordMap t y 0) θ = j01 := by
    rw [coordDeriv_apply]
    let f : ℝ → ℝ := fun q ↦ Real.cos (θ 0) / (Real.sin (θ 0) * Real.cos q) *
      √((1 - κ ^ 2 * (s1 * Real.sin q ^ 2)) / (1 - κ ^ 2))
    have hfun : (fun q ↦ o6DualCoordMap t (Function.update θ 1 q) 0) =
        fun q ↦ 2 * Real.arsinh (f q) := by
      ext q; simp [o6DualCoordMap_apply, f, s1, hκ2]
    have hq_d : HasDerivAt (fun q ↦ (1 - κ ^ 2 * (s1 * Real.sin q ^ 2)) / (1 - κ ^ 2))
        (-(κ ^ 2 * (s1 * (2 * Real.sin (θ 1) * Real.cos (θ 1)))) / (1 - κ ^ 2)) (θ 1) :=
      ((((hasDerivAt_sin_sq' (θ 1)).const_mul s1).const_mul (κ ^ 2)).const_sub 1).div_const _
    have hR_d : HasDerivAt (fun q ↦ √((1 - κ ^ 2 * (s1 * Real.sin q ^ 2)) / (1 - κ ^ 2)))
        ((-(κ ^ 2 * (s1 * (2 * Real.sin (θ 1) * Real.cos (θ 1)))) / (1 - κ ^ 2)) / (2 * R)) (θ 1) :=
      hq_d.sqrt (div_pos h1κS_pos h1κ_pos).ne'
    have hquo_d : HasDerivAt (fun q ↦ Real.cos (θ 0) / (Real.sin (θ 0) * Real.cos q))
        ((0 - Real.cos (θ 0) * (Real.sin (θ 0) * (-Real.sin (θ 1)))) /
          (Real.sin (θ 0) * Real.cos (θ 1)) ^ 2) (θ 1) :=
      ((hasDerivAt_const (θ 1) (Real.cos (θ 0))).fun_div
        ((Real.hasDerivAt_cos (θ 1)).const_mul (Real.sin (θ 0)))
        (mul_ne_zero hs1 hc2)).congr_deriv (by ring)
    have hf_d := hquo_d.fun_mul hR_d
    rw [hfun, (hasDerivAt_two_mul_arsinh_comp' hf_d).deriv]
    have hT : Real.cos (θ 0) / (Real.sin (θ 0) * Real.cos (θ 1)) *
        √((1 - κ ^ 2 * (s1 * Real.sin (θ 1) ^ 2)) / (1 - κ ^ 2)) = T := rfl
    rw [hT]
    have hnum : (0 - Real.cos (θ 0) * (Real.sin (θ 0) * -Real.sin (θ 1))) /
          (Real.sin (θ 0) * Real.cos (θ 1)) ^ 2 * R +
        Real.cos (θ 0) / (Real.sin (θ 0) * Real.cos (θ 1)) *
          ((-(κ ^ 2 * (s1 * (2 * Real.sin (θ 1) * Real.cos (θ 1)))) / (1 - κ ^ 2)) / (2 * R)) =
        Real.cos (θ 0) * Real.sin (θ 1) * (1 - κ ^ 2 * s1) /
          (Real.sin (θ 0) * c2 * (1 - κ ^ 2) * R) := by
      field_simp [hs1, hc2, h1κ_pos.ne', hR_pos.ne']
      rw [hR2]; field_simp [h1κ_pos.ne']; dsimp only [S, s1, c2]
      rw [show Real.cos (θ 1) ^ 2 = 1 - Real.sin (θ 1) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq (θ 1)]]
      ring
    rw [hnum]
  have hJ10 : coordDeriv 0 (fun y ↦ o6DualCoordMap t y 1) θ = j10 := by
    rw [coordDeriv_apply]
    have hfun : (fun q ↦ o6DualCoordMap t (Function.update θ 0 q) 1) =
        (-ellipticInvCoordAux t ∘ fun q ↦ Real.sin q ^ 2 * s2) := by
      ext q; simp [o6DualCoordMap_apply, ellipticInvCoordAux_apply, o6DualM_apply, s2]
    rw [hfun]
    exact (((hg'.comp (θ 0) ((hasDerivAt_sin_sq' (θ 0)).mul_const s2)).neg).congr_deriv
      (by dsimp only [j10]; ring)).deriv
  have hJ11 : coordDeriv 1 (fun y ↦ o6DualCoordMap t y 1) θ = j11 := by
    rw [coordDeriv_apply]
    have hfun : (fun q ↦ o6DualCoordMap t (Function.update θ 1 q) 1) =
        (-ellipticInvCoordAux t ∘ fun q ↦ s1 * Real.sin q ^ 2) := by
      ext q; simp [o6DualCoordMap_apply, ellipticInvCoordAux_apply, o6DualM_apply, s1]
    rw [hfun]
    exact (((hg'.comp (θ 1) ((hasDerivAt_sin_sq' (θ 1)).const_mul s1)).neg).congr_deriv
      (by dsimp only [j11]; ring)).deriv
  have hJ22 : coordDeriv 2 (fun y ↦ o6DualCoordMap t y 2) θ = j22 := by
    rw [coordDeriv_apply]
    have hfun : (fun q ↦ o6DualCoordMap t (Function.update θ 2 q) 2) =
        fun q ↦ 2 * Real.arsinh (Real.tan q) := by ext q; simp [o6DualCoordMap_apply]
    rw [hfun, (hasDerivAt_two_mul_arsinh_comp' (hasDerivAt_tan_of_ne_zero' hc3)).deriv]
    dsimp only [j22]; ring
  have hJ33 : coordDeriv 3 (fun y ↦ o6DualCoordMap t y 3) θ = -2 := by
    rw [coordDeriv_apply]
    have hfun : (fun q ↦ o6DualCoordMap t (Function.update θ 3 q) 3) = fun q ↦ -2 * q := by
      ext q; simp [o6DualCoordMap_apply]
    rw [hfun]; exact (by simpa using (hasDerivAt_id (θ 3)).const_mul (-2 : ℝ) :
      HasDerivAt (fun q ↦ -2 * q) (-2) (θ 3)).deriv
  have hJ44 : coordDeriv 4 (fun y ↦ o6DualCoordMap t y 4) θ = 2 := by
    rw [coordDeriv_apply]
    have hfun : (fun q ↦ o6DualCoordMap t (Function.update θ 4 q) 4) = fun q ↦ 2 * q := by
      ext q; simp [o6DualCoordMap_apply]
    rw [hfun]; exact (by simpa using (hasDerivAt_id (θ 4)).const_mul (2 : ℝ) :
      HasDerivAt (fun q ↦ 2 * q) 2 (θ 4)).deriv
  have hJ_eq : J = !![(j00 : ℂ), (j01 : ℂ), 0, 0, 0;
                      (j10 : ℂ), (j11 : ℂ), 0, 0, 0;
                      0, 0, (j22 : ℂ), 0, 0;
                      0, 0, 0, -2, 0;
                      0, 0, 0, 0, 2] := by
    refine mat5_jac_o6 J (j00 : ℂ) (j01 : ℂ) (j10 : ℂ) (j11 : ℂ) (j22 : ℂ)
      (by dsimp only [J, Matrix.of_apply]; exact_mod_cast hJ00)
      (by dsimp only [J, Matrix.of_apply]; exact_mod_cast hJ01)
      (by dsimp only [J, Matrix.of_apply]; exact_mod_cast hJ10)
      (by dsimp only [J, Matrix.of_apply]; exact_mod_cast hJ11)
      (by dsimp only [J, Matrix.of_apply]; exact_mod_cast hJ22)
      (by dsimp only [J, Matrix.of_apply]; exact_mod_cast hJ33)
      (by dsimp only [J, Matrix.of_apply]; exact_mod_cast hJ44) fun a b hab ↦ ?_
    dsimp only [J, Matrix.of_apply]
    rw [coordDeriv_of_indep b (fun y ↦ o6DualCoordMap t y a) θ fun s ↦ ?_]
    · simp
    · fin_cases a <;> fin_cases b <;>
        first
          | exact absurd (Or.inl ⟨rfl, rfl⟩) hab
          | exact absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) hab
          | exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hab
          | exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hab
          | exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) hab
          | exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) hab
          | exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))) hab
          | simp
  obtain ⟨hpull_g, hpull_b⟩ := o6_pullback_formulas J (j00 : ℂ) (j01 : ℂ) (j10 : ℂ) (j11 : ℂ)
    (j22 : ℂ) (Real.sinh (o6DualF t (x 1)) / (Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0)) : ℂ)
    (o6DualPhi t : ℂ)
    (Real.sinh (o6DualFBar t (x 1)) / (Real.cosh (o6DualFBar t (x 1)) + Real.cosh (x 2)) : ℂ)
    (Complex.I * (Real.sinh (x 0) / (Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0)) : ℂ))
    (Complex.I * (Real.sinh (x 2) / (Real.cosh (o6DualFBar t (x 1)) + Real.cosh (x 2)) : ℂ)) hJ_eq
  have hphi_eq : o6DualPhi t * g' ^ 2 = κ / (S * (1 - S) * (1 - κ ^ 2 * S)) := by
    change -(2 * TauCeti.Real.ellipticKParam (-1 / Real.sinh t ^ 2) / Real.pi) ^ 2 *
        (Real.cosh t / Real.sinh t) * g' ^ 2 =
      -Real.tanh t / (S * (1 - S) * (1 - (-Real.tanh t) ^ 2 * S))
    exact hg'_sq
  have hj10_phi : j10 * o6DualPhi t * j10 = 4 * (κ * s2 * c1 / (1 - S) / (1 - κ ^ 2 * S)) := by
    rw [show j10 * o6DualPhi t * j10 = (o6DualPhi t * g' ^ 2) * (4 * s1 * c1 * s2 ^ 2) by
      dsimp only [j10, s1, c1]; ring, hphi_eq]
    field_simp [hs1_p.ne', hs2_p.ne', h1S_pos.ne', h1κS_pos.ne']; dsimp only [S]
  have hj10_11 : j10 * o6DualPhi t * j11 =
      4 * (κ * Real.sin (θ 0) * Real.cos (θ 0) * Real.sin (θ 1) * Real.cos (θ 1) /
        (1 - S) / (1 - κ ^ 2 * S)) := by
    rw [show j10 * o6DualPhi t * j11 = (o6DualPhi t * g' ^ 2) *
        (4 * Real.sin (θ 0) * Real.cos (θ 0) * Real.sin (θ 1) * Real.cos (θ 1) * S) by
      dsimp only [j10, j11, S, s1, s2]; ring, hphi_eq]
    field_simp [hS_pos.ne', h1S_pos.ne', h1κS_pos.ne']
  have hj11_phi : j11 * o6DualPhi t * j11 = 4 * (κ * s1 * c2 / (1 - S) / (1 - κ ^ 2 * S)) := by
    rw [show j11 * o6DualPhi t * j11 = (o6DualPhi t * g' ^ 2) * (4 * s1 ^ 2 * s2 * c2) by
      dsimp only [j11, s2, c2]; ring, hphi_eq]
    field_simp [hs1_p.ne', hs2_p.ne', h1S_pos.ne', h1κS_pos.ne']; dsimp only [S]
  refine ⟨hshF_ne, hden1_ne, hshFb_ne, hden3_ne, ?_, ?_⟩
  · rw [o6DualTDualMetric_def, hpull_g, dualS5MetricScaled_def, dualS5Metric_def]
    have h00_r : j00 * (Real.sinh (o6DualF t (x 1)) /
        (Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0))) * j00 + j10 * o6DualPhi t * j10 =
        4 * (κ / (1 - κ ^ 2 * s1)) := by rw [hj10_phi]; exact hg00_eq
    have h01_r : j00 * (Real.sinh (o6DualF t (x 1)) /
        (Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0))) * j01 + j10 * o6DualPhi t * j11 = 0 := by
      rw [hj10_11]; exact hg01_eq
    have h11_r : j01 * (Real.sinh (o6DualF t (x 1)) /
        (Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0))) * j01 + j11 * o6DualPhi t * j11 =
        4 * (κ * s1 / (1 - κ ^ 2 * s1 ^ 2 * s2)) := by rw [hj11_phi]; exact hg11_eq
    have h22_r : j22 * (Real.sinh (o6DualFBar t (x 1)) /
        (Real.cosh (o6DualFBar t (x 1)) + Real.cosh (x 2))) * j22 =
        4 * (κ * s1 * s2 / (1 - κ ^ 2 * s1 ^ 2 * s2 ^ 2 * Real.sin (θ 2) ^ 2)) := by
      rw [mul_right_comm j22 _ j22, ← sq]; dsimp only [j22]
      rw [hfib3_g]; dsimp only [S]; ring
    have h33_r : 4 * (Real.sinh (o6DualF t (x 1)) /
        (Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0))) =
        4 * (κ * s1 * c2 / (1 - κ ^ 2 * s1 ^ 2 * s2)) := by rw [hw1_eq]
    have h44_r : 4 * (Real.sinh (o6DualFBar t (x 1)) /
        (Real.cosh (o6DualFBar t (x 1)) + Real.cosh (x 2))) =
        4 * (κ * s1 * s2 * Real.cos (θ 2) ^ 2 /
          (1 - κ ^ 2 * s1 ^ 2 * s2 ^ 2 * Real.sin (θ 2) ^ 2)) := by
      rw [hw3_eq]; dsimp only [S]; ring
    have h01_c : (j00 : ℂ) * ((Real.sinh (o6DualF t (x 1)) : ℂ) /
          ((Real.cosh (o6DualF t (x 1)) : ℂ) + (Real.cosh (x 0) : ℂ))) * (j01 : ℂ) +
        (j10 : ℂ) * (o6DualPhi t : ℂ) * (j11 : ℂ) = 0 := by exact_mod_cast h01_r
    have h10_r : j01 * (Real.sinh (o6DualF t (x 1)) /
        (Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0))) * j00 + j11 * o6DualPhi t * j10 = 0 := by
      linear_combination h01_r
    have h10_c : (j01 : ℂ) * ((Real.sinh (o6DualF t (x 1)) : ℂ) /
          ((Real.cosh (o6DualF t (x 1)) : ℂ) + (Real.cosh (x 0) : ℂ))) * (j00 : ℂ) +
        (j11 : ℂ) * (o6DualPhi t : ℂ) * (j10 : ℂ) = 0 := by exact_mod_cast h10_r
    exact mat5_metric_o6_eq (by exact_mod_cast h00_r) h01_c h10_c (by exact_mod_cast h11_r)
      (by exact_mod_cast h22_r) (by exact_mod_cast h33_r) (by exact_mod_cast h44_r)
  · rw [o6DualTDualBField_def, hpull_b, dualS5BFieldScaled_def, dualS5BField_def,
      o6ExactGaugeBField_def]
    dsimp only
    have hb03_c : -2 * (j00 : ℂ) * (Complex.I * ((Real.sinh (x 0) : ℂ) /
          ((Real.cosh (o6DualF t (x 1)) : ℂ) + (Real.cosh (x 0) : ℂ)))) =
        4 * Complex.I * Complex.ofReal
          (Real.cos (θ 0) / (Real.sin (θ 0) * (1 - S) * (1 - κ ^ 2 * S)) *
            (1 - κ ^ 2 * S ^ 2)) := by
      have hc := congrArg (fun r : ℝ ↦ Complex.I * Complex.ofReal r) hb03_eq
      dsimp only [S] at hc ⊢
      calc
        _ = Complex.I * Complex.ofReal (-2 * j00 * (Real.sinh (x 0) /
            (Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0)))) := by push_cast; ring
        _ = Complex.I * Complex.ofReal (4 * (Real.cos (θ 0) / (Real.sin (θ 0) *
            (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2))) *
              (1 - κ ^ 2 * (s1 * s2) ^ 2))) := hc
        _ = _ := by push_cast; ring
    have hb13_c : -2 * (j01 : ℂ) * (Complex.I * ((Real.sinh (x 0) : ℂ) /
          ((Real.cosh (o6DualF t (x 1)) : ℂ) + (Real.cosh (x 0) : ℂ)))) =
        4 * (-(Complex.I * (κ : ℂ) ^ 2 / 2) *
          Complex.ofReal (s1 ^ 2 * Real.sin (2 * θ 1) / (1 - κ ^ 2 * s1 ^ 2 * s2))) +
        -4 * Complex.I * Complex.ofReal
          (Real.sin (θ 1) / (Real.cos (θ 1) * (1 - S) * (1 - κ ^ 2 * S)) *
            (1 - s1 - κ ^ 2 * s1 + 2 * κ ^ 2 * s1 * S - κ ^ 2 * S ^ 2)) := by
      have hb13_r : -2 * j01 * (Real.sinh (x 0) /
          (Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0))) =
          -(2 * (κ ^ 2 * (s1 ^ 2 * Real.sin (2 * θ 1) / (1 - κ ^ 2 * s1 ^ 2 * s2)))) +
          -(4 * (Real.sin (θ 1) / (Real.cos (θ 1) * (1 - s1 * s2) * (1 - κ ^ 2 * (s1 * s2))) *
            (1 - s1 - κ ^ 2 * s1 + 2 * κ ^ 2 * s1 * (s1 * s2) - κ ^ 2 * (s1 * s2) ^ 2))) := by
        rw [hb13_eq, Real.sin_two_mul]; ring
      have hc := congrArg (fun r : ℝ ↦ Complex.I * Complex.ofReal r) hb13_r
      dsimp only [S]
      calc
        _ = Complex.I * Complex.ofReal (-2 * j01 * (Real.sinh (x 0) /
            (Real.cosh (o6DualF t (x 1)) + Real.cosh (x 0)))) := by push_cast; ring
        _ = _ := hc
        _ = _ := by push_cast; ring
    have hb24_c : 2 * (j22 : ℂ) * (Complex.I * ((Real.sinh (x 2) : ℂ) /
          ((Real.cosh (o6DualFBar t (x 1)) : ℂ) + (Real.cosh (x 2) : ℂ)))) =
        4 * (-(Complex.I * (κ : ℂ) ^ 2 / 2) *
          Complex.ofReal (s1 ^ 2 * s2 ^ 2 * Real.sin (2 * θ 2) /
            (1 - κ ^ 2 * s1 ^ 2 * s2 ^ 2 * Real.sin (θ 2) ^ 2))) +
        4 * Complex.I * Complex.ofReal (Real.tan (θ 2)) := by
      have hc : j22 * (Real.sinh (x 2) / (Real.cosh (o6DualFBar t (x 1)) + Real.cosh (x 2))) * 2 =
          -(2 * (κ * S) ^ 2 * Real.sin (2 * θ 2) / (1 - (κ * S) ^ 2 * Real.sin (θ 2) ^ 2)) +
            4 * Real.tan (θ 2) := by dsimp only [j22]; exact hfib3_b
      have hc' := congrArg (fun r : ℝ ↦ Complex.I * Complex.ofReal r) hc
      dsimp only [S] at hc'
      calc
        _ = Complex.I * Complex.ofReal (j22 * (Real.sinh (x 2) /
            (Real.cosh (o6DualFBar t (x 1)) + Real.cosh (x 2))) * 2) := by push_cast; ring
        _ = _ := hc'
        _ = _ := by push_cast; ring
    exact mat5_bfield_o6_eq (by ring) (by ring) (by ring) hb03_c hb13_c hb24_c

/-- **UV asymptotic limit for $\mathrm{O}(6)$**: $\lim_{t \to -\infty} \phi(t) = 1$ using
`TauCeti.Real.ellipticKParam_zero` and `TauCeti.Real.continuousOn_ellipticKParam`. -/
theorem tendsto_o6DualPhi_atBot : Filter.Tendsto o6DualPhi Filter.atBot (𝓝 1) := by
  have hfun : o6DualPhi = fun t : ℝ ↦
      -(2 * TauCeti.Real.ellipticKParam (-1 / Real.sinh t ^ 2) / Real.pi) ^ 2 *
        (Real.cosh t / Real.sinh t) := by
    ext t; simp [o6DualPhi_apply, o6DualM_apply]
  rw [hfun]
  exact tendsto_neg_coth_mul_ellipticKParam_atBot

end Papers.arxiv_2505_22589
