module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Schadt, "Stable Spectral-Volume
   Methods", arXiv:2502.07055, https://arxiv.org/abs/2502.07055. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.EntropyFlux
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral-Volume Quadrature, Riemann Entropy Dissipation Bounds, and Entropy Filters

Formalization of Sections 2.1–2.3 of Lena Schadt, *Stable Spectral-Volume Methods*
(`arXiv:2502.07055`):

1. **Discrete Spectral-Volume quadrature and inner product** (`main.tex:480-510`,
   `\eqref{eq:CV quadrature}`, `\eqref{eq:CV scalarproduct}`): `svDiscreteIntegral` and
   `svDiscreteInner`, exactness on constant states, and the explicit $k = 4$ equidistant
   quadratic non-exactness witness ($\int_{-1}^1 x^2\,dx = 2/3 \neq 5/8$).
2. **Riemann problem entropy dissipation estimate** (`main.tex:539-584`,
   `\eqref{eq:entropy dissipation rate estimate}`, `\eqref{eq:entropy estimate}`):
   intermediate states `riemannIntermediateState` and `riemannIntermediateStateLLF`, exact
   self-similar entropy dissipation speed `riemannEntropyDissipationSpeed`, the sharp lower bound
   `riemannEntropyDissipationSpeed_ge` (via Jensen's inequality `ConvexOn.map_set_average_le`) and
   its symmetric local Lax–Friedrichs specialization `riemannEntropyDissipationSpeed_ge_LLF`,
   plus explicit counterexamples (`linearAdvection_printed_bound_false` and
   `burgersShock_printed_bound_false`) to the sign of $+F(u_l) - F(u_r)$ printed in
   `\eqref{eq:entropy dissipation rate estimate}` and `\eqref{eq:entropy estimate}`.
3. **Continuous integral filters** (`main.tex:589-630`):
   `integralFilterOp` with Hilbert–Schmidt ($L^2(\Omega \times \Omega)$) kernel
   `IsIntegralFilter`, mass conservation `integral_integralFilterOp_eq` for
   `IsConservativeIntegralFilter` via Fubini (`MeasureTheory.integral_integral_swap`), and
   entropy dissipation `integral_entropy_integralFilterOp_le` for positive conservative filters via
   Jensen's inequality (`ConvexOn.map_integral_le`) and Fubini.
4. **Discrete filters and filter generators** (`main.tex:633-723`):
   matrix filter predicates `IsDiscreteFilter`, `IsDiscreteConservativeFilter`, and
   `IsDiscretePositiveFilter` on `Matrix (Fin k) (Fin k) ℝ`, discrete entropy dissipation
   `discreteFilter_dissipative` via `ConvexOn.map_sum_le`, filter generator predicates
   `IsFilterGenerator`, `IsConservativeFilterGenerator`, and `IsPositiveFilterGenerator`, and
   explicit Euler step preservation `generator_one_add_smul_conservative` and
   `generator_one_add_smul_positive` for $\mathbf{Y} = \mathbf{I} + \Delta t\,\mathbf{G}$.

## Main declarations

- `Papers.arxiv_2502_07055`: `svDiscreteIntegral`, `svDiscreteInner`,
  `svDiscreteIntegral_const`, `svDiscreteInner_const`, `svDiscreteIntegral_not_exact_quadratic`,
  `riemannIntermediateState`, `riemannIntermediateStateLLF`, `riemannEntropyDissipationBound`,
  `riemannEntropyDissipationBoundLLF`, `riemannEntropyDissipationSpeed`,
  `riemannEntropyDissipationSpeed_ge`, `riemannEntropyDissipationSpeed_ge_LLF`,
  `printedRiemannEntropyDissipationBound`, `linearAdvection_printed_bound_false`,
  `burgersShock_printed_bound_false`, `integralFilterOp`, `IsIntegralFilter`,
  `IsConservativeIntegralFilter`, `integral_integralFilterOp_eq`, `IsPositiveIntegralFilter`,
  `integral_entropy_integralFilterOp_le`, `discreteFilterApply`, `IsDiscreteFilter`,
  `IsDiscreteConservativeFilter`, `IsDiscretePositiveFilter`, `discreteFilter_dissipative`,
  `IsFilterGenerator`, `IsConservativeFilterGenerator`, `IsPositiveFilterGenerator`,
  `generator_one_add_smul_conservative`, `generator_one_add_smul_positive`,
  `generator_one_add_smul_dissipative`.

## Source correspondence

- `main.tex` (`arXiv:2502.07055`, Sections 2.1–2.3):
  - Section 2.1 (`\eqref{eq:CV quadrature}`, `\eqref{eq:CV scalarproduct}`, lines 480–510):
    `svDiscreteIntegral`, `svDiscreteInner`, `svDiscreteIntegral_const`, `svDiscreteInner_const`,
    `svDiscreteIntegral_not_exact_quadratic`.
  - Section 2.2 (`\eqref{eq:entropy dissipation rate estimate}`–`\eqref{eq:sigma}`, lines 539–584):
    `riemannIntermediateState`, `riemannIntermediateStateLLF`, `riemannEntropyDissipationBound`,
    `riemannEntropyDissipationBoundLLF`, `riemannEntropyDissipationSpeed`,
    `riemannEntropyDissipationSpeed_ge`, `riemannEntropyDissipationSpeed_ge_LLF`,
    `linearAdvection_printed_bound_false`, `burgersShock_printed_bound_false`.
  - Section 2.3, continuous filters (`\label{def:filter}`, lines 589–630): `integralFilterOp`,
    `IsIntegralFilter`,
    `IsConservativeIntegralFilter`, `integral_integralFilterOp_eq`, `IsPositiveIntegralFilter`,
    `integral_entropy_integralFilterOp_le`.
  - Section 2.3, discrete filters and generators (`\label{def:discrete filter}`, lines 633–723):
    `discreteFilterApply`,
    `IsDiscreteFilter`, `IsDiscreteConservativeFilter`, `IsDiscretePositiveFilter`,
    `discreteFilter_dissipative`, `IsFilterGenerator`, `IsConservativeFilterGenerator`,
    `IsPositiveFilterGenerator`, `generator_one_add_smul_conservative`,
    `generator_one_add_smul_positive`, `generator_one_add_smul_dissipative`.

## Formalization Notes

- In `main.tex` (`arXiv:2502.07055`, Section 2.2,
  `\eqref{eq:entropy dissipation rate estimate}` at line 554 and `\eqref{eq:entropy estimate}` at
  line 570), the entropy flux difference is printed as $+F(u_l) - F(u_r)$ instead of
  $+F(u_r) - F(u_l)$. Formalized in `riemannEntropyDissipationSpeed_ge` /
  `riemannEntropyDissipationSpeed_ge_LLF` with counterexamples `linearAdvection_printed_bound_false`
  and `burgersShock_printed_bound_false`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory NumericalAnalysis.FiniteVolume NumericalAnalysis.DiscontinuousGalerkin

namespace Papers.arxiv_2502_07055

/-! ### 1. Discrete Spectral-Volume Quadrature and Inner Product -/

section DiscreteQuadrature

/-- Discrete Spectral-Volume quadrature $\sum_{j=1}^k h_j g(u_j)$ approximating
$\int_{S_i} g(u(x))\,dx$ (`\eqref{eq:CV quadrature}`). -/
def svDiscreteIntegral {E : Type*} {k : ℕ} (h : Fin k → ℝ) (g : E → ℝ) (u : Fin k → E) : ℝ :=
  ∑ j : Fin k, h j * g (u j)

theorem svDiscreteIntegral_def {E : Type*} {k : ℕ} (h : Fin k → ℝ) (g : E → ℝ) (u : Fin k → E) :
    svDiscreteIntegral h g u = ∑ j : Fin k, h j * g (u j) := rfl

/-- Discrete Spectral-Volume inner product
$\langle f, g \rangle_{S_i} = \sum_{j=1}^k h_j g(u_j) f(u_j)$ (`\eqref{eq:CV scalarproduct}`). -/
def svDiscreteInner {E : Type*} {k : ℕ} (h : Fin k → ℝ) (f g : E → ℝ) (u : Fin k → E) : ℝ :=
  ∑ j : Fin k, h j * g (u j) * f (u j)

theorem svDiscreteInner_def {E : Type*} {k : ℕ} (h : Fin k → ℝ) (f g : E → ℝ) (u : Fin k → E) :
    svDiscreteInner h f g u = ∑ j : Fin k, h j * g (u j) * f (u j) := rfl

theorem svDiscreteInner_comm {E : Type*} {k : ℕ} (h : Fin k → ℝ) (f g : E → ℝ) (u : Fin k → E) :
    svDiscreteInner h f g u = svDiscreteInner h g f u := by
  simp only [svDiscreteInner_def]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem svDiscreteInner_eq_svDiscreteIntegral {E : Type*} {k : ℕ} (h : Fin k → ℝ)
    (f g : E → ℝ) (u : Fin k → E) :
    svDiscreteInner h f g u = svDiscreteIntegral h (fun x ↦ g x * f x) u := by
  simp only [svDiscreteInner_def, svDiscreteIntegral_def, mul_assoc]

/-- Exactness of `svDiscreteIntegral` on constant cell averages whenever the control-volume
widths sum to $b - a$. -/
theorem svDiscreteIntegral_const {E : Type*} {k : ℕ} {h : Fin k → ℝ} {a b : ℝ}
    (hh : ∑ j : Fin k, h j = b - a) (g : E → ℝ) (c : E) :
    svDiscreteIntegral h g (fun _ ↦ c) = ∫ _ in a..b, g c := by
  rw [svDiscreteIntegral_def, ← Finset.sum_mul, hh, intervalIntegral.integral_const,
    smul_eq_mul]

/-- Exactness of `svDiscreteInner` on constant cell averages whenever the control-volume
widths sum to $b - a$. -/
theorem svDiscreteInner_const {E : Type*} {k : ℕ} {h : Fin k → ℝ} {a b : ℝ}
    (hh : ∑ j : Fin k, h j = b - a) (f g : E → ℝ) (c : E) :
    svDiscreteInner h f g (fun _ ↦ c) = ∫ _ in a..b, g c * f c := by
  rw [svDiscreteInner_eq_svDiscreteIntegral, svDiscreteIntegral_const hh]

/-- Control-volume width $h_j = 1/2$ for four equidistant control volumes partitioning $[-1, 1]$. -/
noncomputable def equidistant4Width : Fin 4 → ℝ := fun _ ↦ 1 / 2

/-- Cell average $\bar{u}_j = \frac{x_{j-1/2} + x_{j+1/2}}{2} = -\frac{3}{4} + \frac{j}{2}$ of
$u(x) = x$ on the $j$-th of four equidistant control volumes on $[-1, 1]$. -/
noncomputable def equidistant4LinearAvg (j : Fin 4) : ℝ :=
  -(3 / 4 : ℝ) + (j : ℝ) / 2

/-- Verification that `equidistant4LinearAvg j` equals the exact cell average
$2 \int_{-1 + j/2}^{-1 + (j+1)/2} x\,dx$ on each of the four equidistant subintervals of
$[-1, 1]$. -/
theorem equidistant4LinearAvg_eq_cellAverage (j : Fin 4) :
    (1 / 2 : ℝ)⁻¹ * ∫ x in (-(1 : ℝ) + (j : ℝ) / 2)..(-(1 : ℝ) + ((j : ℝ) + 1) / 2), x =
      equidistant4LinearAvg j := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -(1 : ℝ) + (j : ℝ) / 2) (b := -(1 : ℝ) + ((j : ℝ) + 1) / 2)
    (f := fun x : ℝ ↦ x ^ 2) (f' := fun x : ℝ ↦ (2 : ℝ) * x)
    (fun x _ ↦ by simpa [Nat.cast_ofNat] using (hasDerivAt_id x).fun_pow 2)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)
  have hhalf : ∫ x in (-(1 : ℝ) + (j : ℝ) / 2)..(-(1 : ℝ) + ((j : ℝ) + 1) / 2), x =
      (1 / 2 : ℝ) * ∫ x in (-(1 : ℝ) + (j : ℝ) / 2)..(-(1 : ℝ) + ((j : ℝ) + 1) / 2),
        (2 : ℝ) * x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hhalf, hftc]
  simp only [equidistant4LinearAvg]
  ring

/-- Exact integral $\int_{-1}^1 x^2\,dx = 2/3$ (`main.tex:509`). -/
theorem integral_sq_Ioc_neg_one_one : ∫ x in (-1 : ℝ)..1, x ^ 2 = 2 / 3 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1 : ℝ)) (b := (1 : ℝ))
    (f := fun x : ℝ ↦ x ^ 3) (f' := fun x : ℝ ↦ (3 : ℝ) * x ^ 2)
    (fun x _ ↦ by simpa [Nat.cast_ofNat] using (hasDerivAt_id x).fun_pow 3)
    ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _)
  have hthird : ∫ x in (-1 : ℝ)..1, x ^ 2 =
      (1 / 3 : ℝ) * ∫ x in (-1 : ℝ)..1, (3 : ℝ) * x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hthird, hftc]
  norm_num

/-- Discrete quadrature value $\sum_{j=1}^4 h_j \bar{u}_j^2 = 5/8 = 0.625$ for $u(x) = x$ and
$g(u) = u^2$ on four equidistant control volumes in $[-1, 1]$ (`main.tex:509`). -/
theorem svDiscreteIntegral_equidistant4_sq :
    svDiscreteIntegral equidistant4Width (fun x : ℝ ↦ x ^ 2) equidistant4LinearAvg = 5 / 8 := by
  simp only [svDiscreteIntegral_def, equidistant4Width, equidistant4LinearAvg,
    Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

/-- Explicit $k = 4$ non-exactness witness (`main.tex:506-510`): for $u(x) = x$ and $g(u) = u^2$ on
$[-1, 1]$ with four equidistant control volumes, $\int_{-1}^1 x^2\,dx = 2/3 \neq 5/8$. -/
theorem svDiscreteIntegral_not_exact_quadratic :
    ∫ x in (-1 : ℝ)..1, x ^ 2 ≠
      svDiscreteIntegral equidistant4Width (fun x : ℝ ↦ x ^ 2) equidistant4LinearAvg := by
  rw [integral_sq_Ioc_neg_one_one, svDiscreteIntegral_equidistant4_sq]
  norm_num

end DiscreteQuadrature

/-! ### 2. Riemann Problem Entropy Dissipation Estimate -/

section RiemannDissipation

section AlgebraicDefinitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Intermediate Riemann state
$u_{lr} = \frac{1}{a_r - a_l}(a_r u_r - a_l u_l + f(u_l) - f(u_r))$ (`main.tex:559`). -/
noncomputable def riemannIntermediateState (f : E → E) (aL aR : ℝ) (uL uR : E) : E :=
  (aR - aL)⁻¹ • (aR • uR - aL • uL + f uL - f uR)

theorem riemannIntermediateState_def (f : E → E) (aL aR : ℝ) (uL uR : E) :
    riemannIntermediateState f aL aR uL uR =
      (aR - aL)⁻¹ • (aR • uR - aL • uL + f uL - f uR) := rfl

/-- Local Lax–Friedrichs intermediate Riemann state
$u_{lr}^{\mathrm{LLF}} = \frac{1}{2}(u_l + u_r) + \frac{1}{2 c_{\max}}(f(u_l) - f(u_r))$
(`main.tex:566`). -/
noncomputable def riemannIntermediateStateLLF (f : E → E) (cMax : ℝ) (uL uR : E) : E :=
  (1 / 2 : ℝ) • (uL + uR) + (2 * cMax)⁻¹ • (f uL - f uR)

theorem riemannIntermediateStateLLF_def (f : E → E) (cMax : ℝ) (uL uR : E) :
    riemannIntermediateStateLLF f cMax uL uR =
      (1 / 2 : ℝ) • (uL + uR) + (2 * cMax)⁻¹ • (f uL - f uR) := rfl

/-- Specialization of `riemannIntermediateState` to symmetric wave speeds
$a_l = -c_{\max}$ and $a_r = c_{\max}$ ($c_{\max} \neq 0$) (`main.tex:563-566`). -/
theorem riemannIntermediateState_neg_cMax_cMax (f : E → E) {cMax : ℝ} (hc : cMax ≠ 0)
    (uL uR : E) :
    riemannIntermediateState f (-cMax) cMax uL uR =
      riemannIntermediateStateLLF f cMax uL uR := by
  rw [riemannIntermediateState_def, riemannIntermediateStateLLF_def]
  have h2c : (cMax - -cMax)⁻¹ = (2 * cMax)⁻¹ := by congr 1; ring
  have hc2 : (2 * cMax)⁻¹ * cMax = 1 / 2 := by field_simp [hc]
  rw [h2c, neg_smul, sub_neg_eq_add]
  have hsplit : cMax • uR + cMax • uL + f uL - f uR =
      cMax • (uL + uR) + (f uL - f uR) := by
    rw [smul_add]; abel
  rw [hsplit, smul_add, smul_smul, hc2]

@[simp]
theorem riemannIntermediateStateLLF_self (f : E → E) (cMax : ℝ) (u : E) :
    riemannIntermediateStateLLF f cMax u u = u := by
  rw [riemannIntermediateStateLLF_def, sub_self, smul_zero, add_zero, ← two_smul ℝ u,
    smul_smul]
  norm_num

/-- Sharp lower bound
$(a_r - a_l) U(u_{lr}) + a_l U(u_l) - a_r U(u_r) + F(u_r) - F(u_l)$
for the Riemann entropy dissipation speed on $[a_l, a_r]$. -/
noncomputable def riemannEntropyDissipationBound (f : E → E) (U F : E → ℝ)
    (aL aR : ℝ) (uL uR : E) : ℝ :=
  (aR - aL) * U (riemannIntermediateState f aL aR uL uR) +
    aL * U uL - aR * U uR + F uR - F uL

theorem riemannEntropyDissipationBound_def (f : E → E) (U F : E → ℝ)
    (aL aR : ℝ) (uL uR : E) :
    riemannEntropyDissipationBound f U F aL aR uL uR =
      (aR - aL) * U (riemannIntermediateState f aL aR uL uR) +
        aL * U uL - aR * U uR + F uR - F uL := rfl

/-- Symmetric local Lax–Friedrichs specialization
$c_{\max}(2 U(u_{lr}^{\mathrm{LLF}}) - U(u_l) - U(u_r)) + F(u_r) - F(u_l)$
of the Riemann entropy dissipation lower bound. -/
noncomputable def riemannEntropyDissipationBoundLLF (f : E → E) (U F : E → ℝ)
    (cMax : ℝ) (uL uR : E) : ℝ :=
  cMax * (2 * U (riemannIntermediateStateLLF f cMax uL uR) - U uL - U uR) + F uR - F uL

theorem riemannEntropyDissipationBoundLLF_def (f : E → E) (U F : E → ℝ)
    (cMax : ℝ) (uL uR : E) :
    riemannEntropyDissipationBoundLLF f U F cMax uL uR =
      cMax * (2 * U (riemannIntermediateStateLLF f cMax uL uR) - U uL - U uR) +
        F uR - F uL := rfl

theorem riemannEntropyDissipationBound_neg_cMax_cMax (f : E → E) (U F : E → ℝ)
    {cMax : ℝ} (hc : cMax ≠ 0) (uL uR : E) :
    riemannEntropyDissipationBound f U F (-cMax) cMax uL uR =
      riemannEntropyDissipationBoundLLF f U F cMax uL uR := by
  rw [riemannEntropyDissipationBound_def, riemannEntropyDissipationBoundLLF_def,
    riemannIntermediateState_neg_cMax_cMax f hc]
  ring

@[simp]
theorem riemannEntropyDissipationBoundLLF_self (f : E → E) (U F : E → ℝ)
    (cMax : ℝ) (u : E) :
    riemannEntropyDissipationBoundLLF f U F cMax u u = 0 := by
  rw [riemannEntropyDissipationBoundLLF_def, riemannIntermediateStateLLF_self]
  ring

/-- Expression of `riemannEntropyDissipationBoundLLF` in terms of the local Lax–Friedrichs
numerical entropy flux `NumericalAnalysis.DiscontinuousGalerkin.laxFriedrichsEntropyFlux`. -/
theorem riemannEntropyDissipationBoundLLF_eq_laxFriedrichsEntropyFlux (f : E → E) (U F : E → ℝ)
    (cMax : ℝ) (uL uR : E) :
    riemannEntropyDissipationBoundLLF f U F cMax uL uR =
      2 * (cMax * U (riemannIntermediateStateLLF f cMax uL uR) -
        laxFriedrichsEntropyFlux U F cMax uL uR) - 2 * cMax * U uR + 2 * F uR := by
  rw [riemannEntropyDissipationBoundLLF_def, laxFriedrichsEntropyFlux_def]
  ring

end AlgebraicDefinitions

/-- Exact entropy dissipation speed
$\sigma^\theta = \int_{a_l}^{a_r} U(w(\xi))\,d\xi + a_l U(u_l) - a_r U(u_r) + F(u_r) - F(u_l)$
of a self-similar Riemann profile $w(\xi)$ supported between $a_l$ and $a_r$ inside
$\theta = (-M, M)$ (`main.tex:551-555`). -/
noncomputable def riemannEntropyDissipationSpeed {E : Type*} (U F : E → ℝ)
    (aL aR : ℝ) (uL uR : E) (w : ℝ → E) : ℝ :=
  (∫ ξ in aL..aR, U (w ξ)) + aL * U uL - aR * U uR + F uR - F uL

theorem riemannEntropyDissipationSpeed_def {E : Type*} (U F : E → ℝ)
    (aL aR : ℝ) (uL uR : E) (w : ℝ → E) :
    riemannEntropyDissipationSpeed U F aL aR uL uR w =
      (∫ ξ in aL..aR, U (w ξ)) + aL * U uL - aR * U uR + F uR - F uL := rfl

/-- Reduction of the entropy dissipation rate
$\int_{-M}^M U(w(\xi))\,d\xi - M U(u_r) - M U(u_l) + F(u_r) - F(u_l)$ on $\theta = (-M, M)$
($M \ge \max\{|a_l|, |a_r|\}$) to `riemannEntropyDissipationSpeed` whenever $w(\xi) = u_l$ on
$[-M, a_l]$ and $w(\xi) = u_r$ on $[a_r, M]$. -/
theorem riemannEntropyDissipationSpeed_eq_of_const_outside {E : Type*} (U F : E → ℝ)
    {aL aR M : ℝ} (ha : aL ≤ aR) (hM : max |aL| |aR| ≤ M) {uL uR : E} {w : ℝ → E}
    (hw_int : IntervalIntegrable (U ∘ w) MeasureTheory.volume (-M) M)
    (hwL : ∀ ξ ∈ Set.uIcc (-M) aL, w ξ = uL)
    (hwR : ∀ ξ ∈ Set.uIcc aR M, w ξ = uR) :
    (∫ ξ in (-M)..M, U (w ξ)) - M * U uR - M * U uL + F uR - F uL =
      riemannEntropyDissipationSpeed U F aL aR uL uR w := by
  have haL_ge : -M ≤ aL := neg_le.mp ((neg_le_abs aL).trans ((le_max_left |aL| |aR|).trans hM))
  have haR_le : aR ≤ M := (le_abs_self aR).trans ((le_max_right |aL| |aR|).trans hM)
  have hsub1 : Set.uIcc (-M) aL ⊆ Set.uIcc (-M) M := by
    rw [Set.uIcc_of_le haL_ge, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_right (by linarith)
  have hsub2 : Set.uIcc aL aR ⊆ Set.uIcc (-M) M := by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc haL_ge haR_le
  have hsub3 : Set.uIcc aR M ⊆ Set.uIcc (-M) M := by
    rw [Set.uIcc_of_le haR_le, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_left (by linarith)
  have h1 : ∫ ξ in (-M)..aL, U (w ξ) = (aL + M) * U uL := by
    have hcongr : ∫ ξ in (-M)..aL, U (w ξ) = ∫ _ in (-M)..aL, U uL :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by rw [hwL ξ hξ]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h3 : ∫ ξ in aR..M, U (w ξ) = (M - aR) * U uR := by
    have hcongr : ∫ ξ in aR..M, U (w ξ) = ∫ _ in aR..M, U uR :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by rw [hwR ξ hξ]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hsplit1 : (∫ ξ in (-M)..aL, U (w ξ)) + (∫ ξ in aL..aR, U (w ξ)) =
      ∫ ξ in (-M)..aR, U (w ξ) :=
    intervalIntegral.integral_add_adjacent_intervals (hw_int.mono_set hsub1) (hw_int.mono_set hsub2)
  have hsplit2 : (∫ ξ in (-M)..aR, U (w ξ)) + (∫ ξ in aR..M, U (w ξ)) =
      ∫ ξ in (-M)..M, U (w ξ) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hw_int.mono_set (by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc_right haR_le))
      (hw_int.mono_set hsub3)
  rw [riemannEntropyDissipationSpeed_def]
  linarith

/-- Sharp repaired Riemann entropy dissipation lower bound (`main.tex:550-562`,
`\eqref{eq:entropy dissipation rate estimate}`): for any convex continuous entropy $U$ and any
self-similar profile $w$ satisfying conservation
$\int_{a_l}^{a_r} w(\xi)\,d\xi = (a_r - a_l) u_{lr}$ on $[a_l, a_r]$ ($a_l < a_r$),
$\sigma^\theta \ge (a_r - a_l) U(u_{lr}) + a_l U(u_l) - a_r U(u_r) + F(u_r) - F(u_l)$. -/
theorem riemannEntropyDissipationSpeed_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {U F : E → ℝ} (hU : ConvexOn ℝ Set.univ U)
    (hU_cont : Continuous U) {aL aR : ℝ} (ha : aL < aR) (uL uR : E) {w : ℝ → E}
    (hw_int : IntervalIntegrable w MeasureTheory.volume aL aR)
    (hUw_int : IntervalIntegrable (U ∘ w) MeasureTheory.volume aL aR)
    (hcons : ∫ ξ in aL..aR, w ξ = (aR - aL) • riemannIntermediateState f aL aR uL uR) :
    riemannEntropyDissipationBound f U F aL aR uL uR ≤
      riemannEntropyDissipationSpeed U F aL aR uL uR w := by
  have hpos : 0 < aR - aL := sub_pos.mpr ha
  have hne : aR - aL ≠ 0 := hpos.ne'
  have hvol : MeasureTheory.volume (Set.Ioc aL aR) = ENNReal.ofReal (aR - aL) :=
    Real.volume_Ioc
  have h0 : MeasureTheory.volume (Set.Ioc aL aR) ≠ 0 := by
    rw [hvol]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have htop : MeasureTheory.volume (Set.Ioc aL aR) ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  have hjensen := hU.map_set_average_le hU_cont.continuousOn isClosed_univ h0 htop
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hw_int)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hUw_int)
  have havg_w : (⨍ ξ in Set.Ioc aL aR, w ξ) = riemannIntermediateState f aL aR uL uR := by
    rw [setAverage_eq, Measure.real_def, hvol, ENNReal.toReal_ofReal hpos.le,
      ← intervalIntegral.integral_of_le ha.le, hcons, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have havg_Uw : (⨍ ξ in Set.Ioc aL aR, U (w ξ)) = (aR - aL)⁻¹ * ∫ ξ in aL..aR, U (w ξ) := by
    rw [setAverage_eq, Measure.real_def, hvol, ENNReal.toReal_ofReal hpos.le,
      ← intervalIntegral.integral_of_le ha.le, smul_eq_mul]
  rw [havg_w] at hjensen
  have hjensen' : U (riemannIntermediateState f aL aR uL uR) ≤
      (aR - aL)⁻¹ * ∫ ξ in aL..aR, U (w ξ) := by
    simpa only [havg_Uw] using hjensen
  have hmul : (aR - aL) * U (riemannIntermediateState f aL aR uL uR) ≤
      ∫ ξ in aL..aR, U (w ξ) := by
    have h := mul_le_mul_of_nonneg_left hjensen' hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h
  rw [riemannEntropyDissipationBound_def, riemannEntropyDissipationSpeed_def]
  linarith

/-- Symmetric local Lax–Friedrichs specialization (`main.tex:563-571`,
`\eqref{eq:entropy estimate}`) with $a_l = -c_{\max}$ and $a_r = c_{\max}$ ($c_{\max} > 0$). -/
theorem riemannEntropyDissipationSpeed_ge_LLF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {U F : E → ℝ} (hU : ConvexOn ℝ Set.univ U)
    (hU_cont : Continuous U) {cMax : ℝ} (hc : 0 < cMax) (uL uR : E) {w : ℝ → E}
    (hw_int : IntervalIntegrable w MeasureTheory.volume (-cMax) cMax)
    (hUw_int : IntervalIntegrable (U ∘ w) MeasureTheory.volume (-cMax) cMax)
    (hcons : ∫ ξ in (-cMax)..cMax, w ξ = (2 * cMax) • riemannIntermediateStateLLF f cMax uL uR) :
    riemannEntropyDissipationBoundLLF f U F cMax uL uR ≤
      riemannEntropyDissipationSpeed U F (-cMax) cMax uL uR w := by
  rw [← riemannEntropyDissipationBound_neg_cMax_cMax f U F hc.ne']
  refine riemannEntropyDissipationSpeed_ge hU hU_cont (by linarith) uL uR hw_int hUw_int ?_
  rw [riemannIntermediateState_neg_cMax_cMax f hc.ne', sub_neg_eq_add, ← two_mul]
  exact hcons

/-- Printed (sign-flipped) right-hand side of `\eqref{eq:entropy dissipation rate estimate}` in
`main.tex:554` with $+F(u_l) - F(u_r)$. -/
def printedRiemannEntropyDissipationBound {E : Type*} (U F : E → ℝ)
    (aL aR : ℝ) (uL uR uLR : E) : ℝ :=
  (aR - aL) * U uLR + aL * U uL - aR * U uR + F uL - F uR

theorem printedRiemannEntropyDissipationBound_def {E : Type*} (U F : E → ℝ)
    (aL aR : ℝ) (uL uR uLR : E) :
    printedRiemannEntropyDissipationBound U F aL aR uL uR uLR =
      (aR - aL) * U uLR + aL * U uL - aR * U uR + F uL - F uR := rfl

private lemma convexOn_half_sq : ConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2 / 2) := by
  have h := (Even.convexOn_pow (by decide : Even 2)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  convert h using 2
  ring

/-- Counterexample (a) to the sign of $+F(u_l) - F(u_r)$ in
`\eqref{eq:entropy dissipation rate estimate}` and `\eqref{eq:entropy estimate}`
(`main.tex:554, 570`): for linear advection $f(u) = u$ with entropy $U(u) = u^2/2$,
entropy flux $F(u) = u^2/2$, $u_l = 1, u_r = 0$, $a_l = -1, a_r = 1$, and the exact right-moving
step wave $w(\xi) = 1$ on $[-1, 1]$, the exact entropy dissipation speed is $\sigma^\theta = 0$
whereas the printed bound gives $1 > 0$. -/
theorem linearAdvection_printed_bound_false :
    let f : ℝ → ℝ := fun u ↦ u
    let U : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let F : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let w : ℝ → ℝ := fun _ ↦ 1
    ConvexOn ℝ Set.univ U ∧
    (∫ ξ in (-1 : ℝ)..1, w ξ = (1 - (-1 : ℝ)) • riemannIntermediateState f (-1) 1 1 0) ∧
    riemannEntropyDissipationSpeed U F (-1) 1 1 0 w = 0 ∧
    printedRiemannEntropyDissipationBound U F (-1) 1 1 0
      (riemannIntermediateState f (-1) 1 1 0) = 1 ∧
    ¬ (printedRiemannEntropyDissipationBound U F (-1) 1 1 0
      (riemannIntermediateState f (-1) 1 1 0) ≤
      riemannEntropyDissipationSpeed U F (-1) 1 1 0 w) := by
  dsimp only
  have huLR : riemannIntermediateState (fun u : ℝ ↦ u) (-1) 1 1 0 = 1 := by
    rw [riemannIntermediateState_def]
    norm_num
  have hcons : ∫ _ in (-1 : ℝ)..1, (1 : ℝ) =
      (1 - (-1 : ℝ)) • riemannIntermediateState (fun u : ℝ ↦ u) (-1) 1 1 0 := by
    rw [huLR, intervalIntegral.integral_const, smul_eq_mul]
  have hspeed : riemannEntropyDissipationSpeed (fun u : ℝ ↦ u ^ 2 / 2)
      (fun u : ℝ ↦ u ^ 2 / 2) (-1) 1 1 0 (fun _ ↦ 1) = 0 := by
    rw [riemannEntropyDissipationSpeed_def, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hprint : printedRiemannEntropyDissipationBound (fun u : ℝ ↦ u ^ 2 / 2)
      (fun u : ℝ ↦ u ^ 2 / 2) (-1) 1 1 0
      (riemannIntermediateState (fun u : ℝ ↦ u) (-1) 1 1 0) = 1 := by
    rw [printedRiemannEntropyDissipationBound_def, huLR]
    norm_num
  refine ⟨convexOn_half_sq, hcons, hspeed, hprint, ?_⟩
  rw [hprint, hspeed]
  norm_num

/-- Counterexample (b) to the sign of $+F(u_l) - F(u_r)$ in
`\eqref{eq:entropy dissipation rate estimate}` and `\eqref{eq:entropy estimate}`
(`main.tex:554, 570`): for Burgers' equation $f(u) = u^2/2$ with entropy $U(u) = u^2/2$,
entropy flux $F(u) = u^3/3$, stationary shock $u_l = 1, u_r = -1$, $a_l = -1, a_r = 1$, and exact
entropy shock profile $w(\xi) = \mathbf{1}_{\xi \le 0} - \mathbf{1}_{\xi > 0}$, the exact entropy
dissipation speed is $\sigma^\theta = -2/3$ whereas the printed bound gives $-1/3 > -2/3$. -/
theorem burgersShock_printed_bound_false :
    let f : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let U : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let F : ℝ → ℝ := fun u ↦ u ^ 3 / 3
    let w : ℝ → ℝ := fun ξ ↦ if ξ ≤ 0 then 1 else -1
    ConvexOn ℝ Set.univ U ∧
    (∫ ξ in (-1 : ℝ)..1, w ξ = (1 - (-1 : ℝ)) • riemannIntermediateState f (-1) 1 1 (-1)) ∧
    riemannEntropyDissipationSpeed U F (-1) 1 1 (-1) w = -(2 / 3 : ℝ) ∧
    printedRiemannEntropyDissipationBound U F (-1) 1 1 (-1)
      (riemannIntermediateState f (-1) 1 1 (-1)) = -(1 / 3 : ℝ) ∧
    ¬ (printedRiemannEntropyDissipationBound U F (-1) 1 1 (-1)
      (riemannIntermediateState f (-1) 1 1 (-1)) ≤
      riemannEntropyDissipationSpeed U F (-1) 1 1 (-1) w) := by
  dsimp only
  let w : ℝ → ℝ := fun ξ ↦ if ξ ≤ 0 then 1 else -1
  have huLR : riemannIntermediateState (fun u : ℝ ↦ u ^ 2 / 2) (-1) 1 1 (-1) = 0 := by
    rw [riemannIntermediateState_def]
    norm_num
  have hw_Ioc_left : ∀ ξ ∈ Set.Ioc (-1 : ℝ) 0, w ξ = 1 :=
    fun ξ hξ ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hξ.2 hnot
  have hw_Ioc_right : ∀ ξ ∈ Set.Ioc (0 : ℝ) 1, w ξ = -1 :=
    fun ξ hξ ↦ ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hξ.1)
  have hint_left : ∫ ξ in (-1 : ℝ)..0, w ξ = 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hw_Ioc_left,
      ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const,
      smul_eq_mul]
    norm_num
  have hint_right : ∫ ξ in (0 : ℝ)..1, w ξ = -1 := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hw_Ioc_right,
      ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const,
      smul_eq_mul]
    norm_num
  have hw_int_left : IntervalIntegrable w MeasureTheory.volume (-1) 0 :=
    (intervalIntegrable_const (c := (1 : ℝ))).congr fun ξ hξ ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hξ
      exact (hw_Ioc_left ξ hξ).symm
  have hw_int_right : IntervalIntegrable w MeasureTheory.volume 0 1 :=
    (intervalIntegrable_const (c := (-1 : ℝ))).congr fun ξ hξ ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hξ
      exact (hw_Ioc_right ξ hξ).symm
  have hcons : ∫ ξ in (-1 : ℝ)..1, w ξ =
      (1 - (-1 : ℝ)) • riemannIntermediateState (fun u : ℝ ↦ u ^ 2 / 2) (-1) 1 1 (-1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hw_int_left hw_int_right,
      hint_left, hint_right, huLR]
    norm_num
  have hUw : ∀ ξ : ℝ, w ξ ^ 2 / 2 = 1 / 2 := fun ξ ↦ by
    dsimp [w]
    split_ifs <;> norm_num
  have hspeed : riemannEntropyDissipationSpeed (fun u : ℝ ↦ u ^ 2 / 2)
      (fun u : ℝ ↦ u ^ 3 / 3) (-1) 1 1 (-1) w = -(2 / 3 : ℝ) := by
    rw [riemannEntropyDissipationSpeed_def]
    simp_rw [hUw]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hprint : printedRiemannEntropyDissipationBound (fun u : ℝ ↦ u ^ 2 / 2)
      (fun u : ℝ ↦ u ^ 3 / 3) (-1) 1 1 (-1)
      (riemannIntermediateState (fun u : ℝ ↦ u ^ 2 / 2) (-1) 1 1 (-1)) = -(1 / 3 : ℝ) := by
    rw [printedRiemannEntropyDissipationBound_def, huLR]
    norm_num
  refine ⟨convexOn_half_sq, hcons, hspeed, hprint, ?_⟩
  rw [hprint, hspeed]
  norm_num

end RiemannDissipation

/-! ### 3. Continuous Integral Filters -/

section ContinuousFilters

/-- Integral filter operator $[Ku](x) = \int_\Omega k(x, y) u(y)\,dy$ (`\label{def:filter}`,
`main.tex:595`). -/
noncomputable def integralFilterOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set ℝ) (k : ℝ → ℝ → ℝ) (u : ℝ → E) (x : ℝ) : E :=
  ∫ y in Ω, k x y • u y

theorem integralFilterOp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set ℝ) (k : ℝ → ℝ → ℝ) (u : ℝ → E) (x : ℝ) :
    integralFilterOp Ω k u x = ∫ y in Ω, k x y • u y := rfl

/-- Predicate specifying that $k : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a continuous
integral filter kernel on $\Omega \subseteq \mathbb{R}$ (`\label{def:filter}`, `main.tex:591-599`):
$k \in L^2(\Omega \times \Omega)$ (finite Hilbert–Schmidt norm) and
$\int_\Omega k(x, y)\,dy = 1$ for every $x \in \Omega$. -/
def IsIntegralFilter (Ω : Set ℝ) (k : ℝ → ℝ → ℝ) : Prop :=
  MeasureTheory.MemLp (Function.uncurry k) 2
    ((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)) ∧
  ∀ x ∈ Ω, ∫ y in Ω, k x y = 1

@[simp]
theorem isIntegralFilter_iff (Ω : Set ℝ) (k : ℝ → ℝ → ℝ) :
    IsIntegralFilter Ω k ↔
      MeasureTheory.MemLp (Function.uncurry k) 2
        ((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)) ∧
      ∀ x ∈ Ω, ∫ y in Ω, k x y = 1 := Iff.rfl

/-- An integral filter preserves constant states pointwise on $\Omega$. -/
theorem integralFilterOp_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Set ℝ} {k : ℝ → ℝ → ℝ} (hk : IsIntegralFilter Ω k) (c : E)
    {x : ℝ} (hx : x ∈ Ω) :
    integralFilterOp Ω k (fun _ ↦ c) x = c := by
  rw [integralFilterOp_def, integral_smul_const, hk.2 x hx, one_smul]

/-- Predicate specifying that an integral filter on $\Omega \subseteq \mathbb{R}$ is conservative
(`\label{th:conservative filter}`, `main.tex:603-615`): $\int_\Omega k(x, y)\,dx = 1$ for every
$y \in \Omega$. -/
def IsConservativeIntegralFilter (Ω : Set ℝ) (k : ℝ → ℝ → ℝ) : Prop :=
  IsIntegralFilter Ω k ∧ ∀ y ∈ Ω, ∫ x in Ω, k x y = 1

@[simp]
theorem isConservativeIntegralFilter_iff (Ω : Set ℝ) (k : ℝ → ℝ → ℝ) :
    IsConservativeIntegralFilter Ω k ↔
      IsIntegralFilter Ω k ∧ ∀ y ∈ Ω, ∫ x in Ω, k x y = 1 := Iff.rfl

/-- Mass conservation of conservative integral filters (`\label{th:conservative filter}`,
`main.tex:603-615`): $\int_\Omega [Ku](x)\,dx = \int_\Omega u(x)\,dx$ via Fubini's theorem. -/
theorem integral_integralFilterOp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Set ℝ} (hΩ : MeasurableSet Ω) {k : ℝ → ℝ → ℝ}
    (hcons : IsConservativeIntegralFilter Ω k) {u : ℝ → E}
    (hint : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ k p.1 p.2 • u p.2)
      ((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω))) :
    ∫ x in Ω, integralFilterOp Ω k u x = ∫ y in Ω, u y := by
  simp only [integralFilterOp_def]
  rw [MeasureTheory.integral_integral_swap hint]
  refine MeasureTheory.setIntegral_congr_fun hΩ fun y hy ↦ ?_
  rw [integral_smul_const, hcons.2 y hy, one_smul]

/-- Predicate specifying that an integral filter on $\Omega \subseteq \mathbb{R}$ is positive
(`\label{th:dissipative filter}`, `main.tex:625-629`): $k(x, y) \ge 0$ for all $x, y \in \Omega$. -/
def IsPositiveIntegralFilter (Ω : Set ℝ) (k : ℝ → ℝ → ℝ) : Prop :=
  IsIntegralFilter Ω k ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, 0 ≤ k x y

@[simp]
theorem isPositiveIntegralFilter_iff (Ω : Set ℝ) (k : ℝ → ℝ → ℝ) :
    IsPositiveIntegralFilter Ω k ↔
      IsIntegralFilter Ω k ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, 0 ≤ k x y := Iff.rfl

private lemma integrableOn_kernel_row_of_integral_eq_one {Ω : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hrow : ∀ x ∈ Ω, ∫ y in Ω, k x y = 1) {x : ℝ} (hx : x ∈ Ω) :
    MeasureTheory.IntegrableOn (k x) Ω MeasureTheory.volume := by
  by_contra hnot
  have hzero : ∫ y in Ω, k x y = 0 := MeasureTheory.integral_undef hnot
  linarith [hrow x hx]

/-- Entropy dissipation of positive conservative integral filters (`\label{th:dissipative filter}`,
`main.tex:619-630`): for every convex continuous entropy $U$,
$\int_\Omega U([Ku](x))\,dx \le \int_\Omega U(u(x))\,dx$ via pointwise Jensen's inequality
(`ConvexOn.map_integral_le`) and Fubini's theorem (`MeasureTheory.integral_integral_swap`). -/
theorem integral_entropy_integralFilterOp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Set ℝ} (hΩ : MeasurableSet Ω) {k : ℝ → ℝ → ℝ}
    (hcons : IsConservativeIntegralFilter Ω k) (hpos : IsPositiveIntegralFilter Ω k)
    {U : E → ℝ} (hU : ConvexOn ℝ Set.univ U) (hU_cont : Continuous U) {u : ℝ → E}
    (hu_ker : ∀ x ∈ Ω, MeasureTheory.IntegrableOn (fun y ↦ k x y • u y) Ω MeasureTheory.volume)
    (hUu_ker : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ k p.1 p.2 * U (u p.2))
      ((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)))
    (hUKu : MeasureTheory.IntegrableOn (fun x ↦ U (integralFilterOp Ω k u x)) Ω
      MeasureTheory.volume) :
    ∫ x in Ω, U (integralFilterOp Ω k u x) ≤ ∫ y in Ω, U (u y) := by
  let μΩ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict Ω
  have hpointwise : ∀ᵐ x ∂μΩ,
      U (integralFilterOp Ω k u x) ≤ ∫ y in Ω, k x y * U (u y) := by
    filter_upwards [ae_restrict_mem hΩ, hUu_ker.prod_right_ae] with x hx hx_int
    let w : ℝ → ℝ≥0 := fun y ↦ Real.toNNReal (k x y)
    have hkx_int : MeasureTheory.Integrable (k x) μΩ :=
      integrableOn_kernel_row_of_integral_eq_one hcons.1.2 hx
    have hw_meas : AEMeasurable w μΩ := hkx_int.aemeasurable.real_toNNReal
    have hw_eq : ∀ y ∈ Ω, (w y : ℝ) = k x y := fun y hy ↦
      Real.coe_toNNReal (k x y) (hpos.2 x hx y hy)
    have hw_ae : (fun y ↦ (w y : ℝ)) =ᵐ[μΩ] k x := by
      filter_upwards [ae_restrict_mem hΩ] with y hy
      exact hw_eq y hy
    let μx : MeasureTheory.Measure ℝ := μΩ.withDensity (fun y ↦ (w y : ℝ≥0∞))
    have hμx_univ : μx Set.univ = 1 := by
      rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ]
      have hlint : (∫⁻ y, (w y : ℝ≥0∞) ∂μΩ) = ENNReal.ofReal (∫ y, (w y : ℝ) ∂μΩ) := by
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          (hkx_int.congr hw_ae.symm)
          (Filter.Eventually.of_forall fun y ↦ NNReal.coe_nonneg (w y))]
        simp only [ENNReal.ofReal_coe_nnreal]
      rw [hlint, MeasureTheory.integral_congr_ae hw_ae, hcons.1.2 x hx]
      simp
    have : MeasureTheory.IsProbabilityMeasure μx := ⟨hμx_univ⟩
    have hu_μx : ∫ y, u y ∂μx = integralFilterOp Ω k u x := by
      rw [integral_withDensity_eq_integral_smul₀ hw_meas u, integralFilterOp_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩ] with y hy
      rw [NNReal.smul_def, hw_eq y hy]
    have hUu_μx : ∫ y, U (u y) ∂μx = ∫ y in Ω, k x y * U (u y) := by
      rw [integral_withDensity_eq_integral_smul₀ hw_meas (fun y ↦ U (u y))]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩ] with y hy
      rw [NNReal.smul_def, smul_eq_mul, hw_eq y hy]
    have hfi : MeasureTheory.Integrable u μx := by
      rw [MeasureTheory.integrable_withDensity_iff_integrable_smul₀ hw_meas]
      refine (hu_ker x hx).congr ?_
      filter_upwards [ae_restrict_mem hΩ] with y hy
      rw [NNReal.smul_def, hw_eq y hy]
    have hgi : MeasureTheory.Integrable (U ∘ u) μx := by
      rw [MeasureTheory.integrable_withDensity_iff_integrable_smul₀ hw_meas]
      refine hx_int.congr ?_
      filter_upwards [ae_restrict_mem hΩ] with y hy
      simp only [Function.comp_apply, NNReal.smul_def, smul_eq_mul, hw_eq y hy]
    have hj := hU.map_integral_le hU_cont.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hfi hgi
    change U (∫ y, u y ∂μx) ≤ ∫ y, U (u y) ∂μx at hj
    rwa [hu_μx, hUu_μx] at hj
  have hRHS_int : MeasureTheory.IntegrableOn (fun x ↦ ∫ y in Ω, k x y * U (u y)) Ω
      MeasureTheory.volume :=
    hUu_ker.integral_prod_left
  calc ∫ x in Ω, U (integralFilterOp Ω k u x)
      ≤ ∫ x in Ω, ∫ y in Ω, k x y * U (u y) :=
        MeasureTheory.integral_mono_ae hUKu hRHS_int hpointwise
    _ = ∫ y in Ω, ∫ x in Ω, k x y * U (u y) :=
        MeasureTheory.integral_integral_swap hUu_ker
    _ = ∫ y in Ω, U (u y) := by
        refine MeasureTheory.setIntegral_congr_fun hΩ fun y hy ↦ ?_
        rw [MeasureTheory.integral_mul_const, hcons.2 y hy, one_mul]

end ContinuousFilters

/-! ### 4. Discrete Filters and Filter Generators -/

section DiscreteFilters

/-- Application $(\mathbf{Y}\mathbf{u})_j = \sum_{l=1}^k Y_{j,l} u_l$ of a discrete filter
matrix $\mathbf{Y} \in \mathbb{R}^{k \times k}$ to a cell-average vector $\mathbf{u} \in E^k$
(`main.tex:657`). -/
def discreteFilterApply {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (Y : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → E) (j : Fin k) : E :=
  ∑ l : Fin k, Y j l • u l

theorem discreteFilterApply_def {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (Y : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → E) (j : Fin k) :
    discreteFilterApply Y u j = ∑ l : Fin k, Y j l • u l := rfl

theorem discreteFilterApply_real_eq_mulVec {k : ℕ}
    (Y : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) :
    discreteFilterApply Y u = Y.mulVec u := rfl

/-- Discrete filter predicate (`\label{def:discrete filter}`, `main.tex:635-638`):
each row of $\mathbf{Y} \in \mathbb{R}^{k \times k}$ sums to $1$. -/
def IsDiscreteFilter {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ j : Fin k, ∑ l : Fin k, Y j l = 1

@[simp]
theorem isDiscreteFilter_iff {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) :
    IsDiscreteFilter Y ↔ ∀ j : Fin k, ∑ l : Fin k, Y j l = 1 := Iff.rfl

/-- Constant-state preservation of a discrete filter. -/
theorem discreteFilterApply_const {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    {Y : Matrix (Fin k) (Fin k) ℝ} (hY : IsDiscreteFilter Y) (c : E) (j : Fin k) :
    discreteFilterApply Y (fun _ ↦ c) j = c := by
  rw [discreteFilterApply_def, ← Finset.sum_smul, hY j, one_smul]

/-- Discrete conservative filter predicate (`\label{def:discrete filter}`, `main.tex:639-642`):
$\mathbf{Y}$ is a discrete filter satisfying $\sum_{j=1}^k h_j Y_{j,l} = h_l$ for all $l$. -/
def IsDiscreteConservativeFilter {k : ℕ} (h : Fin k → ℝ) (Y : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  IsDiscreteFilter Y ∧ ∀ l : Fin k, ∑ j : Fin k, h j * Y j l = h l

@[simp]
theorem isDiscreteConservativeFilter_iff {k : ℕ} (h : Fin k → ℝ) (Y : Matrix (Fin k) (Fin k) ℝ) :
    IsDiscreteConservativeFilter h Y ↔
      IsDiscreteFilter Y ∧ ∀ l : Fin k, ∑ j : Fin k, h j * Y j l = h l := Iff.rfl

/-- Discrete mass conservation (`main.tex:660-666`):
$\sum_{j=1}^k h_j (\mathbf{Y}\mathbf{u})_j = \sum_{l=1}^k h_l u_l$. -/
theorem sum_cvWidth_smul_discreteFilterApply_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    {h : Fin k → ℝ} {Y : Matrix (Fin k) (Fin k) ℝ}
    (hcons : IsDiscreteConservativeFilter h Y) (u : Fin k → E) :
    ∑ j : Fin k, h j • discreteFilterApply Y u j = ∑ l : Fin k, h l • u l := by
  simp only [discreteFilterApply_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul, hcons.2 l]

/-- Discrete positive filter predicate (`\label{def:discrete filter}`, `main.tex:643-647`):
$\mathbf{Y}$ is a discrete filter with non-negative entries $Y_{j,l} \ge 0$. -/
def IsDiscretePositiveFilter {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  IsDiscreteFilter Y ∧ ∀ j l : Fin k, 0 ≤ Y j l

@[simp]
theorem isDiscretePositiveFilter_iff {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) :
    IsDiscretePositiveFilter Y ↔
      IsDiscreteFilter Y ∧ ∀ j l : Fin k, 0 ≤ Y j l := Iff.rfl

/-- Entropy dissipation of a discrete positive and conservative filter (`main.tex:670-690`):
for every convex function $U : E \to \mathbb{R}$ and non-negative weights $h_j \ge 0$,
$\sum_{j=1}^k h_j U((\mathbf{Y}\mathbf{u})_j) \le \sum_{l=1}^k h_l U(u_l)$ via discrete Jensen's
inequality (`ConvexOn.map_sum_le`). -/
theorem discreteFilter_dissipative {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    {h : Fin k → ℝ} (hh : ∀ j : Fin k, 0 ≤ h j) {Y : Matrix (Fin k) (Fin k) ℝ}
    (hcons : IsDiscreteConservativeFilter h Y) (hpos : IsDiscretePositiveFilter Y)
    {U : E → ℝ} (hU : ConvexOn ℝ Set.univ U) (u : Fin k → E) :
    ∑ j : Fin k, h j * U (discreteFilterApply Y u j) ≤ ∑ l : Fin k, h l * U (u l) := by
  have hjensen : ∀ j : Fin k, U (discreteFilterApply Y u j) ≤ ∑ l : Fin k, Y j l * U (u l) := by
    intro j
    simpa only [discreteFilterApply_def, smul_eq_mul] using
      hU.map_sum_le (fun l _ ↦ hpos.2 j l) (hpos.1 j) (fun _ _ ↦ Set.mem_univ _)
  calc ∑ j : Fin k, h j * U (discreteFilterApply Y u j)
      ≤ ∑ j : Fin k, h j * ∑ l : Fin k, Y j l * U (u l) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hjensen j) (hh j)
    _ = ∑ j : Fin k, ∑ l : Fin k, h j * Y j l * U (u l) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ l : Fin k, (∑ j : Fin k, h j * Y j l) * U (u l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ l : Fin k, h l * U (u l) := by
        refine Finset.sum_congr rfl fun l _ ↦ by rw [hcons.2 l]

/-- Discrete filter generator predicate (`main.tex:695-698`): each row of
$\mathbf{G} \in \mathbb{R}^{k \times k}$ sums to $0$. -/
def IsFilterGenerator {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ j : Fin k, ∑ l : Fin k, G j l = 0

@[simp]
theorem isFilterGenerator_iff {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ) :
    IsFilterGenerator G ↔ ∀ j : Fin k, ∑ l : Fin k, G j l = 0 := Iff.rfl

/-- Conservative filter generator predicate (`main.tex:699-702`): $\mathbf{G}$ is a filter
generator satisfying $\sum_{j=1}^k h_j G_{j,l} = 0$ for all $l$. -/
def IsConservativeFilterGenerator {k : ℕ} (h : Fin k → ℝ) (G : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  IsFilterGenerator G ∧ ∀ l : Fin k, ∑ j : Fin k, h j * G j l = 0

@[simp]
theorem isConservativeFilterGenerator_iff {k : ℕ} (h : Fin k → ℝ) (G : Matrix (Fin k) (Fin k) ℝ) :
    IsConservativeFilterGenerator h G ↔
      IsFilterGenerator G ∧ ∀ l : Fin k, ∑ j : Fin k, h j * G j l = 0 := Iff.rfl

/-- Positive filter generator predicate (`main.tex:703-707`): $\mathbf{G}$ is a filter generator
with non-negative off-diagonal entries $G_{j,l} \ge 0$ for all $j \neq l$. -/
def IsPositiveFilterGenerator {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  IsFilterGenerator G ∧ ∀ j l : Fin k, j ≠ l → 0 ≤ G j l

@[simp]
theorem isPositiveFilterGenerator_iff {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ) :
    IsPositiveFilterGenerator G ↔
      IsFilterGenerator G ∧ ∀ j l : Fin k, j ≠ l → 0 ≤ G j l := Iff.rfl

/-- Forward Euler step $\mathbf{Y} = \mathbf{I} + \Delta t\,\mathbf{G}$ of a filter generator
is a discrete filter (`\label{th:generators and filters}`, `main.tex:711-722`). -/
theorem isDiscreteFilter_one_add_smul {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ}
    (hG : IsFilterGenerator G) (dt : ℝ) :
    IsDiscreteFilter ((1 : Matrix (Fin k) (Fin k) ℝ) + dt • G) := by
  intro j
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, hG j, mul_zero, add_zero]

/-- Forward Euler step $\mathbf{Y} = \mathbf{I} + \Delta t\,\mathbf{G}$ of a conservative filter
generator is a discrete conservative filter (`\label{th:generators and filters}`,
`main.tex:713-715`). -/
theorem generator_one_add_smul_conservative {k : ℕ} {h : Fin k → ℝ}
    {G : Matrix (Fin k) (Fin k) ℝ} (hcons : IsConservativeFilterGenerator h G) (dt : ℝ) :
    IsDiscreteConservativeFilter h ((1 : Matrix (Fin k) (Fin k) ℝ) + dt • G) := by
  refine ⟨isDiscreteFilter_one_add_smul hcons.1 dt, fun l ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcol : ∑ j : Fin k, h j * (dt * G j l) = 0 := by
    have hfactor : ∑ j : Fin k, h j * (dt * G j l) = dt * ∑ j : Fin k, h j * G j l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor, hcons.2 l, mul_zero]
  rw [hcol, add_zero]

/-- Forward Euler step $\mathbf{Y} = \mathbf{I} + \Delta t\,\mathbf{G}$ of a positive filter
generator is a discrete positive filter whenever $0 \le \Delta t$ and
$\forall l, \Delta t |G_{l,l}| \le 1$ (`\label{th:generators and filters}`,
`main.tex:716-720`). -/
theorem generator_one_add_smul_positive {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ}
    (hpos : IsPositiveFilterGenerator G) {dt : ℝ} (hdt : 0 ≤ dt)
    (hcfl : ∀ l : Fin k, dt * |G l l| ≤ 1) :
    IsDiscretePositiveFilter ((1 : Matrix (Fin k) (Fin k) ℝ) + dt • G) := by
  refine ⟨isDiscreteFilter_one_add_smul hpos.1 dt, fun j l ↦ ?_⟩
  by_cases hjl : j = l
  · subst hjl
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
    have habs := neg_abs_le (G j j)
    have hmul : dt * (-|G j j|) ≤ dt * G j j := mul_le_mul_of_nonneg_left habs hdt
    linarith [hcfl j]
  · simp only [Matrix.add_apply, Matrix.one_apply_ne hjl, zero_add, Matrix.smul_apply,
      smul_eq_mul]
    exact mul_nonneg hdt (hpos.2 j l hjl)

/-- Corollary of `generator_one_add_smul_positive` stated directly with
$\Delta t \max_l |G_{l,l}| \le 1$ for non-empty index sets (`main.tex:716`). -/
theorem generator_one_add_smul_positive_of_sup_le {k : ℕ} [NeZero k]
    {G : Matrix (Fin k) (Fin k) ℝ} (hpos : IsPositiveFilterGenerator G)
    {dt : ℝ} (hdt : 0 ≤ dt)
    (hcfl : dt * Finset.univ.sup' Finset.univ_nonempty (fun l : Fin k ↦ |G l l|) ≤ 1) :
    IsDiscretePositiveFilter ((1 : Matrix (Fin k) (Fin k) ℝ) + dt • G) := by
  refine generator_one_add_smul_positive hpos hdt fun l ↦ ?_
  have hle : |G l l| ≤ Finset.univ.sup' Finset.univ_nonempty (fun m : Fin k ↦ |G m m|) :=
    Finset.le_sup' (fun m : Fin k ↦ |G m m|) (Finset.mem_univ l)
  exact (mul_le_mul_of_nonneg_left hle hdt).trans hcfl

/-- Combined entropy dissipation for the forward Euler step
$\mathbf{Y} = \mathbf{I} + \Delta t\,\mathbf{G}$ generated by a conservative and positive
filter generator under the step-size bound $\forall l, \Delta t |G_{l,l}| \le 1$. -/
theorem generator_one_add_smul_dissipative {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    {h : Fin k → ℝ} (hh : ∀ j : Fin k, 0 ≤ h j) {G : Matrix (Fin k) (Fin k) ℝ}
    (hcons : IsConservativeFilterGenerator h G) (hpos : IsPositiveFilterGenerator G)
    {dt : ℝ} (hdt : 0 ≤ dt) (hcfl : ∀ l : Fin k, dt * |G l l| ≤ 1)
    {U : E → ℝ} (hU : ConvexOn ℝ Set.univ U) (u : Fin k → E) :
    ∑ j : Fin k, h j * U (discreteFilterApply ((1 : Matrix (Fin k) (Fin k) ℝ) + dt • G) u j) ≤
      ∑ l : Fin k, h l * U (u l) :=
  discreteFilter_dissipative hh (generator_one_add_smul_conservative hcons dt)
    (generator_one_add_smul_positive hpos hdt hcfl) hU u

end DiscreteFilters

end Papers.arxiv_2502_07055
