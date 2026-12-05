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
public import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral
public import Papers.arxiv_2505_22589.EllipticAmplitude
public import Papers.arxiv_2505_22589.GeneralizedRicciFlow
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Exact $\mathrm{O}(4)$ Dual Elliptic Solution and Pullback to $\mathrm{dual}\text{-}\mathbb{S}^3$

This module formalizes Section 3.1 (equations (3.16)–(3.23)) of Bychkov and Litvinov, *On dual
regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models* (`arXiv:2505.22589v2`), proved under
standard Lean axioms:

1. **Elliptic target-space solution**: `o4DualM`, `o4DualZ`, `o4DualPhi`, `o4DualF`, and
   `o4DualEllipticMetric`, together with its Buscher T-duality `o4Dual_buscherTDuality` to
   `o4DualTDualMetric` and `o4DualTDualBField`.
2. **Coordinate pullback to $\mathrm{dual}\text{-}\mathbb{S}^3$**: the real-analytic change of
   coordinates `o4DualCoordMap`, the deformed metric `dualS3Metric` / `dualS3MetricScaled` and
   Kalb-Ramond 2-form `dualS3BField` / `dualS3BFieldScaled`, the differential pullback theorem
   `o4Dual_coord_pullback`, and closedness/time-independence of the gauge difference
   `o4ExactGaugeBField` (`hForm_o4ExactGaugeBField`).
3. **Ultraviolet asymptotics**: `tendsto_o4DualPhi_atBot` showing $\phi(t) \to 1$ as
   $t \to -\infty$.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Filter Matrix Set
open scoped Topology

private lemma hasDerivAt_tan_of_ne_zero {α : ℝ} (hc : Real.cos α ≠ 0) :
    HasDerivAt Real.tan (1 / Real.cos α ^ 2) α := by
  rw [funext Real.tan_eq_sin_div_cos]
  refine ((Real.hasDerivAt_sin α).div (Real.hasDerivAt_cos α) hc).congr_deriv ?_
  have hsc := Real.sin_sq_add_cos_sq α
  field_simp [hc]; linarith [hsc]

private lemma hasDerivAt_sin_sq (α : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2) (2 * Real.sin α * Real.cos α) α := by
  convert (Real.hasDerivAt_sin α).mul (Real.hasDerivAt_sin α) using 1
  · ext s; simp [sq]
  · ring

private lemma hasDerivAt_two_mul_arsinh_comp {f : ℝ → ℝ} {f' s : ℝ}
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r ↦ 2 * Real.arsinh (f r)) (2 * f' / √(1 + f s ^ 2)) s := by
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using (hf.arsinh.const_mul 2)

/-! ### 1. Exact $\mathrm{O}(4)$ Dual Solution & Pullback to $\mathrm{dual}\text{-}\mathbb{S}^3$ -/

/-- Elliptic parameter $m(t) = -1 / \sinh^2(t / 2)$ for the $\mathrm{O}(4)$ dual solution
(eq. (3.18)). -/
def o4DualM (t : ℝ) : ℝ := -1 / Real.sinh (t / 2) ^ 2

theorem o4DualM_def (t : ℝ) : o4DualM t = -1 / Real.sinh (t / 2) ^ 2 := by rfl

@[simp] theorem o4DualM_apply (t : ℝ) : o4DualM t = -1 / Real.sinh (t / 2) ^ 2 := by rfl

/-- Positivity/sign lemma: `o4DualM t < 0` for all $t \neq 0$. -/
theorem o4DualM_neg {t : ℝ} (ht : t ≠ 0) : o4DualM t < 0 := by
  rw [o4DualM_apply, neg_div, neg_lt_zero]
  exact div_pos one_pos (sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr (div_ne_zero ht two_ne_zero)))

/-- Rescaled elliptic coordinate $z(x_2, t) = 2 K(m(t)) x_2 / \pi$ (eq. (3.18)). -/
def o4DualZ (t x₂ : ℝ) : ℝ := 2 * TauCeti.Real.ellipticKParam (o4DualM t) * x₂ / Real.pi

theorem o4DualZ_def (t x₂ : ℝ) :
    o4DualZ t x₂ = 2 * TauCeti.Real.ellipticKParam (o4DualM t) * x₂ / Real.pi := by rfl

@[simp] theorem o4DualZ_apply (t x₂ : ℝ) :
    o4DualZ t x₂ = 2 * TauCeti.Real.ellipticKParam (o4DualM t) * x₂ / Real.pi := by rfl

/-- Metric coefficient $\phi(t) = -(2 K(m(t)) / \pi)^2 \coth(t / 2)$ (eq. (3.17)). -/
def o4DualPhi (t : ℝ) : ℝ :=
  -(2 * TauCeti.Real.ellipticKParam (o4DualM t) / Real.pi) ^ 2 *
    (Real.cosh (t / 2) / Real.sinh (t / 2))

theorem o4DualPhi_def (t : ℝ) :
    o4DualPhi t = -(2 * TauCeti.Real.ellipticKParam (o4DualM t) / Real.pi) ^ 2 *
      (Real.cosh (t / 2) / Real.sinh (t / 2)) := by rfl

@[simp] theorem o4DualPhi_apply (t : ℝ) :
    o4DualPhi t = -(2 * TauCeti.Real.ellipticKParam (o4DualM t) / Real.pi) ^ 2 *
      (Real.cosh (t / 2) / Real.sinh (t / 2)) := by rfl

/-- Elliptic function $F(x_2 \mid t) = -t / 2 + y(m(t), z(x_2, t))$ (eq. (3.17)). -/
def o4DualF (t x₂ : ℝ) : ℝ := -t / 2 + imaginaryJacobiAm (o4DualM t) (o4DualZ t x₂)

theorem o4DualF_def (t x₂ : ℝ) :
    o4DualF t x₂ = -t / 2 + imaginaryJacobiAm (o4DualM t) (o4DualZ t x₂) := by rfl

@[simp] theorem o4DualF_apply (t x₂ : ℝ) :
    o4DualF t x₂ = -t / 2 + imaginaryJacobiAm (o4DualM t) (o4DualZ t x₂) := by rfl

/-- Exact $\mathrm{O}(4)$ dual-regime target-space metric $G_{\mu\nu}$ (eq. (3.16)). -/
def o4DualEllipticMetric (t : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let F := o4DualF t (x 1)
  let cF := (Real.cosh F / Real.sinh F : ℂ)
  let shF := (Real.sinh F : ℂ)
  let ch1 := (Real.cosh (x 0) : ℂ)
  let sh1 := (Real.sinh (x 0) : ℂ)
  !![cF - ch1 / shF, 0, -(Complex.I * sh1 / shF);
     0, (o4DualPhi t : ℂ), 0;
     -(Complex.I * sh1 / shF), 0, cF + ch1 / shF]

theorem o4DualEllipticMetric_def (t : ℝ) (x : Fin 3 → ℝ) :
    o4DualEllipticMetric t x =
      let F := o4DualF t (x 1)
      let cF := (Real.cosh F / Real.sinh F : ℂ)
      let shF := (Real.sinh F : ℂ)
      let ch1 := (Real.cosh (x 0) : ℂ)
      let sh1 := (Real.sinh (x 0) : ℂ)
      !![cF - ch1 / shF, 0, -(Complex.I * sh1 / shF);
         0, (o4DualPhi t : ℂ), 0;
         -(Complex.I * sh1 / shF), 0, cF + ch1 / shF] := by rfl

@[simp] theorem o4DualEllipticMetric_apply (t : ℝ) (x : Fin 3 → ℝ) (mu nu : Fin 3) :
    o4DualEllipticMetric t x mu nu =
      let F := o4DualF t (x 1)
      let cF := (Real.cosh F / Real.sinh F : ℂ)
      let shF := (Real.sinh F : ℂ)
      let ch1 := (Real.cosh (x 0) : ℂ)
      let sh1 := (Real.sinh (x 0) : ℂ)
      (!![cF - ch1 / shF, 0, -(Complex.I * sh1 / shF);
          0, (o4DualPhi t : ℂ), 0;
          -(Complex.I * sh1 / shF), 0, cF + ch1 / shF] : Matrix (Fin 3) (Fin 3) ℂ) mu nu := by
  rfl

/-- T-dual $\mathrm{O}(4)$ metric in $(x_1, x_2, x_3)$ coordinates (eq. (3.19)). -/
def o4DualTDualMetric (t : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let F := o4DualF t (x 1)
  let w := (Real.sinh F / (Real.cosh F + Real.cosh (x 0)) : ℂ)
  Matrix.diagonal ![w, (o4DualPhi t : ℂ), w]

theorem o4DualTDualMetric_def (t : ℝ) (x : Fin 3 → ℝ) :
    o4DualTDualMetric t x =
      let F := o4DualF t (x 1)
      let w := (Real.sinh F / (Real.cosh F + Real.cosh (x 0)) : ℂ)
      Matrix.diagonal ![w, (o4DualPhi t : ℂ), w] := by rfl

@[simp] theorem o4DualTDualMetric_apply (t : ℝ) (x : Fin 3 → ℝ) (mu nu : Fin 3) :
    o4DualTDualMetric t x mu nu =
      let F := o4DualF t (x 1)
      let w := (Real.sinh F / (Real.cosh F + Real.cosh (x 0)) : ℂ)
      Matrix.diagonal ![w, (o4DualPhi t : ℂ), w] mu nu := by rfl

/-- T-dual $\mathrm{O}(4)$ Kalb-Ramond 2-form $B$-field in $(x_1, x_2, x_3)$ (eq. (3.19)). -/
def o4DualTDualBField (t : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let b := Complex.I * (Real.sinh (x 0) / (Real.cosh (o4DualF t (x 1)) + Real.cosh (x 0)) : ℂ)
  !![0, 0, b; 0, 0, 0; -b, 0, 0]

theorem o4DualTDualBField_def (t : ℝ) (x : Fin 3 → ℝ) :
    o4DualTDualBField t x =
      let b := Complex.I *
        (Real.sinh (x 0) / (Real.cosh (o4DualF t (x 1)) + Real.cosh (x 0)) : ℂ)
      !![0, 0, b; 0, 0, 0; -b, 0, 0] := by rfl

@[simp] theorem o4DualTDualBField_apply (t : ℝ) (x : Fin 3 → ℝ) (mu nu : Fin 3) :
    o4DualTDualBField t x mu nu =
      let b := Complex.I *
        (Real.sinh (x 0) / (Real.cosh (o4DualF t (x 1)) + Real.cosh (x 0)) : ℂ)
      (!![0, 0, b; 0, 0, 0; -b, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) mu nu := by rfl

/-- **Buscher T-duality of the $\mathrm{O}(4)$ elliptic solution** along the isometric coordinate
$x_3$ (`i₀ = 2`) on the regular locus where $\sinh F \neq 0$ and $\cosh F + \cosh x_1 \neq 0$
(eq. (3.19)). -/
theorem o4Dual_buscherTDuality {t : ℝ} {x : Fin 3 → ℝ}
    (hshF : Real.sinh (o4DualF t (x 1)) ≠ 0)
    (hden : Real.cosh (o4DualF t (x 1)) + Real.cosh (x 0) ≠ 0) :
    buscherTDuality 2 (o4DualEllipticMetric t x) 0 =
      (o4DualTDualMetric t x, o4DualTDualBField t x) := by
  have hblk := buscherTDuality_ellipticBlock (j₀ := (0 : Fin 3)) (i₀ := (2 : Fin 3)) (by decide)
    (G := o4DualEllipticMetric t x) (B := 0) hshF hden rfl rfl rfl
    (fun mu hm0 hm2 ↦ by fin_cases mu <;> simp_all [o4DualEllipticMetric_apply])
    (fun _ ↦ rfl)
  ext mu nu
  · rw [buscherTDuality_fst, (hblk mu nu).1]; fin_cases mu <;> fin_cases nu <;> rfl
  · rw [buscherTDuality_snd, (hblk mu nu).2]; fin_cases mu <;> fin_cases nu <;> rfl

/-- Real-analytic coordinate change $(\theta_1, \theta_2, \chi) \mapsto (x_1, x_2, x_3)$ from eq.
(3.20) with $\kappa = -\tanh(t / 2)$: $\sinh(x_1 / 2) = \tan\theta_2$,
$\tanh(t / 4 - y / 2) = \tanh(t / 2) \sin^2\theta_1$, and $x_3 = 2\chi$. -/
def o4DualCoordMap (t : ℝ) (θ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let k := 1 / √(1 - o4DualM t)
  let y := t / 2 - 2 * Real.artanh (Real.tanh (t / 2) * Real.sin (θ 0) ^ 2)
  let z := k * TauCeti.Real.legendreF (-Real.arcsin (Real.tanh y / k)) k
  ![2 * Real.arsinh (Real.tan (θ 1)),
    Real.pi / (2 * TauCeti.Real.ellipticKParam (o4DualM t)) * z, 2 * θ 2]

theorem o4DualCoordMap_def (t : ℝ) (θ : Fin 3 → ℝ) :
    o4DualCoordMap t θ =
      let k := 1 / √(1 - o4DualM t)
      let y := t / 2 - 2 * Real.artanh (Real.tanh (t / 2) * Real.sin (θ 0) ^ 2)
      let z := k * TauCeti.Real.legendreF (-Real.arcsin (Real.tanh y / k)) k
      ![2 * Real.arsinh (Real.tan (θ 1)),
        Real.pi / (2 * TauCeti.Real.ellipticKParam (o4DualM t)) * z, 2 * θ 2] := by rfl

@[simp] theorem o4DualCoordMap_apply (t : ℝ) (θ : Fin 3 → ℝ) (i : Fin 3) :
    o4DualCoordMap t θ i =
      let k := 1 / √(1 - o4DualM t)
      let y := t / 2 - 2 * Real.artanh (Real.tanh (t / 2) * Real.sin (θ 0) ^ 2)
      let z := k * TauCeti.Real.legendreF (-Real.arcsin (Real.tanh y / k)) k
      (![2 * Real.arsinh (Real.tan (θ 1)),
        Real.pi / (2 * TauCeti.Real.ellipticKParam (o4DualM t)) * z, 2 * θ 2] : Fin 3 → ℝ) i := by
  rfl

/-- Deformed $\mathrm{dual}\text{-}\mathbb{S}^3$ metric $ds^2_{\mathrm{dual}\text{-}\mathbb{S}^3}$
in $(\theta_1, \theta_2, \chi)$ (eq. (3.23)). -/
def dualS3Metric (κ : ℝ) (θ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let s1 := Real.sin (θ 0) ^ 2
  let s2 := Real.sin (θ 1) ^ 2
  let c2 := Real.cos (θ 1) ^ 2
  Matrix.diagonal
    ![(κ / (1 - κ ^ 2 * s1) : ℂ), (κ * s1 / (1 - κ ^ 2 * s1 ^ 2 * s2) : ℂ),
      (κ * s1 * c2 / (1 - κ ^ 2 * s1 ^ 2 * s2) : ℂ)]

theorem dualS3Metric_def (κ : ℝ) (θ : Fin 3 → ℝ) :
    dualS3Metric κ θ =
      let s1 := Real.sin (θ 0) ^ 2
      let s2 := Real.sin (θ 1) ^ 2
      let c2 := Real.cos (θ 1) ^ 2
      Matrix.diagonal
        ![(κ / (1 - κ ^ 2 * s1) : ℂ), (κ * s1 / (1 - κ ^ 2 * s1 ^ 2 * s2) : ℂ),
          (κ * s1 * c2 / (1 - κ ^ 2 * s1 ^ 2 * s2) : ℂ)] := by rfl

@[simp] theorem dualS3Metric_apply (κ : ℝ) (θ : Fin 3 → ℝ) (mu nu : Fin 3) :
    dualS3Metric κ θ mu nu =
      let s1 := Real.sin (θ 0) ^ 2
      let s2 := Real.sin (θ 1) ^ 2
      let c2 := Real.cos (θ 1) ^ 2
      Matrix.diagonal
        ![(κ / (1 - κ ^ 2 * s1) : ℂ), (κ * s1 / (1 - κ ^ 2 * s1 ^ 2 * s2) : ℂ),
          (κ * s1 * c2 / (1 - κ ^ 2 * s1 ^ 2 * s2) : ℂ)] mu nu := by rfl

/-- Exact differential pullback target metric $4\,ds^2_{\mathrm{dual}\text{-}\mathbb{S}^3}$ in
$(\theta_1, \theta_2, \chi)$ (eqs. (3.21), (3.23)). -/
def dualS3MetricScaled (κ : ℝ) (θ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (4 : ℂ) • dualS3Metric κ θ

theorem dualS3MetricScaled_def (κ : ℝ) (θ : Fin 3 → ℝ) :
    dualS3MetricScaled κ θ = (4 : ℂ) • dualS3Metric κ θ := by rfl

@[simp] theorem dualS3MetricScaled_apply (κ : ℝ) (θ : Fin 3 → ℝ) (mu nu : Fin 3) :
    dualS3MetricScaled κ θ mu nu = 4 * dualS3Metric κ θ mu nu := by rfl

/-- Deformed $\mathrm{dual}\text{-}\mathbb{S}^3$ Kalb-Ramond 2-form
$B_{\mathrm{dual}\text{-}\mathbb{S}^3}$ in $(\theta_1, \theta_2, \chi)$ (eq. (3.23)). -/
def dualS3BField (κ : ℝ) (θ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let b := -(Complex.I * (κ : ℂ) ^ 2 / 2) *
    (Real.sin (θ 0) ^ 4 * Real.sin (2 * θ 1) /
      (1 - κ ^ 2 * Real.sin (θ 0) ^ 4 * Real.sin (θ 1) ^ 2) : ℂ)
  !![0, 0, 0; 0, 0, b; 0, -b, 0]

theorem dualS3BField_def (κ : ℝ) (θ : Fin 3 → ℝ) :
    dualS3BField κ θ =
      let b := -(Complex.I * (κ : ℂ) ^ 2 / 2) *
        (Real.sin (θ 0) ^ 4 * Real.sin (2 * θ 1) /
          (1 - κ ^ 2 * Real.sin (θ 0) ^ 4 * Real.sin (θ 1) ^ 2) : ℂ)
      !![0, 0, 0; 0, 0, b; 0, -b, 0] := by rfl

@[simp] theorem dualS3BField_apply (κ : ℝ) (θ : Fin 3 → ℝ) (mu nu : Fin 3) :
    dualS3BField κ θ mu nu =
      let b := -(Complex.I * (κ : ℂ) ^ 2 / 2) *
        (Real.sin (θ 0) ^ 4 * Real.sin (2 * θ 1) /
          (1 - κ ^ 2 * Real.sin (θ 0) ^ 4 * Real.sin (θ 1) ^ 2) : ℂ)
      (!![0, 0, 0; 0, 0, b; 0, -b, 0] : Matrix (Fin 3) (Fin 3) ℂ) mu nu := by rfl

/-- Physical part of the pulled-back Kalb-Ramond 2-form $4\,B_{\mathrm{dual}\text{-}\mathbb{S}^3}$
(eqs. (3.21), (3.23)). -/
def dualS3BFieldScaled (κ : ℝ) (θ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (4 : ℂ) • dualS3BField κ θ

theorem dualS3BFieldScaled_def (κ : ℝ) (θ : Fin 3 → ℝ) :
    dualS3BFieldScaled κ θ = (4 : ℂ) • dualS3BField κ θ := by rfl

@[simp] theorem dualS3BFieldScaled_apply (κ : ℝ) (θ : Fin 3 → ℝ) (mu nu : Fin 3) :
    dualS3BFieldScaled κ θ mu nu = 4 * dualS3BField κ θ mu nu := by rfl

/-- Closed exact gauge 2-form $4 i \tan\theta_2\, d\theta_2 \wedge d\chi$ appearing in
eq. (3.21). -/
def o4ExactGaugeBField (θ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let b := 4 * Complex.I * (Real.tan (θ 1) : ℂ)
  !![0, 0, 0; 0, 0, b; 0, -b, 0]

theorem o4ExactGaugeBField_def (θ : Fin 3 → ℝ) :
    o4ExactGaugeBField θ =
      let b := 4 * Complex.I * (Real.tan (θ 1) : ℂ)
      !![0, 0, 0; 0, 0, b; 0, -b, 0] := by rfl

@[simp] theorem o4ExactGaugeBField_apply (θ : Fin 3 → ℝ) (mu nu : Fin 3) :
    o4ExactGaugeBField θ mu nu =
      let b := 4 * Complex.I * (Real.tan (θ 1) : ℂ)
      (!![0, 0, 0; 0, 0, b; 0, -b, 0] : Matrix (Fin 3) (Fin 3) ℂ) mu nu := by rfl

/-- The exact gauge term $4 i \tan\theta_2\, d\theta_2 \wedge d\chi$ is closed (`hForm = 0`) and
time-independent, justifying dropping it in eq. (3.23). -/
theorem hForm_o4ExactGaugeBField (t : ℝ) (θ : Fin 3 → ℝ) (lam mu nu : Fin 3) :
    hForm (fun _ y ↦ o4ExactGaugeBField y) t θ lam mu nu = 0 ∧
      deriv (fun _ ↦ o4ExactGaugeBField θ mu nu) t = 0 := by
  refine ⟨hForm_singleWedge_indep (a := (1 : Fin 3)) (b := (2 : Fin 3)) (by decide)
    (fun s ↦ 4 * Complex.I * (Real.tan s : ℂ)) (fun y i j ↦ ?_) t θ lam mu nu, deriv_const t _⟩
  fin_cases i <;> fin_cases j <;> rfl

private lemma o4_pullback_formulas (J : Matrix (Fin 3) (Fin 3) ℂ) (j01 j10 w phi b : ℂ)
    (hJ : J = !![0, j01, 0; j10, 0, 0; 0, 0, 2]) :
    Jᵀ * Matrix.diagonal ![w, phi, w] * J =
        Matrix.diagonal ![j10 * phi * j10, j01 * w * j01, 4 * w] ∧
      Jᵀ * !![0, 0, b; 0, 0, 0; -b, 0, 0] * J =
        !![0, 0, 0; 0, 0, j01 * b * 2; 0, -(j01 * b * 2), 0] := by
  subst hJ
  refine ⟨?_, ?_⟩
  · ext mu nu
    fin_cases mu <;> fin_cases nu <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · ext mu nu
    fin_cases mu <;> fin_cases nu <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    ring

private lemma mat3_skew23_add {a b c : ℂ} (h : a = 4 * b + c) :
    (!![0, 0, 0; 0, 0, a; 0, -a, 0] : Matrix (Fin 3) (Fin 3) ℂ) =
      (4 : ℂ) • !![0, 0, 0; 0, 0, b; 0, -b, 0] + !![0, 0, 0; 0, 0, c; 0, -c, 0] := by
  subst h; ext mu nu; fin_cases mu <;> fin_cases nu <;> simp; ring

/-- **Exact $\mathrm{O}(4)$ coordinate pullback** (`o4Dual_coord_pullback`, eqs. (3.20)–(3.21)):
on the regular open chart `t < 0`, `sin θ₁ ≠ 0`, `cos θ₁ ≠ 0`, `cos θ₂ ≠ 0`, pulling back
`o4DualTDualMetric t` and `o4DualTDualBField t` along `o4DualCoordMap t` with Jacobian
`J a b = ∂(o4DualCoordMap t · a) / ∂θ_b` yields
`dualS3MetricScaled (-tanh (t / 2)) θ = (4 : ℂ) • dualS3Metric (-tanh (t / 2)) θ` and
`dualS3BFieldScaled (-tanh (t / 2)) θ + o4ExactGaugeBField θ` (matching eq. (3.21)). -/
theorem o4Dual_coord_pullback {t : ℝ} (ht : t < 0) {θ : Fin 3 → ℝ}
    (hs1 : Real.sin (θ 0) ≠ 0) (hc1 : Real.cos (θ 0) ≠ 0) (hc2 : Real.cos (θ 1) ≠ 0) :
    let J : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun a b ↦ Complex.ofReal (coordDeriv b (fun y ↦ o4DualCoordMap t y a) θ)
    let x := o4DualCoordMap t θ
    (Real.sinh (o4DualF t (x 1)) ≠ 0 ∧
      Real.cosh (o4DualF t (x 1)) + Real.cosh (x 0) ≠ 0 ∧
      Jᵀ * o4DualTDualMetric t x * J = dualS3MetricScaled (-Real.tanh (t / 2)) θ ∧
      Jᵀ * o4DualTDualBField t x * J =
        dualS3BFieldScaled (-Real.tanh (t / 2)) θ + o4ExactGaugeBField θ) := by
  intro J x
  have ht2 : t / 2 < 0 := by linarith
  set κ := -Real.tanh (t / 2)
  set S1 := Real.sin (θ 0) ^ 2
  have hS1_pos : 0 < S1 := sq_pos_of_ne_zero hs1
  have hS1_lt : S1 < 1 := by
    have hC1 : 0 < Real.cos (θ 0) ^ 2 := sq_pos_of_ne_zero hc1
    dsimp only [S1]; linarith [Real.sin_sq_add_cos_sq (θ 0)]
  have hκ_pos : 0 < κ := by dsimp only [κ]; rw [neg_pos, Real.tanh_neg_iff]; exact ht2
  have hκ_lt : κ < 1 := by dsimp only [κ]; linarith [Real.neg_one_lt_tanh (t / 2)]
  obtain ⟨hF_eval, g', hg', hg'_sq⟩ := ellipticInvCoordAux_eval_and_deriv ht2 hS1_pos hS1_lt
  have hF_val : o4DualF t (x 1) = 2 * Real.artanh (κ * S1) := by
    have hx1 : x 1 = ellipticInvCoordAux (t / 2) S1 := by
      simp [x, o4DualCoordMap_apply, ellipticInvCoordAux_apply, o4DualM_apply, S1]
    rw [o4DualF_apply, o4DualZ_apply, o4DualM_apply, hx1]; linarith [hF_eval]
  have hκS1_pos : 0 < κ * S1 := mul_pos hκ_pos hS1_pos
  have hκS1_lt : κ * S1 < 1 := by nlinarith
  have hF_tanh : Real.tanh (o4DualF t (x 1) / 2) = κ * S1 := by
    rw [hF_val, show 2 * Real.artanh (κ * S1) / 2 = Real.artanh (κ * S1) by ring]
    exact Real.tanh_artanh ⟨by linarith, hκS1_lt⟩
  obtain ⟨hshF_ne, hden_ne, hw_eq, hfib_g, hfib_b⟩ :=
    tanFiber_identities hF_tanh hκS1_pos hκS1_lt hc2
  have hx0 : x 0 = 2 * Real.arsinh (Real.tan (θ 1)) := by simp [x, o4DualCoordMap_apply]
  rw [← hx0] at hden_ne hw_eq hfib_g hfib_b
  set j01 : ℝ := 2 / (√(1 + Real.tan (θ 1) ^ 2) * Real.cos (θ 1) ^ 2)
  set j10 : ℝ := g' * (2 * Real.sin (θ 0) * Real.cos (θ 0))
  have hJ01 : coordDeriv 1 (fun y ↦ o4DualCoordMap t y 0) θ = j01 := by
    rw [coordDeriv_apply]
    have hfun : (fun s : ℝ ↦ o4DualCoordMap t (Function.update θ 1 s) 0) =
        fun s : ℝ ↦ 2 * Real.arsinh (Real.tan s) := by ext s; simp [o4DualCoordMap_apply]
    rw [hfun, (hasDerivAt_two_mul_arsinh_comp (hasDerivAt_tan_of_ne_zero hc2)).deriv]
    dsimp only [j01]; ring
  have hJ10 : coordDeriv 0 (fun y ↦ o4DualCoordMap t y 1) θ = j10 := by
    rw [coordDeriv_apply]
    have hfun : (fun s : ℝ ↦ o4DualCoordMap t (Function.update θ 0 s) 1) =
        fun s : ℝ ↦ ellipticInvCoordAux (t / 2) (Real.sin s ^ 2) := by
      ext s; simp [o4DualCoordMap_apply, ellipticInvCoordAux_apply, o4DualM_apply]
    rw [hfun]; exact (hg'.comp (θ 0) (hasDerivAt_sin_sq (θ 0))).deriv
  have hJ22 : coordDeriv 2 (fun y ↦ o4DualCoordMap t y 2) θ = 2 := by
    rw [coordDeriv_apply]
    have hfun : (fun s : ℝ ↦ o4DualCoordMap t (Function.update θ 2 s) 2) = fun s ↦ 2 * s := by
      ext s; simp [o4DualCoordMap_apply]
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 (θ 2) := by
      simpa using (hasDerivAt_id (θ 2)).const_mul (2 : ℝ)
    exact hd.deriv
  have hJ_eq : J = !![(0 : ℂ), (j01 : ℂ), 0; (j10 : ℂ), 0, 0; 0, 0, 2] := by
    ext a b; dsimp only [J, Matrix.of_apply]; fin_cases a <;> fin_cases b
    · simpa using congrArg Complex.ofReal (coordDeriv_of_indep (0 : Fin 3)
        (fun y ↦ o4DualCoordMap t y 0) θ fun _ ↦ by simp [o4DualCoordMap_apply])
    · simpa using congrArg Complex.ofReal hJ01
    · simpa using congrArg Complex.ofReal (coordDeriv_of_indep (2 : Fin 3)
        (fun y ↦ o4DualCoordMap t y 0) θ fun _ ↦ by simp [o4DualCoordMap_apply])
    · simpa using congrArg Complex.ofReal hJ10
    · simpa using congrArg Complex.ofReal (coordDeriv_of_indep (1 : Fin 3)
        (fun y ↦ o4DualCoordMap t y 1) θ fun _ ↦ by simp [o4DualCoordMap_apply])
    · simpa using congrArg Complex.ofReal (coordDeriv_of_indep (2 : Fin 3)
        (fun y ↦ o4DualCoordMap t y 1) θ fun _ ↦ by simp [o4DualCoordMap_apply])
    · simpa using congrArg Complex.ofReal (coordDeriv_of_indep (0 : Fin 3)
        (fun y ↦ o4DualCoordMap t y 2) θ fun _ ↦ by simp [o4DualCoordMap_apply])
    · simpa using congrArg Complex.ofReal (coordDeriv_of_indep (1 : Fin 3)
        (fun y ↦ o4DualCoordMap t y 2) θ fun _ ↦ by simp [o4DualCoordMap_apply])
    · (conv_rhs => simp); exact_mod_cast hJ22
  obtain ⟨hpull_g, hpull_b⟩ := o4_pullback_formulas J (j01 : ℂ) (j10 : ℂ)
    (Real.sinh (o4DualF t (x 1)) / (Real.cosh (o4DualF t (x 1)) + Real.cosh (x 0)) : ℂ)
    (o4DualPhi t : ℂ)
    (Complex.I * (Real.sinh (x 0) / (Real.cosh (o4DualF t (x 1)) + Real.cosh (x 0)) : ℂ)) hJ_eq
  have hphi_00 : j10 * o4DualPhi t * j10 = 4 * (κ / (1 - κ ^ 2 * S1)) := by
    have hphi_eq : o4DualPhi t * g' ^ 2 = κ / (S1 * (1 - S1) * (1 - κ ^ 2 * S1)) := by
      change -(2 * TauCeti.Real.ellipticKParam (-1 / Real.sinh (t / 2) ^ 2) / Real.pi) ^ 2 *
          (Real.cosh (t / 2) / Real.sinh (t / 2)) * g' ^ 2 =
        -Real.tanh (t / 2) / (S1 * (1 - S1) * (1 - (-Real.tanh (t / 2)) ^ 2 * S1))
      exact hg'_sq
    have hC1_eq : Real.cos (θ 0) ^ 2 = 1 - S1 := by
      dsimp only [S1]; linarith [Real.sin_sq_add_cos_sq (θ 0)]
    have h1S1 : 1 - S1 ≠ 0 := (sub_pos.mpr hS1_lt).ne'
    have h1κS1 : 1 - κ ^ 2 * S1 ≠ 0 := by nlinarith
    calc
      j10 * o4DualPhi t * j10 = (o4DualPhi t * g' ^ 2) * (4 * S1 * Real.cos (θ 0) ^ 2) := by
        dsimp only [j10, S1]; ring
      _ = (κ / (S1 * (1 - S1) * (1 - κ ^ 2 * S1))) * (4 * S1 * (1 - S1)) := by
        rw [hphi_eq, hC1_eq]
      _ = 4 * (κ / (1 - κ ^ 2 * S1)) := by field_simp [hS1_pos.ne', h1S1, h1κS1]
  have hg11_val : j01 * (Real.sinh (o4DualF t (x 1)) /
      (Real.cosh (o4DualF t (x 1)) + Real.cosh (x 0))) * j01 =
      4 * (κ * S1 / (1 - κ ^ 2 * S1 ^ 2 * Real.sin (θ 1) ^ 2)) := by
    rw [mul_right_comm j01 _ j01, ← sq]; dsimp only [j01]; rw [hfib_g]; ring
  have hg22_val : 4 * (Real.sinh (o4DualF t (x 1)) /
      (Real.cosh (o4DualF t (x 1)) + Real.cosh (x 0))) =
      4 * (κ * S1 * Real.cos (θ 1) ^ 2 / (1 - κ ^ 2 * S1 ^ 2 * Real.sin (θ 1) ^ 2)) := by
    rw [hw_eq]; ring
  have hb_eq : (j01 : ℂ) * (Complex.I * ((Real.sinh (x 0) : ℂ) /
        ((Real.cosh (o4DualF t (x 1)) : ℂ) + (Real.cosh (x 0) : ℂ)))) * 2 =
      4 * (-(Complex.I * (κ : ℂ) ^ 2 / 2) *
        (Real.sin (θ 0) ^ 4 * Real.sin (2 * θ 1) /
          (1 - κ ^ 2 * Real.sin (θ 0) ^ 4 * Real.sin (θ 1) ^ 2) : ℂ)) +
        4 * Complex.I * (Real.tan (θ 1) : ℂ) := by
    have hb_c : (j01 : ℂ) * (Complex.I * ((Real.sinh (x 0) : ℂ) /
          ((Real.cosh (o4DualF t (x 1)) : ℂ) + (Real.cosh (x 0) : ℂ)))) * (2 : ℂ) =
        Complex.I * ((j01 *
          (Real.sinh (x 0) / (Real.cosh (o4DualF t (x 1)) + Real.cosh (x 0))) * 2 : ℝ) : ℂ) :=
      by push_cast; ring
    rw [hb_c]; dsimp only [j01]; rw [hfib_b]
    have hS1_4 : S1 ^ 2 = Real.sin (θ 0) ^ 4 := by dsimp only [S1]; ring
    rw [show (κ * S1) ^ 2 = κ ^ 2 * S1 ^ 2 by ring, hS1_4]; push_cast; ring
  refine ⟨hshF_ne, hden_ne, ?_, ?_⟩
  · rw [o4DualTDualMetric_def, hpull_g, dualS3MetricScaled_def, dualS3Metric_def,
      ← Matrix.diagonal_smul]
    congr 1; ext i; fin_cases i
    · have hc : (j10 * o4DualPhi t * j10 : ℂ) = 4 * (κ / (1 - κ ^ 2 * S1) : ℂ) := by
        exact_mod_cast hphi_00
      simpa [S1] using hc
    · have hc : (j01 * (Real.sinh (o4DualF t (x 1)) /
            (Real.cosh (o4DualF t (x 1)) + Real.cosh (x 0))) * j01 : ℂ) =
          4 * (κ * S1 / (1 - κ ^ 2 * S1 ^ 2 * Real.sin (θ 1) ^ 2) : ℂ) := by
        exact_mod_cast hg11_val
      simpa [S1] using hc
    · have hc : (4 * (Real.sinh (o4DualF t (x 1)) /
            (Real.cosh (o4DualF t (x 1)) + Real.cosh (x 0))) : ℂ) =
          4 * (κ * S1 * Real.cos (θ 1) ^ 2 / (1 - κ ^ 2 * S1 ^ 2 * Real.sin (θ 1) ^ 2) : ℂ) := by
        exact_mod_cast hg22_val
      simpa [S1] using hc
  · rw [o4DualTDualBField_def, hpull_b, dualS3BFieldScaled_def, dualS3BField_def,
      o4ExactGaugeBField_def]
    exact mat3_skew23_add hb_eq

/-- **UV asymptotic limit for $\mathrm{O}(4)$**: $\lim_{t \to -\infty} \phi(t) = 1$. -/
theorem tendsto_o4DualPhi_atBot : Filter.Tendsto o4DualPhi Filter.atBot (𝓝 1) := by
  have hfun : o4DualPhi = fun t : ℝ ↦
      -(2 * TauCeti.Real.ellipticKParam (-1 / Real.sinh (t / 2) ^ 2) / Real.pi) ^ 2 *
        (Real.cosh (t / 2) / Real.sinh (t / 2)) := by
    ext t; simp [o4DualPhi_apply, o4DualM_apply]
  rw [hfun]
  exact tendsto_neg_coth_mul_ellipticKParam_atBot.comp (tendsto_id.atBot_div_const zero_lt_two)

end Papers.arxiv_2505_22589
