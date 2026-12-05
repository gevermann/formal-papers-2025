module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Pramanik, Timir Karmakar, "An
   investigation into the combined effect of steady and pulsatile flow within a wavy channel
   filled with an anisotropic porous medium", arXiv:2510.08729 (v1),
   https://arxiv.org/abs/2510.08729v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08729.Defs
public import Papers.arxiv_2510_08729.LeadingOrder

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hydrodynamic Behavior Far from the Wavy Wall (Darcy Asymptotics and Flow Reversal)

Formalization of Section 5 (`manuscript.tex:602-745`) for Pramanik–Karmakar
(`arXiv:2510.08729v1`) under standard Lean axioms, covering:

1. **Far-from-wall Darcy asymptotic solutions** (`manuscript.tex:605-629`): closed-form $O(1)$ and
   $O(\delta^2)$ Darcy pressure gradient and velocity fields (`P1Darcy`, `up0Darcy`, `vp0Darcy`,
   `d1Darcy`, `up1Darcy`), Darcy balance, flux conditions, continuity, and the $M = 0$ Darcy ODE.
2. **Time-dependent real profiles and `Sigma(t)` bound** (`manuscript.tex:635-650`): steady,
   pulsatile, and composite Darcy profiles (`usDarcy`, `upDarcy`, `uDarcyComposite`), real-part
   equivalence with the complex asymptotic expansion (`re_upDarcy_complex_eq_upDarcy`), and the
   uniform oscillatory bound `abs_sigmaDarcy_le` / `sigmaDarcy_le`.
3. **Brinkman-to-Darcy interior convergence** (`manuscript.tex:604-618, 743`): rigorous
   $M \to 0^+$ limits `tendsto_P1_to_P1Darcy` and `tendsto_up0_to_up0Darcy` away from the wall.
4. **Crest steady flow-reversal characterization** (`manuscript.tex:635, 649, 652-729`):
   exact crest geometric factor `crest_geoFactor_wavyWall` and sharp reversal criterion
   `usDarcy_crest_reversal_iff`.
5. **Case-1 Table 2 errata and repairs** (`manuscript.tex:686, 722`):
   - At $t = 4 T_p / 4$ and $\lambda = 1$ (`manuscript.tex:686`), `table2Composite 1 y 4 = 0`
     identically (`table2_k4_lam1_identically_zero`), refuting the claimed reversal zone
     $|y| > 0.75$ (Circulation); for $\lambda > 1$, the sharp reversal threshold is
     $y > 1.3 / \sqrt{3}$ (`table2_k4_gt_one_reversal_iff`).
   - At $t = 7 T_p / 4$ and $\lambda = 1.75$ (`manuscript.tex:722`), `table2Composite` is strictly
     negative at $y = 1.295 < H(0.25) = 1.3$ (`table2_k7_lam175_reversal_witness`), refuting the
     claimed $|y| > 1.3$ (No circulation) entry.

## Source correspondence

- `manuscript.tex:602-745` (Section 5: Hydrodynamic behavior far from the wavy wall).

## Formalization Notes

- `manuscript.tex:686` (Table 2, $t = 4 T_p / 4$, $\lambda = 1$) lists $|y| > 0.75$ (Circulation),
  whereas the Darcy composite velocity is identically zero at $\lambda = 1$.
- `manuscript.tex:722` (Table 2, $t = 7 T_p / 4$, $\lambda = 1.75$) lists $|y| > 1.3$
  (No circulation), whereas backflow already occurs inside $(0, 1.3)$, e.g. at $y = 1.295$.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_08729

open Complex Filter MeasureTheory Real Set
open scoped ContDiff Topology

/-! ### Far-from-Wall Darcy $O(1)$ and $O(\delta^2)$ Solutions -/

/-- Far-from-wall Darcy leading-order pressure gradient
$P_1^{\mathrm{Darcy}}(x) = -\frac{\alpha^2 + \eta(\mathrm{Wo})^2}{\alpha^2 H(x)}$. -/
def P1Darcy (α Wo : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℂ :=
  -(((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) / ((α ^ 2 : ℝ) : ℂ) / (H x : ℂ)

theorem P1Darcy_def (α Wo : ℝ) (H : ℝ → ℝ) :
    P1Darcy α Wo H = fun x ↦
      -(((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) / ((α ^ 2 : ℝ) : ℂ) / (H x : ℂ) := by rfl

@[simp]
theorem P1Darcy_apply (α Wo : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    P1Darcy α Wo H x =
      -(((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) / ((α ^ 2 : ℝ) : ℂ) / (H x : ℂ) := by rfl

/-- Far-from-wall Darcy leading-order axial velocity
$u_{p_0}^{\mathrm{Darcy}}(x, y) = 1 / H(x)$. -/
def up0Darcy (H : ℝ → ℝ) (x _y : ℝ) : ℂ := 1 / (H x : ℂ)

theorem up0Darcy_def (H : ℝ → ℝ) : up0Darcy H = fun x _y ↦ 1 / (H x : ℂ) := by rfl

@[simp]
theorem up0Darcy_apply (H : ℝ → ℝ) (x y : ℝ) : up0Darcy H x y = 1 / (H x : ℂ) := by rfl

/-- Far-from-wall Darcy leading-order transverse velocity
$v_{p_0}^{\mathrm{Darcy}}(x, y) = \frac{\alpha^2}{\alpha^2 + \eta(\mathrm{Wo})^2}
(P_1^{\mathrm{Darcy}})'(x)\, y$. -/
def vp0Darcy (α Wo : ℝ) (H : ℝ → ℝ) (x y : ℝ) : ℂ :=
  (((α ^ 2 : ℝ) : ℂ) / (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2)) *
    deriv (P1Darcy α Wo H) x * (y : ℂ)

theorem vp0Darcy_def (α Wo : ℝ) (H : ℝ → ℝ) :
    vp0Darcy α Wo H = fun x (y : ℝ) ↦
      (((α ^ 2 : ℝ) : ℂ) / (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2)) *
        deriv (P1Darcy α Wo H) x * (y : ℂ) := by rfl

@[simp]
theorem vp0Darcy_apply (α Wo : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    vp0Darcy α Wo H x y =
      (((α ^ 2 : ℝ) : ℂ) / (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2)) *
        deriv (P1Darcy α Wo H) x * (y : ℂ) := by rfl

/-- First-order Darcy integration function $d_1^{\mathrm{Darcy}}(x)$ ensuring zero net flux
at order $\delta^2$. -/
def d1Darcy (α lam Wo : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℂ :=
  -(((α ^ 2 : ℝ) : ℂ) * (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) /
      (6 * (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) ^ 2)) *
    deriv (deriv (P1Darcy α Wo H)) x * (H x : ℂ) ^ 2

theorem d1Darcy_def (α lam Wo : ℝ) (H : ℝ → ℝ) :
    d1Darcy α lam Wo H = fun x ↦
      -(((α ^ 2 : ℝ) : ℂ) * (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) /
          (6 * (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) ^ 2)) *
        deriv (deriv (P1Darcy α Wo H)) x * (H x : ℂ) ^ 2 := by rfl

@[simp]
theorem d1Darcy_apply (α lam Wo : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    d1Darcy α lam Wo H x =
      -(((α ^ 2 : ℝ) : ℂ) * (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) /
          (6 * (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) ^ 2)) *
        deriv (deriv (P1Darcy α Wo H)) x * (H x : ℂ) ^ 2 := by rfl

/-- Far-from-wall Darcy $O(\delta^2)$ axial velocity correction
$u_{p_1}^{\mathrm{Darcy}}(x, y)$. -/
def up1Darcy (α lam Wo : ℝ) (H : ℝ → ℝ) (x y : ℝ) : ℂ :=
  (((α ^ 2 : ℝ) : ℂ) * (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) /
      (2 * (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) ^ 2)) *
    deriv (deriv (P1Darcy α Wo H)) x * (y : ℂ) ^ 2 + d1Darcy α lam Wo H x

theorem up1Darcy_def (α lam Wo : ℝ) (H : ℝ → ℝ) :
    up1Darcy α lam Wo H = fun x (y : ℝ) ↦
      (((α ^ 2 : ℝ) : ℂ) * (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) /
          (2 * (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) ^ 2)) *
        deriv (deriv (P1Darcy α Wo H)) x * (y : ℂ) ^ 2 + d1Darcy α lam Wo H x := by rfl

@[simp]
theorem up1Darcy_apply (α lam Wo : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    up1Darcy α lam Wo H x y =
      (((α ^ 2 : ℝ) : ℂ) * (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) /
          (2 * (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) ^ 2)) *
        deriv (deriv (P1Darcy α Wo H)) x * (y : ℂ) ^ 2 + d1Darcy α lam Wo H x := by rfl

private lemma alpha_sq_add_etaParam_sq_eq (α Wo : ℝ) :
    ((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2 = xiParam α Wo ^ 2 := by
  push_cast
  rw [add_comm, ← xiParam_sq_eq_etaParam_sq_add]

private lemma alpha_sq_add_etaParam_sq_ne_zero {α : ℝ} (hα : α ≠ 0) (Wo : ℝ) :
    ((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2 ≠ 0 := by
  rw [alpha_sq_add_etaParam_sq_eq]
  exact pow_ne_zero 2 (xiParam_ne_zero hα Wo)

/-- Leading-order Darcy momentum balance $(\alpha^2 + \eta^2) u_{p_0}^{\mathrm{Darcy}} =
-\alpha^2 P_1^{\mathrm{Darcy}}$. -/
theorem up0Darcy_eq_darcy_balance {α Wo : ℝ} (hα : α ≠ 0) (H : ℝ → ℝ) (x y : ℝ) :
    (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * up0Darcy H x y =
      -(((α ^ 2 : ℝ) : ℂ) * P1Darcy α Wo H x) := by
  rw [up0Darcy_apply, P1Darcy_apply]
  have ha : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  by_cases hHx : (H x : ℂ) = 0
  · simp [hHx]
  · push_cast; field_simp

/-- Leading-order Darcy volumetric flux $\int_0^{H(x)} u_{p_0}^{\mathrm{Darcy}}(x, y)\,dy = 1$. -/
theorem integral_up0Darcy_eq_one {H : ℝ → ℝ} {x : ℝ} (hH : H x ≠ 0) :
    ∫ y in (0 : ℝ)..(H x), up0Darcy H x y = 1 := by
  have heq : (fun y : ℝ ↦ up0Darcy H x y) = fun _ ↦ (1 : ℂ) / (H x : ℂ) := by
    funext y; exact up0Darcy_apply H x y
  rw [heq, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have hHc : (H x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH
  field_simp

private lemma hasDerivAt_inv_real {H : ℝ → ℝ} {x : ℝ}
    (hHx : H x ≠ 0) (hH : DifferentiableAt ℝ H x) :
    HasDerivAt (fun s : ℝ ↦ (H s)⁻¹) (-(deriv H x) / H x ^ 2) x := by
  simpa [Pi.inv_def, div_eq_mul_inv] using hH.hasDerivAt.inv hHx

private lemma hasDerivAt_inv_complex {H : ℝ → ℝ} {x : ℝ}
    (hHx : H x ≠ 0) (hH : DifferentiableAt ℝ H x) :
    HasDerivAt (fun s : ℝ ↦ (H s : ℂ)⁻¹) (-((deriv H x : ℝ) : ℂ) / (H x : ℂ) ^ 2) x := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_inv_real hHx hH)
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_inv,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow] using hd

private lemma deriv_inv_second {H : ℝ → ℝ} (x : ℝ)
    (hH_ne : ∀ t : ℝ, H t ≠ 0) (hH : ContDiff ℝ 2 H) :
    deriv (deriv (fun s : ℝ ↦ (H s)⁻¹)) x =
      (2 * deriv H x ^ 2 - deriv (deriv H) x * H x) / H x ^ 3 := by
  have hd1 : ∀ t : ℝ, DifferentiableAt ℝ H t := fun t ↦ hH.differentiable (by norm_num) t
  have hderiv_fun : deriv (fun s : ℝ ↦ (H s)⁻¹) = fun s : ℝ ↦ -(deriv H s) / H s ^ 2 := by
    funext s
    exact (hasDerivAt_inv_real (hH_ne s) (hd1 s)).deriv
  have hH2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) H := by simpa only [one_add_one_eq_two] using hH
  have hd2 : DifferentiableAt ℝ (deriv H) x :=
    (hH2.deriv'.differentiable one_ne_zero) x
  have hsq : HasDerivAt (fun s : ℝ ↦ H s ^ 2) (2 * H x * deriv H x) x := by
    simpa [Pi.pow_def, mul_comm, mul_assoc] using (hd1 x).hasDerivAt.pow 2
  have hdiv : HasDerivAt (fun s : ℝ ↦ -(deriv H s) / H s ^ 2)
      ((-(deriv (deriv H) x) * H x ^ 2 - (-(deriv H x)) * (2 * H x * deriv H x)) /
        (H x ^ 2) ^ 2) x :=
    (hd2.hasDerivAt.neg).div hsq (pow_ne_zero 2 (hH_ne x))
  rw [hderiv_fun, hdiv.deriv]
  have hHx : H x ≠ 0 := hH_ne x
  field_simp
  ring

/-- Explicit first derivative of `P1Darcy` in terms of $H$ and $H'$. -/
theorem deriv_P1Darcy {α Wo : ℝ} {H : ℝ → ℝ} {x : ℝ}
    (hHx : H x ≠ 0) (hH : DifferentiableAt ℝ H x) :
    deriv (P1Darcy α Wo H) x =
      ((((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) / ((α ^ 2 : ℝ) : ℂ)) *
        ((deriv H x : ℝ) : ℂ) / (H x : ℂ) ^ 2 := by
  let c : ℂ := -(((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) / ((α ^ 2 : ℝ) : ℂ)
  have hfun : P1Darcy α Wo H = fun s : ℝ ↦ c * (H s : ℂ)⁻¹ := by
    funext s
    rw [P1Darcy_apply, div_eq_mul_inv]
  rw [hfun, ((hasDerivAt_inv_complex hHx hH).const_mul c).deriv]
  dsimp [c]
  ring

/-- Explicit second derivative of `P1Darcy` in terms of $H$, $H'$, and $H''$. -/
theorem deriv_deriv_P1Darcy {α Wo : ℝ} {H : ℝ → ℝ}
    (hH_ne : ∀ t : ℝ, H t ≠ 0) (hH : ContDiff ℝ 2 H) (x : ℝ) :
    deriv (deriv (P1Darcy α Wo H)) x =
      -((((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) / ((α ^ 2 : ℝ) : ℂ)) *
        (((2 * deriv H x ^ 2 - deriv (deriv H) x * H x) / H x ^ 3 : ℝ) : ℂ) := by
  let c : ℂ := -(((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) / ((α ^ 2 : ℝ) : ℂ)
  let g : ℝ → ℝ := fun t ↦ (H t)⁻¹
  have hd1 : ∀ t : ℝ, DifferentiableAt ℝ H t := fun t ↦ hH.differentiable (by norm_num) t
  have hfun : deriv (P1Darcy α Wo H) = fun s : ℝ ↦ c * Complex.ofReal (deriv g s) := by
    funext s
    have hg : deriv g s = -(deriv H s) / H s ^ 2 :=
      (hasDerivAt_inv_real (hH_ne s) (hd1 s)).deriv
    rw [deriv_P1Darcy (hH_ne s) (hd1 s), hg]
    dsimp [c]
    push_cast
    ring
  have hinv_c2 : ContDiff ℝ 2 g := by simpa [g, Pi.inv_def] using hH.inv hH_ne
  have hinv_c11 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g := by
    simpa only [one_add_one_eq_two] using hinv_c2
  have hd_inv2 : DifferentiableAt ℝ (deriv g) x :=
    (hinv_c11.deriv'.differentiable one_ne_zero) x
  have hd_c : HasDerivAt (fun s : ℝ ↦ c * Complex.ofReal (deriv g s))
      (c * Complex.ofReal (deriv (deriv g) x)) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd_inv2.hasDerivAt).const_mul c
  rw [hfun, hd_c.deriv]
  change c * Complex.ofReal (deriv (deriv (fun s : ℝ ↦ (H s)⁻¹)) x) = _
  rw [deriv_inv_second x hH_ne hH]
  dsimp [c]
  ring

/-- Simplified expression for the far-from-wall Darcy transverse velocity
$v_{p_0}^{\mathrm{Darcy}}(x, y) = H'(x)\, y / H(x)^2$. -/
theorem vp0Darcy_eq {α Wo : ℝ} {H : ℝ → ℝ} {x : ℝ}
    (hα : α ≠ 0) (hHx : H x ≠ 0) (hH : DifferentiableAt ℝ H x) (y : ℝ) :
    vp0Darcy α Wo H x y = ((deriv H x : ℝ) : ℂ) * (y : ℂ) / (H x : ℂ) ^ 2 := by
  rw [vp0Darcy_apply, deriv_P1Darcy hHx hH]
  have ha : ((α ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hα)
  have hd : ((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2 ≠ 0 := alpha_sq_add_etaParam_sq_ne_zero hα Wo
  field_simp

/-- Centerline symmetry $v_{p_0}^{\mathrm{Darcy}}(x, 0) = 0$. -/
theorem vp0Darcy_centerline_eq_zero (α Wo : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    vp0Darcy α Wo H x 0 = 0 := by
  simp [vp0Darcy_apply]

/-- Axial derivative $\partial_x u_{p_0}^{\mathrm{Darcy}}(x, y) = -H'(x) / H(x)^2$. -/
theorem partialX_up0Darcy {H : ℝ → ℝ} {x : ℝ}
    (hHx : H x ≠ 0) (hH : DifferentiableAt ℝ H x) (y : ℝ) :
    partialX (up0Darcy H) x y = -((deriv H x : ℝ) : ℂ) / (H x : ℂ) ^ 2 := by
  have hfun : (fun x' : ℝ ↦ up0Darcy H x' y) = fun x' : ℝ ↦ (H x' : ℂ)⁻¹ := by
    funext x'; rw [up0Darcy_apply, one_div]
  rw [partialX_apply, hfun, (hasDerivAt_inv_complex hHx hH).deriv]

/-- Transverse derivative $\partial_y v_{p_0}^{\mathrm{Darcy}}(x, y)$. -/
theorem partialY_vp0Darcy (α Wo : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    partialY (vp0Darcy α Wo H) x y =
      (((α ^ 2 : ℝ) : ℂ) / (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2)) * deriv (P1Darcy α Wo H) x := by
  let c : ℂ := (((α ^ 2 : ℝ) : ℂ) / (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2)) *
    deriv (P1Darcy α Wo H) x
  have hfun : (fun y' : ℝ ↦ vp0Darcy α Wo H x y') = fun y' : ℝ ↦ c * (y' : ℂ) := by
    funext y'; exact vp0Darcy_apply α Wo H x y'
  have hd : HasDerivAt (fun y' : ℝ ↦ c * (y' : ℂ)) c y := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).const_mul c
  rw [partialY_apply, hfun, hd.deriv]

/-- Continuity equation $\partial_x u_{p_0}^{\mathrm{Darcy}} +
\partial_y v_{p_0}^{\mathrm{Darcy}} = 0$. -/
theorem partialX_up0Darcy_add_partialY_vp0Darcy {α Wo : ℝ} {H : ℝ → ℝ} {x : ℝ}
    (hα : α ≠ 0) (hHx : H x ≠ 0) (hH : DifferentiableAt ℝ H x) (y : ℝ) :
    partialX (up0Darcy H) x y + partialY (vp0Darcy α Wo H) x y = 0 := by
  rw [partialX_up0Darcy hHx hH y, partialY_vp0Darcy, deriv_P1Darcy hHx hH]
  have ha : ((α ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hα)
  have hd : ((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2 ≠ 0 := alpha_sq_add_etaParam_sq_ne_zero hα Wo
  field_simp
  ring

/-- First-order Darcy volumetric flux $\int_0^{H(x)} u_{p_1}^{\mathrm{Darcy}}(x, y)\,dy = 0$. -/
theorem integral_up1Darcy_eq_zero (α lam Wo : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    ∫ y in (0 : ℝ)..(H x), up1Darcy α lam Wo H x y = 0 := by
  let A : ℂ := ((α ^ 2 : ℝ) : ℂ) * (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2)
  let B : ℂ := (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) ^ 2
  let k : ℂ := (A / (6 * B)) * deriv (deriv (P1Darcy α Wo H)) x
  let F : ℝ → ℂ := fun y ↦ k * (y : ℂ) ^ 3 + d1Darcy α lam Wo H x * (y : ℂ)
  have h26 : A / (2 * B) = 3 * (A / (6 * B)) := by
    rw [show (6 : ℂ) = 3 * 2 by norm_num, mul_assoc, div_mul_eq_div_div]
    have h3 : (3 : ℂ) ≠ 0 := by norm_num
    field_simp
  have hup1 :
      ∀ y : ℝ, up1Darcy α lam Wo H x y = (3 * k) * (y : ℂ) ^ 2 + d1Darcy α lam Wo H x := by
    intro y
    rw [up1Darcy_apply]
    change (A / (2 * B)) * deriv (deriv (P1Darcy α Wo H)) x * (y : ℂ) ^ 2 +
      d1Darcy α lam Wo H x = _
    rw [h26]
    dsimp [k]
    ring
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) (H x), HasDerivAt F (up1Darcy α lam Wo H x y) y := by
    intro y _
    have hyc : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).congr_deriv (by simp)
    have hpow3 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 3) (3 * (y : ℂ) ^ 2) y := by
      have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_pow 3 y)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_pow,
        Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat, Nat.cast_ofNat,
        Nat.add_one_sub_one] using hd
    have hdF := (hpow3.const_mul k).fun_add (hyc.const_mul (d1Darcy α lam Wo H x))
    refine hdF.congr_deriv ?_
    rw [hup1 y]
    ring
  have hcont : Continuous (fun y : ℝ ↦ up1Darcy α lam Wo H x y) := by
    have hfun : (fun y : ℝ ↦ up1Darcy α lam Wo H x y) =
        fun y : ℝ ↦ (3 * k) * (y : ℂ) ^ 2 + d1Darcy α lam Wo H x := funext hup1
    rw [hfun]
    exact (continuous_const.mul (Complex.continuous_ofReal.pow 2)).add continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (H x))]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero]
  dsimp [F]
  rw [d1Darcy_apply]
  change k * (H x : ℂ) ^ 3 + -(A / (6 * B)) * deriv (deriv (P1Darcy α Wo H)) x * (H x : ℂ) ^ 2 *
    (H x : ℂ) = 0
  dsimp [k]
  ring

/-- Transverse derivative $\partial_y u_{p_1}^{\mathrm{Darcy}}(x, y)$. -/
theorem partialY_up1Darcy (α lam Wo : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    partialY (up1Darcy α lam Wo H) x y =
      (((α ^ 2 : ℝ) : ℂ) * (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) /
          (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) ^ 2) *
        deriv (deriv (P1Darcy α Wo H)) x * (y : ℂ) := by
  let A : ℂ := ((α ^ 2 : ℝ) : ℂ) * (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2)
  let B : ℂ := (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) ^ 2
  let c : ℂ := (A / (2 * B)) * deriv (deriv (P1Darcy α Wo H)) x
  have hfun : (fun y' : ℝ ↦ up1Darcy α lam Wo H x y') =
      fun y' : ℝ ↦ c * (y' : ℂ) ^ 2 + d1Darcy α lam Wo H x := by
    funext y'; exact up1Darcy_apply α lam Wo H x y'
  have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (y : ℂ)) y := by
    have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_pow 2 y)
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one] using hd
  have hd := (hpow.const_mul c).fun_add (hasDerivAt_const y (d1Darcy α lam Wo H x))
  rw [partialY_apply, hfun, hd.deriv]
  have h21 : 2 * (A / (2 * B)) = A / B := by
    rw [mul_comm (2 : ℂ) B, div_mul_eq_div_div]
    ring
  calc c * (2 * (y : ℂ)) + 0
      = (2 * (A / (2 * B))) * deriv (deriv (P1Darcy α Wo H)) x * (y : ℂ) := by
        dsimp [c]; ring
    _ = (A / B) * deriv (deriv (P1Darcy α Wo H)) x * (y : ℂ) := by rw [h21]

/-- Centerline symmetry $\partial_y u_{p_1}^{\mathrm{Darcy}}(x, 0) = 0$. -/
theorem partialY_up1Darcy_zero (α lam Wo : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    partialY (up1Darcy α lam Wo H) x 0 = 0 := by
  rw [partialY_up1Darcy]; simp

/-- Axial derivative $\partial_x v_{p_0}^{\mathrm{Darcy}}(x, y)$ for $C^2$ wall profiles
$H$ with $H \neq 0$. -/
theorem partialX_vp0Darcy {α Wo : ℝ} {H : ℝ → ℝ}
    (hH_ne : ∀ t : ℝ, H t ≠ 0) (hH : ContDiff ℝ 2 H) (x y : ℝ) :
    partialX (vp0Darcy α Wo H) x y =
      (((α ^ 2 : ℝ) : ℂ) / (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2)) *
        deriv (deriv (P1Darcy α Wo H)) x * (y : ℂ) := by
  let c : ℂ := -(((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) / ((α ^ 2 : ℝ) : ℂ)
  let g : ℝ → ℝ := fun t ↦ (H t)⁻¹
  have hd1 : ∀ t : ℝ, DifferentiableAt ℝ H t := fun t ↦ hH.differentiable (by norm_num) t
  have hP1_deriv : deriv (P1Darcy α Wo H) = fun s : ℝ ↦ c * Complex.ofReal (deriv g s) := by
    funext s
    have hg : deriv g s = -(deriv H s) / H s ^ 2 :=
      (hasDerivAt_inv_real (hH_ne s) (hd1 s)).deriv
    rw [deriv_P1Darcy (hH_ne s) (hd1 s), hg]
    dsimp [c]
    push_cast
    ring
  have hinv_c2 : ContDiff ℝ 2 g := by simpa [g, Pi.inv_def] using hH.inv hH_ne
  have hinv_c11 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g := by
    simpa only [one_add_one_eq_two] using hinv_c2
  have hd_inv2 : DifferentiableAt ℝ (deriv g) x :=
    (hinv_c11.deriv'.differentiable one_ne_zero) x
  have hd_c : HasDerivAt (fun s : ℝ ↦ c * Complex.ofReal (deriv g s))
      (c * Complex.ofReal (deriv (deriv g) x)) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd_inv2.hasDerivAt).const_mul c
  have hd_P1 : DifferentiableAt ℝ (deriv (P1Darcy α Wo H)) x := by
    rw [hP1_deriv]
    exact hd_c.differentiableAt
  have hfun : (fun x' : ℝ ↦ vp0Darcy α Wo H x' y) =
      fun x' : ℝ ↦ (((α ^ 2 : ℝ) : ℂ) / (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2)) *
        deriv (P1Darcy α Wo H) x' * (y : ℂ) := by
    funext x'; exact vp0Darcy_apply α Wo H x' y
  have hd := (hd_P1.hasDerivAt.const_mul
    (((α ^ 2 : ℝ) : ℂ) / (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2))).mul_const (y : ℂ)
  rw [partialX_apply, hfun, hd.deriv]

/-- The $O(\delta^2)$ Darcy velocity `up1Darcy` satisfies the $M = 0$ pressure-eliminated
momentum ODE
$\partial_y\big(-(\alpha^2 + \eta^2) u_{p_1}^{\mathrm{Darcy}}\big) =
-(\alpha^2 \lambda^2 + \eta^2) \partial_x v_{p_0}^{\mathrm{Darcy}}$. -/
theorem up1Darcy_ode {α lam Wo : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hH_ne : ∀ t : ℝ, H t ≠ 0) (hH : ContDiff ℝ 2 H) (x y : ℝ) :
    partialY (fun x' y' ↦
        -(((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * up1Darcy α lam Wo H x' y') x y =
      -(((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * partialX (vp0Darcy α Wo H) x y := by
  have hd : ((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2 ≠ 0 := alpha_sq_add_etaParam_sq_ne_zero hα Wo
  have hsmul :
      partialY (fun x' y' ↦
          -(((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * up1Darcy α lam Wo H x' y') x y =
        -(((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * partialY (up1Darcy α lam Wo H) x y := by
    simp
  rw [hsmul, partialY_up1Darcy, partialX_vp0Darcy hH_ne hH]
  field_simp

/-- Equivalent unnegated form of the $M = 0$ Darcy ODE:
$(\alpha^2 + \eta^2) \partial_y u_{p_1}^{\mathrm{Darcy}} =
(\alpha^2 \lambda^2 + \eta^2) \partial_x v_{p_0}^{\mathrm{Darcy}}$. -/
theorem up1Darcy_ode_scaled {α lam Wo : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hH_ne : ∀ t : ℝ, H t ≠ 0) (hH : ContDiff ℝ 2 H) (x y : ℝ) :
    (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * partialY (up1Darcy α lam Wo H) x y =
      (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * partialX (vp0Darcy α Wo H) x y := by
  have h := up1Darcy_ode (lam := lam) (Wo := Wo) hα hH_ne hH x y
  have hsmul :
      partialY (fun x' y' ↦
          -(((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * up1Darcy α lam Wo H x' y') x y =
        -(((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * partialY (up1Darcy α lam Wo H) x y := by
    simp
  rw [hsmul] at h
  linear_combination -h

private lemma up1Darcy_eq_explicit {α lam Wo : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hH_ne : ∀ t : ℝ, H t ≠ 0) (hH : ContDiff ℝ 2 H) (x y : ℝ) :
    up1Darcy α lam Wo H x y =
      ((((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) /
          (6 * (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2))) *
        (((2 * deriv H x ^ 2 - deriv (deriv H) x * H x) / H x ^ 3 : ℝ) : ℂ) *
        ((H x : ℂ) ^ 2 - 3 * (y : ℂ) ^ 2) := by
  rw [up1Darcy_apply, d1Darcy_apply, deriv_deriv_P1Darcy hH_ne hH x]
  have ha : ((α ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hα)
  have hd : ((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2 ≠ 0 := alpha_sq_add_etaParam_sq_ne_zero hα Wo
  field_simp
  ring

/-! ### Time-Dependent Asymptotic Velocity Formulas and `Sigma(t)` Bound -/

/-- Real oscillatory factor $\Sigma(t)$ entering the $O(\delta^2)$ pulsatile Darcy velocity. -/
def sigmaDarcy (α lam Wo t : ℝ) : ℝ :=
  Real.cos (Wo * t) * α ^ 4 * lam ^ 2 + Real.sin (Wo * t) * α ^ 2 * lam ^ 2 * Wo -
    Real.sin (Wo * t) * α ^ 2 * Wo + Real.cos (Wo * t) * Wo ^ 2

theorem sigmaDarcy_def (α lam Wo : ℝ) :
    sigmaDarcy α lam Wo = fun t ↦
      Real.cos (Wo * t) * α ^ 4 * lam ^ 2 + Real.sin (Wo * t) * α ^ 2 * lam ^ 2 * Wo -
        Real.sin (Wo * t) * α ^ 2 * Wo + Real.cos (Wo * t) * Wo ^ 2 := by rfl

@[simp]
theorem sigmaDarcy_apply (α lam Wo t : ℝ) :
    sigmaDarcy α lam Wo t =
      Real.cos (Wo * t) * α ^ 4 * lam ^ 2 + Real.sin (Wo * t) * α ^ 2 * lam ^ 2 * Wo -
        Real.sin (Wo * t) * α ^ 2 * Wo + Real.cos (Wo * t) * Wo ^ 2 := by rfl

/-- Steady far-from-wall Darcy axial velocity $u_s^{\mathrm{Darcy}}(x, y)$ up to $O(\delta^2)$. -/
def usDarcy (lam δ : ℝ) (H : ℝ → ℝ) (x y : ℝ) : ℝ :=
  1 / H x + (lam ^ 2 * δ ^ 2 / (6 * H x ^ 3)) *
    (2 * deriv H x ^ 2 - deriv (deriv H) x * H x) * (H x ^ 2 - 3 * y ^ 2)

theorem usDarcy_def (lam δ : ℝ) (H : ℝ → ℝ) :
    usDarcy lam δ H = fun x y ↦
      1 / H x + (lam ^ 2 * δ ^ 2 / (6 * H x ^ 3)) *
        (2 * deriv H x ^ 2 - deriv (deriv H) x * H x) * (H x ^ 2 - 3 * y ^ 2) := by rfl

@[simp]
theorem usDarcy_apply (lam δ : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    usDarcy lam δ H x y =
      1 / H x + (lam ^ 2 * δ ^ 2 / (6 * H x ^ 3)) *
        (2 * deriv H x ^ 2 - deriv (deriv H) x * H x) * (H x ^ 2 - 3 * y ^ 2) := by rfl

/-- Pulsatile far-from-wall Darcy axial velocity $u_p^{\mathrm{Darcy}}(x, y, t)$ up to
$O(\delta^2)$. -/
def upDarcy (α lam δ Wo : ℝ) (H : ℝ → ℝ) (x y t : ℝ) : ℝ :=
  Real.cos (Wo * t) / H x + (1 / (6 * (α ^ 4 + Wo ^ 2) * H x ^ 3)) *
    (δ ^ 2 * sigmaDarcy α lam Wo t *
      (2 * deriv H x ^ 2 - deriv (deriv H) x * H x) * (H x ^ 2 - 3 * y ^ 2))

theorem upDarcy_def (α lam δ Wo : ℝ) (H : ℝ → ℝ) :
    upDarcy α lam δ Wo H = fun x y t ↦
      Real.cos (Wo * t) / H x + (1 / (6 * (α ^ 4 + Wo ^ 2) * H x ^ 3)) *
        (δ ^ 2 * sigmaDarcy α lam Wo t *
          (2 * deriv H x ^ 2 - deriv (deriv H) x * H x) * (H x ^ 2 - 3 * y ^ 2)) := by rfl

@[simp]
theorem upDarcy_apply (α lam δ Wo : ℝ) (H : ℝ → ℝ) (x y t : ℝ) :
    upDarcy α lam δ Wo H x y t =
      Real.cos (Wo * t) / H x + (1 / (6 * (α ^ 4 + Wo ^ 2) * H x ^ 3)) *
        (δ ^ 2 * sigmaDarcy α lam Wo t *
          (2 * deriv H x ^ 2 - deriv (deriv H) x * H x) * (H x ^ 2 - 3 * y ^ 2)) := by rfl

/-- Composite steady-plus-pulsatile far-from-wall Darcy velocity
$u^{\mathrm{Darcy}}(x, y, t) = u_s^{\mathrm{Darcy}}(x, y) +
\chi u_p^{\mathrm{Darcy}}(x, y, t)$. -/
def uDarcyComposite (χ α lam δ Wo : ℝ) (H : ℝ → ℝ) (x y t : ℝ) : ℝ :=
  usDarcy lam δ H x y + χ * upDarcy α lam δ Wo H x y t

theorem uDarcyComposite_def (χ α lam δ Wo : ℝ) (H : ℝ → ℝ) :
    uDarcyComposite χ α lam δ Wo H = fun x y t ↦
      usDarcy lam δ H x y + χ * upDarcy α lam δ Wo H x y t := by rfl

@[simp]
theorem uDarcyComposite_apply (χ α lam δ Wo : ℝ) (H : ℝ → ℝ) (x y t : ℝ) :
    uDarcyComposite χ α lam δ Wo H x y t =
      usDarcy lam δ H x y + χ * upDarcy α lam δ Wo H x y t := by rfl

/-- Steady specialization $\mathrm{Wo} = 0$ reduces `upDarcy` to `usDarcy`. -/
theorem upDarcy_wo_zero {α : ℝ} (hα : α ≠ 0) (lam δ : ℝ) (H : ℝ → ℝ) (x y t : ℝ) :
    upDarcy α lam δ 0 H x y t = usDarcy lam δ H x y := by
  rw [upDarcy_apply, usDarcy_apply, sigmaDarcy_apply]
  simp only [zero_mul, Real.cos_zero, Real.sin_zero, mul_zero, sub_zero, add_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have ha4 : α ^ 4 ≠ 0 := pow_ne_zero 4 hα
  by_cases hHx : H x = 0
  · simp [hHx]
  · field_simp

/-- The real part of $(u_{p_0}^{\mathrm{Darcy}} + \delta^2 u_{p_1}^{\mathrm{Darcy}})
e^{i\,\mathrm{Wo}\,t}$ equals the real time-dependent asymptotic formula `upDarcy`. -/
theorem re_upDarcy_complex_eq_upDarcy {α lam δ Wo : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hH_ne : ∀ t : ℝ, H t ≠ 0) (hH : ContDiff ℝ 2 H) (x y t : ℝ) :
    ((up0Darcy H x y + (δ ^ 2 : ℂ) * up1Darcy α lam Wo H x y) *
        Complex.exp (Complex.I * ((Wo * t : ℝ) : ℂ))).re =
      upDarcy α lam δ Wo H x y t := by
  rw [up0Darcy_apply, up1Darcy_eq_explicit hα hH_ne hH x y, upDarcy_apply]
  have hden_pos : 0 < α ^ 4 + Wo ^ 2 := by positivity [pow_pos (sq_pos_of_ne_zero hα) 2]
  have hd : ((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2 ≠ 0 := alpha_sq_add_etaParam_sq_ne_zero hα Wo
  have hconj : (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
      (((α ^ 2 : ℝ) : ℂ) - Complex.I * (Wo : ℂ)) = ((α ^ 4 + Wo ^ 2 : ℝ) : ℂ) := by
    rw [etaParam_sq]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hratio :
      (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) /
          (((α ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) =
        (((α ^ 4 * lam ^ 2 + Wo ^ 2 : ℝ) : ℂ) +
            ((α ^ 2 * Wo - α ^ 2 * lam ^ 2 * Wo : ℝ) : ℂ) * Complex.I) /
          ((α ^ 4 + Wo ^ 2 : ℝ) : ℂ) := by
    have hden_c : ((α ^ 4 + Wo ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hnum : (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
        (((α ^ 2 : ℝ) : ℂ) - Complex.I * (Wo : ℂ)) =
        (((α ^ 4 * lam ^ 2 + Wo ^ 2 : ℝ) : ℂ) +
          ((α ^ 2 * Wo - α ^ 2 * lam ^ 2 * Wo : ℝ) : ℂ) * Complex.I) := by
      rw [etaParam_sq]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [div_eq_div_iff hd hden_c, ← hconj, ← hnum]
    ring
  let cw : ℝ := Real.cos (Wo * t)
  let sw : ℝ := Real.sin (Wo * t)
  have hexp : Complex.exp (Complex.I * ((Wo * t : ℝ) : ℂ)) =
      (cw : ℂ) + (sw : ℂ) * Complex.I := by
    dsimp [cw, sw]
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  let g2 : ℝ := (2 * deriv H x ^ 2 - deriv (deriv H) x * H x) / H x ^ 3
  let q : ℝ := H x ^ 2 - 3 * y ^ 2
  have hcast : ((H x : ℂ) ^ 2 - 3 * (y : ℂ) ^ 2) = (q : ℂ) := by dsimp [q]; push_cast; ring
  rw [mul_comm (6 : ℂ), ← div_div, hratio, hexp, hcast]
  change ((((1 : ℂ) / (H x : ℂ) + (δ : ℂ) ^ 2 *
      ((((((α ^ 4 * lam ^ 2 + Wo ^ 2 : ℝ) : ℂ) +
          ((α ^ 2 * Wo - α ^ 2 * lam ^ 2 * Wo : ℝ) : ℂ) * Complex.I) /
          ((α ^ 4 + Wo ^ 2 : ℝ) : ℂ)) / 6) * (g2 : ℂ) * (q : ℂ))) *
      ((cw : ℂ) + (sw : ℂ) * Complex.I))).re = _
  have hsplit :
      ((1 : ℂ) / (H x : ℂ) + (δ : ℂ) ^ 2 *
        ((((((α ^ 4 * lam ^ 2 + Wo ^ 2 : ℝ) : ℂ) +
            ((α ^ 2 * Wo - α ^ 2 * lam ^ 2 * Wo : ℝ) : ℂ) * Complex.I) /
            ((α ^ 4 + Wo ^ 2 : ℝ) : ℂ)) / 6) * (g2 : ℂ) * (q : ℂ))) *
        ((cw : ℂ) + (sw : ℂ) * Complex.I) =
      (((cw / H x + δ ^ 2 * (g2 * q) *
          ((α ^ 4 * lam ^ 2 + Wo ^ 2) * cw -
            (α ^ 2 * Wo - α ^ 2 * lam ^ 2 * Wo) * sw) /
          (6 * (α ^ 4 + Wo ^ 2)) : ℝ) : ℂ) +
        ((sw / H x + δ ^ 2 * (g2 * q) *
          ((α ^ 4 * lam ^ 2 + Wo ^ 2) * sw +
            (α ^ 2 * Wo - α ^ 2 * lam ^ 2 * Wo) * cw) /
          (6 * (α ^ 4 + Wo ^ 2)) : ℝ) : ℂ) * Complex.I) := by
    have hden_c : ((α ^ 4 + Wo ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hHc : (H x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hH_ne x)
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [sigmaDarcy_apply]
  dsimp [cw, sw, g2, q]
  have hHx : H x ≠ 0 := hH_ne x
  field_simp
  ring

/-- Uniform bound on $|\Sigma(t)|$ for $\mathrm{Wo} \ge 0$:
$|\Sigma(t)| \le (\alpha^2 + \mathrm{Wo})(\alpha^2 \lambda^2 + \mathrm{Wo})$. -/
theorem abs_sigmaDarcy_le (α lam : ℝ) {Wo : ℝ} (hWo : 0 ≤ Wo) (t : ℝ) :
    |sigmaDarcy α lam Wo t| ≤ (α ^ 2 + Wo) * (α ^ 2 * lam ^ 2 + Wo) := by
  let A : ℝ := α ^ 4 * lam ^ 2 + Wo ^ 2
  let B : ℝ := α ^ 2 * Wo * (lam ^ 2 - 1)
  let M : ℝ := (α ^ 2 + Wo) * (α ^ 2 * lam ^ 2 + Wo)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsig : sigmaDarcy α lam Wo t = A * Real.cos (Wo * t) + B * Real.sin (Wo * t) := by
    rw [sigmaDarcy_apply]; dsimp [A, B]; ring
  have hcs : (A * Real.cos (Wo * t) + B * Real.sin (Wo * t)) ^ 2 ≤
      (A ^ 2 + B ^ 2) * (Real.cos (Wo * t) ^ 2 + Real.sin (Wo * t) ^ 2) := by
    nlinarith [sq_nonneg (A * Real.sin (Wo * t) - B * Real.cos (Wo * t))]
  have htrig : Real.cos (Wo * t) ^ 2 + Real.sin (Wo * t) ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq (Wo * t)]
  have hid : A ^ 2 + B ^ 2 = (α ^ 4 + Wo ^ 2) * (α ^ 4 * lam ^ 4 + Wo ^ 2) := by
    dsimp [A, B]; ring
  have h1 : α ^ 4 + Wo ^ 2 ≤ (α ^ 2 + Wo) ^ 2 := by nlinarith [sq_nonneg α]
  have h2 : α ^ 4 * lam ^ 4 + Wo ^ 2 ≤ (α ^ 2 * lam ^ 2 + Wo) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg α) (sq_nonneg lam)]
  have hprod : (α ^ 4 + Wo ^ 2) * (α ^ 4 * lam ^ 4 + Wo ^ 2) ≤ M ^ 2 := by
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    dsimp [M]
    nlinarith
  have hsq : sigmaDarcy α lam Wo t ^ 2 ≤ M ^ 2 := by
    rw [hsig]
    calc (A * Real.cos (Wo * t) + B * Real.sin (Wo * t)) ^ 2
        ≤ (A ^ 2 + B ^ 2) * (Real.cos (Wo * t) ^ 2 + Real.sin (Wo * t) ^ 2) := hcs
      _ = A ^ 2 + B ^ 2 := by rw [htrig, mul_one]
      _ = (α ^ 4 + Wo ^ 2) * (α ^ 4 * lam ^ 4 + Wo ^ 2) := hid
      _ ≤ M ^ 2 := hprod
  have habs := abs_le_of_sq_le_sq' hsq hM
  exact abs_le.mpr habs

/-- Upper bound $\Sigma(t) \le (\alpha^2 + \mathrm{Wo})(\alpha^2 \lambda^2 + \mathrm{Wo})$
for $\mathrm{Wo} \ge 0$. -/
theorem sigmaDarcy_le (α lam : ℝ) {Wo : ℝ} (hWo : 0 ≤ Wo) (t : ℝ) :
    sigmaDarcy α lam Wo t ≤ (α ^ 2 + Wo) * (α ^ 2 * lam ^ 2 + Wo) :=
  (le_abs_self _).trans (abs_sigmaDarcy_le α lam hWo t)

/-! ### Brinkman-to-Darcy Interior Convergence as $M \to 0^+$ -/

private lemma complex_cosh_eq (z : ℂ) :
    Complex.cosh z = (Complex.exp z + Complex.exp (-z)) / 2 :=
  Complex.ext rfl rfl

private lemma complex_sinh_eq (z : ℂ) :
    Complex.sinh z = (Complex.exp z - Complex.exp (-z)) / 2 :=
  Complex.ext rfl rfl

private lemma tendsto_sqrt_nhdsGT_zero :
    Tendsto Real.sqrt (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa [Real.sqrt_zero] using
      ((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with M hM
    exact Real.sqrt_pos.mpr hM

private lemma tendsto_exp_neg_div_sqrt {c : ℂ} (hc : 0 < c.re) :
    Tendsto (fun M : ℝ ↦ Complex.exp (-(c / (Real.sqrt M : ℂ))))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hinv : Tendsto (fun M : ℝ ↦ (Real.sqrt M)⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
    tendsto_sqrt_nhdsGT_zero.inv_tendsto_nhdsGT_zero
  have hmul : Tendsto (fun M : ℝ ↦ c.re * (Real.sqrt M)⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
    hinv.const_mul_atTop hc
  have hexp : Tendsto (fun M : ℝ ↦ Real.exp (-(c.re * (Real.sqrt M)⁻¹)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M _
  rw [Complex.norm_exp, Complex.neg_re]
  congr 2
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

private lemma tendsto_sqrt_ofReal_nhdsGT_zero :
    Tendsto (fun M : ℝ ↦ (Real.sqrt M : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hre : Tendsto Real.sqrt (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    (tendsto_nhdsWithin_iff.mp tendsto_sqrt_nhdsGT_zero).1
  simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hre)

/-- Interior convergence of the Brinkman leading-order pressure gradient `P1` to `P1Darcy`
as $M \to 0^+$. -/
theorem tendsto_P1_to_P1Darcy {α Wo : ℝ} {H : ℝ → ℝ} {x : ℝ}
    (hα : α ≠ 0) (hH : 0 < H x) :
    Tendsto (fun M ↦ P1 α Wo M H x) (nhdsWithin 0 (Ioi 0)) (nhds (P1Darcy α Wo H x)) := by
  let ξ : ℂ := xiParam α Wo
  have hξ : ξ ≠ 0 := xiParam_ne_zero hα Wo
  have hre : 0 < ξ.re := re_xiParam_pos hα Wo
  let E2 : ℝ → ℂ := fun M ↦ Complex.exp (-((2 : ℂ) * ξ * (H x : ℂ) / (Real.sqrt M : ℂ)))
  have hE2_re : 0 < ((2 : ℂ) * ξ * (H x : ℂ)).re := by
    have heq : (2 : ℂ) * ξ * (H x : ℂ) = (((2 * H x : ℝ) : ℂ)) * ξ := by push_cast; ring
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (by linarith) hre
  have hE2 : Tendsto E2 (nhdsWithin 0 (Ioi 0)) (nhds 0) := tendsto_exp_neg_div_sqrt hE2_re
  let num : ℝ → ℂ := fun M ↦ (ξ ^ 2 / (α ^ 2 : ℂ)) * ξ * (1 + E2 M)
  let den : ℝ → ℂ := fun M ↦
    (Real.sqrt M : ℂ) * (1 - E2 M) - ξ * (H x : ℂ) * (1 + E2 M)
  have hnum : Tendsto num (nhdsWithin 0 (Ioi 0)) (nhds ((ξ ^ 2 / (α ^ 2 : ℂ)) * ξ)) := by
    simpa [num] using
      ((tendsto_const_nhds (x := (1 : ℂ))).add hE2).const_mul ((ξ ^ 2 / (α ^ 2 : ℂ)) * ξ)
  have hden : Tendsto den (nhdsWithin 0 (Ioi 0)) (nhds (-(ξ * (H x : ℂ)))) := by
    have h1 : Tendsto (fun M ↦ (Real.sqrt M : ℂ) * (1 - E2 M))
        (nhdsWithin 0 (Ioi 0)) (nhds (0 * (1 - 0))) :=
      tendsto_sqrt_ofReal_nhdsGT_zero.mul ((tendsto_const_nhds (x := (1 : ℂ))).sub hE2)
    have h2 : Tendsto (fun M ↦ ξ * (H x : ℂ) * (1 + E2 M))
        (nhdsWithin 0 (Ioi 0)) (nhds (ξ * (H x : ℂ) * (1 + 0))) :=
      ((tendsto_const_nhds (x := (1 : ℂ))).add hE2).const_mul (ξ * (H x : ℂ))
    simpa [den] using h1.sub h2
  have hden_ne : -(ξ * (H x : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hξ (Complex.ofReal_ne_zero.mpr hH.ne'))
  have hlim : ((ξ ^ 2 / (α ^ 2 : ℂ)) * ξ) / (-(ξ * (H x : ℂ))) = P1Darcy α Wo H x := by
    rw [P1Darcy_apply, alpha_sq_add_etaParam_sq_eq]
    dsimp [ξ]
    have ha : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    have hHc : (H x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
    push_cast
    field_simp
  refine (hlim ▸ hnum.div hden hden_ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M hM
  have hMpos : 0 < M := hM
  let z : ℂ := ξ * (H x : ℂ) / (Real.sqrt M : ℂ)
  have hcosh : Complex.cosh z = (Complex.exp z / 2) * (1 + E2 M) := by
    rw [complex_cosh_eq]
    have hexp_mul : Complex.exp z * E2 M = Complex.exp (-z) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [z, E2]
      ring
    rw [← hexp_mul]
    ring
  have hsinh : Complex.sinh z = (Complex.exp z / 2) * (1 - E2 M) := by
    rw [complex_sinh_eq]
    have hexp_mul : Complex.exp z * E2 M = Complex.exp (-z) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [z, E2]
      ring
    rw [← hexp_mul]
    ring
  have hexp2 : Complex.exp z / 2 ≠ 0 := div_ne_zero (Complex.exp_ne_zero z) two_ne_zero
  have hden_M : leadingDenom α Wo M H x ≠ 0 := leadingDenom_ne_zero hα hMpos hH
  have hden_eq : leadingDenom α Wo M H x = (Complex.exp z / 2) * den M := by
    rw [leadingDenom_apply]
    change (Real.sqrt M : ℂ) * Complex.sinh z - ξ * (H x : ℂ) * Complex.cosh z = _
    rw [hsinh, hcosh]
    dsimp [den]
    ring
  have hdenM_ne : den M ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hden_eq
    exact hden_M hden_eq
  rw [P1_apply]
  change num M / den M = (ξ ^ 2 / (α ^ 2 : ℂ)) * ξ * Complex.cosh z / leadingDenom α Wo M H x
  rw [hden_eq, hcosh]
  dsimp [num]
  field_simp

/-- Interior convergence of the Brinkman leading-order axial velocity `up0` to `up0Darcy`
as $M \to 0^+$ for every $0 \le y < H(x)$. -/
theorem tendsto_up0_to_up0Darcy {α Wo : ℝ} {H : ℝ → ℝ} {x y : ℝ}
    (hα : α ≠ 0) (hy0 : 0 ≤ y) (hyH : y < H x) :
    Tendsto (fun M ↦ up0 α Wo M H x y) (nhdsWithin 0 (Ioi 0)) (nhds (up0Darcy H x y)) := by
  have hH : 0 < H x := hy0.trans_lt hyH
  let ξ : ℂ := xiParam α Wo
  have hξ : ξ ≠ 0 := xiParam_ne_zero hα Wo
  have hre : 0 < ξ.re := re_xiParam_pos hα Wo
  let E2 : ℝ → ℂ := fun M ↦ Complex.exp (-((2 : ℂ) * ξ * (H x : ℂ) / (Real.sqrt M : ℂ)))
  let Em : ℝ → ℂ := fun M ↦ Complex.exp (-(ξ * ((H x - y : ℝ) : ℂ) / (Real.sqrt M : ℂ)))
  let Ep : ℝ → ℂ := fun M ↦ Complex.exp (-(ξ * ((H x + y : ℝ) : ℂ) / (Real.sqrt M : ℂ)))
  have hE2_re : 0 < ((2 : ℂ) * ξ * (H x : ℂ)).re := by
    have heq : (2 : ℂ) * ξ * (H x : ℂ) = (((2 * H x : ℝ) : ℂ)) * ξ := by push_cast; ring
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (by linarith) hre
  have hEm_re : 0 < (ξ * ((H x - y : ℝ) : ℂ)).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hre (sub_pos.mpr hyH)
  have hEp_re : 0 < (ξ * ((H x + y : ℝ) : ℂ)).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hre (by linarith)
  have hE2 : Tendsto E2 (nhdsWithin 0 (Ioi 0)) (nhds 0) := tendsto_exp_neg_div_sqrt hE2_re
  have hEm : Tendsto Em (nhdsWithin 0 (Ioi 0)) (nhds 0) := tendsto_exp_neg_div_sqrt hEm_re
  have hEp : Tendsto Ep (nhdsWithin 0 (Ioi 0)) (nhds 0) := tendsto_exp_neg_div_sqrt hEp_re
  let den : ℝ → ℂ := fun M ↦
    (Real.sqrt M : ℂ) * (1 - E2 M) - ξ * (H x : ℂ) * (1 + E2 M)
  have hden : Tendsto den (nhdsWithin 0 (Ioi 0)) (nhds (-(ξ * (H x : ℂ)))) := by
    have h1 : Tendsto (fun M ↦ (Real.sqrt M : ℂ) * (1 - E2 M))
        (nhdsWithin 0 (Ioi 0)) (nhds (0 * (1 - 0))) :=
      tendsto_sqrt_ofReal_nhdsGT_zero.mul ((tendsto_const_nhds (x := (1 : ℂ))).sub hE2)
    have h2 : Tendsto (fun M ↦ ξ * (H x : ℂ) * (1 + E2 M))
        (nhdsWithin 0 (Ioi 0)) (nhds (ξ * (H x : ℂ) * (1 + 0))) :=
      ((tendsto_const_nhds (x := (1 : ℂ))).add hE2).const_mul (ξ * (H x : ℂ))
    simpa [den] using h1.sub h2
  have hden_ne : -(ξ * (H x : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hξ (Complex.ofReal_ne_zero.mpr hH.ne'))
  have hterm1 :
      Tendsto (fun M ↦ -((α ^ 2 : ℂ) / ξ ^ 2) * P1 α Wo M H x)
        (nhdsWithin 0 (Ioi 0)) (nhds (up0Darcy H x y)) := by
    have hlim1 : -((α ^ 2 : ℂ) / ξ ^ 2) * P1Darcy α Wo H x = up0Darcy H x y := by
      rw [P1Darcy_apply, up0Darcy_apply, alpha_sq_add_etaParam_sq_eq]
      have hxi : xiParam α Wo ≠ 0 := hξ
      dsimp [ξ]
      have ha : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
      push_cast
      field_simp
    exact hlim1 ▸ (tendsto_P1_to_P1Darcy hα hH).const_mul _
  have hterm2_quot :
      Tendsto (fun M ↦ ξ * (Em M + Ep M) / den M) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hnum0 :
        Tendsto (fun M ↦ ξ * (Em M + Ep M)) (nhdsWithin 0 (Ioi 0)) (nhds (ξ * (0 + 0))) :=
      (hEm.add hEp).const_mul ξ
    simpa [Pi.div_def] using hnum0.div hden hden_ne
  have hterm2 :
      Tendsto (fun M ↦ a1 α Wo M H x * Complex.cosh (ξ * (y : ℂ) / (Real.sqrt M : ℂ)))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine hterm2_quot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with M hM
    have hMpos : 0 < M := hM
    let z : ℂ := ξ * (H x : ℂ) / (Real.sqrt M : ℂ)
    let w : ℂ := ξ * (y : ℂ) / (Real.sqrt M : ℂ)
    have hcosh_z : Complex.cosh z = (Complex.exp z / 2) * (1 + E2 M) := by
      rw [complex_cosh_eq]
      have hexp_mul : Complex.exp z * E2 M = Complex.exp (-z) := by
        rw [← Complex.exp_add]; congr 1; dsimp [z, E2]; ring
      rw [← hexp_mul]; ring
    have hsinh_z : Complex.sinh z = (Complex.exp z / 2) * (1 - E2 M) := by
      rw [complex_sinh_eq]
      have hexp_mul : Complex.exp z * E2 M = Complex.exp (-z) := by
        rw [← Complex.exp_add]; congr 1; dsimp [z, E2]; ring
      rw [← hexp_mul]; ring
    have hcosh_w : Complex.cosh w = (Complex.exp z / 2) * (Em M + Ep M) := by
      rw [complex_cosh_eq]
      have hexp_m : Complex.exp z * Em M = Complex.exp w := by
        rw [← Complex.exp_add]; congr 1; dsimp [z, w, Em]; push_cast; ring
      have hexp_p : Complex.exp z * Ep M = Complex.exp (-w) := by
        rw [← Complex.exp_add]; congr 1; dsimp [z, w, Ep]; push_cast; ring
      rw [← hexp_m, ← hexp_p]; ring
    have hexp2 : Complex.exp z / 2 ≠ 0 := div_ne_zero (Complex.exp_ne_zero z) two_ne_zero
    have hden_M : leadingDenom α Wo M H x ≠ 0 := leadingDenom_ne_zero hα hMpos hH
    have hden_eq : leadingDenom α Wo M H x = (Complex.exp z / 2) * den M := by
      rw [leadingDenom_apply]
      change (Real.sqrt M : ℂ) * Complex.sinh z - ξ * (H x : ℂ) * Complex.cosh z = _
      rw [hsinh_z, hcosh_z]
      dsimp [den]
      ring
    have hdenM_ne : den M ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hden_eq
      exact hden_M hden_eq
    rw [a1_eq hα hMpos hH]
    change ξ * (Em M + Ep M) / den M = ξ / leadingDenom α Wo M H x * Complex.cosh w
    rw [hden_eq, hcosh_w]
    field_simp
  have hsum := hterm1.add hterm2
  rw [add_zero] at hsum
  refine hsum.congr (fun M ↦ ?_)
  rw [up0_apply]
  dsimp [ξ]
  ring

/-! ### Flow-Reversal Characterization at the Crest -/

/-- Exact crest geometric factor for `wavyWall a` at $x = 1/4$:
$2 H'(1/4)^2 - H''(1/4) H(1/4) = 4\pi^2 a(1 + a)$. -/
theorem crest_geoFactor_wavyWall (a : ℝ) :
    2 * deriv (wavyWall a) (1 / 4) ^ 2 - deriv (deriv (wavyWall a)) (1 / 4) * wavyWall a (1 / 4) =
      4 * Real.pi ^ 2 * a * (1 + a) := by
  have hpi : (2 : ℝ) * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  have hd1 : deriv (wavyWall a) (1 / 4) = 0 := by
    rw [(hasDerivAt_wavyWall a (1 / 4)).deriv, hpi, Real.cos_pi_div_two, mul_zero]
  have hd2 : deriv (deriv (wavyWall a)) (1 / 4) = -4 * Real.pi ^ 2 * a := by
    rw [(hasDerivAt_deriv_wavyWall a (1 / 4)).deriv, hpi, Real.sin_pi_div_two, mul_one]
  rw [hd1, hd2, wavyWall_crest]
  ring

private lemma usDarcy_crest_formula (a lam δ y : ℝ) :
    usDarcy lam δ (wavyWall a) (1 / 4) y =
      1 / (1 + a) + (4 * Real.pi ^ 2 * a * (1 + a) * lam ^ 2 * δ ^ 2 / (6 * (1 + a) ^ 3)) *
        ((1 + a) ^ 2 - 3 * y ^ 2) := by
  rw [usDarcy_apply, crest_geoFactor_wavyWall a, wavyWall_crest]
  ring

/-- Sharp crest flow-reversal threshold for the steady far-from-wall Darcy velocity:
flow reversal occurs on $[0, 1 + a)$ if and only if
$\lambda^2 \delta^2 > \frac{3}{4\pi^2 a (1 + a)}$. -/
theorem usDarcy_crest_reversal_iff {a lam δ : ℝ}
    (ha0 : 0 < a) (hlam : 0 < lam) (hδ : 0 < δ) :
    (∃ y ∈ Ico (0 : ℝ) (1 + a), usDarcy lam δ (wavyWall a) (1 / 4) y < 0) ↔
      3 / (4 * Real.pi ^ 2 * a * (1 + a)) < lam ^ 2 * δ ^ 2 := by
  let Hc : ℝ := 1 + a
  have hHc : 0 < Hc := by dsimp [Hc]; linarith
  have hG : 0 < 4 * Real.pi ^ 2 * a * (1 + a) := by positivity [Real.pi_pos]
  let c : ℝ := 4 * Real.pi ^ 2 * a * Hc * lam ^ 2 * δ ^ 2 / (6 * Hc ^ 3)
  have hc : 0 < c := by dsimp [c]; positivity
  have hform : ∀ y : ℝ,
      usDarcy lam δ (wavyWall a) (1 / 4) y = 1 / Hc + c * (Hc ^ 2 - 3 * y ^ 2) :=
    fun y ↦ by rw [usDarcy_crest_formula]
  have hend : 1 / Hc + c * (Hc ^ 2 - 3 * Hc ^ 2) =
      (1 / Hc) * (1 - (4 * Real.pi ^ 2 * a * (1 + a) * lam ^ 2 * δ ^ 2) / 3) := by
    dsimp [c, Hc]
    field_simp
    ring
  constructor
  · rintro ⟨y, ⟨hy0, hyH⟩, hyneg⟩
    have hy_sq : y ^ 2 < Hc ^ 2 := by nlinarith
    have hlt_end : 1 / Hc + c * (Hc ^ 2 - 3 * Hc ^ 2) <
        usDarcy lam δ (wavyWall a) (1 / 4) y := by
      rw [hform y]
      nlinarith
    have hend_neg : 1 / Hc + c * (Hc ^ 2 - 3 * Hc ^ 2) < 0 := hlt_end.trans hyneg
    rw [hend] at hend_neg
    have hfac_neg : 1 - (4 * Real.pi ^ 2 * a * (1 + a) * lam ^ 2 * δ ^ 2) / 3 < 0 := by
      by_contra hge
      push Not at hge
      have hnonneg : 0 ≤ (1 / Hc) *
          (1 - (4 * Real.pi ^ 2 * a * (1 + a) * lam ^ 2 * δ ^ 2) / 3) :=
        mul_nonneg (one_div_nonneg.mpr hHc.le) hge
      linarith
    have hmul : 3 < 4 * Real.pi ^ 2 * a * (1 + a) * lam ^ 2 * δ ^ 2 := by linarith
    calc 3 / (4 * Real.pi ^ 2 * a * (1 + a))
        < (4 * Real.pi ^ 2 * a * (1 + a) * lam ^ 2 * δ ^ 2) / (4 * Real.pi ^ 2 * a * (1 + a)) :=
          div_lt_div_of_pos_right hmul hG
      _ = lam ^ 2 * δ ^ 2 := by field_simp
  · intro hthresh
    have hmul : 3 < 4 * Real.pi ^ 2 * a * (1 + a) * lam ^ 2 * δ ^ 2 := by
      have h := mul_lt_mul_of_pos_right hthresh hG
      rw [div_mul_cancel₀ _ hG.ne'] at h
      linarith [show 4 * Real.pi ^ 2 * a * (1 + a) * lam ^ 2 * δ ^ 2 =
        lam ^ 2 * δ ^ 2 * (4 * Real.pi ^ 2 * a * (1 + a)) by ring]
    have hend_neg : 1 / Hc + c * (Hc ^ 2 - 3 * Hc ^ 2) < 0 := by
      rw [hend]
      exact mul_neg_of_pos_of_neg (one_div_pos.mpr hHc) (by linarith)
    let f : ℝ → ℝ := fun y ↦ 1 / Hc + c * (Hc ^ 2 - 3 * y ^ 2)
    have hf_cont : Continuous f := by
      dsimp [f]
      exact continuous_const.add (continuous_const.mul (continuous_const.sub
        (continuous_const.mul (continuous_pow 2))))
    have hf_at : f Hc < 0 := hend_neg
    have hev : ∀ᶠ y in 𝓝 Hc, f y < 0 := hf_cont.continuousAt.eventually (Iio_mem_nhds hf_at)
    rcases Metric.mem_nhds_iff.mp hev with ⟨ε, hε, hball⟩
    let d : ℝ := min (ε / 2) (Hc / 2)
    have hd_pos : 0 < d := lt_min (half_pos hε) (half_pos hHc)
    have hd_le_ε : d ≤ ε / 2 := min_le_left _ _
    have hd_le_H : d ≤ Hc / 2 := min_le_right _ _
    refine ⟨Hc - d, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hform]
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, show (Hc - d) - Hc = -d by ring, abs_neg,
      abs_of_pos hd_pos]
    linarith

/-! ### Case-1 Table 2 Errata and Repairs (`manuscript.tex:686, 722`) -/

/-- Composite far-from-wall Darcy velocity at the crest $x = 1/4$ and time step
$t_k = k T_p / 4 = k \pi / 400$ for $\chi = 1$, $\alpha = 10$ ($Da = 0.01$), $\delta = 0.3$,
$a = 0.3$, and $\mathrm{Wo} = 100$. -/
def table2Composite (lam y k : ℝ) : ℝ :=
  uDarcyComposite 1 10 lam (3 / 10) 100 (wavyWall (3 / 10)) (1 / 4) y (k * Real.pi / 400)

theorem table2Composite_def :
    table2Composite = fun lam y k ↦
      uDarcyComposite 1 10 lam (3 / 10) 100 (wavyWall (3 / 10)) (1 / 4) y
        (k * Real.pi / 400) := by rfl

@[simp]
theorem table2Composite_apply (lam y k : ℝ) :
    table2Composite lam y k =
      uDarcyComposite 1 10 lam (3 / 10) 100 (wavyWall (3 / 10)) (1 / 4) y
        (k * Real.pi / 400) := by rfl

private lemma table2Composite_k4_formula (lam y : ℝ) :
    table2Composite lam y 4 =
      ((lam ^ 2 - 1) * (3 / 10) ^ 2 / (12 * (13 / 10) ^ 3)) *
        (4 * Real.pi ^ 2 * (3 / 10) * (13 / 10)) * ((13 / 10) ^ 2 - 3 * y ^ 2) := by
  rw [table2Composite_apply, uDarcyComposite_apply, usDarcy_apply, upDarcy_apply,
    sigmaDarcy_apply, crest_geoFactor_wavyWall, wavyWall_crest]
  have hpi : (100 : ℝ) * (4 * Real.pi / 400) = Real.pi := by ring
  rw [hpi, Real.cos_pi, Real.sin_pi]
  ring

/-- Erratum witness for $t = 4 T_p / 4$ and $\lambda = 1$: `table2Composite` vanishes identically
for all $y \in \mathbb{R}$, refuting the claimed reversal zone $|y| > 0.75$ (Circulation). -/
theorem table2_k4_lam1_identically_zero : ∀ y : ℝ, table2Composite 1 y 4 = 0 := by
  intro y
  rw [table2Composite_k4_formula]
  norm_num

/-- Sharp reversal characterization at $t = 4 T_p / 4$: for every $\lambda > 1$ and
$y \ge 0$, flow reversal occurs if and only if $y > 1.3 / \sqrt{3}$ ($\approx 0.7506$). -/
theorem table2_k4_gt_one_reversal_iff {lam y : ℝ}
    (hlam : 1 < lam) (hy0 : 0 ≤ y) :
    table2Composite lam y 4 < 0 ↔ (13 / 10) / Real.sqrt 3 < y := by
  rw [table2Composite_k4_formula]
  have hpref : 0 < ((lam ^ 2 - 1) * (3 / 10) ^ 2 / (12 * (13 / 10) ^ 3)) *
      (4 * Real.pi ^ 2 * (3 / 10) * (13 / 10)) := by
    have hlam_sq : 0 < lam ^ 2 - 1 := by nlinarith
    positivity [Real.pi_pos]
  have hlt_iff : ((lam ^ 2 - 1) * (3 / 10) ^ 2 / (12 * (13 / 10) ^ 3)) *
        (4 * Real.pi ^ 2 * (3 / 10) * (13 / 10)) * ((13 / 10) ^ 2 - 3 * y ^ 2) < 0 ↔
      (13 / 10) ^ 2 - 3 * y ^ 2 < 0 := by
    constructor
    · intro h
      by_contra hge
      push Not at hge
      linarith [mul_nonneg hpref.le hge]
    · intro h
      exact mul_neg_of_pos_of_neg hpref h
  rw [hlt_iff]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  have hcrit_nonneg : 0 ≤ (13 / 10 : ℝ) / Real.sqrt 3 := by positivity
  constructor
  · intro h
    have hsq : ((13 / 10 : ℝ) / Real.sqrt 3) ^ 2 < y ^ 2 := by
      rw [div_pow, hsq3]
      linarith
    by_contra hle
    push Not at hle
    have hle_sq : y ^ 2 ≤ ((13 / 10 : ℝ) / Real.sqrt 3) ^ 2 := by nlinarith
    linarith
  · intro h
    have hsq : ((13 / 10 : ℝ) / Real.sqrt 3) ^ 2 < y ^ 2 := by nlinarith
    rw [div_pow, hsq3] at hsq
    linarith

/-- At $t = 4 T_p / 4$ with $\lambda > 1$, reversal occurs strictly inside the channel half-width
$[0, H(1/4)) = [0, 1.3)$, witnessing the Table 2 `(Circulation)` classification for
$\lambda \in \{1.25, 1.5, 1.75, 2\}$. -/
theorem table2_k4_gt_one_circulation_exists {lam : ℝ} (hlam : 1 < lam) :
    ∃ y ∈ Ico (0 : ℝ) (wavyWall (3 / 10) (1 / 4)), table2Composite lam y 4 < 0 := by
  refine ⟨1, ⟨by norm_num, by rw [wavyWall_crest]; norm_num⟩, ?_⟩
  rw [table2_k4_gt_one_reversal_iff hlam (by norm_num), div_lt_one (by positivity)]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

private lemma table2Composite_k7_formula (lam y : ℝ) :
    table2Composite lam y 7 =
      (1 + Real.sqrt 2 / 2) / (13 / 10) +
        ((lam ^ 2 + Real.sqrt 2 / 2) * (3 / 10) ^ 2 / (6 * (13 / 10) ^ 3)) *
          (4 * Real.pi ^ 2 * (3 / 10) * (13 / 10)) * ((13 / 10) ^ 2 - 3 * y ^ 2) := by
  rw [table2Composite_apply, uDarcyComposite_apply, usDarcy_apply, upDarcy_apply,
    sigmaDarcy_apply, crest_geoFactor_wavyWall, wavyWall_crest]
  have hcos : Real.cos (100 * (7 * Real.pi / 400)) = Real.sqrt 2 / 2 := by
    have heq : 100 * (7 * Real.pi / 400) = 2 * Real.pi - Real.pi / 4 := by ring
    rw [heq, Real.cos_two_pi_sub, Real.cos_pi_div_four]
  have hsin : Real.sin (100 * (7 * Real.pi / 400)) = -(Real.sqrt 2 / 2) := by
    have heq : 100 * (7 * Real.pi / 400) = 2 * Real.pi - Real.pi / 4 := by ring
    rw [heq, Real.sin_two_pi_sub, Real.sin_pi_div_four]
  rw [hcos, hsin]
  norm_num
  ring

/-- Erratum witness for $t = 7 T_p / 4$ and $\lambda = 1.75$: the point $y = 1.295$ lies
strictly inside $(0, H(0.25)) = (0, 1.3)$ and exhibits negative axial velocity, refuting the
claimed no-circulation range $|y| > 1.3$. -/
theorem table2_k7_lam175_reversal_witness :
    0 < (1295 / 1000 : ℝ) ∧ (1295 / 1000 : ℝ) < wavyWall (3 / 10) (1 / 4) ∧
      table2Composite (7 / 4) (1295 / 1000) 7 < 0 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [wavyWall_crest]; norm_num
  · rw [table2Composite_k7_formula]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsq2_lb : (141 / 100 : ℝ) < Real.sqrt 2 := by nlinarith
    have hsq2_ub : Real.sqrt 2 < (142 / 100 : ℝ) := by nlinarith
    have hpi_lb : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hpi2_lb : (98596 / 10000 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hsimp :
        (1 + Real.sqrt 2 / 2) / (13 / 10) +
            ((7 / 4) ^ 2 + Real.sqrt 2 / 2) * (3 / 10) ^ 2 / (6 * (13 / 10) ^ 3) *
              (4 * Real.pi ^ 2 * (3 / 10) * (13 / 10)) *
              ((13 / 10) ^ 2 - 3 * (1295 / 1000) ^ 2) =
          (1 + Real.sqrt 2 / 2) / (13 / 10) -
            ((7 / 4 : ℝ) ^ 2 + Real.sqrt 2 / 2) * Real.pi ^ 2 *
              (9 * 3341075 / (845 * 1000000)) := by
      ring
    have hprod :
        (37675 / 10000 : ℝ) * (98596 / 10000) <
          ((7 / 4 : ℝ) ^ 2 + Real.sqrt 2 / 2) * Real.pi ^ 2 := by
      nlinarith
    rw [hsimp]
    linarith

end Papers.arxiv_2510_08729

end
