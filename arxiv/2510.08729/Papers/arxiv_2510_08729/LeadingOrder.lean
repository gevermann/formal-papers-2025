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
public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Leading-Order $O(1)$ Pulsatile and Steady Solution

Closed-form leading-order ($O(1)$) pulsatile velocity and pressure solution (`P1`, `a1`, `up0`,
`vp0`, `Pp0`) for an arbitrary smooth upper wall profile $H$, together with $C^n$ regularity,
moving-boundary Leibniz differentiation (`hasDerivAt_integral_upper_complex`,
`wall_normal_vel_zero_of_const_flux`), verification of `IsLeadingOrderPulsatile`, uniqueness
(`leadingOrder_unique`, `leadingOrder_unique_of_contDiff`), and the steady ($\mathrm{Wo} = 0$)
specialization and sign properties (`P1Steady_neg`, `us0_pos`).

## Main declarations

- `Papers.arxiv_2510_08729.leadingDenom`, `Papers.arxiv_2510_08729.P1`,
  `Papers.arxiv_2510_08729.a1`, `Papers.arxiv_2510_08729.up0`,
  `Papers.arxiv_2510_08729.vp0`, `Papers.arxiv_2510_08729.Pp0`: leading-order pulsatile
  solution fields.
- `Papers.arxiv_2510_08729.contDiff_leadingDenom`, `Papers.arxiv_2510_08729.contDiff_P1`,
  `Papers.arxiv_2510_08729.contDiff_a1`, `Papers.arxiv_2510_08729.contDiff_up0`,
  `Papers.arxiv_2510_08729.contDiff_vp0`: $C^n$ smoothness API for higher-order terms.
- `Papers.arxiv_2510_08729.hasDerivAt_integral_upper_complex`,
  `Papers.arxiv_2510_08729.wall_normal_vel_zero_of_const_flux`: complex moving-boundary
  Leibniz rule and constant-flux wall-impermeability theorem.
- `Papers.arxiv_2510_08729.isLeadingOrderPulsatile_solution`,
  `Papers.arxiv_2510_08729.leadingOrder_unique`,
  `Papers.arxiv_2510_08729.leadingOrder_unique_of_contDiff`: BVP existence and uniqueness.
- `Papers.arxiv_2510_08729.P1Steady`, `Papers.arxiv_2510_08729.us0`,
  `Papers.arxiv_2510_08729.P1Steady_neg`, `Papers.arxiv_2510_08729.us0_pos`: steady
  ($\mathrm{Wo} = 0$) pressure gradient and axial velocity with sign properties.

## Source correspondence

- `manuscript.tex:247-286` (Section 3.1: The leading-order problem, Eqs. (250)-(284)).
- `manuscript.tex:313-321` (Leading-order transverse velocity `v_{p_0}`, Eqs. (315)-(320)).
- `manuscript.tex:231, 245` (Steady case obtained by setting $\eta = 0$, i.e. $\mathrm{Wo} = 0$).

## Formalization Notes

None in Section 3.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_08729

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Closed-Form $O(1)$ Definitions -/

/-- Leading-order complex Brinkman flux denominator
$\sqrt{M}\sinh(\xi H(x)/\sqrt{M}) - \xi H(x)\cosh(\xi H(x)/\sqrt{M})$ (`manuscript.tex:284`). -/
def leadingDenom (α Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℂ :=
  (Real.sqrt M : ℂ) * Complex.sinh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) -
    xiParam α Wo * (H x : ℂ) * Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ))

theorem leadingDenom_def (α Wo M : ℝ) (H : ℝ → ℝ) :
    leadingDenom α Wo M H = fun x ↦
      (Real.sqrt M : ℂ) * Complex.sinh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) -
        xiParam α Wo * (H x : ℂ) *
          Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) := by rfl

@[simp]
theorem leadingDenom_apply (α Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    leadingDenom α Wo M H x =
      (Real.sqrt M : ℂ) * Complex.sinh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) -
        xiParam α Wo * (H x : ℂ) *
          Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) := by rfl

theorem leadingDenom_ne_zero {α Wo M : ℝ} {H : ℝ → ℝ} (hα : α ≠ 0) (hM : 0 < M)
    {x : ℝ} (hH : 0 < H x) : leadingDenom α Wo M H x ≠ 0 :=
  brinkmanDenom_ne_zero hα hM hH

/-- Leading-order pulsatile axial pressure gradient $P_1(x)$ (`manuscript.tex:284`). -/
def P1 (α Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℂ :=
  (xiParam α Wo ^ 2 / (α ^ 2 : ℂ)) * xiParam α Wo *
    Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) / leadingDenom α Wo M H x

theorem P1_def (α Wo M : ℝ) (H : ℝ → ℝ) :
    P1 α Wo M H = fun x ↦
      (xiParam α Wo ^ 2 / (α ^ 2 : ℂ)) * xiParam α Wo *
        Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) /
        leadingDenom α Wo M H x := by rfl

@[simp]
theorem P1_apply (α Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    P1 α Wo M H x =
      (xiParam α Wo ^ 2 / (α ^ 2 : ℂ)) * xiParam α Wo *
        Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) /
        leadingDenom α Wo M H x := by rfl

/-- Leading-order pulsatile cosh coefficient $a_1(x)$ (`manuscript.tex:274`). -/
def a1 (α Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℂ :=
  (α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x /
    Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ))

theorem a1_def (α Wo M : ℝ) (H : ℝ → ℝ) :
    a1 α Wo M H = fun x ↦
      (α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x /
        Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) := by rfl

@[simp]
theorem a1_apply (α Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    a1 α Wo M H x =
      (α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x /
        Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) := by rfl

/-- Simplified closed form $a_1(x) = \xi / \mathrm{leadingDenom}(x)$. -/
theorem a1_eq {α Wo M : ℝ} {H : ℝ → ℝ} (hα : α ≠ 0) (hM : 0 < M) {x : ℝ} (hH : 0 < H x) :
    a1 α Wo M H x = xiParam α Wo / leadingDenom α Wo M H x := by
  rw [a1_apply, P1_apply]
  have hxi : xiParam α Wo ≠ 0 := xiParam_ne_zero hα Wo
  have ha : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hc : Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) ≠ 0 :=
    cosh_xi_ne_zero hα hM hH
  have hd : leadingDenom α Wo M H x ≠ 0 := leadingDenom_ne_zero hα hM hH
  field_simp

/-- Leading-order pulsatile axial velocity $u_{p_0}(x, y)$ (`manuscript.tex:271`, $a_2 = 0$). -/
def up0 (α Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) : ℂ :=
  -(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x +
    a1 α Wo M H x * Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))

theorem up0_def (α Wo M : ℝ) (H : ℝ → ℝ) :
    up0 α Wo M H = fun x (y : ℝ) ↦
      -(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x +
        a1 α Wo M H x * Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by rfl

@[simp]
theorem up0_apply (α Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    up0 α Wo M H x y =
      -(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x +
        a1 α Wo M H x * Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by rfl

/-- Factored form of `up0` exhibiting vanishing at the wall $y = H(x)$. -/
theorem up0_eq_a1_mul_sub {α Wo M : ℝ} {H : ℝ → ℝ} (hα : α ≠ 0) (hM : 0 < M)
    {x : ℝ} (hH : 0 < H x) (y : ℝ) :
    up0 α Wo M H x y =
      a1 α Wo M H x *
        (Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) -
          Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ))) := by
  have hc : Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) ≠ 0 :=
    cosh_xi_ne_zero hα hM hH
  rw [up0_apply, a1_apply]; field_simp; ring

/-- Leading-order pulsatile transverse velocity $v_{p_0}(x, y)$
(`manuscript.tex:315`, $b_1 = 0$). -/
def vp0 (α Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) : ℂ :=
  ((α ^ 2 : ℂ) / xiParam α Wo ^ 2) * deriv (P1 α Wo M H) x * (y : ℂ) -
    ((Real.sqrt M : ℂ) / xiParam α Wo) * deriv (a1 α Wo M H) x *
      Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))

theorem vp0_def (α Wo M : ℝ) (H : ℝ → ℝ) :
    vp0 α Wo M H = fun x (y : ℝ) ↦
      ((α ^ 2 : ℂ) / xiParam α Wo ^ 2) * deriv (P1 α Wo M H) x * (y : ℂ) -
        ((Real.sqrt M : ℂ) / xiParam α Wo) * deriv (a1 α Wo M H) x *
          Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by rfl

@[simp]
theorem vp0_apply (α Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    vp0 α Wo M H x y =
      ((α ^ 2 : ℂ) / xiParam α Wo ^ 2) * deriv (P1 α Wo M H) x * (y : ℂ) -
        ((Real.sqrt M : ℂ) / xiParam α Wo) * deriv (a1 α Wo M H) x *
          Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by rfl

/-- Leading-order pulsatile pressure $P_{p_0}(x, y) = \int_0^x P_1(t)\,\mathrm{d}t$. -/
def Pp0 (α Wo M : ℝ) (H : ℝ → ℝ) (x _y : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..x, P1 α Wo M H t

theorem Pp0_def (α Wo M : ℝ) (H : ℝ → ℝ) :
    Pp0 α Wo M H = fun x _y ↦ ∫ t in (0 : ℝ)..x, P1 α Wo M H t := by rfl

@[simp]
theorem Pp0_apply (α Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    Pp0 α Wo M H x y = ∫ t in (0 : ℝ)..x, P1 α Wo M H t := by rfl

theorem Pp0_zero (α Wo M : ℝ) (H : ℝ → ℝ) (y : ℝ) : Pp0 α Wo M H 0 y = 0 := by simp [Pp0_apply]

/-! ### Smoothness and Differentiability API -/

private lemma contDiff_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ (f x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

private lemma contDiff_cosh_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (c : ℂ) {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ Complex.cosh (c * (f x : ℂ))) :=
  (Complex.contDiff_cosh.restrict_scalars ℝ).comp (contDiff_const.mul (contDiff_ofReal_comp hf))

private lemma contDiff_sinh_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (c : ℂ) {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ Complex.sinh (c * (f x : ℂ))) :=
  (Complex.contDiff_sinh.restrict_scalars ℝ).comp (contDiff_const.mul (contDiff_ofReal_comp hf))

private lemma continuous_cosh_scaled {E : Type*} [TopologicalSpace E] (c : ℂ) {f : E → ℝ}
    (hf : Continuous f) : Continuous (fun x ↦ Complex.cosh (c * (f x : ℂ))) :=
  Complex.continuous_cosh.comp (continuous_const.mul (Complex.continuous_ofReal.comp hf))

private lemma continuous_sinh_scaled {E : Type*} [TopologicalSpace E] (c : ℂ) {f : E → ℝ}
    (hf : Continuous f) : Continuous (fun x ↦ Complex.sinh (c * (f x : ℂ))) :=
  Complex.continuous_sinh.comp (continuous_const.mul (Complex.continuous_ofReal.comp hf))

private lemma differentiableAt_cosh_scaled (c : ℂ) {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun t ↦ Complex.cosh (c * (f t : ℂ))) x :=
  (contDiff_cosh_scaled (n := 1) c (contDiff_id : ContDiff ℝ 1 id)).differentiable
    one_ne_zero (f x) |>.comp x hf

private lemma differentiableAt_sinh_scaled (c : ℂ) {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun t ↦ Complex.sinh (c * (f t : ℂ))) x :=
  (contDiff_sinh_scaled (n := 1) c (contDiff_id : ContDiff ℝ 1 id)).differentiable
    one_ne_zero (f x) |>.comp x hf

theorem contDiff_leadingDenom {n : WithTop ℕ∞} (α Wo M : ℝ) {H : ℝ → ℝ}
    (hH : ContDiff ℝ n H) : ContDiff ℝ n (leadingDenom α Wo M H) := by
  have heq : leadingDenom α Wo M H = fun x ↦
      (Real.sqrt M : ℂ) * Complex.sinh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H x : ℂ)) -
        xiParam α Wo * (H x : ℂ) *
          Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H x : ℂ)) := by
    funext x; simp only [leadingDenom_apply, div_mul_eq_mul_div]
  rw [heq]
  exact (contDiff_const.mul (contDiff_sinh_scaled _ hH)).sub
    ((contDiff_const.mul (contDiff_ofReal_comp hH)).mul (contDiff_cosh_scaled _ hH))

theorem contDiff_P1 {n : WithTop ℕ∞} {α Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (P1 α Wo M H) := by
  have heq : P1 α Wo M H = fun x ↦
      ((xiParam α Wo ^ 2 / (α ^ 2 : ℂ)) * xiParam α Wo *
        Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H x : ℂ))) *
        (leadingDenom α Wo M H x)⁻¹ := by
    funext x; simp only [P1_apply, div_eq_mul_inv]; ring_nf
  rw [heq]
  exact (contDiff_const.mul (contDiff_cosh_scaled _ hH)).mul
    ((contDiff_leadingDenom α Wo M hH).inv fun x ↦ leadingDenom_ne_zero hα hM (hH_pos x))

theorem contDiff_a1 {n : WithTop ℕ∞} {α Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (a1 α Wo M H) := by
  have heq : a1 α Wo M H = fun x ↦ xiParam α Wo * (leadingDenom α Wo M H x)⁻¹ := by
    funext x; rw [a1_eq hα hM (hH_pos x), div_eq_mul_inv]
  rw [heq]
  exact contDiff_const.mul
    ((contDiff_leadingDenom α Wo M hH).inv fun x ↦ leadingDenom_ne_zero hα hM (hH_pos x))

theorem contDiff_up0 {n : WithTop ℕ∞} {α Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (Function.uncurry (up0 α Wo M H)) := by
  have heq : Function.uncurry (up0 α Wo M H) = fun p : ℝ × ℝ ↦
      (-(α ^ 2 : ℂ) / xiParam α Wo ^ 2) * P1 α Wo M H p.1 +
        a1 α Wo M H p.1 * Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (p.2 : ℂ)) := by
    funext ⟨x, y⟩; simp only [Function.uncurry_apply_pair, up0_apply, div_mul_eq_mul_div]
  rw [heq]
  exact (contDiff_const.mul ((contDiff_P1 hα hM hH_pos hH).comp contDiff_fst)).add
    (((contDiff_a1 hα hM hH_pos hH).comp contDiff_fst).mul
      (contDiff_cosh_scaled _ contDiff_snd))

theorem contDiff_vp0 {n : WithTop ℕ∞} {α Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ (n + 1) H) :
    ContDiff ℝ n (Function.uncurry (vp0 α Wo M H)) := by
  have hdP : ContDiff ℝ n (deriv (P1 α Wo M H)) := (contDiff_P1 hα hM hH_pos hH).deriv'
  have hda : ContDiff ℝ n (deriv (a1 α Wo M H)) := (contDiff_a1 hα hM hH_pos hH).deriv'
  have heq : Function.uncurry (vp0 α Wo M H) = fun p : ℝ × ℝ ↦
      ((α ^ 2 : ℂ) / xiParam α Wo ^ 2) * deriv (P1 α Wo M H) p.1 * (p.2 : ℂ) -
        ((Real.sqrt M : ℂ) / xiParam α Wo) * deriv (a1 α Wo M H) p.1 *
          Complex.sinh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (p.2 : ℂ)) := by
    funext ⟨x, y⟩; simp only [Function.uncurry_apply_pair, vp0_apply, div_mul_eq_mul_div]
  rw [heq]
  exact ((contDiff_const.mul (hdP.comp contDiff_fst)).mul (contDiff_ofReal_comp contDiff_snd)).sub
    ((contDiff_const.mul (hda.comp contDiff_fst)).mul (contDiff_sinh_scaled _ contDiff_snd))

theorem contDiff_vp0_nat {m : ℕ} {α Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ (m + 1) H) :
    ContDiff ℝ m (Function.uncurry (vp0 α Wo M H)) :=
  contDiff_vp0 hα hM hH_pos (by simpa using hH)

theorem contDiff_vp0_infty {α Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (vp0 α Wo M H)) :=
  contDiff_vp0 hα hM hH_pos (by simpa using hH)

theorem differentiableAt_leadingDenom {α Wo M : ℝ} {H : ℝ → ℝ} {x : ℝ}
    (hH : DifferentiableAt ℝ H x) : DifferentiableAt ℝ (leadingDenom α Wo M H) x := by
  have heq : leadingDenom α Wo M H = fun t ↦
      (Real.sqrt M : ℂ) * Complex.sinh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H t : ℂ)) -
        xiParam α Wo * (H t : ℂ) *
          Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H t : ℂ)) := by
    funext t; simp only [leadingDenom_apply, div_mul_eq_mul_div]
  rw [heq]
  have hHc : DifferentiableAt ℝ (fun t ↦ (H t : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hH
  exact ((differentiableAt_const _).mul (differentiableAt_sinh_scaled _ hH)).sub
    (((differentiableAt_const _).mul hHc).mul (differentiableAt_cosh_scaled _ hH))

theorem differentiableAt_P1 {α Wo M : ℝ} {H : ℝ → ℝ} {x : ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hHx : 0 < H x) (hH : DifferentiableAt ℝ H x) :
    DifferentiableAt ℝ (P1 α Wo M H) x := by
  have heq : P1 α Wo M H = fun t ↦
      ((xiParam α Wo ^ 2 / (α ^ 2 : ℂ)) * xiParam α Wo *
        Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H t : ℂ))) /
        leadingDenom α Wo M H t := by
    funext t; simp only [P1_apply, div_mul_eq_mul_div]
  rw [heq]
  exact ((differentiableAt_const _).mul (differentiableAt_cosh_scaled _ hH)).div
    (differentiableAt_leadingDenom hH) (leadingDenom_ne_zero hα hM hHx)

theorem differentiableAt_a1 {α Wo M : ℝ} {H : ℝ → ℝ} {x : ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hHx : 0 < H x) (hH : DifferentiableAt ℝ H x) :
    DifferentiableAt ℝ (a1 α Wo M H) x := by
  have heq : a1 α Wo M H = fun t ↦
      (α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H t /
        Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H t : ℂ)) := by
    funext t; simp only [a1_apply, div_mul_eq_mul_div]
  rw [heq]
  have hc : Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H x : ℂ)) ≠ 0 := by
    simpa only [div_mul_eq_mul_div] using cosh_xi_ne_zero (Wo := Wo) hα hM hHx
  exact ((differentiableAt_const _).mul (differentiableAt_P1 hα hM hHx hH)).div
    (differentiableAt_cosh_scaled _ hH) hc

/-! ### Explicit Partial Derivatives of `Pp0`, `up0`, `vp0` -/

theorem hasDerivAt_Pp0_x {α Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ t : ℝ, 0 < H t) (hH : Continuous H) (x y : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ Pp0 α Wo M H x' y) (P1 α Wo M H x) x := by
  have hP1c : Continuous (P1 α Wo M H) := by
    have hden : Continuous (leadingDenom α Wo M H) := by
      have heq' : leadingDenom α Wo M H = fun t ↦
          (Real.sqrt M : ℂ) * Complex.sinh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H t : ℂ)) -
            xiParam α Wo * (H t : ℂ) *
              Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H t : ℂ)) := by
        funext t; simp only [leadingDenom_apply, div_mul_eq_mul_div]
      rw [heq']
      exact (continuous_const.mul (continuous_sinh_scaled _ hH)).sub
        ((continuous_const.mul (Complex.continuous_ofReal.comp hH)).mul
          (continuous_cosh_scaled _ hH))
    have hP_eq : P1 α Wo M H = fun t ↦ ((xiParam α Wo ^ 2 / (α ^ 2 : ℂ)) * xiParam α Wo *
        Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H t : ℂ))) /
        leadingDenom α Wo M H t := by
      funext t; simp only [P1_apply, div_mul_eq_mul_div]
    rw [hP_eq]
    exact (continuous_const.mul (continuous_cosh_scaled _ hH)).div hden
      fun t ↦ leadingDenom_ne_zero hα hM (hH_pos t)
  simpa [Pp0_apply] using intervalIntegral.integral_hasDerivAt_right
    (hP1c.intervalIntegrable 0 x) hP1c.stronglyMeasurable.stronglyMeasurableAtFilter
    hP1c.continuousAt

theorem partialX_Pp0 {α Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ t : ℝ, 0 < H t) (hH : Continuous H) (x y : ℝ) :
    partialX (Pp0 α Wo M H) x y = P1 α Wo M H x :=
  partialX_eq_of_hasDerivAt (hasDerivAt_Pp0_x hα hM hH_pos hH x y)

theorem partialY_Pp0 (α Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    partialY (Pp0 α Wo M H) x y = 0 := by
  rw [partialY_apply]; exact deriv_const y (Pp0 α Wo M H x 0)

private lemma hasDerivAt_ofReal_mul_const (c : ℂ) (y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ c * (y' : ℂ)) c y := by
  simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).const_mul c

private lemma hasDerivAt_cosh_arg (k : ℂ) (y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ Complex.cosh (k * (y' : ℂ))) (k * Complex.sinh (k * (y : ℂ))) y := by
  have hc := HasDerivAt.comp (x := y) (Complex.hasDerivAt_cosh (k * (y : ℂ)))
    (hasDerivAt_ofReal_mul_const k y)
  exact hc.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_sinh_arg (k : ℂ) (y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ Complex.sinh (k * (y' : ℂ))) (k * Complex.cosh (k * (y : ℂ))) y := by
  have hc := HasDerivAt.comp (x := y) (Complex.hasDerivAt_sinh (k * (y : ℂ)))
    (hasDerivAt_ofReal_mul_const k y)
  exact hc.congr_deriv (mul_comm _ _)

theorem hasDerivAt_up0_y (α Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ up0 α Wo M H x y')
      (a1 α Wo M H x * (xiParam α Wo / (Real.sqrt M : ℂ)) *
        Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))) y := by
  let k : ℂ := xiParam α Wo / (Real.sqrt M : ℂ)
  have harg : ∀ y' : ℝ, xiParam α Wo * (y' : ℂ) / (Real.sqrt M : ℂ) = k * (y' : ℂ) := fun y' ↦ by
    dsimp [k]; ring
  have hfun : (fun y' : ℝ ↦ up0 α Wo M H x y') = fun y' : ℝ ↦
      -(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x +
        a1 α Wo M H x * Complex.cosh (k * (y' : ℂ)) := by
    funext y'; simp only [up0_apply, harg]
  rw [hfun]
  have hd := (hasDerivAt_const y (-(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x)).add
    ((hasDerivAt_cosh_arg k y).const_mul (a1 α Wo M H x))
  refine hd.congr_deriv ?_; dsimp [k]; rw [zero_add, ← harg y]; ring

theorem partialY_up0 (α Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    partialY (up0 α Wo M H) x y =
      a1 α Wo M H x * (xiParam α Wo / (Real.sqrt M : ℂ)) *
        Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) :=
  partialY_eq_of_hasDerivAt (hasDerivAt_up0_y α Wo M H x y)

theorem partialY_up0_zero (α Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    partialY (up0 α Wo M H) x 0 = 0 := by
  rw [partialY_up0]; simp

theorem partialYY_up0 (α Wo : ℝ) {M : ℝ} (hM : 0 ≤ M) (H : ℝ → ℝ) (x y : ℝ) :
    partialYY (up0 α Wo M H) x y =
      a1 α Wo M H x * (xiParam α Wo ^ 2 / (M : ℂ)) *
        Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by
  let k : ℂ := xiParam α Wo / (Real.sqrt M : ℂ)
  have harg : ∀ y' : ℝ, xiParam α Wo * (y' : ℂ) / (Real.sqrt M : ℂ) = k * (y' : ℂ) := fun y' ↦ by
    dsimp [k]; ring
  have hfun : (fun y' : ℝ ↦ partialY (up0 α Wo M H) x y') = fun y' : ℝ ↦
      (a1 α Wo M H x * k) * Complex.sinh (k * (y' : ℂ)) := by
    funext y'; rw [partialY_up0, harg]
  rw [partialYY_apply, hfun, ((hasDerivAt_sinh_arg k y).const_mul (a1 α Wo M H x * k)).deriv]
  have hsqM : (Real.sqrt M : ℂ) ^ 2 = (M : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hM]
  rw [← harg y]; dsimp [k]
  calc a1 α Wo M H x * (xiParam α Wo / (Real.sqrt M : ℂ)) *
        ((xiParam α Wo / (Real.sqrt M : ℂ)) *
          Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)))
      = a1 α Wo M H x * (xiParam α Wo ^ 2 / (Real.sqrt M : ℂ) ^ 2) *
          Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by ring
    _ = a1 α Wo M H x * (xiParam α Wo ^ 2 / (M : ℂ)) *
          Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by rw [hsqM]

theorem up0_ode {α Wo M : ℝ} (hα : α ≠ 0) (hM : 0 < M) (H : ℝ → ℝ) (x y : ℝ) :
    xiParam α Wo ^ 2 * up0 α Wo M H x y - (M : ℂ) * partialYY (up0 α Wo M H) x y =
      -(((α ^ 2 : ℝ) : ℂ) * P1 α Wo M H x) := by
  have hxi : xiParam α Wo ≠ 0 := xiParam_ne_zero hα Wo
  have hM0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  rw [up0_apply, partialYY_up0 α Wo hM.le H x y]; push_cast; field_simp; ring

theorem partialX_up0 {α Wo M : ℝ} {H : ℝ → ℝ} {x : ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hHx : 0 < H x) (hH : DifferentiableAt ℝ H x) (y : ℝ) :
    partialX (up0 α Wo M H) x y =
      -(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * deriv (P1 α Wo M H) x +
        deriv (a1 α Wo M H) x * Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by
  have hd := ((differentiableAt_P1 (Wo := Wo) hα hM hHx hH).hasDerivAt.const_mul
    (-(α ^ 2 : ℂ) / xiParam α Wo ^ 2)).add
    ((differentiableAt_a1 (Wo := Wo) hα hM hHx hH).hasDerivAt.mul_const
      (Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))))
  have hfun : (fun x' : ℝ ↦ up0 α Wo M H x' y) = fun x' : ℝ ↦
      -(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x' +
        a1 α Wo M H x' * Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by
    funext x'; exact up0_apply α Wo M H x' y
  exact partialX_eq_of_hasDerivAt (by rw [hfun]; exact hd)

theorem hasDerivAt_vp0_y (α Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ vp0 α Wo M H x y')
      (((α ^ 2 : ℂ) / xiParam α Wo ^ 2) * deriv (P1 α Wo M H) x -
        ((Real.sqrt M : ℂ) / xiParam α Wo) * (xiParam α Wo / (Real.sqrt M : ℂ)) *
          deriv (a1 α Wo M H) x *
          Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))) y := by
  let k : ℂ := xiParam α Wo / (Real.sqrt M : ℂ)
  have harg : ∀ y' : ℝ, xiParam α Wo * (y' : ℂ) / (Real.sqrt M : ℂ) = k * (y' : ℂ) := fun y' ↦ by
    dsimp [k]; ring
  have hfun : (fun y' : ℝ ↦ vp0 α Wo M H x y') = fun y' : ℝ ↦
      (((α ^ 2 : ℂ) / xiParam α Wo ^ 2) * deriv (P1 α Wo M H) x) * (y' : ℂ) -
        (((Real.sqrt M : ℂ) / xiParam α Wo) * deriv (a1 α Wo M H) x) *
          Complex.sinh (k * (y' : ℂ)) := by
    funext y'; simp only [vp0_apply, harg]
  rw [hfun]
  have hd := (hasDerivAt_ofReal_mul_const
    (((α ^ 2 : ℂ) / xiParam α Wo ^ 2) * deriv (P1 α Wo M H) x) y).sub
    ((hasDerivAt_sinh_arg k y).const_mul
      (((Real.sqrt M : ℂ) / xiParam α Wo) * deriv (a1 α Wo M H) x))
  refine hd.congr_deriv ?_; dsimp [k]; rw [← harg y]; ring

theorem partialY_vp0 {α Wo M : ℝ} (hα : α ≠ 0) (hM : 0 < M) (H : ℝ → ℝ) (x y : ℝ) :
    partialY (vp0 α Wo M H) x y =
      ((α ^ 2 : ℂ) / xiParam α Wo ^ 2) * deriv (P1 α Wo M H) x -
        deriv (a1 α Wo M H) x * Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by
  have hxi : xiParam α Wo ≠ 0 := xiParam_ne_zero hα Wo
  have hsqM : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne'
  rw [partialY_eq_of_hasDerivAt (hasDerivAt_vp0_y α Wo M H x y)]
  field_simp

theorem partialYY_vp0 {α Wo M : ℝ} (hα : α ≠ 0) (hM : 0 < M) (H : ℝ → ℝ) (x y : ℝ) :
    partialYY (vp0 α Wo M H) x y =
      -(xiParam α Wo / (Real.sqrt M : ℂ)) * deriv (a1 α Wo M H) x *
        Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by
  let k : ℂ := xiParam α Wo / (Real.sqrt M : ℂ)
  have harg : ∀ y' : ℝ, xiParam α Wo * (y' : ℂ) / (Real.sqrt M : ℂ) = k * (y' : ℂ) := fun y' ↦ by
    dsimp [k]; ring
  have hfun : (fun y' : ℝ ↦ partialY (vp0 α Wo M H) x y') = fun y' : ℝ ↦
      ((α ^ 2 : ℂ) / xiParam α Wo ^ 2) * deriv (P1 α Wo M H) x -
        deriv (a1 α Wo M H) x * Complex.cosh (k * (y' : ℂ)) := by
    funext y'; rw [partialY_vp0 hα hM H x y', harg]
  rw [partialYY_apply, hfun]
  have hd := (hasDerivAt_const y (((α ^ 2 : ℂ) / xiParam α Wo ^ 2) * deriv (P1 α Wo M H) x)).sub
    ((hasDerivAt_cosh_arg k y).const_mul (deriv (a1 α Wo M H) x))
  exact hd.deriv.trans (by dsimp [k]; rw [← harg y]; ring)

theorem partialX_up0_add_partialY_vp0 {α Wo M : ℝ} {H : ℝ → ℝ} {x : ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hHx : 0 < H x) (hH : DifferentiableAt ℝ H x) (y : ℝ) :
    partialX (up0 α Wo M H) x y + partialY (vp0 α Wo M H) x y = 0 := by
  rw [partialX_up0 hα hM hHx hH y, partialY_vp0 hα hM H x y]; ring

theorem partialXX_up0 {α Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ t : ℝ, 0 < H t) (hH : ContDiff ℝ 2 H) (x y : ℝ) :
    partialXX (up0 α Wo M H) x y =
      -(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * deriv (deriv (P1 α Wo M H)) x +
        deriv (deriv (a1 α Wo M H)) x *
          Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by
  have hH2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) H := by simpa only [one_add_one_eq_two] using hH
  have hdH : ∀ t : ℝ, DifferentiableAt ℝ H t := fun t ↦ hH.differentiable (by norm_num) t
  have hP2 : DifferentiableAt ℝ (deriv (P1 α Wo M H)) x :=
    ((contDiff_P1 hα hM hH_pos hH2).deriv'.differentiable one_ne_zero) x
  have ha2 : DifferentiableAt ℝ (deriv (a1 α Wo M H)) x :=
    ((contDiff_a1 hα hM hH_pos hH2).deriv'.differentiable one_ne_zero) x
  have hfun : (fun x' : ℝ ↦ partialX (up0 α Wo M H) x' y) = fun x' : ℝ ↦
      -(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * deriv (P1 α Wo M H) x' +
        deriv (a1 α Wo M H) x' *
          Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by
    funext x'; exact partialX_up0 hα hM (hH_pos x') (hdH x') y
  rw [partialXX_apply, hfun]
  exact ((hP2.hasDerivAt.const_mul (-(α ^ 2 : ℂ) / xiParam α Wo ^ 2)).add
    (ha2.hasDerivAt.mul_const (Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))))).deriv

theorem up0_wall_eq_zero {α Wo M : ℝ} {H : ℝ → ℝ} (hα : α ≠ 0) (hM : 0 < M)
    {x : ℝ} (hH : 0 < H x) : up0 α Wo M H x (H x) = 0 := by
  rw [up0_eq_a1_mul_sub hα hM hH, sub_self, mul_zero]

theorem vp0_centerline_eq_zero (α Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    vp0 α Wo M H x 0 = 0 := by simp [vp0_apply]

theorem integral_up0_eq_one {α Wo M : ℝ} {H : ℝ → ℝ} (hα : α ≠ 0) (hM : 0 < M)
    {x : ℝ} (hH : 0 < H x) : ∫ y in (0 : ℝ)..(H x), up0 α Wo M H x y = 1 := by
  let k : ℂ := xiParam α Wo / (Real.sqrt M : ℂ)
  let F : ℝ → ℂ := fun y ↦
    (-(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x) * (y : ℂ) +
      a1 α Wo M H x / k * Complex.sinh (k * (y : ℂ))
  have hk : k ≠ 0 := div_ne_zero (xiParam_ne_zero hα Wo)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne')
  have harg : ∀ y : ℝ, xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ) = k * (y : ℂ) := fun y ↦ by
    dsimp [k]; ring
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) (H x), HasDerivAt F (up0 α Wo M H x y) y := fun y _ ↦ by
    refine ((hasDerivAt_ofReal_mul_const
      (-(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x) y).add
      ((hasDerivAt_sinh_arg k y).const_mul (a1 α Wo M H x / k))).congr_deriv ?_
    rw [up0_apply, harg y]; field_simp [hk]
  have hcont : Continuous (fun y : ℝ ↦ up0 α Wo M H x y) := by
    have heq : (fun y : ℝ ↦ up0 α Wo M H x y) = fun y : ℝ ↦
        -(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x +
          a1 α Wo M H x * Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (y : ℂ)) := by
      funext y; simp only [up0_apply, div_mul_eq_mul_div]
    rw [heq]
    exact continuous_const.add (continuous_const.mul (continuous_cosh_scaled _ continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (H x))]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero]; dsimp [F, k]
  rw [← harg (H x), a1_eq hα hM hH, P1_apply, leadingDenom_apply]
  have hxi : xiParam α Wo ≠ 0 := xiParam_ne_zero hα Wo
  have ha : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hsqM : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne'
  have hden : leadingDenom α Wo M H x ≠ 0 := leadingDenom_ne_zero hα hM hH
  rw [leadingDenom_apply] at hden
  field_simp; ring

/-! ### Moving-Boundary Leibniz Differentiation and Flux-to-Impermeability -/

/-- Complex-valued moving-upper-limit Leibniz differentiation rule deduced from
`intervalIntegral.hasDerivAt_integral_upper_smul_of_continuousOn`. -/
theorem hasDerivAt_integral_upper_complex {F Ft : ℝ → ℝ → ℂ} {s : ℝ → ℝ}
    {A B δ a t₀ s' : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (fun τ ↦ F x τ) (Ft x t) t)
    (ha : a ∈ Icc A B) (hs_mem : ∀ᶠ t in 𝓝 t₀, s t ∈ Icc A B) (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t ↦ ∫ x in a..(s t), F x t)
      (F (s t₀) t₀ * (s' : ℂ) + ∫ x in a..(s t₀), Ft x t₀) t₀ :=
  (intervalIntegral.hasDerivAt_integral_upper_smul_of_continuousOn hδ hF hFt hderiv ha hs_mem
    hs).congr_deriv (by rw [Complex.real_smul, mul_comm])

/-- General flux-to-impermeability theorem: if $(u, v)$ is incompressible on
$\Omega_H$, $u$ is $C^1(\mathbb{R}^2)$ and vanishes on the wall $y = H(x)$, $v(x, 0) = 0$, and the
cross-sectional flux $\int_0^{H(x)} u(x, y)\,\mathrm{d}y$ is constant, then $v(x, H(x)) = 0$. -/
theorem wall_normal_vel_zero_of_const_flux {H : ℝ → ℝ} {u v : ℝ → ℝ → ℂ} {Q₀ : ℂ} {x₀ : ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hv_cont : ContinuousOn (v x₀) (Icc 0 (H x₀)))
    (hv_diff : ∀ y ∈ Ioo 0 (H x₀), DifferentiableAt ℝ (v x₀) y)
    (hH : DifferentiableAt ℝ H x₀) (hH_pos : 0 < H x₀)
    (hcont : ∀ x y : ℝ, (x, y) ∈ channelInterior H → partialX u x y + partialY v x y = 0)
    (hu_wall : u x₀ (H x₀) = 0) (hv_zero : v x₀ 0 = 0)
    (hflux : ∀ x : ℝ, ∫ y in (0 : ℝ)..(H x), u x y = Q₀) :
    v x₀ (H x₀) = 0 := by
  let F : ℝ → ℝ → ℂ := fun y x ↦ u x y
  let Ft : ℝ → ℝ → ℂ := fun y x ↦ partialX u x y
  have hu_diff : Differentiable ℝ (Function.uncurry u) := hu.differentiable one_ne_zero
  have hu_x_deriv : ∀ y x : ℝ, HasDerivAt (fun τ ↦ u τ y) (partialX u x y) x := fun y x ↦ by
    have hpath : HasDerivAt (fun τ : ℝ ↦ (τ, y)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have hd := (hu_diff (x, y)).hasFDerivAt.comp_hasDerivAt x hpath
    have heq : partialX u x y = fderiv ℝ (Function.uncurry u) (x, y) ((1 : ℝ), (0 : ℝ)) := by
      rw [partialX_apply]; exact hd.deriv
    rwa [heq]
  have hu_x_cont : Continuous (Function.uncurry (partialX u)) := by
    have hu1 : ContDiff ℝ (0 + 1) (Function.uncurry u) := by simpa using hu
    have hf1 : Continuous (fderiv ℝ (Function.uncurry u)) :=
      (contDiff_succ_iff_fderiv.mp hu1).2.2.continuous
    have heq : Function.uncurry (partialX u) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p ((1 : ℝ), (0 : ℝ)) := by
      funext p; rw [Function.uncurry_apply_pair, partialX_apply]
      have hpath : HasDerivAt (fun τ : ℝ ↦ (τ, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((hu_diff p).hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv
    rw [heq]; exact hf1.clm_apply continuous_const
  have hH_mem : ∀ᶠ x in 𝓝 x₀, H x ∈ Icc 0 (H x₀ + 1) := by
    filter_upwards [hH.continuousAt.eventually (Ioi_mem_nhds hH_pos),
      hH.continuousAt.eventually (Iio_mem_nhds (by linarith : H x₀ < H x₀ + 1))] with x hx1 hx2
    exact ⟨hx1.le, hx2.le⟩
  have hleib := hasDerivAt_integral_upper_complex (F := F) (Ft := Ft) (s := H)
    (A := 0) (B := H x₀ + 1) (δ := 1) (a := 0) (t₀ := x₀) (s' := deriv H x₀)
    one_pos (hu.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn
    (hu_x_cont.comp (continuous_snd.prodMk continuous_fst)).continuousOn
    (fun y _ x _ ↦ hu_x_deriv y x) ⟨le_rfl, by linarith⟩ hH_mem hH.hasDerivAt
  have hconst_deriv : HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..(H x), u x y) 0 x₀ := by
    have hfun : (fun x ↦ ∫ y in (0 : ℝ)..(H x), u x y) = fun _ ↦ Q₀ := funext hflux
    rw [hfun]; exact hasDerivAt_const x₀ Q₀
  have hsum0 : u x₀ (H x₀) * ((deriv H x₀ : ℝ) : ℂ) +
      ∫ y in (0 : ℝ)..(H x₀), partialX u x₀ y = 0 :=
    hleib.unique hconst_deriv
  rw [hu_wall, zero_mul, zero_add] at hsum0
  have hint_deriv : ∀ y ∈ Ioo 0 (H x₀), HasDerivAt (fun y' ↦ -v x₀ y') (partialX u x₀ y) y := by
    intro y hy
    have heq := hcont x₀ y (mem_channelInterior.mpr hy)
    rw [partialY_apply] at heq
    have hvy : HasDerivAt (fun y' ↦ -v x₀ y') (-deriv (v x₀) y) y := (hv_diff y hy).hasDerivAt.neg
    rwa [eq_neg_of_add_eq_zero_right heq, neg_neg] at hvy
  have hux_cont : Continuous (fun y : ℝ ↦ partialX u x₀ y) :=
    hu_x_cont.comp (continuous_const.prodMk continuous_id)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hH_pos.le
    hv_cont.neg hint_deriv (hux_cont.intervalIntegrable 0 (H x₀))
  dsimp only [Pi.neg_apply] at hftc
  rw [hsum0, hv_zero, neg_zero, sub_zero] at hftc
  exact neg_eq_zero.mp hftc.symm

/-- Wall impermeability $v_{p_0}(x, H(x)) = 0$ deduced directly from
`wall_normal_vel_zero_of_const_flux`. -/
theorem vp0_wall_eq_zero {α Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ 2 H) (x : ℝ) :
    vp0 α Wo M H x (H x) = 0 := by
  have hu : ContDiff ℝ 1 (Function.uncurry (up0 α Wo M H)) :=
    (contDiff_up0 hα hM hH_pos hH).of_le (by norm_num)
  have hH2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) H := by simpa only [one_add_one_eq_two] using hH
  have hv : ContDiff ℝ 1 (Function.uncurry (vp0 α Wo M H)) := contDiff_vp0 hα hM hH_pos hH2
  have hv_slice : Continuous (vp0 α Wo M H x) :=
    hv.continuous.comp (continuous_const.prodMk continuous_id)
  have hv_diff : Differentiable ℝ (vp0 α Wo M H x) :=
    (hv.differentiable one_ne_zero).comp (differentiable_const x |>.prodMk differentiable_id)
  exact wall_normal_vel_zero_of_const_flux (Q₀ := 1) hu hv_slice.continuousOn
    (fun y _ ↦ hv_diff y) (hH.differentiable (by norm_num) x) (hH_pos x)
    (fun x' y _ ↦ partialX_up0_add_partialY_vp0 hα hM (hH_pos x')
      (hH.differentiable (by norm_num) x') y)
    (up0_wall_eq_zero hα hM (hH_pos x)) (vp0_centerline_eq_zero α Wo M H x)
    (fun x' ↦ integral_up0_eq_one hα hM (hH_pos x'))

/-- Algebraic verification of $v_{p_0}(x, H(x)) = 0$ assuming only `ContDiff ℝ 1 H`
by differentiating the constant-flux identity. -/
theorem vp0_wall_eq_zero_of_contDiff_one {α Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ 1 H) (x : ℝ) :
    vp0 α Wo M H x (H x) = 0 := by
  let k : ℂ := xiParam α Wo / (Real.sqrt M : ℂ)
  let φ : ℝ → ℂ := fun t ↦
    -(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H t * (H t : ℂ) +
      ((Real.sqrt M : ℂ) / xiParam α Wo) * a1 α Wo M H t * Complex.sinh (k * (H t : ℂ))
  have hφ_const : φ = fun _ ↦ 1 := by
    funext t
    dsimp [φ, k]
    have hxi : xiParam α Wo ≠ 0 := xiParam_ne_zero hα Wo
    have ha : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    have hsqM : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne'
    have hden : leadingDenom α Wo M H t ≠ 0 := leadingDenom_ne_zero hα hM (hH_pos t)
    rw [P1_apply, a1_eq hα hM (hH_pos t), leadingDenom_apply]
    rw [leadingDenom_apply] at hden
    field_simp; ring
  have hdH : HasDerivAt H (deriv H x) x := (hH.differentiable one_ne_zero x).hasDerivAt
  have hdHc : HasDerivAt (fun t ↦ (H t : ℂ)) ((deriv H x : ℝ) : ℂ) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdH).congr_deriv (by simp)
  have hdP := (differentiableAt_P1 (Wo := Wo) hα hM (hH_pos x) hdH.differentiableAt).hasDerivAt
  have hda := (differentiableAt_a1 (Wo := Wo) hα hM (hH_pos x) hdH.differentiableAt).hasDerivAt
  have hdsinh : HasDerivAt (fun t ↦ Complex.sinh (k * (H t : ℂ)))
      (Complex.cosh (k * (H x : ℂ)) * (k * ((deriv H x : ℝ) : ℂ))) x := by
    have h := HasDerivAt.comp (x := x) (Complex.hasDerivAt_sinh (k * (H x : ℂ)))
      (hdHc.const_mul k)
    exact h
  have hφ_deriv : HasDerivAt φ
      ((-(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * deriv (P1 α Wo M H) x * (H x : ℂ) +
          -(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x * ((deriv H x : ℝ) : ℂ)) +
        (((Real.sqrt M : ℂ) / xiParam α Wo) * deriv (a1 α Wo M H) x *
            Complex.sinh (k * (H x : ℂ)) +
          ((Real.sqrt M : ℂ) / xiParam α Wo) * a1 α Wo M H x *
            (Complex.cosh (k * (H x : ℂ)) * (k * ((deriv H x : ℝ) : ℂ))))) x :=
    ((hdP.const_mul (-(α ^ 2 : ℂ) / xiParam α Wo ^ 2)).mul hdHc).add
      ((hda.const_mul ((Real.sqrt M : ℂ) / xiParam α Wo)).mul hdsinh)
  have hsum := hφ_deriv.unique (by rw [hφ_const]; exact hasDerivAt_const x 1)
  have hxi : xiParam α Wo ≠ 0 := xiParam_ne_zero hα Wo
  have hsqM : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne'
  have hwall := up0_wall_eq_zero (Wo := Wo) hα hM (hH_pos x)
  rw [up0_apply] at hwall
  have hk_arg : k * (H x : ℂ) = xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ) := by
    dsimp [k]; ring
  rw [hk_arg] at hsum
  have hkill : -(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x * ((deriv H x : ℝ) : ℂ) +
      ((Real.sqrt M : ℂ) / xiParam α Wo) * a1 α Wo M H x *
        (Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) *
          (k * ((deriv H x : ℝ) : ℂ))) = 0 := by
    calc _ = (-(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x +
          a1 α Wo M H x * Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ))) *
            ((deriv H x : ℝ) : ℂ) := by dsimp [k]; field_simp
      _ = 0 := by rw [hwall, zero_mul]
  rw [vp0_apply]
  linear_combination -hsum + hkill

/-! ### BVP Verification and Uniqueness -/

/-- Full verification that `(up0, vp0, Pp0)` solves the leading-order pulsatile BVP
`IsLeadingOrderPulsatile` (`manuscript.tex:250-284, 315-320`). -/
theorem isLeadingOrderPulsatile_solution {M α Wo : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ 2 H) :
    IsLeadingOrderPulsatile M α Wo H (up0 α Wo M H) (vp0 α Wo M H) (Pp0 α Wo M H) := by
  have hdH : ∀ x : ℝ, DifferentiableAt ℝ H x := fun x ↦ hH.differentiable (by norm_num) x
  rw [isLeadingOrderPulsatile_iff, hasChannelBCAndUnitFlux_iff]
  refine ⟨fun x y _ ↦ ⟨?_, partialY_Pp0 α Wo M H x y,
      partialX_up0_add_partialY_vp0 hα hM (hH_pos x) (hdH x) y⟩,
    fun x ↦ ⟨up0_wall_eq_zero hα hM (hH_pos x), vp0_wall_eq_zero hα hM hH_pos hH x⟩,
    fun x ↦ ⟨partialY_up0_zero α Wo M H x, vp0_centerline_eq_zero α Wo M H x⟩,
    fun x ↦ integral_up0_eq_one hα hM (hH_pos x)⟩
  rw [partialX_Pp0 hα hM hH_pos hH.continuous x y]; exact up0_ode hα hM H x y

private lemma const_on_Icc_of_hasDerivAt_zero {f : ℝ → ℂ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_deriv : ∀ y ∈ Ioo a b, HasDerivAt f 0 y) :
    ∀ y ∈ Icc a b, f y = f a := fun y hy ↦ by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
    (hf_cont.mono (Icc_subset_Icc_right hy.2))
    (fun t ht ↦ hf_deriv t ⟨ht.1, ht.2.trans_le hy.2⟩) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

/-- Pointwise-in-$x$ uniqueness for `(u, P)` in the leading-order pulsatile BVP: assuming
$u(x, \cdot)$ is $C^2$ on $[0, H(x)]$ and $\partial_x P(x, \cdot)$ is independent of $y$ on
$(0, H(x))$, necessarily $\partial_x P(x, y) = P_1(x)$ and $u(x, y) = u_{p_0}(x, y)$. -/
theorem leadingOrder_unique_u_P {M α Wo : ℝ} {H : ℝ → ℝ} {u v P : ℝ → ℝ → ℂ} {x : ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hHx : 0 < H x)
    (hbvp : IsLeadingOrderPulsatile M α Wo H u v P)
    (hu_c2 : ∀ y ∈ Icc 0 (H x), ContDiffAt ℝ 2 (u x) y)
    (hPx : ∀ y₁ ∈ Ioo 0 (H x), ∀ y₂ ∈ Ioo 0 (H x), partialX P x y₁ = partialX P x y₂) :
    (∀ y ∈ Ioo 0 (H x), partialX P x y = P1 α Wo M H x) ∧
      (∀ y ∈ Icc 0 (H x), u x y = up0 α Wo M H x y) := by
  rcases isLeadingOrderPulsatile_iff.mp hbvp with ⟨hpde, hbc⟩
  rcases hasChannelBCAndUnitFlux_iff.mp hbc with ⟨hwall, hcenter, hflux⟩
  let Px : ℂ := partialX P x (H x / 2)
  have hPx_eq : ∀ y ∈ Ioo 0 (H x), partialX P x y = Px := fun y hy ↦
    hPx y hy (H x / 2) ⟨by linarith, by linarith⟩
  let ξ : ℂ := xiParam α Wo
  have hξ : ξ ≠ 0 := xiParam_ne_zero hα Wo
  have hM0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hsqM : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne'
  let k : ℂ := ξ / (Real.sqrt M : ℂ)
  have hk : k ≠ 0 := div_ne_zero hξ hsqM
  have hk_sq : k ^ 2 = ξ ^ 2 / (M : ℂ) := by
    dsimp [k]; rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt hM.le]
  let c0 : ℂ := ((α ^ 2 : ℝ) : ℂ) / ξ ^ 2 * Px
  let w : ℝ → ℂ := fun y ↦ u x y + c0
  have hw_cont : ContinuousOn w (Icc 0 (H x)) := fun y hy ↦
    ((hu_c2 y hy).continuousAt.add continuousAt_const).continuousWithinAt
  have hw_diff : ∀ y ∈ Icc 0 (H x), DifferentiableAt ℝ w y := fun y hy ↦
    ((hu_c2 y hy).differentiableAt (by norm_num)).add (differentiableAt_const c0)
  have hdu_c1 : ∀ y ∈ Icc 0 (H x), ContDiffAt ℝ 1 (deriv (u x)) y := fun y hy ↦
    (hu_c2 y hy).derivWithin (m := 1) (by norm_num)
  have hdw_eq : deriv w = deriv (u x) := by funext y; exact deriv_add_const c0
  have hdw_cont : ContinuousOn (deriv w) (Icc 0 (H x)) := by
    rw [hdw_eq]; exact fun y hy ↦ (hdu_c1 y hy).continuousAt.continuousWithinAt
  have hdw_ode : ∀ y ∈ Ioo 0 (H x), HasDerivAt (deriv w) (k ^ 2 * w y) y := fun y hy ↦ by
    have hdd : DifferentiableAt ℝ (deriv w) y := by
      rw [hdw_eq]; exact (hdu_c1 y ⟨hy.1.le, hy.2.le⟩).differentiableAt one_ne_zero
    have hdeq : deriv (deriv w) y = partialYY u x y := by
      rw [hdw_eq, partialYY_apply]
      have hpu : (fun y' ↦ partialY u x y') = deriv (u x) := by
        funext y'; exact partialY_apply u x y'
      rw [hpu]
    have hode := (hpde x y (mem_channelInterior.mpr hy)).1
    rw [hPx_eq y hy] at hode
    have hw_ode : deriv (deriv w) y = k ^ 2 * w y := by
      rw [hdeq, hk_sq]; dsimp [w, c0, ξ] at hode ⊢
      apply mul_left_cancel₀ hM0
      have hxi : xiParam α Wo ≠ 0 := hξ
      field_simp; push_cast at hode ⊢; linear_combination -hode
    rw [← hw_ode]; exact hdd.hasDerivAt
  let A : ℝ → ℂ := fun y ↦
    Complex.cosh (k * (y : ℂ)) * deriv w y - k * Complex.sinh (k * (y : ℂ)) * w y
  let B : ℝ → ℂ := fun y ↦
    Complex.sinh (k * (y : ℂ)) * deriv w y - k * Complex.cosh (k * (y : ℂ)) * w y
  have hA_cont : ContinuousOn A (Icc 0 (H x)) :=
    ((continuous_cosh_scaled k continuous_id).continuousOn.mul hdw_cont).sub
      ((continuous_const.mul (continuous_sinh_scaled k continuous_id)).continuousOn.mul hw_cont)
  have hB_cont : ContinuousOn B (Icc 0 (H x)) :=
    ((continuous_sinh_scaled k continuous_id).continuousOn.mul hdw_cont).sub
      ((continuous_const.mul (continuous_cosh_scaled k continuous_id)).continuousOn.mul hw_cont)
  have hA_deriv : ∀ y ∈ Ioo 0 (H x), HasDerivAt A 0 y := fun y hy ↦
    (((hasDerivAt_cosh_arg k y).mul (hdw_ode y hy)).sub
      (((hasDerivAt_sinh_arg k y).const_mul k).mul
        (hw_diff y ⟨hy.1.le, hy.2.le⟩).hasDerivAt)).congr_deriv (by ring)
  have hB_deriv : ∀ y ∈ Ioo 0 (H x), HasDerivAt B 0 y := fun y hy ↦
    (((hasDerivAt_sinh_arg k y).mul (hdw_ode y hy)).sub
      (((hasDerivAt_cosh_arg k y).const_mul k).mul
        (hw_diff y ⟨hy.1.le, hy.2.le⟩).hasDerivAt)).congr_deriv (by ring)
  have hw_formula : ∀ y ∈ Icc 0 (H x), w y = w 0 * Complex.cosh (k * (y : ℂ)) := fun y hy ↦ by
    have hA0 : A 0 = 0 := by
      have hdw0 : deriv w 0 = 0 := by rw [hdw_eq, ← partialY_apply u x 0]; exact (hcenter x).1
      simp [A, hdw0]
    have hAy : A y = 0 := (const_on_Icc_of_hasDerivAt_zero hA_cont hA_deriv y hy).trans hA0
    have hBy : B y = -k * w 0 :=
      (const_on_Icc_of_hasDerivAt_zero hB_cont hB_deriv y hy).trans (by simp [B])
    have hcomb : Complex.cosh (k * (y : ℂ)) * B y - Complex.sinh (k * (y : ℂ)) * A y =
        -k * w y := by
      dsimp [A, B]
      linear_combination -k * w y * Complex.cosh_sq_sub_sinh_sq (k * (y : ℂ))
    rw [hAy, hBy, mul_zero, sub_zero] at hcomb
    apply mul_left_cancel₀ (neg_ne_zero.mpr hk)
    calc -k * w y = Complex.cosh (k * (y : ℂ)) * (-k * w 0) := hcomb.symm
      _ = -k * (w 0 * Complex.cosh (k * (y : ℂ))) := by ring
  have hc0_eq : c0 = w 0 * Complex.cosh (k * (H x : ℂ)) := by
    have hw_H : w (H x) = c0 := by dsimp [w]; rw [(hwall x).1, zero_add]
    rw [← hw_H]; exact hw_formula (H x) ⟨hHx.le, le_rfl⟩
  have hu_formula : ∀ y ∈ Icc 0 (H x), u x y = -c0 + w 0 * Complex.cosh (k * (y : ℂ)) :=
    fun y hy ↦ (eq_sub_of_add_eq (hw_formula y hy)).trans (by ring)
  have hint_eq : ∫ y in (0 : ℝ)..(H x), u x y =
      -c0 * (H x : ℂ) + w 0 / k * Complex.sinh (k * (H x : ℂ)) := by
    have hcongr : ∫ y in (0 : ℝ)..(H x), u x y =
        ∫ y in (0 : ℝ)..(H x), (-c0 + w 0 * Complex.cosh (k * (y : ℂ))) :=
      intervalIntegral.integral_congr fun y hy ↦ hu_formula y (uIcc_of_le hHx.le ▸ hy)
    rw [hcongr]
    let F : ℝ → ℂ := fun y ↦ (-c0) * (y : ℂ) + w 0 / k * Complex.sinh (k * (y : ℂ))
    have hFd : ∀ y ∈ uIcc (0 : ℝ) (H x),
        HasDerivAt F (-c0 + w 0 * Complex.cosh (k * (y : ℂ))) y := fun y _ ↦
      ((hasDerivAt_ofReal_mul_const (-c0) y).add
        ((hasDerivAt_sinh_arg k y).const_mul (w 0 / k))).congr_deriv (by field_simp [hk])
    have hFc : Continuous (fun y : ℝ ↦ -c0 + w 0 * Complex.cosh (k * (y : ℂ))) :=
      continuous_const.add (continuous_const.mul (continuous_cosh_scaled k continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hFc.intervalIntegrable 0 (H x))]
    simp [F]
  have hflux_x := hflux x
  rw [hint_eq, hc0_eq] at hflux_x
  have hden : leadingDenom α Wo M H x ≠ 0 := leadingDenom_ne_zero hα hM hHx
  have hw0_alg : (w 0 / ξ) * leadingDenom α Wo M H x = 1 := by
    have hxi : xiParam α Wo ≠ 0 := hξ
    calc (w 0 / ξ) * leadingDenom α Wo M H x
        = -(w 0 * Complex.cosh (k * (H x : ℂ))) * (H x : ℂ) +
            w 0 / k * Complex.sinh (k * (H x : ℂ)) := by
          rw [leadingDenom_apply]; dsimp [k, ξ]; field_simp; ring
      _ = 1 := hflux_x
  have hw0_eq : w 0 = a1 α Wo M H x := by
    rw [a1_eq hα hM hHx]
    apply mul_left_cancel₀ hden
    calc leadingDenom α Wo M H x * w 0
        = ξ * ((w 0 / ξ) * leadingDenom α Wo M H x) := by field_simp [hξ]
      _ = ξ * 1 := by rw [hw0_alg]
      _ = leadingDenom α Wo M H x * (xiParam α Wo / leadingDenom α Wo M H x) := by
          dsimp [ξ]; field_simp [hden]
  have hPx_val : Px = P1 α Wo M H x := by
    have ha : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    have hcosh : Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) ≠ 0 :=
      cosh_xi_ne_zero hα hM hHx
    have harg : k * (H x : ℂ) = xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ) := by
      dsimp [k, ξ]; ring
    have hc_eq : ((α ^ 2 : ℝ) : ℂ) / xiParam α Wo ^ 2 * Px =
        (α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x := by
      calc ((α ^ 2 : ℝ) : ℂ) / xiParam α Wo ^ 2 * Px = c0 := rfl
        _ = a1 α Wo M H x * Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) := by
            rw [hc0_eq, hw0_eq, harg]
        _ = (α ^ 2 : ℂ) / xiParam α Wo ^ 2 * P1 α Wo M H x := by
            rw [a1_apply]; field_simp [hcosh]
    have hmul := congrArg (fun z : ℂ ↦ xiParam α Wo ^ 2 * z) hc_eq
    push_cast at hmul
    field_simp [xiParam_ne_zero hα Wo] at hmul
    exact hmul
  refine ⟨fun y hy ↦ (hPx_eq y hy).trans hPx_val, fun y hy ↦ ?_⟩
  rw [hu_formula y hy, hc0_eq, hw0_eq, a1_eq hα hM hHx, up0_eq_a1_mul_sub hα hM hHx,
    a1_eq hα hM hHx]
  have harg_y : k * (y : ℂ) = xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ) := by dsimp [k, ξ]; ring
  have harg_H : k * (H x : ℂ) = xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ) := by
    dsimp [k, ξ]; ring
  rw [harg_y, harg_H]; ring

/-- Pointwise-in-$x$ uniqueness of the full triple `(u, v, P)` in `IsLeadingOrderPulsatile`
when `u_x` agrees on $(0, H(x))$ and $v(x, \cdot)$ is continuous on $[0, H(x)]$ and
differentiable on $(0, H(x))$. -/
theorem leadingOrder_unique {M α Wo : ℝ} {H : ℝ → ℝ} {u v P : ℝ → ℝ → ℂ} {x : ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hHx : 0 < H x) (hH : DifferentiableAt ℝ H x)
    (hbvp : IsLeadingOrderPulsatile M α Wo H u v P)
    (hu_c2 : ∀ y ∈ Icc 0 (H x), ContDiffAt ℝ 2 (u x) y)
    (hPx : ∀ y₁ ∈ Ioo 0 (H x), ∀ y₂ ∈ Ioo 0 (H x), partialX P x y₁ = partialX P x y₂)
    (hv_cont : ContinuousOn (v x) (Icc 0 (H x)))
    (hv_diff : ∀ y ∈ Ioo 0 (H x), DifferentiableAt ℝ (v x) y)
    (hux : ∀ y ∈ Ioo 0 (H x), partialX u x y = partialX (up0 α Wo M H) x y) :
    (∀ y ∈ Ioo 0 (H x), partialX P x y = P1 α Wo M H x) ∧
      (∀ y ∈ Icc 0 (H x), u x y = up0 α Wo M H x y) ∧
      (∀ y ∈ Icc 0 (H x), v x y = vp0 α Wo M H x y) := by
  obtain ⟨hP_eq, hu_eq⟩ := leadingOrder_unique_u_P hα hM hHx hbvp hu_c2 hPx
  rcases isLeadingOrderPulsatile_iff.mp hbvp with ⟨hpde, hbc⟩
  rcases hasChannelBCAndUnitFlux_iff.mp hbc with ⟨_, hcenter, _⟩
  refine ⟨hP_eq, hu_eq, ?_⟩
  let d : ℝ → ℂ := fun y ↦ v x y - vp0 α Wo M H x y
  have hd_cont : ContinuousOn d (Icc 0 (H x)) := by
    have hvp_cont : Continuous (vp0 α Wo M H x) := by
      have heq : vp0 α Wo M H x = fun y : ℝ ↦
          ((α ^ 2 : ℂ) / xiParam α Wo ^ 2) * deriv (P1 α Wo M H) x * (y : ℂ) -
            ((Real.sqrt M : ℂ) / xiParam α Wo) * deriv (a1 α Wo M H) x *
              Complex.sinh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (y : ℂ)) := by
        funext y; simp only [vp0_apply, div_mul_eq_mul_div]
      rw [heq]; exact (continuous_const.mul Complex.continuous_ofReal).sub
        (continuous_const.mul (continuous_sinh_scaled _ continuous_id))
    exact hv_cont.sub hvp_cont.continuousOn
  have hd_deriv : ∀ y ∈ Ioo 0 (H x), HasDerivAt d 0 y := fun y hy ↦ by
    have hpy : partialY v x y = partialY (vp0 α Wo M H) x y := by
      have h1 := (hpde x y (mem_channelInterior.mpr hy)).2.2
      have h2 := partialX_up0_add_partialY_vp0 (Wo := Wo) hα hM hHx hH y
      rw [hux y hy] at h1
      exact (eq_neg_of_add_eq_zero_right h1).trans (eq_neg_of_add_eq_zero_right h2).symm
    have hpy_val := partialY_eq_of_hasDerivAt (hasDerivAt_vp0_y α Wo M H x y)
    refine ((hv_diff y hy).hasDerivAt.sub (hasDerivAt_vp0_y α Wo M H x y)).congr_deriv ?_
    rw [← hpy_val, ← hpy, partialY_apply, sub_self]
  intro y hy
  have hd0 := const_on_Icc_of_hasDerivAt_zero hd_cont hd_deriv y hy
  have hzero : d 0 = 0 := by dsimp [d]; rw [(hcenter x).2, vp0_centerline_eq_zero, sub_zero]
  rw [hzero] at hd0; exact sub_eq_zero.mp hd0

/-- Global $C^2$ uniqueness theorem: if `(u, v, P)` satisfies `IsLeadingOrderPulsatile`
with $C^1$ wall $H > 0$, $u(x, \cdot)$ is $C^2$ on $[0, H(x)]$, $v(x, \cdot)$ is $C^0([0, H(x)])
\cap C^1((0, H(x)))$, and $P$ is $C^2$ on $\Omega_H$, then $\partial_x P = P_1$, $u = u_{p_0}$,
and $v = v_{p_0}$ throughout the channel. -/
theorem leadingOrder_unique_of_contDiff {M α Wo : ℝ} {H : ℝ → ℝ} {u v P : ℝ → ℝ → ℂ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ 1 H)
    (hbvp : IsLeadingOrderPulsatile M α Wo H u v P)
    (hu_c2 : ∀ x : ℝ, ∀ y ∈ Icc 0 (H x), ContDiffAt ℝ 2 (u x) y)
    (hv_cont : ∀ x : ℝ, ContinuousOn (v x) (Icc 0 (H x)))
    (hv_diff : ∀ x : ℝ, ∀ y ∈ Ioo 0 (H x), DifferentiableAt ℝ (v x) y)
    (hP_c2 : ∀ x y : ℝ, (x, y) ∈ channelInterior H → ContDiffAt ℝ 2 (Function.uncurry P) (x, y)) :
    ∀ x : ℝ, (∀ y ∈ Ioo 0 (H x), partialX P x y = P1 α Wo M H x) ∧
      (∀ y ∈ Icc 0 (H x), u x y = up0 α Wo M H x y) ∧
      (∀ y ∈ Icc 0 (H x), v x y = vp0 α Wo M H x y) := by
  have hpde := (isLeadingOrderPulsatile_iff.mp hbvp).1
  have hOpen : IsOpen (channelInterior H) := isOpen_channelInterior hH.continuous
  have hPx_all : ∀ x : ℝ, ∀ y₁ ∈ Ioo 0 (H x), ∀ y₂ ∈ Ioo 0 (H x),
      partialX P x y₁ = partialX P x y₂ := fun x y₁ hy₁ y₂ hy₂ ↦ by
    have hderiv0 : ∀ y ∈ uIcc y₁ y₂, HasDerivAt (fun y' ↦ partialX P x y') 0 y := fun y hy ↦ by
      have hy_oo : y ∈ Ioo 0 (H x) := by
        rcases le_total y₁ y₂ with h12 | h21
        · rw [uIcc_of_le h12] at hy; exact ⟨hy₁.1.trans_le hy.1, hy.2.trans_lt hy₂.2⟩
        · rw [uIcc_of_ge h21] at hy; exact ⟨hy₂.1.trans_le hy.1, hy.2.trans_lt hy₁.2⟩
      have hc2 := hP_c2 x y (mem_channelInterior.mpr hy_oo)
      have hschwarz : partialYX P x y = partialXY P x y := (partialXY_eq_partialYX hc2).symm
      have hmem_nhd : ∀ᶠ x' in 𝓝 x, (x', y) ∈ channelInterior H :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          (hOpen.mem_nhds (mem_channelInterior.mpr hy_oo))
      have hev0 : (fun x' ↦ partialY P x' y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
        hmem_nhd.mono fun x' hx' ↦ (hpde x' y hx').2.1
      have hxy0 : partialXY P x y = 0 := by rw [partialXY_apply, hev0.deriv_eq, deriv_const]
      have hyx0 : partialY (partialX P) x y = 0 := by rw [← partialYX_def, hschwarz, hxy0]
      have hpx_diff : DifferentiableAt ℝ (fun y' ↦ partialX P x y') y := by
        have hdiff_ev : ∀ᶠ p in 𝓝 (x, y), DifferentiableAt ℝ (Function.uncurry P) p :=
          (hc2.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
        have hf1 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry P)) (x, y) :=
          (hc2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
        have hslice : (fun y' ↦ partialX P x y') =ᶠ[𝓝 y]
            fun y' ↦ fderiv ℝ (Function.uncurry P) (x, y') ((1 : ℝ), (0 : ℝ)) := by
          refine ((continuous_const.prodMk continuous_id).continuousAt.eventually hdiff_ev).mono
            fun y' hy' ↦ ?_
          dsimp only
          have hpath : HasDerivAt (fun τ : ℝ ↦ (τ, y')) ((1 : ℝ), (0 : ℝ)) x :=
            (hasDerivAt_id x).prodMk (hasDerivAt_const x y')
          rw [partialX_apply]
          exact (hy'.hasFDerivAt.comp_hasDerivAt x hpath).deriv
        have hpath : HasDerivAt (fun y' : ℝ ↦ (x, y')) ((0 : ℝ), (1 : ℝ)) y :=
          (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
        exact ((hf1.clm_apply (differentiableAt_const ((1 : ℝ), (0 : ℝ)))).comp y
          hpath.differentiableAt).congr_of_eventuallyEq hslice
      rw [← hyx0, partialY_apply]; exact hpx_diff.hasDerivAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv0 intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    exact (sub_eq_zero.mp hftc.symm).symm
  have hu_all : ∀ x : ℝ, ∀ y ∈ Icc 0 (H x), u x y = up0 α Wo M H x y := fun x ↦
    (leadingOrder_unique_u_P hα hM (hH_pos x) hbvp (hu_c2 x) (hPx_all x)).2
  intro x
  have hux : ∀ y ∈ Ioo 0 (H x), partialX u x y = partialX (up0 α Wo M H) x y := fun y hy ↦ by
    have hmem : ∀ᶠ x' in 𝓝 x, (x', y) ∈ channelInterior H :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (hOpen.mem_nhds (mem_channelInterior.mpr hy))
    have hev : (fun x' ↦ u x' y) =ᶠ[𝓝 x] fun x' ↦ up0 α Wo M H x' y :=
      hmem.mono fun x' hx' ↦ by
        have hx'' := mem_channelInterior.mp hx'; exact hu_all x' y ⟨hx''.1.le, hx''.2.le⟩
    rw [partialX_apply, partialX_apply, hev.deriv_eq]
  exact leadingOrder_unique hα hM (hH_pos x) (hH.differentiable one_ne_zero x) hbvp (hu_c2 x)
    (hPx_all x) (hv_cont x) (hv_diff x) hux

/-! ### Steady ($O(1)$, $\mathrm{Wo} = 0$) Specialization and Sign Properties -/

/-- Steady leading-order pressure gradient $P_1^{\mathrm{steady}}(x)$ (`Wo = 0`). -/
def P1Steady (α M : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  α * Real.cosh (α * H x / Real.sqrt M) /
    (Real.sqrt M * Real.sinh (α * H x / Real.sqrt M) -
      α * H x * Real.cosh (α * H x / Real.sqrt M))

theorem P1Steady_def (α M : ℝ) (H : ℝ → ℝ) :
    P1Steady α M H = fun x ↦
      α * Real.cosh (α * H x / Real.sqrt M) /
        (Real.sqrt M * Real.sinh (α * H x / Real.sqrt M) -
          α * H x * Real.cosh (α * H x / Real.sqrt M)) := by rfl

@[simp]
theorem P1Steady_apply (α M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    P1Steady α M H x =
      α * Real.cosh (α * H x / Real.sqrt M) /
        (Real.sqrt M * Real.sinh (α * H x / Real.sqrt M) -
          α * H x * Real.cosh (α * H x / Real.sqrt M)) := by rfl

/-- Steady leading-order axial velocity $u_{s_0}(x, y)$ (`Wo = 0`, `manuscript.tex:231, 245`). -/
def us0 (α M : ℝ) (H : ℝ → ℝ) (x y : ℝ) : ℝ :=
  α * (Real.cosh (α * H x / Real.sqrt M) - Real.cosh (α * y / Real.sqrt M)) /
    (α * H x * Real.cosh (α * H x / Real.sqrt M) -
      Real.sqrt M * Real.sinh (α * H x / Real.sqrt M))

theorem us0_def (α M : ℝ) (H : ℝ → ℝ) :
    us0 α M H = fun x (y : ℝ) ↦
      α * (Real.cosh (α * H x / Real.sqrt M) - Real.cosh (α * y / Real.sqrt M)) /
        (α * H x * Real.cosh (α * H x / Real.sqrt M) -
          Real.sqrt M * Real.sinh (α * H x / Real.sqrt M)) := by rfl

@[simp]
theorem us0_apply (α M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    us0 α M H x y =
      α * (Real.cosh (α * H x / Real.sqrt M) - Real.cosh (α * y / Real.sqrt M)) /
        (α * H x * Real.cosh (α * H x / Real.sqrt M) -
          Real.sqrt M * Real.sinh (α * H x / Real.sqrt M)) := by rfl

theorem P1Steady_coe {α M : ℝ} (hα : 0 < α) (H : ℝ → ℝ) (x : ℝ) :
    (P1Steady α M H x : ℂ) = P1 α 0 M H x := by
  rw [P1Steady_apply, P1_apply, leadingDenom_apply, xiParam_zero_wo_of_nonneg hα.le]
  have ha : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hcast : (α : ℂ) * (H x : ℂ) / (Real.sqrt M : ℂ) =
      ((α * H x / Real.sqrt M : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast; field_simp

theorem us0_coe {α M : ℝ} (hα : 0 < α) (H : ℝ → ℝ) (x y : ℝ) :
    (us0 α M H x y : ℂ) = up0 α 0 M H x y := by
  have ha : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hcastH : (α : ℂ) * (H x : ℂ) / (Real.sqrt M : ℂ) =
      ((α * H x / Real.sqrt M : ℝ) : ℂ) := by push_cast; rfl
  have hcastY : (α : ℂ) * (y : ℂ) / (Real.sqrt M : ℂ) =
      ((α * y / Real.sqrt M : ℝ) : ℂ) := by push_cast; rfl
  have hcosh_ne : Complex.cosh ((α : ℂ) * (H x : ℂ) / (Real.sqrt M : ℂ)) ≠ 0 := by
    rw [hcastH, ← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have ha1_0 : a1 α 0 M H x = (α : ℂ) / leadingDenom α 0 M H x := by
    rw [a1_apply, P1_apply, xiParam_zero_wo_of_nonneg hα.le]
    field_simp
  have hP1_0 : -(α ^ 2 : ℂ) / xiParam α 0 ^ 2 * P1 α 0 M H x =
      -(α : ℂ) * Complex.cosh ((α : ℂ) * (H x : ℂ) / (Real.sqrt M : ℂ)) /
        leadingDenom α 0 M H x := by
    rw [P1_apply, xiParam_zero_wo_of_nonneg hα.le]
    field_simp
  rw [up0_apply, hP1_0, ha1_0, xiParam_zero_wo_of_nonneg hα.le, leadingDenom_apply,
    xiParam_zero_wo_of_nonneg hα.le, hcastH, hcastY, ← Complex.ofReal_cosh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, us0_apply]
  push_cast
  rw [← neg_div_neg_eq, neg_sub]
  ring

private lemma real_sinh_lt_mul_cosh_of_pos {z : ℝ} (hz : 0 < z) :
    Real.sinh z < z * Real.cosh z := by
  let g : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
  have hg_cont : Continuous g := (continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (s * Real.sinh s) s := fun s ↦ by
    have hd := ((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_cosh s)).fun_sub
      (Real.hasDerivAt_sinh s)
    convert hd using 1; ring
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 z) hg_cont.continuousOn fun s hs ↦ by
    rw [interior_Icc] at hs; rw [(hg_deriv s).deriv]
    exact mul_pos hs.1 (Real.sinh_pos_iff.mpr hs.1)
  have hlt := hmono (by simp [hz.le]) (by simp [hz.le]) hz
  simp only [g, zero_mul, Real.sinh_zero, sub_zero] at hlt
  linarith

theorem P1Steady_neg {α M : ℝ} (hα : 0 < α) (hM : 0 < M) {H : ℝ → ℝ} {x : ℝ} (hH : 0 < H x) :
    P1Steady α M H x < 0 := by
  rw [P1Steady_apply]
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hlt := real_sinh_lt_mul_cosh_of_pos (div_pos (mul_pos hα hH) hsqM)
  have hden_neg : Real.sqrt M * Real.sinh (α * H x / Real.sqrt M) -
      α * H x * Real.cosh (α * H x / Real.sqrt M) < 0 := by
    have hmul := mul_neg_of_pos_of_neg hsqM (sub_neg.mpr hlt)
    have heq : Real.sqrt M * (Real.sinh (α * H x / Real.sqrt M) -
        (α * H x / Real.sqrt M) * Real.cosh (α * H x / Real.sqrt M)) =
        Real.sqrt M * Real.sinh (α * H x / Real.sqrt M) -
          α * H x * Real.cosh (α * H x / Real.sqrt M) := by field_simp [hsqM.ne']
    rwa [← heq]
  exact div_neg_of_pos_of_neg (mul_pos hα (Real.cosh_pos _)) hden_neg

theorem us0_pos {α M : ℝ} (hα : 0 < α) (hM : 0 < M) {H : ℝ → ℝ} {x y : ℝ}
    (hy0 : 0 ≤ y) (hyH : y < H x) : 0 < us0 α M H x y := by
  rw [us0_apply]
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hz : 0 < α * H x / Real.sqrt M := div_pos (mul_pos hα (hy0.trans_lt hyH)) hsqM
  have hlt := real_sinh_lt_mul_cosh_of_pos hz
  have hden_pos : 0 < α * H x * Real.cosh (α * H x / Real.sqrt M) -
      Real.sqrt M * Real.sinh (α * H x / Real.sqrt M) := by
    have hmul := mul_pos hsqM (sub_pos.mpr hlt)
    have heq : Real.sqrt M * ((α * H x / Real.sqrt M) * Real.cosh (α * H x / Real.sqrt M) -
        Real.sinh (α * H x / Real.sqrt M)) =
        α * H x * Real.cosh (α * H x / Real.sqrt M) -
          Real.sqrt M * Real.sinh (α * H x / Real.sqrt M) := by field_simp [hsqM.ne']
    rwa [← heq]
  have hy_abs : |α * y / Real.sqrt M| < |α * H x / Real.sqrt M| := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hα.le hy0) hsqM.le), abs_of_pos hz]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hyH hα) hsqM
  exact div_pos (mul_pos hα (sub_pos.mpr (Real.cosh_lt_cosh.mpr hy_abs))) hden_pos

end Papers.arxiv_2510_08729

end
