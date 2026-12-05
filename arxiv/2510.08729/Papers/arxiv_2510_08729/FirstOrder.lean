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
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Order $O(\delta^2)$ Pulsatile and Steady Solution

Formalization of Section 3.2 (`manuscript.tex:287-352`, the $O(\delta^2)$ problem) for
Pramanik–Karmakar (`arXiv:2510.08729v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_08729.pressure_elimination_general`,
  `Papers.arxiv_2510_08729.pressure_elimination_rhs_eq`: pressure-gradient elimination between
  the $O(\delta^2)$ $x$- and $y$-momentum equations (Eqs. (310) and (326)).
- `Papers.arxiv_2510_08729.firstOrderF`, `Papers.arxiv_2510_08729.firstOrderG`,
  `Papers.arxiv_2510_08729.c1Coeff`, `Papers.arxiv_2510_08729.c3Coeff`,
  `Papers.arxiv_2510_08729.up1`, `Papers.arxiv_2510_08729.vp1`,
  `Papers.arxiv_2510_08729.Pp1`: closed-form $O(\delta^2)$ pulsatile fields ($b_1 = 0$,
  $c_2 = 0$).
- `Papers.arxiv_2510_08729.isFirstOrderPulsatile_solution`: full verification of the
  $O(\delta^2)$ BVP `IsFirstOrderPulsatile`.
- `Papers.arxiv_2510_08729.us1`, `Papers.arxiv_2510_08729.us1_coe`,
  `Papers.arxiv_2510_08729.up1_im_eq_zero`: steady ($\mathrm{Wo} = 0$) specialization.

## Source correspondence

- `manuscript.tex:287-352` (Section 3.2: The $O(\delta^2)$ problem, Eqs. (290)–(348)).
- `manuscript.tex:351` (Steady case obtained by setting $\eta = 0$, i.e. $\mathrm{Wo} = 0$).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_08729

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Smoothness and Partial-Derivative Calculus Helpers -/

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

private lemma hasDerivAt_ofReal_mul_const (c : ℂ) (y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ c * (y' : ℂ)) c y := by
  simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).const_mul c

private lemma hasDerivAt_ofReal (y : ℝ) : HasDerivAt (fun y' : ℝ ↦ (y' : ℂ)) 1 y := by
  simpa using hasDerivAt_ofReal_mul_const 1 y

private lemma hasDerivAt_ofReal_sq (y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ (y' : ℂ) ^ 2) (2 * (y : ℂ)) y := by
  have h := (hasDerivAt_ofReal y).fun_mul (hasDerivAt_ofReal y)
  simpa [sq] using h.congr_deriv (by ring)

private lemma hasDerivAt_ofReal_cube (y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ (y' : ℂ) ^ 3) (3 * (y : ℂ) ^ 2) y := by
  have h := (hasDerivAt_ofReal_sq y).fun_mul (hasDerivAt_ofReal y)
  simpa [pow_succ] using h.congr_deriv (by ring)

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

private lemma partialX_eq_fderiv_eventually {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ → F} {p₀ : ℝ × ℝ} (hf : ContDiffAt ℝ 1 (Function.uncurry f) p₀) :
    (fun p : ℝ × ℝ ↦ partialX f p.1 p.2) =ᶠ[𝓝 p₀]
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p ((1 : ℝ), (0 : ℝ)) := by
  have hdiff : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt one_ne_zero
  refine hdiff.mono fun p hp ↦ ?_
  dsimp only
  have hpath : HasDerivAt (fun x' : ℝ ↦ (x', p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  rw [partialX_apply]
  exact (hp.hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv

private lemma partialY_eq_fderiv_eventually {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ → F} {p₀ : ℝ × ℝ} (hf : ContDiffAt ℝ 1 (Function.uncurry f) p₀) :
    (fun p : ℝ × ℝ ↦ partialY f p.1 p.2) =ᶠ[𝓝 p₀]
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p ((0 : ℝ), (1 : ℝ)) := by
  have hdiff : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt one_ne_zero
  refine hdiff.mono fun p hp ↦ ?_
  dsimp only
  have hpath : HasDerivAt (fun y' : ℝ ↦ (p.1, y')) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  rw [partialY_apply]
  exact (hp.hasFDerivAt.comp_hasDerivAt p.2 hpath).deriv

private lemma contDiffAt_partialX {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {f : ℝ → ℝ → F} {p₀ : ℝ × ℝ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) (Function.uncurry f) p₀) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry (partialX f)) p₀ := by
  have hf1 : ContDiffAt ℝ 1 (Function.uncurry f) p₀ := hf.of_le (by norm_cast; omega)
  have hfd : ContDiffAt ℝ m (fderiv ℝ (Function.uncurry f)) p₀ := by
    simpa using hf.fderiv_right (m := m) (by norm_cast)
  have hclm : ContDiffAt ℝ m
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p ((1 : ℝ), (0 : ℝ))) p₀ :=
    hfd.clm_apply contDiffAt_const
  exact hclm.congr_of_eventuallyEq (partialX_eq_fderiv_eventually hf1)

private lemma contDiffAt_partialY {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {f : ℝ → ℝ → F} {p₀ : ℝ × ℝ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) (Function.uncurry f) p₀) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry (partialY f)) p₀ := by
  have hf1 : ContDiffAt ℝ 1 (Function.uncurry f) p₀ := hf.of_le (by norm_cast; omega)
  have hfd : ContDiffAt ℝ m (fderiv ℝ (Function.uncurry f)) p₀ := by
    simpa using hf.fderiv_right (m := m) (by norm_cast)
  have hclm : ContDiffAt ℝ m
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p ((0 : ℝ), (1 : ℝ))) p₀ :=
    hfd.clm_apply contDiffAt_const
  exact hclm.congr_of_eventuallyEq (partialY_eq_fderiv_eventually hf1)

private lemma differentiableAt_slice_x {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → ℝ → F} {x y : ℝ} (hg : ContDiffAt ℝ 1 (Function.uncurry g) (x, y)) :
    DifferentiableAt ℝ (fun x' ↦ g x' y) x := by
  have hpath : HasDerivAt (fun x' : ℝ ↦ (x', y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact ((hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x hpath).differentiableAt

private lemma differentiableAt_slice_y {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → ℝ → F} {x y : ℝ} (hg : ContDiffAt ℝ 1 (Function.uncurry g) (x, y)) :
    DifferentiableAt ℝ (fun y' ↦ g x y') y :=
  (hg.differentiableAt one_ne_zero).comp y
    ((hasDerivAt_const y x).differentiableAt.prodMk (hasDerivAt_id y).differentiableAt)

/-! ### Pressure Elimination (`manuscript.tex:310, 326`) -/

/-- General $O(\delta^2)$ pressure-gradient elimination (`manuscript.tex:310`): eliminating
$\partial_x P_{p_1}$ and $\partial_y P_{p_1}$ from Eqs. (290)–(291) using continuity Eq. (252)
and Schwarz symmetry yields the third-order PDE for $u_{p_1}$. -/
theorem pressure_elimination_general {M α lam Wo : ℝ} {H : ℝ → ℝ}
    {up0 vp0 up1 Pp1 : ℝ → ℝ → ℂ} {x y : ℝ}
    (hH : Continuous H) (hxy : (x, y) ∈ channelInterior H)
    (hup0_c3 : ∀ p ∈ channelInterior H, ContDiffAt ℝ 3 (Function.uncurry up0) p)
    (hvp0_c3 : ∀ p ∈ channelInterior H, ContDiffAt ℝ 3 (Function.uncurry vp0) p)
    (hup1_c3 : ∀ p ∈ channelInterior H, ContDiffAt ℝ 3 (Function.uncurry up1) p)
    (hPp1_c2 : ∀ p ∈ channelInterior H, ContDiffAt ℝ 2 (Function.uncurry Pp1) p)
    (hcont0 : ∀ x' y' : ℝ, (x', y') ∈ channelInterior H →
      partialX up0 x' y' + partialY vp0 x' y' = 0)
    (hmomX : ∀ x' y' : ℝ, (x', y') ∈ channelInterior H →
      (M : ℂ) * (partialXX up0 x' y' + partialYY up1 x' y') - xiParam α Wo ^ 2 * up1 x' y' =
        ((α ^ 2 : ℝ) : ℂ) * partialX Pp1 x' y')
    (hmomY : ∀ x' y' : ℝ, (x', y') ∈ channelInterior H →
      (M : ℂ) * partialYY vp0 x' y' -
          (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * vp0 x' y' =
        ((α ^ 2 : ℝ) : ℂ) * partialY Pp1 x' y') :
    partialY (fun x' y' ↦ (M : ℂ) * partialYY up1 x' y' - xiParam α Wo ^ 2 * up1 x' y') x y =
      2 * (M : ℂ) * partialX (partialYY vp0) x y -
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * partialX vp0 x y := by
  have hOpen : IsOpen (channelInterior H) := isOpen_channelInterior hH
  have hNhd : ∀ᶠ p in 𝓝 (x, y), p ∈ channelInterior H := hOpen.mem_nhds hxy
  have hNhd_x : ∀ᶠ x' in 𝓝 x, (x', y) ∈ channelInterior H :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hNhd
  have hNhd_y : ∀ᶠ y' in 𝓝 y, (x, y') ∈ channelInterior H :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hNhd
  have hup0_3 := hup0_c3 (x, y) hxy
  have hvp0_3 := hvp0_c3 (x, y) hxy
  have hup1_3 := hup1_c3 (x, y) hxy
  have hPp1_2 := hPp1_c2 (x, y) hxy
  have hpX_up0_c2 : ContDiffAt ℝ 2 (Function.uncurry (partialX up0)) (x, y) := by
    simpa using contDiffAt_partialX (m := 2) hup0_3
  have hpXX_up0_c1 : ContDiffAt ℝ 1 (Function.uncurry (partialXX up0)) (x, y) := by
    simpa [partialXX_def] using contDiffAt_partialX (m := 1) hpX_up0_c2
  have hpY_vp0_c2 : ContDiffAt ℝ 2 (Function.uncurry (partialY vp0)) (x, y) := by
    simpa using contDiffAt_partialY (m := 2) hvp0_3
  have hpYY_vp0_c1 : ContDiffAt ℝ 1 (Function.uncurry (partialYY vp0)) (x, y) := by
    simpa [partialYY_def] using contDiffAt_partialY (m := 1) hpY_vp0_c2
  have hpYY_up1_c1 : ContDiffAt ℝ 1 (Function.uncurry (partialYY up1)) (x, y) := by
    have h1 : ContDiffAt ℝ 2 (Function.uncurry (partialY up1)) (x, y) := by
      simpa using contDiffAt_partialY (m := 2) hup1_3
    simpa [partialYY_def] using contDiffAt_partialY (m := 1) h1
  have hpX_Pp1_c1 : ContDiffAt ℝ 1 (Function.uncurry (partialX Pp1)) (x, y) := by
    simpa using contDiffAt_partialX (m := 1) hPp1_2
  have hpY_Pp1_c1 : ContDiffAt ℝ 1 (Function.uncurry (partialY Pp1)) (x, y) := by
    simpa using contDiffAt_partialY (m := 1) hPp1_2
  have hXX_ev : (fun y' ↦ partialXX up0 x y') =ᶠ[𝓝 y] fun y' ↦ -(partialXY vp0 x y') := by
    filter_upwards [hNhd_y] with y' hy'
    have hx_ev : ∀ᶠ x' in 𝓝 x, (x', y') ∈ channelInterior H :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hOpen.mem_nhds hy')
    have hev' : (fun x' ↦ partialX up0 x' y') =ᶠ[𝓝 x] fun x' ↦ -(partialY vp0 x' y') :=
      hx_ev.mono fun x' hx' ↦ eq_neg_of_add_eq_zero_left (hcont0 x' y' hx')
    rw [partialXX_apply, hev'.deriv_eq, deriv.fun_neg, ← partialXY_apply]
  have hpY_XX : partialY (partialXX up0) x y = -partialX (partialYY vp0) x y := by
    have h1 : partialY (partialXX up0) x y = -partialYX (partialY vp0) x y := by
      rw [partialY_apply, hXX_ev.deriv_eq, deriv.fun_neg, partialYX_apply, partialXY_def]
    rw [h1, ← partialXY_eq_partialYX hpY_vp0_c2, partialXY_def, partialYY_def]
  have hd_momX :
      partialY (fun x' y' ↦ (M : ℂ) * partialXX up0 x' y') x y +
        partialY (fun x' y' ↦ (M : ℂ) * partialYY up1 x' y' - xiParam α Wo ^ 2 * up1 x' y') x y =
      ((α ^ 2 : ℝ) : ℂ) * partialYX Pp1 x y := by
    have hev : (fun y' ↦ (M : ℂ) * partialXX up0 x y' +
        ((M : ℂ) * partialYY up1 x y' - xiParam α Wo ^ 2 * up1 x y')) =ᶠ[𝓝 y]
        fun y' ↦ ((α ^ 2 : ℝ) : ℂ) * partialX Pp1 x y' :=
      hNhd_y.mono fun y' hy' ↦ by linear_combination hmomX x y' hy'
    have h1 : DifferentiableAt ℝ (fun y' ↦ (M : ℂ) * partialXX up0 x y') y :=
      (differentiableAt_slice_y hpXX_up0_c1).const_mul (M : ℂ)
    have h2 : DifferentiableAt ℝ
        (fun y' ↦ (M : ℂ) * partialYY up1 x y' - xiParam α Wo ^ 2 * up1 x y') y :=
      ((differentiableAt_slice_y hpYY_up1_c1).const_mul (M : ℂ)).sub
        ((differentiableAt_slice_y (hup1_3.of_le (by norm_num))).const_mul (xiParam α Wo ^ 2))
    rw [partialY_apply, partialY_apply, ← (h1.hasDerivAt.fun_add h2.hasDerivAt).deriv,
      hev.deriv_eq, partialYX_apply, deriv_const_mul _ (differentiableAt_slice_y hpX_Pp1_c1)]
  have hd_momY :
      (M : ℂ) * partialX (partialYY vp0) x y -
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * partialX vp0 x y =
      ((α ^ 2 : ℝ) : ℂ) * partialXY Pp1 x y := by
    have hev : (fun x' ↦ (M : ℂ) * partialYY vp0 x' y -
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * vp0 x' y) =ᶠ[𝓝 x]
        fun x' ↦ ((α ^ 2 : ℝ) : ℂ) * partialY Pp1 x' y :=
      hNhd_x.mono fun x' hx' ↦ hmomY x' y hx'
    have h1 : DifferentiableAt ℝ (fun x' ↦ (M : ℂ) * partialYY vp0 x' y) x :=
      (differentiableAt_slice_x hpYY_vp0_c1).const_mul (M : ℂ)
    have h2 : DifferentiableAt ℝ
        (fun x' ↦ (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * vp0 x' y) x :=
      (differentiableAt_slice_x (hvp0_3.of_le (by norm_num))).const_mul _
    rw [partialX_apply, partialX_apply,
      ← deriv_const_mul _ (differentiableAt_slice_x hpYY_vp0_c1),
      ← deriv_const_mul _ (differentiableAt_slice_x (hvp0_3.of_le (by norm_num))),
      ← (h1.hasDerivAt.fun_sub h2.hasDerivAt).deriv, hev.deriv_eq, partialXY_apply,
      deriv_const_mul _ (differentiableAt_slice_x hpY_Pp1_c1)]
  have hY_M_XX : partialY (fun x' y' ↦ (M : ℂ) * partialXX up0 x' y') x y =
      (M : ℂ) * partialY (partialXX up0) x y := by
    rw [partialY_apply, partialY_apply, deriv_const_mul _ (differentiableAt_slice_y hpXX_up0_c1)]
  rw [hY_M_XX, hpY_XX] at hd_momX
  rw [partialXY_eq_partialYX hPp1_2] at hd_momY
  linear_combination hd_momX - hd_momY

/-- Evaluating the right-hand side of Eq. (310) on the closed-form leading-order transverse
velocity `vp0 α Wo M H` reproduces Eq. (326) (`manuscript.tex:326`). -/
theorem pressure_elimination_rhs_eq {α lam Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ t : ℝ, 0 < H t) (hH : ContDiff ℝ 2 H) (x y : ℝ) :
    2 * (M : ℂ) * partialX (partialYY (vp0 α Wo M H)) x y -
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * partialX (vp0 α Wo M H) x y =
      ((Real.sqrt M : ℂ) / xiParam α Wo) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x *
          Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) -
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * ((α ^ 2 : ℂ) / xiParam α Wo ^ 2) *
          deriv (deriv (P1 α Wo M H)) x * (y : ℂ) := by
  have hH2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) H := by simpa only [one_add_one_eq_two] using hH
  have hdP : DifferentiableAt ℝ (deriv (P1 α Wo M H)) x :=
    ((contDiff_P1 hα hM hH_pos hH2).deriv'.differentiable one_ne_zero) x
  have hda : DifferentiableAt ℝ (deriv (a1 α Wo M H)) x :=
    ((contDiff_a1 hα hM hH_pos hH2).deriv'.differentiable one_ne_zero) x
  have hpX_YY : partialX (partialYY (vp0 α Wo M H)) x y =
      -(xiParam α Wo / (Real.sqrt M : ℂ)) * deriv (deriv (a1 α Wo M H)) x *
        Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by
    have hfun : (fun x' ↦ partialYY (vp0 α Wo M H) x' y) = fun x' ↦
        (-(xiParam α Wo / (Real.sqrt M : ℂ)) *
          Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))) *
          deriv (a1 α Wo M H) x' := by
      funext x'; rw [partialYY_vp0 hα hM H x' y]; ring
    rw [partialX_apply, hfun, (hda.hasDerivAt.const_mul _).deriv]
    ring
  have hpX_vp0 : partialX (vp0 α Wo M H) x y =
      ((α ^ 2 : ℂ) / xiParam α Wo ^ 2) * deriv (deriv (P1 α Wo M H)) x * (y : ℂ) -
        ((Real.sqrt M : ℂ) / xiParam α Wo) * deriv (deriv (a1 α Wo M H)) x *
          Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) := by
    have hfun : (fun x' ↦ vp0 α Wo M H x' y) = fun x' ↦
        ((α ^ 2 : ℂ) / xiParam α Wo ^ 2 * (y : ℂ)) * deriv (P1 α Wo M H) x' -
          ((Real.sqrt M : ℂ) / xiParam α Wo *
            Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))) *
            deriv (a1 α Wo M H) x' := by
      funext x'; rw [vp0_apply]; ring
    rw [partialX_apply, hfun]
    have hd := (hdP.hasDerivAt.const_mul ((α ^ 2 : ℂ) / xiParam α Wo ^ 2 * (y : ℂ))).sub
      (hda.hasDerivAt.const_mul ((Real.sqrt M : ℂ) / xiParam α Wo *
        Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))))
    exact hd.deriv.trans (by ring)
  rw [hpX_YY, hpX_vp0]
  have hxi : xiParam α Wo ≠ 0 := xiParam_ne_zero hα Wo
  have hsqM : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne'
  have hMsq : (M : ℂ) = (Real.sqrt M : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hM.le]
  have hxi2 := xiParam_sq_eq_etaParam_sq_add α Wo
  have hxi3 : xiParam α Wo ^ 3 = xiParam α Wo * (etaParam Wo ^ 2 + (α ^ 2 : ℂ)) := by
    rw [pow_succ', hxi2]
  rw [hMsq]
  field_simp
  push_cast
  rw [hxi3]
  ring

/-! ### Closed-Form $O(\delta^2)$ Definitions (`manuscript.tex:331-349`) -/

/-- Particular-solution forcing term $F(x, y)$ (`manuscript.tex:336`, with $b_1 = 0$). -/
def firstOrderF (α lam Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) : ℂ :=
  ((Real.sqrt M : ℂ) / (2 * xiParam α Wo ^ 3)) *
      (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
      deriv (deriv (a1 α Wo M H)) x * (y : ℂ) *
      Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
    (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
      (((α ^ 2 : ℂ) / (2 * xiParam α Wo ^ 4)) * deriv (deriv (P1 α Wo M H)) x * (y : ℂ) ^ 2)

theorem firstOrderF_def (α lam Wo M : ℝ) (H : ℝ → ℝ) :
    firstOrderF α lam Wo M H = fun x (y : ℝ) ↦
      ((Real.sqrt M : ℂ) / (2 * xiParam α Wo ^ 3)) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x * (y : ℂ) *
          Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
          (((α ^ 2 : ℂ) / (2 * xiParam α Wo ^ 4)) *
            deriv (deriv (P1 α Wo M H)) x * (y : ℂ) ^ 2) := by rfl

@[simp]
theorem firstOrderF_apply (α lam Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    firstOrderF α lam Wo M H x y =
      ((Real.sqrt M : ℂ) / (2 * xiParam α Wo ^ 3)) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x * (y : ℂ) *
          Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
          (((α ^ 2 : ℂ) / (2 * xiParam α Wo ^ 4)) *
            deriv (deriv (P1 α Wo M H)) x * (y : ℂ) ^ 2) := by rfl

theorem firstOrderF_zero (α lam Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    firstOrderF α lam Wo M H x 0 = 0 := by
  simp [firstOrderF_apply]

/-- Integral $G(x) = \int_0^{H(x)} F(x, y)\,\mathrm{d}y$ (`manuscript.tex:348`). -/
def firstOrderG (α lam Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..(H x), firstOrderF α lam Wo M H x y

theorem firstOrderG_def (α lam Wo M : ℝ) (H : ℝ → ℝ) :
    firstOrderG α lam Wo M H = fun x ↦
      ∫ y in (0 : ℝ)..(H x), firstOrderF α lam Wo M H x y := by rfl

@[simp]
theorem firstOrderG_apply (α lam Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    firstOrderG α lam Wo M H x =
      ∫ y in (0 : ℝ)..(H x), firstOrderF α lam Wo M H x y := by rfl

private lemma firstOrderF_y_eq (α lam Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    firstOrderF α lam Wo M H x y =
      (((Real.sqrt M : ℂ) / (2 * xiParam α Wo ^ 3)) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x) *
        ((y : ℂ) * Complex.sinh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (y : ℂ))) +
      ((((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
        ((α ^ 2 : ℂ) / (2 * xiParam α Wo ^ 4)) * deriv (deriv (P1 α Wo M H)) x) *
        (y : ℂ) ^ 2 := by
  rw [firstOrderF_apply]; simp only [div_mul_eq_mul_div]; ring

private lemma continuous_firstOrderF_y (α lam Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    Continuous (fun y : ℝ ↦ firstOrderF α lam Wo M H x y) := by
  rw [show (fun y : ℝ ↦ firstOrderF α lam Wo M H x y) = _ from
    funext (firstOrderF_y_eq α lam Wo M H x)]
  exact (continuous_const.mul (Complex.continuous_ofReal.mul
    (Complex.continuous_sinh.comp (continuous_const.mul Complex.continuous_ofReal)))).add
    (continuous_const.mul (Complex.continuous_ofReal.pow 2))

/-- Closed-form evaluation of $G(x) = \int_0^{H(x)} F(x, y)\,\mathrm{d}y$ via the fundamental
theorem of calculus. -/
theorem firstOrderG_eq {α lam Wo M : ℝ} (hα : α ≠ 0) (hM : 0 < M) (H : ℝ → ℝ) (x : ℝ) :
    firstOrderG α lam Wo M H x =
      ((M : ℂ) / (2 * xiParam α Wo ^ 4)) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x * (H x : ℂ) *
          Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) -
        (((M : ℂ) * (Real.sqrt M : ℂ)) / (2 * xiParam α Wo ^ 5)) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x *
          Complex.sinh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) +
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
          ((α ^ 2 : ℂ) / (6 * xiParam α Wo ^ 4)) *
          deriv (deriv (P1 α Wo M H)) x * (H x : ℂ) ^ 3 := by
  let k : ℂ := xiParam α Wo / (Real.sqrt M : ℂ)
  let A : ℂ :=
    ((Real.sqrt M : ℂ) / (2 * xiParam α Wo ^ 3)) *
      (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
      deriv (deriv (a1 α Wo M H)) x
  let B : ℂ :=
    (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
      ((α ^ 2 : ℂ) / (2 * xiParam α Wo ^ 4)) * deriv (deriv (P1 α Wo M H)) x
  let Φ : ℝ → ℂ := fun y ↦
    A * ((y : ℂ) / k * Complex.cosh (k * (y : ℂ)) -
      (1 : ℂ) / k ^ 2 * Complex.sinh (k * (y : ℂ))) + B * ((y : ℂ) ^ 3 / 3)
  have hxi : xiParam α Wo ≠ 0 := xiParam_ne_zero hα Wo
  have hsqM : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne'
  have hk : k ≠ 0 := div_ne_zero hxi hsqM
  have harg : ∀ y : ℝ, xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ) = k * (y : ℂ) := fun y ↦ by
    dsimp [k]; ring
  have hF_eq : ∀ y : ℝ, firstOrderF α lam Wo M H x y =
      A * ((y : ℂ) * Complex.sinh (k * (y : ℂ))) + B * (y : ℂ) ^ 2 := fun y ↦ by
    rw [firstOrderF_apply, harg y]; dsimp [A, B]; ring
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) (H x),
      HasDerivAt Φ (firstOrderF α lam Wo M H x y) y := fun y _ ↦ by
    have hy_div : HasDerivAt (fun y' : ℝ ↦ (y' : ℂ) / k) (1 / k) y :=
      (hasDerivAt_ofReal y).div_const k
    have hprod : HasDerivAt (fun y' : ℝ ↦ ((y' : ℂ) / k) * Complex.cosh (k * (y' : ℂ)))
        ((1 / k) * Complex.cosh (k * (y : ℂ)) +
          ((y : ℂ) / k) * (k * Complex.sinh (k * (y : ℂ)))) y :=
      hy_div.fun_mul (hasDerivAt_cosh_arg k y)
    have hsinh_term : HasDerivAt (fun y' : ℝ ↦ (1 : ℂ) / k ^ 2 * Complex.sinh (k * (y' : ℂ)))
        ((1 : ℂ) / k ^ 2 * (k * Complex.cosh (k * (y : ℂ)))) y :=
      (hasDerivAt_sinh_arg k y).const_mul ((1 : ℂ) / k ^ 2)
    have hcube : HasDerivAt (fun y' : ℝ ↦ (y' : ℂ) ^ 3 / 3) ((3 * (y : ℂ) ^ 2) / 3) y :=
      (hasDerivAt_ofReal_cube y).div_const 3
    have hall := ((hprod.fun_sub hsinh_term).const_mul A).fun_add (hcube.const_mul B)
    refine hall.congr_deriv ?_
    rw [hF_eq y]
    field_simp [hk]
    ring
  rw [firstOrderG_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_firstOrderF_y α lam Wo M H x).intervalIntegrable 0 (H x))]
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  rw [hΦ0, sub_zero]
  have hMsq : (M : ℂ) = (Real.sqrt M : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hM.le]
  dsimp [Φ, A, B, k]
  rw [← harg (H x), hMsq]
  field_simp [hxi, hsqM]
  ring

/-- Coefficient $c_1(x)$ of $\cosh(\xi y / \sqrt{M})$ in $u_{p_1}$ (`manuscript.tex:341`). -/
def c1Coeff (α lam Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℂ :=
  (firstOrderG α lam Wo M H x - (H x : ℂ) * firstOrderF α lam Wo M H x (H x)) /
    ((H x : ℂ) * Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) -
      ((Real.sqrt M : ℂ) / xiParam α Wo) *
        Complex.sinh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)))

theorem c1Coeff_def (α lam Wo M : ℝ) (H : ℝ → ℝ) :
    c1Coeff α lam Wo M H = fun x ↦
      (firstOrderG α lam Wo M H x - (H x : ℂ) * firstOrderF α lam Wo M H x (H x)) /
        ((H x : ℂ) * Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) -
          ((Real.sqrt M : ℂ) / xiParam α Wo) *
            Complex.sinh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ))) := by rfl

@[simp]
theorem c1Coeff_apply (α lam Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    c1Coeff α lam Wo M H x =
      (firstOrderG α lam Wo M H x - (H x : ℂ) * firstOrderF α lam Wo M H x (H x)) /
        ((H x : ℂ) * Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) -
          ((Real.sqrt M : ℂ) / xiParam α Wo) *
            Complex.sinh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ))) := by rfl

theorem c1Coeff_denom_eq {α Wo M : ℝ} (hα : α ≠ 0) (H : ℝ → ℝ) (x : ℝ) :
    (H x : ℂ) * Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) -
        ((Real.sqrt M : ℂ) / xiParam α Wo) *
          Complex.sinh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) =
      -leadingDenom α Wo M H x / xiParam α Wo := by
  have hxi : xiParam α Wo ≠ 0 := xiParam_ne_zero hα Wo
  rw [leadingDenom_apply]
  field_simp
  ring

theorem c1Coeff_denom_ne_zero {α Wo M : ℝ} (hα : α ≠ 0) (hM : 0 < M)
    {H : ℝ → ℝ} {x : ℝ} (hH : 0 < H x) :
    (H x : ℂ) * Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) -
        ((Real.sqrt M : ℂ) / xiParam α Wo) *
          Complex.sinh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) ≠ 0 := by
  rw [c1Coeff_denom_eq hα H x]
  exact div_ne_zero (neg_ne_zero.mpr (leadingDenom_ne_zero hα hM hH)) (xiParam_ne_zero hα Wo)

/-- Coefficient $c_3(x)$ in $u_{p_1}$ (`manuscript.tex:343`). -/
def c3Coeff (α lam Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℂ :=
  -c1Coeff α lam Wo M H x * Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) -
    firstOrderF α lam Wo M H x (H x)

theorem c3Coeff_def (α lam Wo M : ℝ) (H : ℝ → ℝ) :
    c3Coeff α lam Wo M H = fun x ↦
      -c1Coeff α lam Wo M H x * Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) -
        firstOrderF α lam Wo M H x (H x) := by rfl

@[simp]
theorem c3Coeff_apply (α lam Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    c3Coeff α lam Wo M H x =
      -c1Coeff α lam Wo M H x * Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ)) -
        firstOrderF α lam Wo M H x (H x) := by rfl

/-- First-order ($O(\delta^2)$) pulsatile axial velocity $u_{p_1}(x, y)$
(`manuscript.tex:331`, with $c_2 = 0$). -/
def up1 (α lam Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) : ℂ :=
  c1Coeff α lam Wo M H x * Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
    c3Coeff α lam Wo M H x + firstOrderF α lam Wo M H x y

theorem up1_def (α lam Wo M : ℝ) (H : ℝ → ℝ) :
    up1 α lam Wo M H = fun x (y : ℝ) ↦
      c1Coeff α lam Wo M H x * Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
        c3Coeff α lam Wo M H x + firstOrderF α lam Wo M H x y := by rfl

@[simp]
theorem up1_apply (α lam Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    up1 α lam Wo M H x y =
      c1Coeff α lam Wo M H x * Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
        c3Coeff α lam Wo M H x + firstOrderF α lam Wo M H x y := by rfl

/-- First-order ($O(\delta^2)$) pulsatile transverse velocity
$v_{p_1}(x, y) = -\int_0^y \partial_x u_{p_1}(x, s)\,\mathrm{d}s$ integrating Eq. (292). -/
def vp1 (α lam Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) : ℂ :=
  -(∫ s in (0 : ℝ)..y, partialX (up1 α lam Wo M H) x s)

theorem vp1_def (α lam Wo M : ℝ) (H : ℝ → ℝ) :
    vp1 α lam Wo M H = fun x (y : ℝ) ↦
      -(∫ s in (0 : ℝ)..y, partialX (up1 α lam Wo M H) x s) := by rfl

@[simp]
theorem vp1_apply (α lam Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    vp1 α lam Wo M H x y =
      -(∫ s in (0 : ℝ)..y, partialX (up1 α lam Wo M H) x s) := by rfl

/-- First-order ($O(\delta^2)$) pulsatile pressure $P_{p_1}(x, y)$ constructed explicitly from
the centerline axial pressure gradient and the $y$-momentum antiderivative so Eqs. (290)–(291)
both hold identically. -/
def Pp1 (α lam Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) : ℂ :=
  (∫ t in (0 : ℝ)..x,
    ((M : ℂ) * ((α ^ 2 * (lam ^ 2 - 1) : ℝ) : ℂ) / xiParam α Wo ^ 2 *
        ((α ^ 2 : ℂ) / xiParam α Wo ^ 2 * deriv (deriv (P1 α Wo M H)) t +
          deriv (deriv (a1 α Wo M H)) t) -
      xiParam α Wo ^ 2 * c3Coeff α lam Wo M H t) / ((α ^ 2 : ℝ) : ℂ)) +
  (-(((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
      ((α ^ 2 : ℂ) / (2 * xiParam α Wo ^ 2)) * deriv (P1 α Wo M H) x * (y : ℂ) ^ 2 +
    ((M : ℂ) * ((α ^ 2 * (lam ^ 2 - 1) : ℝ) : ℂ) / xiParam α Wo ^ 2) *
      deriv (a1 α Wo M H) x *
      (Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) - 1)) /
    ((α ^ 2 : ℝ) : ℂ)

theorem Pp1_def (α lam Wo M : ℝ) (H : ℝ → ℝ) :
    Pp1 α lam Wo M H = fun x (y : ℝ) ↦
      (∫ t in (0 : ℝ)..x,
        ((M : ℂ) * ((α ^ 2 * (lam ^ 2 - 1) : ℝ) : ℂ) / xiParam α Wo ^ 2 *
            ((α ^ 2 : ℂ) / xiParam α Wo ^ 2 * deriv (deriv (P1 α Wo M H)) t +
              deriv (deriv (a1 α Wo M H)) t) -
          xiParam α Wo ^ 2 * c3Coeff α lam Wo M H t) / ((α ^ 2 : ℝ) : ℂ)) +
      (-(((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
          ((α ^ 2 : ℂ) / (2 * xiParam α Wo ^ 2)) * deriv (P1 α Wo M H) x * (y : ℂ) ^ 2 +
        ((M : ℂ) * ((α ^ 2 * (lam ^ 2 - 1) : ℝ) : ℂ) / xiParam α Wo ^ 2) *
          deriv (a1 α Wo M H) x *
          (Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) - 1)) /
        ((α ^ 2 : ℝ) : ℂ) := by rfl

@[simp]
theorem Pp1_apply (α lam Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    Pp1 α lam Wo M H x y =
      (∫ t in (0 : ℝ)..x,
        ((M : ℂ) * ((α ^ 2 * (lam ^ 2 - 1) : ℝ) : ℂ) / xiParam α Wo ^ 2 *
            ((α ^ 2 : ℂ) / xiParam α Wo ^ 2 * deriv (deriv (P1 α Wo M H)) t +
              deriv (deriv (a1 α Wo M H)) t) -
          xiParam α Wo ^ 2 * c3Coeff α lam Wo M H t) / ((α ^ 2 : ℝ) : ℂ)) +
      (-(((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
          ((α ^ 2 : ℂ) / (2 * xiParam α Wo ^ 2)) * deriv (P1 α Wo M H) x * (y : ℂ) ^ 2 +
        ((M : ℂ) * ((α ^ 2 * (lam ^ 2 - 1) : ℝ) : ℂ) / xiParam α Wo ^ 2) *
          deriv (a1 α Wo M H) x *
          (Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) - 1)) /
        ((α ^ 2 : ℝ) : ℂ) := by rfl

/-! ### Derivatives and Differential Operator Identities for `firstOrderF` and `up1` -/

private lemma hasDerivAt_y_sinh_mul_add_sq (k A B : ℂ) (y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ A * ((y' : ℂ) * Complex.sinh (k * (y' : ℂ))) + B * (y' : ℂ) ^ 2)
      (A * (Complex.sinh (k * (y : ℂ)) + k * (y : ℂ) * Complex.cosh (k * (y : ℂ))) +
        2 * B * (y : ℂ)) y := by
  have hd1 := ((hasDerivAt_ofReal y).fun_mul (hasDerivAt_sinh_arg k y)).const_mul A
  have hd2 := (hasDerivAt_ofReal_sq y).const_mul B
  exact (hd1.fun_add hd2).congr_deriv (by ring)

private lemma hasDerivAt_firstOrderF_y (α lam Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ firstOrderF α lam Wo M H x y')
      (((Real.sqrt M : ℂ) / (2 * xiParam α Wo ^ 3)) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x *
          (Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
            (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) *
              Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))) +
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
          (((α ^ 2 : ℂ) / xiParam α Wo ^ 4) * deriv (deriv (P1 α Wo M H)) x * (y : ℂ))) y := by
  rw [show (fun y' : ℝ ↦ firstOrderF α lam Wo M H x y') = _ from
    funext (firstOrderF_y_eq α lam Wo M H x)]
  refine (hasDerivAt_y_sinh_mul_add_sq _ _ _ y).congr_deriv ?_
  simp only [div_mul_eq_mul_div]; ring

theorem partialY_firstOrderF (α lam Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    partialY (firstOrderF α lam Wo M H) x y =
      ((Real.sqrt M : ℂ) / (2 * xiParam α Wo ^ 3)) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x *
          (Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
            (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) *
              Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))) +
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
          (((α ^ 2 : ℂ) / xiParam α Wo ^ 4) * deriv (deriv (P1 α Wo M H)) x * (y : ℂ)) := by
  rw [partialY_apply]
  exact (hasDerivAt_firstOrderF_y α lam Wo M H x y).deriv

theorem partialY_firstOrderF_zero (α lam Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    partialY (firstOrderF α lam Wo M H) x 0 = 0 := by
  rw [partialY_firstOrderF]; simp

private lemma hasDerivAt_sinh_add_y_cosh (k A C : ℂ) (y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦
        A * (Complex.sinh (k * (y' : ℂ)) + k * (y' : ℂ) * Complex.cosh (k * (y' : ℂ))) +
          C * (y' : ℂ))
      (A * k * (2 * Complex.cosh (k * (y : ℂ)) +
        k * (y : ℂ) * Complex.sinh (k * (y : ℂ))) + C) y := by
  have hterm := ((hasDerivAt_ofReal y).const_mul k).fun_mul (hasDerivAt_cosh_arg k y)
  have hd := (((hasDerivAt_sinh_arg k y).fun_add hterm).const_mul A).fun_add
    ((hasDerivAt_ofReal y).const_mul C)
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_partialY_firstOrderF_y {α lam Wo M : ℝ} (hM : 0 < M)
    (H : ℝ → ℝ) (x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ partialY (firstOrderF α lam Wo M H) x y')
      ((xiParam α Wo / (2 * xiParam α Wo ^ 3)) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x *
          (2 * Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
            (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) *
              Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))) +
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
          (((α ^ 2 : ℂ) / xiParam α Wo ^ 4) * deriv (deriv (P1 α Wo M H)) x)) y := by
  have hfun : (fun y' : ℝ ↦ partialY (firstOrderF α lam Wo M H) x y') = fun y' : ℝ ↦
      (((Real.sqrt M : ℂ) / (2 * xiParam α Wo ^ 3)) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x) *
        (Complex.sinh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (y' : ℂ)) +
          (xiParam α Wo / (Real.sqrt M : ℂ)) * (y' : ℂ) *
            Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (y' : ℂ))) +
      ((((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
        ((α ^ 2 : ℂ) / xiParam α Wo ^ 4) * deriv (deriv (P1 α Wo M H)) x) * (y' : ℂ) := by
    funext y'; rw [partialY_firstOrderF]; simp only [div_mul_eq_mul_div]; ring
  have hsqM : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne'
  rw [hfun]
  refine (hasDerivAt_sinh_add_y_cosh _ _ _ y).congr_deriv ?_
  simp only [div_mul_eq_mul_div]; field_simp

theorem partialYY_firstOrderF {α lam Wo M : ℝ} (hM : 0 < M) (H : ℝ → ℝ) (x y : ℝ) :
    partialYY (firstOrderF α lam Wo M H) x y =
      (xiParam α Wo / (2 * xiParam α Wo ^ 3)) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x *
          (2 * Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
            (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) *
              Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))) +
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
          (((α ^ 2 : ℂ) / xiParam α Wo ^ 4) * deriv (deriv (P1 α Wo M H)) x) := by
  rw [partialYY_apply]
  exact (hasDerivAt_partialY_firstOrderF_y hM H x y).deriv

/-- Brinkman operator `(M ∂_{yy} - ξ²) F` evaluated in closed form. -/
theorem firstOrderF_brinkman_operator {α lam Wo M : ℝ} (hα : α ≠ 0) (hM : 0 < M)
    (H : ℝ → ℝ) (x y : ℝ) :
    (M : ℂ) * partialYY (firstOrderF α lam Wo M H) x y -
        xiParam α Wo ^ 2 * firstOrderF α lam Wo M H x y =
      ((M : ℂ) / xiParam α Wo ^ 2) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x *
          Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
          ((α ^ 2 : ℂ) / (2 * xiParam α Wo ^ 4)) * deriv (deriv (P1 α Wo M H)) x *
          (2 * (M : ℂ) - xiParam α Wo ^ 2 * (y : ℂ) ^ 2) := by
  rw [partialYY_firstOrderF hM, firstOrderF_apply]
  have hxi : xiParam α Wo ≠ 0 := xiParam_ne_zero hα Wo
  have hsqM : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne'
  have hMsq : (M : ℂ) = (Real.sqrt M : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hM.le]
  rw [hMsq]
  field_simp
  ring

/-- Particular-solution ODE identity for `firstOrderF` matching Eq. (326)
(`manuscript.tex:326`). -/
theorem firstOrderF_ode {α lam Wo M : ℝ} (hα : α ≠ 0) (hM : 0 < M)
    (H : ℝ → ℝ) (x y : ℝ) :
    partialY (fun x' y' ↦ (M : ℂ) * partialYY (firstOrderF α lam Wo M H) x' y' -
        xiParam α Wo ^ 2 * firstOrderF α lam Wo M H x' y') x y =
      ((Real.sqrt M : ℂ) / xiParam α Wo) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x *
          Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) -
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * ((α ^ 2 : ℂ) / xiParam α Wo ^ 2) *
          deriv (deriv (P1 α Wo M H)) x * (y : ℂ) := by
  let k : ℂ := xiParam α Wo / (Real.sqrt M : ℂ)
  let A' : ℂ :=
    ((M : ℂ) / xiParam α Wo ^ 2) *
      (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
      deriv (deriv (a1 α Wo M H)) x
  let B' : ℂ :=
    (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
      ((α ^ 2 : ℂ) / (2 * xiParam α Wo ^ 4)) * deriv (deriv (P1 α Wo M H)) x
  have harg : ∀ y' : ℝ, xiParam α Wo * (y' : ℂ) / (Real.sqrt M : ℂ) = k * (y' : ℂ) := fun y' ↦ by
    dsimp [k]; ring
  have hfun : (fun y' : ℝ ↦ (M : ℂ) * partialYY (firstOrderF α lam Wo M H) x y' -
      xiParam α Wo ^ 2 * firstOrderF α lam Wo M H x y') = fun y' : ℝ ↦
      A' * Complex.cosh (k * (y' : ℂ)) +
        B' * (2 * (M : ℂ) - xiParam α Wo ^ 2 * (y' : ℂ) ^ 2) := by
    funext y'; rw [firstOrderF_brinkman_operator hα hM, harg y']
  have hpoly : HasDerivAt (fun y' : ℝ ↦ 2 * (M : ℂ) - xiParam α Wo ^ 2 * (y' : ℂ) ^ 2)
      (0 - xiParam α Wo ^ 2 * (2 * (y : ℂ))) y :=
    (hasDerivAt_const y (2 * (M : ℂ))).fun_sub
      ((hasDerivAt_ofReal_sq y).const_mul (xiParam α Wo ^ 2))
  have hd := ((hasDerivAt_cosh_arg k y).const_mul A').fun_add (hpoly.const_mul B')
  rw [partialY_apply, hfun, hd.deriv]
  have hxi : xiParam α Wo ≠ 0 := xiParam_ne_zero hα Wo
  have hsqM : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne'
  have hMsq : (M : ℂ) = (Real.sqrt M : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hM.le]
  rw [← harg y]
  dsimp [A', B', k]
  rw [hMsq]
  field_simp
  ring

/-! ### Regularity and Full $O(\delta^2)$ BVP Verification (`manuscript.tex:290-349`) -/

private lemma deriv2_P1_contDiff {n : WithTop ℕ∞} {α Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ (n + 2) H) :
    ContDiff ℝ n (deriv (deriv (P1 α Wo M H))) := by
  have hH' : ContDiff ℝ ((n + 1) + 1) H := by
    simpa only [add_assoc, one_add_one_eq_two] using hH
  exact (contDiff_P1 hα hM hH_pos hH').deriv'.deriv'

private lemma deriv2_a1_contDiff {n : WithTop ℕ∞} {α Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ (n + 2) H) :
    ContDiff ℝ n (deriv (deriv (a1 α Wo M H))) := by
  have hH' : ContDiff ℝ ((n + 1) + 1) H := by
    simpa only [add_assoc, one_add_one_eq_two] using hH
  exact (contDiff_a1 hα hM hH_pos hH').deriv'.deriv'

theorem contDiff_firstOrderF {n : WithTop ℕ∞} {α lam Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ (n + 2) H) :
    ContDiff ℝ n (Function.uncurry (firstOrderF α lam Wo M H)) := by
  have hdP2 : ContDiff ℝ n (deriv (deriv (P1 α Wo M H))) :=
    deriv2_P1_contDiff hα hM hH_pos hH
  have hda2 : ContDiff ℝ n (deriv (deriv (a1 α Wo M H))) :=
    deriv2_a1_contDiff hα hM hH_pos hH
  have heq : Function.uncurry (firstOrderF α lam Wo M H) = fun p : ℝ × ℝ ↦
      (((Real.sqrt M : ℂ) / (2 * xiParam α Wo ^ 3)) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2)) *
          deriv (deriv (a1 α Wo M H)) p.1 * (p.2 : ℂ) *
          Complex.sinh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (p.2 : ℂ)) +
        ((((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
          ((α ^ 2 : ℂ) / (2 * xiParam α Wo ^ 4))) *
          deriv (deriv (P1 α Wo M H)) p.1 * (p.2 : ℂ) ^ 2 := by
    funext ⟨x, y⟩
    simp only [Function.uncurry_apply_pair, firstOrderF_apply, div_mul_eq_mul_div]
    ring
  rw [heq]
  exact (((((contDiff_const.mul (hda2.comp contDiff_fst)).mul
    (contDiff_ofReal_comp contDiff_snd)).mul (contDiff_sinh_scaled _ contDiff_snd))).add
      ((contDiff_const.mul (hdP2.comp contDiff_fst)).mul
        ((contDiff_ofReal_comp contDiff_snd).pow 2)))

theorem contDiff_firstOrderG {n : WithTop ℕ∞} {α lam Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ (n + 2) H) :
    ContDiff ℝ n (firstOrderG α lam Wo M H) := by
  have hH0 : ContDiff ℝ n H := hH.of_le le_self_add
  have hdP2 : ContDiff ℝ n (deriv (deriv (P1 α Wo M H))) :=
    deriv2_P1_contDiff hα hM hH_pos hH
  have hda2 : ContDiff ℝ n (deriv (deriv (a1 α Wo M H))) :=
    deriv2_a1_contDiff hα hM hH_pos hH
  have heq : firstOrderG α lam Wo M H = fun x ↦
      (((M : ℂ) / (2 * xiParam α Wo ^ 4)) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2)) *
          deriv (deriv (a1 α Wo M H)) x * (H x : ℂ) *
          Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H x : ℂ)) -
        ((((M : ℂ) * (Real.sqrt M : ℂ)) / (2 * xiParam α Wo ^ 5)) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2)) *
          deriv (deriv (a1 α Wo M H)) x *
          Complex.sinh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H x : ℂ)) +
        ((((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
          ((α ^ 2 : ℂ) / (6 * xiParam α Wo ^ 4))) *
          deriv (deriv (P1 α Wo M H)) x * (H x : ℂ) ^ 3 := by
    funext x
    rw [firstOrderG_eq hα hM H x]
    simp only [div_mul_eq_mul_div]
  rw [heq]
  exact (((((contDiff_const.mul hda2).mul (contDiff_ofReal_comp hH0)).mul
    (contDiff_cosh_scaled _ hH0)).sub
      ((contDiff_const.mul hda2).mul (contDiff_sinh_scaled _ hH0))).add
      ((contDiff_const.mul hdP2).mul ((contDiff_ofReal_comp hH0).pow 3)))

theorem contDiff_c1Coeff {n : WithTop ℕ∞} {α lam Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ (n + 2) H) :
    ContDiff ℝ n (c1Coeff α lam Wo M H) := by
  have hH0 : ContDiff ℝ n H := hH.of_le le_self_add
  have hF := (contDiff_firstOrderF (lam := lam) (Wo := Wo) hα hM hH_pos hH).comp
    (contDiff_id.prodMk hH0)
  have hG := contDiff_firstOrderG (lam := lam) (Wo := Wo) hα hM hH_pos hH
  have hnum : ContDiff ℝ n (fun x ↦
      firstOrderG α lam Wo M H x - (H x : ℂ) * firstOrderF α lam Wo M H x (H x)) :=
    hG.sub ((contDiff_ofReal_comp hH0).mul hF)
  have hden : ContDiff ℝ n (fun x ↦
      (H x : ℂ) * Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H x : ℂ)) -
        ((Real.sqrt M : ℂ) / xiParam α Wo) *
          Complex.sinh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H x : ℂ))) :=
    ((contDiff_ofReal_comp hH0).mul (contDiff_cosh_scaled _ hH0)).sub
      (contDiff_const.mul (contDiff_sinh_scaled _ hH0))
  have hden_ne : ∀ x : ℝ,
      (H x : ℂ) * Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H x : ℂ)) -
        ((Real.sqrt M : ℂ) / xiParam α Wo) *
          Complex.sinh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H x : ℂ)) ≠ 0 := fun x ↦ by
    simpa only [div_mul_eq_mul_div] using c1Coeff_denom_ne_zero (Wo := Wo) hα hM (hH_pos x)
  have heq : c1Coeff α lam Wo M H = fun x ↦
      (firstOrderG α lam Wo M H x - (H x : ℂ) * firstOrderF α lam Wo M H x (H x)) *
        ((H x : ℂ) * Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H x : ℂ)) -
          ((Real.sqrt M : ℂ) / xiParam α Wo) *
            Complex.sinh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H x : ℂ)))⁻¹ := by
    funext x
    rw [c1Coeff_apply, div_eq_mul_inv,
      show xiParam α Wo / (Real.sqrt M : ℂ) * (H x : ℂ) =
        xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ) from by ring]
  rw [heq]
  exact hnum.mul (hden.inv hden_ne)

theorem contDiff_c3Coeff {n : WithTop ℕ∞} {α lam Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ (n + 2) H) :
    ContDiff ℝ n (c3Coeff α lam Wo M H) := by
  have hH0 : ContDiff ℝ n H := hH.of_le le_self_add
  have hF := (contDiff_firstOrderF (lam := lam) (Wo := Wo) hα hM hH_pos hH).comp
    (contDiff_id.prodMk hH0)
  have hc1 := contDiff_c1Coeff (lam := lam) (Wo := Wo) hα hM hH_pos hH
  have heq : c3Coeff α lam Wo M H = fun x ↦
      -c1Coeff α lam Wo M H x *
          Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (H x : ℂ)) -
        firstOrderF α lam Wo M H x (H x) := by
    funext x; simp only [c3Coeff_apply, div_mul_eq_mul_div]
  rw [heq]
  exact (hc1.neg.mul (contDiff_cosh_scaled _ hH0)).sub hF

theorem contDiff_up1 {n : WithTop ℕ∞} {α lam Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ (n + 2) H) :
    ContDiff ℝ n (Function.uncurry (up1 α lam Wo M H)) := by
  have hF := contDiff_firstOrderF (lam := lam) (Wo := Wo) hα hM hH_pos hH
  have hc1 := (contDiff_c1Coeff (lam := lam) (Wo := Wo) hα hM hH_pos hH).comp
    (contDiff_fst : ContDiff ℝ n (Prod.fst : ℝ × ℝ → ℝ))
  have hc3 := (contDiff_c3Coeff (lam := lam) (Wo := Wo) hα hM hH_pos hH).comp
    (contDiff_fst : ContDiff ℝ n (Prod.fst : ℝ × ℝ → ℝ))
  have heq : Function.uncurry (up1 α lam Wo M H) = fun p : ℝ × ℝ ↦
      c1Coeff α lam Wo M H p.1 *
          Complex.cosh ((xiParam α Wo / (Real.sqrt M : ℂ)) * (p.2 : ℂ)) +
        c3Coeff α lam Wo M H p.1 + firstOrderF α lam Wo M H p.1 p.2 := by
    funext ⟨x, y⟩; simp only [Function.uncurry_apply_pair, up1_apply, div_mul_eq_mul_div]
  rw [heq]
  exact ((hc1.mul (contDiff_cosh_scaled _ contDiff_snd)).add hc3).add hF

theorem up1_wall_eq_zero (α lam Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    up1 α lam Wo M H x (H x) = 0 := by
  rw [up1_apply, c3Coeff_apply]; ring

theorem partialY_up1 (α lam Wo M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    partialY (up1 α lam Wo M H) x y =
      c1Coeff α lam Wo M H x * (xiParam α Wo / (Real.sqrt M : ℂ)) *
          Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
        partialY (firstOrderF α lam Wo M H) x y := by
  let k : ℂ := xiParam α Wo / (Real.sqrt M : ℂ)
  have harg : ∀ y' : ℝ, xiParam α Wo * (y' : ℂ) / (Real.sqrt M : ℂ) = k * (y' : ℂ) := fun y' ↦ by
    dsimp [k]; ring
  have hfun : (fun y' : ℝ ↦ up1 α lam Wo M H x y') = fun y' : ℝ ↦
      (c1Coeff α lam Wo M H x * Complex.cosh (k * (y' : ℂ)) + c3Coeff α lam Wo M H x) +
        firstOrderF α lam Wo M H x y' := by
    funext y'; rw [up1_apply, harg y']
  have hd_F : HasDerivAt (fun y' : ℝ ↦ firstOrderF α lam Wo M H x y')
      (partialY (firstOrderF α lam Wo M H) x y) y := by
    rw [partialY_firstOrderF]
    exact hasDerivAt_firstOrderF_y α lam Wo M H x y
  have hd_cosh := ((hasDerivAt_cosh_arg k y).const_mul (c1Coeff α lam Wo M H x)).fun_add
    (hasDerivAt_const y (c3Coeff α lam Wo M H x))
  rw [partialY_apply, hfun, (hd_cosh.fun_add hd_F).deriv, ← harg y]
  dsimp [k]
  ring

theorem partialY_up1_zero (α lam Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    partialY (up1 α lam Wo M H) x 0 = 0 := by
  rw [partialY_up1, partialY_firstOrderF_zero]
  simp

theorem partialYY_up1 {α lam Wo M : ℝ} (hM : 0 < M) (H : ℝ → ℝ) (x y : ℝ) :
    partialYY (up1 α lam Wo M H) x y =
      c1Coeff α lam Wo M H x * (xiParam α Wo ^ 2 / (M : ℂ)) *
          Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
        partialYY (firstOrderF α lam Wo M H) x y := by
  let k : ℂ := xiParam α Wo / (Real.sqrt M : ℂ)
  have harg : ∀ y' : ℝ, xiParam α Wo * (y' : ℂ) / (Real.sqrt M : ℂ) = k * (y' : ℂ) := fun y' ↦ by
    dsimp [k]; ring
  have hfun : (fun y' : ℝ ↦ partialY (up1 α lam Wo M H) x y') = fun y' : ℝ ↦
      (c1Coeff α lam Wo M H x * k) * Complex.sinh (k * (y' : ℂ)) +
        partialY (firstOrderF α lam Wo M H) x y' := by
    funext y'; rw [partialY_up1, harg y']
  have hd_pYF : HasDerivAt (fun y' : ℝ ↦ partialY (firstOrderF α lam Wo M H) x y')
      (partialYY (firstOrderF α lam Wo M H) x y) y := by
    rw [partialYY_firstOrderF hM]
    exact hasDerivAt_partialY_firstOrderF_y hM H x y
  have hd := ((hasDerivAt_sinh_arg k y).const_mul (c1Coeff α lam Wo M H x * k)).fun_add hd_pYF
  rw [partialYY_apply, hfun, hd.deriv]
  have hMsq : (Real.sqrt M : ℂ) ^ 2 = (M : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hM.le]
  rw [← harg y]
  dsimp [k]
  calc c1Coeff α lam Wo M H x * (xiParam α Wo / (Real.sqrt M : ℂ)) *
          ((xiParam α Wo / (Real.sqrt M : ℂ)) *
            Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))) +
          partialYY (firstOrderF α lam Wo M H) x y
      = c1Coeff α lam Wo M H x * (xiParam α Wo ^ 2 / (Real.sqrt M : ℂ) ^ 2) *
          Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
          partialYY (firstOrderF α lam Wo M H) x y := by ring
    _ = c1Coeff α lam Wo M H x * (xiParam α Wo ^ 2 / (M : ℂ)) *
          Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
          partialYY (firstOrderF α lam Wo M H) x y := by rw [hMsq]

/-- Closed-form evaluation of `(M ∂_{yy} - ξ²) up1`. -/
theorem up1_brinkman_operator {α lam Wo M : ℝ} (hα : α ≠ 0) (hM : 0 < M)
    (H : ℝ → ℝ) (x y : ℝ) :
    (M : ℂ) * partialYY (up1 α lam Wo M H) x y - xiParam α Wo ^ 2 * up1 α lam Wo M H x y =
      -xiParam α Wo ^ 2 * c3Coeff α lam Wo M H x +
        ((M : ℂ) / xiParam α Wo ^ 2) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x *
          Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
          ((α ^ 2 : ℂ) / (2 * xiParam α Wo ^ 4)) * deriv (deriv (P1 α Wo M H)) x *
          (2 * (M : ℂ) - xiParam α Wo ^ 2 * (y : ℂ) ^ 2) := by
  have hM0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  rw [partialYY_up1 hM, up1_apply]
  calc (M : ℂ) * (c1Coeff α lam Wo M H x * (xiParam α Wo ^ 2 / (M : ℂ)) *
          Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
        partialYY (firstOrderF α lam Wo M H) x y) -
      xiParam α Wo ^ 2 * (c1Coeff α lam Wo M H x *
        Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
        c3Coeff α lam Wo M H x + firstOrderF α lam Wo M H x y)
      = ((M : ℂ) * partialYY (firstOrderF α lam Wo M H) x y -
          xiParam α Wo ^ 2 * firstOrderF α lam Wo M H x y) -
        xiParam α Wo ^ 2 * c3Coeff α lam Wo M H x := by field_simp; ring
    _ = _ := by rw [firstOrderF_brinkman_operator hα hM]; ring

/-- Third-order ODE Eq. (326) (`manuscript.tex:326`) satisfied by `up1`. -/
theorem up1_third_order_ode {α lam Wo M : ℝ} (hα : α ≠ 0) (hM : 0 < M)
    (H : ℝ → ℝ) (x y : ℝ) :
    partialY (fun x' y' ↦ (M : ℂ) * partialYY (up1 α lam Wo M H) x' y' -
        xiParam α Wo ^ 2 * up1 α lam Wo M H x' y') x y =
      ((Real.sqrt M : ℂ) / xiParam α Wo) *
          (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - etaParam Wo ^ 2) *
          deriv (deriv (a1 α Wo M H)) x *
          Complex.sinh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) -
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * ((α ^ 2 : ℂ) / xiParam α Wo ^ 2) *
          deriv (deriv (P1 α Wo M H)) x * (y : ℂ) := by
  have hfun : (fun y' : ℝ ↦ (M : ℂ) * partialYY (up1 α lam Wo M H) x y' -
      xiParam α Wo ^ 2 * up1 α lam Wo M H x y') = fun y' : ℝ ↦
      -xiParam α Wo ^ 2 * c3Coeff α lam Wo M H x +
        ((M : ℂ) * partialYY (firstOrderF α lam Wo M H) x y' -
          xiParam α Wo ^ 2 * firstOrderF α lam Wo M H x y') := by
    funext y'
    rw [up1_brinkman_operator hα hM, firstOrderF_brinkman_operator hα hM]
    ring
  rw [partialY_apply, hfun, deriv_const_add,
    ← partialY_apply (fun x' y' ↦ (M : ℂ) * partialYY (firstOrderF α lam Wo M H) x' y' -
      xiParam α Wo ^ 2 * firstOrderF α lam Wo M H x' y') x y]
  exact firstOrderF_ode hα hM H x y

/-- Zero $O(\delta^2)$ cross-sectional volumetric flux condition Eq. (305)
(`manuscript.tex:305`) for `up1`. -/
theorem integral_up1_eq_zero {α lam Wo M : ℝ} (hα : α ≠ 0) (hM : 0 < M)
    {H : ℝ → ℝ} {x : ℝ} (hH : 0 < H x) :
    ∫ y in (0 : ℝ)..(H x), up1 α lam Wo M H x y = 0 := by
  let k : ℂ := xiParam α Wo / (Real.sqrt M : ℂ)
  have hxi : xiParam α Wo ≠ 0 := xiParam_ne_zero hα Wo
  have hsqM : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne'
  have hk : k ≠ 0 := div_ne_zero hxi hsqM
  have harg : ∀ y : ℝ, xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ) = k * (y : ℂ) := fun y ↦ by
    dsimp [k]; ring
  let g1 : ℝ → ℂ := fun y ↦ c1Coeff α lam Wo M H x * Complex.cosh (k * (y : ℂ)) +
    c3Coeff α lam Wo M H x
  let G1 : ℝ → ℂ := fun y ↦ (c1Coeff α lam Wo M H x / k) * Complex.sinh (k * (y : ℂ)) +
    c3Coeff α lam Wo M H x * (y : ℂ)
  have hg1_cont : Continuous g1 :=
    (continuous_const.mul (Complex.continuous_cosh.comp
      (continuous_const.mul Complex.continuous_ofReal))).add continuous_const
  have hsplit : up1 α lam Wo M H x = fun y ↦ g1 y + firstOrderF α lam Wo M H x y := by
    funext y; rw [up1_apply, harg y]
  rw [hsplit, intervalIntegral.integral_add (hg1_cont.intervalIntegrable 0 (H x))
    ((continuous_firstOrderF_y α lam Wo M H x).intervalIntegrable 0 (H x))]
  have hG1_deriv : ∀ y ∈ uIcc (0 : ℝ) (H x), HasDerivAt G1 (g1 y) y := fun y _ ↦ by
    have hd := ((hasDerivAt_sinh_arg k y).const_mul (c1Coeff α lam Wo M H x / k)).fun_add
      ((hasDerivAt_ofReal y).const_mul (c3Coeff α lam Wo M H x))
    refine hd.congr_deriv ?_
    dsimp [g1]; field_simp [hk]
  have hint1 : ∫ y in (0 : ℝ)..(H x), g1 y = G1 (H x) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG1_deriv
      (hg1_cont.intervalIntegrable 0 (H x))]
    have h0 : G1 0 = 0 := by simp [G1]
    rw [h0, sub_zero]
  rw [hint1, ← firstOrderG_apply]
  dsimp [G1, k]
  rw [← harg (H x), c3Coeff_apply]
  set S : ℂ := Complex.sinh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ))
  set C : ℂ := Complex.cosh (xiParam α Wo * (H x : ℂ) / (Real.sqrt M : ℂ))
  set D : ℂ := (H x : ℂ) * C - ((Real.sqrt M : ℂ) / xiParam α Wo) * S
  have hD : D ≠ 0 := c1Coeff_denom_ne_zero (Wo := Wo) hα hM hH
  have hc1D : c1Coeff α lam Wo M H x * D =
      firstOrderG α lam Wo M H x - (H x : ℂ) * firstOrderF α lam Wo M H x (H x) := by
    rw [c1Coeff_apply]
    exact div_mul_cancel₀ _ hD
  have hS_split : c1Coeff α lam Wo M H x / (xiParam α Wo / (Real.sqrt M : ℂ)) * S +
      (-c1Coeff α lam Wo M H x * C - firstOrderF α lam Wo M H x (H x)) * (H x : ℂ) +
      firstOrderG α lam Wo M H x =
      -(c1Coeff α lam Wo M H x * D) +
        (firstOrderG α lam Wo M H x - (H x : ℂ) * firstOrderF α lam Wo M H x (H x)) := by
    dsimp [D]
    field_simp [hxi, hsqM]
    ring
  rw [hS_split, hc1D]
  ring

theorem vp1_centerline_eq_zero (α lam Wo M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    vp1 α lam Wo M H x 0 = 0 := by
  simp [vp1_apply]

private lemma hasDerivAt_vp1_y {α lam Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ t : ℝ, 0 < H t) (hH : ContDiff ℝ 4 H) (x y : ℝ) :
    HasDerivAt (vp1 α lam Wo M H x) (-partialX (up1 α lam Wo M H) x y) y := by
  have hH3 : ContDiff ℝ ((1 : WithTop ℕ∞) + 2) H := hH.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 (Function.uncurry (up1 α lam Wo M H)) :=
    contDiff_up1 hα hM hH_pos hH3
  have hcont_pX : Continuous (fun y' : ℝ ↦ partialX (up1 α lam Wo M H) x y') := by
    have hc : Continuous (Function.uncurry (partialX (up1 α lam Wo M H))) := by
      rw [continuous_iff_continuousAt]
      intro p
      exact (contDiffAt_partialX (m := 0) hu1.contDiffAt).continuousAt
    exact hc.comp (continuous_const.prodMk continuous_id)
  have hd_int := intervalIntegral.integral_hasDerivAt_right (hcont_pX.intervalIntegrable 0 y)
    hcont_pX.stronglyMeasurable.stronglyMeasurableAtFilter hcont_pX.continuousAt
  have hfun : vp1 α lam Wo M H x =
      fun y' : ℝ ↦ -(∫ s in (0 : ℝ)..y', partialX (up1 α lam Wo M H) x s) := by
    funext y'; exact vp1_apply α lam Wo M H x y'
  rw [hfun]
  exact hd_int.fun_neg

theorem partialX_up1_add_partialY_vp1 {α lam Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ t : ℝ, 0 < H t) (hH : ContDiff ℝ 4 H) (x y : ℝ) :
    partialX (up1 α lam Wo M H) x y + partialY (vp1 α lam Wo M H) x y = 0 := by
  rw [partialY_apply, (hasDerivAt_vp1_y hα hM hH_pos hH x y).deriv, add_neg_cancel]

/-- Wall impermeability $v_{p_1}(x, H(x)) = 0$ deduced directly from
`wall_normal_vel_zero_of_const_flux` and `integral_up1_eq_zero`. -/
theorem vp1_wall_eq_zero {α lam Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ t : ℝ, 0 < H t) (hH : ContDiff ℝ 4 H) (x : ℝ) :
    vp1 α lam Wo M H x (H x) = 0 := by
  have hH3 : ContDiff ℝ ((1 : WithTop ℕ∞) + 2) H := hH.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 (Function.uncurry (up1 α lam Wo M H)) :=
    contDiff_up1 hα hM hH_pos hH3
  have hv_diff : Differentiable ℝ (vp1 α lam Wo M H x) := fun y ↦
    (hasDerivAt_vp1_y hα hM hH_pos hH x y).differentiableAt
  exact wall_normal_vel_zero_of_const_flux (Q₀ := 0) hu1 hv_diff.continuous.continuousOn
    (fun y _ ↦ hv_diff y) (hH.differentiable (by norm_num) x) (hH_pos x)
    (fun x' y _ ↦ partialX_up1_add_partialY_vp1 hα hM hH_pos hH x' y)
    (up1_wall_eq_zero α lam Wo M H x) (vp1_centerline_eq_zero α lam Wo M H x)
    (fun x' ↦ integral_up1_eq_zero hα hM (hH_pos x'))

/-- First-order $y$-momentum identity Eq. (291) (`manuscript.tex:291`) satisfied by `Pp1`. -/
theorem partialY_Pp1 {α lam Wo M : ℝ} (hα : α ≠ 0) (hM : 0 < M) (H : ℝ → ℝ) (x y : ℝ) :
    ((α ^ 2 : ℝ) : ℂ) * partialY (Pp1 α lam Wo M H) x y =
      (M : ℂ) * partialYY (vp0 α Wo M H) x y -
        (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * vp0 α Wo M H x y := by
  let k : ℂ := xiParam α Wo / (Real.sqrt M : ℂ)
  have harg : ∀ y' : ℝ, xiParam α Wo * (y' : ℂ) / (Real.sqrt M : ℂ) = k * (y' : ℂ) := fun y' ↦ by
    dsimp [k]; ring
  let C0 : ℂ := ∫ t in (0 : ℝ)..x,
    ((M : ℂ) * ((α ^ 2 * (lam ^ 2 - 1) : ℝ) : ℂ) / xiParam α Wo ^ 2 *
        ((α ^ 2 : ℂ) / xiParam α Wo ^ 2 * deriv (deriv (P1 α Wo M H)) t +
          deriv (deriv (a1 α Wo M H)) t) -
      xiParam α Wo ^ 2 * c3Coeff α lam Wo M H t) / ((α ^ 2 : ℝ) : ℂ)
  let A1 : ℂ := -(((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
    ((α ^ 2 : ℂ) / (2 * xiParam α Wo ^ 2)) * deriv (P1 α Wo M H) x
  let A2 : ℂ := ((M : ℂ) * ((α ^ 2 * (lam ^ 2 - 1) : ℝ) : ℂ) / xiParam α Wo ^ 2) *
    deriv (a1 α Wo M H) x
  have hfun : (fun y' : ℝ ↦ Pp1 α lam Wo M H x y') = fun y' : ℝ ↦
      C0 + (A1 * (y' : ℂ) ^ 2 + A2 * (Complex.cosh (k * (y' : ℂ)) - 1)) / ((α ^ 2 : ℝ) : ℂ) := by
    funext y'; rw [Pp1_apply, harg y']
  have hd1 := (hasDerivAt_ofReal_sq y).const_mul A1
  have hd2 := ((hasDerivAt_cosh_arg k y).fun_sub (hasDerivAt_const y (1 : ℂ))).const_mul A2
  have hd := (hasDerivAt_const y C0).fun_add ((hd1.fun_add hd2).div_const ((α ^ 2 : ℝ) : ℂ))
  rw [partialY_apply, hfun, hd.deriv, partialYY_vp0 hα hM, vp0_apply]
  have ha : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hxi : xiParam α Wo ≠ 0 := xiParam_ne_zero hα Wo
  have hsqM : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne'
  have hMsq : (M : ℂ) = (Real.sqrt M : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hM.le]
  have hxi2 := xiParam_sq_eq_etaParam_sq_add α Wo
  have hxi3 : xiParam α Wo ^ 3 = xiParam α Wo * (etaParam Wo ^ 2 + (α ^ 2 : ℂ)) := by
    rw [pow_succ', hxi2]
  rw [← harg y]
  dsimp [A1, A2, k]
  rw [hMsq]
  field_simp
  push_cast
  rw [hxi3]
  ring

/-- First-order $x$-momentum identity Eq. (290) (`manuscript.tex:290`) satisfied by `Pp1`. -/
theorem partialX_Pp1 {α lam Wo M : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ t : ℝ, 0 < H t) (hH : ContDiff ℝ 4 H) (x y : ℝ) :
    ((α ^ 2 : ℝ) : ℂ) * partialX (Pp1 α lam Wo M H) x y =
      (M : ℂ) * (partialXX (up0 α Wo M H) x y + partialYY (up1 α lam Wo M H) x y) -
        xiParam α Wo ^ 2 * up1 α lam Wo M H x y := by
  have hH2 : ContDiff ℝ ((2 : WithTop ℕ∞) + 2) H := by
    simpa only [show (2 : WithTop ℕ∞) + 2 = 4 by norm_num] using hH
  have hH2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) H := hH.of_le (by norm_num)
  have hc3_c2 : ContDiff ℝ 2 (c3Coeff α lam Wo M H) := contDiff_c3Coeff hα hM hH_pos hH2
  have hdP2_c2 := deriv2_P1_contDiff (Wo := Wo) hα hM hH_pos hH2
  have hda2_c2 := deriv2_a1_contDiff (Wo := Wo) hα hM hH_pos hH2
  let g : ℝ → ℂ := fun t ↦
    ((M : ℂ) * ((α ^ 2 * (lam ^ 2 - 1) : ℝ) : ℂ) / xiParam α Wo ^ 2 *
        ((α ^ 2 : ℂ) / xiParam α Wo ^ 2 * deriv (deriv (P1 α Wo M H)) t +
          deriv (deriv (a1 α Wo M H)) t) -
      xiParam α Wo ^ 2 * c3Coeff α lam Wo M H t) / ((α ^ 2 : ℝ) : ℂ)
  have hg_cont : Continuous g :=
    (((contDiff_const.mul ((contDiff_const.mul hdP2_c2).add hda2_c2)).sub
      (contDiff_const.mul hc3_c2)).div_const _).continuous
  have hd_int : HasDerivAt (fun x' : ℝ ↦ ∫ t in (0 : ℝ)..x', g t) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hdP1 : HasDerivAt (deriv (P1 α Wo M H)) (deriv (deriv (P1 α Wo M H)) x) x :=
    ((contDiff_P1 hα hM hH_pos hH2').deriv'.differentiable one_ne_zero x).hasDerivAt
  have hda1 : HasDerivAt (deriv (a1 α Wo M H)) (deriv (deriv (a1 α Wo M H)) x) x :=
    ((contDiff_a1 hα hM hH_pos hH2').deriv'.differentiable one_ne_zero x).hasDerivAt
  let B1 : ℂ := -(((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) *
    ((α ^ 2 : ℂ) / (2 * xiParam α Wo ^ 2)) * (y : ℂ) ^ 2
  let B2 : ℂ := ((M : ℂ) * ((α ^ 2 * (lam ^ 2 - 1) : ℝ) : ℂ) / xiParam α Wo ^ 2) *
    (Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) - 1)
  have hfun : (fun x' : ℝ ↦ Pp1 α lam Wo M H x' y) = fun x' : ℝ ↦
      (∫ t in (0 : ℝ)..x', g t) +
        (B1 * deriv (P1 α Wo M H) x' + B2 * deriv (a1 α Wo M H) x') / ((α ^ 2 : ℝ) : ℂ) := by
    funext x'; rw [Pp1_apply]; dsimp [g, B1, B2]; ring
  have hd_y := ((hdP1.const_mul B1).fun_add (hda1.const_mul B2)).div_const ((α ^ 2 : ℝ) : ℂ)
  rw [partialX_apply, hfun, (hd_int.fun_add hd_y).deriv,
    partialXX_up0 hα hM hH_pos (hH.of_le (by norm_num)) x y]
  have hsep : (M : ℂ) * (-(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * deriv (deriv (P1 α Wo M H)) x +
        deriv (deriv (a1 α Wo M H)) x *
          Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ)) +
        partialYY (up1 α lam Wo M H) x y) -
      xiParam α Wo ^ 2 * up1 α lam Wo M H x y =
      ((M : ℂ) * partialYY (up1 α lam Wo M H) x y - xiParam α Wo ^ 2 * up1 α lam Wo M H x y) +
      (M : ℂ) * (-(α ^ 2 : ℂ) / xiParam α Wo ^ 2 * deriv (deriv (P1 α Wo M H)) x +
        deriv (deriv (a1 α Wo M H)) x *
          Complex.cosh (xiParam α Wo * (y : ℂ) / (Real.sqrt M : ℂ))) := by ring
  rw [hsep, up1_brinkman_operator hα hM]
  have ha : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hxi : xiParam α Wo ≠ 0 := xiParam_ne_zero hα Wo
  have hxi2 := xiParam_sq_eq_etaParam_sq_add α Wo
  dsimp [g, B1, B2]; field_simp; push_cast
  rw [show xiParam α Wo ^ 6 = (xiParam α Wo ^ 2) ^ 3 by ring,
    show xiParam α Wo ^ 4 = (xiParam α Wo ^ 2) ^ 2 by ring, hxi2]; ring

/-- Full verification that `(up0, vp0, up1, vp1, Pp1)` solves the first-order ($O(\delta^2)$)
pulsatile BVP `IsFirstOrderPulsatile` (`manuscript.tex:290-349`). -/
theorem isFirstOrderPulsatile_solution {M α lam Wo : ℝ} {H : ℝ → ℝ}
    (hα : α ≠ 0) (hM : 0 < M) (hH_pos : ∀ x : ℝ, 0 < H x) (hH : ContDiff ℝ 4 H) :
    IsFirstOrderPulsatile M α lam Wo H (up0 α Wo M H) (vp0 α Wo M H)
      (up1 α lam Wo M H) (vp1 α lam Wo M H) (Pp1 α lam Wo M H) := by
  rw [isFirstOrderPulsatile_iff]
  refine ⟨fun x y _ ↦ ⟨?_, ?_, partialX_up1_add_partialY_vp1 hα hM hH_pos hH x y⟩,
    fun x ↦ ⟨up1_wall_eq_zero α lam Wo M H x, vp1_wall_eq_zero hα hM hH_pos hH x⟩,
    fun x ↦ ⟨partialY_up1_zero α lam Wo M H x, vp1_centerline_eq_zero α lam Wo M H x⟩,
    fun x ↦ integral_up1_eq_zero hα hM (hH_pos x)⟩
  · exact (partialX_Pp1 hα hM hH_pos hH x y).symm
  · exact (partialY_Pp1 hα hM H x y).symm

/-! ### Steady ($O(\delta^2)$, $\mathrm{Wo} = 0$) Specialization (`manuscript.tex:351`) -/

private lemma deriv_ofReal_comp (g : ℝ → ℝ) (x : ℝ) :
    deriv (fun t : ℝ ↦ (g t : ℂ)) x = ((deriv g x : ℝ) : ℂ) := by
  by_cases hg : DifferentiableAt ℝ g x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hg.hasDerivAt).deriv
  · have hnc : ¬DifferentiableAt ℝ (fun t : ℝ ↦ (g t : ℂ)) x := fun hc ↦ hg <| by
      have heq : g = fun t ↦ Complex.reCLM (g t : ℂ) := funext fun _ ↦ rfl
      rw [heq]
      exact Complex.reCLM.differentiableAt.comp x hc
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hnc,
      Complex.ofReal_zero]

private lemma deriv2_ofReal_comp (g : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (g t : ℂ))) x = ((deriv (deriv g) x : ℝ) : ℂ) := by
  have h1 : deriv (fun t : ℝ ↦ (g t : ℂ)) = fun t ↦ ((deriv g t : ℝ) : ℂ) :=
    funext (deriv_ofReal_comp g)
  rw [h1, deriv_ofReal_comp]

private lemma complex_eq_ofReal_re_of_im_zero {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext rfl (by simp [hz])

private lemma deriv2_im_eq_zero {f : ℝ → ℂ} (hf : ∀ t : ℝ, (f t).im = 0) (x : ℝ) :
    (deriv (deriv f) x).im = 0 := by
  have hf_re : f = fun t ↦ ((f t).re : ℂ) :=
    funext fun t ↦ complex_eq_ofReal_re_of_im_zero (hf t)
  rw [hf_re, deriv2_ofReal_comp, Complex.ofReal_im]

private lemma im_zero_two : (2 : ℂ).im = 0 := by simp
private lemma im_zero_add {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z + w).im = 0 := by
  simp [hz, hw]
private lemma im_zero_sub {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z - w).im = 0 := by
  simp [hz, hw]
private lemma im_zero_neg {z : ℂ} (hz : z.im = 0) : (-z).im = 0 := by simp [hz]
private lemma im_zero_mul {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z * w).im = 0 := by
  simp [hz, hw]
private lemma im_zero_pow {z : ℂ} (hz : z.im = 0) (n : ℕ) : (z ^ n).im = 0 := by
  rw [complex_eq_ofReal_re_of_im_zero hz, ← Complex.ofReal_pow, Complex.ofReal_im]
private lemma im_zero_div {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z / w).im = 0 := by
  rw [complex_eq_ofReal_re_of_im_zero hz, complex_eq_ofReal_re_of_im_zero hw,
    ← Complex.ofReal_div, Complex.ofReal_im]
private lemma im_zero_cosh {z : ℂ} (hz : z.im = 0) : (Complex.cosh z).im = 0 := by
  rw [complex_eq_ofReal_re_of_im_zero hz, ← Complex.ofReal_cosh, Complex.ofReal_im]
private lemma im_zero_sinh {z : ℂ} (hz : z.im = 0) : (Complex.sinh z).im = 0 := by
  rw [complex_eq_ofReal_re_of_im_zero hz, ← Complex.ofReal_sinh, Complex.ofReal_im]
private lemma ofReal_mul_div_sqrt (a y M : ℝ) :
    (a : ℂ) * (y : ℂ) / (Real.sqrt M : ℂ) = ((a * y / Real.sqrt M : ℝ) : ℂ) := by
  push_cast; rfl

/-- Steady leading-order cosh coefficient $a_1^{\mathrm{steady}}(x)$ (`Wo = 0`). -/
def a1Steady (α M : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  α / (Real.sqrt M * Real.sinh (α * H x / Real.sqrt M) -
    α * H x * Real.cosh (α * H x / Real.sqrt M))

theorem a1Steady_def (α M : ℝ) (H : ℝ → ℝ) :
    a1Steady α M H = fun x ↦
      α / (Real.sqrt M * Real.sinh (α * H x / Real.sqrt M) -
        α * H x * Real.cosh (α * H x / Real.sqrt M)) := by rfl

@[simp]
theorem a1Steady_apply (α M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    a1Steady α M H x =
      α / (Real.sqrt M * Real.sinh (α * H x / Real.sqrt M) -
        α * H x * Real.cosh (α * H x / Real.sqrt M)) := by rfl

theorem a1Steady_coe {α M : ℝ} (hα : 0 < α) (H : ℝ → ℝ) (x : ℝ) :
    (a1Steady α M H x : ℂ) = a1 α 0 M H x := by
  rw [a1_apply, ← P1Steady_coe hα H x, xiParam_zero_wo_of_nonneg hα.le, a1Steady_apply,
    P1Steady_apply, ofReal_mul_div_sqrt, ← Complex.ofReal_cosh]
  have hcosh : Real.cosh (α * H x / Real.sqrt M) ≠ 0 := (Real.cosh_pos _).ne'
  exact_mod_cast (by field_simp [hα.ne', hcosh] :
    α / (Real.sqrt M * Real.sinh (α * H x / Real.sqrt M) -
      α * H x * Real.cosh (α * H x / Real.sqrt M)) =
    α ^ 2 / α ^ 2 *
      (α * Real.cosh (α * H x / Real.sqrt M) /
        (Real.sqrt M * Real.sinh (α * H x / Real.sqrt M) -
          α * H x * Real.cosh (α * H x / Real.sqrt M))) /
      Real.cosh (α * H x / Real.sqrt M))

/-- Steady $O(\delta^2)$ particular-solution term $F^{\mathrm{steady}}(x, y)$ (`Wo = 0`). -/
def firstOrderFSteady (α lam M : ℝ) (H : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (Real.sqrt M / (2 * α ^ 3)) * (α ^ 2 * (lam ^ 2 - 2)) *
      deriv (deriv (a1Steady α M H)) x * y * Real.sinh (α * y / Real.sqrt M) +
    (α ^ 2 * lam ^ 2) * ((α ^ 2 / (2 * α ^ 4)) * deriv (deriv (P1Steady α M H)) x * y ^ 2)

theorem firstOrderFSteady_def (α lam M : ℝ) (H : ℝ → ℝ) :
    firstOrderFSteady α lam M H = fun x (y : ℝ) ↦
      (Real.sqrt M / (2 * α ^ 3)) * (α ^ 2 * (lam ^ 2 - 2)) *
          deriv (deriv (a1Steady α M H)) x * y * Real.sinh (α * y / Real.sqrt M) +
        (α ^ 2 * lam ^ 2) *
          ((α ^ 2 / (2 * α ^ 4)) * deriv (deriv (P1Steady α M H)) x * y ^ 2) := by rfl

@[simp]
theorem firstOrderFSteady_apply (α lam M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    firstOrderFSteady α lam M H x y =
      (Real.sqrt M / (2 * α ^ 3)) * (α ^ 2 * (lam ^ 2 - 2)) *
          deriv (deriv (a1Steady α M H)) x * y * Real.sinh (α * y / Real.sqrt M) +
        (α ^ 2 * lam ^ 2) *
          ((α ^ 2 / (2 * α ^ 4)) * deriv (deriv (P1Steady α M H)) x * y ^ 2) := by rfl

/-- Steady $O(\delta^2)$ integral $G^{\mathrm{steady}}(x) = \int_0^{H(x)} F^{\mathrm{steady}}$
(`Wo = 0`). -/
def firstOrderGSteady (α lam M : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..(H x), firstOrderFSteady α lam M H x y

theorem firstOrderGSteady_def (α lam M : ℝ) (H : ℝ → ℝ) :
    firstOrderGSteady α lam M H = fun x ↦
      ∫ y in (0 : ℝ)..(H x), firstOrderFSteady α lam M H x y := by rfl

@[simp]
theorem firstOrderGSteady_apply (α lam M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    firstOrderGSteady α lam M H x =
      ∫ y in (0 : ℝ)..(H x), firstOrderFSteady α lam M H x y := by rfl

/-- Steady $O(\delta^2)$ coefficient $c_1^{\mathrm{steady}}(x)$ (`Wo = 0`). -/
def c1Steady (α lam M : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  (firstOrderGSteady α lam M H x - H x * firstOrderFSteady α lam M H x (H x)) /
    (H x * Real.cosh (α * H x / Real.sqrt M) -
      (Real.sqrt M / α) * Real.sinh (α * H x / Real.sqrt M))

theorem c1Steady_def (α lam M : ℝ) (H : ℝ → ℝ) :
    c1Steady α lam M H = fun x ↦
      (firstOrderGSteady α lam M H x - H x * firstOrderFSteady α lam M H x (H x)) /
        (H x * Real.cosh (α * H x / Real.sqrt M) -
          (Real.sqrt M / α) * Real.sinh (α * H x / Real.sqrt M)) := by rfl

@[simp]
theorem c1Steady_apply (α lam M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    c1Steady α lam M H x =
      (firstOrderGSteady α lam M H x - H x * firstOrderFSteady α lam M H x (H x)) /
        (H x * Real.cosh (α * H x / Real.sqrt M) -
          (Real.sqrt M / α) * Real.sinh (α * H x / Real.sqrt M)) := by rfl

/-- Steady $O(\delta^2)$ coefficient $c_3^{\mathrm{steady}}(x)$ (`Wo = 0`). -/
def c3Steady (α lam M : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  -c1Steady α lam M H x * Real.cosh (α * H x / Real.sqrt M) -
    firstOrderFSteady α lam M H x (H x)

theorem c3Steady_def (α lam M : ℝ) (H : ℝ → ℝ) :
    c3Steady α lam M H = fun x ↦
      -c1Steady α lam M H x * Real.cosh (α * H x / Real.sqrt M) -
        firstOrderFSteady α lam M H x (H x) := by rfl

@[simp]
theorem c3Steady_apply (α lam M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    c3Steady α lam M H x =
      -c1Steady α lam M H x * Real.cosh (α * H x / Real.sqrt M) -
        firstOrderFSteady α lam M H x (H x) := by rfl

/-- Steady first-order ($O(\delta^2)$) axial velocity $u_{s_1}(x, y)$ (`Wo = 0`,
`manuscript.tex:351`). -/
def us1 (α lam M : ℝ) (H : ℝ → ℝ) (x y : ℝ) : ℝ :=
  c1Steady α lam M H x * Real.cosh (α * y / Real.sqrt M) + c3Steady α lam M H x +
    firstOrderFSteady α lam M H x y

theorem us1_def (α lam M : ℝ) (H : ℝ → ℝ) :
    us1 α lam M H = fun x (y : ℝ) ↦
      c1Steady α lam M H x * Real.cosh (α * y / Real.sqrt M) + c3Steady α lam M H x +
        firstOrderFSteady α lam M H x y := by rfl

@[simp]
theorem us1_apply (α lam M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    us1 α lam M H x y =
      c1Steady α lam M H x * Real.cosh (α * y / Real.sqrt M) + c3Steady α lam M H x +
        firstOrderFSteady α lam M H x y := by rfl

theorem firstOrderFSteady_coe {α lam M : ℝ} (hα : 0 < α) (H : ℝ → ℝ) (x y : ℝ) :
    (firstOrderFSteady α lam M H x y : ℂ) = firstOrderF α lam 0 M H x y := by
  have hdP : deriv (deriv (P1 α 0 M H)) x = ((deriv (deriv (P1Steady α M H)) x : ℝ) : ℂ) := by
    rw [show P1 α 0 M H = fun t ↦ (P1Steady α M H t : ℂ) from
      funext fun t ↦ (P1Steady_coe hα H t).symm, deriv2_ofReal_comp]
  have hda : deriv (deriv (a1 α 0 M H)) x = ((deriv (deriv (a1Steady α M H)) x : ℝ) : ℂ) := by
    rw [show a1 α 0 M H = fun t ↦ (a1Steady α M H t : ℂ) from
      funext fun t ↦ (a1Steady_coe hα H t).symm, deriv2_ofReal_comp]
  rw [firstOrderF_apply, firstOrderFSteady_apply, etaParam_zero, xiParam_zero_wo_of_nonneg hα.le,
    hdP, hda, ofReal_mul_div_sqrt, ← Complex.ofReal_sinh]
  simp only [zero_pow two_ne_zero, sub_zero, add_zero]; push_cast; ring

theorem firstOrderGSteady_coe {α lam M : ℝ} (hα : 0 < α) (H : ℝ → ℝ) (x : ℝ) :
    (firstOrderGSteady α lam M H x : ℂ) = firstOrderG α lam 0 M H x := by
  rw [firstOrderGSteady_apply, firstOrderG_apply, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun y _ ↦ firstOrderFSteady_coe hα H x y

theorem c1Steady_coe {α lam M : ℝ} (hα : 0 < α) (H : ℝ → ℝ) (x : ℝ) :
    (c1Steady α lam M H x : ℂ) = c1Coeff α lam 0 M H x := by
  rw [c1Steady_apply, c1Coeff_apply, ← firstOrderGSteady_coe hα, ← firstOrderFSteady_coe hα,
    xiParam_zero_wo_of_nonneg hα.le, ofReal_mul_div_sqrt, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh]
  push_cast; rfl

theorem c3Steady_coe {α lam M : ℝ} (hα : 0 < α) (H : ℝ → ℝ) (x : ℝ) :
    (c3Steady α lam M H x : ℂ) = c3Coeff α lam 0 M H x := by
  rw [c3Steady_apply, c3Coeff_apply, ← c1Steady_coe hα, ← firstOrderFSteady_coe hα,
    xiParam_zero_wo_of_nonneg hα.le, ofReal_mul_div_sqrt, ← Complex.ofReal_cosh]
  push_cast; rfl

theorem us1_coe {α lam M : ℝ} (hα : 0 < α) (H : ℝ → ℝ) (x y : ℝ) :
    (us1 α lam M H x y : ℂ) = up1 α lam 0 M H x y := by
  rw [us1_apply, up1_apply, ← c1Steady_coe hα, ← c3Steady_coe hα, ← firstOrderFSteady_coe hα,
    xiParam_zero_wo_of_nonneg hα.le, ofReal_mul_div_sqrt, ← Complex.ofReal_cosh]
  push_cast; rfl

theorem P1_im_eq_zero (α M : ℝ) (H : ℝ → ℝ) (x : ℝ) : (P1 α 0 M H x).im = 0 := by
  rw [P1_apply, leadingDenom_apply, xiParam_zero_wo]
  have harg : ((((|α| : ℝ) : ℂ) * (H x : ℂ) / (Real.sqrt M : ℂ))).im = 0 :=
    im_zero_div (im_zero_mul (Complex.ofReal_im _) (Complex.ofReal_im _)) (Complex.ofReal_im _)
  exact im_zero_div (im_zero_mul (im_zero_mul (im_zero_div (im_zero_pow (Complex.ofReal_im _) 2)
    (im_zero_pow (Complex.ofReal_im _) 2)) (Complex.ofReal_im _)) (im_zero_cosh harg))
    (im_zero_sub (im_zero_mul (Complex.ofReal_im _) (im_zero_sinh harg))
      (im_zero_mul (im_zero_mul (Complex.ofReal_im _) (Complex.ofReal_im _)) (im_zero_cosh harg)))

theorem a1_im_eq_zero (α M : ℝ) (H : ℝ → ℝ) (x : ℝ) : (a1 α 0 M H x).im = 0 := by
  rw [a1_apply, xiParam_zero_wo]
  have harg : ((((|α| : ℝ) : ℂ) * (H x : ℂ) / (Real.sqrt M : ℂ))).im = 0 :=
    im_zero_div (im_zero_mul (Complex.ofReal_im _) (Complex.ofReal_im _)) (Complex.ofReal_im _)
  exact im_zero_div (im_zero_mul (im_zero_div (im_zero_pow (Complex.ofReal_im _) 2)
    (im_zero_pow (Complex.ofReal_im _) 2)) (P1_im_eq_zero α M H x)) (im_zero_cosh harg)

theorem firstOrderF_im_eq_zero (α lam M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    (firstOrderF α lam 0 M H x y).im = 0 := by
  rw [firstOrderF_apply, etaParam_zero, xiParam_zero_wo]
  have harg : ((((|α| : ℝ) : ℂ) * (y : ℂ) / (Real.sqrt M : ℂ))).im = 0 :=
    im_zero_div (im_zero_mul (Complex.ofReal_im _) (Complex.ofReal_im _)) (Complex.ofReal_im _)
  have hc1 : (((Real.sqrt M : ℂ) / (2 * ((|α| : ℝ) : ℂ) ^ 3)) *
      (((α ^ 2 * (lam ^ 2 - 2) : ℝ) : ℂ) - (0 : ℂ) ^ 2)).im = 0 :=
    im_zero_mul (im_zero_div (Complex.ofReal_im _)
      (im_zero_mul im_zero_two (im_zero_pow (Complex.ofReal_im _) 3)))
      (im_zero_sub (Complex.ofReal_im _) (im_zero_pow Complex.zero_im 2))
  have hc2 : ((((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + (0 : ℂ) ^ 2)).im = 0 :=
    im_zero_add (Complex.ofReal_im _) (im_zero_pow Complex.zero_im 2)
  have hc3 : ((α ^ 2 : ℂ) / (2 * ((|α| : ℝ) : ℂ) ^ 4)).im = 0 :=
    im_zero_div (im_zero_pow (Complex.ofReal_im _) 2)
      (im_zero_mul im_zero_two (im_zero_pow (Complex.ofReal_im _) 4))
  exact im_zero_add
    (im_zero_mul (im_zero_mul (im_zero_mul hc1 (deriv2_im_eq_zero (a1_im_eq_zero α M H) x))
      (Complex.ofReal_im _)) (im_zero_sinh harg))
    (im_zero_mul hc2 (im_zero_mul (im_zero_mul hc3 (deriv2_im_eq_zero (P1_im_eq_zero α M H) x))
      (im_zero_pow (Complex.ofReal_im _) 2)))

theorem firstOrderG_im_eq_zero (α lam M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    (firstOrderG α lam 0 M H x).im = 0 := by
  have hfun : firstOrderF α lam 0 M H x =
      fun y ↦ ((firstOrderF α lam 0 M H x y).re : ℂ) :=
    funext fun y ↦ complex_eq_ofReal_re_of_im_zero (firstOrderF_im_eq_zero α lam M H x y)
  rw [firstOrderG_apply, hfun, intervalIntegral.integral_ofReal, Complex.ofReal_im]

theorem c1Coeff_im_eq_zero (α lam M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    (c1Coeff α lam 0 M H x).im = 0 := by
  rw [c1Coeff_apply, xiParam_zero_wo]
  have harg : ((((|α| : ℝ) : ℂ) * (H x : ℂ) / (Real.sqrt M : ℂ))).im = 0 :=
    im_zero_div (im_zero_mul (Complex.ofReal_im _) (Complex.ofReal_im _)) (Complex.ofReal_im _)
  exact im_zero_div
    (im_zero_sub (firstOrderG_im_eq_zero α lam M H x)
      (im_zero_mul (Complex.ofReal_im _) (firstOrderF_im_eq_zero α lam M H x (H x))))
    (im_zero_sub (im_zero_mul (Complex.ofReal_im _) (im_zero_cosh harg))
      (im_zero_mul (im_zero_div (Complex.ofReal_im _) (Complex.ofReal_im _))
        (im_zero_sinh harg)))

theorem c3Coeff_im_eq_zero (α lam M : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    (c3Coeff α lam 0 M H x).im = 0 := by
  rw [c3Coeff_apply, xiParam_zero_wo]
  have harg : ((((|α| : ℝ) : ℂ) * (H x : ℂ) / (Real.sqrt M : ℂ))).im = 0 :=
    im_zero_div (im_zero_mul (Complex.ofReal_im _) (Complex.ofReal_im _)) (Complex.ofReal_im _)
  exact im_zero_sub
    (im_zero_mul (im_zero_neg (c1Coeff_im_eq_zero α lam M H x)) (im_zero_cosh harg))
    (firstOrderF_im_eq_zero α lam M H x (H x))

theorem up1_im_eq_zero (α lam M : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    (up1 α lam 0 M H x y).im = 0 := by
  rw [up1_apply, xiParam_zero_wo]
  have harg : ((((|α| : ℝ) : ℂ) * (y : ℂ) / (Real.sqrt M : ℂ))).im = 0 :=
    im_zero_div (im_zero_mul (Complex.ofReal_im _) (Complex.ofReal_im _)) (Complex.ofReal_im _)
  exact im_zero_add
    (im_zero_add (im_zero_mul (c1Coeff_im_eq_zero α lam M H x) (im_zero_cosh harg))
      (c3Coeff_im_eq_zero α lam M H x))
    (firstOrderF_im_eq_zero α lam M H x y)

end Papers.arxiv_2510_08729

end
