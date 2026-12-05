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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Definitions, Geometry, Partial Derivatives, and Brinkman Dispersion Non-Degeneracy

Core definitions, wavy-wall geometry, partial-derivative calculus, complex Darcy–Brinkman
parameters, governing PDE/BC predicates, and non-vanishing of the complex Brinkman denominator
for Pramanik–Karmakar (arXiv:2510.08729v1).

## Main declarations

- `Papers.arxiv_2510_08729.wavyWall`, `Papers.arxiv_2510_08729.dimWavyWall`,
  `Papers.arxiv_2510_08729.paperLiteralDimWavyWall`: dimensionless and dimensional symmetric
  wavy channel half-width profiles.
- `Papers.arxiv_2510_08729.partialX`, `Papers.arxiv_2510_08729.partialY`,
  `Papers.arxiv_2510_08729.partialXX`, `Papers.arxiv_2510_08729.partialYY`,
  `Papers.arxiv_2510_08729.partialXY`, `Papers.arxiv_2510_08729.partialYX`: coordinate
  partial derivatives on `ℝ → ℝ → F` with Schwarz symmetry `partialXY_eq_partialYX`.
- `Papers.arxiv_2510_08729.etaParam`, `Papers.arxiv_2510_08729.xiParam`: dimensionless
  oscillatory parameter $\eta = \sqrt{i\,\mathrm{Wo}}$ and Brinkman parameter
  $\xi = \sqrt{\alpha^2 + i\,\mathrm{Wo}}$.
- `Papers.arxiv_2510_08729.sinh_ne_mul_cosh_of_re_ne_zero`,
  `Papers.arxiv_2510_08729.brinkmanDenom_ne_zero`: proof that $\sinh z \neq z\cosh z$ whenever
  $\Re(z) \neq 0$ and non-vanishing of the Brinkman flux denominator for all $\alpha \neq 0$,
  $M > 0$, $H > 0$.
- Governing PDE and boundary-condition predicates (`IsTimeDepDarcyBrinkmanDim`,
  `IsSteadyDarcyBrinkmanDim`, `IsPulsatileDarcyBrinkmanDim`, `IsSteadyDarcyBrinkman`,
  `IsPulsatileDarcyBrinkman`, `IsLeadingOrderPulsatile`, `IsFirstOrderPulsatile`).

## Source correspondence

- `manuscript.tex:118-232` (Section 2: Mathematical formulation and non-dimensionalization).
- `manuscript.tex:247-352` (Section 3: Lubrication approximation governing problems).

## Formalization Notes

- `manuscript.tex:119` omits the wavelength factor `/ L` inside $\sin(2\pi x^* / L)$ in
  $H^*(x^*) = b(1 + a\sin(2\pi x^*))$; both `paperLiteralDimWavyWall` and the corrected
  `dimWavyWall` are defined here and reconciled in `Formulation.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_08729

open Complex Filter Real Set
open scoped ContDiff Topology

/-! ### Wavy Channel Geometry -/

/-- Dimensionless upper wavy wall profile $H(x) = 1 + a \sin(2\pi x)$. -/
def wavyWall (a x : ℝ) : ℝ := 1 + a * Real.sin (2 * Real.pi * x)

theorem wavyWall_def (a : ℝ) : wavyWall a = fun x ↦ 1 + a * Real.sin (2 * Real.pi * x) := by rfl

@[simp]
theorem wavyWall_apply (a x : ℝ) : wavyWall a x = 1 + a * Real.sin (2 * Real.pi * x) := by rfl

/-- Repaired dimensional upper wavy wall profile $H^*(x^*) = b(1 + a \sin(2\pi x^* / L))$
having spatial wavelength $L$ and scaling to `b * wavyWall a (x^* / L)`. -/
def dimWavyWall (b L a xStar : ℝ) : ℝ := b * wavyWall a (xStar / L)

theorem dimWavyWall_def (b L a : ℝ) :
    dimWavyWall b L a = fun xStar ↦ b * wavyWall a (xStar / L) := by rfl

@[simp]
theorem dimWavyWall_apply (b L a xStar : ℝ) :
    dimWavyWall b L a xStar = b * wavyWall a (xStar / L) := by rfl

/-- Literal printed dimensional wall expression $b(1 + a \sin(2\pi x^*))$ from `manuscript.tex:119`
omitting the wavelength divisor $L$ in the sine argument. -/
def paperLiteralDimWavyWall (b a xStar : ℝ) : ℝ := b * (1 + a * Real.sin (2 * Real.pi * xStar))

theorem paperLiteralDimWavyWall_def (b a : ℝ) :
    paperLiteralDimWavyWall b a = fun xStar ↦ b * (1 + a * Real.sin (2 * Real.pi * xStar)) := by rfl

@[simp]
theorem paperLiteralDimWavyWall_apply (b a xStar : ℝ) :
    paperLiteralDimWavyWall b a xStar = b * (1 + a * Real.sin (2 * Real.pi * xStar)) := by rfl

/-- Strict positivity of `wavyWall a x` when `|a| < 1`. -/
theorem wavyWall_pos {a : ℝ} (ha : |a| < 1) (x : ℝ) : 0 < wavyWall a x := by
  have h1 : |a * Real.sin (2 * Real.pi * x)| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one _)
  linarith [(abs_lt.mp (h1.trans_lt ha)).1, wavyWall_apply a x]

/-- Smoothness ($C^\infty$) of `wavyWall a`. -/
theorem contDiff_wavyWall (a : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (wavyWall a) := by
  rw [wavyWall_def]
  exact contDiff_const.add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

/-- First derivative of `wavyWall a` at `x`: $H'(x) = 2\pi a \cos(2\pi x)$. -/
theorem hasDerivAt_wavyWall (a x : ℝ) :
    HasDerivAt (wavyWall a) (2 * Real.pi * a * Real.cos (2 * Real.pi * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t))
      (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
    (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hlin
  have hall := (hasDerivAt_const x (1 : ℝ)).fun_add (hsin.const_mul a)
  rw [wavyWall_def]
  convert hall using 1
  ring

/-- Second derivative of `wavyWall a` at `x`: $H''(x) = -4\pi^2 a \sin(2\pi x)$. -/
theorem hasDerivAt_deriv_wavyWall (a x : ℝ) :
    HasDerivAt (deriv (wavyWall a)) (-4 * Real.pi ^ 2 * a * Real.sin (2 * Real.pi * x)) x := by
  have hd : deriv (wavyWall a) = fun t ↦ 2 * Real.pi * a * Real.cos (2 * Real.pi * t) :=
    funext fun t ↦ (hasDerivAt_wavyWall a t).deriv
  rw [hd]
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * t))
      (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x :=
    (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x hlin
  convert hcos.const_mul (2 * Real.pi * a) using 1
  ring

theorem wavyWall_crest (a : ℝ) : wavyWall a (1 / 4) = 1 + a := by
  have hpi : (2 : ℝ) * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  rw [wavyWall_apply, hpi, Real.sin_pi_div_two]
  ring

theorem wavyWall_trough (a : ℝ) : wavyWall a (3 / 4) = 1 - a := by
  have h3 : (2 : ℝ) * Real.pi * (3 / 4) = Real.pi + Real.pi / 2 := by ring
  rw [wavyWall_apply, h3, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
  ring

/-- Open upper half-channel interior $\Omega_H = \{(x, y) \in \mathbb{R}^2 : 0 < y < H(x)\}$. -/
def channelInterior (H : ℝ → ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < H p.1}

theorem channelInterior_def (H : ℝ → ℝ) :
    channelInterior H = {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < H p.1} := by rfl

@[simp]
theorem mem_channelInterior {H : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ channelInterior H ↔ 0 < p.2 ∧ p.2 < H p.1 := by rfl

theorem isOpen_channelInterior {H : ℝ → ℝ} (hH : Continuous H) :
    IsOpen (channelInterior H) :=
  (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd (hH.comp continuous_fst))

/-! ### Partial Derivatives on `ℝ → ℝ → F` -/

section PartialDeriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First partial derivative $\partial_x f(x, y)$ of `f : ℝ → ℝ → F`. -/
def partialX (f : ℝ → ℝ → F) (x y : ℝ) : F := deriv (fun x' : ℝ ↦ f x' y) x

/-- First partial derivative $\partial_y f(x, y)$ of `f : ℝ → ℝ → F`. -/
def partialY (f : ℝ → ℝ → F) (x y : ℝ) : F := deriv (fun y' : ℝ ↦ f x y') y

/-- Second partial derivative $\partial_{xx} f(x, y) = \partial_x(\partial_x f)(x, y)$. -/
def partialXX (f : ℝ → ℝ → F) (x y : ℝ) : F := partialX (partialX f) x y

/-- Second partial derivative $\partial_{yy} f(x, y) = \partial_y(\partial_y f)(x, y)$. -/
def partialYY (f : ℝ → ℝ → F) (x y : ℝ) : F := partialY (partialY f) x y

/-- Mixed partial derivative $\partial_{xy} f(x, y) = \partial_x(\partial_y f)(x, y)$. -/
def partialXY (f : ℝ → ℝ → F) (x y : ℝ) : F := partialX (partialY f) x y

/-- Mixed partial derivative $\partial_{yx} f(x, y) = \partial_y(\partial_x f)(x, y)$. -/
def partialYX (f : ℝ → ℝ → F) (x y : ℝ) : F := partialY (partialX f) x y

theorem partialX_def (f : ℝ → ℝ → F) :
    partialX f = fun x y ↦ deriv (fun x' : ℝ ↦ f x' y) x := by rfl

theorem partialY_def (f : ℝ → ℝ → F) :
    partialY f = fun x y ↦ deriv (fun y' : ℝ ↦ f x y') y := by rfl

theorem partialXX_def (f : ℝ → ℝ → F) : partialXX f = partialX (partialX f) := by rfl

theorem partialYY_def (f : ℝ → ℝ → F) : partialYY f = partialY (partialY f) := by rfl

theorem partialXY_def (f : ℝ → ℝ → F) : partialXY f = partialX (partialY f) := by rfl

theorem partialYX_def (f : ℝ → ℝ → F) : partialYX f = partialY (partialX f) := by rfl

@[simp]
theorem partialX_apply (f : ℝ → ℝ → F) (x y : ℝ) :
    partialX f x y = deriv (fun x' : ℝ ↦ f x' y) x := by rfl

@[simp]
theorem partialY_apply (f : ℝ → ℝ → F) (x y : ℝ) :
    partialY f x y = deriv (fun y' : ℝ ↦ f x y') y := by rfl

@[simp]
theorem partialXX_apply (f : ℝ → ℝ → F) (x y : ℝ) :
    partialXX f x y = deriv (fun x' ↦ partialX f x' y) x := by rfl

@[simp]
theorem partialYY_apply (f : ℝ → ℝ → F) (x y : ℝ) :
    partialYY f x y = deriv (fun y' ↦ partialY f x y') y := by rfl

@[simp]
theorem partialXY_apply (f : ℝ → ℝ → F) (x y : ℝ) :
    partialXY f x y = deriv (fun x' ↦ partialY f x' y) x := by rfl

@[simp]
theorem partialYX_apply (f : ℝ → ℝ → F) (x y : ℝ) :
    partialYX f x y = deriv (fun y' ↦ partialX f x y') y := by rfl

theorem partialX_eq_of_hasDerivAt {f : ℝ → ℝ → F} {d : F} {x y : ℝ}
    (h : HasDerivAt (fun x' : ℝ ↦ f x' y) d x) : partialX f x y = d := h.deriv

theorem partialY_eq_of_hasDerivAt {f : ℝ → ℝ → F} {d : F} {x y : ℝ}
    (h : HasDerivAt (fun y' : ℝ ↦ f x y') d y) : partialY f x y = d := h.deriv

theorem partialX_const (c : F) (x y : ℝ) : partialX (fun _ _ ↦ c) x y = 0 := deriv_const x c

theorem partialY_const (c : F) (x y : ℝ) : partialY (fun _ _ ↦ c) x y = 0 := deriv_const y c

theorem partialX_add {f g : ℝ → ℝ → F} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hg : DifferentiableAt ℝ (fun x' ↦ g x' y) x) :
    partialX (fun x' y' ↦ f x' y' + g x' y') x y = partialX f x y + partialX g x y :=
  deriv_add hf hg

theorem partialY_add {f g : ℝ → ℝ → F} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun y' ↦ f x y') y)
    (hg : DifferentiableAt ℝ (fun y' ↦ g x y') y) :
    partialY (fun x' y' ↦ f x' y' + g x' y') x y = partialY f x y + partialY g x y :=
  deriv_add hf hg

theorem partialX_sub {f g : ℝ → ℝ → F} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hg : DifferentiableAt ℝ (fun x' ↦ g x' y) x) :
    partialX (fun x' y' ↦ f x' y' - g x' y') x y = partialX f x y - partialX g x y :=
  deriv_sub hf hg

theorem partialY_sub {f g : ℝ → ℝ → F} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun y' ↦ f x y') y)
    (hg : DifferentiableAt ℝ (fun y' ↦ g x y') y) :
    partialY (fun x' y' ↦ f x' y' - g x' y') x y = partialY f x y - partialY g x y :=
  deriv_sub hf hg

theorem partialX_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] (c : 𝕜) (f : ℝ → ℝ → F) (x y : ℝ) :
    partialX (fun x' y' ↦ c • f x' y') x y = c • partialX f x y := by
  rw [partialX_apply, partialX_apply]
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hd : DifferentiableAt ℝ (fun x' ↦ f x' y) x
    · exact deriv_const_smul c hd
    · have hnd : ¬DifferentiableAt ℝ (fun x' ↦ c • f x' y) x := fun h ↦ hd <| by
        have heq : (fun x' ↦ f x' y) = fun x' ↦ c⁻¹ • (c • f x' y) :=
          funext fun x' ↦ by simp [hc]
        rw [heq]
        exact h.const_smul c⁻¹
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, smul_zero]

theorem partialY_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] (c : 𝕜) (f : ℝ → ℝ → F) (x y : ℝ) :
    partialY (fun x' y' ↦ c • f x' y') x y = c • partialY f x y := by
  rw [partialY_apply, partialY_apply]
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hd : DifferentiableAt ℝ (fun y' ↦ f x y') y
    · exact deriv_const_smul c hd
    · have hnd : ¬DifferentiableAt ℝ (fun y' ↦ c • f x y') y := fun h ↦ hd <| by
        have heq : (fun y' ↦ f x y') = fun y' ↦ c⁻¹ • (c • f x y') :=
          funext fun y' ↦ by simp [hc]
        rw [heq]
        exact h.const_smul c⁻¹
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, smul_zero]

theorem partialX_re {f : ℝ → ℝ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun x' ↦ f x' y) x) :
    partialX (fun x' y' ↦ (f x' y').re) x y = (partialX f x y).re := by
  have hcomp : (fun x' ↦ (f x' y).re) = Complex.reCLM ∘ (fun x' ↦ f x' y) := rfl
  rw [partialX_apply, hcomp, (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv]
  rfl

theorem partialY_re {f : ℝ → ℝ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun y' ↦ f x y') y) :
    partialY (fun x' y' ↦ (f x' y').re) x y = (partialY f x y).re := by
  have hcomp : (fun y' ↦ (f x y').re) = Complex.reCLM ∘ (fun y' ↦ f x y') := rfl
  rw [partialY_apply, hcomp, (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hf.hasDerivAt).deriv]
  rfl

private lemma partialX_eq_fderiv_of_diff {f : ℝ → ℝ → F} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    partialX f x y = fderiv ℝ (Function.uncurry f) (x, y) ((1 : ℝ), (0 : ℝ)) := by
  have hpath : HasDerivAt (fun x' : ℝ ↦ (x', y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h := hf.hasFDerivAt.comp_hasDerivAt x hpath
  simpa [partialX_apply, Function.comp_def] using h.deriv

private lemma partialY_eq_fderiv_of_diff {f : ℝ → ℝ → F} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    partialY f x y = fderiv ℝ (Function.uncurry f) (x, y) ((0 : ℝ), (1 : ℝ)) := by
  have hpath : HasDerivAt (fun y' : ℝ ↦ (x, y')) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have h := hf.hasFDerivAt.comp_hasDerivAt y hpath
  simpa [partialY_apply, Function.comp_def] using h.deriv

/-- Schwarz symmetry $\partial_{xy} f(x, y) = \partial_{yx} f(x, y)$ for a $C^2$ function
`f : ℝ → ℝ → F` at `(x, y)`. -/
theorem partialXY_eq_partialYX {f : ℝ → ℝ → F} {x y : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y)) :
    partialXY f x y = partialYX f x y := by
  have hU : ∀ᶠ p in 𝓝 (x, y), ContDiffAt ℝ 2 (Function.uncurry f) p :=
    hf.eventually (by simp)
  have hdiff : ∀ᶠ p in 𝓝 (x, y), DifferentiableAt ℝ (Function.uncurry f) p :=
    hU.mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hY_ev : (fun p : ℝ × ℝ ↦ partialY f p.1 p.2) =ᶠ[𝓝 (x, y)]
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p ((0 : ℝ), (1 : ℝ)) :=
    hdiff.mono fun p hp ↦ partialY_eq_fderiv_of_diff hp
  have hX_ev : (fun p : ℝ × ℝ ↦ partialX f p.1 p.2) =ᶠ[𝓝 (x, y)]
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p ((1 : ℝ), (0 : ℝ)) :=
    hdiff.mono fun p hp ↦ partialX_eq_fderiv_of_diff hp
  have hf1 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (x, y) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hXY : partialXY f x y = fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y)
      ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
    have hslice : (fun x' ↦ partialY f x' y) =ᶠ[𝓝 x]
        fun x' ↦ fderiv ℝ (Function.uncurry f) (x', y) ((0 : ℝ), (1 : ℝ)) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hY_ev
    have hpath : HasDerivAt (fun x' : ℝ ↦ (x', y)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have hclm := hf1.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (x, y))
    have hd := hclm.comp_hasDerivAt x hpath
    rw [partialXY_apply, hslice.deriv_eq]
    simpa [Function.comp_def] using hd.deriv
  have hYX : partialYX f x y = fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y)
      ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
    have hslice : (fun y' ↦ partialX f x y') =ᶠ[𝓝 y]
        fun y' ↦ fderiv ℝ (Function.uncurry f) (x, y') ((1 : ℝ), (0 : ℝ)) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hX_ev
    have hpath : HasDerivAt (fun y' : ℝ ↦ (x, y')) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have hclm := hf1.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (x, y))
    have hd := hclm.comp_hasDerivAt y hpath
    rw [partialYX_apply, hslice.deriv_eq]
    simpa [Function.comp_def] using hd.deriv
  rw [hXY, hYX]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)

end PartialDeriv

/-! ### Complex Darcy–Brinkman Parameters and Dispersion Non-Degeneracy -/

/-- Pulsatile complex frequency parameter $\eta(\mathrm{Wo}) = \sqrt{i\,\mathrm{Wo}}$. -/
def etaParam (Wo : ℝ) : ℂ := Complex.sqrt (Complex.I * (Wo : ℂ))

theorem etaParam_def (Wo : ℝ) : etaParam Wo = Complex.sqrt (Complex.I * (Wo : ℂ)) := by rfl

/-- Complex Darcy–Brinkman wavenumber
$\xi(\alpha, \mathrm{Wo}) = \sqrt{\alpha^2 + i\,\mathrm{Wo}}$. -/
def xiParam (α Wo : ℝ) : ℂ := Complex.sqrt ((α ^ 2 : ℂ) + Complex.I * (Wo : ℂ))

theorem xiParam_def (α Wo : ℝ) :
    xiParam α Wo = Complex.sqrt ((α ^ 2 : ℂ) + Complex.I * (Wo : ℂ)) := by rfl

@[simp]
theorem etaParam_zero : etaParam 0 = 0 := by simp [etaParam_def]

theorem etaParam_sq (Wo : ℝ) : etaParam Wo ^ 2 = Complex.I * (Wo : ℂ) := by
  rw [etaParam_def, Complex.sqrt, sq]
  by_cases hWo : Wo = 0
  · simp [hWo]
  · have hne : Complex.I * (Wo : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hWo)
    rw [← Complex.cpow_add _ _ hne]
    norm_num

theorem xiParam_sq (α Wo : ℝ) : xiParam α Wo ^ 2 = (α ^ 2 : ℂ) + Complex.I * (Wo : ℂ) := by
  rw [xiParam_def, Complex.sqrt, sq]
  by_cases h : (α ^ 2 : ℂ) + Complex.I * (Wo : ℂ) = 0
  · simp [h]
  · rw [← Complex.cpow_add _ _ h]; norm_num

theorem xiParam_sq_eq_etaParam_sq_add (α Wo : ℝ) :
    xiParam α Wo ^ 2 = etaParam Wo ^ 2 + (α ^ 2 : ℂ) := by
  rw [xiParam_sq, etaParam_sq, add_comm]

theorem xiParam_zero_wo (α : ℝ) : xiParam α 0 = ((|α| : ℝ) : ℂ) := by
  rw [xiParam_def, Complex.ofReal_zero, mul_zero, add_zero]
  have hcast : (α : ℂ) ^ 2 = ((α ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.sqrt_eq_real_add_ite]
  have hnorm : ‖((α ^ 2 : ℝ) : ℂ)‖ = α ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg α)]
  rw [hnorm, Complex.ofReal_re, Complex.ofReal_im]
  have h2 : (α ^ 2 + α ^ 2) / 2 = α ^ 2 := by ring
  have h0 : (α ^ 2 - α ^ 2) / 2 = 0 := by ring
  rw [h2, h0, Real.sqrt_sq_eq_abs, Real.sqrt_zero]
  simp

theorem xiParam_zero_wo_of_nonneg {α : ℝ} (hα : 0 ≤ α) : xiParam α 0 = (α : ℂ) := by
  rw [xiParam_zero_wo, abs_of_nonneg hα]

/-- Real part of `xiParam α Wo` is strictly positive whenever `α ≠ 0`. -/
theorem re_xiParam_pos {α : ℝ} (hα : α ≠ 0) (Wo : ℝ) : 0 < (xiParam α Wo).re := by
  set z : ℂ := ((α ^ 2 : ℝ) : ℂ) + Complex.I * (Wo : ℂ)
  have hre : z.re = α ^ 2 := by
    dsimp only [z]
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hz_pos : 0 < z.re := hre ▸ sq_pos_of_ne_zero hα
  have hle : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hre_part : (Complex.sqrt z).re = √((‖z‖ + z.re) / 2) := by
    rw [Complex.sqrt_eq_real_add_ite, Complex.add_re, Complex.ofReal_re]
    have him0 : ((if 0 ≤ z.im then (1 : ℂ) else -1) *
        (√((‖z‖ - z.re) / 2) : ℂ) * Complex.I).re = 0 := by
      split_ifs <;> simp
    rw [him0, add_zero]
  rw [xiParam_def]
  have hcast : (α : ℂ) ^ 2 = ((α ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast]
  change 0 < (Complex.sqrt z).re
  rw [hre_part]
  exact Real.sqrt_pos.mpr (by linarith)

theorem xiParam_ne_zero {α : ℝ} (hα : α ≠ 0) (Wo : ℝ) : xiParam α Wo ≠ 0 := by
  intro h
  have hr := re_xiParam_pos hα Wo
  rw [h] at hr
  simp at hr

private lemma sinh_gt_self_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  have hdiff : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sinh s - s) (Real.cosh t - 1) t := fun t ↦
    (Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)
  have hcont : Continuous (fun s : ℝ ↦ Real.sinh s - s) := Real.continuous_sinh.sub continuous_id
  have hlt := strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont.continuousOn (fun t ht ↦ by
    rw [interior_Icc] at ht
    rw [(hdiff t).deriv]
    exact sub_pos.mpr (Real.one_lt_cosh.mpr ht.1.ne'))
  have := hlt (by simp [hx.le]) (by simp [hx.le]) hx
  simpa using this

private lemma mul_cosh_sub_sinh_ne_zero {x : ℝ} (hx : x ≠ 0) :
    x * Real.cosh x - Real.sinh x ≠ 0 := by
  let g : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
  have hg_cont : Continuous g := (continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (s * Real.sinh s) s := fun s ↦ by
    have hd := ((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_cosh s)).fun_sub
      (Real.hasDerivAt_sinh s)
    convert hd using 1
    ring
  have hg0 : g 0 = 0 := by simp [g]
  rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · have hmono := strictMonoOn_of_deriv_pos (convex_Icc x 0) hg_cont.continuousOn fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [(hg_deriv s).deriv]
      exact mul_pos_of_neg_of_neg hs.2 (Real.sinh_neg_iff.mpr hs.2)
    have hlt := hmono (by simp [hxlt.le]) (by simp [hxlt.le]) hxlt
    rw [hg0] at hlt
    exact hlt.ne
  · have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 x) hg_cont.continuousOn fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [(hg_deriv s).deriv]
      exact mul_pos hs.1 (Real.sinh_pos_iff.mpr hs.1)
    have hlt := hmono (by simp [hxgt.le]) (by simp [hxgt.le]) hxgt
    rw [hg0] at hlt
    exact hlt.ne'

private lemma abs_sinh_gt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |x| < |Real.sinh x| := by
  rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
  · have h := sinh_gt_self_of_pos (neg_pos.mpr hxlt)
    rw [abs_of_neg hxlt, abs_of_neg (Real.sinh_neg_iff.mpr hxlt)]
    simpa [Real.sinh_neg] using h
  · exact (hx rfl).elim
  · have h := sinh_gt_self_of_pos hxgt
    rw [abs_of_pos hxgt, abs_of_pos (Real.sinh_pos_iff.mpr hxgt)]
    exact h

private lemma abs_sin_le_abs_real (t : ℝ) : |Real.sin t| ≤ |t| := by
  have hbound : ∀ s : ℝ, 0 ≤ s → |Real.sin s| ≤ s := fun s hs ↦ by
    let f1 : ℝ → ℝ := fun u ↦ u - Real.sin u
    have hf1_cont : Continuous f1 := continuous_id.sub Real.continuous_sin
    have hf1_deriv : ∀ u : ℝ, HasDerivAt f1 (1 - Real.cos u) u := fun u ↦
      (hasDerivAt_id' u).fun_sub (Real.hasDerivAt_sin u)
    have hmono1 : MonotoneOn f1 (Icc 0 s) := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      hf1_cont.continuousOn (fun u _ ↦ (hf1_deriv u).differentiableAt.differentiableWithinAt)
      (fun u _ ↦ by
        rw [(hf1_deriv u).deriv]
        linarith [Real.cos_le_one u])
    have h_upper : 0 ≤ s - Real.sin s := by
      have hle := hmono1 (by simp [hs]) (by simp [hs]) hs
      simpa [f1] using hle
    let f2 : ℝ → ℝ := fun u ↦ u + Real.sin u
    have hf2_cont : Continuous f2 := continuous_id.add Real.continuous_sin
    have hf2_deriv : ∀ u : ℝ, HasDerivAt f2 (1 + Real.cos u) u := fun u ↦
      (hasDerivAt_id' u).fun_add (Real.hasDerivAt_sin u)
    have hmono2 : MonotoneOn f2 (Icc 0 s) := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      hf2_cont.continuousOn (fun u _ ↦ (hf2_deriv u).differentiableAt.differentiableWithinAt)
      (fun u _ ↦ by
        rw [(hf2_deriv u).deriv]
        linarith [Real.neg_one_le_cos u])
    have h_lower : 0 ≤ s + Real.sin s := by
      have hle := hmono2 (by simp [hs]) (by simp [hs]) hs
      simpa [f2] using hle
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact hbound t ht
  · rw [abs_of_nonpos ht]
    simpa [Real.sin_neg] using hbound (-t) (neg_nonneg.mpr ht)

/-- For any complex number $z$ with $\Re(z) \neq 0$, $\cosh z \neq 0$. -/
theorem cosh_ne_zero_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) : Complex.cosh z ≠ 0 := by
  intro h
  have hdecomp : Complex.cosh z =
      ((Real.cosh z.re * Real.cos z.im : ℝ) : ℂ) +
        ((Real.sinh z.re * Real.sin z.im : ℝ) : ℂ) * Complex.I := by
    have hz' : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    conv_lhs => rw [hz', Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hdecomp] at h
  have hre : Real.cosh z.re * Real.cos z.im = 0 := by
    have := congrArg Complex.re h
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at this
    linarith
  have him : Real.sinh z.re * Real.sin z.im = 0 := by
    have := congrArg Complex.im h
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_im] at this
    linarith
  have hcos0 : Real.cos z.im = 0 :=
    (mul_eq_zero.mp hre).resolve_left (Real.cosh_pos z.re).ne'
  have hsin_sq : Real.sin z.im ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq z.im]
  have hsin0 : Real.sin z.im ≠ 0 := fun hs ↦ by rw [hs] at hsin_sq; norm_num at hsin_sq
  have hsinh0 : Real.sinh z.re = 0 := (mul_eq_zero.mp him).resolve_right hsin0
  exact hz (Real.sinh_eq_zero.mp hsinh0)

/-- For every $z \in \mathbb{C}$ with $\Re(z) \neq 0$, $\sinh z \neq z \cosh z$
(i.e. all nonzero roots of $\tanh z = z$ are purely imaginary). -/
theorem sinh_ne_mul_cosh_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) :
    Complex.sinh z ≠ z * Complex.cosh z := by
  intro heq
  set x : ℝ := z.re
  set y : ℝ := z.im
  set zbar : ℂ := ⟨x, -y⟩
  have hmul : Complex.sinh z * Complex.cosh zbar = z * (Complex.cosh z * Complex.cosh zbar) := by
    calc Complex.sinh z * Complex.cosh zbar
        = (z * Complex.cosh z) * Complex.cosh zbar := by rw [heq]
      _ = z * (Complex.cosh z * Complex.cosh zbar) := mul_assoc _ _ _
  have hzz : z + zbar = ((2 * x : ℝ) : ℂ) := by apply Complex.ext <;> simp [x, y, zbar, two_mul]
  have hzm : z - zbar = ((2 * y : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [x, y, zbar, two_mul]
  have hL : 2 * (Complex.sinh z * Complex.cosh zbar) =
      Complex.sinh ((2 * x : ℝ) : ℂ) + Complex.I * Complex.sin ((2 * y : ℝ) : ℂ) := by
    have hsum : Complex.sinh (z + zbar) + Complex.sinh (z - zbar) =
        2 * (Complex.sinh z * Complex.cosh zbar) := by
      rw [Complex.sinh_add, Complex.sinh_sub]; ring
    rw [← hsum, hzz, hzm, Complex.sinh_mul_I]
    ring
  have hR : 2 * (Complex.cosh z * Complex.cosh zbar) =
      Complex.cosh ((2 * x : ℝ) : ℂ) + Complex.cos ((2 * y : ℝ) : ℂ) := by
    have hsum : Complex.cosh (z + zbar) + Complex.cosh (z - zbar) =
        2 * (Complex.cosh z * Complex.cosh zbar) := by
      rw [Complex.cosh_add, Complex.cosh_sub]; ring
    rw [← hsum, hzz, hzm, Complex.cosh_mul_I]
  have h2mul : 2 * (Complex.sinh z * Complex.cosh zbar) =
      z * (2 * (Complex.cosh z * Complex.cosh zbar)) := by rw [hmul]; ring
  rw [hL, hR] at h2mul
  have hre_eq := congrArg Complex.re h2mul
  have him_eq := congrArg Complex.im h2mul
  have hre_L : (Complex.sinh ((2 * x : ℝ) : ℂ) + Complex.I * Complex.sin ((2 * y : ℝ) : ℂ)).re =
      Real.sinh (2 * x) := by
    rw [← Complex.ofReal_sinh, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him_L : (Complex.sinh ((2 * x : ℝ) : ℂ) + Complex.I * Complex.sin ((2 * y : ℝ) : ℂ)).im =
      Real.sin (2 * y) := by
    rw [← Complex.ofReal_sinh, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hR_re : (Complex.cosh ((2 * x : ℝ) : ℂ) + Complex.cos ((2 * y : ℝ) : ℂ)).re =
      Real.cosh (2 * x) + Real.cos (2 * y) := by
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_cos, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_re]
  have hR_im : (Complex.cosh ((2 * x : ℝ) : ℂ) + Complex.cos ((2 * y : ℝ) : ℂ)).im = 0 := by
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_cos, Complex.add_im, Complex.ofReal_im,
      Complex.ofReal_im, add_zero]
  have hre_R : (z * (Complex.cosh ((2 * x : ℝ) : ℂ) + Complex.cos ((2 * y : ℝ) : ℂ))).re =
      x * (Real.cosh (2 * x) + Real.cos (2 * y)) := by
    rw [Complex.mul_re, hR_re, hR_im]; simp [x]
  have him_R : (z * (Complex.cosh ((2 * x : ℝ) : ℂ) + Complex.cos ((2 * y : ℝ) : ℂ))).im =
      y * (Real.cosh (2 * x) + Real.cos (2 * y)) := by
    rw [Complex.mul_im, hR_re, hR_im]; simp [y]
  rw [hre_L, hre_R] at hre_eq
  rw [him_L, him_R] at him_eq
  have hcross : y * Real.sinh (2 * x) = x * Real.sin (2 * y) := by
    calc y * Real.sinh (2 * x)
        = y * (x * (Real.cosh (2 * x) + Real.cos (2 * y))) := by rw [hre_eq]
      _ = x * (y * (Real.cosh (2 * x) + Real.cos (2 * y))) := by ring
      _ = x * Real.sin (2 * y) := by rw [him_eq]
  by_cases hy : y = 0
  · simp only [hy, mul_zero, Real.cos_zero] at hre_eq
    have h2sinh : Real.sinh (2 * x) = 2 * Real.sinh x * Real.cosh x := Real.sinh_two_mul x
    have h2cosh : Real.cosh (2 * x) + 1 = 2 * Real.cosh x ^ 2 := by
      linarith [Real.cosh_two_mul x, Real.cosh_sq_sub_sinh_sq x]
    rw [h2sinh, h2cosh] at hre_eq
    have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
    have hlin : x * Real.cosh x - Real.sinh x = 0 := by nlinarith
    exact mul_cosh_sub_sinh_ne_zero hz hlin
  · have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hz
    have hsin_le : |Real.sin (2 * y)| ≤ |2 * y| := abs_sin_le_abs_real (2 * y)
    have hsinh_gt : |2 * x| < |Real.sinh (2 * x)| := abs_sinh_gt_abs_of_ne_zero h2x
    have hmul_abs : |y| * |Real.sinh (2 * x)| = |x| * |Real.sin (2 * y)| := by
      rw [← abs_mul, ← abs_mul, hcross]
    have h_gt : |2 * x| * |y| < |y| * |Real.sinh (2 * x)| := by
      rw [mul_comm |y|]
      exact mul_lt_mul_of_pos_right hsinh_gt (abs_pos.mpr hy)
    have h_le : |x| * |Real.sin (2 * y)| ≤ |x| * |2 * y| :=
      mul_le_mul_of_nonneg_left hsin_le (abs_nonneg x)
    have h_eq : |2 * x| * |y| = |x| * |2 * y| := by rw [abs_mul, abs_mul]; ring
    linarith [hmul_abs]

/-- Non-vanishing of the complex Brinkman flux denominator
$\sqrt{M}\sinh(\xi H/\sqrt{M}) - \xi H \cosh(\xi H/\sqrt{M}) \neq 0$ for $\alpha \neq 0$,
$M > 0$, $H > 0$. -/
theorem brinkmanDenom_ne_zero {α Wo M H : ℝ} (hα : α ≠ 0) (hM : 0 < M) (hH : 0 < H) :
    (Real.sqrt M : ℂ) * Complex.sinh (xiParam α Wo * (H : ℂ) / (Real.sqrt M : ℂ)) -
      xiParam α Wo * (H : ℂ) *
        Complex.cosh (xiParam α Wo * (H : ℂ) / (Real.sqrt M : ℂ)) ≠ 0 := by
  set sqM : ℂ := (Real.sqrt M : ℂ)
  have hsqM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hsqM_ne : sqM ≠ 0 := Complex.ofReal_ne_zero.mpr hsqM_pos.ne'
  set z : ℂ := xiParam α Wo * (H : ℂ) / sqM
  have hz_re : z.re = (xiParam α Wo).re * (H / Real.sqrt M) := by
    simp only [z, sqM, mul_div_assoc, ← Complex.ofReal_div, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hz_pos : 0 < z.re := hz_re ▸ mul_pos (re_xiParam_pos hα Wo) (div_pos hH hsqM_pos)
  intro h0
  have hsinh : Complex.sinh z = z * Complex.cosh z := by
    apply mul_left_cancel₀ hsqM_ne
    calc sqM * Complex.sinh z
        = xiParam α Wo * (H : ℂ) * Complex.cosh z := sub_eq_zero.mp h0
      _ = sqM * (z * Complex.cosh z) := by
        dsimp only [z]
        field_simp [hsqM_ne]
  exact sinh_ne_mul_cosh_of_re_ne_zero hz_pos.ne' hsinh

/-- Non-vanishing of the denominator $\cosh(\xi H/\sqrt{M}) \neq 0$ for $\alpha \neq 0$,
$M > 0$, $H > 0$. -/
theorem cosh_xi_ne_zero {α Wo M H : ℝ} (hα : α ≠ 0) (hM : 0 < M) (hH : 0 < H) :
    Complex.cosh (xiParam α Wo * (H : ℂ) / (Real.sqrt M : ℂ)) ≠ 0 := by
  have hsqM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hz_re : (xiParam α Wo * (H : ℂ) / (Real.sqrt M : ℂ)).re =
      (xiParam α Wo).re * (H / Real.sqrt M) := by
    simp only [mul_div_assoc, ← Complex.ofReal_div, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  exact cosh_ne_zero_of_re_ne_zero
    (hz_re ▸ mul_pos (re_xiParam_pos hα Wo) (div_pos hH hsqM_pos)).ne'

/-! ### Governing PDE and Boundary-Condition Predicates -/

/-- Dimensional time-dependent 2D Darcy–Brinkman momentum and continuity equations on
$0 < y^* < H^*(x^*)$ (`manuscript.tex:149-155`). -/
def IsTimeDepDarcyBrinkmanDim (ρf μ μeff Kx Ky : ℝ) (Hstar : ℝ → ℝ)
    (uStar vStar PStar : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t x y : ℝ, (x, y) ∈ channelInterior Hstar →
    ρf * deriv (fun s ↦ uStar s x y) t =
      -(partialX (PStar t) x y) + μeff * (partialXX (uStar t) x y + partialYY (uStar t) x y) -
        (μ / Kx) * uStar t x y ∧
    ρf * deriv (fun s ↦ vStar s x y) t =
      -(partialY (PStar t) x y) + μeff * (partialXX (vStar t) x y + partialYY (vStar t) x y) -
        (μ / Ky) * vStar t x y ∧
    partialX (uStar t) x y + partialY (vStar t) x y = 0

@[simp]
theorem isTimeDepDarcyBrinkmanDim_iff {ρf μ μeff Kx Ky : ℝ} {Hstar : ℝ → ℝ}
    {uStar vStar PStar : ℝ → ℝ → ℝ → ℝ} :
    IsTimeDepDarcyBrinkmanDim ρf μ μeff Kx Ky Hstar uStar vStar PStar ↔
      ∀ t x y : ℝ, (x, y) ∈ channelInterior Hstar →
        ρf * deriv (fun s ↦ uStar s x y) t =
          -(partialX (PStar t) x y) +
            μeff * (partialXX (uStar t) x y + partialYY (uStar t) x y) -
            (μ / Kx) * uStar t x y ∧
        ρf * deriv (fun s ↦ vStar s x y) t =
          -(partialY (PStar t) x y) +
            μeff * (partialXX (vStar t) x y + partialYY (vStar t) x y) -
            (μ / Ky) * vStar t x y ∧
        partialX (uStar t) x y + partialY (vStar t) x y = 0 := by rfl

/-- Dimensional steady 2D Darcy–Brinkman equations (`manuscript.tex:185-187`). -/
def IsSteadyDarcyBrinkmanDim (μ μeff Kx Ky : ℝ) (Hstar : ℝ → ℝ)
    (usStar vsStar PsStar : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, (x, y) ∈ channelInterior Hstar →
    -(partialX PsStar x y) + μeff * (partialXX usStar x y + partialYY usStar x y) -
      (μ / Kx) * usStar x y = 0 ∧
    -(partialY PsStar x y) + μeff * (partialXX vsStar x y + partialYY vsStar x y) -
      (μ / Ky) * vsStar x y = 0 ∧
    partialX usStar x y + partialY vsStar x y = 0

@[simp]
theorem isSteadyDarcyBrinkmanDim_iff {μ μeff Kx Ky : ℝ} {Hstar : ℝ → ℝ}
    {usStar vsStar PsStar : ℝ → ℝ → ℝ} :
    IsSteadyDarcyBrinkmanDim μ μeff Kx Ky Hstar usStar vsStar PsStar ↔
      ∀ x y : ℝ, (x, y) ∈ channelInterior Hstar →
        -(partialX PsStar x y) + μeff * (partialXX usStar x y + partialYY usStar x y) -
          (μ / Kx) * usStar x y = 0 ∧
        -(partialY PsStar x y) + μeff * (partialXX vsStar x y + partialYY vsStar x y) -
          (μ / Ky) * vsStar x y = 0 ∧
        partialX usStar x y + partialY vsStar x y = 0 := by rfl

/-- Dimensional pulsatile harmonic 2D Darcy–Brinkman equations (`manuscript.tex:191-193`). -/
def IsPulsatileDarcyBrinkmanDim (ρf μ μeff Kx Ky Ωp : ℝ) (Hstar : ℝ → ℝ)
    (upStar vpStar PpStar : ℝ → ℝ → ℂ) : Prop :=
  ∀ x y : ℝ, (x, y) ∈ channelInterior Hstar →
    -(partialX PpStar x y) + (μeff : ℂ) * (partialXX upStar x y + partialYY upStar x y) -
      ((μ / Kx : ℝ) : ℂ) * upStar x y = Complex.I * ((ρf * Ωp : ℝ) : ℂ) * upStar x y ∧
    -(partialY PpStar x y) + (μeff : ℂ) * (partialXX vpStar x y + partialYY vpStar x y) -
      ((μ / Ky : ℝ) : ℂ) * vpStar x y = Complex.I * ((ρf * Ωp : ℝ) : ℂ) * vpStar x y ∧
    partialX upStar x y + partialY vpStar x y = 0

@[simp]
theorem isPulsatileDarcyBrinkmanDim_iff {ρf μ μeff Kx Ky Ωp : ℝ} {Hstar : ℝ → ℝ}
    {upStar vpStar PpStar : ℝ → ℝ → ℂ} :
    IsPulsatileDarcyBrinkmanDim ρf μ μeff Kx Ky Ωp Hstar upStar vpStar PpStar ↔
      ∀ x y : ℝ, (x, y) ∈ channelInterior Hstar →
        -(partialX PpStar x y) + (μeff : ℂ) * (partialXX upStar x y + partialYY upStar x y) -
          ((μ / Kx : ℝ) : ℂ) * upStar x y = Complex.I * ((ρf * Ωp : ℝ) : ℂ) * upStar x y ∧
        -(partialY PpStar x y) + (μeff : ℂ) * (partialXX vpStar x y + partialYY vpStar x y) -
          ((μ / Ky : ℝ) : ℂ) * vpStar x y = Complex.I * ((ρf * Ωp : ℝ) : ℂ) * vpStar x y ∧
        partialX upStar x y + partialY vpStar x y = 0 := by rfl

/-- Dimensionless steady 2D Darcy–Brinkman equations (`manuscript.tex:206-208`). -/
def IsSteadyDarcyBrinkman (M α lam δ : ℝ) (H : ℝ → ℝ) (us vs Ps : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, (x, y) ∈ channelInterior H →
    M * (δ ^ 2 * partialXX us x y + partialYY us x y) - α ^ 2 * us x y =
      α ^ 2 * partialX Ps x y ∧
    M * (δ ^ 4 * partialXX vs x y + δ ^ 2 * partialYY vs x y) -
      α ^ 2 * lam ^ 2 * δ ^ 2 * vs x y = α ^ 2 * partialY Ps x y ∧
    partialX us x y + partialY vs x y = 0

@[simp]
theorem isSteadyDarcyBrinkman_iff {M α lam δ : ℝ} {H : ℝ → ℝ} {us vs Ps : ℝ → ℝ → ℝ} :
    IsSteadyDarcyBrinkman M α lam δ H us vs Ps ↔
      ∀ x y : ℝ, (x, y) ∈ channelInterior H →
        M * (δ ^ 2 * partialXX us x y + partialYY us x y) - α ^ 2 * us x y =
          α ^ 2 * partialX Ps x y ∧
        M * (δ ^ 4 * partialXX vs x y + δ ^ 2 * partialYY vs x y) -
          α ^ 2 * lam ^ 2 * δ ^ 2 * vs x y = α ^ 2 * partialY Ps x y ∧
        partialX us x y + partialY vs x y = 0 := by rfl

/-- Dimensionless pulsatile 2D Darcy–Brinkman equations (`manuscript.tex:212-214`). -/
def IsPulsatileDarcyBrinkman (M α lam δ Wo : ℝ) (H : ℝ → ℝ) (up vp Pp : ℝ → ℝ → ℂ) : Prop :=
  ∀ x y : ℝ, (x, y) ∈ channelInterior H →
    (M : ℂ) * (((δ ^ 2 : ℝ) : ℂ) * partialXX up x y + partialYY up x y) -
      xiParam α Wo ^ 2 * up x y = ((α ^ 2 : ℝ) : ℂ) * partialX Pp x y ∧
    (M : ℂ) * (((δ ^ 4 : ℝ) : ℂ) * partialXX vp x y + ((δ ^ 2 : ℝ) : ℂ) * partialYY vp x y) -
      (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * ((δ ^ 2 : ℝ) : ℂ) * vp x y =
      ((α ^ 2 : ℝ) : ℂ) * partialY Pp x y ∧
    partialX up x y + partialY vp x y = 0

@[simp]
theorem isPulsatileDarcyBrinkman_iff {M α lam δ Wo : ℝ} {H : ℝ → ℝ}
    {up vp Pp : ℝ → ℝ → ℂ} :
    IsPulsatileDarcyBrinkman M α lam δ Wo H up vp Pp ↔
      ∀ x y : ℝ, (x, y) ∈ channelInterior H →
        (M : ℂ) * (((δ ^ 2 : ℝ) : ℂ) * partialXX up x y + partialYY up x y) -
          xiParam α Wo ^ 2 * up x y = ((α ^ 2 : ℝ) : ℂ) * partialX Pp x y ∧
        (M : ℂ) * (((δ ^ 4 : ℝ) : ℂ) * partialXX vp x y +
            ((δ ^ 2 : ℝ) : ℂ) * partialYY vp x y) -
          (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * ((δ ^ 2 : ℝ) : ℂ) * vp x y =
          ((α ^ 2 : ℝ) : ℂ) * partialY Pp x y ∧
        partialX up x y + partialY vp x y = 0 := by rfl

/-- Dimensionless wall no-slip and centerline symmetry boundary conditions
(`manuscript.tex:220-223`) and unit volumetric flux condition (`manuscript.tex:228`). -/
def HasChannelBCAndUnitFlux (H : ℝ → ℝ) (u v : ℝ → ℝ → ℂ) : Prop :=
  (∀ x : ℝ, u x (H x) = 0 ∧ v x (H x) = 0) ∧
  (∀ x : ℝ, partialY u x 0 = 0 ∧ v x 0 = 0) ∧
  (∀ x : ℝ, ∫ y in (0 : ℝ)..(H x), u x y = 1)

@[simp]
theorem hasChannelBCAndUnitFlux_iff {H : ℝ → ℝ} {u v : ℝ → ℝ → ℂ} :
    HasChannelBCAndUnitFlux H u v ↔
      (∀ x : ℝ, u x (H x) = 0 ∧ v x (H x) = 0) ∧
      (∀ x : ℝ, partialY u x 0 = 0 ∧ v x 0 = 0) ∧
      (∀ x : ℝ, ∫ y in (0 : ℝ)..(H x), u x y = 1) := by rfl

/-- Leading-order ($O(1)$) dimensionless pulsatile Darcy–Brinkman BVP (`manuscript.tex:250-266`). -/
def IsLeadingOrderPulsatile (M α Wo : ℝ) (H : ℝ → ℝ) (up0 vp0 Pp0 : ℝ → ℝ → ℂ) : Prop :=
  (∀ x y : ℝ, (x, y) ∈ channelInterior H →
    xiParam α Wo ^ 2 * up0 x y - (M : ℂ) * partialYY up0 x y =
      -(((α ^ 2 : ℝ) : ℂ) * partialX Pp0 x y) ∧
    partialY Pp0 x y = 0 ∧
    partialX up0 x y + partialY vp0 x y = 0) ∧
  HasChannelBCAndUnitFlux H up0 vp0

@[simp]
theorem isLeadingOrderPulsatile_iff {M α Wo : ℝ} {H : ℝ → ℝ} {up0 vp0 Pp0 : ℝ → ℝ → ℂ} :
    IsLeadingOrderPulsatile M α Wo H up0 vp0 Pp0 ↔
      (∀ x y : ℝ, (x, y) ∈ channelInterior H →
        xiParam α Wo ^ 2 * up0 x y - (M : ℂ) * partialYY up0 x y =
          -(((α ^ 2 : ℝ) : ℂ) * partialX Pp0 x y) ∧
        partialY Pp0 x y = 0 ∧
        partialX up0 x y + partialY vp0 x y = 0) ∧
      HasChannelBCAndUnitFlux H up0 vp0 := by rfl

/-- First-order ($O(\delta^2)$) dimensionless pulsatile Darcy–Brinkman BVP
(`manuscript.tex:290-305`). -/
def IsFirstOrderPulsatile (M α lam Wo : ℝ) (H : ℝ → ℝ)
    (up0 vp0 up1 vp1 Pp1 : ℝ → ℝ → ℂ) : Prop :=
  (∀ x y : ℝ, (x, y) ∈ channelInterior H →
    (M : ℂ) * (partialXX up0 x y + partialYY up1 x y) - xiParam α Wo ^ 2 * up1 x y =
      ((α ^ 2 : ℝ) : ℂ) * partialX Pp1 x y ∧
    (M : ℂ) * partialYY vp0 x y - (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * vp0 x y =
      ((α ^ 2 : ℝ) : ℂ) * partialY Pp1 x y ∧
    partialX up1 x y + partialY vp1 x y = 0) ∧
  (∀ x : ℝ, up1 x (H x) = 0 ∧ vp1 x (H x) = 0) ∧
  (∀ x : ℝ, partialY up1 x 0 = 0 ∧ vp1 x 0 = 0) ∧
  (∀ x : ℝ, ∫ y in (0 : ℝ)..(H x), up1 x y = 0)

@[simp]
theorem isFirstOrderPulsatile_iff {M α lam Wo : ℝ} {H : ℝ → ℝ}
    {up0 vp0 up1 vp1 Pp1 : ℝ → ℝ → ℂ} :
    IsFirstOrderPulsatile M α lam Wo H up0 vp0 up1 vp1 Pp1 ↔
      (∀ x y : ℝ, (x, y) ∈ channelInterior H →
        (M : ℂ) * (partialXX up0 x y + partialYY up1 x y) - xiParam α Wo ^ 2 * up1 x y =
          ((α ^ 2 : ℝ) : ℂ) * partialX Pp1 x y ∧
        (M : ℂ) * partialYY vp0 x y -
            (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * vp0 x y =
          ((α ^ 2 : ℝ) : ℂ) * partialY Pp1 x y ∧
        partialX up1 x y + partialY vp1 x y = 0) ∧
      (∀ x : ℝ, up1 x (H x) = 0 ∧ vp1 x (H x) = 0) ∧
      (∀ x : ℝ, partialY up1 x 0 = 0 ∧ vp1 x 0 = 0) ∧
      (∀ x : ℝ, ∫ y in (0 : ℝ)..(H x), up1 x y = 0) := by rfl

end Papers.arxiv_2510_08729

end

