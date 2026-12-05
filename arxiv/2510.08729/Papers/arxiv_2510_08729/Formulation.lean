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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2 Formulation: Harmonic Decomposition, Non-Dimensionalization, and Wall Erratum

Formalization of Section 2 and the opening of Section 3 (`manuscript.tex:118-246`) for
Pramanik–Karmakar (`arXiv:2510.08729v1`), proving:

1. **Case-1 wall geometry erratum** (`manuscript.tex:119`): `dimWavyWall b L a (L * x) =
   b * wavyWall a x` and $L$-periodicity of `dimWavyWall`, together with an explicit
   counterexample showing that `paperLiteralDimWavyWall` (omitting `/ L`) disagrees with
   `dimWavyWall` and fails $L$-periodicity.
2. **Harmonic decomposition** (`manuscript.tex:173-194`): `harmonicField` forward theorem
   (`isTimeDepDarcyBrinkmanDim_of_steady_and_pulsatile`) and time-harmonic extraction converse
   (`isPulsatileDarcyBrinkmanDim_of_timeDep`).
3. **Flow-rate phasor disambiguation** (`manuscript.tex:167, 173`): `dim_flux_phasor_and_real`
   reconciling the complex phasor flow-rate formula and the physical real velocity integral.
4. **Non-dimensionalization equivalences** (`manuscript.tex:197-229`): full `iff` theorems
   (`isSteadyDarcyBrinkmanDim_iff_dimensionless`, `isPulsatileDarcyBrinkmanDim_iff_dimensionless`,
   and `hasChannelBCAndUnitFlux_iff_dim`) between dimensional and dimensionless problems.
5. **Steady specialization & perturbation separation** (`manuscript.tex:231, 236-245`):
   equivalence at $\mathrm{Wo} = 0$ ($\eta = 0$) and $O(\delta^4)$ coefficient separation into
   `IsLeadingOrderPulsatile` and `IsFirstOrderPulsatile`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `manuscript.tex:118-232` (Section 2: Mathematical formulation).
- `manuscript.tex:233-246` (Section 3: Perturbation expansion in $\delta^2$).

## Formalization Notes

- `manuscript.tex:119` writes $H^*(x^*) = b(1 + a\sin(2\pi x^*))$ instead of
  $H^*(x^*) = b(1 + a\sin(2\pi x^* / L))$; reconciled in `dimWavyWall_eq_b_mul_wavyWall`,
  `dimWavyWall_periodic`, `paperLiteralDimWavyWall_ne_dimWavyWall`, and
  `paperLiteralDimWavyWall_not_periodic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_08729

open Complex Filter MeasureTheory Real Set
open scoped Asymptotics ContDiff Topology

/-! ### Private Calculus and Asymptotic Helpers -/

private lemma diffAt_x_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ → F} {x y : ℝ} (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    DifferentiableAt ℝ (fun x' ↦ f x' y) x := by
  have h := hf.comp x ((differentiableAt_id : DifferentiableAt ℝ id x).prodMk
    (differentiableAt_const y))
  simpa [Function.comp_def] using h

private lemma diffAt_y_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ → F} {x y : ℝ} (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    DifferentiableAt ℝ (fun y' ↦ f x y') y := by
  have h := hf.comp y ((differentiableAt_const x).prodMk
    (differentiableAt_id : DifferentiableAt ℝ id y))
  simpa [Function.comp_def] using h

private lemma diffAt_partialX_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ → F} {x y : ℝ} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y)) :
    DifferentiableAt ℝ (fun x' ↦ partialX f x' y) x := by
  have hdiff : ∀ᶠ p in 𝓝 (x, y), DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hX_ev : (fun p : ℝ × ℝ ↦ partialX f p.1 p.2) =ᶠ[𝓝 (x, y)]
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p ((1 : ℝ), (0 : ℝ)) :=
    hdiff.mono fun p hp ↦ by
      have hpath : HasDerivAt (fun x' : ℝ ↦ (x', p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      simpa [partialX_apply, Function.comp_def] using
        (hp.hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv
  have hslice : (fun x' ↦ partialX f x' y) =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℝ (Function.uncurry f) (x', y) ((1 : ℝ), (0 : ℝ)) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hX_ev
  have hf1 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (x, y) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hpath : HasDerivAt (fun x' : ℝ ↦ (x', y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hd : DifferentiableAt ℝ
      (fun x' ↦ fderiv ℝ (Function.uncurry f) (x', y) ((1 : ℝ), (0 : ℝ))) x := by
    simpa [Function.comp_def] using ((hf1.hasFDerivAt.clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (x, y))).comp_hasDerivAt x hpath).differentiableAt
  exact hslice.differentiableAt_iff.mpr hd

private lemma diffAt_partialY_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ → F} {x y : ℝ} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y)) :
    DifferentiableAt ℝ (fun y' ↦ partialY f x y') y := by
  have hdiff : ∀ᶠ p in 𝓝 (x, y), DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hY_ev : (fun p : ℝ × ℝ ↦ partialY f p.1 p.2) =ᶠ[𝓝 (x, y)]
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p ((0 : ℝ), (1 : ℝ)) :=
    hdiff.mono fun p hp ↦ by
      have hpath : HasDerivAt (fun y' : ℝ ↦ (p.1, y')) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      simpa [partialY_apply, Function.comp_def] using
        (hp.hasFDerivAt.comp_hasDerivAt p.2 hpath).deriv
  have hslice : (fun y' ↦ partialY f x y') =ᶠ[𝓝 y]
      fun y' ↦ fderiv ℝ (Function.uncurry f) (x, y') ((0 : ℝ), (1 : ℝ)) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hY_ev
  have hf1 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (x, y) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hpath : HasDerivAt (fun y' : ℝ ↦ (x, y')) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hd : DifferentiableAt ℝ
      (fun y' ↦ fderiv ℝ (Function.uncurry f) (x, y') ((0 : ℝ), (1 : ℝ))) y := by
    simpa [Function.comp_def] using ((hf1.hasFDerivAt.clm_apply
      (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (x, y))).comp_hasDerivAt y hpath).differentiableAt
  exact hslice.differentiableAt_iff.mpr hd

private lemma partialXX_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → ℝ → F} {x y : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y))
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (x, y)) :
    partialXX (fun a b ↦ f a b + g a b) x y = partialXX f x y + partialXX g x y := by
  have hslice : (fun x' ↦ partialX (fun a b ↦ f a b + g a b) x' y) =ᶠ[𝓝 x]
      fun x' ↦ partialX f x' y + partialX g x' y :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually
      ((hf.eventually (by simp)).and (hg.eventually (by simp)))).mono fun x' h ↦
      partialX_add (diffAt_x_slice (h.1.differentiableAt (by norm_num)))
        (diffAt_x_slice (h.2.differentiableAt (by norm_num)))
  rw [partialXX_apply, hslice.deriv_eq,
    deriv_fun_add (diffAt_partialX_slice hf) (diffAt_partialX_slice hg),
    partialXX_apply, partialXX_apply]

private lemma partialYY_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → ℝ → F} {x y : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y))
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (x, y)) :
    partialYY (fun a b ↦ f a b + g a b) x y = partialYY f x y + partialYY g x y := by
  have hslice : (fun y' ↦ partialY (fun a b ↦ f a b + g a b) x y') =ᶠ[𝓝 y]
      fun y' ↦ partialY f x y' + partialY g x y' :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually
      ((hf.eventually (by simp)).and (hg.eventually (by simp)))).mono fun y' h ↦
      partialY_add (diffAt_y_slice (h.1.differentiableAt (by norm_num)))
        (diffAt_y_slice (h.2.differentiableAt (by norm_num)))
  rw [partialYY_apply, hslice.deriv_eq,
    deriv_fun_add (diffAt_partialY_slice hf) (diffAt_partialY_slice hg),
    partialYY_apply, partialYY_apply]

private lemma partialXX_const_smul {𝕜 F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    (c : 𝕜) (f : ℝ → ℝ → F) (x y : ℝ) :
    partialXX (fun a b ↦ c • f a b) x y = c • partialXX f x y := by
  have hfun : partialX (fun a b ↦ c • f a b) = fun a b ↦ c • partialX f a b :=
    funext fun a ↦ funext fun b ↦ partialX_const_smul c f a b
  rw [partialXX_def, hfun, partialX_const_smul, ← partialXX_def]

private lemma partialYY_const_smul {𝕜 F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    (c : 𝕜) (f : ℝ → ℝ → F) (x y : ℝ) :
    partialYY (fun a b ↦ c • f a b) x y = c • partialYY f x y := by
  have hfun : partialY (fun a b ↦ c • f a b) = fun a b ↦ c • partialY f a b :=
    funext fun a ↦ funext fun b ↦ partialY_const_smul c f a b
  rw [partialYY_def, hfun, partialY_const_smul, ← partialYY_def]

private lemma contDiffAt_re_mul {f : ℝ → ℝ → ℂ} {x y : ℝ} (c : ℂ)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y)) :
    ContDiffAt ℝ 2 (Function.uncurry fun a b ↦ (c * f a b).re) (x, y) := by
  have hcomp : Function.uncurry (fun a b ↦ (c * f a b).re) =
      Complex.reCLM ∘ (fun p ↦ c • Function.uncurry f p) := by
    ext p; simp [Function.uncurry, smul_eq_mul]
  rw [hcomp]; exact Complex.reCLM.contDiff.contDiffAt.comp (x, y) (hf.const_smul c)

private lemma diffAt_re_mul {f : ℝ → ℝ → ℂ} {x y : ℝ} (c : ℂ)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    DifferentiableAt ℝ (Function.uncurry fun a b ↦ (c * f a b).re) (x, y) := by
  have hcomp : Function.uncurry (fun a b ↦ (c * f a b).re) =
      Complex.reCLM ∘ (fun p ↦ c • Function.uncurry f p) := by
    ext p; simp [Function.uncurry, smul_eq_mul]
  rw [hcomp]; exact Complex.reCLM.differentiableAt.comp (x, y) (hf.const_smul c)

private lemma partialX_re_mul {f : ℝ → ℝ → ℂ} {x y : ℝ} (c : ℂ)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    partialX (fun a b ↦ (c * f a b).re) x y = (c * partialX f x y).re := by
  rw [partialX_re ((diffAt_x_slice hf).const_mul c)]
  have h := congrArg Complex.re (partialX_const_smul c f x y)
  simp [smul_eq_mul] at h ⊢

private lemma partialY_re_mul {f : ℝ → ℝ → ℂ} {x y : ℝ} (c : ℂ)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    partialY (fun a b ↦ (c * f a b).re) x y = (c * partialY f x y).re := by
  rw [partialY_re ((diffAt_y_slice hf).const_mul c)]
  have h := congrArg Complex.re (partialY_const_smul c f x y)
  simp [smul_eq_mul] at h ⊢

private lemma partialXX_re_mul {f : ℝ → ℝ → ℂ} {x y : ℝ} (c : ℂ)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y)) :
    partialXX (fun a b ↦ (c * f a b).re) x y = (c * partialXX f x y).re := by
  have hslice : (fun x' ↦ partialX (fun a b ↦ (c * f a b).re) x' y) =ᶠ[𝓝 x]
      fun x' ↦ (c * partialX f x' y).re :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually
      ((hf.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num))).mono
      fun x' hx' ↦ partialX_re_mul c hx'
  rw [partialXX_apply, hslice.deriv_eq]
  simpa [Function.comp_def, partialXX_apply] using
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      ((diffAt_partialX_slice hf).hasDerivAt.const_mul c)).deriv

private lemma partialYY_re_mul {f : ℝ → ℝ → ℂ} {x y : ℝ} (c : ℂ)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y)) :
    partialYY (fun a b ↦ (c * f a b).re) x y = (c * partialYY f x y).re := by
  have hslice : (fun y' ↦ partialY (fun a b ↦ (c * f a b).re) x y') =ᶠ[𝓝 y]
      fun y' ↦ (c * partialY f x y').re :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually
      ((hf.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num))).mono
      fun y' hy' ↦ partialY_re_mul c hy'
  rw [partialYY_apply, hslice.deriv_eq]
  simpa [Function.comp_def, partialYY_apply] using
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
      ((diffAt_partialY_slice hf).hasDerivAt.const_mul c)).deriv

/-! ### 1. Case-1 Wall Geometry Erratum (`manuscript.tex:119`) -/

/-- Rescaling the corrected dimensional wavy wall `dimWavyWall b L a` at $x^* = L x$ recovers
$b H(x)$ (`manuscript.tex:119`, repaired). -/
theorem dimWavyWall_eq_b_mul_wavyWall {b L a x : ℝ} (hL : L ≠ 0) :
    dimWavyWall b L a (L * x) = b * wavyWall a x := by
  rw [dimWavyWall_apply, mul_div_cancel_left₀ x hL]

/-- Spatial $L$-periodicity of the corrected dimensional wavy wall `dimWavyWall b L a`. -/
theorem dimWavyWall_periodic {b L a xStar : ℝ} (hL : L ≠ 0) :
    dimWavyWall b L a (xStar + L) = dimWavyWall b L a xStar := by
  rw [dimWavyWall_apply, dimWavyWall_apply, wavyWall_apply, wavyWall_apply]
  have harg : 2 * Real.pi * ((xStar + L) / L) = 2 * Real.pi * (xStar / L) + 2 * Real.pi := by
    field_simp [hL]
  rw [harg, Real.sin_add_two_pi]

/-- Strict positivity of the corrected dimensional wavy wall when $b > 0$ and $|a| < 1$. -/
theorem dimWavyWall_pos {b L a : ℝ} (hb : 0 < b) (ha : |a| < 1) (xStar : ℝ) :
    0 < dimWavyWall b L a xStar := by
  rw [dimWavyWall_apply]
  exact mul_pos hb (wavyWall_pos ha (xStar / L))

/-- Genuine-carrier counterexample showing that the literal expression from `manuscript.tex:119`
(`paperLiteralDimWavyWall`) disagrees with the true $L$-periodic profile `dimWavyWall`. -/
theorem paperLiteralDimWavyWall_ne_dimWavyWall :
    paperLiteralDimWavyWall 1 (3 / 10) (1 / 4) ≠ dimWavyWall 1 2 (3 / 10) (1 / 4) := by
  rw [paperLiteralDimWavyWall_apply, dimWavyWall_apply, wavyWall_apply]
  have h1 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  have h2 : 2 * Real.pi * ((1 / 4 : ℝ) / 2) = Real.pi / 4 := by ring
  rw [h1, h2, Real.sin_pi_div_two, Real.sin_pi_div_four]
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- The literal expression `paperLiteralDimWavyWall` from `manuscript.tex:119` fails to be
$L$-periodic for wavelength $L = 3/2$. -/
theorem paperLiteralDimWavyWall_not_periodic :
    paperLiteralDimWavyWall 1 (3 / 10) (1 / 4 + 3 / 2) ≠
      paperLiteralDimWavyWall 1 (3 / 10) (1 / 4) := by
  rw [paperLiteralDimWavyWall_apply, paperLiteralDimWavyWall_apply]
  have h1 : 2 * Real.pi * (1 / 4 + 3 / 2 : ℝ) = Real.pi + Real.pi / 2 + 2 * Real.pi := by ring
  have h2 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  rw [h1, h2, Real.sin_add_two_pi, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
  norm_num

/-! ### 2. Harmonic Decomposition (`manuscript.tex:173-194`) -/

/-- Time-harmonic decomposition $f^*(x^*, y^*, t^*) = f_s^*(x^*, y^*) +
\chi \Re(e^{i \Omega_p t^*} f_p^*(x^*, y^*))$ (`manuscript.tex:173-179`). -/
def harmonicField (Ωp χ : ℝ) (fs : ℝ → ℝ → ℝ) (fp : ℝ → ℝ → ℂ) (t x y : ℝ) : ℝ :=
  fs x y + χ * (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) * fp x y).re

theorem harmonicField_def (Ωp χ : ℝ) (fs : ℝ → ℝ → ℝ) (fp : ℝ → ℝ → ℂ) :
    harmonicField Ωp χ fs fp = fun t x y ↦
      fs x y + χ * (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) * fp x y).re := by rfl

@[simp]
theorem harmonicField_apply (Ωp χ : ℝ) (fs : ℝ → ℝ → ℝ) (fp : ℝ → ℝ → ℂ) (t x y : ℝ) :
    harmonicField Ωp χ fs fp t x y =
      fs x y + χ * (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) * fp x y).re := by rfl

/-- Explicit trigonometric expansion of `harmonicField`. -/
theorem harmonicField_eq (Ωp χ : ℝ) (fs : ℝ → ℝ → ℝ) (fp : ℝ → ℝ → ℂ) (t x y : ℝ) :
    harmonicField Ωp χ fs fp t x y =
      fs x y + χ * (Real.cos (Ωp * t) * (fp x y).re - Real.sin (Ωp * t) * (fp x y).im) := by
  rw [harmonicField_apply, mul_comm Complex.I ((Ωp * t : ℝ) : ℂ), Complex.exp_ofReal_mul_I]
  simp only [add_mul, mul_assoc, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, one_mul]
  ring

private lemma deriv_harmonicField_time (Ωp χ : ℝ) (fs : ℝ → ℝ → ℝ) (fp : ℝ → ℝ → ℂ)
    (t x y : ℝ) :
    deriv (fun s ↦ harmonicField Ωp χ fs fp s x y) t =
      χ * (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) *
        (Complex.I * (Ωp : ℂ) * fp x y)).re := by
  have hs : HasDerivAt (fun s : ℝ ↦ Complex.I * ((Ωp * s : ℝ) : ℂ)) (Complex.I * (Ωp : ℂ)) t := by
    simpa [Function.comp_def] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).const_mul Ωp)).const_mul Complex.I
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((Ωp * s : ℝ) : ℂ)) * fp x y)
      (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) * (Complex.I * (Ωp : ℂ)) * fp x y) t :=
    ((Complex.hasDerivAt_exp _).comp t hs).mul_const (fp x y)
  have hall := (hasDerivAt_const t (fs x y)).fun_add
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hexp).const_mul χ)
  have hfun : (fun s ↦ harmonicField Ωp χ fs fp s x y) =
      fun s ↦ fs x y + χ * (Complex.exp (Complex.I * ((Ωp * s : ℝ) : ℂ)) * fp x y).re := by
    ext s; exact harmonicField_apply Ωp χ fs fp s x y
  rw [hfun]
  simpa [Function.comp_def, mul_assoc] using hall.deriv

private lemma partialX_harmonicField {Ωp χ : ℝ} {fs : ℝ → ℝ → ℝ} {fp : ℝ → ℝ → ℂ} {t x y : ℝ}
    (hfs : DifferentiableAt ℝ (Function.uncurry fs) (x, y))
    (hfp : DifferentiableAt ℝ (Function.uncurry fp) (x, y)) :
    partialX (harmonicField Ωp χ fs fp t) x y =
      partialX fs x y +
        χ * (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) * partialX fp x y).re := by
  set c : ℂ := Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ))
  have hfun : harmonicField Ωp χ fs fp t = fun a b ↦ fs a b + χ • (c * fp a b).re := by
    ext a b; rw [harmonicField_apply, smul_eq_mul]
  rw [hfun,
    partialX_add (diffAt_x_slice hfs) ((diffAt_x_slice (diffAt_re_mul c hfp)).const_smul χ),
    partialX_const_smul, partialX_re_mul c hfp, smul_eq_mul]

private lemma partialY_harmonicField {Ωp χ : ℝ} {fs : ℝ → ℝ → ℝ} {fp : ℝ → ℝ → ℂ} {t x y : ℝ}
    (hfs : DifferentiableAt ℝ (Function.uncurry fs) (x, y))
    (hfp : DifferentiableAt ℝ (Function.uncurry fp) (x, y)) :
    partialY (harmonicField Ωp χ fs fp t) x y =
      partialY fs x y +
        χ * (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) * partialY fp x y).re := by
  set c : ℂ := Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ))
  have hfun : harmonicField Ωp χ fs fp t = fun a b ↦ fs a b + χ • (c * fp a b).re := by
    ext a b; rw [harmonicField_apply, smul_eq_mul]
  rw [hfun,
    partialY_add (diffAt_y_slice hfs) ((diffAt_y_slice (diffAt_re_mul c hfp)).const_smul χ),
    partialY_const_smul, partialY_re_mul c hfp, smul_eq_mul]

private lemma partialXX_harmonicField {Ωp χ : ℝ} {fs : ℝ → ℝ → ℝ} {fp : ℝ → ℝ → ℂ} {t x y : ℝ}
    (hfs : ContDiffAt ℝ 2 (Function.uncurry fs) (x, y))
    (hfp : ContDiffAt ℝ 2 (Function.uncurry fp) (x, y)) :
    partialXX (harmonicField Ωp χ fs fp t) x y =
      partialXX fs x y +
        χ * (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) * partialXX fp x y).re := by
  set c : ℂ := Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ))
  have hfun : harmonicField Ωp χ fs fp t = fun a b ↦ fs a b + χ • (c * fp a b).re := by
    ext a b; rw [harmonicField_apply, smul_eq_mul]
  have hre2 : ContDiffAt ℝ 2 (Function.uncurry fun a b ↦ χ • (c * fp a b).re) (x, y) :=
    (contDiffAt_re_mul c hfp).const_smul χ
  rw [hfun, partialXX_add hfs hre2, partialXX_const_smul, partialXX_re_mul c hfp, smul_eq_mul]

private lemma partialYY_harmonicField {Ωp χ : ℝ} {fs : ℝ → ℝ → ℝ} {fp : ℝ → ℝ → ℂ} {t x y : ℝ}
    (hfs : ContDiffAt ℝ 2 (Function.uncurry fs) (x, y))
    (hfp : ContDiffAt ℝ 2 (Function.uncurry fp) (x, y)) :
    partialYY (harmonicField Ωp χ fs fp t) x y =
      partialYY fs x y +
        χ * (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) * partialYY fp x y).re := by
  set c : ℂ := Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ))
  have hfun : harmonicField Ωp χ fs fp t = fun a b ↦ fs a b + χ • (c * fp a b).re := by
    ext a b; rw [harmonicField_apply, smul_eq_mul]
  have hre2 : ContDiffAt ℝ 2 (Function.uncurry fun a b ↦ χ • (c * fp a b).re) (x, y) :=
    (contDiffAt_re_mul c hfp).const_smul χ
  rw [hfun, partialYY_add hfs hre2, partialYY_const_smul, partialYY_re_mul c hfp, smul_eq_mul]

private lemma re_mul_ofReal_mul (c : ℂ) (r : ℝ) (z : ℂ) :
    (c * ((r : ℂ) * z)).re = r * (c * z).re := by
  rw [← mul_assoc, mul_comm c (r : ℂ), mul_assoc, Complex.re_ofReal_mul]

private lemma harmonicField_momentum_identity
    {ρf μ μeff K Ωp χ t x y : ℝ}
    {fs : ℝ → ℝ → ℝ} {fp : ℝ → ℝ → ℂ} {dPs : ℝ} {dPp : ℂ}
    (hfs : ContDiffAt ℝ 2 (Function.uncurry fs) (x, y))
    (hfp : ContDiffAt ℝ 2 (Function.uncurry fp) (x, y)) :
    (-dPs + μeff * (partialXX fs x y + partialYY fs x y) - (μ / K) * fs x y) +
        χ * (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) *
          (-dPp + (μeff : ℂ) * (partialXX fp x y + partialYY fp x y) -
            ((μ / K : ℝ) : ℂ) * fp x y -
            Complex.I * ((ρf * Ωp : ℝ) : ℂ) * fp x y)).re =
      (-(dPs + χ * (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) * dPp).re) +
        μeff * (partialXX (harmonicField Ωp χ fs fp t) x y +
          partialYY (harmonicField Ωp χ fs fp t) x y) -
        (μ / K) * harmonicField Ωp χ fs fp t x y) -
        ρf * deriv (fun s ↦ harmonicField Ωp χ fs fp s x y) t := by
  rw [deriv_harmonicField_time, partialXX_harmonicField hfs hfp, partialYY_harmonicField hfs hfp,
    harmonicField_apply]
  set c : ℂ := Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ))
  have htime : ρf * (χ * (c * (Complex.I * (Ωp : ℂ) * fp x y)).re) =
      χ * (c * (Complex.I * ((ρf * Ωp : ℝ) : ℂ) * fp x y)).re := by
    have hrf : ρf * (c * (Complex.I * (Ωp : ℂ) * fp x y)).re =
        (c * (Complex.I * ((ρf * Ωp : ℝ) : ℂ) * fp x y)).re := by
      rw [← Complex.re_ofReal_mul]
      congr 1; push_cast; ring
    rw [← mul_assoc, mul_comm ρf χ, mul_assoc, hrf]
  rw [htime]
  simp only [mul_add, mul_sub, mul_neg, Complex.add_re, Complex.sub_re, Complex.neg_re,
    re_mul_ofReal_mul]
  ring

/-- Forward harmonic superposition theorem (`manuscript.tex:173-194`): if `(us, vs, Ps)` solves
the steady dimensional Darcy–Brinkman system and `(up, vp, Pp)` solves the complex pulsatile
system, then `harmonicField Ωp χ` produces a solution to `IsTimeDepDarcyBrinkmanDim`. -/
theorem isTimeDepDarcyBrinkmanDim_of_steady_and_pulsatile
    {ρf μ μeff Kx Ky Ωp χ : ℝ} {Hstar : ℝ → ℝ}
    {us vs Ps : ℝ → ℝ → ℝ} {up vp Pp : ℝ → ℝ → ℂ}
    (hus : ∀ x y, (x, y) ∈ channelInterior Hstar → ContDiffAt ℝ 2 (Function.uncurry us) (x, y))
    (hvs : ∀ x y, (x, y) ∈ channelInterior Hstar → ContDiffAt ℝ 2 (Function.uncurry vs) (x, y))
    (hPs : ∀ x y, (x, y) ∈ channelInterior Hstar →
      DifferentiableAt ℝ (Function.uncurry Ps) (x, y))
    (hup : ∀ x y, (x, y) ∈ channelInterior Hstar → ContDiffAt ℝ 2 (Function.uncurry up) (x, y))
    (hvp : ∀ x y, (x, y) ∈ channelInterior Hstar → ContDiffAt ℝ 2 (Function.uncurry vp) (x, y))
    (hPp : ∀ x y, (x, y) ∈ channelInterior Hstar →
      DifferentiableAt ℝ (Function.uncurry Pp) (x, y))
    (hsteady : IsSteadyDarcyBrinkmanDim μ μeff Kx Ky Hstar us vs Ps)
    (hpuls : IsPulsatileDarcyBrinkmanDim ρf μ μeff Kx Ky Ωp Hstar up vp Pp) :
    IsTimeDepDarcyBrinkmanDim ρf μ μeff Kx Ky Hstar
      (harmonicField Ωp χ us up) (harmonicField Ωp χ vs vp) (harmonicField Ωp χ Ps Pp) := by
  rw [isTimeDepDarcyBrinkmanDim_iff]
  intro t x y hxy
  rw [isSteadyDarcyBrinkmanDim_iff] at hsteady
  rw [isPulsatileDarcyBrinkmanDim_iff] at hpuls
  obtain ⟨hs1, hs2, hs3⟩ := hsteady x y hxy
  obtain ⟨hp1, hp2, hp3⟩ := hpuls x y hxy
  have hidX := harmonicField_momentum_identity (ρf := ρf) (μ := μ) (μeff := μeff)
    (K := Kx) (Ωp := Ωp) (χ := χ) (t := t) (dPs := partialX Ps x y) (dPp := partialX Pp x y)
    (hus x y hxy) (hup x y hxy)
  have hidY := harmonicField_momentum_identity (ρf := ρf) (μ := μ) (μeff := μeff)
    (K := Ky) (Ωp := Ωp) (χ := χ) (t := t) (dPs := partialY Ps x y) (dPp := partialY Pp x y)
    (hvs x y hxy) (hvp x y hxy)
  rw [← partialX_harmonicField (hPs x y hxy) (hPp x y hxy)] at hidX
  rw [← partialY_harmonicField (hPs x y hxy) (hPp x y hxy)] at hidY
  rw [hs1, sub_eq_zero.mpr hp1, mul_zero, Complex.zero_re, mul_zero, add_zero] at hidX
  rw [hs2, sub_eq_zero.mpr hp2, mul_zero, Complex.zero_re, mul_zero, add_zero] at hidY
  refine ⟨by linarith, by linarith, ?_⟩
  rw [partialX_harmonicField ((hus x y hxy).differentiableAt (by norm_num))
      ((hup x y hxy).differentiableAt (by norm_num)),
    partialY_harmonicField ((hvs x y hxy).differentiableAt (by norm_num))
      ((hvp x y hxy).differentiableAt (by norm_num))]
  have hp3' : (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) *
      (partialX up x y + partialY vp x y)).re = 0 := by rw [hp3, mul_zero, Complex.zero_re]
  rw [mul_add, Complex.add_re] at hp3'
  linear_combination hs3 + χ * hp3'

private lemma steady_and_complex_eq_zero_of_harmonic
    {Ωp χ : ℝ} (hχ : χ ≠ 0) (hΩp : Ωp ≠ 0) (r : ℝ) (z : ℂ)
    (h : ∀ t : ℝ, r + χ * (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) * z).re = 0) :
    r = 0 ∧ z = 0 := by
  have h0 := h 0
  have hpi := h (Real.pi / Ωp)
  have hpi2 := h (Real.pi / (2 * Ωp))
  have hc0 : Complex.exp (Complex.I * ((Ωp * 0 : ℝ) : ℂ)) = 1 := by simp
  have hcpi : Complex.exp (Complex.I * ((Ωp * (Real.pi / Ωp) : ℝ) : ℂ)) = -1 := by
    rw [mul_div_cancel₀ Real.pi hΩp, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi, Real.sin_pi]
  have hcpi2 : Complex.exp (Complex.I * ((Ωp * (Real.pi / (2 * Ωp)) : ℝ) : ℂ)) = Complex.I := by
    have harg : Ωp * (Real.pi / (2 * Ωp)) = Real.pi / 2 := by field_simp [hΩp]
    rw [harg, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hc0, one_mul] at h0
  rw [hcpi, neg_one_mul, Complex.neg_re] at hpi
  rw [hcpi2, Complex.I_mul_re] at hpi2
  have hr : r = 0 := by linarith
  have hre : z.re = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hχ
  have him : z.im = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hχ
  exact ⟨hr, Complex.ext hre him⟩

/-- Time-harmonic extraction converse (`manuscript.tex:173-194`): if the harmonic superposition
solves `IsTimeDepDarcyBrinkmanDim` identically in `t` with `χ ≠ 0` and `Ωp ≠ 0`, then both the
steady component `(us, vs, Ps)` solves `IsSteadyDarcyBrinkmanDim` and the pulsatile phasor
`(up, vp, Pp)` solves `IsPulsatileDarcyBrinkmanDim`. -/
theorem isSteady_and_pulsatile_of_timeDep
    {ρf μ μeff Kx Ky Ωp χ : ℝ} {Hstar : ℝ → ℝ}
    {us vs Ps : ℝ → ℝ → ℝ} {up vp Pp : ℝ → ℝ → ℂ}
    (hχ : χ ≠ 0) (hΩp : Ωp ≠ 0)
    (hus : ∀ x y, (x, y) ∈ channelInterior Hstar → ContDiffAt ℝ 2 (Function.uncurry us) (x, y))
    (hvs : ∀ x y, (x, y) ∈ channelInterior Hstar → ContDiffAt ℝ 2 (Function.uncurry vs) (x, y))
    (hPs : ∀ x y, (x, y) ∈ channelInterior Hstar →
      DifferentiableAt ℝ (Function.uncurry Ps) (x, y))
    (hup : ∀ x y, (x, y) ∈ channelInterior Hstar → ContDiffAt ℝ 2 (Function.uncurry up) (x, y))
    (hvp : ∀ x y, (x, y) ∈ channelInterior Hstar → ContDiffAt ℝ 2 (Function.uncurry vp) (x, y))
    (hPp : ∀ x y, (x, y) ∈ channelInterior Hstar →
      DifferentiableAt ℝ (Function.uncurry Pp) (x, y))
    (htd : IsTimeDepDarcyBrinkmanDim ρf μ μeff Kx Ky Hstar
      (harmonicField Ωp χ us up) (harmonicField Ωp χ vs vp) (harmonicField Ωp χ Ps Pp)) :
    IsSteadyDarcyBrinkmanDim μ μeff Kx Ky Hstar us vs Ps ∧
      IsPulsatileDarcyBrinkmanDim ρf μ μeff Kx Ky Ωp Hstar up vp Pp := by
  rw [isTimeDepDarcyBrinkmanDim_iff] at htd
  rw [isSteadyDarcyBrinkmanDim_iff, isPulsatileDarcyBrinkmanDim_iff]
  have hpt : ∀ x y, (x, y) ∈ channelInterior Hstar →
      (-(partialX Ps x y) + μeff * (partialXX us x y + partialYY us x y) -
          (μ / Kx) * us x y = 0 ∧
        -(partialY Ps x y) + μeff * (partialXX vs x y + partialYY vs x y) -
          (μ / Ky) * vs x y = 0 ∧
        partialX us x y + partialY vs x y = 0) ∧
      (-(partialX Pp x y) + (μeff : ℂ) * (partialXX up x y + partialYY up x y) -
          ((μ / Kx : ℝ) : ℂ) * up x y = Complex.I * ((ρf * Ωp : ℝ) : ℂ) * up x y ∧
        -(partialY Pp x y) + (μeff : ℂ) * (partialXX vp x y + partialYY vp x y) -
          ((μ / Ky : ℝ) : ℂ) * vp x y = Complex.I * ((ρf * Ωp : ℝ) : ℂ) * vp x y ∧
        partialX up x y + partialY vp x y = 0) := by
    intro x y hxy
    have hx_harm : ∀ t : ℝ,
        (-(partialX Ps x y) + μeff * (partialXX us x y + partialYY us x y) -
            (μ / Kx) * us x y) +
          χ * (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) *
            (-(partialX Pp x y) + (μeff : ℂ) * (partialXX up x y + partialYY up x y) -
              ((μ / Kx : ℝ) : ℂ) * up x y -
              Complex.I * ((ρf * Ωp : ℝ) : ℂ) * up x y)).re = 0 := fun t ↦ by
      have hid := harmonicField_momentum_identity (ρf := ρf) (μ := μ) (μeff := μeff)
        (K := Kx) (Ωp := Ωp) (χ := χ) (t := t) (dPs := partialX Ps x y) (dPp := partialX Pp x y)
        (hus x y hxy) (hup x y hxy)
      rw [← partialX_harmonicField (hPs x y hxy) (hPp x y hxy), (htd t x y hxy).1] at hid
      linarith
    have hy_harm : ∀ t : ℝ,
        (-(partialY Ps x y) + μeff * (partialXX vs x y + partialYY vs x y) -
            (μ / Ky) * vs x y) +
          χ * (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) *
            (-(partialY Pp x y) + (μeff : ℂ) * (partialXX vp x y + partialYY vp x y) -
              ((μ / Ky : ℝ) : ℂ) * vp x y -
              Complex.I * ((ρf * Ωp : ℝ) : ℂ) * vp x y)).re = 0 := fun t ↦ by
      have hid := harmonicField_momentum_identity (ρf := ρf) (μ := μ) (μeff := μeff)
        (K := Ky) (Ωp := Ωp) (χ := χ) (t := t) (dPs := partialY Ps x y) (dPp := partialY Pp x y)
        (hvs x y hxy) (hvp x y hxy)
      rw [← partialY_harmonicField (hPs x y hxy) (hPp x y hxy), (htd t x y hxy).2.1] at hid
      linarith
    have hc_harm : ∀ t : ℝ,
        (partialX us x y + partialY vs x y) +
          χ * (Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) *
            (partialX up x y + partialY vp x y)).re = 0 := fun t ↦ by
      have h3 := (htd t x y hxy).2.2
      rw [partialX_harmonicField ((hus x y hxy).differentiableAt (by norm_num))
          ((hup x y hxy).differentiableAt (by norm_num)),
        partialY_harmonicField ((hvs x y hxy).differentiableAt (by norm_num))
          ((hvp x y hxy).differentiableAt (by norm_num))] at h3
      rw [mul_add, Complex.add_re]
      linarith
    obtain ⟨hsx, hpx⟩ := steady_and_complex_eq_zero_of_harmonic hχ hΩp _ _ hx_harm
    obtain ⟨hsy, hpy⟩ := steady_and_complex_eq_zero_of_harmonic hχ hΩp _ _ hy_harm
    obtain ⟨hsc, hpc⟩ := steady_and_complex_eq_zero_of_harmonic hχ hΩp _ _ hc_harm
    exact ⟨⟨hsx, hsy, hsc⟩, ⟨sub_eq_zero.mp hpx, sub_eq_zero.mp hpy, hpc⟩⟩
  exact ⟨fun x y hxy ↦ (hpt x y hxy).1, fun x y hxy ↦ (hpt x y hxy).2⟩

/-- Extraction of `IsPulsatileDarcyBrinkmanDim` from a time-dependent harmonic solution. -/
theorem isPulsatileDarcyBrinkmanDim_of_timeDep
    {ρf μ μeff Kx Ky Ωp χ : ℝ} {Hstar : ℝ → ℝ}
    {us vs Ps : ℝ → ℝ → ℝ} {up vp Pp : ℝ → ℝ → ℂ}
    (hχ : χ ≠ 0) (hΩp : Ωp ≠ 0)
    (hus : ∀ x y, (x, y) ∈ channelInterior Hstar → ContDiffAt ℝ 2 (Function.uncurry us) (x, y))
    (hvs : ∀ x y, (x, y) ∈ channelInterior Hstar → ContDiffAt ℝ 2 (Function.uncurry vs) (x, y))
    (hPs : ∀ x y, (x, y) ∈ channelInterior Hstar →
      DifferentiableAt ℝ (Function.uncurry Ps) (x, y))
    (hup : ∀ x y, (x, y) ∈ channelInterior Hstar → ContDiffAt ℝ 2 (Function.uncurry up) (x, y))
    (hvp : ∀ x y, (x, y) ∈ channelInterior Hstar → ContDiffAt ℝ 2 (Function.uncurry vp) (x, y))
    (hPp : ∀ x y, (x, y) ∈ channelInterior Hstar →
      DifferentiableAt ℝ (Function.uncurry Pp) (x, y))
    (htd : IsTimeDepDarcyBrinkmanDim ρf μ μeff Kx Ky Hstar
      (harmonicField Ωp χ us up) (harmonicField Ωp χ vs vp) (harmonicField Ωp χ Ps Pp)) :
    IsPulsatileDarcyBrinkmanDim ρf μ μeff Kx Ky Ωp Hstar up vp Pp :=
  (isSteady_and_pulsatile_of_timeDep hχ hΩp hus hvs hPs hup hvp hPp htd).2

/-- Purely pulsatile harmonic extraction with zero steady component. -/
theorem isPulsatileDarcyBrinkmanDim_of_timeDep_zero_steady
    {ρf μ μeff Kx Ky Ωp χ : ℝ} {Hstar : ℝ → ℝ} {up vp Pp : ℝ → ℝ → ℂ}
    (hχ : χ ≠ 0) (hΩp : Ωp ≠ 0)
    (hup : ∀ x y, (x, y) ∈ channelInterior Hstar → ContDiffAt ℝ 2 (Function.uncurry up) (x, y))
    (hvp : ∀ x y, (x, y) ∈ channelInterior Hstar → ContDiffAt ℝ 2 (Function.uncurry vp) (x, y))
    (hPp : ∀ x y, (x, y) ∈ channelInterior Hstar →
      DifferentiableAt ℝ (Function.uncurry Pp) (x, y))
    (htd : IsTimeDepDarcyBrinkmanDim ρf μ μeff Kx Ky Hstar
      (harmonicField Ωp χ (fun _ _ ↦ 0) up)
      (harmonicField Ωp χ (fun _ _ ↦ 0) vp)
      (harmonicField Ωp χ (fun _ _ ↦ 0) Pp)) :
    IsPulsatileDarcyBrinkmanDim ρf μ μeff Kx Ky Ωp Hstar up vp Pp :=
  isPulsatileDarcyBrinkmanDim_of_timeDep hχ hΩp
    (fun _ _ _ ↦ contDiffAt_const) (fun _ _ _ ↦ contDiffAt_const)
    (fun _ _ _ ↦ differentiableAt_const _) hup hvp hPp htd

/-! ### 3. Complex Phasor vs Physical Volumetric Flow Rate (`manuscript.tex:167, 173`) -/

/-- Reconciling the complex phasor flow-rate integral (`manuscript.tex:167`) with the real
physical integral of `harmonicField` (`manuscript.tex:173`). -/
theorem dim_flux_phasor_and_real {Ωp χ Qbar : ℝ} {Hstar : ℝ → ℝ}
    {us : ℝ → ℝ → ℝ} {up : ℝ → ℝ → ℂ} {t x : ℝ}
    (hus_int : IntervalIntegrable (us x) volume 0 (Hstar x))
    (hup_int : IntervalIntegrable (up x) volume 0 (Hstar x))
    (hus : ∫ y in (0 : ℝ)..(Hstar x), us x y = Qbar)
    (hup : ∫ y in (0 : ℝ)..(Hstar x), up x y = (Qbar : ℂ)) :
    (∫ y in (0 : ℝ)..(Hstar x),
      ((us x y : ℂ) + (χ : ℂ) * Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) * up x y)) =
        (Qbar : ℂ) * (1 + (χ : ℂ) * Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ))) ∧
    (∫ y in (0 : ℝ)..(Hstar x), harmonicField Ωp χ us up t x y) =
      Qbar * (1 + χ * Real.cos (Ωp * t)) := by
  set e : ℂ := Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ))
  have hus_c : IntervalIntegrable (fun y ↦ (us x y : ℂ)) volume 0 (Hstar x) :=
    ⟨Complex.ofRealCLM.integrable_comp hus_int.1, Complex.ofRealCLM.integrable_comp hus_int.2⟩
  have hup_mul : IntervalIntegrable (fun y ↦ (χ : ℂ) * e * up x y) volume 0 (Hstar x) :=
    hup_int.const_mul ((χ : ℂ) * e)
  have hphasor :
      (∫ y in (0 : ℝ)..(Hstar x), ((us x y : ℂ) + (χ : ℂ) * e * up x y)) =
        (Qbar : ℂ) * (1 + (χ : ℂ) * e) := by
    rw [intervalIntegral.integral_add hus_c hup_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul, hus, hup]
    ring
  have heup_int : IntervalIntegrable (fun y ↦ e * up x y) volume 0 (Hstar x) :=
    hup_int.const_mul e
  have hre_int : IntervalIntegrable (fun y ↦ χ * (e * up x y).re) volume 0 (Hstar x) :=
    ⟨(Complex.reCLM.integrable_comp heup_int.1).const_mul χ,
      (Complex.reCLM.integrable_comp heup_int.2).const_mul χ⟩
  have hreal :
      (∫ y in (0 : ℝ)..(Hstar x), harmonicField Ωp χ us up t x y) =
        Qbar * (1 + χ * Real.cos (Ωp * t)) := by
    have hfun : (fun y ↦ harmonicField Ωp χ us up t x y) =
        fun y ↦ us x y + χ * (e * up x y).re := by
      ext y; exact harmonicField_apply Ωp χ us up t x y
    have hre_comm : (∫ y in (0 : ℝ)..(Hstar x), (e * up x y).re) =
        (∫ y in (0 : ℝ)..(Hstar x), e * up x y).re :=
      intervalIntegral.intervalIntegral_re heup_int
    rw [hfun, intervalIntegral.integral_add hus_int hre_int, intervalIntegral.integral_const_mul,
      hus, hre_comm, intervalIntegral.integral_const_mul, hup]
    have here : e.re = Real.cos (Ωp * t) := by
      dsimp only [e]
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    rw [mul_comm e (Qbar : ℂ), Complex.re_ofReal_mul, here]
    ring
  exact ⟨hphasor, hreal⟩

/-! ### 4. Non-Dimensionalization Equivalence (`manuscript.tex:197-229`) -/

/-- Dimensional horizontal velocity `dimVelU Qbar L b u xStar yStar = (Qbar / b) • u (xStar / L)
(yStar / b)` (`manuscript.tex:198`). -/
def dimVelU {F : Type*} [SMul ℝ F] (Qbar L b : ℝ) (u : ℝ → ℝ → F) (xStar yStar : ℝ) : F :=
  (Qbar / b) • u (xStar / L) (yStar / b)

theorem dimVelU_def {F : Type*} [SMul ℝ F] (Qbar L b : ℝ) (u : ℝ → ℝ → F) :
    dimVelU Qbar L b u = fun xStar yStar ↦ (Qbar / b) • u (xStar / L) (yStar / b) := by rfl

@[simp]
theorem dimVelU_apply {F : Type*} [SMul ℝ F] (Qbar L b : ℝ) (u : ℝ → ℝ → F) (xStar yStar : ℝ) :
    dimVelU Qbar L b u xStar yStar = (Qbar / b) • u (xStar / L) (yStar / b) := by rfl

/-- Dimensional vertical velocity `dimVelV Qbar L b v xStar yStar = (Qbar / L) • v (xStar / L)
(yStar / b)` (`manuscript.tex:198`). -/
def dimVelV {F : Type*} [SMul ℝ F] (Qbar L b : ℝ) (v : ℝ → ℝ → F) (xStar yStar : ℝ) : F :=
  (Qbar / L) • v (xStar / L) (yStar / b)

theorem dimVelV_def {F : Type*} [SMul ℝ F] (Qbar L b : ℝ) (v : ℝ → ℝ → F) :
    dimVelV Qbar L b v = fun xStar yStar ↦ (Qbar / L) • v (xStar / L) (yStar / b) := by rfl

@[simp]
theorem dimVelV_apply {F : Type*} [SMul ℝ F] (Qbar L b : ℝ) (v : ℝ → ℝ → F) (xStar yStar : ℝ) :
    dimVelV Qbar L b v xStar yStar = (Qbar / L) • v (xStar / L) (yStar / b) := by rfl

/-- Dimensional pressure `dimPres μ Qbar L Kx b P xStar yStar =
(μ * Qbar * L / (Kx * b)) • P (xStar / L) (yStar / b)` (`manuscript.tex:198`). -/
def dimPres {F : Type*} [SMul ℝ F] (μ Qbar L Kx b : ℝ) (P : ℝ → ℝ → F)
    (xStar yStar : ℝ) : F :=
  (μ * Qbar * L / (Kx * b)) • P (xStar / L) (yStar / b)

theorem dimPres_def {F : Type*} [SMul ℝ F] (μ Qbar L Kx b : ℝ) (P : ℝ → ℝ → F) :
    dimPres μ Qbar L Kx b P =
      fun xStar yStar ↦ (μ * Qbar * L / (Kx * b)) • P (xStar / L) (yStar / b) := by rfl

@[simp]
theorem dimPres_apply {F : Type*} [SMul ℝ F] (μ Qbar L Kx b : ℝ) (P : ℝ → ℝ → F)
    (xStar yStar : ℝ) :
    dimPres μ Qbar L Kx b P xStar yStar =
      (μ * Qbar * L / (Kx * b)) • P (xStar / L) (yStar / b) := by rfl

/-- Inverse non-dimensionalization for horizontal velocity (`manuscript.tex:198`). -/
def dimlessVelU {F : Type*} [SMul ℝ F] (Qbar L b : ℝ) (uStar : ℝ → ℝ → F) (x y : ℝ) : F :=
  (b / Qbar) • uStar (L * x) (b * y)

theorem dimlessVelU_def {F : Type*} [SMul ℝ F] (Qbar L b : ℝ) (uStar : ℝ → ℝ → F) :
    dimlessVelU Qbar L b uStar = fun x y ↦ (b / Qbar) • uStar (L * x) (b * y) := by rfl

@[simp]
theorem dimlessVelU_apply {F : Type*} [SMul ℝ F] (Qbar L b : ℝ) (uStar : ℝ → ℝ → F)
    (x y : ℝ) :
    dimlessVelU Qbar L b uStar x y = (b / Qbar) • uStar (L * x) (b * y) := by rfl

/-- Inverse non-dimensionalization for vertical velocity (`manuscript.tex:198`). -/
def dimlessVelV {F : Type*} [SMul ℝ F] (Qbar L b : ℝ) (vStar : ℝ → ℝ → F) (x y : ℝ) : F :=
  (L / Qbar) • vStar (L * x) (b * y)

theorem dimlessVelV_def {F : Type*} [SMul ℝ F] (Qbar L b : ℝ) (vStar : ℝ → ℝ → F) :
    dimlessVelV Qbar L b vStar = fun x y ↦ (L / Qbar) • vStar (L * x) (b * y) := by rfl

@[simp]
theorem dimlessVelV_apply {F : Type*} [SMul ℝ F] (Qbar L b : ℝ) (vStar : ℝ → ℝ → F)
    (x y : ℝ) :
    dimlessVelV Qbar L b vStar x y = (L / Qbar) • vStar (L * x) (b * y) := by rfl

/-- Inverse non-dimensionalization for pressure (`manuscript.tex:198`). -/
def dimlessPres {F : Type*} [SMul ℝ F] (μ Qbar L Kx b : ℝ) (PStar : ℝ → ℝ → F)
    (x y : ℝ) : F :=
  (Kx * b / (μ * Qbar * L)) • PStar (L * x) (b * y)

theorem dimlessPres_def {F : Type*} [SMul ℝ F] (μ Qbar L Kx b : ℝ) (PStar : ℝ → ℝ → F) :
    dimlessPres μ Qbar L Kx b PStar =
      fun x y ↦ (Kx * b / (μ * Qbar * L)) • PStar (L * x) (b * y) := by rfl

@[simp]
theorem dimlessPres_apply {F : Type*} [SMul ℝ F] (μ Qbar L Kx b : ℝ) (PStar : ℝ → ℝ → F)
    (x y : ℝ) :
    dimlessPres μ Qbar L Kx b PStar x y =
      (Kx * b / (μ * Qbar * L)) • PStar (L * x) (b * y) := by rfl

theorem dimVelU_dimlessVelU {F : Type*} [AddCommGroup F] [Module ℝ F]
    {Qbar L b : ℝ} (hQ : Qbar ≠ 0) (hL : L ≠ 0) (hb : b ≠ 0) (uStar : ℝ → ℝ → F) :
    dimVelU Qbar L b (dimlessVelU Qbar L b uStar) = uStar := by
  ext xStar yStar
  simp only [dimVelU_apply, dimlessVelU_apply, smul_smul, mul_div_cancel₀ xStar hL,
    mul_div_cancel₀ yStar hb]
  rw [show Qbar / b * (b / Qbar) = 1 by field_simp [hQ, hb], one_smul]

theorem dimlessVelU_dimVelU {F : Type*} [AddCommGroup F] [Module ℝ F]
    {Qbar L b : ℝ} (hQ : Qbar ≠ 0) (hL : L ≠ 0) (hb : b ≠ 0) (u : ℝ → ℝ → F) :
    dimlessVelU Qbar L b (dimVelU Qbar L b u) = u := by
  ext x y
  simp only [dimlessVelU_apply, dimVelU_apply, smul_smul, mul_div_cancel_left₀ x hL,
    mul_div_cancel_left₀ y hb]
  rw [show b / Qbar * (Qbar / b) = 1 by field_simp [hQ, hb], one_smul]

theorem dimVelV_dimlessVelV {F : Type*} [AddCommGroup F] [Module ℝ F]
    {Qbar L b : ℝ} (hQ : Qbar ≠ 0) (hL : L ≠ 0) (hb : b ≠ 0) (vStar : ℝ → ℝ → F) :
    dimVelV Qbar L b (dimlessVelV Qbar L b vStar) = vStar := by
  ext xStar yStar
  simp only [dimVelV_apply, dimlessVelV_apply, smul_smul, mul_div_cancel₀ xStar hL,
    mul_div_cancel₀ yStar hb]
  rw [show Qbar / L * (L / Qbar) = 1 by field_simp [hQ, hL], one_smul]

theorem dimlessVelV_dimVelV {F : Type*} [AddCommGroup F] [Module ℝ F]
    {Qbar L b : ℝ} (hQ : Qbar ≠ 0) (hL : L ≠ 0) (hb : b ≠ 0) (v : ℝ → ℝ → F) :
    dimlessVelV Qbar L b (dimVelV Qbar L b v) = v := by
  ext x y
  simp only [dimlessVelV_apply, dimVelV_apply, smul_smul, mul_div_cancel_left₀ x hL,
    mul_div_cancel_left₀ y hb]
  rw [show L / Qbar * (Qbar / L) = 1 by field_simp [hQ, hL], one_smul]

theorem dimPres_dimlessPres {F : Type*} [AddCommGroup F] [Module ℝ F]
    {μ Qbar L Kx b : ℝ} (hμ : μ ≠ 0) (hQ : Qbar ≠ 0) (hL : L ≠ 0) (hKx : Kx ≠ 0) (hb : b ≠ 0)
    (PStar : ℝ → ℝ → F) :
    dimPres μ Qbar L Kx b (dimlessPres μ Qbar L Kx b PStar) = PStar := by
  ext xStar yStar
  simp only [dimPres_apply, dimlessPres_apply, smul_smul, mul_div_cancel₀ xStar hL,
    mul_div_cancel₀ yStar hb]
  rw [show μ * Qbar * L / (Kx * b) * (Kx * b / (μ * Qbar * L)) = 1 by
    field_simp [hμ, hQ, hL, hKx, hb], one_smul]

theorem dimlessPres_dimPres {F : Type*} [AddCommGroup F] [Module ℝ F]
    {μ Qbar L Kx b : ℝ} (hμ : μ ≠ 0) (hQ : Qbar ≠ 0) (hL : L ≠ 0) (hKx : Kx ≠ 0) (hb : b ≠ 0)
    (P : ℝ → ℝ → F) :
    dimlessPres μ Qbar L Kx b (dimPres μ Qbar L Kx b P) = P := by
  ext x y
  simp only [dimlessPres_apply, dimPres_apply, smul_smul, mul_div_cancel_left₀ x hL,
    mul_div_cancel_left₀ y hb]
  rw [show Kx * b / (μ * Qbar * L) * (μ * Qbar * L / (Kx * b)) = 1 by
    field_simp [hμ, hQ, hL, hKx, hb], one_smul]

private lemma partialX_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L b c : ℝ) (f : ℝ → ℝ → F) (xStar yStar : ℝ) :
    partialX (fun x' y' ↦ c • f (x' / L) (y' / b)) xStar yStar =
      (c / L) • partialX f (xStar / L) (yStar / b) := by
  rw [partialX_const_smul, partialX_apply, partialX_apply]
  have hfun : (fun x' : ℝ ↦ f (x' / L) (yStar / b)) =
      fun x' : ℝ ↦ (fun t ↦ f t (yStar / b)) (L⁻¹ * x') := by
    ext x'; simp [div_eq_inv_mul]
  rw [hfun, deriv_comp_mul_left L⁻¹ (fun t ↦ f t (yStar / b)) xStar, smul_smul,
    show c * L⁻¹ = c / L by ring, show L⁻¹ * xStar = xStar / L by ring]

private lemma partialY_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L b c : ℝ) (f : ℝ → ℝ → F) (xStar yStar : ℝ) :
    partialY (fun x' y' ↦ c • f (x' / L) (y' / b)) xStar yStar =
      (c / b) • partialY f (xStar / L) (yStar / b) := by
  rw [partialY_const_smul, partialY_apply, partialY_apply]
  have hfun : (fun y' : ℝ ↦ f (xStar / L) (y' / b)) =
      fun y' : ℝ ↦ (fun t ↦ f (xStar / L) t) (b⁻¹ * y') := by
    ext y'; simp [div_eq_inv_mul]
  rw [hfun, deriv_comp_mul_left b⁻¹ (fun t ↦ f (xStar / L) t) yStar, smul_smul,
    show c * b⁻¹ = c / b by ring, show b⁻¹ * yStar = yStar / b by ring]

private lemma partialXX_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L b c : ℝ) (f : ℝ → ℝ → F) (xStar yStar : ℝ) :
    partialXX (fun x' y' ↦ c • f (x' / L) (y' / b)) xStar yStar =
      (c / L ^ 2) • partialXX f (xStar / L) (yStar / b) := by
  have hfun : partialX (fun x' y' ↦ c • f (x' / L) (y' / b)) =
      fun x' y' ↦ (c / L) • partialX f (x' / L) (y' / b) :=
    funext fun x' ↦ funext fun y' ↦ partialX_scale L b c f x' y'
  rw [partialXX_def, hfun, partialX_scale, show c / L / L = c / L ^ 2 by ring, ← partialXX_def]

private lemma partialYY_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L b c : ℝ) (f : ℝ → ℝ → F) (xStar yStar : ℝ) :
    partialYY (fun x' y' ↦ c • f (x' / L) (y' / b)) xStar yStar =
      (c / b ^ 2) • partialYY f (xStar / L) (yStar / b) := by
  have hfun : partialY (fun x' y' ↦ c • f (x' / L) (y' / b)) =
      fun x' y' ↦ (c / b) • partialY f (x' / L) (y' / b) :=
    funext fun x' ↦ funext fun y' ↦ partialY_scale L b c f x' y'
  rw [partialYY_def, hfun, partialY_scale, show c / b / b = c / b ^ 2 by ring, ← partialYY_def]

private lemma mem_channelInterior_scale_iff {b L : ℝ} (hb : 0 < b) (H : ℝ → ℝ) (xStar yStar : ℝ) :
    (xStar, yStar) ∈ channelInterior (fun x' ↦ b * H (x' / L)) ↔
      (xStar / L, yStar / b) ∈ channelInterior H := by
  rw [mem_channelInterior, mem_channelInterior]
  exact and_congr (div_pos_iff_of_pos_right hb).symm (div_lt_iff₀' hb).symm

/-- Non-dimensionalization equivalence for the steady Darcy–Brinkman equations
(`manuscript.tex:197-209`). -/
theorem isSteadyDarcyBrinkmanDim_iff_dimensionless
    {b L Qbar μ μeff Kx Ky α lam : ℝ}
    (hb : 0 < b) (hL : 0 < L) (hQ : 0 < Qbar) (hμ : 0 < μ) (hKx : 0 < Kx) (hKy : 0 < Ky)
    (hα : α ^ 2 = b ^ 2 / Kx) (hlam : lam ^ 2 = Kx / Ky)
    (H : ℝ → ℝ) (us vs Ps : ℝ → ℝ → ℝ) :
    IsSteadyDarcyBrinkmanDim μ μeff Kx Ky (fun xStar ↦ b * H (xStar / L))
        (dimVelU Qbar L b us) (dimVelV Qbar L b vs) (dimPres μ Qbar L Kx b Ps) ↔
      IsSteadyDarcyBrinkman (μeff / μ) α lam (b / L) H us vs Ps := by
  rw [isSteadyDarcyBrinkmanDim_iff, isSteadyDarcyBrinkman_iff]
  have hb0 := hb.ne'; have hL0 := hL.ne'; have hQ0 := hQ.ne'
  have hμ0 := hμ.ne'; have hKx0 := hKx.ne'; have hKy0 := hKy.ne'
  have hpt : ∀ xStar yStar : ℝ,
      (-(partialX (dimPres μ Qbar L Kx b Ps) xStar yStar) +
          μeff * (partialXX (dimVelU Qbar L b us) xStar yStar +
            partialYY (dimVelU Qbar L b us) xStar yStar) -
          (μ / Kx) * dimVelU Qbar L b us xStar yStar = 0 ∧
        -(partialY (dimPres μ Qbar L Kx b Ps) xStar yStar) +
          μeff * (partialXX (dimVelV Qbar L b vs) xStar yStar +
            partialYY (dimVelV Qbar L b vs) xStar yStar) -
          (μ / Ky) * dimVelV Qbar L b vs xStar yStar = 0 ∧
        partialX (dimVelU Qbar L b us) xStar yStar +
          partialY (dimVelV Qbar L b vs) xStar yStar = 0) ↔
      ((μeff / μ) * ((b / L) ^ 2 * partialXX us (xStar / L) (yStar / b) +
            partialYY us (xStar / L) (yStar / b)) - α ^ 2 * us (xStar / L) (yStar / b) =
          α ^ 2 * partialX Ps (xStar / L) (yStar / b) ∧
        (μeff / μ) * ((b / L) ^ 4 * partialXX vs (xStar / L) (yStar / b) +
            (b / L) ^ 2 * partialYY vs (xStar / L) (yStar / b)) -
          α ^ 2 * lam ^ 2 * (b / L) ^ 2 * vs (xStar / L) (yStar / b) =
          α ^ 2 * partialY Ps (xStar / L) (yStar / b) ∧
        partialX us (xStar / L) (yStar / b) + partialY vs (xStar / L) (yStar / b) = 0) := by
    intro xStar yStar
    rw [dimPres_def, dimVelU_def, dimVelV_def, partialX_scale, partialY_scale, partialXX_scale,
      partialYY_scale, partialX_scale, partialY_scale, partialXX_scale, partialYY_scale]
    simp only [smul_eq_mul, hα, hlam]
    have hfac1 : μ * Qbar / b ^ 3 ≠ 0 := by positivity
    have hfac2 : μ * Qbar * L / b ^ 4 ≠ 0 := by positivity
    have hfac3 : Qbar / (b * L) ≠ 0 := by positivity
    have heq1 : -(μ * Qbar * L / (Kx * b) / L * partialX Ps (xStar / L) (yStar / b)) +
          μeff * (Qbar / b / L ^ 2 * partialXX us (xStar / L) (yStar / b) +
            Qbar / b / b ^ 2 * partialYY us (xStar / L) (yStar / b)) -
          μ / Kx * (Qbar / b * us (xStar / L) (yStar / b)) =
        (μ * Qbar / b ^ 3) * ((μeff / μ) * ((b / L) ^ 2 * partialXX us (xStar / L) (yStar / b) +
            partialYY us (xStar / L) (yStar / b)) -
          b ^ 2 / Kx * us (xStar / L) (yStar / b) -
          b ^ 2 / Kx * partialX Ps (xStar / L) (yStar / b)) := by
      field_simp [hb0, hL0, hQ0, hμ0, hKx0]; ring
    have heq2 : -(μ * Qbar * L / (Kx * b) / b * partialY Ps (xStar / L) (yStar / b)) +
          μeff * (Qbar / L / L ^ 2 * partialXX vs (xStar / L) (yStar / b) +
            Qbar / L / b ^ 2 * partialYY vs (xStar / L) (yStar / b)) -
          μ / Ky * (Qbar / L * vs (xStar / L) (yStar / b)) =
        (μ * Qbar * L / b ^ 4) *
          ((μeff / μ) * ((b / L) ^ 4 * partialXX vs (xStar / L) (yStar / b) +
            (b / L) ^ 2 * partialYY vs (xStar / L) (yStar / b)) -
          b ^ 2 / Kx * (Kx / Ky) * (b / L) ^ 2 * vs (xStar / L) (yStar / b) -
          b ^ 2 / Kx * partialY Ps (xStar / L) (yStar / b)) := by
      field_simp [hb0, hL0, hQ0, hμ0, hKx0, hKy0]; ring
    have heq3 : Qbar / b / L * partialX us (xStar / L) (yStar / b) +
          Qbar / L / b * partialY vs (xStar / L) (yStar / b) =
        (Qbar / (b * L)) *
          (partialX us (xStar / L) (yStar / b) + partialY vs (xStar / L) (yStar / b)) := by
      field_simp [hb0, hL0, hQ0]
    rw [heq1, heq2, heq3, mul_eq_zero, mul_eq_zero, mul_eq_zero]
    simp only [hfac1, hfac2, hfac3, false_or, sub_eq_zero]
  constructor
  · intro h x y hxy
    have hxy' : (L * x, b * y) ∈ channelInterior (fun xStar ↦ b * H (xStar / L)) := by
      rw [mem_channelInterior_scale_iff hb, mul_div_cancel_left₀ x hL0,
        mul_div_cancel_left₀ y hb0]
      exact hxy
    have hres := (hpt (L * x) (b * y)).mp (h (L * x) (b * y) hxy')
    rwa [mul_div_cancel_left₀ x hL0, mul_div_cancel_left₀ y hb0] at hres
  · intro h xStar yStar hxyStar
    rw [mem_channelInterior_scale_iff hb] at hxyStar
    exact (hpt xStar yStar).mpr (h (xStar / L) (yStar / b) hxyStar)

/-- Non-dimensionalization equivalence for the complex pulsatile Darcy–Brinkman equations
(`manuscript.tex:197-216`). -/
theorem isPulsatileDarcyBrinkmanDim_iff_dimensionless
    {b L Qbar μ μeff Kx Ky ρf Ωp α lam : ℝ}
    (hb : 0 < b) (hL : 0 < L) (hQ : 0 < Qbar) (hμ : 0 < μ) (hKx : 0 < Kx) (hKy : 0 < Ky)
    (hα : α ^ 2 = b ^ 2 / Kx) (hlam : lam ^ 2 = Kx / Ky)
    (H : ℝ → ℝ) (up vp Pp : ℝ → ℝ → ℂ) :
    IsPulsatileDarcyBrinkmanDim ρf μ μeff Kx Ky Ωp (fun xStar ↦ b * H (xStar / L))
        (dimVelU Qbar L b up) (dimVelV Qbar L b vp) (dimPres μ Qbar L Kx b Pp) ↔
      IsPulsatileDarcyBrinkman (μeff / μ) α lam (b / L) (ρf * Ωp * b ^ 2 / μ) H up vp Pp := by
  rw [isPulsatileDarcyBrinkmanDim_iff, isPulsatileDarcyBrinkman_iff]
  have hb0 := hb.ne'; have hL0 := hL.ne'; have hQ0 := hQ.ne'
  have hμ0 := hμ.ne'; have hKx0 := hKx.ne'; have hKy0 := hKy.ne'
  have hpt : ∀ xStar yStar : ℝ,
      (-(partialX (dimPres μ Qbar L Kx b Pp) xStar yStar) +
          (μeff : ℂ) * (partialXX (dimVelU Qbar L b up) xStar yStar +
            partialYY (dimVelU Qbar L b up) xStar yStar) -
          ((μ / Kx : ℝ) : ℂ) * dimVelU Qbar L b up xStar yStar =
            Complex.I * ((ρf * Ωp : ℝ) : ℂ) * dimVelU Qbar L b up xStar yStar ∧
        -(partialY (dimPres μ Qbar L Kx b Pp) xStar yStar) +
          (μeff : ℂ) * (partialXX (dimVelV Qbar L b vp) xStar yStar +
            partialYY (dimVelV Qbar L b vp) xStar yStar) -
          ((μ / Ky : ℝ) : ℂ) * dimVelV Qbar L b vp xStar yStar =
            Complex.I * ((ρf * Ωp : ℝ) : ℂ) * dimVelV Qbar L b vp xStar yStar ∧
        partialX (dimVelU Qbar L b up) xStar yStar +
          partialY (dimVelV Qbar L b vp) xStar yStar = 0) ↔
      (((μeff / μ : ℝ) : ℂ) * ((((b / L) ^ 2 : ℝ) : ℂ) * partialXX up (xStar / L) (yStar / b) +
            partialYY up (xStar / L) (yStar / b)) -
          xiParam α (ρf * Ωp * b ^ 2 / μ) ^ 2 * up (xStar / L) (yStar / b) =
          ((α ^ 2 : ℝ) : ℂ) * partialX Pp (xStar / L) (yStar / b) ∧
        ((μeff / μ : ℝ) : ℂ) * ((((b / L) ^ 4 : ℝ) : ℂ) * partialXX vp (xStar / L) (yStar / b) +
            (((b / L) ^ 2 : ℝ) : ℂ) * partialYY vp (xStar / L) (yStar / b)) -
          (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam (ρf * Ωp * b ^ 2 / μ) ^ 2) *
            (((b / L) ^ 2 : ℝ) : ℂ) * vp (xStar / L) (yStar / b) =
          ((α ^ 2 : ℝ) : ℂ) * partialY Pp (xStar / L) (yStar / b) ∧
        partialX up (xStar / L) (yStar / b) + partialY vp (xStar / L) (yStar / b) = 0) := by
    intro xStar yStar
    rw [dimPres_def, dimVelU_def, dimVelV_def, partialX_scale, partialY_scale, partialXX_scale,
      partialYY_scale, partialX_scale, partialY_scale, partialXX_scale, partialYY_scale]
    simp only [Complex.real_smul, xiParam_sq, etaParam_sq]
    have hfac1 : ((μ * Qbar / b ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hfac2 : ((μ * Qbar * L / b ^ 4 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hfac3 : ((Qbar / (b * L) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hαc : ((α ^ 2 : ℝ) : ℂ) = ((b ^ 2 / Kx : ℝ) : ℂ) := by rw [hα]
    have hαc' : (α : ℂ) ^ 2 = ((b ^ 2 / Kx : ℝ) : ℂ) := by
      calc (α : ℂ) ^ 2 = ((α ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = ((b ^ 2 / Kx : ℝ) : ℂ) := hαc
    have hαlam : ((α ^ 2 * lam ^ 2 : ℝ) : ℂ) = ((b ^ 2 / Kx * (Kx / Ky) : ℝ) : ℂ) := by
      rw [hα, hlam]
    have heq1 : (-(↑(μ * Qbar * L / (Kx * b) / L) * partialX Pp (xStar / L) (yStar / b)) +
          ↑μeff * (↑(Qbar / b / L ^ 2) * partialXX up (xStar / L) (yStar / b) +
            ↑(Qbar / b / b ^ 2) * partialYY up (xStar / L) (yStar / b)) -
          ↑(μ / Kx) * (↑(Qbar / b) * up (xStar / L) (yStar / b)) -
          Complex.I * ↑(ρf * Ωp) * (↑(Qbar / b) * up (xStar / L) (yStar / b))) =
        ((μ * Qbar / b ^ 3 : ℝ) : ℂ) *
          (↑(μeff / μ) * (↑((b / L) ^ 2) * partialXX up (xStar / L) (yStar / b) +
              partialYY up (xStar / L) (yStar / b)) -
            (↑α ^ 2 + Complex.I * ↑(ρf * Ωp * b ^ 2 / μ)) * up (xStar / L) (yStar / b) -
            ↑(α ^ 2) * partialX Pp (xStar / L) (yStar / b)) := by
      rw [hαc, hαc']; push_cast; field_simp [hb0, hL0, hQ0, hμ0, hKx0]; ring
    have heq2 : (-(↑(μ * Qbar * L / (Kx * b) / b) * partialY Pp (xStar / L) (yStar / b)) +
          ↑μeff * (↑(Qbar / L / L ^ 2) * partialXX vp (xStar / L) (yStar / b) +
            ↑(Qbar / L / b ^ 2) * partialYY vp (xStar / L) (yStar / b)) -
          ↑(μ / Ky) * (↑(Qbar / L) * vp (xStar / L) (yStar / b)) -
          Complex.I * ↑(ρf * Ωp) * (↑(Qbar / L) * vp (xStar / L) (yStar / b))) =
        ((μ * Qbar * L / b ^ 4 : ℝ) : ℂ) *
          (↑(μeff / μ) * (↑((b / L) ^ 4) * partialXX vp (xStar / L) (yStar / b) +
              ↑((b / L) ^ 2) * partialYY vp (xStar / L) (yStar / b)) -
            (↑(α ^ 2 * lam ^ 2) + Complex.I * ↑(ρf * Ωp * b ^ 2 / μ)) *
              ↑((b / L) ^ 2) * vp (xStar / L) (yStar / b) -
            ↑(α ^ 2) * partialY Pp (xStar / L) (yStar / b)) := by
      rw [hαc, hαlam]; push_cast; field_simp [hb0, hL0, hQ0, hμ0, hKx0, hKy0]; ring
    have heq3 : ↑(Qbar / b / L) * partialX up (xStar / L) (yStar / b) +
          ↑(Qbar / L / b) * partialY vp (xStar / L) (yStar / b) =
        ((Qbar / (b * L) : ℝ) : ℂ) *
          (partialX up (xStar / L) (yStar / b) + partialY vp (xStar / L) (yStar / b)) := by
      push_cast; field_simp [hb0, hL0, hQ0]
    rw [← sub_eq_zero (b := Complex.I * ↑(ρf * Ωp) * (↑(Qbar / b) * up (xStar / L) (yStar / b))),
      ← sub_eq_zero (b := Complex.I * ↑(ρf * Ωp) * (↑(Qbar / L) * vp (xStar / L) (yStar / b)))]
    rw [heq1, heq2, heq3, mul_eq_zero, mul_eq_zero, mul_eq_zero]
    simp only [hfac1, hfac2, hfac3, false_or, sub_eq_zero]
  constructor
  · intro h x y hxy
    have hxy' : (L * x, b * y) ∈ channelInterior (fun xStar ↦ b * H (xStar / L)) := by
      rw [mem_channelInterior_scale_iff hb, mul_div_cancel_left₀ x hL0,
        mul_div_cancel_left₀ y hb0]
      exact hxy
    have hres := (hpt (L * x) (b * y)).mp (h (L * x) (b * y) hxy')
    rwa [mul_div_cancel_left₀ x hL0, mul_div_cancel_left₀ y hb0] at hres
  · intro h xStar yStar hxyStar
    rw [mem_channelInterior_scale_iff hb] at hxyStar
    exact (hpt xStar yStar).mpr (h (xStar / L) (yStar / b) hxyStar)

/-- Volumetric flux scaling under `dimVelU` (`manuscript.tex:228`). -/
theorem integral_dimVelU {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Qbar L b : ℝ} (hb : b ≠ 0) (H : ℝ → ℝ) (u : ℝ → ℝ → F) (xStar : ℝ) :
    ∫ yStar in (0 : ℝ)..(b * H (xStar / L)), dimVelU Qbar L b u xStar yStar =
      Qbar • ∫ y in (0 : ℝ)..(H (xStar / L)), u (xStar / L) y := by
  have hfun : (fun yStar ↦ dimVelU Qbar L b u xStar yStar) =
      fun yStar ↦ (Qbar / b) • u (xStar / L) (yStar / b) := rfl
  rw [hfun, intervalIntegral.integral_smul,
    intervalIntegral.integral_comp_div (fun y ↦ u (xStar / L) y) hb, smul_smul,
    zero_div, mul_div_cancel_left₀ _ hb, div_mul_cancel₀ Qbar hb]

/-- Boundary-condition and volumetric flux equivalence between dimensionless and dimensional
formulations (`manuscript.tex:220-228`). -/
theorem hasChannelBCAndUnitFlux_iff_dim
    {b L Qbar : ℝ} (hb : 0 < b) (hL : 0 < L) (hQ : 0 < Qbar)
    (H : ℝ → ℝ) (u v : ℝ → ℝ → ℂ) :
    HasChannelBCAndUnitFlux H u v ↔
      (∀ xStar : ℝ, dimVelU Qbar L b u xStar (b * H (xStar / L)) = 0 ∧
        dimVelV Qbar L b v xStar (b * H (xStar / L)) = 0) ∧
      (∀ xStar : ℝ, partialY (dimVelU Qbar L b u) xStar 0 = 0 ∧
        dimVelV Qbar L b v xStar 0 = 0) ∧
      (∀ xStar : ℝ,
        ∫ yStar in (0 : ℝ)..(b * H (xStar / L)),
          dimVelU Qbar L b u xStar yStar = (Qbar : ℂ)) := by
  rw [hasChannelBCAndUnitFlux_iff]
  have hb0 := hb.ne'; have hL0 := hL.ne'; have hQ0 := hQ.ne'
  have hcU : ((Qbar / b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hQ0 hb0)
  have hcV : ((Qbar / L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hQ0 hL0)
  have hcUd : ((Qbar / b / b : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (div_ne_zero hQ0 hb0) hb0)
  have hcQ : (Qbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ0
  have hbc1 : (∀ x : ℝ, u x (H x) = 0 ∧ v x (H x) = 0) ↔
      (∀ xStar : ℝ, dimVelU Qbar L b u xStar (b * H (xStar / L)) = 0 ∧
        dimVelV Qbar L b v xStar (b * H (xStar / L)) = 0) := by
    constructor
    · intro h xStar
      rw [dimVelU_apply, dimVelV_apply, mul_div_cancel_left₀ _ hb0, Complex.real_smul,
        Complex.real_smul]
      exact ⟨by rw [(h (xStar / L)).1, mul_zero], by rw [(h (xStar / L)).2, mul_zero]⟩
    · intro h x
      have h' := h (L * x)
      rw [dimVelU_apply, dimVelV_apply, mul_div_cancel_left₀ x hL0, mul_div_cancel_left₀ _ hb0,
        Complex.real_smul, Complex.real_smul, mul_eq_zero, mul_eq_zero] at h'
      exact ⟨h'.1.resolve_left hcU, h'.2.resolve_left hcV⟩
  have hbc2 : (∀ x : ℝ, partialY u x 0 = 0 ∧ v x 0 = 0) ↔
      (∀ xStar : ℝ, partialY (dimVelU Qbar L b u) xStar 0 = 0 ∧
        dimVelV Qbar L b v xStar 0 = 0) := by
    have hpy : ∀ xStar : ℝ, partialY (dimVelU Qbar L b u) xStar 0 =
        ((Qbar / b / b : ℝ) : ℂ) * partialY u (xStar / L) 0 := fun xStar ↦ by
      rw [dimVelU_def, partialY_scale, zero_div, Complex.real_smul]
    constructor
    · intro h xStar
      rw [hpy, dimVelV_apply, zero_div, Complex.real_smul]
      exact ⟨by rw [(h (xStar / L)).1, mul_zero], by rw [(h (xStar / L)).2, mul_zero]⟩
    · intro h x
      have h' := h (L * x)
      rw [hpy, dimVelV_apply, zero_div, mul_div_cancel_left₀ x hL0, Complex.real_smul,
        mul_eq_zero, mul_eq_zero] at h'
      exact ⟨h'.1.resolve_left hcUd, h'.2.resolve_left hcV⟩
  have hflux : (∀ x : ℝ, ∫ y in (0 : ℝ)..(H x), u x y = 1) ↔
      (∀ xStar : ℝ,
        ∫ yStar in (0 : ℝ)..(b * H (xStar / L)),
          dimVelU Qbar L b u xStar yStar = (Qbar : ℂ)) := by
    constructor
    · intro h xStar
      rw [integral_dimVelU hb0, h (xStar / L), Complex.real_smul, mul_one]
    · intro h x
      have h' := h (L * x)
      rw [integral_dimVelU hb0, mul_div_cancel_left₀ x hL0, Complex.real_smul] at h'
      exact mul_left_cancel₀ hcQ (by simpa using h')
  exact and_congr hbc1 (and_congr hbc2 hflux)

/-! ### 5. Steady Specialization ($\eta = 0$) and Perturbation Separation -/

private lemma partialX_ofReal_fn (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialX (fun a b ↦ (f a b : ℂ)) x y = ((partialX f x y : ℝ) : ℂ) := by
  rw [partialX_apply, partialX_apply]
  by_cases hd : DifferentiableAt ℝ (fun x' ↦ f x' y) x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv
  · have hnd : ¬DifferentiableAt ℝ (fun x' ↦ (f x' y : ℂ)) x := fun h ↦ hd <| by
      have hcomp : (fun x' ↦ f x' y) = Complex.reCLM ∘ (fun x' ↦ (f x' y : ℂ)) := by
        ext x'; simp
      rw [hcomp]
      exact Complex.reCLM.differentiableAt.comp x h
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd,
      Complex.ofReal_zero]

private lemma partialY_ofReal_fn (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialY (fun a b ↦ (f a b : ℂ)) x y = ((partialY f x y : ℝ) : ℂ) := by
  rw [partialY_apply, partialY_apply]
  by_cases hd : DifferentiableAt ℝ (fun y' ↦ f x y') y
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd.hasDerivAt).deriv
  · have hnd : ¬DifferentiableAt ℝ (fun y' ↦ (f x y' : ℂ)) y := fun h ↦ hd <| by
      have hcomp : (fun y' ↦ f x y') = Complex.reCLM ∘ (fun y' ↦ (f x y' : ℂ)) := by
        ext y'; simp
      rw [hcomp]
      exact Complex.reCLM.differentiableAt.comp y h
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd,
      Complex.ofReal_zero]

private lemma partialXX_ofReal_fn (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialXX (fun a b ↦ (f a b : ℂ)) x y = ((partialXX f x y : ℝ) : ℂ) := by
  have hfun : partialX (fun a b ↦ (f a b : ℂ)) = fun a b ↦ ((partialX f a b : ℝ) : ℂ) :=
    funext fun a ↦ funext fun b ↦ partialX_ofReal_fn f a b
  rw [partialXX_def, hfun, partialX_ofReal_fn, ← partialXX_def]

private lemma partialYY_ofReal_fn (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialYY (fun a b ↦ (f a b : ℂ)) x y = ((partialYY f x y : ℝ) : ℂ) := by
  have hfun : partialY (fun a b ↦ (f a b : ℂ)) = fun a b ↦ ((partialY f a b : ℝ) : ℂ) :=
    funext fun a ↦ funext fun b ↦ partialY_ofReal_fn f a b
  rw [partialYY_def, hfun, partialY_ofReal_fn, ← partialYY_def]

/-- Steady specialization at $\mathrm{Wo} = 0$ ($\eta = 0$, `manuscript.tex:231, 245`): real
fields lifted to `ℂ` satisfy `IsPulsatileDarcyBrinkman` at `Wo = 0` iff they satisfy
`IsSteadyDarcyBrinkman`. -/
theorem isPulsatileDarcyBrinkman_zero_wo_iff_steady
    {M α lam δ : ℝ} {H : ℝ → ℝ} {u v P : ℝ → ℝ → ℝ} :
    IsPulsatileDarcyBrinkman M α lam δ 0 H
        (fun x y ↦ (u x y : ℂ)) (fun x y ↦ (v x y : ℂ)) (fun x y ↦ (P x y : ℂ)) ↔
      IsSteadyDarcyBrinkman M α lam δ H u v P := by
  rw [isPulsatileDarcyBrinkman_iff, isSteadyDarcyBrinkman_iff]
  simp only [etaParam_zero, xiParam_sq, Complex.ofReal_zero, mul_zero, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, partialX_ofReal_fn, partialY_ofReal_fn,
    partialXX_ofReal_fn, partialYY_ofReal_fn]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  norm_cast

/-- Two-term regular perturbation series $f_0(x, y) + \delta^2 f_1(x, y)$
(`manuscript.tex:237-243`). -/
def perturbationSeries (f0 f1 : ℝ → ℝ → ℂ) (δ x y : ℝ) : ℂ :=
  f0 x y + ((δ ^ 2 : ℝ) : ℂ) * f1 x y

theorem perturbationSeries_def (f0 f1 : ℝ → ℝ → ℂ) :
    perturbationSeries f0 f1 = fun δ x y ↦ f0 x y + ((δ ^ 2 : ℝ) : ℂ) * f1 x y := by rfl

@[simp]
theorem perturbationSeries_apply (f0 f1 : ℝ → ℝ → ℂ) (δ x y : ℝ) :
    perturbationSeries f0 f1 δ x y = f0 x y + ((δ ^ 2 : ℝ) : ℂ) * f1 x y := by rfl

private lemma partialX_perturbation {f0 f1 : ℝ → ℝ → ℂ} {δ x y : ℝ}
    (hf0 : DifferentiableAt ℝ (Function.uncurry f0) (x, y))
    (hf1 : DifferentiableAt ℝ (Function.uncurry f1) (x, y)) :
    partialX (perturbationSeries f0 f1 δ) x y =
      partialX f0 x y + ((δ ^ 2 : ℝ) : ℂ) * partialX f1 x y := by
  have hfun : perturbationSeries f0 f1 δ = fun a b ↦ f0 a b + ((δ ^ 2 : ℝ) : ℂ) • f1 a b := by
    ext a b; rw [perturbationSeries_apply, smul_eq_mul]
  rw [hfun, partialX_add (diffAt_x_slice hf0)
    ((diffAt_x_slice hf1).const_smul ((δ ^ 2 : ℝ) : ℂ)), partialX_const_smul, smul_eq_mul]

private lemma partialY_perturbation {f0 f1 : ℝ → ℝ → ℂ} {δ x y : ℝ}
    (hf0 : DifferentiableAt ℝ (Function.uncurry f0) (x, y))
    (hf1 : DifferentiableAt ℝ (Function.uncurry f1) (x, y)) :
    partialY (perturbationSeries f0 f1 δ) x y =
      partialY f0 x y + ((δ ^ 2 : ℝ) : ℂ) * partialY f1 x y := by
  have hfun : perturbationSeries f0 f1 δ = fun a b ↦ f0 a b + ((δ ^ 2 : ℝ) : ℂ) • f1 a b := by
    ext a b; rw [perturbationSeries_apply, smul_eq_mul]
  rw [hfun, partialY_add (diffAt_y_slice hf0)
    ((diffAt_y_slice hf1).const_smul ((δ ^ 2 : ℝ) : ℂ)), partialY_const_smul, smul_eq_mul]

private lemma partialXX_perturbation {f0 f1 : ℝ → ℝ → ℂ} {δ x y : ℝ}
    (hf0 : ContDiffAt ℝ 2 (Function.uncurry f0) (x, y))
    (hf1 : ContDiffAt ℝ 2 (Function.uncurry f1) (x, y)) :
    partialXX (perturbationSeries f0 f1 δ) x y =
      partialXX f0 x y + ((δ ^ 2 : ℝ) : ℂ) * partialXX f1 x y := by
  have hfun : perturbationSeries f0 f1 δ = fun a b ↦ f0 a b + ((δ ^ 2 : ℝ) : ℂ) • f1 a b := by
    ext a b; rw [perturbationSeries_apply, smul_eq_mul]
  have hf1c : ContDiffAt ℝ 2 (Function.uncurry fun a b ↦ ((δ ^ 2 : ℝ) : ℂ) • f1 a b) (x, y) :=
    hf1.const_smul ((δ ^ 2 : ℝ) : ℂ)
  rw [hfun, partialXX_add hf0 hf1c, partialXX_const_smul, smul_eq_mul]

private lemma partialYY_perturbation {f0 f1 : ℝ → ℝ → ℂ} {δ x y : ℝ}
    (hf0 : ContDiffAt ℝ 2 (Function.uncurry f0) (x, y))
    (hf1 : ContDiffAt ℝ 2 (Function.uncurry f1) (x, y)) :
    partialYY (perturbationSeries f0 f1 δ) x y =
      partialYY f0 x y + ((δ ^ 2 : ℝ) : ℂ) * partialYY f1 x y := by
  have hfun : perturbationSeries f0 f1 δ = fun a b ↦ f0 a b + ((δ ^ 2 : ℝ) : ℂ) • f1 a b := by
    ext a b; rw [perturbationSeries_apply, smul_eq_mul]
  have hf1c : ContDiffAt ℝ 2 (Function.uncurry fun a b ↦ ((δ ^ 2 : ℝ) : ℂ) • f1 a b) (x, y) :=
    hf1.const_smul ((δ ^ 2 : ℝ) : ℂ)
  rw [hfun, partialYY_add hf0 hf1c, partialYY_const_smul, smul_eq_mul]

private lemma eq_zero_of_poly_isBigO_pow_four {f : ℝ → ℂ} (a0 a1 a2 a3 : ℂ)
    (hf : ∀ δ : ℝ, f δ = a0 + ((δ ^ 2 : ℝ) : ℂ) * a1 + ((δ ^ 4 : ℝ) : ℂ) * a2 +
      ((δ ^ 6 : ℝ) : ℂ) * a3)
    (h : f =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 4)) :
    a0 = 0 ∧ a1 = 0 := by
  have h' : (fun δ : ℝ ↦ a0 + ((δ ^ 2 : ℝ) : ℂ) * a1 + ((δ ^ 4 : ℝ) : ℂ) * a2 +
      ((δ ^ 6 : ℝ) : ℂ) * a3) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 4) :=
    h.congr' (Eventually.of_forall hf) (Eventually.of_forall fun _ ↦ rfl)
  have htf := h'.trans_tendsto
    (by simpa using (continuous_pow 4).continuousAt (x := (0 : ℝ)).tendsto)
  have hc0 : Continuous (fun δ : ℝ ↦ a0 + ((δ ^ 2 : ℝ) : ℂ) * a1 +
      ((δ ^ 4 : ℝ) : ℂ) * a2 + ((δ ^ 6 : ℝ) : ℂ) * a3) := by fun_prop
  have hta0 : Tendsto (fun δ : ℝ ↦ a0 + ((δ ^ 2 : ℝ) : ℂ) * a1 +
      ((δ ^ 4 : ℝ) : ℂ) * a2 + ((δ ^ 6 : ℝ) : ℂ) * a3) (𝓝 (0 : ℝ)) (𝓝 a0) := by
    simpa using hc0.continuousAt (x := (0 : ℝ)).tendsto
  have ha0 : a0 = 0 := tendsto_nhds_unique hta0 htf
  subst ha0
  obtain ⟨C, hC⟩ := h'.bound
  have hC' : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ),
      ‖a1 + ((δ ^ 2 : ℝ) : ℂ) * a2 + ((δ ^ 4 : ℝ) : ℂ) * a3‖ ≤ C * δ ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with δ hbd hne
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hne
    have hfac : 0 + ((δ ^ 2 : ℝ) : ℂ) * a1 + ((δ ^ 4 : ℝ) : ℂ) * a2 +
        ((δ ^ 6 : ℝ) : ℂ) * a3 =
        ((δ ^ 2 : ℝ) : ℂ) * (a1 + ((δ ^ 2 : ℝ) : ℂ) * a2 + ((δ ^ 4 : ℝ) : ℂ) * a3) := by
      push_cast; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ2.le,
      show ‖δ ^ 4‖ = δ ^ 2 * δ ^ 2 by rw [Real.norm_of_nonneg (by positivity)]; ring] at hbd
    exact le_of_mul_le_mul_left (by linarith) hδ2
  have hc2 : Continuous (fun δ : ℝ ↦ C * δ ^ 2) := by fun_prop
  have hc2_lim : Tendsto (fun δ : ℝ ↦ C * δ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using hc2.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
  have hnorm_lim : Tendsto
      (fun δ : ℝ ↦ ‖a1 + ((δ ^ 2 : ℝ) : ℂ) * a2 + ((δ ^ 4 : ℝ) : ℂ) * a3‖)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hC' hc2_lim
  have hc1 : Continuous
      (fun δ : ℝ ↦ ‖a1 + ((δ ^ 2 : ℝ) : ℂ) * a2 + ((δ ^ 4 : ℝ) : ℂ) * a3‖) := by fun_prop
  have hnorm_lim' : Tendsto
      (fun δ : ℝ ↦ ‖a1 + ((δ ^ 2 : ℝ) : ℂ) * a2 + ((δ ^ 4 : ℝ) : ℂ) * a3‖)
      (𝓝[≠] (0 : ℝ)) (𝓝 ‖a1‖) := by
    simpa using hc1.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨rfl, norm_eq_zero.mp (tendsto_nhds_unique hnorm_lim' hnorm_lim)⟩

private lemma eq_zero_of_poly2_isBigO_pow_four {f : ℝ → ℂ} (a0 a1 : ℂ)
    (hf : ∀ δ : ℝ, f δ = a0 + ((δ ^ 2 : ℝ) : ℂ) * a1)
    (h : f =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 4)) : a0 = 0 ∧ a1 = 0 :=
  eq_zero_of_poly_isBigO_pow_four a0 a1 0 0 (fun δ ↦ by rw [hf δ]; ring) h

private lemma eq_zero_of_poly3_isBigO_pow_four {f : ℝ → ℂ} (a0 a1 a2 : ℂ)
    (hf : ∀ δ : ℝ, f δ = a0 + ((δ ^ 2 : ℝ) : ℂ) * a1 + ((δ ^ 4 : ℝ) : ℂ) * a2)
    (h : f =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 4)) : a0 = 0 ∧ a1 = 0 :=
  eq_zero_of_poly_isBigO_pow_four a0 a1 a2 0 (fun δ ↦ by rw [hf δ]; ring) h

private lemma isBigO_pow_four_mul_add_sq (B2 B3 : ℂ) :
    (fun δ : ℝ ↦ ((δ ^ 4 : ℝ) : ℂ) * (B2 + ((δ ^ 2 : ℝ) : ℂ) * B3)) =O[𝓝 (0 : ℝ)]
      (fun δ : ℝ ↦ δ ^ 4) := by
  refine Asymptotics.IsBigO.of_bound (‖B2‖ + ‖B3‖) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hδ
  have hδ2 : ‖((δ ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg δ)]
    nlinarith [abs_nonneg δ, sq_abs δ]
  have hbound : ‖B2 + ((δ ^ 2 : ℝ) : ℂ) * B3‖ ≤ ‖B2‖ + ‖B3‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_mul]
      exact add_le_add (le_refl _) (mul_le_of_le_one_left (norm_nonneg B3) hδ2))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (‖B2‖ + ‖B3‖)]
  exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)

/-- Explicit $\delta^2$-polynomial decomposition of the x-momentum, y-momentum, and continuity
residuals under the two-term perturbation ansatz (`manuscript.tex:236-245`). -/
theorem perturbation_residual_poly {M α lam Wo : ℝ}
    {up0 up1 vp0 vp1 Pp0 Pp1 : ℝ → ℝ → ℂ} {δ x y : ℝ}
    (hup0 : ContDiffAt ℝ 2 (Function.uncurry up0) (x, y))
    (hup1 : ContDiffAt ℝ 2 (Function.uncurry up1) (x, y))
    (hvp0 : ContDiffAt ℝ 2 (Function.uncurry vp0) (x, y))
    (hvp1 : ContDiffAt ℝ 2 (Function.uncurry vp1) (x, y))
    (hPp0 : DifferentiableAt ℝ (Function.uncurry Pp0) (x, y))
    (hPp1 : DifferentiableAt ℝ (Function.uncurry Pp1) (x, y)) :
    ((M : ℂ) * (((δ ^ 2 : ℝ) : ℂ) * partialXX (perturbationSeries up0 up1 δ) x y +
        partialYY (perturbationSeries up0 up1 δ) x y) -
      xiParam α Wo ^ 2 * perturbationSeries up0 up1 δ x y -
      ((α ^ 2 : ℝ) : ℂ) * partialX (perturbationSeries Pp0 Pp1 δ) x y =
      ((M : ℂ) * partialYY up0 x y - xiParam α Wo ^ 2 * up0 x y -
          ((α ^ 2 : ℝ) : ℂ) * partialX Pp0 x y) +
        ((δ ^ 2 : ℝ) : ℂ) * ((M : ℂ) * (partialXX up0 x y + partialYY up1 x y) -
          xiParam α Wo ^ 2 * up1 x y - ((α ^ 2 : ℝ) : ℂ) * partialX Pp1 x y) +
        ((δ ^ 4 : ℝ) : ℂ) * ((M : ℂ) * partialXX up1 x y)) ∧
    ((M : ℂ) * (((δ ^ 4 : ℝ) : ℂ) * partialXX (perturbationSeries vp0 vp1 δ) x y +
        ((δ ^ 2 : ℝ) : ℂ) * partialYY (perturbationSeries vp0 vp1 δ) x y) -
      (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * ((δ ^ 2 : ℝ) : ℂ) *
        perturbationSeries vp0 vp1 δ x y -
      ((α ^ 2 : ℝ) : ℂ) * partialY (perturbationSeries Pp0 Pp1 δ) x y =
      (-(((α ^ 2 : ℝ) : ℂ) * partialY Pp0 x y)) +
        ((δ ^ 2 : ℝ) : ℂ) * ((M : ℂ) * partialYY vp0 x y -
          (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * vp0 x y -
          ((α ^ 2 : ℝ) : ℂ) * partialY Pp1 x y) +
        ((δ ^ 4 : ℝ) : ℂ) * ((M : ℂ) * (partialXX vp0 x y + partialYY vp1 x y) -
          (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * vp1 x y) +
        ((δ ^ 6 : ℝ) : ℂ) * ((M : ℂ) * partialXX vp1 x y)) ∧
    (partialX (perturbationSeries up0 up1 δ) x y +
        partialY (perturbationSeries vp0 vp1 δ) x y =
      (partialX up0 x y + partialY vp0 x y) +
        ((δ ^ 2 : ℝ) : ℂ) * (partialX up1 x y + partialY vp1 x y)) := by
  rw [partialXX_perturbation hup0 hup1, partialYY_perturbation hup0 hup1,
    partialX_perturbation hPp0 hPp1, partialXX_perturbation hvp0 hvp1,
    partialYY_perturbation hvp0 hvp1, partialY_perturbation hPp0 hPp1,
    partialX_perturbation (hup0.differentiableAt (by norm_num))
      (hup1.differentiableAt (by norm_num)),
    partialY_perturbation (hvp0.differentiableAt (by norm_num))
      (hvp1.differentiableAt (by norm_num)),
    perturbationSeries_apply, perturbationSeries_apply]
  refine ⟨?_, ?_, ?_⟩ <;> · push_cast; ring

/-- Perturbation coefficient separation (`manuscript.tex:236-245`): if the two-term expansion
`perturbationSeries` satisfies the pulsatile Darcy–Brinkman PDEs up to $O(\delta^4)$ as
$\delta \to 0$ and satisfies `HasChannelBCAndUnitFlux` for all $\delta$, then `(up0, vp0, Pp0)`
solves `IsLeadingOrderPulsatile` and `(up0, vp0, up1, vp1, Pp1)` solves
`IsFirstOrderPulsatile`. -/
theorem perturbation_order_zero_and_two
    {M α lam Wo : ℝ} (hα : α ≠ 0) {H : ℝ → ℝ}
    {up0 up1 vp0 vp1 Pp0 Pp1 : ℝ → ℝ → ℂ}
    (hup0 : ∀ x y, (x, y) ∈ channelInterior H → ContDiffAt ℝ 2 (Function.uncurry up0) (x, y))
    (hup1 : ∀ x y, (x, y) ∈ channelInterior H → ContDiffAt ℝ 2 (Function.uncurry up1) (x, y))
    (hvp0 : ∀ x y, (x, y) ∈ channelInterior H → ContDiffAt ℝ 2 (Function.uncurry vp0) (x, y))
    (hvp1 : ∀ x y, (x, y) ∈ channelInterior H → ContDiffAt ℝ 2 (Function.uncurry vp1) (x, y))
    (hPp0 : ∀ x y, (x, y) ∈ channelInterior H → DifferentiableAt ℝ (Function.uncurry Pp0) (x, y))
    (hPp1 : ∀ x y, (x, y) ∈ channelInterior H → DifferentiableAt ℝ (Function.uncurry Pp1) (x, y))
    (haxis0 : ∀ x : ℝ, DifferentiableAt ℝ (fun y' ↦ up0 x y') 0)
    (haxis1 : ∀ x : ℝ, DifferentiableAt ℝ (fun y' ↦ up1 x y') 0)
    (hint0 : ∀ x : ℝ, IntervalIntegrable (up0 x) volume 0 (H x))
    (hint1 : ∀ x : ℝ, IntervalIntegrable (up1 x) volume 0 (H x))
    (hxmom : ∀ x y : ℝ, (x, y) ∈ channelInterior H →
      (fun δ : ℝ ↦
        (M : ℂ) * (((δ ^ 2 : ℝ) : ℂ) * partialXX (perturbationSeries up0 up1 δ) x y +
            partialYY (perturbationSeries up0 up1 δ) x y) -
          xiParam α Wo ^ 2 * perturbationSeries up0 up1 δ x y -
          ((α ^ 2 : ℝ) : ℂ) * partialX (perturbationSeries Pp0 Pp1 δ) x y) =O[𝓝 (0 : ℝ)]
        (fun δ : ℝ ↦ δ ^ 4))
    (hymom : ∀ x y : ℝ, (x, y) ∈ channelInterior H →
      (fun δ : ℝ ↦
        (M : ℂ) * (((δ ^ 4 : ℝ) : ℂ) * partialXX (perturbationSeries vp0 vp1 δ) x y +
            ((δ ^ 2 : ℝ) : ℂ) * partialYY (perturbationSeries vp0 vp1 δ) x y) -
          (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * ((δ ^ 2 : ℝ) : ℂ) *
            perturbationSeries vp0 vp1 δ x y -
          ((α ^ 2 : ℝ) : ℂ) * partialY (perturbationSeries Pp0 Pp1 δ) x y) =O[𝓝 (0 : ℝ)]
        (fun δ : ℝ ↦ δ ^ 4))
    (hcont : ∀ x y : ℝ, (x, y) ∈ channelInterior H →
      (fun δ : ℝ ↦ partialX (perturbationSeries up0 up1 δ) x y +
        partialY (perturbationSeries vp0 vp1 δ) x y) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 4))
    (hbc : ∀ δ : ℝ, HasChannelBCAndUnitFlux H
      (perturbationSeries up0 up1 δ) (perturbationSeries vp0 vp1 δ)) :
    IsLeadingOrderPulsatile M α Wo H up0 vp0 Pp0 ∧
      IsFirstOrderPulsatile M α lam Wo H up0 vp0 up1 vp1 Pp1 := by
  have hpde : ∀ x y : ℝ, (x, y) ∈ channelInterior H →
      (xiParam α Wo ^ 2 * up0 x y - (M : ℂ) * partialYY up0 x y =
          -(((α ^ 2 : ℝ) : ℂ) * partialX Pp0 x y) ∧
        partialY Pp0 x y = 0 ∧ partialX up0 x y + partialY vp0 x y = 0) ∧
      ((M : ℂ) * (partialXX up0 x y + partialYY up1 x y) - xiParam α Wo ^ 2 * up1 x y =
          ((α ^ 2 : ℝ) : ℂ) * partialX Pp1 x y ∧
        (M : ℂ) * partialYY vp0 x y -
          (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * vp0 x y =
          ((α ^ 2 : ℝ) : ℂ) * partialY Pp1 x y ∧
        partialX up1 x y + partialY vp1 x y = 0) := by
    intro x y hxy
    have hpoly : ∀ δ : ℝ, _ := fun δ ↦
      perturbation_residual_poly (M := M) (α := α) (lam := lam) (Wo := Wo)
        (hup0 x y hxy) (hup1 x y hxy) (hvp0 x y hxy) (hvp1 x y hxy)
        (hPp0 x y hxy) (hPp1 x y hxy) (δ := δ)
    obtain ⟨hx0, hx1⟩ := eq_zero_of_poly3_isBigO_pow_four _ _ _
      (fun δ ↦ (hpoly δ).1) (hxmom x y hxy)
    obtain ⟨hy0, hy1⟩ := eq_zero_of_poly_isBigO_pow_four _ _ _ _
      (fun δ ↦ (hpoly δ).2.1) (hymom x y hxy)
    obtain ⟨hc0, hc1⟩ := eq_zero_of_poly2_isBigO_pow_four _ _
      (fun δ ↦ (hpoly δ).2.2) (hcont x y hxy)
    have hαc : ((α ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hα)
    have hpY0 : partialY Pp0 x y = 0 :=
      (mul_eq_zero.mp (by linear_combination -hy0)).resolve_left hαc
    exact ⟨⟨by linear_combination -hx0, hpY0, hc0⟩, ⟨sub_eq_zero.mp hx1, sub_eq_zero.mp hy1, hc1⟩⟩
  have hbc0 := hasChannelBCAndUnitFlux_iff.mp (hbc 0)
  have hbc1 := hasChannelBCAndUnitFlux_iff.mp (hbc 1)
  have hwall0 : ∀ x : ℝ, up0 x (H x) = 0 ∧ vp0 x (H x) = 0 := fun x ↦ by
    simpa using hbc0.1 x
  have hwall1 : ∀ x : ℝ, up1 x (H x) = 0 ∧ vp1 x (H x) = 0 := fun x ↦ by
    have h0 := hbc0.1 x; have h1 := hbc1.1 x
    simp only [perturbationSeries_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Complex.ofReal_zero, zero_mul, add_zero, one_pow, Complex.ofReal_one, one_mul] at h0 h1
    exact ⟨by linear_combination h1.1 - h0.1, by linear_combination h1.2 - h0.2⟩
  have hsym0 : ∀ x : ℝ, partialY up0 x 0 = 0 ∧ vp0 x 0 = 0 := fun x ↦ by
    have hfun : perturbationSeries up0 up1 0 = up0 := by ext a b; simp
    simpa [hfun] using hbc0.2.1 x
  have hsym1 : ∀ x : ℝ, partialY up1 x 0 = 0 ∧ vp1 x 0 = 0 := fun x ↦ by
    have h0 := hsym0 x; have h1 := hbc1.2.1 x
    have hfun : (fun y' ↦ perturbationSeries up0 up1 1 x y') = fun y' ↦ up0 x y' + up1 x y' := by
      ext y'; simp
    rw [partialY_apply, hfun, deriv_fun_add (haxis0 x) (haxis1 x), ← partialY_apply,
      ← partialY_apply, perturbationSeries_apply] at h1
    simp only [one_pow, Complex.ofReal_one, one_mul] at h1
    exact ⟨by linear_combination h1.1 - h0.1, by linear_combination h1.2 - h0.2⟩
  have hflux0 : ∀ x : ℝ, ∫ y in (0 : ℝ)..(H x), up0 x y = 1 := fun x ↦ by
    have hfun : (fun y ↦ perturbationSeries up0 up1 0 x y) = up0 x := by ext y; simp
    simpa [hfun] using hbc0.2.2 x
  have hflux1 : ∀ x : ℝ, ∫ y in (0 : ℝ)..(H x), up1 x y = 0 := fun x ↦ by
    have h1 := hbc1.2.2 x
    have hfun : (fun y ↦ perturbationSeries up0 up1 1 x y) = fun y ↦ up0 x y + up1 x y := by
      ext y; simp
    rw [hfun, intervalIntegral.integral_add (hint0 x) (hint1 x), hflux0 x] at h1
    exact add_eq_left.mp h1
  rw [isLeadingOrderPulsatile_iff, isFirstOrderPulsatile_iff, hasChannelBCAndUnitFlux_iff]
  exact ⟨⟨fun x y hxy ↦ (hpde x y hxy).1, hwall0, hsym0, hflux0⟩,
    ⟨fun x y hxy ↦ (hpde x y hxy).2, hwall1, hsym1, hflux1⟩⟩

/-- Converse verification (`manuscript.tex:236-245`): solutions to `IsLeadingOrderPulsatile` and
`IsFirstOrderPulsatile` form a `perturbationSeries` whose pulsatile Darcy–Brinkman residuals are
$O(\delta^4)$ as $\delta \to 0$ and satisfy `HasChannelBCAndUnitFlux` for every $\delta$. -/
theorem perturbation_residual_isBigO_of_leading_and_firstOrder
    {M α lam Wo : ℝ} {H : ℝ → ℝ}
    {up0 up1 vp0 vp1 Pp0 Pp1 : ℝ → ℝ → ℂ}
    (hup0 : ∀ x y, (x, y) ∈ channelInterior H → ContDiffAt ℝ 2 (Function.uncurry up0) (x, y))
    (hup1 : ∀ x y, (x, y) ∈ channelInterior H → ContDiffAt ℝ 2 (Function.uncurry up1) (x, y))
    (hvp0 : ∀ x y, (x, y) ∈ channelInterior H → ContDiffAt ℝ 2 (Function.uncurry vp0) (x, y))
    (hvp1 : ∀ x y, (x, y) ∈ channelInterior H → ContDiffAt ℝ 2 (Function.uncurry vp1) (x, y))
    (hPp0 : ∀ x y, (x, y) ∈ channelInterior H → DifferentiableAt ℝ (Function.uncurry Pp0) (x, y))
    (hPp1 : ∀ x y, (x, y) ∈ channelInterior H → DifferentiableAt ℝ (Function.uncurry Pp1) (x, y))
    (haxis0 : ∀ x : ℝ, DifferentiableAt ℝ (fun y' ↦ up0 x y') 0)
    (haxis1 : ∀ x : ℝ, DifferentiableAt ℝ (fun y' ↦ up1 x y') 0)
    (hint0 : ∀ x : ℝ, IntervalIntegrable (up0 x) volume 0 (H x))
    (hint1 : ∀ x : ℝ, IntervalIntegrable (up1 x) volume 0 (H x))
    (h0 : IsLeadingOrderPulsatile M α Wo H up0 vp0 Pp0)
    (h1 : IsFirstOrderPulsatile M α lam Wo H up0 vp0 up1 vp1 Pp1) :
    (∀ x y : ℝ, (x, y) ∈ channelInterior H →
      (fun δ : ℝ ↦
        (M : ℂ) * (((δ ^ 2 : ℝ) : ℂ) * partialXX (perturbationSeries up0 up1 δ) x y +
            partialYY (perturbationSeries up0 up1 δ) x y) -
          xiParam α Wo ^ 2 * perturbationSeries up0 up1 δ x y -
          ((α ^ 2 : ℝ) : ℂ) * partialX (perturbationSeries Pp0 Pp1 δ) x y) =O[𝓝 (0 : ℝ)]
        (fun δ : ℝ ↦ δ ^ 4)) ∧
    (∀ x y : ℝ, (x, y) ∈ channelInterior H →
      (fun δ : ℝ ↦
        (M : ℂ) * (((δ ^ 4 : ℝ) : ℂ) * partialXX (perturbationSeries vp0 vp1 δ) x y +
            ((δ ^ 2 : ℝ) : ℂ) * partialYY (perturbationSeries vp0 vp1 δ) x y) -
          (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * ((δ ^ 2 : ℝ) : ℂ) *
            perturbationSeries vp0 vp1 δ x y -
          ((α ^ 2 : ℝ) : ℂ) * partialY (perturbationSeries Pp0 Pp1 δ) x y) =O[𝓝 (0 : ℝ)]
        (fun δ : ℝ ↦ δ ^ 4)) ∧
    (∀ x y : ℝ, (x, y) ∈ channelInterior H →
      (fun δ : ℝ ↦ partialX (perturbationSeries up0 up1 δ) x y +
        partialY (perturbationSeries vp0 vp1 δ) x y) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 4)) ∧
    (∀ δ : ℝ, HasChannelBCAndUnitFlux H
      (perturbationSeries up0 up1 δ) (perturbationSeries vp0 vp1 δ)) := by
  rw [isLeadingOrderPulsatile_iff, hasChannelBCAndUnitFlux_iff] at h0
  rw [isFirstOrderPulsatile_iff] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨hl1, _, _⟩ := h0.1 x y hxy
    obtain ⟨hf1, _, _⟩ := h1.1 x y hxy
    refine (isBigO_pow_four_mul_add_sq ((M : ℂ) * partialXX up1 x y) 0).congr'
      (Eventually.of_forall fun δ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    have hp := (perturbation_residual_poly (M := M) (α := α) (lam := lam) (Wo := Wo)
      (hup0 x y hxy) (hup1 x y hxy) (hvp0 x y hxy) (hvp1 x y hxy)
      (hPp0 x y hxy) (hPp1 x y hxy) (δ := δ)).1
    dsimp only
    rw [hp, show (M : ℂ) * partialYY up0 x y - xiParam α Wo ^ 2 * up0 x y -
        ((α ^ 2 : ℝ) : ℂ) * partialX Pp0 x y = 0 by linear_combination -hl1,
      sub_eq_zero.mpr hf1]
    simp only [mul_zero, add_zero, zero_add]
  · intro x y hxy
    obtain ⟨_, hl2, _⟩ := h0.1 x y hxy
    obtain ⟨_, hf2, _⟩ := h1.1 x y hxy
    set B2 := (M : ℂ) * (partialXX vp0 x y + partialYY vp1 x y) -
      (((α ^ 2 * lam ^ 2 : ℝ) : ℂ) + etaParam Wo ^ 2) * vp1 x y
    set B3 := (M : ℂ) * partialXX vp1 x y
    refine (isBigO_pow_four_mul_add_sq B2 B3).congr'
      (Eventually.of_forall fun δ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    have hp := (perturbation_residual_poly (M := M) (α := α) (lam := lam) (Wo := Wo)
      (hup0 x y hxy) (hup1 x y hxy) (hvp0 x y hxy) (hvp1 x y hxy)
      (hPp0 x y hxy) (hPp1 x y hxy) (δ := δ)).2.1
    dsimp only
    rw [hp, hl2, mul_zero, neg_zero, zero_add, sub_eq_zero.mpr hf2, mul_zero, zero_add]
    dsimp only [B2, B3]; push_cast; ring
  · intro x y hxy
    obtain ⟨_, _, hl3⟩ := h0.1 x y hxy
    obtain ⟨_, _, hf3⟩ := h1.1 x y hxy
    have hzero : ∀ δ : ℝ,
        partialX (perturbationSeries up0 up1 δ) x y +
          partialY (perturbationSeries vp0 vp1 δ) x y = 0 := fun δ ↦ by
      rw [(perturbation_residual_poly (M := M) (α := α) (lam := lam) (Wo := Wo)
        (hup0 x y hxy) (hup1 x y hxy) (hvp0 x y hxy) (hvp1 x y hxy)
        (hPp0 x y hxy) (hPp1 x y hxy) (δ := δ)).2.2, hl3, hf3, mul_zero, add_zero]
    simp_rw [hzero]
    exact Asymptotics.isBigO_zero _ _
  · intro δ
    rw [hasChannelBCAndUnitFlux_iff]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · simp only [perturbationSeries_apply, (h0.2.1 x).1, (h0.2.1 x).2,
        (h1.2.1 x).1, (h1.2.1 x).2, mul_zero, add_zero, and_self]
    · have hfun : (fun y' ↦ perturbationSeries up0 up1 δ x y') =
          fun y' ↦ up0 x y' + ((δ ^ 2 : ℝ) : ℂ) * up1 x y' := by
        ext y'; exact perturbationSeries_apply up0 up1 δ x y'
      have hd : deriv (fun y' ↦ up0 x y' + ((δ ^ 2 : ℝ) : ℂ) * up1 x y') 0 =
          deriv (fun y' ↦ up0 x y') 0 + ((δ ^ 2 : ℝ) : ℂ) * deriv (fun y' ↦ up1 x y') 0 :=
        ((haxis0 x).hasDerivAt.fun_add
          ((haxis1 x).hasDerivAt.const_mul ((δ ^ 2 : ℝ) : ℂ))).deriv
      rw [partialY_apply, hfun, hd, ← partialY_apply, ← partialY_apply,
        (h0.2.2.1 x).1, (h1.2.2.1 x).1, mul_zero, add_zero]
      simp [(h0.2.2.1 x).2, (h1.2.2.1 x).2]
    · have hfun : (fun y ↦ perturbationSeries up0 up1 δ x y) =
          fun y ↦ up0 x y + ((δ ^ 2 : ℝ) : ℂ) * up1 x y := by
        ext y; exact perturbationSeries_apply up0 up1 δ x y
      rw [hfun, intervalIntegral.integral_add (hint0 x) ((hint1 x).const_mul _),
        intervalIntegral.integral_const_mul, h0.2.2.2 x, h1.2.2.2 x, mul_zero, add_zero]

end Papers.arxiv_2510_08729

end
