module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Rafael López, "A Note on Helicoidal Singular Minimal
Surfaces", arXiv:2507.13669 (2025-07-18), https://arxiv.org/abs/2507.13669v1.
Original paper copyright (c) 2025 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
Papers/arxiv_2507_13669/README.md. -/

public import Papers.arxiv_2507_13669.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Differential Geometry of Helicoidal Surfaces

Extrinsic differential geometry of `Papers.arxiv_2507_13669.helicoidalParam x z h` computed
directly through `ParametricSurface`:

1. **Regularity and first derivatives**: `C²` smoothness (`contDiffAt_helicoidalParam`),
   coordinate tangents (`paramTangent_helicoidalParam_zero`, `paramTangent_helicoidalParam_one`),
   cross-product normal (`normalCross_helicoidalParam`), regularity equivalence
   $EG - F^2 = x^2 + h^2 x'^2 > 0$ (`normalCross_helicoidalParam_ne_zero_iff`), and unit normal
   (`unitNormal_helicoidalParam`).
2. **Fundamental forms and mean curvature**: first fundamental form coefficients $E, F, G$
   (`firstFundForm_helicoidalParam_*`), coordinate second partial derivatives
   (`paramSecondDeriv_helicoidalParam_*`), second fundamental form coefficients $e, f, g$
   (`secondFundFormMat_helicoidalParam_*`), and mean curvature `sumMeanCurvature_helicoidalParam`.
3. **Constructive turning-angle lift**: `turningAngle` and `exists_angle_of_unitSpeed` realizing
   $x'(s) = \cos \theta(s)$, $z'(s) = \sin \theta(s)$, and
   $\theta'(s) = x'(s) z''(s) - z'(s) x''(s)$ on any connected open interval $I$, yielding the
   angle-parametrized normal (`unitNormal_helicoidalParam_eq_angle`) and mean curvature
   (`sumMeanCurvature_helicoidalParam_eq_angle`).

## Main declarations

- `Papers.arxiv_2507_13669.contDiffAt_helicoidalParam`,
  `Papers.arxiv_2507_13669.normalCross_helicoidalParam`,
  `Papers.arxiv_2507_13669.unitNormal_helicoidalParam`.
- `Papers.arxiv_2507_13669.firstFundForm_helicoidalParam_zero_zero`,
  `Papers.arxiv_2507_13669.firstFundForm_helicoidalParam_zero_one`,
  `Papers.arxiv_2507_13669.firstFundForm_helicoidalParam_one_one`,
  `Papers.arxiv_2507_13669.firstFundForm_det_helicoidalParam`.
- `Papers.arxiv_2507_13669.secondFundFormMat_helicoidalParam_zero_zero`,
  `Papers.arxiv_2507_13669.secondFundFormMat_helicoidalParam_zero_one`,
  `Papers.arxiv_2507_13669.secondFundFormMat_helicoidalParam_one_one`.
- `Papers.arxiv_2507_13669.sumMeanCurvature_helicoidalParam`.
- `Papers.arxiv_2507_13669.turningAngle`,
  `Papers.arxiv_2507_13669.cos_turningAngle_eq_deriv`,
  `Papers.arxiv_2507_13669.sin_turningAngle_eq_deriv`,
  `Papers.arxiv_2507_13669.exists_angle_of_unitSpeed`,
  `Papers.arxiv_2507_13669.unitNormal_helicoidalParam_eq_angle`,
  `Papers.arxiv_2507_13669.sumMeanCurvature_helicoidalParam_eq_angle`.

## Source correspondence

Corresponds to Section 2 (lines 118–159) of
`helicoidal-singular-for-arxiv.tex`:
- Unit normal `\eqref{normal}`: `unitNormal_helicoidalParam`.
- First and second fundamental forms $E, F, G, e, f, g$ and regularity `\eqref{reg}`:
  `firstFundForm_helicoidalParam_*`, `firstFundForm_det_helicoidalParam`,
  `secondFundFormMat_helicoidalParam_*`.
- Mean curvature `\eqref{mean}`: `sumMeanCurvature_helicoidalParam`.
- Angle function `\eqref{arc}`, mean curvature `\eqref{mean2}`, and unit normal `\eqref{normal2}`:
  `turningAngle`, `exists_angle_of_unitSpeed`, `sumMeanCurvature_helicoidalParam_eq_angle`,
  `unitNormal_helicoidalParam_eq_angle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_13669

open Function Matrix MeasureTheory ParametricSurface Set WithLp
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Smoothness, coordinate tangents, and unit normal -/

section FirstOrder

private lemma helicoidalParam_eq_basis_sum (x z : ℝ → ℝ) (h : ℝ) :
    helicoidalParam x z h = fun q : ℝ² ↦
      (x (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 q) *
        Real.cos (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 q)) •
          EuclideanSpace.single (0 : Fin 3) 1 +
      (x (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 q) *
        Real.sin (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 q)) •
          EuclideanSpace.single (1 : Fin 3) 1 +
      (z (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 q) +
        h * PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 q) •
          EuclideanSpace.single (2 : Fin 3) 1 := by
  funext q
  ext k
  fin_cases k <;> simp [helicoidalParam_apply_zero, helicoidalParam_apply_one,
    helicoidalParam_apply_two]

private lemma hasFDerivAt_proj_comp {f : ℝ → ℝ} {f' : ℝ} (i : Fin 2) (p : ℝ²)
    (hf : HasDerivAt f f' (p i)) :
    HasFDerivAt (fun q : ℝ² ↦ f (q i))
      (f' • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i) p :=
  hf.comp_hasFDerivAt p
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt (x := p))

/-- If `x` and `z` are `C²` at `p 0`, then `helicoidalParam x z h` is `C²` at `p`. -/
theorem contDiffAt_helicoidalParam {x z : ℝ → ℝ} {h : ℝ} {p : ℝ²}
    (hx : ContDiffAt ℝ 2 x (p 0)) (hz : ContDiffAt ℝ 2 z (p 0)) :
    ContDiffAt ℝ 2 (helicoidalParam x z h) p := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hP0 : ContDiffAt ℝ 2 P0 p := (P0.contDiff (n := 2)).contDiffAt
  have hP1 : ContDiffAt ℝ 2 P1 p := (P1.contDiff (n := 2)).contDiffAt
  have hx0 : ContDiffAt ℝ 2 (fun q : ℝ² ↦ x (P0 q)) p := hx.comp p hP0
  have hz0 : ContDiffAt ℝ 2 (fun q : ℝ² ↦ z (P0 q)) p := hz.comp p hP0
  have hcos : ContDiffAt ℝ 2 (fun q : ℝ² ↦ Real.cos (P1 q)) p :=
    Real.contDiff_cos.contDiffAt.comp p hP1
  have hsin : ContDiffAt ℝ 2 (fun q : ℝ² ↦ Real.sin (P1 q)) p :=
    Real.contDiff_sin.contDiffAt.comp p hP1
  rw [helicoidalParam_eq_basis_sum]
  exact (((hx0.mul hcos).smul contDiffAt_const).add
    ((hx0.mul hsin).smul contDiffAt_const)).add
    ((hz0.add (contDiffAt_const.mul hP1)).smul contDiffAt_const)

/-- If `x` and `z` are `C²` on `I`, then `helicoidalParam x z h` is `C²` on `{p | p 0 ∈ I}`. -/
theorem contDiffOn_helicoidalParam {x z : ℝ → ℝ} {h : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hz : ContDiffOn ℝ 2 z I) :
    ContDiffOn ℝ 2 (helicoidalParam x z h) {p : ℝ² | p 0 ∈ I} := fun _p hp ↦
  (contDiffAt_helicoidalParam (hx.contDiffAt (hI.mem_nhds hp))
    (hz.contDiffAt (hI.mem_nhds hp))).contDiffWithinAt

/-- Fréchet derivative of `helicoidalParam x z h` at `p`. -/
theorem hasFDerivAt_helicoidalParam {x z : ℝ → ℝ} {h x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) :
    let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    let e0 : ℝ³ := EuclideanSpace.single 0 1
    let e1 : ℝ³ := EuclideanSpace.single 1 1
    let e2 : ℝ³ := EuclideanSpace.single 2 1
    HasFDerivAt (helicoidalParam x z h)
      ((((x' * Real.cos (p 1)) • P0 + (-x (p 0) * Real.sin (p 1)) • P1).smulRight e0 +
        ((x' * Real.sin (p 1)) • P0 + (x (p 0) * Real.cos (p 1)) • P1).smulRight e1) +
        (z' • P0 + h • P1).smulRight e2) p := by
  intro P0 P1 e0 e1 e2
  have hx0 := hasFDerivAt_proj_comp 0 p hx
  have hz0 := hasFDerivAt_proj_comp 0 p hz
  have hcos := hasFDerivAt_proj_comp 1 p (Real.hasDerivAt_cos (p 1))
  have hsin := hasFDerivAt_proj_comp 1 p (Real.hasDerivAt_sin (p 1))
  have hP1 : HasFDerivAt (fun q : ℝ² ↦ h * P1 q) (h • P1) p :=
    (P1.hasFDerivAt (x := p)).const_mul h
  have hc0 : HasFDerivAt (fun q : ℝ² ↦ x (P0 q) * Real.cos (P1 q))
      ((x' * Real.cos (p 1)) • P0 + (-x (p 0) * Real.sin (p 1)) • P1) p := by
    refine (hx0.mul hcos).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, P0, P1]
    ring
  have hc1 : HasFDerivAt (fun q : ℝ² ↦ x (P0 q) * Real.sin (P1 q))
      ((x' * Real.sin (p 1)) • P0 + (x (p 0) * Real.cos (p 1)) • P1) p := by
    refine (hx0.mul hsin).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, P0, P1]
    ring
  have hc2 := hz0.add hP1
  rw [helicoidalParam_eq_basis_sum]
  exact ((hc0.smul_const e0).add (hc1.smul_const e1)).add (hc2.smul_const e2)

/-- First coordinate tangent `Ψ_s(p)` of `helicoidalParam x z h`. -/
theorem paramTangent_helicoidalParam_zero {x z : ℝ → ℝ} {h x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) :
    paramTangent (helicoidalParam x z h) p 0 =
      toLp 2 ![x' * Real.cos (p 1), x' * Real.sin (p 1), z'] := by
  rw [paramTangent_def, (hasFDerivAt_helicoidalParam hx hz).fderiv]
  ext k
  fin_cases k <;> simp

/-- Second coordinate tangent `Ψ_t(p)` of `helicoidalParam x z h`. -/
theorem paramTangent_helicoidalParam_one {x z : ℝ → ℝ} {h x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) :
    paramTangent (helicoidalParam x z h) p 1 =
      toLp 2 ![-x (p 0) * Real.sin (p 1), x (p 0) * Real.cos (p 1), h] := by
  rw [paramTangent_def, (hasFDerivAt_helicoidalParam hx hz).fderiv]
  ext k
  fin_cases k <;> simp

/-- Cross-product normal `Ψ_s × Ψ_t` of `helicoidalParam x z h`. -/
theorem normalCross_helicoidalParam {x z : ℝ → ℝ} {h x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) :
    normalCross (helicoidalParam x z h) p =
      toLp 2 ![h * x' * Real.sin (p 1) - x (p 0) * z' * Real.cos (p 1),
        -h * x' * Real.cos (p 1) - x (p 0) * z' * Real.sin (p 1), x (p 0) * x'] := by
  rw [normalCross_def, paramTangent_helicoidalParam_zero hx hz,
    paramTangent_helicoidalParam_one hx hz]
  ext k
  fin_cases k <;> simp [cross_apply]
  · ring
  · ring
  · linear_combination (x (p 0) * x') * Real.cos_sq_add_sin_sq (p 1)

/-- Squared Euclidean norm of `normalCross (helicoidalParam x z h) p`. -/
theorem norm_sq_normalCross_helicoidalParam {x z : ℝ → ℝ} {h x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) :
    ‖normalCross (helicoidalParam x z h) p‖ ^ 2 =
      x (p 0) ^ 2 * (x' ^ 2 + z' ^ 2) + h ^ 2 * x' ^ 2 := by
  rw [normalCross_helicoidalParam hx hz, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have htrig := Real.cos_sq_add_sin_sq (p 1)
  calc
    (h * x' * Real.sin (p 1) - x (p 0) * z' * Real.cos (p 1)) ^ 2 +
        (-h * x' * Real.cos (p 1) - x (p 0) * z' * Real.sin (p 1)) ^ 2 +
        (x (p 0) * x') ^ 2
        = (h ^ 2 * x' ^ 2 + x (p 0) ^ 2 * z' ^ 2) *
            (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) + x (p 0) ^ 2 * x' ^ 2 := by ring
    _ = x (p 0) ^ 2 * (x' ^ 2 + z' ^ 2) + h ^ 2 * x' ^ 2 := by rw [htrig]; ring

/-- Squared norm of `normalCross` for a unit-speed profile curve (`x'^2 + z'^2 = 1`). -/
theorem norm_sq_normalCross_helicoidalParam_of_unitSpeed {x z : ℝ → ℝ} {h x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) (hus : x' ^ 2 + z' ^ 2 = 1) :
    ‖normalCross (helicoidalParam x z h) p‖ ^ 2 = x (p 0) ^ 2 + h ^ 2 * x' ^ 2 := by
  rw [norm_sq_normalCross_helicoidalParam hx hz, hus, mul_one]

/-- Norm of `normalCross` for a unit-speed profile curve (`\eqref{reg}`). -/
theorem norm_normalCross_helicoidalParam_of_unitSpeed {x z : ℝ → ℝ} {h x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) (hus : x' ^ 2 + z' ^ 2 = 1) :
    ‖normalCross (helicoidalParam x z h) p‖ = √(x (p 0) ^ 2 + h ^ 2 * x' ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_normalCross_helicoidalParam_of_unitSpeed hx hz hus]

/-- Regularity equivalence for a unit-speed helicoidal parametrization: `normalCross ≠ 0` if and
only if `0 < x (p 0) ^ 2 + h ^ 2 * x' ^ 2`. -/
theorem normalCross_helicoidalParam_ne_zero_iff {x z : ℝ → ℝ} {h x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) (hus : x' ^ 2 + z' ^ 2 = 1) :
    normalCross (helicoidalParam x z h) p ≠ 0 ↔ 0 < x (p 0) ^ 2 + h ^ 2 * x' ^ 2 := by
  rw [← norm_ne_zero_iff, ← sq_pos_iff,
    norm_sq_normalCross_helicoidalParam_of_unitSpeed hx hz hus]

/-- Unit normal of `helicoidalParam x z h` for a unit-speed profile curve. -/
theorem unitNormal_helicoidalParam {x z : ℝ → ℝ} {h x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) (hus : x' ^ 2 + z' ^ 2 = 1) :
    unitNormal (helicoidalParam x z h) p =
      (√(x (p 0) ^ 2 + h ^ 2 * x' ^ 2))⁻¹ •
        toLp 2 ![h * x' * Real.sin (p 1) - x (p 0) * z' * Real.cos (p 1),
          -h * x' * Real.cos (p 1) - x (p 0) * z' * Real.sin (p 1), x (p 0) * x'] := by
  rw [unitNormal_def, norm_normalCross_helicoidalParam_of_unitSpeed hx hz hus,
    normalCross_helicoidalParam hx hz]

end FirstOrder

/-! ### First and second fundamental forms and mean curvature -/

section FundamentalForms

/-- First fundamental form coefficient `E = x' ^ 2 + z' ^ 2`. -/
theorem firstFundForm_helicoidalParam_zero_zero {x z : ℝ → ℝ} {h x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) :
    firstFundForm (helicoidalParam x z h) p 0 0 = x' ^ 2 + z' ^ 2 := by
  rw [firstFundForm_apply, paramTangent_helicoidalParam_zero hx hz, PiLp.inner_apply,
    Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (x' ^ 2) * Real.cos_sq_add_sin_sq (p 1)

/-- First fundamental form coefficient `F = h * z'`. -/
theorem firstFundForm_helicoidalParam_zero_one {x z : ℝ → ℝ} {h x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) :
    firstFundForm (helicoidalParam x z h) p 0 1 = h * z' := by
  rw [firstFundForm_apply, paramTangent_helicoidalParam_zero hx hz,
    paramTangent_helicoidalParam_one hx hz, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- First fundamental form coefficient `G = x ^ 2 + h ^ 2`. -/
theorem firstFundForm_helicoidalParam_one_one {x z : ℝ → ℝ} {h x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) :
    firstFundForm (helicoidalParam x z h) p 1 1 = x (p 0) ^ 2 + h ^ 2 := by
  rw [firstFundForm_apply, paramTangent_helicoidalParam_one hx hz, PiLp.inner_apply,
    Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (x (p 0) ^ 2) * Real.cos_sq_add_sin_sq (p 1)

/-- First fundamental form determinant `E G - F² = x ^ 2 + h ^ 2 * x' ^ 2` for unit speed. -/
theorem firstFundForm_det_helicoidalParam {x z : ℝ → ℝ} {h x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) (hus : x' ^ 2 + z' ^ 2 = 1) :
    (firstFundForm (helicoidalParam x z h) p).det = x (p 0) ^ 2 + h ^ 2 * x' ^ 2 := by
  rw [firstFundForm_det_eq_norm_sq_normalCross,
    norm_sq_normalCross_helicoidalParam_of_unitSpeed hx hz hus]

private lemma contDiffAt_deriv_of_two {f : ℝ → ℝ} {s : ℝ} (hf : ContDiffAt ℝ 2 f s) :
    ContDiffAt ℝ 1 (deriv f) s := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) s := hf.fderiv_right (by norm_num)
  have heq : deriv f = fun u ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ f u) := rfl
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := 1)).contDiffAt.comp s hf1

private lemma hasDerivAt_deriv_of_two {f : ℝ → ℝ} {s : ℝ} (hf : ContDiffAt ℝ 2 f s) :
    HasDerivAt (deriv f) (deriv (deriv f) s) s :=
  ((contDiffAt_deriv_of_two hf).differentiableAt one_ne_zero).hasDerivAt

/-- Second coordinate partial derivative `Ψ_{ss}(p)` of `helicoidalParam x z h`. -/
theorem paramSecondDeriv_helicoidalParam_zero_zero {x z : ℝ → ℝ} {h : ℝ} {p : ℝ²}
    (hx : ContDiffAt ℝ 2 x (p 0)) (hz : ContDiffAt ℝ 2 z (p 0)) :
    paramSecondDeriv (helicoidalParam x z h) p 0 0 =
      toLp 2 ![deriv (deriv x) (p 0) * Real.cos (p 1),
        deriv (deriv x) (p 0) * Real.sin (p 1), deriv (deriv z) (p 0)] := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hx_ev : ∀ᶠ u in 𝓝 (p 0), DifferentiableAt ℝ x u :=
    (hx.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by norm_num)
  have hz_ev : ∀ᶠ u in 𝓝 (p 0), DifferentiableAt ℝ z u :=
    (hz.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by norm_num)
  have hev : (fun q : ℝ² ↦ paramTangent (helicoidalParam x z h) q 0) =ᶠ[𝓝 p]
      fun q : ℝ² ↦ (deriv x (P0 q) * Real.cos (P1 q)) • e0 +
        (deriv x (P0 q) * Real.sin (P1 q)) • e1 + (deriv z (P0 q)) • e2 := by
    filter_upwards [P0.continuous.continuousAt.eventually hx_ev,
      P0.continuous.continuousAt.eventually hz_ev] with q hxq hzq
    rw [paramTangent_helicoidalParam_zero hxq.hasDerivAt hzq.hasDerivAt]
    ext k
    fin_cases k <;> simp [P0, P1, e0, e1, e2]
  have hdx := hasFDerivAt_proj_comp 0 p (hasDerivAt_deriv_of_two hx)
  have hdz := hasFDerivAt_proj_comp 0 p (hasDerivAt_deriv_of_two hz)
  have hcos := hasFDerivAt_proj_comp 1 p (Real.hasDerivAt_cos (p 1))
  have hsin := hasFDerivAt_proj_comp 1 p (Real.hasDerivAt_sin (p 1))
  have h0 : HasFDerivAt (fun q : ℝ² ↦ deriv x (P0 q) * Real.cos (P1 q))
      ((deriv (deriv x) (p 0) * Real.cos (p 1)) • P0 +
        (-deriv x (p 0) * Real.sin (p 1)) • P1) p := by
    refine (hdx.mul hcos).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, P0, P1]
    ring
  have h1 : HasFDerivAt (fun q : ℝ² ↦ deriv x (P0 q) * Real.sin (P1 q))
      ((deriv (deriv x) (p 0) * Real.sin (p 1)) • P0 +
        (deriv x (p 0) * Real.cos (p 1)) • P1) p := by
    refine (hdx.mul hsin).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, P0, P1]
    ring
  have hd := ((h0.smul_const e0).add (h1.smul_const e1)).add (hdz.smul_const e2)
  rw [paramSecondDeriv_def, (hd.congr_of_eventuallyEq hev).fderiv]
  ext k
  fin_cases k <;> simp [P0, P1, e0, e1, e2]

private lemma hasFDerivAt_paramTangent_helicoidalParam_one {x z : ℝ → ℝ} {h : ℝ} {p : ℝ²}
    (hx : ContDiffAt ℝ 2 x (p 0)) (hz : ContDiffAt ℝ 2 z (p 0)) :
    let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    let e0 : ℝ³ := EuclideanSpace.single 0 1
    let e1 : ℝ³ := EuclideanSpace.single 1 1
    HasFDerivAt (fun q : ℝ² ↦ paramTangent (helicoidalParam x z h) q 1)
      ((((-deriv x (p 0) * Real.sin (p 1)) • P0 +
          (-x (p 0) * Real.cos (p 1)) • P1).smulRight e0 +
        ((deriv x (p 0) * Real.cos (p 1)) • P0 +
          (-x (p 0) * Real.sin (p 1)) • P1).smulRight e1) +
        (0 : ℝ² →L[ℝ] ℝ³)) p := by
  intro P0 P1 e0 e1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hx_ev : ∀ᶠ u in 𝓝 (p 0), DifferentiableAt ℝ x u :=
    (hx.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by norm_num)
  have hz_ev : ∀ᶠ u in 𝓝 (p 0), DifferentiableAt ℝ z u :=
    (hz.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by norm_num)
  have hev : (fun q : ℝ² ↦ paramTangent (helicoidalParam x z h) q 1) =ᶠ[𝓝 p]
      fun q : ℝ² ↦ (-x (P0 q) * Real.sin (P1 q)) • e0 +
        (x (P0 q) * Real.cos (P1 q)) • e1 + h • e2 := by
    filter_upwards [P0.continuous.continuousAt.eventually hx_ev,
      P0.continuous.continuousAt.eventually hz_ev] with q hxq hzq
    rw [paramTangent_helicoidalParam_one hxq.hasDerivAt hzq.hasDerivAt]
    ext k
    fin_cases k <;> simp [P0, P1, e0, e1, e2]
  have hx0 := hasFDerivAt_proj_comp 0 p (hx.differentiableAt (by norm_num)).hasDerivAt
  have hcos := hasFDerivAt_proj_comp 1 p (Real.hasDerivAt_cos (p 1))
  have hsin := hasFDerivAt_proj_comp 1 p (Real.hasDerivAt_sin (p 1))
  have h0 : HasFDerivAt (fun q : ℝ² ↦ -x (P0 q) * Real.sin (P1 q))
      ((-deriv x (p 0) * Real.sin (p 1)) • P0 + (-x (p 0) * Real.cos (p 1)) • P1) p := by
    refine (hx0.neg.mul hsin).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.neg_apply, neg_apply, P0, P1]
    ring
  have h1 : HasFDerivAt (fun q : ℝ² ↦ x (P0 q) * Real.cos (P1 q))
      ((deriv x (p 0) * Real.cos (p 1)) • P0 + (-x (p 0) * Real.sin (p 1)) • P1) p := by
    refine (hx0.mul hcos).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, P0, P1]
    ring
  have hd := ((h0.smul_const e0).add (h1.smul_const e1)).add (hasFDerivAt_const (h • e2) p)
  exact hd.congr_of_eventuallyEq hev

/-- Mixed second coordinate partial derivative `Ψ_{st}(p) = Ψ_{ts}(p)` of
`helicoidalParam x z h`. -/
theorem paramSecondDeriv_helicoidalParam_zero_one {x z : ℝ → ℝ} {h : ℝ} {p : ℝ²}
    (hx : ContDiffAt ℝ 2 x (p 0)) (hz : ContDiffAt ℝ 2 z (p 0)) :
    paramSecondDeriv (helicoidalParam x z h) p 0 1 =
      toLp 2 ![-deriv x (p 0) * Real.sin (p 1), deriv x (p 0) * Real.cos (p 1), 0] := by
  rw [paramSecondDeriv_def, (hasFDerivAt_paramTangent_helicoidalParam_one hx hz).fderiv]
  ext k
  fin_cases k <;> simp

/-- Second coordinate partial derivative `Ψ_{tt}(p)` of `helicoidalParam x z h`. -/
theorem paramSecondDeriv_helicoidalParam_one_one {x z : ℝ → ℝ} {h : ℝ} {p : ℝ²}
    (hx : ContDiffAt ℝ 2 x (p 0)) (hz : ContDiffAt ℝ 2 z (p 0)) :
    paramSecondDeriv (helicoidalParam x z h) p 1 1 =
      toLp 2 ![-x (p 0) * Real.cos (p 1), -x (p 0) * Real.sin (p 1), 0] := by
  rw [paramSecondDeriv_def, (hasFDerivAt_paramTangent_helicoidalParam_one hx hz).fderiv]
  ext k
  fin_cases k <;> simp

private lemma inner_unitNormal_helicoidalParam {x z : ℝ → ℝ} {h : ℝ} {p : ℝ²}
    (hx : ContDiffAt ℝ 2 x (p 0)) (hz : ContDiffAt ℝ 2 z (p 0))
    (hus : deriv x (p 0) ^ 2 + deriv z (p 0) ^ 2 = 1) (w : ℝ³) :
    inner ℝ w (unitNormal (helicoidalParam x z h) p) =
      (w 0 * (h * deriv x (p 0) * Real.sin (p 1) - x (p 0) * deriv z (p 0) * Real.cos (p 1)) +
        w 1 * (-h * deriv x (p 0) * Real.cos (p 1) - x (p 0) * deriv z (p 0) * Real.sin (p 1)) +
        w 2 * (x (p 0) * deriv x (p 0))) /
        √(x (p 0) ^ 2 + h ^ 2 * deriv x (p 0) ^ 2) := by
  have hxd := (hx.differentiableAt (by norm_num)).hasDerivAt
  have hzd := (hz.differentiableAt (by norm_num)).hasDerivAt
  rw [unitNormal_helicoidalParam hxd hzd hus, real_inner_smul_right, PiLp.inner_apply,
    Fin.sum_univ_three, inv_mul_eq_div]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_comm (w _)]

/-- Second fundamental form coefficient `e = ⟨Ψ_{ss}, N⟩`. -/
theorem secondFundFormMat_helicoidalParam_zero_zero {x z : ℝ → ℝ} {h : ℝ} {p : ℝ²}
    (hx : ContDiffAt ℝ 2 x (p 0)) (hz : ContDiffAt ℝ 2 z (p 0))
    (hus : deriv x (p 0) ^ 2 + deriv z (p 0) ^ 2 = 1) :
    secondFundFormMat (helicoidalParam x z h) p 0 0 =
      (x (p 0) * (deriv (deriv z) (p 0) * deriv x (p 0) -
          deriv z (p 0) * deriv (deriv x) (p 0))) /
        √(x (p 0) ^ 2 + h ^ 2 * deriv x (p 0) ^ 2) := by
  rw [secondFundFormMat_apply, paramSecondDeriv_helicoidalParam_zero_zero hx hz,
    inner_unitNormal_helicoidalParam hx hz hus]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination -(x (p 0) * deriv z (p 0) * deriv (deriv x) (p 0)) *
    Real.cos_sq_add_sin_sq (p 1)

/-- Second fundamental form coefficient `f = ⟨Ψ_{st}, N⟩`. -/
theorem secondFundFormMat_helicoidalParam_zero_one {x z : ℝ → ℝ} {h : ℝ} {p : ℝ²}
    (hx : ContDiffAt ℝ 2 x (p 0)) (hz : ContDiffAt ℝ 2 z (p 0))
    (hus : deriv x (p 0) ^ 2 + deriv z (p 0) ^ 2 = 1) :
    secondFundFormMat (helicoidalParam x z h) p 0 1 =
      -(h * deriv x (p 0) ^ 2) / √(x (p 0) ^ 2 + h ^ 2 * deriv x (p 0) ^ 2) := by
  rw [secondFundFormMat_apply, paramSecondDeriv_helicoidalParam_zero_one hx hz,
    inner_unitNormal_helicoidalParam hx hz hus]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination -(h * deriv x (p 0) ^ 2) * Real.cos_sq_add_sin_sq (p 1)

/-- Second fundamental form coefficient `g = ⟨Ψ_{tt}, N⟩`. -/
theorem secondFundFormMat_helicoidalParam_one_one {x z : ℝ → ℝ} {h : ℝ} {p : ℝ²}
    (hx : ContDiffAt ℝ 2 x (p 0)) (hz : ContDiffAt ℝ 2 z (p 0))
    (hus : deriv x (p 0) ^ 2 + deriv z (p 0) ^ 2 = 1) :
    secondFundFormMat (helicoidalParam x z h) p 1 1 =
      (x (p 0) ^ 2 * deriv z (p 0)) / √(x (p 0) ^ 2 + h ^ 2 * deriv x (p 0) ^ 2) := by
  rw [secondFundFormMat_apply, paramSecondDeriv_helicoidalParam_one_one hx hz,
    inner_unitNormal_helicoidalParam hx hz hus]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination (x (p 0) ^ 2 * deriv z (p 0)) * Real.cos_sq_add_sin_sq (p 1)

/-- **Mean curvature formula for a helicoidal surface.** For a `C²` unit-speed profile curve
`(x, 0, z)` at a regular point (`0 < x² + h² x'²`),
`H = ((x' z'' - z' x'') (x³ + h² x) + z' (2 h² x'² + x²)) / (√(x² + h² x'²))³`. -/
theorem sumMeanCurvature_helicoidalParam {x z : ℝ → ℝ} {h : ℝ} {p : ℝ²}
    (hx : ContDiffAt ℝ 2 x (p 0)) (hz : ContDiffAt ℝ 2 z (p 0))
    (hus : deriv x (p 0) ^ 2 + deriv z (p 0) ^ 2 = 1)
    (hreg : 0 < x (p 0) ^ 2 + h ^ 2 * deriv x (p 0) ^ 2) :
    sumMeanCurvature (helicoidalParam x z h) p =
      ((deriv x (p 0) * deriv (deriv z) (p 0) - deriv z (p 0) * deriv (deriv x) (p 0)) *
          (x (p 0) ^ 3 + h ^ 2 * x (p 0)) +
        deriv z (p 0) * (2 * h ^ 2 * deriv x (p 0) ^ 2 + x (p 0) ^ 2)) /
        (√(x (p 0) ^ 2 + h ^ 2 * deriv x (p 0) ^ 2)) ^ 3 := by
  have hxd := (hx.differentiableAt (by norm_num)).hasDerivAt
  have hzd := (hz.differentiableAt (by norm_num)).hasDerivAt
  have hnc : normalCross (helicoidalParam x z h) p ≠ 0 :=
    (normalCross_helicoidalParam_ne_zero_iff hxd hzd hus).mpr hreg
  have hσ := contDiffAt_helicoidalParam (h := h) hx hz
  rw [sumMeanCurvature_eq_div_symm hσ hnc]
  dsimp only
  rw [firstFundForm_helicoidalParam_zero_zero hxd hzd, hus,
    firstFundForm_helicoidalParam_zero_one hxd hzd,
    firstFundForm_helicoidalParam_one_one hxd hzd,
    secondFundFormMat_helicoidalParam_zero_zero hx hz hus,
    secondFundFormMat_helicoidalParam_zero_one hx hz hus,
    secondFundFormMat_helicoidalParam_one_one hx hz hus]
  have hD_ne : x (p 0) ^ 2 + h ^ 2 * deriv x (p 0) ^ 2 ≠ 0 := hreg.ne'
  have hS_ne : √(x (p 0) ^ 2 + h ^ 2 * deriv x (p 0) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hreg).ne'
  have hS2 : √(x (p 0) ^ 2 + deriv x (p 0) ^ 2 * h ^ 2) ^ 2 =
      x (p 0) ^ 2 + deriv x (p 0) ^ 2 * h ^ 2 := Real.sq_sqrt (by positivity)
  have hden : 1 * (x (p 0) ^ 2 + h ^ 2) - (h * deriv z (p 0)) ^ 2 =
      x (p 0) ^ 2 + h ^ 2 * deriv x (p 0) ^ 2 := by
    linear_combination -(h ^ 2) * hus
  rw [hden]
  field_simp [hD_ne, hS_ne]
  have hpow3 : ∀ a : ℝ, a ^ 3 = a ^ 2 * a := fun a ↦ by ring
  rw [hpow3 (√(x (p 0) ^ 2 + deriv x (p 0) ^ 2 * h ^ 2)), hS2]
  ring

end FundamentalForms

/-! ### Constructive turning angle lift `\eqref{arc}`, `\eqref{mean2}`, and `\eqref{normal2}` -/

section TurningAngle

/-- Constructive tangent angle function `\theta(s)` based at `s₀` for a `C²` unit-speed
planar curve `(x, z)`:
`\theta(s) = \arg(x'(s₀) + i z'(s₀)) + \int_{s₀}^s (x' z'' - z' x'')`. -/
def turningAngle (x z : ℝ → ℝ) (s₀ s : ℝ) : ℝ :=
  Complex.arg ⟨deriv x s₀, deriv z s₀⟩ +
    ∫ u in s₀..s, (deriv x u * deriv (deriv z) u - deriv z u * deriv (deriv x) u)

/-- Unfolding identity for `Papers.arxiv_2507_13669.turningAngle` at the base point `s₀`. -/
theorem turningAngle_self (x z : ℝ → ℝ) (s₀ : ℝ) :
    turningAngle x z s₀ s₀ = Complex.arg ⟨deriv x s₀, deriv z s₀⟩ := by
  simp [turningAngle]

/-- Derivative of `turningAngle x z s₀` equals the signed curvature `x' z'' - z' x''` on `I`. -/
theorem hasDerivAt_turningAngle {x z : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) (hx : ContDiffOn ℝ 2 x I) (hz : ContDiffOn ℝ 2 z I)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) :
    HasDerivAt (turningAngle x z s₀)
      (deriv x s * deriv (deriv z) s - deriv z s * deriv (deriv x) s) s := by
  let κ : ℝ → ℝ := fun u ↦ deriv x u * deriv (deriv z) u - deriv z u * deriv (deriv x) u
  have hκ_at : ∀ u ∈ I, ContinuousAt κ u := fun u hu ↦ by
    have hxu := hx.contDiffAt (hI.mem_nhds hu)
    have hzu := hz.contDiffAt (hI.mem_nhds hu)
    have hdx_c := (contDiffAt_deriv_of_two hxu).continuousAt
    have hdz_c := (contDiffAt_deriv_of_two hzu).continuousAt
    have hddx_c :=
      ((contDiffAt_deriv_of_two hxu).fderiv_right (m := 0) (by norm_num)).continuousAt
    have hddz_c :=
      ((contDiffAt_deriv_of_two hzu).fderiv_right (m := 0) (by norm_num)).continuousAt
    have hddx_eq : deriv (deriv x) = fun t ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
        (fderiv ℝ (deriv x) t) := rfl
    have hddz_eq : deriv (deriv z) = fun t ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
        (fderiv ℝ (deriv z) t) := rfl
    rw [show κ = fun t ↦ deriv x t * deriv (deriv z) t - deriv z t * deriv (deriv x) t from rfl]
    refine (hdx_c.mul ?_).sub (hdz_c.mul ?_)
    · rw [hddz_eq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp hddz_c
    · rw [hddx_eq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp hddx_c
  have huicc : uIcc s₀ s ⊆ I := hIc.ordConnected.uIcc_subset hs₀ hs
  have hκ_int : IntervalIntegrable κ volume s₀ s :=
    (ContinuousOn.intervalIntegrable fun u hu ↦ (hκ_at u (huicc hu)).continuousWithinAt)
  have hint : HasDerivAt (fun t ↦ ∫ u in s₀..t, κ u) (κ s) s :=
    intervalIntegral.integral_hasDerivAt_right hκ_int
      (ContinuousAt.stronglyMeasurableAtFilter hI hκ_at s hs) (hκ_at s hs)
  exact hint.const_add (Complex.arg ⟨deriv x s₀, deriv z s₀⟩)

private lemma turningAngle_cos_sin_eq_deriv {x z : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) (hx : ContDiffOn ℝ 2 x I) (hz : ContDiffOn ℝ 2 z I)
    (hus : ∀ u ∈ I, deriv x u ^ 2 + deriv z u ^ 2 = 1)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    ∀ s ∈ I, deriv x s = Real.cos (turningAngle x z s₀ s) ∧
      deriv z s = Real.sin (turningAngle x z s₀ s) := by
  let θ := turningAngle x z s₀
  let g : ℝ → ℝ := fun s ↦ deriv x s * Real.cos (θ s) + deriv z s * Real.sin (θ s)
  have hg_deriv : ∀ s ∈ I, HasDerivAt g 0 s := fun s hs ↦ by
    have hxs := hx.contDiffAt (hI.mem_nhds hs)
    have hzs := hz.contDiffAt (hI.mem_nhds hs)
    have hdx := hasDerivAt_deriv_of_two hxs
    have hdz := hasDerivAt_deriv_of_two hzs
    have hθ := hasDerivAt_turningAngle hI hIc hx hz hs₀ hs
    have hus_eq : (fun u ↦ deriv x u ^ 2 + deriv z u ^ 2) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
      Filter.Eventually.mono (hI.mem_nhds hs) hus
    have hd_us : HasDerivAt (fun u ↦ deriv x u ^ 2 + deriv z u ^ 2) 0 s :=
      (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hus_eq
    have hd_us' : HasDerivAt (fun u ↦ deriv x u ^ 2 + deriv z u ^ 2)
        (2 * (deriv x s * deriv (deriv x) s + deriv z s * deriv (deriv z) s)) s := by
      convert (hdx.pow 2).add (hdz.pow 2) using 1
      ring
    have horth : deriv x s * deriv (deriv x) s + deriv z s * deriv (deriv z) s = 0 := by
      have h0 := hd_us.unique hd_us'
      linarith
    have hcomp := (hdx.mul (Real.hasDerivAt_cos (θ s) |>.comp s hθ)).add
      (hdz.mul (Real.hasDerivAt_sin (θ s) |>.comp s hθ))
    refine hcomp.congr_deriv ?_
    change deriv (deriv x) s * Real.cos (θ s) +
        deriv x s * (-Real.sin (θ s) *
          (deriv x s * deriv (deriv z) s - deriv z s * deriv (deriv x) s)) +
        (deriv (deriv z) s * Real.sin (θ s) +
        deriv z s * (Real.cos (θ s) *
          (deriv x s * deriv (deriv z) s - deriv z s * deriv (deriv x) s))) = 0
    have huss := hus s hs
    linear_combination
      (Real.cos (θ s) * deriv (deriv x) s + Real.sin (θ s) * deriv (deriv z) s) * (-huss) +
      (Real.cos (θ s) * deriv x s + Real.sin (θ s) * deriv z s) * horth
  have hg_diff : DifferentiableOn ℝ g I :=
    fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt
  have hg_zero : I.EqOn (deriv g) 0 := fun s hs ↦ (hg_deriv s hs).deriv
  have hg_const : ∀ s ∈ I, g s = g s₀ := fun s hs ↦
    hI.is_const_of_deriv_eq_zero hIc hg_diff hg_zero hs hs₀
  have hc0 : (⟨deriv x s₀, deriv z s₀⟩ : ℂ) ≠ 0 := by
    intro h0
    have hx0 : deriv x s₀ = 0 := congrArg Complex.re h0
    have hz0 : deriv z s₀ = 0 := congrArg Complex.im h0
    have h1 := hus s₀ hs₀
    rw [hx0, hz0] at h1
    norm_num at h1
  have hnorm0 : ‖(⟨deriv x s₀, deriv z s₀⟩ : ℂ)‖ = 1 := by
    refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow]
    simpa [sq] using hus s₀ hs₀
  have hcos0 : Real.cos (θ s₀) = deriv x s₀ := by
    dsimp [θ]
    rw [turningAngle_self, Complex.cos_arg hc0, hnorm0, div_one]
  have hsin0 : Real.sin (θ s₀) = deriv z s₀ := by
    dsimp [θ]
    rw [turningAngle_self, Complex.sin_arg, hnorm0, div_one]
  have hg0 : g s₀ = 1 := by
    dsimp [g]
    rw [hcos0, hsin0]
    simpa [sq] using hus s₀ hs₀
  intro s hs
  have hgs : g s = 1 := (hg_const s hs).trans hg0
  have hsq : (deriv x s - Real.cos (θ s)) ^ 2 + (deriv z s - Real.sin (θ s)) ^ 2 = 0 := by
    linear_combination (hus s hs) + (Real.cos_sq_add_sin_sq (θ s)) - 2 * hgs
  have hx_eq : deriv x s - Real.cos (θ s) = 0 := by
    nlinarith [sq_nonneg (deriv x s - Real.cos (θ s)), sq_nonneg (deriv z s - Real.sin (θ s))]
  have hz_eq : deriv z s - Real.sin (θ s) = 0 := by
    nlinarith [sq_nonneg (deriv x s - Real.cos (θ s)), sq_nonneg (deriv z s - Real.sin (θ s))]
  exact ⟨sub_eq_zero.mp hx_eq, sub_eq_zero.mp hz_eq⟩

/-- On a connected open interval `I`, `deriv x s = Real.cos (turningAngle x z s₀ s)`. -/
theorem cos_turningAngle_eq_deriv {x z : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) (hx : ContDiffOn ℝ 2 x I) (hz : ContDiffOn ℝ 2 z I)
    (hus : ∀ u ∈ I, deriv x u ^ 2 + deriv z u ^ 2 = 1)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) :
    Real.cos (turningAngle x z s₀ s) = deriv x s :=
  (turningAngle_cos_sin_eq_deriv hI hIc hx hz hus hs₀ s hs).1.symm

/-- On a connected open interval `I`, `deriv z s = Real.sin (turningAngle x z s₀ s)`. -/
theorem sin_turningAngle_eq_deriv {x z : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) (hx : ContDiffOn ℝ 2 x I) (hz : ContDiffOn ℝ 2 z I)
    (hus : ∀ u ∈ I, deriv x u ^ 2 + deriv z u ^ 2 = 1)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) :
    Real.sin (turningAngle x z s₀ s) = deriv z s :=
  (turningAngle_cos_sin_eq_deriv hI hIc hx hz hus hs₀ s hs).2.symm

/-- **Existence of turning angle function.** Every `C²` unit-speed planar curve `(x, z)` on a
nonempty connected open interval `I` admits a `C¹` turning angle `θ : ℝ → ℝ` with
`x'(s) = cos θ(s)`, `z'(s) = sin θ(s)`, and `θ'(s) = x'(s) z''(s) - z'(s) x''(s)` on `I`. -/
theorem exists_angle_of_unitSpeed {x z : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) (hIne : I.Nonempty) (hx : ContDiffOn ℝ 2 x I)
    (hz : ContDiffOn ℝ 2 z I) (hus : ∀ s ∈ I, deriv x s ^ 2 + deriv z s ^ 2 = 1) :
    ∃ θ : ℝ → ℝ, ∀ s ∈ I,
      HasDerivAt θ (deriv x s * deriv (deriv z) s - deriv z s * deriv (deriv x) s) s ∧
        deriv x s = Real.cos (θ s) ∧ deriv z s = Real.sin (θ s) := by
  obtain ⟨s₀, hs₀⟩ := hIne
  refine ⟨turningAngle x z s₀, fun s hs ↦ ?_⟩
  exact ⟨hasDerivAt_turningAngle hI hIc hx hz hs₀ hs,
    (cos_turningAngle_eq_deriv hI hIc hx hz hus hs₀ hs).symm,
    (sin_turningAngle_eq_deriv hI hIc hx hz hus hs₀ hs).symm⟩

/-- Angle-function expression for `unitNormal (helicoidalParam x z h) p`. -/
theorem unitNormal_helicoidalParam_eq_angle {x z θ : ℝ → ℝ} {h : ℝ} {p : ℝ²}
    (hx : DifferentiableAt ℝ x (p 0)) (hz : DifferentiableAt ℝ z (p 0))
    (hxθ : deriv x (p 0) = Real.cos (θ (p 0)))
    (hzθ : deriv z (p 0) = Real.sin (θ (p 0))) :
    unitNormal (helicoidalParam x z h) p =
      (√(x (p 0) ^ 2 + h ^ 2 * Real.cos (θ (p 0)) ^ 2))⁻¹ •
        toLp 2 ![h * Real.cos (θ (p 0)) * Real.sin (p 1) -
            x (p 0) * Real.sin (θ (p 0)) * Real.cos (p 1),
          -h * Real.cos (θ (p 0)) * Real.cos (p 1) -
            x (p 0) * Real.sin (θ (p 0)) * Real.sin (p 1),
          x (p 0) * Real.cos (θ (p 0))] := by
  have hus : deriv x (p 0) ^ 2 + deriv z (p 0) ^ 2 = 1 := by
    rw [hxθ, hzθ, Real.cos_sq_add_sin_sq]
  rw [unitNormal_helicoidalParam hx.hasDerivAt hz.hasDerivAt hus, hxθ, hzθ]

/-- Angle-function expression for `sumMeanCurvature (helicoidalParam x z h) p`. -/
theorem sumMeanCurvature_helicoidalParam_eq_angle {x z θ : ℝ → ℝ} {h : ℝ} {p : ℝ²}
    (hx : ContDiffAt ℝ 2 x (p 0)) (hz : ContDiffAt ℝ 2 z (p 0))
    (hxθ : deriv x (p 0) = Real.cos (θ (p 0)))
    (hzθ : deriv z (p 0) = Real.sin (θ (p 0)))
    (hθ' : deriv θ (p 0) = deriv x (p 0) * deriv (deriv z) (p 0) -
      deriv z (p 0) * deriv (deriv x) (p 0))
    (hreg : 0 < x (p 0) ^ 2 + h ^ 2 * Real.cos (θ (p 0)) ^ 2) :
    sumMeanCurvature (helicoidalParam x z h) p =
      (x (p 0) * (x (p 0) ^ 2 + h ^ 2) * deriv θ (p 0) +
          Real.sin (θ (p 0)) * (x (p 0) ^ 2 + 2 * h ^ 2 * Real.cos (θ (p 0)) ^ 2)) /
        (√(x (p 0) ^ 2 + h ^ 2 * Real.cos (θ (p 0)) ^ 2)) ^ 3 := by
  have hus : deriv x (p 0) ^ 2 + deriv z (p 0) ^ 2 = 1 := by
    rw [hxθ, hzθ, Real.cos_sq_add_sin_sq]
  have hreg' : 0 < x (p 0) ^ 2 + h ^ 2 * deriv x (p 0) ^ 2 := by
    rwa [hxθ]
  rw [sumMeanCurvature_helicoidalParam hx hz hus hreg', ← hθ', hxθ, hzθ]
  ring

end TurningAngle

end

end Papers.arxiv_2507_13669
