module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipan Wang, Tianxiang Zhu, Tianyu Jia,
   Yibo Lin, Runsheng Wang, and Ru Huang,
   "ATMPlace: Analytical Thermo-Mechanical-Aware Placement Framework for 2.5D-IC",
   arXiv:2511.17319 (v1), https://arxiv.org/abs/2511.17319v1.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2511_17319.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact Warpage Model and Thermo-Mechanical Plate Analysis (`arXiv:2511.17319`)

Self-contained formalization of the mechanical warpage models in Sections II-B and III-C of
Q. Wang et al., *ATMPlace: Analytical Thermo-Mechanical-Aware Placement Framework for 2.5D-IC*:

1. **Three-layer beam warpage analytical model**: flexural rigidity `beamFlexuralRigidity`,
   effective compliance `beamCompliance`, inner and outer radial displacements `beamDispInner` and
   `beamDispOuter`, derivatives through order four, the fourth-order beam ODE
   `D₁''''(r) - k ^ 2 * D₁''(r) = -k ^ 2 * C`, nonnegativity on `[0, l₁]`, and `C¹` continuity
   at `r = l₁`.
2. **Biharmonic plate equation**: coordinate partial derivatives `partial2D` on
   `EuclideanSpace ℝ (Fin 2)` via Fréchet derivatives, `laplacian2D`, `biharmonic2D`,
   `IsBiharmonicThermalPlateSolution`, affine and quadratic dome kernel modes, and an exact
   quartic radial inhomogeneous thermal plate solution.
3. **Local compact warpage field**: `localWarpage`, square completion, exact global minimum and
   unique-minimizer characterization, global convexity (and strict convexity for nonzero decay
   parameters), partial derivatives with respect to `(x, y)` and `(xi, yi)`, and even symmetry
   under zero linear coupling.
4. **Total compact warpage field**: shared-`Tref` (`compactWarpageField`) and per-chiplet
   (`compactWarpageFieldHetero`) formulations, factorized form, exact gradients with respect to
   chiplet coordinates `(xi j, yi j)` and evaluation point `(x, y)`, bias invariance and `|α|`
   scaling of peak-to-valley warpage over finite grids, and exact parameter counts (`4 * N + 3`
   and `5 * N + 2`, flagging the printed `5 * N + 3` discrepancy).

## Main declarations

* `ChipletPlacement.beamFlexuralRigidity`, `ChipletPlacement.beamCompliance`,
  `ChipletPlacement.beamDispInner`, `ChipletPlacement.beamDispInnerDeriv`,
  `ChipletPlacement.beamDispInnerDeriv2`, `ChipletPlacement.beamDispInnerDeriv3`,
  `ChipletPlacement.beamDispInnerDeriv4`, `ChipletPlacement.beamDispOuter`,
  `ChipletPlacement.beamDispInner_ode4`, `ChipletPlacement.beamDispInnerDeriv2_nonneg_on_Icc`,
  `ChipletPlacement.beamDispInnerDeriv_nonneg_on_Icc`,
  `ChipletPlacement.beamDispInner_nonneg_on_Icc`, `ChipletPlacement.beamDispOuter_at_l₁`,
  `ChipletPlacement.hasDerivAt_beamDispOuter_at_l₁`.
* `ChipletPlacement.partial2D`, `ChipletPlacement.laplacian2D`, `ChipletPlacement.biharmonic2D`,
  `ChipletPlacement.IsBiharmonicThermalPlateSolution`, `ChipletPlacement.laplacian2D_affine`,
  `ChipletPlacement.biharmonic2D_affine`, `ChipletPlacement.laplacian2D_quad_radial`,
  `ChipletPlacement.biharmonic2D_quad_radial`,
  `ChipletPlacement.isBiharmonicThermalPlateSolution_quartic_radial`.
* `ChipletPlacement.localWarpage`, `ChipletPlacement.localWarpage_complete_square`,
  `ChipletPlacement.localWarpage_ge_min`, `ChipletPlacement.localWarpage_at_minimizer`,
  `ChipletPlacement.localWarpage_eq_min_iff`, `ChipletPlacement.convexOn_localWarpage`,
  `ChipletPlacement.hasDerivAt_localWarpage_x`, `ChipletPlacement.hasDerivAt_localWarpage_y`,
  `ChipletPlacement.hasDerivAt_localWarpage_xi`, `ChipletPlacement.hasDerivAt_localWarpage_yi`,
  `ChipletPlacement.localWarpage_symm_of_zero_lam`.
* `ChipletPlacement.compactWarpageField`, `ChipletPlacement.compactWarpageFieldHetero`,
  `ChipletPlacement.compactWarpageField_eq_factorized`,
  `ChipletPlacement.compactWarpageField_eq_hetero_const`,
  `ChipletPlacement.hasDerivAt_compactWarpageField_xi`,
  `ChipletPlacement.hasDerivAt_compactWarpageField_yi`,
  `ChipletPlacement.warpage_peakToValley_indep_bias`,
  `ChipletPlacement.warpage_peakToValley_scale`,
  `ChipletPlacement.compactWarpageField_param_count`,
  `ChipletPlacement.compactWarpageFieldHetero_param_count`,
  `ChipletPlacement.compactWarpageFieldHetero_param_count_ne_erratum`.

## Source correspondence

* `Doc/prelim.tex` (Section II-B, lines 48–60):
  - `\label{equ:warpage}`: `ChipletPlacement.partial2D`, `ChipletPlacement.laplacian2D`,
    `ChipletPlacement.biharmonic2D`, `ChipletPlacement.IsBiharmonicThermalPlateSolution`,
    `ChipletPlacement.isBiharmonicThermalPlateSolution_quartic_radial`.
  - Peak-to-valley warpage metric (lines 56–57):
    `ChipletPlacement.warpage_peakToValley_indep_bias`,
    `ChipletPlacement.warpage_peakToValley_scale`.
* `Doc/algo.tex` (Section III-C,
  lines 77–111):
  - Three-layer beam model (lines 81–86): `ChipletPlacement.beamFlexuralRigidity`,
    `ChipletPlacement.beamCompliance`, `ChipletPlacement.beamDispInner`,
    `ChipletPlacement.beamDispOuter`, `ChipletPlacement.beamDispInner_ode4`,
    `ChipletPlacement.beamDispInner_nonneg_on_Icc`,
    `ChipletPlacement.hasDerivAt_beamDispOuter_at_l₁`.
  - Local warpage `\label{eq:w_local}` (lines 89–96): `ChipletPlacement.localWarpage` and its
    convexity, minimizer, derivative, and symmetry lemmas.
  - Total compact warpage `\label{eq:warpage_compact}` (lines 100–110):
    `ChipletPlacement.compactWarpageField`, `ChipletPlacement.compactWarpageFieldHetero`,
    gradient lemmas, and parameter-count theorems.

## Formalization Notes

In `Doc/algo.tex` (Section III-C):
1. Equation `\label{eq:warpage_compact}` (lines 101–103) uses a shared global reference
   temperature `T_ref`, giving `4 * N + 3` learnable parameters, whereas line 105 and line 108
   use per-chiplet `T_{ref,i}` with parameter set `γ = {α, b, {k_{x,i}, k_{y,i}, λ_i, c_i,
   T_{ref,i}}_{i=1}^N}`, giving `5 * N + 2` parameters as stated on line 108.
2. Line 110 states `5N + 3` learnable parameters for this heterogeneous model; this off-by-one
   parameter-count discrepancy (`5 * N + 2 ≠ 5 * N + 3`) is established by
   `ChipletPlacement.compactWarpageFieldHetero_param_count_ne_erratum`.
-/

@[expose] public section

noncomputable section

namespace ChipletPlacement

/-! ### 1. Three-Layer Beam Warpage Analytical Model -/

section BeamModel

/-- Flexural rigidity `D = E * t ^ 3 / (12 * (1 - ν))` of a homogeneous elastic layer with Young's
modulus `E`, thickness `t`, and Poisson's ratio `ν`. -/
def beamFlexuralRigidity (E t ν : ℝ) : ℝ :=
  E * t ^ 3 / (12 * (1 - ν))

/-- Definitional expansion of `ChipletPlacement.beamFlexuralRigidity`. -/
theorem beamFlexuralRigidity_def (E t ν : ℝ) :
    beamFlexuralRigidity E t ν = E * t ^ 3 / (12 * (1 - ν)) := rfl

/-- Positivity of flexural rigidity for positive modulus, positive thickness, and `ν < 1`. -/
theorem beamFlexuralRigidity_pos {E t ν : ℝ} (hE : 0 < E) (ht : 0 < t) (hν : ν < 1) :
    0 < beamFlexuralRigidity E t ν := by
  rw [beamFlexuralRigidity_def]
  have h1 : 0 < 1 - ν := sub_pos.mpr hν
  positivity

/-- Nonnegativity of flexural rigidity for nonnegative modulus and thickness and `ν < 1`. -/
theorem beamFlexuralRigidity_nonneg {E t ν : ℝ} (hE : 0 ≤ E) (ht : 0 ≤ t) (hν : ν < 1) :
    0 ≤ beamFlexuralRigidity E t ν := by
  rw [beamFlexuralRigidity_def]
  have h1 : 0 < 1 - ν := sub_pos.mpr hν
  positivity

/-- Effective axial/bending compliance parameter
`λ = (1 - ν₁) / (E₁ * t₁) + (1 - ν₃) / (E₃ * t₃) + t ^ 2 / (4 * D)` for a three-layer stack. -/
def beamCompliance (E₁ t₁ ν₁ E₃ t₃ ν₃ t D : ℝ) : ℝ :=
  (1 - ν₁) / (E₁ * t₁) + (1 - ν₃) / (E₃ * t₃) + t ^ 2 / (4 * D)

/-- Definitional expansion of `ChipletPlacement.beamCompliance`. -/
theorem beamCompliance_def (E₁ t₁ ν₁ E₃ t₃ ν₃ t D : ℝ) :
    beamCompliance E₁ t₁ ν₁ E₃ t₃ ν₃ t D =
      (1 - ν₁) / (E₁ * t₁) + (1 - ν₃) / (E₃ * t₃) + t ^ 2 / (4 * D) := rfl

/-- Positivity of `beamCompliance` under physical material and geometric positivity assumptions. -/
theorem beamCompliance_pos {E₁ t₁ ν₁ E₃ t₃ ν₃ t D : ℝ}
    (hE₁ : 0 < E₁) (ht₁ : 0 < t₁) (hν₁ : ν₁ < 1)
    (hE₃ : 0 < E₃) (ht₃ : 0 < t₃) (hν₃ : ν₃ < 1) (hD : 0 < D) :
    0 < beamCompliance E₁ t₁ ν₁ E₃ t₃ ν₃ t D := by
  rw [beamCompliance_def]
  have h1 : 0 < 1 - ν₁ := sub_pos.mpr hν₁
  have h3 : 0 < 1 - ν₃ := sub_pos.mpr hν₃
  positivity

/-- Inner-region vertical beam displacement `D₁^z(r)` for `0 ≤ r ≤ l₁`:
`(t * dAlpha * dT / (2 * lam * D)) * ((1 / 2) * r ^ 2 - (cosh (k * r) - 1) / (k ^ 2 * cosh kl₁))`.
-/
def beamDispInner (t dAlpha dT lam D k l₁ r : ℝ) : ℝ :=
  (t * dAlpha * dT / (2 * lam * D)) *
    ((1 / 2 : ℝ) * r ^ 2 - (Real.cosh (k * r) - 1) / (k ^ 2 * Real.cosh (k * l₁)))

/-- Definitional expansion of `ChipletPlacement.beamDispInner`. -/
theorem beamDispInner_def (t dAlpha dT lam D k l₁ r : ℝ) :
    beamDispInner t dAlpha dT lam D k l₁ r =
      (t * dAlpha * dT / (2 * lam * D)) *
        ((1 / 2 : ℝ) * r ^ 2 - (Real.cosh (k * r) - 1) / (k ^ 2 * Real.cosh (k * l₁))) := rfl

/-- First radial derivative `D₁^{z'}(r)` of the inner beam displacement. -/
def beamDispInnerDeriv (t dAlpha dT lam D k l₁ r : ℝ) : ℝ :=
  (t * dAlpha * dT / (2 * lam * D)) * (r - Real.sinh (k * r) / (k * Real.cosh (k * l₁)))

/-- Definitional expansion of `ChipletPlacement.beamDispInnerDeriv`. -/
theorem beamDispInnerDeriv_def (t dAlpha dT lam D k l₁ r : ℝ) :
    beamDispInnerDeriv t dAlpha dT lam D k l₁ r =
      (t * dAlpha * dT / (2 * lam * D)) * (r - Real.sinh (k * r) / (k * Real.cosh (k * l₁))) :=
  rfl

/-- Second radial derivative `D₁^{z''}(r)` of the inner beam displacement. -/
def beamDispInnerDeriv2 (t dAlpha dT lam D k l₁ r : ℝ) : ℝ :=
  (t * dAlpha * dT / (2 * lam * D)) * (1 - Real.cosh (k * r) / Real.cosh (k * l₁))

/-- Definitional expansion of `ChipletPlacement.beamDispInnerDeriv2`. -/
theorem beamDispInnerDeriv2_def (t dAlpha dT lam D k l₁ r : ℝ) :
    beamDispInnerDeriv2 t dAlpha dT lam D k l₁ r =
      (t * dAlpha * dT / (2 * lam * D)) * (1 - Real.cosh (k * r) / Real.cosh (k * l₁)) := rfl

/-- Third radial derivative `D₁^{z'''}(r)` of the inner beam displacement. -/
def beamDispInnerDeriv3 (t dAlpha dT lam D k l₁ r : ℝ) : ℝ :=
  -(t * dAlpha * dT / (2 * lam * D)) * (k * Real.sinh (k * r) / Real.cosh (k * l₁))

/-- Definitional expansion of `ChipletPlacement.beamDispInnerDeriv3`. -/
theorem beamDispInnerDeriv3_def (t dAlpha dT lam D k l₁ r : ℝ) :
    beamDispInnerDeriv3 t dAlpha dT lam D k l₁ r =
      -(t * dAlpha * dT / (2 * lam * D)) * (k * Real.sinh (k * r) / Real.cosh (k * l₁)) := rfl

/-- Fourth radial derivative `D₁^{z''''}(r)` of the inner beam displacement. -/
def beamDispInnerDeriv4 (t dAlpha dT lam D k l₁ r : ℝ) : ℝ :=
  -(t * dAlpha * dT / (2 * lam * D)) * (k ^ 2 * Real.cosh (k * r) / Real.cosh (k * l₁))

/-- Definitional expansion of `ChipletPlacement.beamDispInnerDeriv4`. -/
theorem beamDispInnerDeriv4_def (t dAlpha dT lam D k l₁ r : ℝ) :
    beamDispInnerDeriv4 t dAlpha dT lam D k l₁ r =
      -(t * dAlpha * dT / (2 * lam * D)) * (k ^ 2 * Real.cosh (k * r) / Real.cosh (k * l₁)) :=
  rfl

/-- Outer-region vertical beam displacement `D₂^z(r)` for `l₁ ≤ r ≤ l₂`:
`D₁^z(l₁) + D₁^{z'}(l₁) * (r - l₁) - (1 / 2) * ν₃ * D₁^{z''}(0) * (r - l₁) ^ 2`. -/
def beamDispOuter (t dAlpha dT lam D k l₁ ν₃ r : ℝ) : ℝ :=
  beamDispInner t dAlpha dT lam D k l₁ l₁ +
    beamDispInnerDeriv t dAlpha dT lam D k l₁ l₁ * (r - l₁) -
    (1 / 2 : ℝ) * ν₃ * beamDispInnerDeriv2 t dAlpha dT lam D k l₁ 0 * (r - l₁) ^ 2

/-- Definitional expansion of `ChipletPlacement.beamDispOuter`. -/
theorem beamDispOuter_def (t dAlpha dT lam D k l₁ ν₃ r : ℝ) :
    beamDispOuter t dAlpha dT lam D k l₁ ν₃ r =
      beamDispInner t dAlpha dT lam D k l₁ l₁ +
        beamDispInnerDeriv t dAlpha dT lam D k l₁ l₁ * (r - l₁) -
        (1 / 2 : ℝ) * ν₃ * beamDispInnerDeriv2 t dAlpha dT lam D k l₁ 0 * (r - l₁) ^ 2 := rfl

/-- Inner beam displacement vanishes at the origin `r = 0`. -/
@[simp]
theorem beamDispInner_zero (t dAlpha dT lam D k l₁ : ℝ) :
    beamDispInner t dAlpha dT lam D k l₁ 0 = 0 := by
  simp [beamDispInner_def]

/-- Inner beam displacement is an even function of `r`. -/
@[simp]
theorem beamDispInner_neg (t dAlpha dT lam D k l₁ r : ℝ) :
    beamDispInner t dAlpha dT lam D k l₁ (-r) = beamDispInner t dAlpha dT lam D k l₁ r := by
  simp [beamDispInner_def]

/-- First derivative of the inner beam displacement vanishes at the origin `r = 0`. -/
@[simp]
theorem beamDispInnerDeriv_zero (t dAlpha dT lam D k l₁ : ℝ) :
    beamDispInnerDeriv t dAlpha dT lam D k l₁ 0 = 0 := by
  simp [beamDispInnerDeriv_def]

/-- First derivative of the inner beam displacement is an odd function of `r`. -/
@[simp]
theorem beamDispInnerDeriv_neg (t dAlpha dT lam D k l₁ r : ℝ) :
    beamDispInnerDeriv t dAlpha dT lam D k l₁ (-r) =
      -beamDispInnerDeriv t dAlpha dT lam D k l₁ r := by
  simp only [beamDispInnerDeriv_def, mul_neg, Real.sinh_neg, neg_div]
  ring

/-- Second derivative of the inner beam displacement is an even function of `r`. -/
@[simp]
theorem beamDispInnerDeriv2_neg (t dAlpha dT lam D k l₁ r : ℝ) :
    beamDispInnerDeriv2 t dAlpha dT lam D k l₁ (-r) =
      beamDispInnerDeriv2 t dAlpha dT lam D k l₁ r := by
  simp [beamDispInnerDeriv2_def]

/-- Second derivative (bending curvature) of the inner beam displacement vanishes at `r = l₁`. -/
@[simp]
theorem beamDispInnerDeriv2_at_endpoint (t dAlpha dT lam D k l₁ : ℝ) :
    beamDispInnerDeriv2 t dAlpha dT lam D k l₁ l₁ = 0 := by
  have hcosh : Real.cosh (k * l₁) ≠ 0 := (Real.cosh_pos (k * l₁)).ne'
  simp [beamDispInnerDeriv2_def, div_self hcosh]

/-- Third derivative of the inner beam displacement vanishes at the origin `r = 0`. -/
@[simp]
theorem beamDispInnerDeriv3_zero (t dAlpha dT lam D k l₁ : ℝ) :
    beamDispInnerDeriv3 t dAlpha dT lam D k l₁ 0 = 0 := by
  simp [beamDispInnerDeriv3_def]

/-- Third derivative of the inner beam displacement is an odd function of `r`. -/
@[simp]
theorem beamDispInnerDeriv3_neg (t dAlpha dT lam D k l₁ r : ℝ) :
    beamDispInnerDeriv3 t dAlpha dT lam D k l₁ (-r) =
      -beamDispInnerDeriv3 t dAlpha dT lam D k l₁ r := by
  simp only [beamDispInnerDeriv3_def, mul_neg, Real.sinh_neg, neg_div]

/-- Fourth derivative of the inner beam displacement is an even function of `r`. -/
@[simp]
theorem beamDispInnerDeriv4_neg (t dAlpha dT lam D k l₁ r : ℝ) :
    beamDispInnerDeriv4 t dAlpha dT lam D k l₁ (-r) =
      beamDispInnerDeriv4 t dAlpha dT lam D k l₁ r := by
  simp [beamDispInnerDeriv4_def]

/-- Exact first derivative of `beamDispInner` with respect to `r`. -/
theorem hasDerivAt_beamDispInner (t dAlpha dT lam D k l₁ r : ℝ) :
    HasDerivAt (beamDispInner t dAlpha dT lam D k l₁)
      (beamDispInnerDeriv t dAlpha dT lam D k l₁ r) r := by
  change HasDerivAt (fun x ↦ (t * dAlpha * dT / (2 * lam * D)) *
    ((1 / 2 : ℝ) * x ^ 2 - (Real.cosh (k * x) - 1) / (k ^ 2 * Real.cosh (k * l₁)))) _ r
  have hsq : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * x ^ 2) r r := by
    convert ((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)) using 1; ring
  have hcosh : HasDerivAt (fun x ↦ (Real.cosh (k * x) - 1) / (k ^ 2 * Real.cosh (k * l₁)))
      (Real.sinh (k * r) * k / (k ^ 2 * Real.cosh (k * l₁))) r :=
    (((Real.hasDerivAt_cosh (k * r)).comp r (hasDerivAt_const_mul k)).sub_const 1).div_const _
  convert (hsq.fun_sub hcosh).const_mul (t * dAlpha * dT / (2 * lam * D)) using 1
  rw [beamDispInnerDeriv_def]; congr 1
  by_cases hk : k = 0
  · subst hk; simp
  · have hcosh_ne : Real.cosh (k * l₁) ≠ 0 := (Real.cosh_pos (k * l₁)).ne'; field_simp

/-- Exact second derivative of `beamDispInner` (derivative of `beamDispInnerDeriv`) for `k ≠ 0`. -/
theorem hasDerivAt_beamDispInnerDeriv (t dAlpha dT lam D k l₁ r : ℝ) (hk : k ≠ 0) :
    HasDerivAt (beamDispInnerDeriv t dAlpha dT lam D k l₁)
      (beamDispInnerDeriv2 t dAlpha dT lam D k l₁ r) r := by
  change HasDerivAt (fun x ↦ (t * dAlpha * dT / (2 * lam * D)) *
    (x - Real.sinh (k * x) / (k * Real.cosh (k * l₁)))) _ r
  have hsinh : HasDerivAt (fun x ↦ Real.sinh (k * x) / (k * Real.cosh (k * l₁)))
      (Real.cosh (k * r) * k / (k * Real.cosh (k * l₁))) r :=
    ((Real.hasDerivAt_sinh (k * r)).comp r (hasDerivAt_const_mul k)).div_const _
  convert ((hasDerivAt_id' r).fun_sub hsinh).const_mul (t * dAlpha * dT / (2 * lam * D)) using 1
  rw [beamDispInnerDeriv2_def]
  have hcosh_ne : Real.cosh (k * l₁) ≠ 0 := (Real.cosh_pos (k * l₁)).ne'; field_simp

/-- Exact third derivative of `beamDispInner` (derivative of `beamDispInnerDeriv2`). -/
theorem hasDerivAt_beamDispInnerDeriv2 (t dAlpha dT lam D k l₁ r : ℝ) :
    HasDerivAt (beamDispInnerDeriv2 t dAlpha dT lam D k l₁)
      (beamDispInnerDeriv3 t dAlpha dT lam D k l₁ r) r := by
  change HasDerivAt (fun x ↦ (t * dAlpha * dT / (2 * lam * D)) *
    (1 - Real.cosh (k * x) / Real.cosh (k * l₁))) _ r
  have hc : HasDerivAt (fun x ↦ Real.cosh (k * x) / Real.cosh (k * l₁))
      (Real.sinh (k * r) * k / Real.cosh (k * l₁)) r :=
    ((Real.hasDerivAt_cosh (k * r)).comp r (hasDerivAt_const_mul k)).div_const _
  convert (hc.const_sub 1).const_mul (t * dAlpha * dT / (2 * lam * D)) using 1
  rw [beamDispInnerDeriv3_def]; ring

/-- Exact fourth derivative of `beamDispInner` (derivative of `beamDispInnerDeriv3`). -/
theorem hasDerivAt_beamDispInnerDeriv3 (t dAlpha dT lam D k l₁ r : ℝ) :
    HasDerivAt (beamDispInnerDeriv3 t dAlpha dT lam D k l₁)
      (beamDispInnerDeriv4 t dAlpha dT lam D k l₁ r) r := by
  change HasDerivAt (fun x ↦ -(t * dAlpha * dT / (2 * lam * D)) *
    (k * Real.sinh (k * x) / Real.cosh (k * l₁))) _ r
  have hs : HasDerivAt (fun x ↦ k * Real.sinh (k * x) / Real.cosh (k * l₁))
      (k * (Real.cosh (k * r) * k) / Real.cosh (k * l₁)) r :=
    (((Real.hasDerivAt_sinh (k * r)).comp r (hasDerivAt_const_mul k)).const_mul k).div_const _
  convert hs.const_mul (-(t * dAlpha * dT / (2 * lam * D))) using 1
  rw [beamDispInnerDeriv4_def]; ring

/-- First iterated derivative of `beamDispInner` equals `beamDispInnerDeriv`. -/
theorem iteratedDeriv_one_beamDispInner (t dAlpha dT lam D k l₁ r : ℝ) :
    iteratedDeriv 1 (beamDispInner t dAlpha dT lam D k l₁) r =
      beamDispInnerDeriv t dAlpha dT lam D k l₁ r := by
  rw [iteratedDeriv_one]
  exact (hasDerivAt_beamDispInner t dAlpha dT lam D k l₁ r).deriv

/-- Second iterated derivative of `beamDispInner` equals `beamDispInnerDeriv2` for `k ≠ 0`. -/
theorem iteratedDeriv_two_beamDispInner (t dAlpha dT lam D k l₁ r : ℝ) (hk : k ≠ 0) :
    iteratedDeriv 2 (beamDispInner t dAlpha dT lam D k l₁) r =
      beamDispInnerDeriv2 t dAlpha dT lam D k l₁ r := by
  have h1 : iteratedDeriv 1 (beamDispInner t dAlpha dT lam D k l₁) =
      beamDispInnerDeriv t dAlpha dT lam D k l₁ :=
    funext fun x ↦ iteratedDeriv_one_beamDispInner t dAlpha dT lam D k l₁ x
  rw [iteratedDeriv_succ, h1]
  exact (hasDerivAt_beamDispInnerDeriv t dAlpha dT lam D k l₁ r hk).deriv

/-- Third iterated derivative of `beamDispInner` equals `beamDispInnerDeriv3` for `k ≠ 0`. -/
theorem iteratedDeriv_three_beamDispInner (t dAlpha dT lam D k l₁ r : ℝ) (hk : k ≠ 0) :
    iteratedDeriv 3 (beamDispInner t dAlpha dT lam D k l₁) r =
      beamDispInnerDeriv3 t dAlpha dT lam D k l₁ r := by
  have h2 : iteratedDeriv 2 (beamDispInner t dAlpha dT lam D k l₁) =
      beamDispInnerDeriv2 t dAlpha dT lam D k l₁ :=
    funext fun x ↦ iteratedDeriv_two_beamDispInner t dAlpha dT lam D k l₁ x hk
  rw [iteratedDeriv_succ, h2]
  exact (hasDerivAt_beamDispInnerDeriv2 t dAlpha dT lam D k l₁ r).deriv

/-- Fourth iterated derivative of `beamDispInner` equals `beamDispInnerDeriv4` for `k ≠ 0`. -/
theorem iteratedDeriv_four_beamDispInner (t dAlpha dT lam D k l₁ r : ℝ) (hk : k ≠ 0) :
    iteratedDeriv 4 (beamDispInner t dAlpha dT lam D k l₁) r =
      beamDispInnerDeriv4 t dAlpha dT lam D k l₁ r := by
  have h3 : iteratedDeriv 3 (beamDispInner t dAlpha dT lam D k l₁) =
      beamDispInnerDeriv3 t dAlpha dT lam D k l₁ :=
    funext fun x ↦ iteratedDeriv_three_beamDispInner t dAlpha dT lam D k l₁ x hk
  rw [iteratedDeriv_succ, h3]
  exact (hasDerivAt_beamDispInnerDeriv3 t dAlpha dT lam D k l₁ r).deriv

/-- Algebraic fourth-order beam differential relation between `beamDispInnerDeriv4` and
`beamDispInnerDeriv2`. -/
theorem beamDispInnerDeriv4_sub_sq_mul_deriv2 (t dAlpha dT lam D k l₁ r : ℝ) :
    beamDispInnerDeriv4 t dAlpha dT lam D k l₁ r -
      k ^ 2 * beamDispInnerDeriv2 t dAlpha dT lam D k l₁ r =
      -k ^ 2 * (t * dAlpha * dT / (2 * lam * D)) := by
  have hcosh : Real.cosh (k * l₁) ≠ 0 := (Real.cosh_pos (k * l₁)).ne'
  rw [beamDispInnerDeriv4_def, beamDispInnerDeriv2_def]
  field_simp
  ring

/-- The inner beam displacement `D₁^z` satisfies the fourth-order differential equation
`D₁''''(r) - k ^ 2 * D₁''(r) = -k ^ 2 * (t * dAlpha * dT / (2 * lam * D))` for `k ≠ 0`. -/
theorem beamDispInner_ode4 (t dAlpha dT lam D k l₁ r : ℝ) (hk : k ≠ 0) :
    iteratedDeriv 4 (beamDispInner t dAlpha dT lam D k l₁) r -
      k ^ 2 * iteratedDeriv 2 (beamDispInner t dAlpha dT lam D k l₁) r =
      -k ^ 2 * (t * dAlpha * dT / (2 * lam * D)) := by
  rw [iteratedDeriv_four_beamDispInner t dAlpha dT lam D k l₁ r hk,
    iteratedDeriv_two_beamDispInner t dAlpha dT lam D k l₁ r hk]
  exact beamDispInnerDeriv4_sub_sq_mul_deriv2 t dAlpha dT lam D k l₁ r

/-- Nonnegativity of `D₁''(r)` on `[0, l₁]` when `0 ≤ t * dAlpha * dT / (2 * lam * D)` and
`0 < k`. -/
theorem beamDispInnerDeriv2_nonneg_on_Icc {t dAlpha dT lam D k l₁ r : ℝ}
    (hC : 0 ≤ t * dAlpha * dT / (2 * lam * D)) (hk : 0 < k) (hr : r ∈ Set.Icc 0 l₁) :
    0 ≤ beamDispInnerDeriv2 t dAlpha dT lam D k l₁ r := by
  rw [beamDispInnerDeriv2_def]
  have hkr : 0 ≤ k * r := mul_nonneg hk.le hr.1
  have hkl : 0 ≤ k * l₁ := mul_nonneg hk.le (hr.1.trans hr.2)
  have hle : Real.cosh (k * r) ≤ Real.cosh (k * l₁) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hkr, abs_of_nonneg hkl]
    exact mul_le_mul_of_nonneg_left hr.2 hk.le
  have hdiv : Real.cosh (k * r) / Real.cosh (k * l₁) ≤ 1 :=
    (div_le_one (Real.cosh_pos (k * l₁))).mpr hle
  exact mul_nonneg hC (sub_nonneg.mpr hdiv)

private lemma nonneg_on_Icc_of_zero_and_deriv_nonneg {f f' : ℝ → ℝ} {l₁ r : ℝ}
    (hf0 : f 0 = 0) (hf_deriv : ∀ x, HasDerivAt f (f' x) x)
    (hf'_nonneg : ∀ x ∈ Set.Icc 0 l₁, 0 ≤ f' x) (hr : r ∈ Set.Icc 0 l₁) :
    0 ≤ f r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · exact hf0.ge
  · have hcont : ContinuousOn f (Set.Icc 0 r) :=
      fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo 0 r, HasDerivAt f (f' x) x := fun x _ ↦ hf_deriv x
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hr_pos hcont hdiff
    have hc_Icc : c ∈ Set.Icc 0 l₁ := ⟨hc_mem.1.le, hc_mem.2.le.trans hr.2⟩
    have hc_nonneg : 0 ≤ f' c := hf'_nonneg c hc_Icc
    have hr_sub : 0 < r - 0 := sub_pos.mpr hr_pos
    have hmul : 0 ≤ (f r - f 0) / (r - 0) * (r - 0) :=
      mul_nonneg (hc_eq.symm ▸ hc_nonneg) hr_sub.le
    rw [div_mul_cancel₀ _ hr_sub.ne', hf0, sub_zero] at hmul
    exact hmul

/-- Nonnegativity of the first derivative `D₁'(r)` on `[0, l₁]` when
`0 ≤ t * dAlpha * dT / (2 * lam * D)` and `0 < k`. -/
theorem beamDispInnerDeriv_nonneg_on_Icc {t dAlpha dT lam D k l₁ r : ℝ}
    (hC : 0 ≤ t * dAlpha * dT / (2 * lam * D)) (hk : 0 < k) (hr : r ∈ Set.Icc 0 l₁) :
    0 ≤ beamDispInnerDeriv t dAlpha dT lam D k l₁ r :=
  nonneg_on_Icc_of_zero_and_deriv_nonneg
    (beamDispInnerDeriv_zero t dAlpha dT lam D k l₁)
    (fun x ↦ hasDerivAt_beamDispInnerDeriv t dAlpha dT lam D k l₁ x hk.ne')
    (fun _ hx ↦ beamDispInnerDeriv2_nonneg_on_Icc hC hk hx)
    hr

/-- Nonnegativity of the inner beam displacement `D₁(r)` on `[0, l₁]` when
`0 ≤ t * dAlpha * dT / (2 * lam * D)` and `0 < k`. -/
theorem beamDispInner_nonneg_on_Icc {t dAlpha dT lam D k l₁ r : ℝ}
    (hC : 0 ≤ t * dAlpha * dT / (2 * lam * D)) (hk : 0 < k) (hr : r ∈ Set.Icc 0 l₁) :
    0 ≤ beamDispInner t dAlpha dT lam D k l₁ r :=
  nonneg_on_Icc_of_zero_and_deriv_nonneg
    (beamDispInner_zero t dAlpha dT lam D k l₁)
    (fun x ↦ hasDerivAt_beamDispInner t dAlpha dT lam D k l₁ x)
    (fun _ hx ↦ beamDispInnerDeriv_nonneg_on_Icc hC hk hx)
    hr

/-- Interface value continuity `D₂(l₁) = D₁(l₁)` at `r = l₁`. -/
@[simp]
theorem beamDispOuter_at_l₁ (t dAlpha dT lam D k l₁ ν₃ : ℝ) :
    beamDispOuter t dAlpha dT lam D k l₁ ν₃ l₁ =
      beamDispInner t dAlpha dT lam D k l₁ l₁ := by
  simp [beamDispOuter_def]

/-- Exact radial derivative of the outer beam displacement `D₂(r)`. -/
theorem hasDerivAt_beamDispOuter (t dAlpha dT lam D k l₁ ν₃ r : ℝ) :
    HasDerivAt (beamDispOuter t dAlpha dT lam D k l₁ ν₃)
      (beamDispInnerDeriv t dAlpha dT lam D k l₁ l₁ -
        ν₃ * beamDispInnerDeriv2 t dAlpha dT lam D k l₁ 0 * (r - l₁)) r := by
  have hsub : HasDerivAt (fun x ↦ x - l₁) 1 r := (hasDerivAt_id' r).sub_const l₁
  have hlin : HasDerivAt (fun x ↦ beamDispInnerDeriv t dAlpha dT lam D k l₁ l₁ * (x - l₁))
      (beamDispInnerDeriv t dAlpha dT lam D k l₁ l₁) r := by
    simpa only [mul_one] using hsub.const_mul (beamDispInnerDeriv t dAlpha dT lam D k l₁ l₁)
  have hquad : HasDerivAt
      (fun x ↦ (1 / 2 : ℝ) * ν₃ * beamDispInnerDeriv2 t dAlpha dT lam D k l₁ 0 * (x - l₁) ^ 2)
      (ν₃ * beamDispInnerDeriv2 t dAlpha dT lam D k l₁ 0 * (r - l₁)) r := by
    have hp : HasDerivAt (fun x ↦ (x - l₁) ^ 2) (2 * (r - l₁) ^ (2 - 1) * 1) r :=
      hsub.fun_pow 2
    convert hp.const_mul ((1 / 2 : ℝ) * ν₃ * beamDispInnerDeriv2 t dAlpha dT lam D k l₁ 0) using 1
    ring
  exact (hlin.const_add (beamDispInner t dAlpha dT lam D k l₁ l₁)).fun_sub hquad

/-- `C¹` slope matching `D₂'(l₁) = D₁'(l₁)` at the interface `r = l₁`. -/
theorem hasDerivAt_beamDispOuter_at_l₁ (t dAlpha dT lam D k l₁ ν₃ : ℝ) :
    HasDerivAt (beamDispOuter t dAlpha dT lam D k l₁ ν₃)
      (beamDispInnerDeriv t dAlpha dT lam D k l₁ l₁) l₁ := by
  simpa only [sub_self, mul_zero, sub_zero] using
    hasDerivAt_beamDispOuter t dAlpha dT lam D k l₁ ν₃ l₁

end BeamModel

/-! ### 2. Biharmonic Plate Equation -/

section BiharmonicPlate

/-- `j`-th coordinate partial derivative of a scalar field `u : EuclideanSpace ℝ (Fin 2) → ℝ`
at `x`, defined via the Fréchet derivative `fderiv ℝ u x (EuclideanSpace.single j 1)`. -/
def partial2D (j : Fin 2) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single j 1)

/-- Definitional expansion of `ChipletPlacement.partial2D`. -/
theorem partial2D_def (j : Fin 2) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    partial2D j u = fun x ↦ fderiv ℝ u x (EuclideanSpace.single j 1) := rfl

/-- Pointwise evaluation formula for `ChipletPlacement.partial2D`. -/
theorem partial2D_apply (j : Fin 2) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    partial2D j u x = fderiv ℝ u x (EuclideanSpace.single j 1) := rfl

/-- Two-dimensional Laplacian `∇² u = ∂₀² u + ∂₁² u` on `EuclideanSpace ℝ (Fin 2)`. -/
def laplacian2D (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  partial2D 0 (partial2D 0 u) x + partial2D 1 (partial2D 1 u) x

/-- Definitional expansion of `ChipletPlacement.laplacian2D`. -/
theorem laplacian2D_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    laplacian2D u = fun x ↦ partial2D 0 (partial2D 0 u) x + partial2D 1 (partial2D 1 u) x := rfl

/-- Pointwise evaluation formula for `ChipletPlacement.laplacian2D`. -/
theorem laplacian2D_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D u x = partial2D 0 (partial2D 0 u) x + partial2D 1 (partial2D 1 u) x := rfl

/-- Two-dimensional biharmonic operator `∇⁴ u = ∇²(∇² u)` on `EuclideanSpace ℝ (Fin 2)`. -/
def biharmonic2D (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  laplacian2D (laplacian2D u) x

/-- Definitional expansion of `ChipletPlacement.biharmonic2D`. -/
theorem biharmonic2D_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    biharmonic2D u = fun x ↦ laplacian2D (laplacian2D u) x := rfl

/-- Pointwise evaluation formula for `ChipletPlacement.biharmonic2D`. -/
theorem biharmonic2D_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    biharmonic2D u x = laplacian2D (laplacian2D u) x := rfl

/-- Predicate expressing that an out-of-plane displacement field `w` solves the classical
thermo-mechanical biharmonic plate equation
`∇⁴ w(r) = ((1 - ν) / (E * h ^ 3)) * ∇² (α * h * ΔT(r))` on `Ω`, with positive Young's modulus
`0 < E`, positive plate thickness `0 < h`, `C²` thermal excursion `ΔT`, and `C⁴` plate
deflection `w` on `Ω`. -/
def IsBiharmonicThermalPlateSolution (E ν α h : ℝ)
    (ΔT w : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  0 < E ∧ 0 < h ∧ ContDiffOn ℝ 2 ΔT Ω ∧ ContDiffOn ℝ 4 w Ω ∧
    ∀ r ∈ Ω, biharmonic2D w r = ((1 - ν) / (E * h ^ 3)) * laplacian2D (fun p ↦ α * h * ΔT p) r

/-- Definitional expansion of `ChipletPlacement.IsBiharmonicThermalPlateSolution`. -/
theorem isBiharmonicThermalPlateSolution_def (E ν α h : ℝ)
    (ΔT w : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsBiharmonicThermalPlateSolution E ν α h ΔT w Ω =
      (0 < E ∧ 0 < h ∧ ContDiffOn ℝ 2 ΔT Ω ∧ ContDiffOn ℝ 4 w Ω ∧
        ∀ r ∈ Ω, biharmonic2D w r =
          ((1 - ν) / (E * h ^ 3)) * laplacian2D (fun p ↦ α * h * ΔT p) r) := rfl

/-- Pointwise characterization of `ChipletPlacement.IsBiharmonicThermalPlateSolution`. -/
theorem isBiharmonicThermalPlateSolution_iff {E ν α h : ℝ}
    {ΔT w : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))} :
    IsBiharmonicThermalPlateSolution E ν α h ΔT w Ω ↔
      0 < E ∧ 0 < h ∧ ContDiffOn ℝ 2 ΔT Ω ∧ ContDiffOn ℝ 4 w Ω ∧
        ∀ r ∈ Ω, biharmonic2D w r =
          ((1 - ν) / (E * h ^ 3)) * laplacian2D (fun p ↦ α * h * ΔT p) r := Iff.rfl

/-- Constant functions have zero coordinate partial derivative. -/
@[simp]
theorem partial2D_const (j : Fin 2) (c : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    partial2D j (fun _ ↦ c) r = 0 := by
  simp [partial2D_apply]

/-- Laplacian of a constant field vanishes identically. -/
@[simp]
theorem laplacian2D_const (c : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D (fun _ ↦ c) r = 0 := by
  have h0 : partial2D 0 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) = fun _ ↦ 0 :=
    funext (partial2D_const 0 c)
  have h1 : partial2D 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) = fun _ ↦ 0 :=
    funext (partial2D_const 1 c)
  rw [laplacian2D_apply, h0, h1, partial2D_const, partial2D_const, add_zero]

/-- Biharmonic operator of a constant field vanishes identically. -/
@[simp]
theorem biharmonic2D_const (c : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    biharmonic2D (fun _ ↦ c) r = 0 := by
  have h0 : laplacian2D (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) = fun _ ↦ 0 :=
    funext (laplacian2D_const c)
  rw [biharmonic2D_apply, h0, laplacian2D_const]

/-- Additivity of `partial2D` at a common differentiability point. -/
theorem partial2D_add (j : Fin 2) {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u r)
    (hv : DifferentiableAt ℝ v r) :
    partial2D j (fun x ↦ u x + v x) r = partial2D j u r + partial2D j v r := by
  simp only [partial2D_apply, fderiv_fun_add hu hv, add_apply]

/-- Constant-multiple rule for `partial2D` at a differentiability point. -/
theorem partial2D_const_mul (j : Fin 2) (c : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u r) :
    partial2D j (fun x ↦ c * u x) r = c * partial2D j u r := by
  have h : HasFDerivAt (fun x ↦ c * u x) (c • fderiv ℝ u r) r := by
    simpa only [smul_eq_mul] using hu.hasFDerivAt.const_mul c
  simp only [partial2D_apply, h.fderiv, smul_apply, smul_eq_mul]

/-- Product rule for `partial2D` at a common differentiability point. -/
theorem partial2D_mul (j : Fin 2) {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u r)
    (hv : DifferentiableAt ℝ v r) :
    partial2D j (fun x ↦ u x * v x) r =
      partial2D j u r * v r + u r * partial2D j v r := by
  have h : HasFDerivAt (fun x ↦ u x * v x) (u r • fderiv ℝ v r + v r • fderiv ℝ u r) r :=
    hu.hasFDerivAt.mul hv.hasFDerivAt
  simp only [partial2D_apply, h.fderiv, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Power rule for `partial2D` at a differentiability point. -/
theorem partial2D_pow (j : Fin 2) (n : ℕ) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u r) :
    partial2D j (fun x ↦ u x ^ n) r = (n : ℝ) * u r ^ (n - 1) * partial2D j u r := by
  have h : HasFDerivAt (fun x ↦ u x ^ n) (((n : ℝ) * u r ^ (n - 1)) • fderiv ℝ u r) r := by
    simpa only [nsmul_eq_mul] using hu.hasFDerivAt.pow n
  simp only [partial2D_apply, h.fderiv, smul_apply, smul_eq_mul]

/-- Partial derivative of a continuous linear functional `L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ`
plus a constant equals `L (EuclideanSpace.single j 1)`. -/
theorem partial2D_clm_add_const (j : Fin 2) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (c : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    partial2D j (fun x ↦ L x + c) r = L (EuclideanSpace.single j 1) := by
  have h : HasFDerivAt (fun x ↦ L x + c) L r := by
    simpa only [add_zero] using L.hasFDerivAt.fun_add (hasFDerivAt_const c r)
  simp [partial2D_apply, h.fderiv]

/-- Coordinate partial derivatives of the first coordinate function `x ↦ x 0`. -/
@[simp]
theorem partial2D_coord_zero (j : Fin 2) (r : EuclideanSpace ℝ (Fin 2)) :
    partial2D j (fun x ↦ x 0) r = if j = 0 then 1 else 0 := by
  have h : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) =
      fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x + 0 := by
    ext x; simp
  rw [h, partial2D_clm_add_const]
  change (EuclideanSpace.single j (1 : ℝ)) (0 : Fin 2) = if j = 0 then 1 else 0
  rw [PiLp.single_apply]
  by_cases hj : j = 0 <;> simp [hj, Ne.symm]

/-- Coordinate partial derivatives of the second coordinate function `x ↦ x 1`. -/
@[simp]
theorem partial2D_coord_one (j : Fin 2) (r : EuclideanSpace ℝ (Fin 2)) :
    partial2D j (fun x ↦ x 1) r = if j = 1 then 1 else 0 := by
  have h : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) =
      fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x + 0 := by
    ext x; simp
  rw [h, partial2D_clm_add_const]
  change (EuclideanSpace.single j (1 : ℝ)) (1 : Fin 2) = if j = 1 then 1 else 0
  rw [PiLp.single_apply]
  by_cases hj : j = 1 <;> simp [hj, Ne.symm]

private lemma partial2D_congr_univ {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : ∀ x, u x = v x) (j : Fin 2) (r : EuclideanSpace ℝ (Fin 2)) :
    partial2D j u r = partial2D j v r := by
  have hfun : u = v := funext h
  rw [hfun]

/-- Additivity of `laplacian2D` for globally differentiable fields with differentiable partials. -/
theorem laplacian2D_add {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hu0 : Differentiable ℝ (partial2D 0 u)) (hv0 : Differentiable ℝ (partial2D 0 v))
    (hu1 : Differentiable ℝ (partial2D 1 u)) (hv1 : Differentiable ℝ (partial2D 1 v))
    (r : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D (fun x ↦ u x + v x) r = laplacian2D u r + laplacian2D v r := by
  have h0 : ∀ x, partial2D 0 (fun y ↦ u y + v y) x = partial2D 0 u x + partial2D 0 v x :=
    fun x ↦ partial2D_add 0 (hu x) (hv x)
  have h1 : ∀ x, partial2D 1 (fun y ↦ u y + v y) x = partial2D 1 u x + partial2D 1 v x :=
    fun x ↦ partial2D_add 1 (hu x) (hv x)
  rw [laplacian2D_apply, partial2D_congr_univ h0, partial2D_congr_univ h1,
    partial2D_add 0 (hu0 r) (hv0 r), partial2D_add 1 (hu1 r) (hv1 r),
    laplacian2D_apply, laplacian2D_apply]
  ring

/-- Constant-multiple rule for `laplacian2D` for globally differentiable fields. -/
theorem laplacian2D_const_mul (c : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : Differentiable ℝ u)
    (hu0 : Differentiable ℝ (partial2D 0 u)) (hu1 : Differentiable ℝ (partial2D 1 u))
    (r : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D (fun x ↦ c * u x) r = c * laplacian2D u r := by
  have h0 : ∀ x, partial2D 0 (fun y ↦ c * u y) x = c * partial2D 0 u x :=
    fun x ↦ partial2D_const_mul 0 c (hu x)
  have h1 : ∀ x, partial2D 1 (fun y ↦ c * u y) x = c * partial2D 1 u x :=
    fun x ↦ partial2D_const_mul 1 c (hu x)
  rw [laplacian2D_apply, partial2D_congr_univ h0, partial2D_congr_univ h1,
    partial2D_const_mul 0 c (hu0 r), partial2D_const_mul 1 c (hu1 r), laplacian2D_apply]
  ring

/-- Every affine functional `L x + c` lies in the kernel of `laplacian2D`. -/
theorem laplacian2D_clm_add_const (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (c : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D (fun x ↦ L x + c) r = 0 := by
  have h0 : ∀ x, partial2D 0 (fun y ↦ L y + c) x = L (EuclideanSpace.single 0 1) :=
    fun x ↦ partial2D_clm_add_const 0 L c x
  have h1 : ∀ x, partial2D 1 (fun y ↦ L y + c) x = L (EuclideanSpace.single 1 1) :=
    fun x ↦ partial2D_clm_add_const 1 L c x
  rw [laplacian2D_apply, partial2D_congr_univ h0, partial2D_congr_univ h1,
    partial2D_const, partial2D_const, add_zero]

private lemma affine_eq_clm_add_const (a b c : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ a * x 0 + b * x 1 + c) =
      fun x ↦ (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x + c := by
  ext x; simp

/-- Rigid-body and linear-tilt modes `a * x 0 + b * x 1 + c` are harmonic (`∇² w = 0`). -/
theorem laplacian2D_affine (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D (fun x ↦ a * x 0 + b * x 1 + c) r = 0 := by
  rw [affine_eq_clm_add_const]
  exact laplacian2D_clm_add_const _ c r

/-- Every affine functional `L x + c` lies in the kernel of the biharmonic operator `∇⁴`. -/
theorem biharmonic2D_clm_add_const (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (c : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    biharmonic2D (fun x ↦ L x + c) r = 0 := by
  have h0 : laplacian2D (fun y ↦ L y + c) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ laplacian2D_clm_add_const L c y
  rw [biharmonic2D_apply, h0, laplacian2D_const]

/-- Rigid-body and linear-tilt modes `a * x 0 + b * x 1 + c` lie in the kernel of `∇⁴`. -/
theorem biharmonic2D_affine (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    biharmonic2D (fun x ↦ a * x 0 + b * x 1 + c) r = 0 := by
  rw [affine_eq_clm_add_const]
  exact biharmonic2D_clm_add_const _ c r

private lemma differentiable_coord (k : Fin 2) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).differentiable

private lemma differentiable_quad_radial :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2) :=
  ((differentiable_coord 0).pow 2).fun_add ((differentiable_coord 1).pow 2)

private lemma partial2D_quad_radial (j : Fin 2) (r : EuclideanSpace ℝ (Fin 2)) :
    partial2D j (fun x ↦ x 0 ^ 2 + x 1 ^ 2) r = 2 * r j := by
  have hd0 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2) r :=
    ((differentiable_coord 0).pow 2) r
  have hd1 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2) r :=
    ((differentiable_coord 1).pow 2) r
  rw [partial2D_add j hd0 hd1, partial2D_pow j 2 ((differentiable_coord 0) r),
    partial2D_pow j 2 ((differentiable_coord 1) r), partial2D_coord_zero, partial2D_coord_one]
  fin_cases j <;> simp

private lemma partial2D_quad_radial_fn (j : Fin 2) :
    partial2D j (fun x ↦ x 0 ^ 2 + x 1 ^ 2) = fun x ↦ 2 * x j :=
  funext (partial2D_quad_radial j)

private lemma differentiable_partial2D_quad_radial (j : Fin 2) :
    Differentiable ℝ (partial2D j (fun x ↦ x 0 ^ 2 + x 1 ^ 2)) := by
  rw [partial2D_quad_radial_fn]
  exact (differentiable_coord j).const_mul 2

/-- The quadratic radial dome `x 0 ^ 2 + x 1 ^ 2` has constant Laplacian `4`. -/
theorem laplacian2D_quad_radial (r : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D (fun x ↦ x 0 ^ 2 + x 1 ^ 2) r = 4 := by
  rw [laplacian2D_apply, partial2D_quad_radial_fn 0, partial2D_quad_radial_fn 1,
    partial2D_const_mul 0 2 ((differentiable_coord 0) r),
    partial2D_const_mul 1 2 ((differentiable_coord 1) r),
    partial2D_coord_zero, partial2D_coord_one]
  norm_num

/-- Quadratic radial domes `x 0 ^ 2 + x 1 ^ 2` lie in the kernel of `∇⁴`. -/
theorem biharmonic2D_quad_radial (r : EuclideanSpace ℝ (Fin 2)) :
    biharmonic2D (fun x ↦ x 0 ^ 2 + x 1 ^ 2) r = 0 := by
  have hΔ : laplacian2D (fun x ↦ x 0 ^ 2 + x 1 ^ 2) = fun _ ↦ (4 : ℝ) :=
    funext laplacian2D_quad_radial
  rw [biharmonic2D_apply, hΔ, laplacian2D_const]

private lemma contDiff_coord {n : WithTop ℕ∞} (k : Fin 2) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

/-- A uniform thermal profile `ΔT(x) = q` admits any affine-plus-quadratic dome
`w(x) = a * x 0 + b * x 1 + c + κ * (x 0 ^ 2 + x 1 ^ 2)` as a classical biharmonic plate
solution whenever `0 < E` and `0 < h`. -/
theorem isBiharmonicThermalPlateSolution_const_thermal_dome {E : ℝ} (ν α : ℝ) {h : ℝ}
    (q a b c κ : ℝ) (hE : 0 < E) (hh : 0 < h) :
    IsBiharmonicThermalPlateSolution E ν α h (fun _ ↦ q)
      (fun x ↦ (a * x 0 + b * x 1 + c) + κ * (x 0 ^ 2 + x 1 ^ 2)) Set.univ := by
  have hc0 : ContDiff ℝ 4 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := contDiff_coord 0
  have hc1 : ContDiff ℝ 4 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := contDiff_coord 1
  refine ⟨hE, hh, contDiff_const.contDiffOn,
    (by fun_prop : ContDiff ℝ 4 _).contDiffOn, fun r _ ↦ ?_⟩
  have haff_d : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ a * x 0 + b * x 1 + c) :=
    ((differentiable_coord 0).const_mul a).fun_add ((differentiable_coord 1).const_mul b) |>.fun_add
      (differentiable_const c)
  have haff_p : ∀ j : Fin 2, partial2D j (fun x ↦ a * x 0 + b * x 1 + c) =
      fun _ ↦ if j = 0 then a else b := fun j ↦ by
    ext x; rw [affine_eq_clm_add_const, partial2D_clm_add_const]; fin_cases j <;> simp
  have hk_p : ∀ j : Fin 2, partial2D j (fun x ↦ κ * (x 0 ^ 2 + x 1 ^ 2)) =
      fun x ↦ κ * (2 * x j) := fun j ↦ by
    ext x; rw [partial2D_const_mul j κ (differentiable_quad_radial x), partial2D_quad_radial]
  have hΔ : laplacian2D (fun x ↦ (a * x 0 + b * x 1 + c) + κ * (x 0 ^ 2 + x 1 ^ 2)) =
      fun _ ↦ 4 * κ := by
    ext x
    rw [laplacian2D_add haff_d (differentiable_quad_radial.const_mul κ)
      (by rw [haff_p 0]; exact differentiable_const _)
      (by rw [hk_p 0]; exact ((differentiable_coord 0).const_mul 2).const_mul κ)
      (by rw [haff_p 1]; exact differentiable_const _)
      (by rw [hk_p 1]; exact ((differentiable_coord 1).const_mul 2).const_mul κ),
      laplacian2D_affine,
      laplacian2D_const_mul κ differentiable_quad_radial
        (differentiable_partial2D_quad_radial 0) (differentiable_partial2D_quad_radial 1),
      laplacian2D_quad_radial]
    ring
  rw [biharmonic2D_apply, hΔ, laplacian2D_const, laplacian2D_const, mul_zero]

private lemma partial2D_quartic_radial (j : Fin 2) (r : EuclideanSpace ℝ (Fin 2)) :
    partial2D j (fun x ↦ (x 0 ^ 2 + x 1 ^ 2) ^ 2) r = 4 * r j * (r 0 ^ 2 + r 1 ^ 2) := by
  rw [partial2D_pow j 2 (differentiable_quad_radial r), partial2D_quad_radial]
  ring

private lemma partial2D_quartic_radial_fn (j : Fin 2) :
    partial2D j (fun x ↦ (x 0 ^ 2 + x 1 ^ 2) ^ 2) = fun x ↦ 4 * x j * (x 0 ^ 2 + x 1 ^ 2) :=
  funext (partial2D_quartic_radial j)

private lemma differentiable_partial2D_quartic_radial (j : Fin 2) :
    Differentiable ℝ (partial2D j (fun x ↦ (x 0 ^ 2 + x 1 ^ 2) ^ 2)) := by
  rw [partial2D_quartic_radial_fn]
  exact ((differentiable_coord j).const_mul 4).fun_mul differentiable_quad_radial

/-- The quartic radial mode `(x 0 ^ 2 + x 1 ^ 2) ^ 2` has Laplacian `16 * (r 0 ^ 2 + r 1 ^ 2)`. -/
theorem laplacian2D_quartic_radial (r : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D (fun x ↦ (x 0 ^ 2 + x 1 ^ 2) ^ 2) r = 16 * (r 0 ^ 2 + r 1 ^ 2) := by
  rw [laplacian2D_apply, partial2D_quartic_radial_fn 0, partial2D_quartic_radial_fn 1,
    partial2D_mul 0 ((differentiable_coord 0 r).const_mul 4) (differentiable_quad_radial r),
    partial2D_mul 1 ((differentiable_coord 1 r).const_mul 4) (differentiable_quad_radial r),
    partial2D_const_mul 0 4 (differentiable_coord 0 r),
    partial2D_const_mul 1 4 (differentiable_coord 1 r),
    partial2D_coord_zero, partial2D_coord_one,
    partial2D_quad_radial 0 r, partial2D_quad_radial 1 r]
  norm_num; ring

/-- The quartic radial mode `(x 0 ^ 2 + x 1 ^ 2) ^ 2` has constant biharmonic value `64`. -/
theorem biharmonic2D_quartic_radial (r : EuclideanSpace ℝ (Fin 2)) :
    biharmonic2D (fun x ↦ (x 0 ^ 2 + x 1 ^ 2) ^ 2) r = 64 := by
  have hΔ : laplacian2D (fun x ↦ (x 0 ^ 2 + x 1 ^ 2) ^ 2) =
      fun x ↦ 16 * (x 0 ^ 2 + x 1 ^ 2) := funext laplacian2D_quartic_radial
  rw [biharmonic2D_apply, hΔ,
    laplacian2D_const_mul 16 differentiable_quad_radial
      (differentiable_partial2D_quad_radial 0) (differentiable_partial2D_quad_radial 1),
    laplacian2D_quad_radial]
  norm_num

/-- Exact inhomogeneous solution to the classical thermo-mechanical biharmonic plate equation:
for a quadratic radial thermal load `ΔT(x) = q * (x 0 ^ 2 + x 1 ^ 2)`, the quartic radial
displacement `w(x) = ((1 - ν) * α * q / (16 * E * h ^ 2)) * (x 0 ^ 2 + x 1 ^ 2) ^ 2` satisfies
`IsBiharmonicThermalPlateSolution E ν α h ΔT w Set.univ` whenever `0 < E` and `0 < h`. -/
theorem isBiharmonicThermalPlateSolution_quartic_radial
    {E : ℝ} (ν α : ℝ) {h : ℝ} (q : ℝ) (hE : 0 < E) (hh : 0 < h) :
    IsBiharmonicThermalPlateSolution E ν α h
      (fun x ↦ q * (x 0 ^ 2 + x 1 ^ 2))
      (fun x ↦ ((1 - ν) * α * q / (16 * E * h ^ 2)) * (x 0 ^ 2 + x 1 ^ 2) ^ 2)
      Set.univ := by
  have c2_0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := contDiff_coord 0
  have c2_1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := contDiff_coord 1
  have c4_0 : ContDiff ℝ 4 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := contDiff_coord 0
  have c4_1 : ContDiff ℝ 4 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := contDiff_coord 1
  refine ⟨hE, hh, (by fun_prop : ContDiff ℝ 2 _).contDiffOn,
    (by fun_prop : ContDiff ℝ 4 _).contDiffOn, fun r _ ↦ ?_⟩
  have hE' : E ≠ 0 := hE.ne'
  have hh' : h ≠ 0 := hh.ne'
  have hΔ4 : laplacian2D (fun y ↦ (y 0 ^ 2 + y 1 ^ 2) ^ 2) =
      fun y ↦ 16 * (y 0 ^ 2 + y 1 ^ 2) := funext laplacian2D_quartic_radial
  have hΔw : laplacian2D
      (fun x ↦ ((1 - ν) * α * q / (16 * E * h ^ 2)) * (x 0 ^ 2 + x 1 ^ 2) ^ 2) =
      fun x ↦ ((1 - ν) * α * q / (16 * E * h ^ 2)) *
        laplacian2D (fun y ↦ (y 0 ^ 2 + y 1 ^ 2) ^ 2) x :=
    funext fun x ↦ laplacian2D_const_mul _ (differentiable_quad_radial.pow 2)
      (differentiable_partial2D_quartic_radial 0) (differentiable_partial2D_quartic_radial 1) x
  have hΔw_p : ∀ j : Fin 2,
      Differentiable ℝ (partial2D j (laplacian2D (fun y ↦ (y 0 ^ 2 + y 1 ^ 2) ^ 2))) := fun j ↦ by
    have hL : partial2D j (laplacian2D (fun y ↦ (y 0 ^ 2 + y 1 ^ 2) ^ 2)) =
        fun x ↦ 16 * (2 * x j) := by
      ext x
      rw [hΔ4, partial2D_const_mul j 16 (differentiable_quad_radial x), partial2D_quad_radial]
    rw [hL]; exact ((differentiable_coord j).const_mul 2).const_mul 16
  have hT : (fun p : EuclideanSpace ℝ (Fin 2) ↦ α * h * (q * (p 0 ^ 2 + p 1 ^ 2))) =
      fun p ↦ (α * h * q) * (p 0 ^ 2 + p 1 ^ 2) := by ext p; ring
  rw [biharmonic2D_apply, hΔw,
    laplacian2D_const_mul _ (by rw [hΔ4]; exact differentiable_quad_radial.const_mul 16)
      (hΔw_p 0) (hΔw_p 1) r,
    show laplacian2D (laplacian2D (fun y ↦ (y 0 ^ 2 + y 1 ^ 2) ^ 2)) r =
      biharmonic2D (fun y ↦ (y 0 ^ 2 + y 1 ^ 2) ^ 2) r from rfl,
    biharmonic2D_quartic_radial, hT,
    laplacian2D_const_mul (α * h * q) differentiable_quad_radial
      (differentiable_partial2D_quad_radial 0) (differentiable_partial2D_quad_radial 1) r,
    laplacian2D_quad_radial]
  field_simp; ring

end BiharmonicPlate

/-! ### 3. Local Compact Warpage `wᵢ(x, y)` -/

section LocalWarpage

/-- Local compact warpage contribution `wᵢ(x, y)` of a single chiplet centered at `(xi, yi)`:
`(kx ^ 2 * (x - xi) ^ 2 + ky ^ 2 * (y - yi) ^ 2) + lam * (kx * (x - xi) + ky * (y - yi)) + c`. -/
def localWarpage (kx ky lam c xi yi x y : ℝ) : ℝ :=
  (kx ^ 2 * (x - xi) ^ 2 + ky ^ 2 * (y - yi) ^ 2) +
    lam * (kx * (x - xi) + ky * (y - yi)) + c

/-- Definitional expansion of `ChipletPlacement.localWarpage`. -/
theorem localWarpage_def (kx ky lam c xi yi x y : ℝ) :
    localWarpage kx ky lam c xi yi x y =
      (kx ^ 2 * (x - xi) ^ 2 + ky ^ 2 * (y - yi) ^ 2) +
        lam * (kx * (x - xi) + ky * (y - yi)) + c := rfl

/-- Square-completion identity for `localWarpage`. -/
theorem localWarpage_complete_square (kx ky lam c xi yi x y : ℝ) :
    localWarpage kx ky lam c xi yi x y =
      (kx * (x - xi) + lam / 2) ^ 2 + (ky * (y - yi) + lam / 2) ^ 2 + (c - lam ^ 2 / 2) := by
  rw [localWarpage_def]
  ring

/-- Global lower bound `c - lam ^ 2 / 2 ≤ localWarpage kx ky lam c xi yi x y`. -/
theorem localWarpage_ge_min (kx ky lam c xi yi x y : ℝ) :
    c - lam ^ 2 / 2 ≤ localWarpage kx ky lam c xi yi x y := by
  rw [localWarpage_complete_square]
  nlinarith [sq_nonneg (kx * (x - xi) + lam / 2), sq_nonneg (ky * (y - yi) + lam / 2)]

/-- Attainment of the global minimum `c - lam ^ 2 / 2` at
`(xi - lam / (2 * kx), yi - lam / (2 * ky))` when `kx ≠ 0` and `ky ≠ 0`. -/
theorem localWarpage_at_minimizer {kx ky : ℝ} (lam c xi yi : ℝ)
    (hkx : kx ≠ 0) (hky : ky ≠ 0) :
    localWarpage kx ky lam c xi yi (xi - lam / (2 * kx)) (yi - lam / (2 * ky)) =
      c - lam ^ 2 / 2 := by
  rw [localWarpage_complete_square]
  field_simp
  ring

/-- Exact unique-minimizer characterization of `localWarpage` when `kx ≠ 0` and `ky ≠ 0`. -/
theorem localWarpage_eq_min_iff {kx ky : ℝ} (lam c xi yi x y : ℝ)
    (hkx : kx ≠ 0) (hky : ky ≠ 0) :
    localWarpage kx ky lam c xi yi x y = c - lam ^ 2 / 2 ↔
      x = xi - lam / (2 * kx) ∧ y = yi - lam / (2 * ky) := by
  rw [localWarpage_complete_square]
  constructor
  · intro h
    have hsq : (kx * (x - xi) + lam / 2) ^ 2 + (ky * (y - yi) + lam / 2) ^ 2 = 0 := by
      linarith
    rcases (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq with ⟨hx, hy⟩
    have hx0 : kx * (x - xi) + lam / 2 = 0 := sq_eq_zero_iff.mp hx
    have hy0 : ky * (y - yi) + lam / 2 = 0 := sq_eq_zero_iff.mp hy
    constructor <;> [ (apply eq_sub_of_add_eq; field_simp; linarith);
      (apply eq_sub_of_add_eq; field_simp; linarith) ]
  · rintro ⟨rfl, rfl⟩
    field_simp
    ring

private lemma localWarpage_convex_diff (kx ky lam c xi yi : ℝ) (p q : ℝ × ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    a * localWarpage kx ky lam c xi yi p.1 p.2 +
      b * localWarpage kx ky lam c xi yi q.1 q.2 -
      localWarpage kx ky lam c xi yi (a * p.1 + b * q.1) (a * p.2 + b * q.2) =
      a * b * (kx ^ 2 * (p.1 - q.1) ^ 2 + ky ^ 2 * (p.2 - q.2) ^ 2) := by
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [localWarpage_def]
  ring

/-- Global convexity of `localWarpage` as a function of `(x, y) : ℝ × ℝ`. -/
theorem convexOn_localWarpage (kx ky lam c xi yi : ℝ) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ localWarpage kx ky lam c xi yi p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  change localWarpage kx ky lam c xi yi (a * p.1 + b * q.1) (a * p.2 + b * q.2) ≤
    a * localWarpage kx ky lam c xi yi p.1 p.2 +
      b * localWarpage kx ky lam c xi yi q.1 q.2
  have hdiff := localWarpage_convex_diff kx ky lam c xi yi p q hab
  have hnn : 0 ≤ a * b * (kx ^ 2 * (p.1 - q.1) ^ 2 + ky ^ 2 * (p.2 - q.2) ^ 2) := by
    positivity
  linarith

/-- Global strict convexity of `localWarpage` when `kx ≠ 0` and `ky ≠ 0`. -/
theorem strictConvexOn_localWarpage {kx ky : ℝ} (lam c xi yi : ℝ)
    (hkx : kx ≠ 0) (hky : ky ≠ 0) :
    StrictConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ localWarpage kx ky lam c xi yi p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ hpq a b ha hb hab ↦ ?_⟩
  change localWarpage kx ky lam c xi yi (a * p.1 + b * q.1) (a * p.2 + b * q.2) <
    a * localWarpage kx ky lam c xi yi p.1 p.2 +
      b * localWarpage kx ky lam c xi yi q.1 q.2
  have hdiff := localWarpage_convex_diff kx ky lam c xi yi p q hab
  have hqpos : 0 < kx ^ 2 * (p.1 - q.1) ^ 2 + ky ^ 2 * (p.2 - q.2) ^ 2 := by
    have hnn : 0 ≤ kx ^ 2 * (p.1 - q.1) ^ 2 + ky ^ 2 * (p.2 - q.2) ^ 2 := by positivity
    refine lt_of_le_of_ne hnn ?_
    intro h0
    rcases (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h0.symm with ⟨h1, h2⟩
    have hdx : p.1 - q.1 = 0 := by
      rcases mul_eq_zero.mp h1 with hkx0 | hsq
      · exact absurd (sq_eq_zero_iff.mp hkx0) hkx
      · exact sq_eq_zero_iff.mp hsq
    have hdy : p.2 - q.2 = 0 := by
      rcases mul_eq_zero.mp h2 with hky0 | hsq
      · exact absurd (sq_eq_zero_iff.mp hky0) hky
      · exact sq_eq_zero_iff.mp hsq
    apply hpq
    ext <;> linarith
  have hpos : 0 < a * b * (kx ^ 2 * (p.1 - q.1) ^ 2 + ky ^ 2 * (p.2 - q.2) ^ 2) :=
    mul_pos (mul_pos ha hb) hqpos
  linarith

/-- Exact partial derivative of `localWarpage` with respect to `x`. -/
theorem hasDerivAt_localWarpage_x (kx ky lam c xi yi x y : ℝ) :
    HasDerivAt (fun t ↦ localWarpage kx ky lam c xi yi t y)
      (2 * kx ^ 2 * (x - xi) + lam * kx) x := by
  simp only [localWarpage_def]
  have hsub : HasDerivAt (fun t ↦ t - xi) 1 x := (hasDerivAt_id' x).sub_const xi
  have hsq : HasDerivAt (fun t ↦ kx ^ 2 * (t - xi) ^ 2)
      (kx ^ 2 * (2 * (x - xi) ^ (2 - 1) * 1)) x := (hsub.fun_pow 2).const_mul (kx ^ 2)
  have hlin : HasDerivAt (fun t ↦ lam * (kx * (t - xi) + ky * (y - yi))) (lam * (kx * 1)) x :=
    ((hsub.const_mul kx).add_const (ky * (y - yi))).const_mul lam
  convert ((hsq.add_const (ky ^ 2 * (y - yi) ^ 2)).fun_add hlin).add_const c using 1
  ring

/-- Exact partial derivative of `localWarpage` with respect to `y`. -/
theorem hasDerivAt_localWarpage_y (kx ky lam c xi yi x y : ℝ) :
    HasDerivAt (fun t ↦ localWarpage kx ky lam c xi yi x t)
      (2 * ky ^ 2 * (y - yi) + lam * ky) y := by
  simp only [localWarpage_def]
  have hsub : HasDerivAt (fun t ↦ t - yi) 1 y := (hasDerivAt_id' y).sub_const yi
  have hsq : HasDerivAt (fun t ↦ ky ^ 2 * (t - yi) ^ 2)
      (ky ^ 2 * (2 * (y - yi) ^ (2 - 1) * 1)) y := (hsub.fun_pow 2).const_mul (ky ^ 2)
  have hlin : HasDerivAt (fun t ↦ lam * (kx * (x - xi) + ky * (t - yi))) (lam * (ky * 1)) y :=
    ((hsub.const_mul ky).const_add (kx * (x - xi))).const_mul lam
  convert ((hsq.const_add (kx ^ 2 * (x - xi) ^ 2)).fun_add hlin).add_const c using 1
  ring

/-- Exact partial derivative of `localWarpage` with respect to chiplet center `xi`. -/
theorem hasDerivAt_localWarpage_xi (kx ky lam c xi yi x y : ℝ) :
    HasDerivAt (fun t ↦ localWarpage kx ky lam c t yi x y)
      (-(2 * kx ^ 2 * (x - xi) + lam * kx)) xi := by
  simp only [localWarpage_def]
  have hsub : HasDerivAt (fun t ↦ x - t) (-1) xi := (hasDerivAt_id' xi).const_sub x
  have hsq : HasDerivAt (fun t ↦ kx ^ 2 * (x - t) ^ 2)
      (kx ^ 2 * (2 * (x - xi) ^ (2 - 1) * (-1))) xi := (hsub.fun_pow 2).const_mul (kx ^ 2)
  have hlin : HasDerivAt (fun t ↦ lam * (kx * (x - t) + ky * (y - yi)))
      (lam * (kx * (-1))) xi := ((hsub.const_mul kx).add_const (ky * (y - yi))).const_mul lam
  convert ((hsq.add_const (ky ^ 2 * (y - yi) ^ 2)).fun_add hlin).add_const c using 1
  ring

/-- Exact partial derivative of `localWarpage` with respect to chiplet center `yi`. -/
theorem hasDerivAt_localWarpage_yi (kx ky lam c xi yi x y : ℝ) :
    HasDerivAt (fun t ↦ localWarpage kx ky lam c xi t x y)
      (-(2 * ky ^ 2 * (y - yi) + lam * ky)) yi := by
  simp only [localWarpage_def]
  have hsub : HasDerivAt (fun t ↦ y - t) (-1) yi := (hasDerivAt_id' yi).const_sub y
  have hsq : HasDerivAt (fun t ↦ ky ^ 2 * (y - t) ^ 2)
      (ky ^ 2 * (2 * (y - yi) ^ (2 - 1) * (-1))) yi := (hsub.fun_pow 2).const_mul (ky ^ 2)
  have hlin : HasDerivAt (fun t ↦ lam * (kx * (x - xi) + ky * (y - t)))
      (lam * (ky * (-1))) yi := ((hsub.const_mul ky).const_add (kx * (x - xi))).const_mul lam
  convert ((hsq.const_add (kx ^ 2 * (x - xi) ^ 2)).fun_add hlin).add_const c using 1
  ring

/-- Even symmetry of `localWarpage` around `(xi, yi)` when the linear coupling `lam = 0`. -/
theorem localWarpage_symm_of_zero_lam (kx ky c xi yi dx dy : ℝ) :
    localWarpage kx ky 0 c xi yi (xi - dx) (yi - dy) =
      localWarpage kx ky 0 c xi yi (xi + dx) (yi + dy) := by
  simp only [localWarpage_def]
  ring

/-- Point-reflection symmetry of `localWarpage` around `(xi, yi)` when `lam = 0`. -/
theorem localWarpage_reflect_of_zero_lam (kx ky c xi yi x y : ℝ) :
    localWarpage kx ky 0 c xi yi (2 * xi - x) (2 * yi - y) =
      localWarpage kx ky 0 c xi yi x y := by
  simp only [localWarpage_def]
  ring

end LocalWarpage

/-! ### 4. Total Compact Warpage Field `W(x, y)` -/

section TotalWarpage

/-- Total compact warpage field with shared global reference temperature `Tref`:
`W(x, y) = α * ∑ i ∈ s, (T x y - Tref) * wᵢ(x, y) + b`. -/
def compactWarpageField {ι : Type*} (s : Finset ι) (α Tref b : ℝ)
    (T : ℝ → ℝ → ℝ) (kx ky lam c xi yi : ι → ℝ) (x y : ℝ) : ℝ :=
  α * (∑ i ∈ s, (T x y - Tref) *
    localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) + b

/-- Definitional expansion of `ChipletPlacement.compactWarpageField`. -/
theorem compactWarpageField_def {ι : Type*} (s : Finset ι) (α Tref b : ℝ)
    (T : ℝ → ℝ → ℝ) (kx ky lam c xi yi : ι → ℝ) (x y : ℝ) :
    compactWarpageField s α Tref b T kx ky lam c xi yi x y =
      α * (∑ i ∈ s, (T x y - Tref) *
        localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) + b := rfl

/-- Total compact warpage field with per-chiplet reference temperatures `Tref i`:
`W(x, y) = α * ∑ i ∈ s, (T x y - Tref i) * wᵢ(x, y) + b`. -/
def compactWarpageFieldHetero {ι : Type*} (s : Finset ι) (α b : ℝ)
    (T : ℝ → ℝ → ℝ) (Tref kx ky lam c xi yi : ι → ℝ) (x y : ℝ) : ℝ :=
  α * (∑ i ∈ s, (T x y - Tref i) *
    localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) + b

/-- Definitional expansion of `ChipletPlacement.compactWarpageFieldHetero`. -/
theorem compactWarpageFieldHetero_def {ι : Type*} (s : Finset ι) (α b : ℝ)
    (T : ℝ → ℝ → ℝ) (Tref kx ky lam c xi yi : ι → ℝ) (x y : ℝ) :
    compactWarpageFieldHetero s α b T Tref kx ky lam c xi yi x y =
      α * (∑ i ∈ s, (T x y - Tref i) *
        localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) + b := rfl

/-- In the shared-`Tref` model, the thermal excursion factor `T x y - Tref` factors out of the sum
over chiplets. -/
theorem compactWarpageField_eq_factorized {ι : Type*} (s : Finset ι) (α Tref b : ℝ)
    (T : ℝ → ℝ → ℝ) (kx ky lam c xi yi : ι → ℝ) (x y : ℝ) :
    compactWarpageField s α Tref b T kx ky lam c xi yi x y =
      α * (T x y - Tref) *
        (∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) + b := by
  rw [compactWarpageField_def, ← Finset.mul_sum, mul_assoc]

/-- `compactWarpageField` coincides with `compactWarpageFieldHetero` when `Tref` is constant. -/
theorem compactWarpageField_eq_hetero_const {ι : Type*} (s : Finset ι) (α Tref b : ℝ)
    (T : ℝ → ℝ → ℝ) (kx ky lam c xi yi : ι → ℝ) (x y : ℝ) :
    compactWarpageField s α Tref b T kx ky lam c xi yi x y =
      compactWarpageFieldHetero s α b T (fun _ ↦ Tref) kx ky lam c xi yi x y := rfl

private lemma hasDerivAt_localWarpage_sum_xi {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (kx ky lam c xi yi : ι → ℝ) (x y : ℝ) {j : ι} (hj : j ∈ s) :
    HasDerivAt
      (fun u ↦ ∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i)
        (Function.update xi j u i) (yi i) x y)
      (-(2 * kx j ^ 2 * (x - xi j) + lam j * kx j)) (xi j) := by
  have hterm : ∀ i ∈ s, HasDerivAt
      (fun u ↦ localWarpage (kx i) (ky i) (lam i) (c i) (Function.update xi j u i) (yi i) x y)
      (if i = j then -(2 * kx j ^ 2 * (x - xi j) + lam j * kx j) else 0) (xi j) := by
    intro i _
    by_cases hij : i = j
    · subst hij
      simpa only [ite_true, Function.update_self] using
        hasDerivAt_localWarpage_xi (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y
    · simp only [hij, ite_false]
      convert hasDerivAt_const (xi j)
        (localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) using 1
      ext u; rw [Function.update_of_ne hij]
  simpa only [Finset.sum_ite_eq', hj, ite_true] using HasDerivAt.fun_sum hterm

private lemma hasDerivAt_localWarpage_sum_yi {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (kx ky lam c xi yi : ι → ℝ) (x y : ℝ) {j : ι} (hj : j ∈ s) :
    HasDerivAt
      (fun u ↦ ∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i)
        (xi i) (Function.update yi j u i) x y)
      (-(2 * ky j ^ 2 * (y - yi j) + lam j * ky j)) (yi j) := by
  have hterm : ∀ i ∈ s, HasDerivAt
      (fun u ↦ localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (Function.update yi j u i) x y)
      (if i = j then -(2 * ky j ^ 2 * (y - yi j) + lam j * ky j) else 0) (yi j) := by
    intro i _
    by_cases hij : i = j
    · subst hij
      simpa only [ite_true, Function.update_self] using
        hasDerivAt_localWarpage_yi (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y
    · simp only [hij, ite_false]
      convert hasDerivAt_const (yi j)
        (localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) using 1
      ext u; rw [Function.update_of_ne hij]
  simpa only [Finset.sum_ite_eq', hj, ite_true] using HasDerivAt.fun_sum hterm

/-- Exact chain-and-product-rule derivative of the shared-`Tref` compact warpage field with respect
to chiplet `j`'s x-coordinate `xi j`, given the temperature derivative `dT` of `T`. -/
theorem hasDerivAt_compactWarpageField_xi {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α Tref b : ℝ) (T : (ι → ℝ) → (ι → ℝ) → ℝ → ℝ → ℝ)
    (kx ky lam c xi yi : ι → ℝ) (x y : ℝ) {j : ι} (hj : j ∈ s) {dT : ℝ}
    (hT : HasDerivAt (fun u ↦ T (Function.update xi j u) yi x y) dT (xi j)) :
    HasDerivAt
      (fun u ↦ compactWarpageField s α Tref b (T (Function.update xi j u) yi)
        kx ky lam c (Function.update xi j u) yi x y)
      (α * (dT * (∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) +
        (T xi yi x y - Tref) * (-(2 * kx j ^ 2 * (x - xi j) + lam j * kx j))))
      (xi j) := by
  have hprod := (((hT.sub_const Tref).fun_mul
    (hasDerivAt_localWarpage_sum_xi s kx ky lam c xi yi x y hj)).const_mul α).add_const b
  have hfn : (fun u ↦ compactWarpageField s α Tref b (T (Function.update xi j u) yi)
      kx ky lam c (Function.update xi j u) yi x y) =
      fun u ↦ α * ((T (Function.update xi j u) yi x y - Tref) *
        ∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i)
          (Function.update xi j u i) (yi i) x y) + b := by
    ext u; rw [compactWarpageField_eq_factorized, mul_assoc]
  rw [hfn]
  simpa only [Function.update_eq_self] using hprod

/-- Exact chain-and-product-rule derivative of the shared-`Tref` compact warpage field with respect
to chiplet `j`'s y-coordinate `yi j`, given the temperature derivative `dT` of `T`. -/
theorem hasDerivAt_compactWarpageField_yi {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α Tref b : ℝ) (T : (ι → ℝ) → (ι → ℝ) → ℝ → ℝ → ℝ)
    (kx ky lam c xi yi : ι → ℝ) (x y : ℝ) {j : ι} (hj : j ∈ s) {dT : ℝ}
    (hT : HasDerivAt (fun u ↦ T xi (Function.update yi j u) x y) dT (yi j)) :
    HasDerivAt
      (fun u ↦ compactWarpageField s α Tref b (T xi (Function.update yi j u))
        kx ky lam c xi (Function.update yi j u) x y)
      (α * (dT * (∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) +
        (T xi yi x y - Tref) * (-(2 * ky j ^ 2 * (y - yi j) + lam j * ky j))))
      (yi j) := by
  have hprod := (((hT.sub_const Tref).fun_mul
    (hasDerivAt_localWarpage_sum_yi s kx ky lam c xi yi x y hj)).const_mul α).add_const b
  have hfn : (fun u ↦ compactWarpageField s α Tref b (T xi (Function.update yi j u))
      kx ky lam c xi (Function.update yi j u) x y) =
      fun u ↦ α * ((T xi (Function.update yi j u) x y - Tref) *
        ∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i)
          (xi i) (Function.update yi j u i) x y) + b := by
    ext u; rw [compactWarpageField_eq_factorized, mul_assoc]
  rw [hfn]
  simpa only [Function.update_eq_self] using hprod

private lemma hasDerivAt_hetero_sum {ι : Type*} (s : Finset ι) (α b : ℝ)
    (Tu : ℝ → ℝ) (wu : ι → ℝ → ℝ) (T0 : ℝ) (Tref w0 dw : ι → ℝ) {u₀ dT : ℝ}
    (hTu : HasDerivAt Tu dT u₀) (hT0 : Tu u₀ = T0)
    (hwu : ∀ i ∈ s, HasDerivAt (wu i) (dw i) u₀) (hw0 : ∀ i ∈ s, wu i u₀ = w0 i) :
    HasDerivAt (fun u ↦ α * (∑ i ∈ s, (Tu u - Tref i) * wu i u) + b)
      (α * (dT * (∑ i ∈ s, w0 i) + ∑ i ∈ s, (T0 - Tref i) * dw i)) u₀ := by
  have hterm : ∀ i ∈ s, HasDerivAt (fun u ↦ (Tu u - Tref i) * wu i u)
      (dT * w0 i + (T0 - Tref i) * dw i) u₀ := by
    intro i hi
    simpa only [hT0, hw0 i hi] using (hTu.sub_const (Tref i)).fun_mul (hwu i hi)
  have htot := ((HasDerivAt.fun_sum hterm).const_mul α).add_const b
  convert htot using 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact chain-and-product-rule derivative of the per-chiplet `Tref` warpage field with respect
to chiplet `j`'s x-coordinate `xi j`. -/
theorem hasDerivAt_compactWarpageFieldHetero_xi {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α b : ℝ) (T : (ι → ℝ) → (ι → ℝ) → ℝ → ℝ → ℝ)
    (Tref kx ky lam c xi yi : ι → ℝ) (x y : ℝ) {j : ι} (hj : j ∈ s) {dT : ℝ}
    (hT : HasDerivAt (fun u ↦ T (Function.update xi j u) yi x y) dT (xi j)) :
    HasDerivAt
      (fun u ↦ compactWarpageFieldHetero s α b (T (Function.update xi j u) yi)
        Tref kx ky lam c (Function.update xi j u) yi x y)
      (α * (dT * (∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) +
        (T xi yi x y - Tref j) * (-(2 * kx j ^ 2 * (x - xi j) + lam j * kx j))))
      (xi j) := by
  have hsum := hasDerivAt_hetero_sum s α b
    (fun u ↦ T (Function.update xi j u) yi x y)
    (fun i u ↦ localWarpage (kx i) (ky i) (lam i) (c i) (Function.update xi j u i) (yi i) x y)
    (T xi yi x y) Tref
    (fun i ↦ localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y)
    (fun i ↦ if i = j then -(2 * kx j ^ 2 * (x - xi j) + lam j * kx j) else 0)
    hT (by simp)
    (fun i _ ↦ by
      by_cases hij : i = j
      · subst hij
        simpa only [ite_true, Function.update_self] using
          hasDerivAt_localWarpage_xi (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y
      · simp only [hij, ite_false]
        convert hasDerivAt_const (xi j)
          (localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) using 1
        ext u; rw [Function.update_of_ne hij])
    (fun i _ ↦ by simp)
  simp_rw [compactWarpageFieldHetero_def]
  simpa only [mul_ite, mul_zero, Finset.sum_ite_eq', hj, ite_true] using hsum

/-- Exact chain-and-product-rule derivative of the per-chiplet `Tref` warpage field with respect
to chiplet `j`'s y-coordinate `yi j`. -/
theorem hasDerivAt_compactWarpageFieldHetero_yi {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α b : ℝ) (T : (ι → ℝ) → (ι → ℝ) → ℝ → ℝ → ℝ)
    (Tref kx ky lam c xi yi : ι → ℝ) (x y : ℝ) {j : ι} (hj : j ∈ s) {dT : ℝ}
    (hT : HasDerivAt (fun u ↦ T xi (Function.update yi j u) x y) dT (yi j)) :
    HasDerivAt
      (fun u ↦ compactWarpageFieldHetero s α b (T xi (Function.update yi j u))
        Tref kx ky lam c xi (Function.update yi j u) x y)
      (α * (dT * (∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) +
        (T xi yi x y - Tref j) * (-(2 * ky j ^ 2 * (y - yi j) + lam j * ky j))))
      (yi j) := by
  have hsum := hasDerivAt_hetero_sum s α b
    (fun u ↦ T xi (Function.update yi j u) x y)
    (fun i u ↦ localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (Function.update yi j u i) x y)
    (T xi yi x y) Tref
    (fun i ↦ localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y)
    (fun i ↦ if i = j then -(2 * ky j ^ 2 * (y - yi j) + lam j * ky j) else 0)
    hT (by simp)
    (fun i _ ↦ by
      by_cases hij : i = j
      · subst hij
        simpa only [ite_true, Function.update_self] using
          hasDerivAt_localWarpage_yi (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y
      · simp only [hij, ite_false]
        convert hasDerivAt_const (yi j)
          (localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) using 1
        ext u; rw [Function.update_of_ne hij])
    (fun i _ ↦ by simp)
  simp_rw [compactWarpageFieldHetero_def]
  simpa only [mul_ite, mul_zero, Finset.sum_ite_eq', hj, ite_true] using hsum

/-- Spatial x-derivative of the shared-`Tref` compact warpage field `W(x, y)`. -/
theorem hasDerivAt_compactWarpageField_x {ι : Type*} (s : Finset ι) (α Tref b : ℝ)
    (T : ℝ → ℝ → ℝ) (kx ky lam c xi yi : ι → ℝ) (x y : ℝ) {dTx : ℝ}
    (hT : HasDerivAt (fun t ↦ T t y) dTx x) :
    HasDerivAt (fun t ↦ compactWarpageField s α Tref b T kx ky lam c xi yi t y)
      (α * (dTx * (∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) +
        (T x y - Tref) * (∑ i ∈ s, (2 * kx i ^ 2 * (x - xi i) + lam i * kx i)))) x := by
  have hw : HasDerivAt
      (fun t ↦ ∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) t y)
      (∑ i ∈ s, (2 * kx i ^ 2 * (x - xi i) + lam i * kx i)) x :=
    HasDerivAt.fun_sum fun i _ ↦
      hasDerivAt_localWarpage_x (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y
  have hfn : (fun t ↦ compactWarpageField s α Tref b T kx ky lam c xi yi t y) =
      fun t ↦ α * ((T t y - Tref) *
        ∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) t y) + b := by
    ext t; rw [compactWarpageField_eq_factorized, mul_assoc]
  rw [hfn]
  exact (((hT.sub_const Tref).fun_mul hw).const_mul α).add_const b

/-- Spatial y-derivative of the shared-`Tref` compact warpage field `W(x, y)`. -/
theorem hasDerivAt_compactWarpageField_y {ι : Type*} (s : Finset ι) (α Tref b : ℝ)
    (T : ℝ → ℝ → ℝ) (kx ky lam c xi yi : ι → ℝ) (x y : ℝ) {dTy : ℝ}
    (hT : HasDerivAt (fun t ↦ T x t) dTy y) :
    HasDerivAt (fun t ↦ compactWarpageField s α Tref b T kx ky lam c xi yi x t)
      (α * (dTy * (∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) +
        (T x y - Tref) * (∑ i ∈ s, (2 * ky i ^ 2 * (y - yi i) + lam i * ky i)))) y := by
  have hw : HasDerivAt
      (fun t ↦ ∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x t)
      (∑ i ∈ s, (2 * ky i ^ 2 * (y - yi i) + lam i * ky i)) y :=
    HasDerivAt.fun_sum fun i _ ↦
      hasDerivAt_localWarpage_y (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y
  have hfn : (fun t ↦ compactWarpageField s α Tref b T kx ky lam c xi yi x t) =
      fun t ↦ α * ((T x t - Tref) *
        ∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x t) + b := by
    ext t; rw [compactWarpageField_eq_factorized, mul_assoc]
  rw [hfn]
  exact (((hT.sub_const Tref).fun_mul hw).const_mul α).add_const b

private lemma finset_sup'_sub_inf'_const_mul_add {κ : Type*} {G : Finset κ} (hG : G.Nonempty)
    (α b : ℝ) (f : κ → ℝ) :
    G.sup' hG (fun p ↦ α * f p + b) - G.inf' hG (fun p ↦ α * f p + b) =
      |α| * (G.sup' hG f - G.inf' hG f) := by
  have h1 := warpageMetric_const_add G hG b (fun p ↦ α * f p)
  have h2 := warpageMetric_const_mul G hG α f
  simp only [warpageMetric_def] at h1 h2
  have hcomm : (fun p ↦ α * f p + b) = fun p ↦ b + α * f p := by ext p; ring
  rw [hcomm, h1, h2]

/-- Over any nonempty finite evaluation grid `G`, the peak-to-valley warpage metric
`sup' G W - inf' G W` scales by `|α|` and is completely independent of the global bias `b`. -/
theorem warpage_peakToValley_scale {ι : Type*} (s : Finset ι) {G : Finset (ℝ × ℝ)}
    (hG : G.Nonempty) (α Tref b : ℝ) (T : ℝ → ℝ → ℝ) (kx ky lam c xi yi : ι → ℝ) :
    G.sup' hG (fun p ↦ compactWarpageField s α Tref b T kx ky lam c xi yi p.1 p.2) -
      G.inf' hG (fun p ↦ compactWarpageField s α Tref b T kx ky lam c xi yi p.1 p.2) =
      |α| * (G.sup' hG (fun p ↦
          compactWarpageField s 1 Tref 0 T kx ky lam c xi yi p.1 p.2) -
        G.inf' hG (fun p ↦
          compactWarpageField s 1 Tref 0 T kx ky lam c xi yi p.1 p.2)) := by
  simp_rw [compactWarpageField_def, one_mul, add_zero]
  exact finset_sup'_sub_inf'_const_mul_add hG α b _

/-- Over any nonempty finite evaluation grid `G`, the peak-to-valley warpage metric of
`compactWarpageField` is completely independent of the global bias `b`. -/
theorem warpage_peakToValley_indep_bias {ι : Type*} (s : Finset ι) {G : Finset (ℝ × ℝ)}
    (hG : G.Nonempty) (α Tref b₁ b₂ : ℝ) (T : ℝ → ℝ → ℝ) (kx ky lam c xi yi : ι → ℝ) :
    G.sup' hG (fun p ↦ compactWarpageField s α Tref b₁ T kx ky lam c xi yi p.1 p.2) -
      G.inf' hG (fun p ↦ compactWarpageField s α Tref b₁ T kx ky lam c xi yi p.1 p.2) =
      G.sup' hG (fun p ↦ compactWarpageField s α Tref b₂ T kx ky lam c xi yi p.1 p.2) -
      G.inf' hG (fun p ↦ compactWarpageField s α Tref b₂ T kx ky lam c xi yi p.1 p.2) := by
  rw [warpage_peakToValley_scale s hG α Tref b₁, warpage_peakToValley_scale s hG α Tref b₂]

/-- Peak-to-valley scaling and bias independence for `compactWarpageFieldHetero`. -/
theorem warpageHetero_peakToValley_scale {ι : Type*} (s : Finset ι) {G : Finset (ℝ × ℝ)}
    (hG : G.Nonempty) (α b : ℝ) (T : ℝ → ℝ → ℝ) (Tref kx ky lam c xi yi : ι → ℝ) :
    G.sup' hG (fun p ↦ compactWarpageFieldHetero s α b T Tref kx ky lam c xi yi p.1 p.2) -
      G.inf' hG (fun p ↦ compactWarpageFieldHetero s α b T Tref kx ky lam c xi yi p.1 p.2) =
      |α| * (G.sup' hG (fun p ↦
          compactWarpageFieldHetero s 1 0 T Tref kx ky lam c xi yi p.1 p.2) -
        G.inf' hG (fun p ↦
          compactWarpageFieldHetero s 1 0 T Tref kx ky lam c xi yi p.1 p.2)) := by
  simp_rw [compactWarpageFieldHetero_def, one_mul, add_zero]
  exact finset_sup'_sub_inf'_const_mul_add hG α b _

/-- Bias independence of the peak-to-valley warpage metric for `compactWarpageFieldHetero`. -/
theorem warpageHetero_peakToValley_indep_bias {ι : Type*} (s : Finset ι) {G : Finset (ℝ × ℝ)}
    (hG : G.Nonempty) (α b₁ b₂ : ℝ) (T : ℝ → ℝ → ℝ) (Tref kx ky lam c xi yi : ι → ℝ) :
    G.sup' hG (fun p ↦ compactWarpageFieldHetero s α b₁ T Tref kx ky lam c xi yi p.1 p.2) -
      G.inf' hG (fun p ↦ compactWarpageFieldHetero s α b₁ T Tref kx ky lam c xi yi p.1 p.2) =
      G.sup' hG (fun p ↦ compactWarpageFieldHetero s α b₂ T Tref kx ky lam c xi yi p.1 p.2) -
      G.inf' hG (fun p ↦ compactWarpageFieldHetero s α b₂ T Tref kx ky lam c xi yi p.1 p.2) := by
  rw [warpageHetero_peakToValley_scale s hG α b₁, warpageHetero_peakToValley_scale s hG α b₂]

/-- Parameter-vector evaluation of the shared-`Tref` model on `N` chiplets, unpacking global
parameters `(α, Tref, b) : ℝ × ℝ × ℝ` and per-chiplet parameters
`(kxᵢ, kyᵢ, λᵢ, cᵢ) : ℝ × ℝ × ℝ × ℝ`. -/
def sharedWarpageParamEval (N : ℕ)
    (γ : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ × ℝ × ℝ))
    (T : ℝ → ℝ → ℝ) (xi yi : Fin N → ℝ) (x y : ℝ) : ℝ :=
  compactWarpageField Finset.univ γ.1.1 γ.1.2.1 γ.1.2.2 T
    (fun i ↦ (γ.2 i).1) (fun i ↦ (γ.2 i).2.1)
    (fun i ↦ (γ.2 i).2.2.1) (fun i ↦ (γ.2 i).2.2.2) xi yi x y

/-- Definitional expansion of `ChipletPlacement.sharedWarpageParamEval`. -/
theorem sharedWarpageParamEval_def (N : ℕ)
    (γ : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ × ℝ × ℝ))
    (T : ℝ → ℝ → ℝ) (xi yi : Fin N → ℝ) (x y : ℝ) :
    sharedWarpageParamEval N γ T xi yi x y =
      compactWarpageField Finset.univ γ.1.1 γ.1.2.1 γ.1.2.2 T
        (fun i ↦ (γ.2 i).1) (fun i ↦ (γ.2 i).2.1)
        (fun i ↦ (γ.2 i).2.2.1) (fun i ↦ (γ.2 i).2.2.2) xi yi x y := rfl

/-- Parameter-vector evaluation of the per-chiplet-`Tref` model on `N` chiplets, unpacking global
parameters `(α, b) : ℝ × ℝ` and per-chiplet parameters
`(kxᵢ, kyᵢ, λᵢ, cᵢ, Trefᵢ) : ℝ × ℝ × ℝ × ℝ × ℝ`. -/
def heteroWarpageParamEval (N : ℕ)
    (γ : (ℝ × ℝ) × (Fin N → ℝ × ℝ × ℝ × ℝ × ℝ))
    (T : ℝ → ℝ → ℝ) (xi yi : Fin N → ℝ) (x y : ℝ) : ℝ :=
  compactWarpageFieldHetero Finset.univ γ.1.1 γ.1.2 T
    (fun i ↦ (γ.2 i).2.2.2.2) (fun i ↦ (γ.2 i).1) (fun i ↦ (γ.2 i).2.1)
    (fun i ↦ (γ.2 i).2.2.1) (fun i ↦ (γ.2 i).2.2.2.1) xi yi x y

/-- Definitional expansion of `ChipletPlacement.heteroWarpageParamEval`. -/
theorem heteroWarpageParamEval_def (N : ℕ)
    (γ : (ℝ × ℝ) × (Fin N → ℝ × ℝ × ℝ × ℝ × ℝ))
    (T : ℝ → ℝ → ℝ) (xi yi : Fin N → ℝ) (x y : ℝ) :
    heteroWarpageParamEval N γ T xi yi x y =
      compactWarpageFieldHetero Finset.univ γ.1.1 γ.1.2 T
        (fun i ↦ (γ.2 i).2.2.2.2) (fun i ↦ (γ.2 i).1) (fun i ↦ (γ.2 i).2.1)
        (fun i ↦ (γ.2 i).2.2.1) (fun i ↦ (γ.2 i).2.2.2.1) xi yi x y := rfl

/-- The shared-`Tref` compact warpage parameterization `{α, Tref, b, {kxᵢ, kyᵢ, λᵢ, cᵢ}_{i=1}^N}`
has real parameter dimension `4 * N + 3`. -/
theorem compactWarpageField_param_count (N : ℕ) :
    Module.finrank ℝ ((ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ × ℝ × ℝ)) = 4 * N + 3 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi_fintype (R := ℝ), Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- The heterogeneous-`Tref` compact warpage parameterization
`{α, b, {kxᵢ, kyᵢ, λᵢ, cᵢ, Trefᵢ}_{i=1}^N}` has real parameter dimension `5 * N + 2`. -/
theorem compactWarpageFieldHetero_param_count (N : ℕ) :
    Module.finrank ℝ ((ℝ × ℝ) × (Fin N → ℝ × ℝ × ℝ × ℝ × ℝ)) = 5 * N + 2 := by
  rw [Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi_fintype (R := ℝ), Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- The real parameter dimension `5 * N + 2` of the heterogeneous reference-temperature warpage
model strictly differs from `5 * N + 3` for every chiplet count `N`. -/
theorem compactWarpageFieldHetero_param_count_ne_erratum (N : ℕ) :
    Module.finrank ℝ ((ℝ × ℝ) × (Fin N → ℝ × ℝ × ℝ × ℝ × ℝ)) ≠ 5 * N + 3 := by
  rw [compactWarpageFieldHetero_param_count]
  omega

end TotalWarpage

end ChipletPlacement
