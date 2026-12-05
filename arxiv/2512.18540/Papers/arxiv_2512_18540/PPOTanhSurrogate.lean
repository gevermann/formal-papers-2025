module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cao, Luca Furieri, "Distributed
   Control of Network Systems in the Space of Stabilizing Graph Neural Network Policies",
   arXiv:2512.18540 (v2), https://arxiv.org/abs/2512.18540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18540.PPODensityTransform
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Tanh Direction Squashing, PPO Policy Ratio, and Clipped Surrogate

Formalizes the concrete hyperbolic tangent / inverse hyperbolic tangent direction squashing
diffeomorphism (`vecTanh` / `vecArtanh`), sup-norm bounds (`‖vecTanh d‖ ≤ 1`), Fréchet derivatives,
Jacobian log-determinant cancellation, transformed action density `ppoActionDensity`, PPO
importance sampling ratio `ppoPolicyRatio`, and the PPO clipped surrogate objective
`ppoClippedSurrogate` from `arXiv:2512.18540v2` (Sections 3.1, 3.3, and 4.1).

## Main declarations

- `realArtanh`, `vecTanh`, `vecArtanh`, `abs_realTanh_lt_one`, `norm_vecTanh_le_one`,
  `abs_realTanh_le_abs`, `norm_vecTanh_le_norm`, `realTanh_realArtanh`, `realArtanh_realTanh`,
  `vecTanh_vecArtanh`, `vecArtanh_vecTanh`, `hasDerivAt_realTanh`, `hasDerivAt_realArtanh`,
  `hasFDerivAt_vecTanh`, `hasFDerivAt_vecArtanh`, `det_fderiv_vecArtanh`,
  `log_det_fderiv_vecArtanh`, `ppoLogProb_vecTanh_eq`, `integral_ppoActionMap_vecTanh`:
  concrete `tanh` / `artanh` squashing diffeomorphism, norm bounds, and Jacobian log-determinant.
- `ppoActionDensity`, `ppoActionDensity_def`, `ppoActionDensity_apply`, `ppoActionDensity_pos`,
  `ppoPolicyRatio`, `ppoPolicyRatio_def`, `ppoPolicyRatio_apply`, `log_ppoActionDensity_eq`,
  `exp_ppoLogProb_sub_eq_ppoPolicyRatio`, `ppoPolicyRatio_vecTanh_eq`,
  `ppoPolicyRatio_vecTanh_shared`: transformed control action density, PPO importance ratio,
  and Jacobian cancellation.
- `ppoClippedSurrogate`, `ppoClippedSurrogate_def`, `ppoClippedSurrogate_apply`,
  `abs_ppoClippedSurrogate_le`, `abs_ppoClippedSurrogate_le_of_nonneg`,
  `ppoClippedSurrogate_le_of_nonneg`, `ppoClippedSurrogate_eq_mul_of_abs_sub_le`:
  PPO clipped surrogate objective and bounds.

## Source correspondence

- `arXiv:2512.18540v2`, Section 3.3 (*Practical Implementation with PPO*) and Section 4.1
  (*Environment and Setup*).
-/

@[expose] public section

namespace Papers.arxiv_2512_18540

open MeasureTheory Set

/-! ### 1. Concrete Tanh Squashing Diffeomorphism -/

/-- Inverse hyperbolic tangent `artanh(y) = (1 / 2) * log ((1 + y) / (1 - y))`. -/
noncomputable def realArtanh (y : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + y) / (1 - y))

/-- Definitional unfolding of `realArtanh`. -/
theorem realArtanh_def (y : ℝ) :
    realArtanh y = (1 / 2) * Real.log ((1 + y) / (1 - y)) :=
  rfl

/-- Evaluation of `realArtanh` at `0`. -/
@[simp]
theorem realArtanh_zero : realArtanh 0 = 0 := by
  simp [realArtanh]

/-- Coordinatewise hyperbolic tangent squashing map `vecTanh(d)_i = tanh(d_i)`. -/
noncomputable def vecTanh {m : ℕ} (d : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ Real.tanh (d i)

/-- Definitional unfolding of `vecTanh`. -/
theorem vecTanh_def {m : ℕ} (d : Fin m → ℝ) :
    vecTanh d = fun i ↦ Real.tanh (d i) :=
  rfl

/-- Coordinatewise evaluation of `vecTanh`. -/
@[simp, grind =]
theorem vecTanh_apply {m : ℕ} (d : Fin m → ℝ) (i : Fin m) :
    vecTanh d i = Real.tanh (d i) :=
  rfl

/-- Zero evaluation of `vecTanh`. -/
@[simp]
theorem vecTanh_zero {m : ℕ} : vecTanh (0 : Fin m → ℝ) = 0 := by
  ext i
  simp

/-- Coordinatewise inverse hyperbolic tangent map `vecArtanh(z)_i = realArtanh(z_i)`. -/
noncomputable def vecArtanh {m : ℕ} (z : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ realArtanh (z i)

/-- Definitional unfolding of `vecArtanh`. -/
theorem vecArtanh_def {m : ℕ} (z : Fin m → ℝ) :
    vecArtanh z = fun i ↦ realArtanh (z i) :=
  rfl

/-- Coordinatewise evaluation of `vecArtanh`. -/
@[simp, grind =]
theorem vecArtanh_apply {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    vecArtanh z i = realArtanh (z i) :=
  rfl

/-- Zero evaluation of `vecArtanh`. -/
@[simp]
theorem vecArtanh_zero {m : ℕ} : vecArtanh (0 : Fin m → ℝ) = 0 := by
  ext i
  simp

/-- Strict bound `|Real.tanh x| < 1` for all `x : ℝ`. -/
theorem abs_realTanh_lt_one (x : ℝ) : |Real.tanh x| < 1 :=
  Real.abs_tanh_lt_one x

/-- Sup-norm bound `‖vecTanh d‖ ≤ 1` for all `d : Fin m → ℝ`, ensuring `|D_t| ≤ 1`. -/
theorem norm_vecTanh_le_one {m : ℕ} (d : Fin m → ℝ) : ‖vecTanh d‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [vecTanh_apply, Real.norm_eq_abs]
  exact (abs_realTanh_lt_one (d i)).le

/-- Derivative of `Real.tanh` at `x`: `HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x`. -/
theorem hasDerivAt_realTanh (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh
  have hfun : (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh :=
    funext fun t ↦ (Real.tanh_eq_sinh_div_cosh t).symm
  have hval : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
      1 - Real.tanh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh]
  rwa [hfun, hval] at hdiv

/-- Contraction bound `|Real.tanh x| ≤ |x|` for all `x : ℝ` (along with `Real.tanh 0 = 0`). -/
theorem abs_realTanh_le_abs (x : ℝ) : |Real.tanh x| ≤ |x| := by
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv Real.tanh t‖ ≤ (1 : ℝ) := by
    intro t _
    rw [(hasDerivAt_realTanh t).deriv, Real.norm_eq_abs]
    have hsq_le : Real.tanh t ^ 2 ≤ 1 :=
      (sq_le_one_iff_abs_le_one (Real.tanh t)).mpr (abs_realTanh_lt_one t).le
    rw [abs_of_nonneg (sub_nonneg.mpr hsq_le)]
    linarith [sq_nonneg (Real.tanh t)]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hasDerivAt_realTanh t).differentiableAt) hbound
    (Set.mem_univ 0) (Set.mem_univ x)
  simpa [Real.tanh_zero, Real.norm_eq_abs] using hmvt

/-- Sup-norm contraction bound `‖vecTanh d‖ ≤ ‖d‖` for all `d : Fin m → ℝ`. -/
theorem norm_vecTanh_le_norm {m : ℕ} (d : Fin m → ℝ) : ‖vecTanh d‖ ≤ ‖d‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg d)]
  intro i
  rw [vecTanh_apply, Real.norm_eq_abs]
  exact (abs_realTanh_le_abs (d i)).trans (norm_le_pi_norm d i)

/-- Right-inverse identity `Real.tanh (realArtanh y) = y` for `|y| < 1`. -/
theorem realTanh_realArtanh {y : ℝ} (hy : |y| < 1) :
    Real.tanh (realArtanh y) = y := by
  have hyIoo : y ∈ Set.Ioo (-1) 1 := abs_lt.mp hy
  have hyIcc : y ∈ Set.Icc (-1) 1 := ⟨hyIoo.1.le, hyIoo.2.le⟩
  rw [realArtanh_def, ← Real.artanh_eq_half_log hyIcc]
  exact Real.tanh_artanh hyIoo

/-- Left-inverse identity `realArtanh (Real.tanh x) = x` for all `x : ℝ`. -/
theorem realArtanh_realTanh (x : ℝ) :
    realArtanh (Real.tanh x) = x := by
  have hxIoo : Real.tanh x ∈ Set.Ioo (-1) 1 := abs_lt.mp (abs_realTanh_lt_one x)
  have hxIcc : Real.tanh x ∈ Set.Icc (-1) 1 := ⟨hxIoo.1.le, hxIoo.2.le⟩
  rw [realArtanh_def, ← Real.artanh_eq_half_log hxIcc]
  exact Real.artanh_tanh x

/-- Vector right-inverse identity `vecTanh (vecArtanh z) = z` when `∀ i, |z i| < 1`. -/
theorem vecTanh_vecArtanh {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, |z i| < 1) :
    vecTanh (vecArtanh z) = z := by
  ext i
  exact realTanh_realArtanh (hz i)

/-- Vector left-inverse identity `vecArtanh (vecTanh d) = d` for all `d : Fin m → ℝ`. -/
@[simp]
theorem vecArtanh_vecTanh {m : ℕ} (d : Fin m → ℝ) :
    vecArtanh (vecTanh d) = d := by
  ext i
  exact realArtanh_realTanh (d i)

/-- Derivative of `realArtanh` at `y` with `|y| < 1`:
`HasDerivAt realArtanh (1 / (1 - y ^ 2)) y`. -/
theorem hasDerivAt_realArtanh {y : ℝ} (hy : |y| < 1) :
    HasDerivAt realArtanh (1 / (1 - y ^ 2)) y := by
  have hy_lt : -1 < y ∧ y < 1 := abs_lt.mp hy
  have hpos1 : 0 < 1 + y := by linarith
  have hpos2 : 0 < 1 - y := by linarith
  have hsq : 1 - y ^ 2 ≠ 0 := by nlinarith
  have hfrac_pos : 0 < (1 + y) / (1 - y) := div_pos hpos1 hpos2
  have hquot := ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).div
    ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)) hpos2.ne'
  have hhalf := (hquot.log hfrac_pos.ne').const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) *
      (((0 + 1) * (1 - y) - (1 + y) * (0 - 1)) / (1 - y) ^ 2 / ((1 + y) / (1 - y))) =
      1 / (1 - y ^ 2) := by
    field_simp [hpos1.ne', hpos2.ne', hsq]
    ring
  have hfun : (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (((fun _ : ℝ ↦ (1 : ℝ)) x + id x) /
      ((fun _ : ℝ ↦ (1 : ℝ)) x - id x))) = realArtanh := rfl
  rw [← hfun, ← hval]
  exact hhalf

private lemma hasFDerivAt_coordMap {m : ℕ} (φ : ℝ → ℝ) {φ' : Fin m → ℝ} {x : Fin m → ℝ}
    (hφ : ∀ i : Fin m, HasDerivAt φ (φ' i) (x i)) :
    HasFDerivAt (fun y : Fin m → ℝ ↦ fun i : Fin m ↦ φ (y i)) (coordDiagCLM φ') x := by
  have hpi : HasFDerivAt (fun y : Fin m → ℝ ↦ fun i : Fin m ↦ φ (y i))
      (ContinuousLinearMap.pi fun i : Fin m ↦
        φ' i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) x := by
    refine hasFDerivAt_pi.2 fun i ↦ ?_
    have hproj : HasFDerivAt (fun y : Fin m → ℝ ↦ y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) x :=
      hasFDerivAt_apply i x
    exact (hφ i).comp_hasFDerivAt x hproj
  have hmap : (ContinuousLinearMap.pi fun i : Fin m ↦
      φ' i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) =
      coordDiagCLM φ' := by
    ext v i; simp
  rwa [hmap] at hpi

/-- Fréchet derivative of `vecTanh` at `d : Fin m → ℝ`. -/
theorem hasFDerivAt_vecTanh {m : ℕ} (d : Fin m → ℝ) :
    HasFDerivAt vecTanh (coordDiagCLM fun i ↦ 1 - Real.tanh (d i) ^ 2) d :=
  hasFDerivAt_coordMap Real.tanh fun i ↦ hasDerivAt_realTanh (d i)

/-- Fréchet derivative of `vecArtanh` at `z : Fin m → ℝ` when `∀ i, |z i| < 1`. -/
theorem hasFDerivAt_vecArtanh {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, |z i| < 1) :
    HasFDerivAt vecArtanh (coordDiagCLM fun i ↦ 1 / (1 - (z i) ^ 2)) z :=
  hasFDerivAt_coordMap realArtanh fun i ↦ hasDerivAt_realArtanh (hz i)

/-- Closed-form `fderiv ℝ vecArtanh z` for `∀ i, |z i| < 1`. -/
theorem fderiv_vecArtanh {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, |z i| < 1) :
    fderiv ℝ vecArtanh z = coordDiagCLM fun i ↦ 1 / (1 - (z i) ^ 2) :=
  (hasFDerivAt_vecArtanh hz).fderiv

/-- Jacobian determinant `(fderiv ℝ vecArtanh z).det = ∏ i, 1 / (1 - (z i) ^ 2)` for
`∀ i, |z i| < 1`. -/
theorem det_fderiv_vecArtanh {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, |z i| < 1) :
    (fderiv ℝ vecArtanh z).det = ∏ i : Fin m, 1 / (1 - (z i) ^ 2) := by
  rw [fderiv_vecArtanh hz, det_coordDiagCLM]

/-- Log-Jacobian determinant of `vecArtanh` at `z` with `∀ i, |z i| < 1`:
`Real.log |(fderiv ℝ vecArtanh z).det| = - ∑ i : Fin m, Real.log (1 - (z i) ^ 2)`. -/
theorem log_det_fderiv_vecArtanh {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, |z i| < 1) :
    Real.log |(fderiv ℝ vecArtanh z).det| = - ∑ i : Fin m, Real.log (1 - (z i) ^ 2) := by
  have hpos : ∀ i : Fin m, 0 < 1 - (z i) ^ 2 := fun i ↦
    sub_pos.mpr ((sq_lt_one_iff_abs_lt_one (z i)).mpr (hz i))
  have hprod_pos : 0 < ∏ i : Fin m, 1 / (1 - (z i) ^ 2) :=
    Finset.prod_pos fun i _ ↦ div_pos one_pos (hpos i)
  rw [det_fderiv_vecArtanh hz, abs_of_pos hprod_pos,
    Real.log_prod fun i _ ↦ (div_pos one_pos (hpos i)).ne']
  simp_rw [one_div, Real.log_inv, Finset.sum_neg_distrib]

/-- PPO log-probability formula specialized to `vecTanh` / `vecArtanh` squashing. -/
theorem ppoLogProb_vecTanh_eq {m : ℕ} {pD : (Fin m → ℝ) → ℝ}
    {z : Fin m → ℝ} {mag : ℝ}
    (hz : ∀ i, |z i| < 1) (hpD : 0 < pD (vecArtanh z)) (hmag : 0 < mag) :
    Real.log (pD (vecArtanh z) * |(mag⁻¹ • fderiv ℝ vecArtanh z).det|) =
      Real.log (pD (vecArtanh z)) - (m : ℝ) * Real.log mag -
        ∑ i : Fin m, Real.log (1 - (z i) ^ 2) := by
  have hdet_ne : (fderiv ℝ vecArtanh z).det ≠ 0 := by
    rw [det_fderiv_vecArtanh hz]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (div_pos one_pos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one (z i)).mpr (hz i)))).ne'
  rw [ppoLogProb_eq hpD hmag hdet_ne, log_det_fderiv_vecArtanh hz]
  ring

/-- Pushforward integral identity for `ppoActionMap` with `vecTanh` squashing on `Fin m → ℝ`. -/
theorem integral_ppoActionMap_vecTanh
    {m : ℕ} (uBase : Fin m → ℝ) {mag : ℝ} (hmag : 0 < mag)
    {s : Set (Fin m → ℝ)} (hs : MeasurableSet s)
    (φ pD : (Fin m → ℝ) → ℝ) :
    ∫ u in ppoActionMap uBase mag vecTanh '' s,
      φ u * (pD (vecArtanh (ppoNormalizedDirection uBase mag u)) * mag ^ (-(m : ℤ)) *
        |(coordDiagCLM fun i : Fin m ↦
          1 / (1 - (ppoNormalizedDirection uBase mag u i) ^ 2)).det|) =
    ∫ d in s, φ (ppoActionMap uBase mag vecTanh d) * pD d := by
  refine integral_ppoActionMap uBase hmag hs isOpen_univ (subset_univ s)
    (DgInv := fun z : Fin m → ℝ ↦ coordDiagCLM fun i : Fin m ↦ 1 / (1 - (z i) ^ 2))
    (fun d _ ↦ hasFDerivAt_vecTanh d) ?_ (fun d _ ↦ vecArtanh_vecTanh d) φ pD
  rintro z ⟨d, -, rfl⟩
  exact hasFDerivAt_vecArtanh fun i ↦ abs_realTanh_lt_one (d i)

/-! ### 2. PPO Importance Sampling Ratio and Clipped Surrogate Objective -/

/-- Transformed control action density `pD (gInv z) * |(mag⁻¹ • DgInv).det|` induced by the
change of variables `u = uBase + mag * g(d)` with normalized direction `z = (u - uBase) / mag`. -/
noncomputable def ppoActionDensity {m : ℕ} (pD : (Fin m → ℝ) → ℝ)
    (gInv : (Fin m → ℝ) → (Fin m → ℝ)) (z : Fin m → ℝ) (mag : ℝ)
    (DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) : ℝ :=
  pD (gInv z) * |(mag⁻¹ • DgInv).det|

/-- Definitional unfolding of `ppoActionDensity`. -/
theorem ppoActionDensity_def {m : ℕ} (pD : (Fin m → ℝ) → ℝ)
    (gInv : (Fin m → ℝ) → (Fin m → ℝ)) (z : Fin m → ℝ) (mag : ℝ)
    (DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    ppoActionDensity pD gInv z mag DgInv = pD (gInv z) * |(mag⁻¹ • DgInv).det| :=
  rfl

/-- Evaluation lemma for `ppoActionDensity`. -/
@[simp, grind =]
theorem ppoActionDensity_apply {m : ℕ} (pD : (Fin m → ℝ) → ℝ)
    (gInv : (Fin m → ℝ) → (Fin m → ℝ)) (z : Fin m → ℝ) (mag : ℝ)
    (DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    ppoActionDensity pD gInv z mag DgInv = pD (gInv z) * |(mag⁻¹ • DgInv).det| :=
  rfl

/-- Positivity of `ppoActionDensity` when `0 < pD (gInv z)`, `0 < mag`, and `DgInv.det ≠ 0`. -/
theorem ppoActionDensity_pos {m : ℕ} {pD : (Fin m → ℝ) → ℝ}
    {gInv : (Fin m → ℝ) → (Fin m → ℝ)} {z : Fin m → ℝ}
    {mag : ℝ} {DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hpD : 0 < pD (gInv z)) (hmag : 0 < mag) (hdet : DgInv.det ≠ 0) :
    0 < ppoActionDensity pD gInv z mag DgInv := by
  rw [ppoActionDensity_apply, abs_det_fderiv_comp_ppoNormalizedDirection hmag DgInv]
  exact mul_pos hpD (mul_pos (zpow_pos hmag _) (abs_pos.mpr hdet))

/-- PPO importance sampling ratio between the transformed control action densities under the
current policy `(pD, gInv, z, mag, DgInv)` and old policy `(pD_old, gInv_old, z_old, mag_old,
DgInv_old)`. -/
noncomputable def ppoPolicyRatio {m : ℕ}
    (pD : (Fin m → ℝ) → ℝ) (gInv : (Fin m → ℝ) → (Fin m → ℝ))
    (z : Fin m → ℝ) (mag : ℝ) (DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (pD_old : (Fin m → ℝ) → ℝ) (gInv_old : (Fin m → ℝ) → (Fin m → ℝ))
    (z_old : Fin m → ℝ) (mag_old : ℝ) (DgInv_old : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) : ℝ :=
  ppoActionDensity pD gInv z mag DgInv /
    ppoActionDensity pD_old gInv_old z_old mag_old DgInv_old

/-- Definitional unfolding of `ppoPolicyRatio`. -/
theorem ppoPolicyRatio_def {m : ℕ}
    (pD : (Fin m → ℝ) → ℝ) (gInv : (Fin m → ℝ) → (Fin m → ℝ))
    (z : Fin m → ℝ) (mag : ℝ) (DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (pD_old : (Fin m → ℝ) → ℝ) (gInv_old : (Fin m → ℝ) → (Fin m → ℝ))
    (z_old : Fin m → ℝ) (mag_old : ℝ) (DgInv_old : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    ppoPolicyRatio pD gInv z mag DgInv pD_old gInv_old z_old mag_old DgInv_old =
      ppoActionDensity pD gInv z mag DgInv /
        ppoActionDensity pD_old gInv_old z_old mag_old DgInv_old :=
  rfl

/-- Evaluation lemma for `ppoPolicyRatio`. -/
@[simp, grind =]
theorem ppoPolicyRatio_apply {m : ℕ}
    (pD : (Fin m → ℝ) → ℝ) (gInv : (Fin m → ℝ) → (Fin m → ℝ))
    (z : Fin m → ℝ) (mag : ℝ) (DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (pD_old : (Fin m → ℝ) → ℝ) (gInv_old : (Fin m → ℝ) → (Fin m → ℝ))
    (z_old : Fin m → ℝ) (mag_old : ℝ) (DgInv_old : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    ppoPolicyRatio pD gInv z mag DgInv pD_old gInv_old z_old mag_old DgInv_old =
      ppoActionDensity pD gInv z mag DgInv /
        ppoActionDensity pD_old gInv_old z_old mag_old DgInv_old :=
  rfl

/-- Log-density change-of-variables identity expressed in terms of `ppoActionDensity`. -/
theorem log_ppoActionDensity_eq {m : ℕ} {pD : (Fin m → ℝ) → ℝ}
    {gInv : (Fin m → ℝ) → (Fin m → ℝ)} {z : Fin m → ℝ}
    {mag : ℝ} {DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hpD : 0 < pD (gInv z)) (hmag : 0 < mag) (hdet : DgInv.det ≠ 0) :
    Real.log (ppoActionDensity pD gInv z mag DgInv) =
      Real.log (pD (gInv z)) - (m : ℝ) * Real.log mag + Real.log |DgInv.det| := by
  rw [ppoActionDensity_apply]
  exact ppoLogProb_eq hpD hmag hdet

/-- Exponentiating the difference of PPO log-probabilities recovers the importance sampling
ratio `ppoPolicyRatio`. -/
theorem exp_ppoLogProb_sub_eq_ppoPolicyRatio {m : ℕ}
    {pD : (Fin m → ℝ) → ℝ} {gInv : (Fin m → ℝ) → (Fin m → ℝ)}
    {z : Fin m → ℝ} {mag : ℝ} {DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    {pD_old : (Fin m → ℝ) → ℝ} {gInv_old : (Fin m → ℝ) → (Fin m → ℝ)}
    {z_old : Fin m → ℝ} {mag_old : ℝ} {DgInv_old : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hpD : 0 < pD (gInv z)) (hpD_old : 0 < pD_old (gInv_old z_old))
    (hmag : 0 < mag) (hmag_old : 0 < mag_old)
    (hdet : DgInv.det ≠ 0) (hdet_old : DgInv_old.det ≠ 0) :
    Real.exp ((Real.log (pD (gInv z)) - (m : ℝ) * Real.log mag + Real.log |DgInv.det|) -
        (Real.log (pD_old (gInv_old z_old)) - (m : ℝ) * Real.log mag_old +
          Real.log |DgInv_old.det|)) =
      ppoPolicyRatio pD gInv z mag DgInv pD_old gInv_old z_old mag_old DgInv_old := by
  have hpos : 0 < ppoActionDensity pD gInv z mag DgInv :=
    ppoActionDensity_pos hpD hmag hdet
  have hpos_old : 0 < ppoActionDensity pD_old gInv_old z_old mag_old DgInv_old :=
    ppoActionDensity_pos hpD_old hmag_old hdet_old
  rw [← log_ppoActionDensity_eq hpD hmag hdet,
    ← log_ppoActionDensity_eq hpD_old hmag_old hdet_old,
    Real.exp_sub, Real.exp_log hpos, Real.exp_log hpos_old, ppoPolicyRatio_apply]

private lemma ppoActionDensity_vecTanh_eq {m : ℕ} (pD : (Fin m → ℝ) → ℝ)
    {z : Fin m → ℝ} {mag : ℝ} (hz : ∀ i, |z i| < 1) (hmag : 0 < mag) :
    ppoActionDensity pD vecArtanh z mag (fderiv ℝ vecArtanh z) =
      pD (vecArtanh z) * (mag⁻¹) ^ m * ∏ i : Fin m, 1 / (1 - (z i) ^ 2) := by
  have hpos : ∀ i : Fin m, 0 < 1 - (z i) ^ 2 := fun i ↦
    sub_pos.mpr ((sq_lt_one_iff_abs_lt_one (z i)).mpr (hz i))
  have hprod_pos : 0 < ∏ i : Fin m, 1 / (1 - (z i) ^ 2) :=
    Finset.prod_pos fun i _ ↦ div_pos one_pos (hpos i)
  rw [ppoActionDensity_apply, abs_det_fderiv_comp_ppoNormalizedDirection hmag,
    det_fderiv_vecArtanh hz, abs_of_pos hprod_pos, zpow_neg, zpow_natCast, inv_pow, mul_assoc]

/-- Simplified PPO importance sampling ratio under `vecTanh` squashing for normalized directions
`z` and `z_old` in `(-1, 1)^m` and positive magnitudes `mag` and `mag_old`. -/
theorem ppoPolicyRatio_vecTanh_eq {m : ℕ}
    {pD pD_old : (Fin m → ℝ) → ℝ} {z z_old : Fin m → ℝ} {mag mag_old : ℝ}
    (hz : ∀ i, |z i| < 1) (hz_old : ∀ i, |z_old i| < 1)
    (hmag : 0 < mag) (hmag_old : 0 < mag_old)
    (hpD_old : 0 < pD_old (vecArtanh z_old)) :
    ppoPolicyRatio pD vecArtanh z mag (fderiv ℝ vecArtanh z)
        pD_old vecArtanh z_old mag_old (fderiv ℝ vecArtanh z_old) =
      (pD (vecArtanh z) / pD_old (vecArtanh z_old)) * (mag_old / mag) ^ m *
        ∏ i : Fin m, (1 - (z_old i) ^ 2) / (1 - (z i) ^ 2) := by
  have hpD_old_ne : pD_old (vecArtanh z_old) ≠ 0 := hpD_old.ne'
  rw [ppoPolicyRatio_apply, ppoActionDensity_vecTanh_eq pD hz hmag,
    ppoActionDensity_vecTanh_eq pD_old hz_old hmag_old]
  have hmag_pow : (mag⁻¹) ^ m / (mag_old⁻¹) ^ m = (mag_old / mag) ^ m := by
    rw [← div_pow, inv_div_inv]
  have hprod_div : (∏ i : Fin m, 1 / (1 - (z i) ^ 2)) /
      (∏ i : Fin m, 1 / (1 - (z_old i) ^ 2)) =
      ∏ i : Fin m, (1 - (z_old i) ^ 2) / (1 - (z i) ^ 2) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [one_div, div_inv_eq_mul, inv_mul_eq_div]
  rw [← hmag_pow, ← hprod_div]
  field_simp [hpD_old_ne, hmag.ne', hmag_old.ne']

/-- When the current and old policies share the same normalized direction `z` and magnitude
`mag > 0`, all Jacobian determinant factors cancel in the `vecTanh` importance ratio. -/
theorem ppoPolicyRatio_vecTanh_shared {m : ℕ}
    {pD pD_old : (Fin m → ℝ) → ℝ} {z : Fin m → ℝ} {mag : ℝ}
    (hz : ∀ i, |z i| < 1) (hmag : 0 < mag)
    (hpD_old : 0 < pD_old (vecArtanh z)) :
    ppoPolicyRatio pD vecArtanh z mag (fderiv ℝ vecArtanh z)
        pD_old vecArtanh z mag (fderiv ℝ vecArtanh z) =
      pD (vecArtanh z) / pD_old (vecArtanh z) := by
  rw [ppoPolicyRatio_vecTanh_eq hz hz hmag hmag hpD_old, div_self hmag.ne', one_pow, mul_one]
  have hprod : (∏ i : Fin m, (1 - (z i) ^ 2) / (1 - (z i) ^ 2)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ div_self ?_
    exact (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one (z i)).mpr (hz i))).ne'
  rw [hprod, mul_one]

/-- PPO clipped surrogate objective `min (r * A) (max (1 - ε) (min (1 + ε) r) * A)` for
importance ratio `r`, advantage estimate `A`, and clipping parameter `ε`. -/
noncomputable def ppoClippedSurrogate (r A ε : ℝ) : ℝ :=
  min (r * A) (max (1 - ε) (min (1 + ε) r) * A)

/-- Definitional unfolding of `ppoClippedSurrogate`. -/
theorem ppoClippedSurrogate_def (r A ε : ℝ) :
    ppoClippedSurrogate r A ε = min (r * A) (max (1 - ε) (min (1 + ε) r) * A) :=
  rfl

/-- Evaluation lemma for `ppoClippedSurrogate`. -/
@[simp, grind =]
theorem ppoClippedSurrogate_apply (r A ε : ℝ) :
    ppoClippedSurrogate r A ε = min (r * A) (max (1 - ε) (min (1 + ε) r) * A) :=
  rfl

/-- Universal magnitude bound for the PPO clipped surrogate objective when `0 ≤ ε`:
`|ppoClippedSurrogate r A ε| ≤ max |r| (1 + ε) * |A|`. -/
theorem abs_ppoClippedSurrogate_le {r A ε : ℝ} (hε : 0 ≤ ε) :
    |ppoClippedSurrogate r A ε| ≤ max |r| (1 + ε) * |A| := by
  rw [ppoClippedSurrogate_apply]
  have hclip_abs : |max (1 - ε) (min (1 + ε) r)| ≤ 1 + ε := by
    rw [abs_le]
    constructor
    · exact le_max_of_le_left (by linarith)
    · exact max_le (by linarith) (min_le_left _ _)
  have h1 : |r * A| ≤ max |r| (1 + ε) * |A| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg A)
  have h2 : |max (1 - ε) (min (1 + ε) r) * A| ≤ max |r| (1 + ε) * |A| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hclip_abs.trans (le_max_right _ _)) (abs_nonneg A)
  rcases le_total (r * A) (max (1 - ε) (min (1 + ε) r) * A) with hle | hle
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hle]

/-- Sharp magnitude bound `|ppoClippedSurrogate r A ε| ≤ (1 + ε) * A` when `0 ≤ r`, `0 ≤ A`,
and `0 ≤ ε`. -/
theorem abs_ppoClippedSurrogate_le_of_nonneg {r A ε : ℝ}
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hε : 0 ≤ ε) :
    |ppoClippedSurrogate r A ε| ≤ (1 + ε) * A := by
  rw [ppoClippedSurrogate_apply]
  have hclip_nonneg : 0 ≤ max (1 - ε) (min (1 + ε) r) :=
    le_max_of_le_right (le_min (by linarith) hr)
  have hnonneg : 0 ≤ min (r * A) (max (1 - ε) (min (1 + ε) r) * A) :=
    le_min (mul_nonneg hr hA) (mul_nonneg hclip_nonneg hA)
  rw [abs_of_nonneg hnonneg]
  exact (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_right (max_le (by linarith) (min_le_left _ _)) hA)

/-- Upper bound `ppoClippedSurrogate r A ε ≤ (1 + ε) * |A|` for all `0 ≤ r`, `0 ≤ ε`, and
arbitrary signed advantage `A : ℝ`. -/
theorem ppoClippedSurrogate_le_of_nonneg {r A ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    ppoClippedSurrogate r A ε ≤ (1 + ε) * |A| := by
  rcases le_total 0 A with hA | hA
  · have habs := abs_ppoClippedSurrogate_le_of_nonneg hr hA hε
    rw [abs_of_nonneg hA]
    exact (le_abs_self _).trans habs
  · rw [ppoClippedSurrogate_apply]
    exact (min_le_left _ _).trans
      ((mul_nonpos_of_nonneg_of_nonpos hr hA).trans (by positivity))

/-- Inside the trust region `|r - 1| ≤ ε`, clipping is inactive and
`ppoClippedSurrogate r A ε = r * A`. -/
theorem ppoClippedSurrogate_eq_mul_of_abs_sub_le {r A ε : ℝ} (h : |r - 1| ≤ ε) :
    ppoClippedSurrogate r A ε = r * A := by
  obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp h
  have hmin : min (1 + ε) r = r := min_eq_right (by linarith)
  have hmax : max (1 - ε) (min (1 + ε) r) = r := by
    rw [hmin]
    exact max_eq_right (by linarith)
  rw [ppoClippedSurrogate_apply, hmax, min_self]

end Papers.arxiv_2512_18540
