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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Algebra.Module.Determinant

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# PPO Change-of-Variables Density Transformation

Formalizes the affine-magnitude squashed control action map `u = u_base + mag * g(d)`, its
normalized direction inverse `z = (u - u_base) / mag`, coordinatewise magnitude scaling,
Fréchet derivatives, Jacobian determinants, log-probability identities, and measure-theoretic
pushforward density theorems from `arXiv:2512.18540v2` (Section 3.3, equations (23)–(25)).

## Main declarations

- `ppoActionMap`, `ppoNormalizedDirection`, `ppoActionMapCoord`, `ppoNormalizedDirectionCoord`:
  affine-magnitude squashed action maps and their normalized direction inverses (both scalar and
  coordinatewise magnitude versions).
- `ppoActionMap_ppoNormalizedDirection`, `ppoNormalizedDirection_ppoActionMap`,
  `gInv_ppoNormalizedDirection_ppoActionMap`, `ppoActionMapCoord_ppoNormalizedDirectionCoord`,
  `ppoNormalizedDirectionCoord_ppoActionMapCoord`: inverse identities.
- `hasFDerivAt_ppoNormalizedDirection`, `hasFDerivAt_comp_ppoNormalizedDirection`,
  `abs_det_fderiv_comp_ppoNormalizedDirection`,
  `abs_det_fderiv_comp_ppoNormalizedDirection_fin_one`,
  `ppoLogProb_eq`, `ppoLogProb_eq_fin_one`, `coordDiagCLM`,
  `abs_det_fderiv_comp_ppoNormalizedDirectionCoord`, `ppoLogProbCoord_eq`: Fréchet derivatives,
  Jacobian determinants, and log-probability change-of-variables formulas.
- `integral_ppoActionMap_euclideanSpace`, `integral_ppoActionMap_euclideanSpace_univ`,
  `toLp_ppoActionMap`, `ppoNormalizedDirection_ofLp`, `integral_ppoActionMap`,
  `integral_ppoActionMapCoord`: measure-theoretic pushforward density theorems.

## Source correspondence

- `arXiv:2512.18540v2`, Section 3.3 (*Practical Implementation with PPO*), equations (23)–(25).
  In dimension `m`, scaling by scalar `mag > 0` introduces the Jacobian factor `mag ^ (-m)`
  (`-m * log mag` in log-space), matching (24)–(25) at `m = 1` (`ppoLogProb_eq_fin_one`) and
  coordinatewise in `ppoLogProbCoord_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2512_18540

open MeasureTheory Set

/-! ### 1. Affine-Magnitude Action Map and Normalized Direction -/

/-- Affine-magnitude squashed control action map `u = uBase + mag * g(d)`. -/
def ppoActionMap {m : ℕ} (uBase : Fin m → ℝ) (mag : ℝ)
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (d : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ uBase i + mag * g d i

/-- Definitional unfolding of `ppoActionMap`. -/
theorem ppoActionMap_def {m : ℕ} (uBase : Fin m → ℝ) (mag : ℝ)
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (d : Fin m → ℝ) :
    ppoActionMap uBase mag g d = fun i ↦ uBase i + mag * g d i :=
  rfl

/-- Pointwise evaluation of `ppoActionMap`. -/
@[simp, grind =]
theorem ppoActionMap_apply {m : ℕ} (uBase : Fin m → ℝ) (mag : ℝ)
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (d : Fin m → ℝ) (i : Fin m) :
    ppoActionMap uBase mag g d i = uBase i + mag * g d i :=
  rfl

/-- Normalized direction `z = (u - uBase) / mag` reconstructed from control input `u`. -/
noncomputable def ppoNormalizedDirection {m : ℕ} (uBase : Fin m → ℝ) (mag : ℝ)
    (u : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ (u i - uBase i) / mag

/-- Definitional unfolding of `ppoNormalizedDirection`. -/
theorem ppoNormalizedDirection_def {m : ℕ} (uBase : Fin m → ℝ) (mag : ℝ)
    (u : Fin m → ℝ) :
    ppoNormalizedDirection uBase mag u = fun i ↦ (u i - uBase i) / mag :=
  rfl

/-- Pointwise evaluation of `ppoNormalizedDirection`. -/
@[simp, grind =]
theorem ppoNormalizedDirection_apply {m : ℕ} (uBase : Fin m → ℝ) (mag : ℝ)
    (u : Fin m → ℝ) (i : Fin m) :
    ppoNormalizedDirection uBase mag u i = (u i - uBase i) / mag :=
  rfl

/-- Reconstructing `d = gInv(z)` from `z = (u - uBase) / mag` recovers `u` under `ppoActionMap`
when `mag ≠ 0` and `g (gInv z) = z`. -/
theorem ppoActionMap_ppoNormalizedDirection {m : ℕ} (uBase : Fin m → ℝ)
    {mag : ℝ} (hmag : mag ≠ 0)
    {g gInv : (Fin m → ℝ) → (Fin m → ℝ)} {u : Fin m → ℝ}
    (hinv : g (gInv (ppoNormalizedDirection uBase mag u)) = ppoNormalizedDirection uBase mag u) :
    ppoActionMap uBase mag g (gInv (ppoNormalizedDirection uBase mag u)) = u := by
  ext i
  rw [ppoActionMap_apply, hinv, ppoNormalizedDirection_apply, mul_div_cancel₀ _ hmag,
    add_sub_cancel]

/-- Normalizing `u = ppoActionMap uBase mag g d` recovers `g d` when `mag ≠ 0`. -/
@[simp]
theorem ppoNormalizedDirection_ppoActionMap {m : ℕ} (uBase : Fin m → ℝ)
    {mag : ℝ} (hmag : mag ≠ 0)
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (d : Fin m → ℝ) :
    ppoNormalizedDirection uBase mag (ppoActionMap uBase mag g d) = g d := by
  ext i
  rw [ppoNormalizedDirection_apply, ppoActionMap_apply, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hmag]

/-- Applying `gInv` to `ppoNormalizedDirection uBase mag (ppoActionMap uBase mag g d)` recovers `d`
when `mag ≠ 0` and `gInv (g d) = d`. -/
theorem gInv_ppoNormalizedDirection_ppoActionMap {m : ℕ} (uBase : Fin m → ℝ)
    {mag : ℝ} (hmag : mag ≠ 0)
    {g gInv : (Fin m → ℝ) → (Fin m → ℝ)} {d : Fin m → ℝ}
    (hinv : gInv (g d) = d) :
    gInv (ppoNormalizedDirection uBase mag (ppoActionMap uBase mag g d)) = d := by
  rw [ppoNormalizedDirection_ppoActionMap uBase hmag g d, hinv]

/-- Coordinatewise-magnitude squashed control action map `u_i = uBase_i + mag_i * g(d)_i`. -/
def ppoActionMapCoord {m : ℕ} (uBase mag : Fin m → ℝ)
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (d : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ uBase i + mag i * g d i

/-- Definitional unfolding of `ppoActionMapCoord`. -/
theorem ppoActionMapCoord_def {m : ℕ} (uBase mag : Fin m → ℝ)
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (d : Fin m → ℝ) :
    ppoActionMapCoord uBase mag g d = fun i ↦ uBase i + mag i * g d i :=
  rfl

/-- Pointwise evaluation of `ppoActionMapCoord`. -/
@[simp, grind =]
theorem ppoActionMapCoord_apply {m : ℕ} (uBase mag : Fin m → ℝ)
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (d : Fin m → ℝ) (i : Fin m) :
    ppoActionMapCoord uBase mag g d i = uBase i + mag i * g d i :=
  rfl

/-- Coordinatewise normalized direction `z_i = (u_i - uBase_i) / mag_i`. -/
noncomputable def ppoNormalizedDirectionCoord {m : ℕ} (uBase mag u : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ (u i - uBase i) / mag i

/-- Definitional unfolding of `ppoNormalizedDirectionCoord`. -/
theorem ppoNormalizedDirectionCoord_def {m : ℕ} (uBase mag u : Fin m → ℝ) :
    ppoNormalizedDirectionCoord uBase mag u = fun i ↦ (u i - uBase i) / mag i :=
  rfl

/-- Pointwise evaluation of `ppoNormalizedDirectionCoord`. -/
@[simp, grind =]
theorem ppoNormalizedDirectionCoord_apply {m : ℕ} (uBase mag u : Fin m → ℝ) (i : Fin m) :
    ppoNormalizedDirectionCoord uBase mag u i = (u i - uBase i) / mag i :=
  rfl

/-- Coordinatewise action reconstruction `ppoActionMapCoord uBase mag g (gInv z) = u` when
`∀ i, mag i ≠ 0` and `g (gInv z) = z`. -/
theorem ppoActionMapCoord_ppoNormalizedDirectionCoord {m : ℕ} (uBase mag : Fin m → ℝ)
    (hmag : ∀ i, mag i ≠ 0) {g gInv : (Fin m → ℝ) → (Fin m → ℝ)} {u : Fin m → ℝ}
    (hinv : g (gInv (ppoNormalizedDirectionCoord uBase mag u)) =
      ppoNormalizedDirectionCoord uBase mag u) :
    ppoActionMapCoord uBase mag g (gInv (ppoNormalizedDirectionCoord uBase mag u)) = u := by
  ext i
  rw [ppoActionMapCoord_apply, hinv, ppoNormalizedDirectionCoord_apply,
    mul_div_cancel₀ _ (hmag i), add_sub_cancel]

/-- Normalizing `ppoActionMapCoord uBase mag g d` recovers `g d` when `∀ i, mag i ≠ 0`. -/
@[simp]
theorem ppoNormalizedDirectionCoord_ppoActionMapCoord {m : ℕ} (uBase mag : Fin m → ℝ)
    (hmag : ∀ i, mag i ≠ 0) (g : (Fin m → ℝ) → (Fin m → ℝ)) (d : Fin m → ℝ) :
    ppoNormalizedDirectionCoord uBase mag (ppoActionMapCoord uBase mag g d) = g d := by
  ext i
  rw [ppoNormalizedDirectionCoord_apply, ppoActionMapCoord_apply, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (hmag i)]

/-! ### 2. Fréchet Derivative, Jacobian Determinant, and Log-Probability Formula -/

/-- The Fréchet derivative of `ppoNormalizedDirection uBase mag` at `u` is `mag⁻¹ • id`. -/
theorem hasFDerivAt_ppoNormalizedDirection {m : ℕ} (uBase : Fin m → ℝ)
    (mag : ℝ) (u : Fin m → ℝ) :
    HasFDerivAt (ppoNormalizedDirection uBase mag)
      (mag⁻¹ • ContinuousLinearMap.id ℝ (Fin m → ℝ)) u := by
  have hpi : HasFDerivAt (fun x : Fin m → ℝ ↦ fun i : Fin m ↦ mag⁻¹ * (x i - uBase i))
      (ContinuousLinearMap.pi fun i : Fin m ↦
        mag⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) u :=
    hasFDerivAt_pi.2 fun i ↦ ((hasFDerivAt_apply i u).sub_const (uBase i)).const_mul mag⁻¹
  have hfun : (fun x : Fin m → ℝ ↦ fun i : Fin m ↦ mag⁻¹ * (x i - uBase i)) =
      ppoNormalizedDirection uBase mag := by
    ext x i
    rw [ppoNormalizedDirection_apply, inv_mul_eq_div]
  have hmap : (ContinuousLinearMap.pi fun i : Fin m ↦
      mag⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) =
      mag⁻¹ • ContinuousLinearMap.id ℝ (Fin m → ℝ) := by
    ext v i
    simp
  rwa [hfun, hmap] at hpi

/-- Chain rule for `gInv ∘ ppoNormalizedDirection uBase mag` at `u`. -/
theorem hasFDerivAt_comp_ppoNormalizedDirection {m : ℕ} (uBase : Fin m → ℝ)
    (mag : ℝ) (u : Fin m → ℝ)
    {gInv : (Fin m → ℝ) → (Fin m → ℝ)}
    {DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hgInv : HasFDerivAt gInv DgInv (ppoNormalizedDirection uBase mag u)) :
    HasFDerivAt (gInv ∘ ppoNormalizedDirection uBase mag) (mag⁻¹ • DgInv) u := by
  have hcomp := hgInv.comp u (hasFDerivAt_ppoNormalizedDirection uBase mag u)
  have hmap : DgInv.comp (mag⁻¹ • ContinuousLinearMap.id ℝ (Fin m → ℝ)) = mag⁻¹ • DgInv := by
    ext v i
    simp
  rwa [hmap] at hcomp

/-- Absolute Jacobian determinant `|(mag⁻¹ • DgInv).det| = mag ^ (-(m : ℤ)) * |DgInv.det|`
for `0 < mag` on `Fin m → ℝ`. -/
theorem abs_det_fderiv_comp_ppoNormalizedDirection {m : ℕ} {mag : ℝ}
    (hmag : 0 < mag) (DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    |(mag⁻¹ • DgInv).det| = mag ^ (-(m : ℤ)) * |DgInv.det| := by
  have hdet : (mag⁻¹ • DgInv).det = (mag⁻¹) ^ m * DgInv.det := by
    change LinearMap.det (mag⁻¹ • (DgInv : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) =
      (mag⁻¹) ^ m * LinearMap.det (DgInv : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    rw [LinearMap.det_smul, Module.finrank_fin_fun]
  rw [hdet, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hmag.le) m),
    inv_pow, ← zpow_natCast, ← zpow_neg]

/-- One-dimensional specialization (`m = 1`): `|(mag⁻¹ • DgInv).det| = mag⁻¹ * |DgInv.det|`. -/
theorem abs_det_fderiv_comp_ppoNormalizedDirection_fin_one {mag : ℝ}
    (hmag : 0 < mag) (DgInv : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) :
    |(mag⁻¹ • DgInv).det| = mag⁻¹ * |DgInv.det| := by
  rw [abs_det_fderiv_comp_ppoNormalizedDirection hmag DgInv]
  simp

/-- PPO log-probability change-of-variables identity in dimension `m`:
`log (pD (gInv z) * |(mag⁻¹ • DgInv).det|) = log (pD (gInv z)) - m * log mag + log |DgInv.det|`. -/
theorem ppoLogProb_eq {m : ℕ} {pD : (Fin m → ℝ) → ℝ}
    {gInv : (Fin m → ℝ) → (Fin m → ℝ)} {z : Fin m → ℝ}
    {mag : ℝ} {DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hpD : 0 < pD (gInv z)) (hmag : 0 < mag) (hdet : DgInv.det ≠ 0) :
    Real.log (pD (gInv z) * |(mag⁻¹ • DgInv).det|) =
      Real.log (pD (gInv z)) - (m : ℝ) * Real.log mag + Real.log |DgInv.det| := by
  have hzpow : 0 < mag ^ (-(m : ℤ)) := zpow_pos hmag _
  have habs : 0 < |DgInv.det| := abs_pos.mpr hdet
  rw [abs_det_fderiv_comp_ppoNormalizedDirection hmag DgInv,
    Real.log_mul hpD.ne' (mul_pos hzpow habs).ne',
    Real.log_mul hzpow.ne' habs.ne', Real.log_zpow mag (-(m : ℤ))]
  simp only [Int.cast_neg, Int.cast_natCast]
  ring

/-- One-dimensional specialization (`m = 1`) of the PPO log-probability formula:
`log (pD (gInv z) * |(mag⁻¹ • DgInv).det|) = log (pD (gInv z)) - log mag + log |DgInv.det|`. -/
theorem ppoLogProb_eq_fin_one {pD : (Fin 1 → ℝ) → ℝ}
    {gInv : (Fin 1 → ℝ) → (Fin 1 → ℝ)} {z : Fin 1 → ℝ}
    {mag : ℝ} {DgInv : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)}
    (hpD : 0 < pD (gInv z)) (hmag : 0 < mag) (hdet : DgInv.det ≠ 0) :
    Real.log (pD (gInv z) * |(mag⁻¹ • DgInv).det|) =
      Real.log (pD (gInv z)) - Real.log mag + Real.log |DgInv.det| := by
  simpa using ppoLogProb_eq hpD hmag hdet

/-- Diagonal continuous linear map on `Fin m → ℝ` scaling coordinate `i` by `c i`. -/
def coordDiagCLM {m : ℕ} (c : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    (c i • (1 : ℝ →L[ℝ] ℝ)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i)

/-- Definitional unfolding of `coordDiagCLM`. -/
theorem coordDiagCLM_def {m : ℕ} (c : Fin m → ℝ) :
    coordDiagCLM c = ContinuousLinearMap.pi fun i ↦
      (c i • (1 : ℝ →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) :=
  rfl

/-- Pointwise evaluation of `coordDiagCLM`. -/
@[simp, grind =]
theorem coordDiagCLM_apply {m : ℕ} (c x : Fin m → ℝ) (i : Fin m) :
    coordDiagCLM c x i = c i * x i := by
  simp [coordDiagCLM]

/-- Determinant of a diagonal continuous linear map `coordDiagCLM c`. -/
@[simp]
theorem det_coordDiagCLM {m : ℕ} (c : Fin m → ℝ) :
    (coordDiagCLM c).det = ∏ i : Fin m, c i := by
  rw [coordDiagCLM, ContinuousLinearMap.det_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change LinearMap.det ((c i • (1 : ℝ →L[ℝ] ℝ)) : ℝ →ₗ[ℝ] ℝ) = c i
  rw [LinearMap.det_ring]
  simp

/-- Fréchet derivative of `ppoNormalizedDirectionCoord uBase mag` at `u`. -/
theorem hasFDerivAt_ppoNormalizedDirectionCoord {m : ℕ} (uBase mag u : Fin m → ℝ) :
    HasFDerivAt (ppoNormalizedDirectionCoord uBase mag)
      (coordDiagCLM fun i ↦ (mag i)⁻¹) u := by
  have hpi : HasFDerivAt (fun x : Fin m → ℝ ↦ fun i : Fin m ↦ (mag i)⁻¹ * (x i - uBase i))
      (ContinuousLinearMap.pi fun i : Fin m ↦
        (mag i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) u :=
    hasFDerivAt_pi.2 fun i ↦ ((hasFDerivAt_apply i u).sub_const (uBase i)).const_mul (mag i)⁻¹
  have hfun : (fun x : Fin m → ℝ ↦ fun i : Fin m ↦ (mag i)⁻¹ * (x i - uBase i)) =
      ppoNormalizedDirectionCoord uBase mag := by
    ext x i
    rw [ppoNormalizedDirectionCoord_apply, inv_mul_eq_div]
  have hmap : (ContinuousLinearMap.pi fun i : Fin m ↦
      (mag i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) =
      coordDiagCLM fun i ↦ (mag i)⁻¹ := by
    ext v i
    simp [coordDiagCLM]
  rwa [hfun, hmap] at hpi

/-- Chain rule for `gInv ∘ ppoNormalizedDirectionCoord uBase mag` at `u`. -/
theorem hasFDerivAt_comp_ppoNormalizedDirectionCoord {m : ℕ} (uBase mag u : Fin m → ℝ)
    {gInv : (Fin m → ℝ) → (Fin m → ℝ)}
    {DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hgInv : HasFDerivAt gInv DgInv (ppoNormalizedDirectionCoord uBase mag u)) :
    HasFDerivAt (gInv ∘ ppoNormalizedDirectionCoord uBase mag)
      (DgInv.comp (coordDiagCLM fun i ↦ (mag i)⁻¹)) u :=
  hgInv.comp u (hasFDerivAt_ppoNormalizedDirectionCoord uBase mag u)

/-- Absolute Jacobian determinant for coordinatewise magnitude scaling `∀ i, 0 < mag i`. -/
theorem abs_det_fderiv_comp_ppoNormalizedDirectionCoord {m : ℕ} {mag : Fin m → ℝ}
    (hmag : ∀ i, 0 < mag i) (DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    |(DgInv.comp (coordDiagCLM fun i ↦ (mag i)⁻¹)).det| =
      (∏ i : Fin m, (mag i)⁻¹) * |DgInv.det| := by
  have hdet : (DgInv.comp (coordDiagCLM fun i ↦ (mag i)⁻¹)).det =
      DgInv.det * ∏ i : Fin m, (mag i)⁻¹ := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    congr 1
    exact det_coordDiagCLM fun i ↦ (mag i)⁻¹
  rw [hdet, abs_mul, mul_comm, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
    inv_nonneg.mpr (hmag i).le)]

/-- PPO log-probability identity for coordinatewise magnitude scaling `∀ i, 0 < mag i`. -/
theorem ppoLogProbCoord_eq {m : ℕ} {pD : (Fin m → ℝ) → ℝ}
    {gInv : (Fin m → ℝ) → (Fin m → ℝ)} {z : Fin m → ℝ}
    {mag : Fin m → ℝ} {DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hpD : 0 < pD (gInv z)) (hmag : ∀ i, 0 < mag i) (hdet : DgInv.det ≠ 0) :
    Real.log (pD (gInv z) * |(DgInv.comp (coordDiagCLM fun i ↦ (mag i)⁻¹)).det|) =
      Real.log (pD (gInv z)) - ∑ i : Fin m, Real.log (mag i) + Real.log |DgInv.det| := by
  have hprod : 0 < ∏ i : Fin m, (mag i)⁻¹ :=
    Finset.prod_pos fun i _ ↦ inv_pos.mpr (hmag i)
  have habs : 0 < |DgInv.det| := abs_pos.mpr hdet
  rw [abs_det_fderiv_comp_ppoNormalizedDirectionCoord hmag DgInv,
    Real.log_mul hpD.ne' (mul_pos hprod habs).ne',
    Real.log_mul hprod.ne' habs.ne',
    Real.log_prod fun i _ ↦ (inv_pos.mpr (hmag i)).ne']
  simp_rw [Real.log_inv, Finset.sum_neg_distrib]
  ring

/-! ### 3. Measure-Theoretic Pushforward Density Theorem -/

private lemma det_comp_eq_one_of_leftInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {g gInv : E → E} {Dg DgInv : E → E →L[ℝ] E}
    (hg : ∀ d ∈ U, HasFDerivAt g (Dg d) d)
    (hgInv : ∀ z ∈ g '' U, HasFDerivAt gInv (DgInv z) z)
    (hinv : ∀ d ∈ U, gInv (g d) = d) {d : E} (hd : d ∈ U) :
    (DgInv (g d)).det * (Dg d).det = 1 := by
  have hev : gInv ∘ g =ᶠ[nhds d] id :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hd) fun x hx ↦ hinv x hx
  have hcomp : HasFDerivAt (gInv ∘ g) ((DgInv (g d)).comp (Dg d)) d :=
    (hgInv (g d) ⟨d, hd, rfl⟩).comp d (hg d hd)
  have hid : HasFDerivAt (gInv ∘ g) (ContinuousLinearMap.id ℝ E) d :=
    (hasFDerivAt_id d).congr_of_eventuallyEq hev
  have hlin : (DgInv (g d)).comp (Dg d) = ContinuousLinearMap.id ℝ E := hcomp.unique hid
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
  have hlin' : (DgInv (g d) : E →ₗ[ℝ] E).comp (Dg d : E →ₗ[ℝ] E) = LinearMap.id := by
    ext v
    exact DFunLike.congr_fun hlin v
  rw [hlin', LinearMap.det_id]

private lemma abs_det_smul_mul_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hdim : Module.finrank ℝ E = m) {mag : ℝ} (hmag : 0 < mag)
    {Dg DgInv : E →L[ℝ] E} (hdet : DgInv.det * Dg.det = 1) :
    |(mag • Dg).det| * (mag ^ (-(m : ℤ)) * |DgInv.det|) = 1 := by
  have hlin : (mag • Dg).det = mag ^ m * Dg.det := by
    change LinearMap.det (mag • (Dg : E →ₗ[ℝ] E)) = mag ^ m * LinearMap.det (Dg : E →ₗ[ℝ] E)
    rw [LinearMap.det_smul, hdim]
  rw [hlin, abs_mul, abs_of_nonneg (pow_nonneg hmag.le m)]
  have hpow : mag ^ m * mag ^ (-(m : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hmag.ne', add_neg_cancel, zpow_zero]
  have habs : |DgInv.det| * |Dg.det| = 1 := by
    rw [← abs_mul, hdet, abs_one]
  calc (mag ^ m * |Dg.det|) * (mag ^ (-(m : ℤ)) * |DgInv.det|)
      = (mag ^ m * mag ^ (-(m : ℤ))) * (|DgInv.det| * |Dg.det|) := by ring
    _ = 1 * 1 := by rw [hpow, habs]
    _ = 1 := one_mul 1

/-- Measure-theoretic pushforward density formula for `u = uBase + mag • g d` on
`EuclideanSpace ℝ (Fin m)` via `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`. -/
theorem integral_ppoActionMap_euclideanSpace
    {m : ℕ} (uBase : EuclideanSpace ℝ (Fin m)) {mag : ℝ} (hmag : 0 < mag)
    {s U : Set (EuclideanSpace ℝ (Fin m))} (hs : MeasurableSet s)
    (hU : IsOpen U) (hsU : s ⊆ U)
    {g gInv : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Dg DgInv : EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hg : ∀ d ∈ U, HasFDerivAt g (Dg d) d)
    (hgInv : ∀ z ∈ g '' U, HasFDerivAt gInv (DgInv z) z)
    (hinv : ∀ d ∈ U, gInv (g d) = d)
    (φ pD : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ u in (fun d ↦ uBase + mag • g d) '' s,
      φ u * (pD (gInv (mag⁻¹ • (u - uBase))) * mag ^ (-(m : ℤ)) *
        |(DgInv (mag⁻¹ • (u - uBase))).det|) =
    ∫ d in s, φ (uBase + mag • g d) * pD d := by
  let f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun d ↦ uBase + mag • g d
  let f' : EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) := fun d ↦ mag • Dg d
  have hf' : ∀ d ∈ s, HasFDerivWithinAt f (f' d) s d := fun d hd ↦
    (((hg d (hsU hd)).const_smul mag).const_add uBase).hasFDerivWithinAt
  have hinj : Set.InjOn f s := by
    intro d₁ hd₁ d₂ hd₂ hEq
    have hgEq : g d₁ = g d₂ := smul_right_injective _ hmag.ne' (add_left_cancel hEq)
    rw [← hinv d₁ (hsU hd₁), ← hinv d₂ (hsU hd₂), hgEq]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hf' hinj]
  refine setIntegral_congr_fun hs fun d hd ↦ ?_
  have hz : mag⁻¹ • (f d - uBase) = g d := by
    simp only [f, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hmag.ne', one_smul]
  have hcancel := abs_det_smul_mul_inv finrank_euclideanSpace_fin hmag
    (det_comp_eq_one_of_leftInverse hU hg hgInv hinv (hsU hd))
  rw [smul_eq_mul, hz, hinv d (hsU hd)]
  calc |(f' d).det| * (φ (f d) * (pD d * mag ^ (-(m : ℤ)) * |(DgInv (g d)).det|))
      = φ (f d) * pD d * (|(f' d).det| * (mag ^ (-(m : ℤ)) * |(DgInv (g d)).det|)) := by ring
    _ = φ (f d) * pD d * 1 := by rw [hcancel]
    _ = φ (f d) * pD d := mul_one _

/-- Global (`U = Set.univ`) pushforward density formula on `EuclideanSpace ℝ (Fin m)`. -/
theorem integral_ppoActionMap_euclideanSpace_univ
    {m : ℕ} (uBase : EuclideanSpace ℝ (Fin m)) {mag : ℝ} (hmag : 0 < mag)
    {s : Set (EuclideanSpace ℝ (Fin m))} (hs : MeasurableSet s)
    {g gInv : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Dg DgInv : EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hg : ∀ d, HasFDerivAt g (Dg d) d)
    (hgInv : ∀ z ∈ Set.range g, HasFDerivAt gInv (DgInv z) z)
    (hinv : ∀ d, gInv (g d) = d)
    (φ pD : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ u in (fun d ↦ uBase + mag • g d) '' s,
      φ u * (pD (gInv (mag⁻¹ • (u - uBase))) * mag ^ (-(m : ℤ)) *
        |(DgInv (mag⁻¹ • (u - uBase))).det|) =
    ∫ d in s, φ (uBase + mag • g d) * pD d := by
  refine integral_ppoActionMap_euclideanSpace uBase hmag hs isOpen_univ (subset_univ s)
    (fun d _ ↦ hg d) ?_ (fun d _ ↦ hinv d) φ pD
  rwa [Set.image_univ]

/-- Equivalence between `ppoActionMap` on `Fin m → ℝ` and the affine-squashed map on
`EuclideanSpace ℝ (Fin m)` via `WithLp.toLp 2`. -/
theorem toLp_ppoActionMap {m : ℕ} (uBase : Fin m → ℝ) (mag : ℝ)
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (d : Fin m → ℝ) :
    WithLp.toLp 2 (ppoActionMap uBase mag g d) =
      WithLp.toLp 2 uBase + mag • WithLp.toLp 2 (g d) := by
  ext i
  simp [ppoActionMap_apply]

/-- Equivalence between `ppoNormalizedDirection` on `Fin m → ℝ` and `mag⁻¹ • (u - uBase)` on
`EuclideanSpace ℝ (Fin m)`. -/
theorem ppoNormalizedDirection_ofLp {m : ℕ} (uBase : Fin m → ℝ) (mag : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    ppoNormalizedDirection uBase mag u.ofLp =
      (mag⁻¹ • (u - WithLp.toLp 2 uBase)).ofLp := by
  ext i
  simp [ppoNormalizedDirection_apply, inv_mul_eq_div]

/-- Measure-theoretic pushforward density formula directly on `Fin m → ℝ` for `ppoActionMap`
and `ppoNormalizedDirection`. -/
theorem integral_ppoActionMap
    {m : ℕ} (uBase : Fin m → ℝ) {mag : ℝ} (hmag : 0 < mag)
    {s U : Set (Fin m → ℝ)} (hs : MeasurableSet s)
    (hU : IsOpen U) (hsU : s ⊆ U)
    {g gInv : (Fin m → ℝ) → (Fin m → ℝ)}
    {Dg DgInv : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hg : ∀ d ∈ U, HasFDerivAt g (Dg d) d)
    (hgInv : ∀ z ∈ g '' U, HasFDerivAt gInv (DgInv z) z)
    (hinv : ∀ d ∈ U, gInv (g d) = d)
    (φ pD : (Fin m → ℝ) → ℝ) :
    ∫ u in ppoActionMap uBase mag g '' s,
      φ u * (pD (gInv (ppoNormalizedDirection uBase mag u)) * mag ^ (-(m : ℤ)) *
        |(DgInv (ppoNormalizedDirection uBase mag u)).det|) =
    ∫ d in s, φ (ppoActionMap uBase mag g d) * pD d := by
  let f : (Fin m → ℝ) → (Fin m → ℝ) := ppoActionMap uBase mag g
  let f' : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun d ↦ mag • Dg d
  have hf' : ∀ d ∈ s, HasFDerivWithinAt f (f' d) s d := by
    intro d hd
    have hfun : (fun x ↦ uBase + mag • g x) = f := rfl
    rw [← hfun]
    exact (((hg d (hsU hd)).const_smul mag).const_add uBase).hasFDerivWithinAt
  have hinj : Set.InjOn f s := by
    intro d₁ hd₁ d₂ hd₂ hEq
    have h1 := congrArg (ppoNormalizedDirection uBase mag) hEq
    rw [ppoNormalizedDirection_ppoActionMap uBase hmag.ne' g d₁,
      ppoNormalizedDirection_ppoActionMap uBase hmag.ne' g d₂] at h1
    rw [← hinv d₁ (hsU hd₁), ← hinv d₂ (hsU hd₂), h1]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hf' hinj]
  refine setIntegral_congr_fun hs fun d hd ↦ ?_
  have hz : ppoNormalizedDirection uBase mag (f d) = g d :=
    ppoNormalizedDirection_ppoActionMap uBase hmag.ne' g d
  have hcancel := abs_det_smul_mul_inv (Module.finrank_fin_fun ℝ) hmag
    (det_comp_eq_one_of_leftInverse hU hg hgInv hinv (hsU hd))
  rw [smul_eq_mul, hz, hinv d (hsU hd)]
  calc |(f' d).det| * (φ (f d) * (pD d * mag ^ (-(m : ℤ)) * |(DgInv (g d)).det|))
      = φ (f d) * pD d * (|(f' d).det| * (mag ^ (-(m : ℤ)) * |(DgInv (g d)).det|)) := by ring
    _ = φ (f d) * pD d * 1 := by rw [hcancel]
    _ = φ (f d) * pD d := mul_one _

/-- Measure-theoretic pushforward density formula on `Fin m → ℝ` for coordinatewise magnitude
scaling `∀ i, 0 < mag i`. -/
theorem integral_ppoActionMapCoord
    {m : ℕ} (uBase mag : Fin m → ℝ) (hmag : ∀ i, 0 < mag i)
    {s U : Set (Fin m → ℝ)} (hs : MeasurableSet s)
    (hU : IsOpen U) (hsU : s ⊆ U)
    {g gInv : (Fin m → ℝ) → (Fin m → ℝ)}
    {Dg DgInv : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hg : ∀ d ∈ U, HasFDerivAt g (Dg d) d)
    (hgInv : ∀ z ∈ g '' U, HasFDerivAt gInv (DgInv z) z)
    (hinv : ∀ d ∈ U, gInv (g d) = d)
    (φ pD : (Fin m → ℝ) → ℝ) :
    ∫ u in ppoActionMapCoord uBase mag g '' s,
      φ u * (pD (gInv (ppoNormalizedDirectionCoord uBase mag u)) *
        (∏ i : Fin m, (mag i)⁻¹) *
        |(DgInv (ppoNormalizedDirectionCoord uBase mag u)).det|) =
    ∫ d in s, φ (ppoActionMapCoord uBase mag g d) * pD d := by
  let f : (Fin m → ℝ) → (Fin m → ℝ) := ppoActionMapCoord uBase mag g
  let f' : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    fun d ↦ (coordDiagCLM mag).comp (Dg d)
  have hf' : ∀ d ∈ s, HasFDerivWithinAt f (f' d) s d := by
    intro d hd
    have hdiag : HasFDerivAt (fun y : Fin m → ℝ ↦ uBase + coordDiagCLM mag y)
        (coordDiagCLM mag) (g d) :=
      (coordDiagCLM mag).hasFDerivAt.const_add uBase
    have hcomp := hdiag.comp d (hg d (hsU hd))
    have hfun : (fun y : Fin m → ℝ ↦ uBase + coordDiagCLM mag y) ∘ g = f := by
      ext x i
      simp [f, ppoActionMapCoord_apply]
    rw [hfun] at hcomp
    exact hcomp.hasFDerivWithinAt
  have hinj : Set.InjOn f s := by
    intro d₁ hd₁ d₂ hd₂ hEq
    have h1 := congrArg (ppoNormalizedDirectionCoord uBase mag) hEq
    rw [ppoNormalizedDirectionCoord_ppoActionMapCoord uBase mag (fun i ↦ (hmag i).ne') g d₁,
      ppoNormalizedDirectionCoord_ppoActionMapCoord uBase mag (fun i ↦ (hmag i).ne') g d₂] at h1
    rw [← hinv d₁ (hsU hd₁), ← hinv d₂ (hsU hd₂), h1]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hf' hinj]
  refine setIntegral_congr_fun hs fun d hd ↦ ?_
  have hz : ppoNormalizedDirectionCoord uBase mag (f d) = g d :=
    ppoNormalizedDirectionCoord_ppoActionMapCoord uBase mag (fun i ↦ (hmag i).ne') g d
  have hdet_prod : (DgInv (g d)).det * (Dg d).det = 1 :=
    det_comp_eq_one_of_leftInverse hU hg hgInv hinv (hsU hd)
  have hdiag_det : (coordDiagCLM mag : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).det =
      ∏ i : Fin m, mag i := det_coordDiagCLM mag
  have hf'_det : |(f' d).det| = (∏ i : Fin m, mag i) * |(Dg d).det| := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, hdiag_det, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hmag i).le)]
  rw [smul_eq_mul, hz, hinv d (hsU hd), hf'_det]
  have hprod : (∏ i : Fin m, mag i) * (∏ i : Fin m, (mag i)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (hmag i).ne'
  calc (∏ i : Fin m, mag i) * |(Dg d).det| *
        (φ (f d) * (pD d * (∏ i : Fin m, (mag i)⁻¹) * |(DgInv (g d)).det|))
      = φ (f d) * pD d * ((∏ i : Fin m, mag i) * (∏ i : Fin m, (mag i)⁻¹)) *
          |(DgInv (g d)).det * (Dg d).det| := by rw [abs_mul]; ring
    _ = φ (f d) * pD d := by rw [hprod, hdet_prod, abs_one, mul_one, mul_one]

end Papers.arxiv_2512_18540
