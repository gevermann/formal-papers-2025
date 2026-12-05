module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Hnizdo, G. Vaman, "Novel distributional
   Laplacians and a Coulomb-gauge problem", arXiv:2509.00282 (v1),
   https://arxiv.org/abs/2509.00282v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00282.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Classical Laplacians and Local Integrability of Cylindrical Kernels

This module establishes `C²` regularity away from the symmetry axis `s = 0`, computes the
pointwise classical three-dimensional Laplacians of `arsinh(a(z - b)/s)`, `ln(s)`, and the
`ε`-regularized kernel `ln[a(z - b) + √(s² + a²(z - b)² + ε²)]`, and proves local Lebesgue
integrability on `ℝ³` for all five kernels and sources from `arXiv:2509.00282v1`.

## Main declarations

* `contDiffOn_cylRadius`, `contDiffOn_arsinhCyl`, `contDiffOn_logCylRadius`,
  `contDiffOn_logArsinhKernel`, `contDiff_logArsinhKernelReg`: `C²` smoothness on `{s > 0}` (and
  everywhere on `ℝ³` for the `ε`-regularized kernel when `ε ≠ 0`).
* `laplacian_arsinhCyl`: pointwise Laplacian of `arsinh(a(z - b)/s)` away from `s = 0`.
* `laplacian_logCylRadius`: harmonicity `Δ ln(s) = 0` away from `s = 0`.
* `laplacian_logArsinhKernelReg`: pointwise Laplacian of the `ε`-regularized logarithmic kernel
  and its `O(ε²)` remainder decomposition (`\label{DeltaLnEps}`–`\label{C}`).
* `locallyIntegrable_logCylRadius`, `locallyIntegrable_logArsinhKernel`,
  `locallyIntegrable_arsinhCyl`, `locallyIntegrable_arsinhCylSource`,
  `locallyIntegrable_logArsinhKernelReg`: local Lebesgue integrability on `Euclid3`.

## Source correspondence

* `DistributionalLaplacians.tex`: Eq. `(1)`,
  Section 2, and Appendix Eqs.
  `(A1)`–`(A4)` (`\label{DeltaLnEps}`–`\label{C}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00282

open InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped Real

/-! ### Coordinate projections and basic calculus helpers -/

private def coordProj (i : Fin 3) : Euclid3 →L[ℝ] ℝ :=
  PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i

private lemma coordProj_single (i j : Fin 3) (c : ℝ) :
    coordProj i (EuclideanSpace.single j c) = if i = j then c else 0 := by
  simp [coordProj]

private lemma contDiff_coord (i : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun r : Euclid3 ↦ r i) :=
  (coordProj i).contDiff

private lemma hasFDerivAt_coord (i : Fin 3) (r : Euclid3) :
    HasFDerivAt (fun y : Euclid3 ↦ y i) (coordProj i) r :=
  (coordProj i).hasFDerivAt

private lemma hasFDerivAt_div_real {u v : Euclid3 → ℝ} {u' v' : Euclid3 →L[ℝ] ℝ} {r : Euclid3}
    (hu : HasFDerivAt u u' r) (hv : HasFDerivAt v v' r) (hv0 : v r ≠ 0) :
    HasFDerivAt (fun y ↦ u y / v y)
      ((v r ^ 2)⁻¹ • (v r • u' - u r • v')) r := by
  have hinv : HasFDerivAt (fun y ↦ (v y)⁻¹) ((-(v r ^ 2)⁻¹) • v') r :=
    ((hasFDerivAt_inv hv0).comp r hv).congr_fderiv (by ext w; simp [mul_comm])
  have hmul : HasFDerivAt (fun y ↦ u y * (v y)⁻¹)
      (u r • ((-(v r ^ 2)⁻¹) • v') + (v r)⁻¹ • u') r :=
    hu.mul hinv
  have hfun : (fun y ↦ u y / v y) = fun y ↦ u y * (v y)⁻¹ :=
    funext fun y ↦ div_eq_mul_inv (u y) (v y)
  rw [hfun]
  refine hmul.congr_fderiv ?_
  ext w
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp [hv0]
  ring

private lemma hasFDerivAt_const_div_real (a : ℝ) {v : Euclid3 → ℝ} {v' : Euclid3 →L[ℝ] ℝ}
    {r : Euclid3} (hv : HasFDerivAt v v' r) (hv0 : v r ≠ 0) :
    HasFDerivAt (fun y ↦ a / v y) ((v r ^ 2)⁻¹ • (-a • v')) r := by
  refine (hasFDerivAt_div_real (hasFDerivAt_const a r) hv hv0).congr_fderiv ?_
  ext w
  simp

private lemma contDiff_cylRadiusSq {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun r : Euclid3 ↦ cylRadius r ^ 2) := by
  have hfun : (fun r : Euclid3 ↦ cylRadius r ^ 2) = fun r : Euclid3 ↦ r 0 ^ 2 + r 1 ^ 2 :=
    funext cylRadius_sq
  rw [hfun]
  exact ((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)

private lemma hasFDerivAt_cylRadiusSq (r : Euclid3) :
    HasFDerivAt (fun y : Euclid3 ↦ cylRadius y ^ 2)
      ((2 * r 0) • coordProj 0 + (2 * r 1) • coordProj 1) r := by
  have hfun : (fun y : Euclid3 ↦ cylRadius y ^ 2) = fun y : Euclid3 ↦ y 0 ^ 2 + y 1 ^ 2 :=
    funext cylRadius_sq
  rw [hfun]
  have h0 : HasFDerivAt (fun y : Euclid3 ↦ y 0 ^ 2) ((2 * r 0) • coordProj 0) r := by
    convert (hasFDerivAt_coord 0 r).pow 2 using 1
    ext v
    simp [mul_assoc]
  have h1 : HasFDerivAt (fun y : Euclid3 ↦ y 1 ^ 2) ((2 * r 1) • coordProj 1) r := by
    convert (hasFDerivAt_coord 1 r).pow 2 using 1
    ext v
    simp [mul_assoc]
  exact h0.add h1

private lemma isOpen_cylPos : IsOpen {r : Euclid3 | 0 < cylRadius r} := by
  have hcont : Continuous cylRadius := by
    rw [show cylRadius = fun r : Euclid3 ↦ Real.sqrt (r 0 ^ 2 + r 1 ^ 2) from
      funext cylRadius_def]
    exact (((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).sqrt
  exact isOpen_lt continuous_const hcont

private lemma regQuad_pos {a b ε : ℝ} (hε : ε ≠ 0) (r : Euclid3) :
    0 < cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2 + ε ^ 2 := by
  have h1 : 0 ≤ cylRadius r ^ 2 := sq_nonneg _
  have h2 : 0 ≤ a ^ 2 * (r 2 - b) ^ 2 := by positivity
  have h3 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  linarith

private lemma abs_lt_sqrt_add_sq {w t : ℝ} (ht : 0 < t) :
    |w| < Real.sqrt (t + w ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)

private lemma add_sqrt_reg_pos {a b ε : ℝ} (hε : ε ≠ 0) (r : Euclid3) :
    0 < a * (r 2 - b) + Real.sqrt (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2 + ε ^ 2) := by
  have ht : 0 < cylRadius r ^ 2 + ε ^ 2 := by
    have h1 : 0 ≤ cylRadius r ^ 2 := sq_nonneg _
    have h2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
    linarith
  have hlt : |a * (r 2 - b)| <
      Real.sqrt ((cylRadius r ^ 2 + ε ^ 2) + (a * (r 2 - b)) ^ 2) :=
    abs_lt_sqrt_add_sq ht
  have heq : (cylRadius r ^ 2 + ε ^ 2) + (a * (r 2 - b)) ^ 2 =
      cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2 + ε ^ 2 := by ring
  rw [heq] at hlt
  linarith [neg_abs_le (a * (r 2 - b))]

private lemma add_sqrt_cyl_pos (a b : ℝ) {r : Euclid3} (hs : 0 < cylRadius r) :
    0 < a * (r 2 - b) + Real.sqrt (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2) := by
  have hlt : |a * (r 2 - b)| < Real.sqrt (cylRadius r ^ 2 + (a * (r 2 - b)) ^ 2) :=
    abs_lt_sqrt_add_sq (sq_pos_of_pos hs)
  have heq : cylRadius r ^ 2 + (a * (r 2 - b)) ^ 2 =
      cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2 := by ring
  rw [heq] at hlt
  linarith [neg_abs_le (a * (r 2 - b))]

/-! ### Smoothness lemmas -/

/-- `cylRadius` is `C²` on the region `{r : Euclid3 | 0 < cylRadius r}` away from the `z`-axis. -/
theorem contDiffOn_cylRadius : ContDiffOn ℝ 2 cylRadius {r : Euclid3 | 0 < cylRadius r} := by
  refine (contDiff_cylRadiusSq.contDiffOn.sqrt fun r hr ↦ (sq_pos_of_pos hr).ne').congr ?_
  intro r _
  exact (Real.sqrt_sq (cylRadius_nonneg r)).symm

/-- `arsinhCyl a b` is `C²` on `{r : Euclid3 | 0 < cylRadius r}`. -/
theorem contDiffOn_arsinhCyl (a b : ℝ) :
    ContDiffOn ℝ 2 (arsinhCyl a b) {r : Euclid3 | 0 < cylRadius r} := by
  have hfun : arsinhCyl a b = fun r : Euclid3 ↦ Real.arsinh (a * (r 2 - b) / cylRadius r) :=
    funext (arsinhCyl_def a b)
  rw [hfun]
  have hnum : ContDiffOn ℝ 2 (fun r : Euclid3 ↦ a * (r 2 - b)) {r : Euclid3 | 0 < cylRadius r} :=
    (contDiff_const.mul ((contDiff_coord 2).sub contDiff_const)).contDiffOn
  exact (hnum.div contDiffOn_cylRadius fun _ hr ↦ hr.ne').arsinh

/-- `logCylRadius` is `C²` on `{r : Euclid3 | 0 < cylRadius r}`. -/
theorem contDiffOn_logCylRadius :
    ContDiffOn ℝ 2 logCylRadius {r : Euclid3 | 0 < cylRadius r} := by
  have hfun : logCylRadius = fun r : Euclid3 ↦ Real.log (cylRadius r) :=
    funext logCylRadius_def
  rw [hfun]
  exact contDiffOn_cylRadius.log fun _ hr ↦ hr.ne'

/-- `logArsinhKernel a b` is `C²` on `{r : Euclid3 | 0 < cylRadius r}`. -/
theorem contDiffOn_logArsinhKernel (a b : ℝ) :
    ContDiffOn ℝ 2 (logArsinhKernel a b) {r : Euclid3 | 0 < cylRadius r} := by
  have hfun : logArsinhKernel a b =
      fun r : Euclid3 ↦
        Real.log (a * (r 2 - b) + Real.sqrt (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2)) :=
    funext (logArsinhKernel_def a b)
  rw [hfun]
  have hw : ContDiff ℝ 2 (fun r : Euclid3 ↦ a * (r 2 - b)) :=
    contDiff_const.mul ((contDiff_coord 2).sub contDiff_const)
  have hrad : ContDiff ℝ 2 (fun r : Euclid3 ↦ cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2) :=
    contDiff_cylRadiusSq.add (contDiff_const.mul (((contDiff_coord 2).sub contDiff_const).pow 2))
  have hsqrt : ContDiffOn ℝ 2
      (fun r : Euclid3 ↦ Real.sqrt (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2))
      {r : Euclid3 | 0 < cylRadius r} := by
    refine hrad.contDiffOn.sqrt fun r hr ↦ ?_
    have h1 : 0 < cylRadius r ^ 2 := sq_pos_of_pos hr
    have h2 : 0 ≤ a ^ 2 * (r 2 - b) ^ 2 := by positivity
    linarith
  exact (hw.contDiffOn.add hsqrt).log fun _ hr ↦ (add_sqrt_cyl_pos a b hr).ne'

/-- For `ε ≠ 0`, the regularized logarithmic kernel `logArsinhKernelReg a b ε` is `C²` on all of
`Euclid3`. -/
theorem contDiff_logArsinhKernelReg (a b ε : ℝ) (hε : ε ≠ 0) :
    ContDiff ℝ 2 (logArsinhKernelReg a b ε) := by
  have hfun : logArsinhKernelReg a b ε =
      fun r : Euclid3 ↦
        Real.log (a * (r 2 - b) + Real.sqrt (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2 + ε ^ 2)) :=
    funext (logArsinhKernelReg_def a b ε)
  rw [hfun]
  have hw : ContDiff ℝ 2 (fun r : Euclid3 ↦ a * (r 2 - b)) :=
    contDiff_const.mul ((contDiff_coord 2).sub contDiff_const)
  have hrad : ContDiff ℝ 2 (fun r : Euclid3 ↦ cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2 + ε ^ 2) :=
    (contDiff_cylRadiusSq.add
      (contDiff_const.mul (((contDiff_coord 2).sub contDiff_const).pow 2))).add contDiff_const
  have hsqrt : ContDiff ℝ 2
      (fun r : Euclid3 ↦ Real.sqrt (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2 + ε ^ 2)) :=
    hrad.sqrt fun r ↦ (regQuad_pos hε r).ne'
  exact (hw.add hsqrt).log fun r ↦ (add_sqrt_reg_pos hε r).ne'

/-! ### Pointwise Laplacian reduction on `Euclid3` -/

private lemma laplacian_euclid3_of_hasFDerivAt {f fx fy fz : Euclid3 → ℝ}
    {dfx dfy dfz : Euclid3 →L[ℝ] ℝ} {r : Euclid3}
    (hf : ∀ᶠ y in 𝓝 r, HasFDerivAt f
      (fx y • coordProj 0 + fy y • coordProj 1 + fz y • coordProj 2) y)
    (hfx : HasFDerivAt fx dfx r) (hfy : HasFDerivAt fy dfy r) (hfz : HasFDerivAt fz dfz r) :
    Δ f r = dfx (EuclideanSpace.single 0 1) + dfy (EuclideanSpace.single 1 1) +
      dfz (EuclideanSpace.single 2 1) := by
  let df : Euclid3 → Euclid3 →L[ℝ] ℝ :=
    fun y ↦ fx y • coordProj 0 + fy y • coordProj 1 + fz y • coordProj 2
  have hdf_diff : DifferentiableAt ℝ df r :=
    ((hfx.differentiableAt.smul_const (coordProj 0)).add
      (hfy.differentiableAt.smul_const (coordProj 1))).add
      (hfz.differentiableAt.smul_const (coordProj 2))
  have hf_eq : fderiv ℝ f =ᶠ[𝓝 r] df := hf.mono fun y hy ↦ hy.fderiv
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) r :=
    hdf_diff.congr_of_eventuallyEq hf_eq
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hf'_diff,
    Fin.sum_univ_three]
  simp only [EuclideanSpace.basisFun_apply]
  have h0 : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 1)) r
      (EuclideanSpace.single 0 1) = dfx (EuclideanSpace.single 0 1) := by
    have hcongr : (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 1)) =ᶠ[𝓝 r] fx :=
      hf_eq.mono fun y hy ↦ by simp [hy, df, coordProj_single]
    rw [hcongr.fderiv_eq, hfx.fderiv]
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 1 1)) r
      (EuclideanSpace.single 1 1) = dfy (EuclideanSpace.single 1 1) := by
    have hcongr : (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 1 1)) =ᶠ[𝓝 r] fy :=
      hf_eq.mono fun y hy ↦ by simp [hy, df, coordProj_single]
    rw [hcongr.fderiv_eq, hfy.fderiv]
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 2 1)) r
      (EuclideanSpace.single 2 1) = dfz (EuclideanSpace.single 2 1) := by
    have hcongr : (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 2 1)) =ᶠ[𝓝 r] fz :=
      hf_eq.mono fun y hy ↦ by simp [hy, df, coordProj_single]
    rw [hcongr.fderiv_eq, hfz.fderiv]
  rw [h0, h1, h2, add_assoc]

/-! ### Classical Laplacian of `ln(s)` -/

/-- The classical Laplacian of `logCylRadius` vanishes away from the `z`-axis (`s > 0`). -/
theorem laplacian_logCylRadius {r : Euclid3} (hs : 0 < cylRadius r) :
    Δ logCylRadius r = 0 := by
  let S : Euclid3 → ℝ := fun y ↦ cylRadius y ^ 2
  let gx : Euclid3 → ℝ := fun y ↦ y 0 / S y
  let gy : Euclid3 → ℝ := fun y ↦ y 1 / S y
  have hS_pos : ∀ y : Euclid3, 0 < cylRadius y → 0 < S y := fun y hy ↦ sq_pos_of_pos hy
  have hf : ∀ᶠ y in 𝓝 r, HasFDerivAt logCylRadius
      (gx y • coordProj 0 + gy y • coordProj 1 + (0 : ℝ) • coordProj 2) y := by
    filter_upwards [isOpen_cylPos.mem_nhds hs] with y hy
    have hSy : S y ≠ 0 := (hS_pos y hy).ne'
    have hlog_eq : logCylRadius = fun z : Euclid3 ↦ (1 / 2 : ℝ) * Real.log (S z) := by
      ext z
      rw [logCylRadius_def, show cylRadius z = Real.sqrt (S z) from
        (Real.sqrt_sq (cylRadius_nonneg z)).symm, Real.log_sqrt (sq_nonneg _)]
      ring
    rw [hlog_eq]
    have h1 := ((hasFDerivAt_cylRadiusSq y).log hSy).const_mul (1 / 2 : ℝ)
    convert h1 using 1
    ext v
    simp only [gx, gy, S, add_apply, smul_apply, smul_eq_mul, zero_mul, add_zero]
    field_simp [hSy]
  have hSr : S r ≠ 0 := (hS_pos r hs).ne'
  have hgx : HasFDerivAt gx
      ((S r ^ 2)⁻¹ • ((S r) • coordProj 0 -
        (r 0) • ((2 * r 0) • coordProj 0 + (2 * r 1) • coordProj 1))) r :=
    hasFDerivAt_div_real (hasFDerivAt_coord 0 r) (hasFDerivAt_cylRadiusSq r) hSr
  have hgy : HasFDerivAt gy
      ((S r ^ 2)⁻¹ • ((S r) • coordProj 1 -
        (r 1) • ((2 * r 0) • coordProj 0 + (2 * r 1) • coordProj 1))) r :=
    hasFDerivAt_div_real (hasFDerivAt_coord 1 r) (hasFDerivAt_cylRadiusSq r) hSr
  rw [laplacian_euclid3_of_hasFDerivAt hf hgx hgy (hasFDerivAt_const (0 : ℝ) r)]
  simp only [sub_apply, add_apply, smul_apply, zero_apply, coordProj_single, smul_eq_mul,
    ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, add_zero, zero_add]
  have hSval : S r = r 0 ^ 2 + r 1 ^ 2 := cylRadius_sq r
  rw [hSval] at hSr ⊢
  field_simp [hSr]
  ring

/-! ### Classical Laplacian of `arsinh(a(z - b) / s)` (Eq. 1) -/

/-- Pointwise classical Laplacian of `arsinhCyl a b` away from the `z`-axis (`s > 0`),
corresponding to Eq. `(1)`. -/
theorem laplacian_arsinhCyl (a b : ℝ) {r : Euclid3} (hs : 0 < cylRadius r) :
    Δ (arsinhCyl a b) r = arsinhCylSource a b r := by
  let S : Euclid3 → ℝ := fun y ↦ cylRadius y ^ 2
  let w : Euclid3 → ℝ := fun y ↦ a * (y 2 - b)
  let Q : Euclid3 → ℝ := fun y ↦ S y + a ^ 2 * (y 2 - b) ^ 2
  let D : Euclid3 → ℝ := fun y ↦ Real.sqrt (Q y)
  have hQ_pos : ∀ y : Euclid3, 0 < cylRadius y → 0 < Q y := fun y hy ↦ by
    have h1 : 0 < S y := sq_pos_of_pos hy
    have h2 : 0 ≤ a ^ 2 * (y 2 - b) ^ 2 := by positivity
    dsimp [Q]; linarith
  have hw_fderiv : ∀ y : Euclid3, HasFDerivAt w (a • coordProj 2) y := fun y ↦ by
    convert ((hasFDerivAt_coord 2 y).sub_const b).const_mul a using 1
  have hQ_fderiv : ∀ y : Euclid3, HasFDerivAt Q
      ((2 * y 0) • coordProj 0 + (2 * y 1) • coordProj 1 +
        (2 * a ^ 2 * (y 2 - b)) • coordProj 2) y := fun y ↦ by
    have hz2 : HasFDerivAt (fun z : Euclid3 ↦ a ^ 2 * (z 2 - b) ^ 2)
        ((2 * a ^ 2 * (y 2 - b)) • coordProj 2) y := by
      convert (((hasFDerivAt_coord 2 y).sub_const b).pow 2).const_mul (a ^ 2) using 1
      ext v
      simp [mul_assoc, mul_left_comm]
    exact (hasFDerivAt_cylRadiusSq y).add hz2
  have hD_fderiv : ∀ y : Euclid3, 0 < cylRadius y → HasFDerivAt D
      ((y 0 / D y) • coordProj 0 + (y 1 / D y) • coordProj 1 +
        (a ^ 2 * (y 2 - b) / D y) • coordProj 2) y := fun y hy ↦ by
    have hQy : Q y ≠ 0 := (hQ_pos y hy).ne'
    have hDy : D y ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos y hy)).ne'
    convert (hQ_fderiv y).sqrt hQy using 1
    ext v
    simp only [D, smul_apply, add_apply, smul_eq_mul]
    field_simp [hDy]
  let fx : Euclid3 → ℝ := fun y ↦ -w y * y 0 / (S y * D y)
  let fy : Euclid3 → ℝ := fun y ↦ -w y * y 1 / (S y * D y)
  let fz : Euclid3 → ℝ := fun y ↦ a / D y
  have hf : ∀ᶠ y in 𝓝 r, HasFDerivAt (arsinhCyl a b)
      (fx y • coordProj 0 + fy y • coordProj 1 + fz y • coordProj 2) y := by
    filter_upwards [isOpen_cylPos.mem_nhds hs] with y hy
    have hsy : cylRadius y ≠ 0 := hy.ne'
    have hSy : S y ≠ 0 := (sq_pos_of_pos hy).ne'
    have hQy : 0 < Q y := hQ_pos y hy
    have hDy : 0 < D y := Real.sqrt_pos.mpr hQy
    have hs_fderiv : HasFDerivAt cylRadius
        ((y 0 / cylRadius y) • coordProj 0 + (y 1 / cylRadius y) • coordProj 1) y := by
      have hsq : cylRadius = fun z : Euclid3 ↦ Real.sqrt (S z) :=
        funext fun z ↦ (Real.sqrt_sq (cylRadius_nonneg z)).symm
      rw [hsq]
      convert (hasFDerivAt_cylRadiusSq y).sqrt hSy using 1
      ext v
      simp only [S, smul_apply, add_apply, smul_eq_mul]
      field_simp [hsy]
    have hu_fderiv := hasFDerivAt_div_real (hw_fderiv y) hs_fderiv hsy
    have harsinh_eq : arsinhCyl a b = fun z : Euclid3 ↦ Real.arsinh (w z / cylRadius z) :=
      funext (arsinhCyl_def a b)
    rw [harsinh_eq]
    have hcomp := hu_fderiv.arsinh
    have h1u2 : Real.sqrt (1 + (w y / cylRadius y) ^ 2) = D y / cylRadius y := by
      have hnum : 1 + (w y / cylRadius y) ^ 2 = Q y / cylRadius y ^ 2 := by
        dsimp [Q, S, w]
        field_simp [hsy]
      rw [hnum, Real.sqrt_div hQy.le, Real.sqrt_sq (cylRadius_nonneg y)]
    convert hcomp using 1
    ext v
    simp only [fx, fy, fz, w, S, D, h1u2, add_apply, smul_apply, sub_apply, smul_eq_mul]
    have hSval : cylRadius y ^ 2 = y 0 ^ 2 + y 1 ^ 2 := cylRadius_sq y
    field_simp [hsy, hDy.ne']
    nlinarith [hSval]
  have hSr : S r ≠ 0 := (sq_pos_of_pos hs).ne'
  have hQr : 0 < Q r := hQ_pos r hs
  have hDr : 0 < D r := Real.sqrt_pos.mpr hQr
  have hSDr : S r * D r ≠ 0 := mul_ne_zero hSr hDr.ne'
  have hSD_fderiv : HasFDerivAt (fun y : Euclid3 ↦ S y * D y)
      ((S r) • ((r 0 / D r) • coordProj 0 + (r 1 / D r) • coordProj 1 +
          (a ^ 2 * (r 2 - b) / D r) • coordProj 2) +
        (D r) • ((2 * r 0) • coordProj 0 + (2 * r 1) • coordProj 1)) r :=
    (hasFDerivAt_cylRadiusSq r).mul (hD_fderiv r hs)
  have hnum0 : HasFDerivAt (fun y : Euclid3 ↦ -w y * y 0)
      ((r 0) • (-(a • coordProj 2)) + (-w r) • coordProj 0) r :=
    ((hw_fderiv r).neg.mul (hasFDerivAt_coord 0 r)).congr_fderiv (by ext v; simp [add_comm])
  have hnum1 : HasFDerivAt (fun y : Euclid3 ↦ -w y * y 1)
      ((r 1) • (-(a • coordProj 2)) + (-w r) • coordProj 1) r :=
    ((hw_fderiv r).neg.mul (hasFDerivAt_coord 1 r)).congr_fderiv (by ext v; simp [add_comm])
  have hfx : HasFDerivAt fx
      (((S r * D r) ^ 2)⁻¹ •
        ((S r * D r) • ((r 0) • (-(a • coordProj 2)) + (-w r) • coordProj 0) -
          (-w r * r 0) • ((S r) • ((r 0 / D r) • coordProj 0 + (r 1 / D r) • coordProj 1 +
            (a ^ 2 * (r 2 - b) / D r) • coordProj 2) +
            (D r) • ((2 * r 0) • coordProj 0 + (2 * r 1) • coordProj 1)))) r :=
    hasFDerivAt_div_real hnum0 hSD_fderiv hSDr
  have hfy : HasFDerivAt fy
      (((S r * D r) ^ 2)⁻¹ •
        ((S r * D r) • ((r 1) • (-(a • coordProj 2)) + (-w r) • coordProj 1) -
          (-w r * r 1) • ((S r) • ((r 0 / D r) • coordProj 0 + (r 1 / D r) • coordProj 1 +
            (a ^ 2 * (r 2 - b) / D r) • coordProj 2) +
            (D r) • ((2 * r 0) • coordProj 0 + (2 * r 1) • coordProj 1)))) r :=
    hasFDerivAt_div_real hnum1 hSD_fderiv hSDr
  have hfz : HasFDerivAt fz
      ((D r ^ 2)⁻¹ • (-a • ((r 0 / D r) • coordProj 0 + (r 1 / D r) • coordProj 1 +
          (a ^ 2 * (r 2 - b) / D r) • coordProj 2))) r :=
    hasFDerivAt_const_div_real a (hD_fderiv r hs) hDr.ne'
  rw [laplacian_euclid3_of_hasFDerivAt hf hfx hfy hfz, arsinhCylSource_def]
  simp only [sub_apply, add_apply, smul_apply, neg_apply, coordProj_single, smul_eq_mul,
    ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add,
    neg_zero]
  have hD3 : Q r ^ ((3 : ℝ) / 2) = D r ^ 3 := by
    have hpow : ((3 : ℝ) / 2) = (1 / 2 : ℝ) * (3 : ℕ) := by norm_num
    rw [hpow, Real.rpow_mul (hQ_pos r hs).le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  change _ = a * (1 - a ^ 2) * (r 2 - b) / Q r ^ ((3 : ℝ) / 2)
  rw [hD3]
  have hDsq : D r ^ 2 = Q r := Real.sq_sqrt hQr.le
  have hSval : S r = r 0 ^ 2 + r 1 ^ 2 := cylRadius_sq r
  have hQval : Q r = S r + a ^ 2 * (r 2 - b) ^ 2 := rfl
  dsimp [w]
  field_simp [hSr, hDr.ne']
  rw [hDsq, hQval, hSval]
  ring

/-! ### Classical Laplacian of the `ε`-regularized logarithmic kernel (Appendix Eqs. A1–A4) -/

/-- Pointwise classical Laplacian of `logArsinhKernelReg a b ε` for `ε ≠ 0`, establishing
Appendix Eqs. `(A1)`–`(A4)` (`\label{DeltaLnEps}`–`\label{C}`). -/
theorem laplacian_logArsinhKernelReg (a b ε : ℝ) (hε : ε ≠ 0) (r : Euclid3) :
    Δ (logArsinhKernelReg a b ε) r =
      (1 - a ^ 2) * (a * (r 2 - b)) /
        (cylRadius r ^ 2 + (a * (r 2 - b)) ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) +
      ε ^ 2 * (regRemainderB a b ε r + regRemainderC a b ε r) := by
  let w : Euclid3 → ℝ := fun y ↦ a * (y 2 - b)
  let Q : Euclid3 → ℝ := fun y ↦ cylRadius y ^ 2 + a ^ 2 * (y 2 - b) ^ 2 + ε ^ 2
  let R : Euclid3 → ℝ := fun y ↦ Real.sqrt (Q y)
  let L : Euclid3 → ℝ := fun y ↦ w y + R y
  have hQ_pos : ∀ y : Euclid3, 0 < Q y := fun y ↦ regQuad_pos hε y
  have hR_pos : ∀ y : Euclid3, 0 < R y := fun y ↦ Real.sqrt_pos.mpr (hQ_pos y)
  have hL_pos : ∀ y : Euclid3, 0 < L y := fun y ↦ add_sqrt_reg_pos hε y
  have hw_fderiv : ∀ y : Euclid3, HasFDerivAt w (a • coordProj 2) y := fun y ↦ by
    convert ((hasFDerivAt_coord 2 y).sub_const b).const_mul a using 1
  have hQ_fderiv : ∀ y : Euclid3, HasFDerivAt Q
      ((2 * y 0) • coordProj 0 + (2 * y 1) • coordProj 1 +
        (2 * a ^ 2 * (y 2 - b)) • coordProj 2) y := fun y ↦ by
    have hz2 : HasFDerivAt (fun z : Euclid3 ↦ a ^ 2 * (z 2 - b) ^ 2)
        ((2 * a ^ 2 * (y 2 - b)) • coordProj 2) y := by
      convert (((hasFDerivAt_coord 2 y).sub_const b).pow 2).const_mul (a ^ 2) using 1
      ext v
      simp [mul_assoc, mul_left_comm]
    exact ((hasFDerivAt_cylRadiusSq y).add hz2).add_const (ε ^ 2)
  have hR_fderiv : ∀ y : Euclid3, HasFDerivAt R
      ((y 0 / R y) • coordProj 0 + (y 1 / R y) • coordProj 1 +
        (a * w y / R y) • coordProj 2) y := fun y ↦ by
    have hQy : Q y ≠ 0 := (hQ_pos y).ne'
    have hRy : R y ≠ 0 := (hR_pos y).ne'
    convert (hQ_fderiv y).sqrt hQy using 1
    ext v
    simp only [R, w, smul_apply, add_apply, smul_eq_mul]
    field_simp [hRy]
  have hL_fderiv : ∀ y : Euclid3, HasFDerivAt L
      ((y 0 / R y) • coordProj 0 + (y 1 / R y) • coordProj 1 +
        (a * L y / R y) • coordProj 2) y := fun y ↦ by
    have hRy : R y ≠ 0 := (hR_pos y).ne'
    convert (hw_fderiv y).add (hR_fderiv y) using 1
    ext v
    simp only [L, w, smul_apply, add_apply, smul_eq_mul]
    field_simp [hRy]
    ring
  let fx : Euclid3 → ℝ := fun y ↦ y 0 / (R y * L y)
  let fy : Euclid3 → ℝ := fun y ↦ y 1 / (R y * L y)
  let fz : Euclid3 → ℝ := fun y ↦ a / R y
  have hf : ∀ᶠ y in 𝓝 r, HasFDerivAt (logArsinhKernelReg a b ε)
      (fx y • coordProj 0 + fy y • coordProj 1 + fz y • coordProj 2) y := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hRy : R y ≠ 0 := (hR_pos y).ne'
    have hLy : L y ≠ 0 := (hL_pos y).ne'
    have hlog_eq : logArsinhKernelReg a b ε = fun z : Euclid3 ↦ Real.log (L z) :=
      funext (logArsinhKernelReg_def a b ε)
    rw [hlog_eq]
    convert (hL_fderiv y).log hLy using 1
    ext v
    simp only [fx, fy, fz, smul_apply, add_apply, smul_eq_mul]
    field_simp [hRy, hLy]
  have hQr : Q r ≠ 0 := (hQ_pos r).ne'
  have hRr : R r ≠ 0 := (hR_pos r).ne'
  have hLr : L r ≠ 0 := (hL_pos r).ne'
  have hRLr : R r * L r ≠ 0 := mul_ne_zero hRr hLr
  have hRL_fderiv : HasFDerivAt (fun y : Euclid3 ↦ R y * L y)
      ((R r) • ((r 0 / R r) • coordProj 0 + (r 1 / R r) • coordProj 1 +
          (a * L r / R r) • coordProj 2) +
        (L r) • ((r 0 / R r) • coordProj 0 + (r 1 / R r) • coordProj 1 +
          (a * w r / R r) • coordProj 2)) r :=
    (hR_fderiv r).mul (hL_fderiv r)
  have hfx : HasFDerivAt fx
      (((R r * L r) ^ 2)⁻¹ •
        ((R r * L r) • coordProj 0 -
          (r 0) • ((R r) • ((r 0 / R r) • coordProj 0 + (r 1 / R r) • coordProj 1 +
            (a * L r / R r) • coordProj 2) +
            (L r) • ((r 0 / R r) • coordProj 0 + (r 1 / R r) • coordProj 1 +
              (a * w r / R r) • coordProj 2)))) r :=
    hasFDerivAt_div_real (hasFDerivAt_coord 0 r) hRL_fderiv hRLr
  have hfy : HasFDerivAt fy
      (((R r * L r) ^ 2)⁻¹ •
        ((R r * L r) • coordProj 1 -
          (r 1) • ((R r) • ((r 0 / R r) • coordProj 0 + (r 1 / R r) • coordProj 1 +
            (a * L r / R r) • coordProj 2) +
            (L r) • ((r 0 / R r) • coordProj 0 + (r 1 / R r) • coordProj 1 +
              (a * w r / R r) • coordProj 2)))) r :=
    hasFDerivAt_div_real (hasFDerivAt_coord 1 r) hRL_fderiv hRLr
  have hfz : HasFDerivAt fz
      ((R r ^ 2)⁻¹ • (-a • ((r 0 / R r) • coordProj 0 + (r 1 / R r) • coordProj 1 +
          (a * w r / R r) • coordProj 2))) r :=
    hasFDerivAt_const_div_real a (hR_fderiv r) hRr
  rw [laplacian_euclid3_of_hasFDerivAt hf hfx hfy hfz, regRemainderB_def, regRemainderC_def]
  simp only [sub_apply, add_apply, smul_apply, coordProj_single, smul_eq_mul,
    ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]
  have hQeq : cylRadius r ^ 2 + (a * (r 2 - b)) ^ 2 + ε ^ 2 = Q r := by dsimp [Q]; ring
  have hR3 : Q r ^ ((3 : ℝ) / 2) = R r ^ 3 := by
    have hpow : ((3 : ℝ) / 2) = (1 / 2 : ℝ) * (3 : ℕ) := by norm_num
    rw [hpow, Real.rpow_mul (hQ_pos r).le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [hQeq, hR3]
  change _ = (1 - a ^ 2) * w r / R r ^ 3 +
    ε ^ 2 * (2 / (Q r * L r ^ 2) + w r / (R r ^ 3 * L r ^ 2))
  have hRsq : R r ^ 2 = Q r := Real.sq_sqrt (hQ_pos r).le
  have hLval : L r = w r + R r := rfl
  have hQval : Q r = r 0 ^ 2 + r 1 ^ 2 + w r ^ 2 + ε ^ 2 := by
    dsimp [Q, w]
    rw [cylRadius_sq]
    ring
  have hr0 : r 0 ^ 2 = R r ^ 2 - r 1 ^ 2 - w r ^ 2 - ε ^ 2 := by linarith [hRsq, hQval]
  field_simp [hRr, hLr, hQr]
  rw [← hRsq, hr0, hLval]
  ring

/-! ### Local integrability on `Euclid3` -/

private abbrev Euclid2 : Type := EuclideanSpace ℝ (Fin 2)

private def axisSubmodule : Submodule ℝ Euclid3 where
  carrier := {r : Euclid3 | r 0 = 0 ∧ r 1 = 0}
  add_mem' {x y} hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {x} hx := ⟨by simp [hx.1], by simp [hx.2]⟩

private lemma axisSubmodule_ne_top : axisSubmodule ≠ ⊤ := by
  intro h
  have hmem : cylPoint 1 0 0 ∈ axisSubmodule := by rw [h]; trivial
  have h0 : cylPoint 1 0 0 0 = 0 := hmem.1
  simp at h0

private lemma ae_cylRadius_pos : ∀ᵐ r : Euclid3 ∂volume, 0 < cylRadius r := by
  have hzero : volume (axisSubmodule : Set Euclid3) = 0 :=
    Measure.addHaar_submodule volume axisSubmodule axisSubmodule_ne_top
  rw [ae_iff]
  refine measure_mono_null (fun r hr ↦ ?_) hzero
  simp only [mem_ofPred_eq, not_lt] at hr
  have hle : cylRadius r ≤ 0 := hr
  have hsq : cylRadius r ^ 2 = 0 := by nlinarith [cylRadius_nonneg r]
  rw [cylRadius_sq] at hsq
  have h0 : r 0 ^ 2 ≤ 0 := by linarith [sq_nonneg (r 1)]
  have h1 : r 1 ^ 2 ≤ 0 := by linarith [sq_nonneg (r 0)]
  exact ⟨sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)),
    sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))⟩

private lemma abs_log_le_rpow_neg_half {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |Real.log t| ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
  have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  rw [abs_of_nonpos hlog_nonpos]
  have hpos : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht0 _
  have hlog_le : Real.log (t ^ (-(1 / 2 : ℝ))) ≤ t ^ (-(1 / 2 : ℝ)) :=
    (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  rw [Real.log_rpow ht0] at hlog_le
  linarith

private lemma locallyIntegrable_log_norm_euclid2 :
    LocallyIntegrable (fun p : Euclid2 ↦ Real.log ‖p‖) volume := by
  have h_rpow : LocallyIntegrable (fun p : Euclid2 ↦ (2 : ℝ) * ‖p‖ ^ (-(1 / 2 : ℝ))) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 2) (α := 1 / 2) ?_ ?_ ?_ ?_
    · simp
    · simp; norm_num
    · refine Filter.Eventually.of_forall fun p ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
    · exact continuous_const.aestronglyMeasurable.mul
        (continuous_norm.aemeasurable.pow_const _).aestronglyMeasurable
  have h_norm : LocallyIntegrable (fun p : Euclid2 ↦ ‖p‖) volume :=
    continuous_norm.locallyIntegrable
  have h_sum : LocallyIntegrable
      (fun p : Euclid2 ↦ (2 : ℝ) * ‖p‖ ^ (-(1 / 2 : ℝ)) + ‖p‖) volume :=
    h_rpow.add h_norm
  have h_ne0 : ∀ᵐ p : Euclid2 ∂volume, p ≠ 0 := by
    rw [ae_iff]
    simp
  refine h_sum.mono ((continuous_norm.aemeasurable.log).aestronglyMeasurable) ?_
  filter_upwards [h_ne0] with p hp
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  by_cases hp1 : ‖p‖ ≤ 1
  · exact (abs_log_le_rpow_neg_half hp_pos hp1).trans (le_add_of_nonneg_right hp_pos.le)
  · push Not at hp1
    have hlog_pos : 0 ≤ Real.log ‖p‖ := Real.log_nonneg hp1.le
    rw [abs_of_nonneg hlog_pos]
    have h1 : Real.log ‖p‖ ≤ ‖p‖ := (Real.log_le_sub_one_of_pos hp_pos).trans (by linarith)
    linarith [show (0 : ℝ) ≤ 2 * ‖p‖ ^ (-(1 / 2 : ℝ)) by positivity]

private def splitCylLIE : Euclid3 ≃ₗᵢ[ℝ] WithLp 2 (Euclid2 × ℝ) where
  toFun r := WithLp.toLp 2 (WithLp.toLp 2 ![r 0, r 1], r 2)
  invFun u := cylPoint (u.ofLp.1 0) (u.ofLp.1 1) u.ofLp.2
  left_inv r := by
    ext i
    fin_cases i <;> simp [cylPoint_def]
  right_inv u := by
    apply WithLp.ofLp_injective
    ext i
    · fin_cases i <;> simp [cylPoint_def]
    · simp [cylPoint_def]
  map_add' r₁ r₂ := by
    apply WithLp.ofLp_injective
    ext i
    · fin_cases i <;> simp
    · simp
  map_smul' c r := by
    apply WithLp.ofLp_injective
    ext i
    · fin_cases i <;> simp
    · simp
  norm_map' r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]

private lemma cylRadius_eq_norm_splitCyl (r : Euclid3) :
    cylRadius r = ‖(splitCylLIE r).ofLp.1‖ := by
  rw [← sq_eq_sq₀ (cylRadius_nonneg r) (norm_nonneg _), cylRadius_sq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [splitCylLIE, Real.norm_eq_abs, sq_abs]

/-- `logCylRadius` is locally Lebesgue integrable on `Euclid3`. -/
theorem locallyIntegrable_logCylRadius : LocallyIntegrable logCylRadius volume := by
  have hprod : LocallyIntegrable (fun q : Euclid2 × ℝ ↦ Real.log ‖q.1‖) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    have hK1 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
    have hK2 : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    have hint1 : IntegrableOn (fun p : Euclid2 ↦ Real.log ‖p‖) (Prod.fst '' K) volume :=
      locallyIntegrable_log_norm_euclid2.integrableOn_isCompact hK1
    have hint2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Prod.snd '' K) volume :=
      integrableOn_const (hs := hK2.measure_lt_top.ne)
    have hbox : IntegrableOn (fun q : Euclid2 × ℝ ↦ Real.log ‖q.1‖)
        ((Prod.fst '' K) ×ˢ (Prod.snd '' K)) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      convert hint1.mul_prod hint2 using 1
      ext q
      simp
    exact hbox.mono_set fun q hq ↦ ⟨⟨q, hq, rfl⟩, ⟨q, hq, rfl⟩⟩
  have hwithLp : LocallyIntegrable
      (fun u : WithLp 2 (Euclid2 × ℝ) ↦ Real.log ‖u.ofLp.1‖) volume := by
    have hmp : Measure.map (WithLp.homeomorphProd 2 Euclid2 ℝ) volume = volume :=
      (WithLp.volume_preserving_ofLp (U := Euclid2) (V := ℝ)).map_eq
    have hmap : LocallyIntegrable (fun q : Euclid2 × ℝ ↦ Real.log ‖q.1‖)
        (Measure.map (WithLp.homeomorphProd 2 Euclid2 ℝ) volume) := hmp.symm ▸ hprod
    exact (locallyIntegrable_map_homeomorph (WithLp.homeomorphProd 2 Euclid2 ℝ)).mp hmap
  have hmp3 : Measure.map splitCylLIE.toHomeomorph volume = volume :=
    splitCylLIE.measurePreserving.map_eq
  have hcomp : LocallyIntegrable
      ((fun u : WithLp 2 (Euclid2 × ℝ) ↦ Real.log ‖u.ofLp.1‖) ∘ splitCylLIE.toHomeomorph)
      volume := by
    rw [← locallyIntegrable_map_homeomorph, hmp3]
    exact hwithLp
  refine hcomp.congr (Filter.Eventually.of_forall fun r ↦ ?_)
  simp [logCylRadius_def, cylRadius_eq_norm_splitCyl]

/-- `logArsinhKernel a b` is locally Lebesgue integrable on `Euclid3`. -/
theorem locallyIntegrable_logArsinhKernel (a b : ℝ) :
    LocallyIntegrable (logArsinhKernel a b) volume := by
  let g : Euclid3 → ℝ :=
    fun r ↦ 2 * |logCylRadius r| + Real.log (cylRadius r + 2 * |a * (r 2 - b)| + 1)
  have hcont_cyl : Continuous cylRadius := by
    rw [show cylRadius = fun r : Euclid3 ↦ Real.sqrt (r 0 ^ 2 + r 1 ^ 2) from
      funext cylRadius_def]
    exact (((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).sqrt
  have hcont_log2 : Continuous
      (fun r : Euclid3 ↦ Real.log (cylRadius r + 2 * |a * (r 2 - b)| + 1)) := by
    refine Continuous.log ?_ fun r ↦ ?_
    · exact (hcont_cyl.add (continuous_const.mul
        (continuous_const.mul ((PiLp.continuous_apply 2 _ 2).sub continuous_const)).abs)).add
        continuous_const
    · have h1 : 0 ≤ cylRadius r := cylRadius_nonneg r
      have h2 : 0 ≤ 2 * |a * (r 2 - b)| := by positivity
      linarith
  have hnorm : LocallyIntegrable (fun r : Euclid3 ↦ ‖logCylRadius r‖) volume :=
    locallyIntegrableOn_univ.mp (locallyIntegrableOn_univ.mpr locallyIntegrable_logCylRadius).norm
  have hnorm2 : LocallyIntegrable (fun r : Euclid3 ↦ (2 : ℝ) * ‖logCylRadius r‖) volume :=
    LocallyIntegrable.smul hnorm (2 : ℝ)
  have hg : LocallyIntegrable g volume :=
    hnorm2.add hcont_log2.locallyIntegrable
  have hmeas : AEStronglyMeasurable (logArsinhKernel a b) volume := by
    have hfun : logArsinhKernel a b =
        fun r : Euclid3 ↦
          Real.log (a * (r 2 - b) + Real.sqrt (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2)) :=
      funext (logArsinhKernel_def a b)
    rw [hfun]
    have hinner : Continuous
        (fun r : Euclid3 ↦
          a * (r 2 - b) + Real.sqrt (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2)) :=
      (continuous_const.mul ((PiLp.continuous_apply 2 _ 2).sub continuous_const)).add
        ((hcont_cyl.pow 2).add
          (continuous_const.mul (((PiLp.continuous_apply 2 _ 2).sub continuous_const).pow 2))).sqrt
    exact hinner.aemeasurable.log.aestronglyMeasurable
  refine hg.mono hmeas ?_
  filter_upwards [ae_cylRadius_pos] with r hs
  set s := cylRadius r
  set A := a * (r 2 - b)
  set R := Real.sqrt (s ^ 2 + A ^ 2)
  have hA2 : a ^ 2 * (r 2 - b) ^ 2 = A ^ 2 := by dsimp [A]; ring
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = s ^ 2 + A ^ 2 := Real.sq_sqrt (by positivity)
  have hR_le : R ≤ s + |A| := by
    have hle : s ^ 2 + A ^ 2 ≤ (s + |A|) ^ 2 := by
      have : 0 ≤ 2 * s * |A| := by positivity
      nlinarith [sq_abs A]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
  have hu_pos : 0 < A + R := by
    have hlt : |A| < R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg A) (by nlinarith [sq_pos_of_pos hs])
    linarith [neg_abs_le A]
  have hu_le : A + R ≤ s + 2 * |A| + 1 := by
    linarith [le_abs_self A]
  have hlog_upper : Real.log (A + R) ≤ Real.log (s + 2 * |A| + 1) :=
    Real.log_le_log hu_pos hu_le
  have hconj : (R - A) * (A + R) = s ^ 2 := by nlinarith [hR_sq]
  have hRmA_pos : 0 < R - A := by
    have hlt : |A| < R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg A) (by nlinarith [sq_pos_of_pos hs])
    linarith [le_abs_self A]
  have hRmA_le : R - A ≤ s + 2 * |A| + 1 := by
    linarith [neg_abs_le A]
  have hu_ge : s ^ 2 / (s + 2 * |A| + 1) ≤ A + R := by
    have h1 : (R - A) * (A + R) ≤ (s + 2 * |A| + 1) * (A + R) :=
      mul_le_mul_of_nonneg_right hRmA_le hu_pos.le
    rw [hconj] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hlog_lower : 2 * Real.log s - Real.log (s + 2 * |A| + 1) ≤ Real.log (A + R) := by
    have hdiv := Real.log_le_log (by positivity) hu_ge
    rw [Real.log_div (sq_pos_of_pos hs).ne' (by positivity),
      Real.log_pow] at hdiv
    simpa using hdiv
  have hlog_nonneg : 0 ≤ Real.log (s + 2 * |A| + 1) :=
    Real.log_nonneg (by linarith [abs_nonneg A])
  rw [logArsinhKernel_def, Real.norm_eq_abs]
  have hg_nonneg : 0 ≤ g r := by
    dsimp [g]
    positivity
  rw [Real.norm_of_nonneg hg_nonneg]
  dsimp [g]
  rw [logCylRadius_def, hA2]
  change |Real.log (A + R)| ≤ 2 * |Real.log s| + Real.log (s + 2 * |A| + 1)
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log s)]
  · linarith [abs_nonneg (Real.log s)]

/-- `arsinhCyl a b` is locally Lebesgue integrable on `Euclid3`. -/
theorem locallyIntegrable_arsinhCyl (a b : ℝ) :
    LocallyIntegrable (arsinhCyl a b) volume := by
  refine (locallyIntegrable_logArsinhKernel a b |>.sub locallyIntegrable_logCylRadius).congr ?_
  filter_upwards [ae_cylRadius_pos] with r hs
  simp only [Pi.sub_apply, arsinhCyl_def, logArsinhKernel_def, logCylRadius_def, Real.arsinh]
  set s := cylRadius r
  set A := a * (r 2 - b)
  set R := Real.sqrt (s ^ 2 + A ^ 2)
  have hA2 : a ^ 2 * (r 2 - b) ^ 2 = A ^ 2 := by dsimp [A]; ring
  rw [hA2]
  have hrad : 1 + (A / s) ^ 2 = (s ^ 2 + A ^ 2) / s ^ 2 := by
    field_simp [hs.ne']
  rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
  have hsum : A / s + R / s = (A + R) / s := by ring
  have hAR : 0 < A + R := by
    have hlt : |A| < R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg A) (by nlinarith [sq_pos_of_pos hs])
    linarith [neg_abs_le A]
  change Real.log (A + R) - Real.log s = Real.log (A / s + R / s)
  rw [hsum, Real.log_div hAR.ne' hs.ne']

/-- `arsinhCylSource a b` is locally Lebesgue integrable on `Euclid3`. -/
theorem locallyIntegrable_arsinhCylSource (a b : ℝ) :
    LocallyIntegrable (arsinhCylSource a b) volume := by
  by_cases ha : a = 0
  · subst ha
    have hzero : arsinhCylSource 0 b = 0 := by
      ext r
      simp [arsinhCylSource_def]
    rw [hzero]
    exact locallyIntegrable_zero
  · let c : ℝ := min 1 (a ^ 2)
    have hc_pos : 0 < c := lt_min zero_lt_one (sq_pos_of_ne_zero ha)
    let C : ℝ := |a * (1 - a ^ 2)| / c ^ ((3 : ℝ) / 2)
    have h_origin : LocallyIntegrable (fun x : Euclid3 ↦ C * ‖x‖ ^ (-2 : ℝ)) volume := by
      refine locallyIntegrable_of_norm_le_rpow (C := C) (α := 2) ?_ ?_ ?_ ?_
      · simp
      · simp; norm_num
      · refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)]
      · exact continuous_const.aestronglyMeasurable.mul
          (continuous_norm.aemeasurable.pow_const _).aestronglyMeasurable
    have h_shift : LocallyIntegrable
        (fun r : Euclid3 ↦ C * ‖r - axisPoint b‖ ^ (-2 : ℝ)) volume := by
      have hmp : Measure.map (Homeomorph.subRight (axisPoint b)) volume = volume :=
        (measurePreserving_sub_right volume (axisPoint b)).map_eq
      have hcomp : LocallyIntegrable
          ((fun x : Euclid3 ↦ C * ‖x‖ ^ (-2 : ℝ)) ∘ Homeomorph.subRight (axisPoint b)) volume := by
        rw [← locallyIntegrable_map_homeomorph, hmp]
        exact h_origin
      exact hcomp
    have h_ne_pt : ∀ᵐ r : Euclid3 ∂volume, r ≠ axisPoint b := by
      rw [ae_iff]
      simp
    have hcont_cyl : Continuous cylRadius := by
      rw [show cylRadius = fun r : Euclid3 ↦ Real.sqrt (r 0 ^ 2 + r 1 ^ 2) from
        funext cylRadius_def]
      exact (((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).sqrt
    have hmeas : AEStronglyMeasurable (arsinhCylSource a b) volume := by
      have hfun : arsinhCylSource a b =
          fun r : Euclid3 ↦
            a * (1 - a ^ 2) * (r 2 - b) /
              (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2) ^ ((3 : ℝ) / 2) :=
        funext (arsinhCylSource_def a b)
      rw [hfun]
      have hnum : Continuous (fun r : Euclid3 ↦ a * (1 - a ^ 2) * (r 2 - b)) :=
        continuous_const.mul ((PiLp.continuous_apply 2 _ 2).sub continuous_const)
      have hden : AEMeasurable
          (fun r : Euclid3 ↦ (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2) ^ ((3 : ℝ) / 2)) volume :=
        ((hcont_cyl.pow 2).add
          (continuous_const.mul
            (((PiLp.continuous_apply 2 _ 2).sub continuous_const).pow 2))).aemeasurable.pow_const _
      exact (hnum.aemeasurable.div hden).aestronglyMeasurable
    refine h_shift.mono hmeas ?_
    filter_upwards [h_ne_pt] with r hr
    have hnorm_pos : 0 < ‖r - axisPoint b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
    have hnorm_sq : ‖r - axisPoint b‖ ^ 2 = cylRadius r ^ 2 + (r 2 - b) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, cylRadius_sq]
      simp [Real.norm_eq_abs, sq_abs]
    have hz_le : |r 2 - b| ≤ ‖r - axisPoint b‖ := by
      have hsq : (r 2 - b) ^ 2 ≤ ‖r - axisPoint b‖ ^ 2 := by
        linarith [hnorm_sq, sq_nonneg (cylRadius r)]
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnorm_pos.le]
      exact Real.sqrt_le_sqrt hsq
    have hquad_ge : c * ‖r - axisPoint b‖ ^ 2 ≤ cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2 := by
      have h1 : c ≤ 1 := min_le_left 1 (a ^ 2)
      have h2 : c ≤ a ^ 2 := min_le_right 1 (a ^ 2)
      have h3 : c * cylRadius r ^ 2 ≤ 1 * cylRadius r ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have h4 : c * (r 2 - b) ^ 2 ≤ a ^ 2 * (r 2 - b) ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      nlinarith [hnorm_sq]
    have hden_ge : c ^ ((3 : ℝ) / 2) * ‖r - axisPoint b‖ ^ (3 : ℝ) ≤
        (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2) ^ ((3 : ℝ) / 2) := by
      have hrpow := Real.rpow_le_rpow (by positivity) hquad_ge (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [Real.mul_rpow hc_pos.le (sq_nonneg _), ← Real.rpow_natCast ‖r - axisPoint b‖ 2,
        ← Real.rpow_mul hnorm_pos.le] at hrpow
      have h3 : ((2 : ℕ) : ℝ) * (3 / 2) = 3 := by norm_num
      rw [h3] at hrpow
      exact hrpow
    rw [arsinhCylSource_def, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (by positivity)]
    have hnum_le : |a * (1 - a ^ 2)| * |r 2 - b| ≤
        |a * (1 - a ^ 2)| * ‖r - axisPoint b‖ :=
      mul_le_mul_of_nonneg_left hz_le (abs_nonneg _)
    calc |a * (1 - a ^ 2)| * |r 2 - b| /
          (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2) ^ ((3 : ℝ) / 2)
      _ ≤ |a * (1 - a ^ 2)| * ‖r - axisPoint b‖ /
            (c ^ ((3 : ℝ) / 2) * ‖r - axisPoint b‖ ^ (3 : ℝ)) := by
          exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = C * ‖r - axisPoint b‖ ^ (-2 : ℝ) := by
          dsimp [C]
          have hpow : ‖r - axisPoint b‖ ^ (3 : ℝ) =
              ‖r - axisPoint b‖ * ‖r - axisPoint b‖ ^ (2 : ℝ) := by
            have h3 : (3 : ℝ) = 1 + 2 := by norm_num
            rw [h3, Real.rpow_add hnorm_pos, Real.rpow_one]
          rw [hpow, Real.rpow_neg hnorm_pos.le]
          field_simp [hnorm_pos.ne', (Real.rpow_pos_of_pos hc_pos _).ne']

/-- For `ε ≠ 0`, `logArsinhKernelReg a b ε` is locally Lebesgue integrable on `Euclid3`. -/
theorem locallyIntegrable_logArsinhKernelReg (a b ε : ℝ) (hε : ε ≠ 0) :
    LocallyIntegrable (logArsinhKernelReg a b ε) volume :=
  (contDiff_logArsinhKernelReg a b ε hε).continuous.locallyIntegrable

end Papers.arxiv_2509_00282

end
