module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Passariello, "Stochastic Backscatter
   Model for Unstructured Solvers", arXiv:2508.17958 (v1), https://arxiv.org/abs/2508.17958.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.CoulombEigenfunction.Resolvent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Definitions and Fundamental Identities for the Laplacian Backscatter Model

Core operators, Green's function, integrability properties, and fundamental-solution identities
for *Stochastic Backscatter Model for Unstructured Solvers* (`arXiv:2508.17958v1`), stated under
standard Lean axioms on `EuclideanSpace ℝ (Fin 3)` using `TauCeti.laplacian` and
`CoulombEigenfunction.yukawaKernel`.

## Main declarations

- `dirSecondDeriv`, `oneMinusSqDirDerivOp`, `factoredHelmholtzOp`, `laplacianSmoothingOp`:
  directional second derivatives, structured factored Helmholtz operator, and unstructured
  Laplacian smoothing operator.
- `laplacian_finThree_eq_sum_dirSecondDeriv`, `factoredHelmholtzOp_sub_laplacianSmoothingOp_eq`,
  `factoredHelmholtzOp_sub_laplacianSmoothingOp_isBigO`: proof that the factored structured operator
  approximates `(1 - b² Δ)` with error `O(b⁴)` as `b → 0`.
- `screenedGreen`, `screenedGreen_eq_yukawaKernel`, `integrable_screenedGreen`,
  `integral_screenedGreen`, `memLp_two_screenedGreen`, `integral_sq_screenedGreen`,
  `screenedGreen_fundamental_solution_weak`, `screenedGreen_fundamental_solution_pointwise`:
  the 3D screened-Laplacian Green's function `exp (-‖x‖ / b) / (4π b² ‖x‖)`, its `L¹`/`L²`
  properties, and weak/pointwise fundamental solution identities `(1 - b² Δ) G = δ`.
- `factoredGreen1D`, `factoredGreen`, `kokApproxCorrelation`, `gaussianCorrelation`: kernels for the
  structured-grid comparison.

## Source correspondence

Compiled source `template_Article.tex` (`arXiv:2508.17958v1`):

- Eq. (1) (`eq:smoothing1`, line 30): `factoredHelmholtzOp`.
- Eq. (2) (`eq:smoothing2`, line 35): `laplacianSmoothingOp`.
- Approximation claim (line 38): `factoredHelmholtzOp_sub_laplacianSmoothingOp_isBigO`.
- Eq. (3) (`eq:smoothing`, line 47) & Eq. (25) (line 162): `screenedGreen`,
  `screenedGreen_fundamental_solution_weak`, `screenedGreen_fundamental_solution_pointwise`.
- Eq. (34) (line 213): `kokApproxCorrelation`, `gaussianCorrelation`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17958

open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set
open TauCeti Topology
open scoped ContDiff ENNReal RealInnerProductSpace

/-! ### 1. Differential Operators and `O(b⁴)` Approximation -/

section Operators

/-- Second directional derivative of `u : EuclideanSpace ℝ (Fin 3) → ℝ` along coordinate axis
`k : Fin 3`, i.e., `∂² u / ∂x_k²`. -/
def dirSecondDeriv (k : Fin 3) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.basisFun (Fin 3) ℝ k)) x
    (EuclideanSpace.basisFun (Fin 3) ℝ k)

theorem dirSecondDeriv_def (k : Fin 3) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    dirSecondDeriv k u x =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.basisFun (Fin 3) ℝ k)) x
        (EuclideanSpace.basisFun (Fin 3) ℝ k) := by
  rw [dirSecondDeriv]

private lemma contDiff_dirSecondDeriv {k : Fin 3} {n : ℕ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ (n + 2) u) :
    ContDiff ℝ n (dirSecondDeriv k u) := by
  have h1 : ContDiff ℝ (n + 1)
      (fun y ↦ fderiv ℝ u y (EuclideanSpace.basisFun (Fin 3) ℝ k)) := by
    have hf : ContDiff ℝ (n + 1) (fderiv ℝ u) :=
      (contDiff_succ_iff_fderiv.mp hu).2.2
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k)).contDiff.comp hf
  have h2 : ContDiff ℝ n
      (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.basisFun (Fin 3) ℝ k))) :=
    (contDiff_succ_iff_fderiv.mp h1).2.2
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k)).contDiff.comp h2

private lemma dirSecondDeriv_sub {k : Fin 3}
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin 3)) :
    dirSecondDeriv k (fun y ↦ f y - g y) x = dirSecondDeriv k f x - dirSecondDeriv k g x := by
  have hf1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin 3) ℝ k)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k)).contDiff.comp
      (contDiff_succ_iff_fderiv.mp hf).2.2
  have hg1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ g y (EuclideanSpace.basisFun (Fin 3) ℝ k)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k)).contDiff.comp
      (contDiff_succ_iff_fderiv.mp hg).2.2
  have hsub1 : (fun y ↦ fderiv ℝ (fun z ↦ f z - g z) y (EuclideanSpace.basisFun (Fin 3) ℝ k)) =
      fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin 3) ℝ k) -
        fderiv ℝ g y (EuclideanSpace.basisFun (Fin 3) ℝ k) := by
    ext y
    rw [fderiv_fun_sub (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y),
      sub_apply]
  rw [dirSecondDeriv_def, hsub1,
    fderiv_fun_sub (hf1.differentiable one_ne_zero x) (hg1.differentiable one_ne_zero x),
    sub_apply, dirSecondDeriv_def, dirSecondDeriv_def]

private lemma dirSecondDeriv_const_mul {k : Fin 3} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin 3)) :
    dirSecondDeriv k (fun y ↦ c * f y) x = c * dirSecondDeriv k f x := by
  have hf1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin 3) ℝ k)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k)).contDiff.comp
      (contDiff_succ_iff_fderiv.mp hf).2.2
  have hmul1 : (fun y ↦ fderiv ℝ (fun z ↦ c * f z) y (EuclideanSpace.basisFun (Fin 3) ℝ k)) =
      fun y ↦ c * fderiv ℝ f y (EuclideanSpace.basisFun (Fin 3) ℝ k) := by
    ext y
    rw [fderiv_const_mul (hf.differentiable (by norm_num) y) c, smul_apply, smul_eq_mul]
  rw [dirSecondDeriv_def, hmul1,
    fderiv_const_mul (hf1.differentiable one_ne_zero x) c, smul_apply,
    smul_eq_mul, dirSecondDeriv_def]

/-- The 1D screened directional operator `(1 - b² ∂_k²) u`. -/
def oneMinusSqDirDerivOp (k : Fin 3) (b : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  u x - b ^ 2 * dirSecondDeriv k u x

theorem oneMinusSqDirDerivOp_def (k : Fin 3) (b : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    oneMinusSqDirDerivOp k b u x = u x - b ^ 2 * dirSecondDeriv k u x := by
  rw [oneMinusSqDirDerivOp]

private lemma contDiff_oneMinusSqDirDerivOp {k : Fin 3} {n : ℕ} (b : ℝ)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ (n + 2) u) :
    ContDiff ℝ n (oneMinusSqDirDerivOp k b u) :=
  (hu.of_le (by exact_mod_cast Nat.le_add_right n 2)).sub
    (contDiff_const.mul (contDiff_dirSecondDeriv hu))

/-- The factored structured-grid smoothing operator
`(1 - b² ∂_2²)(1 - b² ∂_1²)(1 - b² ∂_0²) u`. -/
def factoredHelmholtzOp (b : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  oneMinusSqDirDerivOp 2 b (oneMinusSqDirDerivOp 1 b (oneMinusSqDirDerivOp 0 b u))

theorem factoredHelmholtzOp_def (b : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    factoredHelmholtzOp b u =
      oneMinusSqDirDerivOp 2 b (oneMinusSqDirDerivOp 1 b (oneMinusSqDirDerivOp 0 b u)) := by
  rw [factoredHelmholtzOp]

@[simp] theorem factoredHelmholtzOp_apply (b : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    factoredHelmholtzOp b u x =
      oneMinusSqDirDerivOp 2 b (oneMinusSqDirDerivOp 1 b (oneMinusSqDirDerivOp 0 b u)) x := by
  rw [factoredHelmholtzOp]

/-- The unstructured Laplacian smoothing operator `(1 - b² Δ) u`. -/
def laplacianSmoothingOp (b : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun x ↦ u x - b ^ 2 * Δ u x

theorem laplacianSmoothingOp_def (b : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    laplacianSmoothingOp b u = fun x ↦ u x - b ^ 2 * Δ u x := by
  ext x
  rw [laplacianSmoothingOp]

@[simp] theorem laplacianSmoothingOp_apply (b : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    laplacianSmoothingOp b u x = u x - b ^ 2 * Δ u x := by
  rw [laplacianSmoothingOp_def]

/-- On `EuclideanSpace ℝ (Fin 3)`, the Laplacian of a `C²` function equals the sum of the three
coordinate second directional derivatives. -/
theorem laplacian_finThree_eq_sum_dirSecondDeriv {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ u x = dirSecondDeriv 0 u x + dirSecondDeriv 1 u x + dirSecondDeriv 2 u x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (contDiff_succ_iff_fderiv.mp hu).2.2.differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hdiff,
    Fin.sum_univ_three]
  simp only [dirSecondDeriv_def]

/-- Exact algebraic expansion of the discrepancy between the factored structured smoothing operator
and `(1 - b² Δ) u` for `u ∈ C⁶(ℝ³)`. -/
theorem factoredHelmholtzOp_sub_laplacianSmoothingOp_eq (b : ℝ)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 6 u)
    (x : EuclideanSpace ℝ (Fin 3)) :
    factoredHelmholtzOp b u x - laplacianSmoothingOp b u x =
      b ^ 4 * (dirSecondDeriv 2 (dirSecondDeriv 1 u) x +
        dirSecondDeriv 2 (dirSecondDeriv 0 u) x +
        dirSecondDeriv 1 (dirSecondDeriv 0 u) x) -
      b ^ 6 * dirSecondDeriv 2 (dirSecondDeriv 1 (dirSecondDeriv 0 u)) x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu4 : ContDiff ℝ 4 u := hu.of_le (by norm_num)
  have hD0_c4 : ContDiff ℝ 4 (dirSecondDeriv 0 u) := contDiff_dirSecondDeriv hu
  have hD0_c2 : ContDiff ℝ 2 (dirSecondDeriv 0 u) := hD0_c4.of_le (by norm_num)
  have hD1_c2 : ContDiff ℝ 2 (dirSecondDeriv 1 u) := contDiff_dirSecondDeriv hu4
  have hD10_c2 : ContDiff ℝ 2 (dirSecondDeriv 1 (dirSecondDeriv 0 u)) :=
    contDiff_dirSecondDeriv hD0_c4
  have h0_eq : oneMinusSqDirDerivOp 0 b u = fun y ↦ u y - b ^ 2 * dirSecondDeriv 0 u y :=
    funext (oneMinusSqDirDerivOp_def 0 b u)
  have h10_eq : ∀ y, oneMinusSqDirDerivOp 1 b (oneMinusSqDirDerivOp 0 b u) y =
      (u y - b ^ 2 * dirSecondDeriv 0 u y) -
        b ^ 2 * (dirSecondDeriv 1 u y - b ^ 2 * dirSecondDeriv 1 (dirSecondDeriv 0 u) y) := by
    intro y
    rw [oneMinusSqDirDerivOp_def, h0_eq,
      dirSecondDeriv_sub hu2 (contDiff_const.mul hD0_c2), dirSecondDeriv_const_mul _ hD0_c2]
  have hD2_10 : dirSecondDeriv 2 (oneMinusSqDirDerivOp 1 b (oneMinusSqDirDerivOp 0 b u)) x =
      (dirSecondDeriv 2 u x - b ^ 2 * dirSecondDeriv 2 (dirSecondDeriv 0 u) x) -
        b ^ 2 * (dirSecondDeriv 2 (dirSecondDeriv 1 u) x -
          b ^ 2 * dirSecondDeriv 2 (dirSecondDeriv 1 (dirSecondDeriv 0 u)) x) := by
    have hfun : oneMinusSqDirDerivOp 1 b (oneMinusSqDirDerivOp 0 b u) =
        fun y ↦ (u y - b ^ 2 * dirSecondDeriv 0 u y) -
          b ^ 2 * (dirSecondDeriv 1 u y - b ^ 2 * dirSecondDeriv 1 (dirSecondDeriv 0 u) y) :=
      funext h10_eq
    rw [hfun,
      dirSecondDeriv_sub (hu2.sub (contDiff_const.mul hD0_c2))
        (contDiff_const.mul (hD1_c2.sub (contDiff_const.mul hD10_c2))),
      dirSecondDeriv_sub hu2 (contDiff_const.mul hD0_c2),
      dirSecondDeriv_const_mul _ hD0_c2,
      dirSecondDeriv_const_mul _ (hD1_c2.sub (contDiff_const.mul hD10_c2)),
      dirSecondDeriv_sub hD1_c2 (contDiff_const.mul hD10_c2),
      dirSecondDeriv_const_mul _ hD10_c2]
  rw [factoredHelmholtzOp_apply, oneMinusSqDirDerivOp_def, h10_eq x, hD2_10,
    laplacianSmoothingOp_apply, laplacian_finThree_eq_sum_dirSecondDeriv hu2 x]
  ring

/-- The factored operator approximates `(1 - b² Δ) u` with error `O(b⁴)` as `b → 0`. -/
theorem factoredHelmholtzOp_sub_laplacianSmoothingOp_isBigO
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 6 u)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (fun b : ℝ ↦ factoredHelmholtzOp b u x - laplacianSmoothingOp b u x) =O[𝓝 (0 : ℝ)]
      fun b ↦ b ^ 4 := by
  set c₁ : ℝ := dirSecondDeriv 2 (dirSecondDeriv 1 u) x +
    dirSecondDeriv 2 (dirSecondDeriv 0 u) x + dirSecondDeriv 1 (dirSecondDeriv 0 u) x
  set c₂ : ℝ := dirSecondDeriv 2 (dirSecondDeriv 1 (dirSecondDeriv 0 u)) x
  refine IsBigO.of_bound (|c₁| + |c₂|) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with b hb
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hb
  rw [factoredHelmholtzOp_sub_laplacianSmoothingOp_eq b hu x, Real.norm_eq_abs, Real.norm_eq_abs]
  have hfact : b ^ 4 * c₁ - b ^ 6 * c₂ = b ^ 4 * (c₁ - b ^ 2 * c₂) := by ring
  have hpow : |b ^ 4| = b ^ 4 := abs_of_nonneg (by positivity)
  rw [hfact, abs_mul, hpow]
  have hcoeff : |c₁ - b ^ 2 * c₂| ≤ |c₁| + |c₂| := by
    have hb1 : b ^ 2 ≤ 1 := by nlinarith [sq_abs b, abs_nonneg b, hb]
    calc |c₁ - b ^ 2 * c₂| ≤ |c₁| + |b ^ 2 * c₂| := abs_sub c₁ (b ^ 2 * c₂)
      _ = |c₁| + b ^ 2 * |c₂| := by rw [abs_mul, abs_of_nonneg (sq_nonneg b)]
      _ ≤ |c₁| + 1 * |c₂| := by gcongr
      _ = |c₁| + |c₂| := by ring
  calc b ^ 4 * |c₁ - b ^ 2 * c₂| ≤ b ^ 4 * (|c₁| + |c₂|) :=
      mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = (|c₁| + |c₂|) * b ^ 4 := by ring

end Operators

/-! ### 2. Screened-Laplacian Green's Function and Yukawa Equivalence -/

section ScreenedGreen

/-- The 3D Green's function `G(x) = exp (-‖x‖ / b) / (4 π b² ‖x‖)` for `(1 - b² Δ) G = δ`
(set to `0` at the integrable singularity `x = 0`). -/
def screenedGreen (b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if x = 0 then 0 else Real.exp (-‖x‖ / b) / (4 * Real.pi * b ^ 2 * ‖x‖)

theorem screenedGreen_def (b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    screenedGreen b x = if x = 0 then 0 else Real.exp (-‖x‖ / b) / (4 * Real.pi * b ^ 2 * ‖x‖) := by
  rw [screenedGreen]

@[simp] theorem screenedGreen_zero (b : ℝ) : screenedGreen b 0 = 0 := by
  simp [screenedGreen_def]

@[simp] theorem screenedGreen_of_ne_zero (b : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    screenedGreen b x = Real.exp (-‖x‖ / b) / (4 * Real.pi * b ^ 2 * ‖x‖) := by
  simp [screenedGreen_def, hx]

@[simp] theorem screenedGreen_neg (b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    screenedGreen b (-x) = screenedGreen b x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [screenedGreen_of_ne_zero, hx, neg_ne_zero.mpr hx]

theorem screenedGreen_nonneg (b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ screenedGreen b x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [screenedGreen_of_ne_zero b hx]
    positivity

theorem screenedGreen_pos {b : ℝ} (hb : 0 < b) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    0 < screenedGreen b x := by
  rw [screenedGreen_of_ne_zero b hx]
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  positivity

@[fun_prop] theorem measurable_screenedGreen (b : ℝ) : Measurable (screenedGreen b) := by
  have hfn : screenedGreen b = fun x ↦ if x = 0 then 0 else
      Real.exp (-‖x‖ / b) / (4 * Real.pi * b ^ 2 * ‖x‖) := funext (screenedGreen_def b)
  rw [hfn]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  fun_prop

/-- Exact identification with `CoulombEigenfunction.yukawaKernel b⁻¹` away from the origin. -/
theorem screenedGreen_eq_yukawaKernel {b : ℝ} (hb : 0 < b) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) :
    screenedGreen b x = b⁻¹ ^ 2 * CoulombEigenfunction.yukawaKernel b⁻¹ x := by
  rw [screenedGreen_of_ne_zero b hx,
    CoulombEigenfunction.yukawaKernel_three (inv_pos.mpr hb) hx]
  field_simp [hb.ne']

/-- `screenedGreen b` agrees almost everywhere with `b⁻¹ ^ 2 * yukawaKernel b⁻¹`. -/
theorem screenedGreen_ae_eq_yukawaKernel {b : ℝ} (hb : 0 < b) :
    screenedGreen b =ᵐ[volume] fun x ↦ b⁻¹ ^ 2 * CoulombEigenfunction.yukawaKernel b⁻¹ x := by
  have hnull : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ∈
      ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact measure_singleton 0
  filter_upwards [hnull] with x hx
  exact screenedGreen_eq_yukawaKernel hb hx

/-- For `b > 0`, `screenedGreen b` is integrable on `ℝ³`. -/
theorem integrable_screenedGreen {b : ℝ} (hb : 0 < b) :
    Integrable (screenedGreen b) volume :=
  ((CoulombEigenfunction.integrable_yukawaKernel (E := EuclideanSpace ℝ (Fin 3))
    (inv_pos.mpr hb)).const_mul (b⁻¹ ^ 2)).congr (screenedGreen_ae_eq_yukawaKernel hb).symm

/-- For `b > 0`, the Green's function normalizes to `∫ G = 1`. -/
theorem integral_screenedGreen {b : ℝ} (hb : 0 < b) :
    ∫ x : EuclideanSpace ℝ (Fin 3), screenedGreen b x = 1 := by
  rw [integral_congr_ae (screenedGreen_ae_eq_yukawaKernel hb), integral_const_mul,
    CoulombEigenfunction.integral_yukawaKernel (E := EuclideanSpace ℝ (Fin 3)) (inv_pos.mpr hb)]
  have hb2 : b⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hb.ne')
  exact mul_inv_cancel₀ hb2

/-- Fundamental solution identity (weak form): for every `φ ∈ C_c²(ℝ³, ℝ)` and `x ∈ ℝ³`,
`∫ G(x - y) (φ(y) - b² Δ φ(y)) dy = φ(x)`. -/
theorem screenedGreen_fundamental_solution_weak {b : ℝ} (hb : 0 < b)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∫ y : EuclideanSpace ℝ (Fin 3), screenedGreen b (x - y) * laplacianSmoothingOp b φ y =
      φ x := by
  have hconv := CoulombEigenfunction.yukawaConv_neg_laplacian_add (E := EuclideanSpace ℝ (Fin 3))
    (F := ℝ) (inv_pos.mpr hb) hφ hφc x
  rw [CoulombEigenfunction.yukawaConv_def] at hconv
  have hae : (fun y ↦ screenedGreen b (x - y) * laplacianSmoothingOp b φ y) =ᵐ[volume]
      fun y ↦ CoulombEigenfunction.yukawaKernel b⁻¹ (x - y) •
        (-Δ φ y + b⁻¹ ^ 2 • φ y) := by
    have hshift : ∀ᵐ y : EuclideanSpace ℝ (Fin 3), x - y ≠ 0 := by
      have hsub : ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton x
      filter_upwards [hsub] with y hy
      exact sub_ne_zero.mpr (Ne.symm hy)
    filter_upwards [hshift] with y hy
    rw [screenedGreen_eq_yukawaKernel hb hy, laplacianSmoothingOp_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hb.ne']
    ring
  rw [integral_congr_ae hae]
  exact hconv

/-- Pointwise PDE away from the origin: `(1 - b² Δ) G(x) = 0` for `x ≠ 0`. -/
theorem screenedGreen_fundamental_solution_pointwise {b : ℝ} (hb : 0 < b)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    laplacianSmoothingOp b (screenedGreen b) x = 0 := by
  let C : ℝ := (4 * Real.pi * b ^ 2)⁻¹
  let F : ℝ → ℝ := fun r ↦ C * Real.exp (-r / b) * r⁻¹
  let dF : ℝ → ℝ := fun r ↦ -C * Real.exp (-r / b) * (b⁻¹ * r⁻¹ + r⁻¹ ^ 2)
  have hopen : IsOpen ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ) := isOpen_compl_singleton
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hF_cd : ContDiffAt ℝ 2 F ‖x‖ := by
    have hexp : ContDiffAt ℝ 2 (fun r ↦ C * Real.exp (-r / b)) ‖x‖ :=
      contDiffAt_const.mul ((contDiffAt_id.neg.div_const b).exp)
    have hinv : ContDiffAt ℝ 2 (fun r : ℝ ↦ r⁻¹) ‖x‖ := contDiffAt_id.inv hx0.ne'
    exact hexp.mul hinv
  have hloc : (fun y : EuclideanSpace ℝ (Fin 3) ↦ F ‖y‖) =ᶠ[𝓝 x] screenedGreen b := by
    filter_upwards [hopen.mem_nhds hx] with y (hy : y ≠ 0)
    dsimp only [F, C]
    rw [screenedGreen_of_ne_zero b hy]
    ring
  have hΔ_eq : Δ (screenedGreen b) x = Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ F ‖y‖) x :=
    (InnerProductSpace.laplacian_congr_nhds hloc).eq_of_nhds.symm
  have hcomp : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ F ‖y‖) x =
      deriv (deriv F) ‖x‖ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) *
        deriv F ‖x‖ / ‖x‖ :=
    ContDiffAt.laplacian_comp_norm hF_cd hx
  have hdF : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (dF r) r := by
    intro r (hr : 0 < r)
    have hexp : HasDerivAt (fun t ↦ C * Real.exp (-t / b))
        (C * (Real.exp (-r / b) * (-1 / b))) r := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t / b) (-1 / b) r := by
        simpa using (hasDerivAt_id r).neg.div_const b
      exact (h1.exp).const_mul C
    have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
    refine (hexp.mul hinv).congr_deriv ?_
    dsimp only [dF]
    field_simp [hr.ne', hb.ne']
    ring
  have hderiv1 : deriv F ‖x‖ = dF ‖x‖ := (hdF ‖x‖ hx0).deriv
  have hnhds : deriv F =ᶠ[𝓝 ‖x‖] dF :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx0) fun r hr ↦ (hdF r hr).deriv
  have hd2F : HasDerivAt dF
      (C * Real.exp (-‖x‖ / b) *
        (b⁻¹ ^ 2 * ‖x‖⁻¹ + 2 * b⁻¹ * ‖x‖⁻¹ ^ 2 + 2 * ‖x‖⁻¹ ^ 3)) ‖x‖ := by
    have hexp : HasDerivAt (fun t ↦ -C * Real.exp (-t / b))
        (-C * (Real.exp (-‖x‖ / b) * (-1 / b))) ‖x‖ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t / b) (-1 / b) ‖x‖ := by
        simpa using (hasDerivAt_id ‖x‖).neg.div_const b
      exact (h1.exp).const_mul (-C)
    have h1 : HasDerivAt (fun t : ℝ ↦ b⁻¹ * t⁻¹) (b⁻¹ * -(‖x‖ ^ 2)⁻¹) ‖x‖ :=
      (hasDerivAt_inv hx0.ne').const_mul b⁻¹
    have h2 : HasDerivAt (fun t : ℝ ↦ t⁻¹ ^ 2) (2 * ‖x‖⁻¹ ^ 1 * -(‖x‖ ^ 2)⁻¹) ‖x‖ :=
      (hasDerivAt_inv hx0.ne').pow 2
    refine (hexp.mul (h1.add h2)).congr_deriv ?_
    simp only [Pi.add_apply]
    field_simp [hx0.ne', hb.ne']
    ring
  have hderiv2 : deriv (deriv F) ‖x‖ =
      C * Real.exp (-‖x‖ / b) *
        (b⁻¹ ^ 2 * ‖x‖⁻¹ + 2 * b⁻¹ * ‖x‖⁻¹ ^ 2 + 2 * ‖x‖⁻¹ ^ 3) := by
    rw [hnhds.deriv_eq, hd2F.deriv]
  rw [laplacianSmoothingOp_apply, hΔ_eq, hcomp, finrank_euclideanSpace_fin, hderiv1, hderiv2,
    screenedGreen_of_ne_zero b hx]
  dsimp only [dF, C]
  field_simp [hb.ne', Real.pi_ne_zero, hx0.ne']
  ring

/-- For `b > 0`, `x ↦ (screenedGreen b x) ^ 2` is integrable on `ℝ³`. -/
theorem integrable_sq_screenedGreen {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ screenedGreen b x ^ 2) volume := by
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ screenedGreen b x ^ 2)
      volume := ((measurable_screenedGreen b).pow_const 2).aestronglyMeasurable
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    if x = 0 then 0 else Real.exp (-2 * ‖x‖ / b) / (16 * Real.pi ^ 2 * b ^ 4 * ‖x‖ ^ 2)
  have hcongr : (fun x : EuclideanSpace ℝ (Fin 3) ↦ screenedGreen b x ^ 2) = g := by
    ext x
    by_cases hx : x = 0
    · simp [hx, g]
    · simp only [g, hx, ↓reduceIte, screenedGreen_of_ne_zero b hx, div_pow, ← Real.exp_nat_mul]
      congr 2 <;> ring
  rw [hcongr]
  -- Integrate over polar coordinates via `toSphere` + `volumeIoiPow 2`
  have hmeas_g : Measurable g := hcongr ▸ (measurable_screenedGreen b).pow_const 2
  have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal ‖g x‖ = ENNReal.ofReal (g x) := by
    intro x
    rw [Real.norm_of_nonneg]
    rw [← hcongr]
    exact sq_nonneg _
  refine ⟨hmeas_g.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [hnorm_eq]
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume)
    (f := fun x ↦ ENNReal.ofReal (g x)) (ENNReal.measurable_ofReal.comp hmeas_g)]
  have hfin_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  simp_rw [hfin_dim]
  have hinner : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (g (r • (u : _)))) =
        ENNReal.ofReal ((2 / b)⁻¹ / (16 * Real.pi ^ 2 * b ^ 4)) := by
    intro u
    have hu_ne : (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h0
      have h1 : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere u
      simp [h0] at h1
    have hcongr_r : Set.EqOn
        (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (g (r • (u : _))))
        (fun r : ℝ ↦ ENNReal.ofReal ((16 * Real.pi ^ 2 * b ^ 4)⁻¹) *
          ENNReal.ofReal (Real.exp (-(2 / b) * r)))
        (Ioi 0) := by
      intro r (hr : 0 < r)
      have hru : r • (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := smul_ne_zero hr.ne' hu_ne
      have hnorm_ru : ‖r • (u : EuclideanSpace ℝ (Fin 3))‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one]
      dsimp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hru h).elim), hnorm_ru,
        ← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [hr.ne', Real.pi_ne_zero, hb.ne']
    have hmeas_exp : Measurable (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-(2 / b) * r))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have hint_exp : Integrable (fun r : ℝ ↦ Real.exp (-(2 / b) * r)) (volume.restrict (Ioi 0)) :=
      integrableOn_exp_mul_Ioi (show -(2 / b) < 0 from neg_lt_zero.mpr (by positivity)) 0
    have hlint_exp :
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(2 / b) * r))) =
          ENNReal.ofReal (2 / b)⁻¹ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
        integral_exp_mul_Ioi (show -(2 / b) < 0 from neg_lt_zero.mpr (by positivity)) 0]
      congr 1
      rw [mul_zero, Real.exp_zero]
      field_simp [hb.ne']
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_r,
      lintegral_const_mul _ hmeas_exp, hlint_exp, ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  simp_rw [hinner, lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- For `b > 0`, `screenedGreen b` belongs to `L²(ℝ³)`. -/
theorem memLp_two_screenedGreen {b : ℝ} (hb : 0 < b) :
    MemLp (screenedGreen b) 2 volume := by
  rw [memLp_two_iff_integrable_sq (measurable_screenedGreen b).aestronglyMeasurable]
  exact integrable_sq_screenedGreen hb

/-- For `b > 0`, the squared `L²` norm of `screenedGreen b` equals `(8 * π * b ^ 3)⁻¹`. -/
theorem integral_sq_screenedGreen {b : ℝ} (hb : 0 < b) :
    ∫ x : EuclideanSpace ℝ (Fin 3), screenedGreen b x ^ 2 = (8 * Real.pi * b ^ 3)⁻¹ := by
  have hint := integrable_sq_screenedGreen hb
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint]
  have hfin_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  simp_rw [hfin_dim, smul_eq_mul]
  have hray : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∫ r in Ioi (0 : ℝ), r ^ 2 * screenedGreen b (r • (u : _)) ^ 2) =
        b / (32 * Real.pi ^ 2 * b ^ 4) := by
    intro u
    have hu_ne : (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h0
      have h1 : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere u
      simp [h0] at h1
    have hcongr : Set.EqOn
        (fun r : ℝ ↦ r ^ 2 * screenedGreen b (r • (u : _)) ^ 2)
        (fun r : ℝ ↦ (16 * Real.pi ^ 2 * b ^ 4)⁻¹ * Real.exp (-(2 / b) * r)) (Ioi 0) := by
      intro r (hr : 0 < r)
      have hru : r • (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := smul_ne_zero hr.ne' hu_ne
      have hnorm_ru : ‖r • (u : EuclideanSpace ℝ (Fin 3))‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one]
      dsimp only
      rw [screenedGreen_of_ne_zero b hru, hnorm_ru, div_pow, ← Real.exp_nat_mul]
      rw [show (2 : ℕ) * (-r / b) = -(2 / b) * r by push_cast; ring]
      field_simp [hr.ne', Real.pi_ne_zero, hb.ne']
      norm_num
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    have hexp : ∫ r in Ioi (0 : ℝ), Real.exp (-(2 / b) * r) = (2 / b)⁻¹ := by
      have h1 := integral_exp_mul_Ioi (show -(2 / b) < 0 from neg_lt_zero.mpr (by positivity)) 0
      rw [h1, mul_zero, Real.exp_zero]
      field_simp [hb.ne']
    rw [hexp]
    field_simp [hb.ne', Real.pi_ne_zero]
    ring
  simp_rw [hray, integral_const, smul_eq_mul]
  have hvol : ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ) = 4 * Real.pi := by
    have h1 := TauCeti.toSphere_volume_apply_univ (E := EuclideanSpace ℝ (Fin 3))
    rw [measureReal_def, h1, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
    have hG : Real.Gamma (((3 : ℕ) : ℝ) / 2) = √Real.pi / 2 := by
      rw [show ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hpow : Real.pi ^ (((3 : ℕ) : ℝ) / 2) = Real.pi * √Real.pi := by
      rw [show ((3 : ℕ) : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hG, hpow]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    ring
  rw [hvol]
  field_simp [hb.ne', Real.pi_ne_zero]
  ring

end ScreenedGreen

/-! ### 3. Structured-Grid Comparison Kernels (Kok 2017) -/

section KokComparison

/-- The 1D screened-Laplacian Green's function `(2 b)⁻¹ exp (-|x| / b)` solving
`(1 - b² d²/dx²) G₁ = δ`. -/
def factoredGreen1D (b x : ℝ) : ℝ :=
  (2 * b)⁻¹ * Real.exp (-|x| / b)

theorem factoredGreen1D_def (b x : ℝ) :
    factoredGreen1D b x = (2 * b)⁻¹ * Real.exp (-|x| / b) := by
  rw [factoredGreen1D]

/-- The 3D factored Green's kernel `∏ k, factoredGreen1D b (x k)`. -/
def factoredGreen (b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∏ k : Fin 3, factoredGreen1D b (x k)

theorem factoredGreen_def (b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    factoredGreen b x = ∏ k : Fin 3, factoredGreen1D b (x k) := by
  rw [factoredGreen]

/-- Structured-grid spatial correlation kernel `∏ k, (1 + |r_k| / b) * exp (-|r_k| / b)` from
Kok (2017). -/
def kokApproxCorrelation (b : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∏ k : Fin 3, (1 + |r k| / b) * Real.exp (-|r k| / b)

theorem kokApproxCorrelation_def (b : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    kokApproxCorrelation b r = ∏ k : Fin 3, (1 + |r k| / b) * Real.exp (-|r k| / b) := by
  rw [kokApproxCorrelation]

/-- Isotropic Gaussian spatial correlation kernel `exp (-‖r‖² / (2 b²))`. -/
def gaussianCorrelation (b : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-‖r‖ ^ 2 / (2 * b ^ 2))

theorem gaussianCorrelation_def (b : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    gaussianCorrelation b r = Real.exp (-‖r‖ ^ 2 / (2 * b ^ 2)) := by
  rw [gaussianCorrelation]

end KokComparison

end Papers.arxiv_2508_17958

end
