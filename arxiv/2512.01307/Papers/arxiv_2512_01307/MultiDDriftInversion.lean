module

public import Papers.arxiv_2512_01307.Defs
public import PaperLib.Analysis.EllipticPDE.HarmonicLiouville

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# Multi-Dimensional Drift Inversion for Stochastic Differential Equations

This module formalizes the multi-dimensional drift-inversion results of Section 3.1 (`\label{sec3}`)
of Hongyu Liu and Zhihui Liu, *Inversions of stochastic processes from ergodic measures of Nonlinear
SDEs* (`arXiv:2512.01307`) (see `DriftInversion.lean` for Theorem 3.1 and Remark 3.1):

* **Theorem 3.2 (`\label{tm-b-i}`)**: characterization of multi-dimensional drift non-uniqueness
  via divergence-free flux perturbations `∇ · ((b₁ - b₂) p) = 0`
  (`drift_nonuniqueness_iff_div_zero_multiD`, `drift_nonuniqueness_curl_3d`) and explicit
  skew-symmetric Gaussian counterexamples satisfying Example 3.1 (`\label{ex1}`) for every
  dimension `d ≥ 2` (`drift_nonuniqueness_counterexample_multiD`).
* **Theorem 3.3 (`\label{tm-lan-b}`)**: explicit inversion formula `b = (β / 2) ∇ ln p_{b,β}`
  (`\eqref{b-p}`), Lipschitz stability (`\eqref{sta-b}`), potential invariance, and injectivity
  for multi-dimensional Langevin equations (`gibbsDensityMultiD_congr_potential`,
  `langevin_drift_inversion_formula`, `langevin_drift_stability`, `langevin_drift_injective`,
  `langevin_drift_injective_admissible`).

## Source correspondence

`SIP-20251201.tex` (`arXiv:2512.01307`), Section 3.1, lines 396–491.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace Gradient Matrix

namespace Papers.arxiv_2512_01307

section MultiDHelpers

private def lpEquiv (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv

private lemma euclidPartial_eq_coordPartial {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartial u i x = Analysis.EllipticPDE.coordPartial u i x := by
  rw [euclidPartial_def, Analysis.EllipticPDE.coordPartial_def]

private lemma coordPartial_sub {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Analysis.EllipticPDE.coordPartial (fun y ↦ u y - v y) i x =
      Analysis.EllipticPDE.coordPartial u i x - Analysis.EllipticPDE.coordPartial v i x := by
  have hsub : fderiv ℝ (fun y ↦ u y - v y) x = fderiv ℝ u x - fderiv ℝ v x :=
    ((hu x).hasFDerivAt.sub (hv x).hasFDerivAt).fderiv
  simp only [Analysis.EllipticPDE.coordPartial_def, hsub, sub_apply]

private lemma coordPartial_const_mul {d : ℕ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Differentiable ℝ u) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Analysis.EllipticPDE.coordPartial (fun y ↦ c * u y) i x =
      c * Analysis.EllipticPDE.coordPartial u i x := by
  have hmul : fderiv ℝ (fun y ↦ c * u y) x = c • fderiv ℝ u x :=
    ((hu x).hasFDerivAt.const_mul c).fderiv
  simp only [Analysis.EllipticPDE.coordPartial_def, hmul, smul_apply, smul_eq_mul]

private lemma coordPartial_twice_diff {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (i : Fin d) :
    Differentiable ℝ (Analysis.EllipticPDE.coordPartial u i) := by
  have hfd : Differentiable ℝ (fderiv ℝ u) :=
    (ContDiff.fderiv_right hu le_rfl).differentiable one_ne_zero
  have hfn : Analysis.EllipticPDE.coordPartial u i =
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) :=
    funext (Analysis.EllipticPDE.coordPartial_def u i)
  rw [hfn]
  exact hfd.clm_apply (differentiable_const (EuclideanSpace.single i (1 : ℝ)))

private lemma coordPartial_comm {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Analysis.EllipticPDE.coordPartial (Analysis.EllipticPDE.coordPartial u j) i x =
      Analysis.EllipticPDE.coordPartial (Analysis.EllipticPDE.coordPartial u i) j x := by
  have hfd_diff : Differentiable ℝ (fderiv ℝ u) :=
    (ContDiff.fderiv_right hu le_rfl).differentiable one_ne_zero
  have hstep : ∀ (a b : Fin d),
      Analysis.EllipticPDE.coordPartial (Analysis.EllipticPDE.coordPartial u b) a x =
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have hfn : Analysis.EllipticPDE.coordPartial u b =
        fun y ↦ fderiv ℝ u y (EuclideanSpace.single b 1) :=
      funext fun y ↦ Analysis.EllipticPDE.coordPartial_def u b y
    rw [Analysis.EllipticPDE.coordPartial_def, hfn]
    have hclm := ((hfd_diff x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single b 1) x)).fderiv
    rw [hclm]
    simp
  rw [hstep i j, hstep j i]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private lemma gradient_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x =
      (2 : ℝ) • innerSL ℝ x := by
    ext v
    rw [fderiv_norm_sq_apply]
    simp [smul_eq_mul]
  have hdual :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (innerSL ℝ x) = x := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  rw [gradient, hfd, map_smul, hdual]

end MultiDHelpers

/-! ### 1. Theorem 3.2 (`\label{tm-b-i}`): Multi-dimensional drift non-uniqueness -/

/-- **Theorem 3.2 (`\label{tm-b-i}`, divergence characterization `\eqref{eq-b}`)**: for a fixed
diffusion tensor `D` and `C^1` drifts `b₁, b₂`, if `(b₁, D)` solves the stationary Fokker–Planck
equation with `C^2` density `p`, then `(b₂, D)` solves it with the same density `p` if and only
if `∇ · ((b₁ - b₂) p) = 0`. -/
theorem drift_nonuniqueness_iff_div_zero_multiD {d : ℕ}
    {b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb₂ : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ b₂ x i))
    (hfp₁ : SolvesStationaryFPMultiD b₁ D p) :
    SolvesStationaryFPMultiD b₂ D p ↔
      ∀ x : EuclideanSpace ℝ (Fin d),
        ∑ i : Fin d,
          Analysis.EllipticPDE.coordPartial (fun y ↦ (b₁ y i - b₂ y i) * p y) i x = 0 := by
  rw [solvesStationaryFPMultiD_iff] at hfp₁ ⊢
  obtain ⟨hD, hb₁, hp, heq₁⟩ := hfp₁
  have hp_diff : Differentiable ℝ p := (hp.of_le (by norm_num)).differentiable one_ne_zero
  have hdiff_sub : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      Analysis.EllipticPDE.coordPartial (fun y ↦ (b₁ y i - b₂ y i) * p y) i x =
        euclidPartial (fun y ↦ b₁ y i * p y) i x -
          euclidPartial (fun y ↦ b₂ y i * p y) i x := by
    intro i x
    have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ (b₁ y i - b₂ y i) * p y) =
        fun y : EuclideanSpace ℝ (Fin d) ↦ b₁ y i * p y - b₂ y i * p y := by
      ext y; ring
    have hb₁p_diff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ b₁ y i * p y) :=
      ((hb₁ i).differentiable one_ne_zero).mul hp_diff
    have hb₂p_diff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ b₂ y i * p y) :=
      ((hb₂ i).differentiable one_ne_zero).mul hp_diff
    rw [hfn, coordPartial_sub hb₁p_diff hb₂p_diff,
      euclidPartial_eq_coordPartial, euclidPartial_eq_coordPartial]
  constructor
  · intro hfp₂ x
    obtain ⟨_, _, _, heq₂⟩ := hfp₂
    simp only [hdiff_sub, Finset.sum_sub_distrib]
    have h1 := heq₁ x
    have h2 := heq₂ x
    linarith
  · intro hdiv
    refine ⟨hD, hb₂, hp, fun x ↦ ?_⟩
    have hx := hdiv x
    simp only [hdiff_sub, Finset.sum_sub_distrib, sub_eq_zero] at hx
    rw [← hx]
    exact heq₁ x

/-- **Theorem 3.2 (`\label{tm-b-i}`, 3D curl condition)**: in `d = 3`, any `C^2` vector
potential `ψ : ℝ^3 → ℝ^3` satisfying `p (b₁ - b₂) = ∇ × ψ` yields a divergence-free flux
perturbation `∇ · ((b₁ - b₂) p) = 0`. -/
theorem drift_nonuniqueness_curl_3d
    {b₁ b₂ ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : ∀ i : Fin 3, ContDiff ℝ 2 (fun x ↦ ψ x i))
    (hcurl : ∀ x : EuclideanSpace ℝ (Fin 3),
      p x • (b₁ x - b₂ x) =
        WithLp.toLp 2 ![
          Analysis.EllipticPDE.coordPartial (fun y ↦ ψ y 2) 1 x -
            Analysis.EllipticPDE.coordPartial (fun y ↦ ψ y 1) 2 x,
          Analysis.EllipticPDE.coordPartial (fun y ↦ ψ y 0) 2 x -
            Analysis.EllipticPDE.coordPartial (fun y ↦ ψ y 2) 0 x,
          Analysis.EllipticPDE.coordPartial (fun y ↦ ψ y 1) 0 x -
            Analysis.EllipticPDE.coordPartial (fun y ↦ ψ y 0) 1 x]) :
    ∀ x : EuclideanSpace ℝ (Fin 3),
      ∑ i : Fin 3,
        Analysis.EllipticPDE.coordPartial (fun y ↦ (b₁ y i - b₂ y i) * p y) i x = 0 := by
  have hd : ∀ (i j : Fin 3),
      Differentiable ℝ (Analysis.EllipticPDE.coordPartial (fun y ↦ ψ y i) j) := by
    intro i j
    have hfn : Analysis.EllipticPDE.coordPartial (fun y ↦ ψ y i) j =
        fun y ↦ fderiv ℝ (fun z ↦ ψ z i) y (EuclideanSpace.single j 1) :=
      funext fun y ↦ Analysis.EllipticPDE.coordPartial_def _ j y
    rw [hfn]
    exact ((ContDiff.fderiv_right (hψ i) le_rfl).clm_apply contDiff_const).differentiable
      one_ne_zero
  have hcomp : ∀ (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)),
      (b₁ y i - b₂ y i) * p y = (p y • (b₁ y - b₂ y)) i := by
    intro i y
    simp [mul_comm]
  intro x
  rw [Fin.sum_univ_three]
  have h0 : (fun y ↦ (b₁ y 0 - b₂ y 0) * p y) =
      fun y ↦ Analysis.EllipticPDE.coordPartial (fun z ↦ ψ z 2) 1 y -
        Analysis.EllipticPDE.coordPartial (fun z ↦ ψ z 1) 2 y := by
    ext y; rw [hcomp 0 y, hcurl y]; rfl
  have h1 : (fun y ↦ (b₁ y 1 - b₂ y 1) * p y) =
      fun y ↦ Analysis.EllipticPDE.coordPartial (fun z ↦ ψ z 0) 2 y -
        Analysis.EllipticPDE.coordPartial (fun z ↦ ψ z 2) 0 y := by
    ext y; rw [hcomp 1 y, hcurl y]; rfl
  have h2 : (fun y ↦ (b₁ y 2 - b₂ y 2) * p y) =
      fun y ↦ Analysis.EllipticPDE.coordPartial (fun z ↦ ψ z 1) 0 y -
        Analysis.EllipticPDE.coordPartial (fun z ↦ ψ z 0) 1 y := by
    ext y; rw [hcomp 2 y, hcurl y]; rfl
  rw [h0, h1, h2,
    coordPartial_sub (hd 2 1) (hd 1 2) 0 x,
    coordPartial_sub (hd 0 2) (hd 2 0) 1 x,
    coordPartial_sub (hd 1 0) (hd 0 1) 2 x,
    coordPartial_comm (hψ 2) 0 1 x,
    coordPartial_comm (hψ 1) 0 2 x,
    coordPartial_comm (hψ 0) 1 2 x]
  ring

/-- **Theorem 3.2 (`\label{tm-b-i}`, multi-dimensional counterexample)**: for every dimension
`d = n + 2 ≥ 2` and `α > 0, β > 0`, with constant isotropic diffusion `σ = √β I_d`
(`D = (β / 2) I_d`), linear drift `b₁(x) = -α x`, Gaussian Gibbs density
`p(x) = (α / (π β))^{d/2} exp(-α ‖x‖^2 / β)`, and skew-symmetric perturbation
`b₂(x) = b₁(x) - J ∇ ln p(x)` (`J ≠ 0`, `Jᵀ = -J`), we have `b₁ ≠ b₂`, both `(b₁, D)` and
`(b₂, D)` share the exact same stationary Fokker–Planck density `p`, and both `(b₁, σ)` and
`(b₂, σ)` satisfy the Example 3.1 ergodicity conditions (`\label{ex1}`). -/
theorem drift_nonuniqueness_counterexample_multiD (n : ℕ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    let d : ℕ := n + 2
    let σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun _ ↦ Real.sqrt β • (1 : Matrix (Fin d) (Fin d) ℝ)
    let D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun _ ↦ (β / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
    let b₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ (-α) • x
    let J : Matrix (Fin d) (Fin d) ℝ :=
      fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let J_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap).comp
        ((Matrix.mulVecLin J).toContinuousLinearMap.comp
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap)
    let p : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ (α / (Real.pi * β)) ^ ((d : ℝ) / 2) * Real.exp (-α * ‖x‖ ^ 2 / β)
    let b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ b₁ x - J_lin (gradient (Real.log ∘ p) x)
    Jᵀ = -J ∧
    J ≠ 0 ∧
    b₁ ≠ b₂ ∧
    IsPositiveProbabilityDensity p (euclideanMeasure d) ∧
    SolvesStationaryFPMultiD b₁ D p ∧
    SolvesStationaryFPMultiD b₂ D p ∧
    SatisfiesExample1Conditions b₁ σ ∧
    SatisfiesExample1Conditions b₂ σ := by
  dsimp only
  set d : ℕ := n + 2
  set σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun _ ↦ Real.sqrt β • (1 : Matrix (Fin d) (Fin d) ℝ)
  set D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun _ ↦ (β / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  set b₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (-α) • x
  set J : Matrix (Fin d) (Fin d) ℝ :=
    fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  set J_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap).comp
      ((Matrix.mulVecLin J).toContinuousLinearMap.comp
        (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap)
  set c : ℝ := (α / (Real.pi * β)) ^ ((d : ℝ) / 2)
  set p : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ c * Real.exp (-α * ‖x‖ ^ 2 / β)
  set b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ b₁ x - J_lin (gradient (Real.log ∘ p) x)
  have h01 : (0 : Fin d) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [d] at hv
  have hJ_skew : Jᵀ = -J := by
    ext i j
    change J j i = -J i j
    dsimp only [J]
    split_ifs <;> simp_all
  have hJ_ne : J ≠ 0 := by
    intro h
    have h01_val := congrFun (congrFun h 0) 1
    simp [J] at h01_val
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hα (mul_pos Real.pi_pos hβ)) _
  have hlogp_eq : (Real.log ∘ p) = fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.log c + (-(α / β)) * ‖x‖ ^ 2 := by
    ext x
    simp only [Function.comp_apply, p]
    rw [Real.log_mul hc_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hgrad_logp : ∀ x : EuclideanSpace ℝ (Fin d),
      gradient (Real.log ∘ p) x = (-2 * α / β) • x := by
    intro x
    rw [hlogp_eq]
    have h1 : gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log c + (-(α / β)) * ‖y‖ ^ 2) x =
        (-(α / β)) • gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x := by
      have hfd : fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log c + (-(α / β)) * ‖y‖ ^ 2) x =
          (-(α / β)) • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x := by
        have hd_norm : DifferentiableAt ℝ
            (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x :=
          ((contDiff_norm_sq (n := 2) ℝ).differentiable (by norm_num) x)
        exact ((hd_norm.hasFDerivAt.const_mul (-(α / β))).const_add (Real.log c)).fderiv
      rw [gradient, gradient, hfd, map_smul]
    rw [h1, gradient_norm_sq, smul_smul]
    congr 1
    ring
  have hb₂_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      b₂ x = (-α) • x + (2 * α / β) • J_lin x := by
    intro x
    simp only [b₂, b₁, hgrad_logp x, map_smul, sub_eq_add_neg, ← neg_smul]
    congr 1
    ring_nf
  have hJ_coord0 : ∀ x : EuclideanSpace ℝ (Fin d), (J_lin x).ofLp 0 = x.ofLp 1 := by
    intro x
    change ∑ j : Fin d, J 0 j * x.ofLp j = x.ofLp 1
    rw [Finset.sum_eq_single 1]
    · simp [J]
    · intro j _ hj1; simp [J, hj1]
    · intro hmem; exact absurd (Finset.mem_univ 1) hmem
  have hJ_coord1 : ∀ x : EuclideanSpace ℝ (Fin d), (J_lin x).ofLp 1 = -x.ofLp 0 := by
    intro x
    change ∑ j : Fin d, J 1 j * x.ofLp j = -x.ofLp 0
    rw [Finset.sum_eq_single 0]
    · simp [J, h01.symm]
    · intro j _ hj0; simp [J, hj0]
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  have hJ_coord_ge2 : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      i ≠ 0 → i ≠ 1 → (J_lin x).ofLp i = 0 := by
    intro x i hi0 hi1
    change ∑ j : Fin d, J i j * x.ofLp j = 0
    exact Finset.sum_eq_zero fun j _ ↦ by simp [J, hi0, hi1]
  have hb_ne : b₁ ≠ b₂ := by
    intro heq
    let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 1 1
    have h0 := congrArg
      (fun f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) ↦ (f e₁).ofLp 0) heq
    rw [hb₂_eq e₁] at h0
    simp only [b₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hJ_coord0 e₁] at h0
    have he1_0 : e₁.ofLp 0 = 0 := by simp [e₁, h01]
    have he1_1 : e₁.ofLp 1 = 1 := by simp [e₁]
    rw [he1_0, he1_1, mul_zero, mul_one, zero_add] at h0
    have hne : 2 * α / β ≠ 0 := by positivity
    exact hne h0.symm
  have hgaussian_int : Integrable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(α / β) * (y i) ^ 2))
      volume :=
    Integrable.fintype_prod (f := fun (_ : Fin d) (t : ℝ) ↦ Real.exp (-(α / β) * t ^ 2))
      fun _ ↦ integrable_exp_neg_mul_sq (div_pos hα hβ)
  have hgaussian_val : (∫ y : Fin d → ℝ, ∏ i : Fin d, Real.exp (-(α / β) * (y i) ^ 2)) =
      (Real.sqrt (Real.pi / (α / β))) ^ d := by
    rw [MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (_ : Fin d) (t : ℝ) ↦ Real.exp (-(α / β) * t ^ 2))]
    simp only [integral_gaussian (α / β), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnorm_sq_lp : ∀ y : Fin d → ℝ,
      ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hfn_gauss : ((fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-α * ‖x‖ ^ 2 / β)) ∘
      WithLp.toLp 2) = fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(α / β) * (y i) ^ 2) := by
    ext y
    simp only [Function.comp_apply, hnorm_sq_lp y, Finset.mul_sum, Finset.sum_div, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    ring
  have hp_pos_prob : IsPositiveProbabilityDensity p (euclideanMeasure d) := by
    rw [isPositiveProbabilityDensity_iff]
    let e_emb : MeasurableEmbedding (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
      (lpEquiv d).symm.toHomeomorph.measurableEmbedding
    have hint_exp : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-α * ‖x‖ ^ 2 / β))
        (euclideanMeasure d) := by
      rw [euclideanMeasure_def d, e_emb.integrable_map_iff, hfn_gauss]
      exact hgaussian_int
    refine ⟨fun x ↦ mul_pos hc_pos (Real.exp_pos _), hint_exp.const_mul c, ?_⟩
    simp only [p, integral_const_mul]
    rw [euclideanMeasure_def d, e_emb.integral_map]
    change c * ∫ y : Fin d → ℝ,
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-α * ‖x‖ ^ 2 / β)) ∘ WithLp.toLp 2) y = 1
    rw [hfn_gauss, hgaussian_val]
    have hsqrt_eq : Real.sqrt (Real.pi / (α / β)) = ((α / (Real.pi * β)) ^ ((1 : ℝ) / 2))⁻¹ := by
      rw [div_div_eq_mul_div, Real.sqrt_eq_rpow, ← Real.inv_rpow (by positivity), inv_div]
    rw [hsqrt_eq, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp_half : (1 : ℝ) / 2 * (d : ℝ) = (d : ℝ) / 2 := by ring
    rw [hexp_half]
    exact mul_inv_cancel₀ hc_pos.ne'
  have hp_eq_mul : p = fun x : EuclideanSpace ℝ (Fin d) ↦ c * Real.exp ((-α / β) * ‖x‖ ^ 2) := by
    ext x
    simp only [p]
    congr 2
    ring
  have hp_cd2 : ContDiff ℝ 2 p := by
    rw [hp_eq_mul]
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))
  have hp_diff : Differentiable ℝ p := (hp_cd2.of_le (by norm_num)).differentiable one_ne_zero
  have hp_partial : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      Analysis.EllipticPDE.coordPartial p i x = (-2 * α / β) * x.ofLp i * p x := by
    intro i x
    have hd_norm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x :=
      (contDiff_norm_sq (n := 2) ℝ).differentiable (by norm_num) x
    have hfd_p : fderiv ℝ p x =
        c • (Real.exp ((-α / β) * ‖x‖ ^ 2) •
          ((-α / β) • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x)) := by
      rw [hp_eq_mul]
      exact (((hd_norm.hasFDerivAt.const_mul (-α / β)).exp).const_mul c).fderiv
    have hinner_single : ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x.ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    rw [Analysis.EllipticPDE.coordPartial_def, hfd_p, smul_apply, smul_apply, smul_apply,
      fderiv_norm_sq_apply, smul_apply, innerSL_apply_apply, hinner_single, hp_eq_mul]
    simp only [smul_eq_mul]
    ring
  have hb₁_cd1 : ∀ i : Fin d, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ b₁ x i) := by
    intro i
    have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦ b₁ x i) =
        fun x ↦ (-α) * x.ofLp i := by
      ext x; simp [b₁, smul_eq_mul]
    rw [hfn]
    have hcoord : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) :=
      ((ContinuousLinearMap.proj i).comp (lpEquiv d).toContinuousLinearMap).contDiff
    exact contDiff_const.mul hcoord
  have hfp₁ : SolvesStationaryFPMultiD b₁ D p := by
    rw [solvesStationaryFPMultiD_iff]
    refine ⟨fun _ _ ↦ contDiff_const, hb₁_cd1, hp_cd2, fun x ↦ ?_⟩
    have hD_term : (∑ i : Fin d, ∑ j : Fin d,
        euclidPartial (euclidPartial (fun y ↦ D y i j * p y) j) i x) =
        ∑ i : Fin d, (β / 2) *
          Analysis.EllipticPDE.coordPartial (Analysis.EllipticPDE.coordPartial p i) i x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · have hfn : (fun y ↦ D y i i * p y) = fun y ↦ (β / 2) * p y := by
          ext y; simp [D]
        have hinner_eq : euclidPartial (fun y ↦ (β / 2) * p y) i =
            Analysis.EllipticPDE.coordPartial (fun y ↦ (β / 2) * p y) i :=
          funext (euclidPartial_eq_coordPartial _ i)
        rw [hfn, euclidPartial_eq_coordPartial, hinner_eq]
        have hfn2 : Analysis.EllipticPDE.coordPartial (fun y ↦ (β / 2) * p y) i =
            fun y ↦ (β / 2) * Analysis.EllipticPDE.coordPartial p i y :=
          funext (coordPartial_const_mul (β / 2) hp_diff i)
        rw [hfn2, coordPartial_const_mul (β / 2) (coordPartial_twice_diff hp_cd2 i)]
      · intro j _ hji
        have hfn : (fun y ↦ D y i j * p y) = fun _ ↦ 0 := by
          ext y; simp [D, Ne.symm hji]
        have hinner0 : euclidPartial (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) j =
            Analysis.EllipticPDE.coordPartial (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) j :=
          funext (euclidPartial_eq_coordPartial _ j)
        rw [hfn, euclidPartial_eq_coordPartial, hinner0]
        have hfn2 :
            Analysis.EllipticPDE.coordPartial (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) j =
            fun _ ↦ 0 := by
          ext y; simp [Analysis.EllipticPDE.coordPartial_def]
        rw [hfn2]
        simp [Analysis.EllipticPDE.coordPartial_def]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    have hb_term : ∀ i : Fin d,
        euclidPartial (fun y ↦ b₁ y i * p y) i x =
          (β / 2) *
            Analysis.EllipticPDE.coordPartial (Analysis.EllipticPDE.coordPartial p i) i x := by
      intro i
      have hfn1 : (fun y ↦ b₁ y i * p y) =
          fun y ↦ (β / 2) * Analysis.EllipticPDE.coordPartial p i y := by
        ext y
        rw [hp_partial i y]
        simp only [b₁, PiLp.smul_apply, smul_eq_mul]
        have hβne : β ≠ 0 := hβ.ne'
        field_simp [hβne]
      rw [hfn1, euclidPartial_eq_coordPartial,
        coordPartial_const_mul (β / 2) (coordPartial_twice_diff hp_cd2 i)]
    rw [hD_term]
    simp only [hb_term, sub_self]
  have hb₂_cd1 : ∀ i : Fin d, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ b₂ x i) := by
    intro i
    have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦ b₂ x i) =
        fun x ↦ (-α) * x.ofLp i + (2 * α / β) * (J_lin x).ofLp i := by
      ext x; rw [hb₂_eq x]; simp [smul_eq_mul]
    rw [hfn]
    have hc1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) :=
      ((ContinuousLinearMap.proj i).comp (lpEquiv d).toContinuousLinearMap).contDiff
    have hc2 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ (J_lin x).ofLp i) :=
      (((ContinuousLinearMap.proj i).comp (lpEquiv d).toContinuousLinearMap).comp J_lin).contDiff
    exact (contDiff_const.mul hc1).add (contDiff_const.mul hc2)
  have hfp₂ : SolvesStationaryFPMultiD b₂ D p := by
    rw [drift_nonuniqueness_iff_div_zero_multiD hb₂_cd1 hfp₁]
    intro x
    have hterm : ∀ i : Fin d,
        Analysis.EllipticPDE.coordPartial (fun y ↦ (b₁ y i - b₂ y i) * p y) i x =
          if i = 0 then
            Analysis.EllipticPDE.coordPartial (Analysis.EllipticPDE.coordPartial p 1) 0 x
          else if i = 1 then
            -Analysis.EllipticPDE.coordPartial (Analysis.EllipticPDE.coordPartial p 0) 1 x
          else 0 := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        have hfn : (fun y ↦ (b₁ y 0 - b₂ y 0) * p y) = Analysis.EllipticPDE.coordPartial p 1 := by
          ext y
          rw [hb₂_eq y, hp_partial 1 y]
          simp only [b₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hJ_coord0 y]
          ring
        rw [hfn]; simp
      · by_cases hi1 : i = 1
        · subst hi1
          have hfn : (fun y ↦ (b₁ y 1 - b₂ y 1) * p y) =
              fun y ↦ (-1 : ℝ) * Analysis.EllipticPDE.coordPartial p 0 y := by
            ext y
            rw [hb₂_eq y, hp_partial 0 y]
            simp only [b₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hJ_coord1 y]
            ring
          rw [hfn, coordPartial_const_mul (-1) (coordPartial_twice_diff hp_cd2 0)]
          simp [hi0]
        · have hfn : (fun y ↦ (b₁ y i - b₂ y i) * p y) = fun _ ↦ 0 := by
            ext y; rw [hb₂_eq y]; simp [b₁, hJ_coord_ge2 y i hi0 hi1]
          rw [hfn]; simp [hi0, hi1, Analysis.EllipticPDE.coordPartial_def]
    simp only [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (1 : Fin d)⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase (0 : Fin d)).erase (1 : Fin d),
        (if i = 0 then
           Analysis.EllipticPDE.coordPartial (Analysis.EllipticPDE.coordPartial p 1) 0 x
         else if i = 1 then
           -Analysis.EllipticPDE.coordPartial (Analysis.EllipticPDE.coordPartial p 0) 1 x
         else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_erase] at hi
      simp [hi.2.1, hi.1]
    rw [hrest]
    simp [h01.symm, coordPartial_comm hp_cd2 0 1 x]
  have hJ_inner : ∀ z : EuclideanSpace ℝ (Fin d), ⟪J_lin z, z⟫ = 0 := by
    intro z
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (1 : Fin d)⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase (0 : Fin d)).erase (1 : Fin d),
        z.ofLp i * (J_lin z).ofLp i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_erase] at hi
      rw [hJ_coord_ge2 z i hi.2.1 hi.1, mul_zero]
    rw [hrest, hJ_coord0 z, hJ_coord1 z]
    ring
  have hJ_norm : ∀ z : EuclideanSpace ℝ (Fin d), ‖J_lin z‖ ≤ ‖z‖ := by
    intro z
    have hsq : ‖J_lin z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
      rw [← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (1 : Fin d)⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase (0 : Fin d)).erase (1 : Fin d),
          (J_lin z).ofLp i ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_erase] at hi
        rw [hJ_coord_ge2 z i hi.2.1 hi.1]
        ring
      rw [hrest, hJ_coord0 z, hJ_coord1 z, add_zero]
      have hsub : (∑ i : Fin d, z.ofLp i ^ 2) =
          z.ofLp 0 ^ 2 +
            (z.ofLp 1 ^ 2 +
              ∑ i ∈ (Finset.univ.erase (0 : Fin d)).erase (1 : Fin d), z.ofLp i ^ 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
        rw [← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (1 : Fin d)⟩)]
      rw [hsub]
      linarith [Finset.sum_nonneg (s := (Finset.univ.erase (0 : Fin d)).erase (1 : Fin d))
        (fun i _ ↦ sq_nonneg (z.ofLp i))]
    nlinarith [norm_nonneg (J_lin z), norm_nonneg z]
  have hσ_diff : ∀ x y : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, ∑ j : Fin d, (σ x i j - σ y i j) ^ 2 = 0 := by
    intro x y; simp [σ]
  have hσ_norm : ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, ∑ j : Fin d, (σ x i j) ^ 2 = (d : ℝ) * β := by
    intro x
    simp only [σ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hrow : ∀ i : Fin d, ∑ j : Fin d, (if i = j then Real.sqrt β else 0) ^ 2 = β := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp [Real.sq_sqrt hβ.le]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hD_posdef : ∀ x : EuclideanSpace ℝ (Fin d), (diffusionTensorOfSigma σ x).PosDef := by
    intro x
    have heq : diffusionTensorOfSigma σ x = (β / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      rw [diffusionTensorOfSigma_apply]
      simp only [σ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, mul_one, ← sq, Real.sq_sqrt hβ.le]
          ring
        · intro l _ hli; simp [Ne.symm hli]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      · have hsum0 : ∑ l : Fin d,
            (Real.sqrt β * if i = l then 1 else 0) *
              (Real.sqrt β * if j = l then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          by_cases hil : i = l
          · subst hil; simp [Ne.symm hij]
          · simp [hil]
        rw [hsum0]
        simp [hij]
    rw [heq]
    exact Matrix.PosDef.one.smul (by positivity)
  have hex1_b₁ : SatisfiesExample1Conditions b₁ σ := by
    have hmon : ∀ x y : EuclideanSpace ℝ (Fin d),
        2 * ⟪b₁ x - b₁ y, x - y⟫ + ∑ i : Fin d, ∑ j : Fin d, (σ x i j - σ y i j) ^ 2 ≤
          (1 : ℝ) * ‖x - y‖ ^ 2 := by
      intro x y
      rw [hσ_diff x y, add_zero]
      have hsub : b₁ x - b₁ y = (-α) • (x - y) := by simp [b₁, smul_sub]
      rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖x - y‖]
    have hcoe : ∀ x : EuclideanSpace ℝ (Fin d),
        2 * ⟪b₁ x, x⟫ + ∑ i : Fin d, ∑ j : Fin d, (σ x i j) ^ 2 ≤
          ((d : ℝ) * β + 1) - (2 * α) * ‖x‖ ^ 2 := by
      intro x
      rw [hσ_norm x]
      simp only [b₁, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith
    have hpol : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖b₁ x‖ ≤ (1 : ℝ) + α * ‖x‖ ^ (1 : ℝ) := by
      intro x
      simp only [b₁, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα, Real.rpow_one]
      linarith
    exact (satisfiesExample1Conditions_iff b₁ σ).mpr
      ⟨1, (d : ℝ) * β + 1, 2 * α, 1, α, 1,
        zero_lt_one, by positivity, by positivity, zero_lt_one, hα, zero_lt_one,
        hmon, hcoe, hpol, hD_posdef⟩
  have hex1_b₂ : SatisfiesExample1Conditions b₂ σ := by
    have hmon : ∀ x y : EuclideanSpace ℝ (Fin d),
        2 * ⟪b₂ x - b₂ y, x - y⟫ + ∑ i : Fin d, ∑ j : Fin d, (σ x i j - σ y i j) ^ 2 ≤
          (1 : ℝ) * ‖x - y‖ ^ 2 := by
      intro x y
      rw [hσ_diff x y, add_zero]
      have hsub : b₂ x - b₂ y = (-α) • (x - y) + (2 * α / β) • J_lin (x - y) := by
        rw [hb₂_eq x, hb₂_eq y, map_sub]
        module
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hJ_inner (x - y), real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖x - y‖]
    have hcoe : ∀ x : EuclideanSpace ℝ (Fin d),
        2 * ⟪b₂ x, x⟫ + ∑ i : Fin d, ∑ j : Fin d, (σ x i j) ^ 2 ≤
          ((d : ℝ) * β + 1) - (2 * α) * ‖x‖ ^ 2 := by
      intro x
      rw [hσ_norm x, hb₂_eq x, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hJ_inner x, real_inner_self_eq_norm_sq]
      linarith
    have hpol : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖b₂ x‖ ≤ (1 : ℝ) + (α + 2 * α / β) * ‖x‖ ^ (1 : ℝ) := by
      intro x
      rw [hb₂_eq x, Real.rpow_one]
      calc
        ‖(-α) • x + (2 * α / β) • J_lin x‖ ≤ ‖(-α) • x‖ + ‖(2 * α / β) • J_lin x‖ :=
          norm_add_le _ _
        _ = α * ‖x‖ + (2 * α / β) * ‖J_lin x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα,
            Real.norm_of_nonneg (by positivity)]
        _ ≤ α * ‖x‖ + (2 * α / β) * ‖x‖ := by
          gcongr
          exact hJ_norm x
        _ ≤ 1 + (α + 2 * α / β) * ‖x‖ := by linarith
    exact (satisfiesExample1Conditions_iff b₂ σ).mpr
      ⟨1, (d : ℝ) * β + 1, 2 * α, 1, α + 2 * α / β, 1,
        zero_lt_one, by positivity, by positivity, zero_lt_one, by positivity, zero_lt_one,
        hmon, hcoe, hpol, hD_posdef⟩
  exact ⟨hJ_skew, hJ_ne, hb_ne, hp_pos_prob, hfp₁, hfp₂, hex1_b₁, hex1_b₂⟩

/-! ### 2. Theorem 3.3 (`\label{tm-lan-b}`): Multi-dimensional Langevin drift inversion -/

/-- The `d`-dimensional normalized Langevin Gibbs density `gibbsDensityMultiD β U` (`\eqref{lan-d}`)
is invariant under the choice of gradient potential `U` of `b`. -/
theorem gibbsDensityMultiD_congr_potential {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {β : ℝ} {U₁ U₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb₁ : HasGradientPotential b U₁)
    (hb₂ : HasGradientPotential b U₂) :
    gibbsDensityMultiD β U₁ = gibbsDensityMultiD β U₂ := by
  rw [hasGradientPotential_iff] at hb₁ hb₂
  have hdiff₁ : Differentiable ℝ U₁ := hb₁.1.differentiable one_ne_zero
  have hdiff₂ : Differentiable ℝ U₂ := hb₂.1.differentiable one_ne_zero
  have hfd_zero : ∀ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun y ↦ U₁ y - U₂ y) x = 0 := by
    intro x
    have hgrad_eq : gradient U₁ x = gradient U₂ x := (hb₁.2 x).trans (hb₂.2 x).symm
    have hfd_eq : fderiv ℝ U₁ x = fderiv ℝ U₂ x :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.injective hgrad_eq
    have hsub : fderiv ℝ (fun y ↦ U₁ y - U₂ y) x = fderiv ℝ U₁ x - fderiv ℝ U₂ x :=
      ((hdiff₁ x).hasFDerivAt.sub (hdiff₂ x).hasFDerivAt).fderiv
    rw [hsub, hfd_eq, sub_self]
  have hconst : ∀ x : EuclideanSpace ℝ (Fin d),
      (fun y ↦ U₁ y - U₂ y) x = (fun y ↦ U₁ y - U₂ y) 0 :=
    fun x ↦ is_const_of_fderiv_eq_zero (fun y ↦ (hdiff₁ y).sub (hdiff₂ y)) hfd_zero x 0
  let c : ℝ := U₁ 0 - U₂ 0
  have hU_shift : ∀ x : EuclideanSpace ℝ (Fin d), U₁ x = U₂ x + c := by
    intro x
    have hx := hconst x
    dsimp only [c] at *
    linarith
  ext x
  simp only [gibbsDensityMultiD_def]
  have hexp_fn : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (2 * U₁ y / β)) =
      fun y ↦ Real.exp (2 * c / β) * Real.exp (2 * U₂ y / β) := by
    ext y
    rw [hU_shift y, ← Real.exp_add]
    congr 1
    ring
  have hexp_x : Real.exp (2 * U₁ x / β) =
      Real.exp (2 * c / β) * Real.exp (2 * U₂ x / β) :=
    congrFun hexp_fn x
  rw [hexp_x, hexp_fn, integral_const_mul]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

/-- **Theorem 3.3 (`\label{tm-lan-b}`, explicit inversion formula `\eqref{b-p}`)**: for a
`d`-dimensional Langevin equation with `β > 0`, `b = ∇ U`, and integrable Gibbs measure
`∫_{ℝ^d} e^{2 U(x) / β} dx < ∞`, the drift is explicitly recovered from the Gibbs density by
`b(x) = (β / 2) ∇ ln p_{b,β}(x)`. -/
theorem langevin_drift_inversion_formula {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {β : ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : HasGradientPotential b U)
    (hint : IsIntegrableGibbsMultiD β U) :
    ∀ x : EuclideanSpace ℝ (Fin d),
      b x = (β / 2) • gradient (fun y ↦ Real.log (gibbsDensityMultiD β U y)) x := by
  have hZ_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (2 * U y / β) ∂(euclideanMeasure d) :=
    gibbsPartitionMultiD_pos hint
  rw [hasGradientPotential_iff] at hb
  rw [isIntegrableGibbsMultiD_iff] at hint
  obtain ⟨hU_cd, hU_grad⟩ := hb
  obtain ⟨hβ, _⟩ := hint
  have hU_diff : Differentiable ℝ U := hU_cd.differentiable one_ne_zero
  let Z : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (2 * U y / β) ∂(euclideanMeasure d)
  have hlog_fn : (fun y ↦ Real.log (gibbsDensityMultiD β U y)) =
      fun y ↦ (2 / β) * U y - Real.log Z := by
    ext y
    rw [gibbsDensityMultiD_def, Real.log_div (Real.exp_ne_zero _) hZ_pos.ne', Real.log_exp]
    ring
  intro x
  have hgrad_eq : gradient (fun y ↦ Real.log (gibbsDensityMultiD β U y)) x =
      (2 / β) • gradient U x := by
    rw [hlog_fn, gradient, gradient]
    have hfd : fderiv ℝ (fun y ↦ (2 / β) * U y - Real.log Z) x = (2 / β) • fderiv ℝ U x :=
      (((hU_diff x).hasFDerivAt.const_mul (2 / β)).sub_const (Real.log Z)).fderiv
    rw [hfd, map_smul]
  rw [hgrad_eq, hU_grad x, smul_smul]
  have hβne : β ≠ 0 := hβ.ne'
  have hcancel : (β / 2) * (2 / β) = 1 := by field_simp [hβne]
  rw [hcancel, one_smul]

/-- **Theorem 3.3 (`\label{tm-lan-b}`, Lipschitz stability `\eqref{sta-b}`)**: for two
`d`-dimensional Langevin potentials `U₁, U₂` with `b_k = ∇ U_k` at fixed noise level `β > 0`,
`‖b₁(x) - b₂(x)‖ = (β / 2) ‖∇ ln p_{b₁,β}(x) - ∇ ln p_{b₂,β}(x)‖`. -/
theorem langevin_drift_stability {d : ℕ}
    {b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {β : ℝ} {U₁ U₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb₁ : HasGradientPotential b₁ U₁)
    (hb₂ : HasGradientPotential b₂ U₂)
    (hint₁ : IsIntegrableGibbsMultiD β U₁)
    (hint₂ : IsIntegrableGibbsMultiD β U₂) :
    ∀ x : EuclideanSpace ℝ (Fin d),
      ‖b₁ x - b₂ x‖ =
        (β / 2) *
          ‖gradient (fun y ↦ Real.log (gibbsDensityMultiD β U₁ y)) x -
            gradient (fun y ↦ Real.log (gibbsDensityMultiD β U₂ y)) x‖ := by
  have hβ : 0 < β := (isIntegrableGibbsMultiD_iff _ _ |>.mp hint₁).1
  intro x
  rw [langevin_drift_inversion_formula hb₁ hint₁ x,
    langevin_drift_inversion_formula hb₂ hint₂ x,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- **Theorem 3.3 (`\label{tm-lan-b}`, injectivity)**: for a fixed `β > 0` and gradient drifts
`b_k = ∇ U_k` with integrable Gibbs densities, `p_{b₁,β} = p_{b₂,β}` if and only if `b₁ = b₂`. -/
theorem langevin_drift_injective {d : ℕ}
    {b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {β : ℝ} {U₁ U₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb₁ : HasGradientPotential b₁ U₁)
    (hb₂ : HasGradientPotential b₂ U₂)
    (hint₁ : IsIntegrableGibbsMultiD β U₁)
    (hint₂ : IsIntegrableGibbsMultiD β U₂) :
    gibbsDensityMultiD β U₁ = gibbsDensityMultiD β U₂ ↔ b₁ = b₂ := by
  constructor
  · intro heq
    ext x
    rw [langevin_drift_inversion_formula hb₁ hint₁ x,
      langevin_drift_inversion_formula hb₂ hint₂ x, heq]
  · rintro rfl
    exact gibbsDensityMultiD_congr_potential hb₁ hb₂

/-- Canonical normalized `d`-dimensional Langevin Gibbs density `p_{b,β}` associated to an
admissible pair `(b, β) ∈ A` (`\eqref{lan-d}`), independent of the choice of potential. -/
def gibbsDensityOfAdmissibleLangevin {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (h : IsAdmissibleLangevin b β) : EuclideanSpace ℝ (Fin d) → ℝ :=
  gibbsDensityMultiD β (Classical.choose ((isAdmissibleLangevin_iff b β).mp h).2)

theorem gibbsDensityOfAdmissibleLangevin_def {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (h : IsAdmissibleLangevin b β) :
    gibbsDensityOfAdmissibleLangevin b β h =
      gibbsDensityMultiD β (Classical.choose ((isAdmissibleLangevin_iff b β).mp h).2) := by
  simp [gibbsDensityOfAdmissibleLangevin]

/-- Admissible-pair form of Theorem 3.3 (`\label{tm-lan-b}`, injectivity): for fixed `β` and
admissible gradient drifts `b₁, b₂`, `p_{b₁,β} = p_{b₂,β}` if and only if `b₁ = b₂`. -/
theorem langevin_drift_injective_admissible {d : ℕ}
    {b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (h₁ : IsAdmissibleLangevin b₁ β) (h₂ : IsAdmissibleLangevin b₂ β) :
    gibbsDensityOfAdmissibleLangevin b₁ β h₁ = gibbsDensityOfAdmissibleLangevin b₂ β h₂ ↔
      b₁ = b₂ :=
  langevin_drift_injective
    (Classical.choose_spec ((isAdmissibleLangevin_iff b₁ β).mp h₁).2).1
    (Classical.choose_spec ((isAdmissibleLangevin_iff b₂ β).mp h₂).2).1
    (Classical.choose_spec ((isAdmissibleLangevin_iff b₁ β).mp h₁).2).2
    (Classical.choose_spec ((isAdmissibleLangevin_iff b₂ β).mp h₂).2).2

end Papers.arxiv_2512_01307
