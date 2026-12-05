module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiujiang Jin, Aryan Mokhtari,
   "Affine-Invariant Global Non-Asymptotic Convergence Analysis of BFGS under Self-Concordance",
   arXiv:2507.00361v2, https://arxiv.org/abs/2507.00361. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00361.Defs

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Hessian

/-!
# Self-Concordant Analytic Lemmas for BFGS Convergence Analysis

Analytic and matrix-order lemmas for `IsStrictlyConvexStronglySelfConcordant f M`
(`arXiv:2507.00361v2`, Appendix B: Lemmas B.3, B.4, B.5, B.7, B.8), plus `C²` regularity,
positive-definiteness, Rodomanov–Nesterov Hessian sandwiches, and `ω`/`ω⁻¹` scaling bounds.

## Source correspondence

Read against `main.tex` (`arXiv:2507.00361v2`):
* Assumption `\label{ass_self_concodant}`: `isSymm_hessianMat`, `posSemidef_hessianMat`,
  `continuous_hessianMat`, `contDiff_two`, `posDef_hessianMat`, `gradient_eq_zero_iff_eq`,
  `hessianMat_lower`, `hessianMat_upper`, `averageHessianMat_lower_left`–
  `averageHessianMat_inv_le_hessianMat_inv`, `sub_sub_inner_gradient_eq_integral`.
* Lemma `\label{lemma_omega}`: `strictAntiOn_nesterovOmega_Ioc`
  through `scaledGap_le_sqrt_ratio_mul`.
* Lemma `\label{lemma_concordance}`: `le_add_nesterovOmega`, `le_add_nesterovOmegaStar`.
* Lemma `\label{lemma_Hessian}`: `M_mul_hessianLocalNorm_sub_le_scaledGap` through
  `hessianMat_sublevel_le`.
* Lemma `\label{lemma_g}`: `suboptimalityGap_le_one_add_scaledGap_mul_tildeGrad_sq`,
  `div_one_add_scaledGap_le_tildeGrad_sq_div`.
* Lemma `\label{lemma_eigenvalue}`: `two_mul_suboptimalityGap_le_sq_mul_tildeGrad_sq`,
  `tildeGrad_sq_le_two_mul_sq_mul_suboptimalityGap`,
  `tildeGrad_sq_div_suboptimalityGap_bounds`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_00361

open Filter InnerProductSpace MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### 1. Regularity, Positive Definiteness, and Rodomanov–Nesterov Bounds -/

section RegularityAndLoewner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma continuous_sum_univ {α M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] {s : Finset ι} {g : ι → α → M}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- At every point `x`, `hessianMat f x` is symmetric. -/
theorem IsStrictlyConvexStronglySelfConcordant.isSymm_hessianMat
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x : EuclideanSpace ℝ ι) : (Optimization.hessianMat f x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, Optimization.hessianMat_apply, Optimization.hessianMat_apply]
  exact second_derivative_symmetric (fun y ↦ (hf.differentiable y).hasFDerivAt)
    (hf.differentiable_fderiv x).hasFDerivAt
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- At every point `x`, `hessianMat f x` is positive semidefinite. -/
theorem IsStrictlyConvexStronglySelfConcordant.posSemidef_hessianMat
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x : EuclideanSpace ℝ ι) : (Optimization.hessianMat f x).PosSemidef := by
  have hfun : ⇑(toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearEquiv ∘ fderiv ℝ f =
      gradient f := by
    funext y
    simp only [Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    exact ((toDual ℝ (EuclideanSpace ℝ ι)).eq_symm_apply.2 toDual_gradient).symm
  have hgrad : HasFDerivAt (gradient f) (TauCeti.hessianOperator f x) x := by
    have h := (toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearEquiv.hasFDerivAt.comp x
      (hf.differentiable_fderiv x).hasFDerivAt
    rw [hfun] at h
    have hd := h.differentiableAt.hasFDerivAt
    rwa [TauCeti.fderiv_gradient] at hd
  have hpos := hf.convexOn.isPositive_of_hasFDerivAt_gradient (x := x) univ_mem
    (Eventually.of_forall hf.differentiable) hgrad
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hf.isSymm_hessianMat x)) fun w ↦ ?_
  rw [star_trivial, ← WithLp.ofLp_toLp 2 w,
    Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator]
  simpa only [ContinuousLinearMap.coe_coe, RCLike.re_to_real] using hpos.2 (WithLp.toLp 2 w)

/-- Continuity of `Optimization.hessianMat f` under `IsStrictlyConvexStronglySelfConcordant`. -/
theorem IsStrictlyConvexStronglySelfConcordant.continuous_hessianMat
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M) :
    Continuous (Optimization.hessianMat f) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hquad : ∀ (x : EuclideanSpace ℝ ι) (u : ι → ℝ),
      |u ⬝ᵥ ((Optimization.hessianMat f x - Optimization.hessianMat f y) *ᵥ u)| ≤
        M * Optimization.hessianLocalNorm f y (x - y) *
          (u ⬝ᵥ (Optimization.hessianMat f y *ᵥ u)) := fun x u ↦ by
    set r : ℝ := M * Optimization.hessianLocalNorm f y (x - y)
    have hr : 0 ≤ r := mul_nonneg hf.pos.le (Optimization.hessianLocalNorm_nonneg f y (x - y))
    have h1r : 0 < 1 + r := by linarith
    have hup := Matrix.dotProduct_mulVec_le_of_loewner (hf.hessianMat_sub_le x y y) u
    have hlow_mat := hf.hessianMat_sub_le y x y
    rw [Optimization.hessianLocalNorm_sub_comm] at hlow_mat
    have hlow0 : Optimization.hessianMat f y ≤ (1 + r) • Optimization.hessianMat f x := by
      have h1 := add_le_add_right hlow_mat (Optimization.hessianMat f x)
      rw [add_sub_cancel] at h1
      exact h1.trans_eq (by rw [add_smul, one_smul, add_comm])
    have hlow := Matrix.dotProduct_mulVec_le_of_loewner hlow0 u
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at hup hlow
    have hHy_nn : 0 ≤ u ⬝ᵥ (Optimization.hessianMat f y *ᵥ u) := by
      simpa only [star_trivial] using (hf.posSemidef_hessianMat y).dotProduct_mulVec_nonneg u
    have h_inv : (1 / (1 + r)) * (u ⬝ᵥ (Optimization.hessianMat f y *ᵥ u)) ≤
        u ⬝ᵥ (Optimization.hessianMat f x *ᵥ u) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h1r]; linarith
    have hfrac : -r ≤ 1 / (1 + r) - 1 := by
      rw [← sub_nonneg, show 1 / (1 + r) - 1 - (-r) = r ^ 2 / (1 + r) by
        field_simp [h1r.ne']; ring]
      positivity
    rw [Matrix.sub_mulVec, dotProduct_sub]
    exact abs_le.mpr ⟨by nlinarith, hup⟩
  have hnorm_tends : Tendsto (fun x : EuclideanSpace ℝ ι ↦
      M * Optimization.hessianLocalNorm f y (x - y)) (𝓝 y) (𝓝 0) := by
    have hcoord : ∀ i : ι, Continuous fun x : EuclideanSpace ℝ ι ↦ (x - y).ofLp i := fun i ↦ by
      have heq : (fun x : EuclideanSpace ℝ ι ↦ (x - y).ofLp i) =
          fun x ↦ ⟪EuclideanSpace.single i (1 : ℝ), x - y⟫_ℝ := funext fun x ↦ by
        simp [EuclideanSpace.inner_single_left]
      rw [heq]
      exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp
        (continuous_id.sub continuous_const)
    have hqf : Continuous fun x : EuclideanSpace ℝ ι ↦
        (x - y).ofLp ⬝ᵥ (Optimization.hessianMat f y *ᵥ (x - y).ofLp) := by
      simp only [dotProduct, Matrix.mulVec]
      exact continuous_sum_univ fun i _ ↦ (hcoord i).mul
        (continuous_sum_univ fun j _ ↦ continuous_const.mul (hcoord j))
    have h0 : M * Optimization.hessianLocalNorm f y (y - y) = 0 := by simp
    rw [← h0]
    have hsqrt : Continuous fun x : EuclideanSpace ℝ ι ↦
        Optimization.hessianLocalNorm f y (x - y) := by
      simpa only [Optimization.hessianLocalNorm_def] using hqf.sqrt
    exact (continuous_const.mul hsqrt).tendsto y
  have hpair : ∀ (A : Matrix ι ι ℝ) (a b : ι),
      Pi.single a (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single b 1) = A a b := fun A a b ↦ by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  have hdiag : ∀ k : ι, Tendsto (fun x ↦
      Optimization.hessianMat f x k k - Optimization.hessianMat f y k k) (𝓝 y) (𝓝 0) := fun k ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun x ↦ by simpa [hpair] using hquad x (Pi.single k 1))
      (by simpa [hpair] using hnorm_tends.mul_const (Optimization.hessianMat f y k k))
  let u : ι → ℝ := Pi.single i 1 + Pi.single j 1
  have hu_tends : Tendsto (fun x ↦
      u ⬝ᵥ ((Optimization.hessianMat f x - Optimization.hessianMat f y) *ᵥ u)) (𝓝 y) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun x ↦ hquad x u)
      (by simpa using hnorm_tends.mul_const (u ⬝ᵥ (Optimization.hessianMat f y *ᵥ u)))
  have hid : ∀ x, Optimization.hessianMat f x i j - Optimization.hessianMat f y i j =
      (u ⬝ᵥ ((Optimization.hessianMat f x - Optimization.hessianMat f y) *ᵥ u) -
        (Optimization.hessianMat f x i i - Optimization.hessianMat f y i i) -
        (Optimization.hessianMat f x j j - Optimization.hessianMat f y j j)) / 2 := fun x ↦ by
    have hji := ((hf.isSymm_hessianMat x).sub (hf.isSymm_hessianMat y)).apply j i
    simp only [Matrix.sub_apply] at hji
    simp only [u, dotProduct_add, add_dotProduct, Matrix.mulVec_add, hpair, Matrix.sub_apply]
    linarith
  have hdiff : Tendsto (fun x ↦
      Optimization.hessianMat f x i j - Optimization.hessianMat f y i j) (𝓝 y) (𝓝 0) := by
    simp_rw [hid]; simpa using ((hu_tends.sub (hdiag i)).sub (hdiag j)).div_const 2
  rw [ContinuousAt]
  simpa only [sub_add_cancel, zero_add] using hdiff.add_const (Optimization.hessianMat f y i j)


/-- Every `IsStrictlyConvexStronglySelfConcordant` function is `ContDiff ℝ 2 f`. -/
theorem IsStrictlyConvexStronglySelfConcordant.contDiff_two
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M) :
    ContDiff ℝ 2 f := by
  let projCLM : ι → (EuclideanSpace ℝ ι →L[ℝ] ℝ) := fun i ↦
    innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hproj : ∀ i (v : EuclideanSpace ℝ ι), projCLM i v = v.ofLp i := fun i v ↦ by
    simp [projCLM, EuclideanSpace.inner_single_left]
  have hd2_eq : fderiv ℝ (fderiv ℝ f) = fun x ↦
      ∑ j : ι, ∑ i : ι, Optimization.hessianMat f x i j •
        ((projCLM j).smulRight (projCLM i)) := by
    ext x v w
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, hproj, Optimization.hessianMat_apply]
    have hv : v = ∑ j : ι, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    have hw : w = ∑ i : ι, w.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rhs; rw [hw, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul, smul_eq_mul]; ring
  have hcont_d2 : Continuous (fderiv ℝ (fderiv ℝ f)) := by
    rw [hd2_eq]
    exact continuous_sum_univ fun j _ ↦ continuous_sum_univ fun i _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hf.continuous_hessianMat)).smul
        continuous_const
  have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ f) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_fderiv]
    exact ⟨hf.differentiable_fderiv, by simp, contDiff_zero.mpr hcont_d2⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  exact ⟨hf.differentiable, by simp, hcd1⟩

/-- Every `IsStrictlyConvexStronglySelfConcordant` function has a positive-definite Hessian
at every point. -/
theorem IsStrictlyConvexStronglySelfConcordant.posDef_hessianMat
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x : EuclideanSpace ℝ ι) : (Optimization.hessianMat f x).PosDef := by
  have hpsd_x := hf.posSemidef_hessianMat x
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd_x.isHermitian fun u hu ↦ ?_
  rw [star_trivial]
  refine lt_of_le_of_ne' (by simpa only [star_trivial] using hpsd_x.dotProduct_mulVec_nonneg u)
    fun h0 ↦ ?_
  set v : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hv : v ≠ 0 := fun hv0 ↦ hu (by simpa [v] using congrArg WithLp.ofLp hv0)
  have hy0 : ∀ y : EuclideanSpace ℝ ι,
      v.ofLp ⬝ᵥ (Optimization.hessianMat f y *ᵥ v.ofLp) = 0 := fun y ↦ by
    have hupper := Matrix.dotProduct_mulVec_le_of_loewner (hf.hessianMat_sub_le y x x) u
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, h0, mul_zero, sub_zero] at hupper
    have hlower : 0 ≤ u ⬝ᵥ (Optimization.hessianMat f y *ᵥ u) := by
      simpa only [star_trivial] using (hf.posSemidef_hessianMat y).dotProduct_mulVec_nonneg u
    exact le_antisymm hupper hlower
  have hd_line : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ f (x + s • v)) ⟪v, gradient f (x + t • v)⟫_ℝ t ∧
        HasDerivAt (fun s : ℝ ↦ ⟪v, gradient f (x + s • v)⟫_ℝ)
          (v.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • v) *ᵥ v.ofLp)) t := fun t ↦ by
    have hγ : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h1 := hasDerivAt_line_inner_gradient hf.differentiable x v t
    have h2 := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t
      ((hf.contDiff_two.contDiffAt (x := x + t • v)).hasDerivAt_gradient_comp hγ)
    rw [real_inner_comm] at h1
    refine ⟨h1, ?_⟩
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm,
      Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator] using h2
  set φ : ℝ → ℝ := fun t ↦ f (x + t • v)
  set ψ : ℝ → ℝ := fun t ↦ ⟪v, gradient f (x + t • v)⟫_ℝ
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ 0 t := fun t ↦ by
    simpa only [hy0 (x + t • v)] using (hd_line t).2
  have hψ_const : ∀ t : ℝ, ψ t = ψ 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hψ_deriv s).differentiableAt)
      (fun s ↦ (hψ_deriv s).deriv) t 0
  have hlin_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ φ s - s * ψ 0) 0 t := fun t ↦ by
    have h1 : HasDerivAt φ (ψ t) t := (hd_line t).1
    rw [hψ_const t] at h1
    simpa using h1.fun_sub ((hasDerivAt_id t).mul_const (ψ 0))
  have hφ_aff : ∀ t : ℝ, φ t = f x + t * ψ 0 := fun t ↦ by
    have h := is_const_of_deriv_eq_zero (fun s ↦ (hlin_deriv s).differentiableAt)
      (fun s ↦ (hlin_deriv s).deriv) t 0
    simp only [φ, zero_smul, add_zero, zero_mul, sub_zero] at h
    linarith
  have hne : x ≠ x + v := fun heq ↦ hv (by simpa using heq.symm)
  have hmid := hf.strictConvexOn.2 (mem_univ x) (mem_univ (x + v)) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x + v) = x + (1 / 2 : ℝ) • v by module] at hmid
  simp only [smul_eq_mul] at hmid
  have hhalf := hφ_aff (1 / 2)
  have hone := hφ_aff 1
  simp only [φ, one_smul, one_mul] at hhalf hone
  linarith

/-- Stationarity equivalence: `gradient f x = 0 ↔ x = x_*`. -/
theorem IsStrictlyConvexStronglySelfConcordant.gradient_eq_zero_iff_eq
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (x : EuclideanSpace ℝ ι) : gradient f x = 0 ↔ x = x_star := by
  refine ⟨fun hg ↦ ?_, fun h ↦ by subst h; exact gradient_eq_zero_of_isMinOn hx_star⟩
  have hmin : IsMinOn f Set.univ x := fun y _ ↦ by
    have hle := hf.convexOn.inner_gradient_sub_le (hf.differentiable x) y
    rw [hg, inner_zero_left] at hle
    exact le_of_sub_nonneg hle
  exact eq_of_isMinOn_of_strictConvexOn hf.strictConvexOn hmin hx_star

/-- Global pointwise Hessian lower bound:
`(1 / (1 + M ‖y - x‖_x)) ∇²f(x) ≤ ∇²f(y)`. -/
theorem IsStrictlyConvexStronglySelfConcordant.hessianMat_lower
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ ι) :
    (1 / (1 + M * Optimization.hessianLocalNorm f x (y - x))) • Optimization.hessianMat f x ≤
      Optimization.hessianMat f y := by
  have h := hf.hessianMat_sub_le x y x
  rw [Optimization.hessianLocalNorm_sub_comm] at h
  have hle : Optimization.hessianMat f x ≤
      (1 + M * Optimization.hessianLocalNorm f x (y - x)) • Optimization.hessianMat f y := by
    have h1 := add_le_add_right h (Optimization.hessianMat f y)
    rw [add_sub_cancel] at h1
    refine h1.trans_eq ?_
    rw [add_smul, one_smul, add_comm]
  have hc : 0 < 1 + M * Optimization.hessianLocalNorm f x (y - x) := by
    have := hf.pos; have := Optimization.hessianLocalNorm_nonneg f x (y - x); positivity
  have hs := smul_le_smul_of_nonneg_left hle
    (by positivity : 0 ≤ 1 / (1 + M * Optimization.hessianLocalNorm f x (y - x)))
  rwa [smul_smul, one_div_mul_cancel hc.ne', one_smul] at hs

/-- Global pointwise Hessian upper bound: `∇²f(y) ≤ (1 + M ‖y - x‖_x) ∇²f(x)`. -/
theorem IsStrictlyConvexStronglySelfConcordant.hessianMat_upper
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ ι) :
    Optimization.hessianMat f y ≤
      (1 + M * Optimization.hessianLocalNorm f x (y - x)) • Optimization.hessianMat f x := by
  have h1 := add_le_add_right (hf.hessianMat_sub_le y x x) (Optimization.hessianMat f x)
  rw [add_sub_cancel] at h1
  refine h1.trans_eq ?_
  rw [add_smul, one_smul, add_comm]

private lemma inv_one_add_sub_tangent_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / (1 + b) - (a - b) / (1 + b) ^ 2 ≤ 1 / (1 + a) := by
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  rw [← sub_nonneg, show 1 / (1 + a) - (1 / (1 + b) - (a - b) / (1 + b) ^ 2) =
      (b - a) ^ 2 / ((1 + a) * (1 + b) ^ 2) by field_simp [h1a.ne', h1b.ne']; ring]
  positivity

private lemma posDef_inv_smul {A : Matrix ι ι ℝ} {c : ℝ} (hA : A.PosDef) (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  let _ : Invertible c := invertibleOfNonzero hc
  rw [Matrix.inv_smul A c ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), invOf_eq_inv]

private lemma averageHessianMat_lower_aux {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (x y w₀ : EuclideanSpace ℝ ι) {r : ℝ}
    (hr : 0 ≤ r) {a g : ℝ → ℝ} (ha_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a t)
    (ha_sub : ∀ t ∈ Icc (0 : ℝ) 1, a t - M * r / 2 = M * r * g t) (hg_cont : Continuous g)
    (hg_int : ∫ t in (0 : ℝ)..1, g t = 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, (1 / (1 + a t)) • Optimization.hessianMat f w₀ ≤
      Optimization.hessianMat f (x + t • (y - x))) :
    (1 / (1 + M * r / 2)) • Optimization.hessianMat f w₀ ≤
      Optimization.averageHessianMat f x y := by
  set b : ℝ := M * r / 2
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg hf.pos.le hr) (by norm_num)
  let A : ℝ → Matrix ι ι ℝ :=
    fun t ↦ (1 / (1 + b) - (M * r / (1 + b) ^ 2) * g t) • Optimization.hessianMat f w₀
  have hA_cont : ContinuousOn A (uIcc 0 1) :=
    ((continuous_const.sub (continuous_const.mul hg_cont)).smul continuous_const).continuousOn
  have hB_cont : ContinuousOn (fun t : ℝ ↦ Optimization.hessianMat f (x + t • (y - x)))
      (uIcc 0 1) :=
    (hf.continuous_hessianMat.comp
      (by fun_prop : Continuous fun t : ℝ ↦ x + t • (y - x))).continuousOn
  have hAB : ∀ t ∈ Icc (0 : ℝ) 1, A t ≤ Optimization.hessianMat f (x + t • (y - x)) :=
    fun t ht ↦ by
      have hdiff : 1 / (1 + b) - (M * r / (1 + b) ^ 2) * g t ≤ 1 / (1 + a t) := by
        rw [show (M * r / (1 + b) ^ 2) * g t = (M * r * g t) / (1 + b) ^ 2 by ring]
        dsimp [b]; rw [← ha_sub t ht]; exact inv_one_add_sub_tangent_le (ha_nn t ht) hb
      have hle1 : A t ≤ (1 / (1 + a t)) • Optimization.hessianMat f w₀ := by
        rw [Matrix.le_iff, ← sub_smul]
        exact (hf.posSemidef_hessianMat w₀).smul (sub_nonneg.mpr hdiff)
      exact hle1.trans (hbound t ht)
  have hint := Matrix.intervalIntegral_mono_loewner hA_cont hB_cont hAB
  have hsc_int : (∫ t in (0 : ℝ)..1, (1 / (1 + b) - (M * r / (1 + b) ^ 2) * g t)) =
      1 / (1 + b) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hg_cont.intervalIntegrable (μ := volume) 0 1).const_mul _),
      intervalIntegral.integral_const_mul, hg_int, mul_zero, sub_zero]
    simp
  dsimp [A] at hint
  rwa [intervalIntegral.integral_smul_const, hsc_int,
    ← Optimization.averageHessianMat_def] at hint

private lemma averageHessianMat_upper_aux {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (x y w₀ : EuclideanSpace ℝ ι)
    {c : ℝ} {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_int : ∫ t in (0 : ℝ)..1, g t = c)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      Optimization.hessianMat f (x + t • (y - x)) ≤ g t • Optimization.hessianMat f w₀) :
    Optimization.averageHessianMat f x y ≤ c • Optimization.hessianMat f w₀ := by
  have hA_cont : ContinuousOn (fun t : ℝ ↦ Optimization.hessianMat f (x + t • (y - x)))
      (uIcc 0 1) :=
    (hf.continuous_hessianMat.comp
      (by fun_prop : Continuous fun t : ℝ ↦ x + t • (y - x))).continuousOn
  have hB_cont : ContinuousOn (fun t : ℝ ↦ g t • Optimization.hessianMat f w₀) (uIcc 0 1) :=
    (hg_cont.smul continuous_const).continuousOn
  have hint := Matrix.intervalIntegral_mono_loewner hA_cont hB_cont hbound
  rwa [intervalIntegral.integral_smul_const, hg_int, ← Optimization.averageHessianMat_def] at hint

/-- Segment-averaged Hessian lower bound relative to the left endpoint. -/
theorem IsStrictlyConvexStronglySelfConcordant.averageHessianMat_lower_left
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ ι) :
    (1 / (1 + M * Optimization.hessianLocalNorm f x (y - x) / 2)) • Optimization.hessianMat f x ≤
      Optimization.averageHessianMat f x y := by
  set r : ℝ := Optimization.hessianLocalNorm f x (y - x)
  refine averageHessianMat_lower_aux hf x y x (Optimization.hessianLocalNorm_nonneg f x (y - x))
    (a := fun t ↦ t * M * r) (g := fun t ↦ t - 1 / 2)
    (fun t ht ↦
      mul_nonneg (mul_nonneg ht.1 hf.pos.le) (Optimization.hessianLocalNorm_nonneg _ _ _))
    (fun t _ ↦ by ring) (by fun_prop) ?_ fun t ht ↦ ?_
  · rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable
      0 1) intervalIntegrable_const]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    norm_num
  · have hlow := hf.hessianMat_lower x (x + t • (y - x))
    rw [add_sub_cancel_left, Optimization.hessianLocalNorm_smul, abs_of_nonneg ht.1] at hlow
    simpa only [mul_assoc, mul_left_comm] using hlow

/-- Segment-averaged Hessian upper bound relative to the left endpoint. -/
theorem IsStrictlyConvexStronglySelfConcordant.averageHessianMat_upper_left
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ ι) :
    Optimization.averageHessianMat f x y ≤
      (1 + M * Optimization.hessianLocalNorm f x (y - x) / 2) • Optimization.hessianMat f x := by
  set r : ℝ := Optimization.hessianLocalNorm f x (y - x)
  refine averageHessianMat_upper_aux hf x y x (g := fun t ↦ 1 + t * (M * r)) (by fun_prop) ?_
    fun t ht ↦ ?_
  · rw [intervalIntegral.integral_add intervalIntegrable_const
      (((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 1).mul_const _),
      intervalIntegral.integral_mul_const, integral_id]
    simp; ring
  · have hup := hf.hessianMat_upper x (x + t • (y - x))
    rw [add_sub_cancel_left, Optimization.hessianLocalNorm_smul, abs_of_nonneg ht.1] at hup
    simpa only [r, mul_assoc, mul_left_comm] using hup

/-- Segment-averaged Hessian lower bound relative to the right endpoint. -/
theorem IsStrictlyConvexStronglySelfConcordant.averageHessianMat_lower_right
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ ι) :
    (1 / (1 + M * Optimization.hessianLocalNorm f x (y - x) / 2)) • Optimization.hessianMat f y ≤
      Optimization.averageHessianMat f x y := by
  set r : ℝ := Optimization.hessianLocalNorm f x (y - x)
  refine averageHessianMat_lower_aux hf x y y (Optimization.hessianLocalNorm_nonneg f x (y - x))
    (a := fun t ↦ (1 - t) * M * r) (g := fun t ↦ 1 / 2 - t)
    (fun t ht ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hf.pos.le)
      (Optimization.hessianLocalNorm_nonneg _ _ _))
    (fun t _ ↦ by ring) (by fun_prop) ?_ fun t ht ↦ ?_
  · rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 1)]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    norm_num
  · have hlow := hf.hessianMat_sub_le y (x + t • (y - x)) x
    have hsub : y - (x + t • (y - x)) = (1 - t) • (y - x) := by module
    rw [hsub, Optimization.hessianLocalNorm_smul, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hlow
    have hle_mat : Optimization.hessianMat f y ≤
        (1 + (1 - t) * M * r) • Optimization.hessianMat f (x + t • (y - x)) := by
      have h1 := add_le_add_right hlow (Optimization.hessianMat f (x + t • (y - x)))
      rw [add_sub_cancel] at h1
      refine h1.trans_eq ?_
      rw [add_smul, one_smul]; simp only [r, mul_assoc, mul_left_comm]
    have hpos : 0 < 1 + (1 - t) * M * r := by
      have := hf.pos; have := sub_nonneg.mpr ht.2
      have := Optimization.hessianLocalNorm_nonneg f x (y - x); positivity
    have hs := smul_le_smul_of_nonneg_left hle_mat (div_nonneg zero_le_one hpos.le)
    rwa [smul_smul, one_div_mul_cancel hpos.ne', one_smul] at hs

/-- Segment-averaged Hessian upper bound relative to the right endpoint. -/
theorem IsStrictlyConvexStronglySelfConcordant.averageHessianMat_upper_right
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ ι) :
    Optimization.averageHessianMat f x y ≤
      (1 + M * Optimization.hessianLocalNorm f x (y - x) / 2) • Optimization.hessianMat f y := by
  set r : ℝ := Optimization.hessianLocalNorm f x (y - x)
  refine averageHessianMat_upper_aux hf x y y (g := fun t ↦ 1 + (1 - t) * (M * r)) (by fun_prop)
    ?_ fun t ht ↦ ?_
  · rw [intervalIntegral.integral_add intervalIntegrable_const
      (((by fun_prop : Continuous fun t : ℝ ↦ 1 - t).intervalIntegrable 0 1).mul_const _),
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 1),
      integral_id]
    simp; ring
  · have hup := hf.hessianMat_sub_le (x + t • (y - x)) y x
    have hsub : x + t • (y - x) - y = -((1 - t) • (y - x)) := by module
    rw [hsub, Optimization.hessianLocalNorm_neg, Optimization.hessianLocalNorm_smul,
      abs_of_nonneg (sub_nonneg.mpr ht.2)] at hup
    have h1 := add_le_add_right hup (Optimization.hessianMat f y)
    rw [add_sub_cancel] at h1
    refine h1.trans_eq ?_
    rw [add_smul, one_smul]; simp only [r, mul_left_comm]

/-- Positive definiteness of `averageHessianMat f x y`. -/
theorem IsStrictlyConvexStronglySelfConcordant.posDef_averageHessianMat
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ ι) : (Optimization.averageHessianMat f x y).PosDef := by
  have hc : 0 < 1 / (1 + M * Optimization.hessianLocalNorm f x (y - x) / 2) := by
    have := hf.pos; have := Optimization.hessianLocalNorm_nonneg f x (y - x); positivity
  simpa only [add_sub_cancel] using
    ((hf.posDef_hessianMat x).smul hc).add_posSemidef
      (Matrix.le_iff.mp (hf.averageHessianMat_lower_left x y))

/-- Inverse pointwise Hessian upper bound. -/
theorem IsStrictlyConvexStronglySelfConcordant.hessianMat_inv_upper
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ ι) :
    (Optimization.hessianMat f y)⁻¹ ≤
      (1 + M * Optimization.hessianLocalNorm f x (y - x)) • (Optimization.hessianMat f x)⁻¹ := by
  set c : ℝ := 1 + M * Optimization.hessianLocalNorm f x (y - x)
  have hc : 0 < c := by
    have := hf.pos; have := Optimization.hessianLocalNorm_nonneg f x (y - x); positivity
  have hHx := hf.posDef_hessianMat x
  have hinv := (hHx.smul (inv_pos.mpr hc)).inv_le_inv
    (by simpa only [one_div] using hf.hessianMat_lower x y)
  rwa [posDef_inv_smul hHx (inv_ne_zero hc.ne'), inv_inv] at hinv

/-- Inverse pointwise Hessian lower bound. -/
theorem IsStrictlyConvexStronglySelfConcordant.hessianMat_inv_lower
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ ι) :
    (1 / (1 + M * Optimization.hessianLocalNorm f x (y - x))) • (Optimization.hessianMat f x)⁻¹ ≤
      (Optimization.hessianMat f y)⁻¹ := by
  set c : ℝ := 1 + M * Optimization.hessianLocalNorm f x (y - x)
  have hc : 0 < c := by
    have := hf.pos; have := Optimization.hessianLocalNorm_nonneg f x (y - x); positivity
  have hHx := hf.posDef_hessianMat x
  have hinv := (hf.posDef_hessianMat y).inv_le_inv (hf.hessianMat_upper x y)
  rwa [posDef_inv_smul hHx hc.ne', ← one_div] at hinv

/-- Inverse segment-averaged Hessian comparison relative to the right endpoint. -/
theorem IsStrictlyConvexStronglySelfConcordant.hessianMat_inv_le_averageHessianMat_inv
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ ι) :
    (Optimization.hessianMat f y)⁻¹ ≤
      (1 + M * Optimization.hessianLocalNorm f x (y - x) / 2) •
        (Optimization.averageHessianMat f x y)⁻¹ := by
  set c : ℝ := 1 + M * Optimization.hessianLocalNorm f x (y - x) / 2
  have hc : 0 < c := by
    have := hf.pos; have := Optimization.hessianLocalNorm_nonneg f x (y - x); positivity
  have hG := hf.posDef_averageHessianMat x y
  have hle : c⁻¹ • Optimization.averageHessianMat f x y ≤ Optimization.hessianMat f y := by
    have hs := smul_le_smul_of_nonneg_left (hf.averageHessianMat_upper_right x y)
      (inv_nonneg.mpr hc.le)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hs
  have hinv := (hG.smul (inv_pos.mpr hc)).inv_le_inv hle
  rwa [posDef_inv_smul hG (inv_ne_zero hc.ne'), inv_inv] at hinv

/-- Inverse segment-averaged Hessian comparison relative to the left endpoint. -/
theorem IsStrictlyConvexStronglySelfConcordant.averageHessianMat_inv_le_hessianMat_inv
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ ι) :
    (Optimization.averageHessianMat f x y)⁻¹ ≤
      (1 + M * Optimization.hessianLocalNorm f x (y - x) / 2) •
        (Optimization.hessianMat f x)⁻¹ := by
  set c : ℝ := 1 + M * Optimization.hessianLocalNorm f x (y - x) / 2
  have hc : 0 < c := by
    have := hf.pos; have := Optimization.hessianLocalNorm_nonneg f x (y - x); positivity
  have hHx := hf.posDef_hessianMat x
  have hinv := (hHx.smul (inv_pos.mpr hc)).inv_le_inv
    (by simpa only [one_div] using hf.averageHessianMat_lower_left x y)
  rwa [posDef_inv_smul hHx (inv_ne_zero hc.ne'), inv_inv] at hinv

private lemma continuous_line_quadForm {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (x v : EuclideanSpace ℝ ι) :
    Continuous fun t : ℝ ↦
      (1 - t) * (v.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • v) *ᵥ v.ofLp)) := by
  have hH : Continuous fun t : ℝ ↦ Optimization.hessianMat f (x + t • v) :=
    hf.continuous_hessianMat.comp (by fun_prop)
  refine (continuous_const.sub continuous_id).mul ?_
  simp only [dotProduct, Matrix.mulVec]
  exact continuous_sum_univ fun i _ ↦ continuous_const.mul
    (continuous_sum_univ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hH)).mul continuous_const)

/-- Second-order Taylor integral identity along the segment from `x` to `y`. -/
theorem IsStrictlyConvexStronglySelfConcordant.sub_sub_inner_gradient_eq_integral
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ ι) :
    f y - f x - ⟪gradient f x, y - x⟫_ℝ =
      ∫ t in (0 : ℝ)..1, (1 - t) *
        ((y - x).ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • (y - x)) *ᵥ (y - x).ofLp)) := by
  set v : EuclideanSpace ℝ ι := y - x
  let φ : ℝ → ℝ := fun t ↦ f (x + t • v) + (1 - t) * ⟪gradient f (x + t • v), v⟫_ℝ
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ
      ((1 - t) * (v.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • v) *ᵥ v.ofLp))) t :=
    fun t _ ↦ by
      have hf1 := hasDerivAt_line_inner_gradient hf.differentiable x v t
      have hγ : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      have hg_vec := (hf.contDiff_two.contDiffAt (x := x + t • v)).hasDerivAt_gradient_comp hγ
      have hg_inner : HasDerivAt (fun s : ℝ ↦ ⟪gradient f (x + s • v), v⟫_ℝ)
          (v.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • v) *ᵥ v.ofLp)) t := by
        simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm,
          Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator] using
          (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hg_vec
      have h1t : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      convert hf1.add (h1t.mul hg_inner) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_line_quadForm hf x v).intervalIntegrable 0 1)]
  dsimp [φ]
  simp only [one_smul, zero_smul, add_zero, sub_self, zero_mul, sub_zero, one_mul,
    add_sub_cancel, v]
  ring

end RegularityAndLoewner

/-! ### 2. Lemma B.3 and `ω`/`ω⁻¹` Scaling Bounds -/

section OmegaBounds

/-- `Conic.nesterovOmega` is strictly decreasing on `(-1, 0]`. -/
theorem strictAntiOn_nesterovOmega_Ioc : StrictAntiOn Conic.nesterovOmega (Set.Ioc (-1) 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc (-1) 0) (f' := fun t ↦ t / (1 + t))
    (fun t ht ↦ (Conic.hasDerivAt_nesterovOmega ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ioc] at ht; exact (Conic.hasDerivAt_nesterovOmega ht.1).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ioc] at ht; exact div_neg_of_neg_of_pos ht.2 (by linarith [ht.1]))

/-- Lemma B.3(b): for `0 ≤ x`, `x² / (2 (1 + x)) ≤ ω(x)`. -/
theorem nesterovOmega_ge_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (2 * (1 + x)) ≤ Conic.nesterovOmega x := by
  let g : ℝ → ℝ := fun t ↦ Conic.nesterovOmega t - t ^ 2 / (2 * (1 + t))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 2 / (2 * (1 + t) ^ 2)) t :=
    fun t (ht : 0 ≤ t) ↦ by
      have h1t : 1 + t ≠ 0 := by linarith
      have hden : HasDerivAt (fun s : ℝ ↦ 2 * (1 + s)) 2 t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).const_mul 2
      refine ((Conic.hasDerivAt_nesterovOmega (by linarith)).sub
        ((hasDerivAt_pow 2 t).fun_div hden (by linarith))).congr_deriv ?_
      field_simp [h1t]; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by have : 0 ≤ t := interior_subset ht; positivity)
  have hgx := hmono (le_refl (0 : ℝ)) hx hx
  dsimp [g] at hgx; norm_num at hgx; linarith

/-- Lemma B.3(c): for `-1 < x ≤ 0`, `x² / (2 + x) ≤ ω(x)`. -/
theorem nesterovOmega_ge_of_nonpos {x : ℝ} (hx1 : -1 < x) (hx0 : x ≤ 0) :
    x ^ 2 / (2 + x) ≤ Conic.nesterovOmega x := by
  let g : ℝ → ℝ := fun t ↦ Conic.nesterovOmega t - t ^ 2 / (2 + t)
  have hderiv : ∀ t ∈ Set.Ioc (-1 : ℝ) 0,
      HasDerivAt g (-(t ^ 2) / ((1 + t) * (2 + t) ^ 2)) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have h2t : 2 + t ≠ 0 := by linarith [ht.1]
    have hden : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 t := by
      simpa using (hasDerivAt_const t (2 : ℝ)).fun_add (hasDerivAt_id t)
    refine ((Conic.hasDerivAt_nesterovOmega ht.1).sub
      ((hasDerivAt_pow 2 t).fun_div hden h2t)).congr_deriv ?_
    field_simp [h1t, h2t]; ring
  have hanti : AntitoneOn g (Set.Ioc (-1 : ℝ) 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (-1) 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        have h1t : 0 < 1 + t := by linarith [ht.1]
        have h2t : 0 < 2 + t := by linarith [ht.1]
        rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hgx := hanti ⟨hx1, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
  dsimp [g] at hgx; norm_num at hgx; linarith

/-- Lemma B.3(d): for `0 ≤ x < 1`, `ω_*(x) ≤ x² / (2 (1 - x))`. -/
theorem nesterovOmegaStar_le_of_nonneg_of_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Conic.nesterovOmegaStar x ≤ x ^ 2 / (2 * (1 - x)) := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / (2 * (1 - t)) - Conic.nesterovOmegaStar t
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (t ^ 2 / (2 * (1 - t) ^ 2)) t :=
    fun t ht ↦ by
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      have hden : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s)) (-2) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).const_mul 2
      refine (((hasDerivAt_pow 2 t).fun_div hden (by linarith [ht.2])).sub
        (Conic.hasDerivAt_nesterovOmegaStar ht.2)).congr_deriv ?_
      field_simp [h1t]; ring
  have hmono : MonotoneOn g (Set.Ico (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Ico] at ht; have : 0 < 1 - t := sub_pos.mpr ht.2; positivity)
  have hgx := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  dsimp [g] at hgx; norm_num at hgx; linarith

/-- Lemma B.3(e), lower bound: for `0 ≤ x`, `√(2x) + 2x / 3 ≤ ω⁻¹(x)`. -/
theorem nesterovOmegaInv_ge_sqrt_add {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (2 * x) + 2 * x / 3 ≤ nesterovOmegaInv x := by
  set s : ℝ := Real.sqrt (2 * x)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 / 2 = x := by rw [Real.sq_sqrt (by positivity)]; ring
  let g : ℝ → ℝ := fun u ↦ Conic.nesterovOmega (u + u ^ 2 / 3) - u ^ 2 / 2
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (-(u ^ 3) / (3 * (3 + 3 * u + u ^ 2))) u := fun u (hu : 0 ≤ u) ↦ by
    have hden : 1 + (u + u ^ 2 / 3) ≠ 0 := by positivity
    have hinner : HasDerivAt (fun r : ℝ ↦ r + r ^ 2 / 3) (1 + 2 * u / 3) u :=
      (hasDerivAt_id u).fun_add (by simpa using (hasDerivAt_pow 2 u).div_const 3)
    have hω := (Conic.hasDerivAt_nesterovOmega (by nlinarith : -1 < u + u ^ 2 / 3)).comp u hinner
    refine (hω.fun_sub (by simpa using (hasDerivAt_pow 2 u).div_const 2)).congr_deriv ?_
    field_simp [hden]; ring
  have hanti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu ↦ by
        have hu0 : 0 ≤ u := interior_subset hu
        rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hgs := hanti (le_refl (0 : ℝ)) hs hs
  have hω_le : Conic.nesterovOmega (s + 2 * x / 3) ≤ x := by
    rw [show s + 2 * x / 3 = s + s ^ 2 / 3 by rw [← hs2]; ring]
    dsimp [g] at hgs; norm_num at hgs; linarith
  have hmono := nesterovOmegaInv_mono (Conic.nesterovOmega_nonneg (by linarith)) hω_le
  rwa [nesterovOmegaInv_nesterovOmega (by positivity)] at hmono

/-- Lemma B.3(e), upper bound: for `0 ≤ x`, `ω⁻¹(x) ≤ √(2x) + x`. -/
theorem nesterovOmegaInv_le_sqrt_add {x : ℝ} (hx : 0 ≤ x) :
    nesterovOmegaInv x ≤ Real.sqrt (2 * x) + x := by
  set s : ℝ := Real.sqrt (2 * x)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 / 2 = x := by rw [Real.sq_sqrt (by positivity)]; ring
  let g : ℝ → ℝ := fun u ↦ Conic.nesterovOmega (u + u ^ 2 / 2) - u ^ 2 / 2
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt g ((u ^ 2 / 2) / (1 + (u + u ^ 2 / 2))) u := fun u (hu : 0 ≤ u) ↦ by
    have hden : 1 + (u + u ^ 2 / 2) ≠ 0 := by positivity
    have hinner : HasDerivAt (fun r : ℝ ↦ r + r ^ 2 / 2) (1 + u) u :=
      (hasDerivAt_id u).fun_add (by simpa using (hasDerivAt_pow 2 u).div_const 2)
    have hω := (Conic.hasDerivAt_nesterovOmega (by nlinarith : -1 < u + u ^ 2 / 2)).comp u hinner
    refine (hω.fun_sub (by simpa using (hasDerivAt_pow 2 u).div_const 2)).congr_deriv ?_
    field_simp [hden]; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu ↦ by have hu0 : 0 ≤ u := interior_subset hu; positivity)
  have hgs := hmono (le_refl (0 : ℝ)) hs hs
  have hx_le : x ≤ Conic.nesterovOmega (s + x) := by
    rw [show s + x = s + s ^ 2 / 2 by rw [hs2]]
    dsimp [g] at hgs; norm_num at hgs; linarith
  have hmono_inv := nesterovOmegaInv_mono hx hx_le
  rwa [nesterovOmegaInv_nesterovOmega (by positivity)] at hmono_inv

/-- Quadratic scaling lower bound for `ω`: for `c ∈ [0, 1]` and `u ≥ 0`,
`c² ω(u) ≤ ω(c u)`. -/
theorem nesterovOmega_smul_ge {c u : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) :
    c ^ 2 * Conic.nesterovOmega u ≤ Conic.nesterovOmega (c * u) := by
  let g : ℝ → ℝ := fun t ↦ Conic.nesterovOmega (c * t) - c ^ 2 * Conic.nesterovOmega t
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (c ^ 2 * t ^ 2 * (1 - c) / ((1 + c * t) * (1 + t))) t :=
    fun t (ht : 0 ≤ t) ↦ by
      have hct : 0 ≤ c * t := mul_nonneg hc.1 ht
      have h1ct : 1 + c * t ≠ 0 := by linarith
      have h1t : 1 + t ≠ 0 := by linarith
      have hc1 : HasDerivAt (fun s : ℝ ↦ Conic.nesterovOmega (c * s))
          (c * t / (1 + c * t) * c) t :=
        (Conic.hasDerivAt_nesterovOmega (by linarith)).comp t
          (by simpa using (hasDerivAt_id t).const_mul c)
      refine (hc1.fun_sub ((Conic.hasDerivAt_nesterovOmega (by linarith)).const_mul
        (c ^ 2))).congr_deriv ?_
      field_simp [h1ct, h1t]; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
        have hct : 0 ≤ c * t := mul_nonneg hc.1 ht0
        positivity)
  have hgu := hmono (le_refl (0 : ℝ)) hu hu
  dsimp [g] at hgu; norm_num at hgu; linarith

/-- Square-root scaling upper bound for `ω⁻¹`: for `r ∈ [0, 1]` and `x ≥ 0`,
`ω⁻¹(r x) ≤ √r ω⁻¹(x)`. -/
theorem nesterovOmegaInv_smul_le {r x : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x) :
    nesterovOmegaInv (r * x) ≤ Real.sqrt r * nesterovOmegaInv x := by
  set c : ℝ := Real.sqrt r
  have hc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg r, Real.sqrt_le_one.mpr hr.2⟩
  set u : ℝ := nesterovOmegaInv x
  have hu : 0 ≤ u := nesterovOmegaInv_nonneg x
  have hω := nesterovOmega_smul_ge hc hu
  rw [Real.sq_sqrt hr.1, nesterovOmega_nesterovOmegaInv hx] at hω
  have hmono := nesterovOmegaInv_mono (mul_nonneg hr.1 hx) hω
  rwa [nesterovOmegaInv_nesterovOmega (mul_nonneg hc.1 hu)] at hmono

/-- Relative `scaledGap` bound in terms of the square-root ratio of objective gaps. -/
theorem scaledGap_le_sqrt_ratio_mul {ι : Type*} {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    {x_star x x0 : EuclideanSpace ℝ ι} (hmin : IsMinOn f Set.univ x_star) (hle : f x ≤ f x0) :
    scaledGap f M x_star x ≤
      Real.sqrt ((f x - f x_star) / (f x0 - f x_star)) * scaledGap f M x_star x0 := by
  have hx_ge : f x_star ≤ f x := hmin (mem_univ x)
  have hx0_ge : f x_star ≤ f x0 := hmin (mem_univ x0)
  rcases eq_or_lt_of_le hx0_ge with hx0_eq | hx0_lt
  · have hxeq : f x = f x_star := le_antisymm (hle.trans hx0_eq.symm.le) hx_ge
    rw [scaledGap_def, suboptimalityGap_def, hxeq, sub_self, mul_zero, zero_div,
      nesterovOmegaInv_zero, mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (scaledGap_nonneg f M x_star x0)
  · set r : ℝ := (f x - f x_star) / (f x0 - f x_star)
    have hden : 0 < f x0 - f x_star := sub_pos.mpr hx0_lt
    have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx_ge) hden.le, (div_le_one hden).mpr (sub_le_sub_right hle _)⟩
    have hgap_eq : M ^ 2 * suboptimalityGap f x_star x / 4 =
        r * (M ^ 2 * suboptimalityGap f x_star x0 / 4) := by
      simp only [suboptimalityGap_def, r]; field_simp [hden.ne']
    rw [scaledGap_def, scaledGap_def, hgap_eq]
    have hsc := nesterovOmegaInv_smul_le (x := M ^ 2 * suboptimalityGap f x_star x0 / 4) hr
      (by rw [suboptimalityGap_def]
          exact mul_nonneg (mul_nonneg (sq_nonneg M) hden.le) (by norm_num))
    linarith

end OmegaBounds

/-! ### 3. Lemma B.4 -/

section LemmaConcordance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lemma B.4, lower bound: `f(x) + ⟪∇f(x), y - x⟫ + (4 / M²) ω(M/2 ‖y - x‖_x) ≤ f(y)`. -/
theorem IsStrictlyConvexStronglySelfConcordant.le_add_nesterovOmega
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ ι) :
    f x + ⟪gradient f x, y - x⟫_ℝ +
        (4 / M ^ 2) * Conic.nesterovOmega (M / 2 * Optimization.hessianLocalNorm f x (y - x)) ≤
      f y := by
  set v : EuclideanSpace ℝ ι := y - x
  set r : ℝ := Optimization.hessianLocalNorm f x v
  set c : ℝ := M / 2 * r
  rcases eq_or_lt_of_le (Optimization.hessianLocalNorm_nonneg f x v) with hr0 | hr_pos
  · have hc0 : c = 0 := by simp [c, r, ← hr0]
    rw [hc0, Conic.nesterovOmega_zero, mul_zero, add_zero]
    linarith [hf.convexOn.inner_gradient_sub_le (hf.differentiable x) y]
  · have hc_pos : 0 < c := mul_pos (div_pos hf.pos two_pos) hr_pos
    let G : ℝ → ℝ := fun t ↦ (-Real.log (1 + c * t) - (1 + c) / (1 + c * t)) / c ^ 2
    have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G ((1 - t) / (1 + c * t) ^ 2) t :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hct : 0 < 1 + c * t := by nlinarith [ht.1]
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + c * s) c t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul c)
        refine (((h1.log hct.ne').neg.fun_sub
          ((h1.inv hct.ne').const_mul (1 + c))).div_const (c ^ 2)).congr_deriv ?_
        field_simp [hc_pos.ne', hct.ne']; ring
    have hG_cont : ContinuousOn (fun t : ℝ ↦ (1 - t) / (1 + c * t) ^ 2) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      have hct : 1 + c * t ≠ 0 := by nlinarith [ht.1]
      exact ((continuousAt_const.sub continuousAt_id).div
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2)
        (pow_ne_zero 2 hct)).continuousWithinAt
    have hG_int : (∫ t in (0 : ℝ)..1, (1 - t) / (1 + c * t) ^ 2) =
        Conic.nesterovOmega c / c ^ 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_cont.intervalIntegrable]
      dsimp [G]
      rw [Conic.nesterovOmega_def, mul_one, mul_zero, add_zero, Real.log_one, div_one,
        div_self (by linarith)]
      ring
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        r ^ 2 * ((1 - t) / (1 + c * t) ^ 2) ≤
          (1 - t) * (v.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • v) *ᵥ v.ofLp)) :=
      fun t ht ↦ by
        have hlow := Matrix.dotProduct_mulVec_le_of_loewner
          (hf.hessianMat_lower x (x + t • v)) v.ofLp
        rw [add_sub_cancel_left, Optimization.hessianLocalNorm_smul, abs_of_nonneg ht.1,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          ← Optimization.sq_hessianLocalNorm_of_posSemidef (hf.posSemidef_hessianMat x) v] at hlow
        have htr : 0 ≤ t * r := mul_nonneg ht.1 (Optimization.hessianLocalNorm_nonneg f x v)
        have h1mr : 0 < 1 + M * (t * r) := by nlinarith [hf.pos, htr]
        have halg : 1 + M * (t * r) ≤ (1 + c * t) ^ 2 := by
          rw [show 1 + M * (t * r) = 1 + 2 * (c * t) by dsimp [c]; ring]
          nlinarith [sq_nonneg (c * t)]
        have hdiv : 1 / (1 + c * t) ^ 2 ≤ 1 / (1 + M * (t * r)) :=
          one_div_le_one_div_of_le h1mr halg
        have hmul : (1 - t) * (r ^ 2 / (1 + c * t) ^ 2) ≤
            (1 - t) * (v.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • v) *ᵥ v.ofLp)) :=
          mul_le_mul_of_nonneg_left (by
            calc r ^ 2 / (1 + c * t) ^ 2 = (1 / (1 + c * t) ^ 2) * r ^ 2 := by ring
              _ ≤ (1 / (1 + M * (t * r))) * r ^ 2 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg r)
              _ ≤ _ := hlow) (sub_nonneg.mpr ht.2)
        linarith [show r ^ 2 * ((1 - t) / (1 + c * t) ^ 2) =
          (1 - t) * (r ^ 2 / (1 + c * t) ^ 2) by ring]
    have hG_intb :
        IntervalIntegrable (fun t : ℝ ↦ r ^ 2 * ((1 - t) / (1 + c * t) ^ 2)) volume 0 1 :=
      hG_cont.intervalIntegrable.const_mul _
    have hint := intervalIntegral.integral_mono_on zero_le_one
      hG_intb ((continuous_line_quadForm hf x v).intervalIntegrable 0 1) hpt
    rw [intervalIntegral.integral_const_mul, hG_int,
      ← hf.sub_sub_inner_gradient_eq_integral x y] at hint
    have hcoeff : r ^ 2 * (Conic.nesterovOmega c / c ^ 2) =
        (4 / M ^ 2) * Conic.nesterovOmega c := by
      have hr_ne : r ≠ 0 := hr_pos.ne'
      dsimp [c]; field_simp [hf.pos.ne', hr_ne]; ring
    linarith

/-- Lemma B.4, upper bound: when `M / 2 * ‖y - x‖_x < 1`,
`f(y) ≤ f(x) + ⟪∇f(x), y - x⟫ + (4 / M²) ω_*(M/2 ‖y - x‖_x)`. -/
theorem IsStrictlyConvexStronglySelfConcordant.le_add_nesterovOmegaStar
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x y : EuclideanSpace ℝ ι}
    (hxy : M / 2 * Optimization.hessianLocalNorm f x (y - x) < 1) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      (4 / M ^ 2) *
        Conic.nesterovOmegaStar (M / 2 * Optimization.hessianLocalNorm f x (y - x)) := by
  set v : EuclideanSpace ℝ ι := y - x
  set r : ℝ := Optimization.hessianLocalNorm f x v
  set c : ℝ := M / 2 * r
  rcases eq_or_lt_of_le (Optimization.hessianLocalNorm_nonneg f x v) with hr0 | hr_pos
  · have hv0 : v = 0 :=
      (Optimization.hessianLocalNorm_eq_zero_iff (hf.posDef_hessianMat x) v).mp hr0.symm
    have hyx : y = x := sub_eq_zero.mp hv0
    have hc0 : c = 0 := by simp [c, r, ← hr0]
    rw [hyx, hv0, hc0, inner_zero_right, add_zero, Conic.nesterovOmegaStar_zero,
      mul_zero, add_zero]
  · have hc_pos : 0 < c := mul_pos (div_pos hf.pos two_pos) hr_pos
    let G : ℝ → ℝ := fun t ↦ (-Real.log (1 - c * t) - (1 - c) / (1 - c * t)) / c ^ 2
    have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G ((1 - t) / (1 - c * t) ^ 2) t :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hct : 0 < 1 - c * t := by nlinarith [ht.1, ht.2, hxy]
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - c * s) (-c) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul c)
        refine (((h1.log hct.ne').neg.fun_sub
          ((h1.inv hct.ne').const_mul (1 - c))).div_const (c ^ 2)).congr_deriv ?_
        field_simp [hc_pos.ne', hct.ne']; ring
    have hG_cont : ContinuousOn (fun t : ℝ ↦ (1 - t) / (1 - c * t) ^ 2) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      have hct : 1 - c * t ≠ 0 := by nlinarith [ht.1, ht.2, hxy]
      exact ((continuousAt_const.sub continuousAt_id).div
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow 2)
        (pow_ne_zero 2 hct)).continuousWithinAt
    have hG_int : (∫ t in (0 : ℝ)..1, (1 - t) / (1 - c * t) ^ 2) =
        Conic.nesterovOmegaStar c / c ^ 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_cont.intervalIntegrable]
      dsimp [G]
      rw [Conic.nesterovOmegaStar_def, mul_one, mul_zero, sub_zero, Real.log_one, div_one,
        div_self (by linarith)]
      ring
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * (v.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • v) *ᵥ v.ofLp)) ≤
          r ^ 2 * ((1 - t) / (1 - c * t) ^ 2) :=
      fun t ht ↦ by
        have hup := Matrix.dotProduct_mulVec_le_of_loewner
          (hf.hessianMat_upper x (x + t • v)) v.ofLp
        rw [add_sub_cancel_left, Optimization.hessianLocalNorm_smul, abs_of_nonneg ht.1,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          ← Optimization.sq_hessianLocalNorm_of_posSemidef (hf.posSemidef_hessianMat x) v] at hup
        have hct : 0 < 1 - c * t := by nlinarith [ht.1, ht.2, hxy]
        have halg : 1 + M * (t * r) ≤ 1 / (1 - c * t) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hct),
            show 1 + M * (t * r) = 1 + 2 * (c * t) by dsimp [c]; ring]
          have hsub : 1 - (1 + 2 * (c * t)) * (1 - c * t) ^ 2 =
              (c * t) ^ 2 * (3 - 2 * (c * t)) := by ring
          have h3 : 0 < 3 - 2 * (c * t) := by nlinarith [ht.1, ht.2, hxy]
          nlinarith [sq_nonneg (c * t)]
        have hmul : (1 - t) * (v.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • v) *ᵥ v.ofLp)) ≤
            (1 - t) * (r ^ 2 / (1 - c * t) ^ 2) :=
          mul_le_mul_of_nonneg_left (by
            calc v.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • v) *ᵥ v.ofLp)
                ≤ (1 + M * (t * r)) * r ^ 2 := hup
              _ ≤ (1 / (1 - c * t) ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_right halg (sq_nonneg r)
              _ = r ^ 2 / (1 - c * t) ^ 2 := by ring) (sub_nonneg.mpr ht.2)
        linarith [show r ^ 2 * ((1 - t) / (1 - c * t) ^ 2) =
          (1 - t) * (r ^ 2 / (1 - c * t) ^ 2) by ring]
    have hG_intb :
        IntervalIntegrable (fun t : ℝ ↦ r ^ 2 * ((1 - t) / (1 - c * t) ^ 2)) volume 0 1 :=
      hG_cont.intervalIntegrable.const_mul _
    have hint := intervalIntegral.integral_mono_on zero_le_one
      ((continuous_line_quadForm hf x v).intervalIntegrable 0 1) hG_intb hpt
    rw [intervalIntegral.integral_const_mul, hG_int,
      ← hf.sub_sub_inner_gradient_eq_integral x y] at hint
    have hcoeff : r ^ 2 * (Conic.nesterovOmegaStar c / c ^ 2) =
        (4 / M ^ 2) * Conic.nesterovOmegaStar c := by
      have hr_ne : r ≠ 0 := hr_pos.ne'
      dsimp [c]; field_simp [hf.pos.ne', hr_ne]; ring
    linarith

end LemmaConcordance

/-! ### 4. Lemmas B.5, B.7,
and B.8 -/

section HessianAndGradientBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hessianLocalNorm_add_le_of_posSemidef {f : EuclideanSpace ℝ ι → ℝ}
    {z : EuclideanSpace ℝ ι} (hz : (Optimization.hessianMat f z).PosSemidef)
    (u v : EuclideanSpace ℝ ι) :
    Optimization.hessianLocalNorm f z (u + v) ≤
      Optimization.hessianLocalNorm f z u + Optimization.hessianLocalNorm f z v := by
  let S : Matrix ι ι ℝ := CFC.sqrt (Optimization.hessianMat f z)
  have hS_symm : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq
  have hSS : S * S = Optimization.hessianMat f z := CFC.sqrt_mul_sqrt_self _ hz.nonneg
  have hquad : ∀ a b : EuclideanSpace ℝ ι,
      a.ofLp ⬝ᵥ (Optimization.hessianMat f z *ᵥ b.ofLp) =
        ⟪WithLp.toLp 2 (S *ᵥ a.ofLp), WithLp.toLp 2 (S *ᵥ b.ofLp)⟫_ℝ := fun a b ↦ by
    rw [← hSS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hS_symm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
      WithLp.ofLp_toLp, dotProduct_comm]
  have hcs : u.ofLp ⬝ᵥ (Optimization.hessianMat f z *ᵥ v.ofLp) ≤
      Optimization.hessianLocalNorm f z u * Optimization.hessianLocalNorm f z v := by
    rw [hquad u v, Optimization.hessianLocalNorm_def, Optimization.hessianLocalNorm_def,
      hquad u u, hquad v v, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact real_inner_le_norm _ _
  have hsymm : (Optimization.hessianMat f z).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hz.isHermitian
  have hvu : v.ofLp ⬝ᵥ (Optimization.hessianMat f z *ᵥ u.ofLp) =
      u.ofLp ⬝ᵥ (Optimization.hessianMat f z *ᵥ v.ofLp) := by
    rw [Matrix.dotProduct_mulVec]
    conv_lhs => rw [← hsymm.eq, Matrix.vecMul_transpose]
    rw [dotProduct_comm]
  have hsq : Optimization.hessianLocalNorm f z (u + v) ^ 2 ≤
      (Optimization.hessianLocalNorm f z u + Optimization.hessianLocalNorm f z v) ^ 2 := by
    rw [Optimization.sq_hessianLocalNorm_of_posSemidef hz (u + v)]
    simp only [WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, hvu,
      ← Optimization.sq_hessianLocalNorm_of_posSemidef hz]
    linarith
  exact (sq_le_sq₀ (Optimization.hessianLocalNorm_nonneg f z (u + v))
    (add_nonneg (Optimization.hessianLocalNorm_nonneg f z u)
      (Optimization.hessianLocalNorm_nonneg f z v))).mp hsq

omit [Fintype ι] [DecidableEq ι] in
private lemma loewner_sandwich_of_le {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) {r d : ℝ}
    (hr : 0 ≤ r) (hrd : r ≤ d) (hlo : (1 / (1 + r)) • A ≤ B) (hhi : B ≤ (1 + r) • A) :
    (1 / (1 + d)) • A ≤ B ∧ B ≤ (1 + d) • A := by
  refine ⟨?_, ?_⟩
  · have hsc : 1 / (1 + d) ≤ 1 / (1 + r) := one_div_le_one_div_of_le (by linarith) (by linarith)
    refine le_trans ?_ hlo
    rw [Matrix.le_iff, ← sub_smul]
    exact hA.smul (sub_nonneg.mpr hsc)
  · refine hhi.trans ?_
    rw [Matrix.le_iff, ← sub_smul]
    exact hA.smul (by linarith)

private lemma hessianMat_loewner_of_norm_le {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) {p q z : EuclideanSpace ℝ ι} {d : ℝ}
    (hd : M * Optimization.hessianLocalNorm f z (p - q) ≤ d) :
    (1 / (1 + d)) • Optimization.hessianMat f q ≤ Optimization.hessianMat f p ∧
      Optimization.hessianMat f p ≤ (1 + d) • Optimization.hessianMat f q := by
  have hd_nn : 0 ≤ d :=
    (mul_nonneg hf.pos.le (Optimization.hessianLocalNorm_nonneg f z (p - q))).trans hd
  have h1d : 0 < 1 + d := by linarith
  have hstep : ∀ A : Matrix ι ι ℝ, A.PosSemidef →
      A + (M * Optimization.hessianLocalNorm f z (p - q)) • A ≤ (1 + d) • A := fun A hA ↦ by
    rw [Matrix.le_iff, add_smul, one_smul]
    rw [show A + d • A - (A + (M * Optimization.hessianLocalNorm f z (p - q)) • A) =
        (d - M * Optimization.hessianLocalNorm f z (p - q)) • A by ext i j; simp; ring]
    exact hA.smul (sub_nonneg.mpr hd)
  refine ⟨?_, ?_⟩
  · have hlow := hf.hessianMat_sub_le q p z
    rw [Optimization.hessianLocalNorm_sub_comm] at hlow
    have h1 := add_le_add_right hlow (Optimization.hessianMat f p)
    rw [add_sub_cancel] at h1
    have h2 := h1.trans (hstep _ (hf.posSemidef_hessianMat p))
    have hs := smul_le_smul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (1 + d))
    rwa [smul_smul, one_div_mul_cancel h1d.ne', one_smul] at hs
  · have h1 := add_le_add_right (hf.hessianMat_sub_le p q z) (Optimization.hessianMat f q)
    rw [add_sub_cancel] at h1
    exact h1.trans (hstep _ (hf.posSemidef_hessianMat q))

/-- Displacement bound at the minimizer: `M ‖x - x_*‖_{x_*} ≤ D(x)`. -/
theorem IsStrictlyConvexStronglySelfConcordant.M_mul_hessianLocalNorm_sub_le_scaledGap
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (x : EuclideanSpace ℝ ι) :
    M * Optimization.hessianLocalNorm f x_star (x - x_star) ≤ scaledGap f M x_star x := by
  have hle := hf.le_add_nesterovOmega x_star x
  rw [gradient_eq_zero_of_isMinOn hx_star, inner_zero_left, add_zero] at hle
  have hω : Conic.nesterovOmega (M / 2 * Optimization.hessianLocalNorm f x_star (x - x_star)) ≤
      M ^ 2 * suboptimalityGap f x_star x / 4 := by
    have hM2 : 0 < M ^ 2 / 4 := div_pos (sq_pos_of_pos hf.pos) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
        (4 / M ^ 2) *
            Conic.nesterovOmega (M / 2 * Optimization.hessianLocalNorm f x_star (x - x_star)) ≤
          f x - f x_star) hM2.le
    rw [← mul_assoc, show (M ^ 2 / 4) * (4 / M ^ 2) = 1 by field_simp [hf.pos.ne'], one_mul,
      ← suboptimalityGap_def] at hmul
    linarith
  have harg : 0 ≤ M / 2 * Optimization.hessianLocalNorm f x_star (x - x_star) :=
    mul_nonneg (div_nonneg hf.pos.le two_pos.le)
      (Optimization.hessianLocalNorm_nonneg f x_star (x - x_star))
  have hinv := nesterovOmegaInv_mono (Conic.nesterovOmega_nonneg (by linarith)) hω
  rw [nesterovOmegaInv_nesterovOmega harg] at hinv
  rw [scaledGap_def]; linarith

/-- Lemma B.5(a): `(1 / (1 + D(x))) ∇²f(x_*) ≤ ∇²f(x) ≤ (1 + D(x)) ∇²f(x_*)`. -/
theorem IsStrictlyConvexStronglySelfConcordant.hessianMat_le_scaledGap
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (x : EuclideanSpace ℝ ι) :
    (1 / (1 + scaledGap f M x_star x)) • Optimization.hessianMat f x_star ≤
        Optimization.hessianMat f x ∧
      Optimization.hessianMat f x ≤
        (1 + scaledGap f M x_star x) • Optimization.hessianMat f x_star :=
  loewner_sandwich_of_le (hf.posSemidef_hessianMat x_star)
    (mul_nonneg hf.pos.le (Optimization.hessianLocalNorm_nonneg f x_star (x - x_star)))
    (hf.M_mul_hessianLocalNorm_sub_le_scaledGap hx_star x)
    (hf.hessianMat_lower x_star x) (hf.hessianMat_upper x_star x)

/-- Lemma B.5(b), pointwise form. -/
theorem IsStrictlyConvexStronglySelfConcordant.pointwiseG_le_scaledGap
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (x : EuclideanSpace ℝ ι) {τ₂ : ℝ} (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1) :
    (1 / (1 + scaledGap f M x_star x)) • Optimization.hessianMat f x_star ≤
        pointwiseG f x_star x τ₂ ∧
      pointwiseG f x_star x τ₂ ≤
        (1 + scaledGap f M x_star x) • Optimization.hessianMat f x_star := by
  have hsub : (x + τ₂ • (x_star - x)) - x_star = (1 - τ₂) • (x - x_star) := by module
  have hdist : M * Optimization.hessianLocalNorm f x_star ((x + τ₂ • (x_star - x)) - x_star) ≤
      scaledGap f M x_star x := by
    rw [hsub, Optimization.hessianLocalNorm_smul, abs_of_nonneg (sub_nonneg.mpr hτ₂.2)]
    have hD := hf.M_mul_hessianLocalNorm_sub_le_scaledGap hx_star x
    have hnn := mul_nonneg hf.pos.le (Optimization.hessianLocalNorm_nonneg f x_star (x - x_star))
    nlinarith [hτ₂.1]
  rw [pointwiseG_def]
  exact loewner_sandwich_of_le (hf.posSemidef_hessianMat x_star)
    (mul_nonneg hf.pos.le (Optimization.hessianLocalNorm_nonneg f x_star _)) hdist
    (hf.hessianMat_lower x_star _) (hf.hessianMat_upper x_star _)

/-- Lemma B.5(b), averaged form. -/
theorem IsStrictlyConvexStronglySelfConcordant.averageHessianMat_min_le_scaledGap
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (x : EuclideanSpace ℝ ι) :
    (1 / (1 + scaledGap f M x_star x)) • Optimization.hessianMat f x_star ≤
        Optimization.averageHessianMat f x_star x ∧
      Optimization.averageHessianMat f x_star x ≤
        (1 + scaledGap f M x_star x) • Optimization.hessianMat f x_star :=
  loewner_sandwich_of_le (hf.posSemidef_hessianMat x_star)
    (div_nonneg (mul_nonneg hf.pos.le (Optimization.hessianLocalNorm_nonneg f x_star _))
      two_pos.le)
    (by have := hf.M_mul_hessianLocalNorm_sub_le_scaledGap hx_star x
        have := mul_nonneg hf.pos.le (Optimization.hessianLocalNorm_nonneg f x_star (x - x_star))
        linarith)
    (hf.averageHessianMat_lower_left x_star x) (hf.averageHessianMat_upper_left x_star x)

/-- Lemma B.5(c), pointwise form. -/
theorem IsStrictlyConvexStronglySelfConcordant.hessianMat_segment_le_pointwiseG
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (x : EuclideanSpace ℝ ι) {τ τ₂ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1) :
    (1 / (1 + scaledGap f M x_star x)) • pointwiseG f x_star x τ₂ ≤
        Optimization.hessianMat f (x + τ • (x_star - x)) ∧
      Optimization.hessianMat f (x + τ • (x_star - x)) ≤
        (1 + scaledGap f M x_star x) • pointwiseG f x_star x τ₂ := by
  have hpq : (x + τ • (x_star - x)) - (x + τ₂ • (x_star - x)) = (τ - τ₂) • (x_star - x) := by
    module
  have habs : |τ - τ₂| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hτ.2, hτ₂.1], by linarith [hτ.1, hτ₂.2]⟩
  have hdist : M * Optimization.hessianLocalNorm f x_star
      ((x + τ • (x_star - x)) - (x + τ₂ • (x_star - x))) ≤ scaledGap f M x_star x := by
    rw [hpq, Optimization.hessianLocalNorm_smul, Optimization.hessianLocalNorm_sub_comm]
    have hD := hf.M_mul_hessianLocalNorm_sub_le_scaledGap hx_star x
    have hnn := mul_nonneg hf.pos.le (Optimization.hessianLocalNorm_nonneg f x_star (x - x_star))
    nlinarith [abs_nonneg (τ - τ₂)]
  rw [pointwiseG_def]
  exact hessianMat_loewner_of_norm_le hf hdist

/-- Lemma B.5(c), averaged form. -/
theorem IsStrictlyConvexStronglySelfConcordant.hessianMat_segment_le_averageHessianMat
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (x : EuclideanSpace ℝ ι) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (1 / (1 + scaledGap f M x_star x)) • Optimization.averageHessianMat f x_star x ≤
        Optimization.hessianMat f (x + τ • (x_star - x)) ∧
      Optimization.hessianMat f (x + τ • (x_star - x)) ≤
        (1 + scaledGap f M x_star x) • Optimization.averageHessianMat f x_star x := by
  have hG_eq : (fun τ₂ : ℝ ↦ pointwiseG f x_star x τ₂) =
      fun τ₂ ↦ Optimization.hessianMat f (x + τ₂ • (x_star - x)) :=
    funext (pointwiseG_def f x_star x)
  have hG_cont : ContinuousOn (fun τ₂ : ℝ ↦ pointwiseG f x_star x τ₂) (uIcc 0 1) := by
    rw [hG_eq]
    exact (hf.continuous_hessianMat.comp
      (by fun_prop : Continuous fun τ₂ : ℝ ↦ x + τ₂ • (x_star - x))).continuousOn
  have hG_int : (∫ τ₂ in (0 : ℝ)..1, pointwiseG f x_star x τ₂) =
      Optimization.averageHessianMat f x_star x := by
    rw [hG_eq, Optimization.averageHessianMat_comm, Optimization.averageHessianMat_def]
  refine ⟨?_, ?_⟩
  · have hA_cont : ContinuousOn
        (fun τ₂ : ℝ ↦ (1 / (1 + scaledGap f M x_star x)) • pointwiseG f x_star x τ₂)
        (uIcc 0 1) := (continuousOn_const (c := 1 / (1 + scaledGap f M x_star x))).smul hG_cont
    have hint := Matrix.intervalIntegral_mono_loewner hA_cont continuousOn_const
      fun τ₂ hτ₂ ↦ (hf.hessianMat_segment_le_pointwiseG hx_star x hτ hτ₂).1
    rwa [intervalIntegral.integral_smul, hG_int, intervalIntegral.integral_const, sub_zero,
      one_smul] at hint
  · have hB_cont : ContinuousOn
        (fun τ₂ : ℝ ↦ (1 + scaledGap f M x_star x) • pointwiseG f x_star x τ₂) (uIcc 0 1) :=
      (continuousOn_const (c := 1 + scaledGap f M x_star x)).smul hG_cont
    have hint := Matrix.intervalIntegral_mono_loewner continuousOn_const hB_cont
      fun τ₂ hτ₂ ↦ (hf.hessianMat_segment_le_pointwiseG hx_star x hτ hτ₂).2
    rwa [intervalIntegral.integral_smul, hG_int, intervalIntegral.integral_const, sub_zero,
      one_smul] at hint

omit [Fintype ι] [DecidableEq ι] in
private lemma scaledGap_le_of_le {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    {x_star z x : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star) (hle : f z ≤ f x) :
    scaledGap f M x_star z ≤ scaledGap f M x_star x := by
  rw [scaledGap_def, scaledGap_def]
  refine mul_le_mul_of_nonneg_left (nesterovOmegaInv_mono ?_ ?_) two_pos.le
  · rw [suboptimalityGap_def]
    exact mul_nonneg (mul_nonneg (sq_nonneg M) (sub_nonneg.mpr (hx_star (mem_univ z))))
      (by norm_num)
  · simp only [suboptimalityGap_def]
    have hM4 : 0 ≤ M ^ 2 / 4 := div_nonneg (sq_nonneg M) (by norm_num)
    nlinarith

/-- Lemma B.5(d), pointwise form. -/
theorem IsStrictlyConvexStronglySelfConcordant.pointwiseJ_le_scaledGap
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    {x x_next : EuclideanSpace ℝ ι} (hle : f x_next ≤ f x) {τ₁ : ℝ}
    (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) :
    (1 / (1 + scaledGap f M x_star x)) • Optimization.hessianMat f x_star ≤
        pointwiseJ f x x_next τ₁ ∧
      pointwiseJ f x x_next τ₁ ≤
        (1 + scaledGap f M x_star x) • Optimization.hessianMat f x_star := by
  have hsub : (x + τ₁ • (x_next - x)) - x_star =
      (1 - τ₁) • (x - x_star) + τ₁ • (x_next - x_star) := by module
  have htri := hessianLocalNorm_add_le_of_posSemidef (hf.posSemidef_hessianMat x_star)
    ((1 - τ₁) • (x - x_star)) (τ₁ • (x_next - x_star))
  rw [← hsub, Optimization.hessianLocalNorm_smul, Optimization.hessianLocalNorm_smul,
    abs_of_nonneg (sub_nonneg.mpr hτ₁.2), abs_of_nonneg hτ₁.1] at htri
  have hdist : M * Optimization.hessianLocalNorm f x_star ((x + τ₁ • (x_next - x)) - x_star) ≤
      scaledGap f M x_star x := by
    have h1 := hf.M_mul_hessianLocalNorm_sub_le_scaledGap hx_star x
    have h2 := (hf.M_mul_hessianLocalNorm_sub_le_scaledGap hx_star x_next).trans
      (scaledGap_le_of_le hx_star hle)
    have hmul : M * Optimization.hessianLocalNorm f x_star ((x + τ₁ • (x_next - x)) - x_star) ≤
        (1 - τ₁) * (M * Optimization.hessianLocalNorm f x_star (x - x_star)) +
          τ₁ * (M * Optimization.hessianLocalNorm f x_star (x_next - x_star)) := by
      nlinarith [hf.pos, htri]
    nlinarith [hτ₁.1, sub_nonneg.mpr hτ₁.2]
  rw [pointwiseJ_def]
  exact loewner_sandwich_of_le (hf.posSemidef_hessianMat x_star)
    (mul_nonneg hf.pos.le (Optimization.hessianLocalNorm_nonneg f x_star _)) hdist
    (hf.hessianMat_lower x_star _) (hf.hessianMat_upper x_star _)

/-- Lemma B.5(d), averaged form. -/
theorem IsStrictlyConvexStronglySelfConcordant.averageHessianMat_step_le_scaledGap
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    {x x_next : EuclideanSpace ℝ ι} (hle : f x_next ≤ f x) :
    (1 / (1 + scaledGap f M x_star x)) • Optimization.hessianMat f x_star ≤
        Optimization.averageHessianMat f x x_next ∧
      Optimization.averageHessianMat f x x_next ≤
        (1 + scaledGap f M x_star x) • Optimization.hessianMat f x_star := by
  have hJ_eq : (fun τ₁ : ℝ ↦ pointwiseJ f x x_next τ₁) =
      fun τ₁ ↦ Optimization.hessianMat f (x + τ₁ • (x_next - x)) :=
    funext (pointwiseJ_def f x x_next)
  have hJ_cont : ContinuousOn (fun τ₁ : ℝ ↦ pointwiseJ f x x_next τ₁) (uIcc 0 1) := by
    rw [hJ_eq]
    exact (hf.continuous_hessianMat.comp
      (by fun_prop : Continuous fun τ₁ : ℝ ↦ x + τ₁ • (x_next - x))).continuousOn
  have hJ_int : (∫ τ₁ in (0 : ℝ)..1, pointwiseJ f x x_next τ₁) =
      Optimization.averageHessianMat f x x_next := by
    rw [hJ_eq, Optimization.averageHessianMat_def]
  refine ⟨?_, ?_⟩
  · have hint := Matrix.intervalIntegral_mono_loewner continuousOn_const hJ_cont
      fun τ₁ hτ₁ ↦ (hf.pointwiseJ_le_scaledGap hx_star hle hτ₁).1
    rwa [intervalIntegral.integral_const, sub_zero, one_smul, hJ_int] at hint
  · have hint := Matrix.intervalIntegral_mono_loewner hJ_cont continuousOn_const
      fun τ₁ hτ₁ ↦ (hf.pointwiseJ_le_scaledGap hx_star hle hτ₁).2
    rwa [intervalIntegral.integral_const, sub_zero, one_smul, hJ_int] at hint

/-- Two-point sublevel Hessian bound. -/
theorem IsStrictlyConvexStronglySelfConcordant.hessianMat_sublevel_le
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    {x z₁ z₂ : EuclideanSpace ℝ ι} (hz₁ : f z₁ ≤ f x) (hz₂ : f z₂ ≤ f x) :
    (1 / (1 + 2 * scaledGap f M x_star x)) • Optimization.hessianMat f z₂ ≤
        Optimization.hessianMat f z₁ ∧
      Optimization.hessianMat f z₁ ≤
        (1 + 2 * scaledGap f M x_star x) • Optimization.hessianMat f z₂ := by
  have hsub : z₁ - z₂ = (z₁ - x_star) + (-(z₂ - x_star)) := by module
  have htri := hessianLocalNorm_add_le_of_posSemidef (hf.posSemidef_hessianMat x_star)
    (z₁ - x_star) (-(z₂ - x_star))
  rw [← hsub, Optimization.hessianLocalNorm_neg] at htri
  have h1 := (hf.M_mul_hessianLocalNorm_sub_le_scaledGap hx_star z₁).trans
    (scaledGap_le_of_le hx_star hz₁)
  have h2 := (hf.M_mul_hessianLocalNorm_sub_le_scaledGap hx_star z₂).trans
    (scaledGap_le_of_le hx_star hz₂)
  exact hessianMat_loewner_of_norm_le hf (by nlinarith [hf.pos, htri])

/-- Squared Euclidean norm of `tildeGrad f x_* x` equals `∇f(x)ᵀ ∇²f(x_*)⁻¹ ∇f(x)`. -/
theorem dotProduct_tildeGrad_self {f : EuclideanSpace ℝ ι → ℝ} {x_star : EuclideanSpace ℝ ι}
    (hH : (Optimization.hessianMat f x_star).PosDef) (x : EuclideanSpace ℝ ι) :
    tildeGrad f x_star x ⬝ᵥ tildeGrad f x_star x =
      (gradient f x).ofLp ⬝ᵥ ((Optimization.hessianMat f x_star)⁻¹ *ᵥ (gradient f x).ofLp) := by
  let S : Matrix ι ι ℝ := CFC.sqrt (Optimization.hessianMat f x_star)
  have hSS : S * S = Optimization.hessianMat f x_star :=
    CFC.sqrt_mul_sqrt_self _ hH.posSemidef.nonneg
  have hS_det : IsUnit S.det := by
    have hdet : IsUnit (Optimization.hessianMat f x_star).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
    rw [← hSS, Matrix.det_mul] at hdet; exact isUnit_of_mul_isUnit_left hdet
  have hS_inv : (Optimization.hessianMat f x_star)⁻¹ = S⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc Optimization.hessianMat f x_star * (S⁻¹ * S⁻¹)
        = S * (S * S⁻¹) * S⁻¹ := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one, Matrix.mul_nonsing_inv S hS_det]
  have hsym := isSymm_inv_cfcSqrt (Optimization.hessianMat f x_star)
  rw [tildeGrad_def, weightedGrad_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hsym.eq, Matrix.mulVec_mulVec, ← hS_inv, dotProduct_comm]

private lemma averageHessianMat_min_inv_bounds {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) {x_star : EuclideanSpace ℝ ι}
    (hx_star : IsMinOn f Set.univ x_star) (x : EuclideanSpace ℝ ι) :
    let G := Optimization.averageHessianMat f x_star x
    G.PosDef ∧
      ((gradient f x).ofLp = G *ᵥ (x - x_star).ofLp ∧
        (x - x_star).ofLp = G⁻¹ *ᵥ (gradient f x).ofLp) ∧
      ((1 / (1 + scaledGap f M x_star x)) • (Optimization.hessianMat f x_star)⁻¹ ≤ G⁻¹ ∧
        G⁻¹ ≤ (1 + scaledGap f M x_star x) • (Optimization.hessianMat f x_star)⁻¹) := by
  intro G
  have hG : G.PosDef := hf.posDef_averageHessianMat x_star x
  have hHx := hf.posDef_hessianMat x_star
  have hc : 0 < 1 + scaledGap f M x_star x := by linarith [scaledGap_nonneg f M x_star x]
  have hgrad_eq : (gradient f x).ofLp = G *ᵥ (x - x_star).ofLp := by
    have h := Optimization.gradient_ofLp_eq_add_averageHessianMat_mulVec hf.contDiff_two x_star x
    rwa [gradient_eq_zero_of_isMinOn hx_star, WithLp.ofLp_zero, zero_add] at h
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hx_eq : (x - x_star).ofLp = G⁻¹ *ᵥ (gradient f x).ofLp := by
    rw [hgrad_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG_det, Matrix.one_mulVec]
  have hinv_lo :
      (1 / (1 + scaledGap f M x_star x)) • (Optimization.hessianMat f x_star)⁻¹ ≤ G⁻¹ := by
    have h := hG.inv_le_inv (hf.averageHessianMat_min_le_scaledGap hx_star x).2
    rwa [posDef_inv_smul hHx hc.ne', ← one_div] at h
  have hinv_hi : G⁻¹ ≤ (1 + scaledGap f M x_star x) • (Optimization.hessianMat f x_star)⁻¹ := by
    have h := (hHx.smul (by positivity : 0 < 1 / (1 + scaledGap f M x_star x))).inv_le_inv
      (hf.averageHessianMat_min_le_scaledGap hx_star x).1
    rwa [posDef_inv_smul hHx (by positivity), one_div, inv_inv] at h
  exact ⟨hG, ⟨hgrad_eq, hx_eq⟩, ⟨hinv_lo, hinv_hi⟩⟩

/-- Lemma B.7, product form: `f(x) - f(x_*) ≤ (1 + D(x)) ‖g̃(x)‖²`. -/
theorem
    IsStrictlyConvexStronglySelfConcordant.suboptimalityGap_le_one_add_scaledGap_mul_tildeGrad_sq
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (x : EuclideanSpace ℝ ι) :
    f x - f x_star ≤
      (1 + scaledGap f M x_star x) * (tildeGrad f x_star x ⬝ᵥ tildeGrad f x_star x) := by
  have hconv : f x - f x_star ≤ ⟪gradient f x, x - x_star⟫_ℝ := by
    have hle := hf.convexOn.inner_gradient_sub_le (hf.differentiable x) x_star
    rw [show x_star - x = -(x - x_star) by module, inner_neg_right] at hle
    linarith
  obtain ⟨_, ⟨_, hx_eq⟩, ⟨_, hinv_hi⟩⟩ := averageHessianMat_min_inv_bounds hf hx_star x
  have hinner_eq : ⟪gradient f x, x - x_star⟫_ℝ = (gradient f x).ofLp ⬝ᵥ
      ((Optimization.averageHessianMat f x_star x)⁻¹ *ᵥ (gradient f x).ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hx_eq, dotProduct_comm]
  have hquad := Matrix.dotProduct_mulVec_le_of_loewner hinv_hi (gradient f x).ofLp
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← dotProduct_tildeGrad_self (hf.posDef_hessianMat x_star) x] at hquad
  linarith

/-- Lemma B.7, ratio form: for `x ≠ x_*`, `1 / (1 + D(x)) ≤ ‖g̃(x)‖² / (f(x) - f(x_*))`. -/
theorem IsStrictlyConvexStronglySelfConcordant.div_one_add_scaledGap_le_tildeGrad_sq_div
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    {x : EuclideanSpace ℝ ι} (hne : x ≠ x_star) :
    1 / (1 + scaledGap f M x_star x) ≤
      (tildeGrad f x_star x ⬝ᵥ tildeGrad f x_star x) / (f x - f x_star) := by
  have hpos : 0 < f x - f x_star := sub_pos_of_isMinOn_of_ne hf.strictConvexOn hx_star hne
  have hc : 0 < 1 + scaledGap f M x_star x := by linarith [scaledGap_nonneg f M x_star x]
  rw [div_le_div_iff₀ hc hpos]
  linarith [hf.suboptimalityGap_le_one_add_scaledGap_mul_tildeGrad_sq hx_star x]

private lemma quadratic_suboptimality_sandwich {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) {x_star : EuclideanSpace ℝ ι}
    (hx_star : IsMinOn f Set.univ x_star) (x : EuclideanSpace ℝ ι) :
    let G := Optimization.averageHessianMat f x_star x
    let Q := (gradient f x).ofLp ⬝ᵥ (G⁻¹ *ᵥ (gradient f x).ofLp)
    (1 / (2 * (1 + scaledGap f M x_star x))) * Q ≤ f x - f x_star ∧
      f x - f x_star ≤ ((1 + scaledGap f M x_star x) / 2) * Q := by
  intro G Q
  obtain ⟨_, ⟨hgrad_eq, hx_eq⟩, _⟩ := averageHessianMat_min_inv_bounds hf hx_star x
  have hQ_eq : (x - x_star).ofLp ⬝ᵥ (G *ᵥ (x - x_star).ofLp) = Q := by
    change (x - x_star).ofLp ⬝ᵥ
        (Optimization.averageHessianMat f x_star x *ᵥ (x - x_star).ofLp) =
      (gradient f x).ofLp ⬝ᵥ
        ((Optimization.averageHessianMat f x_star x)⁻¹ *ᵥ (gradient f x).ofLp)
    rw [← hgrad_eq, hx_eq, dotProduct_comm]
  have htay := hf.sub_sub_inner_gradient_eq_integral x_star x
  rw [gradient_eq_zero_of_isMinOn hx_star, inner_zero_left, sub_zero] at htay
  have h_one_sub : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 1)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, integral_id]
    norm_num
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / (1 + scaledGap f M x_star x)) * Q ≤
          (x - x_star).ofLp ⬝ᵥ
            (Optimization.hessianMat f (x_star + t • (x - x_star)) *ᵥ (x - x_star).ofLp) ∧
        (x - x_star).ofLp ⬝ᵥ
            (Optimization.hessianMat f (x_star + t • (x - x_star)) *ᵥ (x - x_star).ofLp) ≤
          (1 + scaledGap f M x_star x) * Q := fun t ht ↦ by
    have hs := hf.hessianMat_segment_le_averageHessianMat hx_star x
      (τ := 1 - t) ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    rw [show x + (1 - t) • (x_star - x) = x_star + t • (x - x_star) by module] at hs
    have h1 := Matrix.dotProduct_mulVec_le_of_loewner hs.1 (x - x_star).ofLp
    have h2 := Matrix.dotProduct_mulVec_le_of_loewner hs.2 (x - x_star).ofLp
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hQ_eq] at h1 h2
    exact ⟨h1, h2⟩
  have hq_int :=
    (continuous_line_quadForm hf x_star (x - x_star)).intervalIntegrable (μ := volume) 0 1
  have hc_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) *
      ((1 / (1 + scaledGap f M x_star x)) * Q)) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hc_int2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) *
      ((1 + scaledGap f M x_star x) * Q)) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  refine ⟨?_, ?_⟩
  · have hint := intervalIntegral.integral_mono_on (μ := volume) zero_le_one hc_int hq_int
      fun t ht ↦ mul_le_mul_of_nonneg_left (hseg t ht).1 (sub_nonneg.mpr ht.2)
    rw [← htay, intervalIntegral.integral_mul_const, h_one_sub] at hint
    linarith [show (1 / (2 * (1 + scaledGap f M x_star x))) * Q =
      (1 / 2) * ((1 / (1 + scaledGap f M x_star x)) * Q) by
      rw [← mul_assoc, one_div_mul_one_div]]
  · have hint := intervalIntegral.integral_mono_on (μ := volume) zero_le_one hq_int hc_int2
      fun t ht ↦ mul_le_mul_of_nonneg_left (hseg t ht).2 (sub_nonneg.mpr ht.2)
    rw [← htay, intervalIntegral.integral_mul_const, h_one_sub] at hint
    linarith [show ((1 + scaledGap f M x_star x) / 2) * Q =
      (1 / 2) * ((1 + scaledGap f M x_star x) * Q) by ring]

/-- Lemma B.8, lower bound (product form): `2 (f(x) - f(x_*)) ≤ (1 + D(x))² ‖g̃(x)‖²`. -/
theorem IsStrictlyConvexStronglySelfConcordant.two_mul_suboptimalityGap_le_sq_mul_tildeGrad_sq
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (x : EuclideanSpace ℝ ι) :
    2 * (f x - f x_star) ≤
      (1 + scaledGap f M x_star x) ^ 2 * (tildeGrad f x_star x ⬝ᵥ tildeGrad f x_star x) := by
  have hc : 0 < 1 + scaledGap f M x_star x := by linarith [scaledGap_nonneg f M x_star x]
  have hup := (quadratic_suboptimality_sandwich hf hx_star x).2
  obtain ⟨_, _, ⟨_, hinv_hi⟩⟩ := averageHessianMat_min_inv_bounds hf hx_star x
  have hquad := Matrix.dotProduct_mulVec_le_of_loewner hinv_hi (gradient f x).ofLp
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← dotProduct_tildeGrad_self (hf.posDef_hessianMat x_star) x] at hquad
  nlinarith [hc.le]

/-- Lemma B.8, upper bound (product form): `‖g̃(x)‖² ≤ 2 (1 + D(x))² (f(x) - f(x_*))`. -/
theorem IsStrictlyConvexStronglySelfConcordant.tildeGrad_sq_le_two_mul_sq_mul_suboptimalityGap
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (x : EuclideanSpace ℝ ι) :
    tildeGrad f x_star x ⬝ᵥ tildeGrad f x_star x ≤
      2 * (1 + scaledGap f M x_star x) ^ 2 * (f x - f x_star) := by
  have hc : 0 < 1 + scaledGap f M x_star x := by linarith [scaledGap_nonneg f M x_star x]
  have hlo := (quadratic_suboptimality_sandwich hf hx_star x).1
  obtain ⟨_, _, ⟨hinv_lo, _⟩⟩ := averageHessianMat_min_inv_bounds hf hx_star x
  have hquad := Matrix.dotProduct_mulVec_le_of_loewner hinv_lo (gradient f x).ofLp
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← dotProduct_tildeGrad_self (hf.posDef_hessianMat x_star) x,
    div_mul_eq_mul_div, one_mul, div_le_iff₀ hc] at hquad
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hlo
  nlinarith [hc.le]

/-- Lemma B.8, ratio form: for `x ≠ x_*`,
`2 / (1 + D(x))² ≤ ‖g̃(x)‖² / (f(x) - f(x_*)) ≤ 2 (1 + D(x))²`. -/
theorem IsStrictlyConvexStronglySelfConcordant.tildeGrad_sq_div_suboptimalityGap_bounds
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    {x : EuclideanSpace ℝ ι} (hne : x ≠ x_star) :
    2 / (1 + scaledGap f M x_star x) ^ 2 ≤
        (tildeGrad f x_star x ⬝ᵥ tildeGrad f x_star x) / (f x - f x_star) ∧
      (tildeGrad f x_star x ⬝ᵥ tildeGrad f x_star x) / (f x - f x_star) ≤
        2 * (1 + scaledGap f M x_star x) ^ 2 := by
  have hpos : 0 < f x - f x_star := sub_pos_of_isMinOn_of_ne hf.strictConvexOn hx_star hne
  have hc2 : 0 < (1 + scaledGap f M x_star x) ^ 2 :=
    sq_pos_of_pos (by linarith [scaledGap_nonneg f M x_star x])
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hc2 hpos]
    linarith [hf.two_mul_suboptimalityGap_le_sq_mul_tildeGrad_sq hx_star x]
  · rw [div_le_iff₀ hpos]
    exact hf.tildeGrad_sq_le_two_mul_sq_mul_suboptimalityGap hx_star x

end HessianAndGradientBounds

end Papers.arxiv_2507_00361
