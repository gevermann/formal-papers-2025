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
public import Papers.arxiv_2507_00361.SelfConcordantLemmas
public import Papers.arxiv_2507_00361.BFGSDescent

import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Hessian

/-!
# Line-Search Step-Size Complexity for Self-Concordant BFGS

Formalization of Algorithm 1 (`\label{algo_wolfe}`, `main.tex:1159-1184`) termination
(`logBisectionSeq_terminates`) and **Proposition E.1** (`\label{proposition_stepsize}`,
`main.tex:1186-1198`; `proposition_stepsize`, `proposition_stepsize_trajectory`) via convexity
monotonicity and ray step-size bounds (`satisfiesArmijoStep_of_le`,
`satisfiesCurvatureStep_of_armijo_of_ge`, `bracket_ratio_gt`). All results hold under standard
Lean axioms.

## Source correspondence

Read against `main.tex` (`arXiv:2507.00361v2`):
* Algorithm 1 (`\label{algo_wolfe}`, `main.tex:1159-1184`): `logBisectionSeq_terminates`.
* Proposition E.1 (`\label{proposition_stepsize}`, `main.tex:1186-1198`): `proposition_stepsize`,
  `proposition_stepsize_trajectory`.

## Formalization notes

None in this module.
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2507_00361

/-! ### 1. Convexity Monotonicity and Ray Step-Size Bounds -/

section RayStepBounds

/-- Downward closure of `SatisfiesArmijoStep` on `(0, ∞)` under global convexity. -/
theorem satisfiesArmijoStep_of_le_of_pos {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hconv : ConvexOn ℝ Set.univ f) {α : ℝ}
    {x d : EuclideanSpace ℝ ι} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : SatisfiesArmijoStep f α x d b) : SatisfiesArmijoStep f α x d a := by
  rw [satisfiesArmijoStep_iff] at hb ⊢; refine ⟨ha, ?_⟩
  set θ : ℝ := a / b; have hθ0 : 0 ≤ θ := div_nonneg ha.le hb.1.le
  have hθb : θ * b = a := div_mul_cancel₀ a hb.1.ne'
  have hcv := hconv.2 (mem_univ x) (mem_univ (x + b • d))
    (sub_nonneg.mpr ((div_le_one hb.1).mpr hab)) hθ0 (by ring)
  simp only [smul_eq_mul] at hcv
  rw [show (1 - θ) • x + θ • (x + b • d) = x + a • d by
    calc (1 - θ) • x + θ • (x + b • d) = x + (θ * b) • d := by module
      _ = x + a • d := by rw [hθb]] at hcv
  have hmul := mul_le_mul_of_nonneg_left hb.2 hθ0
  rw [show θ * (f x + α * b * ⟪gradient f x, d⟫_ℝ) = θ * f x + α * a * ⟪gradient f x, d⟫_ℝ by
    rw [mul_add, ← mul_assoc, mul_left_comm θ α b, hθb, mul_assoc]] at hmul
  linarith

/-- Upward closure of Armijo failure on `(0, ∞)` under global convexity. -/
theorem not_satisfiesArmijoStep_of_le {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hconv : ConvexOn ℝ Set.univ f) {α : ℝ}
    {x d : EuclideanSpace ℝ ι} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hna : ¬ SatisfiesArmijoStep f α x d a) : ¬ SatisfiesArmijoStep f α x d b :=
  fun hb ↦ hna (satisfiesArmijoStep_of_le_of_pos hconv ha hab hb)

/-- Upward closure of `SatisfiesCurvatureStep` under convexity and differentiability. -/
theorem satisfiesCurvatureStep_of_le {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f) (hconv : ConvexOn ℝ Set.univ f)
    {β : ℝ} {x d : EuclideanSpace ℝ ι} {a b : ℝ} (hab : a ≤ b)
    (ha : SatisfiesCurvatureStep f β x d a) : SatisfiesCurvatureStep f β x d b := by
  rw [satisfiesCurvatureStep_iff] at ha ⊢
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ha
  · have h1 := convexOn_sub_le_inner_gradient hf hconv (x + a • d) (x + b • d)
    have h2 := convexOn_sub_le_inner_gradient hf hconv (x + b • d) (x + a • d)
    rw [show (x + b • d) - (x + a • d) = (b - a) • d by module, inner_smul_right] at h1
    rw [show (x + a • d) - (x + b • d) = -((b - a) • d) by module,
      inner_neg_right, inner_smul_right] at h2
    refine ha.trans ?_
    by_contra! hgt
    have hneg : (b - a) * (⟪gradient f (x + b • d), d⟫_ℝ - ⟪gradient f (x + a • d), d⟫_ℝ) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr hgt)
    linarith

/-- Downward closure of curvature failure under convexity and differentiability. -/
theorem not_satisfiesCurvatureStep_of_le {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f) (hconv : ConvexOn ℝ Set.univ f)
    {β : ℝ} {x d : EuclideanSpace ℝ ι} {a b : ℝ} (hab : a ≤ b)
    (hnb : ¬ SatisfiesCurvatureStep f β x d b) : ¬ SatisfiesCurvatureStep f β x d a :=
  fun ha ↦ hnb (satisfiesCurvatureStep_of_le hf hconv hab ha)

private lemma continuous_sum_univ {ι α M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] {s : Finset ι} {g : ι → α → M}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun a ↦ ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma dotProduct_hessianMat_min_qnDir_eq {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {x_star x : EuclideanSpace ℝ ι} (hg : gradient f x ≠ 0) :
    0 < (qnDir f B x).ofLp ⬝ᵥ (Optimization.hessianMat f x_star *ᵥ (qnDir f B x).ofLp) ∧
      (qnDir f B x).ofLp ⬝ᵥ (Optimization.hessianMat f x_star *ᵥ (qnDir f B x).ofLp) =
        (-⟪gradient f x, qnDir f B x⟫_ℝ) / rhoVal f B x_star x := by
  set d := qnDir f B x; set P := Optimization.hessianMat f x_star
  have hq := dotProduct_neg_gradient_qnDir_pos hB hg
  have hquad_pos : 0 < d.ofLp ⬝ᵥ (P *ᵥ d.ofLp) := by
    simpa only [star_trivial] using (hf.posDef_hessianMat x_star).dotProduct_mulVec_pos
      fun h0 ↦ by
        have : ⟪gradient f x, d⟫_ℝ = 0 := by rw [(WithLp.ofLp_eq_zero _).mp h0, inner_zero_right]
        linarith
  have htilde_eq : tildeDir f x_star d ⬝ᵥ tildeDir f x_star d = d.ofLp ⬝ᵥ (P *ᵥ d.ofLp) := by
    rw [tildeDir_def, weightedDir_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show (CFC.sqrt P)ᵀ = CFC.sqrt P by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)).isHermitian.eq,
      Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self P (hf.posSemidef_hessianMat x_star).nonneg,
      dotProduct_comm]
  refine ⟨hquad_pos, ?_⟩
  have hqg_ne : ⟪gradient f x, d⟫_ℝ ≠ 0 := neg_ne_zero.mp hq.ne'
  rw [rhoVal_def, htilde_eq]
  change d.ofLp ⬝ᵥ (P *ᵥ d.ofLp) =
    (-⟪gradient f x, d⟫_ℝ) / ((-⟪gradient f x, d⟫_ℝ) / (d.ofLp ⬝ᵥ (P *ᵥ d.ofLp)))
  field_simp [hqg_ne, hquad_pos.ne']

private lemma hasDerivAt_line_inner_gradient_second {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (x d : EuclideanSpace ℝ ι) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪gradient f (x + s • d), d⟫_ℝ)
      (d.ofLp ⬝ᵥ (Optimization.hessianMat f (x + τ • d) *ᵥ d.ofLp)) τ := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • d) d τ := by
    simpa using ((hasDerivAt_id τ).smul_const d).const_add x
  simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm,
    Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator] using
    (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt τ
      ((hf.contDiff_two.contDiffAt (x := x + τ • d)).hasDerivAt_gradient_comp hγ)

private lemma continuous_line_quadForm_ray {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (x d : EuclideanSpace ℝ ι) :
    Continuous fun t : ℝ ↦ d.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • d) *ᵥ d.ofLp) := by
  have hH := hf.continuous_hessianMat.comp (by fun_prop : Continuous fun t : ℝ ↦ x + t • d)
  simp only [dotProduct, Matrix.mulVec]
  exact continuous_sum_univ fun i _ ↦ continuous_const.mul (continuous_sum_univ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp hH)).mul continuous_const)

private lemma ray_taylor_upper_of_bound {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (x d : EuclideanSpace ℝ ι)
    {a b C : ℝ} (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      d.ofLp ⬝ᵥ (Optimization.hessianMat f ((x + a • d) + t • ((b - a) • d)) *ᵥ d.ofLp) ≤ C) :
    f (x + b • d) - f (x + a • d) - (b - a) * ⟪gradient f (x + a • d), d⟫_ℝ ≤
      (1 / 2) * ((b - a) ^ 2 * C) := by
  have htay := hf.sub_sub_inner_gradient_eq_integral (x + a • d) (x + b • d)
  rw [show (x + b • d) - (x + a • d) = (b - a) • d by module, inner_smul_right] at htay
  have hquad_eq : ∀ t : ℝ, ((b - a) • d).ofLp ⬝ᵥ
      (Optimization.hessianMat f ((x + a • d) + t • ((b - a) • d)) *ᵥ ((b - a) • d).ofLp) =
      (b - a) ^ 2 * (d.ofLp ⬝ᵥ
        (Optimization.hessianMat f (x + (a + t * (b - a)) • d) *ᵥ d.ofLp)) := fun t ↦ by
    rw [show (x + a • d) + t • ((b - a) • d) = x + (a + t * (b - a)) • d by module,
      WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]; ring
  have hL_cont : Continuous fun t : ℝ ↦ (1 - t) * (((b - a) • d).ofLp ⬝ᵥ
      (Optimization.hessianMat f ((x + a • d) + t • ((b - a) • d)) *ᵥ ((b - a) • d).ofLp)) := by
    simp_rw [hquad_eq]
    exact (continuous_const.sub continuous_id).mul (continuous_const.mul
      ((continuous_line_quadForm_ray hf x d).comp
        (continuous_const.add (continuous_id.mul continuous_const))))
  have hR_cont : Continuous fun t : ℝ ↦ (1 - t) * ((b - a) ^ 2 * C) :=
    (continuous_const.sub continuous_id).mul continuous_const
  have hint := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hL_cont.intervalIntegrable (μ := volume) 0 1)
    (hR_cont.intervalIntegrable (μ := volume) 0 1) fun t ht ↦ by
      rw [hquad_eq t]; have hbt := hbound t ht
      rw [show (x + a • d) + t • ((b - a) • d) = x + (a + t * (b - a)) • d by module] at hbt
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbt (sq_nonneg _))
        (sub_nonneg.mpr ht.2)
  have h_one_sub : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ ↦ t - t ^ 2 / 2) (f' := fun t : ℝ ↦ 1 - t)
      (fun t _ ↦ ((hasDerivAt_id t).fun_sub
        ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by push_cast; ring))
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
    norm_num at hftc; exact hftc
  rwa [intervalIntegral.integral_mul_const, h_one_sub, ← htay] at hint

private lemma sublevel_ray_taylor_upper {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {x_star x : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (hg : gradient f x ≠ 0) {s : ℝ} (hle : f (x + s • qnDir f B x) ≤ f x) :
    f (x + s • qnDir f B x) - f x ≤ s * (-⟪gradient f x, qnDir f B x⟫_ℝ) *
      (-1 + (1 + scaledGap f M x_star x) / (2 * rhoVal f B x_star x) * s) := by
  set d := qnDir f B x; set q := -⟪gradient f x, d⟫_ℝ
  set D := scaledGap f M x_star x; set ρ := rhoVal f B x_star x
  have hquad_eq : d.ofLp ⬝ᵥ (Optimization.hessianMat f x_star *ᵥ d.ofLp) = q / ρ :=
    (dotProduct_hessianMat_min_qnDir_eq hf hB (x_star := x_star) hg).2
  have ht := ray_taylor_upper_of_bound hf x d (a := 0) (b := s) (C := (1 + D) * (q / ρ))
    fun t ht ↦ by
      have hup := Matrix.dotProduct_mulVec_le_of_loewner
        (hf.pointwiseJ_le_scaledGap hx_star hle ht).2 d.ofLp
      rw [pointwiseJ_def, add_sub_cancel_left, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hquad_eq] at hup
      simpa only [zero_smul, add_zero, sub_zero] using hup
  simp only [zero_smul, add_zero, sub_zero] at ht
  rw [show ⟪gradient f x, d⟫_ℝ = -q by simp [q]] at ht
  linarith [show (1 / 2 : ℝ) * (s ^ 2 * ((1 + D) * (q / ρ))) = s * q * ((1 + D) / (2 * ρ) * s) by
    ring]

/-- Small steps satisfy the Armijo condition (`satisfiesArmijoStep_of_le`). -/
theorem satisfiesArmijoStep_of_le {f : EuclideanSpace ℝ ι → ℝ} {M α : ℝ} {B : Matrix ι ι ℝ}
    {x_star x : EuclideanSpace ℝ ι} {η : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (hx_star : IsMinOn f Set.univ x_star)
    (hB : B.PosDef) (hg : gradient f x ≠ 0) (hα : 0 ≤ α) (hη0 : 0 < η)
    (hη : η ≤ 2 * (1 - α) * rhoVal f B x_star x / (1 + scaledGap f M x_star x)) :
    SatisfiesArmijoStep f α x (qnDir f B x) η := by
  set d := qnDir f B x; set q := -⟪gradient f x, d⟫_ℝ
  set D := scaledGap f M x_star x; set ρ := rhoVal f B x_star x
  have hq : 0 < q := dotProduct_neg_gradient_qnDir_pos hB hg
  have hρ : 0 < ρ := rhoVal_pos (hf.posDef_hessianMat x_star) hB hg
  have hD : 0 < 1 + D := by linarith [scaledGap_nonneg f M x_star x]
  have hfx_le : f (x + η • d) ≤ f x := by
    by_contra! hgt
    let φ : ℝ → ℝ := fun s ↦ f (x + s • d)
    have htend : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0) (𝓝 (-q)) := by
      have h0 := (by simpa only [zero_smul, add_zero, q, neg_neg] using
        hasDerivAt_line_inner_gradient hf.differentiable x d 0 :
        HasDerivAt φ (-q) 0).tendsto_slope_zero
      simp only [zero_add, smul_eq_mul, inv_mul_eq_div] at h0
      exact h0.mono_left (nhdsWithin_mono 0 fun _ hs ↦ ne_of_gt (Set.mem_Ioi.mp hs))
    obtain ⟨δ, hδ_lt, hδ0, hδη⟩ := ((htend.eventually (Iio_mem_nhds (by linarith : -q < 0))).and
      (Ioo_mem_nhdsGT hη0)).exists
    have hφδ : φ δ < f x := by
      have : φ δ - φ 0 < 0 := by
        rw [← div_mul_cancel₀ (φ δ - φ 0) hδ0.ne']; exact mul_neg_of_neg_of_pos hδ_lt hδ0
      linarith [show φ 0 = f x by simp [φ]]
    obtain ⟨η_star, hmem, hη_eq⟩ := intermediate_value_Icc hδη.le
      (hf.differentiable.continuous.comp
        (by fun_prop : Continuous fun s : ℝ ↦ x + s • d)).continuousOn ⟨hφδ.le, hgt.le⟩
    have hsub := sublevel_ray_taylor_upper hf hB hx_star hg (s := η_star) hη_eq.le
    rw [show f (x + η_star • qnDir f B x) = f x from hη_eq, sub_self] at hsub
    have hfac := nonneg_of_mul_nonneg_right hsub (mul_pos (hδ0.trans_le hmem.1) hq)
    have hge : 2 * ρ / (1 + D) ≤ η_star := by
      rw [div_le_iff₀ hD]; have : 1 ≤ (1 + D) / (2 * ρ) * η_star := by linarith
      rw [div_mul_eq_mul_div, one_le_div (by positivity)] at this; linarith
    have hle2 : 2 * (1 - α) * ρ / (1 + D) ≤ 2 * ρ / (1 + D) :=
      div_le_div_of_nonneg_right (by nlinarith [hα, hρ]) hD.le
    linarith [hη.trans hle2, lt_of_le_of_ne hmem.2 fun heq ↦ hgt.ne (heq ▸ hη_eq).symm]
  have hsub := sublevel_ray_taylor_upper hf hB hx_star hg (s := η) hfx_le
  have hfac : -1 + (1 + D) / (2 * ρ) * η ≤ -α := by
    have h1 := mul_le_mul_of_nonneg_left hη (by positivity : 0 ≤ (1 + D) / (2 * ρ))
    rw [show (1 + D) / (2 * ρ) * (2 * (1 - α) * ρ / (1 + D)) = 1 - α by
      field_simp [hD.ne', hρ.ne']] at h1; linarith
  change f (x + η • d) - f x ≤ η * q * (-1 + (1 + D) / (2 * ρ) * η) at hsub
  have hharm : f (x + η • d) - f x ≤ -(η * q * α) :=
    hsub.trans ((mul_le_mul_of_nonneg_left hfac (mul_pos hη0 hq).le).trans_eq (by ring))
  rw [satisfiesArmijoStep_iff]
  exact ⟨hη0, by rw [show ⟪gradient f x, d⟫_ℝ = -q by simp [q]]; linarith⟩

/-- Large steps satisfying the Armijo condition satisfy the curvature condition. -/
theorem satisfiesCurvatureStep_of_armijo_of_ge {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {B : Matrix ι ι ℝ} {x_star x : EuclideanSpace ℝ ι} {η : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (hx_star : IsMinOn f Set.univ x_star)
    (hB : B.PosDef) (hg : gradient f x ≠ 0) (hα : 0 ≤ α)
    (harm : SatisfiesArmijoStep f α x (qnDir f B x) η)
    (hη : (1 - β) * (1 + scaledGap f M x_star x) * rhoVal f B x_star x ≤ η) :
    SatisfiesCurvatureStep f β x (qnDir f B x) η := by
  set d := qnDir f B x; set q := -⟪gradient f x, d⟫_ℝ
  set D := scaledGap f M x_star x; set ρ := rhoVal f B x_star x
  have hq : 0 < q := dotProduct_neg_gradient_qnDir_pos hB hg
  have hρ : 0 < ρ := rhoVal_pos (hf.posDef_hessianMat x_star) hB hg
  have hD : 0 < 1 + D := by linarith [scaledGap_nonneg f M x_star x]
  rw [satisfiesArmijoStep_iff] at harm
  have hfx_le : f (x + η • d) ≤ f x := by
    linarith [harm.2, mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα harm.1.le)
      (by linarith : ⟪gradient f x, d⟫_ℝ ≤ 0)]
  have hgrad := Optimization.gradient_ofLp_eq_add_averageHessianMat_mulVec hf.contDiff_two
    x (x + η • d)
  rw [add_sub_cancel_left] at hgrad
  have hinner_diff : ⟪gradient f (x + η • d), d⟫_ℝ - ⟪gradient f x, d⟫_ℝ =
      η * (d.ofLp ⬝ᵥ (Optimization.averageHessianMat f x (x + η • d) *ᵥ d.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, hgrad, dotProduct_add, WithLp.ofLp_smul,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
  have hlo := Matrix.dotProduct_mulVec_le_of_loewner
    (hf.averageHessianMat_step_le_scaledGap hx_star hfx_le).1 d.ofLp
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    (dotProduct_hessianMat_min_qnDir_eq hf hB (x_star := x_star) hg).2] at hlo
  have hmul : (1 - β) * q ≤
      η * (d.ofLp ⬝ᵥ (Optimization.averageHessianMat f x (x + η • d) *ᵥ d.ofLp)) := calc
    (1 - β) * q = ((1 - β) * (1 + D) * ρ) * (1 / (1 + D) * (q / ρ)) := by
          field_simp [hD.ne', hρ.ne']
    _ ≤ η * (1 / (1 + D) * (q / ρ)) := mul_le_mul_of_nonneg_right hη (by positivity)
    _ ≤ η * (d.ofLp ⬝ᵥ (Optimization.averageHessianMat f x (x + η • d) *ᵥ d.ofLp)) :=
          mul_le_mul_of_nonneg_left hlo harm.1.le
  rw [satisfiesCurvatureStep_iff]
  linarith [hinner_diff, hmul, show ⟪gradient f x, d⟫_ℝ = -q by simp [q]]

/-- Phase-2 bracket ratio lower bound (`bracket_ratio_gt`). -/
theorem bracket_ratio_gt {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ} {B : Matrix ι ι ℝ}
    {x_star x : EuclideanSpace ℝ ι} {a b : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (hx_star : IsMinOn f Set.univ x_star)
    (hB : B.PosDef) (hg : gradient f x ≠ 0)
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1) (ha0 : 0 < a) (hab : a < b)
    (ha_arm : SatisfiesArmijoStep f α x (qnDir f B x) a)
    (ha_ncurv : ¬ SatisfiesCurvatureStep f β x (qnDir f B x) a)
    (hb_narm : ¬ SatisfiesArmijoStep f α x (qnDir f B x) b) :
    1 + 2 * (β - α) / ((1 - β) * (1 + 2 * scaledGap f M x_star x)) < b / a := by
  set d := qnDir f B x; set q := -⟪gradient f x, d⟫_ℝ; set D := scaledGap f M x_star x
  have hq : 0 < q := dotProduct_neg_gradient_qnDir_pos hB hg
  have h12D : 0 < 1 + 2 * D := by linarith [scaledGap_nonneg f M x_star x]
  rw [satisfiesArmijoStep_iff] at ha_arm hb_narm; rw [satisfiesCurvatureStep_iff] at ha_ncurv
  push Not at hb_narm ha_ncurv
  have hqg : ⟪gradient f x, d⟫_ℝ = -q := by simp [q]
  have hfa_lt : f (x + a • d) < f x := by
    have hpos : 0 < α * a * q := mul_pos (mul_pos hα ha0) hq
    rw [hqg] at ha_arm
    linarith [ha_arm.2, show α * a * -q = -(α * a * q) by ring]
  obtain ⟨b', hb'_mem, hb'_le, hb'_lt⟩ : ∃ b' ∈ Set.Ioc a b,
      f (x + b' • d) ≤ f x ∧ f x + α * b' * ⟪gradient f x, d⟫_ℝ < f (x + b' • d) := by
    by_cases hfb : f (x + b • d) ≤ f x
    · exact ⟨b, ⟨hab, le_rfl⟩, hfb, hb_narm (ha0.trans hab)⟩
    · push Not at hfb
      obtain ⟨b', hb'_icc, hb'_eq⟩ := intermediate_value_Icc hab.le
        (hf.differentiable.continuous.comp
          (by fun_prop : Continuous fun s : ℝ ↦ x + s • d)).continuousOn ⟨hfa_lt.le, hfb.le⟩
      change f (x + b' • d) = f x at hb'_eq
      have ha_lt_b' : a < b' := lt_of_le_of_ne hb'_icc.1 fun heq ↦ by
        rw [← heq] at hb'_eq; exact hfa_lt.ne hb'_eq
      have : 0 < α * b' * q := mul_pos (mul_pos hα (ha0.trans ha_lt_b')) hq
      exact ⟨b', ⟨ha_lt_b', hb'_icc.2⟩, hb'_eq.le, by rw [hb'_eq, hqg]; linarith⟩
  have hb'_pos : 0 < b' := ha0.trans hb'_mem.1
  have hsublevel : ∀ τ ∈ Set.Icc 0 b', f (x + τ • d) ≤ f x := fun τ hτ ↦ by
    set θ : ℝ := τ / b'
    have hcv := hf.convexOn.2 (mem_univ x) (mem_univ (x + b' • d))
      (sub_nonneg.mpr ((div_le_one hb'_pos).mpr hτ.2)) (div_nonneg hτ.1 hb'_pos.le) (by ring)
    simp only [smul_eq_mul] at hcv
    rw [show (1 - θ) • x + θ • (x + b' • d) = x + τ • d by
      calc (1 - θ) • x + θ • (x + b' • d) = x + (θ * b') • d := by module
        _ = x + τ • d := by rw [div_mul_cancel₀ τ hb'_pos.ne']] at hcv
    nlinarith [div_nonneg hτ.1 hb'_pos.le]
  let φ'' : ℝ → ℝ := fun τ ↦ d.ofLp ⬝ᵥ (Optimization.hessianMat f (x + τ • d) *ᵥ d.ofLp)
  have hφ''_cont : Continuous φ'' := continuous_line_quadForm_ray hf x d
  obtain ⟨τ₁, hτ₁_mem, hτ₁_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hb'_pos.le⟩ hφ''_cont.continuousOn
  obtain ⟨τ₂, hτ₂_mem, hτ₂_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hb'_pos.le⟩ hφ''_cont.continuousOn
  set μ_loc := φ'' τ₁; set L_loc := φ'' τ₂
  have hμ_pos : 0 < μ_loc := by
    simpa only [star_trivial] using (hf.posDef_hessianMat (x + τ₁ • d)).dotProduct_mulVec_pos
      fun h0 ↦ by
        have : ⟪gradient f x, d⟫_ℝ = 0 := by rw [(WithLp.ofLp_eq_zero _).mp h0, inner_zero_right]
        linarith
  have hL_pos : 0 < L_loc := hμ_pos.trans_le (hτ₂_max hτ₁_mem)
  have hL_le : L_loc ≤ (1 + 2 * D) * μ_loc := by
    have hquad := Matrix.dotProduct_mulVec_le_of_loewner
      (hf.hessianMat_sublevel_le hx_star (hsublevel τ₂ hτ₂_mem) (hsublevel τ₁ hτ₁_mem)).2 d.ofLp
    rwa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hquad
  have ha_upper : a * μ_loc < (1 - β) * q := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hasDerivAt_line_inner_gradient_second hf x d τ) (hφ''_cont.intervalIntegrable 0 a)
    have hint_lo : a * μ_loc ≤ ∫ τ in (0 : ℝ)..a, φ'' τ := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) ha0.le
        (continuous_const.intervalIntegrable (μ := volume) 0 a)
        (hφ''_cont.intervalIntegrable (μ := volume) 0 a)
        fun τ hτ ↦ hτ₁_min ⟨hτ.1, hτ.2.trans hb'_mem.1.le⟩
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
    rw [zero_smul, add_zero, hqg] at hftc; linarith
  have hb'_lower : 2 * (β - α) * q / L_loc < b' - a := by
    have hint := ray_taylor_upper_of_bound hf x d (a := a) (b := b') (C := L_loc) fun t ht ↦ by
      rw [show (x + a • d) + t • ((b' - a) • d) = x + (a + t * (b' - a)) • d by module]
      exact hτ₂_max ⟨by nlinarith [ha0, ht.1, hb'_mem.1], by nlinarith [ht.2, hb'_mem.1]⟩
    have hba' : 0 < b' - a := sub_pos.mpr hb'_mem.1
    rw [hqg] at ha_arm hb'_lt
    have hquad_lt : (b' - a) * (β - α) * q < (1 / 2 : ℝ) * ((b' - a) ^ 2 * L_loc) := by
      nlinarith [ha_ncurv, mul_lt_mul_of_pos_left ha_ncurv hba']
    rw [div_lt_iff₀ hL_pos]; nlinarith
  have hb_lower : 2 * (β - α) * q / ((1 + 2 * D) * μ_loc) < b - a :=
    (div_le_div_of_nonneg_left (by positivity) hL_pos hL_le).trans_lt
      (hb'_lower.trans_le (sub_le_sub_right hb'_mem.2 a))
  have hquot_lt : (2 * (β - α) * q / ((1 + 2 * D) * μ_loc)) / ((1 - β) * q / μ_loc) <
      (b - a) / a := by
    rw [div_lt_div_iff₀ (by positivity) ha0]
    calc (2 * (β - α) * q / ((1 + 2 * D) * μ_loc)) * a < (b - a) * a :=
          mul_lt_mul_of_pos_right hb_lower ha0
      _ < (b - a) * ((1 - β) * q / μ_loc) :=
          mul_lt_mul_of_pos_left ((lt_div_iff₀ hμ_pos).mpr ha_upper) (sub_pos.mpr hab)
  rw [show (2 * (β - α) * q / ((1 + 2 * D) * μ_loc)) / ((1 - β) * q / μ_loc) =
      2 * (β - α) / ((1 - β) * (1 + 2 * D)) by
    field_simp [hq.ne', hμ_pos.ne', (sub_pos.mpr hβ1).ne', h12D.ne'],
    show (b - a) / a = b / a - 1 by field_simp [ha0.ne']] at hquot_lt
  linarith

end RayStepBounds

/-! ### 2. Phase Invariants and Termination of Algorithm 1 -/

section AlgorithmTermination

private lemma nat_le_two_pow_real (m : ℕ) : (m : ℝ) ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]; push_cast; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]

private lemma nat_add_one_le_two_pow_sub_one (N : ℕ) : N + 1 ≤ 2 ^ (N + 1) - 1 := by
  have h1 : N + 2 ≤ 2 ^ (N + 1) := by
    induction N with
    | zero => norm_num
    | succ m ih => rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := m + 1); omega
  omega

private lemma log_two_div_log_one_add_two_mul_lt {u : ℝ} (hu : 0 < u) :
    Real.log 2 / Real.log (1 + 2 * u) < (1 + 1 / u) / 2 := by
  let h : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + 2 * t) - 2 * Real.log 2 * t
  have hlog2 : Real.log 2 < 1 := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (by norm_num) (by linarith [Real.add_one_lt_exp one_ne_zero] :
        (2 : ℝ) < Real.exp 1)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt h (Real.log (1 + 2 * t) + (2 + 2 * t) / (1 + 2 * t) - 2 * Real.log 2) t :=
    fun t (ht : 0 ≤ t) ↦ by
      have h12t : 0 < 1 + 2 * t := by linarith
      refine (((by simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t) :
          HasDerivAt (fun s ↦ 1 + s) 1 t).mul
        ((by simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul 2) :
          HasDerivAt (fun s ↦ 1 + 2 * s) 2 t).log h12t.ne')).fun_sub
        ((hasDerivAt_id t).const_mul (2 * Real.log 2))).congr_deriv ?_
      field_simp [h12t.ne']
  have hderiv_pos : ∀ t ∈ Set.Ici (0 : ℝ),
      0 < Real.log (1 + 2 * t) + (2 + 2 * t) / (1 + 2 * t) - 2 * Real.log 2 :=
    fun t (ht : 0 ≤ t) ↦ by
      have h12t : 0 < 1 + 2 * t := by linarith
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h12t)
      rw [Real.log_inv, inv_eq_one_div] at hinv
      have hsum : (1 - 1 / (1 + 2 * t)) + (2 + 2 * t) / (1 + 2 * t) = 2 := by
        field_simp [h12t.ne']; ring
      linarith
  have hpos : 0 < h u := by
    have hstrict := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hderiv_pos t (interior_subset ht))
    simpa only [show h 0 = 0 by simp [h]] using hstrict (le_refl (0 : ℝ)) hu.le hu
  have hmul : 2 * Real.log 2 * u < (1 + u) * Real.log (1 + 2 * u) := by
    dsimp [h] at hpos; linarith
  rw [div_lt_div_iff₀ (Real.log_pos (by linarith)) two_pos]
  calc Real.log 2 * 2 = 2 * Real.log 2 := by ring
    _ < (1 + u) * Real.log (1 + 2 * u) / u := (lt_div_iff₀ hu).mpr hmul
    _ = (1 + 1 / u) * Real.log (1 + 2 * u) := by field_simp [hu.ne']; ring

private lemma forall_not_armijo_of_etaMin_eq_zero {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ} {x d : EuclideanSpace ℝ ι} {i : ℕ}
    (hmin0 : (logBisectionSeq f α β x d i).etaMin = 0)
    (hnot : ∀ j < i, ¬ SatisfiesArmijoWolfeStep f α β x d (logBisectionSeq f α β x d j).eta) :
    ∀ j < i, ¬ SatisfiesArmijoStep f α x d (logBisectionSeq f α β x d j).eta := by
  induction i with
  | zero => intro j hj; exact (Nat.not_lt_zero _ hj).elim
  | succ k ih =>
    have hna_k : ¬ SatisfiesArmijoStep f α x d (logBisectionSeq f α β x d k).eta := fun ha ↦ by
      have hc : ¬ SatisfiesCurvatureStep f β x d (logBisectionSeq f α β x d k).eta := fun hcv ↦
        hnot k (Nat.lt_succ_self k) (by rw [satisfiesArmijoWolfeStep_def]; exact ⟨ha, hcv⟩)
      have hpos := (logBisectionSeq_eta_pos f α β x d k).ne'
      cases hm : (logBisectionSeq f α β x d k).etaMax with
      | top => rw [logBisectionSeq_succ,
          logBisectionStep_of_armijo_not_curvature_top k ha hc hm] at hmin0; exact hpos hmin0
      | coe m => rw [logBisectionSeq_succ,
          logBisectionStep_of_armijo_not_curvature_coe k ha hc hm] at hmin0; exact hpos hmin0
    have hk_min0 : (logBisectionSeq f α β x d k).etaMin = 0 := by
      by_contra hne
      rw [logBisectionSeq_succ, logBisectionStep_of_not_armijo_ne_zero k hna_k hne] at hmin0
      exact hne hmin0
    have hprev := ih hk_min0 fun j hj ↦ hnot j (Nat.lt_succ_of_lt hj)
    exact fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hprev j) fun h ↦ h ▸ hna_k

private lemma forall_not_curvature_of_etaMax_eq_top {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ} {x d : EuclideanSpace ℝ ι} {i : ℕ}
    (hmax_top : (logBisectionSeq f α β x d i).etaMax = ⊤)
    (hnot : ∀ j < i, ¬ SatisfiesArmijoWolfeStep f α β x d (logBisectionSeq f α β x d j).eta) :
    ∀ j < i, SatisfiesArmijoStep f α x d (logBisectionSeq f α β x d j).eta ∧
      ¬ SatisfiesCurvatureStep f β x d (logBisectionSeq f α β x d j).eta := by
  induction i with
  | zero => intro j hj; exact (Nat.not_lt_zero _ hj).elim
  | succ k ih =>
    have ha_k : SatisfiesArmijoStep f α x d (logBisectionSeq f α β x d k).eta := by
      by_contra hna; by_cases h0 : (logBisectionSeq f α β x d k).etaMin = 0
      · rw [logBisectionSeq_succ, logBisectionStep_of_not_armijo_zero k hna h0] at hmax_top
        exact WithTop.coe_ne_top hmax_top
      · rw [logBisectionSeq_succ, logBisectionStep_of_not_armijo_ne_zero k hna h0] at hmax_top
        exact WithTop.coe_ne_top hmax_top
    have hc_k : ¬ SatisfiesCurvatureStep f β x d (logBisectionSeq f α β x d k).eta := fun hcv ↦
      hnot k (Nat.lt_succ_self k) (by rw [satisfiesArmijoWolfeStep_def]; exact ⟨ha_k, hcv⟩)
    have hk_max_top : (logBisectionSeq f α β x d k).etaMax = ⊤ := by
      cases hm : (logBisectionSeq f α β x d k).etaMax with
      | top => rfl
      | coe m =>
        rw [logBisectionSeq_succ,
          logBisectionStep_of_armijo_not_curvature_coe k ha_k hc_k hm] at hmax_top
        exact absurd hmax_top WithTop.coe_ne_top
    have hprev := ih hk_max_top fun j hj ↦ hnot j (Nat.lt_succ_of_lt hj)
    exact fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hprev j) fun h ↦ h ▸ ⟨ha_k, hc_k⟩

private lemma etaMin_pos_of_le {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ} {x d : EuclideanSpace ℝ ι} {i k : ℕ}
    (hik : i ≤ k) (hmin : 0 < (logBisectionSeq f α β x d i).etaMin) :
    0 < (logBisectionSeq f α β x d k).etaMin := by
  induction hik with
  | refl => exact hmin
  | step _ ih =>
    rename_i m _
    by_cases ha : SatisfiesArmijoStep f α x d (logBisectionSeq f α β x d m).eta
    · by_cases hc : SatisfiesCurvatureStep f β x d (logBisectionSeq f α β x d m).eta
      · rwa [logBisectionSeq_succ, logBisectionStep_of_wolfe m
          (by rw [satisfiesArmijoWolfeStep_def]; exact ⟨ha, hc⟩)]
      · cases hm : (logBisectionSeq f α β x d m).etaMax with
        | top =>
          rw [logBisectionSeq_succ, logBisectionStep_of_armijo_not_curvature_top m ha hc hm]
          exact logBisectionSeq_eta_pos f α β x d m
        | coe u =>
          rw [logBisectionSeq_succ, logBisectionStep_of_armijo_not_curvature_coe m ha hc hm]
          exact logBisectionSeq_eta_pos f α β x d m
    · rwa [logBisectionSeq_succ, logBisectionStep_of_not_armijo_ne_zero m ha ih.ne']

private lemma etaMax_ne_top_of_le {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ} {x d : EuclideanSpace ℝ ι} {i k : ℕ}
    (hik : i ≤ k) (hmax : (logBisectionSeq f α β x d i).etaMax ≠ ⊤) :
    (logBisectionSeq f α β x d k).etaMax ≠ ⊤ := by
  induction hik with
  | refl => exact hmax
  | step _ ih =>
    rename_i m _
    by_cases ha : SatisfiesArmijoStep f α x d (logBisectionSeq f α β x d m).eta
    · by_cases hc : SatisfiesCurvatureStep f β x d (logBisectionSeq f α β x d m).eta
      · rwa [logBisectionSeq_succ, logBisectionStep_of_wolfe m
          (by rw [satisfiesArmijoWolfeStep_def]; exact ⟨ha, hc⟩)]
      · obtain ⟨u, hu⟩ : ∃ u : ℝ, (logBisectionSeq f α β x d m).etaMax = (u : WithTop ℝ) := by
          cases h : (logBisectionSeq f α β x d m).etaMax with
          | top => exact (ih h).elim
          | coe u => exact ⟨u, rfl⟩
        rw [logBisectionSeq_succ, logBisectionStep_of_armijo_not_curvature_coe m ha hc hu]
        exact WithTop.coe_ne_top
    · by_cases h0 : (logBisectionSeq f α β x d m).etaMin = 0
      · rw [logBisectionSeq_succ, logBisectionStep_of_not_armijo_zero m ha h0]
        exact WithTop.coe_ne_top
      · rw [logBisectionSeq_succ, logBisectionStep_of_not_armijo_ne_zero m ha h0]
        exact WithTop.coe_ne_top

/-- Finite termination of Algorithm 1 (`logBisectionSeq`) at an Armijo–Wolfe step size. -/
theorem logBisectionSeq_terminates {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ} {B : Matrix ι ι ℝ}
    {x_star x : EuclideanSpace ℝ ι}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (hx_star : IsMinOn f Set.univ x_star)
    (hB : B.PosDef) (hg : gradient f x ≠ 0) (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1) :
    ∃ i : ℕ, SatisfiesArmijoWolfeStep f α β x (qnDir f B x)
      (logBisectionSeq f α β x (qnDir f B x) i).eta := by
  set d := qnDir f B x; set D := scaledGap f M x_star x; set ρ := rhoVal f B x_star x
  have hρ : 0 < ρ := rhoVal_pos (hf.posDef_hessianMat x_star) hB hg
  have hD : 0 < 1 + D := by linarith [scaledGap_nonneg f M x_star x]
  by_contra h_never; push Not at h_never
  by_cases h_all_min0 : ∀ i : ℕ, (logBisectionSeq f α β x d i).etaMin = 0
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt
      (div_pos (mul_pos (mul_pos two_pos (sub_pos.mpr (hαβ.trans hβ1))) hρ) hD)
    have hseq := logBisectionSeq_of_forall_not_armijo (i := N + 1) (by omega)
      (forall_not_armijo_of_etaMin_eq_zero (h_all_min0 (N + 1)) fun j _ ↦ h_never j)
    have hna := forall_not_armijo_of_etaMin_eq_zero (h_all_min0 (N + 2))
      (fun j _ ↦ h_never j) (N + 1) (by omega)
    have hpow_le : (1 / 2 : ℝ) ^ (2 ^ (N + 1) - 1) ≤ 1 / ((N : ℝ) + 1) := by
      rw [one_div, inv_pow, one_div]; refine inv_anti₀ (by positivity) ?_
      have hcast : ((N + 1 : ℕ) : ℝ) ≤ ((2 ^ (N + 1) - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (nat_add_one_le_two_pow_sub_one N)
      have hpow_ge := nat_le_two_pow_real (2 ^ (N + 1) - 1); push_cast at hcast; linarith
    have heta_le : (logBisectionSeq f α β x d (N + 1)).eta ≤ 2 * (1 - α) * ρ / (1 + D) := by
      rw [congrArg LogBisectionState.eta hseq]; exact hpow_le.trans (by simpa [one_div] using hN.le)
    exact hna (satisfiesArmijoStep_of_le hf hx_star hB hg hα.le
      (logBisectionSeq_eta_pos f α β x d (N + 1)) heta_le)
  · by_cases h_all_max_top : ∀ i : ℕ, (logBisectionSeq f α β x d i).etaMax = ⊤
    · obtain ⟨N, hN⟩ := exists_nat_gt ((1 - β) * (1 + D) * ρ)
      have hseq := logBisectionSeq_of_forall_not_curvature (i := N + 1) (by omega)
        (forall_not_curvature_of_etaMax_eq_top (h_all_max_top (N + 1)) fun j _ ↦ h_never j)
      have hnc := forall_not_curvature_of_etaMax_eq_top (h_all_max_top (N + 2))
        (fun j _ ↦ h_never j) (N + 1) (by omega)
      have hge_pow : (N : ℝ) ≤ (2 : ℝ) ^ (2 ^ (N + 1) - 1) := by
        have := nat_add_one_le_two_pow_sub_one N
        exact (Nat.cast_le.mpr (by omega) : (N : ℝ) ≤ ((2 ^ (N + 1) - 1 : ℕ) : ℝ)).trans
          (nat_le_two_pow_real (2 ^ (N + 1) - 1))
      have heta_ge : (1 - β) * (1 + D) * ρ ≤ (logBisectionSeq f α β x d (N + 1)).eta := by
        rw [congrArg LogBisectionState.eta hseq]; exact hN.le.trans hge_pow
      exact hnc.2 (satisfiesCurvatureStep_of_armijo_of_ge hf hx_star hB hg hα.le hnc.1 heta_ge)
    · push Not at h_all_min0 h_all_max_top
      obtain ⟨i₁, hi₁⟩ := h_all_min0; obtain ⟨i₂, hi₂⟩ := h_all_max_top; set k := max i₁ i₂
      have hk_min := etaMin_pos_of_le (le_max_left i₁ i₂)
        (lt_of_le_of_ne (logBisectionSeq_etaMin_nonneg f α β x d i₁) (Ne.symm hi₁))
      have hk_max_ne := etaMax_ne_top_of_le (le_max_right i₁ i₂) hi₂
      obtain ⟨m, hm⟩ : ∃ m : ℝ, (logBisectionSeq f α β x d k).etaMax = (m : WithTop ℝ) := by
        cases h : (logBisectionSeq f α β x d k).etaMax with
        | top => exact (hk_max_ne h).elim
        | coe m => exact ⟨m, rfl⟩
      set u : ℝ := (β - α) / ((1 - β) * (1 + 2 * D))
      have h12D : 0 < 1 + 2 * D := by linarith [scaledGap_nonneg f M x_star x]
      have hu : 0 < u := div_pos (sub_pos.mpr hαβ) (mul_pos (sub_pos.mpr hβ1) h12D)
      have hlog12u : 0 < Real.log (1 + 2 * u) := Real.log_pos (by linarith)
      obtain ⟨n, hn⟩ := exists_nat_gt
        (Real.log (m / (logBisectionSeq f α β x d k).etaMin) / Real.log (1 + 2 * u))
      obtain ⟨m_kn, hm_kn, hmin_kn, hlt_kn, hlog_kn, _⟩ :=
        logBisectionSeq_phase2_log_ratio n hk_min hm (fun j _ _ ↦ h_never j)
      have hsp_min := logBisectionSeq_etaMin_spec hmin_kn
      have hsp_max := logBisectionSeq_etaMax_spec hm_kn
      have hbr_raw := bracket_ratio_gt hf hx_star hB hg hα hαβ hβ1 hmin_kn hlt_kn
        hsp_min.1 hsp_min.2 hsp_max.2.1
      have hbr : 1 + 2 * u < m_kn / (logBisectionSeq f α β x d (k + n)).etaMin := by
        simpa only [u, mul_div_assoc'] using hbr_raw
      have hbr_log : Real.log (1 + 2 * u) <
          Real.log (m_kn / (logBisectionSeq f α β x d (k + n)).etaMin) :=
        Real.log_lt_log (by positivity) hbr
      rw [hlog_kn, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)] at hbr_log
      have hcontra : (2 : ℝ) ^ n < Real.log (m / (logBisectionSeq f α β x d k).etaMin) /
          Real.log (1 + 2 * u) := by rw [lt_div_iff₀ hlog12u, mul_comm]; exact hbr_log
      linarith [hn.trans_le (nat_le_two_pow_real n)]

end AlgorithmTermination

/-! ### 3. Proposition E.1: Exact Step-Size Complexity -/

section PropositionStepSize

private lemma two_pow_lt_logb {r : ℕ} {A X : ℝ} (hA : 0 < A) (hX : 0 < X)
    (h : (2 : ℝ) ^ (2 ^ r) < 2 * A * X) :
    ((2 ^ r : ℕ) : ℝ) < 1 + Real.logb 2 A + Real.logb 2 X := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (by positivity) hX.ne',
    Real.log_mul two_ne_zero hA.ne'] at hlog
  rw [Real.logb, Real.logb]
  have hlt := (lt_div_iff₀ hlog2).mpr (by linarith :
    ((2 ^ r : ℕ) : ℝ) * Real.log 2 < Real.log 2 + Real.log A + Real.log X)
  convert hlt using 1; field_simp [hlog2.ne']

private lemma phase1_armijo_pow_lt {α D ρ : ℝ} {r : ℕ}
    (hα1 : α < 1) (hα_half : α < 1 / 2) (hD_nn : 0 ≤ D) (hρ : 0 < ρ)
    (hfail : 2 * (1 - α) * ρ / (1 + D) < (1 / 2 : ℝ) ^ (2 ^ r - 1)) :
    ((2 ^ r : ℕ) : ℝ) < 1 + Real.logb 2 (2 * (1 - α) * (1 + D)) +
      max (Real.logb 2 ρ) (Real.logb 2 (1 / ρ)) := by
  set N : ℕ := 2 ^ r; have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hD1 : 0 < 1 + D := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpow_eq : (1 / 2 : ℝ) ^ (N - 1) = 2 / (2 : ℝ) ^ N := by
    have hN_eq : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    rw [one_div, inv_pow, hN_eq, div_mul_eq_div_div, div_self two_ne_zero, one_div]
  rw [hpow_eq, lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)] at hfail
  have hN_lt : (2 : ℝ) ^ (2 ^ r) < 2 * (2 * (1 - α) * (1 + D)) * (1 / ρ) := by
    have h1 : (2 : ℝ) ^ N < 2 / (2 * (1 - α) * ρ / (1 + D)) :=
      (lt_div_iff₀ (by positivity : 0 < 2 * (1 - α) * ρ / (1 + D))).mpr (by linarith)
    have hinv : 1 / (2 * (1 - α)) < 2 * (1 - α) := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    have h2 : 2 / (2 * (1 - α) * ρ / (1 + D)) = 2 * (1 / (2 * (1 - α))) * (1 + D) * (1 / ρ) := by
      field_simp [h1α.ne', hρ.ne', hD1.ne']
    nlinarith [show 0 < 2 * (1 + D) * (1 / ρ) by positivity]
  exact (two_pow_lt_logb (by positivity) (one_div_pos.mpr hρ) hN_lt).trans_le
    (by linarith [le_max_right (Real.logb 2 ρ) (Real.logb 2 (1 / ρ))])

private lemma phase1_curvature_pow_lt {α β D ρ : ℝ} {r : ℕ}
    (hαβ : α < β) (hβ1 : β < 1) (hD_nn : 0 ≤ D) (hρ : 0 < ρ)
    (hfail : (2 : ℝ) ^ (2 ^ r - 1) < (1 - β) * (1 + D) * ρ) :
    ((2 ^ r : ℕ) : ℝ) < 1 + Real.logb 2 (2 * (1 - α) * (1 + D)) +
      max (Real.logb 2 ρ) (Real.logb 2 (1 / ρ)) := by
  set N : ℕ := 2 ^ r; have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have h1α : 0 < 1 - α := sub_pos.mpr (hαβ.trans hβ1)
  have hN_eq : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  have hN_lt : (2 : ℝ) ^ (2 ^ r) < 2 * (2 * (1 - α) * (1 + D)) * ρ := by
    have h1β : 1 - β < 2 * (1 - α) := by linarith
    nlinarith [show 0 < 2 * (1 + D) * ρ by positivity]
  exact (two_pow_lt_logb (by positivity) hρ hN_lt).trans_le
    (by linarith [le_max_left (Real.logb 2 ρ) (Real.logb 2 (1 / ρ))])

private lemma logb_two_U_pos {α D ρ : ℝ} (hα_half : α < 1 / 2) (hD_nn : 0 ≤ D) (hρ : 0 < ρ) :
    1 < 1 + Real.logb 2 (2 * (1 - α) * (1 + D)) +
      max (Real.logb 2 ρ) (Real.logb 2 (1 / ρ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_arg : 0 < Real.logb 2 (2 * (1 - α) * (1 + D)) := by
    rw [Real.logb]; exact div_pos (Real.log_pos (by nlinarith)) hlog2
  have hmax : 0 ≤ max (Real.logb 2 ρ) (Real.logb 2 (1 / ρ)) := by
    rcases le_or_gt 1 ρ with h1 | h1
    · exact (div_nonneg (Real.log_nonneg h1) hlog2.le).trans (le_max_left _ _)
    · exact (div_pos (Real.log_pos ((one_lt_div hρ).mpr h1)) hlog2).le.trans (le_max_right _ _)
  linarith

private lemma nat_lt_logb_two_of_two_pow_lt {r : ℕ} {U : ℝ}
    (hU : ((2 ^ r : ℕ) : ℝ) < U) : (r : ℝ) < Real.logb 2 U := by
  have hlog := Real.log_lt_log (by positivity) (by simpa using hU : (2 : ℝ) ^ r < U)
  rw [Real.log_pow] at hlog; rw [Real.logb]
  exact (lt_div_iff₀ (Real.log_pos one_lt_two)).mpr hlog

private lemma phase2_entry_pow_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ} {B : Matrix ι ι ℝ}
    {x_star x : EuclideanSpace ℝ ι} {k : ℕ} {m : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (hx_star : IsMinOn f Set.univ x_star)
    (hB : B.PosDef) (hg : gradient f x ≠ 0)
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1) (hα_half : α < 1 / 2)
    (hk2 : 2 ≤ k) (hk_min : 0 < (logBisectionSeq f α β x (qnDir f B x) k).etaMin)
    (hm : (logBisectionSeq f α β x (qnDir f B x) k).etaMax = (m : WithTop ℝ))
    (hk_prev : (logBisectionSeq f α β x (qnDir f B x) (k - 1)).etaMin = 0 ∨
      (logBisectionSeq f α β x (qnDir f B x) (k - 1)).etaMax = ⊤)
    (hnot_k : ∀ j < k, ¬ SatisfiesArmijoWolfeStep f α β x (qnDir f B x)
      (logBisectionSeq f α β x (qnDir f B x) j).eta) :
    ((2 ^ (k - 2) : ℕ) : ℝ) < 1 + Real.logb 2 (2 * (1 - α) * (1 + scaledGap f M x_star x)) +
      max (Real.logb 2 (rhoVal f B x_star x)) (Real.logb 2 (1 / rhoVal f B x_star x)) := by
  set d := qnDir f B x; set D := scaledGap f M x_star x; set ρ := rhoVal f B x_star x
  have hD_nn : 0 ≤ D := scaledGap_nonneg f M x_star x
  have hρ : 0 < ρ := rhoVal_pos (hf.posDef_hessianMat x_star) hB hg
  set r := k - 1; have hr1 : 1 ≤ r := by omega
  rcases hk_prev with hmin0_r | hmaxtop_r
  · have hseq_r := logBisectionSeq_of_forall_not_armijo hr1
      (forall_not_armijo_of_etaMin_eq_zero hmin0_r fun j hj ↦ hnot_k j (by omega))
    have ha_r : SatisfiesArmijoStep f α x d (logBisectionSeq f α β x d r).eta := by
      by_contra hna; have h0 := hk_min
      rw [show k = r + 1 by omega, logBisectionSeq_succ,
        logBisectionStep_of_not_armijo_zero r hna hmin0_r] at h0; exact lt_irrefl 0 h0
    have hc_r : ¬ SatisfiesCurvatureStep f β x d (logBisectionSeq f α β x d r).eta :=
      fun hc ↦ hnot_k r (by omega) (by rw [satisfiesArmijoWolfeStep_def]; exact ⟨ha_r, hc⟩)
    have hk_step := (logBisectionSeq_succ f α β x d r).trans
      (logBisectionStep_of_armijo_not_curvature_coe r ha_r hc_r
        (congrArg LogBisectionState.etaMax hseq_r))
    have hm_eq : m = (1 / 2 : ℝ) ^ (2 ^ (k - 2) - 1) := by
      have hmax_r1 : (logBisectionSeq f α β x d (r + 1)).etaMax =
          WithTop.some ((1 / 2 : ℝ) ^ (2 ^ (r - 1) - 1)) := by rw [hk_step]
      rw [show r + 1 = k by omega, hm] at hmax_r1
      simpa [r, show k - 1 - 1 = k - 2 by omega] using WithTop.coe_injective hmax_r1
    have hfail : 2 * (1 - α) * ρ / (1 + D) < (1 / 2 : ℝ) ^ (2 ^ (k - 2) - 1) := by
      by_contra! hle; rw [← hm_eq] at hle
      have hsp := logBisectionSeq_etaMax_spec hm
      exact hsp.2.1 (satisfiesArmijoStep_of_le hf hx_star hB hg hα.le hsp.1 hle)
    exact phase1_armijo_pow_lt (hαβ.trans hβ1) hα_half hD_nn hρ hfail
  · have hseq_r := logBisectionSeq_of_forall_not_curvature hr1
      (forall_not_curvature_of_etaMax_eq_top hmaxtop_r fun j hj ↦ hnot_k j (by omega))
    have hna_r : ¬ SatisfiesArmijoStep f α x d (logBisectionSeq f α β x d r).eta := fun ha ↦ by
      by_cases hc : SatisfiesCurvatureStep f β x d (logBisectionSeq f α β x d r).eta
      · exact hnot_k r (by omega) (by rw [satisfiesArmijoWolfeStep_def]; exact ⟨ha, hc⟩)
      · have hm_k := hm; rw [show k = r + 1 by omega, logBisectionSeq_succ,
          logBisectionStep_of_armijo_not_curvature_top r ha hc hmaxtop_r] at hm_k
        exact WithTop.top_ne_coe hm_k
    have hmin_ne_r : (logBisectionSeq f α β x d r).etaMin ≠ 0 := by
      rw [congrArg LogBisectionState.etaMin hseq_r]; positivity
    have hk_step := (logBisectionSeq_succ f α β x d r).trans
      (logBisectionStep_of_not_armijo_ne_zero r hna_r hmin_ne_r)
    have hmin_eq : (logBisectionSeq f α β x d k).etaMin = (2 : ℝ) ^ (2 ^ (k - 2) - 1) := by
      rw [show k = r + 1 by omega, hk_step]
      simpa [r, show k - 1 - 1 = k - 2 by omega] using congrArg LogBisectionState.etaMin hseq_r
    have hfail : (2 : ℝ) ^ (2 ^ (k - 2) - 1) < (1 - β) * (1 + D) * ρ := by
      by_contra! hle; rw [← hmin_eq] at hle
      have hsp := logBisectionSeq_etaMin_spec hk_min
      exact hsp.2 (satisfiesCurvatureStep_of_armijo_of_ge hf hx_star hB hg hα.le hsp.1 hle)
    exact phase1_curvature_pow_lt hαβ hβ1 hD_nn hρ hfail

/-- **Proposition E.1 (`\label{proposition_stepsize}`, `main.tex:1186-1198`)**: explicit
logarithmic upper bound on the number of loop iterations `logBisectionCount` of Algorithm 1. -/
theorem proposition_stepsize {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ} {B : Matrix ι ι ℝ}
    {x_star x : EuclideanSpace ℝ ι}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (hx_star : IsMinOn f Set.univ x_star)
    (hB : B.PosDef) (hg : gradient f x ≠ 0)
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1) (hα_half : α < 1 / 2) :
    (logBisectionCount f α β x (qnDir f B x) : ℝ) ≤
      2 + Real.logb 2 (1 + (1 - β) * (1 + 2 * scaledGap f M x_star x) / (β - α)) +
        2 * Real.logb 2 (1 + Real.logb 2 (2 * (1 - α) * (1 + scaledGap f M x_star x)) +
          max (Real.logb 2 (rhoVal f B x_star x))
            (Real.logb 2 (1 / rhoVal f B x_star x))) := by
  set d := qnDir f B x; set D := scaledGap f M x_star x; set ρ := rhoVal f B x_star x
  set u : ℝ := (β - α) / ((1 - β) * (1 + 2 * D))
  set U : ℝ := 1 + Real.logb 2 (2 * (1 - α) * (1 + D)) +
    max (Real.logb 2 ρ) (Real.logb 2 (1 / ρ))
  have hD_nn : 0 ≤ D := scaledGap_nonneg f M x_star x
  have hρ : 0 < ρ := rhoVal_pos (hf.posDef_hessianMat x_star) hB hg
  have hu : 0 < u := div_pos (sub_pos.mpr hαβ) (mul_pos (sub_pos.mpr hβ1) (by linarith))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hU_gt : 1 < U := logb_two_U_pos hα_half hD_nn hρ
  have hlog_U : 0 < Real.logb 2 U := by rw [Real.logb]; exact div_pos (Real.log_pos hU_gt) hlog2
  have h1u_eq : 1 + 1 / u = 1 + (1 - β) * (1 + 2 * D) / (β - α) := by dsimp [u]; rw [one_div_div]
  have h1u_pos : 0 < 1 + 1 / u := by linarith [one_div_pos.mpr hu]
  have hlog_1u : 0 < Real.logb 2 (1 + (1 - β) * (1 + 2 * D) / (β - α)) := by
    rw [← h1u_eq, Real.logb]; exact div_pos (Real.log_pos (by linarith [one_div_pos.mpr hu])) hlog2
  set i_stop := logBisectionStopIdx f α β x d
  rw [logBisectionCount_eq_stopIdx_add_one]
  change ((i_stop + 1 : ℕ) : ℝ) ≤
    2 + Real.logb 2 (1 + (1 - β) * (1 + 2 * D) / (β - α)) + 2 * Real.logb 2 U
  by_cases hi0 : i_stop = 0
  · rw [hi0]; norm_num; linarith
  · have hi_pos : 1 ≤ i_stop := Nat.pos_of_ne_zero hi0
    have hnot_lt : ∀ j < i_stop,
        ¬ SatisfiesArmijoWolfeStep f α β x d (logBisectionSeq f α β x d j).eta :=
      fun j hj ↦ not_satisfiesArmijoWolfeStep_lt_stopIdx hj
    by_cases hmin0 : (logBisectionSeq f α β x d i_stop).etaMin = 0
    · have hna_all := forall_not_armijo_of_etaMin_eq_zero hmin0 hnot_lt
      have heta_prev : (logBisectionSeq f α β x d (i_stop - 1)).eta =
          (1 / 2 : ℝ) ^ (2 ^ (i_stop - 1) - 1) := by
        rcases eq_or_lt_of_le (Nat.zero_le (i_stop - 1)) with heq | hlt
        · rw [← heq]; simp
        · exact congrArg LogBisectionState.eta
            (logBisectionSeq_of_forall_not_armijo hlt fun j hj ↦ hna_all j (by omega))
      have hfail : 2 * (1 - α) * ρ / (1 + D) < (1 / 2 : ℝ) ^ (2 ^ (i_stop - 1) - 1) := by
        by_contra! hle; rw [← heta_prev] at hle
        exact hna_all (i_stop - 1) (by omega) (satisfiesArmijoStep_of_le hf hx_star hB hg hα.le
          (logBisectionSeq_eta_pos f α β x d (i_stop - 1)) hle)
      have hr_lt := nat_lt_logb_two_of_two_pow_lt
        (phase1_armijo_pow_lt (hαβ.trans hβ1) hα_half hD_nn hρ hfail)
      rw [show ((i_stop + 1 : ℕ) : ℝ) = ((i_stop - 1 : ℕ) : ℝ) + 2 by
        rw [show i_stop + 1 = (i_stop - 1) + 2 by omega]; push_cast; ring]; linarith
    · by_cases hmax_top : (logBisectionSeq f α β x d i_stop).etaMax = ⊤
      · have hnc_all := forall_not_curvature_of_etaMax_eq_top hmax_top hnot_lt
        have h_prev := hnc_all (i_stop - 1) (by omega)
        have heta_prev : (logBisectionSeq f α β x d (i_stop - 1)).eta =
            (2 : ℝ) ^ (2 ^ (i_stop - 1) - 1) := by
          rcases eq_or_lt_of_le (Nat.zero_le (i_stop - 1)) with heq | hlt
          · rw [← heq]; simp
          · exact congrArg LogBisectionState.eta
              (logBisectionSeq_of_forall_not_curvature hlt fun j hj ↦ hnc_all j (by omega))
        have hfail : (2 : ℝ) ^ (2 ^ (i_stop - 1) - 1) < (1 - β) * (1 + D) * ρ := by
          by_contra! hle; rw [← heta_prev] at hle
          exact h_prev.2 (satisfiesCurvatureStep_of_armijo_of_ge hf hx_star hB hg hα.le
            h_prev.1 hle)
        have hr_lt := nat_lt_logb_two_of_two_pow_lt
          (phase1_curvature_pow_lt hαβ hβ1 hD_nn hρ hfail)
        rw [show ((i_stop + 1 : ℕ) : ℝ) = ((i_stop - 1 : ℕ) : ℝ) + 2 by
          rw [show i_stop + 1 = (i_stop - 1) + 2 by omega]; push_cast; ring]; linarith
      · have hmin_pos : 0 < (logBisectionSeq f α β x d i_stop).etaMin :=
          lt_of_le_of_ne (logBisectionSeq_etaMin_nonneg f α β x d i_stop) (Ne.symm hmin0)
        let S : Set ℕ := {j : ℕ | 0 < (logBisectionSeq f α β x d j).etaMin ∧
          (logBisectionSeq f α β x d j).etaMax ≠ ⊤}
        set k : ℕ := sInf S
        have hk_mem : k ∈ S := Nat.sInf_mem (s := S) ⟨i_stop, hmin_pos, hmax_top⟩
        have hk_le : k ≤ i_stop := Nat.sInf_le ⟨hmin_pos, hmax_top⟩
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
          have h0 := hk_mem.1; rw [hk0, logBisectionSeq_zero, logBisectionInit_etaMin] at h0
          exact lt_irrefl 0 h0
        have hk_prev : (logBisectionSeq f α β x d (k - 1)).etaMin = 0 ∨
            (logBisectionSeq f α β x d (k - 1)).etaMax = ⊤ := by
          by_contra hcon; push Not at hcon
          exact Nat.notMem_of_lt_sInf (s := S) (by omega) ⟨lt_of_le_of_ne
            (logBisectionSeq_etaMin_nonneg f α β x d (k - 1)) (Ne.symm hcon.1), hcon.2⟩
        obtain ⟨m, hm⟩ : ∃ m : ℝ, (logBisectionSeq f α β x d k).etaMax = (m : WithTop ℝ) := by
          cases h : (logBisectionSeq f α β x d k).etaMax with
          | top => exact (hk_mem.2 h).elim
          | coe m => exact ⟨m, rfl⟩
        obtain ⟨hk2, hm_ratio⟩ := logBisectionSeq_phase2_entry_ratio hk1 hk_mem.1 hm hk_prev
        have h2pow_lt := phase2_entry_pow_lt hf hx_star hB hg hα hαβ hβ1 hα_half hk2 hk_mem.1
          hm hk_prev fun j hj ↦ hnot_lt j (hj.trans_le hk_le)
        have h2pow_lt' : (2 : ℝ) ^ (k - 2) < U := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2pow_lt
        have hk_sub_lt := nat_lt_logb_two_of_two_pow_lt h2pow_lt
        set n : ℕ := i_stop - k
        obtain ⟨m_kn, hm_kn, hmin_kn, hlt_kn, _, hlogb_kn⟩ :=
          logBisectionSeq_phase2_log_ratio n hk_mem.1 hm (fun j _ hj2 ↦ hnot_lt j (by omega))
        have hsp_min := logBisectionSeq_etaMin_spec hmin_kn
        have hsp_max := logBisectionSeq_etaMax_spec hm_kn
        have hbr_raw := bracket_ratio_gt hf hx_star hB hg hα hαβ hβ1
          hmin_kn hlt_kn hsp_min.1 hsp_min.2 hsp_max.2.1
        have hbr : 1 + 2 * u < m_kn / (logBisectionSeq f α β x d (k + n)).etaMin := by
          simpa only [u, mul_div_assoc'] using hbr_raw
        have hbr_logb : Real.logb 2 (1 + 2 * u) < (2 : ℝ) ^ (k - 2) / (2 : ℝ) ^ n := by
          have hlt := div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hbr) hlog2
          have hlogb_2pow : Real.logb 2 ((2 : ℝ) ^ (2 ^ (k - 2))) = (2 : ℝ) ^ (k - 2) := by
            rw [Real.logb, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
            field_simp [hlog2.ne']
          rw [← Real.logb, ← Real.logb, hlogb_kn, hm_ratio, hlogb_2pow] at hlt
          exact hlt
        have hlogb12u_pos : 0 < Real.logb 2 (1 + 2 * u) := by
          rw [Real.logb]; exact div_pos (Real.log_pos (by linarith)) hlog2
        have h2n_bound : (2 : ℝ) ^ n < U * (1 + 1 / u) / 2 := by
          have hlog_12u_pos : 0 < Real.log (1 + 2 * u) := Real.log_pos (by linarith)
          calc (2 : ℝ) ^ n
              < (2 : ℝ) ^ (k - 2) * (1 / Real.logb 2 (1 + 2 * u)) := by
                simpa only [mul_one_div] using (lt_div_iff₀ hlogb12u_pos).mpr (by
                  simpa [mul_comm] using (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp
                    hbr_logb)
            _ = (2 : ℝ) ^ (k - 2) * (Real.log 2 / Real.log (1 + 2 * u)) := by
                rw [Real.logb, one_div_div]
            _ < U * ((1 + 1 / u) / 2) := mul_lt_mul' h2pow_lt'.le
                (log_two_div_log_one_add_two_mul_lt hu) (by positivity) (by linarith)
            _ = U * (1 + 1 / u) / 2 := by ring
        have hn_lt : (n : ℝ) < Real.logb 2 U + Real.logb 2 (1 + 1 / u) - 1 := by
          have hlog_n := Real.log_lt_log (by positivity) h2n_bound
          rw [Real.log_pow, Real.log_div (by positivity) two_ne_zero,
            Real.log_mul (by linarith) h1u_pos.ne'] at hlog_n
          have hdiv := (lt_div_iff₀ hlog2).mpr hlog_n; rw [Real.logb, Real.logb]
          have heq : (Real.log U + Real.log (1 + 1 / u) - Real.log 2) / Real.log 2 =
              Real.log U / Real.log 2 + Real.log (1 + 1 / u) / Real.log 2 - 1 := by
            field_simp [hlog2.ne']
          linarith
        rw [show ((i_stop + 1 : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) + (n : ℝ) + 3 by
          rw [show i_stop + 1 = (k - 2) + n + 3 by omega]; push_cast; ring, ← h1u_eq]
        linarith

/-- Corollary of Proposition E.1 along any `IsArmijoWolfeBFGS` trajectory at an iteration `t`
with `gradient f (x t) ≠ 0`. -/
theorem proposition_stepsize_trajectory {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ} {x_star : EuclideanSpace ℝ ι}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hB0 : (B 0).PosDef)
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1) (hα_half : α < 1 / 2)
    (t : ℕ) (hg : gradient f (x t) ≠ 0) :
    (logBisectionCount f α β (x t) (qnDir f (B t) (x t)) : ℝ) ≤
      2 + Real.logb 2 (1 + (1 - β) * (1 + 2 * scaledGap f M x_star (x t)) / (β - α)) +
        2 * Real.logb 2 (1 + Real.logb 2 (2 * (1 - α) * (1 + scaledGap f M x_star (x t))) +
          max (Real.logb 2 (rhoSeq f x_star x B t))
            (Real.logb 2 (1 / rhoSeq f x_star x B t))) := by
  rw [rhoSeq_def]
  exact proposition_stepsize hf hx_star (htraj.posDef_B hβ1 hB0 t) hg hα hαβ hβ1 hα_half

end PropositionStepSize

end Papers.arxiv_2507_00361
