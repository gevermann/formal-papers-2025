module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Yuntian Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye,
"Accelerating Trust-Region Methods: An Attempt to Balance Global and Local
Efficiency", arXiv:2511.00680, https://arxiv.org/abs/2511.00680. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2511_00680/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2511_00680.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.Hessian

/-!
# Local Strong Convexity, Newton Regions, and Quadratic Convergence

Formalization of Section 3.3 (local strong convexity assumption, local quadratic convergence
regions, Newton local convergence theory, and iteration complexity) and Appendix B
(logarithmic vs. double-logarithmic iteration bound) of Yuntian Jiang, Chuwen Zhang, Bo Jiang,
and Yinyu Ye, *Accelerating Trust-Region Methods: An Attempt to Balance Global and Local
Efficiency* (`main_arxiv.tex`, `arXiv:2511.00680`), on
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Local strong convexity**: `Papers.arxiv_2511_00680.IsLocalStronglyConvex`,
  `Papers.arxiv_2511_00680.isLocalStronglyConvex_of_convexOn`,
  `Papers.arxiv_2511_00680.isLocalStronglyConvex_of_forall_hessian_lower`.
- **Quadratic convergence regions**: `Papers.arxiv_2511_00680.localQuadPointRegion`,
  `Papers.arxiv_2511_00680.localQuadGradRegion`.
- **Newton step and sequence**: `Papers.arxiv_2511_00680.newtonNext`,
  `Papers.arxiv_2511_00680.newtonNext_spec`,
  `Papers.arxiv_2511_00680.isUnit_gradHessian_of_coercive`,
  `Papers.arxiv_2511_00680.norm_resolventCLM_zero_le_of_coercive`,
  `Papers.arxiv_2511_00680.newtonSeq`.
- **Local Hessian bounds**: `Papers.arxiv_2511_00680.hessian_sandwich_of_norm_sub_le`,
  `Papers.arxiv_2511_00680.hessian_lower_of_mem_localQuadPointRegion`.
- **Newton quadratic convergence**:
  `Papers.arxiv_2511_00680.newtonNext_mem_localQuadPointRegion_and_le`,
  `Papers.arxiv_2511_00680.newtonSeq_mem_localQuadPointRegion_and_le`,
  `Papers.arxiv_2511_00680.newtonSeq_tendsto_xStar`,
  `Papers.arxiv_2511_00680.newtonNext_mem_localQuadGradRegion_and_le`,
  `Papers.arxiv_2511_00680.newtonSeq_mem_localQuadGradRegion_and_le`.
- **Newton iteration complexity**: `Papers.arxiv_2511_00680.newtonQuadConst`,
  `Papers.arxiv_2511_00680.norm_grad_mul_newtonQuadConst_lt_one`,
  `Papers.arxiv_2511_00680.newtonSeq_norm_grad_le_pow_two_pow`,
  `Papers.arxiv_2511_00680.newtonSeq_norm_grad_le_of_ge`.
- **Log-log vs. log bound**: `Papers.arxiv_2511_00680.loglog_vs_log_exists`,
  `Papers.arxiv_2511_00680.loglog_vs_log_sInf_le`.
- **Concrete witness**: `Papers.arxiv_2511_00680.newtonRegion_finTwo_witness`.

## Source correspondence

- `main_arxiv.tex` (`\label{sec.local}`, `arXiv:2511.00680`):
  - `\label{assm.local strongly convex}`:
    `IsLocalStronglyConvex`, `isLocalStronglyConvex_of_convexOn`.
  - `\label{eq.local quadratic region}`: `localQuadPointRegion`.
  - `\label{eq.local quadratic region gradient}`: `localQuadGradRegion`.
  - `\label{eq.psd region}`: `hessian_sandwich_of_norm_sub_le`.
  - `\label{eq.psd xk}`: `hessian_lower_of_mem_localQuadPointRegion`.
  - `\label{lem.quadratic point}`, `\label{eq.quadratic convergence}`:
    `newtonNext`, `newtonSeq`, `newtonSeq_mem_localQuadPointRegion_and_le`,
    `newtonSeq_tendsto_xStar`.
  - `\label{lem.quadratic gradient}`, `\label{eq.quadratic convergence gradient}`:
    `newtonSeq_mem_localQuadGradRegion_and_le`.
  - `\label{lem.number of iterations newton}`, `\label{eq.number of iterations newton}`:
    `newtonQuadConst`, `newtonSeq_norm_grad_le_pow_two_pow`,
    `newtonSeq_norm_grad_le_of_ge`.
  - `\label{lem.loglog vs log}`: `loglog_vs_log_exists`, `loglog_vs_log_sInf_le`.

## Formalization Notes

- `\label{lem.quadratic point}`: the source text states the
  strict inequalities `R_{i+1} < (3 M / (2 \nu)) R_i^2 < R_i` unconditionally for all `i`.
  When `z_i = x^*`, `R_i = 0` and `\nabla f(x^*) = 0`, so `z_{i+1} = x^*` and `R_{i+1} = 0`,
  rendering `0 < 0` false. `newtonSeq_mem_localQuadPointRegion_and_le` establishes the non-strict
  inequalities unconditionally and the strict inequalities whenever `z_i ≠ x^*`.
- `\label{lem.quadratic gradient}`: similarly, the
  source text states strict inequalities for `\|\nabla f(z_{i+1})\|` unconditionally, which fails
  when `\nabla f(z_i) = 0` (e.g., `z_0 = x^*` or `n = 0`).
  `newtonSeq_mem_localQuadGradRegion_and_le` establishes the non-strict inequalities unconditionally
  and the strict inequalities whenever `\nabla f(z_i) ≠ 0`.
-/

@[expose] public section

open Filter Optimization Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2511_00680

/-! ### Section 1: Local Strong Convexity Assumption -/

section LocalStrongConvexity

variable {n : ℕ}

/-- Local strong convexity / second-order sufficient optimality condition at `xStar` with modulus
`ν > 0`: `xStar` is the unique global minimizer of `f` on `Set.univ`, `∇ f xStar = 0`, and
`⟪v, gradHessian f xStar v⟫_ℝ ≥ ν * ‖v‖ ^ 2` for all `v`. -/
def IsLocalStronglyConvex (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (ν : ℝ) : Prop :=
  0 < ν ∧ IsSolvable f xStar ∧ (∀ x, IsSolvable f x → x = xStar) ∧
    ∇ f xStar = 0 ∧ ∀ v, ν * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f xStar v⟫_ℝ

lemma isLocalStronglyConvex_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    IsLocalStronglyConvex f xStar ν =
      (0 < ν ∧ IsSolvable f xStar ∧ (∀ x, IsSolvable f x → x = xStar) ∧
        ∇ f xStar = 0 ∧ ∀ v, ν * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f xStar v⟫_ℝ) := rfl

@[simp, grind =]
lemma isLocalStronglyConvex_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    IsLocalStronglyConvex f xStar ν ↔
      0 < ν ∧ IsSolvable f xStar ∧ (∀ x, IsSolvable f x → x = xStar) ∧
        ∇ f xStar = 0 ∧ ∀ v, ν * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f xStar v⟫_ℝ := Iff.rfl

lemma IsLocalStronglyConvex.nu_pos {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν : ℝ} (h : IsLocalStronglyConvex f xStar ν) : 0 < ν :=
  h.1

lemma IsLocalStronglyConvex.solvable {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν : ℝ} (h : IsLocalStronglyConvex f xStar ν) :
    IsSolvable f xStar := h.2.1

lemma IsLocalStronglyConvex.unique_solvable {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν : ℝ} (h : IsLocalStronglyConvex f xStar ν)
    {x : EuclideanSpace ℝ (Fin n)} (hx : IsSolvable f x) : x = xStar := h.2.2.1 x hx

lemma IsLocalStronglyConvex.grad_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν : ℝ} (h : IsLocalStronglyConvex f xStar ν) :
    ∇ f xStar = 0 := h.2.2.2.1

lemma IsLocalStronglyConvex.hessian_lower {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν : ℝ} (h : IsLocalStronglyConvex f xStar ν)
    (v : EuclideanSpace ℝ (Fin n)) : ν * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f xStar v⟫_ℝ := h.2.2.2.2 v

private lemma hasDerivAt_line_grad {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cd : ContDiff ℝ 2 f) (xStar d : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (xStar + s • d)) ⟪∇ f (xStar + t • d), d⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ xStar + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add xStar
  have hgrad : HasFDerivAt f (innerSL ℝ (∇ f (xStar + t • d))) (xStar + t • d) :=
    hasGradientAt_iff_hasFDerivAt.mp
      (hf_cd.differentiable (by decide) (xStar + t • d)).hasGradientAt
  simpa [Function.comp_def, innerSL_apply_apply] using hgrad.comp_hasDerivAt t hline

/-- Convenience constructor for `IsLocalStronglyConvex`: any convex `C^2` function on `Set.univ`
with stationary point `xStar` and positive Hessian lower bound `ν * ‖v‖ ^ 2` at `xStar` (`ν > 0`)
has `xStar` as its unique global minimizer and satisfies `IsLocalStronglyConvex f xStar ν`. -/
theorem isLocalStronglyConvex_of_convexOn {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f) (hν : 0 < ν)
    (hgrad : ∇ f xStar = 0)
    (hhess : ∀ v, ν * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f xStar v⟫_ℝ) :
    IsLocalStronglyConvex f xStar ν := by
  have hsolv : IsSolvable f xStar := by
    rw [isSolvable_iff]
    intro x _
    have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (xStar + s • (x - xStar)))
        ⟪∇ f (xStar + t • (x - xStar)), x - xStar⟫_ℝ t :=
      hasDerivAt_line_grad hf_cd xStar (x - xStar)
    have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ * (f (xStar + t • (x - xStar)) - f xStar) ≤ f x - f xStar := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hc := hf_conv.2 (mem_univ xStar) (mem_univ x)
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hpt : (1 - t) • xStar + t • x = xStar + t • (x - xStar) := by module
      rw [hpt, smul_eq_mul, smul_eq_mul] at hc
      rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ ht.1]
      linarith
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (xStar + t • (x - xStar)) - f xStar))
        (𝓝[>] 0) (𝓝 0) := by
      have hs := (hline 0).tendsto_slope_zero_right
      simpa [slope_def_field, div_eq_inv_mul, hgrad] using hs
    have hle := le_of_tendsto htend hslope
    exact sub_nonneg.mp hle
  refine ⟨hν, hsolv, fun x hx ↦ ?_, hgrad, hhess⟩
  have hfx : f x = f xStar := le_antisymm (hx (mem_univ xStar)) (hsolv.le x)
  let d : EuclideanSpace ℝ (Fin n) := x - xStar
  let φ : ℝ → ℝ := fun t ↦ f (xStar + t • d)
  let φ' : ℝ → ℝ := fun t ↦ ⟪∇ f (xStar + t • d), d⟫_ℝ
  have hφ_const : ∀ t ∈ Icc (0 : ℝ) 1, φ t = f xStar := fun t ht ↦ by
    have hc := hf_conv.2 (mem_univ xStar) (mem_univ x)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hpt : (1 - t) • xStar + t • x = xStar + t • d := by dsimp only [d]; module
    rw [hpt, smul_eq_mul, smul_eq_mul, hfx] at hc
    exact le_antisymm (by linarith) (hsolv.le _)
  have hφ'_zero : ∀ t ∈ Ioo (0 : ℝ) 1, φ' t = 0 := fun t ht ↦ by
    have hd : HasDerivAt φ (φ' t) t := hasDerivAt_line_grad hf_cd xStar d t
    have hev : φ =ᶠ[𝓝 t] fun _ ↦ f xStar :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
        hφ_const s (Ioo_subset_Icc_self hs)
    simpa [hd.deriv] using (hev.deriv_eq).trans (deriv_const t (f xStar))
  have hhess_d : HasDerivAt φ' ⟪gradHessian f xStar d, d⟫_ℝ 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ xStar + s • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add xStar
    have hgrad_fd : HasFDerivAt (∇ f) (gradHessian f xStar) xStar :=
      hasFDerivAt_gradHessian (differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
        (((hf_cd.fderiv_right (m := 1) (by decide)).differentiable (by decide)) xStar))
    have hinner : HasFDerivAt (fun g : EuclideanSpace ℝ (Fin n) ↦ ⟪g, d⟫_ℝ)
        (innerSL ℝ d) (∇ f (xStar + (0 : ℝ) • d)) := by
      have heq : (fun g : EuclideanSpace ℝ (Fin n) ↦ ⟪g, d⟫_ℝ) = innerSL ℝ d := by
        ext g; simp [real_inner_comm]
      rw [heq]
      exact (innerSL ℝ d).hasFDerivAt
    have hc := hinner.comp_hasDerivAt 0
      (HasFDerivAt.comp_hasDerivAt_of_eq 0 hgrad_fd hline (by simp))
    simpa [φ', Function.comp_def, innerSL_apply_apply, real_inner_comm] using hc
  have hslope_zero : Tendsto (fun t : ℝ ↦ t⁻¹ • (φ' (0 + t) - φ' 0)) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun t : ℝ ↦ t⁻¹ • (φ' (0 + t) - φ' 0)) =ᶠ[𝓝[>] 0] 0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      simp only [zero_add, smul_eq_mul, hφ'_zero t ht, φ', zero_smul, add_zero, hgrad,
        inner_zero_left, sub_zero, mul_zero, Pi.zero_apply]
    exact tendsto_const_nhds.congr' hev.symm
  have hinner0 : ⟪gradHessian f xStar d, d⟫_ℝ = 0 :=
    tendsto_nhds_unique hhess_d.tendsto_slope_zero_right hslope_zero
  have hle0 : ν * ‖d‖ ^ 2 ≤ 0 := by
    calc ν * ‖d‖ ^ 2 ≤ ⟪d, gradHessian f xStar d⟫_ℝ := hhess d
      _ = ⟪gradHessian f xStar d, d⟫_ℝ := real_inner_comm _ _
      _ = 0 := hinner0
  have hsq0 : ‖d‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle0 hν) (sq_nonneg ‖d‖)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Convenience constructor for `IsLocalStronglyConvex` when `f` is `C^2` with `∇ f xStar = 0`
and uniform Hessian lower bound `ν * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f x v⟫_ℝ` for all `x, v`
(`ν > 0`). -/
theorem isLocalStronglyConvex_of_forall_hessian_lower {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν : ℝ}
    (hf_cd : ContDiff ℝ 2 f) (hν : 0 < ν) (hgrad : ∇ f xStar = 0)
    (hhess : ∀ x v, ν * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f x v⟫_ℝ) :
    IsLocalStronglyConvex f xStar ν := by
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine TauCeti.convexOn_of_hasFDerivAt_gradient (H := gradHessian f) convex_univ isOpen_univ
      (fun x _ ↦ hf_cd.differentiable (by decide) x) (fun x _ ↦ ?_) (fun x _ v ↦ ?_)
    · exact hasFDerivAt_gradHessian (differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
        (((hf_cd.fderiv_right (m := 1) (by decide)).differentiable (by decide)) x))
    · rw [real_inner_comm]
      exact le_trans (mul_nonneg hν.le (sq_nonneg ‖v‖)) (hhess x v)
  exact isLocalStronglyConvex_of_convexOn hf_conv hf_cd hν hgrad (hhess xStar)

end LocalStrongConvexity

/-! ### Section 2: Quadratic Convergence Regions -/

section QuadraticRegions

variable {n : ℕ}

/-- Pointwise quadratic convergence region `\mathcal{LQ}_p = {x | ‖x - xStar‖ < 2 ν / (3 M)}`. -/
def localQuadPointRegion (M : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x - xStar‖ < 2 * ν / (3 * M)}

lemma localQuadPointRegion_def (M : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    localQuadPointRegion M xStar ν = {x | ‖x - xStar‖ < 2 * ν / (3 * M)} := rfl

@[simp, grind =]
lemma mem_localQuadPointRegion_iff {M : ℝ} {xStar x : EuclideanSpace ℝ (Fin n)} {ν : ℝ} :
    x ∈ localQuadPointRegion M xStar ν ↔ ‖x - xStar‖ < 2 * ν / (3 * M) := Iff.rfl

/-- Gradient-wise quadratic convergence region
`\mathcal{LQ}_g = {x | ‖x - xStar‖ < 2 ν / (3 M) ∧ ‖∇ f x‖ < 2 ν ^ 2 / (9 M)}`. -/
def localQuadGradRegion (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (ν : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x - xStar‖ < 2 * ν / (3 * M) ∧ ‖∇ f x‖ < 2 * ν ^ 2 / (9 * M)}

lemma localQuadGradRegion_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    localQuadGradRegion f M xStar ν =
      {x | ‖x - xStar‖ < 2 * ν / (3 * M) ∧ ‖∇ f x‖ < 2 * ν ^ 2 / (9 * M)} := rfl

@[simp, grind =]
lemma mem_localQuadGradRegion_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    {xStar x : EuclideanSpace ℝ (Fin n)} {ν : ℝ} :
    x ∈ localQuadGradRegion f M xStar ν ↔
      ‖x - xStar‖ < 2 * ν / (3 * M) ∧ ‖∇ f x‖ < 2 * ν ^ 2 / (9 * M) := Iff.rfl

lemma mem_localQuadPointRegion_of_mem_localQuadGradRegion {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M ν : ℝ} {xStar x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ localQuadGradRegion f M xStar ν) : x ∈ localQuadPointRegion M xStar ν := hx.1

end QuadraticRegions

/-! ### Section 3: Newton Step and Sequence -/

section NewtonIteration

variable {n : ℕ}

private lemma isUnit_add_zero_smul_iff
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsUnit (H + (0 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ↔ IsUnit H := by
  rw [zero_smul, add_zero]

private lemma apply_resolventCLM_zero
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hu : IsUnit H)
    (g : EuclideanSpace ℝ (Fin n)) :
    H (resolventCLM H 0 g) = g := by
  have hu0 : IsUnit (H + (0 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) :=
    (isUnit_add_zero_smul_iff H).mpr hu
  rw [resolventCLM_of_isUnit hu0]
  let y : EuclideanSpace ℝ (Fin n) := (ContinuousLinearEquiv.ofUnit hu0.unit).symm g
  have happ : (H + (0 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y = g :=
    (ContinuousLinearEquiv.ofUnit hu0.unit).apply_symm_apply g
  change H y = g
  rwa [add_apply, smul_apply, zero_smul, add_zero] at happ

private lemma resolventCLM_zero_apply
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hu : IsUnit H)
    (d : EuclideanSpace ℝ (Fin n)) :
    resolventCLM H 0 (H d) = d := by
  have hu0 : IsUnit (H + (0 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) :=
    (isUnit_add_zero_smul_iff H).mpr hu
  rw [resolventCLM_of_isUnit hu0]
  have happ : ((ContinuousLinearEquiv.ofUnit hu0.unit).symm :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      ((H + (0 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d) = d :=
    (ContinuousLinearEquiv.ofUnit hu0.unit).symm_apply_apply d
  have heq : (H + (0 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d = H d := by
    rw [add_apply, smul_apply, zero_smul, add_zero]
  rwa [heq] at happ

/-- Coercivity implies invertibility (`IsUnit`) of `gradHessian f z`. -/
theorem isUnit_gradHessian_of_coercive {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f z v⟫_ℝ) :
    IsUnit (gradHessian f z) := by
  let cNN : NNReal := ⟨c, hc.le⟩
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (gradHessian f z)
    (show 0 < cNN from hc) fun v ↦ ?_
  have h1 : c * ‖v‖ ^ 2 ≤ ⟪gradHessian f z v, v⟫_ℝ := by
    rw [real_inner_comm]
    exact hcoerc v
  have hnn : 0 ≤ ⟪gradHessian f z v, v⟫_ℝ := (mul_nonneg hc.le (sq_nonneg ‖v‖)).trans h1
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  change ‖v‖ ^ 2 * c ≤ ⟪gradHessian f z v, v⟫_ℝ
  linarith

/-- Coercivity with constant `c > 0` yields operator norm bound
`‖resolventCLM (gradHessian f z) 0‖ ≤ 1 / c`. -/
theorem norm_resolventCLM_zero_le_of_coercive {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f z v⟫_ℝ) :
    ‖resolventCLM (gradHessian f z) 0‖ ≤ 1 / c := by
  have hu := isUnit_gradHessian_of_coercive hc hcoerc
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
  let u := resolventCLM (gradHessian f z) 0 g
  change ‖u‖ ≤ (1 / c) * ‖g‖
  by_cases hu0 : u = 0
  · rw [hu0, norm_zero]
    positivity
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have h1 : c * ‖u‖ ^ 2 ≤ ⟪u, gradHessian f z u⟫_ℝ := hcoerc u
    have h2 : gradHessian f z u = g := apply_resolventCLM_zero hu g
    rw [h2] at h1
    have h3 : c * ‖u‖ ^ 2 ≤ ‖u‖ * ‖g‖ := h1.trans (real_inner_le_norm u g)
    have hcu : c * ‖u‖ ≤ ‖g‖ := by
      refine le_of_mul_le_mul_right ?_ hu_pos
      calc (c * ‖u‖) * ‖u‖ = c * ‖u‖ ^ 2 := by ring
        _ ≤ ‖u‖ * ‖g‖ := h3
        _ = ‖g‖ * ‖u‖ := mul_comm _ _
    rw [one_div_mul_eq_div, le_div_iff₀ hc]
    linarith

/-- One step of Newton's method: `newtonNext f z = z - resolventCLM (gradHessian f z) 0 (∇ f z)`. -/
noncomputable def newtonNext (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  z - resolventCLM (gradHessian f z) 0 (∇ f z)

lemma newtonNext_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    newtonNext f z = z - resolventCLM (gradHessian f z) 0 (∇ f z) := rfl

lemma newtonNext_sub_self (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    newtonNext f z - z = -resolventCLM (gradHessian f z) 0 (∇ f z) := by
  rw [newtonNext_def]; abel

@[simp, grind =]
lemma newtonNext_of_grad_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hz : ∇ f z = 0) : newtonNext f z = z := by
  rw [newtonNext_def, hz, map_zero, sub_zero]

/-- Characterization of the Newton step when `gradHessian f z` is invertible:
`gradHessian f z (newtonNext f z - z) = -∇ f z`. -/
theorem newtonNext_spec {f : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hu : IsUnit (gradHessian f z)) : gradHessian f z (newtonNext f z - z) = -∇ f z := by
  rw [newtonNext_sub_self, map_neg, apply_resolventCLM_zero hu]

/-- Sequence of Newton iterates initialized at `z₀`: `newtonSeq f z₀ i = (newtonNext f)^[i] z₀`. -/
noncomputable def newtonSeq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n)) (i : ℕ) : EuclideanSpace ℝ (Fin n) := (newtonNext f)^[i] z₀

lemma newtonSeq_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    newtonSeq f z₀ i = (newtonNext f)^[i] z₀ := rfl

@[simp, grind =]
lemma newtonSeq_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) :
    newtonSeq f z₀ 0 = z₀ := rfl

@[simp, grind =]
lemma newtonSeq_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    (i : ℕ) : newtonSeq f z₀ (i + 1) = newtonNext f (newtonSeq f z₀ i) :=
  Function.iterate_succ_apply' (newtonNext f) i z₀

end NewtonIteration

/-! ### Section 4: Hessian Bounds in the Local Quadratic Region -/

section HessianBounds

variable {n : ℕ}

/-- Hessian sandwich bound: if `f` has `M`-Lipschitz Hessian and
`‖x - xStar‖ ≤ r`, then for every `v`,
`⟪v, gradHessian f xStar v⟫_ℝ - M * r * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f x v⟫_ℝ ≤
⟪v, gradHessian f xStar v⟫_ℝ + M * r * ‖v‖ ^ 2`. -/
theorem hessian_sandwich_of_norm_sub_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {M r : ℝ}
    (hf : HasLipschitzHessian f M) {x xStar : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x - xStar‖ ≤ r) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, gradHessian f xStar v⟫_ℝ - M * r * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f x v⟫_ℝ ∧
      ⟪v, gradHessian f x v⟫_ℝ ≤ ⟪v, gradHessian f xStar v⟫_ℝ + M * r * ‖v‖ ^ 2 := by
  have hdiff : ⟪v, gradHessian f x v⟫_ℝ - ⟪v, gradHessian f xStar v⟫_ℝ =
      ⟪v, (gradHessian f x - gradHessian f xStar) v⟫_ℝ := by
    rw [sub_apply, inner_sub_right]
  have habs : |⟪v, gradHessian f x v⟫_ℝ - ⟪v, gradHessian f xStar v⟫_ℝ| ≤ M * r * ‖v‖ ^ 2 := by
    rw [hdiff]
    calc |⟪v, (gradHessian f x - gradHessian f xStar) v⟫_ℝ|
        ≤ ‖v‖ * ‖(gradHessian f x - gradHessian f xStar) v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖gradHessian f x - gradHessian f xStar‖ * ‖v‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ v
      _ ≤ ‖v‖ * (M * ‖x - xStar‖ * ‖v‖) := by
          gcongr; exact hf.lipschitz x xStar
      _ ≤ ‖v‖ * (M * r * ‖v‖) := by gcongr; exact hf.M_pos.le
      _ = M * r * ‖v‖ ^ 2 := by ring
  obtain ⟨hl, hr⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

/-- Positive definiteness and resolvent norm bound on `\mathcal{LQ}_p`:
under `HasLipschitzHessian f M` and `IsLocalStronglyConvex f xStar ν`, every
`x ∈ localQuadPointRegion M xStar ν` satisfies `0 < ν / 3 < ν - M * ‖x - xStar‖`,
`(ν / 3) * ‖v‖ ^ 2 < ⟪v, gradHessian f x v⟫_ℝ` for `v ≠ 0`, `IsUnit (gradHessian f x)`,
and `‖resolventCLM (gradHessian f x) 0‖ ≤ 1 / (ν - M * ‖x - xStar‖) < 3 / ν`. -/
theorem hessian_lower_of_mem_localQuadPointRegion {f : EuclideanSpace ℝ (Fin n) → ℝ} {M ν : ℝ}
    {xStar x : EuclideanSpace ℝ (Fin n)} (hf : HasLipschitzHessian f M)
    (hlsc : IsLocalStronglyConvex f xStar ν) (hx : x ∈ localQuadPointRegion M xStar ν) :
    (0 < ν - M * ‖x - xStar‖ ∧ ν / 3 < ν - M * ‖x - xStar‖) ∧
      (∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → (ν / 3) * ‖v‖ ^ 2 < ⟪v, gradHessian f x v⟫_ℝ) ∧
      IsUnit (gradHessian f x) ∧
      ‖resolventCLM (gradHessian f x) 0‖ ≤ 1 / (ν - M * ‖x - xStar‖) ∧
      ‖resolventCLM (gradHessian f x) 0‖ < 3 / ν ∧
      (∀ v : EuclideanSpace ℝ (Fin n), (ν / 3) * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f x v⟫_ℝ) := by
  have hM := hf.M_pos
  have hν := hlsc.nu_pos
  have hx_lt : ‖x - xStar‖ < 2 * ν / (3 * M) := (mem_localQuadPointRegion_iff).mp hx
  have hMnorm : M * ‖x - xStar‖ < 2 * ν / 3 := by
    calc M * ‖x - xStar‖ < M * (2 * ν / (3 * M)) := mul_lt_mul_of_pos_left hx_lt hM
      _ = 2 * ν / 3 := by field_simp [hM.ne']
  have hden_gt : ν / 3 < ν - M * ‖x - xStar‖ := by linarith
  have hden_pos : 0 < ν - M * ‖x - xStar‖ := by linarith
  have hcoerc : ∀ v : EuclideanSpace ℝ (Fin n),
      (ν - M * ‖x - xStar‖) * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f x v⟫_ℝ := fun v ↦ by
    have hlow := (hessian_sandwich_of_norm_sub_le hf (x := x) (xStar := xStar) le_rfl v).1
    have hlsc_v := hlsc.hessian_lower v
    nlinarith
  have hu : IsUnit (gradHessian f x) := isUnit_gradHessian_of_coercive hden_pos hcoerc
  have hres_le : ‖resolventCLM (gradHessian f x) 0‖ ≤ 1 / (ν - M * ‖x - xStar‖) :=
    norm_resolventCLM_zero_le_of_coercive hden_pos hcoerc
  have hdiv_lt : 1 / (ν - M * ‖x - xStar‖) < 3 / ν := by
    have h1 : 1 / (ν - M * ‖x - xStar‖) < 1 / (ν / 3) :=
      one_div_lt_one_div_of_lt (by positivity) hden_gt
    simpa [one_div_div] using h1
  refine ⟨⟨hden_pos, hden_gt⟩, fun v hv ↦ ?_, hu, hres_le, hres_le.trans_lt hdiv_lt, fun v ↦ ?_⟩
  · have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hden_gt hv2) (hcoerc v)
  · exact le_trans (mul_le_mul_of_nonneg_right hden_gt.le (sq_nonneg ‖v‖)) (hcoerc v)

end HessianBounds

/-! ### Section 5: Pointwise Quadratic Convergence of Newton's Method -/

section QuadraticPoint

variable {n : ℕ}

/-- Single-step Newton contraction and quadratic error bound on `\mathcal{LQ}_p`. -/
theorem newtonNext_mem_localQuadPointRegion_and_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {M ν : ℝ}
    {xStar x : EuclideanSpace ℝ (Fin n)} (hf : HasLipschitzHessian f M)
    (hlsc : IsLocalStronglyConvex f xStar ν) (hx : x ∈ localQuadPointRegion M xStar ν) :
    newtonNext f x ∈ localQuadPointRegion M xStar ν ∧
      ‖newtonNext f x - xStar‖ ≤ (3 * M / (2 * ν)) * ‖x - xStar‖ ^ 2 ∧
      ‖newtonNext f x - xStar‖ ≤ ‖x - xStar‖ ∧
      (x ≠ xStar →
        ‖newtonNext f x - xStar‖ < (3 * M / (2 * ν)) * ‖x - xStar‖ ^ 2 ∧
        (3 * M / (2 * ν)) * ‖x - xStar‖ ^ 2 < ‖x - xStar‖) := by
  have hM := hf.M_pos; have hν := hlsc.nu_pos
  have hlow := hessian_lower_of_mem_localQuadPointRegion hf hlsc hx
  have hu := hlow.2.2.1
  have hres_lt : ‖resolventCLM (gradHessian f x) 0‖ < 3 / ν := hlow.2.2.2.2.1
  have herr_vec : newtonNext f x - xStar =
      resolventCLM (gradHessian f x) 0 (gradHessian f x (x - xStar) - ∇ f x) := by
    rw [map_sub, resolventCLM_zero_apply hu, newtonNext_def]; abel
  have htay : ‖gradHessian f x (x - xStar) - ∇ f x‖ ≤ (M / 2 : ℝ) * ‖x - xStar‖ ^ 2 := by
    have h1 := lipschitz_first_order_exp hf x xStar
    have hrew : ∇ f xStar - ∇ f x - gradHessian f x (xStar - x) =
        gradHessian f x (x - xStar) - ∇ f x := by
      rw [hlsc.grad_eq_zero, zero_sub, show xStar - x = -(x - xStar) from by abel, map_neg]; abel
    rwa [hrew, norm_sub_rev xStar x] at h1
  have hnorm_bound : ‖newtonNext f x - xStar‖ ≤
      ‖resolventCLM (gradHessian f x) 0‖ * ((M / 2 : ℝ) * ‖x - xStar‖ ^ 2) := by
    rw [herr_vec]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left htay (norm_nonneg _))
  have hx_lt : ‖x - xStar‖ < 2 * ν / (3 * M) := (mem_localQuadPointRegion_iff).mp hx
  have hquad_le : ‖newtonNext f x - xStar‖ ≤ (3 * M / (2 * ν)) * ‖x - xStar‖ ^ 2 := by
    have h1 : ‖resolventCLM (gradHessian f x) 0‖ * ((M / 2 : ℝ) * ‖x - xStar‖ ^ 2) ≤
        (3 / ν) * ((M / 2 : ℝ) * ‖x - xStar‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hres_lt.le (by positivity)
    exact (hnorm_bound.trans h1).trans_eq (by ring)
  have hfac : (3 * M / (2 * ν)) * ‖x - xStar‖ ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hx_lt.le (by positivity : 0 ≤ 3 * M / (2 * ν))
    exact hmul.trans_eq (by field_simp [hM.ne', hν.ne'])
  have hle_self : ‖newtonNext f x - xStar‖ ≤ ‖x - xStar‖ :=
    hquad_le.trans (by
      calc (3 * M / (2 * ν)) * ‖x - xStar‖ ^ 2
          = ((3 * M / (2 * ν)) * ‖x - xStar‖) * ‖x - xStar‖ := by ring
        _ ≤ 1 * ‖x - xStar‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
        _ = ‖x - xStar‖ := one_mul _)
  refine ⟨(mem_localQuadPointRegion_iff).mpr (hle_self.trans_lt hx_lt), hquad_le, hle_self,
    fun hne ↦ ?_⟩
  have hnx_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hstrict1 : ‖newtonNext f x - xStar‖ < (3 * M / (2 * ν)) * ‖x - xStar‖ ^ 2 :=
    hnorm_bound.trans_lt (by
      calc ‖resolventCLM (gradHessian f x) 0‖ * ((M / 2 : ℝ) * ‖x - xStar‖ ^ 2)
          < (3 / ν) * ((M / 2 : ℝ) * ‖x - xStar‖ ^ 2) :=
            mul_lt_mul_of_pos_right hres_lt (by positivity)
        _ = (3 * M / (2 * ν)) * ‖x - xStar‖ ^ 2 := by ring)
  have hfac_lt : (3 * M / (2 * ν)) * ‖x - xStar‖ < 1 :=
    (mul_lt_mul_of_pos_left hx_lt (by positivity : 0 < 3 * M / (2 * ν))).trans_eq
      (by field_simp [hM.ne', hν.ne'])
  refine ⟨hstrict1, ?_⟩
  calc (3 * M / (2 * ν)) * ‖x - xStar‖ ^ 2
      = ((3 * M / (2 * ν)) * ‖x - xStar‖) * ‖x - xStar‖ := by ring
    _ < 1 * ‖x - xStar‖ := mul_lt_mul_of_pos_right hfac_lt hnx_pos
    _ = ‖x - xStar‖ := one_mul _

/-- Pointwise Newton local quadratic convergence (`\label{lem.quadratic point}`,
`\label{eq.quadratic convergence}` repaired): if `z₀ ∈ localQuadPointRegion M xStar ν`, then for all
`i : ℕ`, `newtonSeq f z₀ i ∈ localQuadPointRegion M xStar ν`,
`‖z_{i+1} - x^*‖ ≤ (3 M / (2 ν)) ‖z_i - x^*‖^2 ≤ ‖z_i - x^*‖`, and strict inequalities hold
whenever `z_i ≠ x^*`. -/
theorem newtonSeq_mem_localQuadPointRegion_and_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {M ν : ℝ}
    {xStar z₀ : EuclideanSpace ℝ (Fin n)} (hf : HasLipschitzHessian f M)
    (hlsc : IsLocalStronglyConvex f xStar ν) (hz₀ : z₀ ∈ localQuadPointRegion M xStar ν) :
    ∀ i : ℕ,
      newtonSeq f z₀ i ∈ localQuadPointRegion M xStar ν ∧
      ‖newtonSeq f z₀ (i + 1) - xStar‖ ≤
        (3 * M / (2 * ν)) * ‖newtonSeq f z₀ i - xStar‖ ^ 2 ∧
      ‖newtonSeq f z₀ (i + 1) - xStar‖ ≤ ‖newtonSeq f z₀ i - xStar‖ ∧
      (newtonSeq f z₀ i ≠ xStar →
        ‖newtonSeq f z₀ (i + 1) - xStar‖ <
          (3 * M / (2 * ν)) * ‖newtonSeq f z₀ i - xStar‖ ^ 2 ∧
        (3 * M / (2 * ν)) * ‖newtonSeq f z₀ i - xStar‖ ^ 2 < ‖newtonSeq f z₀ i - xStar‖) := by
  have hmem_all : ∀ i : ℕ, newtonSeq f z₀ i ∈ localQuadPointRegion M xStar ν := fun i ↦ by
    induction i with
    | zero => simpa using hz₀
    | succ k ih =>
      rw [newtonSeq_succ]; exact (newtonNext_mem_localQuadPointRegion_and_le hf hlsc ih).1
  intro i
  have hstep := newtonNext_mem_localQuadPointRegion_and_le hf hlsc (hmem_all i)
  rw [← newtonSeq_succ] at hstep
  exact ⟨hmem_all i, hstep.2⟩

/-- Convergence of the Newton sequence `newtonSeq f z₀` to `xStar` when initialized inside
`localQuadPointRegion M xStar ν`. -/
theorem newtonSeq_tendsto_xStar {f : EuclideanSpace ℝ (Fin n) → ℝ} {M ν : ℝ}
    {xStar z₀ : EuclideanSpace ℝ (Fin n)} (hf : HasLipschitzHessian f M)
    (hlsc : IsLocalStronglyConvex f xStar ν) (hz₀ : z₀ ∈ localQuadPointRegion M xStar ν) :
    Tendsto (newtonSeq f z₀) atTop (𝓝 xStar) := by
  have hM := hf.M_pos; have hν := hlsc.nu_pos
  have hseq := newtonSeq_mem_localQuadPointRegion_and_le hf hlsc hz₀
  let R₀ : ℝ := ‖z₀ - xStar‖; let q : ℝ := (3 * M / (2 * ν)) * R₀
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    have hz_lt : R₀ < 2 * ν / (3 * M) := (mem_localQuadPointRegion_iff).mp hz₀
    exact (mul_lt_mul_of_pos_left hz_lt (by positivity : 0 < 3 * M / (2 * ν))).trans_eq
      (by field_simp [hM.ne', hν.ne'])
  have hR_le_R0 : ∀ i : ℕ, ‖newtonSeq f z₀ i - xStar‖ ≤ R₀ := fun i ↦ by
    induction i with
    | zero => simp [R₀]
    | succ k ih => exact (hseq k).2.2.1.trans ih
  have hR_geom : ∀ i : ℕ, ‖newtonSeq f z₀ i - xStar‖ ≤ q ^ i * R₀ := fun i ↦ by
    induction i with
    | zero => simp [R₀]
    | succ k ih =>
      have hk_le : (3 * M / (2 * ν)) * ‖newtonSeq f z₀ k - xStar‖ ≤ q :=
        mul_le_mul_of_nonneg_left (hR_le_R0 k) (by positivity)
      calc ‖newtonSeq f z₀ (k + 1) - xStar‖
          ≤ (3 * M / (2 * ν)) * ‖newtonSeq f z₀ k - xStar‖ ^ 2 := (hseq k).2.1
        _ = ((3 * M / (2 * ν)) * ‖newtonSeq f z₀ k - xStar‖) *
            ‖newtonSeq f z₀ k - xStar‖ := by ring
        _ ≤ q * (q ^ k * R₀) := mul_le_mul hk_le ih (norm_nonneg _) hq_nn
        _ = q ^ (k + 1) * R₀ := by rw [pow_succ']; ring
  have htend_geom : Tendsto (fun i : ℕ ↦ q ^ i * R₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const R₀
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hR_geom htend_geom)

end QuadraticPoint

/-! ### Section 6: Gradient-Wise Quadratic Convergence of Newton's Method -/

section QuadraticGradient

variable {n : ℕ}

/-- Single-step gradient quadratic contraction on `\mathcal{LQ}_g`. -/
theorem newtonNext_mem_localQuadGradRegion_and_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {M ν : ℝ}
    {xStar x : EuclideanSpace ℝ (Fin n)} (hf : HasLipschitzHessian f M)
    (hlsc : IsLocalStronglyConvex f xStar ν) (hx : x ∈ localQuadGradRegion f M xStar ν) :
    newtonNext f x ∈ localQuadGradRegion f M xStar ν ∧
      ‖∇ f (newtonNext f x)‖ ≤ (9 * M / (2 * ν ^ 2)) * ‖∇ f x‖ ^ 2 ∧
      ‖∇ f (newtonNext f x)‖ ≤ ‖∇ f x‖ ∧
      (∇ f x ≠ 0 →
        ‖∇ f (newtonNext f x)‖ < (9 * M / (2 * ν ^ 2)) * ‖∇ f x‖ ^ 2 ∧
        (9 * M / (2 * ν ^ 2)) * ‖∇ f x‖ ^ 2 < ‖∇ f x‖) := by
  have hM := hf.M_pos; have hν := hlsc.nu_pos
  have hx_pt : x ∈ localQuadPointRegion M xStar ν :=
    mem_localQuadPointRegion_of_mem_localQuadGradRegion hx
  have hpt := newtonNext_mem_localQuadPointRegion_and_le hf hlsc hx_pt
  have hlow := hessian_lower_of_mem_localQuadPointRegion hf hlsc hx_pt
  have hres_lt : ‖resolventCLM (gradHessian f x) 0‖ < 3 / ν := hlow.2.2.2.2.1
  have hstep_norm : ‖newtonNext f x - x‖ ≤ ‖resolventCLM (gradHessian f x) 0‖ * ‖∇ f x‖ := by
    rw [newtonNext_sub_self, norm_neg]; exact ContinuousLinearMap.le_opNorm _ _
  have htay : ‖∇ f (newtonNext f x)‖ ≤ (M / 2 : ℝ) * ‖newtonNext f x - x‖ ^ 2 := by
    have h1 := lipschitz_first_order_exp hf x (newtonNext f x)
    rwa [newtonNext_spec hlow.2.2.1, sub_neg_eq_add, sub_add_cancel] at h1
  have hnorm_bound : ‖∇ f (newtonNext f x)‖ ≤
      (M / 2 : ℝ) * ‖resolventCLM (gradHessian f x) 0‖ ^ 2 * ‖∇ f x‖ ^ 2 := by
    have hsq : ‖newtonNext f x - x‖ ^ 2 ≤ (‖resolventCLM (gradHessian f x) 0‖ * ‖∇ f x‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (newtonNext f x - x)]) hstep_norm
    refine htay.trans ?_
    calc (M / 2 : ℝ) * ‖newtonNext f x - x‖ ^ 2
        ≤ (M / 2 : ℝ) * (‖resolventCLM (gradHessian f x) 0‖ * ‖∇ f x‖) ^ 2 := by gcongr
      _ = (M / 2 : ℝ) * ‖resolventCLM (gradHessian f x) 0‖ ^ 2 * ‖∇ f x‖ ^ 2 := by ring
  have hres_sq_lt : ‖resolventCLM (gradHessian f x) 0‖ ^ 2 < (3 / ν) ^ 2 := by
    simpa [pow_two] using mul_self_lt_mul_self (norm_nonneg _) hres_lt
  have hgrad_le : ‖∇ f (newtonNext f x)‖ ≤ (9 * M / (2 * ν ^ 2)) * ‖∇ f x‖ ^ 2 := by
    have h1 : (M / 2 : ℝ) * ‖resolventCLM (gradHessian f x) 0‖ ^ 2 * ‖∇ f x‖ ^ 2 ≤
        (M / 2 : ℝ) * (3 / ν) ^ 2 * ‖∇ f x‖ ^ 2 := by gcongr
    exact (hnorm_bound.trans h1).trans_eq (by ring)
  have hxg : ‖∇ f x‖ < 2 * ν ^ 2 / (9 * M) := ((mem_localQuadGradRegion_iff).mp hx).2
  have hfac : (9 * M / (2 * ν ^ 2)) * ‖∇ f x‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hxg.le (by positivity : 0 ≤ 9 * M / (2 * ν ^ 2))).trans_eq
      (by field_simp [hM.ne', hν.ne'])
  have hle_self : ‖∇ f (newtonNext f x)‖ ≤ ‖∇ f x‖ :=
    hgrad_le.trans (by
      calc (9 * M / (2 * ν ^ 2)) * ‖∇ f x‖ ^ 2
          = ((9 * M / (2 * ν ^ 2)) * ‖∇ f x‖) * ‖∇ f x‖ := by ring
        _ ≤ 1 * ‖∇ f x‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
        _ = ‖∇ f x‖ := one_mul _)
  have hmem : newtonNext f x ∈ localQuadGradRegion f M xStar ν :=
    (mem_localQuadGradRegion_iff).mpr
      ⟨(mem_localQuadPointRegion_iff).mp hpt.1, hle_self.trans_lt hxg⟩
  refine ⟨hmem, hgrad_le, hle_self, fun hgne ↦ ?_⟩
  have hg_pos : 0 < ‖∇ f x‖ := norm_pos_iff.mpr hgne
  have hstrict1 : ‖∇ f (newtonNext f x)‖ < (9 * M / (2 * ν ^ 2)) * ‖∇ f x‖ ^ 2 := by
    refine hnorm_bound.trans_lt ?_
    have h1 : (M / 2 : ℝ) * ‖resolventCLM (gradHessian f x) 0‖ ^ 2 < (M / 2 : ℝ) * (3 / ν) ^ 2 :=
      mul_lt_mul_of_pos_left hres_sq_lt (by positivity)
    calc (M / 2 : ℝ) * ‖resolventCLM (gradHessian f x) 0‖ ^ 2 * ‖∇ f x‖ ^ 2
        < (M / 2 : ℝ) * (3 / ν) ^ 2 * ‖∇ f x‖ ^ 2 :=
          mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hg_pos)
      _ = (9 * M / (2 * ν ^ 2)) * ‖∇ f x‖ ^ 2 := by ring
  have hfac_lt : (9 * M / (2 * ν ^ 2)) * ‖∇ f x‖ < 1 :=
    (mul_lt_mul_of_pos_left hxg (by positivity : 0 < 9 * M / (2 * ν ^ 2))).trans_eq
      (by field_simp [hM.ne', hν.ne'])
  refine ⟨hstrict1, ?_⟩
  calc (9 * M / (2 * ν ^ 2)) * ‖∇ f x‖ ^ 2
      = ((9 * M / (2 * ν ^ 2)) * ‖∇ f x‖) * ‖∇ f x‖ := by ring
    _ < 1 * ‖∇ f x‖ := mul_lt_mul_of_pos_right hfac_lt hg_pos
    _ = ‖∇ f x‖ := one_mul _

/-- Gradient-wise Newton local quadratic convergence (`\label{lem.quadratic gradient}`,
`\label{eq.quadratic convergence gradient}` repaired): if `z₀ ∈ localQuadGradRegion f M xStar ν`,
then for all `i : ℕ`, `newtonSeq f z₀ i ∈ localQuadGradRegion f M xStar ν`,
`‖∇ f (z_{i+1})‖ ≤ (9 M / (2 ν^2)) ‖∇ f (z_i)‖^2 ≤ ‖∇ f (z_i)‖`, and strict inequalities hold
whenever `∇ f (z_i) ≠ 0`. -/
theorem newtonSeq_mem_localQuadGradRegion_and_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {M ν : ℝ}
    {xStar z₀ : EuclideanSpace ℝ (Fin n)} (hf : HasLipschitzHessian f M)
    (hlsc : IsLocalStronglyConvex f xStar ν) (hz₀ : z₀ ∈ localQuadGradRegion f M xStar ν) :
    ∀ i : ℕ,
      newtonSeq f z₀ i ∈ localQuadGradRegion f M xStar ν ∧
      ‖∇ f (newtonSeq f z₀ (i + 1))‖ ≤
        (9 * M / (2 * ν ^ 2)) * ‖∇ f (newtonSeq f z₀ i)‖ ^ 2 ∧
      ‖∇ f (newtonSeq f z₀ (i + 1))‖ ≤ ‖∇ f (newtonSeq f z₀ i)‖ ∧
      (∇ f (newtonSeq f z₀ i) ≠ 0 →
        ‖∇ f (newtonSeq f z₀ (i + 1))‖ <
          (9 * M / (2 * ν ^ 2)) * ‖∇ f (newtonSeq f z₀ i)‖ ^ 2 ∧
        (9 * M / (2 * ν ^ 2)) * ‖∇ f (newtonSeq f z₀ i)‖ ^ 2 < ‖∇ f (newtonSeq f z₀ i)‖) := by
  have hmem_all : ∀ i : ℕ, newtonSeq f z₀ i ∈ localQuadGradRegion f M xStar ν := fun i ↦ by
    induction i with
    | zero => simpa using hz₀
    | succ k ih =>
      rw [newtonSeq_succ]; exact (newtonNext_mem_localQuadGradRegion_and_le hf hlsc ih).1
  intro i
  have hstep := newtonNext_mem_localQuadGradRegion_and_le hf hlsc (hmem_all i)
  rw [← newtonSeq_succ] at hstep
  exact ⟨hmem_all i, hstep.2⟩

end QuadraticGradient

/-! ### Section 7: Newton Iteration Complexity -/

section NewtonComplexity

variable {n : ℕ}

/-- Quadratic gradient convergence constant `C(M, ν) = 9 * M / (2 * ν ^ 2)`. -/
noncomputable def newtonQuadConst (M ν : ℝ) : ℝ := 9 * M / (2 * ν ^ 2)

lemma newtonQuadConst_def (M ν : ℝ) : newtonQuadConst M ν = 9 * M / (2 * ν ^ 2) := rfl

lemma newtonQuadConst_pos {M ν : ℝ} (hM : 0 < M) (hν : 0 < ν) : 0 < newtonQuadConst M ν := by
  rw [newtonQuadConst_def]; positivity

private lemma quadratic_recurrence_bound {a : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hrec : ∀ i, a (i + 1) ≤ C * (a i) ^ 2) (k : ℕ) (hk : ∀ j < k, 0 ≤ a j) :
    a k ≤ (C * a 0) ^ (2 ^ k) / C := by
  have hmul : C * a k ≤ (C * a 0) ^ (2 ^ k) := by
    induction k with
    | zero => simp
    | succ m ih =>
      have ham_nn : 0 ≤ a m := hk m (Nat.lt_succ_self m)
      have hCm_nn : 0 ≤ C * a m := mul_nonneg hC.le ham_nn
      have hih : C * a m ≤ (C * a 0) ^ (2 ^ m) := ih fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
      have hsq : (C * a m) ^ 2 ≤ ((C * a 0) ^ (2 ^ m)) ^ 2 :=
        sq_le_sq' (by linarith [hCm_nn]) hih
      calc C * a (m + 1) ≤ C * (C * (a m) ^ 2) := mul_le_mul_of_nonneg_left (hrec m) hC.le
        _ = (C * a m) ^ 2 := by ring
        _ ≤ ((C * a 0) ^ (2 ^ m)) ^ 2 := hsq
        _ = (C * a 0) ^ (2 ^ (m + 1)) := by rw [← pow_mul, ← pow_succ]
  exact (le_div_iff₀ hC).mpr (by linarith)

/-- Contraction ratio `η₀ = ‖∇ f z₀‖ * newtonQuadConst M ν < 1` on `localQuadGradRegion`. -/
theorem norm_grad_mul_newtonQuadConst_lt_one {f : EuclideanSpace ℝ (Fin n) → ℝ} {M ν : ℝ}
    {xStar z₀ : EuclideanSpace ℝ (Fin n)} (hf : HasLipschitzHessian f M)
    (hlsc : IsLocalStronglyConvex f xStar ν) (hz₀ : z₀ ∈ localQuadGradRegion f M xStar ν) :
    ‖∇ f z₀‖ * newtonQuadConst M ν < 1 := by
  have hM := hf.M_pos; have hν := hlsc.nu_pos
  have hxg : ‖∇ f z₀‖ < 2 * ν ^ 2 / (9 * M) := ((mem_localQuadGradRegion_iff).mp hz₀).2
  refine (mul_lt_mul_of_pos_right hxg (newtonQuadConst_pos hM hν)).trans_eq ?_
  rw [newtonQuadConst_def]; field_simp [hM.ne', hν.ne']

/-- Explicit double-exponential gradient norm bound along the Newton sequence initialized in
`localQuadGradRegion f M xStar ν`:
`‖∇ f (newtonSeq f z₀ i)‖ ≤ (‖∇ f z₀‖ * newtonQuadConst M ν) ^ (2 ^ i) / newtonQuadConst M ν`. -/
theorem newtonSeq_norm_grad_le_pow_two_pow {f : EuclideanSpace ℝ (Fin n) → ℝ} {M ν : ℝ}
    {xStar z₀ : EuclideanSpace ℝ (Fin n)} (hf : HasLipschitzHessian f M)
    (hlsc : IsLocalStronglyConvex f xStar ν) (hz₀ : z₀ ∈ localQuadGradRegion f M xStar ν)
    (i : ℕ) :
    ‖∇ f (newtonSeq f z₀ i)‖ ≤
      (‖∇ f z₀‖ * newtonQuadConst M ν) ^ (2 ^ i) / newtonQuadConst M ν := by
  have hC := newtonQuadConst_pos hf.M_pos hlsc.nu_pos
  have hseq := newtonSeq_mem_localQuadGradRegion_and_le hf hlsc hz₀
  have hrec : ∀ k, ‖∇ f (newtonSeq f z₀ (k + 1))‖ ≤
      newtonQuadConst M ν * ‖∇ f (newtonSeq f z₀ k)‖ ^ 2 := fun k ↦ by
    rw [newtonQuadConst_def]; exact (hseq k).2.1
  simpa [mul_comm] using
    quadratic_recurrence_bound (a := fun k ↦ ‖∇ f (newtonSeq f z₀ k)‖)
      hC hrec i (fun _ _ ↦ norm_nonneg _)

/-- Newton iteration complexity: under `HasLipschitzHessian f M`,
`IsLocalStronglyConvex f xStar ν`, `0 < epsG < 1 / newtonQuadConst M ν`, and
`z₀ ∈ localQuadGradRegion f M xStar ν`, letting `η₀ = ‖∇ f z₀‖ * newtonQuadConst M ν`, we have
`η₀ < 1`, `‖∇ f (newtonSeq f z₀ i)‖ ≤ η₀ ^ (2 ^ i) / newtonQuadConst M ν` for all `i`, and
`‖∇ f (newtonSeq f z₀ i)‖ ≤ epsG` whenever
`Nat.ceil (Real.logb 2 (Real.log (1 / (newtonQuadConst M ν * epsG)) / Real.log (1 / η₀))) ≤ i`
(including the degenerate case `η₀ = 0`, where `Real.log (1 / 0) = 0` gives threshold `0`). -/
theorem newtonSeq_norm_grad_le_of_ge {f : EuclideanSpace ℝ (Fin n) → ℝ} {M ν epsG : ℝ}
    {xStar z₀ : EuclideanSpace ℝ (Fin n)} (hf : HasLipschitzHessian f M)
    (hlsc : IsLocalStronglyConvex f xStar ν) (heps_pos : 0 < epsG)
    (heps_lt : epsG < 1 / newtonQuadConst M ν) (hz₀ : z₀ ∈ localQuadGradRegion f M xStar ν) :
    let η₀ := ‖∇ f z₀‖ * newtonQuadConst M ν
    η₀ < 1 ∧
      (∀ i : ℕ, ‖∇ f (newtonSeq f z₀ i)‖ ≤ η₀ ^ (2 ^ i) / newtonQuadConst M ν) ∧
      ∀ i : ℕ,
        Nat.ceil (Real.logb 2
          (Real.log (1 / (newtonQuadConst M ν * epsG)) / Real.log (1 / η₀))) ≤ i →
        ‖∇ f (newtonSeq f z₀ i)‖ ≤ epsG := by
  intro η₀
  have hC := newtonQuadConst_pos hf.M_pos hlsc.nu_pos
  have hη_lt : η₀ < 1 := norm_grad_mul_newtonQuadConst_lt_one hf hlsc hz₀
  have hpow := newtonSeq_norm_grad_le_pow_two_pow hf hlsc hz₀
  refine ⟨hη_lt, hpow, fun i hi ↦ ?_⟩
  rcases eq_or_lt_of_le (mul_nonneg (norm_nonneg (∇ f z₀)) hC.le) with hη0 | hη_pos
  · have h0 : η₀ ^ (2 ^ i) = 0 := by
      rw [show η₀ = 0 from hη0.symm]; exact zero_pow (pow_ne_zero i two_ne_zero)
    exact (hpow i).trans (by rw [h0, zero_div]; exact heps_pos.le)
  · have hCeps_pos : 0 < newtonQuadConst M ν * epsG := mul_pos hC heps_pos
    have hCeps_lt : newtonQuadConst M ν * epsG < 1 := (lt_div_iff₀' hC).mp heps_lt
    have hnum_pos := Real.log_pos (one_lt_one_div hCeps_pos hCeps_lt)
    have hden_pos := Real.log_pos (one_lt_one_div hη_pos hη_lt)
    let T : ℝ := Real.log (1 / (newtonQuadConst M ν * epsG)) / Real.log (1 / η₀)
    have h2i_ge : T ≤ ((2 ^ i : ℕ) : ℝ) := by
      have hlog_le : Real.logb 2 T ≤ (i : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hi)
      calc T = (2 : ℝ) ^ Real.logb 2 T :=
            (Real.rpow_logb (by norm_num) (by norm_num) (div_pos hnum_pos hden_pos)).symm
        _ ≤ (2 : ℝ) ^ (i : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
        _ = ((2 ^ i : ℕ) : ℝ) := by simp [Real.rpow_natCast]
    have hlog_cmp : Real.log (1 / (newtonQuadConst M ν * epsG)) ≤ Real.log (1 / η₀ ^ (2 ^ i)) := by
      dsimp only [T] at h2i_ge
      refine ((div_le_iff₀ hden_pos).mp h2i_ge).trans_eq ?_
      rw [one_div, Real.log_inv, one_div, Real.log_inv, Real.log_pow]; ring
    have hinv_le := (Real.log_le_log_iff (one_div_pos.mpr hCeps_pos)
      (one_div_pos.mpr (pow_pos hη_pos _))).mp hlog_cmp
    have hpow_le := (one_div_le_one_div hCeps_pos (pow_pos hη_pos _)).mp hinv_le
    exact (hpow i).trans ((div_le_iff₀' hC).mpr hpow_le)

end NewtonComplexity

/-! ### Section 8: Appendix B Lemma (`lem.loglog vs log`) -/

section LogLogVsLog

private lemma negMulLog_le_inv_exp_one {x : ℝ} (hx : 0 ≤ x) :
    Real.negMulLog x ≤ 1 / Real.exp 1 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.negMulLog_zero]
    positivity
  · have harg : 0 < (x * Real.exp 1)⁻¹ := inv_pos.mpr (mul_pos hx_pos (Real.exp_pos 1))
    have hlog := Real.log_le_sub_one_of_pos harg
    rw [Real.log_inv, Real.log_mul hx_pos.ne' (Real.exp_ne_zero 1), Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
    have hrhs : x * ((x * Real.exp 1)⁻¹ - 1) = 1 / Real.exp 1 - x := by
      field_simp [hx_pos.ne', Real.exp_ne_zero 1]
    rw [hrhs] at hmul
    rw [Real.negMulLog_def]
    linarith

private lemma monotoneOn_negMulLog_Icc :
    MonotoneOn Real.negMulLog (Icc 0 (1 / Real.exp 1)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / Real.exp 1))
    Real.continuous_negMulLog.continuousOn ?_ fun x hx ↦ ?_
  · rw [interior_Icc]
    exact Real.differentiableOn_negMulLog.mono fun x hxmem ↦ by
      simp only [mem_compl_iff, mem_singleton_iff]
      exact hxmem.1.ne'
  · rw [interior_Icc] at hx
    have hx_pos : 0 < x := hx.1
    rw [Real.deriv_negMulLog hx_pos.ne']
    have hlog : Real.log x ≤ -1 := by
      have hle : Real.log x ≤ Real.log (1 / Real.exp 1) :=
        Real.log_le_log hx_pos hx.2.le
      simpa [Real.log_inv] using hle
    linarith

/-- Appendix B recurrence bound: given `C > 0`, a recurrence
`a (i + 1) ≤ C * (a i) ^ 2` with `0 < C * a 0 < 1`, and `0 < eps ≤ epsStar` where
`epsStar = (1 / C) * ((C * a 0) * Real.log (1 / (C * a 0))) ^ 2`, there exists an index
`i ≤ Nat.ceil (Real.logb 2 (a 0 / eps))` such that `a i ≤ eps`. Note that `0 ≤ a i` is not
assumed for all `i`, because all iterates strictly before hitting `≤ eps` satisfy `a j > eps > 0`.
-/
theorem loglog_vs_log_exists {a : ℕ → ℝ} {C eps : ℝ} (hC : 0 < C)
    (hrec : ∀ i, a (i + 1) ≤ C * (a i) ^ 2)
    (heta0_pos : 0 < C * a 0) (heta0_lt : C * a 0 < 1)
    (heps_pos : 0 < eps)
    (heps_le : eps ≤ (1 / C) * ((C * a 0) * Real.log (1 / (C * a 0))) ^ 2) :
    ∃ i : ℕ, i ≤ Nat.ceil (Real.logb 2 (a 0 / eps)) ∧ a i ≤ eps := by
  let η₀ : ℝ := C * a 0; let w : ℝ := C * eps; let K : ℝ := η₀ * Real.log (1 / η₀)
  let N : ℕ := Nat.ceil (Real.logb 2 (a 0 / eps))
  have ha0_pos : 0 < a 0 := (mul_pos_iff_of_pos_left hC).mp heta0_pos
  have hw_pos : 0 < w := mul_pos hC heps_pos
  have hlog_η₀_pos := Real.log_pos (one_lt_one_div heta0_pos heta0_lt)
  have hK_pos : 0 < K := mul_pos heta0_pos hlog_η₀_pos
  have hK_le : K ≤ 1 / Real.exp 1 := by
    rw [show K = Real.negMulLog η₀ by simp [K, Real.negMulLog_def, Real.log_inv]]
    exact negMulLog_le_inv_exp_one heta0_pos.le
  have hexp_gt_two : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hinv_exp_lt_one : 1 / Real.exp 1 < 1 := (div_lt_one (Real.exp_pos 1)).mpr (by linarith)
  have hw_le_K2 : w ≤ K ^ 2 := by
    refine (mul_le_mul_of_nonneg_left heps_le hC.le).trans_eq ?_
    dsimp only [K, η₀]; field_simp [hC.ne']
  have hK2_lt_inv_exp : K ^ 2 < 1 / Real.exp 1 := by
    have hK2_le : K ^ 2 ≤ (1 / Real.exp 1) ^ 2 := sq_le_sq' (by linarith) hK_le
    have h1 : (1 / Real.exp 1) ^ 2 < 1 / Real.exp 1 := by
      calc (1 / Real.exp 1) ^ 2 = (1 / Real.exp 1) * (1 / Real.exp 1) := by ring
        _ < (1 / Real.exp 1) * 1 :=
            mul_lt_mul_of_pos_left hinv_exp_lt_one (one_div_pos.mpr (Real.exp_pos 1))
        _ = 1 / Real.exp 1 := mul_one _
    exact hK2_le.trans_lt h1
  have hw_negmul_le : w * Real.log (1 / w) ≤ K ^ 2 * Real.log (1 / K ^ 2) := by
    have hmono := monotoneOn_negMulLog_Icc ⟨hw_pos.le, hw_le_K2.trans hK2_lt_inv_exp.le⟩
      ⟨sq_nonneg K, hK2_lt_inv_exp.le⟩ hw_le_K2
    simpa [Real.negMulLog_def, Real.log_inv] using hmono
  have hK2_log_eq : K ^ 2 * Real.log (1 / K ^ 2) = 2 * K * Real.negMulLog K := by
    rw [Real.negMulLog_def, one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  have hw_lt_K : w * Real.log (1 / w) < K := by
    calc w * Real.log (1 / w) ≤ K ^ 2 * Real.log (1 / K ^ 2) := hw_negmul_le
      _ = 2 * K * Real.negMulLog K := hK2_log_eq
      _ ≤ 2 * K * (1 / Real.exp 1) :=
          mul_le_mul_of_nonneg_left (negMulLog_le_inv_exp_one hK_pos.le) (by positivity)
      _ = (2 / Real.exp 1) * K := by ring
      _ < 1 * K := mul_lt_mul_of_pos_right ((div_lt_one (Real.exp_pos 1)).mpr hexp_gt_two) hK_pos
      _ = K := one_mul K
  have hratio_lt : Real.log (1 / w) / Real.log (1 / η₀) < a 0 / eps := by
    have hdiv : Real.log (1 / w) / Real.log (1 / η₀) < η₀ / w := by
      rw [div_lt_div_iff₀ hlog_η₀_pos hw_pos]
      calc Real.log (1 / w) * w = w * Real.log (1 / w) := mul_comm _ _
        _ < K := hw_lt_K
        _ = η₀ * Real.log (1 / η₀) := rfl
    refine hdiv.trans_eq ?_; dsimp only [η₀, w]; field_simp [hC.ne']
  have h2N_ge : a 0 / eps ≤ ((2 ^ N : ℕ) : ℝ) := by
    calc a 0 / eps = (2 : ℝ) ^ Real.logb 2 (a 0 / eps) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (div_pos ha0_pos heps_pos)).symm
      _ ≤ (2 : ℝ) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = ((2 ^ N : ℕ) : ℝ) := by simp [Real.rpow_natCast]
  have hlog_pow : Real.log (1 / w) < Real.log (1 / η₀ ^ (2 ^ N)) := by
    refine ((div_lt_iff₀ hlog_η₀_pos).mp (hratio_lt.trans_le h2N_ge)).trans_eq ?_
    rw [one_div, Real.log_inv, one_div, Real.log_inv, Real.log_pow]; ring
  have hinv_lt := (Real.log_lt_log_iff (one_div_pos.mpr hw_pos)
    (one_div_pos.mpr (pow_pos heta0_pos _))).mp hlog_pow
  have hbound_eps : η₀ ^ (2 ^ N) / C < eps :=
    (div_lt_iff₀' hC).mpr ((one_div_lt_one_div hw_pos (pow_pos heta0_pos _)).mp hinv_lt)
  by_contra hnot; push Not at hnot
  have haN := quadratic_recurrence_bound hC hrec N fun j hj ↦ (heps_pos.trans (hnot j hj.le)).le
  exact absurd (hnot N le_rfl) (not_lt.mpr (haN.trans_lt hbound_eps).le)

/-- Minimum-index form of Appendix B:
`sInf {i : ℕ | a i ≤ eps} ≤ Nat.ceil (Real.logb 2 (a 0 / eps))` and the stopping index
achieves `a (sInf {i : ℕ | a i ≤ eps}) ≤ eps`. -/
theorem loglog_vs_log_sInf_le {a : ℕ → ℝ} {C eps : ℝ} (hC : 0 < C)
    (hrec : ∀ i, a (i + 1) ≤ C * (a i) ^ 2)
    (heta0_pos : 0 < C * a 0) (heta0_lt : C * a 0 < 1)
    (heps_pos : 0 < eps)
    (heps_le : eps ≤ (1 / C) * ((C * a 0) * Real.log (1 / (C * a 0))) ^ 2) :
    sInf {i : ℕ | a i ≤ eps} ≤ Nat.ceil (Real.logb 2 (a 0 / eps)) ∧
      a (sInf {i : ℕ | a i ≤ eps}) ≤ eps := by
  obtain ⟨i, hi_le, hi_a⟩ := loglog_vs_log_exists hC hrec heta0_pos heta0_lt heps_pos heps_le
  exact ⟨(Nat.sInf_le hi_a).trans hi_le, Nat.sInf_mem (s := {j : ℕ | a j ≤ eps}) ⟨i, hi_a⟩⟩

end LogLogVsLog

/-! ### Section 9: Non-Degenerate `EuclideanSpace ℝ (Fin 2)` Witness -/

section Witness

/-- Non-degenerate `EuclideanSpace ℝ (Fin 2)` witness for the local Newton convergence region:
for `f x = (1 / 2) * ‖x‖ ^ 2`, `xStar = 0`, `M = 1`, `ν = 1`, and
`z₀ = EuclideanSpace.single 0 (1 / 10)`, we have `HasLipschitzHessian f 1`,
`IsLocalStronglyConvex f 0 1`, `z₀ ≠ 0`, `∇ f z₀ ≠ 0`,
`z₀ ∈ localQuadGradRegion f 1 0 1`, and `newtonNext f z₀ = 0`. -/
theorem newtonRegion_finTwo_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 10 : ℝ)
    HasLipschitzHessian f 1 ∧ IsLocalStronglyConvex f 0 1 ∧ z₀ ≠ 0 ∧ ∇ f z₀ ≠ 0 ∧
      z₀ ∈ localQuadGradRegion f 1 0 1 ∧ newtonNext f z₀ = 0 := by
  intro f z₀
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ f x = x := fun x ↦ by
    have hfd : HasGradientAt f x x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v; simp [innerSL_apply_apply]
    exact hfd.gradient
  have hhess : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradHessian f x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fun x ↦ by
    have hfd : HasFDerivAt (∇ f) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
      rw [show ∇ f = id from funext hgrad]; exact hasFDerivAt_id x
    exact gradHessian_eq_of_hasFDerivAt hfd
  have hf_cd : ContDiff ℝ 2 f := by simpa [f] using contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have hf_lip : HasLipschitzHessian f 1 := by
    refine (hasLipschitzHessian_iff f 1).mpr ⟨one_pos, hf_cd, fun x y ↦ ?_⟩
    rw [hhess x, hhess y, sub_self, norm_zero]; positivity
  have hf_lsc : IsLocalStronglyConvex f 0 1 := by
    refine isLocalStronglyConvex_of_forall_hessian_lower hf_cd one_pos (hgrad 0) fun x v ↦ ?_
    rw [hhess x, ContinuousLinearMap.id_apply, one_mul, real_inner_self_eq_norm_sq]
  have hz₀_norm : ‖z₀‖ = 1 / 10 := by simp [z₀]
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz₀_norm; norm_num at hz₀_norm
  have hmem : z₀ ∈ localQuadGradRegion f 1 0 1 := by
    rw [mem_localQuadGradRegion_iff, sub_zero, hgrad z₀, hz₀_norm]
    constructor <;> norm_num
  have hnext : newtonNext f z₀ = 0 := by
    have hu : IsUnit (gradHessian f z₀) := by rw [hhess z₀]; exact isUnit_one
    have hspec := newtonNext_spec hu
    rw [hhess z₀, ContinuousLinearMap.id_apply, hgrad z₀] at hspec
    calc newtonNext f z₀ = (newtonNext f z₀ - z₀) + z₀ := by abel
      _ = -z₀ + z₀ := by rw [hspec]
      _ = 0 := neg_add_cancel z₀
  exact ⟨hf_lip, hf_lsc, hz₀_ne, by rw [hgrad z₀]; exact hz₀_ne, hmem, hnext⟩

end Witness

end Papers.arxiv_2511_00680
