module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tony Wong, Colin B. Macdonald, Byungjoon
   Lee, "The Closest Point Method for Surface PDEs with General Boundary Conditions",
   arXiv:2511.17820v2, https://arxiv.org/abs/2511.17820v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17820.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Boundary Extrapolation Theory for the Closest Point Method

Formalization of Section 2.1 of Wong, Macdonald, and Lee (`arXiv:2511.17820`), establishing the
normal/co-normal span lemma (`lem:span`), the directional derivative identity at boundary closest
points (`lem:ihn_BC`), the central-difference Taylor error estimates for the extrapolation formula
(`thm:BCext`), and sharp half-plane witnesses illustrating the distinction between the `O(h³)`
extrapolation residual and the `O(h²)` co-normal boundary derivative accuracy.

## Main declarations

- `Papers.«arxiv-2511.17820».normal_coNormal_span_of_orth_tangent`: Orthonormal frame expansion
  showing that any vector orthogonal to `T` lies in `span {N, n}`.
- `Papers.«arxiv-2511.17820».sub_closestPoint_orth_boundary_tangent`: First-order optimality
  orthogonality `⟨γ'(t₀), x - cp(x)⟩ = 0` along a boundary curve.
- `Papers.«arxiv-2511.17820».sub_closestPoint_mem_span_normal_coNormal`: Lemma 1 (`lem:span`),
  showing `x - cp(x) ∈ span {N(cp(x)), n(cp(x))}` for `x ∈ E(S)`.
- `Papers.«arxiv-2511.17820».directionalDeriv_normal_eq_zero_of_cpExtension`: Continuity of
  normal constancy up to `dS` from interior surface points.
- `Papers.«arxiv-2511.17820».directionalDeriv_boundary_extrapolation`: Lemma 2 (`lem:ihn_BC` /
  `eqn:boundary_derivative`), proving `∂_w u_bar(cp(x)) = ⟨w, n⟩ j(cp(x), u_bar(cp(x)))`.
- `Papers.«arxiv-2511.17820».central_difference_directionalDeriv_error`: Second-order central
  difference estimate (`eqn:central_diff`) along `{x, r(x)}`.
- `Papers.«arxiv-2511.17820».extrapolationFormula_consistency_error`: Forward `O(‖x - cp(x)‖³)`
  consistency of `eqn:extrap` when `u_bar` satisfies `eqn:gbc`.
- `Papers.«arxiv-2511.17820».boundaryCondition_weighted_error_of_extrapolationFormula` and
  `Papers.«arxiv-2511.17820».boundaryCondition_error_of_extrapolationFormula`: Theorem 1
  (`thm:BCext`), bounding `2 |⟨x - cp(x), n⟩| |∂_n u_bar - j|` by `O(‖x - cp(x)‖³)` and
  `|∂_n u_bar - j|` by `O(‖x - cp(x)‖²)`.
- `Papers.«arxiv-2511.17820».halfPlane_normalRay_extrapolation_witness` and
  `Papers.«arxiv-2511.17820».halfPlane_coNormalRay_quadratic_error_witness`: Sharpness witnesses
  on the half-plane `x₀ ≤ 0, x₂ = 0`.

## Source correspondence

- `main.tex:202-213`: Lemma 1 (`lem:span`).
- `main.tex:215-234`: Lemma 2 (`lem:ihn_BC`, `eqn:boundary_derivative`).
- `main.tex:246-276`: Theorem 1 (`thm:BCext`, `eqn:extrap`, `eqn:central_diff`).
-/

namespace Papers.arxiv_2511_17820

open scoped RealInnerProductSpace

public section

/-- In `ℝ³`, if `{N, T, n}` is an orthonormal frame and `v` is orthogonal to `T`, then `v`
decomposes as `⟨N, v⟩ N + ⟨n, v⟩ n` and lies in `span {N, n}`. -/
theorem normal_coNormal_span_of_orth_tangent {N T n v : Vec3}
    (hon : Orthonormal ℝ ![N, T, n]) (horth : ⟪T, v⟫ = 0) :
    v = ⟪N, v⟫ • N + ⟪n, v⟫ • n ∧ v ∈ Submodule.span ℝ ({N, n} : Set Vec3) := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Vec3 := by simp
  let b : OrthonormalBasis (Fin 3) ℝ Vec3 :=
    (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hon)
  have hb0 : b 0 = N := by
    simp [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hb1 : b 1 = T := by
    simp [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hb2 : b 2 = n := by
    simp [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hrepr := b.sum_repr v
  rw [Fin.sum_univ_three] at hrepr
  have hc0 : (b.repr v).ofLp 0 = ⟪N, v⟫ := by
    rw [← hb0]
    exact b.repr_apply_apply v 0
  have hc1 : (b.repr v).ofLp 1 = 0 := by
    rw [← horth, ← hb1]
    exact b.repr_apply_apply v 1
  have hc2 : (b.repr v).ofLp 2 = ⟪n, v⟫ := by
    rw [← hb2]
    exact b.repr_apply_apply v 2
  rw [hb0, hb1, hb2, hc0, hc1, hc2, zero_smul, add_zero] at hrepr
  refine ⟨hrepr.symm, ?_⟩
  rw [← hrepr]
  exact Submodule.mem_span_pair.mpr ⟨⟪N, v⟫, ⟪n, v⟫, rfl⟩

/-- First-order optimality along a boundary curve `γ : ℝ → S` passing through `cp(x) = γ(t₀)`:
the displacement `x - cp(x)` is orthogonal to the tangent vector `γ'(t₀)`. -/
theorem sub_closestPoint_orth_boundary_tangent {S B : Set Vec3} {cp : Vec3 → Vec3}
    (hcp : IsClosestPointOn S B cp) {x : Vec3} (hx : x ∈ B)
    {γ : ℝ → Vec3} {t₀ r : ℝ} (hr : 0 < r)
    (hγ₀ : γ t₀ = cp x) (hγS : ∀ t ∈ Metric.ball t₀ r, γ t ∈ S)
    {vT : Vec3} (hderiv : HasDerivAt γ vT t₀) :
    ⟪vT, x - cp x⟫ = 0 := by
  let f : ℝ → ℝ := fun t ↦ ⟪γ t - x, γ t - x⟫
  have hf_eq : ∀ t, f t = ‖γ t - x‖ ^ 2 := fun t ↦ real_inner_self_eq_norm_sq (γ t - x)
  have hsub : HasDerivAt (fun t ↦ γ t - x) vT t₀ := hderiv.sub_const x
  have hf_deriv : HasDerivAt f (⟪γ t₀ - x, vT⟫ + ⟪vT, γ t₀ - x⟫) t₀ :=
    HasDerivAt.inner ℝ hsub hsub
  have hf_min : IsLocalMin f t₀ := by
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
    refine ⟨Metric.ball t₀ r, Metric.ball_mem_nhds t₀ hr, fun t ht ↦ ?_⟩
    rw [hf_eq t₀, hf_eq t, hγ₀]
    have hle : ‖x - cp x‖ ≤ ‖x - γ t‖ := hcp.norm_sub_le hx (hγS t ht)
    rw [norm_sub_rev x (cp x), norm_sub_rev x (γ t)] at hle
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have hzero : ⟪γ t₀ - x, vT⟫ + ⟪vT, γ t₀ - x⟫ = 0 := hf_min.hasDerivAt_eq_zero hf_deriv
  rw [hγ₀, real_inner_comm (cp x - x) vT, ← two_mul] at hzero
  have hcp_sub : ⟪vT, cp x - x⟫ = 0 := by
    rw [real_inner_comm]
    linarith
  have hneg : x - cp x = -(cp x - x) := (neg_sub (cp x) x).symm
  rw [hneg, inner_neg_right, hcp_sub, neg_zero]

/-- **Lemma 1 (`lem:span`)**: For an exterior point `x ∈ E(S)` whose closest point `cp(x) ∈ dS`
lies on a regular boundary curve `γ` with tangent vector `c • T(cp(x))` (`c ≠ 0`), and where
`{N(cp(x)), T(cp(x)), n(cp(x))}` is an orthonormal frame, `x - cp(x)` lies in
`span {N(cp(x)), n(cp(x))}` and decomposes orthogonally along `N(cp(x))` and `n(cp(x))`. -/
theorem sub_closestPoint_mem_span_normal_coNormal {S dS B : Set Vec3} {cp N T n : Vec3 → Vec3}
    (hcp : IsClosestPointOn S B cp) {x : Vec3} (hx : x ∈ exteriorPoints dS B cp)
    (hon : Orthonormal ℝ ![N (cp x), T (cp x), n (cp x)])
    {γ : ℝ → Vec3} {t₀ r c : ℝ} (hr : 0 < r) (hc : c ≠ 0)
    (hγ₀ : γ t₀ = cp x) (hγS : ∀ t ∈ Metric.ball t₀ r, γ t ∈ S)
    (hderiv : HasDerivAt γ (c • T (cp x)) t₀) :
    x - cp x = ⟪N (cp x), x - cp x⟫ • N (cp x) + ⟪n (cp x), x - cp x⟫ • n (cp x) ∧
      x - cp x ∈ Submodule.span ℝ ({N (cp x), n (cp x)} : Set Vec3) := by
  have hxB : x ∈ B := (mem_exteriorPoints_iff.mp hx).1
  have horth_c : ⟪c • T (cp x), x - cp x⟫ = 0 :=
    sub_closestPoint_orth_boundary_tangent hcp hxB hr hγ₀ hγS hderiv
  rw [inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at horth_c
  have horth : ⟪T (cp x), x - cp x⟫ = 0 := horth_c.resolve_left hc
  exact normal_coNormal_span_of_orth_tangent hon horth

/-- Normal constancy at a boundary point `y ∈ dS`: if `u_bar` is `C¹` at `y`, `N` is continuous
at `y`, and `y` is the limit of points `y_k` along whose normal lines `u_bar` is locally constant
(as holds at interior surface points `y_k ∈ S \ dS` where `u_bar = u ∘ cp`), then
`∂_{N(y)} u_bar(y) = 0`. -/
theorem directionalDeriv_normal_eq_zero_of_cpExtension {u uBar : Vec3 → ℝ} {N : Vec3 → Vec3}
    {y : Vec3} {ySeq : ℕ → Vec3}
    (hyTendsto : Filter.Tendsto ySeq Filter.atTop (nhds y))
    (huBarC1 : ContDiffAt ℝ 1 uBar y) (hNCont : ContinuousAt N y)
    (hNormalConst : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Metric.ball (0 : ℝ) δ, uBar (ySeq k + t • N (ySeq k)) = u (ySeq k)) :
    directionalDeriv uBar y (N y) = 0 := by
  have hDiffAt : ∀ᶠ z in nhds y, DifferentiableAt ℝ uBar z :=
    (huBarC1.eventually (by decide)).mono fun z hz ↦ hz.differentiableAt one_ne_zero
  have hEvZero : ∀ᶠ k in Filter.atTop, directionalDeriv uBar (ySeq k) (N (ySeq k)) = 0 := by
    filter_upwards [hyTendsto.eventually hDiffAt] with k hkDiff
    obtain ⟨δ, hδ, hconst⟩ := hNormalConst k
    have hline : HasDerivAt (fun t : ℝ ↦ ySeq k + t • N (ySeq k)) (N (ySeq k)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (N (ySeq k))).const_add (ySeq k)
    have hAt : HasFDerivAt uBar (fderiv ℝ uBar (ySeq k)) (ySeq k + (0 : ℝ) • N (ySeq k)) := by
      simpa using hkDiff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ uBar (ySeq k + t • N (ySeq k)))
        (fderiv ℝ uBar (ySeq k) (N (ySeq k))) 0 :=
      hAt.comp_hasDerivAt (0 : ℝ) hline
    have hconstDeriv : HasDerivAt (fun t : ℝ ↦ uBar (ySeq k + t • N (ySeq k))) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (u (ySeq k))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
      exact hconst t ht
    rw [directionalDeriv_apply]
    exact hcomp.unique hconstDeriv
  have hfderivCont : ContinuousAt (fderiv ℝ uBar) y :=
    huBarC1.continuousAt_fderiv one_ne_zero
  have hEvalTendsto : Filter.Tendsto
      (fun k ↦ directionalDeriv uBar (ySeq k) (N (ySeq k))) Filter.atTop
      (nhds (directionalDeriv uBar y (N y))) := by
    simp only [directionalDeriv_apply]
    exact (hfderivCont.clm_apply hNCont).tendsto.comp hyTendsto
  exact tendsto_nhds_unique hEvalTendsto (tendsto_const_nhds.congr' (hEvZero.mono fun _ h ↦ h.symm))

/-- **Lemma 2 (`lem:ihn_BC`, `eqn:boundary_derivative`)**: For `x ∈ E(S)` with `x ≠ cp(x)` and
unit displacement direction `w = (x - cp(x)) / ‖x - cp(x)‖`, if `x - cp(x)` lies in the normal /
co-normal plane, `u_bar` is constant along `N(cp(x))`, and `u` satisfies the general boundary
condition `eqn:gbc`, then `∂_w u_bar(cp(x)) = ⟨w, n(cp(x))⟩ j(cp(x), u_bar(cp(x)))`. -/
theorem directionalDeriv_boundary_extrapolation {dS B : Set Vec3} {cp N n : Vec3 → Vec3}
    {j : Vec3 → ℝ → ℝ} {u uBar : Vec3 → ℝ}
    (hgbc : generalBoundaryCondition dS n j u)
    {x : Vec3} (hx : x ∈ exteriorPoints dS B cp) (hxne : x ≠ cp x)
    (hspan : x - cp x = ⟪N (cp x), x - cp x⟫ • N (cp x) + ⟪n (cp x), x - cp x⟫ • n (cp x))
    (hNormalZero : directionalDeriv uBar (cp x) (N (cp x)) = 0)
    (hCoNormalEq : directionalDeriv uBar (cp x) (n (cp x)) = directionalDeriv u (cp x) (n (cp x)))
    (hAgree : uBar (cp x) = u (cp x)) :
    let w : Vec3 := (‖x - cp x‖)⁻¹ • (x - cp x)
    directionalDeriv uBar (cp x) w = ⟪w, n (cp x)⟫ * j (cp x) (uBar (cp x)) := by
  intro w
  have _ := hxne
  have hxdS : cp x ∈ dS := (mem_exteriorPoints_iff.mp hx).2
  rw [generalBoundaryCondition_def] at hgbc
  have hw_decomp : w = ⟪w, N (cp x)⟫ • N (cp x) + ⟪w, n (cp x)⟫ • n (cp x) := by
    have h1 : w = (‖x - cp x‖)⁻¹ • (⟪N (cp x), x - cp x⟫ • N (cp x) +
        ⟪n (cp x), x - cp x⟫ • n (cp x)) := congrArg ((‖x - cp x‖)⁻¹ • ·) hspan
    rw [smul_add, smul_smul, smul_smul] at h1
    have hN : (‖x - cp x‖)⁻¹ * ⟪N (cp x), x - cp x⟫ = ⟪w, N (cp x)⟫ := by
      dsimp [w]
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    have hn : (‖x - cp x‖)⁻¹ * ⟪n (cp x), x - cp x⟫ = ⟪w, n (cp x)⟫ := by
      dsimp [w]
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    rw [hN, hn] at h1
    exact h1
  conv_lhs => rw [hw_decomp]
  rw [directionalDeriv_add, directionalDeriv_smul, directionalDeriv_smul,
    hNormalZero, mul_zero, zero_add, hCoNormalEq, hgbc (cp x) hxdS, hAgree]

private lemma iteratedDerivWithin_taylorWithinEval_two (g : ℝ → ℝ) (s : Set ℝ) (h : ℝ) :
    taylorWithinEval g 2 s 0 h =
      g 0 + h * derivWithin g s 0 + (h ^ 2 / 2) * iteratedDerivWithin 2 g s 0 := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, iteratedDerivWithin_zero,
    smul_eq_mul, Nat.factorial_one, pow_one, one_mul, iteratedDerivWithin_one, Nat.factorial_two,
    Nat.cast_ofNat]
  ring

private lemma contDiffAt_iteratedDeriv_one : ∀ (n : ℕ) {g : ℝ → ℝ} {s : ℝ},
    ContDiffAt ℝ (n + 1) g s → ContDiffAt ℝ 1 (iteratedDeriv n g) s
  | 0, _, _, hg => by simpa using hg
  | n + 1, g, s, hg => by
    have h1 : ContDiffAt ℝ (n + 1) (deriv g) s := by
      have h2 := hg.fderiv_right (m := n + 1) le_rfl
      have hclm : (fun x : ℝ ↦ fderiv ℝ g x (1 : ℝ)) = deriv g := by
        ext x
        rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]
      rw [← hclm]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp s h2
    have h2 : iteratedDeriv (n + 1) g = iteratedDeriv n (deriv g) := by
      ext x
      rw [iteratedDeriv_succ']
    rw [h2]
    exact contDiffAt_iteratedDeriv_one n h1

private lemma iteratedDeriv_comp_neg : ∀ (n : ℕ) {g : ℝ → ℝ} {s : ℝ},
    ContDiffAt ℝ n g (-s) →
    iteratedDeriv n (fun t : ℝ ↦ g (-t)) s = (-1 : ℝ) ^ n * iteratedDeriv n g (-s)
  | 0, _, _, _ => by simp
  | n + 1, g, s, hg => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hg_n : ContDiffAt ℝ n g (-s) := hg.of_le (Nat.cast_le.mpr (Nat.le_succ n))
    have hev : (iteratedDeriv n (fun t : ℝ ↦ g (-t))) =ᶠ[nhds s]
        (fun r : ℝ ↦ (-1 : ℝ) ^ n * iteratedDeriv n g (-r)) := by
      filter_upwards [continuous_neg.continuousAt.preimage_mem_nhds
        (hg_n.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top n)))] with r hr
      exact iteratedDeriv_comp_neg n hr
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hdiff_n : DifferentiableAt ℝ (iteratedDeriv n g) (-s) :=
      (contDiffAt_iteratedDeriv_one n hg).differentiableAt one_ne_zero
    have hcomp : HasDerivAt (fun r : ℝ ↦ (-1 : ℝ) ^ n * iteratedDeriv n g (-r))
        ((-1 : ℝ) ^ n * (-iteratedDeriv (n + 1) g (-s))) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ iteratedDeriv n g (-r))
          (deriv (iteratedDeriv n g) (-s) * (-1 : ℝ)) s :=
        hdiff_n.hasDerivAt.comp s (hasDerivAt_neg s)
      rw [← iteratedDeriv_succ] at h1
      simpa [mul_neg, mul_one] using h1.const_mul ((-1 : ℝ) ^ n)
    rw [hcomp.deriv, ← iteratedDeriv_succ, pow_succ']
    ring

private lemma derivWithin_comp_neg_zero {g : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hg : ContDiffOn ℝ 1 g (Set.Icc (-h) h)) :
    derivWithin (fun t ↦ g (-t)) (Set.Icc 0 h) 0 = -derivWithin g (Set.Icc (-h) h) 0 := by
  have hu0 : UniqueDiffOn ℝ (Set.Icc 0 h) := uniqueDiffOn_Icc hh
  have huAll : UniqueDiffOn ℝ (Set.Icc (-h) h) := uniqueDiffOn_Icc (by linarith)
  have hmem : Set.Icc (-h) h ∈ nhds (0 : ℝ) := Icc_mem_nhds (by linarith) hh
  have hgC1 : ContDiffAt ℝ 1 g 0 := hg.contDiffAt hmem
  have hgC1_neg0 : ContDiffAt ℝ 1 g (-0) := by simpa using hgC1
  have hcompC1 : ContDiffAt ℝ 1 (fun t : ℝ ↦ g (-t)) 0 :=
    hgC1_neg0.comp (0 : ℝ) contDiff_neg.contDiffAt
  rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_one,
    iteratedDerivWithin_eq_iteratedDeriv hu0 hcompC1 (Set.left_mem_Icc.mpr hh.le),
    iteratedDerivWithin_eq_iteratedDeriv huAll hgC1 ⟨by linarith, hh.le⟩,
    iteratedDeriv_comp_neg 1 hgC1_neg0]
  simp

private lemma iteratedDerivWithin_two_comp_neg_zero {g : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-h) h)) :
    iteratedDerivWithin 2 (fun t ↦ g (-t)) (Set.Icc 0 h) 0 =
      iteratedDerivWithin 2 g (Set.Icc (-h) h) 0 := by
  have hu0 : UniqueDiffOn ℝ (Set.Icc 0 h) := uniqueDiffOn_Icc hh
  have huAll : UniqueDiffOn ℝ (Set.Icc (-h) h) := uniqueDiffOn_Icc (by linarith)
  have hmem : Set.Icc (-h) h ∈ nhds (0 : ℝ) := Icc_mem_nhds (by linarith) hh
  have hgC2 : ContDiffAt ℝ 2 g 0 := hg.contDiffAt hmem
  have hgC2_neg0 : ContDiffAt ℝ 2 g (-0) := by simpa using hgC2
  have hcompC2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ g (-t)) 0 :=
    hgC2_neg0.comp (0 : ℝ) contDiff_neg.contDiffAt
  rw [iteratedDerivWithin_eq_iteratedDeriv hu0 hcompC2 (Set.left_mem_Icc.mpr hh.le),
    iteratedDerivWithin_eq_iteratedDeriv huAll hgC2 ⟨by linarith, hh.le⟩,
    iteratedDeriv_comp_neg 2 hgC2_neg0]
  simp

private lemma iteratedDerivWithin_three_Icc_eq {g : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hg : ContDiffOn ℝ 3 g (Set.Icc (-h) h)) {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    iteratedDerivWithin 3 g (Set.Icc 0 h) t = iteratedDerivWithin 3 g (Set.Icc (-h) h) t := by
  have hu0 : UniqueDiffOn ℝ (Set.Icc 0 h) := uniqueDiffOn_Icc hh
  have huAll : UniqueDiffOn ℝ (Set.Icc (-h) h) := uniqueDiffOn_Icc (by linarith)
  have hsub : Set.Icc 0 h ⊆ Set.Icc (-h) h := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  have hcont1 : ContinuousOn (iteratedDerivWithin 3 g (Set.Icc 0 h)) (Set.Icc 0 h) :=
    (hg.mono hsub).continuousOn_iteratedDerivWithin le_rfl hu0
  have hcont2 : ContinuousOn (iteratedDerivWithin 3 g (Set.Icc (-h) h)) (Set.Icc 0 h) :=
    (hg.continuousOn_iteratedDerivWithin le_rfl huAll).mono hsub
  have hEqIoo : Set.EqOn (iteratedDerivWithin 3 g (Set.Icc 0 h))
      (iteratedDerivWithin 3 g (Set.Icc (-h) h)) (Set.Ioo 0 h) := by
    intro s hs
    have hs2 : Set.Icc (-h) h ∈ nhds s := Icc_mem_nhds (by linarith [hs.1]) hs.2
    rw [iteratedDerivWithin_eq_iteratedDeriv hu0 (hg.contDiffAt hs2) (Set.Ioo_subset_Icc_self hs),
      iteratedDerivWithin_eq_iteratedDeriv huAll (hg.contDiffAt hs2)
        (hsub (Set.Ioo_subset_Icc_self hs))]
  have hcl : Set.Icc 0 h ⊆ closure (Set.Ioo 0 h) := (closure_Ioo hh.ne).ge
  exact hEqIoo.of_subset_closure hcont1 hcont2 Set.Ioo_subset_Icc_self hcl ht

private lemma iteratedDerivWithin_three_comp_neg_bound {g : ℝ → ℝ} {h M₃ : ℝ} (hh : 0 < h)
    (hg : ContDiffOn ℝ 3 g (Set.Icc (-h) h))
    (hM₃ : ∀ t ∈ Set.Icc (-h) h, |iteratedDerivWithin 3 g (Set.Icc (-h) h) t| ≤ M₃)
    {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    ‖iteratedDerivWithin 3 (fun s ↦ g (-s)) (Set.Icc 0 h) t‖ ≤ M₃ := by
  have hu0 : UniqueDiffOn ℝ (Set.Icc 0 h) := uniqueDiffOn_Icc hh
  have huAll : UniqueDiffOn ℝ (Set.Icc (-h) h) := uniqueDiffOn_Icc (by linarith)
  have hneg_mem : -t ∈ Set.Icc (-h) h := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcompC3 : ContDiffOn ℝ 3 (fun s : ℝ ↦ g (-s)) (Set.Icc 0 h) :=
    hg.comp contDiff_neg.contDiffOn fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcont1 : ContinuousOn (iteratedDerivWithin 3 (fun s ↦ g (-s)) (Set.Icc 0 h)) (Set.Icc 0 h) :=
    hcompC3.continuousOn_iteratedDerivWithin le_rfl hu0
  have hcont2 :
      ContinuousOn (fun s ↦ -iteratedDerivWithin 3 g (Set.Icc (-h) h) (-s)) (Set.Icc 0 h) :=
    ((hg.continuousOn_iteratedDerivWithin le_rfl huAll).comp continuous_neg.continuousOn
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩).neg
  have hEqIoo : Set.EqOn (iteratedDerivWithin 3 (fun s ↦ g (-s)) (Set.Icc 0 h))
      (fun s ↦ -iteratedDerivWithin 3 g (Set.Icc (-h) h) (-s)) (Set.Ioo 0 h) := by
    intro s hs
    have hs_neg_mem : Set.Icc (-h) h ∈ nhds (-s) :=
      Icc_mem_nhds (by linarith [hs.2]) (by linarith [hs.1])
    have hg_at : ContDiffAt ℝ 3 g (-s) := hg.contDiffAt hs_neg_mem
    have hcomp_at : ContDiffAt ℝ 3 (fun r : ℝ ↦ g (-r)) s :=
      hg_at.comp s contDiff_neg.contDiffAt
    dsimp only
    rw [iteratedDerivWithin_eq_iteratedDeriv hu0 hcomp_at (Set.Ioo_subset_Icc_self hs),
      iteratedDerivWithin_eq_iteratedDeriv huAll hg_at ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      iteratedDeriv_comp_neg 3 hg_at]
    ring
  have hcl : Set.Icc 0 h ⊆ closure (Set.Ioo 0 h) := (closure_Ioo hh.ne).ge
  rw [hEqIoo.of_subset_closure hcont1 hcont2 Set.Ioo_subset_Icc_self hcl ht,
    norm_neg, Real.norm_eq_abs]
  exact hM₃ (-t) hneg_mem

/-- **Central difference Taylor error (`eqn:central_diff`)**: For `x ≠ cp(x)` and unit vector
`w = (x - cp(x)) / ‖x - cp(x)‖`, if `u_bar` is differentiable at `cp(x)` and the 1D slice
`g(t) = u_bar(cp(x) + t w)` is `C³` on `[-‖x - cp(x)‖, ‖x - cp(x)‖]` with `|g'''(t)| ≤ M₃`,
then the symmetric difference across `{x, r(x)}` approximates `2 ‖x - cp(x)‖ ∂_w u_bar(cp(x))`
to within `M₃ ‖x - cp(x)‖³` and approximates `∂_w u_bar(cp(x))` to within
`(M₃ / 2) ‖x - cp(x)‖²`. -/
theorem central_difference_directionalDeriv_error (cp : Vec3 → Vec3) (uBar : Vec3 → ℝ)
    {x : Vec3} (hxne : x ≠ cp x) (huBarDiff : DifferentiableAt ℝ uBar (cp x)) {M₃ : ℝ}
    (hgC3 : ContDiffOn ℝ 3 (fun t : ℝ ↦ uBar (cp x + t • ((‖x - cp x‖)⁻¹ • (x - cp x))))
      (Set.Icc (-‖x - cp x‖) ‖x - cp x‖))
    (hM₃ : ∀ t ∈ Set.Icc (-‖x - cp x‖) ‖x - cp x‖,
      |iteratedDerivWithin 3 (fun s : ℝ ↦ uBar (cp x + s • ((‖x - cp x‖)⁻¹ • (x - cp x))))
        (Set.Icc (-‖x - cp x‖) ‖x - cp x‖) t| ≤ M₃) :
    let w : Vec3 := (‖x - cp x‖)⁻¹ • (x - cp x)
    |uBar x - uBar (reflectPoint cp x) - 2 * ‖x - cp x‖ * directionalDeriv uBar (cp x) w| ≤
      M₃ * ‖x - cp x‖ ^ 3 ∧
    |directionalDeriv uBar (cp x) w - (uBar x - uBar (reflectPoint cp x)) / (2 * ‖x - cp x‖)| ≤
      (M₃ / 2) * ‖x - cp x‖ ^ 2 := by
  intro w
  set h : ℝ := ‖x - cp x‖
  have hh : 0 < h := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
  let g : ℝ → ℝ := fun t ↦ uBar (cp x + t • w)
  have hsub : Set.Icc 0 h ⊆ Set.Icc (-h) h := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hg_pos : ContDiffOn ℝ 3 g (Set.Icc 0 h) := hgC3.mono hsub
  have hg_neg : ContDiffOn ℝ 3 (fun t ↦ g (-t)) (Set.Icc 0 h) :=
    hgC3.comp contDiff_neg.contDiffOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hM₃_pos : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 3 g (Set.Icc 0 h) t‖ ≤ M₃ := by
    intro t ht
    rw [Real.norm_eq_abs, iteratedDerivWithin_three_Icc_eq hh hgC3 ht]
    exact hM₃ t (hsub ht)
  have hM₃_neg : ∀ t ∈ Set.Icc 0 h,
      ‖iteratedDerivWithin 3 (fun s ↦ g (-s)) (Set.Icc 0 h) t‖ ≤ M₃ :=
    fun t ht ↦ iteratedDerivWithin_three_comp_neg_bound hh hgC3 hM₃ ht
  have hrem_pos := taylor_mean_remainder_bound hg_pos (Set.right_mem_Icc.mpr hh.le) hM₃_pos
  have hrem_neg := taylor_mean_remainder_bound hg_neg (Set.right_mem_Icc.mpr hh.le) hM₃_neg
  rw [iteratedDerivWithin_taylorWithinEval_two] at hrem_pos hrem_neg
  have hu0 : UniqueDiffOn ℝ (Set.Icc 0 h) := uniqueDiffOn_Icc hh
  have huAll : UniqueDiffOn ℝ (Set.Icc (-h) h) := uniqueDiffOn_Icc (by linarith)
  have hmem : Set.Icc (-h) h ∈ nhds (0 : ℝ) := Icc_mem_nhds (by linarith) hh
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 h := Set.left_mem_Icc.mpr hh.le
  have hd1_pos : derivWithin g (Set.Icc 0 h) 0 = derivWithin g (Set.Icc (-h) h) 0 := by
    have hgDiff0 : DifferentiableAt ℝ g 0 :=
      (hgC3.differentiableOn (by decide)).differentiableAt hmem
    rw [hgDiff0.hasDerivAt.hasDerivWithinAt.derivWithin (hu0 0 h0_mem),
      hgDiff0.hasDerivAt.hasDerivWithinAt.derivWithin (huAll 0 ⟨by linarith, hh.le⟩)]
  have hd2_pos : iteratedDerivWithin 2 g (Set.Icc 0 h) 0 =
      iteratedDerivWithin 2 g (Set.Icc (-h) h) 0 := by
    have hgC2 : ContDiffAt ℝ 2 g 0 := (hgC3.contDiffAt hmem).of_le (by decide)
    rw [iteratedDerivWithin_eq_iteratedDeriv hu0 hgC2 h0_mem,
      iteratedDerivWithin_eq_iteratedDeriv huAll hgC2 ⟨by linarith, hh.le⟩]
  have hd1_neg : derivWithin (fun t ↦ g (-t)) (Set.Icc 0 h) 0 =
      -derivWithin g (Set.Icc (-h) h) 0 :=
    derivWithin_comp_neg_zero hh (hgC3.of_le (by decide))
  have hd2_neg : iteratedDerivWithin 2 (fun t ↦ g (-t)) (Set.Icc 0 h) 0 =
      iteratedDerivWithin 2 g (Set.Icc (-h) h) 0 :=
    iteratedDerivWithin_two_comp_neg_zero hh (hgC3.of_le (by decide))
  rw [hd1_pos, hd2_pos, Real.norm_eq_abs] at hrem_pos
  rw [hd1_neg, hd2_neg, Real.norm_eq_abs] at hrem_neg
  have hg_h : g h = uBar x := by
    dsimp [g, w, h]
    rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul, add_sub_cancel]
  have hg_negh : g (-h) = uBar (reflectPoint cp x) := by
    dsimp [g, w, h]
    rw [neg_smul, smul_smul, mul_inv_cancel₀ hh.ne', one_smul, reflectPoint_apply]
    congr 1
    module
  have hg_deriv0 : derivWithin g (Set.Icc (-h) h) 0 = directionalDeriv uBar (cp x) w := by
    have hline : HasDerivAt (fun t : ℝ ↦ cp x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (cp x)
    have hAt : HasFDerivAt uBar (fderiv ℝ uBar (cp x)) (cp x + (0 : ℝ) • w) := by
      simpa using huBarDiff.hasFDerivAt
    have hcomp : HasDerivAt g (fderiv ℝ uBar (cp x) w) 0 :=
      hAt.comp_hasDerivAt (0 : ℝ) hline
    rw [hcomp.hasDerivWithinAt.derivWithin (huAll 0 ⟨by linarith, hh.le⟩), directionalDeriv_apply]
  have hneg0 : g (-0) = g 0 := by simp
  rw [hg_h, hg_deriv0] at hrem_pos
  rw [hg_negh, hneg0, hg_deriv0] at hrem_neg
  have hdiff_bound :
      |uBar x - uBar (reflectPoint cp x) - 2 * h * directionalDeriv uBar (cp x) w| ≤
        M₃ * h ^ 3 := by
    have hcomb :
        uBar x - uBar (reflectPoint cp x) - 2 * h * directionalDeriv uBar (cp x) w =
          (uBar x - (g 0 + h * directionalDeriv uBar (cp x) w +
              (h ^ 2 / 2) * iteratedDerivWithin 2 g (Set.Icc (-h) h) 0)) -
          (uBar (reflectPoint cp x) - (g 0 + h * (-directionalDeriv uBar (cp x) w) +
              (h ^ 2 / 2) * iteratedDerivWithin 2 g (Set.Icc (-h) h) 0)) := by
      ring
    rw [hcomb]
    calc
      |_ - _| ≤ |uBar x - (g 0 + h * directionalDeriv uBar (cp x) w +
          (h ^ 2 / 2) * iteratedDerivWithin 2 g (Set.Icc (-h) h) 0)| +
        |uBar (reflectPoint cp x) - (g 0 + h * (-directionalDeriv uBar (cp x) w) +
          (h ^ 2 / 2) * iteratedDerivWithin 2 g (Set.Icc (-h) h) 0)| := abs_sub _ _
      _ ≤ M₃ * (h - 0) ^ (2 + 1) / (Nat.factorial 2 : ℝ) +
          M₃ * (h - 0) ^ (2 + 1) / (Nat.factorial 2 : ℝ) := add_le_add hrem_pos hrem_neg
      _ = M₃ * h ^ 3 := by
          norm_num [Nat.factorial]
  refine ⟨hdiff_bound, ?_⟩
  have h2h : 0 < 2 * h := by linarith
  have hquot :
      |directionalDeriv uBar (cp x) w - (uBar x - uBar (reflectPoint cp x)) / (2 * h)| =
        |uBar x - uBar (reflectPoint cp x) - 2 * h * directionalDeriv uBar (cp x) w| / (2 * h) := by
    have heq :
        directionalDeriv uBar (cp x) w - (uBar x - uBar (reflectPoint cp x)) / (2 * h) =
          -(uBar x - uBar (reflectPoint cp x) - 2 * h * directionalDeriv uBar (cp x) w) /
            (2 * h) := by
      field_simp [h2h.ne']
      ring
    rw [heq, abs_div, abs_neg, abs_of_pos h2h]
  rw [hquot]
  calc
    |uBar x - uBar (reflectPoint cp x) - 2 * h * directionalDeriv uBar (cp x) w| / (2 * h)
      ≤ (M₃ * h ^ 3) / (2 * h) := div_le_div_of_nonneg_right hdiff_bound h2h.le
    _ = (M₃ / 2) * h ^ 2 := by
      field_simp [hh.ne']

/-- **Forward `O(‖x - cp(x)‖³)` extrapolation consistency**: When `u_bar` satisfies the directional
derivative identity of Lemma 2 (`eqn:boundary_derivative`) and `u_bar(r(x)) = u_bar(cp_bar(x))`,
the extrapolation residual `|u_bar(x) - u_bar(cp_bar(x)) - 2 ⟨x - cp(x), n⟩ j(cp(x), u_bar(cp(x)))|`
is bounded by `M₃ ‖x - cp(x)‖³`. -/
theorem extrapolationFormula_consistency_error (cp n : Vec3 → Vec3) (j : Vec3 → ℝ → ℝ)
    (uBar : Vec3 → ℝ) {x : Vec3} (hxne : x ≠ cp x) (huBarDiff : DifferentiableAt ℝ uBar (cp x))
    {M₃ : ℝ}
    (hgC3 : ContDiffOn ℝ 3 (fun t : ℝ ↦ uBar (cp x + t • ((‖x - cp x‖)⁻¹ • (x - cp x))))
      (Set.Icc (-‖x - cp x‖) ‖x - cp x‖))
    (hM₃ : ∀ t ∈ Set.Icc (-‖x - cp x‖) ‖x - cp x‖,
      |iteratedDerivWithin 3 (fun s : ℝ ↦ uBar (cp x + s • ((‖x - cp x‖)⁻¹ • (x - cp x))))
        (Set.Icc (-‖x - cp x‖) ‖x - cp x‖) t| ≤ M₃)
    (hRefl : uBar (reflectPoint cp x) = uBar (modifiedClosestPoint cp x))
    (hDir : directionalDeriv uBar (cp x) ((‖x - cp x‖)⁻¹ • (x - cp x)) =
      ⟪(‖x - cp x‖)⁻¹ • (x - cp x), n (cp x)⟫ * j (cp x) (uBar (cp x))) :
    |uBar x - uBar (modifiedClosestPoint cp x) -
      2 * ⟪x - cp x, n (cp x)⟫ * j (cp x) (uBar (cp x))| ≤ M₃ * ‖x - cp x‖ ^ 3 := by
  have hh : 0 < ‖x - cp x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
  have hcd := (central_difference_directionalDeriv_error cp uBar hxne huBarDiff hgC3 hM₃).1
  have hscale :
      2 * ‖x - cp x‖ * directionalDeriv uBar (cp x) ((‖x - cp x‖)⁻¹ • (x - cp x)) =
        2 * ⟪x - cp x, n (cp x)⟫ * j (cp x) (uBar (cp x)) := by
    rw [hDir, inner_smul_left, RCLike.conj_to_real]
    have hmul : ‖x - cp x‖ * (‖x - cp x‖)⁻¹ = 1 := mul_inv_cancel₀ hh.ne'
    calc
      2 * ‖x - cp x‖ * ((‖x - cp x‖)⁻¹ * ⟪x - cp x, n (cp x)⟫ * j (cp x) (uBar (cp x)))
        = 2 * (‖x - cp x‖ * (‖x - cp x‖)⁻¹) * ⟪x - cp x, n (cp x)⟫ * j (cp x) (uBar (cp x)) := by
          ring
      _ = 2 * ⟪x - cp x, n (cp x)⟫ * j (cp x) (uBar (cp x)) := by
          rw [hmul, mul_one]
  rw [← hRefl, ← hscale]
  exact hcd

/-- **Theorem 1 (`thm:BCext`, weighted `O(‖x - cp(x)‖³)` residual)**: If `u_bar` satisfies the
extrapolation formula `eqn:extrap` at `x ∈ E(S)` (`x ≠ cp(x)`), `u_bar(r(x)) = u_bar(cp_bar(x))`,
`x - cp(x) ∈ span {N(cp(x)), n(cp(x))}`, and `∂_{N(cp(x))} u_bar(cp(x)) = 0`, then the weighted
co-normal boundary residual `2 |⟨x - cp(x), n⟩| |∂_n u_bar(cp(x)) - j(cp(x), u_bar(cp(x)))|`
is bounded by `M₃ ‖x - cp(x)‖³`. -/
theorem boundaryCondition_weighted_error_of_extrapolationFormula (cp N n : Vec3 → Vec3)
    (j : Vec3 → ℝ → ℝ) (uBar : Vec3 → ℝ)
    {x : Vec3} (hxne : x ≠ cp x) (huBarDiff : DifferentiableAt ℝ uBar (cp x)) {M₃ : ℝ}
    (hgC3 : ContDiffOn ℝ 3 (fun t : ℝ ↦ uBar (cp x + t • ((‖x - cp x‖)⁻¹ • (x - cp x))))
      (Set.Icc (-‖x - cp x‖) ‖x - cp x‖))
    (hM₃ : ∀ t ∈ Set.Icc (-‖x - cp x‖) ‖x - cp x‖,
      |iteratedDerivWithin 3 (fun s : ℝ ↦ uBar (cp x + s • ((‖x - cp x‖)⁻¹ • (x - cp x))))
        (Set.Icc (-‖x - cp x‖) ‖x - cp x‖) t| ≤ M₃)
    (hextrap : extrapolationFormula cp n j uBar x)
    (hRefl : uBar (reflectPoint cp x) = uBar (modifiedClosestPoint cp x))
    (hspan : x - cp x = ⟪N (cp x), x - cp x⟫ • N (cp x) + ⟪n (cp x), x - cp x⟫ • n (cp x))
    (hNormalZero : directionalDeriv uBar (cp x) (N (cp x)) = 0) :
    2 * |⟪x - cp x, n (cp x)⟫| *
      |directionalDeriv uBar (cp x) (n (cp x)) - j (cp x) (uBar (cp x))| ≤
        M₃ * ‖x - cp x‖ ^ 3 := by
  have hh : 0 < ‖x - cp x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
  have hcd := (central_difference_directionalDeriv_error cp uBar hxne huBarDiff hgC3 hM₃).1
  have hdir_decomp :
      ‖x - cp x‖ * directionalDeriv uBar (cp x) ((‖x - cp x‖)⁻¹ • (x - cp x)) =
        ⟪x - cp x, n (cp x)⟫ * directionalDeriv uBar (cp x) (n (cp x)) := by
    have h1 : directionalDeriv uBar (cp x) (x - cp x) =
        ⟪x - cp x, n (cp x)⟫ * directionalDeriv uBar (cp x) (n (cp x)) := by
      conv_lhs => rw [hspan]
      rw [directionalDeriv_add, directionalDeriv_smul, directionalDeriv_smul,
        hNormalZero, mul_zero, zero_add, real_inner_comm]
    rw [directionalDeriv_smul, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
    exact h1
  rw [extrapolationFormula_iff_extensions] at hextrap
  simp only [modifiedCpExtension_apply, cpExtension_apply] at hextrap
  have hextrap_eq : uBar x - uBar (reflectPoint cp x) =
      2 * ⟪x - cp x, n (cp x)⟫ * j (cp x) (uBar (cp x)) := by
    rw [hRefl]
    linarith
  have hident :
      uBar x - uBar (reflectPoint cp x) -
        2 * ‖x - cp x‖ * directionalDeriv uBar (cp x) ((‖x - cp x‖)⁻¹ • (x - cp x)) =
      -(2 * ⟪x - cp x, n (cp x)⟫ *
        (directionalDeriv uBar (cp x) (n (cp x)) - j (cp x) (uBar (cp x)))) := by
    linarith
  rw [hident, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hcd
  exact hcd

/-- **Theorem 1 (`thm:BCext`, sharp `O(‖x - cp(x)‖²)` co-normal boundary condition error)**:
Under the hypotheses of `boundaryCondition_weighted_error_of_extrapolationFormula`, whenever
`w = (x - cp(x)) / ‖x - cp(x)‖` is not purely normal to `S` (`⟪w, n(cp(x))⟫ ≠ 0`), the boundary
condition error `|∂_n u_bar(cp(x)) - j(cp(x), u_bar(cp(x)))|` satisfies the second-order bound
`(M₃ / (2 |⟪w, n(cp(x))⟫|)) ‖x - cp(x)‖²`. -/
theorem boundaryCondition_error_of_extrapolationFormula (cp N n : Vec3 → Vec3)
    (j : Vec3 → ℝ → ℝ) (uBar : Vec3 → ℝ)
    {x : Vec3} (hxne : x ≠ cp x) (huBarDiff : DifferentiableAt ℝ uBar (cp x)) {M₃ : ℝ}
    (hgC3 : ContDiffOn ℝ 3 (fun t : ℝ ↦ uBar (cp x + t • ((‖x - cp x‖)⁻¹ • (x - cp x))))
      (Set.Icc (-‖x - cp x‖) ‖x - cp x‖))
    (hM₃ : ∀ t ∈ Set.Icc (-‖x - cp x‖) ‖x - cp x‖,
      |iteratedDerivWithin 3 (fun s : ℝ ↦ uBar (cp x + s • ((‖x - cp x‖)⁻¹ • (x - cp x))))
        (Set.Icc (-‖x - cp x‖) ‖x - cp x‖) t| ≤ M₃)
    (hextrap : extrapolationFormula cp n j uBar x)
    (hRefl : uBar (reflectPoint cp x) = uBar (modifiedClosestPoint cp x))
    (hspan : x - cp x = ⟪N (cp x), x - cp x⟫ • N (cp x) + ⟪n (cp x), x - cp x⟫ • n (cp x))
    (hNormalZero : directionalDeriv uBar (cp x) (N (cp x)) = 0)
    (hwn : ⟪(‖x - cp x‖)⁻¹ • (x - cp x), n (cp x)⟫ ≠ 0) :
    let w : Vec3 := (‖x - cp x‖)⁻¹ • (x - cp x)
    |directionalDeriv uBar (cp x) (n (cp x)) - j (cp x) (uBar (cp x))| ≤
      (M₃ / (2 * |⟪w, n (cp x)⟫|)) * ‖x - cp x‖ ^ 2 := by
  intro w
  have hh : 0 < ‖x - cp x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
  have hw := boundaryCondition_weighted_error_of_extrapolationFormula cp N n j uBar hxne
    huBarDiff hgC3 hM₃ hextrap hRefl hspan hNormalZero
  have hinner_eq : |⟪x - cp x, n (cp x)⟫| = ‖x - cp x‖ * |⟪w, n (cp x)⟫| := by
    have h1 : ⟪x - cp x, n (cp x)⟫ = ‖x - cp x‖ * ⟪w, n (cp x)⟫ := by
      dsimp [w]
      rw [inner_smul_left, RCLike.conj_to_real, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
    rw [h1, abs_mul, abs_of_pos hh]
  have hdenom : 0 < 2 * ‖x - cp x‖ * |⟪w, n (cp x)⟫| :=
    mul_pos (mul_pos (by norm_num) hh) (abs_pos.mpr hwn)
  rw [hinner_eq, ← mul_assoc] at hw
  have hdiv := div_le_div_of_nonneg_right hw hdenom.le
  rw [mul_div_cancel_left₀ _ hdenom.ne'] at hdiv
  calc
    |directionalDeriv uBar (cp x) (n (cp x)) - j (cp x) (uBar (cp x))|
      ≤ (M₃ * ‖x - cp x‖ ^ 3) / (2 * ‖x - cp x‖ * |⟪w, n (cp x)⟫|) := hdiv
    _ = (M₃ / (2 * |⟪w, n (cp x)⟫|)) * ‖x - cp x‖ ^ 2 := by
      field_simp [hh.ne', (abs_pos.mpr hwn).ne']

/-- Closest-point projection onto the flat half-plane `x₀ ≤ 0, x₂ = 0`. -/
noncomputable def halfPlaneCp (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![min (x 0) 0, x 1, 0]

/-- Outward co-normal vector `(1, 0, 0)` along the boundary `x₀ = 0, x₂ = 0` of the half-plane. -/
noncomputable def halfPlaneCoNormal (_ : Vec3) : Vec3 :=
  WithLp.toLp 2 ![1, 0, 0]

/-- **Sharpness witness 1 (normal-ray degeneracy)**: On the flat half-plane `x₀ ≤ 0, x₂ = 0`
with boundary `x₀ = 0, x₂ = 0` and outward co-normal `n = (1, 0, 0)`, along the normal ray
`x = (0, 0, h) ∈ E(S)` (`h > 0`), the smooth normal-constant function `u_bar(x₀, x₁, x₂) = x₀`
satisfies `eqn:extrap` identically with `j = 0` while `∂_n u_bar(0) - j(0, u_bar(0)) = 1`. -/
theorem halfPlane_normalRay_extrapolation_witness (h : ℝ) (hh : 0 < h) :
    let x : Vec3 := WithLp.toLp 2 ![0, 0, h]
    let uBar : Vec3 → ℝ := fun z ↦ z 0
    let j : Vec3 → ℝ → ℝ := fun _ _ ↦ 0
    extrapolationFormula halfPlaneCp halfPlaneCoNormal j uBar x ∧
      ‖x - halfPlaneCp x‖ = h ∧
      directionalDeriv uBar (halfPlaneCp x) (halfPlaneCoNormal (halfPlaneCp x)) -
        j (halfPlaneCp x) (uBar (halfPlaneCp x)) = 1 := by
  intro x uBar j
  have hcpx : halfPlaneCp x = 0 := by
    ext i
    fin_cases i <;> simp [halfPlaneCp, x]
  have hrefl : modifiedClosestPoint halfPlaneCp x = 0 := by
    ext i
    fin_cases i <;> simp [modifiedClosestPoint_apply, reflectPoint_apply, halfPlaneCp, x]
  have hinner : ⟪x - halfPlaneCp x, halfPlaneCoNormal (halfPlaneCp x)⟫ = 0 := by
    rw [hcpx, sub_zero, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, x, halfPlaneCoNormal]
  have hnorm : ‖x - halfPlaneCp x‖ = h := by
    rw [hcpx, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [x, Real.sqrt_sq hh.le]
  have hproj0 : HasFDerivAt uBar (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ)
      (halfPlaneCp x) := by
    simpa [uBar] using (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
  refine ⟨?_, hnorm, ?_⟩
  · rw [extrapolationFormula_iff_extensions]
    simp only [modifiedCpExtension_apply, cpExtension_apply]
    rw [hrefl, hinner]
    simp [uBar, x, j]
  · rw [directionalDeriv_apply]
    have hf : fderiv ℝ uBar (halfPlaneCp x) =
        (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) := hproj0.fderiv
    rw [hf]
    simp [j, halfPlaneCoNormal]

/-- **Sharpness witness 2 (exact `O(‖x - cp(x)‖²)` co-normal rate)**: On the flat half-plane
`x₀ ≤ 0, x₂ = 0`, at the co-normal exterior point `x = (h, 0, 0)` (`h > 0`), the cubic
normal-constant function `u_bar(x₀, x₁, x₂) = (1 / 6) x₀³` satisfies `eqn:extrap` identically
with `j(y, u) = (1 / 6) h²`, while `|∂_n u_bar(cp(x)) - j(cp(x), u_bar(cp(x)))| = (1 / 6) h²`
(and `‖x - cp(x)‖ = h`, `⟨w, n⟩ = 1`, `M₃ = 1`). -/
theorem halfPlane_coNormalRay_quadratic_error_witness (h : ℝ) (hh : 0 < h) :
    let x : Vec3 := WithLp.toLp 2 ![h, 0, 0]
    let uBar : Vec3 → ℝ := fun z ↦ (1 / 6 : ℝ) * (z 0) ^ 3
    let j : Vec3 → ℝ → ℝ := fun _ _ ↦ (1 / 6 : ℝ) * h ^ 2
    extrapolationFormula halfPlaneCp halfPlaneCoNormal j uBar x ∧
      ‖x - halfPlaneCp x‖ = h ∧
      |directionalDeriv uBar (halfPlaneCp x) (halfPlaneCoNormal (halfPlaneCp x)) -
        j (halfPlaneCp x) (uBar (halfPlaneCp x))| = (1 / 6 : ℝ) * h ^ 2 := by
  intro x uBar j
  have hcpx : halfPlaneCp x = 0 := by
    ext i
    fin_cases i <;> simp [halfPlaneCp, x, hh.le]
  have hrefl : modifiedClosestPoint halfPlaneCp x = WithLp.toLp 2 ![-h, 0, 0] := by
    ext i
    fin_cases i <;> simp [modifiedClosestPoint_apply, reflectPoint_apply, halfPlaneCp, x, hh.le]
  have hinner : ⟪x - halfPlaneCp x, halfPlaneCoNormal (halfPlaneCp x)⟫ = h := by
    rw [hcpx, sub_zero, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, x, halfPlaneCoNormal]
  have hnorm : ‖x - halfPlaneCp x‖ = h := by
    rw [hcpx, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [x, Real.sqrt_sq hh.le]
  have hderiv0 : fderiv ℝ uBar (halfPlaneCp x) = 0 := by
    have hp : HasFDerivAt (fun z : Vec3 ↦ z 0)
        (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) (halfPlaneCp x) := by
      simpa using (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
    have hpow := hp.pow 3
    have hsmul := hpow.const_mul (1 / 6 : ℝ)
    rw [hsmul.fderiv]
    ext v
    simp [hcpx]
  refine ⟨?_, hnorm, ?_⟩
  · rw [extrapolationFormula_iff_extensions]
    simp only [modifiedCpExtension_apply, cpExtension_apply]
    rw [hrefl, hinner, hcpx]
    simp only [uBar, x, j, Matrix.cons_val_zero]
    ring
  · rw [directionalDeriv_apply, hderiv0]
    simp only [zero_apply, j, zero_sub, abs_neg]
    rw [abs_of_pos (by positivity)]

end

end Papers.arxiv_2511_17820
