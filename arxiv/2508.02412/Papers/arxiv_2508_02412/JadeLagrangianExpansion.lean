module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.JadeConsistency

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lagrangian First-Order Asymptotic Expansion for Sample 3-JADE

This module formalizes the second-order Taylor and Hessian perturbation analysis proving
`\eqref{eq:JADE_expansion}` (`jade_lagrangian_expansion`) for arbitrary unit-sphere maximizer
sequences $\mathbf{u}_n$ of the whitened sample 3-JADE objective under standardized Gaussian
location mixtures.

## Main declarations

* `jade_lagrangian_expansion`: proves
  $-\sqrt{n}\,\nabla\ell_n(\mathbf{u}) - \mathbf{H}\,\sqrt{n}(s_n \mathbf{u}_n - \mathbf{u}) =
  o_P(1)$ for $\mathbf{u} = \mathbf{m}/\|\mathbf{m}\|$ and
  $\mathbf{H} = \mathtt{jadeHessianLimit}\,\alpha_1\,\alpha_2\,\mathbf{m}$.

## Source correspondence

Formalizes Appendix A (`lines 1810–1910`) of `main.tex`
(`arXiv:2508.02412v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Kronecker Matrix.Norms.Frobenius MatrixOrder NNReal
  RealInnerProductSpace

section JadeLagrangianExpansion

private lemma toEuclideanLin_ofLp_je {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma toEuclideanLin_one_je {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  simp [Matrix.toEuclideanLin]

private lemma inner_eq_dotProduct_je {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma dotProduct_ofLp_self_je {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← inner_eq_dotProduct_je, real_inner_self_eq_norm_sq]

private lemma isJadeUnitMaximizer_smul_of_mem {p : ℕ} {T : Fin p → Matrix (Fin p) (Fin p) ℝ}
    {v : EuclideanSpace ℝ (Fin p)} (hv : IsJadeUnitMaximizer T v) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    IsJadeUnitMaximizer T (s • v) := by
  rcases hs with rfl | rfl
  · simpa using hv
  · rw [isJadeUnitMaximizer_iff] at hv ⊢
    simpa only [neg_one_smul, norm_neg, jadeObjective_neg] using hv

private lemma isJadeUnitMaximizer_critical_point {p : ℕ}
    {T : Fin p → Matrix (Fin p) (Fin p) ℝ} (hT : ∀ k, (T k).IsSymm)
    {v : EuclideanSpace ℝ (Fin p)} (hv : IsJadeUnitMaximizer T v) :
    jadeLagrangianGrad T v (2 * jadeObjective T v) = 0 := by
  obtain ⟨hv_norm, hv_max⟩ := (isJadeUnitMaximizer_iff T v).mp hv
  let R : EuclideanSpace ℝ (Fin p) :=
    ∑ k : Fin p, (v.ofLp ⬝ᵥ (T k).mulVec v.ofLp) • (T k).toEuclideanLin v
  have horth : ∀ w : EuclideanSpace ℝ (Fin p), ‖w‖ = 1 → ⟪v, w⟫ = 0 → ⟪w, R⟫ = 0 := by
    intro w hw hvw
    let γ : ℝ → EuclideanSpace ℝ (Fin p) := fun θ ↦ Real.cos θ • v + Real.sin θ • w
    have hγ0 : γ 0 = v := by simp [γ]
    have hγ_norm (θ : ℝ) : ‖γ θ‖ = 1 := by
      have hsq : ‖γ θ‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hv_norm, hw, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
          starRingEnd_apply, star_trivial, hvw, mul_zero, mul_zero, mul_zero, add_zero]
        exact Real.cos_sq_add_sin_sq θ
      nlinarith [norm_nonneg (γ θ)]
    have hmax_θ : IsLocalMax (fun θ ↦ jadeObjective T (γ θ)) 0 :=
      Eventually.of_forall fun θ ↦ by
        change jadeObjective T (γ θ) ≤ jadeObjective T (γ 0)
        rw [hγ0]; exact hv_max (γ θ) (hγ_norm θ)
    let a k := v.ofLp ⬝ᵥ (T k).mulVec v.ofLp
    let b k := w.ofLp ⬝ᵥ (T k).mulVec v.ofLp
    let c k := w.ofLp ⬝ᵥ (T k).mulVec w.ofLp
    have hvw_symm (k : Fin p) : v.ofLp ⬝ᵥ (T k).mulVec w.ofLp = b k := by
      dsimp only [b]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hT k).eq, dotProduct_comm]
    have hq_eq (k : Fin p) (θ : ℝ) : (γ θ).ofLp ⬝ᵥ (T k).mulVec (γ θ).ofLp =
        Real.cos θ ^ 2 * a k + (2 * Real.cos θ * Real.sin θ) * b k + Real.sin θ ^ 2 * c k := by
      dsimp only [γ, a, b, c]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hvw_symm k]
      ring
    have hderiv_obj : HasDerivAt (fun θ ↦ jadeObjective T (γ θ)) (4 * ⟪w, R⟫) 0 := by
      have hsum_d : HasDerivAt
          (fun θ ↦ ∑ k : Fin p, ((γ θ).ofLp ⬝ᵥ (T k).mulVec (γ θ).ofLp) ^ 2)
          (∑ k : Fin p, 4 * (a k * b k)) 0 := by
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have hcos := Real.hasDerivAt_cos 0; have hsin := Real.hasDerivAt_sin 0
        have hs := (((hcos.pow 2).mul_const (a k)).add
          (((hcos.const_mul 2).mul hsin).mul_const (b k))).add ((hsin.pow 2).mul_const (c k))
        have hq : HasDerivAt (fun θ ↦ (γ θ).ofLp ⬝ᵥ (T k).mulVec (γ θ).ofLp) (2 * b k) 0 := by
          refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_)).congr_deriv ?_
          · simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; exact hq_eq k θ
          · simp
        convert hq.pow 2 using 1; rw [hγ0]; dsimp only [a]; ring
      have hinner_eq : ∑ k : Fin p, 4 * (a k * b k) = 4 * ⟪w, R⟫ := by
        dsimp only [R]; rw [inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_smul_right, inner_eq_dotProduct_je, toEuclideanLin_ofLp_je]
      simpa only [jadeObjective_def, hinner_eq] using hsum_d
    linarith [hmax_θ.hasDerivAt_eq_zero hderiv_obj]
  let w : EuclideanSpace ℝ (Fin p) := (orthComplProjMatrix v).toEuclideanLin R
  have hvw : ⟪v, w⟫ = 0 := by
    dsimp only [w]
    rw [real_inner_comm, inner_toEuclideanLin_left, (isSymm_orthComplProjMatrix v).eq,
      toEuclideanLin_orthComplProjMatrix_self, inner_zero_right]
  have hl : (lineProjMatrix v).toEuclideanLin R = ⟪v, R⟫ • v := by
    ext i
    simp only [toEuclideanLin_ofLp_je, lineProjMatrix_def, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
      ← inner_eq_dotProduct_je, hv_norm, one_pow, inv_one, one_smul, Pi.smul_apply,
      PiLp.smul_apply, smul_eq_mul, real_inner_comm R v]
  have hdecomp : R = w + ⟪v, R⟫ • v := by
    calc R = (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin R := (toEuclideanLin_one_je R).symm
      _ = (orthComplProjMatrix v + lineProjMatrix v).toEuclideanLin R := by
          rw [orthComplProjMatrix_add_lineProjMatrix]
      _ = w + ⟪v, R⟫ • v := by
          ext i; rw [toEuclideanLin_ofLp_je, Matrix.add_mulVec, ← toEuclideanLin_ofLp_je,
            ← toEuclideanLin_ofLp_je, hl]; rfl
  have hwR : ⟪w, R⟫ = ‖w‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [inner_add_right, inner_smul_right, show ⟪w, v⟫ = ⟪v, w⟫ from real_inner_comm _ _, hvw,
      mul_zero, add_zero, real_inner_self_eq_norm_sq]
  have hw0 : w = 0 := by
    by_contra hw_ne
    have h1 := horth (‖w‖⁻¹ • w) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
      (norm_nonneg w)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)])
      (by rw [inner_smul_right, hvw, mul_zero])
    rw [inner_smul_left, starRingEnd_apply, star_trivial, hwR] at h1
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have : ‖w‖⁻¹ * ‖w‖ ^ 2 = ‖w‖ := by field_simp [hnorm_pos.ne']
    linarith
  have hvR : ⟪v, R⟫ = jadeObjective T v := by
    dsimp only [R]; rw [jadeObjective_def, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, inner_eq_dotProduct_je, toEuclideanLin_ofLp_je, sq]
  have hR_eq : R = (jadeObjective T v) • v := by
    conv_lhs => rw [hdecomp, hw0, zero_add, hvR]
  rw [jadeLagrangianGrad_def]
  change (4 : ℝ) • R - (2 * (2 * jadeObjective T v)) • v = 0
  rw [hR_eq, smul_smul]; ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring

private lemma jadeLagrangianGrad_whitenMeasure_std_eq_zero {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)}
    (hm : m ≠ 0) :
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let T₀ := thirdMomentSliceMatrix (whitenMeasure μ_z)
    let u := ‖m‖⁻¹ • m
    jadeLagrangianGrad T₀ u (2 * jadeObjective T₀ u) = 0 := by
  intro μ_z T₀ u
  let τ := ‖m‖ ^ 2; let β := mixtureBeta α₁ α₂; let γ := mixtureGamma α₁ α₂
  let Δ := (1 + β * τ) ^ (-(1 : ℝ) / 2)
  have hτ : 0 < τ := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have hu_rpow : u = τ ^ (-(1 : ℝ) / 2) • m := by
    dsimp only [u, τ]; rw [inv_norm_eq_rpow_sq]
  have hsum_m : ∑ k : Fin p, m k ^ 2 = τ := by
    dsimp only [τ]; rw [← dotProduct_ofLp_self_je, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ sq (m k)
  have hTk_u (k : Fin p) : (T₀ k).toEuclideanLin u =
      (β * γ * Δ ^ 3 * τ ^ ((1 : ℝ) / 2) * m k) • m := by
    ext i; rw [toEuclideanLin_ofLp_je, hu_rpow]
    simpa only [T₀, μ_z, τ, β, γ, Δ, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] using
      congrFun (thirdMomentSliceMatrix_whitened_mulVec hα₁ hα₂ hsum hm k) i
  have huTku (k : Fin p) : u.ofLp ⬝ᵥ (T₀ k).mulVec u.ofLp = β * γ * Δ ^ 3 * τ * m k := by
    rw [hu_rpow]; exact thirdMomentSliceMatrix_whitened_quad hα₁ hα₂ hsum hm k
  have hobj_eq : jadeObjective T₀ u = β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3 := by
    rw [jadeObjective_def]
    calc ∑ k : Fin p, (u.ofLp ⬝ᵥ (T₀ k).mulVec u.ofLp) ^ 2
        = ∑ k : Fin p, (β * γ * Δ ^ 3 * τ * m k) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [huTku k]
      _ = (β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 2) * ∑ k : Fin p, m k ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3 := by rw [hsum_m]; ring
  have hrpow : τ ^ ((1 : ℝ) / 2) * τ ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hτ]; norm_num
  have hrpow2 : τ ^ ((1 : ℝ) / 2) * τ ^ ((1 : ℝ) / 2) = τ := by
    rw [← Real.rpow_add hτ]; norm_num
  have hR_eq : ∑ k : Fin p, (u.ofLp ⬝ᵥ (T₀ k).mulVec u.ofLp) • (T₀ k).toEuclideanLin u =
      (jadeObjective T₀ u) • u := by
    rw [hobj_eq]
    ext i
    simp_rw [huTku, hTk_u]
    rw [hu_rpow]
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    calc ∑ k : Fin p, β * γ * Δ ^ 3 * τ * m k *
          (β * γ * Δ ^ 3 * τ ^ ((1 : ℝ) / 2) * m k * m.ofLp i)
        = (β ^ 2 * γ ^ 2 * Δ ^ 6 * τ * τ ^ ((1 : ℝ) / 2) * m.ofLp i) *
            ∑ k : Fin p, m k ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 2 * (τ ^ ((1 : ℝ) / 2) * 1) * m.ofLp i := by
          rw [hsum_m]; ring
      _ = β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 2 * (τ ^ ((1 : ℝ) / 2) *
            (τ ^ ((1 : ℝ) / 2) * τ ^ (-(1 : ℝ) / 2))) * m.ofLp i := by rw [hrpow]
      _ = β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3 * (τ ^ (-(1 : ℝ) / 2) * m.ofLp i) := by
          rw [← mul_assoc (τ ^ ((1 : ℝ) / 2)), hrpow2]; ring
  rw [jadeLagrangianGrad_def, hR_eq, smul_smul]; ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring

private lemma jadeLagrangianGrad_sub_eq {p : ℕ}
    (T T₀ : Fin p → Matrix (Fin p) (Fin p) ℝ) (u : EuclideanSpace ℝ (Fin p)) :
    let ΔT : Fin p → Matrix (Fin p) (Fin p) ℝ := fun k ↦ T k - T₀ k
    let a : Fin p → ℝ := fun k ↦ u.ofLp ⬝ᵥ (T₀ k).mulVec u.ofLp
    let d : Fin p → ℝ := fun k ↦ u.ofLp ⬝ᵥ (ΔT k).mulVec u.ofLp
    jadeLagrangianGrad T u (2 * jadeObjective T u) -
        jadeLagrangianGrad T₀ u (2 * jadeObjective T₀ u) =
      (4 : ℝ) • ((∑ k : Fin p, a k • (ΔT k).toEuclideanLin u) +
        (∑ k : Fin p, d k • (T₀ k).toEuclideanLin u) +
        (∑ k : Fin p, d k • (ΔT k).toEuclideanLin u) -
        (∑ k : Fin p, (d k ^ 2 + 2 * d k * a k)) • u) := by
  intro ΔT a d
  have hq (k : Fin p) : u.ofLp ⬝ᵥ (T k).mulVec u.ofLp = a k + d k := by
    dsimp only [a, d, ΔT]; rw [Matrix.sub_mulVec, dotProduct_sub]; ring
  have hl (k : Fin p) :
      (T k).toEuclideanLin u = (T₀ k).toEuclideanLin u + (ΔT k).toEuclideanLin u := by
    ext i
    simp only [ΔT, PiLp.add_apply, toEuclideanLin_ofLp_je, Matrix.sub_mulVec, Pi.sub_apply]
    ring
  ext i
  rw [jadeLagrangianGrad_def, jadeLagrangianGrad_def, jadeObjective_def, jadeObjective_def]
  simp_rw [hq, hl]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, mul_add, mul_sub, add_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [a]; ring

private lemma jadeLagrangianGrad_taylor_bound {p : ℕ}
    {T : Fin p → Matrix (Fin p) (Fin p) ℝ} (hT : ∀ k, (T k).IsSymm)
    {u δ : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) (hδ : ‖δ‖ ≤ 2) :
    ‖jadeLagrangianGrad T (u + δ) (2 * jadeObjective T (u + δ)) -
      jadeLagrangianGrad T u (2 * jadeObjective T u) -
      (jadeHessianMatrix T u)ᵀ.toEuclideanLin δ‖ ≤
      260 * (∑ k : Fin p, ‖T k‖ ^ 2) * ‖δ‖ ^ 2 := by
  let y k := (T k).toEuclideanLin u; let z k := (T k).toEuclideanLin δ
  let a k := ⟪u, y k⟫; let b k := 2 * ⟪y k, δ⟫; let c k := ⟪δ, z k⟫
  have hsym_yz (k : Fin p) : ⟪u, z k⟫ = ⟪y k, δ⟫ := by
    dsimp only [y, z]; rw [inner_toEuclideanLin_left, (hT k).eq]
  have hq_u (k : Fin p) : u.ofLp ⬝ᵥ (T k).mulVec u.ofLp = a k := by
    dsimp only [a, y]; rw [inner_eq_dotProduct_je, toEuclideanLin_ofLp_je]
  have hq_ud (k : Fin p) : (u + δ).ofLp ⬝ᵥ (T k).mulVec (u + δ).ofLp = a k + b k + c k := by
    change (u + δ).ofLp ⬝ᵥ ((T k).toEuclideanLin (u + δ)).ofLp = _
    rw [← inner_eq_dotProduct_je, map_add]
    change ⟪u + δ, y k + z k⟫ = _
    have hdy : ⟪δ, y k⟫ = ⟪y k, δ⟫ := real_inner_comm _ _
    rw [inner_add_left, inner_add_right, inner_add_right, hsym_yz k, hdy]
    dsimp only [a, b, c]; ring
  have hHT : (jadeHessianMatrix T u)ᵀ.toEuclideanLin δ =
      (4 : ℝ) • ∑ k : Fin p, (b k • y k + a k • z k - (2 * a k * b k) • u - a k ^ 2 • δ) := by
    ext i
    rw [toEuclideanLin_ofLp_je, jadeHessianMatrix_def, Matrix.transpose_smul,
      Matrix.transpose_sum, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply,
      PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [transpose_sub, transpose_add, transpose_smul, transpose_vecMulVec, transpose_one,
      (hT k).eq, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    dsimp only [a, b, y, z]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_eq_dotProduct_je, toEuclideanLin_ofLp_je]
    ring
  let term k := c k • y k + (b k + c k) • z k -
    (b k ^ 2 + 2 * a k * c k + 2 * b k * c k + c k ^ 2) • u -
    (2 * a k * b k + b k ^ 2 + 2 * a k * c k + 2 * b k * c k + c k ^ 2) • δ
  have hexact : jadeLagrangianGrad T (u + δ) (2 * jadeObjective T (u + δ)) -
        jadeLagrangianGrad T u (2 * jadeObjective T u) -
        (jadeHessianMatrix T u)ᵀ.toEuclideanLin δ =
      (4 : ℝ) • ∑ k : Fin p, term k := by
    ext i
    rw [jadeLagrangianGrad_def, jadeLagrangianGrad_def, jadeObjective_def, jadeObjective_def, hHT]
    simp_rw [hq_ud, hq_u, map_add]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      smul_eq_mul, mul_add, mul_sub, add_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [term, a, y, z]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_eq_dotProduct_je, toEuclideanLin_ofLp_je]
    ring
  have hterm_le (k : Fin p) : ‖term k‖ ≤ 63 * ‖T k‖ ^ 2 * ‖δ‖ ^ 2 := by
    have hy_le : ‖y k‖ ≤ ‖T k‖ := by simpa only [hu, mul_one] using norm_toEuclideanLin_le (T k) u
    have hz_le : ‖z k‖ ≤ ‖T k‖ * ‖δ‖ := norm_toEuclideanLin_le (T k) δ
    have ha_le : |a k| ≤ ‖T k‖ := by
      calc |⟪u, y k⟫| ≤ ‖u‖ * ‖y k‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖T k‖ := by rw [hu]; gcongr
        _ = ‖T k‖ := one_mul _
    have hb_le : |b k| ≤ 2 * ‖T k‖ * ‖δ‖ := by
      dsimp only [b]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [abs_real_inner_le_norm (y k) δ, norm_nonneg δ]
    have hc_le : |c k| ≤ ‖T k‖ * ‖δ‖ ^ 2 := by
      nlinarith [abs_real_inner_le_norm δ (z k), norm_nonneg δ]
    have hδ_nn := norm_nonneg δ; have hT_nn := norm_nonneg (T k)
    have hδ3 : ‖δ‖ ^ 3 ≤ 2 * ‖δ‖ ^ 2 := by nlinarith [sq_nonneg ‖δ‖]
    have hδ4 : ‖δ‖ ^ 4 ≤ 4 * ‖δ‖ ^ 2 := by nlinarith [sq_nonneg ‖δ‖]
    have h1 : ‖c k • y k‖ ≤ ‖T k‖ ^ 2 * ‖δ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [mul_le_mul hc_le hy_le (norm_nonneg _) (by positivity)]
    have h2 : ‖(b k + c k) • z k‖ ≤ 4 * ‖T k‖ ^ 2 * ‖δ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hbc : |b k + c k| ≤ 4 * ‖T k‖ * ‖δ‖ := by
        have ht := abs_add_le (b k) (c k)
        nlinarith [mul_nonneg hT_nn hδ_nn]
      nlinarith [mul_le_mul hbc hz_le (norm_nonneg _) (by positivity)]
    have hpoly : |b k ^ 2 + 2 * a k * c k + 2 * b k * c k + c k ^ 2| ≤
        18 * ‖T k‖ ^ 2 * ‖δ‖ ^ 2 := by
      have htri : |b k ^ 2 + 2 * a k * c k + 2 * b k * c k + c k ^ 2| ≤
          |b k| ^ 2 + 2 * |a k| * |c k| + 2 * |b k| * |c k| + |c k| ^ 2 := by
        have ht := (abs_add_le (b k ^ 2 + 2 * a k * c k + 2 * b k * c k) (c k ^ 2)).trans
          (add_le_add ((abs_add_le (b k ^ 2 + 2 * a k * c k) (2 * b k * c k)).trans
            (add_le_add (abs_add_le (b k ^ 2) (2 * a k * c k)) le_rfl)) le_rfl)
        simpa only [abs_pow, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc] using ht
      have h11 : |b k| ^ 2 ≤ 4 * ‖T k‖ ^ 2 * ‖δ‖ ^ 2 := by nlinarith [abs_nonneg (b k)]
      have h12 : |a k| * |c k| ≤ ‖T k‖ ^ 2 * ‖δ‖ ^ 2 := by
        nlinarith [mul_le_mul ha_le hc_le (abs_nonneg _) hT_nn]
      have h13 : |b k| * |c k| ≤ 2 * ‖T k‖ ^ 2 * ‖δ‖ ^ 3 := by
        nlinarith [mul_le_mul hb_le hc_le (abs_nonneg _) (by positivity)]
      have h14 : |c k| ^ 2 ≤ ‖T k‖ ^ 2 * ‖δ‖ ^ 4 := by nlinarith [abs_nonneg (c k)]
      nlinarith [sq_nonneg ‖T k‖]
    have h3 : ‖(b k ^ 2 + 2 * a k * c k + 2 * b k * c k + c k ^ 2) • u‖ ≤
        18 * ‖T k‖ ^ 2 * ‖δ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; exact hpoly
    have h4 : ‖(2 * a k * b k + b k ^ 2 + 2 * a k * c k + 2 * b k * c k + c k ^ 2) • δ‖ ≤
        40 * ‖T k‖ ^ 2 * ‖δ‖ ^ 2 := by
      have hab : |2 * a k * b k| ≤ 4 * ‖T k‖ ^ 2 * ‖δ‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [mul_le_mul ha_le hb_le (abs_nonneg _) hT_nn]
      have hcoef : |2 * a k * b k + b k ^ 2 + 2 * a k * c k + 2 * b k * c k + c k ^ 2| ≤
          4 * ‖T k‖ ^ 2 * ‖δ‖ + 18 * ‖T k‖ ^ 2 * ‖δ‖ ^ 2 := by
        have ht := abs_add_le (2 * a k * b k) (b k ^ 2 + 2 * a k * c k + 2 * b k * c k + c k ^ 2)
        rw [show 2 * a k * b k + (b k ^ 2 + 2 * a k * c k + 2 * b k * c k + c k ^ 2) =
          2 * a k * b k + b k ^ 2 + 2 * a k * c k + 2 * b k * c k + c k ^ 2 by ring] at ht
        linarith
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_right hcoef hδ_nn, sq_nonneg ‖T k‖]
    have htri : ‖term k‖ ≤ ‖c k • y k‖ + ‖(b k + c k) • z k‖ +
        ‖(b k ^ 2 + 2 * a k * c k + 2 * b k * c k + c k ^ 2) • u‖ +
        ‖(2 * a k * b k + b k ^ 2 + 2 * a k * c k + 2 * b k * c k + c k ^ 2) • δ‖ :=
      (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    linarith
  rw [hexact, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  calc 4 * ‖∑ k : Fin p, term k‖
      ≤ 4 * ∑ k : Fin p, ‖term k‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ 4 * ∑ k : Fin p, (63 * ‖T k‖ ^ 2 * ‖δ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm_le k) (by norm_num)
    _ = 252 * (∑ k : Fin p, ‖T k‖ ^ 2) * ‖δ‖ ^ 2 := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ 260 * (∑ k : Fin p, ‖T k‖ ^ 2) * ‖δ‖ ^ 2 := by gcongr; norm_num

private lemma jadeHessianMatrix_transpose_sub_bound {p : ℕ}
    {T T₀ : Fin p → Matrix (Fin p) (Fin p) ℝ} (hT : ∀ k, (T k).IsSymm)
    (hT₀ : ∀ k, (T₀ k).IsSymm) {u : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) :
    ‖(jadeHessianMatrix T u)ᵀ - (jadeHessianMatrix T₀ u)ᵀ‖ ≤
      (4 * (7 + ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖)) *
        ∑ k : Fin p, (‖T k - T₀ k‖ + 2 * ‖T₀ k‖) * ‖T k - T₀ k‖ := by
  let y (S : Fin p → Matrix (Fin p) (Fin p) ℝ) (k : Fin p) := (S k).toEuclideanLin u
  let a (S : Fin p → Matrix (Fin p) (Fin p) ℝ) (k : Fin p) := u.ofLp ⬝ᵥ (S k).mulVec u.ofLp
  have hy_le (S : Fin p → Matrix (Fin p) (Fin p) ℝ) (k : Fin p) : ‖y S k‖ ≤ ‖S k‖ := by
    simpa only [hu, mul_one] using norm_toEuclideanLin_le (S k) u
  have ha_le (S : Fin p → Matrix (Fin p) (Fin p) ℝ) (k : Fin p) : |a S k| ≤ ‖S k‖ := by
    simpa only [hu, mul_one] using abs_dotProduct_mulVec_le u u (S k)
  have hT_le (k : Fin p) : ‖T k‖ ≤ ‖T k - T₀ k‖ + ‖T₀ k‖ := by
    simpa only [sub_add_cancel] using norm_add_le (T k - T₀ k) (T₀ k)
  have hvec_diff (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin p)) :
      ‖Matrix.vecMulVec x₁.ofLp y₁.ofLp - Matrix.vecMulVec x₂.ofLp y₂.ofLp‖ ≤
        ‖x₁ - x₂‖ * ‖y₁‖ + ‖x₂‖ * ‖y₁ - y₂‖ := by
    have heq : Matrix.vecMulVec x₁.ofLp y₁.ofLp - Matrix.vecMulVec x₂.ofLp y₂.ofLp =
        Matrix.vecMulVec (x₁ - x₂).ofLp y₁.ofLp + Matrix.vecMulVec x₂.ofLp (y₁ - y₂).ofLp := by
      ext i j; simp [Matrix.vecMulVec_apply]; ring
    rw [heq]; exact (norm_add_le _ _).trans (add_le_add (norm_vecMulVec_le _ _)
      (norm_vecMulVec_le _ _))
  have hterm (k : Fin p) :
      ‖((2 : ℝ) • Matrix.vecMulVec (y T k).ofLp (y T k).ofLp + a T k • T k -
          (4 * a T k) • Matrix.vecMulVec u.ofLp (y T k).ofLp -
          a T k ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) -
        ((2 : ℝ) • Matrix.vecMulVec (y T₀ k).ofLp (y T₀ k).ofLp + a T₀ k • T₀ k -
          (4 * a T₀ k) • Matrix.vecMulVec u.ofLp (y T₀ k).ofLp -
          a T₀ k ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ))‖ ≤
        (7 + ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖) * ((‖T k - T₀ k‖ + 2 * ‖T₀ k‖) * ‖T k - T₀ k‖) := by
    have hdy : ‖y T k - y T₀ k‖ ≤ ‖T k - T₀ k‖ := by
      have heq : y T k - y T₀ k = (T k - T₀ k).toEuclideanLin u := by
        ext i; dsimp only [y]; rw [PiLp.sub_apply, toEuclideanLin_ofLp_je, toEuclideanLin_ofLp_je,
          toEuclideanLin_ofLp_je, Matrix.sub_mulVec, Pi.sub_apply]
      rw [heq]; simpa only [hu, mul_one] using norm_toEuclideanLin_le (T k - T₀ k) u
    have hda : |a T k - a T₀ k| ≤ ‖T k - T₀ k‖ := by
      have heq : a T k - a T₀ k = u.ofLp ⬝ᵥ (T k - T₀ k).mulVec u.ofLp := by
        dsimp only [a]; rw [Matrix.sub_mulVec, dotProduct_sub]
      rw [heq]; simpa only [hu, mul_one] using abs_dotProduct_mulVec_le u u (T k - T₀ k)
    have ht1 : ‖Matrix.vecMulVec (y T k).ofLp (y T k).ofLp -
        Matrix.vecMulVec (y T₀ k).ofLp (y T₀ k).ofLp‖ ≤
        (‖T k - T₀ k‖ + 2 * ‖T₀ k‖) * ‖T k - T₀ k‖ := by
      have hb := hvec_diff (y T k) (y T k) (y T₀ k) (y T₀ k)
      have h_1 : ‖y T k - y T₀ k‖ * ‖y T k‖ ≤ ‖T k - T₀ k‖ * (‖T k - T₀ k‖ + ‖T₀ k‖) :=
        mul_le_mul hdy ((hy_le T k).trans (hT_le k)) (norm_nonneg _) (norm_nonneg _)
      have h_2 : ‖y T₀ k‖ * ‖y T k - y T₀ k‖ ≤ ‖T₀ k‖ * ‖T k - T₀ k‖ :=
        mul_le_mul (hy_le T₀ k) hdy (norm_nonneg _) (norm_nonneg _)
      linarith
    have ht2 : ‖a T k • T k - a T₀ k • T₀ k‖ ≤ (‖T k - T₀ k‖ + 2 * ‖T₀ k‖) * ‖T k - T₀ k‖ := by
      rw [show a T k • T k - a T₀ k • T₀ k = (a T k - a T₀ k) • T k + a T₀ k • (T k - T₀ k) by
        ext i j; simp; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h_1 := mul_le_mul hda (hT_le k) (norm_nonneg _) (norm_nonneg _)
      have h_2 := mul_le_mul (ha_le T₀ k) (le_refl ‖T k - T₀ k‖) (norm_nonneg _) (norm_nonneg _)
      linarith
    have ht3 : ‖(4 * a T k) • Matrix.vecMulVec u.ofLp (y T k).ofLp -
        (4 * a T₀ k) • Matrix.vecMulVec u.ofLp (y T₀ k).ofLp‖ ≤
        4 * ((‖T k - T₀ k‖ + 2 * ‖T₀ k‖) * ‖T k - T₀ k‖) := by
      rw [show (4 * a T k) • Matrix.vecMulVec u.ofLp (y T k).ofLp -
          (4 * a T₀ k) • Matrix.vecMulVec u.ofLp (y T₀ k).ofLp =
          (4 : ℝ) • ((a T k - a T₀ k) • Matrix.vecMulVec u.ofLp (y T k).ofLp +
            a T₀ k • Matrix.vecMulVec u.ofLp (y T k - y T₀ k).ofLp) by
        ext i j; simp [Matrix.vecMulVec_apply]; ring,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by norm_num)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |a T k - a T₀ k| * ‖Matrix.vecMulVec u.ofLp (y T k).ofLp‖ ≤
          ‖T k - T₀ k‖ * (‖T k - T₀ k‖ + ‖T₀ k‖) :=
        mul_le_mul hda ((norm_vecMulVec_le u (y T k)).trans (by
          rw [hu, one_mul]; exact (hy_le T k).trans (hT_le k))) (norm_nonneg _) (norm_nonneg _)
      have h2 : |a T₀ k| * ‖Matrix.vecMulVec u.ofLp (y T k - y T₀ k).ofLp‖ ≤
          ‖T₀ k‖ * ‖T k - T₀ k‖ :=
        mul_le_mul (ha_le T₀ k) ((norm_vecMulVec_le u _).trans (by rw [hu, one_mul]; exact hdy))
          (norm_nonneg _) (norm_nonneg _)
      linarith
    have ht4 : ‖a T k ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) -
        a T₀ k ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤
        ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ * ((‖T k - T₀ k‖ + 2 * ‖T₀ k‖) * ‖T k - T₀ k‖) := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [show a T k ^ 2 - a T₀ k ^ 2 = (a T k + a T₀ k) * (a T k - a T₀ k) by ring, abs_mul]
      have hsum_a : |a T k + a T₀ k| ≤ ‖T k - T₀ k‖ + 2 * ‖T₀ k‖ := by
        have := abs_add_le (a T k) (a T₀ k)
        linarith [(ha_le T k).trans (hT_le k), ha_le T₀ k]
      exact mul_le_mul hsum_a hda (abs_nonneg _) (by positivity)
    have hsplit :
        ((2 : ℝ) • Matrix.vecMulVec (y T k).ofLp (y T k).ofLp + a T k • T k -
            (4 * a T k) • Matrix.vecMulVec u.ofLp (y T k).ofLp -
            a T k ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) -
          ((2 : ℝ) • Matrix.vecMulVec (y T₀ k).ofLp (y T₀ k).ofLp + a T₀ k • T₀ k -
            (4 * a T₀ k) • Matrix.vecMulVec u.ofLp (y T₀ k).ofLp -
            a T₀ k ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) =
        (2 : ℝ) • (Matrix.vecMulVec (y T k).ofLp (y T k).ofLp -
            Matrix.vecMulVec (y T₀ k).ofLp (y T₀ k).ofLp) +
          (a T k • T k - a T₀ k • T₀ k) -
          ((4 * a T k) • Matrix.vecMulVec u.ofLp (y T k).ofLp -
            (4 * a T₀ k) • Matrix.vecMulVec u.ofLp (y T₀ k).ofLp) -
          (a T k ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) -
            a T₀ k ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) := by ext i j; simp; ring
    rw [hsplit]
    have htri := (norm_sub_le
        ((2 : ℝ) • (Matrix.vecMulVec (y T k).ofLp (y T k).ofLp -
            Matrix.vecMulVec (y T₀ k).ofLp (y T₀ k).ofLp) +
          (a T k • T k - a T₀ k • T₀ k) -
          ((4 * a T k) • Matrix.vecMulVec u.ofLp (y T k).ofLp -
            (4 * a T₀ k) • Matrix.vecMulVec u.ofLp (y T₀ k).ofLp))
        (a T k ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) -
          a T₀ k ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ))).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    linarith
  have htr_eq (S : Fin p → Matrix (Fin p) (Fin p) ℝ) (hS : ∀ k, (S k).IsSymm) :
      (jadeHessianMatrix S u)ᵀ = (4 : ℝ) • ∑ k : Fin p,
        ((2 : ℝ) • Matrix.vecMulVec (y S k).ofLp (y S k).ofLp + a S k • S k -
          (4 * a S k) • Matrix.vecMulVec u.ofLp (y S k).ofLp -
          a S k ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
    rw [jadeHessianMatrix_def, transpose_smul, transpose_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [transpose_sub, transpose_add, transpose_smul, transpose_vecMulVec, transpose_one,
      (hS k).eq]; rfl
  rw [htr_eq T hT, htr_eq T₀ hT₀, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  calc 4 * ‖∑ k : Fin p, _‖
      ≤ 4 * ∑ k : Fin p, ‖_‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ 4 * ∑ k : Fin p, (7 + ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖) *
          ((‖T k - T₀ k‖ + 2 * ‖T₀ k‖) * ‖T k - T₀ k‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

private lemma std_jadeLagrangianGrad_isBigOInProb {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let u := ‖m‖⁻¹ • m
    let T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
      fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (fun i : Fin n ↦ z i.1 ω))
    IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • jadeLagrangianGrad (T_hat n ω) u (2 * jadeObjective (T_hat n ω) u)) := by
  dsimp only
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  set u : EuclideanSpace ℝ (Fin p) := ‖m‖⁻¹ • m
  let T₀ := thirdMomentSliceMatrix
    (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1))
  let T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (fun i : Fin n ↦ z i.1 ω))
  have hg₀ := jadeLagrangianGrad_whitenMeasure_std_eq_zero hα₁ hα₂.le hsum hm
  dsimp only at hg₀
  let a : Fin p → ℝ := fun k ↦ u.ofLp ⬝ᵥ (T₀ k).mulVec u.ofLp
  have hterm_O (k : Fin p) : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      a k • ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin u) +
      (u.ofLp ⬝ᵥ (Real.sqrt n • (T_hat n ω k - T₀ k)).mulVec u.ofLp) • ((T₀ k).toEuclideanLin u) +
      (u.ofLp ⬝ᵥ (Real.sqrt n • (T_hat n ω k - T₀ k)).mulVec u.ofLp) •
        ((T_hat n ω k - T₀ k).toEuclideanLin u) -
      ((u.ofLp ⬝ᵥ (Real.sqrt n • (T_hat n ω k - T₀ k)).mulVec u.ofLp) *
          (u.ofLp ⬝ᵥ (T_hat n ω k - T₀ k).mulVec u.ofLp) +
        2 * (u.ofLp ⬝ᵥ (Real.sqrt n • (T_hat n ω k - T₀ k)).mulVec u.ofLp) * a k) • u) := by
    have ⟨hT_O, hT_o⟩ := std_sampleThirdMomentSlice_isBigOInProb hα₁ hα₂.le hsum m hz k
    have hl_O := isBigOInProb_toEuclideanLin u hT_O
    have hl_o := isLittleOInProb_toEuclideanLin u hT_o
    have hd_O := isBigOInProb_dotProduct_mulVec u u hT_O
    have hd_o := isLittleOInProb_dotProduct_mulVec u u hT_o
    exact (((hl_O.const_smul (a k)).add
        (hd_O.smul (IsBigOInProb.const ((T₀ k).toEuclideanLin u)))).add
      (IsBigOInProb.of_isLittleOInProb (hd_O.smul_isLittleOInProb hl_o))).sub
      (((IsBigOInProb.of_isLittleOInProb (hd_O.mul_isLittleOInProb hd_o)).add
        ((hd_O.const_smul 2).mul (IsBigOInProb.const (a k)))).smul (IsBigOInProb.const u))
  refine ((isBigOInProb_sum hterm_O).const_smul 4).congr_ae_eventually
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hsub := jadeLagrangianGrad_sub_eq (T_hat n ω) T₀ u
  dsimp only [T_hat] at hsub
  rw [hg₀, sub_zero] at hsub
  have hcomm (v : EuclideanSpace ℝ (Fin p)) :
      Real.sqrt n • ((4 : ℝ) • v) = (4 : ℝ) • (Real.sqrt n • v) := by
    rw [smul_smul, mul_comm, ← smul_smul]
  symm
  rw [hsub, hcomm]; congr 1
  ext i
  dsimp only [T_hat, a]
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, toEuclideanLin_ofLp_je, Matrix.smul_mulVec, dotProduct_smul, Pi.smul_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [mul_sub, mul_add, mul_add]
  congr 1
  · congr 1
    · congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma lagrangian_delta_bound_step {p : ℕ} {H H_hat : Matrix (Fin p) (Fin p) ℝ}
    {g δ : EuclideanSpace ℝ (Fin p)} {C_T s K_g K : ℝ}
    (hH_inv : H⁻¹ * H = 1)
    (hrem : ‖-g - H_hat.toEuclideanLin δ‖ ≤ C_T * ‖δ‖ ^ 2)
    (hs : 0 ≤ s) (hKg : 0 < K_g) (hK : K = 2 * (‖H⁻¹‖ + 1) * K_g)
    (hg : s * ‖g‖ ≤ K_g) (herr : ‖H⁻¹‖ * ‖H_hat - H‖ + ‖H⁻¹‖ * C_T * ‖δ‖ ≤ 1 / 2) :
    s * ‖δ‖ ≤ K := by
  have hδ_id : δ = H⁻¹.toEuclideanLin (-g) -
      H⁻¹.toEuclideanLin ((H_hat - H).toEuclideanLin δ) -
      H⁻¹.toEuclideanLin (-g - H_hat.toEuclideanLin δ) := by
    have h1 : H.toEuclideanLin δ = (-g) - (H_hat - H).toEuclideanLin δ -
        (-g - H_hat.toEuclideanLin δ) := by
      ext i; simp only [PiLp.sub_apply, toEuclideanLin_ofLp_je, Matrix.sub_mulVec, Pi.sub_apply]
      ring
    have h2 := congrArg H⁻¹.toEuclideanLin h1
    rwa [← toEuclideanLin_mul_apply, hH_inv, toEuclideanLin_one_je, map_sub, map_sub] at h2
  have ht1 : ‖H⁻¹.toEuclideanLin (-g)‖ ≤ ‖H⁻¹‖ * ‖g‖ := by
    simpa only [norm_neg] using norm_toEuclideanLin_le H⁻¹ (-g)
  have ht2 : ‖H⁻¹.toEuclideanLin ((H_hat - H).toEuclideanLin δ)‖ ≤
      (‖H⁻¹‖ * ‖H_hat - H‖) * ‖δ‖ :=
    calc ‖H⁻¹.toEuclideanLin ((H_hat - H).toEuclideanLin δ)‖
        ≤ ‖H⁻¹‖ * ‖(H_hat - H).toEuclideanLin δ‖ := norm_toEuclideanLin_le _ _
      _ ≤ ‖H⁻¹‖ * (‖H_hat - H‖ * ‖δ‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _) (norm_nonneg _)
      _ = (‖H⁻¹‖ * ‖H_hat - H‖) * ‖δ‖ := (mul_assoc _ _ _).symm
  have ht3 : ‖H⁻¹.toEuclideanLin (-g - H_hat.toEuclideanLin δ)‖ ≤ (‖H⁻¹‖ * C_T * ‖δ‖) * ‖δ‖ :=
    calc ‖H⁻¹.toEuclideanLin (-g - H_hat.toEuclideanLin δ)‖
        ≤ ‖H⁻¹‖ * ‖-g - H_hat.toEuclideanLin δ‖ := norm_toEuclideanLin_le _ _
      _ ≤ ‖H⁻¹‖ * (C_T * ‖δ‖ ^ 2) := mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
      _ = (‖H⁻¹‖ * C_T * ‖δ‖) * ‖δ‖ := by ring
  have htri : ‖δ‖ ≤ ‖H⁻¹.toEuclideanLin (-g)‖ +
      ‖H⁻¹.toEuclideanLin ((H_hat - H).toEuclideanLin δ)‖ +
      ‖H⁻¹.toEuclideanLin (-g - H_hat.toEuclideanLin δ)‖ := by
    conv_lhs => rw [hδ_id]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hbound : ‖δ‖ ≤ ‖H⁻¹‖ * ‖g‖ + (‖H⁻¹‖ * ‖H_hat - H‖ + ‖H⁻¹‖ * C_T * ‖δ‖) * ‖δ‖ := by
    linarith
  have hd2 : ‖δ‖ ≤ 2 * (‖H⁻¹‖ * ‖g‖) := by
    have hnn := norm_nonneg δ
    nlinarith
  calc s * ‖δ‖ ≤ s * (2 * (‖H⁻¹‖ * ‖g‖)) := mul_le_mul_of_nonneg_left hd2 hs
    _ = 2 * ‖H⁻¹‖ * (s * ‖g‖) := by ring
    _ ≤ 2 * ‖H⁻¹‖ * K_g := mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ K := by rw [hK]; nlinarith [norm_nonneg H⁻¹]

/-- **Lagrangian asymptotic expansion (`\eqref{eq:JADE_expansion}`, `main.tex` lines 1810–1815)**:
for any unit maximizer sequence $\mathbf{u}_n$ of the whitened sample 3-JADE objective under the
standardized Gaussian location mixture,
$-\sqrt{n}\nabla\ell_n(\mathbf{u}) - \mathbf{H}\sqrt{n}(s_n \mathbf{u}_n - \mathbf{u}) = o_P(1)$.
-/
theorem jade_lagrangian_expansion {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z)
    {u_n : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hu_n : ∀ n ω, IsJadeUnitMaximizer
      (sampleThirdMomentSliceMatrix (whitenSample (fun i : Fin n ↦ z i.1 ω))) (u_n n ω)) :
    let u := ‖m‖⁻¹ • m
    let s_z : ℕ → Ω → ℝ := fun n ω ↦ if 0 ≤ ⟪u_n n ω, u⟫ then 1 else -1
    let T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
      fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (fun i : Fin n ↦ z i.1 ω))
    IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (-Real.sqrt n • jadeLagrangianGrad (T_hat n ω) u (2 * jadeObjective (T_hat n ω) u)) -
        (jadeHessianLimit α₁ α₂ m).toEuclideanLin (Real.sqrt n • (s_z n ω • u_n n ω - u))) := by
  dsimp only
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  set u : EuclideanSpace ℝ (Fin p) := ‖m‖⁻¹ • m
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg m)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
  let s_z : ℕ → Ω → ℝ := fun n ω ↦ if 0 ≤ ⟪u_n n ω, u⟫ then 1 else -1
  let δ : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦ s_z n ω • u_n n ω - u
  let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  let T₀ := thirdMomentSliceMatrix (whitenMeasure μ_z)
  let T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (fun i : Fin n ↦ z i.1 ω))
  let H := jadeHessianLimit α₁ α₂ m
  let H_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ := fun n ω ↦ (jadeHessianMatrix (T_hat n ω) u)ᵀ
  have hT_o (k : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ T_hat n ω k - T₀ k) :=
    (std_sampleThirdMomentSlice_isBigOInProb hα₁ hα₂.le hsum m hz k).2
  have hT_bigO (k : Fin p) := isBigOInProb_const_add_of_isLittleOInProb (hT_o k)
  have hδ_o := jade_sample_consistency hα₂ hα hsum hm hz hu_n
  have hT₀_symm (k : Fin p) : (T₀ k).IsSymm := isSymm_thirdMomentSliceMatrix _ k
  have hT_symm (n : ℕ) (ω : Ω) (k : Fin p) : (T_hat n ω k).IsSymm :=
    isSymm_sampleThirdMomentSliceMatrix _ k
  have hg_hat_O := std_jadeLagrangianGrad_isBigOInProb hα₂ hα hsum hm hz
  have hD_o : IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ ∑ k : Fin p, (‖T_hat n ω k - T₀ k‖ + 2 * ‖T₀ k‖) * ‖T_hat n ω k - T₀ k‖) :=
    isLittleOInProb_sum fun k ↦
      ((IsBigOInProb.of_isLittleOInProb (isLittleOInProb_norm_iff.mpr (hT_o k))).add
        (IsBigOInProb.const _)).mul_isLittleOInProb (isLittleOInProb_norm_iff.mpr (hT_o k))
  have hH_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ H_hat n ω - H) := by
    have hH_eq : H = (jadeHessianMatrix T₀ u)ᵀ := by
      have hHu : u = (‖m‖ ^ 2) ^ (-(1 : ℝ) / 2) • m := by
        dsimp only [u]; rw [inv_norm_eq_rpow_sq]
      have hsymm : Hᵀ = H := by
        dsimp only [H]; rw [jadeHessianLimit_eq hα₁ hα₂.le hsum hm, transpose_smul, transpose_add,
          transpose_one, transpose_smul, transpose_vecMulVec]
      calc H = Hᵀ := hsymm.symm
        _ = (jadeHessianMatrix T₀ u)ᵀ := by dsimp only [H]; rw [jadeHessianLimit_def, ← hHu]
    refine hD_o.of_norm_le (C := 4 * (7 + ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖)) (by positivity)
      (Eventually.of_forall fun n ω ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)]
    dsimp only [H_hat]; rw [hH_eq]
    exact jadeHessianMatrix_transpose_sub_bound (hT_symm n ω) hT₀_symm hu
  have hC_T_bigO : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ (260 : ℝ) * ∑ k : Fin p, ‖T_hat n ω k‖ ^ 2) :=
    (isBigOInProb_sum fun k ↦ ((isBigOInProb_norm_iff.mpr (hT_bigO k)).mul
      (isBigOInProb_norm_iff.mpr (hT_bigO k))).congr_ae_eventually
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ (sq _).symm)).const_smul 260
  have hH_inv_mul : H⁻¹ * H = 1 :=
    Matrix.nonsing_inv_mul H
      ((Matrix.isUnit_iff_isUnit_det H).mp (jadeHessianLimit_isUnit hα₂ hα hsum hm))
  have hrem_bd (n : ℕ) (ω : Ω) :
      ‖-jadeLagrangianGrad (T_hat n ω) u (2 * jadeObjective (T_hat n ω) u) -
          (H_hat n ω).toEuclideanLin (δ n ω)‖ ≤
        (260 * ∑ k : Fin p, ‖T_hat n ω k‖ ^ 2) * ‖δ n ω‖ ^ 2 := by
    have hcrit : jadeLagrangianGrad (T_hat n ω) (u + δ n ω)
        (2 * jadeObjective (T_hat n ω) (u + δ n ω)) = 0 := by
      have hud : u + δ n ω = s_z n ω • u_n n ω := by dsimp only [δ]; abel
      rw [hud]
      refine isJadeUnitMaximizer_critical_point (hT_symm n ω)
        (isJadeUnitMaximizer_smul_of_mem (hu_n n ω) ?_)
      dsimp only [s_z]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hδ_le2 : ‖δ n ω‖ ≤ 2 := by
      have hun := (isJadeUnitMaximizer_iff _ _).mp (hu_n n ω) |>.1
      have hs_abs : |s_z n ω| = 1 := by dsimp only [s_z]; split_ifs <;> norm_num
      have hsn : ‖s_z n ω • u_n n ω‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, hs_abs, hun, mul_one]
      calc ‖δ n ω‖ ≤ ‖s_z n ω • u_n n ω‖ + ‖u‖ := norm_sub_le _ _
        _ = 2 := by rw [hsn, hu]; norm_num
    have htb := jadeLagrangianGrad_taylor_bound (hT_symm n ω) hu hδ_le2
    rwa [hcrit, zero_sub] at htb
  have hδ_bigO : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • δ n ω) := by
    let err : ℕ → Ω → ℝ := fun n ω ↦
      ‖H⁻¹‖ * ‖H_hat n ω - H‖ + ‖H⁻¹‖ * (260 * ∑ k : Fin p, ‖T_hat n ω k‖ ^ 2) * ‖δ n ω‖
    have herr_o : IsLittleOInProb (fun _ : ℕ ↦ P) err :=
      ((isLittleOInProb_norm_iff.mpr hH_o).const_smul ‖H⁻¹‖).add
        ((hC_T_bigO.const_smul ‖H⁻¹‖).mul_isLittleOInProb (isLittleOInProb_norm_iff.mpr hδ_o))
    rw [isBigOInProb_def]; intro η hη
    obtain ⟨K_g, hKg_pos, hev_g⟩ := (isBigOInProb_def _ _).mp hg_hat_O (η / 2) (half_pos hη)
    have hev_err : ∀ᶠ n in atTop, P.real {ω | (1 / 2 : ℝ) ≤ ‖err n ω‖} < η / 2 :=
      ((isLittleOInProb_def _ _).mp herr_o (1 / 2) (by norm_num)).eventually
        (gt_mem_nhds (half_pos hη))
    let K : ℝ := 2 * (‖H⁻¹‖ + 1) * K_g
    refine ⟨K, by positivity, ?_⟩
    filter_upwards [hev_g, hev_err] with n hn_g hn_err
    have hsub : {ω | K < ‖Real.sqrt n • δ n ω‖} ⊆
        {ω | K_g < ‖Real.sqrt n • jadeLagrangianGrad (T_hat n ω) u
            (2 * jadeObjective (T_hat n ω) u)‖} ∪ {ω | (1 / 2 : ℝ) ≤ ‖err n ω‖} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
      have herr_le : err n ω ≤ 1 / 2 := by
        have hnn : 0 ≤ err n ω := add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (mul_nonneg (norm_nonneg _)
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (norm_nonneg _))
        have hnr := hnot.2.le; rwa [Real.norm_of_nonneg hnn] at hnr
      have hg_not : Real.sqrt n * ‖jadeLagrangianGrad (T_hat n ω) u
          (2 * jadeObjective (T_hat n ω) u)‖ ≤ K_g := by
        simpa only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hnot.1
      have hle_K : ‖Real.sqrt n • δ n ω‖ ≤ K := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact lagrangian_delta_bound_step hH_inv_mul (hrem_bd n ω)
          (Real.sqrt_nonneg _) hKg_pos rfl hg_not herr_le
      exact not_le_of_gt hω hle_K
    have hsum_lt : P.real {ω | K_g < ‖Real.sqrt n • jadeLagrangianGrad (T_hat n ω) u
          (2 * jadeObjective (T_hat n ω) u)‖} +
        P.real {ω | (1 / 2 : ℝ) ≤ ‖err n ω‖} < η :=
      (add_lt_add hn_g hn_err).trans_eq (add_halves η)
    exact ((measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)).trans_lt
      hsum_lt
  have hr_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1_o : IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ (H_hat n ω - H).toEuclideanLin (Real.sqrt n • δ n ω)) :=
    ((isLittleOInProb_norm_iff.mpr hH_o).mul_of_isBigOInProb
      (isBigOInProb_norm_iff.mpr hδ_bigO)).of_norm_le zero_le_one
      (Eventually.of_forall fun n ω ↦ by
        rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact norm_toEuclideanLin_le _ _)
  have h2_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n •
      (-jadeLagrangianGrad (T_hat n ω) u (2 * jadeObjective (T_hat n ω) u) -
        (H_hat n ω).toEuclideanLin (δ n ω))) := by
    have hsq_o := IsLittleOInProb.mul_norm_sq_of_tendsto_atTop_smul_isBigOInProb hr_sqrt hδ_bigO
    refine (hC_T_bigO.mul_isLittleOInProb hsq_o).of_norm_le zero_le_one
      (Eventually.of_forall fun n ω ↦ ?_)
    have hnn1 : 0 ≤ 260 * ∑ k : Fin p, ‖T_hat n ω k‖ ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hnn2 : 0 ≤ Real.sqrt n * ‖δ n ω‖ ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have hrhs_nn : 0 ≤ (260 * ∑ k : Fin p, ‖T_hat n ω k‖ ^ 2) * (Real.sqrt n * ‖δ n ω‖ ^ 2) :=
      mul_nonneg hnn1 hnn2
    rw [one_mul, Real.norm_of_nonneg hrhs_nn]
    calc ‖Real.sqrt n • (-jadeLagrangianGrad (T_hat n ω) u (2 * jadeObjective (T_hat n ω) u) -
            (H_hat n ω).toEuclideanLin (δ n ω))‖
        = Real.sqrt n * ‖-jadeLagrangianGrad (T_hat n ω) u (2 * jadeObjective (T_hat n ω) u) -
            (H_hat n ω).toEuclideanLin (δ n ω)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ Real.sqrt n * ((260 * ∑ k : Fin p, ‖T_hat n ω k‖ ^ 2) * ‖δ n ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hrem_bd n ω) (Real.sqrt_nonneg _)
      _ = _ := by ring
  refine (h1_o.add h2_o).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
  have hmul : (H_hat n ω).toEuclideanLin (Real.sqrt n • δ n ω) =
      Real.sqrt n • (H_hat n ω).toEuclideanLin (δ n ω) := map_smul _ _ _
  have hsub_lin : (H_hat n ω - H).toEuclideanLin (Real.sqrt n • δ n ω) =
      (H_hat n ω).toEuclideanLin (Real.sqrt n • δ n ω) -
        H.toEuclideanLin (Real.sqrt n • δ n ω) := by
    ext i; simp only [PiLp.sub_apply, toEuclideanLin_ofLp_je, Matrix.sub_mulVec, Pi.sub_apply]
  rw [hsub_lin, hmul]
  ext i; dsimp only [H, δ, T_hat, s_z]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring

end JadeLagrangianExpansion

end Papers.arxiv_2508_02412
