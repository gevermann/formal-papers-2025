module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Deplano, Sergio Grammatico, Mauro
   Franceschelli, "Non-Euclidean Enriched Contraction Theory for Monotone Operators and Monotone
   Dynamical Systems", arXiv:2506.17990 (v1), https://arxiv.org/abs/2506.17990v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PaperLib.Optimization.Complementarity.PositivelyBounded
public import Papers.arxiv_2506_17990.NormsAndMajorants

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rademacher Jacobian Calculus and Weighted $\ell_\infty$ Contraction Criteria

This module formalizes Section 2.A Remark 1 and Section 2.C (Theorem 1 and
Corollaries 1–2) of Deplano, Grammatico, and Franceschelli, *Non-Euclidean Enriched Contraction
Theory for Monotone Operators and Monotone Dynamical Systems* (`arXiv:2506.17990v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing the canonical
`Complementarity.jacobianMatrix`, `Matrix.weightedInfNorm`, and `essSup`.

## Main declarations

- **Jacobian calculus helpers**: `jacobianMatrix_mulVec_apply`, `jacobianMatrix_id`,
  `jacobianMatrix_fun_id`, `jacobianMatrix_const_smul`, `jacobianMatrix_neg`,
  `jacobianMatrix_add`, `jacobianMatrix_sub`, `jacobianMatrix_mulVec_const`.
- **Rademacher directional-derivative bounds & Remark 1**:
  `sub_le_of_ae_lineDeriv_le`, `sub_apply_le_of_ae_fderiv_le`, `le_sub_apply_of_ae_le_fderiv`,
  `isOpLipschitz_iff_ae_norm_fderiv_le`, `opLipConst_eq_essSup`,
  `isWeightedInfLipschitz_iff_ae_absMajorant`, `weightedInfLipConst_eq_essSup`.
- **Theorem 1 and Corollaries 1–2**:
  `thm_inf_coenex`, `thm_inf_coenex_of_differentiable`, `diagL`, `diagL_def`, `diagL_eq_essSup`,
  `ae_jacobianMatrix_diag_le_diagL`, `ae_neg_jacobianMatrix_diag_le_diagL_neg`, `bStar`,
  `bStar_def`, `isWeightedInfEnrichedWeaklyContractive_bStar`, `bStar_isLeast`,
  `isWeightedInfEnrichedWeaklyContractive_of_ge_bound`,
  `isWeightedInfEnrichedWeaklyContractive_of_ge_diagL`,
  `bStar_bounds_of_isWeightedInfEnrichedWeaklyContractive`, `bStar_le_max_zero_diagL_neg`,
  `cor_inf_conex`, `cor_inf_conex2`,
  `absMajorant_jacobianMatrix_mulVec_lt_of_isWeightedInfContractive`,
  `cor_inf_conex2_linear`, `cor_inf_conex2_counterexample`.

## Source correspondence

- Section 2.A:
  - Remark 1: `isOpLipschitz_iff_ae_norm_fderiv_le`,
    `opLipConst_eq_essSup`, `isWeightedInfLipschitz_iff_ae_absMajorant`,
    `weightedInfLipConst_eq_essSup`
- Section 2.C:
  - Theorem 1 and Eq. (7): `thm_inf_coenex`,
    `thm_inf_coenex_of_differentiable`, `diagL`, `diagL_eq_essSup`, `bStar`,
    `isWeightedInfEnrichedWeaklyContractive_bStar`, `bStar_isLeast`,
    `isWeightedInfEnrichedWeaklyContractive_of_ge_diagL`,
    `bStar_bounds_of_isWeightedInfEnrichedWeaklyContractive`, `bStar_le_max_zero_diagL_neg`
  - Corollary 1: `cor_inf_conex`
  - Corollary 2: `cor_inf_conex2`, `cor_inf_conex2_linear`,
    `cor_inf_conex2_counterexample`

## Formalization Notes

- In Theorem 1 Eq. (7), the paper prints $(-\mathsf{T}(\boldsymbol{x}))_{ii}$
  instead of $(-D\mathsf{T}(\boldsymbol{x}))_{ii}$ (`diagL (fun y ↦ -T y)`).
- In Corollary 2, the pointwise strict inequality
  $|D\mathsf{T}(\boldsymbol{x})|\boldsymbol{\eta} < \boldsymbol{\eta}$ for almost every
  $\boldsymbol{x} \in \mathbb{R}^n$ is necessary for contractivity with respect to
  `Matrix.weightedInfNorm η` and is also sufficient for linear operators
  (`cor_inf_conex2_linear`), whereas for general nonlinear Lipschitz operators on $\mathbb{R}^n$
  equivalence requires a uniform margin $c \in (0, 1]$ such that
  $|D\mathsf{T}(\boldsymbol{x})|\boldsymbol{\eta} \le (1 - c)\boldsymbol{\eta}$ almost everywhere
  (`cor_inf_conex2`), as demonstrated on $\mathbb{R}^1$ by $\mathsf{T}(x) = \sqrt{1 + x^2}$ in
  `cor_inf_conex2_counterexample`.
-/

public section

noncomputable section

open Complementarity Filter Matrix MeasureTheory Metric Set
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2506_17990

/-! ### 1. Jacobian Matrix Calculus Helpers -/

/-- Componentwise evaluation of `Complementarity.jacobianMatrix T x *ᵥ v`. -/
@[scoped simp]
theorem jacobianMatrix_mulVec_apply {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ))
    (x v : Fin n → ℝ) (i : Fin n) : (jacobianMatrix T x *ᵥ v) i = fderiv ℝ T x v i :=
  congr_fun (jacobianMatrix_mulVec T x v) i

/-- The Jacobian matrix of the identity operator is the identity matrix. -/
@[scoped simp]
theorem jacobianMatrix_id {n : ℕ} (x : Fin n → ℝ) :
    jacobianMatrix (id : (Fin n → ℝ) → (Fin n → ℝ)) x = 1 := by
  ext i j; simp [jacobianMatrix_apply, Pi.single_apply, Matrix.one_apply]

/-- The Jacobian matrix of `fun y ↦ y` is the identity matrix. -/
@[scoped simp]
theorem jacobianMatrix_fun_id {n : ℕ} (x : Fin n → ℝ) :
    jacobianMatrix (fun y : Fin n → ℝ ↦ y) x = 1 := jacobianMatrix_id x

/-- The Jacobian matrix of a scalar multiple `c • T`. -/
@[scoped simp]
theorem jacobianMatrix_const_smul {n : ℕ} (c : ℝ) (T : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : jacobianMatrix (fun y ↦ c • T y) x = c • jacobianMatrix T x := by
  change jacobianMatrix (c • T) x = c • jacobianMatrix T x
  by_cases hc : c = 0
  · subst hc; ext i j; simp [jacobianMatrix_apply]
  · by_cases hT : DifferentiableAt ℝ T x
    · ext i j; simp [jacobianMatrix_apply, fderiv_const_smul hT]
    · have hnot : ¬ DifferentiableAt ℝ (c • T) x := fun h ↦
        hT (by simpa [smul_smul, inv_mul_cancel₀ hc] using h.const_smul c⁻¹)
      ext i j
      simp [jacobianMatrix_apply, fderiv_zero_of_not_differentiableAt hT,
        fderiv_zero_of_not_differentiableAt hnot]

/-- The Jacobian matrix of the negation `-T`. -/
@[scoped simp]
theorem jacobianMatrix_neg {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    jacobianMatrix (fun y ↦ -T y) x = -jacobianMatrix T x := by
  ext i j; simp [jacobianMatrix_apply]

/-- The Jacobian matrix of a sum of two operators differentiable at `x`. -/
theorem jacobianMatrix_add {n : ℕ} {S T : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hS : DifferentiableAt ℝ S x) (hT : DifferentiableAt ℝ T x) :
    jacobianMatrix (fun y ↦ S y + T y) x = jacobianMatrix S x + jacobianMatrix T x := by
  change jacobianMatrix (S + T) x = jacobianMatrix S x + jacobianMatrix T x
  ext i j; simp [jacobianMatrix_apply, fderiv_add hS hT]

/-- The Jacobian matrix of a difference of two operators differentiable at `x`. -/
theorem jacobianMatrix_sub {n : ℕ} {S T : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hS : DifferentiableAt ℝ S x) (hT : DifferentiableAt ℝ T x) :
    jacobianMatrix (fun y ↦ S y - T y) x = jacobianMatrix S x - jacobianMatrix T x := by
  change jacobianMatrix (S - T) x = jacobianMatrix S x - jacobianMatrix T x
  ext i j; simp [jacobianMatrix_apply, fderiv_sub hS hT]

/-- The Jacobian matrix of a linear operator `x ↦ A *ᵥ x` is `A`. -/
@[scoped simp]
theorem jacobianMatrix_mulVec_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    jacobianMatrix (fun y ↦ A *ᵥ y) x = A := by
  simpa using jacobianMatrix_affine A 0 x

/-! ### 2. Rademacher Directional-Derivative Bounds and Remark 1 -/

private theorem integrable_mul_indicator_isCompact {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    Integrable (fun x ↦ f x * K.indicator (fun _ ↦ (1 : ℝ)) x) volume := by
  have heq : (fun x ↦ f x * K.indicator (fun _ ↦ (1 : ℝ)) x) = K.indicator f := by
    ext x; by_cases hx : x ∈ K <;> simp [hx]
  rw [heq, integrable_indicator_iff hK.measurableSet]
  exact hf.continuousOn.integrableOn_compact hK

private theorem integrable_indicator_one_isCompact {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) : Integrable (K.indicator (fun _ ↦ (1 : ℝ))) volume :=
  (integrable_indicator_iff hK.measurableSet).mpr (continuousOn_const.integrableOn_compact hK)

private theorem indicator_closedBall_sub {n : ℕ} (y v : Fin n → ℝ) (r s : ℝ) (z : Fin n → ℝ) :
    (Metric.closedBall y r).indicator (fun _ ↦ (1 : ℝ)) (z - s • v) =
      (Metric.closedBall (y + s • v) r).indicator (fun _ ↦ (1 : ℝ)) z := by
  have hmem : z - s • v ∈ Metric.closedBall y r ↔ z ∈ Metric.closedBall (y + s • v) r := by
    simp only [Metric.mem_closedBall, dist_eq_norm, sub_sub, add_comm (s • v) y]
  by_cases hz : z ∈ Metric.closedBall (y + s • v) r
  · rw [indicator_of_mem hz, indicator_of_mem (hmem.mpr hz)]
  · rw [indicator_of_notMem hz, indicator_of_notMem (mt hmem.mp hz)]

/-- Core Rademacher directional-derivative bound for scalar-valued Lipschitz functions: if `f :
(Fin n → ℝ) → ℝ` is Lipschitz and `lineDeriv ℝ f z v ≤ M` for almost every `z`, then
`f (y + v) - f y ≤ M` for every `y`. -/
theorem sub_le_of_ae_lineDeriv_le {n : ℕ} {C : ℝ≥0} {f : (Fin n → ℝ) → ℝ}
    (hf : LipschitzWith C f) (v : Fin n → ℝ) (M : ℝ)
    (hM : ∀ᵐ z ∂volume, lineDeriv ℝ f z v ≤ M) (y : Fin n → ℝ) :
    f (y + v) - f y ≤ M := by
  suffices h_rad : ∀ r : ℝ, 0 < r → f (y + v) - f y - 2 * (C : ℝ) * r ≤ M by
    by_contra! hlt; set ε := f (y + v) - f y - M
    have hε : 0 < ε := sub_pos.mpr hlt
    let r : ℝ := ε / (2 * (C : ℝ) + 1)
    have hle := h_rad r (div_pos hε (by positivity))
    have hstrict : 2 * (C : ℝ) * r < ε := by
      dsimp [r]; rw [← mul_div_assoc]; exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [hε])
    linarith
  intro r hr
  let B : Set (Fin n → ℝ) := Metric.closedBall y r
  have hB : IsCompact B := isCompact_closedBall y r
  let g : (Fin n → ℝ) → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hg_int : Integrable g volume := integrable_indicator_one_isCompact hB
  let I_g : ℝ := ∫ x, g x ∂volume
  have hI_g_pos : 0 < I_g := by
    dsimp [I_g, g]
    rw [integral_indicator_const _ hB.measurableSet, Measure.real, smul_eq_mul, mul_one]
    have h_pos : 0 < volume B :=
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    exact ENNReal.toReal_pos h_pos.ne' hB.measure_lt_top.ne
  let φ : ℝ → ℝ := fun s ↦ ∫ x, f (x + s • v) * g x ∂volume
  have hφ_int : ∀ s : ℝ, Integrable (fun x ↦ f (x + s • v) * g x) volume :=
    fun s ↦ integrable_mul_indicator_isCompact
      (hf.continuous.comp (continuous_id.add continuous_const)) hB
  let Kφ : ℝ≥0 := ⟨(C : ℝ) * ‖v‖ * I_g, by positivity⟩
  have hφ_lip : LipschitzWith Kφ φ := by
    refine LipschitzWith.of_dist_le_mul fun s s₀ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]; change |φ s - φ s₀| ≤ ((C : ℝ) * ‖v‖ * I_g) * |s - s₀|
    have hsub : φ s - φ s₀ = ∫ x, (f (x + s • v) - f (x + s₀ • v)) * g x ∂volume := by
      dsimp [φ]; rw [← integral_sub (hφ_int s) (hφ_int s₀)]; congr 1 with x; ring
    rw [hsub, ← Real.norm_eq_abs]
    have hbound : ∀ x, ‖(f (x + s • v) - f (x + s₀ • v)) * g x‖ ≤
        ((C : ℝ) * ‖v‖ * |s - s₀|) * g x := by
      intro x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg x)]
      refine mul_le_mul_of_nonneg_right ?_ (hg_nonneg x)
      have hlip := hf.dist_le_mul (x + s • v) (x + s₀ • v)
      rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs] at hlip; linarith
    refine (norm_integral_le_of_norm_le (hg_int.const_mul _) (Eventually.of_forall hbound)).trans ?_
    rw [integral_const_mul]; linarith
  have hφ_slope : ∀ s ∈ Ico (0 : ℝ) 1, ∀ q : ℝ, M * I_g < q →
      ∃ᶠ z in 𝓝[>] s, slope φ s z < q := by
    intro s _ q hq
    let B_s : Set (Fin n → ℝ) := Metric.closedBall (y + s • v) r
    have hB_s : IsCompact B_s := isCompact_closedBall (y + s • v) r
    let g_s : (Fin n → ℝ) → ℝ := fun z ↦ g (z - s • v)
    have hg_s_eq : g_s = B_s.indicator (fun _ ↦ (1 : ℝ)) :=
      funext (indicator_closedBall_sub y v r s)
    have hg_s_int : Integrable g_s volume := hg_s_eq ▸ integrable_indicator_one_isCompact hB_s
    have hg_s_nonneg : ∀ z, 0 ≤ g_s z := fun z ↦ hg_nonneg (z - s • v)
    have h_tendsto0 := hf.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul hg_s_int v
    have h_eq_slope : ∀ t : ℝ,
        (∫ z, (t⁻¹ • (f (z + t • v) - f z)) * g_s z ∂volume) = t⁻¹ • (φ (s + t) - φ s) := by
      intro t
      have htr : ∫ x, (t⁻¹ • (f (x + s • v + t • v) - f (x + s • v))) * g_s (x + s • v)
          ∂volume = ∫ z, (t⁻¹ • (f (z + t • v) - f z)) * g_s z ∂volume :=
        integral_add_right_eq_self (fun z ↦ (t⁻¹ • (f (z + t • v) - f z)) * g_s z) (s • v)
      rw [← htr]; dsimp [g_s, φ]
      rw [← integral_sub (hφ_int (s + t)) (hφ_int s), ← smul_eq_mul, ← integral_smul]
      congr 1 with x
      simp only [add_sub_cancel_right, add_smul, add_assoc, smul_eq_mul]; ring
    simp_rw [h_eq_slope] at h_tendsto0
    have h_int_le : ∫ z, lineDeriv ℝ f z v * g_s z ∂volume ≤ M * I_g := by
      have h_ld_int : Integrable (fun z ↦ lineDeriv ℝ f z v * g_s z) volume := by
        have h_ind : (fun z ↦ lineDeriv ℝ f z v * g_s z) =
            B_s.indicator (fun z ↦ lineDeriv ℝ f z v) := by
          rw [hg_s_eq]; ext z; by_cases hz : z ∈ B_s <;> simp [hz]
        rw [h_ind, integrable_indicator_iff hB_s.measurableSet]
        exact (hf.locallyIntegrable_lineDeriv v).integrableOn_isCompact hB_s
      have h_ae_le : ∀ᵐ z ∂volume, lineDeriv ℝ f z v * g_s z ≤ M * g_s z := by
        filter_upwards [hM] with z hz
        exact mul_le_mul_of_nonneg_right hz (hg_s_nonneg z)
      refine (integral_mono_ae h_ld_int (hg_s_int.const_mul M) h_ae_le).trans_eq ?_
      rw [integral_const_mul]; congr 1
      have htr : ∫ x, g_s (x + s • v) ∂volume = ∫ z, g_s z ∂volume :=
        integral_add_right_eq_self g_s (s • v)
      rw [← htr]; dsimp [g_s, I_g]; congr 1 with x; rw [add_sub_cancel_right]
    have h_sub_tendsto : Tendsto (fun z ↦ z - s) (𝓝[>] s) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun z : ℝ ↦ z - s) := continuous_id.sub continuous_const
        have ht : Tendsto (fun z : ℝ ↦ z - s) (𝓝 s) (𝓝 0) := by
          simpa [sub_self] using hcont.tendsto s
        exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz; exact sub_pos.mpr hz
    have h_comp := h_tendsto0.comp h_sub_tendsto
    have h_comp_eq : ((fun t ↦ t⁻¹ • (φ (s + t) - φ s)) ∘ fun z ↦ z - s) = slope φ s := by
      ext z; simp [Function.comp_apply, slope_def_module, add_sub_cancel]
    rw [h_comp_eq] at h_comp
    have h_ev : ∀ᶠ z in 𝓝[>] s, slope φ s z < q :=
      h_comp (IsOpen.mem_nhds isOpen_Iio (lt_of_le_of_lt h_int_le hq))
    exact h_ev.frequently
  have hB_deriv : ∀ s ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ φ 0 + M * I_g * t) (M * I_g) (Ici s) s := by
    intro s _
    have hd : HasDerivAt (fun t ↦ φ 0 + M * I_g * t) (M * I_g) s := by
      simpa using (hasDerivAt_id s).const_mul (M * I_g) |>.const_add (φ 0)
    exact hd.hasDerivWithinAt
  have h_fenc := image_le_of_liminf_slope_right_le_deriv_boundary
    hφ_lip.continuous.continuousOn (by simp) (by fun_prop) hB_deriv hφ_slope
    (⟨zero_le_one, le_refl 1⟩ : (1 : ℝ) ∈ Icc 0 1)
  have h_diff_int : Integrable (fun x ↦ (f (x + v) - f x) * g x) volume :=
    ((hφ_int 1).sub (hφ_int 0)).congr (Eventually.of_forall fun x ↦ by simp [sub_mul])
  have h_diff_le : ∫ x, (f (x + v) - f x) * g x ∂volume ≤ M * I_g := by
    have h1 : ∫ x, (f (x + v) - f x) * g x ∂volume = φ 1 - φ 0 := by
      dsimp [φ]; rw [← integral_sub (hφ_int 1) (hφ_int 0)]; congr 1 with x; simp [sub_mul]
    linarith
  have h_lower : (f (y + v) - f y - 2 * (C : ℝ) * r) * I_g ≤
      ∫ x, (f (x + v) - f x) * g x ∂volume := by
    rw [← integral_const_mul]
    refine integral_mono (hg_int.const_mul _) h_diff_int fun x ↦ ?_
    by_cases hx : x ∈ B
    · have hgx : g x = 1 := indicator_of_mem hx (fun _ ↦ (1 : ℝ))
      rw [hgx, mul_one, mul_one]
      have hdist : ‖x - y‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
      have h1 := hf.dist_le_mul (x + v) (y + v)
      have h2 := hf.dist_le_mul x y
      rw [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub x y v] at h1
      rw [Real.dist_eq, dist_eq_norm] at h2
      have h1' : f (y + v) - f (x + v) ≤ (C : ℝ) * r :=
        (le_abs_self _).trans ((abs_sub_comm (f (x + v)) (f (y + v)) ▸ h1).trans
          (mul_le_mul_of_nonneg_left hdist C.coe_nonneg))
      have h2' : f x - f y ≤ (C : ℝ) * r :=
        (le_abs_self _).trans (h2.trans (mul_le_mul_of_nonneg_left hdist C.coe_nonneg))
      linarith
    · have hgx : g x = 0 := indicator_of_notMem hx (fun _ ↦ (1 : ℝ))
      simp [hgx]
  exact le_of_mul_le_mul_right (h_lower.trans h_diff_le) hI_g_pos

/-- Rademacher directional-derivative upper bound for vector-valued Lipschitz operators: if
$\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ is Lipschitz and
$(D\mathsf{T}(\boldsymbol{z})\boldsymbol{v})_i \le M$ for almost every $\boldsymbol{z} \in
\mathbb{R}^n$, then $\mathsf{T}_i(\boldsymbol{y} + \boldsymbol{v}) - \mathsf{T}_i(\boldsymbol{y})
\le M$ for all $\boldsymbol{y} \in \mathbb{R}^n$. -/
theorem sub_apply_le_of_ae_fderiv_le {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hT : ∃ K, LipschitzWith K T) (v : Fin n → ℝ) (i : Fin n) (M : ℝ)
    (hM : ∀ᵐ z ∂volume, fderiv ℝ T z v i ≤ M) (y : Fin n → ℝ) :
    T (y + v) i - T y i ≤ M := by
  obtain ⟨K, hK⟩ := hT
  let πi : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  let f : (Fin n → ℝ) → ℝ := fun z ↦ T z i
  have hf : LipschitzWith (1 * K) f := (LipschitzWith.eval i).comp hK
  have h_ae_ld : ∀ᵐ z ∂volume, lineDeriv ℝ f z v ≤ M := by
    filter_upwards [hK.ae_differentiableAt, hM] with z hz hzM
    have hcomp : HasFDerivAt f (πi.comp (fderiv ℝ T z)) z := πi.hasFDerivAt.comp z hz.hasFDerivAt
    rw [hcomp.differentiableAt.lineDeriv_eq_fderiv, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    exact hzM
  exact sub_le_of_ae_lineDeriv_le hf v M h_ae_ld y

/-- Rademacher directional-derivative lower bound for vector-valued Lipschitz operators: if
$\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ is Lipschitz and $m \le
(D\mathsf{T}(\boldsymbol{z})\boldsymbol{v})_i$ for almost every $\boldsymbol{z} \in
\mathbb{R}^n$, then $m \le \mathsf{T}_i(\boldsymbol{y} + \boldsymbol{v}) -
\mathsf{T}_i(\boldsymbol{y})$ for all $\boldsymbol{y} \in \mathbb{R}^n$. -/
theorem le_sub_apply_of_ae_le_fderiv {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hT : ∃ K, LipschitzWith K T) (v : Fin n → ℝ) (i : Fin n) (m : ℝ)
    (hm : ∀ᵐ z ∂volume, m ≤ fderiv ℝ T z v i) (y : Fin n → ℝ) :
    m ≤ T (y + v) i - T y i := by
  obtain ⟨K, hK⟩ := hT
  have hneg : ∃ K', LipschitzWith K' (-T) :=
    ⟨K, LipschitzWith.of_dist_le_mul fun x z ↦ by simpa [dist_neg_neg] using hK.dist_le_mul x z⟩
  have hM : ∀ᵐ z ∂volume, fderiv ℝ (-T) z v i ≤ -m := by
    filter_upwards [hm] with z hz
    rw [fderiv_neg, neg_apply, Pi.neg_apply, neg_le_neg_iff]; exact hz
  have h := sub_apply_le_of_ae_fderiv_le hneg v i (-m) hM y
  simp only [Pi.neg_apply] at h; linarith

/-- **Remark 1** (`\label{rem:esup}`, $\ell$-Lipschitz characterization): a Lipschitz operator
$\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ is $\ell$-Lipschitz ($\ell \ge 0$) if and only if
$\|D\mathsf{T}(\boldsymbol{x})\| \le \ell$ for almost every $\boldsymbol{x} \in \mathbb{R}^n$. -/
theorem isOpLipschitz_iff_ae_norm_fderiv_le {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T) :
    IsOpLipschitz ℓ T ↔ ∀ᵐ x ∂volume, ‖fderiv ℝ T x‖ ≤ ℓ := by
  obtain ⟨K, hK⟩ := hLip
  constructor
  · intro hT
    have hT' := (isOpLipschitz_def ℓ T).mp hT
    let L : ℝ≥0 := ⟨ℓ, hℓ⟩
    have hL_coe : (L : ℝ) = ℓ := rfl
    have hL : LipschitzWith L T :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, hL_coe]
        exact hT'.2 x y
    exact Eventually.of_forall fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hL
  · intro h_ae
    refine (isOpLipschitz_def ℓ T).mpr ⟨hℓ, fun x y ↦ ?_⟩
    by_cases hxy : T x = T y
    · rw [hxy, sub_self, norm_zero]; exact mul_nonneg hℓ (norm_nonneg _)
    · obtain ⟨g, hg_norm, hg_eval⟩ :=
        exists_dual_vector ℝ (T x - T y) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
      let f : (Fin n → ℝ) → ℝ := fun z ↦ g (T z)
      have hf_lip : LipschitzWith (‖g‖₊ * K) f :=
        LipschitzWith.of_dist_le_mul fun a b ↦ by
          calc
            dist (f a) (f b) = dist (g (T a)) (g (T b)) := rfl
            _ ≤ ‖g‖ * dist (T a) (T b) := g.lipschitzWith.dist_le_mul (T a) (T b)
            _ ≤ ‖g‖ * ((K : ℝ) * dist a b) :=
                mul_le_mul_of_nonneg_left (hK.dist_le_mul a b) (norm_nonneg _)
            _ = ((‖g‖₊ * K : ℝ≥0) : ℝ) * dist a b := by
                push_cast; ring
      have h_ae_ld : ∀ᵐ z ∂volume, lineDeriv ℝ f z (x - y) ≤ ℓ * ‖x - y‖ := by
        filter_upwards [hK.ae_differentiableAt, h_ae] with z hz hz_le
        have hcomp : HasFDerivAt f (g.comp (fderiv ℝ T z)) z := g.hasFDerivAt.comp z hz.hasFDerivAt
        rw [hcomp.differentiableAt.lineDeriv_eq_fderiv, hcomp.fderiv,
          ContinuousLinearMap.comp_apply]
        calc
          g (fderiv ℝ T z (x - y)) ≤ ‖g (fderiv ℝ T z (x - y))‖ :=
            Real.le_norm_self _
          _ ≤ ‖g‖ * ‖fderiv ℝ T z (x - y)‖ := g.le_opNorm _
          _ = ‖fderiv ℝ T z (x - y)‖ := by rw [hg_norm, one_mul]
          _ ≤ ‖fderiv ℝ T z‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ℓ * ‖x - y‖ := mul_le_mul_of_nonneg_right hz_le (norm_nonneg _)
      have h_sub := sub_le_of_ae_lineDeriv_le hf_lip (x - y) (ℓ * ‖x - y‖) h_ae_ld y
      have hxy_add : y + (x - y) = x := add_sub_cancel y x
      rw [hxy_add] at h_sub
      dsimp only [f] at h_sub
      rwa [← map_sub, hg_eval] at h_sub

private theorem volume_fin_real_ne_zero (n : ℕ) : (volume : Measure (Fin n → ℝ)) ≠ 0 := by
  intro h0
  have hpos : 0 < (volume : Measure (Fin n → ℝ)) (Metric.ball 0 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  simp [h0] at hpos

private theorem isOpLipschitz_of_lipschitzWith {n : ℕ} (K : ℝ≥0)
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hK : LipschitzWith K T) :
    IsOpLipschitz (K : ℝ) T :=
  (isOpLipschitz_def (K : ℝ) T).mpr
    ⟨K.coe_nonneg, fun x y ↦ by simpa [dist_eq_norm] using hK.dist_le_mul x y⟩

/-- **Remark 1**: for a Lipschitz operator $\mathsf{T} : \mathbb{R}^n \to
\mathbb{R}^n$, $\mathsf{Lip}(\mathsf{T}) = \mathrm{ess\,sup}_{\boldsymbol{x} \in \mathbb{R}^n}
\|D\mathsf{T}(\boldsymbol{x})\|$. -/
theorem opLipConst_eq_essSup {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hLip : ∃ K, LipschitzWith K T) :
    opLipConst T = essSup (fun x ↦ ‖fderiv ℝ T x‖) volume := by
  obtain ⟨K, hK⟩ := hLip
  let g : (Fin n → ℝ) → ℝ := fun x ↦ ‖fderiv ℝ T x‖
  have h_bdd : IsBoundedUnder (· ≤ ·) (ae volume) g :=
    ⟨(K : ℝ), eventually_map.mpr (Eventually.of_forall fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hK)⟩
  have h_cobdd : IsCoboundedUnder (· ≤ ·) (ae volume) g :=
    isCoboundedUnder_le_of_eventually_le (ae volume) (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have h_ae_es : ∀ᵐ x ∂volume, g x ≤ essSup g volume := ae_le_essSup h_bdd
  have h_es_nn : 0 ≤ essSup g volume := by
    have : NeBot (ae (volume : Measure (Fin n → ℝ))) :=
      ae_neBot.mpr (volume_fin_real_ne_zero n)
    obtain ⟨x, hx⟩ := h_ae_es.exists
    exact (norm_nonneg _).trans hx
  refine le_antisymm ?_ ?_
  · rw [opLipConst_le_iff_isOpLipschitz ⟨K, isOpLipschitz_of_lipschitzWith K hK⟩ h_es_nn,
      isOpLipschitz_iff_ae_norm_fderiv_le h_es_nn ⟨K, hK⟩]
    exact h_ae_es
  · refine essSup_le_of_ae_le (opLipConst T) ?_ h_cobdd
    exact (isOpLipschitz_iff_ae_norm_fderiv_le (opLipConst_nonneg T) ⟨K, hK⟩).mp
      (isOpLipschitz_opLipConst ⟨K, isOpLipschitz_of_lipschitzWith K hK⟩)

/-! ### 3. Necessary and Sufficient Jacobian Conditions (Theorem 1 and Corollaries 1 & 2) -/

/-- Pointwise Jacobian majorant bound for a weighted $\ell_\infty$ Lipschitz operator: if
$\mathsf{S}$ is $\ell$-Lipschitz with respect to `Matrix.weightedInfNorm η`, then
$|D\mathsf{S}(\boldsymbol{x})|\boldsymbol{\eta} \le \ell \boldsymbol{\eta}$ at every
$\boldsymbol{x} \in \mathbb{R}^n$. -/
theorem absMajorant_jacobianMatrix_mulVec_le_of_isWeightedInfLipschitz {n : ℕ}
    {η : Fin n → ℝ} (hη : IsPositiveVec η) {ℓ : ℝ} {S : (Fin n → ℝ) → (Fin n → ℝ)}
    (hS : IsWeightedInfLipschitz η ℓ S) (x : Fin n → ℝ) :
    absMajorant (jacobianMatrix S x) *ᵥ η ≤ ℓ • η := by
  have hS' := (isWeightedInfLipschitz_def η ℓ S).mp hS
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hdiff : DifferentiableAt ℝ S x
  · let v : Fin n → ℝ := fun j ↦ if 0 ≤ jacobianMatrix S x i j then η j else -η j
    have hv_norm : Matrix.weightedInfNorm η v ≤ 1 := by
      rw [weightedInfNorm_le_iff_mul hη zero_le_one]
      intro j; dsimp only [v]; split_ifs
      · rw [one_mul, abs_of_pos (hη.pos j)]
      · rw [one_mul, abs_neg, abs_of_pos (hη.pos j)]
    have h_fderiv_eq : fderiv ℝ S x v i = (absMajorant (jacobianMatrix S x) *ᵥ η) i := by
      rw [← jacobianMatrix_mulVec_apply]
      simp only [mulVec, dotProduct, absMajorant_apply, v]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hsign
      · rw [abs_of_nonneg hsign]
      · push Not at hsign; rw [abs_of_neg hsign, mul_neg, neg_mul]
    let πi : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
    have hcomp : HasFDerivAt (fun z ↦ S z i) (πi.comp (fderiv ℝ S x)) x :=
      πi.hasFDerivAt.comp x hdiff.hasFDerivAt
    have h_hasDeriv : HasDerivAt (fun t : ℝ ↦ S (x + t • v) i) (fderiv ℝ S x v i) 0 :=
      hcomp.hasLineDerivAt v
    have h_tendsto : Tendsto (fun t : ℝ ↦ t⁻¹ • (S (x + t • v) i - S x i))
        (𝓝[>] 0) (𝓝 (fderiv ℝ S x v i)) := by
      simpa using h_hasDeriv.tendsto_slope_zero_right
    have h_bound : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (S (x + t • v) i - S x i) ≤ ℓ * η i := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h1 := Matrix.abs_le_weightedInfNorm_mul hη.pos (S (x + t • v) - S x) i
      rw [Pi.sub_apply] at h1
      have h2 := hS'.2 (x + t • v) x
      have h3 : Matrix.weightedInfNorm η ((x + t • v) - x) ≤ t := by
        rw [add_sub_cancel_left, Matrix.weightedInfNorm_smul, abs_of_pos ht]
        exact mul_le_of_le_one_right ht.le hv_norm
      have h4 : S (x + t • v) i - S x i ≤ t * (ℓ * η i) := by
        have h_abs : S (x + t • v) i - S x i ≤ |S (x + t • v) i - S x i| := le_abs_self _
        have h_mul : Matrix.weightedInfNorm η (S (x + t • v) - S x) * η i ≤ (ℓ * t) * η i :=
          mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 hS'.1))
            (hη.nonneg i)
        linarith
      rw [smul_eq_mul, inv_mul_le_iff₀ ht]; exact h4
    rw [← h_fderiv_eq]; exact le_of_tendsto h_tendsto h_bound
  · have hf0 : fderiv ℝ S x = 0 := fderiv_zero_of_not_differentiableAt hdiff
    have hj0 : jacobianMatrix S x = 0 := by ext r s; simp [jacobianMatrix_apply, hf0]
    rw [hj0]
    simp only [absMajorant_apply, Matrix.zero_apply, abs_zero, mulVec, dotProduct, zero_mul,
      Finset.sum_const_zero]
    exact mul_nonneg hS'.1 (hη.nonneg i)

/-- Sufficiency of the almost-everywhere Jacobian majorant bound for weighted $\ell_\infty$
Lipschitz continuity of a Lipschitz operator. -/
theorem isWeightedInfLipschitz_of_ae_absMajorant_le {n : ℕ} {η : Fin n → ℝ}
    (hη : IsPositiveVec η) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {S : (Fin n → ℝ) → (Fin n → ℝ)}
    (hLip : ∃ K, LipschitzWith K S)
    (h_ae : ∀ᵐ x ∂volume, absMajorant (jacobianMatrix S x) *ᵥ η ≤ ℓ • η) :
    IsWeightedInfLipschitz η ℓ S := by
  refine (isWeightedInfLipschitz_def η ℓ S).mpr ⟨hℓ, fun x y ↦ ?_⟩
  set v := x - y
  have hxy : x = y + v := (add_sub_cancel y x).symm
  rw [weightedInfNorm_le_iff_mul hη (mul_nonneg hℓ (Matrix.weightedInfNorm_nonneg η v))]
  intro i; rw [hxy]
  set r := Matrix.weightedInfNorm η v
  have hv_le : ∀ j, |v j| ≤ r * η j := Matrix.abs_le_weightedInfNorm_mul hη.pos v
  have h_abs_ae : ∀ᵐ z ∂volume, |fderiv ℝ S z v i| ≤ ℓ * r * η i := by
    filter_upwards [h_ae] with z hz
    rw [← jacobianMatrix_mulVec_apply]
    calc
      |(jacobianMatrix S z *ᵥ v) i| = |∑ j, jacobianMatrix S z i j * v j| := rfl
      _ ≤ ∑ j, |jacobianMatrix S z i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |jacobianMatrix S z i j| * (r * η j) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_le j) (abs_nonneg _)
      _ = r * (absMajorant (jacobianMatrix S z) *ᵥ η) i := by
        simp only [mulVec, dotProduct, absMajorant_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ r * (ℓ * η i) := mul_le_mul_of_nonneg_left (hz i) (Matrix.weightedInfNorm_nonneg η v)
      _ = ℓ * r * η i := by ring
  have h1 := sub_apply_le_of_ae_fderiv_le hLip v i (ℓ * r * η i)
    (h_abs_ae.mono fun _ hz ↦ (le_abs_self _).trans hz) y
  have h2 := le_sub_apply_of_ae_le_fderiv hLip v i (-(ℓ * r * η i))
    (h_abs_ae.mono fun _ hz ↦ neg_le_of_abs_le hz) y
  exact abs_le.mpr ⟨h2, h1⟩

/-- For a Lipschitz operator $\mathsf{S} : \mathbb{R}^n \to \mathbb{R}^n$, $\ell \ge 0$, and
$\boldsymbol{\eta} \in \mathbb{R}^n_+$, $\mathsf{S}$ is $\ell$-Lipschitz with respect to
`Matrix.weightedInfNorm η` if and only if
$|D\mathsf{S}(\boldsymbol{x})|\boldsymbol{\eta} \le \ell \boldsymbol{\eta}$ for almost every
$\boldsymbol{x} \in \mathbb{R}^n$. -/
theorem isWeightedInfLipschitz_iff_ae_absMajorant {n : ℕ} {η : Fin n → ℝ}
    (hη : IsPositiveVec η) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {S : (Fin n → ℝ) → (Fin n → ℝ)}
    (hLip : ∃ K, LipschitzWith K S) : IsWeightedInfLipschitz η ℓ S ↔
      ∀ᵐ x ∂volume, absMajorant (jacobianMatrix S x) *ᵥ η ≤ ℓ • η :=
  ⟨fun h ↦ Eventually.of_forall
    (absMajorant_jacobianMatrix_mulVec_le_of_isWeightedInfLipschitz hη h),
   isWeightedInfLipschitz_of_ae_absMajorant_le hη hℓ hLip⟩

/-- **Remark 1** (`\label{rem:esup}`, weighted $\ell_\infty$ norm): for a Lipschitz operator
$\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ and positive weights $\boldsymbol{\eta} \in
\mathbb{R}^n_+$, the weighted $\ell_\infty$ Lipschitz constant equals
$\mathrm{ess\,sup}_{\boldsymbol{x} \in \mathbb{R}^n}
\||D\mathsf{T}(\boldsymbol{x})|\boldsymbol{\eta}\|_{\infty, [\boldsymbol{\eta}]^{-1}}$. -/
theorem weightedInfLipConst_eq_essSup {n : ℕ} {η : Fin n → ℝ} (hη : IsPositiveVec η)
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T) :
    weightedInfLipConst η T =
      essSup (fun x ↦ Matrix.weightedInfNorm η (absMajorant (jacobianMatrix T x) *ᵥ η)) volume := by
  obtain ⟨K, hK⟩ := hLip
  let g : (Fin n → ℝ) → ℝ := fun x ↦
    Matrix.weightedInfNorm η (absMajorant (jacobianMatrix T x) *ᵥ η)
  have h_entry_le : ∀ x : Fin n → ℝ, ∀ i j : Fin n, |jacobianMatrix T x i j| ≤ (K : ℝ) := by
    intro x i j
    let e_j : Fin n → ℝ := Pi.single j 1
    have h1 : ‖fderiv ℝ T x e_j i‖ ≤ ‖fderiv ℝ T x e_j‖ := norm_le_pi_norm _ i
    have h2 : ‖fderiv ℝ T x e_j‖ ≤ ‖fderiv ℝ T x‖ * ‖e_j‖ :=
      ContinuousLinearMap.le_opNorm (fderiv ℝ T x) e_j
    have h3 : ‖fderiv ℝ T x‖ ≤ (K : ℝ) := norm_fderiv_le_of_lipschitz ℝ hK
    have h4 : ‖e_j‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro k; by_cases hkj : k = j <;> simp [e_j, hkj]
    rw [jacobianMatrix_apply, ← Real.norm_eq_abs]
    have h34 : ‖fderiv ℝ T x‖ * ‖e_j‖ ≤ (K : ℝ) * 1 :=
      mul_le_mul h3 h4 (norm_nonneg _) K.coe_nonneg
    linarith
  have hg_bdd : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ x, g x ≤ K' := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, le_rfl, fun x ↦ ?_⟩
      change Matrix.weightedInfNorm η (absMajorant (jacobianMatrix T x) *ᵥ η) ≤ 0
      rw [weightedInfNorm_le_iff_mul hη le_rfl]
      intro i; exact Fin.elim0 i
    · have : NeZero n := ⟨hn.ne'⟩
      let η_min : ℝ := Finset.univ.inf' Finset.univ_nonempty η
      have hη_min_pos : 0 < η_min := by
        rw [Finset.lt_inf'_iff]; intro i _; exact hη.pos i
      let K' : ℝ := ((K : ℝ) * ∑ j : Fin n, η j) / η_min
      have hK'_nn : 0 ≤ K' := div_nonneg (mul_nonneg K.coe_nonneg
        (Finset.sum_nonneg fun j _ ↦ hη.nonneg j)) hη_min_pos.le
      refine ⟨K', hK'_nn, fun x ↦ ?_⟩
      change Matrix.weightedInfNorm η (absMajorant (jacobianMatrix T x) *ᵥ η) ≤ K'
      rw [weightedInfNorm_le_iff_mul hη hK'_nn]
      intro i
      have hpos : 0 ≤ (absMajorant (jacobianMatrix T x) *ᵥ η) i := by
        simp only [mulVec, dotProduct, absMajorant_apply]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hη.nonneg j)
      rw [abs_of_nonneg hpos]
      have hsum : (absMajorant (jacobianMatrix T x) *ᵥ η) i ≤ (K : ℝ) * ∑ j : Fin n, η j := by
        simp only [mulVec, dotProduct, absMajorant_apply, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (h_entry_le x i j) (hη.nonneg j)
      have hη_min_le : η_min ≤ η i := Finset.inf'_le η (Finset.mem_univ i)
      calc
        (absMajorant (jacobianMatrix T x) *ᵥ η) i ≤ (K : ℝ) * ∑ j : Fin n, η j := hsum
        _ = K' * η_min := by dsimp [K']; rw [div_mul_cancel₀ _ hη_min_pos.ne']
        _ ≤ K' * η i := mul_le_mul_of_nonneg_left hη_min_le hK'_nn
  obtain ⟨K', hK'_nn, hK'_le⟩ := hg_bdd
  have hLip_w : ∃ K'', IsWeightedInfLipschitz η K'' T :=
    ⟨K', isWeightedInfLipschitz_of_ae_absMajorant_le hη hK'_nn ⟨K, hK⟩
      (Eventually.of_forall fun x i ↦ by
        have h1 := (weightedInfNorm_le_iff_mul hη hK'_nn).mp (hK'_le x) i
        exact (le_abs_self _).trans h1)⟩
  have h_bdd_es : IsBoundedUnder (· ≤ ·) (ae volume) g :=
    ⟨K', eventually_map.mpr (Eventually.of_forall hK'_le)⟩
  have h_cobdd_es : IsCoboundedUnder (· ≤ ·) (ae volume) g :=
    isCoboundedUnder_le_of_eventually_le (ae volume)
      (Eventually.of_forall fun _ ↦ Matrix.weightedInfNorm_nonneg _ _)
  have h_ae_es : ∀ᵐ x ∂volume, g x ≤ essSup g volume := ae_le_essSup h_bdd_es
  have h_es_nn : 0 ≤ essSup g volume := by
    have : NeBot (ae (volume : Measure (Fin n → ℝ))) :=
      ae_neBot.mpr (volume_fin_real_ne_zero n)
    obtain ⟨x, hx⟩ := h_ae_es.exists
    exact (Matrix.weightedInfNorm_nonneg _ _).trans hx
  have h_g_iff : ∀ {ℓ : ℝ}, 0 ≤ ℓ → ∀ x,
      g x ≤ ℓ ↔ absMajorant (jacobianMatrix T x) *ᵥ η ≤ ℓ • η := by
    intro ℓ hℓ x
    change Matrix.weightedInfNorm η (absMajorant (jacobianMatrix T x) *ᵥ η) ≤ ℓ ↔ _
    rw [weightedInfNorm_le_iff_mul hη hℓ]
    refine forall_congr' fun i ↦ ?_
    have hpos : 0 ≤ (absMajorant (jacobianMatrix T x) *ᵥ η) i := by
      simp only [mulVec, dotProduct, absMajorant_apply]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hη.nonneg j)
    rw [abs_of_nonneg hpos, Pi.smul_apply, smul_eq_mul]
  refine le_antisymm ?_ ?_
  · rw [weightedInfLipConst_le_iff_isWeightedInfLipschitz hη hLip_w h_es_nn,
      isWeightedInfLipschitz_iff_ae_absMajorant hη h_es_nn ⟨K, hK⟩]
    exact h_ae_es.mono fun x hx ↦ (h_g_iff h_es_nn x).mp hx
  · refine essSup_le_of_ae_le (weightedInfLipConst η T) ?_ h_cobdd_es
    have h_ae := (isWeightedInfLipschitz_iff_ae_absMajorant hη
      (weightedInfLipConst_nonneg η T) ⟨K, hK⟩).mp
        (isWeightedInfLipschitz_weightedInfLipConst hη hLip_w)
    exact h_ae.mono fun x hx ↦ (h_g_iff (weightedInfLipConst_nonneg η T) x).mpr hx

/-- **Theorem 1** (`\label{thm:inf-coenex}`, almost-everywhere formulation): a Lipschitz operator
$\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ is $(b, c)$-enriched weakly contractive with respect
to `Matrix.weightedInfNorm η` (where $b \ge 0$, $c \in [0, b + 1]$, and $\boldsymbol{\eta} \in
\mathbb{R}^n_+$) if and only if $|b I + D\mathsf{T}(\boldsymbol{x})|\boldsymbol{\eta} \le (b -
c + 1)\boldsymbol{\eta}$ for almost every $\boldsymbol{x} \in \mathbb{R}^n$. -/
theorem thm_inf_coenex {n : ℕ} {η : Fin n → ℝ} (hη : IsPositiveVec η) {b c : ℝ}
    (hb : 0 ≤ b) (hc : c ∈ Set.Icc 0 (b + 1)) {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hLip : ∃ K, LipschitzWith K T) : IsWeightedInfEnrichedWeaklyContractive η b c T ↔
      ∀ᵐ x ∂volume,
        absMajorant (b • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) *ᵥ η ≤
          (b - c + 1) • η := by
  rw [isWeightedInfEnrichedWeaklyContractive_iff_isWeightedInfLipschitz η hb hc T]
  obtain ⟨K, hK⟩ := hLip
  let Kb : ℝ≥0 := ⟨b, hb⟩
  have hLip_smul : LipschitzWith Kb (fun x : Fin n → ℝ ↦ b • x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]; rfl
  have hLip_shift : ∃ K', LipschitzWith K' (fun x ↦ b • x + T x) := ⟨Kb + K, hLip_smul.add hK⟩
  have hbc : 0 ≤ b - c + 1 := by linarith [hc.2]
  rw [isWeightedInfLipschitz_iff_ae_absMajorant hη hbc hLip_shift]
  refine eventually_congr ?_
  filter_upwards [hK.ae_differentiableAt] with x hx
  have h_id_smul : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ b • y) x :=
    differentiableAt_id.const_smul b
  have hjac : jacobianMatrix (fun y ↦ b • y + T y) x =
      b • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x := by
    rw [jacobianMatrix_add h_id_smul hx, jacobianMatrix_const_smul, jacobianMatrix_fun_id]
  rw [hjac]

/-- **Theorem 1** (`\label{thm:inf-coenex}`, everywhere-differentiable formulation): if
$\mathsf{T}$ is Lipschitz and everywhere differentiable, $(b, c)$-enriched weak contractivity with
respect to `Matrix.weightedInfNorm η` is equivalent to $|b I +
D\mathsf{T}(\boldsymbol{x})|\boldsymbol{\eta} \le (b - c + 1)\boldsymbol{\eta}$ for all
$\boldsymbol{x} \in \mathbb{R}^n$. -/
theorem thm_inf_coenex_of_differentiable {n : ℕ} {η : Fin n → ℝ} (hη : IsPositiveVec η)
    {b c : ℝ} (hb : 0 ≤ b) (hc : c ∈ Set.Icc 0 (b + 1)) {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hLip : ∃ K, LipschitzWith K T) (hDiff : Differentiable ℝ T) :
    IsWeightedInfEnrichedWeaklyContractive η b c T ↔ ∀ x : Fin n → ℝ,
        absMajorant (b • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) *ᵥ η ≤
          (b - c + 1) • η := by
  constructor
  · intro h x
    have hL := (isWeightedInfEnrichedWeaklyContractive_iff_isWeightedInfLipschitz η hb hc T).mp h
    have h_id_smul : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ b • y) x :=
      differentiableAt_id.const_smul b
    have hjac : jacobianMatrix (fun y ↦ b • y + T y) x =
        b • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x := by
      rw [jacobianMatrix_add h_id_smul (hDiff x), jacobianMatrix_const_smul, jacobianMatrix_fun_id]
    rw [← hjac]
    exact absMajorant_jacobianMatrix_mulVec_le_of_isWeightedInfLipschitz hη hL x
  · intro h
    exact (thm_inf_coenex hη hb hc hLip).mpr (Eventually.of_forall h)

/-- The essential supremum $\mathrm{diagL}(\mathsf{S}) = \mathrm{ess\,sup}_{\boldsymbol{x} \in
\mathbb{R}^n} \max_i (D\mathsf{S}(\boldsymbol{x}))_{ii}$ of the diagonal entries of the Jacobian
matrix of $\mathsf{S}$ (Eq. (7)). -/
def diagL {n : ℕ} (S : (Fin n → ℝ) → (Fin n → ℝ)) : ℝ :=
  sInf {L : ℝ | ∀ᵐ x ∂volume, ∀ i : Fin n, jacobianMatrix S x i i ≤ L}

/-- Definitional expansion of `diagL`. -/
theorem diagL_def {n : ℕ} (S : (Fin n → ℝ) → (Fin n → ℝ)) :
    diagL S = sInf {L : ℝ | ∀ᵐ x ∂volume, ∀ i : Fin n, jacobianMatrix S x i i ≤ L} := by rfl

/-- On positive-dimensional spaces (`[NeZero n]`), `diagL S` agrees with `essSup` of the maximum
diagonal Jacobian entry. -/
theorem diagL_eq_essSup {n : ℕ} [NeZero n] (S : (Fin n → ℝ) → (Fin n → ℝ)) :
    diagL S = essSup (fun x ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ jacobianMatrix S x i i)) volume := by
  rw [diagL_def, essSup_eq_sInf]
  congr 1
  ext L
  change (∀ᵐ x ∂volume, ∀ i : Fin n, jacobianMatrix S x i i ≤ L) ↔
    volume {x | L < Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ jacobianMatrix S x i i)} = 0
  rw [ae_iff]
  have hset : {x | ¬ ∀ i : Fin n, jacobianMatrix S x i i ≤ L} =
      {x | L < Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ jacobianMatrix S x i i)} := by
    ext x
    simp [Finset.lt_sup'_iff]
  rw [hset]

/-- For a Lipschitz operator $\mathsf{S}$, the diagonal Jacobian entries are bounded above by
`diagL S` almost everywhere. -/
theorem ae_jacobianMatrix_diag_le_diagL {n : ℕ} {S : (Fin n → ℝ) → (Fin n → ℝ)}
    (hLip : ∃ K, LipschitzWith K S) :
    ∀ᵐ x ∂volume, ∀ i : Fin n, jacobianMatrix S x i i ≤ diagL S := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Eventually.of_forall fun _ i ↦ Fin.elim0 i
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨K, hK⟩ := hLip
    let U : Set ℝ := {L : ℝ | ∀ᵐ x ∂volume, ∀ i : Fin n, jacobianMatrix S x i i ≤ L}
    have h_entry_le : ∀ x : Fin n → ℝ, ∀ i : Fin n, |jacobianMatrix S x i i| ≤ (K : ℝ) := by
      intro x i
      let e_i : Fin n → ℝ := Pi.single i 1
      have h1 : ‖fderiv ℝ S x e_i i‖ ≤ ‖fderiv ℝ S x e_i‖ := norm_le_pi_norm _ i
      have h2 : ‖fderiv ℝ S x e_i‖ ≤ ‖fderiv ℝ S x‖ * ‖e_i‖ :=
        ContinuousLinearMap.le_opNorm (fderiv ℝ S x) e_i
      have h3 : ‖fderiv ℝ S x‖ ≤ (K : ℝ) := norm_fderiv_le_of_lipschitz ℝ hK
      have h4 : ‖e_i‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro j; by_cases hij : j = i <;> simp [e_i, hij]
      rw [jacobianMatrix_apply, ← Real.norm_eq_abs]
      have h34 : ‖fderiv ℝ S x‖ * ‖e_i‖ ≤ (K : ℝ) * 1 :=
        mul_le_mul h3 h4 (norm_nonneg _) K.coe_nonneg
      linarith
    have hU_nonempty : U.Nonempty := by
      refine ⟨(K : ℝ), ?_⟩
      change ∀ᵐ x ∂volume, ∀ i : Fin n, jacobianMatrix S x i i ≤ (K : ℝ)
      exact Eventually.of_forall fun x i ↦ (le_abs_self _).trans (h_entry_le x i)
    have h_seq : ∀ k : ℕ, ∀ᵐ x ∂volume, ∀ i : Fin n,
        jacobianMatrix S x i i ≤ diagL S + 1 / ((k : ℝ) + 1) := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨L, hLU, hLlt⟩ := Real.lt_sInf_add_pos hU_nonempty hpos
      filter_upwards [hLU] with x hx i; exact (hx i).trans hLlt.le
    rw [← ae_all_iff] at h_seq
    filter_upwards [h_seq] with x hx i
    by_contra! hlt
    set ε := jacobianMatrix S x i i - diagL S
    have hε : 0 < ε := sub_pos.mpr hlt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have h1 : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hk' : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk; linarith
    have h2 := hx k i; linarith

/-- For a Lipschitz operator $\mathsf{T}$, `-(jacobianMatrix T x i i) ≤ diagL (-T)` holds almost
everywhere. -/
theorem ae_neg_jacobianMatrix_diag_le_diagL_neg {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hLip : ∃ K, LipschitzWith K T) :
    ∀ᵐ x ∂volume, ∀ i : Fin n, -jacobianMatrix T x i i ≤ diagL (fun y ↦ -T y) := by
  obtain ⟨K, hK⟩ := hLip
  have hLip_neg : ∃ K', LipschitzWith K' (fun y ↦ -T y) :=
    ⟨K, LipschitzWith.of_dist_le_mul fun x z ↦ by simpa [dist_neg_neg] using hK.dist_le_mul x z⟩
  filter_upwards [ae_jacobianMatrix_diag_le_diagL hLip_neg] with x hx i
  simpa [jacobianMatrix_neg] using hx i

/-- The optimal enrichment parameter $b^\star = \inf \{b \ge 0 \mid \mathsf{T} \text{ is } (b,
c)\text{-enriched weakly contractive}\}$ with respect to `Matrix.weightedInfNorm η`. -/
def bStar {n : ℕ} (η : Fin n → ℝ) (c : ℝ) (T : (Fin n → ℝ) → (Fin n → ℝ)) : ℝ :=
  sInf {b : ℝ | 0 ≤ b ∧ IsWeightedInfEnrichedWeaklyContractive η b c T}

/-- Definitional expansion of `bStar`. -/
theorem bStar_def {n : ℕ} (η : Fin n → ℝ) (c : ℝ) (T : (Fin n → ℝ) → (Fin n → ℝ)) :
    bStar η c T = sInf {b : ℝ | 0 ≤ b ∧ IsWeightedInfEnrichedWeaklyContractive η b c T} := by rfl

/-- Closedness of the set of admissible enrichment parameters at the infimum $b^\star =
\mathrm{bStar}\ \boldsymbol{\eta}\ c\ \mathsf{T}$: if $\mathsf{T}$ is Lipschitz and
$(b', c)$-enriched weakly contractive for some $b' \ge 0$, then $\mathsf{T}$ is $(b^\star,
c)$-enriched weakly contractive. -/
theorem isWeightedInfEnrichedWeaklyContractive_bStar {n : ℕ}
    {η : Fin n → ℝ} (hη : IsPositiveVec η) {b' c : ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T)
    (hb' : IsWeightedInfEnrichedWeaklyContractive η b' c T) :
    IsWeightedInfEnrichedWeaklyContractive η (bStar η c T) c T := by
  have hb'w := (isWeightedInfEnrichedWeaklyContractive_def η b' c T).mp hb'
  let S : Set ℝ := {b : ℝ | 0 ≤ b ∧ IsWeightedInfEnrichedWeaklyContractive η b c T}
  have hS_bdd : BddBelow S := ⟨0, fun b hb ↦ hb.1⟩
  have hS_ne : S.Nonempty := ⟨b', hb'w.1, hb'⟩
  have hbStar_nonneg : 0 ≤ bStar η c T := le_csInf hS_ne fun b hb ↦ hb.1
  have hc_nonneg : 0 ≤ c := hb'w.2.1.1
  have h_seq : ∀ m : ℕ, ∃ b ∈ S, b < bStar η c T + 1 / ((m : ℝ) + 1) :=
    fun m ↦ Real.lt_sInf_add_pos hS_ne (by positivity)
  choose b_seq hb_mem hb_lt using h_seq
  have hb_ge : ∀ m : ℕ, bStar η c T ≤ b_seq m := fun m ↦ csInf_le hS_bdd (hb_mem m)
  have hc_le : c ≤ bStar η c T + 1 := by
    by_contra! hgt
    set ε := c - (bStar η c T + 1)
    have hε : 0 < ε := sub_pos.mpr hgt
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have h1 : 1 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hm' : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
      linarith
    have hcb : c ≤ b_seq m + 1 :=
      ((isWeightedInfEnrichedWeaklyContractive_def η (b_seq m) c T).mp (hb_mem m).2).2.1.2
    have hlt := hb_lt m
    linarith
  have hc_mem : c ∈ Set.Icc 0 (bStar η c T + 1) := ⟨hc_nonneg, hc_le⟩
  rw [thm_inf_coenex hη hbStar_nonneg hc_mem hLip]
  have h_ae_seq : ∀ m : ℕ, ∀ᵐ x ∂volume,
      absMajorant ((b_seq m) • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) *ᵥ η ≤
        (b_seq m - c + 1) • η :=
    fun m ↦
      (thm_inf_coenex hη (hb_mem m).1
        ((isWeightedInfEnrichedWeaklyContractive_def η (b_seq m) c T).mp (hb_mem m).2).2.1
        hLip).mp (hb_mem m).2
  rw [← ae_all_iff] at h_ae_seq
  filter_upwards [h_ae_seq] with x hx i
  simp only [Pi.smul_apply, smul_eq_mul]
  by_contra! hgt
  set ε := (absMajorant ((bStar η c T) • (1 : Matrix (Fin n) (Fin n) ℝ) +
    jacobianMatrix T x) *ᵥ η) i - (bStar η c T - c + 1) * η i
  have hε : 0 < ε := sub_pos.mpr hgt
  let C : ℝ := ∑ j : Fin n, η j + η i
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ j : Fin n, η j := Finset.sum_nonneg fun j _ ↦ hη.nonneg j
    have hηi : 0 < η i := hη.pos i
    dsimp [C]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (C / ε)
  have hstep : 1 / ((m : ℝ) + 1) < ε / C := by
    rw [div_lt_div_iff₀ (by positivity) hC_pos]
    have hm' : C < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    linarith
  have hdiff_b : b_seq m - bStar η c T < ε / C := by
    have := hb_lt m
    linarith
  have hdiff_nonneg : 0 ≤ b_seq m - bStar η c T := sub_nonneg.mpr (hb_ge m)
  have h_lhs_le : (absMajorant ((bStar η c T) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      jacobianMatrix T x) *ᵥ η) i ≤
      (absMajorant ((b_seq m) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        jacobianMatrix T x) *ᵥ η) i + (b_seq m - bStar η c T) * ∑ j : Fin n, η j := by
    simp only [mulVec, dotProduct, absMajorant_apply]
    have h_term : ∀ j : Fin n,
        |((bStar η c T) • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) i j| * η j ≤
          |((b_seq m) • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) i j| * η j +
            (b_seq m - bStar η c T) * η j := by
      intro j
      have habs_diff :
          |((bStar η c T) • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) i j| -
            |((b_seq m) • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) i j| ≤
              b_seq m - bStar η c T := by
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
            mul_one]
          have htri := abs_sub_abs_le_abs_sub
            (bStar η c T + jacobianMatrix T x i i) (b_seq m + jacobianMatrix T x i i)
          have hsub : (bStar η c T + jacobianMatrix T x i i) -
              (b_seq m + jacobianMatrix T x i i) = -(b_seq m - bStar η c T) := by ring
          rw [hsub, abs_neg, abs_of_nonneg hdiff_nonneg] at htri
          exact htri
        · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
            mul_zero, zero_add, sub_self]
          exact hdiff_nonneg
      have hmul := mul_le_mul_of_nonneg_right habs_diff (hη.nonneg j)
      linarith
    calc
      ∑ j : Fin n,
          |((bStar η c T) • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) i j| * η j
        ≤ ∑ j : Fin n,
            (|((b_seq m) • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) i j| * η j +
              (b_seq m - bStar η c T) * η j) := Finset.sum_le_sum fun j _ ↦ h_term j
      _ = (∑ j : Fin n,
            |((b_seq m) • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) i j| * η j) +
            (b_seq m - bStar η c T) * ∑ j : Fin n, η j := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hxm : (absMajorant ((b_seq m) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      jacobianMatrix T x) *ᵥ η) i ≤ (b_seq m - c + 1) * η i := hx m i
  have hC_bound : (b_seq m - bStar η c T) * C < ε := by
    calc
      (b_seq m - bStar η c T) * C < (ε / C) * C := mul_lt_mul_of_pos_right hdiff_b hC_pos
      _ = ε := div_mul_cancel₀ ε hC_pos.ne'
  dsimp [C, ε] at hC_bound
  nlinarith

/-- Whenever `T` is Lipschitz and $(b', c)$-enriched weakly contractive for some $b' \ge 0$, the
infimum `bStar η c T` is an attained minimum (`IsLeast`). -/
theorem bStar_isLeast {n : ℕ} {η : Fin n → ℝ} (hη : IsPositiveVec η) {b' c : ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T)
    (hb' : IsWeightedInfEnrichedWeaklyContractive η b' c T) :
    IsLeast {b : ℝ | 0 ≤ b ∧ IsWeightedInfEnrichedWeaklyContractive η b c T} (bStar η c T) := by
  have h_mem := isWeightedInfEnrichedWeaklyContractive_bStar hη hLip hb'
  have h_mem_w := (isWeightedInfEnrichedWeaklyContractive_def η (bStar η c T) c T).mp h_mem
  exact ⟨⟨h_mem_w.1, h_mem⟩, fun b hb ↦ csInf_le ⟨0, fun _ hx ↦ hx.1⟩ hb⟩

/-- If a Lipschitz operator $\mathsf{T}$ is $(b', c)$-enriched weakly contractive with respect to
`Matrix.weightedInfNorm η` for some $b' \ge 0$, and $L$ is an almost-everywhere upper bound on
$\max_i (-D\mathsf{T}(\boldsymbol{x}))_{ii}$, then $\mathsf{T}$ is $(b, c)$-enriched weakly
contractive for every $b \ge \max(0, L)$ satisfying $c \le b + 1$. -/
theorem isWeightedInfEnrichedWeaklyContractive_of_ge_bound {n : ℕ} {η : Fin n → ℝ}
    (hη : IsPositiveVec η) {b' b c L : ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T)
    (hL : ∀ᵐ x ∂volume, ∀ i : Fin n, -jacobianMatrix T x i i ≤ L)
    (hb' : IsWeightedInfEnrichedWeaklyContractive η b' c T) (hb : max 0 L ≤ b) (hcb : c ≤ b + 1) :
    IsWeightedInfEnrichedWeaklyContractive η b c T := by
  have hb'w := (isWeightedInfEnrichedWeaklyContractive_def η b' c T).mp hb'
  have hb0 : 0 ≤ b := (le_max_left 0 L).trans hb
  have hc_mem : c ∈ Set.Icc 0 (b + 1) := ⟨hb'w.2.1.1, hcb⟩
  rw [thm_inf_coenex hη hb0 hc_mem hLip]
  have h_ae' := (thm_inf_coenex hη hb'w.1 hb'w.2.1 hLip).mp hb'
  filter_upwards [hL, h_ae'] with x hxL hx'
  have h_diag_nonneg : ∀ i : Fin n,
      0 ≤ (b • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) i i := by
    intro i
    have hLi : -jacobianMatrix T x i i ≤ b := (hxL i).trans ((le_max_right 0 L).trans hb)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith
  rw [absMajorant_eq_metzlerMajorant_of_diag_nonneg h_diag_nonneg, metzlerMajorant_add_smul_one]
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  have h_metz' : ((b' • (1 : Matrix (Fin n) (Fin n) ℝ) +
      metzlerMajorant (jacobianMatrix T x)) *ᵥ η) i ≤ (b' - c + 1) * η i := by
    rw [← metzlerMajorant_add_smul_one]
    exact (metzlerMajorant_mulVec_le_absMajorant_mulVec _ hη.nonneg i).trans (hx' i)
  have h_expand : ∀ r : ℝ,
      ((r • (1 : Matrix (Fin n) (Fin n) ℝ) + metzlerMajorant (jacobianMatrix T x)) *ᵥ η) i =
        r * η i + (metzlerMajorant (jacobianMatrix T x) *ᵥ η) i := by
    intro r; simp [Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [h_expand b]
  rw [h_expand b'] at h_metz'
  linarith

/-- On a positive-dimensional space $\mathbb{R}^n$ (`[NeZero n]`), if $\mathsf{T}$ is $(b',
c)$-enriched weakly contractive and $-D\mathsf{T}(\boldsymbol{x})_{ii} \le L$ almost everywhere,
then $c \le L + 1$ holds automatically, so $\mathsf{T}$ is $(b, c)$-enriched weakly contractive
for every $b \ge \max(0, L)$. -/
theorem isWeightedInfEnrichedWeaklyContractive_of_ge_diagL {n : ℕ} [NeZero n]
    {η : Fin n → ℝ} (hη : IsPositiveVec η) {b' b c L : ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T)
    (hL : ∀ᵐ x ∂volume, ∀ i : Fin n, -jacobianMatrix T x i i ≤ L)
    (hb' : IsWeightedInfEnrichedWeaklyContractive η b' c T) (hb : max 0 L ≤ b) :
    IsWeightedInfEnrichedWeaklyContractive η b c T := by
  have hb'w := (isWeightedInfEnrichedWeaklyContractive_def η b' c T).mp hb'
  have h_ae' := (thm_inf_coenex hη hb'w.1 hb'w.2.1 hLip).mp hb'
  obtain ⟨x, hxL, hx'⟩ := (hL.and h_ae').exists
  have h0 : (absMajorant (b' • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) *ᵥ η) 0 ≤
      (b' - c + 1) * η 0 := hx' 0
  have h_diag_le : (b' + jacobianMatrix T x 0 0) * η 0 ≤
      (absMajorant (b' • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) *ᵥ η) 0 := by
    simp only [mulVec, dotProduct, absMajorant_apply]
    have h_single : |b' + jacobianMatrix T x 0 0| * η 0 ≤
        ∑ j : Fin n, |(b' • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) 0 j| * η j := by
      have h_eq : |(b' • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) 0 0| * η 0 =
          |b' + jacobianMatrix T x 0 0| * η 0 := by simp
      rw [← h_eq]
      exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (abs_nonneg _) (hη.nonneg j))
        (Finset.mem_univ (0 : Fin n))
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hη.nonneg 0)).trans h_single
  have h_cancel : b' + jacobianMatrix T x 0 0 ≤ b' - c + 1 :=
    le_of_mul_le_mul_right (h_diag_le.trans h0) (hη.pos 0)
  have hL0 := hxL 0
  have hcb : c ≤ b + 1 := by
    have : L ≤ b := (le_max_right 0 L).trans hb; linarith
  exact isWeightedInfEnrichedWeaklyContractive_of_ge_bound hη hLip hL hb' hb hcb

/-- **Theorem 1** (optimal parameter bound): on $\mathbb{R}^n$
(`[NeZero n]`), if $\mathsf{T}$ is $(b', c)$-enriched weakly contractive with respect to
`Matrix.weightedInfNorm η` and $-D\mathsf{T}(\boldsymbol{x})_{ii} \le L$ almost everywhere,
then $0 \le b^\star \le \max(0, L)$. -/
theorem bStar_bounds_of_isWeightedInfEnrichedWeaklyContractive {n : ℕ} [NeZero n]
    {η : Fin n → ℝ} (hη : IsPositiveVec η) {b' c L : ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T)
    (hL : ∀ᵐ x ∂volume, ∀ i : Fin n, -jacobianMatrix T x i i ≤ L)
    (hb' : IsWeightedInfEnrichedWeaklyContractive η b' c T) :
    0 ≤ bStar η c T ∧ bStar η c T ≤ max 0 L := by
  have hb'w := (isWeightedInfEnrichedWeaklyContractive_def η b' c T).mp hb'
  let S : Set ℝ := {b : ℝ | 0 ≤ b ∧ IsWeightedInfEnrichedWeaklyContractive η b c T}
  have hS_bdd : BddBelow S := ⟨0, fun b hb ↦ hb.1⟩
  have hb'_mem : b' ∈ S := ⟨hb'w.1, hb'⟩
  refine ⟨le_csInf ⟨b', hb'_mem⟩ fun b hb ↦ hb.1, ?_⟩
  have h_mem : max 0 L ∈ S :=
    ⟨le_max_left 0 L,
     isWeightedInfEnrichedWeaklyContractive_of_ge_diagL hη hLip hL hb' (le_refl (max 0 L))⟩
  exact csInf_le hS_bdd h_mem

/-- Specialization of `bStar_bounds_of_isWeightedInfEnrichedWeaklyContractive` to $L =
\mathrm{diagL}(-\mathsf{T})$: $0 \le b^\star \le \max(0, \mathrm{diagL}(-\mathsf{T}))$. -/
theorem bStar_le_max_zero_diagL_neg {n : ℕ} [NeZero n]
    {η : Fin n → ℝ} (hη : IsPositiveVec η) {b' c : ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T)
    (hb' : IsWeightedInfEnrichedWeaklyContractive η b' c T) :
    0 ≤ bStar η c T ∧ bStar η c T ≤ max 0 (diagL (fun y ↦ -T y)) :=
  bStar_bounds_of_isWeightedInfEnrichedWeaklyContractive hη hLip
    (ae_neg_jacobianMatrix_diag_le_diagL_neg hLip) hb'

/-- **Corollary 1**: a Lipschitz operator $\mathsf{T} : \mathbb{R}^n \to
\mathbb{R}^n$ is weakly contractive with respect to `Matrix.weightedInfNorm η`
($\boldsymbol{\eta} \in \mathbb{R}^n_+$) if and only if
$|D\mathsf{T}(\boldsymbol{x})|\boldsymbol{\eta} \le \boldsymbol{\eta}$ for almost every
$\boldsymbol{x} \in \mathbb{R}^n$. -/
theorem cor_inf_conex {n : ℕ} {η : Fin n → ℝ} (hη : IsPositiveVec η)
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T) :
    IsWeightedInfWeaklyContractive η T ↔
      ∀ᵐ x ∂volume, absMajorant (jacobianMatrix T x) *ᵥ η ≤ η := by
  rw [← isWeightedInfEnrichedWeaklyContractive_zero_zero_iff,
    thm_inf_coenex hη (le_refl 0) ⟨le_refl 0, by norm_num⟩ hLip]
  simp

/-- **Corollary 2** (`\label{cor:inf-conex2}`, with uniform contractivity margin $c \in (0, 1]$):
a Lipschitz operator $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ is contractive with respect to
`Matrix.weightedInfNorm η` ($\boldsymbol{\eta} \in \mathbb{R}^n_+$) if and only if there exists
$c \in (0, 1]$ such that $|D\mathsf{T}(\boldsymbol{x})|\boldsymbol{\eta} \le (1 -
c)\boldsymbol{\eta}$ for almost every $\boldsymbol{x} \in \mathbb{R}^n$. -/
theorem cor_inf_conex2 {n : ℕ} {η : Fin n → ℝ} (hη : IsPositiveVec η)
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T) : IsWeightedInfContractive η T ↔
      ∃ c ∈ Set.Ioc (0 : ℝ) 1,
        ∀ᵐ x ∂volume, absMajorant (jacobianMatrix T x) *ᵥ η ≤ (1 - c) • η := by
  constructor
  · intro hC
    rcases (isWeightedInfContractive_def η T).mp hC with ⟨ℓ, ⟨hℓ0, hℓ1⟩, hT⟩
    refine ⟨1 - ℓ, ⟨sub_pos.mpr hℓ1, sub_le_self 1 hℓ0⟩, ?_⟩
    have h_ae := (isWeightedInfLipschitz_iff_ae_absMajorant hη hℓ0 hLip).mp hT
    simpa [sub_sub_cancel] using h_ae
  · rintro ⟨c, ⟨hc0, hc1⟩, h_ae⟩
    refine (isWeightedInfContractive_def η T).mpr
      ⟨1 - c, ⟨sub_nonneg.mpr hc1, sub_lt_self 1 hc0⟩, ?_⟩
    exact (isWeightedInfLipschitz_iff_ae_absMajorant hη (sub_nonneg.mpr hc1) hLip).mpr h_ae

/-- Forward pointwise implication of **Corollary 2**: if $\mathsf{T}$ is contractive with respect
to `Matrix.weightedInfNorm η`, then $(|D\mathsf{T}(\boldsymbol{x})|\boldsymbol{\eta})_i < \eta_i$
for every $\boldsymbol{x} \in \mathbb{R}^n$ and every $i$. -/
theorem absMajorant_jacobianMatrix_mulVec_lt_of_isWeightedInfContractive {n : ℕ}
    {η : Fin n → ℝ} (hη : IsPositiveVec η) {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hT : IsWeightedInfContractive η T) (x : Fin n → ℝ) (i : Fin n) :
    (absMajorant (jacobianMatrix T x) *ᵥ η) i < η i := by
  rcases (isWeightedInfContractive_def η T).mp hT with ⟨ℓ, ⟨_, hℓ1⟩, hLip⟩
  have hle : (absMajorant (jacobianMatrix T x) *ᵥ η) i ≤ ℓ * η i :=
    absMajorant_jacobianMatrix_mulVec_le_of_isWeightedInfLipschitz hη hLip x i
  have hlt : ℓ * η i < 1 * η i := mul_lt_mul_of_pos_right hℓ1 (hη.pos i)
  linarith

/-- **Corollary 2** for linear operators: a linear operator
$\boldsymbol{x} \mapsto A\boldsymbol{x}$ on $\mathbb{R}^n$ (`[NeZero n]`) is contractive with
respect to `Matrix.weightedInfNorm η` if and only if $(|A|\boldsymbol{\eta})_i < \eta_i$ for all
$i$. -/
theorem cor_inf_conex2_linear {n : ℕ} [NeZero n] {η : Fin n → ℝ} (hη : IsPositiveVec η)
    (A : Matrix (Fin n) (Fin n) ℝ) : IsWeightedInfContractive η (fun x ↦ A *ᵥ x) ↔
      ∀ i : Fin n, (absMajorant A *ᵥ η) i < η i := by
  constructor
  · intro h i
    have hlt := absMajorant_jacobianMatrix_mulVec_lt_of_isWeightedInfContractive hη h 0 i
    simpa [jacobianMatrix_mulVec_const] using hlt
  · intro h
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
    have hLip : ∃ K, LipschitzWith K (fun x ↦ A *ᵥ x) := ⟨‖L‖₊, L.lipschitzWith⟩
    let ℓ : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ (absMajorant A *ᵥ η) i / η i)
    have hℓ_nonneg : 0 ≤ ℓ := by
      have h0_mem : (0 : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ 0
      have h0_nonneg : 0 ≤ (absMajorant A *ᵥ η) 0 / η 0 := by
        refine div_nonneg ?_ (hη.nonneg 0)
        simp only [mulVec, dotProduct, absMajorant_apply]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hη.nonneg j)
      exact h0_nonneg.trans (Finset.le_sup' (fun i : Fin n ↦ (absMajorant A *ᵥ η) i / η i) h0_mem)
    have hℓ_lt_one : ℓ < 1 := by
      rw [Finset.sup'_lt_iff]; intro i _; exact (div_lt_one (hη.pos i)).mpr (h i)
    have h_le : absMajorant A *ᵥ η ≤ ℓ • η := fun i ↦ (div_le_iff₀ (hη.pos i)).mp
        (Finset.le_sup' (fun j : Fin n ↦ (absMajorant A *ᵥ η) j / η j) (Finset.mem_univ i))
    refine (isWeightedInfContractive_def η _).mpr ⟨ℓ, ⟨hℓ_nonneg, hℓ_lt_one⟩, ?_⟩
    rw [isWeightedInfLipschitz_iff_ae_absMajorant hη hℓ_nonneg hLip]
    refine Eventually.of_forall fun x ↦ ?_
    simpa [jacobianMatrix_mulVec_const] using h_le

/-- Counterexample showing that for nonlinear Lipschitz operators on $\mathbb{R}^1$, the
pointwise strict inequality $(|D\mathsf{T}(\boldsymbol{x})|\boldsymbol{\eta})_i < \eta_i$ for all
$\boldsymbol{x} \in \mathbb{R}^1$ does not imply contractivity with respect to
`Matrix.weightedInfNorm η`: $\mathsf{T}(x)_0 = \sqrt{1 + x_0^2}$ with $\eta_0 = 1$ is
$1$-Lipschitz, weakly contractive, and everywhere differentiable with $|D\mathsf{T}(x)|\eta < \eta$
everywhere, yet $\mathsf{T}$ is not contractive. -/
theorem cor_inf_conex2_counterexample : let η : Fin 1 → ℝ := fun _ ↦ 1
    let T : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ Real.sqrt (1 + (x 0) ^ 2)
    IsPositiveVec η ∧
      LipschitzWith 1 T ∧ Differentiable ℝ T ∧ IsWeightedInfWeaklyContractive η T ∧
      (∀ x : Fin 1 → ℝ, ∀ i : Fin 1, (absMajorant (jacobianMatrix T x) *ᵥ η) i < η i) ∧
      ¬ IsWeightedInfContractive η T := by
  intro η T
  have hη : IsPositiveVec η := isPositiveVec_iff.mpr fun _ ↦ zero_lt_one
  have h_scalar_lip : ∀ a b : ℝ,
      |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| ≤ |a - b| := by
    intro a b
    have ha_pos : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hb_pos : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h_sum_pos : 0 < Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) := add_pos ha_pos hb_pos
    have ha_le : |a| ≤ Real.sqrt (1 + a ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have hb_le : |b| ≤ Real.sqrt (1 + b ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have h_ab : |a + b| ≤ Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) :=
      (abs_add_le a b).trans (add_le_add ha_le hb_le)
    have h_prod : |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| *
        (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) = |a - b| * |a + b| := by
      rw [← abs_of_pos h_sum_pos, ← abs_mul, mul_comm (Real.sqrt _ - Real.sqrt _), ← sq_sub_sq,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have h_alg : (1 + a ^ 2) - (1 + b ^ 2) = (a - b) * (a + b) := by ring
      rw [h_alg, abs_mul]
    have h_ineq : |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| *
        (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) ≤
        |a - b| * (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) := by
      rw [h_prod]; exact mul_le_mul_of_nonneg_left h_ab (abs_nonneg (a - b))
    exact le_of_mul_le_mul_right h_ineq h_sum_pos
  have hLip : LipschitzWith 1 T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i; fin_cases i
    rw [Real.dist_eq, dist_eq_norm]
    exact (h_scalar_lip (x 0) (y 0)).trans (norm_le_pi_norm (x - y) 0)
  let π0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t ^ 2)
  have h_hasFDeriv : ∀ x : Fin 1 → ℝ,
      HasFDerivAt T (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          (x 0 / Real.sqrt (1 + (x 0) ^ 2)) • π0) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x 0) (π0 x) := by
      simpa [π0] using (hasDerivAt_pow 2 (x 0)).const_add 1
    have h2 : HasDerivAt φ (x 0 / Real.sqrt (1 + (x 0) ^ 2)) (π0 x) := by
      have hs := h1.sqrt (by dsimp [π0]; positivity)
      have h_eq : (2 * x 0) / (2 * Real.sqrt (1 + (π0 x) ^ 2)) =
          x 0 / Real.sqrt (1 + (x 0) ^ 2) := mul_div_mul_left (x 0) _ two_ne_zero
      rwa [h_eq] at hs
    have h3 : HasFDerivAt (φ ∘ π0) ((x 0 / Real.sqrt (1 + (x 0) ^ 2)) • π0) x :=
      h2.comp_hasFDerivAt x π0.hasFDerivAt
    exact hasFDerivAt_pi.mpr fun _ ↦ h3
  have hDiff : Differentiable ℝ T := fun x ↦ (h_hasFDeriv x).differentiableAt
  have h_jac : ∀ (x : Fin 1 → ℝ) (i j : Fin 1),
      jacobianMatrix T x i j = x 0 / Real.sqrt (1 + (x 0) ^ 2) := by
    intro x i j; fin_cases i; fin_cases j
    simp [jacobianMatrix_apply, (h_hasFDeriv x).fderiv, π0]
  have h_strict : ∀ x : Fin 1 → ℝ, ∀ i : Fin 1,
      (absMajorant (jacobianMatrix T x) *ᵥ η) i < η i := by
    intro x i; fin_cases i
    simp only [mulVec, dotProduct, Fin.sum_univ_one, absMajorant_apply, h_jac, η, mul_one]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      div_lt_one (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hWeak : IsWeightedInfWeaklyContractive η T := by
    refine (isWeightedInfWeaklyContractive_def η T).mpr
      ((isWeightedInfLipschitz_def η 1 T).mpr ⟨zero_le_one, fun x y ↦ ?_⟩)
    rw [one_mul, weightedInfNorm_le_iff_mul hη (Matrix.weightedInfNorm_nonneg η (x - y))]
    intro i; fin_cases i
    have h1 := h_scalar_lip (x 0) (y 0)
    have h2 := Matrix.abs_le_weightedInfNorm_mul hη.pos (x - y) 0
    simpa [T, η] using h1.trans h2
  have hNotContr : ¬ IsWeightedInfContractive η T := by
    intro hC
    rcases (isWeightedInfContractive_def η T).mp hC with ⟨ℓ, ⟨_, hℓ1⟩, hT_lip⟩
    have h1ℓ : 0 < 1 - ℓ := sub_pos.mpr hℓ1
    let t : ℝ := 2 / (1 - ℓ)
    have ht_pos : 0 < t := div_pos zero_lt_two h1ℓ
    let x : Fin 1 → ℝ := fun _ ↦ t
    let y : Fin 1 → ℝ := 0
    have h_ineq := ((isWeightedInfLipschitz_def η ℓ T).mp hT_lip).2 x y
    have h_lhs : t - 1 < Matrix.weightedInfNorm η (T x - T y) := by
      have h_le := Matrix.abs_le_weightedInfNorm_mul hη.pos (T x - T y) 0
      have hTxy : (T x - T y) 0 = Real.sqrt (1 + t ^ 2) - 1 := by simp [T, x, y]
      have hη0 : η 0 = 1 := rfl
      rw [hTxy, hη0, mul_one] at h_le
      have ht_lt : t < Real.sqrt (1 + t ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq ht_pos.le]
        exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have h_abs : Real.sqrt (1 + t ^ 2) - 1 ≤ |Real.sqrt (1 + t ^ 2) - 1| := le_abs_self _
      linarith
    have h_rhs : Matrix.weightedInfNorm η (x - y) = t := by
      apply le_antisymm
      · rw [weightedInfNorm_le_iff_mul hη ht_pos.le]
        intro i; fin_cases i; simp [x, y, η, abs_of_pos ht_pos]
      · have h := Matrix.abs_le_weightedInfNorm_mul hη.pos (x - y) 0
        have h_xy0 : (x - y) 0 = t := by simp [x, y]
        have hη0 : η 0 = 1 := rfl
        rw [h_xy0, hη0, mul_one, abs_of_pos ht_pos] at h
        exact h
    rw [h_rhs] at h_ineq
    have h_contra : (1 - ℓ) * t < 1 := by linarith
    have h_eq : (1 - ℓ) * t = 2 := mul_div_cancel₀ 2 h1ℓ.ne'
    linarith
  exact ⟨hη, hLip, hDiff, hWeak, h_strict, hNotContr⟩

end Papers.arxiv_2506_17990
