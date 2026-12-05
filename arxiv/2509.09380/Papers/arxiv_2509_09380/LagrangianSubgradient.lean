module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Giuliani, Michele Lombardi, "Robust
   Non-Linear Correlations via Polynomial Regression", arXiv:2509.09380 (v1),
   https://arxiv.org/abs/2509.09380. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.PrimalDual.LagrangianRelaxation.EverettMultiplier
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2509_09380.Defs

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lagrangian Soundness, Differentiability, Subgradients, and Errata Counterexamples

Formalizes Section 3.3 and Appendix C of `arXiv:2509.09380v1`:

* **Lagrangian Soundness & Convergence**: `lagrangian_sandwiched_inequality`,
  `lagrangian_multiplier_monotone`, `lagrangianObj_cov_expansion`,
  `lagrangianPenalty_cov_expansion`, `convexOn_lagrangianObj`, `lagrangian_exact_penalty_bound`,
  `lagrangian_penalty_tendsto_zero`, `lagrangian_obj_tendsto_constrained_sInf`.
* **Differentiability & Unconditional Subgradients (Section 3.3, lines 313–317)**:
  `differentiableAt_empiricalCorrelation_poly`, `sampleHgrKb_subgradient_of_attained`,
  `exists_sampleHgrKb_subgradient`.
* **Source Discrepancies (`README.md#formalization-notes`)**: `errata_lagrangianPenalty_zero_const`,
  `errata_lagrangianPenalty_not_convex`, `errata_lagrangian_subproblem_not_convex`,
  `errata_lagrangianObj_not_coercive_kernel`.
-/

public section

namespace Papers.arxiv_2509_09380

open MeasureTheory ProbabilityTheory Matrix Filter Topology PaperLib
open scoped ProbabilityTheory ENNReal

/-! ### 1. Lagrangian Soundness, Covariance Expansions, and Asymptotic Convergence -/

section LagrangianSoundness

private lemma sampleCovariance_poly_mulVec {n d₁ d₂ : ℕ} (x y : Fin n → ℝ)
    (w₁ : Fin d₁ → ℝ) (w₂ : Fin d₂ → ℝ) :
    ProbabilityTheory.sampleCovariance (polyFeatureMatrix x d₁ *ᵥ w₁)
        (polyFeatureMatrix y d₂ *ᵥ w₂) =
      ∑ i : Fin d₁, ∑ j : Fin d₂, w₁ i * w₂ j *
        ProbabilityTheory.sampleCovariance (fun t ↦ x t ^ (i.val + 1))
          (fun t ↦ y t ^ (j.val + 1)) := by
  rw [ProbabilityTheory.sampleCovariance_eq_sum_centerVec,
    ← centeredPolyFeatureMatrix_mulVec_eq_centerVec,
    ← centeredPolyFeatureMatrix_mulVec_eq_centerVec, Fintype.card_fin]
  have hterm : ∀ t : Fin n,
      (centeredPolyFeatureMatrix x d₁ *ᵥ w₁) t * (centeredPolyFeatureMatrix y d₂ *ᵥ w₂) t =
        ∑ i : Fin d₁, ∑ j : Fin d₂, w₁ i * w₂ j *
          (ProbabilityTheory.centerVec (fun s ↦ x s ^ (i.val + 1)) t *
            ProbabilityTheory.centerVec (fun s ↦ y s ^ (j.val + 1)) t) := fun t ↦ by
    simp only [mulVec, dotProduct, centeredPolyFeatureMatrix_apply, Finset.sum_mul]
    congr 1 with i; simp only [Finset.mul_sum]; congr 1 with j; ring
  simp_rw [hterm]
  rw [Finset.sum_comm (β := ℝ), Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (β := ℝ), Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ by
    simp only [← Finset.mul_sum, mul_div_assoc,
      ProbabilityTheory.sampleCovariance_eq_sum_centerVec, Fintype.card_fin]

private lemma empiricalNormSq_sub_eq_cov {n : ℕ} {u v : Fin n → ℝ}
    (hu : ProbabilityTheory.sampleMean u = 0) (hv : ProbabilityTheory.sampleMean v = 0) :
    empiricalNormSq (u - v) =
      empiricalNormSq u - 2 * ProbabilityTheory.sampleCovariance u v + empiricalNormSq v := by
  rw [empiricalNormSq_def, empiricalNormSq_def, empiricalNormSq_def,
    ProbabilityTheory.sampleCovariance_eq_sum_centerVec, Fintype.card_fin, div_eq_inv_mul]
  simp only [ProbabilityTheory.centerVec_apply, hu, hv, sub_zero, Pi.sub_apply, sub_sq,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; ring

/-- **Everett's sandwiched cost-difference inequality** for the polynomial HGR Lagrangian
`(lagrangianObj, lagrangianPenalty)`. -/
theorem lagrangian_sandwiched_inequality {n h k : ℕ} {a b : Fin n → ℝ} {μ ν : ℝ}
    {α₁ α₂ : Fin h → ℝ} {β₁ β₂ : Fin k → ℝ}
    (hm : Optimization.IsLagrangianMinimizer (fun p ↦ lagrangianObj a b h k p.1 p.2)
      (fun p : (Fin h → ℝ) × (Fin k → ℝ) ↦ lagrangianPenalty b k p.2) μ (α₁, β₁))
    (hn : Optimization.IsLagrangianMinimizer (fun p ↦ lagrangianObj a b h k p.1 p.2)
      (fun p : (Fin h → ℝ) × (Fin k → ℝ) ↦ lagrangianPenalty b k p.2) ν (α₂, β₂)) :
    μ * (lagrangianPenalty b k β₁ - lagrangianPenalty b k β₂) ≤
      lagrangianObj a b h k α₂ β₂ - lagrangianObj a b h k α₁ β₁ ∧
    lagrangianObj a b h k α₂ β₂ - lagrangianObj a b h k α₁ β₁ ≤
      ν * (lagrangianPenalty b k β₁ - lagrangianPenalty b k β₂) :=
  Optimization.everett_sandwiched_inequality hm hn

/-- **Multiplier-penalty monotonicity** for the polynomial HGR Lagrangian: a strictly smaller
penalty at `(α₂, β₂)` than at `(α₁, β₁)` forces `μ ≤ ν`, and conversely `ν ≤ μ`. -/
theorem lagrangian_multiplier_monotone {n h k : ℕ} {a b : Fin n → ℝ} {μ ν : ℝ}
    {α₁ α₂ : Fin h → ℝ} {β₁ β₂ : Fin k → ℝ}
    (hm : Optimization.IsLagrangianMinimizer (fun p ↦ lagrangianObj a b h k p.1 p.2)
      (fun p : (Fin h → ℝ) × (Fin k → ℝ) ↦ lagrangianPenalty b k p.2) μ (α₁, β₁))
    (hn : Optimization.IsLagrangianMinimizer (fun p ↦ lagrangianObj a b h k p.1 p.2)
      (fun p : (Fin h → ℝ) × (Fin k → ℝ) ↦ lagrangianPenalty b k p.2) ν (α₂, β₂)) :
    (lagrangianPenalty b k β₂ < lagrangianPenalty b k β₁ → μ ≤ ν) ∧
    (lagrangianPenalty b k β₁ < lagrangianPenalty b k β₂ → ν ≤ μ) :=
  ⟨fun hlt ↦ Optimization.everett_penalty_gt_imp_le hm hn hlt,
   fun hlt ↦ Optimization.everett_penalty_lt_imp_ge hm hn hlt⟩

/-- **Quadratic covariance expansion of `lagrangianObj`**: expands
`empiricalNormSq (𝐏̃_a^h *ᵥ α - 𝐏̃_b^k *ᵥ β)` as a bilinear form in monomial sample covariances. -/
theorem lagrangianObj_cov_expansion {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ)
    (α : Fin h → ℝ) (β : Fin k → ℝ) :
    lagrangianObj a b h k α β =
      (∑ i : Fin h, ∑ j : Fin h, α i * α j *
        ProbabilityTheory.sampleCovariance (fun t ↦ a t ^ (i.val + 1))
          (fun t ↦ a t ^ (j.val + 1))) -
      2 * (∑ i : Fin h, ∑ j : Fin k, α i * β j *
        ProbabilityTheory.sampleCovariance (fun t ↦ a t ^ (i.val + 1))
          (fun t ↦ b t ^ (j.val + 1))) +
      (∑ i : Fin k, ∑ j : Fin k, β i * β j *
        ProbabilityTheory.sampleCovariance (fun t ↦ b t ^ (i.val + 1))
          (fun t ↦ b t ^ (j.val + 1))) := by
  have hcov_center : ProbabilityTheory.sampleCovariance
      (centeredPolyFeatureMatrix a h *ᵥ α) (centeredPolyFeatureMatrix b k *ᵥ β) =
      ProbabilityTheory.sampleCovariance (polyFeatureMatrix a h *ᵥ α)
        (polyFeatureMatrix b k *ᵥ β) := by
    simp only [centeredPolyFeatureMatrix_mulVec_eq_centerVec,
      ProbabilityTheory.sampleCovariance_eq_sum_centerVec, ProbabilityTheory.centerVec_apply,
      ProbabilityTheory.sampleMean_centerVec, sub_zero]
  rw [lagrangianObj_def,
    empiricalNormSq_sub_eq_cov (sampleMean_centeredPoly_mulVec a h α)
      (sampleMean_centeredPoly_mulVec b k β),
    empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero (sampleMean_centeredPoly_mulVec a h α),
    empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero (sampleMean_centeredPoly_mulVec b k β),
    sampleVariance_centeredPoly_mulVec, sampleVariance_centeredPoly_mulVec,
    ← ProbabilityTheory.sampleCovariance_self, ← ProbabilityTheory.sampleCovariance_self,
    hcov_center, sampleCovariance_poly_mulVec a a α α, sampleCovariance_poly_mulVec a b α β,
    sampleCovariance_poly_mulVec b b β β]

/-- **Quadratic covariance expansion of `lagrangianPenalty`**. -/
theorem lagrangianPenalty_cov_expansion {n : ℕ} (b : Fin n → ℝ) (k : ℕ) (β : Fin k → ℝ) :
    lagrangianPenalty b k β =
      |(∑ i : Fin k, ∑ j : Fin k, β i * β j *
        ProbabilityTheory.sampleCovariance (fun t ↦ b t ^ (i.val + 1))
          (fun t ↦ b t ^ (j.val + 1))) - 1| := by
  rw [lagrangianPenalty_def, sampleVariance_centeredPoly_mulVec,
    ← ProbabilityTheory.sampleCovariance_self, sampleCovariance_poly_mulVec b b β β]

/-- The quadratic residual objective `p ↦ lagrangianObj a b h k p.1 p.2` is globally convex on
`(Fin h → ℝ) × (Fin k → ℝ)`. -/
theorem convexOn_lagrangianObj {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) :
    ConvexOn ℝ Set.univ
      (fun p : (Fin h → ℝ) × (Fin k → ℝ) ↦ lagrangianObj a b h k p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ u v hu hv huv ↦ ?_⟩
  set x := centeredPolyFeatureMatrix a h *ᵥ p.1 - centeredPolyFeatureMatrix b k *ᵥ p.2
  set y := centeredPolyFeatureMatrix a h *ᵥ q.1 - centeredPolyFeatureMatrix b k *ᵥ q.2
  have hlin : centeredPolyFeatureMatrix a h *ᵥ (u • p.1 + v • q.1) -
      centeredPolyFeatureMatrix b k *ᵥ (u • p.2 + v • q.2) = u • x + v • y := by
    dsimp only [x, y]; ext i; simp [mulVec_add, mulVec_smul]; ring
  change lagrangianObj a b h k (u • p.1 + v • q.1) (u • p.2 + v • q.2) ≤
    u * lagrangianObj a b h k p.1 p.2 + v * lagrangianObj a b h k q.1 q.2
  rw [lagrangianObj_def, hlin, lagrangianObj_def, lagrangianObj_def,
    empiricalNormSq_def, empiricalNormSq_def, empiricalNormSq_def]
  have hsum : ∑ i : Fin n, (u • x + v • y) i ^ 2 ≤
      u * ∑ i : Fin n, x i ^ 2 + v * ∑ i : Fin n, y i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (Even.convexOn_pow even_two (𝕜 := ℝ)).2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) hu hv huv
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, (u • x + v • y) i ^ 2
      ≤ (n : ℝ)⁻¹ * (u * ∑ i : Fin n, x i ^ 2 + v * ∑ i : Fin n, y i ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = u * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2) + v * ((n : ℝ)⁻¹ * ∑ i : Fin n, y i ^ 2) := by ring

/-- **Exact penalty bound**: whenever `(α₀, β₀)` satisfies `lagrangianPenalty b k β₀ = 0` and
`0 < μ`, any Lagrangian minimizer `(α, β)` at multiplier `μ` satisfies
`lagrangianPenalty b k β ≤ (lagrangianObj a b h k α₀ β₀ - lagrangianObj a b h k α β) / μ`. -/
theorem lagrangian_exact_penalty_bound {n h k : ℕ} {a b : Fin n → ℝ} {μ : ℝ}
    {α α₀ : Fin h → ℝ} {β β₀ : Fin k → ℝ}
    (hm : Optimization.IsLagrangianMinimizer (fun p ↦ lagrangianObj a b h k p.1 p.2)
      (fun p : (Fin h → ℝ) × (Fin k → ℝ) ↦ lagrangianPenalty b k p.2) μ (α, β))
    (hfeas : lagrangianPenalty b k β₀ = 0) (hμ : 0 < μ) :
    lagrangianPenalty b k β ≤ (lagrangianObj a b h k α₀ β₀ - lagrangianObj a b h k α β) / μ :=
  Optimization.everett_penalty_le_of_eq_zero_feasible (x₀ := (α₀, β₀)) hm hfeas hμ

/-- **Asymptotic penalty convergence**: whenever the unit-variance constraint is feasible,
`lagrangianPenalty b k (sol μ).2` converges to `0` as `μ → +∞`. -/
theorem lagrangian_penalty_tendsto_zero {n h k : ℕ} {a b : Fin n → ℝ}
    (hfeas : ∃ β₀ : Fin k → ℝ,
      ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β₀) = 1)
    {sol : ℝ → (Fin h → ℝ) × (Fin k → ℝ)}
    (hsol : ∀ μ : ℝ, 0 < μ → Optimization.IsLagrangianMinimizer
      (fun p ↦ lagrangianObj a b h k p.1 p.2)
      (fun p : (Fin h → ℝ) × (Fin k → ℝ) ↦ lagrangianPenalty b k p.2) μ (sol μ)) :
    Filter.Tendsto (fun μ ↦ lagrangianPenalty b k (sol μ).2) Filter.atTop (nhds 0) := by
  obtain ⟨β₀, hβ₀⟩ := hfeas
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := lagrangianObj a b h k 0 β₀)).div_atTop tendsto_id)
    (Eventually.of_forall fun μ ↦ lagrangianPenalty_nonneg b k (sol μ).2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
  exact (lagrangian_exact_penalty_bound (α₀ := 0) (hsol μ hμ)
    ((lagrangianPenalty_eq_zero_iff b k β₀).mpr hβ₀) hμ).trans (div_le_div_of_nonneg_right
      (by linarith [lagrangianObj_nonneg a b h k (sol μ).1 (sol μ).2]) hμ.le)

/-- **Asymptotic objective convergence**: whenever the unit-variance constraint is feasible,
`lagrangianObj a b h k (sol μ).1 (sol μ).2` converges as `μ → +∞` to the constrained infimum. -/
theorem lagrangian_obj_tendsto_constrained_sInf {n h k : ℕ} {a b : Fin n → ℝ}
    (hfeas : ∃ β₀ : Fin k → ℝ,
      ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β₀) = 1)
    {sol : ℝ → (Fin h → ℝ) × (Fin k → ℝ)}
    (hsol : ∀ μ : ℝ, 0 < μ → Optimization.IsLagrangianMinimizer
      (fun p ↦ lagrangianObj a b h k p.1 p.2)
      (fun p : (Fin h → ℝ) × (Fin k → ℝ) ↦ lagrangianPenalty b k p.2) μ (sol μ)) :
    Filter.Tendsto (fun μ ↦ lagrangianObj a b h k (sol μ).1 (sol μ).2) Filter.atTop
      (nhds (sInf { v : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
        ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β) = 1 ∧
        v = lagrangianObj a b h k α β })) := by
  set S : Set ℝ := { v : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
    ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β) = 1 ∧
    v = lagrangianObj a b h k α β }
  set v_star := sInf S
  obtain ⟨β₀, hβ₀⟩ := hfeas
  have hS_ne : S.Nonempty := ⟨lagrangianObj a b h k 0 β₀, 0, β₀, hβ₀, rfl⟩
  have hS_nonneg : ∀ v ∈ S, 0 ≤ v := fun v ⟨α', β', _, hv⟩ ↦
    hv ▸ lagrangianObj_nonneg a b h k α' β'
  have hv_nonneg : 0 ≤ v_star := le_csInf hS_ne hS_nonneg
  have hpen_lim := lagrangian_penalty_tendsto_zero ⟨β₀, hβ₀⟩ hsol
  have hlower_lim : Tendsto (fun μ ↦ (1 - lagrangianPenalty b k (sol μ).2) * v_star)
      atTop (nhds v_star) := by
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpen_lim).mul_const v_star
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hpen_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with μ hμ_pen
    set v_μ := ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ (sol μ).2)
    have hv_ge : 1 - lagrangianPenalty b k (sol μ).2 ≤ v_μ := by
      linarith [lagrangianPenalty_def b k (sol μ).2 ▸ neg_abs_le (v_μ - 1)]
    have hv_pos : 0 < v_μ := by linarith
    set s := (√v_μ)⁻¹
    have hs_sq : s ^ 2 = v_μ⁻¹ := by dsimp only [s]; rw [inv_pow, Real.sq_sqrt hv_pos.le]
    have hfeas' : ProbabilityTheory.sampleVariance
        (centeredPolyFeatureMatrix b k *ᵥ (s • (sol μ).2)) = 1 := by
      rw [mulVec_smul, show s • (centeredPolyFeatureMatrix b k *ᵥ (sol μ).2) =
          fun i ↦ s * (centeredPolyFeatureMatrix b k *ᵥ (sol μ).2) i from rfl,
        ProbabilityTheory.sampleVariance_const_mul, hs_sq, inv_mul_cancel₀ hv_pos.ne']
    have hv_mul : v_μ * v_star ≤ lagrangianObj a b h k (sol μ).1 (sol μ).2 := by
      have hmul := mul_le_mul_of_nonneg_left
        (lagrangianObj_smul a b h k s (sol μ).1 (sol μ).2 ▸
          csInf_le ⟨0, hS_nonneg⟩ ⟨s • (sol μ).1, s • (sol μ).2, hfeas', rfl⟩) hv_pos.le
      rwa [hs_sq, ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul] at hmul
    exact (mul_le_mul_of_nonneg_right hv_ge hv_nonneg).trans hv_mul
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
    exact le_csInf hS_ne fun v ⟨α', β', hβ', hv_eq⟩ ↦ hv_eq ▸
      Optimization.everett_cost_le_of_eq_zero_feasible (x₀ := (α', β')) (hsol μ hμ)
        ((lagrangianPenalty_eq_zero_iff b k β').mpr hβ')
        (fun p ↦ lagrangianPenalty_nonneg b k p.2) hμ

end LagrangianSoundness

/-! ### 2. Differentiability of Polynomial Correlation and Unconditional Subgradients -/

section DifferentiabilityAndSubgradients

private lemma differentiable_polyFeatureMatrix_mulVec_apply (n d : ℕ) (w : Fin d → ℝ) (i : Fin n) :
    Differentiable ℝ (fun x : Fin n → ℝ ↦ (polyFeatureMatrix x d *ᵥ w) i) := by
  simp only [polyFeatureMatrix_mulVec_apply]
  exact Differentiable.fun_sum fun j _ ↦
    ((differentiable_apply (𝕜 := ℝ) i).pow (j.val + 1)).mul_const (w j)

private lemma differentiable_sampleCovariance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f g : E → Fin n → ℝ}
    (hf : ∀ i, Differentiable ℝ (fun p ↦ f p i)) (hg : ∀ i, Differentiable ℝ (fun p ↦ g p i)) :
    Differentiable ℝ (fun p ↦ ProbabilityTheory.sampleCovariance (f p) (g p)) := by
  have hm_f : Differentiable ℝ (fun p ↦ ProbabilityTheory.sampleMean (f p)) := by
    simp only [ProbabilityTheory.sampleMean_apply]; fun_prop
  have hm_g : Differentiable ℝ (fun p ↦ ProbabilityTheory.sampleMean (g p)) := by
    simp only [ProbabilityTheory.sampleMean_apply]; fun_prop
  simp only [ProbabilityTheory.sampleCovariance_def]; fun_prop

private lemma differentiable_sampleVariance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → Fin n → ℝ} (hf : ∀ i, Differentiable ℝ (fun p ↦ f p i)) :
    Differentiable ℝ (fun p ↦ ProbabilityTheory.sampleVariance (f p)) := by
  simp only [← ProbabilityTheory.sampleCovariance_self]; exact differentiable_sampleCovariance hf hf

/-- Joint Fréchet differentiability of `empiricalCorrelation (𝐏_a^h *ᵥ α) (𝐏_b^k *ᵥ β)` with
respect to `(a, b)` whenever both polynomial projections have strictly positive sample variance. -/
theorem differentiableAt_empiricalCorrelation_poly {n h k : ℕ} {a₀ b₀ : Fin n → ℝ}
    {α : Fin h → ℝ} {β : Fin k → ℝ}
    (ha : 0 < ProbabilityTheory.sampleVariance (polyFeatureMatrix a₀ h *ᵥ α))
    (hb : 0 < ProbabilityTheory.sampleVariance (polyFeatureMatrix b₀ k *ᵥ β)) :
    DifferentiableAt ℝ
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ProbabilityTheory.empiricalCorrelation
          (polyFeatureMatrix p.1 h *ᵥ α) (polyFeatureMatrix p.2 k *ᵥ β))
      (a₀, b₀) := by
  let u : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ := fun p ↦ polyFeatureMatrix p.1 h *ᵥ α
  let v : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ := fun p ↦ polyFeatureMatrix p.2 k *ᵥ β
  have hu : ∀ i, Differentiable ℝ (fun p ↦ u p i) := fun i ↦
    (differentiable_polyFeatureMatrix_mulVec_apply n h α i).comp differentiable_fst
  have hv : ∀ i, Differentiable ℝ (fun p ↦ v p i) := fun i ↦
    (differentiable_polyFeatureMatrix_mulVec_apply n k β i).comp differentiable_snd
  have hcov :
      DifferentiableAt ℝ (fun p ↦ ProbabilityTheory.sampleCovariance (u p) (v p)) (a₀, b₀) :=
    (differentiable_sampleCovariance hu hv).differentiableAt
  have hvar_u : DifferentiableAt ℝ (fun p ↦ ProbabilityTheory.sampleVariance (u p)) (a₀, b₀) :=
    (differentiable_sampleVariance hu).differentiableAt
  have hvar_v : DifferentiableAt ℝ (fun p ↦ ProbabilityTheory.sampleVariance (v p)) (a₀, b₀) :=
    (differentiable_sampleVariance hv).differentiableAt
  have hha : ProbabilityTheory.sampleVariance (u (a₀, b₀)) ≠ 0 := ha.ne'
  have hhb : ProbabilityTheory.sampleVariance (v (a₀, b₀)) ≠ 0 := hb.ne'
  have hden : √(ProbabilityTheory.sampleVariance (u (a₀, b₀))) *
      √(ProbabilityTheory.sampleVariance (v (a₀, b₀))) ≠ 0 :=
    mul_ne_zero (Real.sqrt_ne_zero'.mpr ha) (Real.sqrt_ne_zero'.mpr hb)
  have heq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ProbabilityTheory.empiricalCorrelation
      (polyFeatureMatrix p.1 h *ᵥ α) (polyFeatureMatrix p.2 k *ᵥ β)) =
      fun p ↦ ProbabilityTheory.sampleCovariance (u p) (v p) /
        (√(ProbabilityTheory.sampleVariance (u p)) * √(ProbabilityTheory.sampleVariance (v p))) :=
    funext fun p ↦ by rw [ProbabilityTheory.empiricalCorrelation_def,
      ProbabilityTheory.sampleStdDev_def, ProbabilityTheory.sampleStdDev_def]
  rw [heq]; fun_prop (disch := assumption)

/-- **First-order Fréchet subgradient inequality**: if `(α, β)` attains `sampleHgrKb a₀ b₀ h k`
and `g` is the Fréchet derivative of `p ↦ empiricalCorrelation (𝐏_{p.1}^h *ᵥ α) (𝐏_{p.2}^k *ᵥ β)`
at `(a₀, b₀)`, then `g` is a valid Fréchet subgradient of `sampleHgrKb` at `(a₀, b₀)`. -/
theorem sampleHgrKb_subgradient_of_attained {n h k : ℕ} {a₀ b₀ : Fin n → ℝ}
    {α : Fin h → ℝ} {β : Fin k → ℝ}
    (hatt : sampleHgrKb a₀ b₀ h k =
      ProbabilityTheory.empiricalCorrelation
        (polyFeatureMatrix a₀ h *ᵥ α) (polyFeatureMatrix b₀ k *ᵥ β))
    {g : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ}
    (hg : HasFDerivAt
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ProbabilityTheory.empiricalCorrelation
          (polyFeatureMatrix p.1 h *ᵥ α) (polyFeatureMatrix p.2 k *ᵥ β))
      g (a₀, b₀)) :
    ∀ ε > 0, ∃ δ > 0, ∀ a b : Fin n → ℝ,
      ‖(a, b) - (a₀, b₀)‖ < δ →
      sampleHgrKb a₀ b₀ h k + g (a - a₀, b - b₀) - ε * ‖(a, b) - (a₀, b₀)‖ ≤
        sampleHgrKb a b h k := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hg.isLittleO.def hε)
  refine ⟨δ, hδ_pos, fun a b hab ↦ ?_⟩
  have hbound := hδ (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
  change ‖ProbabilityTheory.empiricalCorrelation (polyFeatureMatrix a h *ᵥ α)
        (polyFeatureMatrix b k *ᵥ β) -
      ProbabilityTheory.empiricalCorrelation (polyFeatureMatrix a₀ h *ᵥ α)
        (polyFeatureMatrix b₀ k *ᵥ β) - g ((a, b) - (a₀, b₀))‖ ≤
    ε * ‖(a, b) - (a₀, b₀)‖ at hbound
  have hneg := (abs_le.mp (Real.norm_eq_abs _ ▸ hbound)).1
  have hle := empiricalCorrelation_poly_le_sampleHgrKb a b α β
  change -(ε * ‖(a, b) - (a₀, b₀)‖) ≤
    ProbabilityTheory.empiricalCorrelation (polyFeatureMatrix a h *ᵥ α)
      (polyFeatureMatrix b k *ᵥ β) -
    ProbabilityTheory.empiricalCorrelation (polyFeatureMatrix a₀ h *ᵥ α)
      (polyFeatureMatrix b₀ k *ᵥ β) - g (a - a₀, b - b₀) at hneg
  rw [← hatt] at hneg
  linarith

private lemma sampleVariance_pos_of_empiricalCorrelation_pos {n : ℕ} {x y : Fin n → ℝ}
    (h : 0 < ProbabilityTheory.empiricalCorrelation x y) :
    0 < ProbabilityTheory.sampleVariance x ∧ 0 < ProbabilityTheory.sampleVariance y := by
  have hpos : ∀ {u v : Fin n → ℝ}, 0 < ProbabilityTheory.empiricalCorrelation u v →
      0 < ProbabilityTheory.sampleVariance u := fun {u v} huv ↦
    (ProbabilityTheory.sampleVariance_nonneg u).lt_of_ne' fun h0 ↦ by
      rw [ProbabilityTheory.empiricalCorrelation_def, ProbabilityTheory.sampleStdDev_def, h0,
        Real.sqrt_zero, zero_mul, div_zero] at huv; exact lt_irrefl 0 huv
  exact ⟨hpos h, hpos (ProbabilityTheory.empiricalCorrelation_comm x y ▸ h)⟩

private lemma isCompact_range_inter_unitSphere {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    IsCompact ((LinearMap.range (Matrix.mulVecLin M) : Set (Fin n → ℝ)) ∩
      { u : Fin n → ℝ | empiricalNormSq u = 1 }) := by
  have hcont : Continuous (empiricalNormSq : (Fin n → ℝ) → ℝ) := by
    rw [show (empiricalNormSq : (Fin n → ℝ) → ℝ) = fun u ↦ (n : ℝ)⁻¹ * ∑ i, u i ^ 2 from
      funext empiricalNormSq_def]; fun_prop
  refine Metric.isCompact_of_isClosed_isBounded
    ((Submodule.isClosed_of_finiteDimensional _).inter (isClosed_singleton.preimage hcont)) ?_
  rw [Metric.isBounded_iff_subset_ball (0 : Fin n → ℝ)]
  refine ⟨√(n : ℝ) + 1, fun u ⟨_, hu⟩ ↦ ?_⟩
  change empiricalNormSq u = 1 at hu
  rw [Metric.mem_ball, dist_zero_right]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_)
    (lt_add_one _)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [empiricalNormSq_def] at hu
  · rw [empiricalNormSq_def] at hu
    have hsum : ∑ j : Fin n, u j ^ 2 = (n : ℝ) := by
      rw [← one_mul (∑ j : Fin n, u j ^ 2), ← mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),
        mul_assoc, hu, mul_one]
    exact hsum ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)

private lemma exists_sampleHgrKb_attained_private {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) :
    ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
      sampleHgrKb a b h k = ProbabilityTheory.empiricalCorrelation
        (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β) := by
  set H := sampleHgrKb a b h k
  have hzero_corr : ProbabilityTheory.empiricalCorrelation
      (polyFeatureMatrix a h *ᵥ 0) (polyFeatureMatrix b k *ᵥ 0) = 0 := by
    rw [mulVec_zero, mulVec_zero, ProbabilityTheory.empiricalCorrelation_def,
      show (0 : Fin n → ℝ) = fun _ ↦ 0 from rfl, ProbabilityTheory.sampleStdDev_const, mul_zero,
      div_zero]
  rcases eq_or_lt_of_le (sampleHgrKb_nonneg a b h k) with hH0 | hH_pos
  · exact ⟨0, 0, hH0.symm.trans hzero_corr.symm⟩
  · set Ta := Matrix.mulVecLin (centeredPolyFeatureMatrix a h)
    set Tb := Matrix.mulVecLin (centeredPolyFeatureMatrix b k)
    have hnorm_unit : ∀ {x : Fin n → ℝ} {d : ℕ} (w : Fin d → ℝ),
        0 < ProbabilityTheory.sampleVariance (polyFeatureMatrix x d *ᵥ w) →
        standardizeByStd (centeredPolyFeatureMatrix x d *ᵥ w) ∈
          (LinearMap.range (Matrix.mulVecLin (centeredPolyFeatureMatrix x d)) :
            Set (Fin n → ℝ)) ∩ { z | empiricalNormSq z = 1 } := by
      intro x d w hw
      refine ⟨⟨(ProbabilityTheory.sampleStdDev (centeredPolyFeatureMatrix x d *ᵥ w))⁻¹ • w, ?_⟩,
        empiricalNormSq_standardizeByStd (sampleVariance_centeredPoly_mulVec x d w ▸ hw)⟩
      ext i; rw [Matrix.mulVecLin_apply, mulVec_smul, standardizeByStd_apply,
        ProbabilityTheory.centerVec_apply, sampleMean_centeredPoly_mulVec x d w, sub_zero,
        div_eq_inv_mul, Pi.smul_apply, smul_eq_mul]
    let S := { r : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
      r = ProbabilityTheory.empiricalCorrelation
        (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β) }
    have hseq : ∀ m : ℕ, ∃ u ∈ (LinearMap.range Ta : Set (Fin n → ℝ)) ∩
        { u | empiricalNormSq u = 1 },
        ∃ v ∈ (LinearMap.range Tb : Set (Fin n → ℝ)) ∩ { v | empiricalNormSq v = 1 },
        H * (1 - 1 / ((m : ℝ) + 2)) ≤ ProbabilityTheory.empiricalCorrelation u v := by
      intro m
      have hfactor_pos : 0 < 1 - 1 / ((m : ℝ) + 2) := by
        rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hlt : H * (1 - 1 / ((m : ℝ) + 2)) < sSup S := by
        rw [← sampleHgrKb_def]
        exact mul_lt_of_lt_one_right hH_pos
          (by linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 2)])
      obtain ⟨_, ⟨α, β, rfl⟩, hr_gt⟩ :=
        exists_lt_of_lt_csSup (s := S) ⟨0, 0, 0, hzero_corr.symm⟩ hlt
      obtain ⟨hVa, hVb⟩ :=
        sampleVariance_pos_of_empiricalCorrelation_pos (lt_trans (mul_pos hH_pos hfactor_pos) hr_gt)
      refine ⟨standardizeByStd (centeredPolyFeatureMatrix a h *ᵥ α), hnorm_unit α hVa,
        standardizeByStd (centeredPolyFeatureMatrix b k *ᵥ β), hnorm_unit β hVb, ?_⟩
      rw [empiricalCorrelation_standardizeByStd (sampleVariance_centeredPoly_mulVec a h α ▸ hVa)
        (sampleVariance_centeredPoly_mulVec b k β ▸ hVb), empiricalCorrelation_centeredPoly_eq]
      exact hr_gt.le
    choose u hu v hv huv using hseq
    obtain ⟨⟨u_star, v_star⟩, ⟨⟨⟨α_star, hα_star⟩, hu_norm⟩, ⟨β_star, hβ_star⟩, hv_norm⟩,
      φ, hφ_mono, hφ_lim⟩ :=
        ((isCompact_range_inter_unitSphere (centeredPolyFeatureMatrix a h)).prod
          (isCompact_range_inter_unitSphere (centeredPolyFeatureMatrix b k))).tendsto_subseq
          (fun m ↦ Set.mk_mem_prod (hu m) (hv m))
    dsimp only at hu_norm hv_norm hα_star hβ_star
    have hunit_corr : ∀ {x y : Fin n → ℝ},
        x ∈ (LinearMap.range Ta : Set (Fin n → ℝ)) ∩ { x | empiricalNormSq x = 1 } →
        y ∈ (LinearMap.range Tb : Set (Fin n → ℝ)) ∩ { y | empiricalNormSq y = 1 } →
        ProbabilityTheory.empiricalCorrelation x y = (n : ℝ)⁻¹ * ∑ i, x i * y i := by
      rintro x y ⟨⟨α', rfl⟩, hx_norm⟩ ⟨⟨β', rfl⟩, hy_norm⟩
      have hx_m : ProbabilityTheory.sampleMean (Ta α') = 0 := sampleMean_centeredPoly_mulVec a h α'
      have hy_m : ProbabilityTheory.sampleMean (Tb β') = 0 := sampleMean_centeredPoly_mulVec b k β'
      rw [ProbabilityTheory.empiricalCorrelation_def, ProbabilityTheory.sampleStdDev_def,
        ProbabilityTheory.sampleStdDev_def,
        (empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero hx_m).symm.trans hx_norm,
        (empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero hy_m).symm.trans hy_norm,
        Real.sqrt_one, mul_one, div_one, ProbabilityTheory.sampleCovariance_eq_sum_centerVec,
        Fintype.card_fin, div_eq_inv_mul]
      simp only [ProbabilityTheory.centerVec_apply, hx_m, hy_m, sub_zero]
    have hlim_corr : Tendsto (fun m ↦ ProbabilityTheory.empiricalCorrelation (u (φ m)) (v (φ m)))
        atTop (𝓝 (ProbabilityTheory.empiricalCorrelation u_star v_star)) := by
      rw [show (fun m ↦ ProbabilityTheory.empiricalCorrelation (u (φ m)) (v (φ m))) =
          fun m ↦ (n : ℝ)⁻¹ * ∑ i, u (φ m) i * v (φ m) i from
            funext fun m ↦ hunit_corr (hu (φ m)) (hv (φ m)),
        hunit_corr ⟨⟨α_star, hα_star⟩, hu_norm⟩ ⟨⟨β_star, hβ_star⟩, hv_norm⟩]
      exact (by fun_prop : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (n : ℝ)⁻¹ * ∑ i, p.1 i * p.2 i).continuousAt.tendsto.comp hφ_lim
    have hlim_H : Tendsto (fun m : ℕ ↦ H * (1 - 1 / ((φ m : ℝ) + 2))) atTop (𝓝 H) := by
      have hmul := (tendsto_const_nhds (x := H)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add
            (tendsto_const_nhds (x := (2 : ℝ))))))
      rwa [sub_zero, mul_one] at hmul
    refine ⟨α_star, β_star, le_antisymm ?_ (empiricalCorrelation_poly_le_sampleHgrKb a b _ _)⟩
    exact (le_of_tendsto_of_tendsto hlim_H hlim_corr
      (Eventually.of_forall fun m ↦ huv (φ m))).trans_eq
      (by rw [← hα_star, ← hβ_star]; exact empiricalCorrelation_centeredPoly_eq a b h k _ _)

/-- **Existence of Fréchet subgradients for `sampleHgrKb`**: at every pair of sample vectors
`(a₀, b₀)`, there exists a continuous linear functional `g : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ`
satisfying the Fréchet subgradient inequality for `sampleHgrKb · · h k`. -/
theorem exists_sampleHgrKb_subgradient {n : ℕ} (a₀ b₀ : Fin n → ℝ) (h k : ℕ) :
    ∃ g : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ,
      ∀ ε > 0, ∃ δ > 0, ∀ a b : Fin n → ℝ,
        ‖(a, b) - (a₀, b₀)‖ < δ →
        sampleHgrKb a₀ b₀ h k + g (a - a₀, b - b₀) - ε * ‖(a, b) - (a₀, b₀)‖ ≤
          sampleHgrKb a b h k := by
  rcases eq_or_lt_of_le (sampleHgrKb_nonneg a₀ b₀ h k) with h0 | hpos
  · exact ⟨0, fun ε hε ↦ ⟨1, zero_lt_one, fun a b _ ↦ by
      rw [← h0, zero_apply, zero_add, zero_sub]
      linarith [mul_nonneg hε.le (norm_nonneg ((a, b) - (a₀, b₀))), sampleHgrKb_nonneg a b h k]⟩⟩
  · obtain ⟨α, β, hatt⟩ := exists_sampleHgrKb_attained_private a₀ b₀ h k
    obtain ⟨ha, hb⟩ := sampleVariance_pos_of_empiricalCorrelation_pos (hatt ▸ hpos)
    exact ⟨_, sampleHgrKb_subgradient_of_attained hatt
      (differentiableAt_empiricalCorrelation_poly ha hb).hasFDerivAt⟩

end DifferentiabilityAndSubgradients

/-! ### 3. Errata Counterexamples -/

section ErrataCounterexamples

private lemma sampleVariance_rademacher2 :
    ProbabilityTheory.sampleVariance (![-1, 1] : Fin 2 → ℝ) = 1 := by
  rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def,
    ProbabilityTheory.sampleMean_apply, Fin.sum_univ_two]; norm_num

private lemma lagrangianPenalty_rademacher2_one :
    lagrangianPenalty (![-1, 1] : Fin 2 → ℝ) 1 (![1] : Fin 1 → ℝ) = 0 := by
  have hcol : centeredPolyFeatureMatrix (![-1, 1] : Fin 2 → ℝ) 1 *ᵥ (![1] : Fin 1 → ℝ) =
      ![-1, 1] := by ext i; fin_cases i <;> simp [mulVec, dotProduct,
    centeredPolyFeatureMatrix_apply, ProbabilityTheory.centerVec_apply,
    ProbabilityTheory.sampleMean_apply, Fin.sum_univ_two]
  rw [lagrangianPenalty_def, hcol, sampleVariance_rademacher2]; norm_num

private lemma lagrangianPenalty_rademacher2_neg_one :
    lagrangianPenalty (![-1, 1] : Fin 2 → ℝ) 1 (![-1] : Fin 1 → ℝ) = 0 := by
  rw [lagrangianPenalty_def, show (![-1] : Fin 1 → ℝ) = -(![1] : Fin 1 → ℝ) by
      ext i; fin_cases i; norm_num, mulVec_neg, ProbabilityTheory.sampleVariance_neg,
    ← lagrangianPenalty_def, lagrangianPenalty_rademacher2_one]

/-- **Erratum counterexample (`α`-independence of `lagrangianPenalty`)**: for any `b : Fin 2 → ℝ`
and degree `k`, `lagrangianPenalty b k 0 = 1` identically regardless of `α`. -/
theorem errata_lagrangianPenalty_zero_const (b : Fin 2 → ℝ) (k : ℕ) :
    lagrangianPenalty b k 0 = 1 := by
  rw [lagrangianPenalty_def, mulVec_zero, show (0 : Fin 2 → ℝ) = fun _ ↦ 0 from rfl,
    ProbabilityTheory.sampleVariance_const]; norm_num

/-- **Erratum counterexample (non-convexity of `lagrangianPenalty`)**: on `b = ![-1, 1]` with
`k = 1`, `lagrangianPenalty b 1` vanishes at `β = ![-1]` and `β = ![1]` yet evaluates to `1` at
their midpoint `0`, refuting the convexity claim in Appendix C of `arXiv:2509.09380v1`. -/
theorem errata_lagrangianPenalty_not_convex :
    ¬ ConvexOn ℝ Set.univ (lagrangianPenalty (![-1, 1] : Fin 2 → ℝ) 1) := by
  intro hconv
  have hmid : (1 / 2 : ℝ) • (![-1] : Fin 1 → ℝ) + (1 / 2 : ℝ) • (![1] : Fin 1 → ℝ) = 0 := by
    ext i; fin_cases i; norm_num
  have hineq := hconv.2 (Set.mem_univ (![-1] : Fin 1 → ℝ)) (Set.mem_univ (![1] : Fin 1 → ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, errata_lagrangianPenalty_zero_const, lagrangianPenalty_rademacher2_neg_one,
    lagrangianPenalty_rademacher2_one] at hineq; norm_num at hineq

/-- **Erratum counterexample (non-convexity of the penalized Lagrangian subproblem)**: on
`a = b = ![-1, 1]` with `h = k = 1` and `μ = 2`, the penalized Lagrangian
`p ↦ lagrangianObj a b 1 1 p.1 p.2 + 2 * lagrangianPenalty b 1 p.2` evaluates to `0` at
`(![-1], ![-1])` and `(![1], ![1])`, yet equals `2` at their midpoint `(0, 0)`. -/
theorem errata_lagrangian_subproblem_not_convex :
    ¬ ConvexOn ℝ Set.univ
      (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        lagrangianObj (![-1, 1] : Fin 2 → ℝ) ![-1, 1] 1 1 p.1 p.2 +
          2 * lagrangianPenalty (![-1, 1] : Fin 2 → ℝ) 1 p.2) := by
  intro hconv
  let p₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (![-1], ![-1])
  let p₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (![1], ![1])
  have hmid : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = 0 := by ext <;> simp [p₁, p₂]
  have hineq := hconv.2 (Set.mem_univ p₁) (Set.mem_univ p₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only [p₁, p₂] at hineq
  rw [hmid, Prod.fst_zero, Prod.snd_zero, lagrangianObj_def, lagrangianObj_def, lagrangianObj_def,
    mulVec_zero, sub_self, sub_self, sub_self, empiricalNormSq_zero,
    errata_lagrangianPenalty_zero_const, lagrangianPenalty_rademacher2_neg_one,
    lagrangianPenalty_rademacher2_one] at hineq; norm_num at hineq

/-- **Erratum counterexample (non-coercivity of `lagrangianObj` under positive sample variance)**:
on `a = b = ![-1, 1]` with `h = k = 2`, `sampleVariance a = 1 > 0`, yet the quadratic feature
column vanishes after centering, so `lagrangianObj a b 2 2 (t • ![0, 1]) 0 = 0` for all `t : ℝ`. -/
theorem errata_lagrangianObj_not_coercive_kernel (t : ℝ) :
    ProbabilityTheory.sampleVariance (![-1, 1] : Fin 2 → ℝ) = 1 ∧
    lagrangianObj (![-1, 1] : Fin 2 → ℝ) ![-1, 1] 2 2 (t • (![0, 1] : Fin 2 → ℝ)) 0 = 0 := by
  refine ⟨sampleVariance_rademacher2, ?_⟩
  rw [lagrangianObj_def, mulVec_smul,
    show centeredPolyFeatureMatrix (![-1, 1] : Fin 2 → ℝ) 2 *ᵥ (![0, 1] : Fin 2 → ℝ) = 0 by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, centeredPolyFeatureMatrix_apply,
        ProbabilityTheory.centerVec_apply, ProbabilityTheory.sampleMean_apply, Fin.sum_univ_two],
    smul_zero, mulVec_zero, sub_self, empiricalNormSq_zero]

end ErrataCounterexamples

end Papers.arxiv_2509_09380
