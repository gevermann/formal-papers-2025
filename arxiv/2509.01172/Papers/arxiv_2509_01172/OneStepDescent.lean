module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, and
   Hoi-To Wai, "Asynchronous and Stochastic Distributed Resource Allocation",
   arXiv:2509.01172 (v1), https://arxiv.org/abs/2509.01172. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_01172.DescentTerms

import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Step Stochastic Primal-Dual Descent (Lemma 2 and Error Recursion)

This module proves Lemma 2 (`\label{lem:one_step_des}`), the combined one-step error inequality
`(eq:w_des)`, and a bounded-remainder step inequality for non-divisible window prefixes in
`arXiv:2509.01172v1`, Section 3 and Appendix B.

## Main declarations

* `primal_one_step_descent`, `dual_one_step_descent`: repaired primal and
  dual one-step descent inequalities from Lemma 2 (`\label{lem:one_step_des}`).
* `wError_one_step_descent`: repaired combined one-step expected error recursion
  `(eq:w_des)`.
* `wError_one_step_remainder_le`: one-step error growth bound for non-divisible tail
  steps before completing a full length-`B` execution window.

## Source correspondence

* `\label{lem:one_step_des}` (`main_cdc.tex` ll. 616–631, 780–874):
  `primal_one_step_descent`, `dual_one_step_descent`.
* `\label{eq:w_des}` (`main_cdc.tex` ll. 641–654): `wError_one_step_descent`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2509_01172

open Optimization

/-! ### Stochastic Unbiasedness Cancellation and A4 Variance Expectations -/

section StochasticExpectations

private lemma integrable_and_integral_stoc_inner_zero {n d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ZSpace : Fin n → Type*}
    [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_ne : Λ.Nonempty)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C)
    {θStar : PrimalVec n d} (hθStar : θStar ∈ productSet C)
    (γ : ℕ → ℝ) (k : ℕ) (i : Fin n) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    Integrable (fun ω ↦ (@ite ℝ (activePrimal ω k i) (Classical.propDecidable _) 1 0) *
        ⟪(θ ω k) i - θStar i, gradℓ i ((θ ω k) i) (Z ω k i) - gradf i ((θ ω k) i)⟫_ℝ) P ∧
    (∫ ω, (@ite ℝ (activePrimal ω k i) (Classical.propDecidable _) 1 0) *
        ⟪(θ ω k) i - θStar i, gradℓ i ((θ ω k) i) (Z ω k i) - gradf i ((θ ω k) i)⟫_ℝ ∂P) = 0 := by
  classical
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let U : Ω → EuclideanSpace ℝ (Fin d) × ℝ := fun ω ↦
    ((θ ω k) i, @ite ℝ (activePrimal ω k i) (Classical.propDecidable _) 1 0)
  have hθk_m : Measurable[ℱ k] (fun ω ↦ (θ ω k) i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp
      (measurable_asynPDPrimal hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k)
  have hact_m : Measurable[ℱ k] (fun ω ↦
      @ite ℝ (activePrimal ω k i) (Classical.propDecidable _) 1 0) :=
    Measurable.ite (m := ℱ k) (h_filt.2.2.1 k i) measurable_const measurable_const
  have hU_fk : Measurable[ℱ k] U := hθk_m.prodMk hact_m
  have hU_m : Measurable U := hU_fk.mono (ℱ.le k) le_rfl
  have hU_law : HasLaw U (P.map U) P := ⟨hU_m.aemeasurable, rfl⟩
  have hZ_law : HasLaw (fun ω ↦ Z ω k i) (𝒟 i) P := h_filt.2.2.2.2.2.2.2.1 k i
  have hIndFun : (fun ω ↦ Z ω k i) ⟂ᵢ[P] U :=
    indep_of_indep_of_le_right (h_filt.2.2.2.2.2.2.2.2.1 k i) hU_fk.comap_le
  have hProdLaw : HasLaw (fun ω ↦ (Z ω k i, U ω)) ((𝒟 i).prod (P.map U)) P :=
    hIndFun.hasLaw_prod hZ_law hU_law
  let gradfExt := (C i).piecewise (gradf i) (fun _ ↦ 0)
  have hgradfExt_m : Measurable gradfExt := measurable_gradfExt hC_cl hA2 i
  let F : ZSpace i × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := fun p ↦
    p.2.2 * ⟪p.2.1 - θStar i, gradℓ i p.2.1 p.1 - gradfExt p.2.1⟫_ℝ
  have hF_m : Measurable F := by
    have hgl : Measurable (fun p : ZSpace i × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        gradℓ i p.2.1 p.1) :=
      (h_filt.2.2.2.2.2.2.2.2.2.1 i).comp (measurable_snd.fst.prodMk measurable_fst)
    have hgf : Measurable (fun p : ZSpace i × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        gradfExt p.2.1) := hgradfExt_m.comp measurable_snd.fst
    have hdiff : Measurable (fun p : ZSpace i × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        p.2.1 - θStar i) := measurable_snd.fst.sub measurable_const
    exact measurable_snd.snd.mul
      (continuous_inner.measurable.comp (hdiff.prodMk (hgl.sub hgf)))
  have hθ_mem : ∀ ω, (θ ω k) i ∈ C i := fun ω ↦
    asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω) k i
  have hU_ae : ∀ᵐ xa ∂(P.map U), xa.1 ∈ C i ∧ (xa.2 = 0 ∨ xa.2 = 1) := by
    have hset : MeasurableSet (C i ×ˢ ({(0 : ℝ), (1 : ℝ)} : Set ℝ)) :=
      (hC_cl i).measurableSet.prod ((MeasurableSet.singleton (1 : ℝ)).insert (0 : ℝ))
    refine (ae_map_iff hU_m.aemeasurable hset).mpr (ae_of_all _ fun ω ↦ ⟨hθ_mem ω, ?_⟩)
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    dsimp only [U]
    split_ifs <;> simp
  let lam₁ := hΛ_ne.some
  let D_Λ : ℝ := D + ‖lam₁‖
  have hΛ_bd : ∀ mu ∈ Λ, ‖mu‖ ≤ D_Λ := fun mu hmu ↦ by
    calc ‖mu‖ = ‖(mu - lam₁) + lam₁‖ := by rw [sub_add_cancel]
      _ ≤ ‖mu - lam₁‖ + ‖lam₁‖ := norm_add_le _ _
      _ ≤ D + ‖lam₁‖ := add_le_add (hA1.2.2.2.1 mu hmu lam₁ hΛ_ne.some_mem) le_rfl
  let M_g : ℝ := M + Real.sqrt m * M * D_Λ / n
  have hF_bd_ae : ∀ᵐ p ∂((𝒟 i).prod (P.map U)), ‖F p‖ ≤ 2 * D * M_g := by
    have hset : MeasurableSet
        {p : ZSpace i × (EuclideanSpace ℝ (Fin d) × ℝ) | ‖F p‖ ≤ 2 * D * M_g} :=
      hF_m.norm measurableSet_Iic
    rw [Measure.ae_prod_iff_ae_ae hset]
    filter_upwards [Measure.support_mem_ae (μ := 𝒟 i)] with z hz
    filter_upwards [hU_ae] with xa hxa
    have hgl_bd : ‖gradℓ i xa.1 z‖ ≤ M_g := norm_gradℓ_le hC_ne hΛ_ne hΛ_bd hA1 hxa.1 hz
    have hgf_bd : ‖gradfExt xa.1‖ ≤ M_g := by
      dsimp only [gradfExt]
      rw [Set.piecewise_eq_of_mem _ _ _ hxa.1]
      exact norm_gradf_le hC_ne hΛ_ne hΛ_bd hA1 h_filt.2.2.2.2.2.2.2.2.2.2 hxa.1
    have hx_bd : ‖xa.1 - θStar i‖ ≤ D := norm_sub_le_diam_coord hA1 hθStar hxa.1
    have ha_bd : |xa.2| ≤ 1 := by
      rcases hxa.2 with h0 | h0 <;> rw [h0] <;> norm_num
    have hinner_bd : |⟪xa.1 - θStar i, gradℓ i xa.1 z - gradfExt xa.1⟫_ℝ| ≤ D * (2 * M_g) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hx_bd ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) hA1.1.le)
    rw [Real.norm_eq_abs]
    dsimp only [F]
    rw [abs_mul]
    exact (mul_le_mul ha_bd hinner_bd (abs_nonneg _) zero_le_one).trans_eq (by ring)
  have hF_int : Integrable F ((𝒟 i).prod (P.map U)) :=
    Integrable.of_bound hF_m.aestronglyMeasurable (2 * D * M_g) hF_bd_ae
  have heq_comp : (fun ω ↦ F (Z ω k i, U ω)) = fun ω ↦
      (@ite ℝ (activePrimal ω k i) (Classical.propDecidable _) 1 0) *
        ⟪(θ ω k) i - θStar i, gradℓ i ((θ ω k) i) (Z ω k i) - gradf i ((θ ω k) i)⟫_ℝ := by
    funext ω
    dsimp only [F, U, gradfExt]
    rw [Set.piecewise_eq_of_mem _ _ _ (hθ_mem ω)]
  refine ⟨?_, ?_⟩
  · rw [← heq_comp]
    exact hProdLaw.integrable_comp hF_int
  · rw [← heq_comp]
    calc ∫ ω, F (Z ω k i, U ω) ∂P
        = ∫ p, F p ∂((𝒟 i).prod (P.map U)) :=
          hProdLaw.integral_comp hF_m.aestronglyMeasurable
      _ = ∫ xa, (∫ z, F (z, xa) ∂(𝒟 i)) ∂(P.map U) := integral_prod_symm F hF_int
      _ = ∫ _xa, (0 : ℝ) ∂(P.map U) := by
          refine integral_congr_ae ?_
          filter_upwards [hU_ae] with xa hxa
          dsimp only [F, gradfExt]
          rw [Set.piecewise_eq_of_mem _ _ _ hxa.1]
          have hunb := h_filt.2.2.2.2.2.2.2.2.2.2 i xa.1 hxa.1
          have hint_sub : Integrable (fun z ↦ gradℓ i xa.1 z - gradf i xa.1) (𝒟 i) :=
            hunb.1.sub (integrable_const _)
          let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (xa.1 - θStar i)
          have hcomm : ∫ z, ⟪xa.1 - θStar i, gradℓ i xa.1 z - gradf i xa.1⟫_ℝ ∂(𝒟 i) =
              ⟪xa.1 - θStar i, ∫ z, (gradℓ i xa.1 z - gradf i xa.1) ∂(𝒟 i)⟫_ℝ := by
            simpa only [L, innerSL_apply_apply] using L.integral_comp_comm hint_sub
          rw [integral_const_mul, hcomm, integral_sub hunb.1 (integrable_const _), hunb.2,
            integral_const, probReal_univ, one_smul, sub_self, inner_zero_right, mul_zero]
      _ = 0 := by simp

private lemma integrable_and_integral_stoc_var_le {n d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ZSpace : Fin n → Type*}
    [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_ne : Λ.Nonempty)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} (hθStar : θStar ∈ productSet C)
    {σ : Fin n → ℝ} (hA4 : IsBoundedStocGradVar 𝒟 gradℓ gradf θStar σ)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C)
    (γ : ℕ → ℝ) (k : ℕ) (i : Fin n) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    Integrable (fun ω ↦ ‖gradℓ i ((θ ω k) i) (Z ω k i) - gradf i ((θ ω k) i)‖ ^ 2) P ∧
    (∫ ω, ‖gradℓ i ((θ ω k) i) (Z ω k i) - gradf i ((θ ω k) i)‖ ^ 2 ∂P) ≤
      maxVarSq σ * (1 + D ^ 2) := by
  classical
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let X : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (θ ω k) i
  have hX_fk : Measurable[ℱ k] X :=
    (PiLp.continuous_apply 2 _ i).measurable.comp
      (measurable_asynPDPrimal hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k)
  have hX_m : Measurable X := hX_fk.mono (ℱ.le k) le_rfl
  have hX_law : HasLaw X (P.map X) P := ⟨hX_m.aemeasurable, rfl⟩
  have hZ_law : HasLaw (fun ω ↦ Z ω k i) (𝒟 i) P := h_filt.2.2.2.2.2.2.2.1 k i
  have hIndFun : (fun ω ↦ Z ω k i) ⟂ᵢ[P] X :=
    indep_of_indep_of_le_right (h_filt.2.2.2.2.2.2.2.2.1 k i) hX_fk.comap_le
  have hProdLaw : HasLaw (fun ω ↦ (Z ω k i, X ω)) ((𝒟 i).prod (P.map X)) P :=
    hIndFun.hasLaw_prod hZ_law hX_law
  let gradfExt := (C i).piecewise (gradf i) (fun _ ↦ 0)
  have hgradfExt_m : Measurable gradfExt := measurable_gradfExt hC_cl hA2 i
  let G : ZSpace i × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ‖gradℓ i p.2 p.1 - gradfExt p.2‖ ^ 2
  have hG_m : Measurable G := by
    have hgl : Measurable (fun p : ZSpace i × EuclideanSpace ℝ (Fin d) ↦ gradℓ i p.2 p.1) :=
      (h_filt.2.2.2.2.2.2.2.2.2.1 i).comp (measurable_snd.prodMk measurable_fst)
    have hgf : Measurable (fun p : ZSpace i × EuclideanSpace ℝ (Fin d) ↦ gradfExt p.2) :=
      hgradfExt_m.comp measurable_snd
    exact (hgl.sub hgf).norm.pow_const 2
  have hθ_mem : ∀ ω, X ω ∈ C i := fun ω ↦
    asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω) k i
  have hX_ae : ∀ᵐ x ∂(P.map X), x ∈ C i :=
    (ae_map_iff hX_m.aemeasurable (hC_cl i).measurableSet).mpr (ae_of_all _ hθ_mem)
  let lam₁ := hΛ_ne.some
  let D_Λ : ℝ := D + ‖lam₁‖
  have hΛ_bd : ∀ mu ∈ Λ, ‖mu‖ ≤ D_Λ := fun mu hmu ↦ by
    calc ‖mu‖ = ‖(mu - lam₁) + lam₁‖ := by rw [sub_add_cancel]
      _ ≤ ‖mu - lam₁‖ + ‖lam₁‖ := norm_add_le _ _
      _ ≤ D + ‖lam₁‖ := add_le_add (hA1.2.2.2.1 mu hmu lam₁ hΛ_ne.some_mem) le_rfl
  let M_g : ℝ := M + Real.sqrt m * M * D_Λ / n
  have hG_bd_ae : ∀ᵐ p ∂((𝒟 i).prod (P.map X)), ‖G p‖ ≤ (2 * M_g) ^ 2 := by
    have hset : MeasurableSet {p : ZSpace i × EuclideanSpace ℝ (Fin d) | ‖G p‖ ≤ (2 * M_g) ^ 2} :=
      hG_m.norm measurableSet_Iic
    rw [Measure.ae_prod_iff_ae_ae hset]
    filter_upwards [Measure.support_mem_ae (μ := 𝒟 i)] with z hz
    filter_upwards [hX_ae] with x hx
    have hgl_bd : ‖gradℓ i x z‖ ≤ M_g := norm_gradℓ_le hC_ne hΛ_ne hΛ_bd hA1 hx hz
    have hgf_bd : ‖gradfExt x‖ ≤ M_g := by
      dsimp only [gradfExt]
      rw [Set.piecewise_eq_of_mem _ _ _ hx]
      exact norm_gradf_le hC_ne hΛ_ne hΛ_bd hA1 h_filt.2.2.2.2.2.2.2.2.2.2 hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
  have hG_int : Integrable G ((𝒟 i).prod (P.map X)) :=
    Integrable.of_bound hG_m.aestronglyMeasurable ((2 * M_g) ^ 2) hG_bd_ae
  have heq_comp : (fun ω ↦ G (Z ω k i, X ω)) =
      fun ω ↦ ‖gradℓ i ((θ ω k) i) (Z ω k i) - gradf i ((θ ω k) i)‖ ^ 2 := by
    funext ω
    dsimp only [G, X, gradfExt]
    rw [Set.piecewise_eq_of_mem _ _ _ (hθ_mem ω)]
  refine ⟨?_, ?_⟩
  · rw [← heq_comp]
    exact hProdLaw.integrable_comp hG_int
  · rw [← heq_comp]
    have hinner_int : Integrable (fun x ↦ ∫ z, G (z, x) ∂(𝒟 i)) (P.map X) :=
      hG_int.integral_prod_right
    have hle_ae : ∀ᵐ x ∂(P.map X), ∫ z, G (z, x) ∂(𝒟 i) ≤ maxVarSq σ * (1 + D ^ 2) := by
      filter_upwards [hX_ae] with x hx
      dsimp only [G, gradfExt]
      simp_rw [Set.piecewise_eq_of_mem _ _ _ hx]
      have hvar := (hA4 i).2 x
      have hx_bd : ‖x - θStar i‖ ≤ D := norm_sub_le_diam_coord hA1 hθStar hx
      have h1 : σ i ^ 2 * (1 + ‖x - θStar i‖ ^ 2) ≤ maxVarSq σ * (1 + D ^ 2) := by
        refine mul_le_mul (sq_le_maxVarSq hn σ i) ?_ (by positivity) (maxVarSq_nonneg σ)
        gcongr
      exact hvar.2.trans h1
    calc ∫ ω, G (Z ω k i, X ω) ∂P
        = ∫ p, G p ∂((𝒟 i).prod (P.map X)) :=
          hProdLaw.integral_comp hG_m.aestronglyMeasurable
      _ = ∫ x, (∫ z, G (z, x) ∂(𝒟 i)) ∂(P.map X) := integral_prod_symm G hG_int
      _ ≤ ∫ _x, maxVarSq σ * (1 + D ^ 2) ∂(P.map X) :=
          integral_mono_ae hinner_int (integrable_const _) hle_ae
      _ = maxVarSq σ * (1 + D ^ 2) := by simp

end StochasticExpectations

/-! ### Repaired Lemma 2, Combined One-Step Descent `(eq:w_des)`, and Remainder Step Bound -/

section Lemma2

private lemma norm_add3_sq_le {E : Type*} [NormedAddCommGroup E] (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have htri : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
    (norm_add_le (u + v) w).trans (add_le_add (norm_add_le u v) le_rfl)
  have hsq : ‖u + v + w‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h3 : (‖u‖ + ‖v‖ + ‖w‖) ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖w‖ - ‖u‖)]
  exact hsq.trans h3

/-- **Lemma 2 (Primal One-Step Descent, repaired `\label{lem:one_step_des}`)**: under A1–A4,
`IsAsynPDFiltration`, `∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ`, `0 ≤ υ`, `Λ ⊆ ℝ₊ᵐ`, and `0 ≤ γ (k + 1)`,
`𝔼[‖θᵢ^{k+1} - θᵢ⋆‖²] ≤ 𝔼[‖θᵢ^k - θᵢ⋆‖²] + C_{1,rep} γ_{k+1}² -
2 γ_{k+1} 𝔼[1(Aᵢ^k) ⟨θᵢ^k - θᵢ⋆, 𝒢_{i,θ}^k(θᵢ^k) - ∇_{θᵢ} L⋆⟩]`. -/
theorem primal_one_step_descent {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D D_Λ M : ℝ} (hυ : 0 ≤ υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j) (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ)
    (hsaddle : IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar)
    {σ : Fin n → ℝ} (hA4 : IsBoundedStocGradVar 𝒟 gradℓ gradf θStar σ)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {γ : ℕ → ℝ} {k : ℕ} (hγ : 0 ≤ γ (k + 1)) (i : Fin n) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    (∫ ω, ‖(θ ω (k + 1)) i - θStar i‖ ^ 2 ∂P) ≤
      (∫ ω, ‖(θ ω k) i - θStar i‖ ^ 2 ∂P) +
        c1Rep m n (maxVarSq σ) (maxSmooth L_f) D M D_Λ * γ (k + 1) ^ 2 -
        2 * γ (k + 1) * ∫ ω, (@ite ℝ (activePrimal ω k i) (Classical.propDecidable _) 1 0) *
          ⟪(θ ω k) i - θStar i,
            delayedPrimalGrad gradf gradg (θ ω) (lam ω) (τP ω) (τS ω) k i -
              gradPrimalL gradf gradg θStar lamStar i⟫_ℝ ∂P := by
  classical
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let a : Ω → ℝ := fun ω ↦ @ite ℝ (activePrimal ω k i) (Classical.propDecidable _) 1 0
  let yDet : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    delayedPrimalGrad gradf gradg (θ ω) (lam ω) (τP ω) (τS ω) k i -
      gradPrimalL gradf gradg θStar lamStar i
  let yStoc : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    gradℓ i ((θ ω k) i) (Z ω k i) - gradf i ((θ ω k) i)
  let cDet : ℝ := maxSmooth L_f ^ 2 * D ^ 2 + 6 * m * M ^ 2 * D_Λ ^ 2 / n ^ 2
  have hpt : ∀ ω, ‖(θ ω (k + 1)) i - θStar i‖ ^ 2 ≤
      ‖(θ ω k) i - θStar i‖ ^ 2 +
        γ (k + 1) ^ 2 * (3 * (‖yStoc ω‖ ^ 2 + cDet)) -
        2 * γ (k + 1) * (a ω * ⟪(θ ω k) i - θStar i, yDet ω⟫_ℝ) -
        2 * γ (k + 1) * (a ω * ⟪(θ ω k) i - θStar i, yStoc ω⟫_ℝ) := fun ω ↦ by
    have ha0 : 0 ≤ a ω := by by_cases h : activePrimal ω k i <;> simp [a, h]
    have ha1 : a ω ≤ 1 := by by_cases h : activePrimal ω k i <;> simp [a, h]
    have ha_sq : a ω ^ 2 ≤ 1 := by nlinarith
    have hstep_a : @ite ℝ (activePrimal ω k i) (Classical.propDecidable _) (γ (k + 1)) 0 =
        a ω * γ (k + 1) := by
      by_cases h : activePrimal ω k i <;> simp [a, h]
    have hstep : (θ ω (k + 1)) i = metricProj (C i) ((θ ω k) i - (a ω * γ (k + 1)) •
        stocDelayedPrimalGrad gradℓ gradg (θ ω) (lam ω) (τP ω) (τS ω) k i (Z ω k i)) := by
      dsimp only [θ, lam]
      rw [asynPDPrimal_succ, hstep_a]
    have hstar := saddlePoint_primal_metricProj_eq hn hυ hC_cl hC_cv hΛ_cv hΛ_nonneg hA2 hA3
      hθStar hlamStar hsaddle (mul_nonneg ha0 hγ) i
    have hnonexp := (lipschitzWith_one_metricProj (C i)).norm_sub_le
      ((θ ω k) i - (a ω * γ (k + 1)) •
        stocDelayedPrimalGrad gradℓ gradg (θ ω) (lam ω) (τP ω) (τS ω) k i (Z ω k i))
      (θStar i - (a ω * γ (k + 1)) • gradPrimalL gradf gradg θStar lamStar i)
    rw [← hstep, ← hstar, NNReal.coe_one, one_mul] at hnonexp
    have hsub_eq : ((θ ω k) i - (a ω * γ (k + 1)) •
          stocDelayedPrimalGrad gradℓ gradg (θ ω) (lam ω) (τP ω) (τS ω) k i (Z ω k i)) -
          (θStar i - (a ω * γ (k + 1)) • gradPrimalL gradf gradg θStar lamStar i) =
        ((θ ω k) i - θStar i) - (a ω * γ (k + 1)) • (yDet ω + yStoc ω) := by
      have hy : yDet ω + yStoc ω =
          stocDelayedPrimalGrad gradℓ gradg (θ ω) (lam ω) (τP ω) (τS ω) k i (Z ω k i) -
            gradPrimalL gradf gradg θStar lamStar i := by
        dsimp only [yDet, yStoc]
        rw [stocDelayedPrimalGrad_def, delayedPrimalGrad_def]
        abel
      rw [hy, smul_sub]
      abel
    rw [hsub_eq] at hnonexp
    have hsq1 : ‖(θ ω (k + 1)) i - θStar i‖ ^ 2 ≤
        ‖((θ ω k) i - θStar i) - (a ω * γ (k + 1)) • (yDet ω + yStoc ω)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
    have hsq_exp : ‖((θ ω k) i - θStar i) - (a ω * γ (k + 1)) • (yDet ω + yStoc ω)‖ ^ 2 =
        ‖(θ ω k) i - θStar i‖ ^ 2 -
          2 * (a ω * γ (k + 1)) * ⟪(θ ω k) i - θStar i, yDet ω + yStoc ω⟫_ℝ +
          (a ω * γ (k + 1)) ^ 2 * ‖yDet ω + yStoc ω‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (mul_nonneg ha0 hγ), mul_pow,
        real_inner_smul_right]
      ring
    rw [hsq_exp, inner_add_right] at hsq1
    have hθ_mem : ∀ t, θ ω t ∈ productSet C := asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω)
    have hlam_mem : ∀ t, lam ω t ∈ Λ := asynPDDual_mem ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv (hlam₀ ω)
    have hgrad_sq : ‖yDet ω + yStoc ω‖ ^ 2 ≤ 3 * (‖yStoc ω‖ ^ 2 + cDet) := by
      have hsplit : yDet ω + yStoc ω = yStoc ω + (gradf i ((θ ω k) i) - gradf i (θStar i)) +
          ((n : ℝ)⁻¹) • (jacMul gradg (serverBufAvg (θ ω) (τP ω) (k - τS ω k))
              (lam ω (k - τS ω k)) -
            jacMul gradg (avgPrimal θStar) lamStar) := by
        dsimp only [yDet, yStoc]
        rw [delayedPrimalGrad_def, gradPrimalL_def, smul_sub]
        abel
      have h1 : ‖gradf i ((θ ω k) i) - gradf i (θStar i)‖ ^ 2 ≤ maxSmooth L_f ^ 2 * D ^ 2 := by
        have hθ_bd : ‖(θ ω k) i - θStar i‖ ≤ D :=
          (PiLp.norm_apply_le (θ ω k - θStar) i).trans (hA1.2.2.1 _ (hθ_mem k) θStar hθStar)
        have hlip : ‖gradf i ((θ ω k) i) - gradf i (θStar i)‖ ≤ maxSmooth L_f * D := by
          refine ((hA2 i).2.2.2.1 _ (hθ_mem k i) _ (hθStar i)).trans ?_
          exact mul_le_mul (le_maxSmooth hn L_f i) hθ_bd (norm_nonneg _)
            (maxSmooth_nonneg hn fun r ↦ (hA2 r).1)
        calc ‖gradf i ((θ ω k) i) - gradf i (θStar i)‖ ^ 2
            ≤ (maxSmooth L_f * D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
          _ = maxSmooth L_f ^ 2 * D ^ 2 := by ring
      have h2 : ‖((n : ℝ)⁻¹) • (jacMul gradg (serverBufAvg (θ ω) (τP ω) (k - τS ω k))
            (lam ω (k - τS ω k)) - jacMul gradg (avgPrimal θStar) lamStar)‖ ^ 2 ≤
          6 * m * M ^ 2 * D_Λ ^ 2 / n ^ 2 := by
        have hbuf := serverBuf_mem_productSet hθ_mem (τP ω) (k - τS ω k)
        have hj1 : ‖jacMul gradg (serverBufAvg (θ ω) (τP ω) (k - τS ω k))
            (lam ω (k - τS ω k))‖ ≤ Real.sqrt m * M * D_Λ := by
          have hlam_bd : ‖lam ω (k - τS ω k)‖ ≤ D_Λ := hΛ_bd _ (hlam_mem (k - τS ω k))
          exact (norm_jacMul_le (hA1.2.2.2.2.1 _ hbuf) _).trans
            (mul_le_mul_of_nonneg_left hlam_bd (mul_nonneg (Real.sqrt_nonneg m) hA1.2.1.le))
        have hj2 : ‖jacMul gradg (avgPrimal θStar) lamStar‖ ≤ Real.sqrt m * M * D_Λ := by
          have hlam_bd : ‖lamStar‖ ≤ D_Λ := hΛ_bd lamStar hlamStar
          exact (norm_jacMul_le (hA1.2.2.2.2.1 θStar hθStar) lamStar).trans
            (mul_le_mul_of_nonneg_left hlam_bd (mul_nonneg (Real.sqrt_nonneg m) hA1.2.1.le))
        have hj_diff : ‖jacMul gradg (serverBufAvg (θ ω) (τP ω) (k - τS ω k))
              (lam ω (k - τS ω k)) - jacMul gradg (avgPrimal θStar) lamStar‖ ^ 2 ≤
            6 * m * M ^ 2 * D_Λ ^ 2 := by
          have htri : ‖jacMul gradg (serverBufAvg (θ ω) (τP ω) (k - τS ω k))
                (lam ω (k - τS ω k)) - jacMul gradg (avgPrimal θStar) lamStar‖ ≤
              ‖jacMul gradg (serverBufAvg (θ ω) (τP ω) (k - τS ω k)) (lam ω (k - τS ω k))‖ +
              ‖jacMul gradg (avgPrimal θStar) lamStar‖ := norm_sub_le _ _
          have hj_sq1 := pow_le_pow_left₀ (norm_nonneg _) hj1 2
          have hj_sq2 := pow_le_pow_left₀ (norm_nonneg _) hj2 2
          have hmD : (Real.sqrt m * M * D_Λ) ^ 2 = m * M ^ 2 * D_Λ ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
          rw [hmD] at hj_sq1 hj_sq2
          have h4 : (‖jacMul gradg (serverBufAvg (θ ω) (τP ω) (k - τS ω k)) (lam ω (k - τS ω k))‖ +
                ‖jacMul gradg (avgPrimal θStar) lamStar‖) ^ 2 ≤
              2 * (‖jacMul gradg (serverBufAvg (θ ω) (τP ω) (k - τS ω k))
                  (lam ω (k - τS ω k))‖ ^ 2 +
                ‖jacMul gradg (avgPrimal θStar) lamStar‖ ^ 2) := by
            nlinarith [sq_nonneg (‖jacMul gradg (serverBufAvg (θ ω) (τP ω) (k - τS ω k))
              (lam ω (k - τS ω k))‖ - ‖jacMul gradg (avgPrimal θStar) lamStar‖)]
          have hmMD_nn : 0 ≤ m * M ^ 2 * D_Λ ^ 2 := by positivity
          calc ‖jacMul gradg (serverBufAvg (θ ω) (τP ω) (k - τS ω k)) (lam ω (k - τS ω k)) -
                  jacMul gradg (avgPrimal θStar) lamStar‖ ^ 2
              ≤ _ := pow_le_pow_left₀ (norm_nonneg _) htri 2
            _ ≤ 2 * (‖jacMul gradg (serverBufAvg (θ ω) (τP ω) (k - τS ω k))
                  (lam ω (k - τS ω k))‖ ^ 2 + ‖jacMul gradg (avgPrimal θStar) lamStar‖ ^ 2) := h4
            _ ≤ 2 * (m * M ^ 2 * D_Λ ^ 2 + m * M ^ 2 * D_Λ ^ 2) := by linarith
            _ ≤ 6 * m * M ^ 2 * D_Λ ^ 2 := by linarith
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_pow, inv_pow,
          ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_right hj_diff (sq_nonneg _)
      rw [hsplit]
      exact (norm_add3_sq_le _ _ _).trans (by dsimp only [cDet]; linarith)
    have hquad : (a ω * γ (k + 1)) ^ 2 * ‖yDet ω + yStoc ω‖ ^ 2 ≤
        γ (k + 1) ^ 2 * (3 * (‖yStoc ω‖ ^ 2 + cDet)) := by
      have hle1 : a ω ^ 2 * γ (k + 1) ^ 2 * ‖yDet ω + yStoc ω‖ ^ 2 ≤
          1 * γ (k + 1) ^ 2 * ‖yDet ω + yStoc ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_sq (sq_nonneg _)) (sq_nonneg _)
      rw [one_mul] at hle1
      calc (a ω * γ (k + 1)) ^ 2 * ‖yDet ω + yStoc ω‖ ^ 2
          = a ω ^ 2 * γ (k + 1) ^ 2 * ‖yDet ω + yStoc ω‖ ^ 2 := by ring
        _ ≤ γ (k + 1) ^ 2 * ‖yDet ω + yStoc ω‖ ^ 2 := hle1
        _ ≤ γ (k + 1) ^ 2 * (3 * (‖yStoc ω‖ ^ 2 + cDet)) :=
            mul_le_mul_of_nonneg_left hgrad_sq (sq_nonneg _)
    linarith
  have hi_lhs : Integrable (fun ω ↦ ‖(θ ω (k + 1)) i - θStar i‖ ^ 2) P :=
    integrable_primalErrSq hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ θStar hθStar γ (k + 1) i
  have hi_sq : Integrable (fun ω ↦ ‖(θ ω k) i - θStar i‖ ^ 2) P :=
    integrable_primalErrSq hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ θStar hθStar γ k i
  have hvar := integrable_and_integral_stoc_var_le hn hC_ne hC_cl hC_cv ⟨lamStar, hlamStar⟩ hA2 hA1
    hA3 hθStar hA4 h_filt hθ₀ γ k i
  have hzero := integrable_and_integral_stoc_inner_zero hn hC_ne hC_cl hC_cv ⟨lamStar, hlamStar⟩
    hA2 hA1 hA3 h_filt hθ₀ hθStar γ k i
  have hdet := integrable_primal_delayed_inner hn hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hA2 hA1
    hA3 h_filt hθ₀ hlam₀ hθStar hlamStar γ k i
  have hi_var : Integrable (fun ω ↦ γ (k + 1) ^ 2 * (3 * (‖yStoc ω‖ ^ 2 + cDet))) P :=
    ((hvar.1.add (integrable_const cDet)).const_mul 3).const_mul (γ (k + 1) ^ 2)
  have hi_det : Integrable (fun ω ↦ 2 * γ (k + 1) * (a ω * ⟪(θ ω k) i - θStar i, yDet ω⟫_ℝ)) P :=
    hdet.const_mul (2 * γ (k + 1))
  have hi_zero : Integrable
      (fun ω ↦ 2 * γ (k + 1) * (a ω * ⟪(θ ω k) i - θStar i, yStoc ω⟫_ℝ)) P :=
    hzero.1.const_mul (2 * γ (k + 1))
  have hint_mono : (∫ ω, ‖(θ ω (k + 1)) i - θStar i‖ ^ 2 ∂P) ≤
      (∫ ω, ‖(θ ω k) i - θStar i‖ ^ 2 ∂P) +
        γ (k + 1) ^ 2 * (3 * ((∫ ω, ‖yStoc ω‖ ^ 2 ∂P) + cDet)) -
        2 * γ (k + 1) * (∫ ω, a ω * ⟪(θ ω k) i - θStar i, yDet ω⟫_ℝ ∂P) := by
    calc ∫ ω, ‖(θ ω (k + 1)) i - θStar i‖ ^ 2 ∂P
        ≤ ∫ ω, ‖(θ ω k) i - θStar i‖ ^ 2 + γ (k + 1) ^ 2 * (3 * (‖yStoc ω‖ ^ 2 + cDet)) -
            2 * γ (k + 1) * (a ω * ⟪(θ ω k) i - θStar i, yDet ω⟫_ℝ) -
            2 * γ (k + 1) * (a ω * ⟪(θ ω k) i - θStar i, yStoc ω⟫_ℝ) ∂P :=
          integral_mono hi_lhs (((hi_sq.add hi_var).sub hi_det).sub hi_zero) hpt
      _ = (∫ ω, ‖(θ ω k) i - θStar i‖ ^ 2 + γ (k + 1) ^ 2 * (3 * (‖yStoc ω‖ ^ 2 + cDet)) -
              2 * γ (k + 1) * (a ω * ⟪(θ ω k) i - θStar i, yDet ω⟫_ℝ) ∂P) -
            (∫ ω, 2 * γ (k + 1) * (a ω * ⟪(θ ω k) i - θStar i, yStoc ω⟫_ℝ) ∂P) :=
          integral_sub ((hi_sq.add hi_var).sub hi_det) hi_zero
      _ = (∫ ω, ‖(θ ω k) i - θStar i‖ ^ 2 + γ (k + 1) ^ 2 * (3 * (‖yStoc ω‖ ^ 2 + cDet)) ∂P) -
            (∫ ω, 2 * γ (k + 1) * (a ω * ⟪(θ ω k) i - θStar i, yDet ω⟫_ℝ) ∂P) -
            (∫ ω, 2 * γ (k + 1) * (a ω * ⟪(θ ω k) i - θStar i, yStoc ω⟫_ℝ) ∂P) := by
          congr 1
          exact integral_sub (hi_sq.add hi_var) hi_det
      _ = ((∫ ω, ‖(θ ω k) i - θStar i‖ ^ 2 ∂P) +
              (∫ ω, γ (k + 1) ^ 2 * (3 * (‖yStoc ω‖ ^ 2 + cDet)) ∂P)) -
            2 * γ (k + 1) * (∫ ω, a ω * ⟪(θ ω k) i - θStar i, yDet ω⟫_ℝ ∂P) -
            2 * γ (k + 1) * (∫ ω, a ω * ⟪(θ ω k) i - θStar i, yStoc ω⟫_ℝ ∂P) := by
          simp_rw [integral_add hi_sq hi_var, integral_const_mul]
      _ = (∫ ω, ‖(θ ω k) i - θStar i‖ ^ 2 ∂P) +
            γ (k + 1) ^ 2 * (3 * ((∫ ω, ‖yStoc ω‖ ^ 2 ∂P) + cDet)) -
            2 * γ (k + 1) * (∫ ω, a ω * ⟪(θ ω k) i - θStar i, yDet ω⟫_ℝ ∂P) := by
          rw [integral_const_mul (γ (k + 1) ^ 2), integral_const_mul 3,
            integral_add hvar.1 (integrable_const cDet), integral_const, probReal_univ, one_smul,
            hzero.2, mul_zero, sub_zero]
  have hc1_bd : γ (k + 1) ^ 2 * (3 * ((∫ ω, ‖yStoc ω‖ ^ 2 ∂P) + cDet)) ≤
      c1Rep m n (maxVarSq σ) (maxSmooth L_f) D M D_Λ * γ (k + 1) ^ 2 := by
    have h1 : (∫ ω, ‖yStoc ω‖ ^ 2 ∂P) + cDet ≤ maxVarSq σ * (1 + D ^ 2) + cDet := by
      linarith [hvar.2]
    have h2 : 3 * ((∫ ω, ‖yStoc ω‖ ^ 2 ∂P) + cDet) ≤
        c1Rep m n (maxVarSq σ) (maxSmooth L_f) D M D_Λ := by
      rw [c1Rep_def]
      dsimp only [cDet]
      linarith
    exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (mul_comm _ _)
  linarith

/-- **Lemma 2 (Dual One-Step Descent, repaired `\label{lem:one_step_des}`)**: under A1–A3,
`IsAsynPDFiltration`, `0 ≤ υ`, `Λ ⊆ ℝ₊ᵐ`, and `0 ≤ γ (k + 1)`,
`𝔼[‖λ^{k+1} - λ⋆‖²] ≤ 𝔼[‖λ^k - λ⋆‖²] + C_{2,rep} γ_{k+1}² +
2 γ_{k+1} 𝔼[1(E_k) ⟨λ^k - λ⋆, G_λ^k(λ^k) - ∇_λ L⋆⟩]`. -/
theorem dual_one_step_descent {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D M : ℝ} (hυ : 0 ≤ υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_ne : Λ.Nonempty) (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ)
    (hsaddle : IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {γ : ℕ → ℝ} {k : ℕ} (hγ : 0 ≤ γ (k + 1)) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    (∫ ω, ‖lam ω (k + 1) - lamStar‖ ^ 2 ∂P) ≤
      (∫ ω, ‖lam ω k - lamStar‖ ^ 2 ∂P) + c2Rep m M D υ * γ (k + 1) ^ 2 +
        2 * γ (k + 1) * ∫ ω, (@ite ℝ (activeDual ω k) (Classical.propDecidable _) 1 0) *
          ⟪lam ω k - lamStar,
            delayedDualGrad υ g (θ ω) (lam ω) (τP ω) k -
              gradDualL υ g θStar lamStar⟫_ℝ ∂P := by
  classical
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let b : Ω → ℝ := fun ω ↦ @ite ℝ (activeDual ω k) (Classical.propDecidable _) 1 0
  let yDual : Ω → DualVec m := fun ω ↦
    delayedDualGrad υ g (θ ω) (lam ω) (τP ω) k - gradDualL υ g θStar lamStar
  have hS_conv : Convex ℝ (avgPrimal '' productSet C) := by
    let avgLM : PrimalVec n d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := avgPrimal, map_add' := avgPrimal_add, map_smul' := fun c x ↦ avgPrimal_smul c x }
    exact (convex_productSet hC_cv).linear_image avgLM
  have hS_grad : ∀ j, ∀ x ∈ avgPrimal '' productSet C, HasGradientAt (g j) (gradg j x) x := by
    rintro j _ ⟨θx, hθx, rfl⟩
    exact (hA3 j).2.2.1 _ (avgPrimal_mem_convexHull hn hθx)
  have hS_bd : ∀ x ∈ avgPrimal '' productSet C, ∀ j, ‖gradg j x‖ ≤ M := by
    rintro _ ⟨θx, hθx, rfl⟩ j
    exact hA1.2.2.2.2.1 θx hθx j
  have hpt : ∀ ω, ‖lam ω (k + 1) - lamStar‖ ^ 2 ≤
      ‖lam ω k - lamStar‖ ^ 2 + γ (k + 1) ^ 2 * c2Rep m M D υ +
        2 * γ (k + 1) * (b ω * ⟪lam ω k - lamStar, yDual ω⟫_ℝ) := fun ω ↦ by
    have hb0 : 0 ≤ b ω := by by_cases h : activeDual ω k <;> simp [b, h]
    have hb1 : b ω ≤ 1 := by by_cases h : activeDual ω k <;> simp [b, h]
    have hb_sq : b ω ^ 2 ≤ 1 := by nlinarith
    have hstep_b : @ite ℝ (activeDual ω k) (Classical.propDecidable _) (γ (k + 1)) 0 =
        b ω * γ (k + 1) := by
      by_cases h : activeDual ω k <;> simp [b, h]
    have hstep : lam ω (k + 1) = metricProj Λ (lam ω k + (b ω * γ (k + 1)) •
        delayedDualGrad υ g (θ ω) (lam ω) (τP ω) k) := by
      dsimp only [θ, lam]
      rw [asynPDDual_succ, hstep_b]
    have hstar := saddlePoint_dual_metricProj_eq hn hυ hC_cv hΛ_cl hΛ_cv hΛ_nonneg hA2 hA3
      hθStar hlamStar hsaddle (mul_nonneg hb0 hγ)
    have hnonexp := (lipschitzWith_one_metricProj Λ).norm_sub_le
      (lam ω k + (b ω * γ (k + 1)) • delayedDualGrad υ g (θ ω) (lam ω) (τP ω) k)
      (lamStar + (b ω * γ (k + 1)) • gradDualL υ g θStar lamStar)
    rw [← hstep, ← hstar, NNReal.coe_one, one_mul] at hnonexp
    have hsub_eq : (lam ω k + (b ω * γ (k + 1)) • delayedDualGrad υ g (θ ω) (lam ω) (τP ω) k) -
          (lamStar + (b ω * γ (k + 1)) • gradDualL υ g θStar lamStar) =
        (lam ω k - lamStar) + (b ω * γ (k + 1)) • yDual ω := by
      dsimp only [yDual]; rw [smul_sub]; abel
    rw [hsub_eq] at hnonexp
    have hsq1 : ‖lam ω (k + 1) - lamStar‖ ^ 2 ≤
        ‖(lam ω k - lamStar) + (b ω * γ (k + 1)) • yDual ω‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
    have hsq_exp : ‖(lam ω k - lamStar) + (b ω * γ (k + 1)) • yDual ω‖ ^ 2 =
        ‖lam ω k - lamStar‖ ^ 2 + 2 * (b ω * γ (k + 1)) * ⟪lam ω k - lamStar, yDual ω⟫_ℝ +
          (b ω * γ (k + 1)) ^ 2 * ‖yDual ω‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (mul_nonneg hb0 hγ), mul_pow,
        real_inner_smul_right]
      ring
    rw [hsq_exp] at hsq1
    have hθ_mem : ∀ t, θ ω t ∈ productSet C := asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω)
    have hlam_mem : ∀ t, lam ω t ∈ Λ := asynPDDual_mem hΛ_ne hΛ_cl hΛ_cv (hlam₀ ω)
    have hy_bd : ‖yDual ω‖ ^ 2 ≤ c2Rep m M D υ := by
      have hsplit : yDual ω =
          (gVec g (serverBufAvg (θ ω) (τP ω) k) - gVec g (avgPrimal θStar)) -
            υ • (lam ω k - lamStar) := by
        dsimp only [yDual]
        rw [delayedDualGrad_def, gradDualL_def, smul_sub]
        abel
      have hg_bd : ‖gVec g (serverBufAvg (θ ω) (τP ω) k) - gVec g (avgPrimal θStar)‖ ≤
          Real.sqrt m * M * D := by
        have hbuf := serverBuf_mem_productSet hθ_mem (τP ω) k
        have h1 := norm_gVec_sub_le hS_conv hA1.2.1.le hS_grad hS_bd
          ⟨serverBuf (θ ω) (τP ω) k, hbuf, rfl⟩ ⟨θStar, hθStar, rfl⟩
        have h2 := (norm_avgPrimal_sub_le_norm hn (serverBuf (θ ω) (τP ω) k) θStar).trans
          (hA1.2.2.1 _ hbuf θStar hθStar)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.sqrt_nonneg m) hA1.2.1.le))
      have hl_bd : ‖υ • (lam ω k - lamStar)‖ ≤ υ * D := by
        rw [norm_smul, Real.norm_of_nonneg hυ]
        exact mul_le_mul_of_nonneg_left (hA1.2.2.2.1 _ (hlam_mem k) lamStar hlamStar) hυ
      have htri : ‖yDual ω‖ ≤
          ‖gVec g (serverBufAvg (θ ω) (τP ω) k) - gVec g (avgPrimal θStar)‖ +
            ‖υ • (lam ω k - lamStar)‖ := by
        rw [hsplit]; exact norm_sub_le _ _
      have h2sq : ‖yDual ω‖ ^ 2 ≤
          2 * (‖gVec g (serverBufAvg (θ ω) (τP ω) k) - gVec g (avgPrimal θStar)‖ ^ 2 +
            ‖υ • (lam ω k - lamStar)‖ ^ 2) := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hcs : (‖gVec g (serverBufAvg (θ ω) (τP ω) k) - gVec g (avgPrimal θStar)‖ +
              ‖υ • (lam ω k - lamStar)‖) ^ 2 ≤
            2 * (‖gVec g (serverBufAvg (θ ω) (τP ω) k) - gVec g (avgPrimal θStar)‖ ^ 2 +
              ‖υ • (lam ω k - lamStar)‖ ^ 2) := by
          nlinarith [sq_nonneg (‖gVec g (serverBufAvg (θ ω) (τP ω) k) - gVec g (avgPrimal θStar)‖ -
            ‖υ • (lam ω k - lamStar)‖)]
        exact hsq.trans hcs
      have hg_sq := pow_le_pow_left₀ (norm_nonneg _) hg_bd 2
      have hl_sq := pow_le_pow_left₀ (norm_nonneg _) hl_bd 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at hg_sq
      rw [mul_pow] at hl_sq
      rw [c2Rep_def]
      nlinarith [sq_nonneg (υ * D)]
    have hquad : (b ω * γ (k + 1)) ^ 2 * ‖yDual ω‖ ^ 2 ≤ γ (k + 1) ^ 2 * c2Rep m M D υ := by
      have hle1 : b ω ^ 2 * γ (k + 1) ^ 2 * ‖yDual ω‖ ^ 2 ≤ 1 * γ (k + 1) ^ 2 * ‖yDual ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb_sq (sq_nonneg _)) (sq_nonneg _)
      rw [one_mul] at hle1
      calc (b ω * γ (k + 1)) ^ 2 * ‖yDual ω‖ ^ 2
          = b ω ^ 2 * γ (k + 1) ^ 2 * ‖yDual ω‖ ^ 2 := by ring
        _ ≤ γ (k + 1) ^ 2 * ‖yDual ω‖ ^ 2 := hle1
        _ ≤ γ (k + 1) ^ 2 * c2Rep m M D υ := mul_le_mul_of_nonneg_left hy_bd (sq_nonneg _)
    linarith
  have hi_lhs : Integrable (fun ω ↦ ‖lam ω (k + 1) - lamStar‖ ^ 2) P :=
    integrable_dualErrSq hn hC_ne hC_cl hC_cv hΛ_ne hΛ_cl hΛ_cv hA1 hA3 h_filt hθ₀ hlam₀
      lamStar hlamStar γ (k + 1)
  have hi_sq : Integrable (fun ω ↦ ‖lam ω k - lamStar‖ ^ 2) P :=
    integrable_dualErrSq hn hC_ne hC_cl hC_cv hΛ_ne hΛ_cl hΛ_cv hA1 hA3 h_filt hθ₀ hlam₀
      lamStar hlamStar γ k
  have hi_in := integrable_dual_delayed_inner hn hC_ne hC_cl hC_cv hΛ_ne hΛ_cl hΛ_cv hA1 hA3
    h_filt hθ₀ hlam₀ hθStar hlamStar γ k
  have hi_c : Integrable (fun _ω : Ω ↦ γ (k + 1) ^ 2 * c2Rep m M D υ) P := integrable_const _
  have hi_2 : Integrable (fun ω ↦ 2 * γ (k + 1) * (b ω * ⟪lam ω k - lamStar, yDual ω⟫_ℝ)) P :=
    hi_in.const_mul (2 * γ (k + 1))
  calc ∫ ω, ‖lam ω (k + 1) - lamStar‖ ^ 2 ∂P
      ≤ ∫ ω, ‖lam ω k - lamStar‖ ^ 2 + γ (k + 1) ^ 2 * c2Rep m M D υ +
          2 * γ (k + 1) * (b ω * ⟪lam ω k - lamStar, yDual ω⟫_ℝ) ∂P :=
        integral_mono hi_lhs ((hi_sq.add hi_c).add hi_2) hpt
    _ = (∫ ω, ‖lam ω k - lamStar‖ ^ 2 + γ (k + 1) ^ 2 * c2Rep m M D υ ∂P) +
          (∫ ω, 2 * γ (k + 1) * (b ω * ⟪lam ω k - lamStar, yDual ω⟫_ℝ) ∂P) :=
        integral_add (hi_sq.add hi_c) hi_2
    _ = (∫ ω, ‖lam ω k - lamStar‖ ^ 2 ∂P) + c2Rep m M D υ * γ (k + 1) ^ 2 +
          2 * γ (k + 1) * (∫ ω, b ω * ⟪lam ω k - lamStar, yDual ω⟫_ℝ ∂P) := by
        rw [integral_add hi_sq hi_c, integral_const, probReal_univ, one_smul, integral_const_mul]
        ring

/-- **Repaired Combined One-Step Descent (`eq:w_des`)**: under A1–A4, `IsAsynPDFiltration`,
`∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ`, `0 ≤ υ`, `Λ ⊆ ℝ₊ᵐ`, and `0 ≤ γ (k + 1)`,
`𝔼[Δ^{k+1}] ≤ 𝔼[Δ^k] - 2 γ_{k+1} 𝔼[A₁^k + A₂^k] + (n C_{1,rep} + C_{2,rep}) γ_{k+1}²`. -/
theorem wError_one_step_descent {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D D_Λ M : ℝ} (hυ : 0 ≤ υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j) (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ)
    (hsaddle : IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar)
    {σ : Fin n → ℝ} (hA4 : IsBoundedStocGradVar 𝒟 gradℓ gradf θStar σ)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {γ : ℕ → ℝ} {k : ℕ} (hγ : 0 ≤ γ (k + 1)) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    (∫ ω, wError (θ ω (k + 1)) (lam ω (k + 1)) θStar lamStar ∂P) ≤
      (∫ ω, wError (θ ω k) (lam ω k) θStar lamStar ∂P) -
        2 * γ (k + 1) * ∫ ω, a1Term υ gradf gradg g θStar lamStar (activePrimal ω k)
            (activeDual ω k) (θ ω k) (lam ω k) +
          a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
            (τP ω) (τS ω) (θ ω) (lam ω) k ∂P +
        (n * c1Rep m n (maxVarSq σ) (maxSmooth L_f) D M D_Λ + c2Rep m M D υ) * γ (k + 1) ^ 2 := by
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  have hpr := fun i : Fin n ↦ primal_one_step_descent hn hυ hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_nonneg
    hΛ_bd hA2 hA1 hA3 hθStar hlamStar hsaddle hA4 h_filt hθ₀ hlam₀ hγ i
  have hdu := dual_one_step_descent hn hυ hC_ne hC_cl hC_cv ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv
    hΛ_nonneg hA2 hA1 hA3 hθStar hlamStar hsaddle h_filt hθ₀ hlam₀ hγ
  have hsum_pr := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpr i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum_pr
  have hi_pr1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ ‖(θ ω (k + 1)) i - θStar i‖ ^ 2) P := fun i _ ↦
    integrable_primalErrSq hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ θStar hθStar γ (k + 1) i
  have hi_pr0 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ ‖(θ ω k) i - θStar i‖ ^ 2) P := fun i _ ↦
    integrable_primalErrSq hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ θStar hθStar γ k i
  have hi_in : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ (@ite ℝ (activePrimal ω k i) (Classical.propDecidable _) 1 0) *
        ⟪(θ ω k) i - θStar i,
          delayedPrimalGrad gradf gradg (θ ω) (lam ω) (τP ω) (τS ω) k i -
            gradPrimalL gradf gradg θStar lamStar i⟫_ℝ) P := fun i _ ↦
    integrable_primal_delayed_inner hn hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hA2 hA1 hA3
      h_filt hθ₀ hlam₀ hθStar hlamStar γ k i
  have hi_du1 := integrable_dualErrSq hn hC_ne hC_cl hC_cv ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv hA1 hA3
    h_filt hθ₀ hlam₀ lamStar hlamStar γ (k + 1)
  have hi_du0 := integrable_dualErrSq hn hC_ne hC_cl hC_cv ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv hA1 hA3
    h_filt hθ₀ hlam₀ lamStar hlamStar γ k
  have hi_du_in := integrable_dual_delayed_inner hn hC_ne hC_cl hC_cv ⟨lamStar, hlamStar⟩
    hΛ_cl hΛ_cv hA1 hA3 h_filt hθ₀ hlam₀ hθStar hlamStar γ k
  rw [← integral_finsetSum Finset.univ hi_pr1, ← integral_finsetSum Finset.univ hi_pr0,
    ← integral_finsetSum Finset.univ hi_in] at hsum_pr
  have hw1 : (∫ ω, wError (θ ω (k + 1)) (lam ω (k + 1)) θStar lamStar ∂P) =
      (∫ ω, ∑ i : Fin n, ‖(θ ω (k + 1)) i - θStar i‖ ^ 2 ∂P) +
        (∫ ω, ‖lam ω (k + 1) - lamStar‖ ^ 2 ∂P) := by
    simp_rw [wError_eq_sum]
    exact integral_add (integrable_finsetSum Finset.univ hi_pr1) hi_du1
  have hw0 : (∫ ω, wError (θ ω k) (lam ω k) θStar lamStar ∂P) =
      (∫ ω, ∑ i : Fin n, ‖(θ ω k) i - θStar i‖ ^ 2 ∂P) +
        (∫ ω, ‖lam ω k - lamStar‖ ^ 2 ∂P) := by
    simp_rw [wError_eq_sum]
    exact integral_add (integrable_finsetSum Finset.univ hi_pr0) hi_du0
  have ha12 : (∫ ω, a1Term υ gradf gradg g θStar lamStar (activePrimal ω k) (activeDual ω k)
        (θ ω k) (lam ω k) +
      a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω) (τP ω) (τS ω)
        (θ ω) (lam ω) k ∂P) =
      (∫ ω, ∑ i : Fin n, (@ite ℝ (activePrimal ω k i) (Classical.propDecidable _) 1 0) *
          ⟪(θ ω k) i - θStar i,
            delayedPrimalGrad gradf gradg (θ ω) (lam ω) (τP ω) (τS ω) k i -
              gradPrimalL gradf gradg θStar lamStar i⟫_ℝ ∂P) -
      (∫ ω, (@ite ℝ (activeDual ω k) (Classical.propDecidable _) 1 0) *
          ⟪lam ω k - lamStar,
            delayedDualGrad υ g (θ ω) (lam ω) (τP ω) k - gradDualL υ g θStar lamStar⟫_ℝ ∂P) := by
    simp_rw [a1Term_add_a2Term]
    exact integral_sub (integrable_finsetSum Finset.univ hi_in) hi_du_in
  dsimp only
  dsimp only [θ, lam] at hw1 hw0 ha12 hsum_pr hdu
  rw [hw1, hw0, ha12]
  linarith

/-- One-step bounded-remainder inequality for non-divisible window prefixes: under A1–A4,
`IsAsynPDFiltration`, `∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ`, `0 ≤ υ`, `Λ ⊆ ℝ₊ᵐ`, and `0 ≤ γ (k + 1)`,
`𝔼[Δ^{k+1}] ≤ 𝔼[Δ^k] + 2 (n (M_P + M) + 2 M) D γ_{k+1} + (n C_{1,rep} + C_{2,rep}) γ_{k+1}²`. -/
theorem wError_one_step_remainder_le {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D D_Λ M : ℝ} (hυ : 0 ≤ υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j) (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ)
    (hsaddle : IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar)
    {σ : Fin n → ℝ} (hA4 : IsBoundedStocGradVar 𝒟 gradℓ gradf θStar σ)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {γ : ℕ → ℝ} {k : ℕ} (hγ : 0 ≤ γ (k + 1)) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    (∫ ω, wError (θ ω (k + 1)) (lam ω (k + 1)) θStar lamStar ∂P) ≤
      (∫ ω, wError (θ ω k) (lam ω k) θStar lamStar ∂P) +
        2 * (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D * γ (k + 1) +
        (n * c1Rep m n (maxVarSq σ) (maxSmooth L_f) D M D_Λ + c2Rep m M D υ) * γ (k + 1) ^ 2 := by
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  have hdes := wError_one_step_descent hn hυ hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_nonneg hΛ_bd
    hA2 hA1 hA3 hθStar hlamStar hsaddle hA4 h_filt hθ₀ hlam₀ hγ
  have hi1 := integrable_a1Term hn hC_ne hC_cl hC_cv ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv hA2 hA1 hA3
    h_filt hθ₀ hlam₀ hθStar hlamStar γ k
  have hi2 := integrable_a2Term hn hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hA2 hA1 hA3
    h_filt hθ₀ hlam₀ hθStar hlamStar γ k
  have hbd : -(∫ ω, a1Term υ gradf gradg g θStar lamStar (activePrimal ω k) (activeDual ω k)
        (θ ω k) (lam ω k) +
      a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω) (τP ω) (τS ω)
        (θ ω) (lam ω) k ∂P) ≤
      (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D := by
    rw [← integral_neg]
    have hpt : ∀ ω, -(a1Term υ gradf gradg g θStar lamStar (activePrimal ω k) (activeDual ω k)
          (θ ω k) (lam ω k) +
        a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω) (τP ω) (τS ω)
          (θ ω) (lam ω) k) ≤
        (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D := fun ω ↦ by
      have hθ_mem : ∀ t, θ ω t ∈ productSet C :=
        asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω)
      have hlam_mem : ∀ t, lam ω t ∈ Λ := asynPDDual_mem ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv (hlam₀ ω)
      exact (neg_le_abs _).trans (abs_a1Term_add_a2Term_le hC_ne hΛ_bd hA1
        h_filt.2.2.2.2.2.2.2.2.2.2 hθ_mem hlam_mem hθStar hlamStar
        (activePrimal ω) (activeDual ω) (τP ω) (τS ω) k)
    calc ∫ ω, -(a1Term υ gradf gradg g θStar lamStar (activePrimal ω k) (activeDual ω k)
            (θ ω k) (lam ω k) +
          a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω) (τP ω) (τS ω)
            (θ ω) (lam ω) k) ∂P
        ≤ ∫ _ω, (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D ∂P :=
          integral_mono (hi1.add hi2).neg (integrable_const _) hpt
      _ = (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D := by simp
  have hmul : -2 * γ (k + 1) * ∫ ω, a1Term υ gradf gradg g θStar lamStar (activePrimal ω k)
        (activeDual ω k) (θ ω k) (lam ω k) +
      a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω) (τP ω) (τS ω)
        (θ ω) (lam ω) k ∂P ≤
      2 * (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D * γ (k + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hbd (by linarith : 0 ≤ 2 * γ (k + 1))
    linarith
  linarith

end Lemma2

end Papers.arxiv_2509_01172
