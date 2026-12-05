module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Geometry-preserving
   Numerical Scheme for Riemannian Stochastic Differential Equations", arXiv:2504.12631v1,
   https://arxiv.org/abs/2504.12631v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12631.SphereGeometry
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.PathwiseStieltjes

import PaperLib.Probability.HypoellipticDiffusion.PowerSeriesIto
import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket

/-!
# Dyadic Taylor, Quadratic-Variation, and Riemann-Sum Estimates for Manifold Itô Calculus

This module establishes the analytical and stochastic approximation lemmas supporting the
multidimensional `C²` Itô formula on bounded zero loci under standard Lean axioms.

## Main declarations

* `c2_taylor_remainder_bound`: second-order Taylor remainder estimate under bounded and uniformly
  continuous second Fréchet derivative.
* `setIntegral_Ioc_sub_bound`: difference splitting and boundedness for `nnvolume` Lebesgue
  integrals over `(0, u]`.
* `itoIntegral_sub_sq_and_pow_four_le`: second- and fourth-moment bounds for increments of
  bounded-integrand Brownian Itô integrals.
* `quadVar_step_sum_L2_le`: `L²` martingale-difference bound for weighted dyadic quadratic
  variation minus predictable covariation increments.
* `eLpNorm_one_riemann_sum_tendsto`: `L¹(P)` convergence of dyadic left-point Riemann sums for
  continuous bounded functions of continuous predictable paths against bounded predictable
  integrands.

## Source correspondence

* Analytical and stochastic calculus support for Section 6.1 (`eq:def_ST`) of Wang and Solo
  (arXiv:2504.12631v1).

## Formalization Notes

* None in this module.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set Topology
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_12631

/-- Second-order Taylor remainder estimate for a globally `C²` function `g : E → ℝ` whose second
Fréchet derivative satisfies `‖D²g(z)‖ ≤ M₂` everywhere and oscillation bound `ε` at scale `η`. -/
theorem c2_taylor_remainder_bound {k : ℕ} {g : EuclideanSpace ℝ (Fin k) → ℝ}
    (hg : ContDiff ℝ 2 g) {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂)
    (hM₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M₂) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η)
    (huc : ∀ y z, ‖z - y‖ < η → ‖fderiv ℝ (fderiv ℝ g) z - fderiv ℝ (fderiv ℝ g) y‖ ≤ ε)
    (y Δ : EuclideanSpace ℝ (Fin k)) :
    |g (y + Δ) - g y - fderiv ℝ g y Δ - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ g) y Δ Δ| ≤
      (ε / 2) * ‖Δ‖ ^ 2 + (M₂ / η ^ 2) * ‖Δ‖ ^ 4 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin k) := fun θ ↦ y + θ • Δ
  let φ : ℝ → ℝ := fun θ ↦ g (γ θ)
  let φ₁ : ℝ → ℝ := fun θ ↦ fderiv ℝ g (γ θ) Δ
  let φ₂ : ℝ → ℝ := fun θ ↦ fderiv ℝ (fderiv ℝ g) (γ θ) Δ Δ
  have hγ_d (θ : ℝ) : HasDerivAt γ Δ θ := by
    have hd := (hasDerivAt_const θ y).add ((hasDerivAt_id θ).smul_const Δ)
    rwa [zero_add, one_smul] at hd
  have hφ_d (θ : ℝ) : HasDerivAt φ (φ₁ θ) θ :=
    (hg.differentiable (by norm_num) (γ θ)).hasFDerivAt.comp_hasDerivAt θ (hγ_d θ)
  have hφ₁_d (θ : ℝ) : HasDerivAt φ₁ (φ₂ θ) θ :=
    (ContinuousLinearMap.apply ℝ ℝ Δ).hasFDerivAt.comp_hasDerivAt θ
      (((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
        (γ θ)).hasFDerivAt.comp_hasDerivAt θ (hγ_d θ))
  have hop (θ : ℝ) : |φ₂ θ - φ₂ 0| ≤
      ‖fderiv ℝ (fderiv ℝ g) (γ θ) - fderiv ℝ (fderiv ℝ g) y‖ * ‖Δ‖ ^ 2 := by
    calc |φ₂ θ - φ₂ 0| =
          ‖((fderiv ℝ (fderiv ℝ g) (γ θ) - fderiv ℝ (fderiv ℝ g) y) Δ) Δ‖ := by
          simp [φ₂, γ, Real.norm_eq_abs]
      _ ≤ (‖fderiv ℝ (fderiv ℝ g) (γ θ) - fderiv ℝ (fderiv ℝ g) y‖ * ‖Δ‖) * ‖Δ‖ :=
          (ContinuousLinearMap.le_opNorm _ Δ).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ Δ) (norm_nonneg _))
      _ = ‖fderiv ℝ (fderiv ℝ g) (γ θ) - fderiv ℝ (fderiv ℝ g) y‖ * ‖Δ‖ ^ 2 := by ring
  suffices hgen : ∀ B : ℝ, 0 ≤ B → (∀ θ ∈ Set.Icc (0 : ℝ) 1, |φ₂ θ - φ₂ 0| ≤ B) →
      |φ 1 - φ 0 - φ₁ 0 - (1 / 2 : ℝ) * φ₂ 0| ≤ B / 2 by
    rw [show g (y + Δ) - g y - fderiv ℝ g y Δ - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ g) y Δ Δ =
        φ 1 - φ 0 - φ₁ 0 - (1 / 2 : ℝ) * φ₂ 0 by simp [φ, φ₁, φ₂, γ]]
    by_cases hlt : ‖Δ‖ < η
    · refine (hgen (ε * ‖Δ‖ ^ 2) (by positivity) fun θ hθ ↦ (hop θ).trans ?_).trans ?_
      · refine mul_le_mul_of_nonneg_right (huc y (γ θ) ?_) (sq_nonneg _)
        calc ‖γ θ - y‖ = |θ| * ‖Δ‖ := by simp [γ, norm_smul]
          _ ≤ 1 * ‖Δ‖ := by
              rw [abs_of_nonneg hθ.1]; exact mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)
          _ < η := by simpa using hlt
      · linarith [show 0 ≤ (M₂ / η ^ 2) * ‖Δ‖ ^ 4 by positivity]
    · push Not at hlt
      refine (hgen (2 * M₂ * ‖Δ‖ ^ 2) (by positivity) fun θ _ ↦ (hop θ).trans ?_).trans ?_
      · have hb : ‖fderiv ℝ (fderiv ℝ g) (γ θ) - fderiv ℝ (fderiv ℝ g) y‖ ≤ 2 * M₂ :=
          (norm_sub_le _ _).trans (by linarith [hM₂ (γ θ), hM₂ y])
        exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq (by ring)
      · have hle : ‖Δ‖ ^ 2 ≤ ‖Δ‖ ^ 4 / η ^ 2 := by
          rw [le_div_iff₀ (pow_pos hη 2)]
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hlt 2)
            (sq_nonneg _)).trans_eq (by ring)
        have hmul : M₂ * ‖Δ‖ ^ 2 ≤ (M₂ / η ^ 2) * ‖Δ‖ ^ 4 :=
          (mul_le_mul_of_nonneg_left hle hM₂_nn).trans_eq (by ring)
        linarith [show 0 ≤ (ε / 2) * ‖Δ‖ ^ 2 by positivity]
  intro B _ hbd
  let ψ₁ : ℝ → ℝ := fun θ ↦ φ₁ θ - φ₁ 0 - θ * φ₂ 0
  let ψ₀ : ℝ → ℝ := fun θ ↦ φ θ - φ 0 - θ * φ₁ 0 - (θ ^ 2 / 2) * φ₂ 0
  have hψ₁_d (θ : ℝ) : HasDerivAt ψ₁ (φ₂ θ - φ₂ 0) θ := by
    have hd := ((hφ₁_d θ).sub (hasDerivAt_const θ (φ₁ 0))).sub ((hasDerivAt_id θ).mul_const (φ₂ 0))
    rwa [sub_zero, one_mul] at hd
  have hψ₀_d (θ : ℝ) : HasDerivAt ψ₀ (ψ₁ θ) θ := by
    have hsq : HasDerivAt (fun u : ℝ ↦ (u ^ 2 / 2) * φ₂ 0) (θ * φ₂ 0) θ := by
      convert ((hasDerivAt_pow 2 θ).div_const 2).mul_const (φ₂ 0) using 1; ring
    have hd := (((hφ_d θ).sub (hasDerivAt_const θ (φ 0))).sub
      ((hasDerivAt_id θ).mul_const (φ₁ 0))).sub hsq
    rwa [sub_zero, one_mul] at hd
  obtain ⟨c₁, hc₁, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope ψ₀ ψ₁ zero_lt_one
    (continuous_iff_continuousAt.mpr fun θ ↦ (hψ₀_d θ).continuousAt).continuousOn
    (fun θ _ ↦ hψ₀_d θ) (fun θ ↦ θ ^ 2 / 2) (fun θ ↦ θ) (by fun_prop)
    (fun θ _ ↦ by convert (hasDerivAt_pow 2 θ).div_const 2 using 1; ring)
  obtain ⟨c₂, hc₂, hslope⟩ := exists_hasDerivAt_eq_slope ψ₁ (fun θ ↦ φ₂ θ - φ₂ 0) hc₁.1
    (continuous_iff_continuousAt.mpr fun θ ↦ (hψ₁_d θ).continuousAt).continuousOn
    (fun θ _ ↦ hψ₁_d θ)
  have heq : φ 1 - φ 0 - φ₁ 0 - (1 / 2 : ℝ) * φ₂ 0 = (φ₂ c₂ - φ₂ 0) / 2 := by
    have h1 : ψ₁ c₁ = c₁ * (φ₂ c₂ - φ₂ 0) := by
      rw [show φ₂ c₂ - φ₂ 0 = ψ₁ c₁ / c₁ by simpa [ψ₁] using hslope, mul_div_cancel₀ _ hc₁.1.ne']
    have h2 : (1 / 2 : ℝ) * ψ₁ c₁ = (φ 1 - φ 0 - φ₁ 0 - (1 / 2 : ℝ) * φ₂ 0) * c₁ := by
      simpa [ψ₀] using hratio
    exact mul_right_cancel₀ hc₁.1.ne' (by linarith)
  rw [heq, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
  exact div_le_div_of_nonneg_right (hbd c₂ ⟨hc₂.1.le, (hc₂.2.trans hc₁.2).le⟩) zero_le_two

/-- Difference identity and uniform bound for `nnvolume` integrals of a bounded measurable function
on `(0, u₂]` minus `(0, u₁]`. -/
theorem setIntegral_Ioc_sub_bound {φ : ℝ≥0 → ℝ} (hφ_m : Measurable φ) {B : ℝ}
    (hφ_bd : ∀ s, |φ s| ≤ B) {u₁ u₂ : ℝ≥0} (hu : u₁ ≤ u₂) :
    (∫ s in Set.Ioc 0 u₂, φ s ∂nnvolume) - (∫ s in Set.Ioc 0 u₁, φ s ∂nnvolume) =
      ∫ s in Set.Ioc u₁ u₂, φ s ∂nnvolume ∧
    |(∫ s in Set.Ioc 0 u₂, φ s ∂nnvolume) - (∫ s in Set.Ioc 0 u₁, φ s ∂nnvolume)| ≤
      B * ((u₂ : ℝ) - (u₁ : ℝ)) := by
  have hint : IntegrableOn φ (Set.Ioc 0 u₂) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      hφ_m.aestronglyMeasurable B (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
        rw [Real.norm_eq_abs]; exact hφ_bd s)
  have hsub : (∫ s in Set.Ioc 0 u₂, φ s ∂nnvolume) - (∫ s in Set.Ioc 0 u₁, φ s ∂nnvolume) =
      ∫ s in Set.Ioc u₁ u₂, φ s ∂nnvolume := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le hu,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Set.Ioc_subset_Ioc_right hu))
        (hint.mono_set (Set.Ioc_subset_Ioc_left zero_le)), add_sub_cancel_left]
  refine ⟨hsub, ?_⟩
  rw [hsub, ← Real.norm_eq_abs]
  simpa only [Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hu,
    mul_comm ((u₂ : ℝ) - (u₁ : ℝ)) B] using norm_setIntegral_le_of_norm_le_const (f := φ)
    (s := Set.Ioc u₁ u₂) (μ := nnvolume) (C := B) (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
    fun s _ ↦ by rw [Real.norm_eq_abs]; exact hφ_bd s

/-- Second- and fourth-moment bounds for an increment `I(H)_{u₂} - I(H)_{u₁}` of a Brownian Itô
integral with globally bounded predictable integrand `|H| ≤ C`. -/
theorem itoIntegral_sub_sq_and_pow_four_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω₀ ∂P, Continuous (fun u ↦ W u ω₀))
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H) {C : ℝ}
    (hH_bdd : ∀ u ω₀, |H u ω₀| ≤ C) {u₁ u₂ : ℝ≥0} (hu : u₁ ≤ u₂) :
    MemLp (fun ω₀ ↦ hW.itoIntegral H u₂ ω₀ - hW.itoIntegral H u₁ ω₀) 2 P ∧
      ∫ ω₀, (hW.itoIntegral H u₂ ω₀ - hW.itoIntegral H u₁ ω₀) ^ 2 ∂P ≤
        C ^ 2 * ((u₂ : ℝ) - (u₁ : ℝ)) ∧
      Integrable (fun ω₀ ↦ (hW.itoIntegral H u₂ ω₀ - hW.itoIntegral H u₁ ω₀) ^ 4) P ∧
      ∫ ω₀, (hW.itoIntegral H u₂ ω₀ - hW.itoIntegral H u₁ ω₀) ^ 4 ∂P ≤
        36 * C ^ 4 * ((u₂ : ℝ) - (u₁ : ℝ)) ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH_bi : BrownianIntegrable ℱ P H := brownianIntegrable_of_bound hH_pred hH_bdd
  have hQ1_pt (ω₀ : Ω) :
      |itoQuadVar H u₂ ω₀ - itoQuadVar H u₁ ω₀| ≤ C ^ 2 * ((u₂ : ℝ) - (u₁ : ℝ)) := by
    have hm : Measurable (fun s ↦ (H s ω₀) ^ 2) :=
      ((hH_pred.pow 2).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)
    simp only [itoQuadVar_apply]
    exact (setIntegral_Ioc_sub_bound hm (fun s ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hH_bdd s ω₀) 2) hu).2
  have hQ2_pt (ω₀ : Ω) : (itoQuadVar H u₂ ω₀ - itoQuadVar H u₁ ω₀) ^ 2 ≤
      C ^ 4 * ((u₂ : ℝ) - (u₁ : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hQ1_pt ω₀) 2
    rw [sq_abs] at h
    exact h.trans_eq (by ring)
  have hQ_sm (u : ℝ≥0) : StronglyMeasurable (itoQuadVar H u) :=
    ((isStronglyPredictable_itoQuadVar hH_pred).stronglyAdapted u).mono (ℱ.le u)
  have hQ1_int : Integrable (fun ω₀ ↦ itoQuadVar H u₂ ω₀ - itoQuadVar H u₁ ω₀) P :=
    Integrable.of_bound ((hQ_sm u₂).sub (hQ_sm u₁)).aestronglyMeasurable
      (C ^ 2 * ((u₂ : ℝ) - (u₁ : ℝ))) (.of_forall fun ω₀ ↦ by
        rw [Real.norm_eq_abs]; exact hQ1_pt ω₀)
  have hQ2_int : Integrable (fun ω₀ ↦ (itoQuadVar H u₂ ω₀ - itoQuadVar H u₁ ω₀) ^ 2) P :=
    Integrable.of_bound (((hQ_sm u₂).sub (hQ_sm u₁)).pow 2).aestronglyMeasurable
      (C ^ 4 * ((u₂ : ℝ) - (u₁ : ℝ)) ^ 2) (.of_forall fun ω₀ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hQ2_pt ω₀)
  have hsq_le : ∫ ω₀, (hW.itoIntegral H u₂ ω₀ - hW.itoIntegral H u₁ ω₀) ^ 2 ∂P ≤
      C ^ 2 * ((u₂ : ℝ) - (u₁ : ℝ)) := by
    rw [hW.integral_sq_itoIntegral_sub hc hH_bi hu]
    have hp2 (u : ℝ≥0) :
        Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure u).prod P) :=
      (hH_bi.memLp_timeMeasure u).integrable_sq
    rw [integral_prod_symm _ (hp2 u₂), integral_prod_symm _ (hp2 u₁),
      ← integral_sub (hp2 u₂).integral_prod_right (hp2 u₁).integral_prod_right]
    have heq : (fun ω₀ ↦ (∫ s, (H s ω₀) ^ 2 ∂timeMeasure u₂) -
        ∫ s, (H s ω₀) ^ 2 ∂timeMeasure u₁) =
        fun ω₀ ↦ itoQuadVar H u₂ ω₀ - itoQuadVar H u₁ ω₀ := by
      ext ω₀; simp [timeMeasure_eq_nnvolume_restrict, itoQuadVar_apply]
    rw [heq]
    exact (integral_mono hQ1_int (integrable_const _) fun ω₀ ↦
      (le_abs_self _).trans (hQ1_pt ω₀)).trans_eq (by simp)
  refine ⟨(hW.memLp_itoIntegral hc hH_bi u₂).sub (hW.memLp_itoIntegral hc hH_bi u₁), hsq_le,
    hW.integrable_pow_four_itoIntegral_sub hc hH_bi hu hQ2_int,
    (hW.integral_pow_four_itoIntegral_sub_le hc hH_bi hu hQ2_int).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (integral_mono hQ2_int (integrable_const _) hQ2_pt)
    (by norm_num)).trans_eq (by simp [mul_assoc])

/-- `L²(P)` bound for the weighted sum of quadratic-variation discrepancies
`ΔM_j(H) * ΔM_{j'}(K) - δ_{j, j'} Δ⟨H, K⟩` along the dyadic grid `uniformNNRealGrid t N`. -/
theorem quadVar_step_sum_L2_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun u ↦ W j u ω₀))
    (j j' : Fin d) {H K : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H) (hK_pred : IsStronglyPredictable ℱ K)
    {C : ℝ} (hC : 0 ≤ C) (hH_bdd : ∀ u ω₀, |H u ω₀| ≤ C) (hK_bdd : ∀ u ω₀, |K u ω₀| ≤ C)
    (t : ℝ≥0) (N : ℕ) {w : Fin (2 ^ N) → Ω → ℝ} {K_w : ℝ} (hKw : 0 ≤ K_w)
    (hw_sm : ∀ q : Fin (2 ^ N), StronglyMeasurable[ℱ (uniformNNRealGrid t N q.castSucc)] (w q))
    (hw_bdd : ∀ q : Fin (2 ^ N), ∀ ω₀, |w q ω₀| ≤ K_w) :
    let hWj := hW.coord_isFilteredPreBrownianReal j
    let hWj' := hW.coord_isFilteredPreBrownianReal j'
    let π := uniformNNRealGrid t N
    let ξ : Fin (2 ^ N) → Ω → ℝ := fun q ω₀ ↦ w q ω₀ *
      ((hWj.itoIntegral H (π q.succ) ω₀ - hWj.itoIntegral H (π q.castSucc) ω₀) *
        (hWj'.itoIntegral K (π q.succ) ω₀ - hWj'.itoIntegral K (π q.castSucc) ω₀) -
        if j = j' then
          itoCovariation H K (π q.succ) ω₀ - itoCovariation H K (π q.castSucc) ω₀
        else 0)
    MemLp (fun ω₀ ↦ ∑ q : Fin (2 ^ N), ξ q ω₀) 2 P ∧
      ∫ ω₀, (∑ q : Fin (2 ^ N), ξ q ω₀) ^ 2 ∂P ≤
        74 * K_w ^ 2 * C ^ 4 * (t : ℝ) ^ 2 / (2 : ℝ) ^ N := by
  have := hW.isProbabilityMeasure
  intro hWj hWj' π ξ
  have hH_bi : BrownianIntegrable ℱ P H := brownianIntegrable_of_bound hH_pred hH_bdd
  have hK_bi : BrownianIntegrable ℱ P K := brownianIntegrable_of_bound hK_pred hK_bdd
  let τ (q : ℕ) : ℝ≥0 := min ((q : ℝ≥0) * t / 2 ^ N) t
  have hτ_mono : Monotone τ := fun _ _ h ↦ min_le_min
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
      (zero_le : (0 : ℝ≥0) ≤ t)) (zero_le : (0 : ℝ≥0) ≤ 2 ^ N))
    le_rfl
  have hτ_eq {q : ℕ} (hq : q ≤ 2 ^ N) : τ q = (q : ℝ≥0) * t / 2 ^ N := min_eq_left
    ((div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ≥0) < 2) N)).mpr
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (q : ℝ≥0) ≤ 2 ^ N)
        (zero_le : (0 : ℝ≥0) ≤ t)).trans_eq (mul_comm _ _)))
  let δ : ℝ := (t : ℝ) / (2 : ℝ) ^ N
  have hδ_eq (q : Fin (2 ^ N)) : ((π q.succ : ℝ≥0) : ℝ) - (π q.castSucc : ℝ) = δ := by
    simp [π, uniformNNRealGrid_apply, δ]; ring
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun q ↦ ℱ (τ q), fun _ _ h ↦ ℱ.mono (hτ_mono h), fun _ ↦ ℱ.le _⟩
  let ΔD (q : ℕ) (ω₀ : Ω) : ℝ :=
    (hWj.itoIntegral H (τ (q + 1)) ω₀ - hWj.itoIntegral H (τ q) ω₀) *
      (hWj'.itoIntegral K (τ (q + 1)) ω₀ - hWj'.itoIntegral K (τ q) ω₀) -
      if j = j' then itoCovariation H K (τ (q + 1)) ω₀ - itoCovariation H K (τ q) ω₀ else 0
  have hQ_bd (q : ℕ) (ω₀ : Ω) :
      |if j = j' then itoCovariation H K (τ (q + 1)) ω₀ - itoCovariation H K (τ q) ω₀
        else 0| ≤ C ^ 2 * ((τ (q + 1) : ℝ) - (τ q : ℝ)) := by
    split_ifs
    · have hm : Measurable (fun s ↦ H s ω₀ * K s ω₀) :=
        ((hH_pred.mul hK_pred).mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)
      simpa only [itoCovariation_apply] using (setIntegral_Ioc_sub_bound (B := C ^ 2) hm
        (fun s ↦ by
          rw [abs_mul, sq]; exact mul_le_mul (hH_bdd s ω₀) (hK_bdd s ω₀) (abs_nonneg _) hC)
        (hτ_mono (Nat.le_succ q))).2
    · rw [abs_zero]
      exact mul_nonneg (sq_nonneg C)
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ_mono (Nat.le_succ q))))
  have hΔD_sm (q : ℕ) : StronglyMeasurable[𝒢 (q + 1)] (ΔD q) := by
    have hle := ℱ.mono (hτ_mono (Nat.le_succ q))
    have hIH := hWj.martingale_itoIntegral (hW_cont j) hH_bi
    have hIK := hWj'.martingale_itoIntegral (hW_cont j') hK_bi
    refine (((hIH.stronglyAdapted _).sub ((hIH.stronglyAdapted _).mono hle)).mul
      ((hIK.stronglyAdapted _).sub ((hIK.stronglyAdapted _).mono hle))).sub ?_
    by_cases hjj' : j = j'
    · simp only [hjj', ↓reduceIte]
      have hQ := (isStronglyPredictable_itoCovariation hH_pred hK_pred).stronglyAdapted
      exact (hQ _).sub ((hQ _).mono hle)
    · simp only [hjj', ↓reduceIte]; exact stronglyMeasurable_const
  have hΔD_lp (q : ℕ) : MemLp (ΔD q) 2 P ∧
      ∫ ω₀, (ΔD q ω₀) ^ 2 ∂P ≤ 74 * C ^ 4 * ((τ (q + 1) : ℝ) - (τ q : ℝ)) ^ 2 := by
    have hu : τ q ≤ τ (q + 1) := hτ_mono (Nat.le_succ q)
    obtain ⟨_, _, hH4_int, hbdH⟩ :=
      itoIntegral_sub_sq_and_pow_four_le hWj (hW_cont j) hH_pred hH_bdd hu
    obtain ⟨_, _, hK4_int, hbdK⟩ :=
      itoIntegral_sub_sq_and_pow_four_le hWj' (hW_cont j') hK_pred hK_bdd hu
    have hΔD_asm : AEStronglyMeasurable (ΔD q) P :=
      ((hΔD_sm q).mono (𝒢.le _)).aestronglyMeasurable
    have hpt (ω₀ : Ω) : (ΔD q ω₀) ^ 2 ≤
        (hWj.itoIntegral H (τ (q + 1)) ω₀ - hWj.itoIntegral H (τ q) ω₀) ^ 4 +
          (hWj'.itoIntegral K (τ (q + 1)) ω₀ - hWj'.itoIntegral K (τ q) ω₀) ^ 4 +
          2 * (C ^ 2 * ((τ (q + 1) : ℝ) - (τ q : ℝ))) ^ 2 := by
      have hc2 := pow_le_pow_left₀ (abs_nonneg _) (hQ_bd q ω₀) 2; rw [sq_abs] at hc2
      nlinarith [sq_nonneg ((hWj.itoIntegral H (τ (q + 1)) ω₀ - hWj.itoIntegral H (τ q) ω₀) *
          (hWj'.itoIntegral K (τ (q + 1)) ω₀ - hWj'.itoIntegral K (τ q) ω₀) +
          if j = j' then itoCovariation H K (τ (q + 1)) ω₀ - itoCovariation H K (τ q) ω₀ else 0),
        sq_nonneg ((hWj.itoIntegral H (τ (q + 1)) ω₀ - hWj.itoIntegral H (τ q) ω₀) ^ 2 -
          (hWj'.itoIntegral K (τ (q + 1)) ω₀ - hWj'.itoIntegral K (τ q) ω₀) ^ 2)]
    have hHK_int : Integrable (fun ω₀ ↦
        (hWj.itoIntegral H (τ (q + 1)) ω₀ - hWj.itoIntegral H (τ q) ω₀) ^ 4 +
        (hWj'.itoIntegral K (τ (q + 1)) ω₀ - hWj'.itoIntegral K (τ q) ω₀) ^ 4) P :=
      hH4_int.add hK4_int
    have hdom_int : Integrable (fun ω₀ ↦
        ((hWj.itoIntegral H (τ (q + 1)) ω₀ - hWj.itoIntegral H (τ q) ω₀) ^ 4 +
        (hWj'.itoIntegral K (τ (q + 1)) ω₀ - hWj'.itoIntegral K (τ q) ω₀) ^ 4) +
        2 * (C ^ 2 * ((τ (q + 1) : ℝ) - (τ q : ℝ))) ^ 2) P :=
      hHK_int.add (integrable_const _)
    have hsq_int : Integrable (fun ω₀ ↦ (ΔD q ω₀) ^ 2) P :=
      hdom_int.mono' (hΔD_asm.pow 2)
        (.of_forall fun ω₀ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω₀)
    refine ⟨(memLp_two_iff_integrable_sq hΔD_asm).mpr hsq_int,
      (integral_mono hsq_int hdom_int hpt).trans ?_⟩
    rw [integral_add hHK_int (integrable_const _), integral_add hH4_int hK4_int, integral_const]
    simp only [probReal_univ, one_smul]; linarith
  have hΔD_ce (q : ℕ) : P[ΔD q | 𝒢 q] =ᵐ[P] 0 := by
    let u₁ := τ q; let u₂ := τ (q + 1); have hu := hτ_mono (Nat.le_succ q)
    by_cases hjj' : j = j'
    · subst hjj'
      have hMp := hWj.martingale_itoIntegral_mul_sub_itoCovariation (hW_cont j) hH_bi hK_bi
      have hMH := hWj.martingale_itoIntegral (hW_cont j) hH_bi
      have hMK := hWj.martingale_itoIntegral (hW_cont j) hK_bi
      let A (ω₀ : Ω) : ℝ := (hWj.itoIntegral H u₂ ω₀ * hWj.itoIntegral K u₂ ω₀ -
          itoCovariation H K u₂ ω₀) -
        (hWj.itoIntegral H u₁ ω₀ * hWj.itoIntegral K u₁ ω₀ - itoCovariation H K u₁ ω₀)
      have hce_f {U V : ℝ≥0 → Ω → ℝ} (hU : Martingale U ℱ P) (hV : Martingale V ℱ P)
          (hu1 : MemLp (U u₁) 2 P) (hv : MemLp (V u₂ - V u₁) 2 P) :
          Integrable (U u₁ * (V u₂ - V u₁)) P ∧ P[U u₁ * (V u₂ - V u₁) | ℱ u₁] =ᵐ[P] 0 := by
        refine ⟨hu1.integrable_mul hv, ?_⟩
        have hv1 := condExp_of_stronglyMeasurable (ℱ.le u₁) (hV.stronglyAdapted u₁)
          (hV.integrable u₁)
        filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ u₁)
            (hU.stronglyAdapted u₁) (hu1.integrable_mul hv)
            ((hV.integrable u₂).sub (hV.integrable u₁)),
          condExp_sub (m := ℱ u₁) (hV.integrable u₂) (hV.integrable u₁),
          hV.condExp_ae_eq hu] with ω₀ h1 h2 h3
        rw [h1, Pi.mul_apply, h2, Pi.sub_apply, h3, hv1, sub_self, mul_zero]; rfl
      obtain ⟨hB₁_int, hB₁_ce⟩ := hce_f hMH hMK (hWj.memLp_itoIntegral (hW_cont j) hH_bi u₁)
        ((hWj.memLp_itoIntegral (hW_cont j) hK_bi u₂).sub
          (hWj.memLp_itoIntegral (hW_cont j) hK_bi u₁))
      obtain ⟨hB₂_int, hB₂_ce⟩ := hce_f hMK hMH (hWj.memLp_itoIntegral (hW_cont j) hK_bi u₁)
        ((hWj.memLp_itoIntegral (hW_cont j) hH_bi u₂).sub
          (hWj.memLp_itoIntegral (hW_cont j) hH_bi u₁))
      have hA_int : Integrable A P := (hMp.integrable u₂).sub (hMp.integrable u₁)
      have hA_ce : P[A | ℱ u₁] =ᵐ[P] 0 := by
        have hm1 := condExp_of_stronglyMeasurable (ℱ.le u₁) (hMp.stronglyAdapted u₁)
          (hMp.integrable u₁)
        filter_upwards [condExp_sub (m := ℱ u₁) (hMp.integrable u₂) (hMp.integrable u₁),
          hMp.condExp_ae_eq hu] with ω₀ h1 h2
        exact h1.trans (by rw [Pi.sub_apply, h2, hm1, sub_self]; rfl)
      rw [show ΔD q = A - hWj.itoIntegral H u₁ * (hWj.itoIntegral K u₂ - hWj.itoIntegral K u₁) -
          hWj.itoIntegral K u₁ * (hWj.itoIntegral H u₂ - hWj.itoIntegral H u₁) by
        ext ω₀; simp [ΔD, u₁, u₂, A]; ring]
      filter_upwards [condExp_sub (m := ℱ u₁) (hA_int.sub hB₁_int) hB₂_int,
        condExp_sub (m := ℱ u₁) hA_int hB₁_int, hA_ce, hB₁_ce, hB₂_ce] with ω₀ h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5]; simp
    · rw [show ΔD q = fun ω₀ ↦ (hWj.itoIntegral H u₂ ω₀ - hWj.itoIntegral H u₁ ω₀) *
          (hWj'.itoIntegral K u₂ ω₀ - hWj'.itoIntegral K u₁ ω₀) by
        ext ω₀; simp [ΔD, hjj', u₁, u₂]]
      exact hW.condExp_itoIntegral_sub_mul_of_ne hjj' (hW_cont j) (hW_cont j') hH_bi hK_bi hu
  have hd_md : IsMartingaleDifference ΔD 𝒢 P :=
    isMartingaleDifference_iff.mpr ⟨hΔD_sm, fun q ↦ (hΔD_lp q).1.integrable one_le_two, hΔD_ce⟩
  let w' (q : ℕ) (ω₀ : Ω) : ℝ := if hq : q < 2 ^ N then w ⟨q, hq⟩ ω₀ else 0
  have hw'_sa : StronglyAdapted 𝒢 w' := fun q ↦ by
    dsimp [w']; split_ifs with hq
    · have hτg : uniformNNRealGrid t N (⟨q, hq⟩ : Fin (2 ^ N)).castSucc = τ q := by
        simp [hτ_eq hq.le, uniformNNRealGrid_apply]
      change StronglyMeasurable[ℱ (τ q)] (w ⟨q, hq⟩)
      rw [← hτg]; exact hw_sm ⟨q, hq⟩
    · exact stronglyMeasurable_const
  have hw'_bdd (q : ℕ) (ω₀ : Ω) : |w' q ω₀| ≤ K_w := by
    dsimp [w']; split_ifs with hq; exacts [hw_bdd ⟨q, hq⟩ ω₀, by rw [abs_zero]; exact hKw]
  have hw'_lp (q : ℕ) : MemLp (fun ω₀ ↦ w' q ω₀ • ΔD q ω₀) 2 P :=
    MemLp.mono ((hΔD_lp q).1.const_mul K_w)
      ((((hw'_sa q).mono (𝒢.mono (Nat.le_succ q))).mul
        (hΔD_sm q)).mono (𝒢.le _)).aestronglyMeasurable
      (.of_forall fun ω₀ ↦ by
        simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hKw]
        exact mul_le_mul_of_nonneg_right (hw'_bdd q ω₀) (abs_nonneg _))
  have hsum_eq (ω₀ : Ω) :
      (∑ q : Fin (2 ^ N), ξ q ω₀) = weightedNoiseSum w' ΔD (2 ^ N) ω₀ := by
    rw [weightedNoiseSum_def, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hql := Finset.mem_range.mp hq
    simp only [hql, ↓reduceDIte, w', ξ, ΔD, hτ_eq hql.le, hτ_eq hql, π, uniformNNRealGrid_apply]
    rfl
  simp_rw [hsum_eq]; refine ⟨memLp_weightedNoiseSum hw'_lp (2 ^ N), ?_⟩
  have hpyth := hd_md.integral_norm_weightedNoiseSum_sq_eq hw'_sa hw'_lp (2 ^ N)
  simp only [Real.norm_eq_abs, sq_abs] at hpyth; rw [hpyth]
  calc ∑ q ∈ Finset.range (2 ^ N), ∫ ω₀, (w' q ω₀ ^ 2 * ΔD q ω₀ ^ 2) ∂P
      ≤ ∑ _q ∈ Finset.range (2 ^ N), 74 * K_w ^ 2 * C ^ 4 * δ ^ 2 :=
        Finset.sum_le_sum fun q hq ↦ by
          have hql := Finset.mem_range.mp hq
          have hτd : (τ (q + 1) : ℝ) - (τ q : ℝ) = δ := by
            rw [hτ_eq hql, hτ_eq hql.le]; push_cast; simp [δ]; ring
          have hint_q : Integrable (fun ω₀ ↦ w' q ω₀ ^ 2 * ΔD q ω₀ ^ 2) P := by
            simpa only [smul_eq_mul, mul_pow] using (hw'_lp q).integrable_sq
          have hbd := (hΔD_lp q).2; rw [hτd] at hbd
          exact ((integral_mono hint_q ((hΔD_lp q).1.integrable_sq.const_mul _) fun ω₀ ↦ by
            rw [← sq_abs (w' q ω₀)]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw'_bdd q ω₀) 2)
              (sq_nonneg _)).trans_eq (integral_const_mul _ _)).trans
            ((mul_le_mul_of_nonneg_left hbd (sq_nonneg _)).trans_eq (by ring))
    _ = 74 * K_w ^ 2 * C ^ 4 * (t : ℝ) ^ 2 / (2 : ℝ) ^ N := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, δ,
          Nat.cast_pow, Nat.cast_ofNat]
        field_simp

/-- `L¹(P)` convergence of dyadic left-point Riemann sums to the corresponding Lebesgue integral
along `(0, t]` for a continuous bounded function `Φ` evaluated on a continuous predictable path `Y`
against a bounded predictable density `φ`. -/
theorem eLpNorm_one_riemann_sum_tendsto {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] (t : ℝ≥0)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)}
    (hY_pred : StronglyMeasurable[ℱ.predictable] (Function.uncurry Y))
    (hY_sm : ∀ s, StronglyMeasurable[ℱ s] (Y s))
    (hY_cont : ∀ᵐ ω₀ ∂P, Continuous (fun s ↦ Y s ω₀))
    {Φ : EuclideanSpace ℝ (Fin k) → ℝ} (hΦ_cont : Continuous Φ) {B C : ℝ} (hB : 0 ≤ B)
    (hΦ_bdd : ∀ y, |Φ y| ≤ B) {φ : ℝ≥0 → Ω → ℝ}
    (hφ_pred : IsStronglyPredictable ℱ φ) (hφ_bd : ∀ s ω₀, |φ s ω₀| ≤ C) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω₀ ↦
      (∑ q : Fin (2 ^ N), Φ (Y (uniformNNRealGrid t N q.castSucc) ω₀) *
        ∫ s in Set.Ioc (uniformNNRealGrid t N q.castSucc) (uniformNNRealGrid t N q.succ),
          φ s ω₀ ∂nnvolume) -
      ∫ s in Set.Ioc 0 t, Φ (Y s ω₀) * φ s ω₀ ∂nnvolume) 1 P) atTop (𝓝 0) := by
  let step (N : ℕ) (s : ℝ≥0) (ω₀ : Ω) : ℝ := ∑ q : Fin (2 ^ N),
    (Set.Ioc (uniformNNRealGrid t N q.castSucc) (uniformNNRealGrid t N q.succ)).indicator
      (fun _ ↦ Φ (Y (uniformNNRealGrid t N q.castSucc) ω₀)) s
  have hcell (N : ℕ) {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 t) :
      ∃! q : Fin (2 ^ N), s ∈ Set.Ioc (uniformNNRealGrid t N q.castSucc)
        (uniformNNRealGrid t N q.succ) := by
    have hπ := isGridPartition_uniformNNRealGrid t N
    have hex : ∃ q : Fin (2 ^ N),
        s ∈ Set.Ioc (uniformNNRealGrid t N q.castSucc) (uniformNNRealGrid t N q.succ) := by
      by_contra hnone; push Not at hnone
      have hlt : ∀ j : Fin (2 ^ N + 1), uniformNNRealGrid t N j < s := Fin.induction
        (by simpa [hπ.zero_eq] using hs.1) fun i ih ↦ lt_of_not_ge fun hge ↦ hnone i ⟨ih, hge⟩
      exact not_lt_of_ge hs.2 (by simpa [hπ.last_eq] using hlt (Fin.last _))
    obtain ⟨q₀, hq₀⟩ := hex; refine ⟨q₀, hq₀, fun q hq ↦ by_contra fun hne ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact (hq.2.trans (hπ.monotone (Fin.succ_le_castSucc_iff.mpr h1))).not_gt hq₀.1
    · exact (hq₀.2.trans (hπ.monotone (Fin.succ_le_castSucc_iff.mpr h2))).not_gt hq.1
  have hstep_pred (N : ℕ) : IsStronglyPredictable ℱ (step N) := by
    let τ : ℕ → ℝ≥0 := fun j ↦ if hj : j < 2 ^ N + 1 then uniformNNRealGrid t N ⟨j, hj⟩ else t
    rw [show step N = simpleHolding τ (2 ^ N) (fun j ω₀ ↦ Φ (Y (τ j) ω₀)) by
      ext s ω₀; rw [simpleHolding_def, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun q _ ↦ by
        simp only [τ, dite_eq_left (Nat.lt_succ_of_lt q.isLt),
          dite_eq_left (Nat.succ_lt_succ q.isLt)]; rfl]
    exact isStronglyPredictable_simpleHolding fun j _ ↦ hΦ_cont.comp_stronglyMeasurable (hY_sm _)
  have hstep_bd (N : ℕ) {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 t) (ω₀ : Ω) : |step N s ω₀| ≤ B := by
    obtain ⟨q₀, hq₀, huniq⟩ := hcell N hs; dsimp only [step]
    rw [Finset.sum_eq_single q₀ (fun q _ hne ↦ Set.indicator_of_notMem
        (fun hq ↦ hne (huniq q hq)) _) (fun hc ↦ absurd (Finset.mem_univ q₀) hc),
      Set.indicator_of_mem hq₀]
    exact hΦ_bdd _
  have heq (N : ℕ) (ω₀ : Ω) : (∑ q : Fin (2 ^ N), Φ (Y (uniformNNRealGrid t N q.castSucc) ω₀) *
        ∫ s in Set.Ioc (uniformNNRealGrid t N q.castSucc) (uniformNNRealGrid t N q.succ),
          φ s ω₀ ∂nnvolume) - ∫ s in Set.Ioc 0 t, Φ (Y s ω₀) * φ s ω₀ ∂nnvolume =
      ∫ s in Set.Ioc 0 t, (step N s ω₀ - Φ (Y s ω₀)) * φ s ω₀ ∂nnvolume := by
    have hm : Measurable (fun s ↦ φ s ω₀) :=
      (hφ_pred.mono ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
    have hφ_int : IntegrableOn (fun s ↦ φ s ω₀) (Set.Ioc 0 t) nnvolume :=
      IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        hm.aestronglyMeasurable C (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
          rw [Real.norm_eq_abs]; exact hφ_bd s ω₀)
    have hint1 : IntegrableOn (fun s ↦ step N s ω₀ * φ s ω₀) (Set.Ioc 0 t) nnvolume :=
      IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        ((((hstep_pred N).mul hφ_pred).mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable (B * C)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hstep_bd N hs ω₀) (hφ_bd s ω₀) (abs_nonneg _) hB)
    have hint2 : IntegrableOn (fun s ↦ Φ (Y s ω₀) * φ s ω₀) (Set.Ioc 0 t) nnvolume :=
      IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        ((((hΦ_cont.comp_stronglyMeasurable hY_pred).mul hφ_pred).mono
          ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable (B * C)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hΦ_bdd _) (hφ_bd s ω₀) (abs_nonneg _) hB)
    have hsum_eq : (∑ q : Fin (2 ^ N), Φ (Y (uniformNNRealGrid t N q.castSucc) ω₀) *
          ∫ s in Set.Ioc (uniformNNRealGrid t N q.castSucc) (uniformNNRealGrid t N q.succ),
            φ s ω₀ ∂nnvolume) =
        ∫ s in Set.Ioc 0 t, step N s ω₀ * φ s ω₀ ∂nnvolume := by
      have hsub (q : Fin (2 ^ N)) :
          Set.Ioc (uniformNNRealGrid t N q.castSucc) (uniformNNRealGrid t N q.succ) ⊆
            Set.Ioc 0 t := fun s hs ↦
        ⟨lt_of_le_of_lt zero_le hs.1,
          hs.2.trans ((isGridPartition_uniformNNRealGrid t N).mem_Icc q.succ).2⟩
      have hind (q : Fin (2 ^ N)) (s : ℝ≥0) : (Set.Ioc (uniformNNRealGrid t N q.castSucc)
            (uniformNNRealGrid t N q.succ)).indicator
            (fun _ ↦ Φ (Y (uniformNNRealGrid t N q.castSucc) ω₀)) s * φ s ω₀ =
          (Set.Ioc (uniformNNRealGrid t N q.castSucc) (uniformNNRealGrid t N q.succ)).indicator
            (fun s ↦ Φ (Y (uniformNNRealGrid t N q.castSucc) ω₀) * φ s ω₀) s := by
        by_cases hs : s ∈ Set.Ioc (uniformNNRealGrid t N q.castSucc) (uniformNNRealGrid t N q.succ)
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, zero_mul]
      dsimp only [step]; simp_rw [Finset.sum_mul, hind]
      rw [integral_finsetSum Finset.univ fun q _ ↦
        (hφ_int.const_mul _).indicator measurableSet_Ioc]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr (hsub q),
        integral_const_mul]
    rw [hsum_eq, ← integral_sub hint1 hint2]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
  let D (N : ℕ) (ω₀ : Ω) : ℝ :=
    ∫ s in Set.Ioc 0 t, |(step N s ω₀ - Φ (Y s ω₀)) * φ s ω₀| ∂nnvolume
  have hD_int_s (N : ℕ) (ω₀ : Ω) :
      IntegrableOn (fun s ↦ |(step N s ω₀ - Φ (Y s ω₀)) * φ s ω₀|) (Set.Ioc 0 t) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      ((((((hstep_pred N).sub (hΦ_cont.comp_stronglyMeasurable hY_pred)).mul
        hφ_pred).norm.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (2 * B * C)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
        exact mul_le_mul ((abs_sub _ _).trans (by linarith [hstep_bd N hs ω₀, hΦ_bdd (Y s ω₀)]))
          (hφ_bd s ω₀) (abs_nonneg _) (by positivity))
  have hD_asm (N : ℕ) : AEStronglyMeasurable (fun ω₀ ↦
      ∫ s in Set.Ioc 0 t, (step N s ω₀ - Φ (Y s ω₀)) * φ s ω₀ ∂nnvolume) P := by
    have hsp := ((hstep_pred N).sub (hΦ_cont.comp_stronglyMeasurable hY_pred)).mul hφ_pred
    have hi : Integrable (fun p : ℝ≥0 × Ω ↦ (step N p.1 p.2 - Φ (Y p.1 p.2)) * φ p.1 p.2)
        ((timeMeasure t).prod P) :=
      Integrable.of_bound (hsp.mono ℱ.predictable_le_prod).aestronglyMeasurable (2 * B * C)
        ((ae_fst_mem_Ioc_timeMeasure_prod t).mono fun p hp ↦ by
          change |(step N p.1 p.2 - Φ (Y p.1 p.2)) * φ p.1 p.2| ≤ _
          rw [abs_mul]
          exact mul_le_mul ((abs_sub _ _).trans
              (by linarith [hstep_bd N hp p.2, hΦ_bdd (Y p.1 p.2)]))
            (hφ_bd p.1 p.2) (abs_nonneg _) (by positivity))
    simpa only [timeMeasure_eq_nnvolume_restrict] using hi.integral_prod_right.aestronglyMeasurable
  have hD_int (N : ℕ) : Integrable (D N) P := by
    have hsp := (((hstep_pred N).sub (hΦ_cont.comp_stronglyMeasurable hY_pred)).mul hφ_pred).norm
    have hi : Integrable (fun p : ℝ≥0 × Ω ↦ |(step N p.1 p.2 - Φ (Y p.1 p.2)) * φ p.1 p.2|)
        ((timeMeasure t).prod P) :=
      Integrable.of_bound (hsp.mono ℱ.predictable_le_prod).aestronglyMeasurable (2 * B * C)
        ((ae_fst_mem_Ioc_timeMeasure_prod t).mono fun p hp ↦ by
          change |(|(step N p.1 p.2 - Φ (Y p.1 p.2)) * φ p.1 p.2|)| ≤ _
          rw [abs_abs, abs_mul]
          exact mul_le_mul ((abs_sub _ _).trans
              (by linarith [hstep_bd N hp p.2, hΦ_bdd (Y p.1 p.2)]))
            (hφ_bd p.1 p.2) (abs_nonneg _) (by positivity))
    simpa only [timeMeasure_eq_nnvolume_restrict, D] using hi.integral_prod_right
  have hD_lim : Tendsto (fun N ↦ ∫ ω₀, D N ω₀ ∂P) atTop (𝓝 0) := by
    rw [← integral_zero (μ := P) Ω ℝ]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * B * C * (t : ℝ))
      (fun N ↦ (hD_int N).aestronglyMeasurable) (integrable_const _)
      (fun N ↦ .of_forall fun ω₀ ↦ ?_) ?_
    · have hb : D N ω₀ ≤ 2 * B * C * (t : ℝ) := by
        have hle := setIntegral_mono_on (g := fun _ ↦ 2 * B * C) (s := Set.Ioc 0 t) (μ := nnvolume)
          (hD_int_s N ω₀)
          (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          measurableSet_Ioc fun s hs ↦ by
            rw [abs_mul]
            exact mul_le_mul ((abs_sub _ _).trans
              (by linarith [hstep_bd N hs ω₀, hΦ_bdd (Y s ω₀)])) (hφ_bd s ω₀) (abs_nonneg _)
              (by positivity)
        simpa [D, Measure.real, nnvolume_Ioc, mul_comm (t : ℝ)] using hle
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]; exact hb
    · filter_upwards [hY_cont] with ω₀ hYc
      rw [← integral_zero (μ := nnvolume.restrict (Set.Ioc 0 t)) ℝ≥0 ℝ]
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
        ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * B * C)
        (fun N ↦ (((((hstep_pred N).sub (hΦ_cont.comp_stronglyMeasurable hY_pred)).mul
          hφ_pred).norm.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (integrable_const _) (fun N ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
          exact mul_le_mul ((abs_sub _ _).trans (by linarith [hstep_bd N hs ω₀, hΦ_bdd (Y s ω₀)]))
            (hφ_bd s ω₀) (abs_nonneg _) (by positivity))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
      have hmesh : Tendsto (fun N ↦ (partitionMesh (uniformNNRealGrid t N) : ℝ)) atTop (𝓝 0) := by
        simpa only [NNReal.coe_zero] using
          NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
      have hpt : Tendsto (fun N ↦ step N s ω₀) atTop (𝓝 (Φ (Y s ω₀))) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        obtain ⟨η, hη, hca⟩ := Metric.continuousAt_iff.mp ((hΦ_cont.comp hYc).continuousAt (x := s))
          ε hε
        filter_upwards [hmesh.eventually (Iio_mem_nhds hη)] with N hN
        obtain ⟨q₀, hq₀, huniq⟩ := hcell N hs
        dsimp only [step]
        rw [Finset.sum_eq_single q₀ (fun q _ hne ↦ Set.indicator_of_notMem
            (fun hq ↦ hne (huniq q hq)) _) (fun hc ↦ absurd (Finset.mem_univ q₀) hc),
          Set.indicator_of_mem hq₀]
        refine hca ?_
        rw [NNReal.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hq₀.1))]
        exact ((sub_le_sub_right (NNReal.coe_le_coe.mpr hq₀.2) _).trans
          (coe_sub_coe_le_partitionMesh (isGridPartition_uniformNNRealGrid t N).monotone
            q₀)).trans_lt hN
      simpa using (((hpt.sub (tendsto_const_nhds (x := Φ (Y s ω₀)))).mul_const (φ s ω₀)).abs)
  have hlim_en : Tendsto (fun N ↦ ENNReal.ofReal (∫ ω₀, D N ω₀ ∂P)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hD_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_en
    (fun _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)) fun N ↦ ?_
  simp_rw [heq]
  calc eLpNorm (fun ω₀ ↦ ∫ s in Set.Ioc 0 t, (step N s ω₀ - Φ (Y s ω₀)) * φ s ω₀ ∂nnvolume) 1 P
      ≤ eLpNorm (D N) 1 P := eLpNorm_mono_real (hD_asm N) fun ω₀ ↦ by
        rw [Real.norm_eq_abs, ← Real.norm_eq_abs (∫ _ in Set.Ioc 0 t, _ ∂nnvolume)]
        exact norm_integral_le_integral_norm _
    _ = ENNReal.ofReal (∫ ω₀, D N ω₀ ∂P) := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hD_int N).aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm (hD_int N)]
        congr 1; exact integral_congr_ae (.of_forall fun ω₀ ↦
          Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _))

end Papers.arxiv_2504_12631
