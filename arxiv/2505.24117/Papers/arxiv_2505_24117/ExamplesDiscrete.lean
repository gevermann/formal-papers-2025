module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananya Omanwar, Fady Alajaji, Tamás Linder,
   "Bounds on the Excess Minimum Risk via Generalized Information Divergence Measures",
   arXiv:2505.24117 (v1), https://arxiv.org/abs/2505.24117v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24117.AlphaJSLimits
public import Papers.arxiv_2505_24117.RenyiBound
public import Papers.arxiv_2505_24117.SibsonBound

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Markov-Chain Innovation Helpers and Example 1 (Concatenated $q$-ary Channels)

Shared Markov-chain innovation and divergence-finiteness helpers, together with the complete
formalization of Example 1 from Section 4 of *"Bounds on the Excess Minimum Risk via Generalized
Information Divergence Measures"* (`arXiv:2505.24117v1`) by Ananya Omanwar, Fady Alajaji, and
Tamás Linder: two concatenated $q$-ary symmetric channels under $0$--$1$ loss
(`paper.tex:884–899`). All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_24117.condIndepFun_of_indepFun_pair` — Markov chain $Y \to X \to \varphi(X,
  U)$ when $(Y, X) \perp\!\!\!\perp U$.
* `Papers.arxiv_2505_24117.mutualInfoRV_add_gaussianReal_ne_top`,
  `Papers.arxiv_2505_24117.condRenyiDiv_ne_top_of_mutualInfoRV` — mutual-information and
  conditional-Rényi finiteness helpers.
* `Papers.arxiv_2505_24117.zeroOneLoss`, `Papers.arxiv_2505_24117.qaryNoisePMF`,
  `Papers.arxiv_2505_24117.qaryNoiseMeasure`, `Papers.arxiv_2505_24117.finitePriorMeasure`,
  `Papers.arxiv_2505_24117.qaryConcatMeasure`,
  `Papers.arxiv_2505_24117.example1_qary_concatenated_channels`,
  `Papers.arxiv_2505_24117.example1_concrete_witness` — Example 1 (`paper.tex:884–899`).

## Source correspondence

Corresponds to `paper.tex` Section 4 (`paper.tex:877–899`,
`957–1007`).
-/

public section

namespace Papers.arxiv_2505_24117

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Real BigOperators

/-! ### 1. Markov-Chain Innovation and Divergence-Finiteness Helpers -/

section SharedHelpers

/-- If $(Y, X)$ is independent of an innovation variable $U$ and $Z = \varphi(X, U)$ for a
measurable map $\varphi$, then $Y \perp\!\!\!\perp Z \mid X$. -/
theorem condIndepFun_of_indepFun_pair {Ω 𝒴 𝒳 𝒰 𝓩 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [m𝒴 : MeasurableSpace 𝒴] [m𝒳 : MeasurableSpace 𝒳]
    [m𝒰 : MeasurableSpace 𝒰] [m𝓩 : MeasurableSpace 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → 𝒴} {X : Ω → 𝒳} {U : Ω → 𝒰} {φ : 𝒳 × 𝒰 → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hU : Measurable U) (hφ : Measurable φ)
    (hindep : IndepFun (fun ω ↦ (Y ω, X ω)) U μ) :
    Y ⟂ᵢ[X, hX; μ] (fun ω ↦ φ (X ω, U ω)) := by
  let Z : Ω → 𝓩 := fun ω ↦ φ (X ω, U ω)
  have hZ : Measurable Z := hφ.comp (hX.prodMk hU)
  have hXU : IndepFun X U μ := by
    simpa [Function.comp_def] using hindep.comp measurable_snd measurable_id
  have : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map (fun ω ↦ (Y ω, X ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hY.prodMk hX).aemeasurable).mpr inferInstance
  have hmX : SigmaFinite (μ.trim hX.comap_le) := inferInstance
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hY hZ]
  intro s t hs ht
  let ρ : 𝒳 → ℝ := fun x ↦ ((μ.map U) (Prod.mk x ⁻¹' (φ ⁻¹' t))).toReal
  have hρ_meas : Measurable ρ := (measurable_measure_prodMk_left (hφ ht)).ennreal_toReal
  have hρ_eq : ∀ x : 𝒳, ρ x = ∫ u, t.indicator (fun _ ↦ (1 : ℝ)) (φ (x, u)) ∂(μ.map U) :=
    fun x ↦ by
      have hset : (fun u : 𝒰 ↦ t.indicator (fun _ ↦ (1 : ℝ)) (φ (x, u))) =
          (Prod.mk x ⁻¹' (φ ⁻¹' t)).indicator 1 := by
        ext u; by_cases hu : φ (x, u) ∈ t <;> simp [hu]
      rw [hset, integral_indicator_one ((hφ ht).preimage measurable_prodMk_left), Measure.real]
  have hρ_bdd : ∀ x : 𝒳, ‖ρ x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))).trans_eq
      (by simp)
  have hρX_sm : StronglyMeasurable[m𝒳.comap X] (fun ω ↦ ρ (X ω)) :=
    (hρ_meas.comp (comap_measurable X)).stronglyMeasurable
  have hρX_int : Integrable (fun ω ↦ ρ (X ω)) μ :=
    Integrable.of_bound (hρ_meas.comp hX).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ hρ_bdd (X ω))
  have hZ_ind_int : Integrable ((Z ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator (hZ ht)
  have hY_ind_int : Integrable ((Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator (hY hs)
  have hcondZ : (fun ω ↦ ρ (X ω)) =ᵐ[μ]
      μ[(Z ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | m𝒳.comap X] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hZ_ind_int
      (fun _ _ _ ↦ hρX_int.integrableOn) (fun A hA _ ↦ ?_) hρX_sm.aestronglyMeasurable
    rcases hA with ⟨A₀, hA₀, rfl⟩
    have hmapXU : μ.map (fun ω ↦ (X ω, U ω)) = (μ.map X).prod (μ.map U) :=
      (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hU.aemeasurable).mp hXU
    have hf_int : Integrable (fun xu : 𝒳 × 𝒰 ↦
        (A₀.indicator (fun _ ↦ (1 : ℝ)) xu.1) * t.indicator (fun _ ↦ (1 : ℝ)) (φ xu))
        ((μ.map X).prod (μ.map U)) := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun xu ↦ ?_)
      · exact ((StronglyMeasurable.indicator stronglyMeasurable_const hA₀).comp_measurable
          measurable_fst).mul ((StronglyMeasurable.indicator stronglyMeasurable_const ht
            ).comp_measurable hφ) |>.aestronglyMeasurable
      · rw [norm_mul, Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
          Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        have ha : A₀.indicator (fun _ ↦ (1 : ℝ)) xu.1 ≤ 1 :=
          Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
        have hb : t.indicator (fun _ ↦ (1 : ℝ)) (φ xu) ≤ 1 :=
          Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
        have ha0 : 0 ≤ A₀.indicator (fun _ ↦ (1 : ℝ)) xu.1 :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hb0 : 0 ≤ t.indicator (fun _ ↦ (1 : ℝ)) (φ xu) :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        nlinarith
    calc ∫ ω in X ⁻¹' A₀, ρ (X ω) ∂μ
        = ∫ ω, A₀.indicator (fun _ ↦ (1 : ℝ)) (X ω) * ρ (X ω) ∂μ := by
          rw [← integral_indicator (hX hA₀)]; congr 1; ext ω; by_cases hω : X ω ∈ A₀ <;> simp [hω]
      _ = ∫ x, A₀.indicator (fun _ ↦ (1 : ℝ)) x * ρ x ∂(μ.map X) := by
          rw [← integral_map (f := fun x : 𝒳 ↦ A₀.indicator (fun _ ↦ (1 : ℝ)) x * ρ x)
            hX.aemeasurable (((StronglyMeasurable.indicator stronglyMeasurable_const hA₀).mul
              hρ_meas.stronglyMeasurable).aestronglyMeasurable)]
      _ = ∫ xu, A₀.indicator (fun _ ↦ (1 : ℝ)) xu.1 *
            t.indicator (fun _ ↦ (1 : ℝ)) (φ xu) ∂((μ.map X).prod (μ.map U)) := by
          rw [integral_prod _ hf_int]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [integral_const_mul, ← hρ_eq x]
      _ = ∫ ω, A₀.indicator (fun _ ↦ (1 : ℝ)) (X ω) *
            t.indicator (fun _ ↦ (1 : ℝ)) (φ (X ω, U ω)) ∂μ := by
          rw [← hmapXU] at hf_int ⊢
          rw [integral_map (f := fun xu : 𝒳 × 𝒰 ↦ A₀.indicator (fun _ ↦ (1 : ℝ)) xu.1 *
            t.indicator (fun _ ↦ (1 : ℝ)) (φ xu)) (hX.prodMk hU).aemeasurable
            hf_int.aestronglyMeasurable]
      _ = ∫ ω in X ⁻¹' A₀, (Z ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
          rw [← integral_indicator (hX hA₀)]; congr 1; ext ω
          dsimp only [Z]
          by_cases hω : X ω ∈ A₀ <;> by_cases hωt : φ (X ω, U ω) ∈ t <;> simp [hω, hωt]
  have hY_cond_bdd : ∀ᵐ ω ∂μ,
      ‖μ[(Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | m𝒳.comap X] ω‖ ≤ 1 := by
    have h0 := condExp_nonneg (m := m𝒳.comap X) (μ := μ)
      (f := (Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)))
      (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    have h1 : μ[(Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | m𝒳.comap X] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      (condExp_mono hY_ind_int (integrable_const 1)
        (Eventually.of_forall fun ω ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl)
          (fun _ ↦ zero_le_one (α := ℝ)))).trans
        (EventuallyEq.of_eq (condExp_const hX.comap_le (1 : ℝ))).le
    filter_upwards [h0, h1] with ω hω0 hω1
    rw [Real.norm_of_nonneg hω0]; exact hω1
  have hprod_cond_int : Integrable (fun ω ↦
      μ[(Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | m𝒳.comap X] ω * ρ (X ω)) μ :=
    Integrable.of_bound
      (((stronglyMeasurable_condExp (m := m𝒳.comap X)).mul hρX_sm).mono hX.comap_le
        ).aestronglyMeasurable 1
      (hY_cond_bdd.mono fun ω hω ↦ by
        rw [norm_mul]
        have hρ0 : 0 ≤ ‖ρ (X ω)‖ := norm_nonneg _
        have hρ1 : ‖ρ (X ω)‖ ≤ 1 := hρ_bdd (X ω)
        have hy0 : 0 ≤ ‖μ[(Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | m𝒳.comap X] ω‖ := norm_nonneg _
        nlinarith)
  have hYZ_ind_int : Integrable ((Y ⁻¹' s ∩ Z ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator ((hY hs).inter (hZ ht))
  have hcondYZ : (fun ω ↦
      μ[(Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | m𝒳.comap X] ω * ρ (X ω)) =ᵐ[μ]
      μ[(Y ⁻¹' s ∩ Z ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | m𝒳.comap X] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hYZ_ind_int
      (fun _ _ _ ↦ hprod_cond_int.integrableOn) (fun A hA _ ↦ ?_)
      ((stronglyMeasurable_condExp (m := m𝒳.comap X)).mul hρX_sm).aestronglyMeasurable
    rcases hA with ⟨A₀, hA₀, rfl⟩
    have hmapYXU : μ.map (fun ω ↦ ((Y ω, X ω), U ω)) =
        (μ.map (fun ω ↦ (Y ω, X ω))).prod (μ.map U) :=
      (indepFun_iff_map_prod_eq_prod_map_map (hY.prodMk hX).aemeasurable
        hU.aemeasurable).mp hindep
    have hf_int : Integrable (fun p : (𝒴 × 𝒳) × 𝒰 ↦
        (A₀.indicator (fun _ ↦ (1 : ℝ)) p.1.2 * s.indicator (fun _ ↦ (1 : ℝ)) p.1.1) *
          t.indicator (fun _ ↦ (1 : ℝ)) (φ (p.1.2, p.2)))
        ((μ.map (fun ω ↦ (Y ω, X ω))).prod (μ.map U)) := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun p ↦ ?_)
      · exact ((((StronglyMeasurable.indicator stronglyMeasurable_const hA₀).comp_measurable
          (measurable_snd.comp measurable_fst)).mul
          ((StronglyMeasurable.indicator stronglyMeasurable_const hs).comp_measurable
            (measurable_fst.comp measurable_fst))).mul
          ((StronglyMeasurable.indicator stronglyMeasurable_const ht).comp_measurable
            (hφ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
          ).aestronglyMeasurable
      · rw [norm_mul, norm_mul,
          Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
          Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
          Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        have ha0 : 0 ≤ A₀.indicator (fun _ ↦ (1 : ℝ)) p.1.2 :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have ha1 : A₀.indicator (fun _ ↦ (1 : ℝ)) p.1.2 ≤ 1 :=
          Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
        have hb0 : 0 ≤ s.indicator (fun _ ↦ (1 : ℝ)) p.1.1 :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hb1 : s.indicator (fun _ ↦ (1 : ℝ)) p.1.1 ≤ 1 :=
          Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
        have hc0 : 0 ≤ t.indicator (fun _ ↦ (1 : ℝ)) (φ (p.1.2, p.2)) :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hc1 : t.indicator (fun _ ↦ (1 : ℝ)) (φ (p.1.2, p.2)) ≤ 1 :=
          Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
        have hab0 :
            0 ≤ A₀.indicator (fun _ ↦ (1 : ℝ)) p.1.2 * s.indicator (fun _ ↦ (1 : ℝ)) p.1.1 :=
          mul_nonneg ha0 hb0
        have hab1 :
            A₀.indicator (fun _ ↦ (1 : ℝ)) p.1.2 * s.indicator (fun _ ↦ (1 : ℝ)) p.1.1 ≤ 1 := by
          nlinarith
        nlinarith
    have hYρ_int : Integrable (fun ω ↦
        (Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω * ρ (X ω)) μ :=
      Integrable.of_bound ((StronglyMeasurable.indicator stronglyMeasurable_const (hY hs)).mul
        (hρ_meas.comp hX).stronglyMeasurable).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [norm_mul, Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
          have ha0 : 0 ≤ (Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω :=
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
          have ha1 : (Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 :=
            Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
          have hb0 : 0 ≤ ‖ρ (X ω)‖ := norm_nonneg _
          have hb1 : ‖ρ (X ω)‖ ≤ 1 := hρ_bdd (X ω)
          nlinarith)
    calc ∫ ω in X ⁻¹' A₀,
          μ[(Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | m𝒳.comap X] ω * ρ (X ω) ∂μ
        = ∫ ω in X ⁻¹' A₀, μ[(fun ω' ↦
            (Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω' * ρ (X ω')) | m𝒳.comap X] ω ∂μ := by
          refine setIntegral_congr_ae (hX hA₀) ?_
          filter_upwards [condExp_mul_of_stronglyMeasurable_right hρX_sm hYρ_int hY_ind_int] with
            ω hω _
          exact hω.symm
      _ = ∫ ω in X ⁻¹' A₀, (Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω * ρ (X ω) ∂μ :=
          setIntegral_condExp hX.comap_le hYρ_int (MeasurableSet.preimage hA₀ (comap_measurable X))
      _ = ∫ ω, (A₀.indicator (fun _ ↦ (1 : ℝ)) (X ω) *
            s.indicator (fun _ ↦ (1 : ℝ)) (Y ω)) * ρ (X ω) ∂μ := by
          rw [← integral_indicator (hX hA₀)]; congr 1; ext ω
          by_cases hω : X ω ∈ A₀ <;> by_cases hωs : Y ω ∈ s <;> simp [hω, hωs]
      _ = ∫ yx, (A₀.indicator (fun _ ↦ (1 : ℝ)) yx.2 *
            s.indicator (fun _ ↦ (1 : ℝ)) yx.1) * ρ yx.2 ∂(μ.map (fun ω ↦ (Y ω, X ω))) := by
          rw [← integral_map (f := fun yx : 𝒴 × 𝒳 ↦ (A₀.indicator (fun _ ↦ (1 : ℝ)) yx.2 *
            s.indicator (fun _ ↦ (1 : ℝ)) yx.1) * ρ yx.2) (hY.prodMk hX).aemeasurable
            ((((StronglyMeasurable.indicator stronglyMeasurable_const hA₀).comp_measurable
              measurable_snd).mul ((StronglyMeasurable.indicator stronglyMeasurable_const hs
                ).comp_measurable measurable_fst)).mul
              (hρ_meas.comp measurable_snd).stronglyMeasurable).aestronglyMeasurable]
      _ = ∫ p, (A₀.indicator (fun _ ↦ (1 : ℝ)) p.1.2 * s.indicator (fun _ ↦ (1 : ℝ)) p.1.1) *
            t.indicator (fun _ ↦ (1 : ℝ)) (φ (p.1.2, p.2))
            ∂((μ.map (fun ω ↦ (Y ω, X ω))).prod (μ.map U)) := by
          rw [integral_prod _ hf_int]
          refine integral_congr_ae (Eventually.of_forall fun yx ↦ ?_)
          dsimp only; rw [integral_const_mul, ← hρ_eq yx.2]
      _ = ∫ ω, (A₀.indicator (fun _ ↦ (1 : ℝ)) (X ω) * s.indicator (fun _ ↦ (1 : ℝ)) (Y ω)) *
            t.indicator (fun _ ↦ (1 : ℝ)) (φ (X ω, U ω)) ∂μ := by
          rw [← hmapYXU] at hf_int ⊢
          rw [integral_map (f := fun p : (𝒴 × 𝒳) × 𝒰 ↦
            (A₀.indicator (fun _ ↦ (1 : ℝ)) p.1.2 * s.indicator (fun _ ↦ (1 : ℝ)) p.1.1) *
              t.indicator (fun _ ↦ (1 : ℝ)) (φ (p.1.2, p.2)))
            ((hY.prodMk hX).prodMk hU).aemeasurable hf_int.aestronglyMeasurable]
      _ = ∫ ω in X ⁻¹' A₀, (Y ⁻¹' s ∩ Z ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
          rw [← integral_indicator (hX hA₀)]; congr 1; ext ω
          dsimp only [Z]
          by_cases hωA : X ω ∈ A₀ <;> by_cases hωY : Y ω ∈ s <;>
            by_cases hωZ : φ (X ω, U ω) ∈ t <;> simp [hωA, hωY, hωZ]
  filter_upwards [hcondYZ, hcondZ] with ω h1 h2
  rw [← h1, h2]

/-- Finiteness of $I(U; U + W)$ when $U$ is square-integrable and independent of a nondegenerate
centered Gaussian $W \sim \mathcal{N}(0, v_W)$ ($v_W \ne 0$). -/
theorem mutualInfoRV_add_gaussianReal_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U W : Ω → ℝ}
    (hU : Measurable U) (hW : Measurable W) (hind : IndepFun U W μ)
    (hU_L2 : MemLp id 2 (μ.map U)) {vW : ℝ≥0} (hvW : vW ≠ 0)
    (hW_law : HasLaw W (gaussianReal 0 vW) μ) :
    InformationTheory.mutualInfoRV U (fun ω ↦ U ω + W ω) μ ≠ ⊤ := by
  have hPU : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  let κ : Kernel ℝ ℝ :=
    { toFun := fun u ↦ gaussianReal u vW
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        have hfun : (fun u : ℝ ↦ gaussianReal u vW s) =
            fun u ↦ (gaussianReal 0 vW) (Prod.mk u ⁻¹' (Function.uncurry (· + ·) ⁻¹' s)) := by
          ext u
          rw [← zero_add u, ← gaussianReal_map_const_add u,
            Measure.map_apply (measurable_const_add u) hs]
          congr 1; ext w; simp [zero_add]
        rw [hfun]
        exact measurable_measure_prodMk_left (hs.preimage (measurable_fst.add measurable_snd)) }
  have hκ : IsMarkovKernel κ := ⟨fun u ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal u vW))⟩
  have hjoint : μ.map (fun ω ↦ (U ω, U ω + W ω)) = (μ.map U) ⊗ₘ κ := by
    have hUW : μ.map (fun ω ↦ (U ω, W ω)) = (μ.map U).prod (gaussianReal 0 vW) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hW.aemeasurable).mp hind,
        hW_law.map_eq]
    ext s hs
    have hset : (fun ω ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (U ω, U ω + W ω)) =
        fun ω ↦ ((fun ω ↦ (U ω, U ω + W ω)) ⁻¹' s).indicator 1 ω := by
      ext ω; by_cases hω : (U ω, U ω + W ω) ∈ s <;> simp [hω]
    have hUW_meas : Measurable (fun ω ↦ (U ω, U ω + W ω)) := hU.prodMk (hU.add hW)
    have hlhs : ∫⁻ ω, s.indicator 1 (U ω, U ω + W ω) ∂μ =
        (μ.map (fun ω ↦ (U ω, U ω + W ω))) s := by
      rw [hset, lintegral_indicator_one (hUW_meas hs), Measure.map_apply hUW_meas hs]
    have hlhs2 : ∫⁻ ω, s.indicator 1 (U ω, U ω + W ω) ∂μ =
        ∫⁻ p, s.indicator 1 (p.1, p.1 + p.2) ∂((μ.map U).prod (gaussianReal 0 vW)) := by
      rw [← hUW, lintegral_map (f := fun p : ℝ × ℝ ↦ s.indicator 1 (p.1, p.1 + p.2))
        (measurable_const.indicator
          (hs.preimage (measurable_fst.prodMk (measurable_fst.add measurable_snd))))
        (hU.prodMk hW)]
    rw [← hlhs, hlhs2, Measure.compProd_apply hs,
      lintegral_prod (fun p : ℝ × ℝ ↦ s.indicator 1 (p.1, p.1 + p.2))
        (measurable_const.indicator
          (hs.preimage (measurable_fst.prodMk (measurable_fst.add measurable_snd)))).aemeasurable]
    refine lintegral_congr fun u ↦ ?_
    change ∫⁻ w, s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (u, u + w) ∂(gaussianReal 0 vW) =
      gaussianReal u vW (Prod.mk u ⁻¹' s)
    have hset_u : (fun w : ℝ ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (u, u + w)) =
        fun w ↦ ((fun w : ℝ ↦ u + w) ⁻¹' (Prod.mk u ⁻¹' s)).indicator 1 w := by
      ext w; by_cases hw : (u, u + w) ∈ s <;> simp [hw]
    rw [hset_u,
      lintegral_indicator_one ((measurable_prodMk_left hs).preimage (measurable_const_add u)),
      ← Measure.map_apply (measurable_const_add u) (measurable_prodMk_left hs),
      gaussianReal_map_const_add u, zero_add]
  have hMI_le : InformationTheory.mutualInfoRV U (fun ω ↦ U ω + W ω) μ ≤
      klDiv ((μ.map U) ⊗ₘ κ) ((μ.map U).prod (gaussianReal 0 1)) := by
    rw [InformationTheory.mutualInfoRV_def, hjoint]
    have hfst : ((μ.map U) ⊗ₘ κ).fst = μ.map U := by simp
    have hprod : (μ.map U).prod (gaussianReal 0 1) =
        ((μ.map U) ⊗ₘ κ).fst.prod (gaussianReal 0 1) := by rw [hfst]
    rw [hprod]
    exact InformationTheory.mutualInfo_le_klDiv_fst_prod _ _
  have hkl_top : klDiv ((μ.map U) ⊗ₘ κ) ((μ.map U).prod (gaussianReal 0 1)) < ⊤ := by
    rw [← Measure.compProd_const (μ := μ.map U) (ν := gaussianReal 0 1),
      TauCeti.klDiv_compProd_right]
    simp_rw [Kernel.const_apply]
    have h_eq : (fun u : ℝ ↦ klDiv (κ u) (gaussianReal 0 1)) = fun u ↦
        ENNReal.ofReal (2⁻¹ * (Real.log ((1 : ℝ≥0) / (vW : ℝ)) +
          ((vW : ℝ) + (u - 0) ^ 2) / (1 : ℝ≥0) - 1)) := by
      ext u; exact InformationTheory.klDiv_gaussianReal u 0 hvW one_ne_zero
    rw [h_eq]
    let g : ℝ → ℝ := fun u ↦ 2⁻¹ * (Real.log ((1 : ℝ≥0) / (vW : ℝ)) +
      ((vW : ℝ) + (u - 0) ^ 2) / (1 : ℝ≥0) - 1)
    have hg_int : Integrable g (μ.map U) :=
      (((integrable_const _).add
        (((integrable_const _).add (by simpa using hU_L2.integrable_sq)).div_const _)).sub
          (integrable_const _)).const_mul _
    exact lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _) hg_int.hasFiniteIntegral
  exact (lt_of_le_of_lt hMI_le hkl_top).ne

/-- Finiteness of conditional Rényi divergence of order $\alpha < 1$ from $I(X; Y) < \infty$ along a
Markov chain $Y \to X \to Z$. -/
theorem condRenyiDiv_ne_top_of_mutualInfoRV {Ω 𝒴 𝒳 𝓩 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z) (hmarkov : Y ⟂ᵢ[X, hX; μ] Z)
    {α : ℝ} (hα₁ : α < 1) (hMI_fin : InformationTheory.mutualInfoRV X Y μ ≠ ⊤) :
    InformationTheory.condRenyiDiv (ENNReal.ofReal α)
      (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
      ((condDistrib X Z μ).comap Prod.snd measurable_snd)
      (μ.map (fun ω ↦ (Y ω, Z ω))) ≠ ⊤ := by
  have h1 := (ENNReal.add_lt_top.mp ((mutualInfoRV_add_condKlDiv_eq hY hX hZ hmarkov).symm ▸
    hMI_fin.lt_top)).2
  refine ne_of_lt (lt_of_le_of_lt ?_ h1)
  simp only [InformationTheory.condRenyiDiv_def]
  exact lintegral_mono fun _ ↦ InformationTheory.renyiDiv_mono (ENNReal.ofReal_le_one.mpr hα₁.le)

end SharedHelpers

/-! ### 2. Example 1: Concatenated $q$-ary Symmetric Channels (`paper.tex:884–899`) -/

section Example1

/-- $0$--$1$ loss function $l(y, y') = \mathbf{1}(y \ne y')$ on a finite alphabet `Fin q`. -/
def zeroOneLoss (q : ℕ) (y y' : Fin q) : ℝ := if y = y' then 0 else 1

/-- Definitional unfolding of `zeroOneLoss`. -/
@[simp, grind =]
theorem zeroOneLoss_def (q : ℕ) (y y' : Fin q) :
    zeroOneLoss q y y' = if y = y' then 0 else 1 := (rfl)

/-- Non-negativity of `zeroOneLoss`. -/
theorem zeroOneLoss_nonneg (q : ℕ) (y y' : Fin q) : 0 ≤ zeroOneLoss q y y' := by
  rw [zeroOneLoss_def]; split_ifs <;> norm_num

/-- Upper bound `zeroOneLoss q y y' ≤ 1`. -/
theorem zeroOneLoss_le_one (q : ℕ) (y y' : Fin q) : zeroOneLoss q y y' ≤ 1 := by
  rw [zeroOneLoss_def]; split_ifs <;> norm_num

/-- Joint measurability of `zeroOneLoss`. -/
theorem measurable_zeroOneLoss (q : ℕ) : Measurable (Function.uncurry (zeroOneLoss q)) :=
  measurable_of_countable _

/-- Probability mass function of symmetric $q$-ary channel noise with crossover probability
$\varepsilon \in [0, 1]$ (`paper.tex:886–887`). -/
noncomputable def qaryNoisePMF (q : ℕ) [NeZero q] (hq : 2 ≤ q) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    PMF (Fin q) :=
  PMF.ofFintype
    (fun a : Fin q ↦ if a = 0 then ENNReal.ofReal (1 - ε) else ENNReal.ofReal (ε / ((q : ℝ) - 1)))
    (by
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq
        linarith
      have hcard : (Finset.univ.erase (0 : Fin q)).card = q - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin q)), ite_eq_left rfl]
      have hrest : ∑ a ∈ Finset.univ.erase (0 : Fin q),
          (if a = 0 then ENNReal.ofReal (1 - ε) else ENNReal.ofReal (ε / ((q : ℝ) - 1))) =
          ENNReal.ofReal ε := by
        refine (Finset.sum_congr rfl fun a ha ↦
          ite_eq_right (Finset.ne_of_mem_erase ha)).trans ?_
        rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_sub (by omega), Nat.cast_one,
          mul_div_cancel₀ _ hq1.ne']
      rw [hrest, ← ENNReal.ofReal_add (sub_nonneg.2 hε₁) hε₀, sub_add_cancel, ENNReal.ofReal_one])

/-- Probability measure on `Fin q` induced by `qaryNoisePMF`. -/
noncomputable def qaryNoiseMeasure (q : ℕ) [NeZero q] (hq : 2 ≤ q) (ε : ℝ)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) : Measure (Fin q) :=
  (qaryNoisePMF q hq ε hε₀ hε₁).toMeasure

instance instIsProbabilityMeasureQaryNoise (q : ℕ) [NeZero q] (hq : 2 ≤ q) (ε : ℝ)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) : IsProbabilityMeasure (qaryNoiseMeasure q hq ε hε₀ hε₁) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Singleton evaluation of `qaryNoiseMeasure` at `0`. -/
@[simp]
theorem qaryNoiseMeasure_singleton_zero (q : ℕ) [NeZero q] (hq : 2 ≤ q) (ε : ℝ)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    qaryNoiseMeasure q hq ε hε₀ hε₁ {(0 : Fin q)} = ENNReal.ofReal (1 - ε) := by
  rw [qaryNoiseMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [qaryNoisePMF]

/-- Singleton evaluation of `qaryNoiseMeasure` at nonzero elements `a ≠ 0`. -/
theorem qaryNoiseMeasure_singleton_ne_zero (q : ℕ) [NeZero q] (hq : 2 ≤ q) (ε : ℝ)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (a : Fin q) (ha : a.val ≠ 0) :
    qaryNoiseMeasure q hq ε hε₀ hε₁ {a} = ENNReal.ofReal (ε / ((q : ℝ) - 1)) := by
  have ha0 : a ≠ (0 : Fin q) := fun h ↦ ha (by simp [h])
  rw [qaryNoiseMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [qaryNoisePMF, ha0]

/-- Probability measure on `Fin q` induced by a probability vector
$p : \mathrm{Fin}\,q \to \mathbb{R}$. -/
noncomputable def finitePriorMeasure {q : ℕ} (p : Fin q → ℝ) (hp₀ : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) : Measure (Fin q) :=
  (PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hp₀ i, hp₁, ENNReal.ofReal_one])).toMeasure

instance instIsProbabilityMeasureFinitePrior {q : ℕ} (p : Fin q → ℝ) (hp₀ : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) : IsProbabilityMeasure (finitePriorMeasure p hp₀ hp₁) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Product probability measure on `Fin 3 → Fin q` for the concatenated $q$-ary symmetric
channels $(Y, U_1, U_2)$ (`paper.tex:884–891`). -/
noncomputable def qaryConcatMeasure (q : ℕ) [NeZero q] (hq : 2 ≤ q) (p : Fin q → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (ε₁ ε₂ : ℝ) (hε₁₀ : 0 ≤ ε₁) (hε₁₁ : ε₁ ≤ 1)
    (hε₂₀ : 0 ≤ ε₂) (hε₂₁ : ε₂ ≤ 1) : Measure (Fin 3 → Fin q) :=
  Measure.pi ![finitePriorMeasure p hp₀ hp₁, qaryNoiseMeasure q hq ε₁ hε₁₀ hε₁₁,
    qaryNoiseMeasure q hq ε₂ hε₂₀ hε₂₁]

instance instIsProbabilityMeasureQaryConcat (q : ℕ) [NeZero q] (hq : 2 ≤ q) (p : Fin q → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (ε₁ ε₂ : ℝ) (hε₁₀ : 0 ≤ ε₁) (hε₁₁ : ε₁ ≤ 1)
    (hε₂₀ : 0 ≤ ε₂) (hε₂₁ : ε₂ ≤ 1) :
    IsProbabilityMeasure (qaryConcatMeasure q hq p hp₀ hp₁ ε₁ ε₂ hε₁₀ hε₁₁ hε₂₀ hε₂₁) := by
  let ν : Fin 3 → Measure (Fin q) :=
    ![finitePriorMeasure p hp₀ hp₁, qaryNoiseMeasure q hq ε₁ hε₁₀ hε₁₁,
      qaryNoiseMeasure q hq ε₂ hε₂₀ hε₂₁]
  have hν : ∀ i : Fin 3, IsProbabilityMeasure (ν i) := fun i ↦ by
    fin_cases i
    · exact instIsProbabilityMeasureFinitePrior p hp₀ hp₁
    · exact instIsProbabilityMeasureQaryNoise q hq ε₁ hε₁₀ hε₁₁
    · exact instIsProbabilityMeasureQaryNoise q hq ε₂ hε₂₀ hε₂₁
  exact @Measure.pi.instIsProbabilityMeasure (Fin 3) (fun _ ↦ Fin q) inferInstance inferInstance
    ν hν

/-- Example 1 (`paper.tex:884–899`): for two concatenated $q$-ary symmetric channels with
$X = (Y + U_1) \bmod q$ and $Z = (X + U_2) \bmod q$ under $0$--$1$ loss, the Markov chain
$Y \to X \to Z$ holds, an optimal estimator exists, all divergence finiteness conditions hold
automatically, and the Rényi, $\alpha$-Jensen–Shannon, Sibson, and mutual-information excess
minimum risk bounds all hold jointly for all $\alpha \in (0, 1)$. -/
theorem example1_qary_concatenated_channels (q : ℕ) [NeZero q] (hq : 2 ≤ q) (p : Fin q → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    {ε₁ ε₂ : ℝ} (hε₁₀ : 0 < ε₁) (hε₁₁ : ε₁ < 1) (hε₂₀ : 0 < ε₂) (hε₂₁ : ε₂ < 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let μ := qaryConcatMeasure q hq p hp₀ hp₁ ε₁ ε₂ hε₁₀.le hε₁₁.le hε₂₀.le hε₂₁.le
    let Y : (Fin 3 → Fin q) → Fin q := fun ω ↦ ω 0
    let U₁ : (Fin 3 → Fin q) → Fin q := fun ω ↦ ω 1
    let U₂ : (Fin 3 → Fin q) → Fin q := fun ω ↦ ω 2
    let X : (Fin 3 → Fin q) → Fin q := fun ω ↦ Y ω + U₁ ω
    let Z : (Fin 3 → Fin q) → Fin q := fun ω ↦ X ω + U₂ ω
    have hX : Measurable X := measurable_of_countable _
    IsProbabilityMeasure μ ∧
      (∀ ω, Z ω = Y ω + U₁ ω + U₂ ω) ∧
      iIndepFun (fun i ω ↦ ω i) μ ∧
      Y ⟂ᵢ[X, hX; μ] Z ∧
      (∃ f : Fin q → Fin q, IsOptimalEstimator (zeroOneLoss q) Y X μ f) ∧
      0 ≤ excessMinRisk (zeroOneLoss q) Y X Z μ ∧
      excessMinRisk (zeroOneLoss q) Y X Z μ ≤
        (1 / √2) * √((InformationTheory.condRenyiDiv (ENNReal.ofReal α)
          (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
          ((condDistrib X Z μ).comap Prod.snd measurable_snd)
          (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal / α) ∧
      excessMinRisk (zeroOneLoss q) Y X Z μ ≤
        (1 / √2) * √((condAlphaJensenShannonDiv α
          (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ)
          (condDistrib Y Z μ ×ₖ condDistrib X Z μ) (μ.map Z)).toReal / (α * (1 - α))) ∧
      excessMinRisk (zeroOneLoss q) Y X Z μ ≤
        (1 / √2) * √(((4 - 3 * α) / α) *
          ∫ z, (sibsonJointInfo (ENNReal.ofReal α)
            (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z)).toReal ∂(μ.map Z)) ∧
      excessMinRisk (zeroOneLoss q) Y X Z μ ≤
        (1 / √2) * √((InformationTheory.mutualInfoRV X Y μ).toReal -
          (InformationTheory.mutualInfoRV Z Y μ).toReal) := by
  intro μ Y U₁ U₂ X Z hX
  let ν : Fin 3 → Measure (Fin q) :=
    ![finitePriorMeasure p hp₀ hp₁, qaryNoiseMeasure q hq ε₁ hε₁₀.le hε₁₁.le,
      qaryNoiseMeasure q hq ε₂ hε₂₀.le hε₂₁.le]
  have hν_prob : ∀ i : Fin 3, IsProbabilityMeasure (ν i) := fun i ↦ by
    fin_cases i
    · exact instIsProbabilityMeasureFinitePrior p hp₀ hp₁
    · exact instIsProbabilityMeasureQaryNoise q hq ε₁ hε₁₀.le hε₁₁.le
    · exact instIsProbabilityMeasureQaryNoise q hq ε₂ hε₂₀.le hε₂₁.le
  have hμ_prob : IsProbabilityMeasure μ :=
    instIsProbabilityMeasureQaryConcat q hq p hp₀ hp₁ ε₁ ε₂ hε₁₀.le hε₁₁.le hε₂₀.le hε₂₁.le
  have hY : Measurable Y := measurable_of_countable _
  have hU₂ : Measurable U₂ := measurable_of_countable _
  have hZ : Measurable Z := measurable_of_countable _
  have hindep_all : iIndepFun (fun i ω ↦ ω i) μ := by
    change iIndepFun (fun i ω ↦ ω i) (Measure.pi ν)
    exact @iIndepFun_pi (Fin 3) inferInstance (fun _ ↦ Fin q) inferInstance ν hν_prob
      (fun _ ↦ Fin q) inferInstance (fun _ x ↦ x) fun _ ↦ aemeasurable_id
  have hindep_01_2 : IndepFun (fun ω ↦ (ω 0, ω 1)) (fun ω ↦ ω 2) μ :=
    hindep_all.indepFun_prodMk (fun _ ↦ measurable_pi_apply _) 0 1 2 (by decide) (by decide)
  have hindep_YX_U2 : IndepFun (fun ω ↦ (Y ω, X ω)) U₂ μ := by
    have hcomp : (fun ω ↦ (Y ω, X ω)) = (fun p : Fin q × Fin q ↦ (p.1, p.1 + p.2)) ∘
        (fun ω ↦ (ω 0, ω 1)) := rfl
    rw [hcomp]
    exact hindep_01_2.comp (measurable_of_countable _) measurable_id
  have hmarkov : Y ⟂ᵢ[X, hX; μ] Z :=
    condIndepFun_of_indepFun_pair (φ := fun p : Fin q × Fin q ↦ p.1 + p.2)
      hY hX hU₂ (measurable_of_countable _) hindep_YX_U2
  have hopt : ∃ f : Fin q → Fin q, IsOptimalEstimator (zeroOneLoss q) Y X μ f := by
    obtain ⟨f, _, hf_min⟩ := (Finset.univ : Finset (Fin q → Fin q)).exists_min_image
      (fun g ↦ expectedRisk (zeroOneLoss q) Y X g μ) ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
    refine ⟨f, isOptimalEstimator_iff.mpr ⟨measurable_of_countable _, le_antisymm ?_
      (minExpectedRisk_le_of_measurable (measurable_of_countable _))⟩⟩
    rw [minExpectedRisk_def]
    exact le_iInf₂ fun g _ ↦ hf_min g (Finset.mem_univ g)
  have hMI_fin : InformationTheory.mutualInfoRV X Y μ ≠ ⊤ :=
    InformationTheory.mutualInfoRV_ne_top_of_fintype X Y μ
  have hRenyi_fin : InformationTheory.condRenyiDiv (ENNReal.ofReal α)
      (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
      ((condDistrib X Z μ).comap Prod.snd measurable_snd)
      (μ.map (fun ω ↦ (Y ω, Z ω))) ≠ ⊤ :=
    condRenyiDiv_ne_top_of_mutualInfoRV hY hX hZ hmarkov hα₁ hMI_fin
  have hSib_fin : ∫⁻ z, sibsonJointInfo (ENNReal.ofReal α)
      (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z) ∂(μ.map Z) ≠ ⊤ := by
    rw [lintegral_fintype]
    refine (ENNReal.sum_lt_top.mpr fun z _ ↦ ?_).ne
    let Pz := condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z
    have hSib_z : sibsonJointInfo (ENNReal.ofReal α) Pz < ⊤ := by
      refine lt_of_le_of_lt (sibsonJointInfo_le_of_isProbabilityMeasure _ Pz Pz.fst) ?_
      refine lt_of_le_of_lt (InformationTheory.renyiDiv_mono (ENNReal.ofReal_le_one.mpr hα₁.le)) ?_
      dsimp only
      rw [InformationTheory.renyiDiv_one, ← InformationTheory.mutualInfo_def]
      exact (InformationTheory.mutualInfo_ne_top_of_fintype Pz).lt_top
    exact ENNReal.mul_lt_top hSib_z (measure_lt_top _ _)
  have hZ_fin : minExpectedRisk (zeroOneLoss q) Y Z μ ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt
      (minExpectedRisk_le_of_measurable (f := fun _ ↦ ⟨0, by omega⟩) measurable_const) ?_)
    rw [expectedRisk_def]
    calc ∫⁻ ω, ENNReal.ofReal (zeroOneLoss q (Y ω) ⟨0, by omega⟩) ∂μ
        ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun ω ↦
          ENNReal.ofReal_le_one.mpr (zeroOneLoss_le_one q _ _)
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  refine ⟨hμ_prob, fun ω ↦ rfl, hindep_all, hmarkov, hopt,
    excessMinRisk_nonneg hY hX hZ (measurable_zeroOneLoss q) hmarkov hZ_fin,
    excessMinRisk_le_renyi_of_bounded hY hX hZ (measurable_zeroOneLoss q)
      (zeroOneLoss_nonneg q) (zeroOneLoss_le_one q) hα₀ hα₁ hRenyi_fin,
    excessMinRisk_le_alphaJS_of_bounded hY hX hZ (measurable_zeroOneLoss q)
      (zeroOneLoss_nonneg q) (zeroOneLoss_le_one q) hmarkov hα₀ hα₁,
    excessMinRisk_le_sibson_of_bounded hY hX hZ (measurable_zeroOneLoss q)
      (zeroOneLoss_nonneg q) (zeroOneLoss_le_one q) hmarkov hα₀ hα₁ hSib_fin,
    excessMinRisk_le_mutualInfoRV_of_bounded hY hX hZ (measurable_zeroOneLoss q)
      (zeroOneLoss_nonneg q) (zeroOneLoss_le_one q) hmarkov hMI_fin⟩

/-- Concrete joint inhabitation for Example 1 (`paper.tex:895, 962, 969, 978, 1005`) with
$\epsilon_1 = 0.15$, $\epsilon_2 = 0.05$, $\alpha = 1/2$, and $q \in \{2, 3, 5\}$. -/
theorem example1_concrete_witness :
    let p2 : Fin 2 → ℝ := ![3 / 10, 7 / 10]
    let p3 : Fin 3 → ℝ := ![2 / 5, 1 / 5, 2 / 5]
    let p5 : Fin 5 → ℝ := ![1 / 4, 1 / 10, 2 / 5, 3 / 20, 1 / 10]
    let μ2 := qaryConcatMeasure 2 (by norm_num) p2
      (fun i ↦ by dsimp [p2]; fin_cases i <;> norm_num)
      (by simp [p2, Fin.sum_univ_succ]; norm_num)
      (3 / 20) (1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let μ3 := qaryConcatMeasure 3 (by norm_num) p3
      (fun i ↦ by dsimp [p3]; fin_cases i <;> norm_num)
      (by simp [p3, Fin.sum_univ_succ]; norm_num)
      (3 / 20) (1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let μ5 := qaryConcatMeasure 5 (by norm_num) p5
      (fun i ↦ by dsimp [p5]; fin_cases i <;> norm_num)
      (by simp [p5, Fin.sum_univ_succ]; norm_num)
      (3 / 20) (1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (∃ f2 : Fin 2 → Fin 2, IsOptimalEstimator (zeroOneLoss 2)
      (fun ω ↦ ω 0) (fun ω ↦ ω 0 + ω 1) μ2 f2) ∧
    (∃ f3 : Fin 3 → Fin 3, IsOptimalEstimator (zeroOneLoss 3)
      (fun ω ↦ ω 0) (fun ω ↦ ω 0 + ω 1) μ3 f3) ∧
    (∃ f5 : Fin 5 → Fin 5, IsOptimalEstimator (zeroOneLoss 5)
      (fun ω ↦ ω 0) (fun ω ↦ ω 0 + ω 1) μ5 f5) ∧
    0 ≤ excessMinRisk (zeroOneLoss 2) (fun ω ↦ ω 0) (fun ω ↦ ω 0 + ω 1)
      (fun ω ↦ ω 0 + ω 1 + ω 2) μ2 ∧
    excessMinRisk (zeroOneLoss 2) (fun ω ↦ ω 0) (fun ω ↦ ω 0 + ω 1)
      (fun ω ↦ ω 0 + ω 1 + ω 2) μ2 ≤
      (1 / √2) * √((condAlphaJensenShannonDiv (1 / 2)
        (condDistrib (fun ω ↦ (ω 0, ω 0 + ω 1)) (fun ω ↦ ω 0 + ω 1 + ω 2) μ2)
        (condDistrib (fun ω ↦ ω 0) (fun ω ↦ ω 0 + ω 1 + ω 2) μ2 ×ₖ
          condDistrib (fun ω ↦ ω 0 + ω 1) (fun ω ↦ ω 0 + ω 1 + ω 2) μ2)
        (μ2.map (fun ω ↦ ω 0 + ω 1 + ω 2))).toReal / ((1 / 2) * (1 - 1 / 2))) := by
  have h2 := example1_qary_concatenated_channels 2 (by norm_num) ![3 / 10, 7 / 10]
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_succ])
    (ε₁ := 3 / 20) (ε₂ := 1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (α := 1 / 2) (by norm_num) (by norm_num)
  have h3 := example1_qary_concatenated_channels 3 (by norm_num) ![2 / 5, 1 / 5, 2 / 5]
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_succ])
    (ε₁ := 3 / 20) (ε₂ := 1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (α := 1 / 2) (by norm_num) (by norm_num)
  have h5 := example1_qary_concatenated_channels 5 (by norm_num)
    ![1 / 4, 1 / 10, 2 / 5, 3 / 20, 1 / 10]
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_succ])
    (ε₁ := 3 / 20) (ε₂ := 1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (α := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨h2.2.2.2.2.1, h3.2.2.2.2.1, h5.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1⟩

end Example1

end Papers.arxiv_2505_24117
