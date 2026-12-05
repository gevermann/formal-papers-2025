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

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2505_24117.AlphaJSBound

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Endpoint Limits and Reverse-KL Regimes for Skewed α-Jensen–Shannon Bounds

Formalization of the $\alpha \to 0^+$ and $\alpha \to 1^-$ limit regimes for conditional skewed
$\alpha$-Jensen–Shannon divergence, Markov-chain mutual-information specialization, conditional
reverse-KL upper bound, and Lautum information definition for *"Bounds on the Excess Minimum Risk
via Generalized Information Divergence Measures"* (`arXiv:2505.24117v1`) by Ananya Omanwar, Fady
Alajaji, and Tamás Linder. All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_24117.lautumInfo`,
  `Papers.arxiv_2505_24117.lautumInfo_def` — Lautum information
  $L(U; V) = D_{\mathrm{KL}}(P_U P_V \Vert P_{U,V})$.
* `Papers.arxiv_2505_24117.tendsto_condAlphaJensenShannonDiv_div_nhdsGT_zero`,
  `Papers.arxiv_2505_24117.tendsto_condAlphaJensenShannonDiv_div_nhdsLT_one` — normalized limit
  regimes $\alpha \to 0^+$ and $\alpha \to 1^-$ of conditional skewed $\alpha$-Jensen–Shannon
  divergence.
* `Papers.arxiv_2505_24117.condKlDiv_add_mutualInfoRV_eq_of_condIndepFun`,
  `Papers.arxiv_2505_24117.toReal_condKlDiv_eq_mutualInfoRV_sub_of_condIndepFun`,
  `Papers.arxiv_2505_24117.excessMinRisk_le_mutualInfoRV_sub` — Markov-chain chain-rule identity
  and mutual-information limit bound.
* `Papers.arxiv_2505_24117.abs_excessMinRisk_le_condRevKlDiv`,
  `Papers.arxiv_2505_24117.excessMinRisk_le_condRevKlDiv` — conditional reverse-KL excess
  minimum risk bounds in the $\alpha \to 1^-$ regime.

## Source correspondence

Corresponds to `paper.tex` Remark `\label{RemAJS1}` and display
`\label{MIBCJS}` (`paper.tex:581–598`).

## Formalization Notes

Taking $\alpha \to 1^-$ in `\label{RemAJS1}` (`paper.tex:590–596`) validly yields the conditional
reverse-KL bound $\sqrt{2\mathbb{E}[\sigma^2(Y)] D_{\mathrm{KL}}(P_{Y\mid Z} P_{X\mid Z} \Vert
P_{Y,X\mid Z} \mid P_Z)}$ (`excessMinRisk_le_condRevKlDiv`). However, the subsequent displayed
identity $D_{\mathrm{KL}}(P_{Y\mid Z} P_{X\mid Z} \Vert P_{Y,X\mid Z} \mid P_Z) = L(X; Y) -
L(Z; Y)$ does not hold in general for Markov chains $Y \to X \to Z$ (see
`Papers.arxiv_2505_24117.exists_markov_lautum_chain_rule_counterexample`).
-/

public section

namespace Papers.arxiv_2505_24117

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

private lemma integrable_integral_of_compProd' {𝒰 𝒱 : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    {μ : Measure 𝒰} [SFinite μ] {κ : Kernel 𝒰 𝒱} [IsSFiniteKernel κ]
    {f : 𝒰 × 𝒱 → ℝ} (hf : Integrable f (μ ⊗ₘ κ)) :
    Integrable (fun u ↦ ∫ v, f (u, v) ∂κ u) μ := by
  rw [Measure.compProd] at hf; simpa using hf.integral_compProd

private lemma integral_sqrt_mul_le_sqrt_mul_sqrt' {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {a b : 𝒳 → ℝ}
    (ha₀ : ∀ᵐ x ∂μ, 0 ≤ a x) (hb₀ : ∀ᵐ x ∂μ, 0 ≤ b x)
    (ha_int : Integrable a μ) (hb_int : Integrable b μ) :
    Integrable (fun x ↦ √(a x * b x)) μ ∧
      ∫ x, √(a x * b x) ∂μ ≤ √((∫ x, a x ∂μ) * (∫ x, b x ∂μ)) := by
  have ha_sq : (fun x ↦ (√(a x)) ^ 2) =ᵐ[μ] a := ha₀.mono fun _ hx ↦ Real.sq_sqrt hx
  have hb_sq : (fun x ↦ (√(b x)) ^ 2) =ᵐ[μ] b := hb₀.mono fun _ hx ↦ Real.sq_sqrt hx
  have ha_L2 : MemLp (fun x ↦ √(a x)) 2 μ :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable ha_int.aestronglyMeasurable)).2
      (ha_int.congr ha_sq.symm)
  have hb_L2 : MemLp (fun x ↦ √(b x)) 2 μ :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hb_int.aestronglyMeasurable)).2
      (hb_int.congr hb_sq.symm)
  have hmul_eq : (fun x ↦ √(a x) * √(b x)) =ᵐ[μ] fun x ↦ √(a x * b x) :=
    ha₀.mono fun _ hx ↦ (Real.sqrt_mul hx _).symm
  refine ⟨(ha_L2.integrable_mul hb_L2).congr hmul_eq, ?_⟩
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ha_L2 hb_L2
  rw [integral_congr_ae hmul_eq, integral_congr_ae ha_sq, integral_congr_ae hb_sq] at hcs
  simpa [Real.sqrt_sq (integral_nonneg fun x ↦ Real.sqrt_nonneg (a x * b x))] using
    Real.sqrt_le_sqrt hcs

/-- Lautum information $L(U; V) = D_{\mathrm{KL}}(P_U P_V \Vert P_{U,V})$, defined as the reverse
Kullback–Leibler divergence from the product of marginals to the joint distribution. -/
noncomputable def lautumInfo {Ω 𝒰 𝒱 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (U : Ω → 𝒰) (V : Ω → 𝒱) (μ : Measure Ω) : ℝ≥0∞ :=
  klDiv ((μ.map U).prod (μ.map V)) (μ.map (fun ω ↦ (U ω, V ω)))

/-- Definitional unfolding of `lautumInfo`. -/
theorem lautumInfo_def {Ω 𝒰 𝒱 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (U : Ω → 𝒰) (V : Ω → 𝒱) (μ : Measure Ω) :
    lautumInfo U V μ = klDiv ((μ.map U).prod (μ.map V)) (μ.map (fun ω ↦ (U ω, V ω))) := (rfl)

/-- Small-skewness limit ($\alpha \to 0^+$) of normalized conditional skewed
$\alpha$-Jensen–Shannon divergence to conditional Kullback–Leibler divergence. -/
theorem tendsto_condAlphaJensenShannonDiv_div_nhdsGT_zero {𝓩 𝒲 : Type*}
    [MeasurableSpace 𝓩] [MeasurableSpace 𝒲] [MeasurableSpace.CountableOrCountablyGenerated 𝓩 𝒲]
    {μ : Measure 𝓩} [IsFiniteMeasure μ] {κ η : Kernel 𝓩 𝒲} [IsMarkovKernel κ] [IsMarkovKernel η]
    (hkl : (∫⁻ z, klDiv (κ z) (η z) ∂μ) ≠ ⊤) :
    Filter.Tendsto (fun α : ℝ ↦ (condAlphaJensenShannonDiv α κ η μ).toReal / (α * (1 - α)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫⁻ z, klDiv (κ z) (η z) ∂μ).toReal) := by
  have hkl' : klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≠ ⊤ := by rwa [TauCeti.klDiv_compProd_right]
  have h0 := tendsto_toReal_alphaJensenShannonDiv_div_nhdsGT_zero hkl'
  simp_rw [alphaJensenShannonDiv_compProd_eq_cond, TauCeti.klDiv_compProd_right] at h0
  have h1 : Filter.Tendsto (fun α : ℝ ↦ 1 - α) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub continuous_id.continuousAt).mono_left
      nhdsWithin_le_nhds
  have hdiv := h0.div h1 (by norm_num)
  simp only [sub_zero, div_one] at hdiv
  exact hdiv.congr fun α ↦ by simp only [Pi.div_apply, div_div]

/-- Large-skewness limit ($\alpha \to 1^-$) of normalized conditional skewed
$\alpha$-Jensen–Shannon divergence to conditional reverse Kullback–Leibler divergence. -/
theorem tendsto_condAlphaJensenShannonDiv_div_nhdsLT_one {𝓩 𝒲 : Type*}
    [MeasurableSpace 𝓩] [MeasurableSpace 𝒲] [MeasurableSpace.CountableOrCountablyGenerated 𝓩 𝒲]
    {μ : Measure 𝓩} [IsFiniteMeasure μ] {κ η : Kernel 𝓩 𝒲} [IsMarkovKernel κ] [IsMarkovKernel η]
    (hkl : (∫⁻ z, klDiv (η z) (κ z) ∂μ) ≠ ⊤) :
    Filter.Tendsto (fun α : ℝ ↦ (condAlphaJensenShannonDiv α κ η μ).toReal / (α * (1 - α)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (∫⁻ z, klDiv (η z) (κ z) ∂μ).toReal) := by
  have hmap : Filter.Tendsto (fun α : ℝ ↦ 1 - α)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, eventually_nhdsWithin_of_forall fun α hα ↦ sub_pos.2 hα⟩
    have h1 : Filter.Tendsto (fun α : ℝ ↦ 1 - α) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - 1)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub continuous_id.continuousAt).mono_left
        nhdsWithin_le_nhds
    simpa only [sub_self] using h1
  exact ((tendsto_condAlphaJensenShannonDiv_div_nhdsGT_zero (κ := η) (η := κ) hkl).comp
    hmap).congr fun α ↦ by
      simp only [Function.comp_apply, condAlphaJensenShannonDiv_symm, sub_sub_cancel, mul_comm]

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfoRV_prod_eq_of_condIndepFun {Ω 𝒴 𝒳 𝓩 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z) (hmarkov : Y ⟂ᵢ[X, hX; μ] Z) :
    mutualInfoRV (fun ω ↦ (X ω, Z ω)) Y μ = mutualInfoRV X Y μ := by
  have : IsProbabilityMeasure (μ.map X) := ⟨by rw [Measure.map_apply hX .univ]; simp⟩
  have : IsProbabilityMeasure (μ.map Y) := ⟨by rw [Measure.map_apply hY .univ]; simp⟩
  have : IsProbabilityMeasure (μ.map (fun ω ↦ (X ω, Y ω))) :=
    ⟨by rw [Measure.map_apply (hX.prodMk hY) .univ]; simp⟩
  let κZ_X : Kernel 𝒳 𝓩 := condDistrib Z X μ
  have hae : condDistrib Z (fun ω ↦ (X ω, Y ω)) μ =ᵐ[μ.map (fun ω ↦ (X ω, Y ω))]
      κZ_X.prodMkRight 𝒴 :=
    (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hZ hY hX).mp hmarkov
  let e : (𝒳 × 𝓩) × 𝒴 ≃ᵐ (𝒳 × 𝒴) × 𝓩 :=
    { toFun := fun p ↦ ((p.1.1, p.2), p.1.2)
      invFun := fun p ↦ ((p.1.1, p.2), p.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      measurable_toFun :=
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst)
      measurable_invFun :=
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst) }
  have h_lhs : (μ.map (fun ω ↦ ((X ω, Z ω), Y ω))).map e =
      (μ.map (fun ω ↦ (X ω, Y ω))) ⊗ₘ (κZ_X.prodMkRight 𝒴) := by
    rw [Measure.map_map e.measurable ((hX.prodMk hZ).prodMk hY),
      show e ∘ (fun ω ↦ ((X ω, Z ω), Y ω)) = fun ω ↦ ((X ω, Y ω), Z ω) from rfl,
      ← compProd_map_condDistrib (hX.prodMk hY).aemeasurable hZ.aemeasurable]
    exact Measure.compProd_congr hae
  have h_rhs : (((μ.map (fun ω ↦ (X ω, Z ω)))).prod (μ.map Y)).map e =
      ((μ.map X).prod (μ.map Y)) ⊗ₘ (κZ_X.prodMkRight 𝒴) := by
    refine Measure.ext_prod₃_iff'.mpr fun {s} {t} {u} hs ht hu ↦ ?_
    rw [Measure.map_apply e.measurable ((hs.prod ht).prod hu),
      show e ⁻¹' ((s ×ˢ t) ×ˢ u) = (s ×ˢ u) ×ˢ t by ext ⟨⟨_, _⟩, _⟩; simp [e]; tauto,
      Measure.prod_prod, ← compProd_map_condDistrib hX.aemeasurable hZ.aemeasurable,
      Measure.compProd_apply_prod hs hu, Measure.compProd_apply_prod (hs.prod ht) hu,
      setLIntegral_prod (fun xy ↦ κZ_X.prodMkRight 𝒴 xy u)
        ((Kernel.measurable_coe _ hu).aemeasurable)]
    have h_inner : ∀ x : 𝒳, ∫⁻ (_ : 𝒴) in t, κZ_X x u ∂(μ.map Y) = κZ_X x u * (μ.map Y) t :=
      fun x ↦ by rw [MeasureTheory.setLIntegral_const]
    simp_rw [Kernel.prodMkRight_apply, h_inner,
      lintegral_mul_const _ (Kernel.measurable_coe _ hu), Measure.map_apply hY ht]; rfl
  rw [mutualInfoRV_def, mutualInfo_def, mutualInfoRV_def, mutualInfo_def,
    Measure.fst_map_prodMk (hX.prodMk hZ) hY, Measure.snd_map_prodMk (hX.prodMk hZ) hY,
    Measure.fst_map_prodMk hX hY, Measure.snd_map_prodMk hX hY,
    ← klDiv_map_measurableEquiv _ _ e, h_lhs, h_rhs, klDiv_compProd_left]

/-- Chain-rule identity $D_{\mathrm{KL}}(P_{Y,X \mid Z} \Vert P_{Y \mid Z} P_{X \mid Z} \mid
P_Z) + I(Z; Y) = I(X; Y)$ for a Markov chain $Y \to X \to Z$. -/
theorem condKlDiv_add_mutualInfoRV_eq_of_condIndepFun {Ω 𝒴 𝒳 𝓩 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z) (hmarkov : Y ⟂ᵢ[X, hX; μ] Z) :
    (∫⁻ z, klDiv (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z)
        ((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) ∂(μ.map Z)) +
      mutualInfoRV Z Y μ = mutualInfoRV X Y μ := by
  have : IsProbabilityMeasure (μ.map Z) := ⟨by rw [Measure.map_apply hZ .univ]; simp⟩
  have : IsProbabilityMeasure (μ.map Y) := ⟨by rw [Measure.map_apply hY .univ]; simp⟩
  have : IsProbabilityMeasure (μ.map (fun ω ↦ (Z ω, Y ω))) :=
    ⟨by rw [Measure.map_apply (hZ.prodMk hY) .univ]; simp⟩
  let κX_ZY : Kernel (𝓩 × 𝒴) 𝒳 := condDistrib X (fun ω ↦ (Z ω, Y ω)) μ
  let ηX_Z : Kernel (𝓩 × 𝒴) 𝒳 := (condDistrib X Z μ).comap Prod.fst measurable_fst
  let e : (𝓩 × 𝒴) × 𝒳 ≃ᵐ (𝒳 × 𝓩) × 𝒴 :=
    { toFun := fun p ↦ ((p.2, p.1.1), p.1.2)
      invFun := fun p ↦ ((p.1.2, p.2), p.1.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      measurable_toFun :=
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)
      measurable_invFun :=
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_fst.comp measurable_fst) }
  have h_lhs_map : ((μ.map (fun ω ↦ (Z ω, Y ω))) ⊗ₘ κX_ZY).map e =
      μ.map (fun ω ↦ ((X ω, Z ω), Y ω)) := by
    rw [compProd_map_condDistrib (hZ.prodMk hY).aemeasurable hX.aemeasurable,
      Measure.map_map e.measurable ((hZ.prodMk hY).prodMk hX)]; rfl
  have h_rhs_map : (((μ.map Z).prod (μ.map Y)) ⊗ₘ ηX_Z).map e =
      (μ.map (fun ω ↦ (X ω, Z ω))).prod (μ.map Y) := by
    refine Measure.ext_prod₃_iff'.mpr fun {s} {u} {t} hs hu ht ↦ ?_
    rw [Measure.map_apply e.measurable ((hs.prod hu).prod ht),
      show e ⁻¹' ((s ×ˢ u) ×ˢ t) = (u ×ˢ t) ×ˢ s by ext ⟨⟨_, _⟩, _⟩; simp [e]; tauto,
      Measure.compProd_apply_prod (hu.prod ht) hs,
      setLIntegral_prod (fun zy ↦ ηX_Z zy s) ((Kernel.measurable_coe _ hs).aemeasurable)]
    dsimp only [ηX_Z]
    have h_inner : ∀ z : 𝓩,
        ∫⁻ (_ : 𝒴) in t, condDistrib X Z μ z s ∂(μ.map Y) = condDistrib X Z μ z s * (μ.map Y) t :=
      fun z ↦ by rw [MeasureTheory.setLIntegral_const]
    simp_rw [Kernel.comap_apply, h_inner]
    rw [lintegral_mul_const _ (Kernel.measurable_coe _ hs)]
    have h_xz : (μ.map (fun ω ↦ (X ω, Z ω))) (s ×ˢ u) =
        ∫⁻ z in u, condDistrib X Z μ z s ∂(μ.map Z) := by
      rw [← Measure.compProd_apply_prod hu hs,
        compProd_map_condDistrib hZ.aemeasurable hX.aemeasurable,
        Measure.map_apply (hZ.prodMk hX) (hu.prod hs),
        Measure.map_apply (hX.prodMk hZ) (hs.prod hu)]
      congr 1; ext ω; simp [and_comm]
    rw [Measure.prod_prod, h_xz, Measure.map_apply hY ht]
  have h_cond : (∫⁻ z, klDiv (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z)
        ((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) ∂(μ.map Z)) =
      ∫⁻ zy, klDiv (κX_ZY zy) (ηX_Z zy) ∂(μ.map (fun ω ↦ (Z ω, Y ω))) := by
    have h_eq1 : (∫⁻ z, klDiv (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z)
          ((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) ∂(μ.map Z)) =
        ∫⁻ z, klDiv ((condDistrib Y Z μ z) ⊗ₘ (Kernel.sectR κX_ZY z))
          ((condDistrib Y Z μ z) ⊗ₘ (Kernel.const 𝒴 (condDistrib X Z μ z))) ∂(μ.map Z) := by
      refine lintegral_congr_ae
        ((condDistrib_prod_ae_eq_compProd (μ := μ) hY hX hZ).mono fun z hz ↦ ?_)
      change klDiv (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z) _ = _
      dsimp only [κX_ZY]
      rw [hz, Kernel.compProd_apply_eq_compProd_sectR, ← Measure.compProd_const]
    rw [h_eq1, ← compProd_map_condDistrib hZ.aemeasurable hY.aemeasurable,
      Measure.lintegral_compProd (Kernel.measurable_klDiv κX_ZY ηX_Z)]
    refine lintegral_congr fun z ↦ ?_
    rw [TauCeti.klDiv_compProd_right (μ := condDistrib Y Z μ z)
      (κ := Kernel.sectR κX_ZY z) (η := Kernel.const 𝒴 (condDistrib X Z μ z))]
    exact lintegral_congr fun y ↦ by rw [Kernel.sectR_apply, Kernel.const_apply]; rfl
  have h_chain := TauCeti.klDiv_compProd_eq_add_lintegral
    (μ := μ.map (fun ω ↦ (Z ω, Y ω))) (ν := (μ.map Z).prod (μ.map Y)) (κ := κX_ZY) (η := ηX_Z)
  have h_miZY : klDiv (μ.map (fun ω ↦ (Z ω, Y ω))) ((μ.map Z).prod (μ.map Y)) =
      mutualInfoRV Z Y μ := by
    rw [mutualInfoRV_def, mutualInfo_def,
      Measure.fst_map_prodMk hZ hY, Measure.snd_map_prodMk hZ hY]
  have h_miXZY : klDiv ((μ.map (fun ω ↦ (Z ω, Y ω))) ⊗ₘ κX_ZY)
      (((μ.map Z).prod (μ.map Y)) ⊗ₘ ηX_Z) = mutualInfoRV (fun ω ↦ (X ω, Z ω)) Y μ := by
    rw [← klDiv_map_measurableEquiv _ _ e, h_lhs_map, h_rhs_map, mutualInfoRV_def, mutualInfo_def,
      Measure.fst_map_prodMk (hX.prodMk hZ) hY, Measure.snd_map_prodMk (hX.prodMk hZ) hY]
  rw [h_cond, add_comm, ← h_miZY, ← h_chain, h_miXZY,
    mutualInfoRV_prod_eq_of_condIndepFun hY hX hZ hmarkov]

/-- Real-valued difference formula $D_{\mathrm{KL}}(P_{Y,X \mid Z} \Vert P_{Y \mid Z} P_{X \mid Z}
\mid P_Z) = I(X; Y) - I(Z; Y)$ for a Markov chain $Y \to X \to Z$ with $I(X; Y) < \infty$. -/
theorem toReal_condKlDiv_eq_mutualInfoRV_sub_of_condIndepFun {Ω 𝒴 𝒳 𝓩 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z) (hmarkov : Y ⟂ᵢ[X, hX; μ] Z)
    (hfin : mutualInfoRV X Y μ ≠ ⊤) :
    (∫⁻ z, klDiv (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z)
        ((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) ∂(μ.map Z)).toReal =
      (mutualInfoRV X Y μ).toReal - (mutualInfoRV Z Y μ).toReal := by
  have hsum := condKlDiv_add_mutualInfoRV_eq_of_condIndepFun hY hX hZ hmarkov
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.mp (hsum.symm ▸ hfin)
  have htr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add h1 h2] at htr; linarith

/-- Mutual information specialization of the $\alpha \to 0^+$ regime for excess minimum risk. -/
theorem excessMinRisk_le_mutualInfoRV_sub {Ω 𝒴 𝒳 𝓩 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : 𝒴 → 𝒴 → ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hmarkov : Y ⟂ᵢ[X, hX; μ] Z)
    {f : 𝒳 → 𝒴} (hf : IsOptimalEstimator l Y X μ f) (hfin : minExpectedRisk l Y X μ ≠ ⊤)
    {σ_sq : 𝒴 → ℝ≥0} (hσ_meas : Measurable σ_sq)
    (hσ_int : Integrable (fun ω ↦ (σ_sq (Y ω) : ℝ)) μ)
    (hsubG_lim : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
        IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y)
          (alphaCondMixture α (Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z)
            (condDistrib X Z μ z) y))
    (hI_fin : mutualInfoRV X Y μ ≠ ⊤) :
    excessMinRisk l Y X Z μ ≤
      √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
        ((mutualInfoRV X Y μ).toReal - (mutualInfoRV Z Y μ).toReal)) := by
  have hPZ : IsProbabilityMeasure (μ.map Z) := ⟨by rw [Measure.map_apply hZ .univ]; simp⟩
  let κYX : Kernel 𝓩 (𝒴 × 𝒳) := condDistrib (fun ω ↦ (Y ω, X ω)) Z μ
  let ηYX : Kernel 𝓩 (𝒴 × 𝒳) := condDistrib Y Z μ ×ₖ condDistrib X Z μ
  have hkl_sum := condKlDiv_add_mutualInfoRV_eq_of_condIndepFun hY hX hZ hmarkov
  have hkl_eq : (∫⁻ z, klDiv (κYX z) (ηYX z) ∂(μ.map Z)) =
      ∫⁻ z, klDiv (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z)
        ((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) ∂(μ.map Z) :=
    lintegral_congr fun z ↦ by rw [Kernel.prod_apply]
  have hkl_ne_top : (∫⁻ z, klDiv (κYX z) (ηYX z) ∂(μ.map Z)) ≠ ⊤ := by
    rw [hkl_eq]; exact (ENNReal.add_ne_top.mp (hkl_sum.symm ▸ hI_fin)).1
  have hlim := tendsto_condAlphaJensenShannonDiv_div_nhdsGT_zero (μ := μ.map Z)
    (κ := κYX) (η := ηYX) hkl_ne_top
  have h_sqrt_lim : Filter.Tendsto (fun α : ℝ ↦ √((2 * ∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) /
      (α * (1 - α)) * (condAlphaJensenShannonDiv α κYX ηYX (μ.map Z)).toReal))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (√(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
        ((mutualInfoRV X Y μ).toReal - (mutualInfoRV Z Y μ).toReal)))) := by
    rw [← toReal_condKlDiv_eq_mutualInfoRV_sub_of_condIndepFun hY hX hZ hmarkov hI_fin, ← hkl_eq]
    exact ((tendsto_const_nhds.mul hlim).sqrt).congr fun α ↦ by ring_nf
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.2 ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  refine ge_of_tendsto h_sqrt_lim ?_
  filter_upwards [hIoo, hsubG_lim] with α hα hsubα
  exact excessMinRisk_le_alphaJS hY hX hZ hl hl₀ hmarkov hf hfin hσ_meas hσ_int hα.1 hα.2 hsubα

private lemma revKl_fiber_decoupling_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P Q : Measure 𝒳} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : 𝒳 → ℝ} (hg_meas : Measurable g) {c : ℝ≥0}
    (hg : IsCenteredSubgaussian g c P) (hkl : klDiv Q P ≠ ⊤) :
    Integrable g Q ∧
      |∫ x, g x ∂P - ∫ x, g x ∂Q| ≤ √(2 * (c : ℝ) * (klDiv Q P).toReal) := by
  obtain ⟨hQP, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have hkl_int : Integrable (fun x ↦ klFun (Q.rnDeriv P x).toReal) P :=
    (integrable_klFun_rnDeriv_iff hQP).mpr hllr
  have he1 : Integrable (fun x ↦ Real.exp (g x)) P := by
    simpa only [one_mul] using hg.integrable_exp_mul 1
  have he2 : Integrable (fun x ↦ Real.exp (-g x)) P := by
    simpa only [neg_one_mul] using hg.integrable_exp_mul (-1)
  have hexp_abs : Integrable (fun x ↦ Real.exp |g x|) P := by
    refine Integrable.mono' (he1.add he2)
      (Real.continuous_exp.comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable hg.integrable.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; simp only [Pi.add_apply]
    rcases le_or_gt 0 (g x) with h0 | h0
    · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-g x)]
    · rw [abs_of_neg h0]; linarith [Real.exp_pos (g x)]
  have hIntQ : Integrable g Q := by
    rw [← Measure.withDensity_rnDeriv_eq Q P hQP,
      integrable_withDensity_iff (Q.measurable_rnDeriv P) (Q.rnDeriv_lt_top P)]
    refine Integrable.mono' (hkl_int.add (hexp_abs.sub (integrable_const 1)))
      (hg_meas.mul (Q.measurable_rnDeriv P).ennreal_toReal).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, Pi.add_apply,
      Pi.sub_apply]
    linarith [TauCeti.mul_sub_exp_sub_one_le_klFun
      (ENNReal.toReal_nonneg : 0 ≤ (Q.rnDeriv P x).toReal) |g x|]
  refine ⟨hIntQ, ?_⟩
  have hquad : ∀ t : ℝ,
      0 ≤ ((c : ℝ) / 2) * t ^ 2 + (∫ x, g x ∂P - ∫ x, g x ∂Q) * t + (klDiv Q P).toReal :=
    fun t ↦ by
      have hdv := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
        (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := Q) (ν := P)
          (hIntQ.const_mul t) (hg.integrable_exp_mul t))
      rw [integral_const_mul] at hdv; linarith [hg.log_integral_exp_le t]
  exact (abs_le_sqrt_of_forall_quad_nonneg (by positivity) hquad).trans_eq
    (congrArg Real.sqrt (by ring))

private lemma revKl_kernel_decoupling_bound {𝒰 𝒱 : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace 𝒱] [MeasurableSpace.CountableOrCountablyGenerated 𝒰 𝒱]
    {P_U : Measure 𝒰} [IsProbabilityMeasure P_U] {κ : Kernel 𝒰 𝒱} [IsMarkovKernel κ]
    {P_V : Measure 𝒱} [IsProbabilityMeasure P_V]
    {h : 𝒰 × 𝒱 → ℝ} (hh : Measurable h) (hh₀ : ∀ uv, 0 ≤ h uv) (hint : Integrable h (P_U ⊗ₘ κ))
    {σ_sq : 𝒰 → ℝ≥0} (hσ_int : Integrable (fun u ↦ (σ_sq u : ℝ)) P_U)
    (hsubG : ∀ᵐ u ∂P_U, IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u) (κ u))
    (hkl : klDiv (P_U.prod P_V) (P_U ⊗ₘ κ) ≠ ⊤) :
    Integrable h (P_U.prod P_V) ∧
      |∫ uv, h uv ∂(P_U ⊗ₘ κ) - ∫ uv, h uv ∂(P_U.prod P_V)| ≤
        √(2 * (∫ u, (σ_sq u : ℝ) ∂P_U) * (klDiv (P_U.prod P_V) (P_U ⊗ₘ κ)).toReal) := by
  let η : Kernel 𝒰 𝒱 := Kernel.const 𝒰 P_V
  have hkl_lint : (∫⁻ u, klDiv (η u) (κ u) ∂P_U) ≠ ⊤ := by
    rwa [← TauCeti.klDiv_compProd_right (μ := P_U) (κ := η) (η := κ), Measure.compProd_const]
  have hkl_ae : ∀ᵐ u ∂P_U, klDiv P_V (κ u) ≠ ⊤ :=
    (ae_lt_top (Kernel.measurable_klDiv η κ) hkl_lint).mono fun _ h ↦ h.ne
  have hkl_int : Integrable (fun u ↦ (klDiv P_V (κ u)).toReal) P_U :=
    integrable_toReal_of_lintegral_ne_top (Kernel.measurable_klDiv η κ).aemeasurable hkl_lint
  have h_fiber : ∀ᵐ u ∂P_U, Integrable (fun v ↦ h (u, v)) P_V ∧
      |∫ v, h (u, v) ∂κ u - ∫ v, h (u, v) ∂P_V| ≤
        √(2 * (σ_sq u : ℝ) * (klDiv P_V (κ u)).toReal) := by
    filter_upwards [hsubG, hkl_ae] with u hu hklu
    exact revKl_fiber_decoupling_bound (hh.comp (measurable_const.prodMk measurable_id)) hu hklu
  obtain ⟨hint_sqrt, hcs⟩ := integral_sqrt_mul_le_sqrt_mul_sqrt'
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) (hσ_int.const_mul 2) hkl_int
  have hint_κ := integrable_integral_of_compProd' hint
  have hint_prod : Integrable h (P_U.prod P_V) := by
    rw [integrable_prod_iff hh.aestronglyMeasurable]
    refine ⟨h_fiber.mono fun _ hu ↦ hu.1, Integrable.mono' (hint_κ.add hint_sqrt)
      (hh.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_⟩
    filter_upwards [h_fiber] with u ⟨_, hbd⟩
    have h_nn : (fun v ↦ ‖h (u, v)‖) = fun v ↦ h (u, v) :=
      funext fun v ↦ Real.norm_of_nonneg (hh₀ (u, v))
    rw [h_nn, Real.norm_of_nonneg (integral_nonneg fun _ ↦ hh₀ _)]; simp only [Pi.add_apply]
    have hsub : ∫ v, h (u, v) ∂P_V - ∫ v, h (u, v) ∂κ u ≤
        |∫ v, h (u, v) ∂κ u - ∫ v, h (u, v) ∂P_V| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  refine ⟨hint_prod, ?_⟩
  have hint_V := hint_prod.integral_prod_left
  have hkl_toReal :
      ∫ u, (klDiv P_V (κ u)).toReal ∂P_U = (klDiv (P_U.prod P_V) (P_U ⊗ₘ κ)).toReal := by
    rw [← Measure.compProd_const (μ := P_U) (ν := P_V),
      TauCeti.klDiv_compProd_right (μ := P_U) (κ := η) (η := κ)]
    exact integral_toReal (Kernel.measurable_klDiv η κ).aemeasurable
      (hkl_ae.mono fun _ h ↦ h.lt_top)
  calc |∫ uv, h uv ∂(P_U ⊗ₘ κ) - ∫ uv, h uv ∂(P_U.prod P_V)|
      ≤ ∫ u, |∫ v, h (u, v) ∂κ u - ∫ v, h (u, v) ∂P_V| ∂P_U := by
        rw [Measure.integral_compProd hint, integral_prod h hint_prod,
          ← integral_sub hint_κ hint_V]
        exact abs_integral_le_integral_abs
    _ ≤ ∫ u, √(2 * (σ_sq u : ℝ) * (klDiv P_V (κ u)).toReal) ∂P_U :=
        integral_mono_ae (hint_κ.sub hint_V).norm hint_sqrt (h_fiber.mono fun _ hu ↦ hu.2)
    _ ≤ √((∫ u, 2 * (σ_sq u : ℝ) ∂P_U) * (∫ u, (klDiv P_V (κ u)).toReal ∂P_U)) := hcs
    _ = √(2 * (∫ u, (σ_sq u : ℝ) ∂P_U) * (klDiv (P_U.prod P_V) (P_U ⊗ₘ κ)).toReal) := by
        rw [integral_const_mul, hkl_toReal]

/-- Two-sided conditional reverse-KL upper bound on the magnitude of excess minimum risk for a
Markov chain $Y \to X \to Z$ in the $\alpha \to 1^-$ regime where $l(y, f(X))$ is conditionally
centered $\sigma^2(y)$-sub-Gaussian under $P_{X \mid Z = z, Y = y}$. -/
theorem abs_excessMinRisk_le_condRevKlDiv {Ω 𝒴 𝒳 𝓩 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : 𝒴 → 𝒴 → ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hmarkov : Y ⟂ᵢ[X, hX; μ] Z)
    {f : 𝒳 → 𝒴} (hf : IsOptimalEstimator l Y X μ f) (hfin : minExpectedRisk l Y X μ ≠ ⊤)
    {σ_sq : 𝒴 → ℝ≥0} (hσ_meas : Measurable σ_sq)
    (hσ_int : Integrable (fun ω ↦ (σ_sq (Y ω) : ℝ)) μ)
    (hsubG : ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y)
        (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ (z, y)))
    (hkl : (∫⁻ z, klDiv ((condDistrib Y Z μ z).prod (condDistrib X Z μ z))
      (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z) ∂(μ.map Z)) ≠ ⊤) :
    |excessMinRisk l Y X Z μ| ≤
      √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
        (∫⁻ z, klDiv ((condDistrib Y Z μ z).prod (condDistrib X Z μ z))
          (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z) ∂(μ.map Z)).toReal) := by
  have hPZ : IsProbabilityMeasure (μ.map Z) := ⟨by rw [Measure.map_apply hZ .univ]; simp⟩
  have hint : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ := by
    refine ⟨(hl.comp (hY.prodMk (hf.measurable.comp hX))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, show (fun ω ↦ ‖l (Y ω) (f (X ω))‖ₑ) =
      fun ω ↦ ENNReal.ofReal (l (Y ω) (f (X ω))) by ext ω; exact Real.eNorm_of_nonneg (hl₀ _ _),
      ← expectedRisk_def, hf.expectedRisk_eq]
    exact hfin.lt_top
  let κYX : Kernel 𝓩 (𝒴 × 𝒳) := condDistrib (fun ω ↦ (Y ω, X ω)) Z μ
  let ηYX : Kernel 𝓩 (𝒴 × 𝒳) := condDistrib Y Z μ ×ₖ condDistrib X Z μ
  have hkl_ηκ : (∫⁻ z, klDiv (ηYX z) (κYX z) ∂(μ.map Z)) ≠ ⊤ := by
    simpa only [ηYX, Kernel.prod_apply] using hkl
  have hkl_ae := (ae_lt_top (Kernel.measurable_klDiv ηYX κYX) hkl_ηκ).mono fun _ hz ↦ hz.ne
  have hkl_int : Integrable (fun z ↦ (klDiv (ηYX z) (κYX z)).toReal) (μ.map Z) :=
    integrable_toReal_of_lintegral_ne_top (Kernel.measurable_klDiv ηYX κYX).aemeasurable hkl_ηκ
  have h_fiber : ∀ᵐ z ∂(μ.map Z),
      Integrable (fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2))
        ((condDistrib Y Z μ ⊗ₖ condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z) →
      Integrable (fun y : 𝒴 ↦ (σ_sq y : ℝ)) (condDistrib Y Z μ z) →
      Integrable (fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2))
        ((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) ∧
      |∫ yx, l yx.1 (f yx.2)
          ∂((condDistrib Y Z μ ⊗ₖ condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z) -
        ∫ yx, l yx.1 (f yx.2) ∂((condDistrib Y Z μ z).prod (condDistrib X Z μ z))| ≤
        √((2 * ∫ y, (σ_sq y : ℝ) ∂condDistrib Y Z μ z) * (klDiv (ηYX z) (κYX z)).toReal) := by
    filter_upwards [condDistrib_prod_ae_eq_compProd (μ := μ) hY hX hZ, hsubG, hkl_ae]
      with z hz hsubz hklz hhz hσz
    have hz' : κYX z = condDistrib Y Z μ z ⊗ₘ
        Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z :=
      hz.trans (Kernel.compProd_apply_eq_compProd_sectR _ _ z)
    have hklz' : klDiv ((condDistrib Y Z μ z).prod (condDistrib X Z μ z))
        (condDistrib Y Z μ z ⊗ₘ Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z) ≠ ⊤ := by
      rwa [Kernel.prod_apply, hz'] at hklz
    rw [Kernel.compProd_apply_eq_compProd_sectR] at hhz ⊢
    rw [show (klDiv (ηYX z) (κYX z)).toReal = (klDiv ((condDistrib Y Z μ z).prod
        (condDistrib X Z μ z)) (condDistrib Y Z μ z ⊗ₘ
          Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z)).toReal by
      rw [Kernel.prod_apply, hz']]
    exact revKl_kernel_decoupling_bound (h := fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2))
      (hl.comp (measurable_fst.prodMk (hf.measurable.comp measurable_snd)))
      (fun _ ↦ hl₀ _ _) hhz hσz hsubz hklz'
  obtain ⟨hint_bar, hbd⟩ := minExpectedRiskReal_sub_integral_le_of_fiber_bound hY hX hZ hl hl₀
    hf.measurable hint hσ_meas hσ_int (fun _ ↦ ENNReal.toReal_nonneg) hkl_int h_fiber
  have hZ_fin := minExpectedRisk_ne_top_of_integrable_condIndep hY hZ hl hf.measurable hint_bar
  have h_kl_toReal : ∫ z, (klDiv (ηYX z) (κYX z)).toReal ∂(μ.map Z) =
      (∫⁻ z, klDiv ((condDistrib Y Z μ z).prod (condDistrib X Z μ z))
        (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z) ∂(μ.map Z)).toReal := by
    rw [integral_toReal (Kernel.measurable_klDiv ηYX κYX).aemeasurable
      (hkl_ae.mono fun _ h ↦ h.lt_top)]
    congr 1; exact lintegral_congr fun z ↦ by rw [Kernel.prod_apply]
  rw [abs_of_nonneg (excessMinRisk_nonneg hY hX hZ hl hmarkov hZ_fin), excessMinRisk_def,
    hf.minExpectedRiskReal_eq_integral hl₀ hint]
  rwa [h_kl_toReal] at hbd

/-- Conditional reverse-KL upper bound on excess minimum risk for a Markov chain $Y \to X \to Z$
in the $\alpha \to 1^-$ regime where $l(y, f(X))$ is conditionally centered
$\sigma^2(y)$-sub-Gaussian under $P_{X \mid Z = z, Y = y}$. -/
theorem excessMinRisk_le_condRevKlDiv {Ω 𝒴 𝒳 𝓩 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : 𝒴 → 𝒴 → ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hmarkov : Y ⟂ᵢ[X, hX; μ] Z)
    {f : 𝒳 → 𝒴} (hf : IsOptimalEstimator l Y X μ f) (hfin : minExpectedRisk l Y X μ ≠ ⊤)
    {σ_sq : 𝒴 → ℝ≥0} (hσ_meas : Measurable σ_sq)
    (hσ_int : Integrable (fun ω ↦ (σ_sq (Y ω) : ℝ)) μ)
    (hsubG : ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y)
        (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ (z, y)))
    (hkl : (∫⁻ z, klDiv ((condDistrib Y Z μ z).prod (condDistrib X Z μ z))
      (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z) ∂(μ.map Z)) ≠ ⊤) :
    excessMinRisk l Y X Z μ ≤
      √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
        (∫⁻ z, klDiv ((condDistrib Y Z μ z).prod (condDistrib X Z μ z))
          (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z) ∂(μ.map Z)).toReal) :=
  (le_abs_self _).trans
    (abs_excessMinRisk_le_condRevKlDiv hY hX hZ hl hl₀ hmarkov hf hfin hσ_meas hσ_int hsubG hkl)

end Papers.arxiv_2505_24117
