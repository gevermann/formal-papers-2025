module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13920.StochasticTrajectory

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Local Oracle Fubini Bridges and Assumptions 2–3 Moment Bounds

Fubini/product-measure independence lemmas, conditional expectation bridges, and `L²`/orthogonality
bounds linking `LocalOracleAssumption` to Assumption 2 (`ExpectedSmoothnessAssumption`) and
Assumption 3 (`GradientNoiseAssumption`).

## Main declarations

* `expectedSmoothnessAssumption_pi_of_localOracle`, `norm_localGrad_sub_sq_le_of_localOracle`,
  `gradientNoiseAssumption_of_localOracle`: bridges from the i.i.d. local stochastic oracle model
  to Assumptions 2 and 3.
* `memLp_localGrad_of_indepFun`, `integral_inner_localGrad_sub_eq_zero`,
  `integral_norm_localGrad_sub_sq_le`, `integral_norm_localGrad_diff_sub_sq_le`: generic
  single-player `L²` integrability, unbiased orthogonality, variance, and difference-variance
  bounds under independent sampling.
* `memLp_gradXQ_of_indepFun`, `memLp_gradYQ_of_indepFun`, `integral_inner_gradXQ_sub_eq_zero`,
  `integral_inner_gradYQ_sub_eq_zero`, `integral_norm_gradXQ_sub_sq_le`,
  `integral_norm_gradYQ_sub_sq_le`, `integral_norm_gradXQ_diff_sub_sq_le`,
  `integral_norm_gradYQ_diff_sub_sq_le`: primal and dual specializations under
  `LocalOracleAssumption`.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Section 3.1, lines 1119–1141):
  Assumptions 2 and 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_13920

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

private structure SingleOracle {Ξ : Type*} [MeasurableSpace Ξ] {d₁ d₂ d : ℕ}
    (ν : Measure Ξ) (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (gradJ : LocalVec d₁ → LocalVec d₂ → LocalVec d) (L_f σ : ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  hLf : 0 ≤ L_f
  hMem : ∀ x y, MemLp (gradQ x y) 2 ν
  hLipQ : ∀ x₁ x₂ y₁ y₂,
    ∫ ξ, ‖gradQ x₁ y₁ ξ - gradQ x₂ y₂ ξ‖ ^ 2 ∂ν ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)
  hMeas : Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ p.1 p.2.1 p.2.2
  hUnb : ∀ x y, ∫ ξ, gradQ x y ξ ∂ν = gradJ x y
  hVar : ∀ x y, ∫ ξ, ‖gradQ x y ξ - gradJ x y‖ ^ 2 ∂ν ≤ σ ^ 2
  hLipJ : ∀ x₁ x₂ y₁ y₂,
    ‖gradJ x₁ y₁ - gradJ x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)

private lemma norm_add_sq_le_two_mul_sq' {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]

private lemma meas_reassoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] : Measurable (fun p : (α × β) × γ ↦ (p.1.1, p.1.2, p.2)) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

private lemma measurable_fun_sub {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f g : α → E}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ f a - g a) :=
  continuous_sub.measurable.comp (hf.prodMk hg)

private lemma memLp_fun_sub {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun ω ↦ f ω - g ω) 2 μ := by
  rw [show (fun ω ↦ f ω - g ω) = f - g by ext ω; simp]
  exact hf.sub hg

private lemma memLp_of_sub_memLp {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SeminormedAddCommGroup E] {f g : Ω → E} (hfg : MemLp (fun ω ↦ f ω - g ω) 2 μ)
    (hg : MemLp g 2 μ) : MemLp f 2 μ := by
  have h := hfg.add hg; rwa [show (fun ω ↦ f ω - g ω) + g = f by ext ω; simp] at h

private lemma integrable_sq_of_memLp {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := hf.integrable_norm_pow two_ne_zero

/-- Continuity of a local-vector map satisfying a quadratic `L_f`-Lipschitz bound. -/
theorem continuous_of_localLip_sq {d₁ d₂ d : ℕ} {L_f : ℝ} (hLf : 0 ≤ L_f)
    {g : LocalVec d₁ → LocalVec d₂ → LocalVec d}
    (hlip : ∀ x₁ x₂ y₁ y₂,
      ‖g x₁ y₁ - g x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) :
    Continuous (fun p : LocalVec d₁ × LocalVec d₂ ↦ g p.1 p.2) := by
  have h2Lf : 0 ≤ 2 * L_f := mul_nonneg zero_le_two hLf
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (2 * L_f)) fun p₁ p₂ ↦ ?_).continuous
  rw [Real.coe_toNNReal (2 * L_f) h2Lf]; simp only [dist_eq_norm]
  have hsum := mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (p₁ - p₂)) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (p₁ - p₂)) 2)) (sq_nonneg L_f)
  exact le_of_sq_le_sq (((hlip p₁.1 p₂.1 p₁.2 p₂.2).trans hsum).trans
    (by nlinarith [sq_nonneg (L_f * ‖p₁ - p₂‖)])) (mul_nonneg h2Lf (norm_nonneg _))

/-- Composition of an `L_f`-Lipschitz local-vector map with `L²(μ)` arguments remains in `L²(μ)`. -/
theorem memLp_of_localLip_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d₁ d₂ d : ℕ} {L_f : ℝ} (hLf : 0 ≤ L_f) {g : LocalVec d₁ → LocalVec d₂ → LocalVec d}
    (hlip : ∀ x₁ x₂ y₁ y₂,
      ‖g x₁ y₁ - g x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    MemLp (fun ω ↦ g (x ω) (y ω)) 2 μ := by
  have haesm : AEStronglyMeasurable (fun ω ↦ g (x ω) (y ω) - g 0 0) μ :=
    ((continuous_of_localLip_sq hLf hlip).sub continuous_const).comp_aestronglyMeasurable
      (hx.aestronglyMeasurable.prodMk hy.aestronglyMeasurable)
  refine memLp_of_sub_memLp (MemLp.mono' ((hx.norm.add hy.norm).const_mul L_f) haesm
    (.of_forall fun ω ↦ ?_)) (memLp_const (g 0 0))
  have hsq := hlip (x ω) 0 (y ω) 0; rw [sub_zero, sub_zero] at hsq
  have hbound : L_f ^ 2 * (‖x ω‖ ^ 2 + ‖y ω‖ ^ 2) ≤ (L_f * (‖x ω‖ + ‖y ω‖)) ^ 2 := by
    have hxy : 0 ≤ ‖x ω‖ * ‖y ω‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [hxy, sq_nonneg L_f]
  exact le_of_sq_le_sq (hsq.trans hbound)
    (mul_nonneg hLf (add_nonneg (norm_nonneg _) (norm_nonneg _)))

section IndepFubini

variable {Ω α Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {Z : Ω → α} {ξ : Ω → Ξ}

private lemma integrable_comp_of_indepFun [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {g : α × Ξ → E}
    (hZ : AEMeasurable Z μ) (hξ : Measurable ξ) (hLaw : μ.map ξ = ν) (hInd : IndepFun Z ξ μ)
    (hg : Measurable g) (hSlice : ∀ z : α, Integrable (fun ξ' ↦ g (z, ξ')) ν)
    (hOuter : Integrable (fun ω ↦ ∫ ξ', ‖g (Z ω, ξ')‖ ∂ν) μ) :
    Integrable (fun ω ↦ g (Z ω, ξ ω)) μ := by
  have hMap : μ.map (fun ω ↦ (Z ω, ξ ω)) = (μ.map Z).prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ hξ.aemeasurable).mp hInd, hLaw]
  have hIntProd : Integrable g ((μ.map Z).prod ν) :=
    (integrable_prod_iff hg.stronglyMeasurable.aestronglyMeasurable).mpr ⟨.of_forall hSlice,
      (integrable_map_measure hg.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        hZ).mpr hOuter⟩
  rw [← hMap] at hIntProd
  exact (integrable_map_measure hg.stronglyMeasurable.aestronglyMeasurable
    (hZ.prodMk hξ.aemeasurable)).mp hIntProd

private lemma integral_comp_of_indepFun [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {g : α × Ξ → E}
    (hZ : AEMeasurable Z μ) (hξ : Measurable ξ) (hLaw : μ.map ξ = ν) (hInd : IndepFun Z ξ μ)
    (hg : Measurable g) (hInt : Integrable (fun ω ↦ g (Z ω, ξ ω)) μ) :
    ∫ ω, g (Z ω, ξ ω) ∂μ = ∫ z, (∫ ξ', g (z, ξ') ∂ν) ∂(μ.map Z) := by
  have hMap : μ.map (fun ω ↦ (Z ω, ξ ω)) = (μ.map Z).prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ hξ.aemeasurable).mp hInd, hLaw]
  have hIntProd : Integrable g ((μ.map Z).prod ν) := by
    rw [← hMap]; exact (integrable_map_measure hg.stronglyMeasurable.aestronglyMeasurable
      (hZ.prodMk hξ.aemeasurable)).mpr hInt
  rw [← integral_map (hZ.prodMk hξ.aemeasurable) hg.stronglyMeasurable.aestronglyMeasurable, hMap,
    integral_prod g hIntProd]

private lemma integral_comp_le_of_indepFun {g : α × Ξ → ℝ} {B : α → ℝ}
    (hZ : AEMeasurable Z μ) (hξ : Measurable ξ) (hLaw : μ.map ξ = ν) (hInd : IndepFun Z ξ μ)
    (hg : Measurable g) (hInt : Integrable (fun ω ↦ g (Z ω, ξ ω)) μ)
    (hBm : StronglyMeasurable B) (hBInt : Integrable (fun ω ↦ B (Z ω)) μ)
    (hBound : ∀ z, ∫ ξ', g (z, ξ') ∂ν ≤ B z) :
    ∫ ω, g (Z ω, ξ ω) ∂μ ≤ ∫ ω, B (Z ω) ∂μ := by
  have hMap : μ.map (fun ω ↦ (Z ω, ξ ω)) = (μ.map Z).prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ hξ.aemeasurable).mp hInd, hLaw]
  have hIntProd : Integrable g ((μ.map Z).prod ν) := by
    rw [← hMap]; exact (integrable_map_measure hg.stronglyMeasurable.aestronglyMeasurable
      (hZ.prodMk hξ.aemeasurable)).mpr hInt
  rw [integral_comp_of_indepFun hZ hξ hLaw hInd hg hInt,
    ← integral_map hZ hBm.aestronglyMeasurable]
  exact integral_mono hIntProd.integral_prod_left
    ((integrable_map_measure hBm.aestronglyMeasurable hZ).mpr hBInt) hBound

/-- Fubini orthogonality of an `L²` vector `U` and a conditionally zero-mean `L²` local-vector map
`q(Z, ξ)` under `(U, Z) ⟂ᵢ[μ] ξ`. -/
theorem integral_inner_zeroMean_localVec_eq_zero {d : ℕ} {U : Ω → LocalVec d}
    {q : α × Ξ → LocalVec d}
    (hZ : AEMeasurable Z μ) (hU : MemLp U 2 μ) (hξ : Measurable ξ) (hLaw : μ.map ξ = ν)
    (hInd : IndepFun (fun ω ↦ (U ω, Z ω)) ξ μ) (hq : Measurable q)
    (hqSlice : ∀ z, Integrable (fun ξ' ↦ q (z, ξ')) ν)
    (hqZero : ∀ z, ∫ ξ', q (z, ξ') ∂ν = 0) (hqL2 : MemLp (fun ω ↦ q (Z ω, ξ ω)) 2 μ) :
    ∫ ω, ⟪U ω, q (Z ω, ξ ω)⟫ ∂μ = 0 := by
  let g : (LocalVec d × α) × Ξ → ℝ := fun p ↦ ⟪p.1.1, q (p.1.2, p.2)⟫
  have hg : Measurable g := continuous_inner.measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk
      (hq.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  rw [integral_comp_of_indepFun (g := g) (hU.aestronglyMeasurable.aemeasurable.prodMk hZ)
    hξ hLaw hInd hg (hU.integrable_inner hqL2)]
  have h0 : ∀ p : LocalVec d × α, ∫ ξ', g (p, ξ') ∂ν = 0 := fun p ↦ by
    have hc : ∫ ξ', ⟪p.1, q (p.2, ξ')⟫ ∂ν = ⟪p.1, ∫ ξ', q (p.2, ξ') ∂ν⟫ := by
      simpa [innerSL_apply_apply] using (innerSL ℝ p.1).integral_comp_comm (hqSlice p.2)
    dsimp [g]; rw [hc, hqZero p.2, inner_zero_right]
  simp [h0]

end IndepFubini

private lemma condExp_comp_eq_ae_of_indep {Ω α Ξ E : Type*} {m m₀ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace Ξ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {Y : Ω → α} {ξ : Ω → Ξ} {g : α × Ξ → E}
    (hY : @Measurable Ω α m _ Y) (hξ : Measurable ξ) (hLaw : μ.map ξ = ν)
    (hInd : Indep m (MeasurableSpace.comap ξ inferInstance) μ) (hg : Measurable g)
    (hInt : Integrable (fun ω ↦ g (Y ω, ξ ω)) μ)
    (hIntSlice : Integrable (fun ω ↦ ∫ ξ', g (Y ω, ξ') ∂ν) μ) :
    μ[fun ω ↦ g (Y ω, ξ ω) | m] =ᵐ[μ] fun ω ↦ ∫ ξ', g (Y ω, ξ') ∂ν := by
  have _ : SigmaFinite (μ.trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
  have hSmSlice : StronglyMeasurable (fun z : α ↦ ∫ ξ', g (z, ξ') ∂ν) :=
    hg.stronglyMeasurable.integral_prod_right' (ν := ν)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hInt (fun _ _ _ ↦ hIntSlice.integrableOn)
    (fun s hs _ ↦ ?_) (hSmSlice.comp_measurable hY).aestronglyMeasurable
  have hs0 : MeasurableSet s := hm s hs
  let indS : Ω → ℝ := s.indicator (fun _ ↦ 1)
  have hZ_m : @Measurable Ω (ℝ × α) m _ (fun ω ↦ (indS ω, Y ω)) :=
    (measurable_const.indicator hs).prodMk hY
  have hIndZ : IndepFun (fun ω ↦ (indS ω, Y ω)) ξ μ :=
    (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left hInd hZ_m.comap_le)
  have hZ_aem : AEMeasurable (fun ω ↦ (indS ω, Y ω)) μ := (hZ_m.mono hm le_rfl).aemeasurable
  let G : (ℝ × α) × Ξ → E := fun p ↦ p.1.1 • g (p.1.2, p.2)
  have hG : Measurable G := continuous_smul.measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk
      (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  let F : ℝ × α → E := fun z ↦ z.1 • ∫ ξ', g (z.2, ξ') ∂ν
  have hF_sm : StronglyMeasurable F := continuous_smul.comp_stronglyMeasurable
    (measurable_fst.stronglyMeasurable.prodMk (hSmSlice.comp_measurable measurable_snd))
  have hGEq : (fun ω ↦ G ((indS ω, Y ω), ξ ω)) = s.indicator (fun ω ↦ g (Y ω, ξ ω)) := by
    ext ω; by_cases hω : ω ∈ s <;> simp [G, indS, hω]
  have hFEq : (fun ω ↦ F (indS ω, Y ω)) = s.indicator (fun ω ↦ ∫ ξ', g (Y ω, ξ') ∂ν) := by
    ext ω; by_cases hω : ω ∈ s <;> simp [F, indS, hω]
  calc ∫ ω in s, (∫ ξ', g (Y ω, ξ') ∂ν) ∂μ
      = ∫ z, F z ∂(μ.map (fun ω ↦ (indS ω, Y ω))) := by
        rw [← integral_indicator hs0, ← hFEq, integral_map hZ_aem hF_sm.aestronglyMeasurable]
    _ = ∫ z, (∫ ξ', G (z, ξ') ∂ν) ∂(μ.map (fun ω ↦ (indS ω, Y ω))) := by
        congr 1; ext z; simp [G, F, integral_smul]
    _ = ∫ ω in s, g (Y ω, ξ ω) ∂μ := by
        rw [← integral_comp_of_indepFun hZ_aem hξ hLaw hIndZ hG
          (by rw [hGEq]; exact hInt.indicator hs0), hGEq, integral_indicator hs0]

section SingleOracleHelpers

variable {Ω Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {d₁ d₂ d : ℕ} {L_f σ : ℝ}
  {gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d}
  {gradJ : LocalVec d₁ → LocalVec d₂ → LocalVec d}

private lemma SingleOracle.memLp_comp [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hO : SingleOracle ν gradQ gradJ L_f σ) {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} {ξ : Ω → Ξ}
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hξ : Measurable ξ) (hLaw : μ.map ξ = ν)
    (hInd : IndepFun (fun ω ↦ (x ω, y ω)) ξ μ) :
    MemLp (fun ω ↦ gradQ (x ω) (y ω) (ξ ω)) 2 μ := by
  have _ := hO.prob
  let Z : Ω → LocalVec d₁ × LocalVec d₂ := fun ω ↦ (x ω, y ω)
  have hZ := hx.aestronglyMeasurable.aemeasurable.prodMk hy.aestronglyMeasurable.aemeasurable
  have hΦ : Measurable (fun p : (LocalVec d₁ × LocalVec d₂) × Ξ ↦ gradQ p.1.1 p.1.2 p.2) :=
    hO.hMeas.comp meas_reassoc
  have haesm : AEStronglyMeasurable (fun ω ↦ gradQ (x ω) (y ω) (ξ ω)) μ :=
    hΦ.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable (hZ.prodMk hξ.aemeasurable)
  rw [memLp_two_iff_integrable_sq_norm haesm]
  let g : (LocalVec d₁ × LocalVec d₂) × Ξ → ℝ := fun p ↦ ‖gradQ p.1.1 p.1.2 p.2‖ ^ 2
  have hg : Measurable g := (continuous_norm.pow 2).measurable.comp hΦ
  have hSlice : ∀ z : LocalVec d₁ × LocalVec d₂, Integrable (fun ξ' ↦ g (z, ξ')) ν := fun z ↦
    integrable_sq_of_memLp (hO.hMem z.1 z.2)
  set c₀ : ℝ := ∫ ξ', ‖gradQ 0 0 ξ'‖ ^ 2 ∂ν
  refine integrable_comp_of_indepFun hZ hξ hLaw hInd hg hSlice (Integrable.mono'
    ((((integrable_sq_of_memLp hx).add (integrable_sq_of_memLp hy)).const_mul (2 * L_f ^ 2)).add
      (integrable_const (2 * c₀)))
    (hg.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable.comp_aemeasurable hZ)
    (.of_forall fun ω ↦ ?_))
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hDiffInt := integrable_sq_of_memLp (memLp_fun_sub (hO.hMem (x ω) (y ω)) (hO.hMem 0 0))
  have hle : ∫ ξ', ‖g (Z ω, ξ')‖ ∂ν ≤
      ∫ ξ', (2 * ‖gradQ (x ω) (y ω) ξ' - gradQ 0 0 ξ'‖ ^ 2 + 2 * ‖gradQ 0 0 ξ'‖ ^ 2) ∂ν :=
    integral_mono (hSlice (Z ω)).norm ((hDiffInt.const_mul 2).add ((hSlice (0, 0)).const_mul 2))
      fun ξ' ↦ by
        have h := norm_add_sq_le_two_mul_sq' (gradQ (x ω) (y ω) ξ' - gradQ 0 0 ξ') (gradQ 0 0 ξ')
        rw [sub_add_cancel] at h; simpa [g, Z] using h
  rw [integral_add (hDiffInt.const_mul 2) ((hSlice (0, 0)).const_mul 2), integral_const_mul,
    integral_const_mul] at hle
  have hlip0 := hO.hLipQ (x ω) 0 (y ω) 0; rw [sub_zero, sub_zero] at hlip0
  have h2 := mul_le_mul_of_nonneg_left hlip0 zero_le_two
  change ∫ ξ', ‖g (Z ω, ξ')‖ ∂ν ≤ 2 * L_f ^ 2 * (‖x ω‖ ^ 2 + ‖y ω‖ ^ 2) + 2 * c₀
  dsimp only [g, Z, c₀] at hle ⊢
  linarith [hle, h2]

private lemma SingleOracle.integral_inner_sub_eq_zero [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hO : SingleOracle ν gradQ gradJ L_f σ)
    {U : Ω → LocalVec d} {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} {ξ : Ω → Ξ}
    (hU : MemLp U 2 μ) (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (hξ : Measurable ξ) (hLaw : μ.map ξ = ν) (hInd : IndepFun (fun ω ↦ (U ω, x ω, y ω)) ξ μ) :
    ∫ ω, ⟪U ω, gradQ (x ω) (y ω) (ξ ω) - gradJ (x ω) (y ω)⟫ ∂μ = 0 := by
  have _ := hO.prob
  exact integral_inner_zeroMean_localVec_eq_zero
    (q := fun p : (LocalVec d₁ × LocalVec d₂) × Ξ ↦ gradQ p.1.1 p.1.2 p.2 - gradJ p.1.1 p.1.2)
    (hx.aestronglyMeasurable.aemeasurable.prodMk hy.aestronglyMeasurable.aemeasurable) hU hξ hLaw
    hInd (measurable_fun_sub (hO.hMeas.comp meas_reassoc)
      ((continuous_of_localLip_sq hO.hLf hO.hLipJ).measurable.comp measurable_fst))
    (fun z ↦ by
      dsimp only
      exact ((hO.hMem z.1 z.2).integrable one_le_two).sub (integrable_const _))
    (fun z ↦ by
      dsimp only
      rw [integral_sub ((hO.hMem z.1 z.2).integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, one_smul, hO.hUnb, sub_self])
    (memLp_fun_sub (hO.memLp_comp hx hy hξ hLaw (hInd.comp measurable_snd measurable_id))
      (memLp_of_localLip_sq hO.hLf hO.hLipJ hx hy))

private lemma SingleOracle.integral_norm_sub_sq_le [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hO : SingleOracle ν gradQ gradJ L_f σ)
    {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} {ξ : Ω → Ξ}
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hξ : Measurable ξ) (hLaw : μ.map ξ = ν)
    (hInd : IndepFun (fun ω ↦ (x ω, y ω)) ξ μ) :
    ∫ ω, ‖gradQ (x ω) (y ω) (ξ ω) - gradJ (x ω) (y ω)‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  have _ := hO.prob
  have hZ := hx.aestronglyMeasurable.aemeasurable.prodMk hy.aestronglyMeasurable.aemeasurable
  have hInt := integrable_sq_of_memLp (memLp_fun_sub (hO.memLp_comp hx hy hξ hLaw hInd)
    (memLp_of_localLip_sq hO.hLf hO.hLipJ hx hy))
  have hg : Measurable (fun p : (LocalVec d₁ × LocalVec d₂) × Ξ ↦
      ‖gradQ p.1.1 p.1.2 p.2 - gradJ p.1.1 p.1.2‖ ^ 2) := (continuous_norm.pow 2).measurable.comp
    (measurable_fun_sub (hO.hMeas.comp meas_reassoc)
      ((continuous_of_localLip_sq hO.hLf hO.hLipJ).measurable.comp measurable_fst))
  simpa [integral_const, probReal_univ] using integral_comp_le_of_indepFun hZ hξ hLaw hInd hg hInt
    stronglyMeasurable_const (integrable_const (σ ^ 2)) (fun z ↦ hO.hVar z.1 z.2)

private lemma SingleOracle.slice_diff_var_le (hO : SingleOracle ν gradQ gradJ L_f σ)
    (x x' : LocalVec d₁) (y y' : LocalVec d₂) :
    ∫ ξ', ‖(gradQ x' y' ξ' - gradQ x y ξ') - (gradJ x' y' - gradJ x y)‖ ^ 2 ∂ν ≤
      L_f ^ 2 * (‖x' - x‖ ^ 2 + ‖y' - y‖ ^ 2) := by
  have _ := hO.prob
  set w : Ξ → LocalVec d := fun ξ' ↦ gradQ x' y' ξ' - gradQ x y ξ'
  set c : LocalVec d := gradJ x' y' - gradJ x y
  have hw_L2 : MemLp w 2 ν := memLp_fun_sub (hO.hMem x' y') (hO.hMem x y)
  have hd_L2 : MemLp (fun ξ' ↦ w ξ' - c) 2 ν := memLp_fun_sub hw_L2 (memLp_const c)
  have hOrth : ∫ ξ', ⟪w ξ' - c, c⟫ ∂ν = 0 := by
    have hcomm : ∫ ξ', ⟪w ξ' - c, c⟫ ∂ν = ⟪c, ∫ ξ', (w ξ' - c) ∂ν⟫ := by
      rw [show (fun ξ' ↦ ⟪w ξ' - c, c⟫) = fun ξ' ↦ (innerSL ℝ c) (w ξ' - c) from
        funext fun ξ' ↦ by rw [real_inner_comm, innerSL_apply_apply]]
      rw [(innerSL ℝ c).integral_comp_comm (hd_L2.integrable one_le_two), innerSL_apply_apply]
    rw [hcomm, integral_sub (hw_L2.integrable one_le_two) (integrable_const c),
      integral_sub ((hO.hMem x' y').integrable one_le_two) ((hO.hMem x y).integrable one_le_two),
      hO.hUnb, hO.hUnb, integral_const, probReal_univ, one_smul, sub_self, inner_zero_right]
  have hPyth := integral_norm_add_sq_of_integral_inner_eq_zero hd_L2 (memLp_const c) hOrth
  have hSubAdd : ∀ ξ', w ξ' - c + c = w ξ' := fun ξ' ↦ sub_add_cancel _ _
  simp_rw [hSubAdd] at hPyth
  have hcn : ∫ _ : Ξ, ‖c‖ ^ 2 ∂ν = ‖c‖ ^ 2 := by simp [integral_const, probReal_univ]
  have hle : ∫ ξ', ‖w ξ' - c‖ ^ 2 ∂ν ≤ ∫ ξ', ‖w ξ'‖ ^ 2 ∂ν := by
    linarith [hPyth, hcn, sq_nonneg ‖c‖]
  exact hle.trans (hO.hLipQ x' x y' y)

private lemma SingleOracle.integral_norm_diff_sub_sq_le [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hO : SingleOracle ν gradQ gradJ L_f σ)
    {x x' : Ω → LocalVec d₁} {y y' : Ω → LocalVec d₂} {ξ : Ω → Ξ}
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hx' : MemLp x' 2 μ) (hy' : MemLp y' 2 μ)
    (hξ : Measurable ξ) (hLaw : μ.map ξ = ν)
    (hInd : IndepFun (fun ω ↦ (x ω, y ω, x' ω, y' ω)) ξ μ) :
    ∫ ω, ‖(gradQ (x' ω) (y' ω) (ξ ω) - gradQ (x ω) (y ω) (ξ ω)) -
        (gradJ (x' ω) (y' ω) - gradJ (x ω) (y ω))‖ ^ 2 ∂μ ≤
      L_f ^ 2 * ∫ ω, (‖x' ω - x ω‖ ^ 2 + ‖y' ω - y ω‖ ^ 2) ∂μ := by
  have _ := hO.prob
  have hZ := hx.aestronglyMeasurable.aemeasurable.prodMk
    (hy.aestronglyMeasurable.aemeasurable.prodMk
      (hx'.aestronglyMeasurable.aemeasurable.prodMk hy'.aestronglyMeasurable.aemeasurable))
  have hπ12 : Measurable (fun z : LocalVec d₁ × LocalVec d₂ × LocalVec d₁ × LocalVec d₂ ↦
      (z.1, z.2.1)) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hπ34 : Measurable (fun z : LocalVec d₁ × LocalVec d₂ × LocalVec d₁ × LocalVec d₂ ↦
      z.2.2) := measurable_snd.comp measurable_snd
  have hJm := (continuous_of_localLip_sq hO.hLf hO.hLipJ).measurable
  have hD_int := integrable_sq_of_memLp (memLp_fun_sub
    (memLp_fun_sub (hO.memLp_comp hx' hy' hξ hLaw (hInd.comp hπ34 measurable_id))
      (hO.memLp_comp hx hy hξ hLaw (hInd.comp hπ12 measurable_id)))
    (memLp_fun_sub (memLp_of_localLip_sq hO.hLf hO.hLipJ hx' hy')
      (memLp_of_localLip_sq hO.hLf hO.hLipJ hx hy)))
  let g : (LocalVec d₁ × LocalVec d₂ × LocalVec d₁ × LocalVec d₂) × Ξ → ℝ := fun p ↦
    ‖(gradQ p.1.2.2.1 p.1.2.2.2 p.2 - gradQ p.1.1 p.1.2.1 p.2) -
      (gradJ p.1.2.2.1 p.1.2.2.2 - gradJ p.1.1 p.1.2.1)‖ ^ 2
  have hg : Measurable g := (continuous_norm.pow 2).measurable.comp (measurable_fun_sub
    (measurable_fun_sub
      (hO.hMeas.comp (meas_reassoc.comp ((hπ34.comp measurable_fst).prodMk measurable_snd)))
      (hO.hMeas.comp (meas_reassoc.comp ((hπ12.comp measurable_fst).prodMk measurable_snd))))
    (measurable_fun_sub (hJm.comp (hπ34.comp measurable_fst))
      (hJm.comp (hπ12.comp measurable_fst))))
  let B : LocalVec d₁ × LocalVec d₂ × LocalVec d₁ × LocalVec d₂ → ℝ :=
    fun z ↦ L_f ^ 2 * (‖z.2.2.1 - z.1‖ ^ 2 + ‖z.2.2.2 - z.2.1‖ ^ 2)
  have hB_sm : StronglyMeasurable B := (continuous_const.mul
    (((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_fst).norm.pow 2
      |>.add (((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_fst.comp continuous_snd)).norm.pow 2))).stronglyMeasurable
  exact (integral_comp_le_of_indepFun (g := g) hZ hξ hLaw hInd hg hD_int hB_sm
    (((integrable_sq_of_memLp (memLp_fun_sub hx' hx)).add
      (integrable_sq_of_memLp (memLp_fun_sub hy' hy))).const_mul (L_f ^ 2))
    (fun z ↦ hO.slice_diff_var_le z.1 z.2.2.1 z.2.1 z.2.2.2)).trans_eq
    (by dsimp [B]; rw [integral_const_mul])

private lemma SingleOracle.condExp_unbiased_and_var_le {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀) (hO : SingleOracle ν gradQ gradJ L_f σ)
    {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} {ξ : Ω → Ξ}
    (hx_sm : StronglyMeasurable[m] x) (hy_sm : StronglyMeasurable[m] y)
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hξ : Measurable ξ) (hLaw : μ.map ξ = ν)
    (hInd : Indep m (MeasurableSpace.comap ξ inferInstance) μ) :
    (μ[fun ω ↦ gradQ (x ω) (y ω) (ξ ω) | m] =ᵐ[μ] fun ω ↦ gradJ (x ω) (y ω)) ∧
      (μ[fun ω ↦ ‖gradQ (x ω) (y ω) (ξ ω) - gradJ (x ω) (y ω)‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ ^ 2) := by
  have _ := hO.prob
  have hY : @Measurable Ω (LocalVec d₁ × LocalVec d₂) m _ (fun ω ↦ (x ω, y ω)) :=
    hx_sm.measurable.prodMk hy_sm.measurable
  have hQ_L2 := hO.memLp_comp hx hy hξ hLaw
    ((IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left hInd hY.comap_le))
  have hJ_L2 := memLp_of_localLip_sq hO.hLf hO.hLipJ hx hy
  constructor
  · let g₁ : (LocalVec d₁ × LocalVec d₂) × Ξ → LocalVec d := fun p ↦ gradQ p.1.1 p.1.2 p.2
    have hUnbEq : (fun ω ↦ ∫ ξ', g₁ ((x ω, y ω), ξ') ∂ν) = fun ω ↦ gradJ (x ω) (y ω) :=
      funext fun ω ↦ hO.hUnb (x ω) (y ω)
    have hEq := condExp_comp_eq_ae_of_indep (g := g₁) hm hY hξ hLaw hInd
      (hO.hMeas.comp meas_reassoc) (hQ_L2.integrable one_le_two)
      (by rw [hUnbEq]; exact hJ_L2.integrable one_le_two)
    rwa [hUnbEq] at hEq
  · let g₂ : (LocalVec d₁ × LocalVec d₂) × Ξ → ℝ :=
      fun p ↦ ‖gradQ p.1.1 p.1.2 p.2 - gradJ p.1.1 p.1.2‖ ^ 2
    have hg₂ : Measurable g₂ := (continuous_norm.pow 2).measurable.comp (measurable_fun_sub
      (hO.hMeas.comp meas_reassoc) ((continuous_of_localLip_sq hO.hLf hO.hLipJ).measurable.comp
        measurable_fst))
    have hIntSlice₂ : Integrable (fun ω ↦ ∫ ξ', g₂ ((x ω, y ω), ξ') ∂ν) μ :=
      Integrable.mono' (integrable_const (σ ^ 2))
        (hg₂.stronglyMeasurable.integral_prod_right'.comp_measurable
          (hY.mono hm le_rfl)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hO.hVar (x ω) (y ω))
    exact (condExp_comp_eq_ae_of_indep (g := g₂) hm hY hξ hLaw hInd hg₂
      (integrable_sq_of_memLp (memLp_fun_sub hQ_L2 hJ_L2)) hIntSlice₂).le.trans
      (.of_forall fun ω ↦ hO.hVar (x ω) (y ω))

end SingleOracleHelpers

private lemma integral_eval_pi {K : ℕ} {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν_data : Fin K → Measure Ξ} [∀ k, IsProbabilityMeasure (ν_data k)]
    (k : Fin K) {f : Ξ → E} (hf : AEStronglyMeasurable f (ν_data k)) :
    ∫ ω, f (ω k) ∂(Measure.pi ν_data) = ∫ ξ, f ξ ∂ν_data k := by
  have hmp := measurePreserving_eval ν_data k
  have hmap := integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])
  rw [hmp.map_eq] at hmap; exact hmap.symm

section OracleBridges

variable {K d₁ d₂ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ] {ν_data : Fin K → Measure Ξ}
  {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
  {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
  {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
  {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂} {L_f σ : ℝ}

/-- Under `LocalOracleAssumption`, coordinate projections on `Measure.pi ν_data` satisfy
`ExpectedSmoothnessAssumption` (Assumption 2). -/
theorem expectedSmoothnessAssumption_pi_of_localOracle
    (hOracle : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) :
    ExpectedSmoothnessAssumption (Measure.pi ν_data) gradXQ gradYQ (fun k ω ↦ ω k) L_f := by
  rw [localOracleAssumption_iff] at hOracle
  rcases hOracle with ⟨hProb, hLf, _, hMemX, hMemY, hLipX, hLipY, _, _, _, _, _, _⟩
  have _ := hProb; rw [expectedSmoothnessAssumption_iff]
  refine ⟨hLf, fun k x y ↦ (hMemX k x y).comp_measurePreserving (measurePreserving_eval ν_data k),
    fun k x y ↦ (hMemY k x y).comp_measurePreserving (measurePreserving_eval ν_data k),
    fun k x₁ x₂ y₁ y₂ ↦ ?_, fun k x₁ x₂ y₁ y₂ ↦ ?_⟩
  · rw [integral_eval_pi k (integrable_sq_of_memLp
      (memLp_fun_sub (hMemX k x₁ y₁) (hMemX k x₂ y₂))).aestronglyMeasurable]
    exact hLipX k x₁ x₂ y₁ y₂
  · rw [integral_eval_pi k (integrable_sq_of_memLp
      (memLp_fun_sub (hMemY k x₁ y₁) (hMemY k x₂ y₂))).aestronglyMeasurable]
    exact hLipY k x₁ x₂ y₁ y₂

/-- Under `LocalOracleAssumption`, `gradXJ k` and `gradYJ k` are `L_f`-Lipschitz. -/
theorem norm_localGrad_sub_sq_le_of_localOracle
    (hOracle : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (k : Fin K) (x₁ x₂ : LocalVec d₁) (y₁ y₂ : LocalVec d₂) :
    ‖gradXJ k x₁ y₁ - gradXJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) ∧
      ‖gradYJ k x₁ y₁ - gradYJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  have hES := expectedSmoothnessAssumption_pi_of_localOracle hOracle
  rw [localOracleAssumption_iff] at hOracle
  rcases hOracle with ⟨hProb, _, _, hMemX, hMemY, _, _, _, _, hUnbX, hUnbY, _, _⟩
  have _ := hProb
  exact norm_localGrad_sub_sq_le_of_expectedSmoothness hES
    (fun j x y ↦ (hUnbX j x y).symm.trans
      (integral_eval_pi j (hMemX j x y).aestronglyMeasurable).symm)
    (fun j x y ↦ (hUnbY j x y).symm.trans
      (integral_eval_pi j (hMemY j x y).aestronglyMeasurable).symm)
    k x₁ x₂ y₁ y₂

private lemma singleOracle_x
    (h : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) (k : Fin K) :
    SingleOracle (ν_data k) (gradXQ k) (gradXJ k) L_f σ := by
  have hLipJ := fun x₁ x₂ y₁ y₂ ↦ (norm_localGrad_sub_sq_le_of_localOracle h k x₁ x₂ y₁ y₂).1
  rw [localOracleAssumption_iff] at h
  rcases h with ⟨hP, hLf, _, hMX, _, hLX, _, hMsX, _, hUX, _, hVX, _⟩
  exact ⟨hP k, hLf.le, hMX k, hLX k, hMsX k, hUX k, hVX k, hLipJ⟩

private lemma singleOracle_y
    (h : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) (k : Fin K) :
    SingleOracle (ν_data k) (gradYQ k) (gradYJ k) L_f σ := by
  have hLipJ := fun x₁ x₂ y₁ y₂ ↦ (norm_localGrad_sub_sq_le_of_localOracle h k x₁ x₂ y₁ y₂).2
  rw [localOracleAssumption_iff] at h
  rcases h with ⟨hP, hLf, _, _, hMY, _, hLY, _, hMsY, _, hUY, _, hVY⟩
  exact ⟨hP k, hLf.le, hMY k, hLY k, hMsY k, hUY k, hVY k, hLipJ⟩

/-- **Bridge from `LocalOracleAssumption` to Assumption 3 (`GradientNoiseAssumption`)**. -/
theorem gradientNoiseAssumption_of_localOracle {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {xIter : Fin K → ℕ → Ω → LocalVec d₁} {yIter : Fin K → ℕ → Ω → LocalVec d₂}
    {ξ : Fin K → ℕ → Ω → Ξ}
    (hOracle : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hx_sm : ∀ k i, StronglyMeasurable[ℱ i] (xIter k i))
    (hy_sm : ∀ k i, StronglyMeasurable[ℱ i] (yIter k i))
    (hx_L2 : ∀ k i, MemLp (xIter k i) 2 μ) (hy_L2 : ∀ k i, MemLp (yIter k i) 2 μ)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hξ_law : ∀ k i, μ.map (ξ k i) = ν_data k)
    (hξ_indep : ∀ k i, Indep (ℱ i) (MeasurableSpace.comap (ξ k i) inferInstance) μ) :
    GradientNoiseAssumption μ ℱ gradXQ gradYQ gradXJ gradYJ xIter yIter ξ σ := by
  have hIndXY : ∀ k i, IndepFun (fun ω ↦ (xIter k i ω, yIter k i ω)) (ξ k i) μ := fun k i ↦
    (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left (hξ_indep k i)
      ((hx_sm k i).measurable.prodMk (hy_sm k i).measurable).comap_le)
  have hCondX := fun k i ↦ (singleOracle_x hOracle k).condExp_unbiased_and_var_le (ℱ.le i)
    (hx_sm k i) (hy_sm k i) (hx_L2 k i) (hy_L2 k i) (hξ_meas k i) (hξ_law k i) (hξ_indep k i)
  have hCondY := fun k i ↦ (singleOracle_y hOracle k).condExp_unbiased_and_var_le (ℱ.le i)
    (hx_sm k i) (hy_sm k i) (hx_L2 k i) (hy_L2 k i) (hξ_meas k i) (hξ_law k i) (hξ_indep k i)
  have hσ : 0 ≤ σ := ((localOracleAssumption_iff ν_data gradXQ gradYQ gradXJ gradYJ L_f σ).mp
    hOracle).2.2.1
  rw [gradientNoiseAssumption_iff]
  exact ⟨hσ, hx_sm, hy_sm,
    fun k i ↦ (singleOracle_x hOracle k).memLp_comp (hx_L2 k i) (hy_L2 k i)
      (hξ_meas k i) (hξ_law k i) (hIndXY k i),
    fun k i ↦ (singleOracle_y hOracle k).memLp_comp (hx_L2 k i) (hy_L2 k i)
      (hξ_meas k i) (hξ_law k i) (hIndXY k i),
    fun k i ↦ memLp_of_localLip_sq (singleOracle_x hOracle k).hLf
      (singleOracle_x hOracle k).hLipJ (hx_L2 k i) (hy_L2 k i),
    fun k i ↦ memLp_of_localLip_sq (singleOracle_y hOracle k).hLf
      (singleOracle_y hOracle k).hLipJ (hx_L2 k i) (hy_L2 k i),
    fun k i ↦ (hCondX k i).1, fun k i ↦ (hCondY k i).1,
    fun k i ↦ (hCondX k i).2, fun k i ↦ (hCondY k i).2⟩

section GenericPlayer

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  {ν : Measure Ξ} {gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d}
  {gradJ : LocalVec d₁ → LocalVec d₂ → LocalVec d}

/-- Generic single-player `L²` integrability under an independent `ν`-distributed sample. -/
theorem memLp_localGrad_of_indepFun (hProb : IsProbabilityMeasure ν) (hLf : 0 ≤ L_f)
    (hMem : ∀ x y, MemLp (gradQ x y) 2 ν)
    (hLipQ : ∀ x₁ x₂ y₁ y₂,
      ∫ ξ, ‖gradQ x₁ y₁ ξ - gradQ x₂ y₂ ξ‖ ^ 2 ∂ν ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hMeas : Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ p.1 p.2.1 p.2.2)
    (hUnb : ∀ x y, ∫ ξ, gradQ x y ξ ∂ν = gradJ x y)
    (hVar : ∀ x y, ∫ ξ, ‖gradQ x y ξ - gradJ x y‖ ^ 2 ∂ν ≤ σ ^ 2)
    (hLipJ : ∀ x₁ x₂ y₁ y₂,
      ‖gradJ x₁ y₁ - gradJ x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} {ξ : Ω → Ξ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (hξ : Measurable ξ) (hLaw : μ.map ξ = ν) (hInd : IndepFun (fun ω ↦ (x ω, y ω)) ξ μ) :
    MemLp (fun ω ↦ gradQ (x ω) (y ω) (ξ ω)) 2 μ :=
  SingleOracle.memLp_comp ⟨hProb, hLf, hMem, hLipQ, hMeas, hUnb, hVar, hLipJ⟩ hx hy hξ hLaw hInd

/-- Generic single-player zero cross-inner-product under `(U, x, y) ⟂ᵢ[μ] ξ`. -/
theorem integral_inner_localGrad_sub_eq_zero (hProb : IsProbabilityMeasure ν) (hLf : 0 ≤ L_f)
    (hMem : ∀ x y, MemLp (gradQ x y) 2 ν)
    (hLipQ : ∀ x₁ x₂ y₁ y₂,
      ∫ ξ, ‖gradQ x₁ y₁ ξ - gradQ x₂ y₂ ξ‖ ^ 2 ∂ν ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hMeas : Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ p.1 p.2.1 p.2.2)
    (hUnb : ∀ x y, ∫ ξ, gradQ x y ξ ∂ν = gradJ x y)
    (hVar : ∀ x y, ∫ ξ, ‖gradQ x y ξ - gradJ x y‖ ^ 2 ∂ν ≤ σ ^ 2)
    (hLipJ : ∀ x₁ x₂ y₁ y₂,
      ‖gradJ x₁ y₁ - gradJ x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    {U : Ω → LocalVec d} {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} {ξ : Ω → Ξ}
    (hU : MemLp U 2 μ) (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hξ : Measurable ξ)
    (hLaw : μ.map ξ = ν) (hInd : IndepFun (fun ω ↦ (U ω, x ω, y ω)) ξ μ) :
    ∫ ω, ⟪U ω, gradQ (x ω) (y ω) (ξ ω) - gradJ (x ω) (y ω)⟫ ∂μ = 0 :=
  SingleOracle.integral_inner_sub_eq_zero ⟨hProb, hLf, hMem, hLipQ, hMeas, hUnb, hVar, hLipJ⟩
    hU hx hy hξ hLaw hInd

/-- Generic single-player variance bound under `(x, y) ⟂ᵢ[μ] ξ`. -/
theorem integral_norm_localGrad_sub_sq_le (hProb : IsProbabilityMeasure ν) (hLf : 0 ≤ L_f)
    (hMem : ∀ x y, MemLp (gradQ x y) 2 ν)
    (hLipQ : ∀ x₁ x₂ y₁ y₂,
      ∫ ξ, ‖gradQ x₁ y₁ ξ - gradQ x₂ y₂ ξ‖ ^ 2 ∂ν ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hMeas : Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ p.1 p.2.1 p.2.2)
    (hUnb : ∀ x y, ∫ ξ, gradQ x y ξ ∂ν = gradJ x y)
    (hVar : ∀ x y, ∫ ξ, ‖gradQ x y ξ - gradJ x y‖ ^ 2 ∂ν ≤ σ ^ 2)
    (hLipJ : ∀ x₁ x₂ y₁ y₂,
      ‖gradJ x₁ y₁ - gradJ x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} {ξ : Ω → Ξ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (hξ : Measurable ξ) (hLaw : μ.map ξ = ν) (hInd : IndepFun (fun ω ↦ (x ω, y ω)) ξ μ) :
    ∫ ω, ‖gradQ (x ω) (y ω) (ξ ω) - gradJ (x ω) (y ω)‖ ^ 2 ∂μ ≤ σ ^ 2 :=
  SingleOracle.integral_norm_sub_sq_le ⟨hProb, hLf, hMem, hLipQ, hMeas, hUnb, hVar, hLipJ⟩
    hx hy hξ hLaw hInd

/-- Generic single-player gradient-difference variance bound under `(x, y, x', y') ⟂ᵢ[μ] ξ`. -/
theorem integral_norm_localGrad_diff_sub_sq_le (hProb : IsProbabilityMeasure ν) (hLf : 0 ≤ L_f)
    (hMem : ∀ x y, MemLp (gradQ x y) 2 ν)
    (hLipQ : ∀ x₁ x₂ y₁ y₂,
      ∫ ξ, ‖gradQ x₁ y₁ ξ - gradQ x₂ y₂ ξ‖ ^ 2 ∂ν ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hMeas : Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ p.1 p.2.1 p.2.2)
    (hUnb : ∀ x y, ∫ ξ, gradQ x y ξ ∂ν = gradJ x y)
    (hVar : ∀ x y, ∫ ξ, ‖gradQ x y ξ - gradJ x y‖ ^ 2 ∂ν ≤ σ ^ 2)
    (hLipJ : ∀ x₁ x₂ y₁ y₂,
      ‖gradJ x₁ y₁ - gradJ x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    {x x' : Ω → LocalVec d₁} {y y' : Ω → LocalVec d₂} {ξ : Ω → Ξ}
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hx' : MemLp x' 2 μ) (hy' : MemLp y' 2 μ)
    (hξ : Measurable ξ) (hLaw : μ.map ξ = ν)
    (hInd : IndepFun (fun ω ↦ (x ω, y ω, x' ω, y' ω)) ξ μ) :
    ∫ ω, ‖(gradQ (x' ω) (y' ω) (ξ ω) - gradQ (x ω) (y ω) (ξ ω)) -
        (gradJ (x' ω) (y' ω) - gradJ (x ω) (y ω))‖ ^ 2 ∂μ ≤
      L_f ^ 2 * ∫ ω, (‖x' ω - x ω‖ ^ 2 + ‖y' ω - y ω‖ ^ 2) ∂μ :=
  SingleOracle.integral_norm_diff_sub_sq_le ⟨hProb, hLf, hMem, hLipQ, hMeas, hUnb, hVar, hLipJ⟩
    hx hy hx' hy' hξ hLaw hInd

end GenericPlayer

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Evaluating `gradXQ k` on `L²` iterates and an independent `ν_data k`-draw stays in `L²(μ)`. -/
theorem memLp_gradXQ_of_indepFun
    (hOracle : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) (k : Fin K)
    {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} {ξ : Ω → Ξ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (hξ : Measurable ξ) (hLaw : μ.map ξ = ν_data k) (hInd : IndepFun (fun ω ↦ (x ω, y ω)) ξ μ) :
    MemLp (fun ω ↦ gradXQ k (x ω) (y ω) (ξ ω)) 2 μ :=
  (singleOracle_x hOracle k).memLp_comp hx hy hξ hLaw hInd

/-- Evaluating `gradYQ k` on `L²` iterates and an independent `ν_data k`-draw stays in `L²(μ)`. -/
theorem memLp_gradYQ_of_indepFun
    (hOracle : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) (k : Fin K)
    {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} {ξ : Ω → Ξ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (hξ : Measurable ξ) (hLaw : μ.map ξ = ν_data k) (hInd : IndepFun (fun ω ↦ (x ω, y ω)) ξ μ) :
    MemLp (fun ω ↦ gradYQ k (x ω) (y ω) (ξ ω)) 2 μ :=
  (singleOracle_y hOracle k).memLp_comp hx hy hξ hLaw hInd

/-- Zero cross-inner-product `∫ ⟪U, gradXQ k x y ξ - gradXJ k x y⟫ ∂μ = 0` under `(U,x,y) ⟂ᵢ ξ`. -/
theorem integral_inner_gradXQ_sub_eq_zero
    (hOracle : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) (k : Fin K)
    {U : Ω → LocalVec d₁} {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} {ξ : Ω → Ξ}
    (hU : MemLp U 2 μ) (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hξ : Measurable ξ)
    (hLaw : μ.map ξ = ν_data k) (hInd : IndepFun (fun ω ↦ (U ω, x ω, y ω)) ξ μ) :
    ∫ ω, ⟪U ω, gradXQ k (x ω) (y ω) (ξ ω) - gradXJ k (x ω) (y ω)⟫ ∂μ = 0 :=
  (singleOracle_x hOracle k).integral_inner_sub_eq_zero hU hx hy hξ hLaw hInd

/-- Zero cross-inner-product `∫ ⟪U, gradYQ k x y ξ - gradYJ k x y⟫ ∂μ = 0` under `(U,x,y) ⟂ᵢ ξ`. -/
theorem integral_inner_gradYQ_sub_eq_zero
    (hOracle : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) (k : Fin K)
    {U : Ω → LocalVec d₂} {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} {ξ : Ω → Ξ}
    (hU : MemLp U 2 μ) (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hξ : Measurable ξ)
    (hLaw : μ.map ξ = ν_data k) (hInd : IndepFun (fun ω ↦ (U ω, x ω, y ω)) ξ μ) :
    ∫ ω, ⟪U ω, gradYQ k (x ω) (y ω) (ξ ω) - gradYJ k (x ω) (y ω)⟫ ∂μ = 0 :=
  (singleOracle_y hOracle k).integral_inner_sub_eq_zero hU hx hy hξ hLaw hInd

/-- Single-sample `x`-gradient variance bound under `(x, y) ⟂ᵢ[μ] ξ`. -/
theorem integral_norm_gradXQ_sub_sq_le
    (hOracle : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) (k : Fin K)
    {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} {ξ : Ω → Ξ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (hξ : Measurable ξ) (hLaw : μ.map ξ = ν_data k) (hInd : IndepFun (fun ω ↦ (x ω, y ω)) ξ μ) :
    ∫ ω, ‖gradXQ k (x ω) (y ω) (ξ ω) - gradXJ k (x ω) (y ω)‖ ^ 2 ∂μ ≤ σ ^ 2 :=
  (singleOracle_x hOracle k).integral_norm_sub_sq_le hx hy hξ hLaw hInd

/-- Single-sample `y`-gradient variance bound under `(x, y) ⟂ᵢ[μ] ξ`. -/
theorem integral_norm_gradYQ_sub_sq_le
    (hOracle : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) (k : Fin K)
    {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} {ξ : Ω → Ξ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (hξ : Measurable ξ) (hLaw : μ.map ξ = ν_data k) (hInd : IndepFun (fun ω ↦ (x ω, y ω)) ξ μ) :
    ∫ ω, ‖gradYQ k (x ω) (y ω) (ξ ω) - gradYJ k (x ω) (y ω)‖ ^ 2 ∂μ ≤ σ ^ 2 :=
  (singleOracle_y hOracle k).integral_norm_sub_sq_le hx hy hξ hLaw hInd

/-- Single-sample `x`-gradient difference variance bound under `(x, y, x', y') ⟂ᵢ[μ] ξ`. -/
theorem integral_norm_gradXQ_diff_sub_sq_le
    (hOracle : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) (k : Fin K)
    {x x' : Ω → LocalVec d₁} {y y' : Ω → LocalVec d₂} {ξ : Ω → Ξ}
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hx' : MemLp x' 2 μ) (hy' : MemLp y' 2 μ)
    (hξ : Measurable ξ) (hLaw : μ.map ξ = ν_data k)
    (hInd : IndepFun (fun ω ↦ (x ω, y ω, x' ω, y' ω)) ξ μ) :
    ∫ ω, ‖(gradXQ k (x' ω) (y' ω) (ξ ω) - gradXQ k (x ω) (y ω) (ξ ω)) -
        (gradXJ k (x' ω) (y' ω) - gradXJ k (x ω) (y ω))‖ ^ 2 ∂μ ≤
      L_f ^ 2 * ∫ ω, (‖x' ω - x ω‖ ^ 2 + ‖y' ω - y ω‖ ^ 2) ∂μ :=
  (singleOracle_x hOracle k).integral_norm_diff_sub_sq_le hx hy hx' hy' hξ hLaw hInd

/-- Single-sample `y`-gradient difference variance bound under `(x, y, x', y') ⟂ᵢ[μ] ξ`. -/
theorem integral_norm_gradYQ_diff_sub_sq_le
    (hOracle : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) (k : Fin K)
    {x x' : Ω → LocalVec d₁} {y y' : Ω → LocalVec d₂} {ξ : Ω → Ξ}
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hx' : MemLp x' 2 μ) (hy' : MemLp y' 2 μ)
    (hξ : Measurable ξ) (hLaw : μ.map ξ = ν_data k)
    (hInd : IndepFun (fun ω ↦ (x ω, y ω, x' ω, y' ω)) ξ μ) :
    ∫ ω, ‖(gradYQ k (x' ω) (y' ω) (ξ ω) - gradYQ k (x ω) (y ω) (ξ ω)) -
        (gradYJ k (x' ω) (y' ω) - gradYJ k (x ω) (y ω))‖ ^ 2 ∂μ ≤
      L_f ^ 2 * ∫ ω, (‖x' ω - x ω‖ ^ 2 + ‖y' ω - y ω‖ ^ 2) ∂μ :=
  (singleOracle_y hOracle k).integral_norm_diff_sub_sq_le hx hy hx' hy' hξ hLaw hInd

end OracleBridges

end

end Papers.arxiv_2512_13920
