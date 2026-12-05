module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémy Degenne, "Markov kernels in Mathlib's
   probability library", arXiv:2510.04070 (v2), https://arxiv.org/abs/2510.04070. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.FDivergence.Csiszar
public import PaperLib.InformationTheory.Renyi.Hellinger
public import PaperLib.InformationTheory.Renyi.Divergence

import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import PaperLib.InformationTheory.Renyi.DataProcessing

/-!
# Information Theory and Divergences via Markov Kernels

This module formalizes the kernel-based information theory and divergence results from Rémy
Degenne, *"Markov kernels in Mathlib's probability library"* (`arXiv:2510.04070v2`), under
standard Lean axioms:

* **Conditional kernel entropy**: `condKernelEntropyReal κ μ` for a kernel `κ : Kernel 𝓧 𝓨` with
  respect to a measure `μ : Measure 𝓧` on finite spaces, equality with random-variable conditional
  entropy via regular conditional distributions (`condEntropyRVReal_eq_condKernelEntropyReal`),
  joint entropy decomposition (`shannonEntropyReal_compProd_eq_add`), and the chain rule for
  composition-products of kernels (`condKernelEntropyReal_compProd`).
* **Kullback-Leibler divergence chain rules**: integral conditional KL divergence
  `condKernelKLDiv κ η μ`, fiberwise measurability of `x ↦ klDiv (κ x) (η x)`
  (`measurable_klDiv_kernel`), the general composition-product chain rule
  (`klDiv_compProd_chain_rule`) avoiding measurability hypotheses, and the countably generated
  reduction to integral conditional KL divergence (`klDiv_compProd_right_eq_condKernelKLDiv`,
  `klDiv_compProd_eq_add_condKernelKLDiv`).
* **Conditioning increases divergence and $f$-divergences**: the general data-processing divergence
  predicate `IsDataProcessingDivergence`, the inequality
  `D (κ ∘ₘ μ) (η ∘ₘ μ) ≤ D (μ ⊗ₘ κ) (μ ⊗ₘ η)` (`IsDataProcessingDivergence.comp_le_compProd`),
  its instantiation to Kullback-Leibler divergence (`isDataProcessingDivergence_klDiv`,
  `klDiv_comp_le_klDiv_compProd`, `klDiv_comp_le_condKernelKLDiv`), Rényi divergence
  (`isDataProcessingDivergence_renyiDiv`), and Csiszár $f$-divergences
  (`csiszarFDiv_mul_log_eq_klDiv`, `isDataProcessingDivergence_csiszarFDiv`,
  `csiszarFDiv_compProd_right_eq_lintegral`, `csiszarFDiv_comp_le_lintegral`).
* **Rényi divergence**: the density integral formula for `0 < α < 1`
  (`renyiDiv_eq_log_integral_rnDeriv_add`) and an explicit witness on `Bool` showing that the
  composition-product conditional Rényi divergence `renyiDiv (1 / 2) (μ ⊗ₘ κ) (μ ⊗ₘ η)` does not
  coincide with the integral conditional Rényi divergence
  `∫⁻ x, renyiDiv (1 / 2) (κ x) (η x) ∂μ` (`exists_renyiDiv_compProd_ne_lintegral`).

## Main declarations

* `condKernelEntropyReal`, `condEntropyRVReal_eq_condKernelEntropyReal`,
  `shannonEntropyReal_compProd_eq_add`, `condKernelEntropyReal_compProd`
* `klDiv_of_probabilityMeasure_ac`, `klDiv_of_not_ac_eq_top`, `measurable_klDiv_kernel`,
  `condKernelKLDiv`, `klDiv_compProd_chain_rule`, `klDiv_compProd_right_eq_condKernelKLDiv`,
  `klDiv_compProd_eq_add_condKernelKLDiv`
* `IsDataProcessingDivergence`, `IsDataProcessingDivergence.comp_le_compProd`,
  `isDataProcessingDivergence_klDiv`, `klDiv_comp_le_klDiv_compProd`,
  `klDiv_comp_le_condKernelKLDiv`, `isDataProcessingDivergence_renyiDiv`,
  `csiszarFDiv_mul_log_eq_klDiv`, `isDataProcessingDivergence_csiszarFDiv`,
  `csiszarFDiv_compProd_right_eq_lintegral`, `csiszarFDiv_comp_le_lintegral`
* `renyiDiv_eq_log_integral_rnDeriv_add`, `exists_renyiDiv_compProd_ne_lintegral`

## Source correspondence

Corresponds to Section 6 (`\label{sec:info}`) of `kernel.tex`
(`arXiv:2510.04070v2`).
-/

@[expose] public section

namespace Papers.arxiv_2510_04070.InformationTheory

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory

/-! ### Shannon Entropy and Conditional Kernel Entropy -/

section ConditionalKernelEntropy

/-- Conditional Shannon entropy $H_k(\kappa \mid \mu) = \sum_{x \in \mathcal{X}} \mu(\{x\})
H_{\mathbb{R}}(\kappa(x))$ of a kernel $\kappa : \mathcal{X} \rightsquigarrow \mathcal{Y}$
with respect to a measure $\mu$ on $\mathcal{X}$. -/
noncomputable def condKernelEntropyReal {𝓧 𝓨 : Type*} [Fintype 𝓧] [MeasurableSpace 𝓧]
    [Fintype 𝓨] [MeasurableSpace 𝓨] (κ : Kernel 𝓧 𝓨) (μ : Measure 𝓧) : ℝ :=
  ∑ x : 𝓧, μ.real {x} * _root_.InformationTheory.shannonEntropyReal (κ x)

/-- Definitional unfolding of `condKernelEntropyReal`. -/
lemma condKernelEntropyReal_def {𝓧 𝓨 : Type*} [Fintype 𝓧] [MeasurableSpace 𝓧]
    [Fintype 𝓨] [MeasurableSpace 𝓨] (κ : Kernel 𝓧 𝓨) (μ : Measure 𝓧) :
    condKernelEntropyReal κ μ =
      ∑ x : 𝓧, μ.real {x} * _root_.InformationTheory.shannonEntropyReal (κ x) := rfl

/-- Random-variable conditional Shannon entropy $H_P(X \mid Y)$ coincides with the conditional
kernel entropy $H_k(P_{X \mid Y} \mid P_Y)$ of the regular conditional distribution. -/
theorem condEntropyRVReal_eq_condKernelEntropyReal
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓧] [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [Fintype 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} (hX : Measurable X) (hY : Measurable Y)
    (P : Measure Ω) [IsFiniteMeasure P] :
    _root_.InformationTheory.condEntropyRVReal X Y P =
      condKernelEntropyReal (ProbabilityTheory.condDistrib X Y P) (P.map Y) := by
  rw [_root_.InformationTheory.condEntropyRVReal_def,
    _root_.InformationTheory.condEntropyReal_def,
    condKernelEntropyReal_def, Measure.snd_map_prodMk hX hY]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [_root_.InformationTheory.shannonEntropyReal_def, Finset.mul_sum]
  by_cases hy0 : P.map Y {y} = 0
  · have hy_real : (P.map Y).real {y} = 0 := by simp [Measure.real, hy0]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hxy0 : (P.map fun ω ↦ (X ω, Y ω)) {(x, y)} = 0 := by
      have hsub : ({(x, y)} : Set (𝓧 × 𝓨)) ⊆ Prod.snd ⁻¹' {y} := by intro z hz; simp_all
      exact measure_mono_null hsub
        ((Measure.snd_apply (measurableSet_singleton y)).symm.trans
          ((Measure.snd_map_prodMk hX hY).symm ▸ hy0))
    have hxy_real : (P.map fun ω ↦ (X ω, Y ω)).real {(x, y)} = 0 := by simp [Measure.real, hxy0]
    simp only [hy_real, hxy_real, zero_mul]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcond : (ProbabilityTheory.condDistrib X Y P y).real {x} =
        (P.map fun ω ↦ (X ω, Y ω)).real {(x, y)} / (P.map Y).real {y} := by
      rw [Measure.real, ProbabilityTheory.condDistrib_apply_of_ne_zero hY hX y hy0 {x},
        ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm, Measure.real,
        Measure.real]
      congr 2
      rw [Measure.map_apply (hY.prodMk hX)
          ((measurableSet_singleton y).prod (measurableSet_singleton x)),
        Measure.map_apply (hX.prodMk hY) (measurableSet_singleton (x, y))]
      congr 1
      ext ω
      simp [and_comm]
    rw [hcond]
    set a := (P.map fun ω ↦ (X ω, Y ω)).real {(x, y)}
    set b := (P.map Y).real {y}
    have hb_pos : 0 < b := ENNReal.toReal_pos hy0 (measure_ne_top _ _)
    rcases eq_or_ne a 0 with ha0 | ha0
    · simp [ha0]
    · rw [Real.negMulLog, Real.log_div ha0 hb_pos.ne', Real.log_div hb_pos.ne' ha0]
      have hb_ne : b ≠ 0 := hb_pos.ne'
      field_simp
      ring

/-- Joint discrete Shannon entropy of a composition-product $\mu \otimes_m \kappa$ decomposes as
$H_{\mathbb{R}}(\mu) + H_k(\kappa \mid \mu)$. -/
theorem shannonEntropyReal_compProd_eq_add
    {𝓧 𝓨 : Type*} [Fintype 𝓧] [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    [Fintype 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (κ : Kernel 𝓧 𝓨) [IsMarkovKernel κ] :
    _root_.InformationTheory.shannonEntropyReal (μ ⊗ₘ κ) =
      _root_.InformationTheory.shannonEntropyReal μ + condKernelEntropyReal κ μ := by
  rw [_root_.InformationTheory.shannonEntropyReal_eq_fst_add_condEntropyReal_swap (μ ⊗ₘ κ),
    Measure.fst_compProd]
  congr 1
  rw [_root_.InformationTheory.condEntropyReal_def, condKernelEntropyReal_def,
    Measure.snd_map_swap, Measure.fst_compProd]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [_root_.InformationTheory.shannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hswap : ((μ ⊗ₘ κ).map Prod.swap).real {(y, x)} = μ.real {x} * (κ x).real {y} := by
    rw [Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton (y, x)),
      show Prod.swap ⁻¹' ({(y, x)} : Set (𝓨 × 𝓧)) = ({x} : Set 𝓧) ×ˢ ({y} : Set 𝓨) by
        ext ⟨a, b⟩; simp [and_comm],
      Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
      lintegral_singleton, ENNReal.toReal_mul, mul_comm, Measure.real, Measure.real]
  rw [hswap]
  set p := μ.real {x}
  set q := (κ x).real {y}
  rcases eq_or_ne p 0 with hp0 | hp0
  · simp [hp0]
  · rcases eq_or_ne q 0 with hq0 | hq0
    · simp [hq0]
    · rw [Real.negMulLog, Real.log_div hp0 (mul_ne_zero hp0 hq0), Real.log_mul hp0 hq0]
      field_simp
      ring

/-- **Chain rule for kernel Shannon entropy**:
$H_k(\kappa \otimes_k \eta \mid \mu) =
H_k(\kappa \mid \mu) + H_k(\eta \mid \mu \otimes_m \kappa)$. -/
theorem condKernelEntropyReal_compProd
    {𝓧 𝓨 𝓩 : Type*} [Fintype 𝓧] [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    [Fintype 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    [Fintype 𝓩] [MeasurableSpace 𝓩] [MeasurableSingletonClass 𝓩]
    (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (κ : Kernel 𝓧 𝓨) [IsMarkovKernel κ]
    (η : Kernel (𝓧 × 𝓨) 𝓩) [IsMarkovKernel η] :
    condKernelEntropyReal (κ ⊗ₖ η) μ =
      condKernelEntropyReal κ μ + condKernelEntropyReal η (μ ⊗ₘ κ) := by
  have h1 := shannonEntropyReal_compProd_eq_add μ (κ ⊗ₖ η)
  have h2 := shannonEntropyReal_compProd_eq_add (μ ⊗ₘ κ) η
  have h3 := shannonEntropyReal_compProd_eq_add μ κ
  have hassoc : _root_.InformationTheory.shannonEntropyReal (μ ⊗ₘ (κ ⊗ₖ η)) =
      _root_.InformationTheory.shannonEntropyReal ((μ ⊗ₘ κ) ⊗ₘ η) := by
    rw [← Measure.compProd_assoc']
    exact _root_.InformationTheory.shannonEntropyReal_map_equiv MeasurableEquiv.prodAssoc _
  linarith

end ConditionalKernelEntropy

/-! ### Kullback-Leibler Divergence and Chain Rules -/

section KullbackLeiblerChainRules

/-- For probability measures $\mu \ll \nu$ with $\mu$-integrable log-likelihood ratio
`fun x ↦ Real.log ((μ.rnDeriv ν x).toReal)`, the Kullback-Leibler divergence is
$\mathrm{KL}(\mu, \nu) = \int \log(\frac{d\mu}{d\nu}) \, d\mu$. -/
theorem klDiv_of_probabilityMeasure_ac {𝓧 : Type*} [MeasurableSpace 𝓧]
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h_ac : μ ≪ ν) (h_int : Integrable (fun x ↦ Real.log ((μ.rnDeriv ν x).toReal)) μ) :
    _root_.InformationTheory.klDiv μ ν =
      ENNReal.ofReal (∫ x, Real.log ((μ.rnDeriv ν x).toReal) ∂μ) := by
  have h_llr : Integrable (MeasureTheory.llr μ ν) μ := by simpa [MeasureTheory.llr_def] using h_int
  rw [_root_.InformationTheory.klDiv_of_ac_of_integrable h_ac h_llr]
  simp [Measure.real, measure_univ, MeasureTheory.llr_def]

/-- When $\mu$ is not absolutely continuous with respect to $\nu$, the Kullback-Leibler divergence
$\mathrm{KL}(\mu, \nu)$ equals $\infty$. -/
theorem klDiv_of_not_ac_eq_top {𝓧 : Type*} [MeasurableSpace 𝓧]
    (μ ν : Measure 𝓧) (h_not_ac : ¬ μ ≪ ν) :
    _root_.InformationTheory.klDiv μ ν = ∞ :=
  _root_.InformationTheory.klDiv_of_not_ac h_not_ac

/-- When $\mathcal{X}$ is countable or $\mathcal{Y}$ is countably generated, the fiberwise
Kullback-Leibler divergence $x \mapsto \mathrm{KL}(\kappa(x), \eta(x))$ of two Markov kernels
$\kappa, \eta : \mathcal{X} \rightsquigarrow \mathcal{Y}$ is measurable. -/
theorem measurable_klDiv_kernel
    {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    (κ η : Kernel 𝓧 𝓨) [IsMarkovKernel κ] [IsMarkovKernel η] :
    Measurable (fun x ↦ _root_.InformationTheory.klDiv (κ x) (η x)) := by
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    Real.convexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi (0 : ℝ))
  have hmeas := _root_.InformationTheory.measurable_csiszarFDiv_kernel hcvx κ η
  have heq : (fun x ↦ _root_.InformationTheory.csiszarFDiv (fun t : ℝ ↦ t * Real.log t)
      (κ x) (η x)) = fun x ↦ _root_.InformationTheory.klDiv (κ x) (η x) := by
    ext x
    exact _root_.InformationTheory.csiszarFDiv_mul_log (κ x) (η x)
  rwa [← heq]

/-- Integral conditional Kullback-Leibler divergence
$\mathrm{KL}(\kappa, \eta \mid \mu) = \int_{x \in \mathcal{X}} \mathrm{KL}(\kappa(x), \eta(x))
\, d\mu(x)$ of two kernels $\kappa, \eta : \mathcal{X} \rightsquigarrow \mathcal{Y}$ with
respect to a measure $\mu$ on $\mathcal{X}$. -/
noncomputable def condKernelKLDiv {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (κ η : Kernel 𝓧 𝓨) (μ : Measure 𝓧) : ℝ≥0∞ :=
  ∫⁻ x, _root_.InformationTheory.klDiv (κ x) (η x) ∂μ

/-- Definitional unfolding of `condKernelKLDiv`. -/
lemma condKernelKLDiv_def {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (κ η : Kernel 𝓧 𝓨) (μ : Measure 𝓧) :
    condKernelKLDiv κ η μ = ∫⁻ x, _root_.InformationTheory.klDiv (κ x) (η x) ∂μ := rfl

/-- **Composition-product chain rule for Kullback-Leibler divergence** on arbitrary measurable
spaces without measurability or countability hypotheses:
$\mathrm{KL}(\mu \otimes_m \kappa, \nu \otimes_m \eta) =
\mathrm{KL}(\mu, \nu) + \mathrm{KL}(\mu \otimes_m \kappa, \mu \otimes_m \eta)$. -/
theorem klDiv_compProd_chain_rule {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (μ ν : Measure 𝓧) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel 𝓧 𝓨) [IsMarkovKernel κ] [IsMarkovKernel η] :
    _root_.InformationTheory.klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) =
      _root_.InformationTheory.klDiv μ ν + _root_.InformationTheory.klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) :=
  _root_.InformationTheory.klDiv_compProd_eq_add μ ν κ η

/-- When $\mathcal{X}$ is countable or $\mathcal{Y}$ is countably generated, the composition-product
conditional KL divergence $\mathrm{KL}(\mu \otimes_m \kappa, \mu \otimes_m \eta)$ coincides with
the integral conditional KL divergence $\mathrm{KL}(\kappa, \eta \mid \mu)$. -/
theorem klDiv_compProd_right_eq_condKernelKLDiv
    {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    (μ : Measure 𝓧) [IsFiniteMeasure μ]
    (κ η : Kernel 𝓧 𝓨) [IsMarkovKernel κ] [IsMarkovKernel η] :
    _root_.InformationTheory.klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = condKernelKLDiv κ η μ := by
  by_cases hac : μ ⊗ₘ κ ≪ μ ⊗ₘ η
  · have hae_ac : ∀ᵐ x ∂μ, κ x ≪ η x :=
      Measure.absolutelyContinuous_compProd_right_iff.mp hac
    rw [_root_.InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac, condKernelKLDiv_def]
    have hfun_meas : Measurable (fun p : 𝓧 × 𝓨 ↦
        ENNReal.ofReal (_root_.InformationTheory.klFun (κ.rnDeriv η p.1 p.2).toReal)) := by
      fun_prop
    calc ∫⁻ p, ENNReal.ofReal
            (_root_.InformationTheory.klFun ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal) ∂(μ ⊗ₘ η)
        = ∫⁻ p, ENNReal.ofReal
            (_root_.InformationTheory.klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(μ ⊗ₘ η) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ProbabilityTheory.rnDeriv_measure_compProd_right μ κ η] with p hp
          simp_rw [hp]
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal
            (_root_.InformationTheory.klFun (κ.rnDeriv η x y).toReal) ∂(η x) ∂μ :=
          Measure.lintegral_compProd hfun_meas
      _ = ∫⁻ x, _root_.InformationTheory.klDiv (κ x) (η x) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae_ac] with x hax
          rw [_root_.InformationTheory.klDiv_eq_lintegral_klFun_of_ac hax]
          refine lintegral_congr_ae ?_
          filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
          simp_rw [hy]
  · rw [_root_.InformationTheory.klDiv_of_not_ac hac, condKernelKLDiv_def]
    have hnot_ae : ¬ ∀ᵐ x ∂μ, κ x ≪ η x := fun hae ↦
      hac (Measure.absolutelyContinuous_compProd_right_iff.mpr hae)
    rw [ae_iff] at hnot_ae
    let S : Set 𝓧 := {x | ¬ κ x ≪ η x}
    have hS_meas : MeasurableSet S := (Kernel.measurableSet_absolutelyContinuous κ η).compl
    refine (top_unique ?_).symm
    calc (∞ : ℝ≥0∞) = ∞ * μ S := (ENNReal.top_mul hnot_ae).symm
      _ = ∫⁻ _ in S, (∞ : ℝ≥0∞) ∂μ := (setLIntegral_const S ∞).symm
      _ ≤ ∫⁻ x in S, _root_.InformationTheory.klDiv (κ x) (η x) ∂μ := by
          refine setLIntegral_mono' hS_meas fun x hx ↦ ?_
          rw [_root_.InformationTheory.klDiv_of_not_ac hx]
      _ ≤ ∫⁻ x, _root_.InformationTheory.klDiv (κ x) (η x) ∂μ := setLIntegral_le_lintegral _ _

/-- **Integral chain rule for Kullback-Leibler divergence** when $\mathcal{X}$ is countable or
$\mathcal{Y}$ is countably generated:
$\mathrm{KL}(\mu \otimes_m \kappa, \nu \otimes_m \eta) =
\mathrm{KL}(\mu, \nu) + \mathrm{KL}(\kappa, \eta \mid \mu)$. -/
theorem klDiv_compProd_eq_add_condKernelKLDiv
    {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    (μ ν : Measure 𝓧) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel 𝓧 𝓨) [IsMarkovKernel κ] [IsMarkovKernel η] :
    _root_.InformationTheory.klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) =
      _root_.InformationTheory.klDiv μ ν + condKernelKLDiv κ η μ := by
  rw [klDiv_compProd_chain_rule, klDiv_compProd_right_eq_condKernelKLDiv]

end KullbackLeiblerChainRules

/-! ### Conditioning Increases Divergence -/

section ConditioningIncreasesDivergence

universe u

/-- A divergence functional $D(\mu, \nu) \in [0, \infty]$ on probability measures satisfies the
data-processing divergence axioms if $D(\mu, \mu) = 0$ for all probability measures $\mu$ and
$D(\xi \circ_m \rho_1, \xi \circ_m \rho_2) \le D(\rho_1, \rho_2)$ for every Markov kernel $\xi$
and probability measures $\rho_1, \rho_2$. -/
def IsDataProcessingDivergence
    (D : ∀ {𝓧 : Type u} [MeasurableSpace 𝓧], Measure 𝓧 → Measure 𝓧 → ℝ≥0∞) : Prop :=
  (∀ {𝓧 : Type u} [MeasurableSpace 𝓧] (μ : Measure 𝓧) [IsProbabilityMeasure μ],
    D μ μ = 0) ∧
  (∀ {𝓧 𝓨 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (ξ : Kernel 𝓧 𝓨) [IsMarkovKernel ξ]
    (ρ₁ ρ₂ : Measure 𝓧) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂],
    D (ξ ∘ₘ ρ₁) (ξ ∘ₘ ρ₂) ≤ D ρ₁ ρ₂)

/-- Definitional unfolding of `IsDataProcessingDivergence`. -/
lemma isDataProcessingDivergence_def
    (D : ∀ {𝓧 : Type u} [MeasurableSpace 𝓧], Measure 𝓧 → Measure 𝓧 → ℝ≥0∞) :
    IsDataProcessingDivergence D ↔
      (∀ {𝓧 : Type u} [MeasurableSpace 𝓧] (μ : Measure 𝓧) [IsProbabilityMeasure μ],
        D μ μ = 0) ∧
      (∀ {𝓧 𝓨 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
        (ξ : Kernel 𝓧 𝓨) [IsMarkovKernel ξ]
        (ρ₁ ρ₂ : Measure 𝓧) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂],
        D (ξ ∘ₘ ρ₁) (ξ ∘ₘ ρ₂) ≤ D ρ₁ ρ₂) := Iff.rfl

/-- **Conditioning increases divergence**: any data-processing divergence $D$ satisfies
$D(\kappa \circ_m \mu, \eta \circ_m \mu) \le D(\mu \otimes_m \kappa, \mu \otimes_m \eta)$
for every probability measure $\mu$ and Markov kernels $\kappa, \eta$. -/
theorem IsDataProcessingDivergence.comp_le_compProd
    {D : ∀ {𝓧 : Type u} [MeasurableSpace 𝓧], Measure 𝓧 → Measure 𝓧 → ℝ≥0∞}
    (hD : IsDataProcessingDivergence D)
    {𝓧 𝓨 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (κ η : Kernel 𝓧 𝓨) [IsMarkovKernel κ] [IsMarkovKernel η] :
    D (κ ∘ₘ μ) (η ∘ₘ μ) ≤ D (μ ⊗ₘ κ) (μ ⊗ₘ η) := by
  let ξ : Kernel (𝓧 × 𝓨) 𝓨 := Kernel.deterministic Prod.snd measurable_snd
  have hcomp_eq : ∀ ζ : Kernel 𝓧 𝓨, [IsMarkovKernel ζ] → ξ ∘ₘ (μ ⊗ₘ ζ) = ζ ∘ₘ μ := by
    intro ζ _
    rw [Measure.deterministic_comp_eq_map, ← Measure.snd, Measure.snd_compProd]
  rw [← hcomp_eq κ, ← hcomp_eq η]
  exact hD.2 ξ (μ ⊗ₘ κ) (μ ⊗ₘ η)

/-- Kullback-Leibler divergence satisfies the data-processing divergence axioms. -/
theorem isDataProcessingDivergence_klDiv :
    IsDataProcessingDivergence (fun {_} _ μ ν ↦ _root_.InformationTheory.klDiv μ ν) :=
  ⟨fun μ _ ↦ _root_.InformationTheory.klDiv_self μ,
   fun ξ _ ρ₁ ρ₂ _ _ ↦ _root_.InformationTheory.klDiv_comp_right_le ρ₁ ρ₂ ξ⟩

/-- **Conditioning increases Kullback-Leibler divergence**:
$\mathrm{KL}(\kappa \circ_m \mu, \eta \circ_m \mu) \le
\mathrm{KL}(\mu \otimes_m \kappa, \mu \otimes_m \eta)$. -/
theorem klDiv_comp_le_klDiv_compProd
    {𝓧 𝓨 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (κ η : Kernel 𝓧 𝓨) [IsMarkovKernel κ] [IsMarkovKernel η] :
    _root_.InformationTheory.klDiv (κ ∘ₘ μ) (η ∘ₘ μ) ≤
      _root_.InformationTheory.klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) :=
  isDataProcessingDivergence_klDiv.comp_le_compProd μ κ η

/-- In the countable or countably generated setting, conditioning increases KL divergence with
respect to the integral conditional KL divergence:
$\mathrm{KL}(\kappa \circ_m \mu, \eta \circ_m \mu) \le \mathrm{KL}(\kappa, \eta \mid \mu)$. -/
theorem klDiv_comp_le_condKernelKLDiv
    {𝓧 𝓨 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (κ η : Kernel 𝓧 𝓨) [IsMarkovKernel κ] [IsMarkovKernel η] :
    _root_.InformationTheory.klDiv (κ ∘ₘ μ) (η ∘ₘ μ) ≤ condKernelKLDiv κ η μ := by
  rw [← klDiv_compProd_right_eq_condKernelKLDiv μ κ η]
  exact klDiv_comp_le_klDiv_compProd μ κ η

/-- For any order $\alpha \in [0, \infty]$, Rényi divergence `renyiDiv α` satisfies the
data-processing divergence axioms (and hence conditioning increases Rényi divergence in its
composition-product form). -/
theorem isDataProcessingDivergence_renyiDiv (α : ℝ≥0∞) :
    IsDataProcessingDivergence (fun {_} _ μ ν ↦ _root_.InformationTheory.renyiDiv α μ ν) :=
  ⟨fun μ _ ↦ _root_.InformationTheory.renyiDiv_self α μ,
   fun ξ _ _ _ _ _ ↦ _root_.InformationTheory.renyiDiv_comp_right_le α ξ⟩

/-- Kullback-Leibler divergence coincides with Csiszár $f$-divergence for the convex generator
$f(t) = t \log t$ on arbitrary probability measures. -/
theorem csiszarFDiv_mul_log_eq_klDiv
    {𝓧 : Type*} [MeasurableSpace 𝓧]
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    _root_.InformationTheory.csiszarFDiv (fun t : ℝ ↦ t * Real.log t) μ ν =
      _root_.InformationTheory.klDiv μ ν :=
  _root_.InformationTheory.csiszarFDiv_mul_log μ ν

/-- Every Csiszár $f$-divergence with $f$ convex on $(0, \infty)$ and $f(1) = 0$ satisfies the
data-processing divergence axioms (and hence conditioning increases $f$-divergence). -/
theorem isDataProcessingDivergence_csiszarFDiv
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    IsDataProcessingDivergence (fun {_} _ μ ν ↦ _root_.InformationTheory.csiszarFDiv f μ ν) :=
  ⟨fun μ _ ↦ _root_.InformationTheory.csiszarFDiv_self hf1 μ,
   fun ξ _ ρ₁ ρ₂ _ _ ↦ _root_.InformationTheory.csiszarFDiv_comp_right_le hf hf1 ρ₁ ρ₂ ξ⟩

/-- When $\mathcal{X}$ is countable or $\mathcal{Y}$ is countably generated, the composition-product
conditional $f$-divergence $D_f(\mu \otimes_m \kappa, \mu \otimes_m \eta)$ coincides with the
integral conditional $f$-divergence $\int_{x \in \mathcal{X}} D_f(\kappa(x), \eta(x)) \, d\mu(x)$.
-/
theorem csiszarFDiv_compProd_right_eq_lintegral
    {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (μ : Measure 𝓧) [IsFiniteMeasure μ]
    (κ η : Kernel 𝓧 𝓨) [IsFiniteKernel κ] [IsFiniteKernel η] :
    _root_.InformationTheory.csiszarFDiv f (μ ⊗ₘ κ) (μ ⊗ₘ η) =
      ∫⁻ x, _root_.InformationTheory.csiszarFDiv f (κ x) (η x) ∂μ :=
  _root_.InformationTheory.csiszarFDiv_compProd_right hf μ κ η

/-- When $\mathcal{X}$ is countable or $\mathcal{Y}$ is countably generated, conditioning increases
Csiszár $f$-divergence with respect to the integral conditional $f$-divergence:
$D_f(\kappa \circ_m \mu, \eta \circ_m \mu) \le
\int_{x \in \mathcal{X}} D_f(\kappa(x), \eta(x)) \, d\mu(x)$. -/
theorem csiszarFDiv_comp_le_lintegral
    {𝓧 𝓨 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (κ η : Kernel 𝓧 𝓨) [IsMarkovKernel κ] [IsMarkovKernel η] :
    _root_.InformationTheory.csiszarFDiv f (κ ∘ₘ μ) (η ∘ₘ μ) ≤
      ∫⁻ x, _root_.InformationTheory.csiszarFDiv f (κ x) (η x) ∂μ := by
  calc _root_.InformationTheory.csiszarFDiv f (κ ∘ₘ μ) (η ∘ₘ μ)
      ≤ _root_.InformationTheory.csiszarFDiv f (μ ⊗ₘ κ) (μ ⊗ₘ η) :=
        (isDataProcessingDivergence_csiszarFDiv hf hf1).comp_le_compProd μ κ η
    _ = ∫⁻ x, _root_.InformationTheory.csiszarFDiv f (κ x) (η x) ∂μ :=
        csiszarFDiv_compProd_right_eq_lintegral hf μ κ η

end ConditioningIncreasesDivergence

/-! ### Rényi Divergence and Non-Coincidence of Conditional Definitions -/

section RenyiDivergenceConditional

/-- For $\alpha \in (0, 1)$ and finite measures $\mu, \nu$ with nonzero Hellinger integral
$H_\alpha(\mu \Vert \nu) \ne 0$, the Rényi divergence $R_\alpha(\mu, \nu)$ equals
$\frac{1}{\alpha - 1} \log \left( \int \left(\frac{d\mu}{d(\mu + \nu)}\right)^\alpha
\left(\frac{d\nu}{d(\mu + \nu)}\right)^{1 - \alpha} \, d(\mu + \nu) \right)$. -/
theorem renyiDiv_eq_log_integral_rnDeriv_add
    {𝓧 : Type*} [MeasurableSpace 𝓧] (μ ν : Measure 𝓧)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hH0 : _root_.InformationTheory.hellingerIntegral α μ ν ≠ 0) :
    _root_.InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν =
      ENNReal.ofReal ((1 / (α - 1)) * Real.log (∫ x,
        ((μ.rnDeriv (μ + ν) x).toReal) ^ α *
          ((ν.rnDeriv (μ + ν) x).toReal) ^ (1 - α) ∂(μ + ν))) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  have hν_ac : ν ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
  set H := _root_.InformationTheory.hellingerIntegral α μ ν
  have hHtop : H ≠ ∞ := by
    have hle := _root_.InformationTheory.hellingerIntegral_le_rpow_mul_rpow
      (μ := μ) (ν := ν) hα₀ hα₁
    exact (hle.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hα₀.le (measure_ne_top μ _))
      (ENNReal.rpow_lt_top_of_nonneg h1α.le (measure_ne_top ν _)))).ne
  have hHpos : 0 < H.toReal := ENNReal.toReal_pos hH0 hHtop
  let f : 𝓧 → ℝ := fun x ↦
    ((μ.rnDeriv (μ + ν) x).toReal) ^ α * ((ν.rnDeriv (μ + ν) x).toReal) ^ (1 - α)
  have hf_meas : Measurable f := by fun_prop
  have hf_nonneg : ∀ x, 0 ≤ f x := fun _ ↦
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hH_lint : H = ∫⁻ x, ENNReal.ofReal (f x) ∂(μ + ν) := by
    rw [show H = _root_.InformationTheory.hellingerIntegral α μ ν from rfl,
      _root_.InformationTheory.hellingerIntegral_eq_lintegral_rnDeriv_mul hν_ac hα₀ hα₁]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top μ (μ + ν), Measure.rnDeriv_ne_top ν (μ + ν)]
      with x hμx hνx
    dsimp only [f]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα₀.le,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1α.le,
      ENNReal.ofReal_toReal hμx, ENNReal.ofReal_toReal hνx]
  have hf_int : Integrable f (μ + ν) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [Real.eNorm_eq_ofReal (hf_nonneg _)]
    rw [← hH_lint]
    exact lt_top_iff_ne_top.2 hHtop
  have hH_toReal : H.toReal = ∫ x, f x ∂(μ + ν) := by
    have hofReal : H = ENNReal.ofReal (∫ x, f x ∂(μ + ν)) :=
      hH_lint.trans (ofReal_integral_eq_lintegral_ofReal hf_int
        (Filter.Eventually.of_forall hf_nonneg)).symm
    rw [hofReal, ENNReal.toReal_ofReal (integral_nonneg hf_nonneg)]
  rw [_root_.InformationTheory.renyiDiv_ofReal hα₀ hα₁.ne μ ν]
  change (((α - 1)⁻¹ : ℝ) * ENNReal.log H).toENNReal = _
  rw [← ENNReal.ofReal_toReal hHtop, ENNReal.log_ofReal H.toReal,
    ite_eq_right (not_le.2 hHpos), ← EReal.coe_mul, EReal.real_coe_toENNReal, one_div, hH_toReal]

private noncomputable def renyiCounterexamplePrior : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

private noncomputable def renyiCounterexampleKernel : Kernel Bool Bool where
  toFun b := bif b then (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
    else Measure.dirac false
  measurable' := Measurable.of_discrete

private lemma renyiCounterexampleKernel_false :
    renyiCounterexampleKernel false = Measure.dirac false := rfl

private lemma renyiCounterexampleKernel_true :
    renyiCounterexampleKernel true =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true := rfl

private instance instIsProbabilityMeasureRenyiCounterexamplePrior :
    IsProbabilityMeasure renyiCounterexamplePrior := ⟨by
  simp only [renyiCounterexamplePrior, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.inv_two_add_inv_two⟩

private instance instIsMarkovKernelRenyiCounterexampleKernel :
    IsMarkovKernel renyiCounterexampleKernel := ⟨fun b ↦ by
  cases b
  · rw [renyiCounterexampleKernel_false]
    infer_instance
  · rw [renyiCounterexampleKernel_true]
    exact inferInstanceAs (IsProbabilityMeasure renyiCounterexamplePrior)⟩

/-- For Rényi divergence at order $\alpha = 1/2$, the composition-product conditional Rényi
divergence $R_{1/2}(\mu \otimes_m \kappa, \mu \otimes_m \eta)$ does not coincide with the integral
conditional Rényi divergence $\int R_{1/2}(\kappa(x), \eta(x)) \, d\mu(x)$. -/
theorem exists_renyiDiv_compProd_ne_lintegral :
    ∃ (μ : Measure Bool) (κ η : Kernel Bool Bool),
      IsProbabilityMeasure μ ∧ IsMarkovKernel κ ∧ IsMarkovKernel η ∧
      _root_.InformationTheory.renyiDiv (ENNReal.ofReal (1 / 2)) (μ ⊗ₘ κ) (μ ⊗ₘ η) ≠
        ∫⁻ x, _root_.InformationTheory.renyiDiv (ENNReal.ofReal (1 / 2)) (κ x) (η x) ∂μ := by
  let μ := renyiCounterexamplePrior
  let κ : Kernel Bool Bool := Kernel.id
  let η := renyiCounterexampleKernel
  refine ⟨μ, κ, η, inferInstance, inferInstance, inferInstance, ?_⟩
  have hhalf_eq : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  have hpos1 : (0 : ℝ≥0∞) < 2⁻¹ := ENNReal.inv_pos.2 ENNReal.ofNat_ne_top
  rw [hhalf_eq]
  have h_rhs : ∫⁻ x, _root_.InformationTheory.renyiDiv (1 / 2) (κ x) (η x) ∂μ =
      ENNReal.ofReal (Real.log 2 / 2) := by
    have hfalse : _root_.InformationTheory.renyiDiv (1 / 2) (κ false) (η false) = 0 := by
      have heq : κ false = η false := by
        rw [Kernel.id_apply, renyiCounterexampleKernel_false]
      rw [heq, _root_.InformationTheory.renyiDiv_self]
    have haff_true : _root_.InformationTheory.ehellingerAffinity (κ true) (η true) =
        ENNReal.ofReal (Real.sqrt (1 / 2)) := by
      rw [_root_.InformationTheory.ehellingerAffinity_def,
        _root_.InformationTheory.hellingerIntegral_fintype_of_pos_of_le_one
          (κ true) (by norm_num) (by norm_num),
        Finset.sum_filter, Fintype.sum_bool]
      have hκ_t : (κ true) {true} = 1 := by simp [κ, Kernel.id_apply]
      have hκ_f : (κ true) {false} = 0 := by simp [κ, Kernel.id_apply]
      have hη_t : (η true) {true} = 2⁻¹ := by
        rw [show η true = renyiCounterexampleKernel true from rfl,
          renyiCounterexampleKernel_true]
        simp [_root_.add_apply, _root_.smul_apply,
          Measure.dirac_apply' _ (MeasurableSet.singleton true)]
      have hη_f : (η true) {false} = 2⁻¹ := by
        rw [show η true = renyiCounterexampleKernel true from rfl,
          renyiCounterexampleKernel_true]
        simp [_root_.add_apply, _root_.smul_apply,
          Measure.dirac_apply' _ (MeasurableSet.singleton false)]
      rw [hη_t, hη_f, ite_eq_left hpos1, ite_eq_left hpos1, hκ_t, hκ_f,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), zero_mul, add_zero,
        ENNReal.one_rpow, one_mul, h12, Real.sqrt_eq_rpow, one_div,
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) (by positivity),
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have htrue : _root_.InformationTheory.renyiDiv (1 / 2) (κ true) (η true) =
        ENNReal.ofReal (Real.log 2) := by
      have hsqrt_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.2 (by norm_num)
      rw [_root_.InformationTheory.renyiDiv_half, haff_true,
        ENNReal.log_ofReal _, ite_eq_right (not_le.2 hsqrt_pos), ← EReal.coe_neg,
        EReal.real_coe_toENNReal, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul zero_le_two]
      congr 1
      rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num), one_div, Real.log_inv]
      ring
    rw [lintegral_fintype, Fintype.sum_bool, htrue, hfalse, zero_mul, add_zero]
    have hμ_t : μ {true} = 2⁻¹ := by
      simp [μ, renyiCounterexamplePrior, _root_.add_apply, _root_.smul_apply,
        Measure.dirac_apply' _ (MeasurableSet.singleton true)]
    rw [hμ_t, mul_comm, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos zero_lt_two,
      ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
    congr 1
    ring
  have h_lhs_aff : _root_.InformationTheory.ehellingerAffinity (μ ⊗ₘ κ) (μ ⊗ₘ η) =
      ENNReal.ofReal (1 / 2 + Real.sqrt (1 / 8)) := by
    rw [_root_.InformationTheory.ehellingerAffinity_def,
      _root_.InformationTheory.hellingerIntegral_fintype_of_pos_of_le_one
        (μ ⊗ₘ κ) (by norm_num) (by norm_num),
      Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    have h_meas : ∀ (ζ : Kernel Bool Bool) [IsMarkovKernel ζ] (x y : Bool),
        (μ ⊗ₘ ζ) {(x, y)} = 2⁻¹ * ζ x {y} := by
      intro ζ _ x y
      rw [← Set.singleton_prod_singleton,
        Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
        lintegral_singleton, mul_comm]
      congr 1
      cases x <;> simp [μ, renyiCounterexamplePrior, _root_.add_apply, _root_.smul_apply,
        Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    have hκ_ff : (μ ⊗ₘ κ) {(false, false)} = 2⁻¹ := by
      simp [h_meas κ false false, κ, Kernel.id_apply]
    have hκ_ft : (μ ⊗ₘ κ) {(false, true)} = 0 := by
      simp [h_meas κ false true, κ, Kernel.id_apply]
    have hκ_tf : (μ ⊗ₘ κ) {(true, false)} = 0 := by
      simp [h_meas κ true false, κ, Kernel.id_apply]
    have hκ_tt : (μ ⊗ₘ κ) {(true, true)} = 2⁻¹ := by
      simp [h_meas κ true true, κ, Kernel.id_apply]
    have hη_ff : (μ ⊗ₘ η) {(false, false)} = 2⁻¹ := by
      rw [h_meas η false false, show η false = renyiCounterexampleKernel false from rfl,
        renyiCounterexampleKernel_false]
      simp
    have hη_ft : (μ ⊗ₘ η) {(false, true)} = 0 := by
      rw [h_meas η false true, show η false = renyiCounterexampleKernel false from rfl,
        renyiCounterexampleKernel_false]
      simp
    have hη_tf : (μ ⊗ₘ η) {(true, false)} = 2⁻¹ * 2⁻¹ := by
      rw [h_meas η true false, show η true = renyiCounterexampleKernel true from rfl,
        renyiCounterexampleKernel_true]
      simp [_root_.add_apply, _root_.smul_apply,
        Measure.dirac_apply' _ (MeasurableSet.singleton false)]
    have hη_tt : (μ ⊗ₘ η) {(true, true)} = 2⁻¹ * 2⁻¹ := by
      rw [h_meas η true true, show η true = renyiCounterexampleKernel true from rfl,
        renyiCounterexampleKernel_true]
      simp [_root_.add_apply, _root_.smul_apply,
        Measure.dirac_apply' _ (MeasurableSet.singleton true)]
    have hpos2 : (0 : ℝ≥0∞) < 2⁻¹ * 2⁻¹ := ENNReal.mul_pos hpos1.ne' hpos1.ne'
    rw [hη_tt, hη_tf, hη_ft, hη_ff, ite_eq_left hpos2, ite_eq_left hpos2,
      ite_eq_right (lt_irrefl _), ite_eq_left hpos1, hκ_tt, hκ_tf, hκ_ff,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), zero_mul, add_zero, h12]
    have hterm1 : (2⁻¹ : ℝ≥0∞) ^ (1 / 2 : ℝ) * (2⁻¹ * 2⁻¹) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt (1 / 8)) := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        show (2⁻¹ : ℝ≥0∞) * (2⁻¹ * 2⁻¹) = ENNReal.ofReal (1 / 8) by
          rw [show (1 / 8 : ℝ) = 2⁻¹ * (2⁻¹ * 2⁻¹) by norm_num,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
        Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    have hterm2 : (2⁻¹ : ℝ≥0∞) ^ (1 / 2 : ℝ) * (2⁻¹ : ℝ≥0∞) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.rpow_add _ _ hpos1.ne' (by simp),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one, one_div,
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [hterm1, hterm2, zero_add, add_comm,
      ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _)]
  rw [h_rhs]
  intro heq
  have hexp := _root_.InformationTheory.exp_mul_renyiDiv
    (μ := μ ⊗ₘ κ) (ν := μ ⊗ₘ η) (α := 1 / 2)
    (by simp) (by norm_num) (by simp)
  have hhalf_toReal : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [heq, hhalf_toReal, show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    EReal.coe_ennreal_ofReal, max_eq_left (by positivity), ← EReal.coe_mul, EReal.exp_coe,
    ← _root_.InformationTheory.ehellingerAffinity_def, h_lhs_aff] at hexp
  have hreal : Real.exp (-(1 / 2) * (Real.log 2 / 2)) = 1 / 2 + Real.sqrt (1 / 8) :=
    (ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _) (by positivity)).1 hexp
  have hexp4 : (Real.exp (-(1 / 2) * (Real.log 2 / 2))) ^ 4 = 1 / 2 := by
    rw [← Real.exp_nat_mul,
      show (4 : ℕ) * (-(1 / 2) * (Real.log 2 / 2)) = -Real.log 2 by push_cast; ring,
      Real.exp_neg, Real.exp_log zero_lt_two, one_div]
  have hsqrt_gt : (7 / 20 : ℝ) < Real.sqrt (1 / 8) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 7 / 20)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hsum_gt : (17 / 20 : ℝ) < 1 / 2 + Real.sqrt (1 / 8) := by linarith
  have hpow_gt : (17 / 20 : ℝ) ^ 4 < (1 / 2 + Real.sqrt (1 / 8)) ^ 4 := by
    gcongr
  rw [← hreal, hexp4] at hpow_gt
  norm_num at hpow_gt

end RenyiDivergenceConditional

end Papers.arxiv_2510_04070.InformationTheory
