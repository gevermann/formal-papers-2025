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

public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Kernel.Disintegration.CDFToKernel
public import Mathlib.Probability.Kernel.Disintegration.Density
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Posterior
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Disintegration, Radon-Nikodym Theorem, and Conditional Distributions

This module formalizes the disintegration and conditional-distribution theory for Markov kernels
from Rémy Degenne, *"Markov kernels in Mathlib's probability library"* (`arXiv:2510.04070v2`),
under standard Lean axioms:

* Countably generated measurable spaces (`MeasurableSpace.CountablyGenerated`,
  `countablyGenerated_iff`) and standard Borel spaces (`StandardBorelSpace`,
  `standardBorelSpace_iff`), including measurable embeddings into `ℝ` (`embeddingReal`).
* The disintegration predicate `ProbabilityTheory.Kernel.IsCondKernel`, almost-everywhere
  uniqueness and invariance under almost-everywhere equality (`isCondKernel_ae_probabilityMeasure`),
  reduction to `ℝ` via `embeddingReal` (`isCondKernel_of_map_embeddingReal`), conditional kernel
  cumulative distribution functions (`IsCondKernelCDF`, `isCondKernelCDF_iff`,
  `toKernel_disintegrates_of_isCondKernelCDF`, `condKernelCDF_disintegrates_real`), existence of
  Markov conditional kernels (`Kernel.condKernel`, `condKernel_disintegrate`) for finite kernels
  into standard Borel spaces, and the finite measure disintegration corollaries
  (`finite_measure_isCondKernel_exists`, `finite_measure_disintegration`).
* Kernels with density (`Kernel.withDensity`, `withDensity_apply_set`), the kernel Radon-Nikodym
  and Lebesgue decomposition theorem (`Kernel.rnDeriv`, `Kernel.singularPart`,
  `rnDeriv_ae_eq_measure_rnDeriv`), the kernel density existence theorem (`Kernel.density`), and
  its dominated and absolutely continuous corollaries.
* Regular conditional probability distributions (`ProbabilityTheory.condDistrib`), conditional
  expectation kernels (`ProbabilityTheory.condExpKernel`), and posterior kernels
  (`ProbabilityTheory.posterior`, `κ†μ`) with Bayes' theorem.

All declarations are proved under standard Lean axioms.

## Main declarations

* `countablyGenerated_iff`, `standardBorelSpace_iff`, `standardBorel_countablyGenerated`,
  `standardBorel_measurableEquiv_subset_real`, `standardBorel_measurableEmbedding_real`,
  `isCondKernel_of_map_embeddingReal`, `isCondKernelCDF_iff`,
  `toKernel_disintegrates_of_isCondKernelCDF`, `condKernelCDF_disintegrates_real`,
  `countableOrCountablyGenerated_of_or`
* `isCondKernel_iff`, `isCondKernel_ae_probabilityMeasure`, `isCondKernel_ae_eq`,
  `isCondKernel_ae_eq_of_isCondKernel`, `isCondKernel_congr_ae`,
  `exists_markov_isCondKernel_ae_eq`, `kernel_isCondKernel_exists`, `kernel_disintegration`,
  `condKernel_disintegrate`, `measure_isCondKernel_iff`, `finite_measure_isCondKernel_exists`,
  `finite_measure_disintegration`, `measure_condKernel_ae_unique`
* `withDensity_apply_set`, `kernel_le_add_right`, `kernel_radon_nikodym`,
  `kernel_singularPart_decomposition`, `rnDeriv_ae_eq_measure_rnDeriv`,
  `kernel_density_exists`, `kernel_density_of_le`, `kernel_withDensity_rnDeriv_of_ac`
* `condDistrib_isMarkovKernel`, `compProd_map_condDistrib_eq`, `condDistrib_comp_map_eq`,
  `condDistrib_ae_unique`, `condExpKernel_isMarkovKernel`,
  `condExp_ae_eq_integral_condExpKernel_eq`, `condExpKernel_set_ae_eq_condExp`
* `posterior_isMarkovKernel`, `compProd_posterior_eq_map_swap_eq`, `posterior_ae_unique`,
  `posterior_comp_prior`, `posterior_involutive`, `posterior_eq_withDensity_eq`,
  `posterior_eq_withDensity_of_countable_eq`, `posterior_singleton_of_countable`

## Source correspondence

Corresponds to Section 3 (`\label{sec:disintegration}`), including Definition 1
(`\label{def:standardBorel}`), Theorem 1 (`\label{thm:disintegration}`), Theorem 2
(`\label{thm:radon-nikodym}`), Theorem 3 (`\label{thm:density}`), and Corollary 1
(`\label{cor:density_rn}`), of `kernel.tex` (`arXiv:2510.04070v2`).
-/

@[expose] public section

namespace Papers.arxiv_2510_04070.Disintegration

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

/-! ### Countably Generated and Standard Borel Spaces -/

/-- A measurable space `(𝓧, m)` has a countably generated `σ`-algebra if and only if there exists
a countable collection of measurable sets generating `m`. -/
theorem countablyGenerated_iff (𝓧 : Type*) [m : MeasurableSpace 𝓧] :
    MeasurableSpace.CountablyGenerated 𝓧 ↔
      ∃ b : Set (Set 𝓧), b.Countable ∧ (∀ s ∈ b, MeasurableSet s) ∧
        m = MeasurableSpace.generateFrom b := by
  refine ⟨fun ⟨⟨b, hb, hm⟩⟩ ↦ ⟨b, hb, fun s hs ↦ ?_, hm⟩,
    fun ⟨b, hb, _, hm⟩ ↦ ⟨⟨b, hb, hm⟩⟩⟩
  rw [MeasurableSet, hm]
  exact measurableSet_generateFrom hs

/-- A measurable space `𝓧` is a standard Borel space if and only if there exists a Polish
topology on `𝓧` whose Borel `σ`-algebra coincides with the measurable space structure on `𝓧`. -/
theorem standardBorelSpace_iff (𝓧 : Type*) [MeasurableSpace 𝓧] :
    StandardBorelSpace 𝓧 ↔
      ∃ (_ : TopologicalSpace 𝓧), PolishSpace 𝓧 ∧ BorelSpace 𝓧 := by
  refine ⟨fun ⟨⟨τ, hb, hp⟩⟩ ↦ ⟨τ, hp, hb⟩, fun ⟨τ, hp, hb⟩ ↦ ⟨⟨τ, hb, hp⟩⟩⟩

/-- Every standard Borel space has a countably generated `σ`-algebra. -/
theorem standardBorel_countablyGenerated (𝓧 : Type*) [MeasurableSpace 𝓧]
    [StandardBorelSpace 𝓧] : MeasurableSpace.CountablyGenerated 𝓧 :=
  inferInstance

/-- Any standard Borel space is measurably isomorphic to a measurable subset of `ℝ`. -/
theorem standardBorel_measurableEquiv_subset_real (𝓧 : Type*) [MeasurableSpace 𝓧]
    [StandardBorelSpace 𝓧] :
    ∃ s : Set ℝ, MeasurableSet s ∧ Nonempty (𝓧 ≃ᵐ s) :=
  exists_subset_real_measurableEquiv 𝓧

/-- Every standard Borel space admits a measurable embedding into `ℝ` via `embeddingReal`. -/
theorem standardBorel_measurableEmbedding_real (𝓧 : Type*) [MeasurableSpace 𝓧]
    [StandardBorelSpace 𝓧] :
    MeasurableEmbedding (embeddingReal 𝓧) :=
  measurableEmbedding_embeddingReal 𝓧

/-- Reduction of kernel disintegration to `ℝ` via `embeddingReal`: if `𝓩` is standard Borel and
`η.map (embeddingReal 𝓩)` disintegrates `κ.map (Prod.map id (embeddingReal 𝓩))`, then `η`
disintegrates `κ`. -/
theorem isCondKernel_of_map_embeddingReal {𝓧 𝓨 𝓩 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    (κ : Kernel 𝓧 (𝓨 × 𝓩)) (η : Kernel (𝓧 × 𝓨) 𝓩)
    [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (h_real : (κ.map (Prod.map id (embeddingReal 𝓩))).fst ⊗ₖ (η.map (embeddingReal 𝓩)) =
      κ.map (Prod.map id (embeddingReal 𝓩))) :
    Kernel.IsCondKernel κ η := by
  let f : 𝓩 → ℝ := embeddingReal 𝓩
  have hf : MeasurableEmbedding f := measurableEmbedding_embeddingReal 𝓩
  let g : 𝓨 × 𝓩 → 𝓨 × ℝ := Prod.map id f
  have hg : MeasurableEmbedding g := MeasurableEmbedding.id.prodMap hf
  have hfst : (κ.map g).fst = κ.fst := by
    ext x B hB
    rw [Kernel.fst_apply, Measure.map_apply measurable_fst hB,
      Kernel.map_apply' _ hg.measurable _ (measurable_fst hB),
      Kernel.fst_apply, Measure.map_apply measurable_fst hB]
    rfl
  have hmap : (κ.fst ⊗ₖ η).map g = (κ.map g).fst ⊗ₖ (η.map f) := by
    rw [hfst]
    ext x S hS
    rw [Kernel.map_apply' _ hg.measurable _ hS,
      Kernel.compProd_apply (hg.measurable hS),
      Kernel.compProd_apply hS]
    refine lintegral_congr fun y ↦ ?_
    rw [Kernel.map_apply' _ hf.measurable _ (measurable_prodMk_left hS)]
    rfl
  constructor
  ext x S hS
  have h_eq := congr_arg (fun μ ↦ μ (g '' S))
    (DFunLike.congr_fun (hmap.trans h_real) x)
  rw [Kernel.map_apply' _ hg.measurable _ (hg.measurableSet_image.mpr hS),
    Kernel.map_apply' _ hg.measurable _ (hg.measurableSet_image.mpr hS),
    Set.preimage_image_eq S hg.injective] at h_eq
  exact h_eq

/-- Characterization of a conditional kernel cumulative distribution function
`ProbabilityTheory.IsCondKernelCDF f κ ν` for `f : 𝓧 × 𝓨 → StieltjesFunction ℝ`: pointwise
measurability on `𝓧 × 𝓨`, `ν x`-integrability, limits `0` at `-∞` and `1` at `+∞`, and set-integral
recovery `(κ x).real (B ×ˢ Iic z)`. -/
theorem isCondKernelCDF_iff {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (f : 𝓧 × 𝓨 → StieltjesFunction ℝ) (κ : Kernel 𝓧 (𝓨 × ℝ)) (ν : Kernel 𝓧 𝓨) :
    IsCondKernelCDF f κ ν ↔
      (∀ z : ℝ, Measurable fun p ↦ f p z) ∧
      (∀ (x : 𝓧) (z : ℝ), Integrable (fun y ↦ f (x, y) z) (ν x)) ∧
      (∀ p : 𝓧 × 𝓨, Tendsto (f p) atTop (𝓝 1)) ∧
      (∀ p : 𝓧 × 𝓨, Tendsto (f p) atBot (𝓝 0)) ∧
      (∀ (x : 𝓧) {B : Set 𝓨}, MeasurableSet B → ∀ z : ℝ,
        ∫ y in B, f (x, y) z ∂(ν x) = (κ x).real (B ×ˢ Iic z)) :=
  ⟨fun h ↦ ⟨h.measurable, h.integrable, h.tendsto_atTop_one, h.tendsto_atBot_zero,
      fun x {_} hB z ↦ h.setIntegral x hB z⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun x {_} hB z ↦ h5 x hB z⟩⟩

/-- Any conditional kernel CDF `f` of `κ` with respect to `ν` induces via Stieltjes measures a
Markov kernel `hf.toKernel f : Kernel (𝓧 × 𝓨) ℝ` satisfying `ν ⊗ₖ hf.toKernel f = κ`. -/
theorem toKernel_disintegrates_of_isCondKernelCDF {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] {f : 𝓧 × 𝓨 → StieltjesFunction ℝ}
    {κ : Kernel 𝓧 (𝓨 × ℝ)} [IsFiniteKernel κ] {ν : Kernel 𝓧 𝓨} [IsSFiniteKernel ν]
    (hf : IsCondKernelCDF f κ ν) :
    IsMarkovKernel (hf.toKernel f) ∧
      (∀ p : 𝓧 × 𝓨, hf.toKernel f p = (f p).measure) ∧
      ν ⊗ₖ hf.toKernel f = κ :=
  ⟨inferInstance, fun _ ↦ rfl, compProd_toKernel hf⟩

/-- When `𝓨` has a countably generated `σ`-algebra, `Kernel.condKernelCDF κ` is a conditional
kernel CDF of `κ : Kernel 𝓧 (𝓨 × ℝ)` with respect to `κ.fst`, built from rational interval
densities `q ↦ Kernel.density κ κ.fst p.1 p.2 (Iic q)`, and its Stieltjes Markov kernel
`Kernel.condKernelReal κ` disintegrates `κ`. -/
theorem condKernelCDF_disintegrates_real {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace.CountablyGenerated 𝓨] (κ : Kernel 𝓧 (𝓨 × ℝ)) [IsFiniteKernel κ] :
    IsRatCondKernelCDF (fun (p : 𝓧 × 𝓨) (q : ℚ) ↦ Kernel.density κ κ.fst p.1 p.2 (Iic q))
        κ κ.fst ∧
      IsCondKernelCDF (Kernel.condKernelCDF κ) κ κ.fst ∧
      IsMarkovKernel (Kernel.condKernelReal κ) ∧
      κ.fst ⊗ₖ Kernel.condKernelReal κ = κ :=
  ⟨Kernel.isRatCondKernelCDF_density_Iic κ,
   Kernel.isCondKernelCDF_condKernelCDF κ,
   inferInstance,
   Kernel.compProd_fst_condKernelReal κ⟩

/-- If either `𝓧` is countable or `𝓨` has a countably generated `σ`-algebra, then the pair
`(𝓧, 𝓨)` satisfies `MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨`. -/
theorem countableOrCountablyGenerated_of_or {𝓧 𝓨 : Type*} [MeasurableSpace 𝓨]
    (h : Countable 𝓧 ∨ MeasurableSpace.CountablyGenerated 𝓨) :
    MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨 :=
  ⟨h⟩

/-! ### Conditional Kernels and Kernel Disintegration -/

/-- Characterization of `ProbabilityTheory.Kernel.IsCondKernel`: `η` disintegrates `κ` if and only
if `κ.fst ⊗ₖ η = κ`. -/
theorem isCondKernel_iff {𝓧 𝓨 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] (κ : Kernel 𝓧 (𝓨 × 𝓩)) (η : Kernel (𝓧 × 𝓨) 𝓩) :
    Kernel.IsCondKernel κ η ↔ κ.fst ⊗ₖ η = κ :=
  ⟨fun h ↦ h.disintegrate, fun h ↦ ⟨h⟩⟩

/-- If `η` is a conditional kernel for `κ` and `κ.fst` is finite, then for every `x : 𝓧`,
`η (x, y)` is a probability measure for `κ.fst x`-almost every `y`. -/
theorem isCondKernel_ae_probabilityMeasure {𝓧 𝓨 𝓩 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] (κ : Kernel 𝓧 (𝓨 × 𝓩))
    (η : Kernel (𝓧 × 𝓨) 𝓩) [IsFiniteKernel κ.fst] [Kernel.IsCondKernel κ η] (x : 𝓧) :
    ∀ᵐ y ∂(κ.fst x), IsProbabilityMeasure (η (x, y)) :=
  Kernel.IsCondKernel.isProbabilityMeasure_ae κ η x

/-- Almost-everywhere uniqueness of conditional kernels: any finite kernel `η` disintegrating `κ`
agrees `κ.fst x`-almost everywhere with `κ.condKernel` for every `x : 𝓧`. -/
theorem isCondKernel_ae_eq {𝓧 𝓨 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    {κ : Kernel 𝓧 (𝓨 × 𝓩)} [IsFiniteKernel κ] {η : Kernel (𝓧 × 𝓨) 𝓩}
    [IsFiniteKernel η] [Kernel.IsCondKernel κ η] (x : 𝓧) :
    ∀ᵐ y ∂(κ.fst x), η (x, y) = κ.condKernel (x, y) :=
  eq_condKernel_of_kernel_eq_compProd (Kernel.disintegrate κ η) x

/-- Any two finite conditional kernels of a kernel `κ` with finite first marginal `κ.fst` are
`κ.fst x`-almost everywhere equal for every `x : 𝓧`, provided either `𝓨` is countable or `𝓩` is
countably generated. -/
theorem isCondKernel_ae_eq_of_isCondKernel {𝓧 𝓨 𝓩 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓨 𝓩]
    {κ : Kernel 𝓧 (𝓨 × 𝓩)} [IsFiniteKernel κ.fst]
    {η η' : Kernel (𝓧 × 𝓨) 𝓩} [IsFiniteKernel η] [IsFiniteKernel η']
    [Kernel.IsCondKernel κ η] [Kernel.IsCondKernel κ η'] (x : 𝓧) :
    ∀ᵐ y ∂(κ.fst x), η (x, y) = η' (x, y) := by
  have h_eq : κ.fst x ⊗ₘ Kernel.sectR η x = κ.fst x ⊗ₘ Kernel.sectR η' x := by
    rw [← Kernel.compProd_apply_eq_compProd_sectR, ← Kernel.compProd_apply_eq_compProd_sectR,
      Kernel.disintegrate κ η, Kernel.disintegrate κ η']
  exact Kernel.ae_eq_of_compProd_eq h_eq

/-- Almost-everywhere invariance of disintegration: if `η` disintegrates `κ` and `η'` is
`κ.fst x`-almost everywhere equal to `η` for all `x`, then `η'` also disintegrates `κ`. -/
theorem isCondKernel_congr_ae {𝓧 𝓨 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] {κ : Kernel 𝓧 (𝓨 × 𝓩)} {η η' : Kernel (𝓧 × 𝓨) 𝓩}
    [IsSFiniteKernel η] [IsSFiniteKernel η'] [Kernel.IsCondKernel κ η]
    (h : ∀ x : 𝓧, ∀ᵐ y ∂(κ.fst x), η (x, y) = η' (x, y)) :
    Kernel.IsCondKernel κ η' :=
  ⟨(Kernel.compProd_congr h).symm.trans (Kernel.disintegrate κ η)⟩

/-- On general measurable spaces with nonempty `𝓩`, whenever `κ` has finite first marginal `κ.fst`
and admits an s-finite conditional kernel `η`, there exists a Markov conditional kernel `η'`
disintegrating `κ` that agrees `κ.fst x`-almost everywhere with `η` for every `x : 𝓧`. -/
theorem exists_markov_isCondKernel_ae_eq {𝓧 𝓨 𝓩 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] [Nonempty 𝓩]
    {κ : Kernel 𝓧 (𝓨 × 𝓩)} [IsFiniteKernel κ.fst]
    {η : Kernel (𝓧 × 𝓨) 𝓩} [IsSFiniteKernel η] [Kernel.IsCondKernel κ η] :
    ∃ η' : Kernel (𝓧 × 𝓨) 𝓩,
      IsMarkovKernel η' ∧ Kernel.IsCondKernel κ η' ∧
        ∀ x : 𝓧, ∀ᵐ y ∂(κ.fst x), η (x, y) = η' (x, y) := by
  classical
  let S : Set (𝓧 × 𝓨) := {p | η p Set.univ = 1}
  have hS : MeasurableSet S :=
    (Kernel.measurable_coe η MeasurableSet.univ) (measurableSet_singleton (1 : ℝ≥0∞))
  let η' : Kernel (𝓧 × 𝓨) 𝓩 :=
    Kernel.piecewise hS η (Kernel.const (𝓧 × 𝓨) (Measure.dirac (Classical.arbitrary 𝓩)))
  have hη'_markov : IsMarkovKernel η' := ⟨fun p ↦ ⟨by
    rw [Kernel.piecewise_apply']
    split_ifs with hp
    · exact hp
    · simp⟩⟩
  have hae : ∀ x : 𝓧, ∀ᵐ y ∂(κ.fst x), η (x, y) = η' (x, y) := fun x ↦ by
    filter_upwards [isCondKernel_ae_probabilityMeasure κ η x] with y hy
    have hp : (x, y) ∈ S := hy.measure_univ
    simp [η', Kernel.piecewise_apply, hp]
  exact ⟨η', hη'_markov, isCondKernel_congr_ae hae, hae⟩

/-- Kernel disintegration without Markov requirement (removing nonemptiness of `𝓩`): if `𝓩` is a
standard Borel space and either `𝓧` is countable or `𝓨` has a countably generated `σ`-algebra,
then every finite kernel `κ : Kernel 𝓧 (𝓨 × 𝓩)` admits a finite conditional kernel
`η : Kernel (𝓧 × 𝓨) 𝓩` with `κ.fst ⊗ₖ η = κ`. -/
theorem kernel_isCondKernel_exists {𝓧 𝓨 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    (κ : Kernel 𝓧 (𝓨 × 𝓩)) [IsFiniteKernel κ] :
    ∃ η : Kernel (𝓧 × 𝓨) 𝓩, IsFiniteKernel η ∧ Kernel.IsCondKernel κ η := by
  rcases isEmpty_or_nonempty 𝓩 with h𝓩 | h𝓩
  · refine ⟨0, inferInstance, ⟨?_⟩⟩
    have : IsEmpty (𝓨 × 𝓩) := ⟨fun p ↦ h𝓩.false p.2⟩
    ext x s _
    simp [Measure.eq_zero_of_isEmpty]
  · exact ⟨κ.condKernel, inferInstance, inferInstance⟩

/-- Kernel disintegration theorem: if `𝓩` is a nonempty standard Borel space and either `𝓧` is
countable or `𝓨` has a countably generated `σ`-algebra, then every finite kernel
`κ : Kernel 𝓧 (𝓨 × 𝓩)` admits a Markov conditional kernel `η : Kernel (𝓧 × 𝓨) 𝓩` with
`κ.fst ⊗ₖ η = κ`. -/
theorem kernel_disintegration {𝓧 𝓨 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    (κ : Kernel 𝓧 (𝓨 × 𝓩)) [IsFiniteKernel κ] :
    ∃ η : Kernel (𝓧 × 𝓨) 𝓩, IsMarkovKernel η ∧ Kernel.IsCondKernel κ η :=
  ⟨κ.condKernel, inferInstance, inferInstance⟩

/-- Explicit disintegration identity for `Kernel.condKernel`: `κ.fst ⊗ₖ κ.condKernel = κ`. -/
theorem condKernel_disintegrate {𝓧 𝓨 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    (κ : Kernel 𝓧 (𝓨 × 𝓩)) [IsFiniteKernel κ] :
    κ.fst ⊗ₖ κ.condKernel = κ :=
  Kernel.disintegrate κ κ.condKernel

/-- Characterization of measure disintegration `MeasureTheory.Measure.IsCondKernel`: `η`
disintegrates `ρ` if and only if `ρ.fst ⊗ₘ η = ρ`. -/
theorem measure_isCondKernel_iff {𝓨 𝓩 : Type*} [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    (ρ : Measure (𝓨 × 𝓩)) (η : Kernel 𝓨 𝓩) :
    Measure.IsCondKernel ρ η ↔ ρ.fst ⊗ₘ η = ρ :=
  ⟨fun h ↦ h.disintegrate, fun h ↦ ⟨h⟩⟩

/-- Finite measure disintegration without codomain nonemptiness: if `𝓩` is a standard Borel
space, then every finite measure `ρ : Measure (𝓨 × 𝓩)` admits a finite conditional kernel
`η : Kernel 𝓨 𝓩` with `ρ.fst ⊗ₘ η = ρ`. -/
theorem finite_measure_isCondKernel_exists {𝓨 𝓩 : Type*} [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    (ρ : Measure (𝓨 × 𝓩)) [IsFiniteMeasure ρ] :
    ∃ η : Kernel 𝓨 𝓩, IsFiniteKernel η ∧ Measure.IsCondKernel ρ η := by
  rcases isEmpty_or_nonempty 𝓩 with h𝓩 | h𝓩
  · refine ⟨0, inferInstance, ⟨?_⟩⟩
    have : IsEmpty (𝓨 × 𝓩) := ⟨fun p ↦ h𝓩.false p.2⟩
    ext s _
    simp [Measure.eq_zero_of_isEmpty]
  · exact ⟨ρ.condKernel, inferInstance, inferInstance⟩

/-- Finite measure disintegration corollary: if `𝓩` is a nonempty standard Borel space, then
every finite measure `ρ : Measure (𝓨 × 𝓩)` admits a Markov kernel `η : Kernel 𝓨 𝓩` with
`ρ.fst ⊗ₘ η = ρ`, instantiated by `ρ.condKernel`. -/
theorem finite_measure_disintegration {𝓨 𝓩 : Type*} [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (ρ : Measure (𝓨 × 𝓩)) [IsFiniteMeasure ρ] :
    ∃ η : Kernel 𝓨 𝓩, IsMarkovKernel η ∧ ρ.fst ⊗ₘ η = ρ :=
  ⟨ρ.condKernel, inferInstance, Measure.disintegrate ρ ρ.condKernel⟩

/-- Almost-everywhere uniqueness of conditional kernels for finite measures. -/
theorem measure_condKernel_ae_unique {𝓨 𝓩 : Type*} [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {ρ : Measure (𝓨 × 𝓩)} [IsFiniteMeasure ρ] {η : Kernel 𝓨 𝓩} [IsFiniteKernel η]
    (hη : ρ = ρ.fst ⊗ₘ η) :
    ∀ᵐ y ∂ρ.fst, η y = ρ.condKernel y :=
  eq_condKernel_of_measure_eq_compProd η hη

/-! ### Kernels with Density, Radon-Nikodym Theorem, and Kernel Densities -/

/-- Evaluation of a kernel with density `Kernel.withDensity η f` on a measurable set `B`:
`(f · η)(x)(B) = ∫⁻ y in B, f (x, y) ∂(η x)`. -/
theorem withDensity_apply_set {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (η : Kernel 𝓧 𝓨) [IsSFiniteKernel η] {f : 𝓧 → 𝓨 → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (x : 𝓧) (B : Set 𝓨) :
    Kernel.withDensity η f x B = ∫⁻ y in B, f x y ∂(η x) :=
  Kernel.withDensity_apply' η hf x B

/-- Every kernel `κ` is dominated by `κ + η`, as used in deriving the Radon-Nikodym theorem
from the dominated density corollary. -/
theorem kernel_le_add_right {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (κ η : Kernel 𝓧 𝓨) :
    κ ≤ κ + η :=
  fun _ _ ↦ le_self_add

/-- Kernel Radon-Nikodym and Lebesgue decomposition theorem: when `𝓧` is countable or `𝓨` is
countably generated, for finite kernels `κ, η : Kernel 𝓧 𝓨`, `Kernel.rnDeriv κ η` is jointly
measurable, `Kernel.singularPart κ η` is a finite kernel pointwise mutually singular with `η`,
and `η.withDensity (Kernel.rnDeriv κ η) + Kernel.singularPart κ η = κ`. -/
theorem kernel_radon_nikodym {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    (κ η : Kernel 𝓧 𝓨) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable (Function.uncurry (Kernel.rnDeriv κ η)) ∧
      IsFiniteKernel (Kernel.singularPart κ η) ∧
      (∀ x : 𝓧, Kernel.singularPart κ η x ⟂ₘ η x) ∧
      η.withDensity (Kernel.rnDeriv κ η) + Kernel.singularPart κ η = κ :=
  ⟨Kernel.measurable_rnDeriv κ η,
    inferInstance,
    Kernel.mutuallySingular_singularPart κ η,
    Kernel.rnDeriv_add_singularPart κ η⟩

/-- Pointwise Lebesgue decomposition and mutual singularity witness for `Kernel.singularPart`. -/
theorem kernel_singularPart_decomposition {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    (κ η : Kernel 𝓧 𝓨) [IsFiniteKernel κ] [IsFiniteKernel η] (x : 𝓧) :
    (∀ {B : Set 𝓨}, MeasurableSet B →
        (∫⁻ y in B, Kernel.rnDeriv κ η x y ∂(η x)) + Kernel.singularPart κ η x B = κ x B) ∧
      ∃ S : Set 𝓨, MeasurableSet S ∧ η x S = 0 ∧ Kernel.singularPart κ η x Sᶜ = 0 := by
  refine ⟨fun {B} hB ↦ ?_, (Kernel.mutuallySingular_singularPart κ η x).symm⟩
  have hdec := congr_arg (fun μ ↦ μ B)
    (DFunLike.congr_fun (Kernel.rnDeriv_add_singularPart κ η) x)
  simpa [Kernel.withDensity_apply' η (Kernel.measurable_rnDeriv κ η) x B] using hdec

/-- For each `x : 𝓧`, the kernel Radon-Nikodym derivative `Kernel.rnDeriv κ η x` agrees
`η x`-almost everywhere with the measure Radon-Nikodym derivative `∂(κ x)/∂(η x)`. -/
theorem rnDeriv_ae_eq_measure_rnDeriv {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    (κ η : Kernel 𝓧 𝓨) [IsFiniteKernel κ] [IsFiniteKernel η] (x : 𝓧) :
    Kernel.rnDeriv κ η x =ᵐ[η x] (κ x).rnDeriv (η x) :=
  Kernel.rnDeriv_eq_rnDeriv_measure

/-- Existence of densities for finite kernels: when `𝓨` has a countably generated `σ`-algebra
and `κ : Kernel 𝓧 (𝓨 × 𝓩)` and `ν : Kernel 𝓧 𝓨` are finite kernels with `κ.fst ≤ ν`,
`Kernel.density κ ν` is jointly measurable on `𝓧 × 𝓨` for every measurable `C : Set 𝓩` and
satisfies `∫ y in B, Kernel.density κ ν x y C ∂(ν x) = (κ x).real (B ×ˢ C)`. -/
theorem kernel_density_exists {𝓧 𝓨 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] [MeasurableSpace.CountablyGenerated 𝓨]
    (κ : Kernel 𝓧 (𝓨 × 𝓩)) (ν : Kernel 𝓧 𝓨) [IsFiniteKernel ν] (hκν : κ.fst ≤ ν) :
    (∀ {C : Set 𝓩}, MeasurableSet C →
        Measurable (fun p : 𝓧 × 𝓨 ↦ Kernel.density κ ν p.1 p.2 C)) ∧
      ∀ (x : 𝓧) {B : Set 𝓨} {C : Set 𝓩}, MeasurableSet B → MeasurableSet C →
        ∫ y in B, Kernel.density κ ν x y C ∂(ν x) = (κ x).real (B ×ˢ C) :=
  ⟨fun hC ↦ Kernel.measurable_density κ ν hC,
    fun x {_} {_} hB hC ↦ Kernel.setIntegral_density hκν x hC hB⟩

/-- Dominated kernel density corollary: applying `kernel_density_exists` with `𝓩 = Unit`, if `𝓨`
has a countably generated `σ`-algebra and `κ ≤ η` are finite kernels `𝓧 ↝ 𝓨`, there exists a
nonnegative jointly measurable function `d : 𝓧 → 𝓨 → ℝ` such that
`∫ y in B, d x y ∂(η x) = (κ x).real B` for every `x : 𝓧` and measurable `B : Set 𝓨`. -/
theorem kernel_density_of_le {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace.CountablyGenerated 𝓨]
    (κ η : Kernel 𝓧 𝓨) [IsFiniteKernel η] (hκη : κ ≤ η) :
    ∃ d : 𝓧 → 𝓨 → ℝ,
      Measurable (Function.uncurry d) ∧
      (∀ x y, 0 ≤ d x y) ∧
      ∀ (x : 𝓧) {B : Set 𝓨}, MeasurableSet B → ∫ y in B, d x y ∂(η x) = (κ x).real B := by
  let g : 𝓨 → 𝓨 × Unit := fun y ↦ (y, ())
  have hg : Measurable g := measurable_id.prodMk measurable_const
  let κ' : Kernel 𝓧 (𝓨 × Unit) := κ.map g
  have hfst : κ'.fst = κ := by
    ext x B hB
    rw [Kernel.fst_apply, Measure.map_apply measurable_fst hB,
      Kernel.map_apply' _ hg _ (measurable_fst hB)]
    rfl
  have hle : κ'.fst ≤ η := hfst ▸ hκη
  refine ⟨fun x y ↦ Kernel.density κ' η x y univ,
    Kernel.measurable_density κ' η MeasurableSet.univ,
    fun x y ↦ Kernel.density_nonneg hle x y univ,
    fun x {B} hB ↦ ?_⟩
  rw [Kernel.setIntegral_density hle x MeasurableSet.univ hB]
  simp only [measureReal_def, κ', Kernel.map_apply' _ hg _ (hB.prod MeasurableSet.univ)]
  have hpre : g ⁻¹' (B ×ˢ univ) = B := by
    ext y
    simp [g]
  rw [hpre]

/-- Extension of the dominated kernel density property to pointwise absolute continuity:
when `∀ x, κ x ≪ η x`, `η.withDensity (Kernel.rnDeriv κ η) = κ` and
`∫⁻ y in B, Kernel.rnDeriv κ η x y ∂(η x) = κ x B` for every `x : 𝓧` and measurable
`B : Set 𝓨`. -/
theorem kernel_withDensity_rnDeriv_of_ac {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    (κ η : Kernel 𝓧 𝓨) [IsFiniteKernel κ] [IsFiniteKernel η]
    (h_ac : ∀ x : 𝓧, κ x ≪ η x) :
    η.withDensity (Kernel.rnDeriv κ η) = κ ∧
      ∀ (x : 𝓧) {B : Set 𝓨}, MeasurableSet B →
        ∫⁻ y in B, Kernel.rnDeriv κ η x y ∂(η x) = κ x B :=
  ⟨Kernel.ext fun x ↦ Kernel.withDensity_rnDeriv_eq (h_ac x),
    fun x {_} hB ↦ Kernel.setLIntegral_rnDeriv (h_ac x) hB⟩

/-! ### Conditional Distributions and Conditional Expectation Kernel -/

/-- `ProbabilityTheory.condDistrib Y X μ` is a Markov kernel when `𝓨` is a nonempty standard
Borel space and `μ` is a finite measure. -/
theorem condDistrib_isMarkovKernel {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    (Y : Ω → 𝓨) (X : Ω → 𝓧) (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsMarkovKernel (condDistrib Y X μ) :=
  inferInstance

/-- Fundamental disintegration identity for conditional distributions:
`(μ.map X) ⊗ₘ condDistrib Y X μ = μ.map (fun ω ↦ (X ω, Y ω))`. -/
theorem compProd_map_condDistrib_eq {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    (μ.map X) ⊗ₘ condDistrib Y X μ = μ.map (fun ω ↦ (X ω, Y ω)) :=
  compProd_map_condDistrib hX hY

/-- Marginal recovery from a regular conditional distribution:
`condDistrib Y X μ ∘ₘ (μ.map X) = μ.map Y`. -/
theorem condDistrib_comp_map_eq {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    condDistrib Y X μ ∘ₘ (μ.map X) = μ.map Y :=
  condDistrib_comp_map hX hY

/-- Almost-everywhere uniqueness of the regular conditional probability distribution
`condDistrib Y X μ`. -/
theorem condDistrib_ae_unique {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {η : Kernel 𝓧 𝓨} [IsFiniteKernel η]
    (hη : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X) ⊗ₘ η) :
    condDistrib Y X μ =ᵐ[μ.map X] η :=
  condDistrib_ae_eq_of_measure_eq_compProd hX hY hη

/-- `ProbabilityTheory.condExpKernel μ m` is a Markov kernel on any standard Borel space `Ω`. -/
theorem condExpKernel_isMarkovKernel {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsMarkovKernel (condExpKernel μ m) :=
  inferInstance

/-- The conditional expectation `μ[f | m]` of an integrable Banach-space-valued function `f`
with respect to a sub-`σ`-algebra `m ≤ mΩ` is `μ`-almost everywhere equal to integration against
`condExpKernel μ m`. -/
theorem condExp_ae_eq_integral_condExpKernel_eq {Ω E : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Ω → E} (hm : m ≤ mΩ) (hf_int : Integrable f μ) :
    μ[f | m] =ᵐ[μ] fun ω ↦ ∫ y, f y ∂condExpKernel μ m ω :=
  condExp_ae_eq_integral_condExpKernel hm hf_int

/-- For any measurable set `B`, `(condExpKernel μ m ω).real B` provides a kernel-consolidated
version of the conditional probability `μ⟦B | m⟧`. -/
theorem condExpKernel_set_ae_eq_condExp {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {B : Set Ω} (hB : MeasurableSet B) :
    (fun ω ↦ (condExpKernel μ m ω).real B) =ᵐ[μ] μ⟦B | m⟧ :=
  condExpKernel_ae_eq_condExp hm hB

/-! ### Posterior Kernel and Bayes' Theorem -/

/-- The posterior kernel `κ†μ` (`ProbabilityTheory.posterior κ μ`) is a Markov kernel. -/
theorem posterior_isMarkovKernel {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    (κ : Kernel 𝓧 𝓨) (μ : Measure 𝓧) [IsFiniteMeasure μ] [IsFiniteKernel κ] :
    IsMarkovKernel (κ†μ) :=
  inferInstance

/-- Defining disintegration property of the posterior kernel:
`(κ ∘ₘ μ) ⊗ₘ κ†μ = (μ ⊗ₘ κ).map Prod.swap`. -/
theorem compProd_posterior_eq_map_swap_eq {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    (κ : Kernel 𝓧 𝓨) (μ : Measure 𝓧) [IsFiniteMeasure μ] [IsFiniteKernel κ] :
    (κ ∘ₘ μ) ⊗ₘ κ†μ = (μ ⊗ₘ κ).map Prod.swap :=
  compProd_posterior_eq_map_swap

/-- Almost-everywhere uniqueness of the posterior kernel `κ†μ`. -/
theorem posterior_ae_unique {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    {κ : Kernel 𝓧 𝓨} {μ : Measure 𝓧} [IsFiniteMeasure μ] [IsFiniteKernel κ]
    {η : Kernel 𝓨 𝓧} [IsFiniteKernel η]
    (h : (κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap) :
    η =ᵐ[κ ∘ₘ μ] κ†μ :=
  ae_eq_posterior_of_compProd_eq h

/-- Recovering the prior from the posterior: for any Markov kernel `κ`, `(κ†μ) ∘ₘ (κ ∘ₘ μ) = μ`. -/
theorem posterior_comp_prior {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    (κ : Kernel 𝓧 𝓨) [IsMarkovKernel κ] (μ : Measure 𝓧) [IsFiniteMeasure μ] :
    (κ†μ) ∘ₘ (κ ∘ₘ μ) = μ :=
  posterior_comp_self

/-- Involutivity of Bayesian inversion: for a Markov kernel `κ` between nonempty standard Borel
spaces, `(κ†μ)†(κ ∘ₘ μ) =ᵐ[μ] κ`. -/
theorem posterior_involutive {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    (κ : Kernel 𝓧 𝓨) [IsMarkovKernel κ] (μ : Measure 𝓧) [IsFiniteMeasure μ] :
    (κ†μ)†(κ ∘ₘ μ) =ᵐ[μ] κ :=
  posterior_posterior

/-- Bayes' theorem for kernels: if `κ x ≪ κ ∘ₘ μ` for `μ`-almost every `x`, then for
`κ ∘ₘ μ`-almost every `y`, `(κ†μ) y` has density `x ↦ κ.rnDeriv (Kernel.const 𝓧 (κ ∘ₘ μ)) x y`
with respect to the prior `μ`. -/
theorem posterior_eq_withDensity_eq {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    {κ : Kernel 𝓧 𝓨} {μ : Measure 𝓧} [IsFiniteMeasure μ] [IsFiniteKernel κ]
    (h_ac : ∀ᵐ x ∂μ, κ x ≪ κ ∘ₘ μ) :
    ∀ᵐ y ∂(κ ∘ₘ μ),
      (κ†μ) y = μ.withDensity (fun x ↦ κ.rnDeriv (Kernel.const 𝓧 (κ ∘ₘ μ)) x y) :=
  posterior_eq_withDensity h_ac

/-- Bayes' theorem in the countable parameter case: when `𝓧` is countable, for `κ ∘ₘ μ`-almost
every `y`, `(κ†μ) y = μ.withDensity (fun x ↦ (κ x).rnDeriv (κ ∘ₘ μ) y)`. -/
theorem posterior_eq_withDensity_of_countable_eq {𝓧 𝓨 : Type*} [Countable 𝓧]
    [MeasurableSpace 𝓧] [Nonempty 𝓧] [StandardBorelSpace 𝓧] [MeasurableSpace 𝓨]
    (κ : Kernel 𝓧 𝓨) [IsFiniteKernel κ] (μ : Measure 𝓧) [IsFiniteMeasure μ] :
    ∀ᵐ y ∂(κ ∘ₘ μ), (κ†μ) y = μ.withDensity (fun x ↦ (κ x).rnDeriv (κ ∘ₘ μ) y) :=
  posterior_eq_withDensity_of_countable κ μ

/-- Pointwise Bayes formula on singletons for countable parameter spaces: for `κ ∘ₘ μ`-almost
every `y`, `(κ†μ) y {x} = μ {x} * (κ x).rnDeriv (κ ∘ₘ μ) y` for all `x : 𝓧`. -/
theorem posterior_singleton_of_countable {𝓧 𝓨 : Type*} [Countable 𝓧]
    [MeasurableSpace 𝓧] [Nonempty 𝓧] [StandardBorelSpace 𝓧] [MeasurableSpace 𝓨]
    (κ : Kernel 𝓧 𝓨) [IsFiniteKernel κ] (μ : Measure 𝓧) [IsFiniteMeasure μ] :
    ∀ᵐ y ∂(κ ∘ₘ μ), ∀ x : 𝓧, (κ†μ) y {x} = μ {x} * (κ x).rnDeriv (κ ∘ₘ μ) y := by
  filter_upwards [posterior_eq_withDensity_of_countable κ μ] with y hy x
  rw [hy]
  simp

end Papers.arxiv_2510_04070.Disintegration
