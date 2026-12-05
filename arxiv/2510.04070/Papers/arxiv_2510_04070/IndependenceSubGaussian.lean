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

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Independence.Kernel.IndepFun
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Probability.Kernel.Composition.KernelLemmas

/-!
# Kernel Independence and Sub-Gaussian Random Variables

This module formalizes Sections 4 and 5 of Rémy Degenne's paper on Markov kernels in Mathlib:

* **Independence and conditional independence**:
  - Equivalence of unconditional independence `ProbabilityTheory.IndepFun` with the product
    formula `P (X ⁻¹' A ∩ Y ⁻¹' B) = P (X ⁻¹' A) * P (Y ⁻¹' B)`
    (`indepFun_iff_measure_inter_eq_mul`), and of conditional independence
    `ProbabilityTheory.CondIndepFun` with the almost-sure conditional expectation product
    formula (`condIndepFun_iff_ae_condExp_inter_eq_mul`).
  - Kernel-based conditional independence `ProbabilityTheory.Kernel.IndepFun` characterized via
    `μ`-almost everywhere factorization `κ t (X ⁻¹' A ∩ Y ⁻¹' B) = κ t (X ⁻¹' A) * κ t (Y ⁻¹' B)`
    (`kernel_indepFun_iff_ae_inter_eq_mul`), together with specialization to unconditional
    independence via `Kernel.const Unit P` and `Measure.dirac ()`
    (`indepFun_iff_kernel_const_dirac`) and to conditional independence via `condExpKernel P m`
    and `P.trim hm` (`condIndepFun_iff_kernel_condExpKernel`,
    `ae_condExp_inter_eq_mul_of_kernel_indepFun`).
  - Commutation with the copy kernel `(κ ∥ₖ κ) ∘ₖ Kernel.copy 𝓧 = Kernel.copy 𝓨 ∘ₖ κ` for
    deterministic kernels `κ = Kernel.deterministic f hf` (`deterministic_parallelComp_copy`),
    its standard Borel converse (`exists_deterministic_of_parallelComp_copy`,
    `parallelComp_copy_iff_exists_deterministic`), and an explicit counterexample via a fair-coin
    Markov kernel `fairCoinKernel : Kernel Unit Bool` showing that non-deterministic Markov kernels
    fail this identity (`fairCoinKernel_parallelComp_copy_ne`, `fairCoinKernel_not_deterministic`).
  - Characterization of conditional independence given a random variable `Z` via conditional
    distributions `condDistrib` and `Kernel.prodMkRight`
    (`condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight`).

* **Sub-Gaussian random variables with respect to kernels**:
  - Unconditional sub-Gaussianity `ProbabilityTheory.HasSubgaussianMGF` (`hasSubgaussianMGF_iff`)
    and Hoeffding's concentration inequality for independent sub-Gaussian random variables
    (`hoeffding_inequality_of_iIndepFun`).
  - Kernel sub-Gaussianity `ProbabilityTheory.Kernel.HasSubgaussianMGF`
    (`kernel_hasSubgaussianMGF_iff`), recovering both unconditional sub-Gaussianity
    (`hasSubgaussianMGF_iff_kernel_const_dirac`) and conditional sub-Gaussianity
    (`hasCondSubgaussianMGF_iff_kernel`, `hasCondSubgaussianMGF_iff`,
    `ae_condExp_exp_mul_le_of_kernel_hasSubgaussianMGF`).
  - Equivalence between strong integrability with respect to `κ ∘ₘ μ` and weak `μ`-almost
    everywhere integrability paired with integrability of `t ↦ ∫ y, ‖f y‖ ∂κ t`
    (`integrable_comp_iff_ae_integrable_and_integrable_norm`,
    `ae_integrable_of_integrable_comp`), and strictness of strong over weak integrability
    (`exists_ae_integrable_not_integrable_comp`).
  - Additivity of sub-Gaussianity under composition-product `κ ⊗ₖ η`
    (`kernel_hasSubgaussianMGF_add_compProd`) and reduction of nested almost-everywhere statements
    to `ν ⊗ₘ κ` (`ae_ae_iff_ae_compProd`).

All declarations are proved under standard Lean axioms.

## Main declarations

* `indepFun_iff_measure_inter_eq_mul`, `condIndepFun_iff_ae_condExp_inter_eq_mul`
* `kernel_indepFun_iff_ae_inter_eq_mul`, `indepFun_iff_kernel_const_dirac`,
  `condIndepFun_iff_kernel_condExpKernel`, `ae_condExp_inter_eq_mul_of_kernel_indepFun`
* `deterministic_parallelComp_copy`, `measure_mem_zero_or_one_of_parallelComp_copy`,
  `exists_deterministic_of_parallelComp_copy`, `parallelComp_copy_iff_exists_deterministic`,
  `fairCoinDist`, `fairCoinKernel`, `fairCoinKernel_not_deterministic`,
  `fairCoinKernel_parallelComp_copy_ne`, `condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight`
* `hasSubgaussianMGF_iff`, `hoeffding_inequality_of_iIndepFun`, `kernel_hasSubgaussianMGF_iff`,
  `hasSubgaussianMGF_iff_kernel_const_dirac`, `hasCondSubgaussianMGF_iff_kernel`,
  `hasCondSubgaussianMGF_iff`, `ae_condExp_exp_mul_le_of_kernel_hasSubgaussianMGF`,
  `integrable_comp_iff_ae_integrable_and_integrable_norm`, `ae_integrable_of_integrable_comp`,
  `exists_ae_integrable_not_integrable_comp`, `kernel_hasSubgaussianMGF_add_compProd`,
  `ae_ae_iff_ae_compProd`

## Source correspondence

Corresponds to Sections 4 and 5 (`\label{sec:independence}`, `\label{def:independence}`,
`\label{def:kernel-independence}`, `\label{sec:subGaussian}`, `\label{def:subGaussian_kernel}`) of
`kernel.tex` (`arXiv:2510.04070v2`).
-/

@[expose] public section

namespace Papers.arxiv_2510_04070.IndependenceSubGaussian

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal ProbabilityTheory

/-! ### Independence and Conditional Independence -/

section Independence

universe u v w

variable {Ω : Type u} {𝓧 : Type v} {𝓨 : Type w}
  {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]

/-- Two random variables `X : Ω → 𝓧` and `Y : Ω → 𝓨` are independent under a measure `P` if and
only if `P (X ⁻¹' A ∩ Y ⁻¹' B) = P (X ⁻¹' A) * P (Y ⁻¹' B)` for all measurable sets `A` of `𝓧`
and `B` of `𝓨`. -/
theorem indepFun_iff_measure_inter_eq_mul (X : Ω → 𝓧) (Y : Ω → 𝓨) (P : Measure Ω) :
    IndepFun X Y P ↔
      ∀ A B, MeasurableSet A → MeasurableSet B →
        P (X ⁻¹' A ∩ Y ⁻¹' B) = P (X ⁻¹' A) * P (Y ⁻¹' B) := by
  rw [IndepFun_iff]
  refine ⟨fun h A B hA hB ↦ h _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩, ?_⟩
  rintro h _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  exact h A B hA hB

/-- On a standard Borel space `Ω` with finite measure `P`, two measurable random variables
`X : Ω → 𝓧` and `Y : Ω → 𝓨` are conditionally independent given a sub-`σ`-algebra `m ≤ mΩ` if
and only if for all measurable sets `A` of `𝓧` and `B` of `𝓨`,
`P[(X ⁻¹' A ∩ Y ⁻¹' B).indicator 1 | m] =ᵐ[P]`
`P[(X ⁻¹' A).indicator 1 | m] * P[(Y ⁻¹' B).indicator 1 | m]`. -/
theorem condIndepFun_iff_ae_condExp_inter_eq_mul
    {m : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (hm : m ≤ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} (hX : Measurable X) (hY : Measurable Y) :
    CondIndepFun m hm X Y P ↔
      ∀ A B, MeasurableSet A → MeasurableSet B →
        P[(X ⁻¹' A ∩ Y ⁻¹' B).indicator (1 : Ω → ℝ) | m] =ᵐ[P]
          P[(X ⁻¹' A).indicator (1 : Ω → ℝ) | m] * P[(Y ⁻¹' B).indicator (1 : Ω → ℝ) | m] := by
  rw [condIndepFun_iff m hm X Y hX hY P]
  refine ⟨fun h A B hA hB ↦ h _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩, ?_⟩
  rintro h _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  exact h A B hA hB

end Independence

section KernelIndependence

universe u t v w

variable {𝓣 : Type t} {Ω : Type u} {𝓧 : Type v} {𝓨 : Type w}
  {m𝓣 : MeasurableSpace 𝓣}
  [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]

/-- Two random variables `X : Ω → 𝓧` and `Y : Ω → 𝓨` are conditionally independent given a kernel
`κ : Kernel 𝓣 Ω` and a measure `μ : Measure 𝓣` if and only if for all measurable sets `A` of `𝓧`
and `B` of `𝓨`, for `μ`-almost every `t : 𝓣`,
`κ t (X ⁻¹' A ∩ Y ⁻¹' B) = κ t (X ⁻¹' A) * κ t (Y ⁻¹' B)`. -/
theorem kernel_indepFun_iff_ae_inter_eq_mul {mΩ : MeasurableSpace Ω}
    (X : Ω → 𝓧) (Y : Ω → 𝓨) (κ : Kernel 𝓣 Ω) (μ : Measure 𝓣) :
    Kernel.IndepFun X Y κ μ ↔
      ∀ A B, MeasurableSet A → MeasurableSet B →
        ∀ᵐ t ∂μ, κ t (X ⁻¹' A ∩ Y ⁻¹' B) = κ t (X ⁻¹' A) * κ t (Y ⁻¹' B) :=
  Kernel.indepFun_iff_measure_inter_preimage_eq_mul

/-- Unconditional independence `IndepFun X Y P` is the special case of kernel independence
`Kernel.IndepFun` with the constant kernel `Kernel.const Unit P` from the one-point space `Unit`
and the Dirac measure `Measure.dirac ()`. -/
theorem indepFun_iff_kernel_const_dirac {mΩ : MeasurableSpace Ω}
    (X : Ω → 𝓧) (Y : Ω → 𝓨) (P : Measure Ω) :
    IndepFun X Y P ↔
      Kernel.IndepFun X Y (Kernel.const Unit P) (Measure.dirac ()) :=
  Iff.rfl

/-- On a standard Borel space `Ω` with finite measure `P`, conditional independence
`CondIndepFun m hm X Y P` given a sub-`σ`-algebra `m ≤ mΩ` is the special case of kernel
independence `Kernel.IndepFun` with the conditional expectation kernel `condExpKernel P m` and
the restricted measure `P.trim hm`. -/
theorem condIndepFun_iff_kernel_condExpKernel
    {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (hm : m ≤ mΩ) (X : Ω → 𝓧) (Y : Ω → 𝓨) (P : Measure Ω) [IsFiniteMeasure P] :
    CondIndepFun m hm X Y P ↔
      Kernel.IndepFun X Y (condExpKernel P m) (P.trim hm) :=
  Iff.rfl

/-- Specializing `Kernel.IndepFun` to `condExpKernel P m` and `P.trim hm` recovers the
`P`-almost everywhere conditional expectation factorization of `CondIndepFun`. -/
theorem ae_condExp_inter_eq_mul_of_kernel_indepFun
    {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (hm : m ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} (hX : Measurable X) (hY : Measurable Y)
    (h : Kernel.IndepFun X Y (condExpKernel P m) (P.trim hm))
    {A : Set 𝓧} {B : Set 𝓨} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P[(X ⁻¹' A ∩ Y ⁻¹' B).indicator (1 : Ω → ℝ) | m] =ᵐ[P]
      P[(X ⁻¹' A).indicator (1 : Ω → ℝ) | m] * P[(Y ⁻¹' B).indicator (1 : Ω → ℝ) | m] :=
  (condIndepFun_iff_ae_condExp_inter_eq_mul hm P hX hY).mp h A B hA hB

end KernelIndependence

section CopyCommutation

universe u v

variable {𝓧 : Type u} {𝓨 : Type v} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]

/-- Any deterministic kernel `κ = Kernel.deterministic f hf` commutes with `Kernel.copy`:
`(κ ∥ₖ κ) ∘ₖ Kernel.copy 𝓧 = Kernel.copy 𝓨 ∘ₖ κ`. -/
theorem deterministic_parallelComp_copy {f : 𝓧 → 𝓨} (hf : Measurable f) :
    (Kernel.deterministic f hf ∥ₖ Kernel.deterministic f hf) ∘ₖ Kernel.copy 𝓧 =
      Kernel.copy 𝓨 ∘ₖ Kernel.deterministic f hf := by
  ext x s hs
  rw [Kernel.parallelComp_comp_copy, Kernel.prod_apply' _ _ _ hs,
    Kernel.comp_apply' _ _ _ hs, Kernel.deterministic_apply,
    lintegral_dirac' _ (measurable_measure_prodMk_left hs),
    lintegral_dirac' _ (Kernel.measurable_coe _ hs),
    Kernel.copy_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ (measurable_prodMk_left hs)]
  rfl

/-- Any Markov kernel `κ : Kernel 𝓧 𝓨` satisfying the copy commutation identity
`(κ ∥ₖ κ) ∘ₖ Kernel.copy 𝓧 = Kernel.copy 𝓨 ∘ₖ κ` is `{0, 1}`-valued on every measurable set. -/
theorem measure_mem_zero_or_one_of_parallelComp_copy (κ : Kernel 𝓧 𝓨) [IsMarkovKernel κ]
    (h : (κ ∥ₖ κ) ∘ₖ Kernel.copy 𝓧 = Kernel.copy 𝓨 ∘ₖ κ) (x : 𝓧)
    {B : Set 𝓨} (hB : MeasurableSet B) :
    κ x B = 0 ∨ κ x B = 1 := by
  have hBB : MeasurableSet (B ×ˢ B) := hB.prod hB
  have heval := congrArg (fun ξ : Kernel 𝓧 (𝓨 × 𝓨) ↦ ξ x (B ×ˢ B)) h
  have hlhs : ((κ ∥ₖ κ) ∘ₖ Kernel.copy 𝓧) x (B ×ˢ B) = κ x B * κ x B := by
    rw [Kernel.parallelComp_comp_copy, Kernel.prod_apply_prod]
  have hrhs : (Kernel.copy 𝓨 ∘ₖ κ) x (B ×ˢ B) = κ x B := by
    rw [Kernel.comp_apply' _ _ _ hBB]
    have hcopy : ∀ y : 𝓨, Kernel.copy 𝓨 y (B ×ˢ B) = B.indicator 1 y := by
      intro y
      rw [Kernel.copy_apply, Measure.dirac_apply' _ hBB]
      by_cases hy : y ∈ B <;> simp [hy]
    simp_rw [hcopy]
    exact lintegral_indicator_one hB
  rw [hlhs, hrhs] at heval
  have hle : κ x B ≤ 1 := prob_le_one
  have hne : κ x B ≠ ∞ := measure_ne_top _ _
  lift κ x B to NNReal using hne with r
  have hr2 : r * r = r := ENNReal.coe_injective heval
  have hr_cases : r = 0 ∨ r = 1 := by
    rcases eq_or_ne r 0 with rfl | hr0
    · exact Or.inl rfl
    · exact Or.inr (mul_left_cancel₀ hr0 (by simpa using hr2))
  rcases hr_cases with rfl | rfl <;> simp

private lemma eq_dirac_of_zero_or_one [StandardBorelSpace 𝓨]
    (μ : Measure 𝓨) [IsProbabilityMeasure μ]
    (h01 : ∀ B, MeasurableSet B → μ B = 0 ∨ μ B = 1) :
    ∃ y : 𝓨, μ = Measure.dirac y := by
  let g := embeddingReal 𝓨
  have hg : MeasurableEmbedding g := measurableEmbedding_embeddingReal 𝓨
  let ν : Measure ℝ := Measure.map g μ
  have hν_univ : ν Set.univ = 1 := by
    rw [Measure.map_apply hg.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hν01 : ∀ s : Set ℝ, MeasurableSet s → ν s = 0 ∨ ν s = 1 := by
    intro s hs
    rw [Measure.map_apply hg.measurable hs]
    exact h01 _ (hg.measurable hs)
  let S : Set ℝ := {r : ℝ | ν (Set.Iic r) = 1}
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Set.not_nonempty_iff_eq_empty] at hS_empty
    have h_zero : ∀ n : ℕ, ν (Set.Iic (n : ℝ)) = 0 := by
      intro n
      rcases hν01 _ measurableSet_Iic with h0 | h1
      · exact h0
      · have hmem : (n : ℝ) ∈ S := h1
        rw [hS_empty] at hmem
        exact False.elim hmem
    have h_univ_zero : ν Set.univ = 0 := by
      have huniv : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_gt x
        exact ⟨n, hn.le⟩
      rw [← huniv]
      exact measure_iUnion_null h_zero
    rw [hν_univ] at h_univ_zero
    exact one_ne_zero h_univ_zero
  have hS_bdd : BddBelow S := by
    by_contra hS_not_bdd
    rw [not_bddBelow_iff] at hS_not_bdd
    have h_one : ∀ n : ℕ, ν (Set.Iic (-(n : ℝ))) = 1 := by
      intro n
      obtain ⟨r, hrS, hrlt⟩ := hS_not_bdd (-(n : ℝ))
      have hsub : Set.Iic r ⊆ Set.Iic (-(n : ℝ)) := Set.Iic_subset_Iic.mpr hrlt.le
      have hle : ν (Set.Iic r) ≤ ν (Set.Iic (-(n : ℝ))) := measure_mono hsub
      rw [hrS] at hle
      rcases hν01 _ measurableSet_Iic with h0 | h1
      · rw [h0] at hle
        exact absurd hle (by norm_num)
      · exact h1
    have h_compl_zero : ∀ n : ℕ, ν (Set.Iic (-(n : ℝ)))ᶜ = 0 := by
      intro n
      rw [measure_compl measurableSet_Iic (by rw [h_one n]; exact ENNReal.one_ne_top),
        hν_univ, h_one n, tsub_self]
    have h_univ_zero : ν Set.univ = 0 := by
      have huniv : (⋃ n : ℕ, (Set.Iic (-(n : ℝ)))ᶜ) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_Iic, not_le, Set.mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_gt (-x)
        exact ⟨n, neg_lt.mp hn⟩
      rw [← huniv]
      exact measure_iUnion_null h_compl_zero
    rw [hν_univ] at h_univ_zero
    exact one_ne_zero h_univ_zero
  let r₀ : ℝ := sInf S
  have h_right : ∀ n : ℕ, ν (Set.Iic (r₀ + 1 / ((n : ℝ) + 1))) = 1 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : r₀ < r₀ + 1 / ((n : ℝ) + 1) := by linarith
    obtain ⟨r, hrS, hrr⟩ := exists_lt_of_csInf_lt hS_ne hlt
    have hle : ν (Set.Iic r) ≤ ν (Set.Iic (r₀ + 1 / ((n : ℝ) + 1))) :=
      measure_mono (Set.Iic_subset_Iic.mpr hrr.le)
    rw [hrS] at hle
    rcases hν01 _ measurableSet_Iic with h0 | h1
    · rw [h0] at hle
      exact absurd hle (by norm_num)
    · exact h1
  have h_left : ∀ n : ℕ, ν (Set.Iic (r₀ - 1 / ((n : ℝ) + 1))) = 0 := by
    intro n
    have hlt : r₀ - 1 / ((n : ℝ) + 1) < r₀ := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hnot : r₀ - 1 / ((n : ℝ) + 1) ∉ S := fun hmem ↦ not_lt_of_ge (csInf_le hS_bdd hmem) hlt
    rcases hν01 _ measurableSet_Iic with h0 | h1
    · exact h0
    · exact False.elim (hnot h1)
  have h_ioc : ∀ n : ℕ,
      ν (Set.Ioc (r₀ - 1 / ((n : ℝ) + 1)) (r₀ + 1 / ((n : ℝ) + 1))) = 1 := by
    intro n
    have hsub : Set.Iic (r₀ - 1 / ((n : ℝ) + 1)) ⊆ Set.Iic (r₀ + 1 / ((n : ℝ) + 1)) := by
      apply Set.Iic_subset_Iic.mpr
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hdiff : Set.Ioc (r₀ - 1 / ((n : ℝ) + 1)) (r₀ + 1 / ((n : ℝ) + 1)) =
        Set.Iic (r₀ + 1 / ((n : ℝ) + 1)) \ Set.Iic (r₀ - 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic, not_le]
      tauto
    rw [hdiff, measure_sdiff hsub measurableSet_Iic.nullMeasurableSet
      (by rw [h_left n]; exact ENNReal.zero_ne_top), h_right n, h_left n, tsub_zero]
  have h_singleton_real : ν {r₀} = 1 := by
    let I : ℕ → Set ℝ := fun n ↦ Set.Ioc (r₀ - 1 / ((n : ℝ) + 1)) (r₀ + 1 / ((n : ℝ) + 1))
    have hI_meas : ∀ n, NullMeasurableSet (I n) ν := fun n ↦ measurableSet_Ioc.nullMeasurableSet
    have hI_anti : Antitone I := by
      intro m n hmn
      dsimp [I]
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
        gcongr
      exact Set.Ioc_subset_Ioc (by linarith) (by linarith)
    have hI_fin : ∃ n, ν (I n) ≠ ∞ := ⟨0, by rw [h_ioc 0]; exact ENNReal.one_ne_top⟩
    have htend := tendsto_measure_iInter_atTop hI_meas hI_anti hI_fin
    have hcomp : (⇑ν ∘ I) = fun _ ↦ (1 : ℝ≥0∞) := funext h_ioc
    rw [hcomp, tendsto_const_nhds_iff] at htend
    have hinter : (⋂ n, I n) = {r₀} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_singleton_iff, I]
      constructor
      · intro hx
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          have h1 := (hx n).1
          linarith
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
          have h2 := (hx n).2
          linarith
      · rintro rfl n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨by linarith, by linarith⟩
    rw [hinter] at htend
    exact htend.symm
  have hr₀_mem : r₀ ∈ Set.range g := by
    by_contra hnot_mem
    have h_range_one : ν (Set.range g) = 1 := by
      rw [Measure.map_apply hg.measurable hg.measurableSet_range, Set.preimage_range, measure_univ]
    have h_compl_zero : ν (Set.range g)ᶜ = 0 := by
      rw [measure_compl hg.measurableSet_range (by rw [h_range_one]; exact ENNReal.one_ne_top),
        hν_univ, h_range_one, tsub_self]
    have hsub : ({r₀} : Set ℝ) ⊆ (Set.range g)ᶜ := Set.singleton_subset_iff.mpr hnot_mem
    have hle := measure_mono_null hsub h_compl_zero
    rw [h_singleton_real] at hle
    exact one_ne_zero hle
  obtain ⟨y, hy⟩ := hr₀_mem
  refine ⟨y, ?_⟩
  have h_pre : g ⁻¹' {r₀} = {y} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hy]
    exact hg.injective.eq_iff
  have h_mu_singleton : μ {y} = 1 := by
    rw [← h_pre, ← Measure.map_apply hg.measurable (measurableSet_singleton r₀), h_singleton_real]
  ext B hB
  rw [Measure.dirac_apply' y hB]
  by_cases hyB : y ∈ B
  · simp only [Set.indicator_of_mem hyB, Pi.one_apply]
    have hle1 : μ {y} ≤ μ B := measure_mono (Set.singleton_subset_iff.mpr hyB)
    have hle2 : μ B ≤ 1 := prob_le_one
    rw [h_mu_singleton] at hle1
    exact le_antisymm hle2 hle1
  · simp only [Set.indicator_of_notMem hyB]
    have hdisj : {y} ⊆ Bᶜ := Set.singleton_subset_iff.mpr hyB
    have hcompl_one : μ Bᶜ = 1 := by
      have hle1 : μ {y} ≤ μ Bᶜ := measure_mono hdisj
      have hle2 : μ Bᶜ ≤ 1 := prob_le_one
      rw [h_mu_singleton] at hle1
      exact le_antisymm hle2 hle1
    have hcc := (prob_compl_eq_zero_iff hB.compl).mpr hcompl_one
    rwa [compl_compl] at hcc

/-- On a standard Borel space `𝓨`, any Markov kernel `κ : Kernel 𝓧 𝓨` commuting with
`Kernel.copy`, i.e. `(κ ∥ₖ κ) ∘ₖ Kernel.copy 𝓧 = Kernel.copy 𝓨 ∘ₖ κ`, is a deterministic kernel
`Kernel.deterministic f hf` for some measurable function `f : 𝓧 → 𝓨`. -/
theorem exists_deterministic_of_parallelComp_copy [StandardBorelSpace 𝓨]
    (κ : Kernel 𝓧 𝓨) [IsMarkovKernel κ]
    (h : (κ ∥ₖ κ) ∘ₖ Kernel.copy 𝓧 = Kernel.copy 𝓨 ∘ₖ κ) :
    ∃ (f : 𝓧 → 𝓨) (hf : Measurable f), κ = Kernel.deterministic f hf := by
  have h_dirac : ∀ x : 𝓧, ∃ y : 𝓨, κ x = Measure.dirac y := fun x ↦
    eq_dirac_of_zero_or_one (κ x) fun B hB ↦
      measure_mem_zero_or_one_of_parallelComp_copy κ h x hB
  choose f hf_dirac using h_dirac
  have hf_meas : Measurable f := by
    intro B hB
    have hpre : f ⁻¹' B = (fun x ↦ κ x B) ⁻¹' {1} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hf_dirac x, Measure.dirac_apply' _ hB]
      by_cases hx : f x ∈ B <;> simp [hx]
    rw [hpre]
    exact (κ.measurable_coe hB) (measurableSet_singleton 1)
  refine ⟨f, hf_meas, ?_⟩
  ext x B hB
  rw [hf_dirac x, Kernel.deterministic_apply, Measure.dirac_apply' _ hB]

/-- On a standard Borel space `𝓨`, a Markov kernel `κ : Kernel 𝓧 𝓨` commutes with `Kernel.copy`
if and only if `κ` is a deterministic kernel `Kernel.deterministic f hf` for some measurable
function `f : 𝓧 → 𝓨`. -/
theorem parallelComp_copy_iff_exists_deterministic [StandardBorelSpace 𝓨]
    (κ : Kernel 𝓧 𝓨) [IsMarkovKernel κ] :
    (κ ∥ₖ κ) ∘ₖ Kernel.copy 𝓧 = Kernel.copy 𝓨 ∘ₖ κ ↔
      ∃ (f : 𝓧 → 𝓨) (hf : Measurable f), κ = Kernel.deterministic f hf := by
  refine ⟨exists_deterministic_of_parallelComp_copy κ, ?_⟩
  rintro ⟨f, hf, rfl⟩
  exact deterministic_parallelComp_copy hf

/-- The fair-coin probability distribution on `Bool`, assigning mass `1 / 2` to `true` and
`1 / 2` to `false`. -/
noncomputable def fairCoinDist : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- `fairCoinDist` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinDist : IsProbabilityMeasure fairCoinDist where
  measure_univ := by
    simp only [fairCoinDist, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1

/-- The fair-coin Markov kernel `Unit ⇝ Bool` mapping `()` to `fairCoinDist`. -/
noncomputable def fairCoinKernel : Kernel Unit Bool :=
  Kernel.const Unit fairCoinDist

/-- `fairCoinKernel` is a Markov kernel. -/
instance instIsMarkovKernelFairCoinKernel : IsMarkovKernel fairCoinKernel := by
  rw [fairCoinKernel]
  infer_instance

/-- `fairCoinKernel` is a Markov kernel. -/
theorem fairCoinKernel_isMarkovKernel : IsMarkovKernel fairCoinKernel :=
  inferInstance

/-- `fairCoinKernel ()` assigns probability `1 / 2` to `{true}`. -/
@[simp]
theorem fairCoinKernel_apply_singleton_true : fairCoinKernel () {true} = 1 / 2 := by
  simp [fairCoinKernel, fairCoinDist]

/-- `fairCoinKernel ()` assigns probability `1 / 2` to `{false}`. -/
@[simp]
theorem fairCoinKernel_apply_singleton_false : fairCoinKernel () {false} = 1 / 2 := by
  simp [fairCoinKernel, fairCoinDist]

/-- `fairCoinKernel` is not a deterministic kernel. -/
theorem fairCoinKernel_not_deterministic (f : Unit → Bool) (hf : Measurable f) :
    fairCoinKernel ≠ Kernel.deterministic f hf := by
  intro h
  have h_eval := congrArg (fun κ : Kernel Unit Bool ↦ κ () {true}) h
  rw [fairCoinKernel_apply_singleton_true, Kernel.deterministic_apply,
    Measure.dirac_apply' _ (measurableSet_singleton true)] at h_eval
  cases hf0 : f () <;> simp [hf0] at h_eval

/-- Counterexample showing that two kernel expressions of the same type `Unit ⇝ Bool × Bool`
need not be equal: the fair-coin Markov kernel satisfies
`(fairCoinKernel ∥ₖ fairCoinKernel) ∘ₖ Kernel.copy Unit ≠ Kernel.copy Bool ∘ₖ fairCoinKernel`. -/
theorem fairCoinKernel_parallelComp_copy_ne :
    (fairCoinKernel ∥ₖ fairCoinKernel) ∘ₖ Kernel.copy Unit ≠
      Kernel.copy Bool ∘ₖ fairCoinKernel := by
  intro h
  let offDiag : Set (Bool × Bool) := {true} ×ˢ {false}
  have h_offDiag : MeasurableSet offDiag :=
    (measurableSet_singleton true).prod (measurableSet_singleton false)
  have h_eval := congrArg (fun κ : Kernel Unit (Bool × Bool) ↦ κ () offDiag) h
  have h_lhs :
      ((fairCoinKernel ∥ₖ fairCoinKernel) ∘ₖ Kernel.copy Unit) () offDiag = 1 / 4 := by
    rw [Kernel.parallelComp_comp_copy, Kernel.prod_apply_prod,
      fairCoinKernel_apply_singleton_true, fairCoinKernel_apply_singleton_false,
      one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have h_rhs : (Kernel.copy Bool ∘ₖ fairCoinKernel) () offDiag = 0 := by
    rw [Kernel.comp_apply' _ _ _ h_offDiag]
    have h_zero : ∀ b : Bool, Kernel.copy Bool b offDiag = 0 := by
      intro b
      rw [Kernel.copy_apply, Measure.dirac_apply' _ h_offDiag]
      cases b <;> simp [offDiag]
    simp [h_zero]
  rw [h_lhs, h_rhs] at h_eval
  norm_num at h_eval

end CopyCommutation

section CondDistribCharacterization

universe u v w z

variable {Ω : Type u} {𝓧 : Type v} {𝓨 : Type w} {𝓩 : Type z}
  {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {m𝓧 : MeasurableSpace 𝓧} [StandardBorelSpace 𝓧] [Nonempty 𝓧]
  {m𝓨 : MeasurableSpace 𝓨} [StandardBorelSpace 𝓨] [Nonempty 𝓨]
  {m𝓩 : MeasurableSpace 𝓩}

/-- Characterization of conditional independence via conditional distributions: on standard Borel
spaces, `Y` and `X` are conditionally independent given `Z` under a finite measure `μ` if and
only if the conditional distribution of `X` given `(Z, Y)` is `μ.map (fun ω ↦ (Z ω, Y ω))`-almost
everywhere equal to `(condDistrib X Z μ).prodMkRight 𝓨`. -/
theorem condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {Z : Ω → 𝓩}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    CondIndepFun (m𝓩.comap Z) hZ.comap_le Y X μ ↔
      condDistrib X (fun ω ↦ (Z ω, Y ω)) μ =ᵐ[μ.map (fun ω ↦ (Z ω, Y ω))]
        (condDistrib X Z μ).prodMkRight 𝓨 :=
  ProbabilityTheory.condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hX hY hZ

end CondDistribCharacterization

/-! ### Sub-Gaussian Random Variables and Kernel Sub-Gaussianity -/

section SubGaussian

universe u

variable {Ω : Type u} {mΩ : MeasurableSpace Ω}

/-- A real-valued random variable `X : Ω → ℝ` has a sub-Gaussian moment-generating function
with variance proxy `c : ℝ≥0` under `P` if `fun ω ↦ Real.exp (u * X ω)` is `P`-integrable for all
`u : ℝ` and `mgf X P u ≤ Real.exp (c * u ^ 2 / 2)` for all `u : ℝ`. -/
theorem hasSubgaussianMGF_iff (X : Ω → ℝ) (c : ℝ≥0) (P : Measure Ω) :
    HasSubgaussianMGF X c P ↔
      (∀ u : ℝ, Integrable (fun ω ↦ Real.exp (u * X ω)) P) ∧
        (∀ u : ℝ, mgf X P u ≤ Real.exp (c * u ^ 2 / 2)) :=
  ⟨fun h ↦ ⟨h.integrable_exp_mul, h.mgf_le⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- **Hoeffding's inequality**: if `X : ℕ → Ω → ℝ` is a sequence of independent random variables
under `P` such that `X i` is sub-Gaussian with variance proxy `c : ℝ≥0` for every `i < n`, then
for every `t ≥ 0`,
`P.real {ω | t ≤ ∑ i ∈ Finset.range n, X i ω} ≤ Real.exp (-t ^ 2 / (2 * n * c))`. -/
theorem hoeffding_inequality_of_iIndepFun {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) {c : ℝ≥0} {n : ℕ}
    (h_subG : ∀ i < n, HasSubgaussianMGF (X i) c P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ i ∈ Finset.range n, X i ω} ≤ Real.exp (-t ^ 2 / (2 * n * c)) :=
  HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun h_indep h_subG ht

end SubGaussian

section KernelSubGaussian

universe t u v w

variable {𝓣 : Type t} {Ω : Type u} {𝓧 : Type v} {𝓨 : Type w}
  {m𝓣 : MeasurableSpace 𝓣}
  {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}

/-- A random variable `X : Ω → ℝ` is sub-Gaussian with parameter `c : ℝ≥0` with respect to a
kernel `κ : Kernel 𝓣 Ω` and a measure `μ : Measure 𝓣` if and only if `fun ω ↦ Real.exp (u * X ω)`
is integrable with respect to `κ ∘ₘ μ` for all `u : ℝ`, and for `μ`-almost every `t : 𝓣`,
`mgf X (κ t) u ≤ Real.exp (c * u ^ 2 / 2)` for all `u : ℝ`. -/
theorem kernel_hasSubgaussianMGF_iff {mΩ : MeasurableSpace Ω}
    (X : Ω → ℝ) (c : ℝ≥0) (κ : Kernel 𝓣 Ω) (μ : Measure 𝓣) :
    Kernel.HasSubgaussianMGF X c κ μ ↔
      (∀ u : ℝ, Integrable (fun ω ↦ Real.exp (u * X ω)) (κ ∘ₘ μ)) ∧
        (∀ᵐ t ∂μ, ∀ u : ℝ, mgf X (κ t) u ≤ Real.exp (c * u ^ 2 / 2)) :=
  ⟨fun h ↦ ⟨h.integrable_exp_mul, h.mgf_le⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Unconditional sub-Gaussianity `HasSubgaussianMGF X c P` is equivalent to kernel
sub-Gaussianity `Kernel.HasSubgaussianMGF` with the constant kernel `Kernel.const Unit P` and
`Measure.dirac ()`. -/
theorem hasSubgaussianMGF_iff_kernel_const_dirac {mΩ : MeasurableSpace Ω}
    (X : Ω → ℝ) (c : ℝ≥0) (P : Measure Ω) :
    HasSubgaussianMGF X c P ↔
      Kernel.HasSubgaussianMGF X c (Kernel.const Unit P) (Measure.dirac ()) :=
  HasSubgaussianMGF_iff_kernel

/-- On a standard Borel space `Ω` with finite measure `P`, conditional sub-Gaussianity
`HasCondSubgaussianMGF m hm X c P` is defined as kernel sub-Gaussianity with respect to the
conditional expectation kernel `condExpKernel P m` and `P.trim hm`. -/
theorem hasCondSubgaussianMGF_iff_kernel
    {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (hm : m ≤ mΩ) (X : Ω → ℝ) (c : ℝ≥0) (P : Measure Ω) [IsFiniteMeasure P] :
    HasCondSubgaussianMGF m hm X c P ↔
      Kernel.HasSubgaussianMGF X c (condExpKernel P m) (P.trim hm) :=
  Iff.rfl

/-- Unfolding `HasCondSubgaussianMGF m hm X c P` into global `P`-integrability of
`fun ω ↦ Real.exp (u * X ω)` and `(P.trim hm)`-almost everywhere MGF bounds for
`condExpKernel P m`. -/
theorem hasCondSubgaussianMGF_iff
    {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (hm : m ≤ mΩ) (X : Ω → ℝ) (c : ℝ≥0) (P : Measure Ω) [IsFiniteMeasure P] :
    HasCondSubgaussianMGF m hm X c P ↔
      (∀ u : ℝ, Integrable (fun ω ↦ Real.exp (u * X ω)) P) ∧
        (∀ᵐ ω ∂(P.trim hm), ∀ u : ℝ,
          mgf X (condExpKernel P m ω) u ≤ Real.exp (c * u ^ 2 / 2)) := by
  rw [hasCondSubgaussianMGF_iff_kernel, kernel_hasSubgaussianMGF_iff,
    condExpKernel_comp_trim hm]

/-- Specializing `Kernel.HasSubgaussianMGF` to `condExpKernel P m` and `P.trim hm` recovers the
`P`-almost everywhere conditional expectation MGF bound
`(P[fun ω' ↦ Real.exp (u * X ω') | m]) ω ≤ Real.exp (c * u ^ 2 / 2)`. -/
theorem ae_condExp_exp_mul_le_of_kernel_hasSubgaussianMGF
    {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (hm : m ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {c : ℝ≥0}
    (h : Kernel.HasSubgaussianMGF X c (condExpKernel P m) (P.trim hm)) (u : ℝ) :
    ∀ᵐ ω ∂P, (P[fun ω' ↦ Real.exp (u * X ω') | m]) ω ≤ Real.exp (c * u ^ 2 / 2) :=
  HasCondSubgaussianMGF.ae_condExp_le h u

/-- Strong integrability of a function `f : Ω → E` with respect to `κ ∘ₘ μ` is equivalent to
the conjunction of weak `μ`-almost everywhere integrability `∀ᵐ t ∂μ, Integrable f (κ t)` and
`μ`-integrability of `t ↦ ∫ y, ‖f y‖ ∂κ t`. -/
theorem integrable_comp_iff_ae_integrable_and_integrable_norm {mΩ : MeasurableSpace Ω}
    {E : Type*} [NormedAddCommGroup E] {κ : Kernel 𝓣 Ω} {μ : Measure 𝓣}
    {f : Ω → E} (hf : AEStronglyMeasurable f (κ ∘ₘ μ)) :
    Integrable f (κ ∘ₘ μ) ↔
      (∀ᵐ t ∂μ, Integrable f (κ t)) ∧ Integrable (fun t ↦ ∫ y, ‖f y‖ ∂κ t) μ :=
  Measure.integrable_comp_iff hf

/-- Strong integrability with respect to `κ ∘ₘ μ` implies weak `μ`-almost everywhere
integrability with respect to `κ t`. -/
theorem ae_integrable_of_integrable_comp {mΩ : MeasurableSpace Ω}
    {E : Type*} [NormedAddCommGroup E] {κ : Kernel 𝓣 Ω} {μ : Measure 𝓣}
    {f : Ω → E} (hf : Integrable f (κ ∘ₘ μ)) :
    ∀ᵐ t ∂μ, Integrable f (κ t) :=
  Measure.ae_integrable_of_integrable_comp hf

/-- Strictness of strong over weak integrability: there exist a probability measure `μ` on `ℕ`,
a Markov kernel `κ : Kernel ℕ ℕ`, and a measurable function `f : ℕ → ℝ` such that `f` is
`κ t`-integrable for `μ`-almost every `t`, yet `f` is not integrable with respect to `κ ∘ₘ μ`. -/
theorem exists_ae_integrable_not_integrable_comp :
    ∃ (μ : Measure ℕ) (κ : Kernel ℕ ℕ) (f : ℕ → ℝ),
      IsProbabilityMeasure μ ∧ IsMarkovKernel κ ∧ Measurable f ∧
        (∀ᵐ t ∂μ, Integrable f (κ t)) ∧ ¬ Integrable f (κ ∘ₘ μ) := by
  let μ : Measure ℕ := Measure.sum fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac n
  let κ : Kernel ℕ ℕ := Kernel.id
  let f : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (n + 1)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.tsum_geometric_add_one]
    have h1 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      conv_lhs => rw [← ENNReal.add_halves 1]
      rw [one_div]
      exact ENNReal.add_sub_cancel_left (a := (2⁻¹ : ℝ≥0∞)) (by norm_num)
    rw [h1]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hκ_markov : IsMarkovKernel κ := inferInstance
  have hf_meas : Measurable f := measurable_of_countable f
  have h_ae : ∀ᵐ t ∂μ, Integrable f (κ t) := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    rw [Kernel.id_apply]
    exact integrable_dirac (by simp [f])
  have h_not_int : ¬ Integrable f (κ ∘ₘ μ) := by
    intro hint
    rw [Measure.id_comp] at hint
    have hfin := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    have hlint : ∫⁻ n : ℕ, ‖f n‖ₑ ∂μ = ∞ := by
      rw [lintegral_sum_measure]
      have hterm : ∀ n : ℕ,
          ∫⁻ x : ℕ, ‖f x‖ₑ ∂((2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac n) = 1 := by
        intro n
        rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
        have hf_nonneg : 0 ≤ f n := by positivity
        rw [Real.eNorm_of_nonneg hf_nonneg]
        dsimp [f]
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← ENNReal.inv_pow]
        exact ENNReal.inv_mul_cancel (by positivity) (by simp)
      simp_rw [hterm]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    rw [hlint] at hfin
    exact lt_irrefl ∞ hfin
  exact ⟨μ, κ, f, hμ_prob, hκ_markov, hf_meas, h_ae, h_not_int⟩

/-- Composition-product additivity of kernel sub-Gaussianity: if `X : 𝓧 → ℝ` is sub-Gaussian
with parameter `cX` with respect to `κ : Kernel 𝓣 𝓧` and `ν : Measure 𝓣`, and `Y : 𝓨 → ℝ` is
sub-Gaussian with parameter `cY` with respect to `η : Kernel (𝓣 × 𝓧) 𝓨` and `ν ⊗ₘ κ`, then
`fun p ↦ X p.1 + Y p.2` is sub-Gaussian with parameter `cX + cY` with respect to `κ ⊗ₖ η` and
`ν`. -/
theorem kernel_hasSubgaussianMGF_add_compProd
    {ν : Measure 𝓣} [SFinite ν] {κ : Kernel 𝓣 𝓧} {η : Kernel (𝓣 × 𝓧) 𝓨}
    [IsZeroOrMarkovKernel η]
    {X : 𝓧 → ℝ} {Y : 𝓨 → ℝ} {cX cY : ℝ≥0}
    (hX : Kernel.HasSubgaussianMGF X cX κ ν)
    (hY : Kernel.HasSubgaussianMGF Y cY η (ν ⊗ₘ κ)) :
    Kernel.HasSubgaussianMGF (fun p ↦ X p.1 + Y p.2) (cX + cY) (κ ⊗ₖ η) ν :=
  hX.add_compProd hY

/-- Equivalence between nested almost-everywhere properties `(∀ᵐ t ∂ν, ∀ᵐ x ∂κ t, P x)` and
a single almost-everywhere statement `∀ᵐ p ∂(ν ⊗ₘ κ), P p.2` with respect to the
composition-product measure `ν ⊗ₘ κ`. -/
theorem ae_ae_iff_ae_compProd
    {ν : Measure 𝓣} [SFinite ν] {κ : Kernel 𝓣 𝓧} [IsSFiniteKernel κ]
    {P : 𝓧 → Prop} (hP : MeasurableSet {x | P x}) :
    (∀ᵐ t ∂ν, ∀ᵐ x ∂κ t, P x) ↔ ∀ᵐ p ∂(ν ⊗ₘ κ), P p.2 :=
  (Measure.ae_compProd_iff (κ := κ) (measurable_snd hP)).symm

end KernelSubGaussian

end Papers.arxiv_2510_04070.IndependenceSubGaussian
