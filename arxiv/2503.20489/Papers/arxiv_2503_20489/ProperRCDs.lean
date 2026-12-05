module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, "On some properties of
   probability kernels", arXiv:2503.20489, https://arxiv.org/abs/2503.20489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20489.Introduction

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# More on Regular Conditional Distributions and Atom Equivalence

Formalization of Section 4 (`section:proper`) of Hristo Sariev, *On some properties of
probability kernels* (`arXiv:2503.20489`, 2025-03-26) under standard Lean axioms:

- **Remark 12 (`remark:proper:borel-kolmogorov`)**: explicit Borel–Kolmogorov witness on
  $(\mathbb{R}^2, \mathcal{B}(\mathbb{R}^2), \mathbb{P})$ with $[\omega_0]_{\sigma(X)} =
  \{X = 0\} = \{Y = 0\} = [\omega_0]_{\sigma(Y)}$ at $\omega_0 = (0, 0)$ and
  $R_X(\omega_0) \neq R_Y(\omega_0)$.
- **Proposition 13 (`result:proper:r.c.d.s`)**: `(i)` atom invariance `R x = R y` for
  `[x]_G = [y]_G`; `(ii)` `R x = cond ν A` for `(ν.restrict A)`-a.e. `x` on a `G`-atom `A`
  with `0 < ν A < ⊤`; `(iii)` `R_G =ᵐ[ν] R_H` on a standard Borel space when `G, H` are
  countably generated under `ν` with equal atoms `ν`-a.e.

## Source correspondence

- `proper_rcd.tex`, Section `\ref{section:proper}`,
  Remark `\ref{remark:proper:borel-kolmogorov}` and Proposition `\ref{result:proper:r.c.d.s}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_20489

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal

section BorelKolmogorov

private instance instIsProbRestrictUnit :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private instance instIsProbLowerHalf :
    IsProbabilityMeasure ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2))) :=
  ⟨by rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num [ENNReal.ofReal_div_of_pos]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩

private instance instIsProbUpperHalf :
    IsProbabilityMeasure ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 / 2 : ℝ) 1)) :=
  ⟨by rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num [ENNReal.ofReal_div_of_pos]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩

/-- Ambient product probability measure on `ℝ × ℝ` uniform on `[0, 1] × [0, 1]` for the
Borel–Kolmogorov witness. -/
@[expose] noncomputable def borelKolmogorovMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Definitional unfolding of `borelKolmogorovMeasure`. -/
theorem borelKolmogorovMeasure_def :
    borelKolmogorovMeasure =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)) := rfl

/-- `borelKolmogorovMeasure` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureBorelKolmogorovMeasure :
    IsProbabilityMeasure borelKolmogorovMeasure := by
  rw [borelKolmogorovMeasure_def]; infer_instance

/-- First coordinate random variable `X(u, v) = u` in the Borel–Kolmogorov witness. -/
@[expose] def borelKolmogorovX : ℝ × ℝ → ℝ := fun p ↦ p.1

/-- Definitional unfolding of `borelKolmogorovX`. -/
theorem borelKolmogorovX_def : borelKolmogorovX = fun p ↦ p.1 := rfl

/-- Pointwise evaluation of `borelKolmogorovX`. -/
@[simp] theorem borelKolmogorovX_apply (p : ℝ × ℝ) : borelKolmogorovX p = p.1 := rfl

/-- Piecewise-rescaled random variable `Y(u, v) = if v < 1 / 2 then u else 2 * u` in the
Borel–Kolmogorov witness. -/
@[expose] noncomputable def borelKolmogorovY : ℝ × ℝ → ℝ :=
  fun p ↦ if p.2 < 1 / 2 then p.1 else 2 * p.1

/-- Definitional unfolding of `borelKolmogorovY`. -/
theorem borelKolmogorovY_def :
    borelKolmogorovY = fun p ↦ if p.2 < 1 / 2 then p.1 else 2 * p.1 := rfl

/-- Pointwise evaluation of `borelKolmogorovY`. -/
@[simp] theorem borelKolmogorovY_apply (p : ℝ × ℝ) :
    borelKolmogorovY p = if p.2 < 1 / 2 then p.1 else 2 * p.1 := rfl

/-- `borelKolmogorovX` is Borel measurable. -/
theorem measurable_borelKolmogorovX : Measurable borelKolmogorovX := measurable_fst

/-- `borelKolmogorovY` is Borel measurable. -/
theorem measurable_borelKolmogorovY : Measurable borelKolmogorovY :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_fst
    (measurable_const.mul measurable_fst)

private lemma measurable_dirac_prod_apply {f : ℝ → ℝ} (hf : Measurable f)
    (μ : Measure ℝ) [SFinite μ] {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    Measurable fun y : ℝ ↦ ((Measure.dirac (f y)).prod μ) B := by
  let κ : Kernel ℝ (ℝ × ℝ) := Kernel.deterministic f hf ×ₖ Kernel.const ℝ μ
  have h_eq : (fun y : ℝ ↦ ((Measure.dirac (f y)).prod μ) B) = fun y ↦ κ y B := by
    ext y; rw [Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply]
  rw [h_eq]; exact κ.measurable_coe hB

/-- Measurability of the conditional law family defining `borelKolmogorovKernelY`. -/
theorem measurable_borelKolmogorovRawY :
    Measurable
      (fun y : ℝ ↦
        if y ≤ 1 then
          (2 / 3 : ℝ≥0∞) • ((Measure.dirac y).prod
              ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2)))) +
            (1 / 3 : ℝ≥0∞) • ((Measure.dirac (y / 2)).prod
              ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 / 2 : ℝ) 1)))
        else
          (Measure.dirac (y / 2)).prod
            ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 / 2 : ℝ) 1))) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  let μ₁ : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2))
  let μ₂ : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 / 2 : ℝ) 1)
  have hm1 := measurable_dirac_prod_apply measurable_id μ₁ hB
  have hm2 := measurable_dirac_prod_apply (measurable_id.div_const 2) μ₂ hB
  have h_eq : (fun y : ℝ ↦
      (if y ≤ 1 then (2 / 3 : ℝ≥0∞) • ((Measure.dirac y).prod μ₁) +
          (1 / 3 : ℝ≥0∞) • ((Measure.dirac (y / 2)).prod μ₂)
      else (Measure.dirac (y / 2)).prod μ₂) B) =
      fun y : ℝ ↦ if y ≤ 1 then
        (2 / 3 : ℝ≥0∞) * ((Measure.dirac y).prod μ₁) B +
          (1 / 3 : ℝ≥0∞) * ((Measure.dirac (y / 2)).prod μ₂) B
      else ((Measure.dirac (y / 2)).prod μ₂) B := by
    ext y; split_ifs <;> simp [add_apply, smul_apply, smul_eq_mul]
  rw [h_eq]
  exact Measurable.ite measurableSet_Iic ((hm1.const_mul _).add (hm2.const_mul _)) hm2

/-- Regular conditional distribution kernel `R_X` for `borelKolmogorovMeasure` given
`(borel ℝ).comap borelKolmogorovX`. -/
@[expose] noncomputable def borelKolmogorovKernelX : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  (Kernel.id ×ₖ Kernel.const ℝ (volume.restrict (Set.Icc (0 : ℝ) 1))).comap
    borelKolmogorovX measurable_borelKolmogorovX

/-- Definitional unfolding of `borelKolmogorovKernelX`. -/
theorem borelKolmogorovKernelX_def :
    borelKolmogorovKernelX =
      (Kernel.id ×ₖ Kernel.const ℝ (volume.restrict (Set.Icc (0 : ℝ) 1))).comap
        borelKolmogorovX measurable_borelKolmogorovX := rfl

/-- Pointwise evaluation of `borelKolmogorovKernelX`. -/
@[simp] theorem borelKolmogorovKernelX_apply (ω : ℝ × ℝ) :
    borelKolmogorovKernelX ω =
      (Measure.dirac ω.1).prod (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [borelKolmogorovKernelX_def, Kernel.comap_apply, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, borelKolmogorovX_apply]

/-- `borelKolmogorovKernelX` is a Markov kernel. -/
instance instIsMarkovKernelBorelKolmogorovKernelX : IsMarkovKernel borelKolmogorovKernelX := by
  rw [borelKolmogorovKernelX_def]; infer_instance

/-- Regular conditional distribution kernel `R_Y` for `borelKolmogorovMeasure` given
`(borel ℝ).comap borelKolmogorovY`. -/
@[expose] noncomputable def borelKolmogorovKernelY : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  (Kernel.mk
    (fun y : ℝ ↦ if y ≤ 1 then
      (2 / 3 : ℝ≥0∞) • ((Measure.dirac y).prod
          ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2)))) +
        (1 / 3 : ℝ≥0∞) • ((Measure.dirac (y / 2)).prod
          ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 / 2 : ℝ) 1)))
    else (Measure.dirac (y / 2)).prod
      ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 / 2 : ℝ) 1)))
    measurable_borelKolmogorovRawY).comap borelKolmogorovY measurable_borelKolmogorovY

/-- Definitional unfolding of `borelKolmogorovKernelY`. -/
theorem borelKolmogorovKernelY_def :
    borelKolmogorovKernelY =
      (Kernel.mk
        (fun y : ℝ ↦ if y ≤ 1 then
          (2 / 3 : ℝ≥0∞) • ((Measure.dirac y).prod
              ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2)))) +
            (1 / 3 : ℝ≥0∞) • ((Measure.dirac (y / 2)).prod
              ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 / 2 : ℝ) 1)))
        else (Measure.dirac (y / 2)).prod
          ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 / 2 : ℝ) 1)))
        measurable_borelKolmogorovRawY).comap borelKolmogorovY measurable_borelKolmogorovY := rfl

/-- Pointwise evaluation of `borelKolmogorovKernelY`. -/
@[simp] theorem borelKolmogorovKernelY_apply (ω : ℝ × ℝ) :
    borelKolmogorovKernelY ω =
      if borelKolmogorovY ω ≤ 1 then
        (2 / 3 : ℝ≥0∞) • ((Measure.dirac (borelKolmogorovY ω)).prod
            ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2)))) +
          (1 / 3 : ℝ≥0∞) • ((Measure.dirac (borelKolmogorovY ω / 2)).prod
            ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 / 2 : ℝ) 1)))
      else (Measure.dirac (borelKolmogorovY ω / 2)).prod
        ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 / 2 : ℝ) 1)) := by
  rw [borelKolmogorovKernelY_def, Kernel.comap_apply, Kernel.coe_mk]

/-- `borelKolmogorovKernelY` is a Markov kernel. -/
instance instIsMarkovKernelBorelKolmogorovKernelY : IsMarkovKernel borelKolmogorovKernelY := by
  refine ⟨fun ω ↦ ⟨?_⟩⟩
  rw [borelKolmogorovKernelY_apply]
  split_ifs
  · simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [ENNReal.div_add_div_same]; norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  · exact measure_univ

/-- Atoms of `(borel ℝ).comap borelKolmogorovX` are level sets `{X = X(ω)}`. -/
theorem measurableAtom_comap_borelKolmogorovX (ω : ℝ × ℝ) :
    @measurableAtom (ℝ × ℝ) ((borel ℝ).comap borelKolmogorovX) ω =
      borelKolmogorovX ⁻¹' {borelKolmogorovX ω} := by
  rw [MeasurableSpace.measurableAtom_comap, MeasurableSpace.measurableAtom_borel_real]

/-- Atoms of `(borel ℝ).comap borelKolmogorovY` are level sets `{Y = Y(ω)}`. -/
theorem measurableAtom_comap_borelKolmogorovY (ω : ℝ × ℝ) :
    @measurableAtom (ℝ × ℝ) ((borel ℝ).comap borelKolmogorovY) ω =
      borelKolmogorovY ⁻¹' {borelKolmogorovY ω} := by
  rw [MeasurableSpace.measurableAtom_comap, MeasurableSpace.measurableAtom_borel_real]

/-- The zero level sets `{X = 0}` and `{Y = 0}` coincide. -/
theorem preimage_borelKolmogorovX_zero_eq_preimage_borelKolmogorovY_zero :
    borelKolmogorovX ⁻¹' {(0 : ℝ)} = borelKolmogorovY ⁻¹' {(0 : ℝ)} := by
  ext ⟨u, v⟩
  simp only [mem_preimage, mem_singleton_iff, borelKolmogorovX_apply, borelKolmogorovY_apply]
  split_ifs <;> norm_num

private lemma prod_dirac_apply (a : ℝ) (μ : Measure ℝ) [SFinite μ] {B : Set (ℝ × ℝ)}
    (hB : MeasurableSet B) : ((Measure.dirac a).prod μ) B = μ (Prod.mk a ⁻¹' B) := by
  rw [Measure.prod_apply hB, lintegral_dirac]

/-- `borelKolmogorovKernelX` is a regular conditional distribution for `borelKolmogorovMeasure`
given `(borel ℝ).comap borelKolmogorovX`. -/
theorem borelKolmogorovKernelX_isRegCondDistrib :
    IsRegCondDistrib borelKolmogorovKernelX borelKolmogorovMeasure
      ((borel ℝ).comap borelKolmogorovX) := by
  rw [isRegCondDistrib_def]
  refine ⟨measurable_borelKolmogorovX.comap_le, ?_, fun A B hA hB ↦ ?_⟩
  · rw [borelKolmogorovKernelX_def, Kernel.sigmaAlgebra_comap]
    exact comap_mono (Kernel.sigmaAlgebra_le _)
  · obtain ⟨S, hS, rfl⟩ := measurableSet_comap.mp hA
    let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let rhsX : ℝ≥0∞ := ∫⁻ u in S, μ₀ (Prod.mk u ⁻¹' B) ∂μ₀
    have h_lhs :
        ∫⁻ ω in borelKolmogorovX ⁻¹' S, borelKolmogorovKernelX ω B ∂borelKolmogorovMeasure =
          rhsX := by
      rw [← lintegral_indicator (measurable_borelKolmogorovX hS), borelKolmogorovMeasure_def,
        lintegral_prod _ (Measurable.aemeasurable (μ := μ₀.prod μ₀)
          ((borelKolmogorovKernelX.measurable_coe hB).indicator (measurable_borelKolmogorovX hS)))]
      have h_in : ∀ u : ℝ, (∫⁻ v, (borelKolmogorovX ⁻¹' S).indicator
          (fun w ↦ borelKolmogorovKernelX w B) (u, v) ∂μ₀) =
          S.indicator (fun x ↦ μ₀ (Prod.mk x ⁻¹' B)) u := fun u ↦ by
        by_cases hu : u ∈ S
        · simp only [show ∀ v : ℝ, (u, v) ∈ borelKolmogorovX ⁻¹' S from fun _ ↦ hu,
            indicator_of_mem, hu, borelKolmogorovKernelX_apply, lintegral_const, measure_univ,
            mul_one]; exact prod_dirac_apply u μ₀ hB
        · simp [show ∀ v : ℝ, (u, v) ∉ borelKolmogorovX ⁻¹' S from fun _ ↦ hu, hu]
      simp_rw [h_in]; exact lintegral_indicator hS _
    have h_rhs : borelKolmogorovMeasure (borelKolmogorovX ⁻¹' S ∩ B) = rhsX := by
      dsimp only [rhsX]
      rw [borelKolmogorovMeasure_def,
        Measure.prod_apply ((measurable_borelKolmogorovX hS).inter hB), ← lintegral_indicator hS]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ S
      · simp only [hu, indicator_of_mem, show Prod.mk u ⁻¹' (borelKolmogorovX ⁻¹' S ∩ B) =
          Prod.mk u ⁻¹' B from by ext v; simp [hu]]; rfl
      · simp [hu, show Prod.mk u ⁻¹' (borelKolmogorovX ⁻¹' S ∩ B) = ∅ from by ext v; simp [hu]]
    rw [h_lhs, h_rhs]

private lemma setLIntegral_Icc_unit_split (f : ℝ → ℝ≥0∞) :
    ∫⁻ v in Set.Icc (0 : ℝ) 1, f v ∂volume =
      (∫⁻ v in Set.Ico (0 : ℝ) (1 / 2), f v ∂volume) +
        ∫⁻ v in Set.Icc (1 / 2 : ℝ) 1, f v ∂volume := by
  have h_union : Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1 := by
    ext v; simp only [mem_Icc, mem_union, mem_Ico]
    exact ⟨fun ⟨h0, h1⟩ ↦ (lt_or_ge v (1 / 2)).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, h1⟩),
      by rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩⟩
  have h_disj : Disjoint (Set.Ico (0 : ℝ) (1 / 2)) (Set.Icc (1 / 2 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [h_union, Measure.restrict_union h_disj measurableSet_Icc, lintegral_add_measure]

private lemma setLIntegral_Icc_comp_two_mul {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u in Set.Icc (0 : ℝ) 1, g (2 * u) ∂volume =
      (2 : ℝ≥0∞)⁻¹ * ∫⁻ y in Set.Icc (0 : ℝ) 2, g y ∂volume := by
  refine hg.ennreal_induction
      (motive := fun f ↦ ∫⁻ u in Set.Icc (0 : ℝ) 1, f (2 * u) ∂volume =
        (2 : ℝ≥0∞)⁻¹ * ∫⁻ y in Set.Icc (0 : ℝ) 2, f y ∂volume) ?_ ?_ ?_
  · intro c s hs
    let pre : Set ℝ := (fun u : ℝ ↦ 2 * u) ⁻¹' s
    have hpre_m : MeasurableSet pre := (measurable_const.mul measurable_id) hs
    have h_pre : (fun u : ℝ ↦ 2 * u) ⁻¹' (Set.Icc (0 : ℝ) 2 ∩ s) = Set.Icc (0 : ℝ) 1 ∩ pre := by
      ext u; simp only [pre, mem_preimage, mem_inter_iff, mem_Icc]
      exact ⟨fun ⟨⟨h0, h2⟩, hus⟩ ↦ ⟨⟨by linarith, by linarith⟩, hus⟩,
        fun ⟨⟨h0, h1⟩, hus⟩ ↦ ⟨⟨by linarith, by linarith⟩, hus⟩⟩
    have h_ind : EqOn (fun u : ℝ ↦ s.indicator (fun _ ↦ c) (2 * u))
        (pre.indicator (fun _ ↦ c)) (Set.Icc 0 1) := fun u _ ↦ by
      by_cases hu : 2 * u ∈ s <;> simp [pre, hu]
    rw [setLIntegral_congr_fun measurableSet_Icc h_ind,
      setLIntegral_indicator hpre_m, setLIntegral_const,
      setLIntegral_indicator hs, setLIntegral_const,
      Set.inter_comm pre (Set.Icc 0 1), Set.inter_comm s (Set.Icc 0 2), ← h_pre,
      Real.volume_preimage_mul_left (by norm_num)]
    simp only [abs_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num),
      ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 by norm_num), ENNReal.ofReal_ofNat]
    ring
  · intro f₁ f₂ _ hf₁ _ hf₁_eq hf₂_eq
    have hf₁' : Measurable fun u : ℝ ↦ f₁ (2 * u) := hf₁.comp (measurable_const.mul measurable_id)
    simp_rw [Pi.add_apply]
    rw [lintegral_add_left hf₁', lintegral_add_left hf₁, hf₁_eq, hf₂_eq, mul_add]
  · intro f hf hf_mono hf_ih
    have hf' : ∀ n, Measurable fun u : ℝ ↦ f n (2 * u) :=
      fun n ↦ (hf n).comp (measurable_const.mul measurable_id)
    dsimp only
    rw [lintegral_iSup hf' (fun m n hmn u ↦ hf_mono hmn (2 * u)),
      lintegral_iSup hf hf_mono, ENNReal.mul_iSup]
    exact iSup_congr hf_ih

private lemma ennreal_bk_weights :
    (1 / 2 : ℝ≥0∞) * (2 / 3) + (1 / 2) * (2 / 3) * 2⁻¹ = 1 / 2 ∧
    (1 / 2 : ℝ≥0∞) * (1 / 3) + (1 / 2) * (1 / 3) * 2⁻¹ = 1 / 4 ∧
    (1 / 2 : ℝ≥0∞) * 2⁻¹ = 1 / 4 := by
  have h2 : (1 / 2 : ℝ≥0∞) = 2⁻¹ := one_div 2
  have h4 : (1 / 4 : ℝ≥0∞) = (2⁻¹) * (2⁻¹) := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num [one_div]
  have h23 : (2 / 3 : ℝ≥0∞) * 2⁻¹ = 1 / 3 := by
    rw [div_eq_mul_inv, mul_right_comm,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]
  refine ⟨?_, ?_, h2 ▸ h4.symm⟩
  · rw [mul_assoc (1 / 2 : ℝ≥0∞) (2 / 3) 2⁻¹, h23, ← mul_add, ENNReal.div_add_div_same]
    norm_num; rw [ENNReal.div_self (by norm_num) (by norm_num), mul_one]
  · rw [← mul_one_add, one_div (3 : ℝ≥0∞), mul_assoc]
    have h3 : 3⁻¹ * (1 + (2 : ℝ≥0∞)⁻¹) = 2⁻¹ := by
      have h12 : (1 : ℝ≥0∞) + 2⁻¹ = 3 * 2⁻¹ := by
        rw [show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_mul,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      rw [h12, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [h3, h2, h4]

private lemma setLIntegral_Icc_bk_split {S : Set ℝ} {f : ℝ × ℝ → ℝ≥0∞} {g₁ g₂ : ℝ → ℝ → ℝ≥0∞}
    (h₁ : ∀ u, ∀ v ∈ Set.Ico (0 : ℝ) (1 / 2), u ∈ S → f (u, v) = g₁ u v)
    (h₂ : ∀ u, ∀ v ∈ Set.Icc (1 / 2 : ℝ) 1, 2 * u ∈ S → f (u, v) = g₂ (2 * u) v)
    (u : ℝ) :
    ∫⁻ v in Set.Icc (0 : ℝ) 1, (borelKolmogorovY ⁻¹' S).indicator f (u, v) ∂volume =
      (∫⁻ v in Set.Ico (0 : ℝ) (1 / 2), S.indicator (fun y ↦ g₁ y v) u ∂volume) +
        ∫⁻ v in Set.Icc (1 / 2 : ℝ) 1, S.indicator (fun y ↦ g₂ y v) (2 * u) ∂volume := by
  rw [setLIntegral_Icc_unit_split]
  congr 1
  · refine setLIntegral_congr_fun measurableSet_Ico fun v hv ↦ ?_
    have hY : borelKolmogorovY (u, v) = u := ite_eq_left_iff.mpr fun h ↦ absurd hv.2 h
    by_cases hu : u ∈ S
    · have hm : (u, v) ∈ borelKolmogorovY ⁻¹' S := by simp only [mem_preimage, hY, hu]
      rw [indicator_of_mem hm, indicator_of_mem hu, h₁ u v hv hu]
    · have hm : (u, v) ∉ borelKolmogorovY ⁻¹' S := by simp only [mem_preimage, hY]; exact hu
      rw [indicator_of_notMem hm, indicator_of_notMem hu]
  · refine setLIntegral_congr_fun measurableSet_Icc fun v hv ↦ ?_
    have hY : borelKolmogorovY (u, v) = 2 * u :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (show 1 / 2 ≤ (u, v).2 from hv.1))
    by_cases hu : 2 * u ∈ S
    · have hm : (u, v) ∈ borelKolmogorovY ⁻¹' S := by simp only [mem_preimage, hY, hu]
      rw [indicator_of_mem hm, indicator_of_mem hu, h₂ u v hv hu]
    · have hm : (u, v) ∉ borelKolmogorovY ⁻¹' S := by simp only [mem_preimage, hY]; exact hu
      rw [indicator_of_notMem hm, indicator_of_notMem hu]

private lemma setLIntegral_indicator_preimage_prod {S : Set ℝ} {B : Set (ℝ × ℝ)}
    (hB : MeasurableSet B) (I : Set ℝ) (g : ℝ → ℝ) (z : ℝ) :
    (∫⁻ v in I, S.indicator (fun y ↦ (Prod.mk (g y) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) v) z
        ∂volume) =
      (1 / 2 : ℝ≥0∞) *
        S.indicator (fun y ↦ ((2 : ℝ≥0∞) • volume.restrict I) (Prod.mk (g y) ⁻¹' B)) z := by
  by_cases hz : z ∈ S
  · have hBu : MeasurableSet (Prod.mk (g z) ⁻¹' B) := (measurable_const.prodMk measurable_id) hB
    have h_eq : ∀ v, S.indicator
        (fun y ↦ (Prod.mk (g y) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) v) z =
        (Prod.mk (g z) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) v := fun v ↦ by simp [hz]
    simp_rw [h_eq]
    rw [setLIntegral_indicator hBu, setLIntegral_one, ← Measure.restrict_apply hBu]
    simp only [hz, indicator_of_mem, smul_apply, smul_eq_mul, one_div, ← mul_assoc]
    rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  · simp [hz]

/-- `borelKolmogorovKernelY` is a regular conditional distribution for `borelKolmogorovMeasure`
given `(borel ℝ).comap borelKolmogorovY`. -/
theorem borelKolmogorovKernelY_isRegCondDistrib :
    IsRegCondDistrib borelKolmogorovKernelY borelKolmogorovMeasure
      ((borel ℝ).comap borelKolmogorovY) := by
  rw [isRegCondDistrib_def]
  refine ⟨measurable_borelKolmogorovY.comap_le, ?_, fun A B hA hB ↦ ?_⟩
  · rw [borelKolmogorovKernelY_def, Kernel.sigmaAlgebra_comap]
    exact comap_mono (Kernel.sigmaAlgebra_le _)
  · obtain ⟨S, hS, rfl⟩ := measurableSet_comap.mp hA
    obtain ⟨hw1, hw2, hw3⟩ := ennreal_bk_weights
    let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let μ₁ : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2))
    let μ₂ : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 / 2 : ℝ) 1)
    let νY : ℝ → Measure (ℝ × ℝ) := fun y ↦
      if y ≤ 1 then
        (2 / 3 : ℝ≥0∞) • ((Measure.dirac y).prod μ₁) +
          (1 / 3 : ℝ≥0∞) • ((Measure.dirac (y / 2)).prod μ₂)
      else
        (Measure.dirac (y / 2)).prod μ₂
    have hm_νY : Measurable fun y ↦ νY y B :=
      (Measure.measurable_coe hB).comp measurable_borelKolmogorovRawY
    have hm_lo : Measurable (S.indicator fun z ↦ μ₁ (Prod.mk z ⁻¹' B)) := by
      rw [show (fun z ↦ μ₁ (Prod.mk z ⁻¹' B)) = fun z ↦ ((Measure.dirac z).prod μ₁) B from
        funext fun z ↦ (prod_dirac_apply z μ₁ hB).symm]
      exact (measurable_dirac_prod_apply measurable_id μ₁ hB).indicator hS
    have hm_hi : Measurable (S.indicator fun z ↦ μ₂ (Prod.mk (z / 2) ⁻¹' B)) := by
      rw [show (fun z ↦ μ₂ (Prod.mk (z / 2) ⁻¹' B)) = fun z ↦ ((Measure.dirac (z / 2)).prod μ₂) B
        from funext fun z ↦ (prod_dirac_apply (z / 2) μ₂ hB).symm]
      exact (measurable_dirac_prod_apply (measurable_id.div_const 2) μ₂ hB).indicator hS
    have h_disj02 : Disjoint (Set.Icc (0 : ℝ) 1) (Set.Ioc 1 2) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have h02 : Set.Icc (0 : ℝ) 2 = Set.Icc (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) 2 :=
      (Set.Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
    let targetVal : ℝ≥0∞ :=
      (1 / 2 : ℝ≥0∞) * (∫⁻ y in Set.Icc (0 : ℝ) 1,
        S.indicator (fun z ↦ μ₁ (Prod.mk z ⁻¹' B)) y ∂volume) +
      (1 / 4 : ℝ≥0∞) * (∫⁻ y in Set.Icc (0 : ℝ) 2,
        S.indicator (fun z ↦ μ₂ (Prod.mk (z / 2) ⁻¹' B)) y ∂volume)
    have h_lhs :
        ∫⁻ ω in borelKolmogorovY ⁻¹' S, borelKolmogorovKernelY ω B ∂borelKolmogorovMeasure =
          targetVal := by
      rw [← lintegral_indicator (measurable_borelKolmogorovY hS), borelKolmogorovMeasure_def,
        lintegral_prod _ (Measurable.aemeasurable (μ := μ₀.prod μ₀)
          ((borelKolmogorovKernelY.measurable_coe hB).indicator (measurable_borelKolmogorovY hS)))]
      have h_split_u : ∀ u : ℝ, (∫⁻ v, (borelKolmogorovY ⁻¹' S).indicator
          (fun w ↦ borelKolmogorovKernelY w B) (u, v) ∂μ₀) =
          (1 / 2 : ℝ≥0∞) * S.indicator (fun y ↦ νY y B) u +
            (1 / 2 : ℝ≥0∞) * S.indicator (fun y ↦ νY y B) (2 * u) := fun u ↦ by
        change ∫⁻ v in Set.Icc (0 : ℝ) 1, _ ∂volume = _
        rw [setLIntegral_Icc_bk_split (g₁ := fun y _ ↦ νY y B) (g₂ := fun y _ ↦ νY y B)
          (fun u v hv _ ↦ by
            have hY : borelKolmogorovY (u, v) = u := ite_eq_left_iff.mpr fun h ↦ absurd hv.2 h
            rw [borelKolmogorovKernelY_def, Kernel.comap_apply, hY, Kernel.coe_mk])
          (fun u v hv _ ↦ by
            have hY : borelKolmogorovY (u, v) = 2 * u :=
              ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (show 1 / 2 ≤ (u, v).2 from hv.1))
            rw [borelKolmogorovKernelY_def, Kernel.comap_apply, hY, Kernel.coe_mk])]
        simp only [setLIntegral_const, Real.volume_Ico, Real.volume_Icc]
        norm_num [ENNReal.ofReal_div_of_pos, mul_comm]
      simp_rw [h_split_u]
      change ∫⁻ u in Set.Icc (0 : ℝ) 1, _ ∂volume = _
      have hm1 : Measurable (S.indicator fun y ↦ νY y B) := hm_νY.indicator hS
      rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1,
        lintegral_const_mul (f := fun u : ℝ ↦ S.indicator (fun y ↦ νY y B) (2 * u)) _
          (hm1.comp (measurable_const.mul measurable_id)),
        setLIntegral_Icc_comp_two_mul hm1,
        h02, Measure.restrict_union h_disj02 measurableSet_Ioc, lintegral_add_measure]
      have h_int_01 :
          (1 / 2 : ℝ≥0∞) *
              (∫⁻ y in Set.Icc (0 : ℝ) 1, S.indicator (fun z ↦ νY z B) y ∂volume) +
            ((1 / 2 : ℝ≥0∞) *
              ∫⁻ y in Set.Icc (0 : ℝ) 1, S.indicator (fun z ↦ νY z B) y ∂volume) * 2⁻¹ =
          (1 / 2 : ℝ≥0∞) * (∫⁻ y in Set.Icc (0 : ℝ) 1,
            S.indicator (fun z ↦ μ₁ (Prod.mk z ⁻¹' B)) y ∂volume) +
          (1 / 4 : ℝ≥0∞) * (∫⁻ y in Set.Icc (0 : ℝ) 1,
            S.indicator (fun z ↦ μ₂ (Prod.mk (z / 2) ⁻¹' B)) y ∂volume) := by
        have h_eq : EqOn
            (fun y ↦ ((1 / 2 : ℝ≥0∞) + (1 / 2) * 2⁻¹) * S.indicator (fun z ↦ νY z B) y)
            (fun y ↦ (1 / 2 : ℝ≥0∞) * S.indicator (fun z ↦ μ₁ (Prod.mk z ⁻¹' B)) y +
              (1 / 4 : ℝ≥0∞) * S.indicator (fun z ↦ μ₂ (Prod.mk (z / 2) ⁻¹' B)) y)
            (Set.Icc 0 1) := by
          intro y hy; by_cases hyS : y ∈ S
          · simp only [hyS, indicator_of_mem, νY, hy.2, ↓reduceIte, add_apply, smul_apply,
              smul_eq_mul, prod_dirac_apply _ _ hB]
            calc ((1 / 2 : ℝ≥0∞) + (1 / 2) * 2⁻¹) *
                    ((2 / 3) * μ₁ (Prod.mk y ⁻¹' B) + (1 / 3) * μ₂ (Prod.mk (y / 2) ⁻¹' B))
                = ((1 / 2 : ℝ≥0∞) * (2 / 3) + (1 / 2) * (2 / 3) * 2⁻¹) *
                    μ₁ (Prod.mk y ⁻¹' B) +
                  ((1 / 2 : ℝ≥0∞) * (1 / 3) + (1 / 2) * (1 / 3) * 2⁻¹) *
                    μ₂ (Prod.mk (y / 2) ⁻¹' B) := by ring
              _ = _ := by rw [hw1, hw2]
          · simp [hyS]
        rw [mul_right_comm (1 / 2 : ℝ≥0∞) _ 2⁻¹, ← add_mul,
          ← lintegral_const_mul ((1 / 2 : ℝ≥0∞) + (1 / 2) * 2⁻¹) hm1,
          setLIntegral_congr_fun measurableSet_Icc h_eq,
          lintegral_add_left (hm_lo.const_mul _), lintegral_const_mul _ hm_lo,
          lintegral_const_mul _ hm_hi]
      have h_int_12 : (1 / 2 : ℝ≥0∞) * 2⁻¹ *
          (∫⁻ y in Set.Ioc (1 : ℝ) 2, S.indicator (fun z ↦ νY z B) y ∂volume) =
          (1 / 4 : ℝ≥0∞) * (∫⁻ y in Set.Ioc (1 : ℝ) 2,
            S.indicator (fun z ↦ μ₂ (Prod.mk (z / 2) ⁻¹' B)) y ∂volume) := by
        rw [mul_assoc, ← lintegral_const_mul (2⁻¹ : ℝ≥0∞) hm1,
          ← lintegral_const_mul (1 / 2 : ℝ≥0∞) (hm1.const_mul _),
          setLIntegral_congr_fun measurableSet_Ioc (fun y hy ↦ ?_), lintegral_const_mul _ hm_hi]
        by_cases hyS : y ∈ S
        · simp only [hyS, indicator_of_mem, νY, not_le_of_gt hy.1, ↓reduceIte,
            prod_dirac_apply _ _ hB]; rw [← mul_assoc, hw3]
        · simp [hyS]
      dsimp only [targetVal]
      conv_lhs =>
        ring
        rw [h_int_01, h_int_12, add_assoc, ← mul_add,
          ← lintegral_add_measure, ← Measure.restrict_union h_disj02 measurableSet_Ioc, ← h02]
    have h_rhs : borelKolmogorovMeasure (borelKolmogorovY ⁻¹' S ∩ B) = targetVal := by
      rw [borelKolmogorovMeasure_def,
        Measure.prod_apply ((measurable_borelKolmogorovY hS).inter hB)]
      change ∫⁻ u in Set.Icc (0 : ℝ) 1, μ₀ (Prod.mk u ⁻¹' (borelKolmogorovY ⁻¹' S ∩ B)) ∂volume = _
      have h_split_u : ∀ u : ℝ, μ₀ (Prod.mk u ⁻¹' (borelKolmogorovY ⁻¹' S ∩ B)) =
          (1 / 2 : ℝ≥0∞) * S.indicator (fun z ↦ μ₁ (Prod.mk z ⁻¹' B)) u +
            (1 / 2 : ℝ≥0∞) * S.indicator (fun z ↦ μ₂ (Prod.mk (z / 2) ⁻¹' B)) (2 * u) := by
        intro u
        have h_u_meas : MeasurableSet (Prod.mk u ⁻¹' (borelKolmogorovY ⁻¹' S ∩ B)) :=
          (measurable_const.prodMk measurable_id) ((measurable_borelKolmogorovY hS).inter hB)
        have h_ind_rew : (fun v ↦ (Prod.mk u ⁻¹' (borelKolmogorovY ⁻¹' S ∩ B)).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) v) = fun v ↦ (borelKolmogorovY ⁻¹' S).indicator
            (fun w ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) w) (u, v) := by
          ext v; by_cases h1 : (u, v) ∈ borelKolmogorovY ⁻¹' S <;> by_cases h2 : (u, v) ∈ B <;>
            simp [h1, h2]
        rw [Measure.restrict_apply h_u_meas,
          ← setLIntegral_one (μ := volume)
            (s := Prod.mk u ⁻¹' (borelKolmogorovY ⁻¹' S ∩ B) ∩ Set.Icc (0 : ℝ) 1),
          (setLIntegral_indicator h_u_meas (fun _ ↦ (1 : ℝ≥0∞))).symm, h_ind_rew,
          setLIntegral_Icc_bk_split
            (g₁ := fun y v ↦ (Prod.mk y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) v)
            (g₂ := fun y v ↦ (Prod.mk (y / 2) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) v)
            (fun y v _ _ ↦ by by_cases h : (y, v) ∈ B <;> simp [h])
            (fun y v _ _ ↦ by
              have hy : (2 * y) / 2 = y := by ring
              by_cases h : (y, v) ∈ B <;> simp [h, hy]),
          setLIntegral_congr Ico_ae_eq_Icc,
          setLIntegral_indicator_preimage_prod hB (Set.Icc (0 : ℝ) (1 / 2)) (fun y ↦ y) u,
          setLIntegral_indicator_preimage_prod hB (Set.Icc (1 / 2 : ℝ) 1) (· / 2) (2 * u)]
      simp_rw [h_split_u]
      dsimp only [targetVal]
      rw [lintegral_add_left (hm_lo.const_mul _), lintegral_const_mul _ hm_lo,
        lintegral_const_mul (f := fun u : ℝ ↦
          S.indicator (fun z ↦ μ₂ (Prod.mk (z / 2) ⁻¹' B)) (2 * u)) _
          (hm_hi.comp (measurable_const.mul measurable_id)),
        setLIntegral_Icc_comp_two_mul hm_hi, ← mul_assoc, hw3]
    rw [h_lhs, h_rhs]

/-- At `ω₀ = (0, 0)`, the conditional probabilities `R_X (0, 0)` and `R_Y (0, 0)` differ
(evaluating to `1 / 2` versus `2 / 3` on `Set.univ ×ˢ Set.Icc 0 (1 / 2)`). -/
theorem borelKolmogorovKernelX_zero_ne_borelKolmogorovKernelY_zero :
    borelKolmogorovKernelX (0, 0) ≠ borelKolmogorovKernelY (0, 0) := by
  intro h_eq
  let B : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc (0 : ℝ) (1 / 2)
  have h_eval := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ B) h_eq
  have h1 : (volume.restrict (Set.Icc (0 : ℝ) (1 / 2))) (Set.Icc 0 (1 / 2)) = (1 / 2 : ℝ≥0∞) := by
    rw [Measure.restrict_apply_self volume (Set.Icc (0 : ℝ) (1 / 2)), Real.volume_Icc]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hX_val : borelKolmogorovKernelX (0, 0) B = (1 / 2 : ℝ≥0∞) := by
    dsimp only [B]
    rw [borelKolmogorovKernelX_apply, Measure.prod_prod, measure_univ, one_mul,
      Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hY_val : borelKolmogorovKernelY (0, 0) B = (2 / 3 : ℝ≥0∞) := by
    rw [borelKolmogorovKernelY_apply]
    have hY0 : borelKolmogorovY (0, 0) = 0 := by simp
    dsimp only [B]
    simp only [hY0, zero_le_one, ↓reduceIte, add_apply, smul_apply, smul_eq_mul,
      Measure.prod_prod, measure_univ, one_mul, zero_div]
    have h2 : (volume.restrict (Set.Icc (1 / 2 : ℝ) 1)) (Set.Icc 0 (1 / 2)) = 0 := by
      have hinter : Set.Icc (0 : ℝ) (1 / 2) ∩ Set.Icc (1 / 2 : ℝ) 1 = {1 / 2} := by
        ext x; simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
        exact ⟨fun ⟨⟨_, hx2⟩, ⟨hx1, _⟩⟩ ↦ by linarith, fun h ↦ by subst h; norm_num⟩
      rw [Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_singleton]
    rw [h1, h2, one_div (2 : ℝ≥0∞), ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]; simp
  rw [hX_val, hY_val] at h_eval
  have h6 := congrArg (· * (6 : ℝ≥0∞)) h_eval
  rw [one_div, div_eq_mul_inv, show (6 : ℝ≥0∞) = 2 * 3 by norm_num, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
    show (2 : ℝ≥0∞) * 3 = 3 * 2 by ring, mul_assoc (2 : ℝ≥0∞), ← mul_assoc (3 : ℝ≥0∞)⁻¹ 3 2,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at h6
  norm_num at h6

/-- **Remark 12 (`remark:proper:borel-kolmogorov`, Borel–Kolmogorov paradox)**: on the standard
Borel probability space `(ℝ × ℝ, borelKolmogorovMeasure)`, the random variables
`X = borelKolmogorovX` and `Y = borelKolmogorovY` share the same atom `{X = 0} = {Y = 0}`
containing `ω₀ = (0, 0)`, yet their regular conditional distributions `R_X` and `R_Y` differ at
`ω₀`. -/
theorem remark_borel_kolmogorov :
    ∃ (μ : Measure (ℝ × ℝ)) (X Y : ℝ × ℝ → ℝ) (R_X R_Y : Kernel (ℝ × ℝ) (ℝ × ℝ))
      (ω₀ : ℝ × ℝ) (x_star y_star : ℝ),
      IsProbabilityMeasure μ ∧ Measurable X ∧ Measurable Y ∧
      IsMarkovKernel R_X ∧ IsMarkovKernel R_Y ∧
      @measurableAtom (ℝ × ℝ) ((borel ℝ).comap X) ω₀ = X ⁻¹' {x_star} ∧
      @measurableAtom (ℝ × ℝ) ((borel ℝ).comap Y) ω₀ = Y ⁻¹' {y_star} ∧
      X ⁻¹' {x_star} = Y ⁻¹' {y_star} ∧ ω₀ ∈ X ⁻¹' {x_star} ∧
      IsRegCondDistrib R_X μ ((borel ℝ).comap X) ∧
      IsRegCondDistrib R_Y μ ((borel ℝ).comap Y) ∧
      R_X ω₀ ≠ R_Y ω₀ :=
  ⟨borelKolmogorovMeasure, borelKolmogorovX, borelKolmogorovY, borelKolmogorovKernelX,
    borelKolmogorovKernelY, (0, 0), 0, 0, instIsProbabilityMeasureBorelKolmogorovMeasure,
    measurable_borelKolmogorovX, measurable_borelKolmogorovY,
    instIsMarkovKernelBorelKolmogorovKernelX, instIsMarkovKernelBorelKolmogorovKernelY,
    by simp [measurableAtom_comap_borelKolmogorovX],
    by simp [measurableAtom_comap_borelKolmogorovY],
    preimage_borelKolmogorovX_zero_eq_preimage_borelKolmogorovY_zero, by simp,
    borelKolmogorovKernelX_isRegCondDistrib, borelKolmogorovKernelY_isRegCondDistrib,
    borelKolmogorovKernelX_zero_ne_borelKolmogorovKernelY_zero⟩

end BorelKolmogorov

section PropositionThirteen

private lemma map_comap_subtype_val {α : Type*} [MeasurableSpace α] {C : Set α}
    (hCm : MeasurableSet C) (ν : Measure α) :
    (ν.comap (Subtype.val : C → α)).map Subtype.val = ν.restrict C := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_subtype_coe hs,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ (MeasurableEmbedding.subtype_coe hCm).measurableSet_image.mpr ht) _
      (measurable_subtype_coe hs),
    Subtype.image_preimage_coe, Set.inter_comm, Measure.restrict_apply hs]

private lemma setLIntegral_comap_val_eq_measure_inter
    {X : Type*} {G : MeasurableSpace X} [mX : MeasurableSpace X]
    {R : Kernel X X} {ν : Measure X} (hR : IsRegCondDistrib R ν G)
    {C : Set X} (hCmX : MeasurableSet C) (hCnull : ν Cᶜ = 0)
    {U : Set C} {A B : Set X} (hAm : MeasurableSet[G] A) (hBmX : MeasurableSet B)
    (hU : MeasurableSet U) (hApre : (Subtype.val : C → X) ⁻¹' A = U) :
    ∫⁻ z in U, R z.1 B ∂(ν.comap (Subtype.val : C → X)) = ν (A ∩ B) := by
  rw [← lintegral_indicator hU, ← hApre]
  have h_ind : (fun z : C ↦ ((Subtype.val : C → X) ⁻¹' A).indicator
      (fun w : C ↦ R w.1 B) z) = fun z : C ↦ A.indicator (fun x ↦ R x B) z.1 := by
    ext z; by_cases hz : z.1 ∈ A <;> simp [hz]
  have hm_ind : Measurable (A.indicator fun x ↦ R x B) :=
    ((hR.measurable hBmX).mono hR.le le_rfl).indicator (hR.le A hAm)
  have h1 : ν ((A ∩ C) \ A) = 0 := by
    rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty]
  have h2 : ν (A \ (A ∩ C)) = 0 :=
    measure_mono_null (fun x hx ↦ show x ∈ Cᶜ from fun hxC ↦ hx.2 ⟨hx.1, hxC⟩) hCnull
  rw [h_ind, ← lintegral_map hm_ind measurable_subtype_coe, map_comap_subtype_val hCmX,
    setLIntegral_indicator (hR.le A hAm), setLIntegral_congr (ae_eq_set.mpr ⟨h1, h2⟩),
    hR.setLIntegral_eq hAm hBmX]

private lemma measure_ae_eq_of_countablyGenerated
    {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {μ : Measure X} {κ₁ κ₂ : X → Measure X}
    (h_gen : ∀ B : Set X, MeasurableSet B → ∀ᵐ x ∂μ, κ₁ x B = κ₂ x B)
    (h_fin : ∀ᵐ x ∂μ, IsFiniteMeasure (κ₁ x)) :
    κ₁ =ᵐ[μ] κ₂ := by
  obtain ⟨𝒞, h𝒞_count, h𝒞_pi, h𝒞_univ, h𝒞_gen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := X)
  filter_upwards [(ae_ball_iff h𝒞_count).mpr fun B hB ↦
      h_gen B (h𝒞_gen ▸ measurableSet_generateFrom hB), h_fin] with x hx hRx_fin
  exact Measure.ext_of_generateFrom_of_iUnion 𝒞 (fun _ ↦ Set.univ) h𝒞_gen h𝒞_pi
    (iUnion_const _) (fun _ ↦ h𝒞_univ) (fun _ ↦ measure_ne_top (κ₁ x) _) fun B hB ↦ hx B hB

/-- **Proposition 13 `(i)`**: an r.c.d. `R` for `ν` given `G` assigns equal conditional
distributions `R x = R y` whenever `[x]_G = [y]_G`. -/
theorem IsRegCondDistrib.apply_eq_of_measurableAtom_eq
    {X : Type*} {G : MeasurableSpace X} [mX : MeasurableSpace X]
    {R : Kernel X X} {ν : Measure X}
    (hR : IsRegCondDistrib R ν G) {x y : X}
    (h_atom : @measurableAtom X G x = @measurableAtom X G y) :
    R x = R y :=
  ProbabilityTheory.Kernel.apply_eq_of_mem_measurableAtom_of_le
    (R := R) hR.sigmaAlgebra_le (h_atom ▸ @mem_measurableAtom_self X G x)

/-- **Proposition 13 `(ii)`**: on a countably generated space `(X, mX)`, if `R` is an r.c.d. for
`ν` given `G` and `A ∈ G` is a `G`-atom with `0 < ν A < ⊤`, then `R x = cond ν A` for
`(ν.restrict A)`-a.e. `x`. -/
theorem IsRegCondDistrib.ae_eq_cond_of_isMeasurableAtom
    {X : Type*} {G : MeasurableSpace X} [mX : MeasurableSpace X] [CountablyGenerated X]
    {R : Kernel X X} {ν : Measure X}
    (hR : IsRegCondDistrib R ν G) {A : Set X} (hA : IsMeasurableAtom G A)
    (hA_zero : ν A ≠ 0) (hA_top : ν A ≠ ⊤) :
    ∀ᵐ x ∂(ν.restrict A), R x = cond ν A := by
  obtain ⟨hAm, _, hAmin⟩ := (isMeasurableAtom_def G A).mp hA
  have hAmX : MeasurableSet A := hR.le A hAm
  let μA : Measure X := ν.restrict A
  have hμA_fin : IsFiniteMeasure μA := ⟨by simp [μA, lt_top_iff_ne_top, hA_top]⟩
  have h_set : ∀ B : Set X, MeasurableSet B → ∀ᵐ x ∂μA, R x B = cond ν A B := by
    intro B hB
    refine ae_of_ae_trim hR.le (@ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite X G
      (μA.trim hR.le) _ _ _ (hR.measurable hB) measurable_const fun U hU _ ↦ ?_)
    have hUmX : MeasurableSet U := hR.le U hU
    rw [setLIntegral_trim hR.le (hR.measurable hB) hU,
      setLIntegral_trim hR.le measurable_const hU, setLIntegral_const]
    simp only [μA, Measure.restrict_restrict hUmX, Measure.restrict_apply hUmX]
    by_cases hne : (U ∩ A).Nonempty
    · rw [inter_eq_right.mpr (hAmin U hU hne), hR.setLIntegral_eq hAm hB, cond_apply hAmX]
      calc ν (A ∩ B)
          = ((ν A)⁻¹ * ν A) * ν (A ∩ B) := by
              rw [ENNReal.inv_mul_cancel hA_zero hA_top, one_mul]
        _ = (ν A)⁻¹ * ν (A ∩ B) * ν A := by ring
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  have h_fin : ∀ᵐ x ∂μA, IsFiniteMeasure (R x) := by
    filter_upwards [h_set Set.univ MeasurableSet.univ] with x hx
    refine ⟨?_⟩
    rw [hx, cond_apply hAmX, Set.inter_univ, ENNReal.inv_mul_cancel hA_zero hA_top]
    exact ENNReal.one_lt_top
  exact measure_ae_eq_of_countablyGenerated h_set h_fin

/-- **Proposition 13 `(ii)` (implication form under `ν`)**: on a countably generated space
`(X, mX)`, if `R` is an r.c.d. for `ν` given `G` and `A ∈ G` is a `G`-atom with `0 < ν A < ⊤`,
then `R x = cond ν A` for `ν`-a.e. `x` with `x ∈ A`. -/
theorem IsRegCondDistrib.ae_imp_eq_cond_of_isMeasurableAtom
    {X : Type*} {G : MeasurableSpace X} [mX : MeasurableSpace X] [CountablyGenerated X]
    {R : Kernel X X} {ν : Measure X}
    (hR : IsRegCondDistrib R ν G) {A : Set X} (hA : IsMeasurableAtom G A)
    (hA_zero : ν A ≠ 0) (hA_top : ν A ≠ ⊤) :
    ∀ᵐ x ∂ν, x ∈ A → R x = cond ν A :=
  (ae_restrict_iff' (hR.le A ((isMeasurableAtom_def G A).mp hA).1)).mp
    (hR.ae_eq_cond_of_isMeasurableAtom hA hA_zero hA_top)

/-- **Proposition 13 `(iii)`**: on a standard Borel space `(X, mX)`, if `G, H ≤ mX` are both
countably generated under a finite measure `ν` and have equal measurable atoms `ν`-almost
everywhere, then any r.c.d.s `R_G` given `G` and `R_H` given `H` satisfy `R_G =ᵐ[ν] R_H`. -/
theorem IsRegCondDistrib.ae_eq_of_ae_measurableAtom_eq
    {X : Type*} {G H : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {R_G R_H : Kernel X X} {ν : Measure X} [IsFiniteMeasure ν]
    (hRG : IsRegCondDistrib R_G ν G) (hRH : IsRegCondDistrib R_H ν H)
    (hcgG : G.IsCountablyGeneratedUnder ν) (hcgH : H.IsCountablyGeneratedUnder ν)
    (hatom : ∀ᵐ x ∂ν, @measurableAtom X G x = @measurableAtom X H x) :
    R_G =ᵐ[ν] R_H := by
  obtain ⟨C, hCmX, hCnull, htr⟩ :=
    MeasurableSpace.exists_measurableSet_comap_val_eq_of_isCountablyGeneratedUnder
      hRG.le hRH.le hcgG hcgH hatom
  let νC : Measure C := ν.comap (Subtype.val : C → X)
  have hνC_fin : IsFiniteMeasure νC := ⟨by
    change ν.comap (Subtype.val : C → X) Set.univ < ⊤
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe hCmX).measurableSet_image.mpr hs) _
      MeasurableSet.univ]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top ν Set.univ)⟩
  have h_le_C : G.comap (Subtype.val : C → X) ≤ mX.comap (Subtype.val : C → X) :=
    comap_mono hRG.le
  have h_set : ∀ B : Set X, MeasurableSet B → ∀ᵐ x ∂ν, R_G x B = R_H x B := by
    intro B hBmX
    have hgG : Measurable[G.comap (Subtype.val : C → X)] (fun z : C ↦ R_G z.1 B) :=
      Measurable.comp (mβ := G) (hRG.measurable hBmX) (@measurable_subtype_coe X G (fun x ↦ x ∈ C))
    have hgH : Measurable[G.comap (Subtype.val : C → X)] (fun z : C ↦ R_H z.1 B) :=
      htr ▸ Measurable.comp (mβ := H) (hRH.measurable hBmX)
        (@measurable_subtype_coe X H (fun x ↦ x ∈ C))
    have h_trim_eq : (fun z : C ↦ R_G z.1 B) =ᵐ[νC.trim h_le_C] fun z : C ↦ R_H z.1 B := by
      refine @ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite C (G.comap (Subtype.val : C → X))
        (νC.trim h_le_C) _ _ _ hgG hgH fun U hU _ ↦ ?_
      rw [setLIntegral_trim h_le_C hgG hU, setLIntegral_trim h_le_C hgH hU]
      obtain ⟨A_G, hA_Gm, hA_Gpre⟩ := measurableSet_comap.mp hU
      obtain ⟨A_H, hA_Hm, hA_Hpre⟩ := measurableSet_comap.mp (htr ▸ hU)
      have h_inter_C : A_G ∩ C = A_H ∩ C := by
        rw [inter_comm, ← Subtype.image_preimage_coe, hA_Gpre, ← hA_Hpre,
          Subtype.image_preimage_coe, inter_comm]
      rw [setLIntegral_comap_val_eq_measure_inter hRG hCmX hCnull hA_Gm hBmX (h_le_C U hU) hA_Gpre,
        setLIntegral_comap_val_eq_measure_inter hRH hCmX hCnull hA_Hm hBmX (h_le_C U hU) hA_Hpre]
      exact measure_congr (ae_eq_set.mpr
        ⟨measure_mono_null (fun x hx ↦ show x ∈ Cᶜ from fun hxC ↦ hx.2
            ⟨((Set.ext_iff.mp h_inter_C x).mp ⟨hx.1.1, hxC⟩).1, hx.1.2⟩) hCnull,
         measure_mono_null (fun x hx ↦ show x ∈ Cᶜ from fun hxC ↦ hx.2
            ⟨((Set.ext_iff.mp h_inter_C x).mpr ⟨hx.1.1, hxC⟩).1, hx.1.2⟩) hCnull⟩)
    let E : Set C := {z : C | R_G z.1 B ≠ R_H z.1 B}
    have hE_img_null : ν ((Subtype.val : C → X) '' E) = 0 := by
      have h_img_mX : MeasurableSet ((Subtype.val : C → X) '' E) :=
        (MeasurableEmbedding.subtype_coe hCmX).measurableSet_image.mpr
          (h_le_C E (measurableSet_eq_fun hgG hgH).compl)
      rw [← inter_eq_left.mpr (Subtype.coe_image_subset C E), ← Measure.restrict_apply h_img_mX,
        ← map_comap_subtype_val hCmX, Measure.map_apply measurable_subtype_coe h_img_mX,
        Subtype.val_injective.preimage_image]
      exact ae_iff.mp (ae_of_ae_trim h_le_C h_trim_eq)
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hCnull hE_img_null)
    by_cases hxC : x ∈ C
    · exact Or.inr ⟨⟨x, hxC⟩, hx, rfl⟩
    · exact Or.inl hxC
  have h_fin_G : ∀ᵐ x ∂ν, IsFiniteMeasure (R_G x) := by
    refine (ae_lt_top (R_G.measurable_coe MeasurableSet.univ) ?_).mono fun x hx ↦ ⟨hx⟩
    rw [← setLIntegral_univ, hRG.setLIntegral_eq (@MeasurableSet.univ X G) MeasurableSet.univ,
      Set.univ_inter]
    exact measure_ne_top ν Set.univ
  exact measure_ae_eq_of_countablyGenerated h_set h_fin_G

/-- **Proposition 13 (`result:proper:r.c.d.s`)**: bundled summary of all three atom-invariance
and atom-equivalence properties of regular conditional distributions on a standard Borel space. -/
theorem proposition_rcds_atoms
    {X : Type*} {G H : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {R_G R_H : Kernel X X} {ν : Measure X} [IsFiniteMeasure ν]
    (hRG : IsRegCondDistrib R_G ν G) (hRH : IsRegCondDistrib R_H ν H) :
    (∀ x y : X, @measurableAtom X G x = @measurableAtom X G y → R_G x = R_G y) ∧
    (∀ A : Set X, IsMeasurableAtom G A → ν A ≠ 0 → ∀ᵐ x ∂(ν.restrict A), R_G x = cond ν A) ∧
    (G.IsCountablyGeneratedUnder ν → H.IsCountablyGeneratedUnder ν →
      (∀ᵐ x ∂ν, @measurableAtom X G x = @measurableAtom X H x) → R_G =ᵐ[ν] R_H) :=
  ⟨fun _ _ h ↦ hRG.apply_eq_of_measurableAtom_eq h,
   fun A hA hA0 ↦ hRG.ae_eq_cond_of_isMeasurableAtom hA hA0 (measure_ne_top ν A),
   fun hcgG hcgH hatom ↦ hRG.ae_eq_of_ae_measurableAtom_eq hRH hcgG hcgH hatom⟩

end PropositionThirteen
end Papers.arxiv_2503_20489
