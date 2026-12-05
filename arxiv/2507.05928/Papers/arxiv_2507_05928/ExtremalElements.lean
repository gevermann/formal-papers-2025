module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Matvei Zhukov, "Sharp
   constants relating the sub-Gaussian norm and the sub-Gaussian parameter", arXiv:2507.05928,
   https://arxiv.org/abs/2507.05928, DOI: https://doi.org/10.1214/26-ecp761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2507_05928.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Extremal Elements of the Centered $\psi_2$-Unit-Ball Moment Set

Characterization of the extreme points of `momentSet`, the continuous affine embedding of
`ProbabilityMeasure ℝ` into `WeakDual ℝ (ℝ →ᵇ ℝ)` for Krein–Milman reduction, and an explicit
three-point strict-interior counterexample to the literal equality in Lemma 2.6 of the source.

## Main declarations

* `Papers.arxiv_2507_05928.IsExtremalInMomentSet`,
  `Papers.arxiv_2507_05928.isExtremalInMomentSet_def`,
  `Papers.arxiv_2507_05928.isExtremalInMomentSet_iff`,
  `Papers.arxiv_2507_05928.not_isExtremalInMomentSet_of_midpoint`: Extremal elements of
  `momentSet` under nontrivial convex combinations.
* `Papers.arxiv_2507_05928.probMeasureToWeakDual`,
  `Papers.arxiv_2507_05928.probMeasureToWeakDual_def`,
  `Papers.arxiv_2507_05928.probMeasureToWeakDual_apply`,
  `Papers.arxiv_2507_05928.continuous_probMeasureToWeakDual`,
  `Papers.arxiv_2507_05928.injective_probMeasureToWeakDual`,
  `Papers.arxiv_2507_05928.locallyConvexSpace_weakDualBoundedContinuousFunction`,
  `Papers.arxiv_2507_05928.convex_image_probMeasureToWeakDual_momentSet`,
  `Papers.arxiv_2507_05928.mem_extremePoints_image_probMeasureToWeakDual_iff`: Continuous,
  injective, affine embedding of `ProbabilityMeasure ℝ` into the locally convex weak-$*$ dual
  `WeakDual ℝ (ℝ →ᵇ ℝ)` identifying `IsExtremalInMomentSet` with `Set.extremePoints ℝ`.
* `Papers.arxiv_2507_05928.diracZeroProb_isExtremalInMomentSet`,
  `Papers.arxiv_2507_05928.isExtremalInMomentSet_of_mem_finiteSupportMomentSet_two`,
  `Papers.arxiv_2507_05928.isExtremalInMomentSet_of_mem_finiteSupportMomentSet_three_boundary`,
  `Papers.arxiv_2507_05928.isExtremalInMomentSet_iff_union`,
  `Papers.arxiv_2507_05928.isExtremalInMomentSet_subset_union_three`: Exact characterization
  of extreme points of `momentSet` as `finiteSupportMomentSet 1 ∪ finiteSupportMomentSet 2`
  together with the boundary stratum
  `{ν ∈ finiteSupportMomentSet 3 | ∫⁻ x, ofReal (exp (x^2)) dν = 2}`,
  and the inclusion into
  `finiteSupportMomentSet 1 ∪ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3`.
* `Papers.arxiv_2507_05928.threePointStrictInterior`,
  `Papers.arxiv_2507_05928.threePointStrictInterior_mem_finiteSupportMomentSet_three`,
  `Papers.arxiv_2507_05928.integral_exp_sq_threePointStrictInterior`,
  `Papers.arxiv_2507_05928.not_isExtremalInMomentSet_threePointStrictInterior`,
  `Papers.arxiv_2507_05928.extremalMomentSet_ne_union_three`: Explicit symmetric
  three-point law `(1/4) δ_{-1} + (1/2) δ_0 + (1/4) δ_1` lying in `finiteSupportMomentSet 3`
  with `∫ exp(x^2) dμ = (e + 1) / 2 < 2`, non-extremal in `momentSet`, and explicit disproof
  of literal Lemma 2.6.

## Source correspondence

`Paper.tex` (`arXiv:2507.05928v1`):
* `\label{sec:ReductionToFinitelySupportedDistributions}`: `IsExtremalInMomentSet`,
  `isExtremalInMomentSet_def`, `isExtremalInMomentSet_iff`,
  `probMeasureToWeakDual`, `continuous_probMeasureToWeakDual`,
  `injective_probMeasureToWeakDual`, `convex_image_probMeasureToWeakDual_momentSet`,
  `mem_extremePoints_image_probMeasureToWeakDual_iff`.
* `\label{the:ExtremalElements}` (repaired characterization, inclusion, and disproof):
  `isExtremalInMomentSet_iff_union`, `isExtremalInMomentSet_subset_union_three`,
  `threePointStrictInterior`, `threePointStrictInterior_mem_finiteSupportMomentSet_three`,
  `integral_exp_sq_threePointStrictInterior`,
  `not_isExtremalInMomentSet_threePointStrictInterior`, `extremalMomentSet_ne_union_three`.

## Formalization Notes

In `Paper.tex`, Lemma 2.6 states
$\mathrm{ex}(\mathcal{H}) = \mathcal{H}_1 \cup \mathcal{H}_2 \cup \mathcal{H}_3$. While every
extremal element lies in $\mathcal{H}_1 \cup \mathcal{H}_2 \cup \mathcal{H}_3$
(`isExtremalInMomentSet_subset_union_three`), the reverse inclusion holds on $\mathcal{H}_3$
only on the active moment boundary $\int \exp(x^2)\,\mu(dx) = 2$
(`isExtremalInMomentSet_iff_union`). For any $\mu = \sum_{j=1}^3 p_j \delta_{x_j} \in \mathcal{H}_3$
with $\int \exp(x^2)\,\mu(dx) < 2$, the linear system $(1, x_j, \exp(x_j^2)) c = (0, 0, 1)$ has a
unique nonzero solution $c \in \mathbb{R}^3$ by invertibility of `gradMomentMatrix x`, so
$\mu = \frac{1}{2}\mu_+ + \frac{1}{2}\mu_-$ for distinct $\mu_\pm \in \mathcal{H}_3$ with weights
$p_j \pm \varepsilon c_j > 0$. An explicit witness is
$\mu_0 = \frac{1}{4}\delta_{-1} + \frac{1}{2}\delta_0 + \frac{1}{4}\delta_1$
(`threePointStrictInterior`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology BoundedContinuousFunction Matrix

namespace Papers.arxiv_2507_05928

/-! ### Extremal elements of `momentSet` -/

section ExtremalDef

/-- A probability measure `μ` on `ℝ` is extremal in `momentSet` if `μ ∈ momentSet` and `μ` cannot
be written as a proper convex combination `a • μ₁ + b • μ₂` (`0 < a`, `0 < b`, `a + b = 1`) of
distinct elements `μ₁, μ₂ ∈ momentSet`. -/
def IsExtremalInMomentSet (μ : ProbabilityMeasure ℝ) : Prop :=
  μ ∈ momentSet ∧ ∀ μ₁ ∈ momentSet, ∀ μ₂ ∈ momentSet, ∀ a b : ℝ≥0,
    0 < a → 0 < b → a + b = 1 → (μ : Measure ℝ) = a • (μ₁ : Measure ℝ) + b • (μ₂ : Measure ℝ) →
      μ₁ = μ ∧ μ₂ = μ

/-- Definitional expansion of `IsExtremalInMomentSet`. -/
lemma isExtremalInMomentSet_def (μ : ProbabilityMeasure ℝ) :
    IsExtremalInMomentSet μ ↔
      μ ∈ momentSet ∧ ∀ μ₁ ∈ momentSet, ∀ μ₂ ∈ momentSet, ∀ a b : ℝ≥0,
        0 < a → 0 < b → a + b = 1 →
          (μ : Measure ℝ) = a • (μ₁ : Measure ℝ) + b • (μ₂ : Measure ℝ) →
            μ₁ = μ ∧ μ₂ = μ :=
  Iff.rfl

/-- Membership characterization for `IsExtremalInMomentSet`. -/
@[simp, grind =]
theorem isExtremalInMomentSet_iff {μ : ProbabilityMeasure ℝ} :
    IsExtremalInMomentSet μ ↔
      μ ∈ momentSet ∧ ∀ μ₁ ∈ momentSet, ∀ μ₂ ∈ momentSet, ∀ a b : ℝ≥0,
        0 < a → 0 < b → a + b = 1 →
          (μ : Measure ℝ) = a • (μ₁ : Measure ℝ) + b • (μ₂ : Measure ℝ) →
            μ₁ = μ ∧ μ₂ = μ :=
  Iff.rfl

/-- A measure that is the midpoint of two distinct elements of `momentSet` is not extremal in
`momentSet`. -/
theorem not_isExtremalInMomentSet_of_midpoint {μ μ₁ μ₂ : ProbabilityMeasure ℝ}
    (hμ₁ : μ₁ ∈ momentSet) (hμ₂ : μ₂ ∈ momentSet) (hne : μ₁ ≠ μ₂)
    (hmid : (μ : Measure ℝ) =
      (1 / 2 : ℝ≥0) • (μ₁ : Measure ℝ) + (1 / 2 : ℝ≥0) • (μ₂ : Measure ℝ)) :
    ¬ IsExtremalInMomentSet μ := by
  intro h
  have hhalf : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 := by norm_num
  obtain ⟨h1, h2⟩ := h.2 μ₁ hμ₁ μ₂ hμ₂ (1 / 2) (1 / 2) hhalf hhalf hsum hmid
  exact hne (h1.trans h2.symm)

end ExtremalDef

/-! ### Continuous affine embedding into `WeakDual ℝ (ℝ →ᵇ ℝ)` -/

section WeakDualEmbedding

/-- Canonical integration pairing mapping a Borel probability measure `μ : ProbabilityMeasure ℝ`
to the continuous linear functional `f ↦ ∫ x : ℝ, f x ∂(μ : Measure ℝ)` in the weak-$*$ dual
`WeakDual ℝ (ℝ →ᵇ ℝ)`. -/
def probMeasureToWeakDual (μ : ProbabilityMeasure ℝ) : WeakDual ℝ (ℝ →ᵇ ℝ) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun f : ℝ →ᵇ ℝ ↦ ∫ x : ℝ, f x ∂(μ : Measure ℝ)
      map_add' := fun f g ↦ integral_add
        (BoundedContinuousFunction.integrable (μ : Measure ℝ) f)
        (BoundedContinuousFunction.integrable (μ : Measure ℝ) g)
      map_smul' := fun c f ↦ by simp [integral_const_mul] }
    1 fun f ↦ by
      have hbound : ‖∫ x : ℝ, f x ∂(μ : Measure ℝ)‖ ≤ ‖f‖ * (μ : Measure ℝ).real Set.univ :=
        norm_integral_le_of_norm_le_const
          (Eventually.of_forall fun x ↦ BoundedContinuousFunction.norm_coe_le_norm f x)
      simpa using hbound

/-- Definitional expansion of `probMeasureToWeakDual`. -/
lemma probMeasureToWeakDual_def (μ : ProbabilityMeasure ℝ) :
    probMeasureToWeakDual μ = StrongDual.toWeakDual (LinearMap.mkContinuous
      { toFun := fun f : ℝ →ᵇ ℝ ↦ ∫ x : ℝ, f x ∂(μ : Measure ℝ)
        map_add' := fun f g ↦ integral_add
          (BoundedContinuousFunction.integrable (μ : Measure ℝ) f)
          (BoundedContinuousFunction.integrable (μ : Measure ℝ) g)
        map_smul' := fun c f ↦ by simp [integral_const_mul] }
      1 fun f ↦ by
        have hbound : ‖∫ x : ℝ, f x ∂(μ : Measure ℝ)‖ ≤ ‖f‖ * (μ : Measure ℝ).real Set.univ :=
          norm_integral_le_of_norm_le_const
            (Eventually.of_forall fun x ↦ BoundedContinuousFunction.norm_coe_le_norm f x)
        simpa using hbound) :=
  rfl

/-- Evaluating `probMeasureToWeakDual μ` on `f : ℝ →ᵇ ℝ` computes
`∫ x : ℝ, f x ∂(μ : Measure ℝ)`. -/
@[simp, grind =]
theorem probMeasureToWeakDual_apply (μ : ProbabilityMeasure ℝ) (f : ℝ →ᵇ ℝ) :
    probMeasureToWeakDual μ f = ∫ x : ℝ, f x ∂(μ : Measure ℝ) :=
  rfl

/-- The weak-$*$ dual `WeakDual ℝ (ℝ →ᵇ ℝ)` is a locally convex topological vector space
over `ℝ`. -/
theorem locallyConvexSpace_weakDualBoundedContinuousFunction :
    LocallyConvexSpace ℝ (WeakDual ℝ (ℝ →ᵇ ℝ)) :=
  inferInstanceAs <| LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ (ℝ →ᵇ ℝ)))

/-- `probMeasureToWeakDual` is continuous from the weak topology on `ProbabilityMeasure ℝ` to the
weak-$*$ topology on `WeakDual ℝ (ℝ →ᵇ ℝ)`. -/
theorem continuous_probMeasureToWeakDual : Continuous probMeasureToWeakDual :=
  WeakDual.continuous_of_continuous_eval fun f ↦
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

/-- `probMeasureToWeakDual` is injective on `ProbabilityMeasure ℝ`. -/
theorem injective_probMeasureToWeakDual : Function.Injective probMeasureToWeakDual := by
  intro μ ν h
  have hfin : μ.toFiniteMeasure = ν.toFiniteMeasure :=
    FiniteMeasure.ext_of_forall_integral_eq fun f ↦ DFunLike.congr_fun h f
  exact (ProbabilityMeasure.toFiniteMeasure_isEmbedding ℝ).injective hfin

/-- `probMeasureToWeakDual` preserves $\mathbb{R}_{\ge 0}$-linear combinations of measures. -/
theorem probMeasureToWeakDual_nnreal_comb {μ μ₁ μ₂ : ProbabilityMeasure ℝ} {a b : ℝ≥0}
    (h : (μ : Measure ℝ) = a • (μ₁ : Measure ℝ) + b • (μ₂ : Measure ℝ)) :
    probMeasureToWeakDual μ =
      (a : ℝ) • probMeasureToWeakDual μ₁ + (b : ℝ) • probMeasureToWeakDual μ₂ := by
  refine WeakDual.toStrongDual.injective ?_
  ext f
  simp only [map_add, map_smul, add_apply, smul_apply, WeakDual.toStrongDual_apply,
    probMeasureToWeakDual_apply, smul_eq_mul]
  rw [h]
  have hint₁ : Integrable f (a • (μ₁ : Measure ℝ)) :=
    (BoundedContinuousFunction.integrable (μ₁ : Measure ℝ) f).smul_measure ENNReal.coe_ne_top
  have hint₂ : Integrable f (b • (μ₂ : Measure ℝ)) :=
    (BoundedContinuousFunction.integrable (μ₂ : Measure ℝ) f).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure hint₁ hint₂, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  simp [NNReal.smul_def]

/-- The image of `momentSet` under `probMeasureToWeakDual` is convex over `ℝ`. -/
theorem convex_image_probMeasureToWeakDual_momentSet :
    Convex ℝ (probMeasureToWeakDual '' momentSet) := by
  rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Subtype.ext hab
  rcases convex_coe_momentSet ⟨μ₁, hμ₁, rfl⟩ ⟨μ₂, hμ₂, rfl⟩ zero_le zero_le hab' with
    ⟨ν, hν, hνeq⟩
  exact ⟨ν, hν, probMeasureToWeakDual_nnreal_comb hνeq⟩

/-- Extreme points of `probMeasureToWeakDual '' momentSet` correspond bijectively via
`probMeasureToWeakDual` to elements satisfying `IsExtremalInMomentSet`. -/
theorem mem_extremePoints_image_probMeasureToWeakDual_iff {w : WeakDual ℝ (ℝ →ᵇ ℝ)} :
    w ∈ (probMeasureToWeakDual '' momentSet).extremePoints ℝ ↔
      ∃ μ, IsExtremalInMomentSet μ ∧ probMeasureToWeakDual μ = w := by
  rw [mem_extremePoints]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨μ, hμ, rfl⟩, hext⟩
    refine ⟨μ, ⟨hμ, fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab hcomb ↦ ?_⟩, rfl⟩
    have hdual : probMeasureToWeakDual μ =
        (a : ℝ) • probMeasureToWeakDual μ₁ + (b : ℝ) • probMeasureToWeakDual μ₂ :=
      probMeasureToWeakDual_nnreal_comb hcomb
    have hseg : probMeasureToWeakDual μ ∈
        openSegment ℝ (probMeasureToWeakDual μ₁) (probMeasureToWeakDual μ₂) :=
      ⟨(a : ℝ), (b : ℝ), ha, hb, by exact_mod_cast hab, hdual.symm⟩
    obtain ⟨h1, h2⟩ := hext _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ hseg
    exact ⟨injective_probMeasureToWeakDual h1, injective_probMeasureToWeakDual h2⟩
  · rintro ⟨μ, ⟨hμ, hext⟩, rfl⟩
    refine ⟨⟨μ, hμ, rfl⟩, ?_⟩
    rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ ⟨a, b, ha, hb, hab, hseg⟩
    let a' : ℝ≥0 := ⟨a, ha.le⟩
    let b' : ℝ≥0 := ⟨b, hb.le⟩
    have ha' : 0 < a' := ha
    have hb' : 0 < b' := hb
    have hab' : a' + b' = 1 := Subtype.ext hab
    have hprob : IsProbabilityMeasure (a' • (μ₁ : Measure ℝ) + b' • (μ₂ : Measure ℝ)) := ⟨by
      simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
        ← ENNReal.coe_add, hab', ENNReal.coe_one]⟩
    let ν : ProbabilityMeasure ℝ := ⟨a' • (μ₁ : Measure ℝ) + b' • (μ₂ : Measure ℝ), hprob⟩
    have hνdual : probMeasureToWeakDual ν = probMeasureToWeakDual μ := by
      rw [probMeasureToWeakDual_nnreal_comb (rfl : (ν : Measure ℝ) = _)]
      exact hseg
    have hνeq : ν = μ := injective_probMeasureToWeakDual hνdual
    have hcomb : (μ : Measure ℝ) = a' • (μ₁ : Measure ℝ) + b' • (μ₂ : Measure ℝ) :=
      congrArg Subtype.val hνeq.symm
    obtain ⟨h1, h2⟩ := hext μ₁ hμ₁ μ₂ hμ₂ a' b' ha' hb' hab' hcomb
    exact ⟨congrArg probMeasureToWeakDual h1, congrArg probMeasureToWeakDual h2⟩

end WeakDualEmbedding

/-! ### Finite-support representation and sufficiency for extremality -/

section FiniteSupportHelpers

private lemma integrable_fintype_sum {ι : Type*} [Fintype ι] {f : ℝ → ℝ} {μ : ι → Measure ℝ}
    (hf : ∀ i, Integrable f (μ i)) : Integrable f (∑ i, μ i) := by
  rw [← Measure.sum_fintype]
  exact integrable_sum_measure hf (hasSum_fintype _).summable

private lemma integral_fintype_sum {ι : Type*} [Fintype ι] {f : ℝ → ℝ} {μ : ι → Measure ℝ}
    (hf : ∀ i, Integrable f (μ i)) : ∫ x, f x ∂(∑ i, μ i) = ∑ i, ∫ x, f x ∂(μ i) := by
  have hsum : Integrable f (Measure.sum μ) :=
    integrable_sum_measure hf (hasSum_fintype _).summable
  rw [← Measure.sum_fintype, integral_sum_measure hsum, tsum_fintype]

private lemma eq_dirac_of_measure_compl_singleton_eq_zero (ν : ProbabilityMeasure ℝ) (x₀ : ℝ)
    (h : (ν : Measure ℝ) {x₀}ᶜ = 0) :
    (ν : Measure ℝ) = Measure.dirac x₀ := by
  have huniv : (ν : Measure ℝ) {x₀} = 1 := by
    have hsum := measure_add_measure_compl (μ := (ν : Measure ℝ)) (measurableSet_singleton x₀)
    rw [h, add_zero, measure_univ] at hsum
    exact hsum
  ext s hs
  have hs_split : (ν : Measure ℝ) s = (ν : Measure ℝ) (s ∩ {x₀}) := by
    have hdiff : (ν : Measure ℝ) (s \ {x₀}) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) h
    rw [← measure_inter_add_sdiff s (measurableSet_singleton x₀), hdiff, add_zero]
  rw [hs_split]
  by_cases hx : x₀ ∈ s
  · have hinter : s ∩ {x₀} = {x₀} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx)
    rw [hinter, huniv, Measure.dirac_apply' _ hs, Set.indicator_of_mem hx, Pi.one_apply]
  · have hinter : s ∩ {x₀} = ∅ := Set.inter_singleton_eq_empty.mpr hx
    rw [hinter, measure_empty, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hx]

private lemma eq_sum_dirac_of_measure_compl_range_eq_zero {m : ℕ} {x : Fin m → ℝ}
    (hx : Function.Injective x) (ν : ProbabilityMeasure ℝ)
    (h : (ν : Measure ℝ) (Set.range x)ᶜ = 0) :
    (ν : Measure ℝ) =
      ∑ i : Fin m, ENNReal.ofReal ((ν : Measure ℝ).real {x i}) • Measure.dirac (x i) := by
  have hrange_meas : MeasurableSet (Set.range x) := (Set.finite_range x).measurableSet
  ext s hs
  have hs_split : (ν : Measure ℝ) s = (ν : Measure ℝ) (s ∩ Set.range x) := by
    have hdiff : (ν : Measure ℝ) (s \ Set.range x) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) h
    rw [← measure_inter_add_sdiff s hrange_meas, hdiff, add_zero]
  have hinter_eq : s ∩ Set.range x = ⋃ i : Fin m, (s ∩ {x i}) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
    tauto
  have hdisj : Pairwise fun i j : Fin m ↦ Disjoint (s ∩ {x i}) (s ∩ {x j}) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun y hyi hyj ↦ ?_
    exact hij (hx (hyi.2.symm.trans hyj.2))
  rw [hs_split, hinter_eq, measure_iUnion hdisj fun i ↦ hs.inter (measurableSet_singleton (x i)),
    tsum_fintype]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i ∈ s
  · have hset : s ∩ {x i} = {x i} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxi)
    rw [hset, Set.indicator_of_mem hxi, Pi.one_apply, mul_one, Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · have hset : s ∩ {x i} = ∅ := Set.inter_singleton_eq_empty.mpr hxi
    rw [hset, measure_empty, Set.indicator_of_notMem hxi, mul_zero]

private lemma sum_dirac_real_singleton {m : ℕ} {p x : Fin m → ℝ}
    (hx : Function.Injective x) (hp : ∀ i, 0 ≤ p i) (j : Fin m) :
    (∑ i : Fin m, ENNReal.ofReal (p i) • Measure.dirac (x i)).real {x j} = p j := by
  simp only [Measure.real, sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton (x j))]
  rw [Finset.sum_eq_single j]
  · simp [ENNReal.toReal_ofReal (hp j)]
  · intro i _ hij
    have hne : x j ≠ x i := fun h ↦ hij (hx h.symm)
    simp [hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma sum_dirac_moments {m : ℕ} {w x : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {ν : ProbabilityMeasure ℝ}
    (hν : (ν : Measure ℝ) = ∑ i : Fin m, ENNReal.ofReal (w i) • Measure.dirac (x i)) :
    (∑ i : Fin m, w i = 1) ∧
      (∫ y : ℝ, y ∂(ν : Measure ℝ) = ∑ i : Fin m, w i * x i) ∧
      (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (y ^ 2)) ∂(ν : Measure ℝ) =
        ENNReal.ofReal (∑ i : Fin m, w i * Real.exp (x i ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · have huniv : (ν : Measure ℝ) Set.univ = 1 := measure_univ
    rw [hν] at huniv
    simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] at huniv
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i)] at huniv
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
    rw [h1, ENNReal.ofReal_eq_ofReal_iff
      (Finset.sum_nonneg fun i _ ↦ hw i) zero_le_one] at huniv
    exact huniv
  · rw [hν, integral_fintype_sum fun i ↦
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
  · rw [hν, lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hw i) (Real.exp_pos _).le)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_mul (hw i)]

private lemma compl_range_eq_zero_of_convexComb_sum_dirac {m : ℕ} {p x : Fin m → ℝ}
    {μ μ₁ μ₂ : ProbabilityMeasure ℝ} {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hsum : (μ : Measure ℝ) = ∑ i : Fin m, ENNReal.ofReal (p i) • Measure.dirac (x i))
    (hcomb : (μ : Measure ℝ) = a • (μ₁ : Measure ℝ) + b • (μ₂ : Measure ℝ)) :
    (μ₁ : Measure ℝ) (Set.range x)ᶜ = 0 ∧ (μ₂ : Measure ℝ) (Set.range x)ᶜ = 0 := by
  have hμ_compl : (μ : Measure ℝ) (Set.range x)ᶜ = 0 := by
    rw [hsum]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmem : x i ∈ Set.range x := ⟨i, rfl⟩
    rw [Measure.dirac_apply' _ (Set.finite_range x).measurableSet.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), mul_zero]
  rw [hcomb] at hμ_compl
  simp only [add_apply, Measure.coe_nnreal_smul_apply, add_eq_zero, mul_eq_zero] at hμ_compl
  have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ha.ne'
  have hb0 : (b : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hb.ne'
  exact ⟨hμ_compl.1.resolve_left ha0, hμ_compl.2.resolve_left hb0⟩

/-- `diracZeroProb` is an extremal element of `momentSet`. -/
theorem diracZeroProb_isExtremalInMomentSet : IsExtremalInMomentSet diracZeroProb := by
  refine ⟨diracZeroProb_mem_momentSet, fun μ₁ _ μ₂ _ a b ha hb _ hcomb ↦ ?_⟩
  have h0 : (diracZeroProb : Measure ℝ) ({0} : Set ℝ)ᶜ = 0 := by
    rw [coe_diracZeroProb, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl,
      Set.indicator_of_notMem (by simp)]
  rw [hcomb] at h0
  simp only [add_apply, Measure.coe_nnreal_smul_apply, add_eq_zero, mul_eq_zero] at h0
  have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ha.ne'
  have hb0 : (b : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hb.ne'
  have h1 := eq_dirac_of_measure_compl_singleton_eq_zero μ₁ 0 (h0.1.resolve_left ha0)
  have h2 := eq_dirac_of_measure_compl_singleton_eq_zero μ₂ 0 (h0.2.resolve_left hb0)
  exact ⟨ProbabilityMeasure.toMeasure_injective (h1.trans coe_diracZeroProb.symm),
    ProbabilityMeasure.toMeasure_injective (h2.trans coe_diracZeroProb.symm)⟩

/-- Every two-point centered law in `finiteSupportMomentSet 2` is extremal in `momentSet`. -/
theorem isExtremalInMomentSet_of_mem_finiteSupportMomentSet_two {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ finiteSupportMomentSet 2) : IsExtremalInMomentSet μ := by
  rcases hμ with ⟨hμ_mem, p, x, hx, hp, hsum⟩
  refine ⟨hμ_mem, fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb _ hcomb ↦ ?_⟩
  obtain ⟨hc₁, hc₂⟩ := compl_range_eq_zero_of_convexComb_sum_dirac ha hb hsum hcomb
  obtain ⟨hp_sum, hp_mean, _⟩ := sum_dirac_moments (fun i ↦ (hp i).le) hsum
  have hx01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hunique : ∀ ν ∈ momentSet, (ν : Measure ℝ) (Set.range x)ᶜ = 0 → ν = μ := by
    intro ν hν hcν
    let w : Fin 2 → ℝ := fun i ↦ (ν : Measure ℝ).real {x i}
    have hw_nonneg : ∀ i, 0 ≤ w i := fun _ ↦ measureReal_nonneg
    have hν_sum : (ν : Measure ℝ) = ∑ i : Fin 2, ENNReal.ofReal (w i) • Measure.dirac (x i) :=
      eq_sum_dirac_of_measure_compl_range_eq_zero hx ν hcν
    obtain ⟨hw_sum, hw_mean, _⟩ := sum_dirac_moments hw_nonneg hν_sum
    rw [hν.2] at hw_mean
    rw [hμ_mem.2] at hp_mean
    rw [Fin.sum_univ_two] at hw_sum hw_mean hp_sum hp_mean
    have hdiff0 : (w 0 - p 0) * (x 0 - x 1) = 0 := by
      linear_combination hw_mean.symm - hp_mean.symm - x 1 * (hw_sum - hp_sum)
    have hw0 : w 0 = p 0 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_right hx01)
    have hw1 : w 1 = p 1 := by linarith
    apply ProbabilityMeasure.toMeasure_injective
    rw [hν_sum, hsum, Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1]
  exact ⟨hunique μ₁ hμ₁ hc₁, hunique μ₂ hμ₂ hc₂⟩

private lemma lintegral_exp_sq_eq_two_of_convexComb {μ μ₁ μ₂ : ProbabilityMeasure ℝ}
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hμ₁ : μ₁ ∈ momentSet) (hμ₂ : μ₂ ∈ momentSet)
    (hcomb : (μ : Measure ℝ) = a • (μ₁ : Measure ℝ) + b • (μ₂ : Measure ℝ))
    (heq : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ : Measure ℝ) = 2) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ₁ : Measure ℝ) = 2) ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ₂ : Measure ℝ) = 2) := by
  set I₁ := ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ₁ : Measure ℝ)
  set I₂ := ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ₂ : Measure ℝ)
  have hlin : (a : ℝ≥0∞) * I₁ + (b : ℝ≥0∞) * I₂ = 2 := by
    rw [← heq, hcomb, lintegral_add_measure, ← Measure.coe_nnreal_smul,
      ← Measure.coe_nnreal_smul, lintegral_smul_measure, lintegral_smul_measure,
      smul_eq_mul, smul_eq_mul]
  have h2ab : (a : ℝ≥0∞) * 2 + (b : ℝ≥0∞) * 2 = 2 := by
    rw [← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
  have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ha.ne'
  have hb0 : (b : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hb.ne'
  refine ⟨?_, ?_⟩
  · refine le_antisymm hμ₁.1 (le_of_not_gt fun hlt ↦ ?_)
    have hlt1 : (a : ℝ≥0∞) * I₁ < (a : ℝ≥0∞) * 2 :=
      ENNReal.mul_lt_mul_right ha0 ENNReal.coe_ne_top hlt
    have hle2 : (b : ℝ≥0∞) * I₂ ≤ (b : ℝ≥0∞) * 2 :=
      mul_le_mul_of_nonneg_left hμ₂.1 (by positivity)
    have hbI₂_top : (b : ℝ≥0∞) * I₂ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (lt_of_le_of_lt hμ₂.1 ENNReal.ofNat_lt_top).ne
    have hstrict : (a : ℝ≥0∞) * I₁ + (b : ℝ≥0∞) * I₂ < (a : ℝ≥0∞) * 2 + (b : ℝ≥0∞) * 2 :=
      ENNReal.add_lt_add_of_lt_of_le hbI₂_top hlt1 hle2
    rw [hlin, h2ab] at hstrict
    exact lt_irrefl _ hstrict
  · refine le_antisymm hμ₂.1 (le_of_not_gt fun hlt ↦ ?_)
    have hle1 : (a : ℝ≥0∞) * I₁ ≤ (a : ℝ≥0∞) * 2 :=
      mul_le_mul_of_nonneg_left hμ₁.1 (by positivity)
    have hlt2 : (b : ℝ≥0∞) * I₂ < (b : ℝ≥0∞) * 2 :=
      ENNReal.mul_lt_mul_right hb0 ENNReal.coe_ne_top hlt
    have haI₁_top : (a : ℝ≥0∞) * I₁ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (lt_of_le_of_lt hμ₁.1 ENNReal.ofNat_lt_top).ne
    have hstrict : (a : ℝ≥0∞) * I₁ + (b : ℝ≥0∞) * I₂ < (a : ℝ≥0∞) * 2 + (b : ℝ≥0∞) * 2 :=
      ENNReal.add_lt_add_of_le_of_lt haI₁_top hle1 hlt2
    rw [hlin, h2ab] at hstrict
    exact lt_irrefl _ hstrict

/-- Every three-point centered law in `finiteSupportMomentSet 3` on the boundary
`∫⁻ x, ENNReal.ofReal (Real.exp (x ^ 2)) dμ = 2` is extremal in `momentSet`. -/
theorem isExtremalInMomentSet_of_mem_finiteSupportMomentSet_three_boundary
    {μ : ProbabilityMeasure ℝ} (hμ : μ ∈ finiteSupportMomentSet 3)
    (heq : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ : Measure ℝ) = 2) :
    IsExtremalInMomentSet μ := by
  rcases hμ with ⟨hμ_mem, p, x, hx, hp, hsum⟩
  have hu : IsUnit (gradMomentMatrix x) := isUnit_gradMomentMatrix_iff.mpr hx
  refine ⟨hμ_mem, fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab hcomb ↦ ?_⟩
  obtain ⟨hc₁, hc₂⟩ := compl_range_eq_zero_of_convexComb_sum_dirac ha hb hsum hcomb
  obtain ⟨heq₁, heq₂⟩ := lintegral_exp_sq_eq_two_of_convexComb ha hb hab hμ₁ hμ₂ hcomb heq
  have hunique : ∀ ν ∈ momentSet, (ν : Measure ℝ) (Set.range x)ᶜ = 0 →
      (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (y ^ 2)) ∂(ν : Measure ℝ) = 2) → ν = μ := by
    intro ν hν hcν heqν
    let w : Fin 3 → ℝ := fun i ↦ (ν : Measure ℝ).real {x i}
    have hw_nonneg : ∀ i, 0 ≤ w i := fun _ ↦ measureReal_nonneg
    have hν_sum : (ν : Measure ℝ) = ∑ i : Fin 3, ENNReal.ofReal (w i) • Measure.dirac (x i) :=
      eq_sum_dirac_of_measure_compl_range_eq_zero hx ν hcν
    obtain ⟨hw_sum, hw_mean, hw_exp⟩ := sum_dirac_moments hw_nonneg hν_sum
    obtain ⟨hp_sum, hp_mean, hp_exp⟩ := sum_dirac_moments (fun i ↦ (hp i).le) hsum
    rw [hν.2] at hw_mean
    rw [hμ_mem.2] at hp_mean
    rw [heqν] at hw_exp
    rw [heq] at hp_exp
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ENNReal.ofReal_eq_ofReal_iff zero_le_two
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nonneg i) (Real.exp_pos _).le)] at hw_exp
    rw [h2, ENNReal.ofReal_eq_ofReal_iff zero_le_two
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i).le (Real.exp_pos _).le)] at hp_exp
    have hmul : gradMomentMatrix x *ᵥ w = gradMomentMatrix x *ᵥ p := by
      ext k
      fin_cases k
      · simp only [Matrix.mulVec, dotProduct, gradMomentMatrix_apply, one_mul]
        exact hw_sum.trans hp_sum.symm
      · simp only [Matrix.mulVec, dotProduct, gradMomentMatrix_apply]
        have h1 : ∑ j : Fin 3, x j * w j = ∑ j : Fin 3, w j * x j :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        have h2' : ∑ j : Fin 3, x j * p j = ∑ j : Fin 3, p j * x j :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [h1, h2', hw_mean.symm, hp_mean.symm]
      · simp only [Matrix.mulVec, dotProduct, gradMomentMatrix_apply]
        have h1 : ∑ j : Fin 3, Real.exp (x j ^ 2) * w j =
            ∑ j : Fin 3, w j * Real.exp (x j ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        have h2' : ∑ j : Fin 3, Real.exp (x j ^ 2) * p j =
            ∑ j : Fin 3, p j * Real.exp (x j ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [h1, h2', hw_exp.symm, hp_exp.symm]
    have hw_eq_p : w = p := by
      have h1 : (↑(hu.unit⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) * gradMomentMatrix x = 1 := by
        calc (↑(hu.unit⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) * gradMomentMatrix x
            = (↑(hu.unit⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) * (hu.unit : Matrix (Fin 3) (Fin 3) ℝ) :=
              congrArg _ hu.unit_spec.symm
          _ = 1 := Units.inv_mul hu.unit
      have hinv := congrArg ((↑(hu.unit⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ·) hmul
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec,
        Matrix.one_mulVec] at hinv
    apply ProbabilityMeasure.toMeasure_injective
    rw [hν_sum, hsum, hw_eq_p]
  exact ⟨hunique μ₁ hμ₁ hc₁ heq₁, hunique μ₂ hμ₂ hc₂ heq₂⟩

end FiniteSupportHelpers

/-! ### Necessity for extremality: support bound `≤ 3` and boundary condition -/

section Necessity

private lemma exists_split_or_dirac_on_set (μ : ProbabilityMeasure ℝ) {U : Set ℝ}
    (hU_meas : MeasurableSet U) (hU_pos : 0 < (μ : Measure ℝ) U) :
    (∃ a ∈ U, (μ : Measure ℝ) (U \ {a}) = 0) ∨
      (∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ U ∧
        0 < (μ : Measure ℝ) A ∧ 0 < (μ : Measure ℝ) (U \ A)) := by
  by_cases hsplit : ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ U ∧
      0 < (μ : Measure ℝ) A ∧ 0 < (μ : Measure ℝ) (U \ A)
  · exact Or.inr hsplit
  · push Not at hsplit
    left
    have hdich : ∀ A : Set ℝ, MeasurableSet A → A ⊆ U →
        (μ : Measure ℝ) A = 0 ∨ (μ : Measure ℝ) (U \ A) = 0 := by
      intro A hA hAU
      by_cases hA0 : (μ : Measure ℝ) A = 0
      · exact Or.inl hA0
      · exact Or.inr (nonpos_iff_eq_zero.mp (hsplit A hA hAU (pos_iff_ne_zero.mpr hA0)))
    let F : ℝ → ℝ≥0∞ := fun t ↦ (μ : Measure ℝ) (U ∩ Set.Iic t)
    have hF_dich : ∀ t : ℝ, F t = 0 ∨ F t = (μ : Measure ℝ) U := by
      intro t
      rcases hdich (U ∩ Set.Iic t) (hU_meas.inter measurableSet_Iic) Set.inter_subset_left with
        h0 | hfull
      · exact Or.inl h0
      · right
        have hdecomp :=
          measure_inter_add_sdiff (μ := (μ : Measure ℝ)) U (measurableSet_Iic (a := t))
        have heq_sdiff : U \ Set.Iic t = U \ (U ∩ Set.Iic t) := by
          ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
        rw [heq_sdiff, hfull, add_zero] at hdecomp
        exact hdecomp
    have hF_mono : Monotone F := fun s t hst ↦
      measure_mono (Set.inter_subset_inter_right U (Set.Iic_subset_Iic.mpr hst))
    have hF_top_tendsto : Tendsto (fun n : ℕ ↦ F (n : ℝ)) atTop (𝓝 ((μ : Measure ℝ) U)) := by
      have hunion : (⋃ n : ℕ, (U ∩ Set.Iic (n : ℝ))) = U := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic]
        refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_ge x
        exact ⟨n, hx, hn⟩
      have ht := tendsto_measure_iUnion_atTop (μ := (μ : Measure ℝ))
        fun m n hmn ↦ Set.inter_subset_inter_right U (Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn))
      rwa [hunion] at ht
    have hF_bot_tendsto : Tendsto (fun n : ℕ ↦ F (-(n : ℝ))) atTop (𝓝 0) := by
      have hinter : (⋂ n : ℕ, (U ∩ Set.Iic (-(n : ℝ)))) = ∅ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false,
          iff_false, not_forall, not_and, not_le]
        by_cases hxU : x ∈ U
        · obtain ⟨n, hn⟩ := exists_nat_gt (-x)
          exact ⟨n, fun _ ↦ by linarith⟩
        · exact ⟨0, fun h ↦ absurd h hxU⟩
      have hmono_anti : Antitone fun n : ℕ ↦ U ∩ Set.Iic (-(n : ℝ)) := by
        intro m n hmn
        refine Set.inter_subset_inter_right U (Set.Iic_subset_Iic.mpr ?_)
        have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        linarith
      have ht := tendsto_measure_iInter_atTop
        (fun n ↦ (hU_meas.inter measurableSet_Iic).nullMeasurableSet)
        hmono_anti ⟨0, measure_ne_top (μ : Measure ℝ) _⟩
      rwa [hinter, measure_empty] at ht
    let S : Set ℝ := {t : ℝ | F t = (μ : Measure ℝ) U}
    have hS_ne : S.Nonempty := by
      have hev : ∀ᶠ n : ℕ in atTop, 0 < F (n : ℝ) :=
        hF_top_tendsto.eventually (lt_mem_nhds hU_pos)
      obtain ⟨n, hn⟩ := hev.exists
      refine ⟨(n : ℝ), ?_⟩
      rcases hF_dich (n : ℝ) with h0 | hfull
      · rw [h0] at hn; exact absurd hn (lt_irrefl _)
      · exact hfull
    have hS_bdd : BddBelow S := by
      have hev : ∀ᶠ n : ℕ in atTop, F (-(n : ℝ)) < (μ : Measure ℝ) U :=
        hF_bot_tendsto.eventually (gt_mem_nhds hU_pos)
      obtain ⟨n, hn⟩ := hev.exists
      refine ⟨-(n : ℝ), fun t ht ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hle : (μ : Measure ℝ) U ≤ F (-(n : ℝ)) := ht ▸ hF_mono hlt.le
      exact not_le_of_gt hn hle
    let a : ℝ := sInf S
    have hIic_a : (μ : Measure ℝ) (U \ Set.Iic a) = 0 := by
      have hseq : ∀ n : ℕ, (μ : Measure ℝ) (U \ Set.Iic (a + 1 / (n + 1 : ℝ))) = 0 := by
        intro n
        have hpos1 : (0 : ℝ) < 1 / (n + 1 : ℝ) := div_pos zero_lt_one (by positivity)
        have hgt : a < a + 1 / (n + 1 : ℝ) := by linarith
        obtain ⟨t, htS, hta⟩ := exists_lt_of_csInf_lt hS_ne hgt
        have hFt : F (a + 1 / (n + 1 : ℝ)) = (μ : Measure ℝ) U :=
          le_antisymm (measure_mono Set.inter_subset_left) (htS ▸ hF_mono hta.le)
        have hdecomp := measure_inter_add_sdiff (μ := (μ : Measure ℝ)) U
          (measurableSet_Iic (a := a + 1 / (n + 1 : ℝ)))
        change F (a + 1 / (n + 1 : ℝ)) +
          (μ : Measure ℝ) (U \ Set.Iic (a + 1 / (n + 1 : ℝ))) = (μ : Measure ℝ) U at hdecomp
        rw [hFt] at hdecomp
        exact (ENNReal.add_right_inj (measure_ne_top _ _)).mp (hdecomp.trans (add_zero _).symm)
      have hunion : (U \ Set.Iic a) = ⋃ n : ℕ, (U \ Set.Iic (a + 1 / (n + 1 : ℝ))) := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_Iic, not_le, Set.mem_iUnion]
        refine ⟨fun ⟨hxU, hxa⟩ ↦ ?_, fun ⟨n, hxU, hxn⟩ ↦ ?_⟩
        · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - a))
          refine ⟨n, hxU, ?_⟩
          have hsub : 0 < x - a := sub_pos.mpr hxa
          have hpos : (0 : ℝ) < n + 1 := by positivity
          have h1 : 1 < (n + 1 : ℝ) * (x - a) := by
            have hn' : 1 / (x - a) < (n + 1 : ℝ) := lt_trans hn (by linarith)
            exact (div_lt_iff₀ hsub).mp hn'
          have h2 : 1 / (n + 1 : ℝ) < x - a := (div_lt_iff₀' hpos).mpr h1
          linarith
        · have hpos1 : (0 : ℝ) < 1 / (n + 1 : ℝ) := div_pos zero_lt_one (by positivity)
          exact ⟨hxU, by linarith⟩
      rw [hunion]
      exact measure_iUnion_null hseq
    have hIio_a : (μ : Measure ℝ) (U ∩ Set.Iio a) = 0 := by
      have hseq : ∀ n : ℕ, (μ : Measure ℝ) (U ∩ Set.Iic (a - 1 / (n + 1 : ℝ))) = 0 := by
        intro n
        have hpos1 : (0 : ℝ) < 1 / (n + 1 : ℝ) := div_pos zero_lt_one (by positivity)
        have hlt : a - 1 / (n + 1 : ℝ) < a := by linarith
        have hnotS : a - 1 / (n + 1 : ℝ) ∉ S := fun hmem ↦ not_le_of_gt hlt (csInf_le hS_bdd hmem)
        exact (hF_dich (a - 1 / (n + 1 : ℝ))).resolve_right hnotS
      have hunion : (U ∩ Set.Iio a) = ⋃ n : ℕ, (U ∩ Set.Iic (a - 1 / (n + 1 : ℝ))) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Iic, Set.mem_iUnion]
        refine ⟨fun ⟨hxU, hxa⟩ ↦ ?_, fun ⟨n, hxU, hxn⟩ ↦ ?_⟩
        · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (a - x))
          refine ⟨n, hxU, ?_⟩
          have hsub : 0 < a - x := sub_pos.mpr hxa
          have hpos : (0 : ℝ) < n + 1 := by positivity
          have h1 : 1 < (n + 1 : ℝ) * (a - x) := by
            have hn' : 1 / (a - x) < (n + 1 : ℝ) := lt_trans hn (by linarith)
            exact (div_lt_iff₀ hsub).mp hn'
          have h2 : 1 / (n + 1 : ℝ) < a - x := (div_lt_iff₀' hpos).mpr h1
          linarith
        · have hpos1 : (0 : ℝ) < 1 / (n + 1 : ℝ) := div_pos zero_lt_one (by positivity)
          exact ⟨hxU, by linarith⟩
      rw [hunion]
      exact measure_iUnion_null hseq
    have hdiff_a : (μ : Measure ℝ) (U \ {a}) = 0 := by
      have hsub : U \ {a} ⊆ (U ∩ Set.Iio a) ∪ (U \ Set.Iic a) := by
        intro x ⟨hxU, hxa⟩
        rcases lt_or_gt_of_ne hxa with hlt | hgt
        · exact Or.inl ⟨hxU, hlt⟩
        · exact Or.inr ⟨hxU, not_le.mpr hgt⟩
      exact measure_mono_null hsub (measure_union_null hIio_a hIic_a)
    have haU : a ∈ U := by
      by_contra ha_not
      have hsub : U ⊆ U \ {a} := Set.subset_sdiff_singleton Subset.rfl ha_not
      have hU0 : (μ : Measure ℝ) U = 0 := measure_mono_null hsub hdiff_a
      exact hU_pos.ne' hU0
    exact ⟨a, haU, hdiff_a⟩

private lemma exists_four_disjoint_pos_of_not_finite_le_three (μ : ProbabilityMeasure ℝ)
    (hnot : ∀ S : Finset ℝ, S.card ≤ 3 → (μ : Measure ℝ) (S : Set ℝ)ᶜ ≠ 0) :
    ∃ E : Fin 4 → Set ℝ, (∀ i, MeasurableSet (E i)) ∧
      (Pairwise fun i j ↦ Disjoint (E i) (E j)) ∧ ∀ i, 0 < (μ : Measure ℝ) (E i) := by
  have huniv_pos : 0 < (μ : Measure ℝ) Set.univ := by simp
  obtain ⟨A₁, hA₁m, _, hA₁p, hB₁p⟩ :
      ∃ A₁ : Set ℝ, MeasurableSet A₁ ∧ A₁ ⊆ Set.univ ∧
        0 < (μ : Measure ℝ) A₁ ∧ 0 < (μ : Measure ℝ) (Set.univ \ A₁) := by
    rcases exists_split_or_dirac_on_set μ MeasurableSet.univ huniv_pos with ⟨a, _, ha0⟩ | hsp
    · exfalso
      apply hnot {a} (by simp)
      simpa [Set.compl_eq_univ_sdiff] using ha0
    · exact hsp
  let B₁ : Set ℝ := Set.univ \ A₁
  have hB₁m : MeasurableSet B₁ := MeasurableSet.univ.diff hA₁m
  have hnot_both2 : ¬ ((∃ a₀ ∈ A₁, (μ : Measure ℝ) (A₁ \ {a₀}) = 0) ∧
      (∃ a₁ ∈ B₁, (μ : Measure ℝ) (B₁ \ {a₁}) = 0)) := by
    rintro ⟨⟨a₀, _, ha₀⟩, ⟨a₁, _, ha₁⟩⟩
    apply hnot {a₀, a₁} (by
      have := Finset.card_insert_le a₀ {a₁}
      simp only [Finset.card_singleton] at this
      linarith)
    have hsub : (({a₀, a₁} : Finset ℝ) : Set ℝ)ᶜ ⊆ (A₁ \ {a₀}) ∪ (B₁ \ {a₁}) := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      by_cases hxA : x ∈ A₁
      · exact Or.inl ⟨hxA, hx.1⟩
      · exact Or.inr ⟨⟨Set.mem_univ x, hxA⟩, hx.2⟩
    exact measure_mono_null hsub (measure_union_null ha₀ ha₁)
  obtain ⟨P, Q, R, hPm, hQm, hRm, hPQ, hPR, hQR, hPQR, hPp, hQp, hRp⟩ :
      ∃ P Q R : Set ℝ, MeasurableSet P ∧ MeasurableSet Q ∧ MeasurableSet R ∧
        Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧ P ∪ Q ∪ R = Set.univ ∧
        0 < (μ : Measure ℝ) P ∧ 0 < (μ : Measure ℝ) Q ∧ 0 < (μ : Measure ℝ) R := by
    rcases exists_split_or_dirac_on_set μ hA₁m hA₁p with hA₁_dir | ⟨C, hCm, hCA₁, hCp, hDp⟩
    · have hB₁_not_dir : ¬ (∃ a₁ ∈ B₁, (μ : Measure ℝ) (B₁ \ {a₁}) = 0) :=
        fun h ↦ hnot_both2 ⟨hA₁_dir, h⟩
      rcases exists_split_or_dirac_on_set μ hB₁m hB₁p with hB₁_dir | ⟨C, hCm, hCB₁, hCp, hDp⟩
      · exact absurd hB₁_dir hB₁_not_dir
      · refine ⟨A₁, C, B₁ \ C, hA₁m, hCm, hB₁m.diff hCm, ?_, ?_, disjoint_sdiff_self_right,
          ?_, hA₁p, hCp, hDp⟩
        · exact (disjoint_sdiff_self_right : Disjoint A₁ B₁).mono_right hCB₁
        · exact (disjoint_sdiff_self_right : Disjoint A₁ B₁).mono_right Set.sdiff_subset
        · rw [Set.union_assoc, Set.union_sdiff_cancel hCB₁]
          exact Set.union_sdiff_cancel (Set.subset_univ A₁)
    · refine ⟨C, A₁ \ C, B₁, hCm, hA₁m.diff hCm, hB₁m, disjoint_sdiff_self_right, ?_, ?_,
        ?_, hCp, hDp, hB₁p⟩
      · exact (disjoint_sdiff_self_right : Disjoint A₁ B₁).mono_left hCA₁
      · exact (disjoint_sdiff_self_right : Disjoint A₁ B₁).mono_left Set.sdiff_subset
      · rw [Set.union_sdiff_cancel hCA₁]
        exact Set.union_sdiff_cancel (Set.subset_univ A₁)
  have hnot_all3 : ¬ ((∃ a₀ ∈ P, (μ : Measure ℝ) (P \ {a₀}) = 0) ∧
      (∃ a₁ ∈ Q, (μ : Measure ℝ) (Q \ {a₁}) = 0) ∧
      (∃ a₂ ∈ R, (μ : Measure ℝ) (R \ {a₂}) = 0)) := by
    rintro ⟨⟨a₀, _, ha₀⟩, ⟨a₁, _, ha₁⟩, ⟨a₂, _, ha₂⟩⟩
    apply hnot {a₀, a₁, a₂} (by
      have h1 := Finset.card_insert_le a₀ {a₁, a₂}
      have h2 := Finset.card_insert_le a₁ {a₂}
      simp only [Finset.card_singleton] at h2
      linarith)
    have hsub : (({a₀, a₁, a₂} : Finset ℝ) : Set ℝ)ᶜ ⊆
        (P \ {a₀}) ∪ (Q \ {a₁}) ∪ (R \ {a₂}) := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      have hx_univ : x ∈ P ∪ Q ∪ R := by rw [hPQR]; trivial
      rcases hx_univ with (hxP | hxQ) | hxR
      · exact Or.inl (Or.inl ⟨hxP, hx.1⟩)
      · exact Or.inl (Or.inr ⟨hxQ, hx.2.1⟩)
      · exact Or.inr ⟨hxR, hx.2.2⟩
    exact measure_mono_null hsub (measure_union_null (measure_union_null ha₀ ha₁) ha₂)
  obtain ⟨S₀, S₁, S₂, S₃, hS₀m, hS₁m, hS₂m, hS₃m, h01, h02, h03, h12, h13, h23,
      hS₀p, hS₁p, hS₂p, hS₃p⟩ :
      ∃ S₀ S₁ S₂ S₃ : Set ℝ,
        MeasurableSet S₀ ∧ MeasurableSet S₁ ∧ MeasurableSet S₂ ∧ MeasurableSet S₃ ∧
        Disjoint S₀ S₁ ∧ Disjoint S₀ S₂ ∧ Disjoint S₀ S₃ ∧
        Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
        0 < (μ : Measure ℝ) S₀ ∧ 0 < (μ : Measure ℝ) S₁ ∧
        0 < (μ : Measure ℝ) S₂ ∧ 0 < (μ : Measure ℝ) S₃ := by
    rcases exists_split_or_dirac_on_set μ hPm hPp with hP_dir | ⟨C, hCm, hCP, hCp, hDp⟩
    · rcases exists_split_or_dirac_on_set μ hQm hQp with hQ_dir | ⟨C, hCm, hCQ, hCp, hDp⟩
      · have hR_not_dir : ¬ (∃ a₂ ∈ R, (μ : Measure ℝ) (R \ {a₂}) = 0) :=
          fun h ↦ hnot_all3 ⟨hP_dir, hQ_dir, h⟩
        rcases exists_split_or_dirac_on_set μ hRm hRp with hR_dir | ⟨C, hCm, hCR, hCp, hDp⟩
        · exact absurd hR_dir hR_not_dir
        · exact ⟨P, Q, C, R \ C, hPm, hQm, hCm, hRm.diff hCm,
            hPQ, hPR.mono_right hCR, hPR.mono_right Set.sdiff_subset,
            hQR.mono_right hCR, hQR.mono_right Set.sdiff_subset, disjoint_sdiff_self_right,
            hPp, hQp, hCp, hDp⟩
      · exact ⟨P, C, Q \ C, R, hPm, hCm, hQm.diff hCm, hRm,
          hPQ.mono_right hCQ, hPQ.mono_right Set.sdiff_subset, hPR,
          disjoint_sdiff_self_right, hQR.mono_left hCQ, hQR.mono_left Set.sdiff_subset,
          hPp, hCp, hDp, hRp⟩
    · exact ⟨C, P \ C, Q, R, hCm, hPm.diff hCm, hQm, hRm,
        disjoint_sdiff_self_right, hPQ.mono_left hCP, hPR.mono_left hCP,
        hPQ.mono_left Set.sdiff_subset, hPR.mono_left Set.sdiff_subset, hQR,
        hCp, hDp, hQp, hRp⟩
  let E : Fin 4 → Set ℝ := ![S₀, S₁, S₂, S₃]
  refine ⟨E, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    · exact h01
    · exact h02
    · exact h03
    · exact h01.symm
    · exact h12
    · exact h13
    · exact h02.symm
    · exact h12.symm
    · exact h23
    · exact h03.symm
    · exact h13.symm
    · exact h23.symm
  · intro i; fin_cases i <;> assumption

private lemma half_nnreal_smul_ennreal (z : ℝ≥0∞) :
    (1 / 2 : ℝ≥0) • z = ENNReal.ofReal (1 / 2) * z := by
  have hhalf_coe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  change ((1 / 2 : ℝ≥0) : ℝ≥0∞) * z = _
  rw [hhalf_coe]

private lemma not_isExtremalInMomentSet_of_four_disjoint_pos {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ momentSet) {E : Fin 4 → Set ℝ} (hEm : ∀ i, MeasurableSet (E i))
    (hEdisj : Pairwise fun i j ↦ Disjoint (E i) (E j))
    (hEpos : ∀ i, 0 < (μ : Measure ℝ) (E i)) :
    ¬ IsExtremalInMomentSet μ := by
  let w : Fin 4 → ℝ := fun i ↦ (μ : Measure ℝ).real (E i)
  have hw_pos : ∀ i, 0 < w i := fun i ↦ ENNReal.toReal_pos (hEpos i).ne' (measure_ne_top _ _)
  have hw_ofReal : ∀ i, ENNReal.ofReal (w i) = (μ : Measure ℝ) (E i) := fun i ↦
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  let cond : Fin 4 → Measure ℝ := fun i ↦ (ENNReal.ofReal (w i))⁻¹ • (μ : Measure ℝ).restrict (E i)
  have hcond_prob : ∀ i, IsProbabilityMeasure (cond i) := fun i ↦ ⟨by
    simp only [cond, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ← hw_ofReal i]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hw_pos i)).ne' ENNReal.ofReal_ne_top⟩
  have hcond_int_id : ∀ i, Integrable (fun x : ℝ ↦ x) (cond i) := fun i ↦
    ((integrable_id_of_mem_momentSet hμ).restrict).smul_measure
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hw_pos i)).ne')
  have hcond_int_exp : ∀ i, Integrable (fun x : ℝ ↦ Real.exp (x ^ 2)) (cond i) := fun i ↦
    ((integrable_exp_sq_of_lintegral_exp_sq_le hμ.1 ENNReal.ofNat_lt_top).restrict).smul_measure
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hw_pos i)).ne')
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun c k ↦ match k with
        | 0 => ∑ i : Fin 4, c i
        | 1 => ∑ i : Fin 4, c i * ∫ x : ℝ, x ∂(cond i)
        | 2 => ∑ i : Fin 4, c i * ∫ x : ℝ, Real.exp (x ^ 2) ∂(cond i)
      map_add' := fun c₁ c₂ ↦ by ext k; fin_cases k <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by ext k; fin_cases k <;> simp [mul_assoc, Finset.mul_sum] }
  have hker_nontriv : Nontrivial (LinearMap.ker L) := by
    rw [← @Module.finrank_pos_iff ℝ]
    have hsum := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ (Fin 4 → ℝ) = 4 := Module.finrank_fin_fun ℝ
    have hcod : Module.finrank ℝ (LinearMap.range L) ≤ 3 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
    rw [hdom] at hsum
    omega
  obtain ⟨⟨c, hc_mem⟩, hc_ne⟩ := exists_ne (0 : LinearMap.ker L)
  have hc_ne0 : c ≠ 0 := fun h ↦ hc_ne (Subtype.ext h)
  have hLc : L c = 0 := LinearMap.mem_ker.mp hc_mem
  let M : ℝ := ∑ i : Fin 4, |c i| / w i
  have hM_pos : 0 < M := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne0
    exact lt_of_lt_of_le (div_pos (abs_pos.mpr hi₀) (hw_pos i₀))
      (Finset.single_le_sum (fun i _ ↦ div_nonneg (abs_nonneg _) (hw_pos i).le)
        (Finset.mem_univ i₀))
  let d : Fin 4 → ℝ := fun i ↦ c i / (2 * M)
  have hd_ne0 : d ≠ 0 := by
    intro hd0; apply hc_ne0; ext i
    have hdi := congr_fun hd0 i
    simp only [d, Pi.zero_apply, div_eq_zero_iff] at hdi
    exact hdi.resolve_right (by positivity)
  have hd_bound : ∀ i, |d i| ≤ w i / 2 := fun i ↦ by
    have h1 : |c i| ≤ M * w i := (div_le_iff₀ (hw_pos i)).mp
      (Finset.single_le_sum (fun j _ ↦ div_nonneg (abs_nonneg _) (hw_pos j).le) (Finset.mem_univ i))
    calc |d i| = |c i| / (2 * M) := by rw [abs_div, abs_of_pos (by positivity : 0 < 2 * M)]
      _ ≤ (M * w i) / (2 * M) := div_le_div_of_nonneg_right h1 (by positivity)
      _ = w i / 2 := by field_simp
  have hd_sum0 : ∑ i : Fin 4, d i = 0 := by
    have h0 := congr_fun hLc 0
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    simp only [d, ← Finset.sum_div, h0, zero_div]
  have hd_mean0 : ∑ i : Fin 4, d i * ∫ x : ℝ, x ∂(cond i) = 0 := by
    have h1 := congr_fun hLc 1
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1
    have hrew : (∑ i : Fin 4, d i * ∫ x : ℝ, x ∂(cond i)) =
        (∑ i : Fin 4, c i * ∫ x : ℝ, x ∂(cond i)) / (2 * M) := by
      simp only [d, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hrew, h1, zero_div]
  have hd_exp0 : ∑ i : Fin 4, d i * ∫ x : ℝ, Real.exp (x ^ 2) ∂(cond i) = 0 := by
    have h2 := congr_fun hLc 2
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h2
    have hrew : (∑ i : Fin 4, d i * ∫ x : ℝ, Real.exp (x ^ 2) ∂(cond i)) =
        (∑ i : Fin 4, c i * ∫ x : ℝ, Real.exp (x ^ 2) ∂(cond i)) / (2 * M) := by
      simp only [d, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hrew, h2, zero_div]
  let U : Set ℝ := ⋃ i : Fin 4, E i
  have hUm : MeasurableSet U := MeasurableSet.iUnion hEm
  have hμ_decomp : (μ : Measure ℝ) =
      (μ : Measure ℝ).restrict Uᶜ + ∑ i : Fin 4, ENNReal.ofReal (w i) • cond i := by
    have hterm : ∀ i : Fin 4, ENNReal.ofReal (w i) • cond i = (μ : Measure ℝ).restrict (E i) := by
      intro i; simp only [cond, smul_smul]
      rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (hw_pos i)).ne' ENNReal.ofReal_ne_top,
        one_smul]
    simp_rw [hterm]
    rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hEdisj hEm, add_comm,
      Measure.restrict_add_restrict_compl hUm]
  have hmk_mem : ∀ δ : Fin 4 → ℝ, (∀ i, 0 < w i + δ i) → (∑ i : Fin 4, δ i = 0) →
      (∑ i : Fin 4, δ i * ∫ x : ℝ, x ∂(cond i) = 0) →
      (∑ i : Fin 4, δ i * ∫ x : ℝ, Real.exp (x ^ 2) ∂(cond i) = 0) →
      ∃ ν : ProbabilityMeasure ℝ,
        (ν : Measure ℝ) =
          (μ : Measure ℝ).restrict Uᶜ + ∑ i : Fin 4, ENNReal.ofReal (w i + δ i) • cond i ∧
        ν ∈ momentSet := by
    intro δ hδ_pos hδ_sum hδ_mean hδ_exp
    let m : Measure ℝ :=
      (μ : Measure ℝ).restrict Uᶜ + ∑ i : Fin 4, ENNReal.ofReal (w i + δ i) • cond i
    have hm_prob : IsProbabilityMeasure m := ⟨by
      simp only [m, add_apply, sum_apply, smul_apply, smul_eq_mul,
        measure_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hδ_pos i).le)]
      have hsum_eq : ∑ i : Fin 4, (w i + δ i) = ∑ i : Fin 4, w i := by
        rw [Finset.sum_add_distrib, hδ_sum, add_zero]
      rw [hsum_eq, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hw_pos i).le)]
      have hμ_univ : (μ : Measure ℝ) Set.univ = 1 := measure_univ
      conv_rhs => rw [← hμ_univ, hμ_decomp]
      simp⟩
    let ν : ProbabilityMeasure ℝ := ⟨m, hm_prob⟩
    refine ⟨ν, rfl, ?_⟩
    rw [mem_momentSet_iff_integral_exp_sq_le_two]
    have hint_exp_μ := integrable_exp_sq_of_lintegral_exp_sq_le hμ.1 ENNReal.ofNat_lt_top
    have hint_id_μ := integrable_id_of_mem_momentSet hμ
    have hint_exp_m : Integrable (fun x : ℝ ↦ Real.exp (x ^ 2)) m :=
      hint_exp_μ.restrict.add_measure (integrable_fintype_sum fun i ↦
        (hcond_int_exp i).smul_measure ENNReal.ofReal_ne_top)
    have hint_id_m : Integrable (fun x : ℝ ↦ x) m :=
      hint_id_μ.restrict.add_measure (integrable_fintype_sum fun i ↦
        (hcond_int_id i).smul_measure ENNReal.ofReal_ne_top)
    have hint_split : ∀ (f : ℝ → ℝ) (hfμ : Integrable f (μ : Measure ℝ))
        (hfc : ∀ i, Integrable f (cond i)) (γ : Fin 4 → ℝ) (hγ : ∀ i, 0 ≤ γ i),
        ∫ x : ℝ, f x ∂((μ : Measure ℝ).restrict Uᶜ +
          ∑ i : Fin 4, ENNReal.ofReal (γ i) • cond i) =
          ∫ x : ℝ, f x ∂((μ : Measure ℝ).restrict Uᶜ) +
            ∑ i : Fin 4, γ i * ∫ x : ℝ, f x ∂(cond i) := by
      intro f hfμ hfc γ hγ
      rw [integral_add_measure hfμ.restrict
        (integrable_fintype_sum fun i ↦ (hfc i).smul_measure ENNReal.ofReal_ne_top),
        integral_fintype_sum fun i ↦ (hfc i).smul_measure ENNReal.ofReal_ne_top]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hγ i), smul_eq_mul]
    refine ⟨hint_exp_m, ?_, ?_⟩
    · change ∫ x : ℝ, Real.exp (x ^ 2) ∂m ≤ 2
      have hμ_exp := hint_split (fun x ↦ Real.exp (x ^ 2)) hint_exp_μ hcond_int_exp w
        (fun i ↦ (hw_pos i).le)
      rw [← hμ_decomp] at hμ_exp
      rw [hint_split (fun x ↦ Real.exp (x ^ 2)) hint_exp_μ hcond_int_exp (fun i ↦ w i + δ i)
        (fun i ↦ (hδ_pos i).le)]
      have hsum_add : ∑ i : Fin 4, (w i + δ i) * ∫ x : ℝ, Real.exp (x ^ 2) ∂(cond i) =
          (∑ i : Fin 4, w i * ∫ x : ℝ, Real.exp (x ^ 2) ∂(cond i)) +
            ∑ i : Fin 4, δ i * ∫ x : ℝ, Real.exp (x ^ 2) ∂(cond i) := by
        simp_rw [add_mul]; exact Finset.sum_add_distrib
      rw [hsum_add, hδ_exp, add_zero, ← hμ_exp]
      exact (lintegral_exp_sq_le_two_iff_integral hint_exp_μ).mp hμ.1
    · change ∫ x : ℝ, x ∂m = 0
      have hμ_id := hint_split (fun x ↦ x) hint_id_μ hcond_int_id w (fun i ↦ (hw_pos i).le)
      rw [← hμ_decomp] at hμ_id
      rw [hint_split (fun x ↦ x) hint_id_μ hcond_int_id (fun i ↦ w i + δ i)
        (fun i ↦ (hδ_pos i).le)]
      have hsum_add : ∑ i : Fin 4, (w i + δ i) * ∫ x : ℝ, x ∂(cond i) =
          (∑ i : Fin 4, w i * ∫ x : ℝ, x ∂(cond i)) +
            ∑ i : Fin 4, δ i * ∫ x : ℝ, x ∂(cond i) := by
        simp_rw [add_mul]; exact Finset.sum_add_distrib
      rw [hsum_add, hδ_mean, add_zero, ← hμ_id, hμ.2]
  have hw_plus_pos : ∀ i, 0 < w i + d i := fun i ↦ by
    linarith [(abs_le.mp (hd_bound i)).1, hw_pos i]
  have hw_minus_pos : ∀ i, 0 < w i + (-d i) := fun i ↦ by
    linarith [(abs_le.mp (hd_bound i)).2, hw_pos i]
  obtain ⟨μ₁, hm₁_eq, hμ₁_mem⟩ := hmk_mem d hw_plus_pos hd_sum0 hd_mean0 hd_exp0
  obtain ⟨μ₂, hm₂_eq, hμ₂_mem⟩ := hmk_mem (-d) hw_minus_pos
    (by simp [hd_sum0]) (by simp [hd_mean0]) (by simp [hd_exp0])
  have hne : μ₁ ≠ μ₂ := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hd_ne0
    simp only [Pi.zero_apply] at hi₀
    intro heq_meas
    have heval := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) (E i₀)) heq_meas
    have hcompl0 : (μ : Measure ℝ).restrict Uᶜ (E i₀) = 0 := by
      rw [Measure.restrict_apply (hEm i₀)]
      have hinter : E i₀ ∩ Uᶜ = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp
          (Set.disjoint_left.mpr fun x hxE hxUc ↦ hxUc (Set.mem_iUnion.mpr ⟨i₀, hxE⟩))
      rw [hinter, measure_empty]
    have hcond_eval : ∀ i : Fin 4, cond i (E i₀) = if i = i₀ then 1 else 0 := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        simp only [cond, ↓reduceIte, smul_apply, Measure.restrict_apply (hEm i),
          Set.inter_self, smul_eq_mul, ← hw_ofReal i]
        exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hw_pos i)).ne' ENNReal.ofReal_ne_top
      · simp only [cond, hi, ↓reduceIte, smul_apply, Measure.restrict_apply (hEm i₀),
          smul_eq_mul]
        have hinter : E i₀ ∩ E i = ∅ :=
          Set.disjoint_iff_inter_eq_empty.mp (hEdisj (Ne.symm hi))
        rw [hinter, measure_empty, mul_zero]
    rw [hm₁_eq, hm₂_eq] at heval
    simp only [add_apply, hcompl0, zero_add, sum_apply, smul_apply, smul_eq_mul,
      hcond_eval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.neg_apply] at heval
    rw [ENNReal.ofReal_eq_ofReal_iff (hw_plus_pos i₀).le (hw_minus_pos i₀).le] at heval
    apply hi₀
    linarith
  have hmid : (μ : Measure ℝ) =
      (1 / 2 : ℝ≥0) • (μ₁ : Measure ℝ) + (1 / 2 : ℝ≥0) • (μ₂ : Measure ℝ) := by
    ext s hs
    conv_lhs => rw [hμ_decomp]
    rw [hm₁_eq, hm₂_eq]
    simp only [add_apply, sum_apply, smul_apply, half_nnreal_smul_ennreal, smul_eq_mul,
      Pi.neg_apply]
    have hcompl_part : ENNReal.ofReal (1 / 2) * (μ : Measure ℝ).restrict Uᶜ s +
        ENNReal.ofReal (1 / 2) * (μ : Measure ℝ).restrict Uᶜ s =
        (μ : Measure ℝ).restrict Uᶜ s := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have hsum_part : ENNReal.ofReal (1 / 2) *
          (∑ i : Fin 4, ENNReal.ofReal (w i + d i) * cond i s) +
        ENNReal.ofReal (1 / 2) *
          (∑ i : Fin 4, ENNReal.ofReal (w i + -d i) * cond i s) =
        ∑ i : Fin 4, ENNReal.ofReal (w i) * cond i s := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : 0 ≤ 1 / 2 * (w i + d i) := by linarith [hw_plus_pos i]
      have h2 : 0 ≤ 1 / 2 * (w i + -d i) := by linarith [hw_minus_pos i]
      rw [← mul_assoc, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add h1 h2]
      congr 2; ring
    calc (μ : Measure ℝ).restrict Uᶜ s + ∑ i : Fin 4, ENNReal.ofReal (w i) * cond i s
        = (ENNReal.ofReal (1 / 2) * (μ : Measure ℝ).restrict Uᶜ s +
            ENNReal.ofReal (1 / 2) * (μ : Measure ℝ).restrict Uᶜ s) +
          (ENNReal.ofReal (1 / 2) *
              (∑ i : Fin 4, ENNReal.ofReal (w i + d i) * cond i s) +
            ENNReal.ofReal (1 / 2) *
              (∑ i : Fin 4, ENNReal.ofReal (w i + -d i) * cond i s)) := by
          rw [hcompl_part, hsum_part]
      _ = _ := by ring
  exact not_isExtremalInMomentSet_of_midpoint hμ₁_mem hμ₂_mem hne hmid

private lemma not_isExtremalInMomentSet_of_three_strict_interior {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ finiteSupportMomentSet 3)
    (hlt : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ : Measure ℝ) < 2) :
    ¬ IsExtremalInMomentSet μ := by
  rcases hμ with ⟨hμ_mem, p, x, hx, hp, hsum⟩
  have hint_exp := integrable_exp_sq_of_lintegral_exp_sq_le hμ_mem.1 ENNReal.ofNat_lt_top
  obtain ⟨hp_sum, hp_mean, hp_exp⟩ := sum_dirac_moments (fun i ↦ (hp i).le) hsum
  rw [hμ_mem.2] at hp_mean
  have hI_lt : ∑ i : Fin 3, p i * Real.exp (x i ^ 2) < 2 := by
    rw [hp_exp] at hlt
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mp hlt
  set δ : ℝ := 2 - ∑ i : Fin 3, p i * Real.exp (x i ^ 2)
  have hδ_pos : 0 < δ := by linarith
  have hu : IsUnit (gradMomentMatrix x) := isUnit_gradMomentMatrix_iff.mpr hx
  let rhs : Fin 3 → ℝ := ![0, 0, 1]
  let c : Fin 3 → ℝ := (↑(hu.unit⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ rhs
  have hc_mul : gradMomentMatrix x *ᵥ c = rhs := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, IsUnit.mul_val_inv hu, Matrix.one_mulVec]
  have hc_ne0 : c ≠ 0 := by
    intro hc0; rw [hc0, Matrix.mulVec_zero] at hc_mul
    have h2 := congr_fun hc_mul 2; simp [rhs] at h2
  let M : ℝ := ∑ i : Fin 3, |c i| / p i
  have hM_pos : 0 < M := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne0
    exact lt_of_lt_of_le (div_pos (abs_pos.mpr hi₀) (hp i₀))
      (Finset.single_le_sum (fun i _ ↦ div_nonneg (abs_nonneg _) (hp i).le) (Finset.mem_univ i₀))
  let ε : ℝ := min δ (1 / (2 * M))
  have hε_pos : 0 < ε := lt_min hδ_pos (by positivity)
  have hε_le_δ : ε ≤ δ := min_le_left _ _
  have hε_bound : ∀ i : Fin 3, ε * |c i| ≤ p i / 2 := fun i ↦ by
    have h1 : |c i| ≤ M * p i := (div_le_iff₀ (hp i)).mp
      (Finset.single_le_sum (fun j _ ↦ div_nonneg (abs_nonneg _) (hp j).le) (Finset.mem_univ i))
    calc ε * |c i| ≤ (1 / (2 * M)) * (M * p i) :=
          mul_le_mul (min_le_right _ _) h1 (abs_nonneg _) (by positivity)
      _ = p i / 2 := by field_simp
  let p₁ : Fin 3 → ℝ := fun i ↦ p i + ε * c i
  let p₂ : Fin 3 → ℝ := fun i ↦ p i - ε * c i
  have hp₁_pos : ∀ i, 0 < p₁ i := fun i ↦ by
    have habs : |ε * c i| = ε * |c i| := by rw [abs_mul, abs_of_pos hε_pos]
    linarith [(abs_le.mp (habs ▸ hε_bound i)).1, hp i]
  have hp₂_pos : ∀ i, 0 < p₂ i := fun i ↦ by
    have habs : |ε * c i| = ε * |c i| := by rw [abs_mul, abs_of_pos hε_pos]
    linarith [(abs_le.mp (habs ▸ hε_bound i)).2, hp i]
  have hc_sum0 : ∑ i : Fin 3, c i = 0 := by
    simpa [Matrix.mulVec, dotProduct, rhs] using congr_fun hc_mul 0
  have hc_mean0 : ∑ i : Fin 3, c i * x i = 0 := by
    have hcomm : ∑ j : Fin 3, x j * c j = ∑ j : Fin 3, c j * x j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simpa [Matrix.mulVec, dotProduct, rhs, hcomm] using congr_fun hc_mul 1
  have hc_exp1 : ∑ i : Fin 3, c i * Real.exp (x i ^ 2) = 1 := by
    have hcomm : ∑ j : Fin 3, Real.exp (x j ^ 2) * c j = ∑ j : Fin 3, c j * Real.exp (x j ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simpa [Matrix.mulVec, dotProduct, rhs, hcomm] using congr_fun hc_mul 2
  let m₁ : Measure ℝ := ∑ i : Fin 3, ENNReal.ofReal (p₁ i) • Measure.dirac (x i)
  let m₂ : Measure ℝ := ∑ i : Fin 3, ENNReal.ofReal (p₂ i) • Measure.dirac (x i)
  have hm₁_prob : IsProbabilityMeasure m₁ := ⟨by
    simp only [m₁, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hp₁_pos i).le)]
    have hs : ∑ i : Fin 3, p₁ i = 1 := by
      simp only [p₁, Finset.sum_add_distrib, ← Finset.mul_sum, hc_sum0, mul_zero, add_zero, hp_sum]
    rw [hs]; norm_num⟩
  have hm₂_prob : IsProbabilityMeasure m₂ := ⟨by
    simp only [m₂, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hp₂_pos i).le)]
    have hs : ∑ i : Fin 3, p₂ i = 1 := by
      simp only [p₂, Finset.sum_sub_distrib, ← Finset.mul_sum, hc_sum0, mul_zero, sub_zero, hp_sum]
    rw [hs]; norm_num⟩
  let μ₁ : ProbabilityMeasure ℝ := ⟨m₁, hm₁_prob⟩
  let μ₂ : ProbabilityMeasure ℝ := ⟨m₂, hm₂_prob⟩
  have hμ₁_mem : μ₁ ∈ momentSet := by
    obtain ⟨_, hmean₁, hexp₁⟩ :=
      sum_dirac_moments (fun i ↦ (hp₁_pos i).le) (rfl : (μ₁ : Measure ℝ) = m₁)
    rw [mem_momentSet_iff, hexp₁, hmean₁]
    refine ⟨?_, ?_⟩
    · have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2, ENNReal.ofReal_le_ofReal_iff zero_le_two]
      have hcalc : ∑ i : Fin 3, p₁ i * Real.exp (x i ^ 2) =
          (∑ i : Fin 3, p i * Real.exp (x i ^ 2)) + ε := by
        simp only [p₁, add_mul, Finset.sum_add_distrib]
        have hε : ∑ i : Fin 3, ε * c i * Real.exp (x i ^ 2) =
            ε * ∑ i : Fin 3, c i * Real.exp (x i ^ 2) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hε, hc_exp1, mul_one]
      linarith
    · simp only [p₁, add_mul, Finset.sum_add_distrib]
      have hε : ∑ i : Fin 3, ε * c i * x i = ε * ∑ i : Fin 3, c i * x i := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hε, hc_mean0, mul_zero, add_zero, hp_mean]
  have hμ₂_mem : μ₂ ∈ momentSet := by
    obtain ⟨_, hmean₂, hexp₂⟩ :=
      sum_dirac_moments (fun i ↦ (hp₂_pos i).le) (rfl : (μ₂ : Measure ℝ) = m₂)
    rw [mem_momentSet_iff, hexp₂, hmean₂]
    refine ⟨?_, ?_⟩
    · have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2, ENNReal.ofReal_le_ofReal_iff zero_le_two]
      have hcalc : ∑ i : Fin 3, p₂ i * Real.exp (x i ^ 2) =
          (∑ i : Fin 3, p i * Real.exp (x i ^ 2)) - ε := by
        simp only [p₂, sub_mul, Finset.sum_sub_distrib]
        have hε : ∑ i : Fin 3, ε * c i * Real.exp (x i ^ 2) =
            ε * ∑ i : Fin 3, c i * Real.exp (x i ^ 2) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hε, hc_exp1, mul_one]
      linarith
    · simp only [p₂, sub_mul, Finset.sum_sub_distrib]
      have hε : ∑ i : Fin 3, ε * c i * x i = ε * ∑ i : Fin 3, c i * x i := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hε, hc_mean0, mul_zero, sub_zero, hp_mean]
  have hne : μ₁ ≠ μ₂ := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne0
    intro heq
    have heval := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) {x i₀}) heq
    change m₁ {x i₀} = m₂ {x i₀} at heval
    have h1 := sum_dirac_real_singleton hx (fun i ↦ (hp₁_pos i).le) i₀
    have h2 := sum_dirac_real_singleton hx (fun i ↦ (hp₂_pos i).le) i₀
    have heval' := congrArg ENNReal.toReal heval
    change m₁.real {x i₀} = m₂.real {x i₀} at heval'
    rw [h1, h2] at heval'
    have hεc : ε * c i₀ = 0 := by dsimp only [p₁, p₂] at heval'; linarith
    exact (mul_eq_zero.mp hεc).elim hε_pos.ne' hi₀
  have hmid : (μ : Measure ℝ) =
      (1 / 2 : ℝ≥0) • (μ₁ : Measure ℝ) + (1 / 2 : ℝ≥0) • (μ₂ : Measure ℝ) := by
    ext s hs
    change (μ : Measure ℝ) s = ((1 / 2 : ℝ≥0) • m₁ + (1 / 2 : ℝ≥0) • m₂) s
    rw [hsum]
    simp only [m₁, m₂, add_apply, sum_apply, smul_apply, half_nnreal_smul_ennreal, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : 0 ≤ 1 / 2 * p₁ i := by linarith [hp₁_pos i]
    have h2 : 0 ≤ 1 / 2 * p₂ i := by linarith [hp₂_pos i]
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add h1 h2]
    congr 2; dsimp only [p₁, p₂]; ring
  exact not_isExtremalInMomentSet_of_midpoint hμ₁_mem hμ₂_mem hne hmid

end Necessity

/-! ### Exact characterization of extremal elements -/

section MainCharacterization

/-- Exact characterization of the extremal elements of `momentSet`: a centered probability measure
$\mu \in \mathcal{H}$ is extremal if and only if $\mu \in \mathcal{H}_1 \cup \mathcal{H}_2$ or
$\mu \in \mathcal{H}_3$ with active moment constraint $\int \exp(x^2)\,\mu(dx) = 2$. -/
theorem isExtremalInMomentSet_iff_union {μ : ProbabilityMeasure ℝ} :
    IsExtremalInMomentSet μ ↔
      μ ∈ finiteSupportMomentSet 1 ∪ finiteSupportMomentSet 2 ∪
        {ν ∈ finiteSupportMomentSet 3 |
          ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(ν : Measure ℝ) = 2} := by
  refine ⟨fun hμ ↦ ?_, fun hmem ↦ ?_⟩
  · have hfin3 : ∃ S : Finset ℝ, S.card ≤ 3 ∧ (μ : Measure ℝ) (S : Set ℝ)ᶜ = 0 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨E, hEm, hEdisj, hEpos⟩ := exists_four_disjoint_pos_of_not_finite_le_three μ hnot
      exact not_isExtremalInMomentSet_of_four_disjoint_pos hμ.1 hEm hEdisj hEpos hμ
    obtain ⟨S, hScard, hScompl⟩ := hfin3
    let S₀ : Finset ℝ := S.filter (fun y ↦ 0 < (μ : Measure ℝ).real {y})
    have hS₀_card : S₀.card ≤ 3 := (Finset.card_filter_le _ _).trans hScard
    have hS₀_compl : (μ : Measure ℝ) (S₀ : Set ℝ)ᶜ = 0 := by
      have hsub : ((S₀ : Set ℝ))ᶜ ⊆ (S : Set ℝ)ᶜ ∪ ⋃ y ∈ S \ S₀, ({y} : Set ℝ) := by
        intro y hy
        by_cases hyS : y ∈ S
        · right
          refine Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨?_, Set.mem_singleton y⟩⟩
          exact Finset.mem_sdiff.mpr ⟨hyS, by simpa [S₀] using hy⟩
        · exact Or.inl hyS
      refine measure_mono_null hsub (measure_union_null hScompl ?_)
      refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun y hy ↦ ?_
      have hnot_pos : ¬ 0 < (μ : Measure ℝ).real {y} := by
        have hy' := (Finset.mem_sdiff.mp hy).2
        simpa [S₀, (Finset.mem_sdiff.mp hy).1] using hy'
      have hreal0 : (μ : Measure ℝ).real {y} = 0 :=
        le_antisymm (not_lt.mp hnot_pos) measureReal_nonneg
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal0
    let m : ℕ := S₀.card
    let e : Fin m ≃ S₀ := S₀.equivFin.symm
    let x : Fin m → ℝ := fun i ↦ (e i : ℝ)
    let p : Fin m → ℝ := fun i ↦ (μ : Measure ℝ).real {x i}
    have hx_inj : Function.Injective x := Subtype.val_injective.comp e.injective
    have hp_pos : ∀ i, 0 < p i := fun i ↦ (Finset.mem_filter.mp (e i).2).2
    have hrange : Set.range x = (S₀ : Set ℝ) := by
      ext y
      simp only [Set.mem_range, Finset.mem_coe, x]
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
    have hsum_repr : (μ : Measure ℝ) = ∑ i : Fin m, ENNReal.ofReal (p i) • Measure.dirac (x i) :=
      eq_sum_dirac_of_measure_compl_range_eq_zero hx_inj μ (hrange ▸ hS₀_compl)
    have hμ_finm : μ ∈ finiteSupportMomentSet m := ⟨hμ.1, p, x, hx_inj, hp_pos, hsum_repr⟩
    have hm_ne0 : m ≠ 0 := by
      intro hm0
      rw [hm0, finiteSupportMomentSet_zero_eq] at hμ_finm
      exact hμ_finm
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with hm1 | hm2 | hm3
    · rw [hm1] at hμ_finm; exact Or.inl (Or.inl hμ_finm)
    · rw [hm2] at hμ_finm; exact Or.inl (Or.inr hμ_finm)
    · rw [hm3] at hμ_finm
      right
      refine ⟨hμ_finm, le_antisymm hμ.1.1 (le_of_not_gt fun hlt ↦ ?_)⟩
      exact not_isExtremalInMomentSet_of_three_strict_interior hμ_finm hlt hμ
  · rcases hmem with (h1 | h2) | ⟨h3, heq⟩
    · rw [finiteSupportMomentSet_one_eq, Set.mem_singleton_iff] at h1
      exact h1 ▸ diracZeroProb_isExtremalInMomentSet
    · exact isExtremalInMomentSet_of_mem_finiteSupportMomentSet_two h2
    · exact isExtremalInMomentSet_of_mem_finiteSupportMomentSet_three_boundary h3 heq

/-- Every extremal element of `momentSet` is finitely supported on at most three points, i.e.,
belongs to `finiteSupportMomentSet 1 ∪ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3`. -/
theorem isExtremalInMomentSet_subset_union_three {μ : ProbabilityMeasure ℝ}
    (h : IsExtremalInMomentSet μ) :
    μ ∈ finiteSupportMomentSet 1 ∪ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3 := by
  rcases isExtremalInMomentSet_iff_union.mp h with (h1 | h2) | ⟨h3, _⟩
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h2)
  · exact Or.inr h3

end MainCharacterization

/-! ### Counterexample to literal Lemma 2.6 on strict-interior three-point laws -/

section Counterexample

/-- Support nodes `(-1, 0, 1)` for the symmetric three-point counterexample. -/
def threePointNodes : Fin 3 → ℝ
  | 0 => -1
  | 1 => 0
  | 2 => 1

/-- Symmetric weights `(a, b, a)` on `(-1, 0, 1)`. -/
def threePointWeights (a b : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => b
  | 2 => a

private lemma threePointNodes_injective : Function.Injective threePointNodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [threePointNodes] at hij ⊢ <;> norm_num at hij

private lemma threePointSymm_mem_momentSet {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : a + b + a = 1) (hexp : 2 * a * Real.exp 1 + b ≤ 2) :
    ∃ (μ : ProbabilityMeasure ℝ),
      (μ : Measure ℝ) =
        ∑ i : Fin 3, ENNReal.ofReal (threePointWeights a b i) •
          Measure.dirac (threePointNodes i) ∧
      μ ∈ momentSet := by
  have hw_nn : ∀ i : Fin 3, 0 ≤ threePointWeights a b i := fun i ↦ by
    fin_cases i <;> simp [threePointWeights, ha, hb]
  let m : Measure ℝ :=
    ∑ i : Fin 3, ENNReal.ofReal (threePointWeights a b i) • Measure.dirac (threePointNodes i)
  have hm_prob : IsProbabilityMeasure m := ⟨by
    simp only [m, Fin.sum_univ_three, threePointWeights, add_apply, smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) ha, hsum]
    norm_num⟩
  let μ : ProbabilityMeasure ℝ := ⟨m, hm_prob⟩
  obtain ⟨_, hmean, hexp_m⟩ := sum_dirac_moments hw_nn (rfl : (μ : Measure ℝ) = m)
  refine ⟨μ, rfl, ?_⟩
  rw [mem_momentSet_iff, hexp_m, hmean]
  refine ⟨?_, ?_⟩
  · have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ENNReal.ofReal_le_ofReal_iff zero_le_two]
    simp only [Fin.sum_univ_three, threePointWeights, threePointNodes, neg_sq, one_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero]
    linarith
  · simp only [Fin.sum_univ_three, threePointWeights, threePointNodes]
    ring

/-- The symmetric three-point probability law
$\mu_0 = \frac{1}{4}\delta_{-1} + \frac{1}{2}\delta_0 + \frac{1}{4}\delta_1$. -/
def threePointStrictInterior : ProbabilityMeasure ℝ :=
  ⟨∑ i : Fin 3, ENNReal.ofReal (threePointWeights (1 / 4) (1 / 2) i) •
      Measure.dirac (threePointNodes i),
    ⟨by
      simp only [Fin.sum_univ_three, threePointWeights, add_apply, smul_apply, smul_eq_mul,
        measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩⟩

/-- `threePointStrictInterior` belongs to `finiteSupportMomentSet 3` with
$\int \exp(x^2)\,\mu_0(dx) = (e + 1)/2 < 2$. -/
theorem threePointStrictInterior_mem_finiteSupportMomentSet_three :
    threePointStrictInterior ∈ finiteSupportMomentSet 3 := by
  have hsum : (threePointStrictInterior : Measure ℝ) =
      ∑ i : Fin 3, ENNReal.ofReal (threePointWeights (1 / 4) (1 / 2) i) •
        Measure.dirac (threePointNodes i) := rfl
  have hw_nn : ∀ i : Fin 3, 0 ≤ threePointWeights (1 / 4) (1 / 2) i := fun i ↦ by
    fin_cases i <;> norm_num [threePointWeights]
  obtain ⟨_, hmean, hexp⟩ := sum_dirac_moments hw_nn hsum
  refine ⟨⟨?_, ?_⟩, threePointWeights (1 / 4) (1 / 2), threePointNodes,
    threePointNodes_injective, ?_, hsum⟩
  · rw [hexp]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ENNReal.ofReal_le_ofReal_iff zero_le_two]
    simp only [Fin.sum_univ_three, threePointWeights, threePointNodes, neg_sq, one_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero]
    linarith [Real.exp_one_lt_d9]
  · rw [hmean]
    simp only [Fin.sum_univ_three, threePointWeights, threePointNodes]
    norm_num
  · intro i; fin_cases i <;> norm_num [threePointWeights]

/-- `threePointStrictInterior` is NOT an extremal element of `momentSet`, disproving the literal
equality $\mathrm{ex}(\mathcal{H}) = \mathcal{H}_1 \cup \mathcal{H}_2 \cup \mathcal{H}_3$ of
Lemma 2.6 in `Paper.tex`. -/
theorem not_isExtremalInMomentSet_threePointStrictInterior :
    ¬ IsExtremalInMomentSet threePointStrictInterior := by
  have hspec₁ := (threePointSymm_mem_momentSet (a := 26 / 100) (b := 48 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.exp_one_lt_d9])).choose_spec
  have hspec₂ := (threePointSymm_mem_momentSet (a := 24 / 100) (b := 52 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.exp_one_lt_d9])).choose_spec
  set μ₁ := (threePointSymm_mem_momentSet (a := 26 / 100) (b := 48 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.exp_one_lt_d9])).choose
  set μ₂ := (threePointSymm_mem_momentSet (a := 24 / 100) (b := 52 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.exp_one_lt_d9])).choose
  have hne : μ₁ ≠ μ₂ := by
    intro h
    have heval := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ).real {-1}) h
    rw [hspec₁.1, hspec₂.1] at heval
    have h1 := sum_dirac_real_singleton (p := threePointWeights (26 / 100) (48 / 100))
      threePointNodes_injective (fun i : Fin 3 ↦ by fin_cases i <;> norm_num [threePointWeights]) 0
    have h2 := sum_dirac_real_singleton (p := threePointWeights (24 / 100) (52 / 100))
      threePointNodes_injective (fun i : Fin 3 ↦ by fin_cases i <;> norm_num [threePointWeights]) 0
    simp only [threePointNodes] at heval h1 h2
    rw [h1, h2] at heval
    norm_num [threePointWeights] at heval
  have hmid : (threePointStrictInterior : Measure ℝ) =
      (1 / 2 : ℝ≥0) • (μ₁ : Measure ℝ) + (1 / 2 : ℝ≥0) • (μ₂ : Measure ℝ) := by
    have hsum₀ : (threePointStrictInterior : Measure ℝ) =
        ∑ i : Fin 3, ENNReal.ofReal (threePointWeights (1 / 4) (1 / 2) i) •
          Measure.dirac (threePointNodes i) := rfl
    ext s hs
    rw [hsum₀, hspec₁.1, hspec₂.1]
    simp only [add_apply, sum_apply, smul_apply, half_nnreal_smul_ennreal, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by fin_cases i <;> norm_num [threePointWeights])
        (by fin_cases i <;> norm_num [threePointWeights])]
    congr 2
    fin_cases i <;> norm_num [threePointWeights]
  exact not_isExtremalInMomentSet_of_midpoint hspec₁.2 hspec₂.2 hne hmid

/-- Exact quadratic-exponential moment of `threePointStrictInterior`:
$\int \exp(x^2)\,\mu_0(dx) = (e + 1)/2 < 2$. -/
theorem integral_exp_sq_threePointStrictInterior :
    ∫ x : ℝ, Real.exp (x ^ 2) ∂(threePointStrictInterior : Measure ℝ) = (Real.exp 1 + 1) / 2 ∧
      ∫ x : ℝ, Real.exp (x ^ 2) ∂(threePointStrictInterior : Measure ℝ) < 2 := by
  have hsum : (threePointStrictInterior : Measure ℝ) =
      ∑ i : Fin 3, ENNReal.ofReal (threePointWeights (1 / 4) (1 / 2) i) •
        Measure.dirac (threePointNodes i) := rfl
  have hval : ∫ x : ℝ, Real.exp (x ^ 2) ∂(threePointStrictInterior : Measure ℝ) =
      (Real.exp 1 + 1) / 2 := by
    rw [hsum, integral_fintype_sum fun i ↦
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top]
    simp only [Fin.sum_univ_three, integral_smul_measure, integral_dirac, threePointWeights,
      threePointNodes, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul, neg_sq, one_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero]
    ring
  exact ⟨hval, by rw [hval]; linarith [Real.exp_one_lt_d9]⟩

/-- Explicit set-inequality disproof of the literal equality
$\mathrm{ex}(\mathcal{H}) = \mathcal{H}_1 \cup \mathcal{H}_2 \cup \mathcal{H}_3$ stated in
Lemma 2.6 (`\label{the:ExtremalElements}`, `Paper.tex:701-708`). -/
theorem extremalMomentSet_ne_union_three :
    {μ : ProbabilityMeasure ℝ | IsExtremalInMomentSet μ} ≠
      finiteSupportMomentSet 1 ∪ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3 := by
  intro heq
  have hmem : threePointStrictInterior ∈
      finiteSupportMomentSet 1 ∪ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3 :=
    Or.inr threePointStrictInterior_mem_finiteSupportMomentSet_three
  rw [← heq] at hmem
  exact not_isExtremalInMomentSet_threePointStrictInterior hmem

end Counterexample

end Papers.arxiv_2507_05928
