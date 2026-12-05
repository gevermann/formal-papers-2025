module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Rybarczyk, Małgorzata Sulkowska,
   "Modularity of preferential attachment graphs", arXiv:2501.06771,
   https://arxiv.org/abs/2501.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.PreferentialAttachment
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2501_06771.MeasureDefs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Papers.arxiv_2501_06771.AnalyticEstimates

/-!
# Preferential Attachment Filtration and Rescaled Volume Martingale

This module formalizes the natural arrival-time filtration `paFiltration` on preferential
attachment trajectories `PATrajectory M`, exact one-step conditional expectation and Bernoulli
conditional variance formulas under `paTreeMeasure M`, and the rescaled subset-volume martingale
`\hat{Z}_t` (`volMartingale`), proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06771».paFiltration`, `Papers.«arxiv-2501.06771».paTreePMF_pos`,
  `Papers.«arxiv-2501.06771».ae_paTreeMeasure_iff`,
  `Papers.«arxiv-2501.06771».condExp_paFiltration_succ`: natural prefix filtration, strict atom
  positivity, equivalence of `paTreeMeasure`-almost-everywhere and pointwise properties, and exact
  one-step Markov conditional expectation.
* `Papers.«arxiv-2501.06771».sum_paStepWeight_indicator_prefixSet`,
  `Papers.«arxiv-2501.06771».sum_paStepWeight_indicator_prefixSet_succ`: exact attachment-weight
  sums over prefix subsets in `paTree`.
* `Papers.«arxiv-2501.06771».paPrefixProj_succ_eq_extend`: decomposition of the `(t + 1)`-prefix
  projection into `paTrajectoryExtend` of the `t`-prefix projection.
* `Papers.«arxiv-2501.06771».treeVolProcess`, `Papers.«arxiv-2501.06771».volMartingale`,
  `Papers.«arxiv-2501.06771».martingale_volMartingale`,
  `Papers.«arxiv-2501.06771».abs_volMartingale_sub_le`,
  `Papers.«arxiv-2501.06771».condVar_volMartingale_sub_le`: rescaled subset volume martingale
  `\hat{Z}_t`, increment bound, and conditional variance bound.

## Source correspondence

* `modularity_PA.tex`, Section 5 (`\label{sec:concentrations}`):
  `\label{lemma:Z^t_martingale}` (rescaled subset-volume martingale).
-/

public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal Graph

namespace Papers.arxiv_2501_06771

/-! ### Preferential attachment filtration, atom positivity, and one-step conditional expectation -/

/-- Natural filtration on `PATrajectory M` generated at time `t` by the prefix trajectory
`paPrefix t : PATrajectory M → PATrajectory (min t M)`. -/
def paFiltration (M : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (PATrajectory M)) where
  seq t := MeasurableSpace.comap (paPrefix (M := M) t) inferInstance
  mono' s t hst := by
    rintro _ ⟨A, _, rfl⟩
    exact ⟨paPrefixProj (min s M) (min_le_min_right M hst) ⁻¹' A, MeasurableSet.of_discrete,
      by ext ω; simp [paPrefix_def]⟩
  le' _ _ _ := MeasurableSet.of_discrete

/-- Definitional evaluation of `paFiltration M` at time `t`. -/
theorem paFiltration_apply (M t : ℕ) :
    paFiltration M t = MeasurableSpace.comap (paPrefix (M := M) t) inferInstance := by
  rw [paFiltration]

/-- For `t ≤ M`, `paFiltration M t` coincides with the pullback σ-algebra along
`paPrefixProj t ht`. -/
theorem paFiltration_eq_comap_prefixProj {M t : ℕ} (ht : t ≤ M) :
    paFiltration M t = MeasurableSpace.comap (paPrefixProj t ht) inferInstance := by
  ext S; rw [paFiltration_apply]; simp only [MeasurableSpace.measurableSet_comap]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, _, rfl⟩
    exact ⟨paPrefixProj (min t M) (Nat.min_le_left t M) ⁻¹' A, MeasurableSet.of_discrete,
      by ext ω; simp [paPrefix_def]⟩
  · rintro ⟨B, _, rfl⟩
    exact ⟨paPrefixProj t (le_min le_rfl ht) ⁻¹' B, MeasurableSet.of_discrete,
      by ext ω; simp [paPrefix_def]⟩

/-- For `M ≤ t`, `paFiltration M t` is the full discrete σ-algebra on `PATrajectory M`. -/
theorem paFiltration_eq_top_of_ge {M t : ℕ} (ht : M ≤ t) :
    paFiltration M t = (inferInstance : MeasurableSpace (PATrajectory M)) := by
  refine le_antisymm ((paFiltration M).le t) fun S _ ↦ ?_
  rw [paFiltration_apply, MeasurableSpace.measurableSet_comap]
  exact ⟨paPrefixProj M (le_min ht le_rfl) ⁻¹' S, MeasurableSet.of_discrete,
    by ext ω; simp [paPrefix_def]⟩

/-- Any real-valued observable factoring through `paPrefix t` is strongly measurable with respect
to `paFiltration M t`. -/
theorem stronglyMeasurable_paFiltration_comp_paPrefix (M t : ℕ)
    (g : PATrajectory (min t M) → ℝ) :
    StronglyMeasurable[paFiltration M t] (fun ω ↦ g (paPrefix t ω)) :=
  (measurable_of_finite g).stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)

/-- For `t ≤ M`, any real-valued observable factoring through `paPrefixProj t ht` is strongly
measurable with respect to `paFiltration M t`. -/
theorem stronglyMeasurable_paFiltration_comp_prefixProj {M t : ℕ} (ht : t ≤ M)
    (g : PATrajectory t → ℝ) :
    StronglyMeasurable[paFiltration M t] (fun ω ↦ g (paPrefixProj t ht ω)) := by
  rw [paFiltration_eq_comap_prefixProj ht]
  exact (measurable_of_finite g).stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)

/-- Any real-valued observable factoring through the clamped prefix projection at
`min (max t 1) M` is strongly measurable with respect to `paFiltration M t`. -/
theorem stronglyMeasurable_paFiltration_clamp (M t : ℕ)
    (g : PATrajectory (min (max t 1) M) → ℝ) :
    StronglyMeasurable[paFiltration M t]
      (fun ω ↦ g (paPrefixProj (min (max t 1) M) (Nat.min_le_right _ _) ω)) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · have hsub : Subsingleton (PATrajectory (min (max 0 1) M)) :=
      ⟨fun ω₁ ω₂ ↦ funext fun s ↦ Fin.ext (by
        have := s.2; have := (ω₁ s).2; have := (ω₂ s).2; omega)⟩
    have hconst : (fun ω : PATrajectory M ↦
        g (paPrefixProj (min (max 0 1) M) (Nat.min_le_right _ _) ω)) =
        fun _ ↦ g default := funext fun ω ↦ congrArg g (Subsingleton.elim _ _)
    rw [hconst]; exact stronglyMeasurable_const
  · have hle : min (max t 1) M ≤ min t M := by omega
    have hfn : (fun ω : PATrajectory M ↦
        g (paPrefixProj (min (max t 1) M) (Nat.min_le_right _ _) ω)) =
        fun ω ↦ g (paPrefixProj (min (max t 1) M) hle (paPrefix t ω)) := by
      ext ω; simp [paPrefix_def]
    rw [hfn]
    exact stronglyMeasurable_paFiltration_comp_paPrefix M t
      (fun x ↦ g (paPrefixProj (min (max t 1) M) hle x))

/-- Every attachment step weight `paStepWeight t ω a` is at least `1`. -/
theorem one_le_paStepWeight (t : ℕ) (ω : PATrajectory t) (a : Fin (t + 1)) :
    1 ≤ paStepWeight t ω a := by
  rw [paStepWeight_def]
  split_ifs with ha; exacts [one_le_degree_paTree ω ⟨by omega, by omega⟩, le_rfl]

/-- Every conditional attachment step probability `paStepPMF t ω a` is strictly positive. -/
theorem paStepPMF_pos (t : ℕ) (ω : PATrajectory t) (a : Fin (t + 1)) :
    0 < paStepPMF t ω a := by
  rw [paStepPMF_apply]
  have h1 : (1 : ℝ≥0∞) ≤ (paStepWeight t ω a : ℝ≥0∞) := by
    exact_mod_cast one_le_paStepWeight t ω a
  exact ENNReal.div_pos (zero_lt_one.trans_le h1).ne' (by finiteness)

/-- Every trajectory `ω : PATrajectory M` has strictly positive probability mass under
`paTreePMF M`. -/
theorem paTreePMF_pos (M : ℕ) (ω : PATrajectory M) : 0 < paTreePMF M ω := by
  induction M with
  | zero => rw [paTreePMF_zero_apply]; exact zero_lt_one
  | succ t ih =>
    rw [← paTrajectoryExtend_prefixProj_last ω, paTreePMF_succ_extend]
    exact ENNReal.mul_pos (ih _).ne' (paStepPMF_pos t _ _).ne'

/-- Every trajectory `ω : PATrajectory M` has nonzero probability mass under `paTreePMF M`. -/
theorem paTreePMF_ne_zero (M : ℕ) (ω : PATrajectory M) : paTreePMF M ω ≠ 0 :=
  (paTreePMF_pos M ω).ne'

/-- Every singleton `{ω}` has strictly positive real measure under `paTreeMeasure M`. -/
theorem paTreeMeasure_real_singleton_pos (M : ℕ) (ω : PATrajectory M) :
    0 < (paTreeMeasure M).real {ω} := by
  rw [Measure.real_def, paTreeMeasure_singleton]
  exact ENNReal.toReal_pos (paTreePMF_ne_zero M ω) (PMF.apply_ne_top _ _)

/-- Because every trajectory atom in `PATrajectory M` has positive mass under `paTreeMeasure M`,
almost-everywhere properties coincide with pointwise properties. -/
@[simp]
theorem ae_paTreeMeasure_iff {M : ℕ} {P : PATrajectory M → Prop} :
    (∀ᵐ ω ∂(paTreeMeasure M), P ω) ↔ ∀ ω, P ω := by
  rw [ae_iff]
  refine ⟨fun h0 ω ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hP
    have hmem : ω ∈ {ω' : PATrajectory M | ¬P ω'} := hP
    have hle := measure_mono (μ := paTreeMeasure M) (Set.singleton_subset_iff.mpr hmem)
    rw [h0, nonpos_iff_eq_zero, paTreeMeasure_singleton] at hle
    exact paTreePMF_ne_zero M ω hle
  · have hemp : {ω : PATrajectory M | ¬P ω} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω (hω : ¬P ω) ↦ hω (hall ω)
    rw [hemp, measure_empty]

/-- Almost-everywhere equality under `paTreeMeasure M` coincides with function equality. -/
@[simp]
theorem eventuallyEq_paTreeMeasure_iff {M : ℕ} {α : Type*} {f g : PATrajectory M → α} :
    (f =ᵐ[paTreeMeasure M] g) ↔ f = g := by
  change (∀ᵐ ω ∂(paTreeMeasure M), f ω = g ω) ↔ f = g
  rw [ae_paTreeMeasure_iff, funext_iff]

/-- Almost-everywhere inequality under `paTreeMeasure M` coincides with pointwise inequality. -/
@[simp]
theorem eventuallyLE_paTreeMeasure_iff {M : ℕ} {α : Type*} [LE α] {f g : PATrajectory M → α} :
    (f ≤ᵐ[paTreeMeasure M] g) ↔ ∀ ω, f ω ≤ g ω :=
  ae_paTreeMeasure_iff

/-- Every real-valued function on the finite discrete space `PATrajectory M` belongs to
`L^2(paTreeMeasure M)`. -/
theorem memLp_two_paTreeMeasure {M : ℕ} (f : PATrajectory M → ℝ) :
    MemLp f 2 (paTreeMeasure M) :=
  MemLp.of_bound (measurable_of_finite f).stronglyMeasurable.aestronglyMeasurable
    (∑ ω : PATrajectory M, ‖f ω‖) (ae_of_all _ fun ω ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ω))

private theorem indicator_one_mem_Icc {α : Type*} (A : Set α) (x : α) :
    0 ≤ A.indicator (1 : α → ℝ) x ∧ A.indicator (1 : α → ℝ) x ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

private theorem setIntegral_paTreeMeasure_eq_sum (k : ℕ) (T : Set (PATrajectory k))
    (f : PATrajectory k → ℝ) :
    ∫ ω in T, f ω ∂(paTreeMeasure k) =
      ∑ ω : PATrajectory k, T.indicator (fun ω' ↦ (paTreePMF k ω').toReal * f ω') ω := by
  rw [← integral_indicator MeasurableSet.of_discrete, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ T <;> simp [hω, Measure.real_def, paTreeMeasure_singleton]

/-- Exact one-step Markov conditional expectation on `PATrajectory M` given `paFiltration M t`
for any observable `g : PATrajectory (t + 1) → ℝ` (`t + 1 ≤ M`). -/
theorem condExp_paFiltration_succ {M t : ℕ} (ht1 : t + 1 ≤ M) (g : PATrajectory (t + 1) → ℝ) :
    (paTreeMeasure M)[fun ω ↦ g (paPrefixProj (t + 1) ht1 ω) | paFiltration M t] =
      fun ω ↦ ∑ a : Fin (t + 1),
        ((paStepWeight t (paPrefixProj t (Nat.le_of_succ_le ht1) ω) a : ℝ) / (2 * (t : ℝ) + 1)) *
          g (paTrajectoryExtend (paPrefixProj t (Nat.le_of_succ_le ht1) ω) a) := by
  have ht : t ≤ M := Nat.le_of_succ_le ht1
  let h₀ : PATrajectory t → ℝ := fun ω₀ ↦
    ∑ a : Fin (t + 1), ((paStepWeight t ω₀ a : ℝ) / (2 * (t : ℝ) + 1)) *
      g (paTrajectoryExtend ω₀ a)
  let X : PATrajectory M → ℝ := fun ω ↦ g (paPrefixProj (t + 1) ht1 ω)
  let Y : PATrajectory M → ℝ := fun ω ↦ h₀ (paPrefixProj t ht ω)
  suffices hY : Y =ᵐ[paTreeMeasure M] (paTreeMeasure M)[X | paFiltration M t] from
    (eventuallyEq_paTreeMeasure_iff.mp hY).symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((paFiltration M).le t) Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun S hS _ ↦ ?_)
    (stronglyMeasurable_paFiltration_comp_prefixProj ht h₀).aestronglyMeasurable
  rw [paFiltration_eq_comap_prefixProj ht, MeasurableSpace.measurableSet_comap] at hS
  rcases hS with ⟨T, _, rfl⟩
  have hmap_t : ∫ ω in paPrefixProj t ht ⁻¹' T, Y ω ∂(paTreeMeasure M) =
      ∫ ω₀ in T, h₀ ω₀ ∂(paTreeMeasure t) := by
    rw [← paTreeMeasure_map_prefixProj t ht, setIntegral_map MeasurableSet.of_discrete
      (measurable_of_finite h₀).stronglyMeasurable.aestronglyMeasurable
      (measurable_of_finite _).aemeasurable]
  let T₁ : Set (PATrajectory (t + 1)) := paPrefixProj t (Nat.le_succ t) ⁻¹' T
  have hpre : paPrefixProj t ht ⁻¹' T = paPrefixProj (t + 1) ht1 ⁻¹' T₁ := by ext ω; simp [T₁]
  have hmap_t1 : ∫ ω in paPrefixProj t ht ⁻¹' T, X ω ∂(paTreeMeasure M) =
      ∫ ω₁ in T₁, g ω₁ ∂(paTreeMeasure (t + 1)) := by
    rw [hpre, ← paTreeMeasure_map_prefixProj (t + 1) ht1, setIntegral_map MeasurableSet.of_discrete
      (measurable_of_finite g).stronglyMeasurable.aestronglyMeasurable
      (measurable_of_finite _).aemeasurable]
  rw [hmap_t, hmap_t1, setIntegral_paTreeMeasure_eq_sum, setIntegral_paTreeMeasure_eq_sum,
    ← Equiv.sum_comp (paTrajectorySuccEquiv t).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
  by_cases hω₀ : ω₀ ∈ T
  · have hmem : ∀ a : Fin (t + 1), paTrajectoryExtend ω₀ a ∈ T₁ := fun a ↦ by simp [T₁, hω₀]
    simp only [hω₀, Set.indicator_of_mem, paTrajectorySuccEquiv_symm_apply, hmem, h₀,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hstep_toReal : (paStepPMF t ω₀ a).toReal =
        (paStepWeight t ω₀ a : ℝ) / (2 * (t : ℝ) + 1) := by
      rw [paStepPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
        show (2 * (t : ℝ≥0∞) + 1) = ((2 * t + 1 : ℕ) : ℝ≥0∞) by push_cast; ring,
        ENNReal.toReal_natCast]
      push_cast; ring
    rw [paTreePMF_succ_extend, ENNReal.toReal_mul, hstep_toReal, mul_assoc]
  · have hnotMem : ∀ a : Fin (t + 1), paTrajectoryExtend ω₀ a ∉ T₁ := fun a ↦ by simp [T₁, hω₀]
    simp [hω₀, hnotMem]

/-- Pointwise evaluation of `condExp_paFiltration_succ` at a trajectory `ω : PATrajectory M`. -/
theorem condExp_paFiltration_succ_apply {M t : ℕ} (ht1 : t + 1 ≤ M)
    (g : PATrajectory (t + 1) → ℝ) (ω : PATrajectory M) :
    (paTreeMeasure M)[fun ω' ↦ g (paPrefixProj (t + 1) ht1 ω') | paFiltration M t] ω =
      ∑ a : Fin (t + 1),
        ((paStepWeight t (paPrefixProj t (Nat.le_of_succ_le ht1) ω) a : ℝ) / (2 * (t : ℝ) + 1)) *
          g (paTrajectoryExtend (paPrefixProj t (Nat.le_of_succ_le ht1) ω) a) :=
  congrFun (condExp_paFiltration_succ ht1 g) ω

private theorem sum_paStepWeight_div_eq_one (t : ℕ) (ω₀ : PATrajectory t) :
    ∑ a : Fin (t + 1), (paStepWeight t ω₀ a : ℝ) / (2 * (t : ℝ) + 1) = 1 := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sum_paStepWeight]
  push_cast; exact mul_inv_cancel₀ (by positivity)

/-- One-step conditional mean and conditional variance of a centered `{0, 1}`-valued step
observable `c * (ind - p)` with respect to `paFiltration M t`. -/
theorem condVar_paFiltration_centered_bernoulli {M t : ℕ} (ht1 : t + 1 ≤ M) (c : ℝ)
    {ind : PATrajectory (t + 1) → ℝ} (h_idem : ∀ ω₁, ind ω₁ ^ 2 = ind ω₁) :
    let ht : t ≤ M := Nat.le_of_succ_le ht1
    let p : PATrajectory t → ℝ := fun ω₀ ↦
      ∑ a : Fin (t + 1), ((paStepWeight t ω₀ a : ℝ) / (2 * (t : ℝ) + 1)) *
        ind (paTrajectoryExtend ω₀ a)
    let Δ : PATrajectory M → ℝ := fun ω ↦
      c * (ind (paPrefixProj (t + 1) ht1 ω) - p (paPrefixProj t ht ω))
    (paTreeMeasure M)[Δ | paFiltration M t] = 0 ∧
      (paTreeMeasure M)[fun ω ↦ (Δ ω) ^ 2 | paFiltration M t] =
        (fun ω ↦ c ^ 2 * (p (paPrefixProj t ht ω) * (1 - p (paPrefixProj t ht ω)))) ∧
      condVar (paFiltration M t) Δ (paTreeMeasure M) =
        fun ω ↦ c ^ 2 * (p (paPrefixProj t ht ω) * (1 - p (paPrefixProj t ht ω))) := by
  intro ht p Δ
  let g₁ : PATrajectory (t + 1) → ℝ := fun ω₁ ↦
    c * (ind ω₁ - p (paPrefixProj t (Nat.le_succ t) ω₁))
  have hΔ_eq : Δ = fun ω ↦ g₁ (paPrefixProj (t + 1) ht1 ω) := by ext ω; simp [Δ, g₁]
  have hmean : (paTreeMeasure M)[Δ | paFiltration M t] = 0 := by
    rw [hΔ_eq, condExp_paFiltration_succ ht1 g₁]
    ext ω; set ω₀ := paPrefixProj t ht ω
    have hterm : ∀ a : Fin (t + 1),
        ((paStepWeight t ω₀ a : ℝ) / (2 * (t : ℝ) + 1)) * g₁ (paTrajectoryExtend ω₀ a) =
          c * (((paStepWeight t ω₀ a : ℝ) / (2 * (t : ℝ) + 1)) * ind (paTrajectoryExtend ω₀ a)) -
            ((paStepWeight t ω₀ a : ℝ) / (2 * (t : ℝ) + 1)) * (c * p ω₀) := fun a ↦ by
      dsimp only [g₁]; rw [paPrefixProj_paTrajectoryExtend]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_paStepWeight_div_eq_one, one_mul]
    change c * p ω₀ - c * p ω₀ = 0; ring
  have hsq : (paTreeMeasure M)[fun ω ↦ (Δ ω) ^ 2 | paFiltration M t] =
      fun ω ↦ c ^ 2 * (p (paPrefixProj t ht ω) * (1 - p (paPrefixProj t ht ω))) := by
    have hΔ2_eq : (fun ω ↦ (Δ ω) ^ 2) = fun ω ↦ (g₁ (paPrefixProj (t + 1) ht1 ω)) ^ 2 := by
      ext ω; rw [hΔ_eq]
    rw [hΔ2_eq, condExp_paFiltration_succ ht1 (fun ω₁ ↦ (g₁ ω₁) ^ 2)]
    ext ω; set ω₀ := paPrefixProj t ht ω
    have hexpand : ∀ a : Fin (t + 1),
        ((paStepWeight t ω₀ a : ℝ) / (2 * (t : ℝ) + 1)) * (g₁ (paTrajectoryExtend ω₀ a)) ^ 2 =
          c ^ 2 * (1 - 2 * p ω₀) *
            (((paStepWeight t ω₀ a : ℝ) / (2 * (t : ℝ) + 1)) * ind (paTrajectoryExtend ω₀ a)) +
          c ^ 2 * p ω₀ ^ 2 * ((paStepWeight t ω₀ a : ℝ) / (2 * (t : ℝ) + 1)) := fun a ↦ by
      have hid := h_idem (paTrajectoryExtend ω₀ a)
      dsimp only [g₁]; rw [paPrefixProj_paTrajectoryExtend]
      linear_combination ((paStepWeight t ω₀ a : ℝ) / (2 * (t : ℝ) + 1)) * c ^ 2 * hid
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_paStepWeight_div_eq_one]
    change c ^ 2 * (1 - 2 * p ω₀) * p ω₀ + c ^ 2 * p ω₀ ^ 2 * 1 = c ^ 2 * (p ω₀ * (1 - p ω₀))
    ring
  have hvar : condVar (paFiltration M t) Δ (paTreeMeasure M) =
      fun ω ↦ c ^ 2 * (p (paPrefixProj t ht ω) * (1 - p (paPrefixProj t ht ω))) := by
    have hae := condVar_ae_eq_condExp_sq_sub_sq_condExp ((paFiltration M).le t)
      (memLp_two_paTreeMeasure Δ)
    rw [eventuallyEq_paTreeMeasure_iff] at hae; rw [hae]; ext ω
    change (paTreeMeasure M)[fun ω' ↦ (Δ ω') ^ 2 | paFiltration M t] ω -
      ((paTreeMeasure M)[Δ | paFiltration M t] ω) ^ 2 = _
    rw [hsq, hmean]; simp
  exact ⟨hmean, hsq, hvar⟩

/-- Sum of `paStepWeight t ω₀` over choices landing in `prefixSet U t` equals the subset volume
`(paTree t ω₀).volume (prefixSet U t)`. -/
theorem sum_paStepWeight_indicator_prefixSet (t : ℕ) (ω₀ : PATrajectory t) (U : Set ℕ) :
    (∑ a : Fin (t + 1),
        (prefixSet U t).indicator (fun _ ↦ (paStepWeight t ω₀ a : ℝ)) (a.1 + 1)) =
      ((paTree t ω₀).volume (prefixSet U t) : ℝ) := by
  classical
  have hlast : t + 1 ∉ prefixSet U t := by simp [mem_prefixSet_iff]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Set.indicator_of_notMem hlast, add_zero]
  have hfin : (prefixSet U t ∩ V(paTree t ω₀)).Finite := Set.toFinite _
  rw [(paTree t ω₀).volume_eq_sum_toFinset hfin, Nat.cast_sum]
  have hcast : ∑ i : Fin t,
      (prefixSet U t).indicator (fun _ ↦ (paStepWeight t ω₀ i.castSucc : ℝ))
        ((i.castSucc).1 + 1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ i.1 + 1 ∈ prefixSet U t),
        ((paTree t ω₀).degree (i.1 + 1) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [paStepWeight_of_lt ω₀ i.2, Fin.val_castSucc]
    by_cases hi : i.1 + 1 ∈ prefixSet U t <;> simp [hi]
  rw [hcast]
  refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
    (fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      rw [hfin.mem_toFinset, vertexSet_paTree, Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨hi.2, by omega, by have := i.2; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun v hv ↦ by
      rw [hfin.mem_toFinset, vertexSet_paTree, Set.mem_inter_iff, Set.mem_Icc] at hv
      refine ⟨⟨v - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
      have hv1 : v - 1 + 1 = v := by omega
      simpa only [hv1] using hv.1)
    (fun _ _ ↦ rfl)

/-- Sum of `paStepWeight t ω₀` over choices landing in `prefixSet S (t + 1)` equals
`(paTree t ω₀).volume (prefixSet S t) + indDelta S (t + 1)`. -/
theorem sum_paStepWeight_indicator_prefixSet_succ (t : ℕ) (ω₀ : PATrajectory t)
    (S : Set ℕ) :
    (∑ a : Fin (t + 1),
        (prefixSet S (t + 1)).indicator (fun _ ↦ (paStepWeight t ω₀ a : ℝ)) (a.1 + 1)) =
      ((paTree t ω₀).volume (prefixSet S t) : ℝ) + indDelta S (t + 1) := by
  rw [Fin.sum_univ_castSucc, ← sum_paStepWeight_indicator_prefixSet t ω₀ S, Fin.sum_univ_castSucc]
  have hlast_not : t + 1 ∉ prefixSet S t := by simp [mem_prefixSet_iff]
  simp only [Fin.val_last, Set.indicator_of_notMem hlast_not, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 < t := i.2
    have hiff : (i.castSucc).1 + 1 ∈ prefixSet S (t + 1) ↔
        (i.castSucc).1 + 1 ∈ prefixSet S t := by
      change i.1 + 1 ∈ prefixSet S (t + 1) ↔ i.1 + 1 ∈ prefixSet S t
      simp only [mem_prefixSet_iff]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2, by omega⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2, by omega⟩⟩
    by_cases h : (i.castSucc).1 + 1 ∈ prefixSet S t
    · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
  · rw [paStepWeight_last, Nat.cast_one]
    by_cases hS : t + 1 ∈ S
    · simp [mem_prefixSet_iff.mpr ⟨hS, by omega, le_rfl⟩, hS]
    · simp [show t + 1 ∉ prefixSet S (t + 1) from fun h ↦ hS (mem_prefixSet_iff.mp h).1, hS]

private theorem paTree_prefixProj_congr {M k₁ k₂ : ℕ} (h : k₁ = k₂) (h₁ : k₁ ≤ M) (h₂ : k₂ ≤ M)
    (ω : PATrajectory M) (f : ∀ _k, Graph ℕ ℕ → ℝ) :
    f k₁ (paTree k₁ (paPrefixProj k₁ h₁ ω)) = f k₂ (paTree k₂ (paPrefixProj k₂ h₂ ω)) := by
  subst h; rfl

/-- Decomposition of the `(t + 1)`-prefix projection into `paTrajectoryExtend` of the `t`-prefix
projection by step `t`. -/
theorem paPrefixProj_succ_eq_extend {M t : ℕ} (htM : t + 1 ≤ M) (ω : PATrajectory M) :
    paPrefixProj (t + 1) htM ω =
      paTrajectoryExtend (paPrefixProj t (Nat.le_of_succ_le htM) ω)
        (paPrefixProj (t + 1) htM ω ⟨t, Nat.lt_succ_self t⟩) := by
  rw [← paPrefixProj_trans (Nat.le_succ t) htM ω, paTrajectoryExtend_prefixProj_last]

/-! ### Rescaled subset volume martingale (`\label{lemma:Z^t_martingale}`) -/

/-- Subset volume process `Z_t = vol_{T_{t'}}(S_{t'})` on `PATrajectory M`, clamped to
`t' = min (max t 1) M` so `Z_0 = Z_1` and `Z_t = Z_M` for `t ≥ M` (and `0` when `M = 0`). -/
noncomputable def treeVolProcess (M : ℕ) (S : Set ℕ) (t : ℕ) (ω : PATrajectory M) : ℝ :=
  ((paTree (min (max t 1) M)
      (paPrefixProj (min (max t 1) M) (Nat.min_le_right _ _) ω)).volume
    (prefixSet S (min (max t 1) M)) : ℝ)

/-- Definitional unfolding of `treeVolProcess`. -/
theorem treeVolProcess_def (M : ℕ) (S : Set ℕ) (t : ℕ) (ω : PATrajectory M) :
    treeVolProcess M S t ω =
      ((paTree (min (max t 1) M)
          (paPrefixProj (min (max t 1) M) (Nat.min_le_right _ _) ω)).volume
        (prefixSet S (min (max t 1) M)) : ℝ) := by rw [treeVolProcess]

/-- At horizon `M = 0`, `treeVolProcess 0 S t ω = 0`. -/
@[simp, grind =]
theorem treeVolProcess_zero_left (S : Set ℕ) (t : ℕ) (ω : PATrajectory 0) :
    treeVolProcess 0 S t ω = 0 := by simp [treeVolProcess_def]

/-- Evaluation of `treeVolProcess M S t ω` for `1 ≤ t` and `t ≤ M`. -/
@[simp]
theorem treeVolProcess_of_le {M t : ℕ} (ht1 : 1 ≤ t) (htM : t ≤ M) (S : Set ℕ)
    (ω : PATrajectory M) :
    treeVolProcess M S t ω = ((paTree t (paPrefixProj t htM ω)).volume (prefixSet S t) : ℝ) := by
  rw [treeVolProcess_def]
  exact paTree_prefixProj_congr (by omega) _ htM ω (fun k G ↦ (G.volume (prefixSet S k) : ℝ))

/-- Evaluation of `treeVolProcess M S t ω` for `t ∈ Set.Icc 1 M`. -/
theorem treeVolProcess_eq {M t : ℕ} (ht : t ∈ Set.Icc 1 M) (S : Set ℕ) (ω : PATrajectory M) :
    treeVolProcess M S t ω = ((paTree t (paPrefixProj t ht.2 ω)).volume (prefixSet S t) : ℝ) :=
  treeVolProcess_of_le ht.1 ht.2 S ω

/-- Identification of `treeVolProcess M S t ω` (`t ∈ Set.Icc 1 M`) with the volume in the
induced subgraph `(paTree M ω).induce (Set.Icc 1 t)`. -/
theorem treeVolProcess_eq_induce {M t : ℕ} (ht : t ∈ Set.Icc 1 M) (S : Set ℕ)
    (ω : PATrajectory M) :
    treeVolProcess M S t ω =
      (((paTree M ω).induce (Set.Icc 1 t)).volume (prefixSet S t) : ℝ) := by
  rw [treeVolProcess_eq ht, induce_paTree_Icc t ht.2 ω]

/-- At terminal time `t = M` (`1 ≤ M`), `treeVolProcess M S M ω` evaluates the volume on
`paTree M ω`. -/
theorem treeVolProcess_self {M : ℕ} (hM : 1 ≤ M) (S : Set ℕ) (ω : PATrajectory M) :
    treeVolProcess M S M ω = ((paTree M ω).volume (prefixSet S M) : ℝ) := by
  rw [treeVolProcess_of_le hM le_rfl, paPrefixProj_refl]

/-- Nonnegativity of `treeVolProcess`. -/
theorem treeVolProcess_nonneg (M : ℕ) (S : Set ℕ) (t : ℕ) (ω : PATrajectory M) :
    0 ≤ treeVolProcess M S t ω := by rw [treeVolProcess_def]; positivity

/-- Upper bound `Z_t ≤ 2 t` for `t ∈ Set.Icc 1 M`. -/
theorem treeVolProcess_le_two_mul {M t : ℕ} (ht : t ∈ Set.Icc 1 M) (S : Set ℕ)
    (ω : PATrajectory M) : treeVolProcess M S t ω ≤ 2 * (t : ℝ) := by
  rw [treeVolProcess_eq ht]
  exact_mod_cast ((paTree t (paPrefixProj t ht.2 ω)).volume_le_graphVolume
    (prefixSet S t)).trans_eq (graphVolume_paTree t _)

/-- One-step monotonicity and `+ 2` Lipschitz bound `Z_t ≤ Z_{t+1} ≤ Z_t + 2` for `1 ≤ t` and
`t + 1 ≤ M`. -/
theorem treeVolProcess_mono_succ_le {M t : ℕ} (ht1 : 1 ≤ t) (htM : t + 1 ≤ M) (S : Set ℕ)
    (ω : PATrajectory M) :
    treeVolProcess M S t ω ≤ treeVolProcess M S (t + 1) ω ∧
      treeVolProcess M S (t + 1) ω ≤ treeVolProcess M S t ω + 2 := by
  rw [treeVolProcess_of_le ht1 (Nat.le_of_succ_le htM), treeVolProcess_of_le (by omega) htM,
    paPrefixProj_succ_eq_extend htM ω, prefixSet_def, prefixSet_def, volume_paTree_extend]
  push_cast
  split_ifs <;> constructor <;> linarith

/-- Rescaled subset volume martingale `\hat{Z}_t = c_{t'} Z_{t'} - ∑_{j=1}^{t'} δ_j^S c_{j-1}`,
clamped to `t' = min (max t 1) M`. -/
noncomputable def volMartingale (M : ℕ) (S : Set ℕ) (t : ℕ) (ω : PATrajectory M) : ℝ :=
  let t' := min (max t 1) M
  coeffC t' * treeVolProcess M S t' ω - ∑ j ∈ Finset.Icc 1 t', indDelta S j * coeffC (j - 1)

/-- Definitional unfolding of `volMartingale`. -/
theorem volMartingale_def (M : ℕ) (S : Set ℕ) (t : ℕ) (ω : PATrajectory M) :
    volMartingale M S t ω =
      coeffC (min (max t 1) M) * treeVolProcess M S (min (max t 1) M) ω -
        ∑ j ∈ Finset.Icc 1 (min (max t 1) M), indDelta S j * coeffC (j - 1) := by
  rw [volMartingale]

/-- At horizon `M = 0`, `volMartingale 0 S t ω = 0`. -/
@[simp, grind =]
theorem volMartingale_zero_left (S : Set ℕ) (t : ℕ) (ω : PATrajectory 0) :
    volMartingale 0 S t ω = 0 := by simp [volMartingale_def]

/-- Clamping at `t = 0`: `volMartingale M S 0 = volMartingale M S 1`. -/
theorem volMartingale_zero_right (M : ℕ) (S : Set ℕ) :
    volMartingale M S 0 = volMartingale M S 1 := by ext ω; simp [volMartingale_def]

/-- Stopping at horizon `M`: for `M ≤ t`, `volMartingale M S t = volMartingale M S M`. -/
theorem volMartingale_of_ge {M t : ℕ} (ht : M ≤ t) (S : Set ℕ) :
    volMartingale M S t = volMartingale M S M := by
  ext ω; rcases eq_or_ne M 0 with rfl | hM0; · simp
  rw [volMartingale_def, volMartingale_def, show min (max t 1) M = M by omega,
    show min (max M 1) M = M by omega]

/-- Explicit formula for `volMartingale M S t ω` when `t ∈ Set.Icc 1 M`. -/
theorem volMartingale_eq {M t : ℕ} (ht : t ∈ Set.Icc 1 M) (S : Set ℕ) (ω : PATrajectory M) :
    volMartingale M S t ω =
      coeffC t * ((paTree t (paPrefixProj t ht.2 ω)).volume (prefixSet S t) : ℝ) -
        ∑ j ∈ Finset.Icc 1 t, indDelta S j * coeffC (j - 1) := by
  rw [volMartingale_def, show min (max t 1) M = t by have := ht.1; have := ht.2; omega,
    treeVolProcess_eq ht]

/-- Representation of `volMartingale M S t ω` (`t ∈ Set.Icc 1 M`) directly in terms of
`treeVolProcess` and `muMeasure M (prefixSet S t)`. -/
theorem volMartingale_eq_sub_muMeasure {M t : ℕ} (ht : t ∈ Set.Icc 1 M) (S : Set ℕ)
    (ω : PATrajectory M) :
    volMartingale M S t ω =
      coeffC t * treeVolProcess M S t ω -
        (2 / Real.sqrt Real.pi) * muMeasure M (prefixSet S t) := by
  rw [volMartingale_eq ht, treeVolProcess_eq ht, muMeasure_prefixSet_eq ht.2]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

private noncomputable abbrev volStepInd (S : Set ℕ) (t : ℕ) (ω₁ : PATrajectory (t + 1)) : ℝ :=
  (prefixSet S (t + 1)).indicator 1 ((ω₁ ⟨t, Nat.lt_succ_self t⟩).1 + 1)

private theorem volStepInd_sq (S : Set ℕ) (t : ℕ) (ω₁ : PATrajectory (t + 1)) :
    (volStepInd S t ω₁) ^ 2 = volStepInd S t ω₁ := by
  dsimp only [volStepInd]
  by_cases h : (ω₁ ⟨t, Nat.lt_succ_self t⟩).1 + 1 ∈ prefixSet S (t + 1) <;> simp [h]

private noncomputable abbrev volStepProb (S : Set ℕ) (t : ℕ) (ω₀ : PATrajectory t) : ℝ :=
  ∑ a : Fin (t + 1), ((paStepWeight t ω₀ a : ℝ) / (2 * (t : ℝ) + 1)) *
    volStepInd S t (paTrajectoryExtend ω₀ a)

private theorem volStepProb_eq (S : Set ℕ) (t : ℕ) (ω₀ : PATrajectory t) :
    volStepProb S t ω₀ =
      (((paTree t ω₀).volume (prefixSet S t) : ℝ) + indDelta S (t + 1)) /
        (2 * (t : ℝ) + 1) := by
  have hterm : ∀ a : Fin (t + 1),
      ((paStepWeight t ω₀ a : ℝ) / (2 * (t : ℝ) + 1)) *
        volStepInd S t (paTrajectoryExtend ω₀ a) =
        (prefixSet S (t + 1)).indicator (fun _ ↦ (paStepWeight t ω₀ a : ℝ)) (a.1 + 1) /
          (2 * (t : ℝ) + 1) := fun a ↦ by
    dsimp only [volStepInd]; rw [paTrajectoryExtend_last]
    by_cases ha : a.1 + 1 ∈ prefixSet S (t + 1) <;> simp [ha]
  simp_rw [volStepProb, hterm, ← Finset.sum_div, sum_paStepWeight_indicator_prefixSet_succ]

private theorem volStepProb_mem_Icc (S : Set ℕ) (t : ℕ) (ω₀ : PATrajectory t) :
    0 ≤ volStepProb S t ω₀ ∧ volStepProb S t ω₀ ≤ 1 := by
  rw [volStepProb_eq]
  have hvol_le : ((paTree t ω₀).volume (prefixSet S t) : ℝ) ≤ 2 * (t : ℝ) := by
    exact_mod_cast ((paTree t ω₀).volume_le_graphVolume (prefixSet S t)).trans_eq
      (graphVolume_paTree t _)
  have hδ0 := indDelta_nonneg S (t + 1); have hδ1 := indDelta_le_one S (t + 1)
  exact ⟨div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩

private theorem volMartingale_sub_eq_bernoulli {M t : ℕ} (ht1 : 1 ≤ t) (htM : t + 1 ≤ M)
    (S : Set ℕ) (ω : PATrajectory M) :
    volMartingale M S (t + 1) ω - volMartingale M S t ω =
      coeffC (t + 1) * (volStepInd S t (paPrefixProj (t + 1) htM ω) -
        volStepProb S t (paPrefixProj t (Nat.le_of_succ_le htM) ω)) := by
  have ht : t ≤ M := Nat.le_of_succ_le htM
  set ω₁ := paPrefixProj (t + 1) htM ω
  set ω₀ := paPrefixProj t ht ω
  rw [volMartingale_eq ⟨by omega, htM⟩, volMartingale_eq ⟨ht1, ht⟩,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1)]
  have hvol : ((paTree (t + 1) ω₁).volume (prefixSet S (t + 1)) : ℝ) =
      ((paTree t ω₀).volume (prefixSet S t) : ℝ) + indDelta S (t + 1) + volStepInd S t ω₁ := by
    dsimp only [ω₁, ω₀, volStepInd]
    conv_lhs => rw [paPrefixProj_succ_eq_extend htM ω, prefixSet_def, volume_paTree_extend]
    simp only [← prefixSet_def, paPrefixProj_apply]; push_cast
    have hle : (ω ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) htM⟩).1 ≤ t :=
      Nat.lt_succ_iff.mp (ω ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) htM⟩).2
    by_cases hS : t + 1 ∈ S <;>
      by_cases haS : (ω ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) htM⟩).1 + 1 ∈ S
    · have ha : (ω ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) htM⟩).1 + 1 ∈ prefixSet S (t + 1) :=
        mem_prefixSet_iff.mpr ⟨haS, by omega, by omega⟩
      simp [hS, haS, hle, ha]
    · have ha : (ω ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) htM⟩).1 + 1 ∉ prefixSet S (t + 1) :=
        fun h ↦ haS (mem_prefixSet_iff.mp h).1
      simp [hS, haS, ha]
    · have ha : (ω ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) htM⟩).1 + 1 ∈ prefixSet S (t + 1) :=
        mem_prefixSet_iff.mpr ⟨haS, by omega, by omega⟩
      simp [hS, haS, hle, ha]
    · have ha : (ω ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) htM⟩).1 + 1 ∉ prefixSet S (t + 1) :=
        fun h ↦ haS (mem_prefixSet_iff.mp h).1
      simp [hS, haS, ha]
  change coeffC (t + 1) * ((paTree (t + 1) ω₁).volume (prefixSet S (t + 1)) : ℝ) -
      (∑ j ∈ Finset.Icc 1 t, indDelta S j * coeffC (j - 1) +
        indDelta S (t + 1) * coeffC (t + 1 - 1)) -
      (coeffC t * ((paTree t ω₀).volume (prefixSet S t) : ℝ) -
        ∑ j ∈ Finset.Icc 1 t, indDelta S j * coeffC (j - 1)) =
    coeffC (t + 1) * (volStepInd S t ω₁ - volStepProb S t ω₀)
  rw [Nat.add_sub_cancel, hvol, volStepProb_eq, coeffC_succ t]
  field_simp [(by positivity : (2 * (t : ℝ) + 1) ≠ 0), (by positivity : (2 * (t : ℝ) + 2) ≠ 0)]
  ring

/-- **Volume Martingale (`\label{lemma:Z^t_martingale}`, part 1)**: `\hat{Z}_t` (`volMartingale`)
is a martingale with respect to `(paFiltration M, paTreeMeasure M)`. -/
theorem martingale_volMartingale (M : ℕ) (S : Set ℕ) :
    Martingale (volMartingale M S) (paFiltration M) (paTreeMeasure M) := by
  have hadp : StronglyAdapted (paFiltration M) (volMartingale M S) := fun t ↦ by
    let k := min (max t 1) M
    have hfn : volMartingale M S t = fun ω ↦
        coeffC k * ((paTree k (paPrefixProj k (Nat.min_le_right _ _) ω)).volume
          (prefixSet S k) : ℝ) - ∑ j ∈ Finset.Icc 1 k, indDelta S j * coeffC (j - 1) := by
      ext ω; rw [volMartingale_def, treeVolProcess_def]; congr 2
      exact paTree_prefixProj_congr (by omega) _ _ ω (fun m G ↦ (G.volume (prefixSet S m) : ℝ))
    rw [hfn]
    exact stronglyMeasurable_paFiltration_clamp M t (fun ω₀ ↦
      coeffC k * ((paTree k ω₀).volume (prefixSet S k) : ℝ) -
        ∑ j ∈ Finset.Icc 1 k, indDelta S j * coeffC (j - 1))
  refine martingale_of_condExp_sub_eq_zero_nat hadp (fun _ ↦ Integrable.of_finite) fun t ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [show volMartingale M S 1 - volMartingale M S 0 = 0 by
      rw [volMartingale_zero_right, sub_self], condExp_zero]
  · by_cases htM : t + 1 ≤ M
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      have hsub : volMartingale M S (t + 1) - volMartingale M S t =
          fun ω ↦ coeffC (t + 1) * (volStepInd S t (paPrefixProj (t + 1) htM ω) -
            volStepProb S t (paPrefixProj t (Nat.le_of_succ_le htM) ω)) :=
        funext (volMartingale_sub_eq_bernoulli ht1 htM S)
      rw [hsub, (condVar_paFiltration_centered_bernoulli htM (coeffC (t + 1))
        (volStepInd_sq S t)).1]
    · rw [show volMartingale M S (t + 1) - volMartingale M S t = 0 by
        rw [volMartingale_of_ge (t := t + 1) (by omega),
          volMartingale_of_ge (t := t) (by omega), sub_self], condExp_zero]

/-- `volMartingale M S t` belongs to `L^2(paTreeMeasure M)` at every time `t`. -/
theorem memLp_volMartingale (M : ℕ) (S : Set ℕ) (t : ℕ) :
    MemLp (volMartingale M S t) 2 (paTreeMeasure M) := memLp_two_paTreeMeasure _

/-- **Volume Martingale (`\label{lemma:Z^t_martingale}`, part 2)**: pointwise increment bound
`|\hat{Z}_{t+1} - \hat{Z}_t| ≤ 2 / √(π t)` for `1 ≤ t` and `t + 1 ≤ M`. -/
theorem abs_volMartingale_sub_le {M t : ℕ} (ht1 : 1 ≤ t) (htM : t + 1 ≤ M) (S : Set ℕ)
    (ω : PATrajectory M) :
    |volMartingale M S (t + 1) ω - volMartingale M S t ω| ≤
      2 / Real.sqrt (Real.pi * (t : ℝ)) := by
  rw [volMartingale_sub_eq_bernoulli ht1 htM S ω, abs_mul, abs_of_nonneg (coeffC_nonneg (t + 1))]
  have hind01 := indicator_one_mem_Icc (prefixSet S (t + 1))
    ((paPrefixProj (t + 1) htM ω ⟨t, Nat.lt_succ_self t⟩).1 + 1)
  have hp01 := volStepProb_mem_Icc S t (paPrefixProj t (Nat.le_of_succ_le htM) ω)
  have habs : |volStepInd S t (paPrefixProj (t + 1) htM ω) -
      volStepProb S t (paPrefixProj t (Nat.le_of_succ_le htM) ω)| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hc_le : coeffC (t + 1) ≤ 1 / Real.sqrt (Real.pi * (t : ℝ)) :=
    (coeffC_antitone (Nat.le_succ t)).trans (coeffC_bounds ht1).2
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * (t : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr ht1))
  calc coeffC (t + 1) * |volStepInd S t (paPrefixProj (t + 1) htM ω) -
          volStepProb S t (paPrefixProj t (Nat.le_of_succ_le htM) ω)|
      ≤ coeffC (t + 1) * 1 := mul_le_mul_of_nonneg_left habs (coeffC_nonneg _)
    _ ≤ 1 / Real.sqrt (Real.pi * (t : ℝ)) := by linarith
    _ ≤ 2 / Real.sqrt (Real.pi * (t : ℝ)) :=
        div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le

/-- Conditional second moment bound `E[(\hat{Z}_{t+1} - \hat{Z}_t)^2 | ℱ_t] ≤ 1 / (4 π (t + 1))`
for `1 ≤ t` and `t + 1 ≤ M`. -/
theorem condExp_sq_volMartingale_sub_le {M t : ℕ} (ht1 : 1 ≤ t) (htM : t + 1 ≤ M) (S : Set ℕ)
    (ω : PATrajectory M) :
    (paTreeMeasure M)[fun ω' ↦
        (volMartingale M S (t + 1) ω' - volMartingale M S t ω') ^ 2 | paFiltration M t] ω ≤
      1 / (4 * Real.pi * ((t : ℝ) + 1)) := by
  have hsub : (fun ω' ↦ (volMartingale M S (t + 1) ω' - volMartingale M S t ω') ^ 2) =
      fun ω' ↦ (coeffC (t + 1) * (volStepInd S t (paPrefixProj (t + 1) htM ω') -
        volStepProb S t (paPrefixProj t (Nat.le_of_succ_le htM) ω'))) ^ 2 :=
    funext fun ω' ↦ by rw [volMartingale_sub_eq_bernoulli ht1 htM S ω']
  rw [hsub, congrFun (condVar_paFiltration_centered_bernoulli htM (coeffC (t + 1))
    (volStepInd_sq S t)).2.1 ω]
  set p := volStepProb S t (paPrefixProj t (Nat.le_of_succ_le htM) ω)
  have hp_quad : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hpos : 0 < Real.pi * ((t : ℝ) + 1) := by positivity
  have hc_bound' : coeffC (t + 1) ≤ 1 / Real.sqrt (Real.pi * ((t : ℝ) + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (coeffC_bounds (by omega : 1 ≤ t + 1)).2
  have hc_sq : coeffC (t + 1) ^ 2 ≤ 1 / (Real.pi * ((t : ℝ) + 1)) :=
    (pow_le_pow_left₀ (coeffC_nonneg _) hc_bound' 2).trans_eq
      (by rw [div_pow, one_pow, Real.sq_sqrt hpos.le])
  calc coeffC (t + 1) ^ 2 * (p * (1 - p))
      ≤ coeffC (t + 1) ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left hp_quad (sq_nonneg _)
    _ ≤ (1 / (Real.pi * ((t : ℝ) + 1))) * (1 / 4) :=
        mul_le_mul_of_nonneg_right hc_sq (by positivity)
    _ = 1 / (4 * Real.pi * ((t : ℝ) + 1)) := by field_simp [hpos.ne']

/-- Pointwise conditional variance bound
`Var[\hat{Z}_{t+1} - \hat{Z}_t | ℱ_t](ω) ≤ 1 / (4 π (t + 1))` for `1 ≤ t` and `t + 1 ≤ M`. -/
theorem condVar_volMartingale_sub_le_pt {M t : ℕ} (ht1 : 1 ≤ t) (htM : t + 1 ≤ M) (S : Set ℕ)
    (ω : PATrajectory M) :
    condVar (paFiltration M t)
      (fun ω' ↦ volMartingale M S (t + 1) ω' - volMartingale M S t ω')
      (paTreeMeasure M) ω ≤ 1 / (4 * Real.pi * ((t : ℝ) + 1)) := by
  have hsub := funext (volMartingale_sub_eq_bernoulli ht1 htM S)
  have hsub2 : (fun ω' ↦ (volMartingale M S (t + 1) ω' - volMartingale M S t ω') ^ 2) =
      fun ω' ↦ (coeffC (t + 1) * (volStepInd S t (paPrefixProj (t + 1) htM ω') -
        volStepProb S t (paPrefixProj t (Nat.le_of_succ_le htM) ω'))) ^ 2 :=
    funext fun ω' ↦ by rw [volMartingale_sub_eq_bernoulli ht1 htM S ω']
  have hber := condVar_paFiltration_centered_bernoulli htM (coeffC (t + 1)) (volStepInd_sq S t)
  have heq : condVar (paFiltration M t)
      (fun ω' ↦ volMartingale M S (t + 1) ω' - volMartingale M S t ω') (paTreeMeasure M) ω =
      (paTreeMeasure M)[fun ω' ↦
        (volMartingale M S (t + 1) ω' - volMartingale M S t ω') ^ 2 | paFiltration M t] ω := by
    rw [hsub, hsub2, congrFun hber.2.2 ω, congrFun hber.2.1 ω]
  rw [heq]
  exact condExp_sq_volMartingale_sub_le ht1 htM S ω

/-- **Volume Martingale (`\label{lemma:Z^t_martingale}`, part 3)**: almost-everywhere conditional
variance bound `Var[\hat{Z}_{t+1} - \hat{Z}_t | ℱ_t] ≤ 1 / (4 π (t + 1))` for `1 ≤ t` and
`t + 1 ≤ M`. -/
theorem condVar_volMartingale_sub_le {M t : ℕ} (ht1 : 1 ≤ t) (htM : t + 1 ≤ M) (S : Set ℕ) :
    ∀ᵐ ω ∂(paTreeMeasure M),
      condVar (paFiltration M t)
        (fun ω' ↦ volMartingale M S (t + 1) ω' - volMartingale M S t ω')
        (paTreeMeasure M) ω ≤ 1 / (4 * Real.pi * ((t : ℝ) + 1)) :=
  ae_of_all _ (condVar_volMartingale_sub_le_pt ht1 htM S)

end Papers.arxiv_2501_06771
