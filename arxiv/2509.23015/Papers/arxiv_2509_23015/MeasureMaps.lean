module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Isabel Cortez, Till Hauser, "A note on
   the structural stability of almost one-to-one maps", arXiv:2509.23015 (v1),
   https://arxiv.org/abs/2509.23015v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23015.MapProperties
public import Papers.arxiv_2509_23015.MeasureSpace

import Mathlib.Tactic.Linarith
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Irreducibility, Almost One-to-One, and Semi-Open Descent for Measure Pushforwards

This module formalizes under standard Lean axioms the core probability-measure pushforward
stability theorems from María Isabel Cortez and Till Hauser, *"A note on the structural stability
of almost one-to-one maps"* (`arXiv:2509.23015v1`), establishing the irreducibility equivalence,
almost one-to-one lifting and metrizable equivalence, and semi-open descent for
$\mathcal{M}(\pi) : \mathcal{M}(X) \to \mathcal{M}(Y)$ (`measureMap`).

## Main declarations

* `Papers.arxiv_2509_23015.exists_fin_weakStar_subset_of_mem_nhds`: finite weak-star neighborhood
  basis extraction in `RegularProbabilityMeasure X`.
* `Papers.arxiv_2509_23015.nonempty_inter_support_of_measure_ne_zero`: every open set of
  nonzero regular measure meets the topological support.
* `Papers.arxiv_2509_23015.isIrreducibleMap_measureMap_iff`: for a continuous map `π : X → Y`
  between compact Hausdorff Borel spaces, `measureMap π hπ_cont` is irreducible if and only if `π`
  is irreducible.
* `Papers.arxiv_2509_23015.isAlmostOneToOne_measureMap`: if `π : X → Y` is an almost one-to-one
  map between compact Hausdorff Borel spaces, then `measureMap π hπ_cont` is almost one-to-one.
* `Papers.arxiv_2509_23015.isAlmostOneToOne_measureMap_iff_of_metrizable`: when `X` is compact
  metrizable and `Y` is compact Hausdorff, `measureMap π hπ_cont` is almost one-to-one if and only
  if `π` is almost one-to-one.
* `Papers.arxiv_2509_23015.isSemiOpenMap_of_measureMap`: if `measureMap π hπ_cont` is semi-open,
  then `π` is semi-open.

## Source correspondence

* `main.tex`, Section 1, Theorem 1.1
  (`\mathcal{M}_s^\Rightarrow`, line 109): `isSemiOpenMap_of_measureMap`.
* `main.tex`, Section 1, Theorem 1.2 (`\label{thm:mainResults}`,
  `\mathcal{M}_i`, `\mathcal{M}_a^\Leftarrow`, `\mathcal{M}_a^m`, lines 126–138):
  `isIrreducibleMap_measureMap_iff`, `isAlmostOneToOne_measureMap`, and
  `isAlmostOneToOne_measureMap_iff_of_metrizable`.
* `main.tex`, Section 2, Proposition 2.1 (`\label{pro:IM}`,
  lines 165–211) and Proposition 2.3 (`\label{pro:AM}`, lines 213–227):
  `isIrreducibleMap_measureMap_iff` and `isAlmostOneToOne_measureMap`.
* `main.tex`, Section 3, Proposition 3.1
  (`\mathcal{M}_s^\Rightarrow`, lines 252–266): `isSemiOpenMap_of_measureMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_23015

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise

/-! ### Weak-star Neighborhoods, Integral Bounds, and Support Helpers -/

section MeasureHelpers

private lemma integrable_continuous_of_isFiniteMeasure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (m : Measure X)
    [IsFiniteMeasure m] (f : C(X, ℝ)) : Integrable f m :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)

private lemma finset_sum_measure_apply' {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (ν : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, add_apply, ih]

private lemma integral_finset_sum_measure' {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (s : Finset ι) (ν : ι → Measure X)
    [∀ i, IsFiniteMeasure (ν i)] (f : C(X, ℝ)) :
    ∫ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hfin : IsFiniteMeasure (∑ i ∈ t, ν i) := by
      refine ⟨?_⟩
      rw [finset_sum_measure_apply']
      exact ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top (ν i) univ
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      integral_add_measure (integrable_continuous_of_isFiniteMeasure (ν a) f)
        (integrable_continuous_of_isFiniteMeasure (∑ i ∈ t, ν i) f),
      ih]

private lemma isInducing_eval_toWeakDual {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    IsInducing (fun (μ : RegularProbabilityMeasure X) (f : C(X, ℝ)) ↦ toWeakDual μ f) := by
  rw [isInducing_iff_nhds]
  intro μ
  refine le_antisymm ?_ ?_
  · refine tendsto_iff_comap.mp (continuous_pi fun f ↦ ?_).continuousAt
    exact (WeakDual.eval_continuous f).comp continuous_toWeakDual
  · change Tendsto id
      (comap (fun (ν : RegularProbabilityMeasure X) (f : C(X, ℝ)) ↦ toWeakDual ν f)
        (𝓝 (fun f ↦ toWeakDual μ f))) (𝓝 μ)
    rw [tendsto_iff_forall_integral_continuousMap_tendsto]
    intro f
    have hcomap : Tendsto (fun (ν : RegularProbabilityMeasure X) (g : C(X, ℝ)) ↦ toWeakDual ν g)
        (comap (fun (ν : RegularProbabilityMeasure X) (g : C(X, ℝ)) ↦ toWeakDual ν g)
          (𝓝 (fun g ↦ toWeakDual μ g)))
        (𝓝 (fun g ↦ toWeakDual μ g)) := tendsto_comap
    exact (tendsto_pi_nhds.mp hcomap) f

private lemma exists_finset_weakStar_subset_of_mem_nhds {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : RegularProbabilityMeasure X} {𝒰 : Set (RegularProbabilityMeasure X)} (h𝒰 : 𝒰 ∈ 𝓝 μ₀) :
    ∃ (F : Finset C(X, ℝ)) (ε : ℝ), 0 < ε ∧
      {μ : RegularProbabilityMeasure X | ∀ f ∈ F, |toWeakDual μ f - toWeakDual μ₀ f| < ε} ⊆ 𝒰 := by
  classical
  rw [isInducing_eval_toWeakDual.nhds_eq_comap, mem_comap] at h𝒰
  obtain ⟨V, hV, hV_sub⟩ := h𝒰
  obtain ⟨W, hWV, hWo, hμW⟩ := mem_nhds_iff.mp hV
  obtain ⟨F, u, hu_open, hu_sub⟩ := isOpen_pi_iff.mp hWo _ hμW
  have hrad : ∀ f : F, ∃ r : ℝ, 0 < r ∧ Metric.ball (toWeakDual μ₀ f.1) r ⊆ u f.1 :=
    fun f ↦ Metric.isOpen_iff.mp (hu_open f.1 f.2).1 _ (hu_open f.1 f.2).2
  choose r hr_pos hr_sub using hrad
  by_cases hF : (Finset.univ : Finset F).Nonempty
  · let ε : ℝ := (Finset.univ : Finset F).inf' hF r
    have hε : 0 < ε := (Finset.lt_inf'_iff hF).mpr fun f _ ↦ hr_pos f
    refine ⟨F, ε, hε, fun μ hμ ↦ hV_sub (hWV (hu_sub fun f hf ↦ ?_))⟩
    have hfF : f ∈ F := Finset.mem_coe.mp hf
    refine hr_sub ⟨f, hfF⟩ ?_
    rw [Metric.mem_ball, Real.dist_eq]
    exact (hμ f hfF).trans_le (Finset.inf'_le r (Finset.mem_univ ⟨f, hfF⟩))
  · have hF_empty : F = ∅ := by
      ext f
      simp only [Finset.notMem_empty, iff_false]
      intro hf
      exact hF ⟨⟨f, hf⟩, Finset.mem_univ _⟩
    refine ⟨∅, 1, zero_lt_one, fun μ _ ↦ hV_sub (hWV (hu_sub ?_))⟩
    simp [hF_empty]

/-- Every neighborhood `𝒰 ∈ 𝓝 μ₀` in `RegularProbabilityMeasure X` contains a basic weak-star
neighborhood determined by finitely many continuous test functions `f : Fin n → C(X, ℝ)` and a
positive tolerance `δ > 0`. -/
theorem exists_fin_weakStar_subset_of_mem_nhds {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : RegularProbabilityMeasure X} {𝒰 : Set (RegularProbabilityMeasure X)} (h𝒰 : 𝒰 ∈ 𝓝 μ₀) :
    ∃ (n : ℕ) (f : Fin n → C(X, ℝ)) (δ : ℝ), 0 < δ ∧
      {μ : RegularProbabilityMeasure X |
        ∀ i : Fin n, |toWeakDual μ (f i) - toWeakDual μ₀ (f i)| < δ} ⊆ 𝒰 := by
  obtain ⟨F, δ, hδ, hsub⟩ := exists_finset_weakStar_subset_of_mem_nhds h𝒰
  let e : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, fun i ↦ (e i).1, δ, hδ, fun μ hμ ↦ hsub fun g hg ↦ ?_⟩
  simpa using hμ (e.symm ⟨g, hg⟩)

private lemma abs_integral_sub_const_le_of_compl_null {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (m : Measure X)
    [IsFiniteMeasure m] {A : Set X} (hA : m Aᶜ = 0) {f : C(X, ℝ)} {c δ : ℝ}
    (hbound : ∀ x ∈ A, |f x - c| ≤ δ) :
    |∫ x, f x ∂m - m.real Set.univ * c| ≤ m.real Set.univ * δ := by
  have hint : Integrable (fun x ↦ f x - c) m :=
    (integrable_continuous_of_isFiniteMeasure m f).sub (integrable_const c)
  have heq : ∫ x, f x ∂m - m.real Set.univ * c = ∫ x, (f x - c) ∂m := by
    rw [integral_sub (integrable_continuous_of_isFiniteMeasure m f) (integrable_const c),
      integral_const, smul_eq_mul]
  have hae : ∀ᵐ x ∂m, ‖f x - c‖ ≤ δ := by
    rw [ae_iff]
    refine measure_mono_null ?_ hA
    intro x (hx : ¬ ‖f x - c‖ ≤ δ) hxA
    exact hx (by simpa [Real.norm_eq_abs] using hbound x hxA)
  rw [heq, ← Real.norm_eq_abs]
  calc
    ‖∫ x, (f x - c) ∂m‖
      ≤ ∫ x, ‖f x - c‖ ∂m := norm_integral_le_integral_norm _
    _ ≤ ∫ _, δ ∂m := integral_mono_ae hint.norm (integrable_const δ) hae
    _ = m.real Set.univ * δ := by rw [integral_const, smul_eq_mul]

/-- Any set `U ⊆ X` with nonzero regular probability measure meets `μ.toMeasure.support`. -/
theorem nonempty_inter_support_of_measure_ne_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : RegularProbabilityMeasure X) {U : Set X}
    (hU : μ.toMeasure U ≠ 0) : (U ∩ μ.toMeasure.support).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hsub : U ⊆ μ.toMeasure.supportᶜ := fun x hxU hxS ↦ by
    have : x ∈ (∅ : Set X) := hempty ▸ ⟨hxU, hxS⟩
    exact this
  exact hU (measure_mono_null hsub Measure.measure_compl_support_of_regular)

private lemma isClosed_setOf_toMeasure_eq_zero_of_isOpen {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {U : Set X} (hU : IsOpen U) :
    IsClosed {μ : RegularProbabilityMeasure X | μ.toMeasure U = 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro μ (hμU : μ.toMeasure U ≠ 0)
  obtain ⟨x₀, hx₀U, hx₀_supp⟩ := nonempty_inter_support_of_measure_ne_zero μ hμU
  obtain ⟨f, hf_zero, hf_one, hf_Icc⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl isClosed_singleton
      (Set.disjoint_singleton_right.mpr fun h ↦ h hx₀U)
  let W : Set X := {x : X | (1 / 2 : ℝ) < f x}
  have hWo : IsOpen W := isOpen_lt continuous_const f.continuous
  have hx₀W : x₀ ∈ W := by
    change (1 / 2 : ℝ) < f x₀
    have hx₀1 : f x₀ = 1 := hf_one rfl
    linarith
  have hμW_pos : 0 < μ.toMeasure W :=
    (Measure.mem_support_iff_forall x₀).mp hx₀_supp W (hWo.mem_nhds hx₀W)
  have hμf_pos : 0 < toWeakDual μ f := by
    have h_ind_le : ∀ x : X, W.indicator (fun _ ↦ (1 / 2 : ℝ)) x ≤ f x := fun x ↦ by
      by_cases hxW : x ∈ W
      · rw [Set.indicator_of_mem hxW]
        exact le_of_lt hxW
      · rw [Set.indicator_of_notMem hxW]
        exact (hf_Icc x).1
    have hint_ind : Integrable (W.indicator fun _ ↦ (1 / 2 : ℝ)) μ.toMeasure :=
      (integrable_const (1 / 2 : ℝ)).indicator hWo.measurableSet
    have hle : ∫ x, W.indicator (fun _ ↦ (1 / 2 : ℝ)) x ∂μ.toMeasure ≤ toWeakDual μ f :=
      integral_mono hint_ind (integrable_continuous_of_isFiniteMeasure μ.toMeasure f) h_ind_le
    rw [integral_indicator_const _ hWo.measurableSet, smul_eq_mul] at hle
    have hreal_pos : 0 < μ.toMeasure.real W :=
      ENNReal.toReal_pos hμW_pos.ne' (measure_ne_top μ.toMeasure W)
    linarith
  let V : Set (RegularProbabilityMeasure X) := {ν | 0 < toWeakDual ν f}
  have hVo : IsOpen V :=
    isOpen_lt continuous_const ((WeakDual.eval_continuous f).comp continuous_toWeakDual)
  refine Filter.mem_of_superset (hVo.mem_nhds hμf_pos) fun ν hν (hν0 : ν.toMeasure U = 0) ↦ ?_
  have hae_zero : (f : X → ℝ) =ᵐ[ν.toMeasure] fun _ ↦ (0 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hν0
    by_contra hxU
    exact hx (hf_zero hxU)
  have h_int_zero : toWeakDual ν f = 0 := by
    rw [toWeakDual_apply, integral_congr_ae hae_zero, integral_zero]
  exact (ne_of_gt hν) h_int_zero

end MeasureHelpers

/-! ### Irreducibility of Probability Measure Pushforwards -/

section Irreducible

private lemma surjective_of_surjective_measureMap {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hsurj : Function.Surjective (measureMap π hπ_cont)) :
    Function.Surjective π := by
  intro y
  obtain ⟨μ, hμ⟩ := hsurj (diracProbMeasure y)
  have hsupp : π '' μ.toMeasure.support = {y} := by
    rw [← support_measureMap π hπ_cont μ, hμ, support_diracProbMeasure]
  have hy_mem : y ∈ π '' μ.toMeasure.support := hsupp ▸ Set.mem_singleton y
  obtain ⟨x, _, hxy⟩ := hy_mem
  exact ⟨x, hxy⟩

private lemma isIrreducibleMap_of_measureMap {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π)
    (h : TopologicalSpace.IsIrreducibleMap (measureMap π hπ_cont)) :
    TopologicalSpace.IsIrreducibleMap π := by
  refine ⟨hπ_cont, surjective_of_surjective_measureMap hπ_cont h.surjective, fun A hA hπA ↦ ?_⟩
  let M : Set (RegularProbabilityMeasure X) := closure (diracConvexHull A)
  have hM_closed : IsClosed M := isClosed_closure
  have hM_img_closed : IsClosed (measureMap π hπ_cont '' M) :=
    (hM_closed.isCompact.image (continuous_measureMap hπ_cont)).isClosed
  have h_hull_sub : diracConvexHull (Set.univ : Set Y) ⊆ measureMap π hπ_cont '' M := by
    rw [← hπA, ← image_measureMap_diracConvexHull π hπ_cont A]
    exact Set.image_mono subset_closure
  have hM_img_univ : measureMap π hπ_cont '' M = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← dense_diracConvexHull_univ.closure_eq]
    exact closure_minimal h_hull_sub hM_img_closed
  have hM_univ : M = Set.univ := h.eq_univ_of_isClosed_of_image_eq_univ hM_closed hM_img_univ
  let g : X → WeakDual ℝ C(X, ℝ) := toWeakDual ∘ diracProbMeasure
  have hg_emb : IsClosedEmbedding g :=
    isClosedEmbedding_toWeakDual.comp isClosedEmbedding_diracProbMeasure
  have hgA_sub : g '' A ⊆ stateSimplex X := by
    rintro _ ⟨x, _, rfl⟩
    exact toWeakDual_mem_stateSimplex (diracProbMeasure x)
  have hstate_eq : stateSimplex X = closure (convexHull ℝ (g '' A)) := by
    refine Subset.antisymm ?_ ?_
    · calc
        stateSimplex X = Set.range (toWeakDual (X := X)) := range_toWeakDual_eq_stateSimplex.symm
        _ = toWeakDual '' Set.univ := Set.image_univ.symm
        _ = toWeakDual '' closure (diracConvexHull A) := by rw [← hM_univ]
        _ ⊆ closure (toWeakDual '' diracConvexHull A) :=
          image_closure_subset_closure_image continuous_toWeakDual
        _ = closure (convexHull ℝ (g '' A)) := by rw [image_toWeakDual_diracConvexHull]
    · exact closure_minimal (convexHull_min hgA_sub convex_stateSimplex) isClosed_stateSimplex
  have hext_sub : (stateSimplex X).extremePoints ℝ ⊆ closure (g '' A) :=
    milman_extremePoints_subset_closure isCompact_stateSimplex convex_stateSimplex hgA_sub hstate_eq
  rw [extremePoints_stateSimplex_eq_range_dirac, (hg_emb.isClosedMap A hA).closure_eq] at hext_sub
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  obtain ⟨x', hx'A, hgx⟩ := hext_sub (Set.mem_range_self x)
  exact hg_emb.injective hgx ▸ hx'A

private lemma measure_eq_sum_fiber_pieces {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [DecidableEq Y]
    {π : X → Y} (hπ_cont : Continuous π) {n : ℕ} (w : Fin n → ℝ≥0) (hw1 : ∑ i, w i = 1)
    (y : Fin n → Y) (ν : RegularProbabilityMeasure X)
    (hν : measureMap π hπ_cont ν =
      finsetConvexComb Finset.univ w hw1 (fun i ↦ diracProbMeasure (y i))) :
    let β : Y → ℝ≥0 := fun z ↦ ∑ i : Fin n with y i = z, w i
    let m : Fin n → Measure X := fun i ↦
      if w i = 0 then 0 else ((w i / β (y i) : ℝ≥0) : ℝ≥0∞) • ν.toMeasure.restrict (π ⁻¹' {y i})
    ν.toMeasure = ∑ i : Fin n, m i ∧ ∀ i : Fin n, m i Set.univ = w i := by
  intro β m
  let Z : Finset Y := Finset.univ.image y
  have hν_fiber : ∀ z : Y, ν.toMeasure (π ⁻¹' {z}) = (β z : ℝ≥0∞) := by
    intro z
    rw [← measureMap_apply π hπ_cont ν isClosed_singleton.measurableSet, hν,
      finsetConvexComb_apply]
    simp only [toMeasure_diracProbMeasure, Measure.dirac_apply' _ isClosed_singleton.measurableSet,
      β, ENNReal.ofNNReal_finsetSum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hyz : y i = z <;> simp [hyz]
  have hZ_closed : IsClosed (Z : Set Y) := Z.finite_toSet.isClosed
  have hν_compl : ν.toMeasure (π ⁻¹' (Z : Set Y)ᶜ) = 0 := by
    rw [← measureMap_apply π hπ_cont ν hZ_closed.isOpen_compl.measurableSet, hν,
      finsetConvexComb_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hyi : y i ∉ (Z : Set Y)ᶜ := by simp [Z]
    simp [Measure.dirac_apply' (y i) hZ_closed.isOpen_compl.measurableSet, hyi]
  have hβ_pos : ∀ i : Fin n, w i ≠ 0 → β (y i) ≠ 0 := by
    intro i hwi hβ0
    have hle : w i ≤ β (y i) :=
      Finset.single_le_sum (f := w) (fun j _ ↦ (w j).2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
    exact hwi (le_antisymm (hβ0 ▸ hle) (w i).2)
  have hm_univ : ∀ i : Fin n, m i Set.univ = w i := by
    intro i
    dsimp only [m]
    split_ifs with hwi
    · simp [hwi]
    · simp only [smul_apply, Measure.restrict_apply_univ, hν_fiber (y i), smul_eq_mul]
      rw [← ENNReal.coe_mul, div_mul_cancel₀ _ (hβ_pos i hwi)]
  refine ⟨Measure.ext fun B hB ↦ ?_, hm_univ⟩
  rw [finset_sum_measure_apply']
  have hsum_Z : ∑ i : Fin n, m i B = ∑ z ∈ Z, ν.toMeasure.restrict (π ⁻¹' {z}) B := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := Z)
      (fun i _ ↦ Finset.mem_image_of_mem y (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hβz : β z = 0
    · have hwz : ∀ i ∈ Finset.univ.filter (fun i ↦ y i = z), w i = 0 :=
        Finset.sum_eq_zero_iff.mp hβz
      have h_lhs : ∑ i ∈ Finset.univ.filter (fun i ↦ y i = z), m i B = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [m, hwz i hi]
      have h_rhs : ν.toMeasure.restrict (π ⁻¹' {z}) B = 0 := by
        rw [Measure.restrict_apply hB]
        exact measure_mono_null Set.inter_subset_right (by simp [hν_fiber z, hβz])
      rw [h_lhs, h_rhs]
    · calc
        ∑ i ∈ Finset.univ.filter (fun i ↦ y i = z), m i B
          = ∑ i ∈ Finset.univ.filter (fun i ↦ y i = z),
              ((w i / β z : ℝ≥0) : ℝ≥0∞) * ν.toMeasure.restrict (π ⁻¹' {z}) B := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hyiz : y i = z := (Finset.mem_filter.mp hi).2
            dsimp only [m]
            split_ifs with hwi
            · simp [hwi]
            · simp [hyiz]
        _ = (∑ i ∈ Finset.univ.filter (fun i ↦ y i = z), ((w i / β z : ℝ≥0) : ℝ≥0∞)) *
              ν.toMeasure.restrict (π ⁻¹' {z}) B := (Finset.sum_mul _ _ _).symm
        _ = ν.toMeasure.restrict (π ⁻¹' {z}) B := by
            have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ y i = z), (w i / β z : ℝ≥0) = 1 := by
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
              exact mul_inv_cancel₀ (a := β z) hβz
            rw [← ENNReal.ofNNReal_finsetSum, h1, ENNReal.coe_one, one_mul]
  rw [hsum_Z]
  have hdisj : (Z : Set Y).PairwiseDisjoint (fun z ↦ B ∩ π ⁻¹' {z}) := by
    intro z₁ _ z₂ _ hz12
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ hz12 ?_
    exact hx1.2.symm.trans hx2.2
  have hmeas : ∀ z ∈ Z, MeasurableSet (B ∩ π ⁻¹' {z}) := fun z _ ↦
    hB.inter (isClosed_singleton.measurableSet.preimage hπ_cont.measurable)
  have hsum_restrict : ∑ z ∈ Z, ν.toMeasure.restrict (π ⁻¹' {z}) B =
      ν.toMeasure (B ∩ π ⁻¹' (Z : Set Y)) := by
    have hunion : (⋃ z ∈ Z, B ∩ π ⁻¹' {z}) = B ∩ π ⁻¹' (Z : Set Y) := by
      ext x
      simp
    rw [← hunion, measure_biUnion_finset hdisj hmeas]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Measure.restrict_apply hB]
  rw [hsum_restrict]
  have hdiff_null : ν.toMeasure (B \ π ⁻¹' (Z : Set Y)) = 0 :=
    measure_mono_null (fun x hx ↦ hx.2) hν_compl
  have hsplit : ν.toMeasure B =
      ν.toMeasure (B ∩ π ⁻¹' (Z : Set Y)) + ν.toMeasure (B \ π ⁻¹' (Z : Set Y)) := by
    rw [← measure_union _ (hB.diff (hZ_closed.measurableSet.preimage hπ_cont.measurable)),
      Set.inter_union_sdiff]
    exact disjoint_sdiff_self_right.mono_left Set.inter_subset_right
  rw [hsplit, hdiff_null, add_zero]

private lemma isIrreducibleMap_measureMap {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ : TopologicalSpace.IsIrreducibleMap π) :
    TopologicalSpace.IsIrreducibleMap (measureMap π hπ_cont) := by
  classical
  refine ⟨continuous_measureMap hπ_cont, surjective_measureMap hπ_cont hπ.surjective,
    fun M hM hM_img ↦ ?_⟩
  refine Set.eq_univ_of_univ_subset ?_
  rw [← dense_diracConvexHull_univ.closure_eq, ← hM.closure_eq]
  refine closure_mono fun μ hμ ↦ ?_
  obtain ⟨n, w, x, hw1, _, hμ_eq⟩ := mem_diracConvexHull_iff.mp hμ
  have hμ_comb : μ = finsetConvexComb Finset.univ w hw1 (fun i ↦ diracProbMeasure (x i)) := by
    ext1
    simpa [toMeasure_finsetConvexComb] using hμ_eq
  rw [← hM.closure_eq, mem_closure_iff]
  intro W hW hμW
  obtain ⟨F, ε, hε, hF_sub⟩ := exists_finset_weakStar_subset_of_mem_nhds (hW.mem_nhds hμW)
  let U : Fin n → Set X := fun i ↦ ⋂ f ∈ F, {x' : X | |f x' - f (x i)| < ε / 2}
  have hUo : ∀ i, IsOpen (U i) := fun i ↦
    F.finite_toSet.isOpen_biInter fun f _ ↦
      isOpen_lt (f.continuous.sub continuous_const).abs continuous_const
  have hxU : ∀ i, x i ∈ U i := fun i ↦ by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]
    intro _ _
    linarith
  have hfib : ∀ i, ∃ y : Y, π ⁻¹' {y} ⊆ U i := fun i ↦
    (isIrreducibleMap_iff_exists_fiber_subset hπ_cont hπ.surjective).mp hπ
      (U i) (hUo i) ⟨x i, hxU i⟩
  choose y hyU using hfib
  let η : RegularProbabilityMeasure Y :=
    finsetConvexComb Finset.univ w hw1 (fun i ↦ diracProbMeasure (y i))
  obtain ⟨ν, hνM, hν_map⟩ : ∃ ν ∈ M, measureMap π hπ_cont ν = η := by
    simpa using Set.eq_univ_iff_forall.mp hM_img η
  refine ⟨ν, hF_sub fun f hfF ↦ ?_, hνM⟩
  obtain ⟨hν_sum, hm_univ⟩ := measure_eq_sum_fiber_pieces hπ_cont w hw1 y ν hν_map
  set β : Y → ℝ≥0 := fun z ↦ ∑ i : Fin n with y i = z, w i
  set m : Fin n → Measure X := fun i ↦
    if w i = 0 then 0 else ((w i / β (y i) : ℝ≥0) : ℝ≥0∞) • ν.toMeasure.restrict (π ⁻¹' {y i})
  have hm_fin : ∀ i, IsFiniteMeasure (m i) := fun i ↦ ⟨by simp [hm_univ i]⟩
  have hm_compl : ∀ i, m i (U i)ᶜ = 0 := by
    intro i
    dsimp only [m]
    split_ifs with hwi
    · simp
    · simp only [smul_apply, smul_eq_mul, mul_eq_zero]
      right
      rw [Measure.restrict_apply (hUo i).isClosed_compl.measurableSet]
      refine measure_mono_null (fun z hz ↦ ?_) (measure_empty (μ := ν.toMeasure))
      exact False.elim (hz.1 (hyU i hz.2))
  have hdiff : toWeakDual ν f - toWeakDual μ f =
      ∑ i : Fin n, (∫ x', f x' ∂(m i) - (w i : ℝ) * f (x i)) := by
    rw [toWeakDual_apply, toWeakDual_apply, hν_sum, integral_finset_sum_measure' Finset.univ m f,
      hμ_comb, integral_finsetConvexComb, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [toMeasure_diracProbMeasure]
  rw [hdiff]
  have hw1_real : ∑ i : Fin n, (w i : ℝ) = 1 := by exact_mod_cast hw1
  calc
    |∑ i : Fin n, (∫ x', f x' ∂(m i) - (w i : ℝ) * f (x i))|
      ≤ ∑ i : Fin n, |∫ x', f x' ∂(m i) - (w i : ℝ) * f (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (w i : ℝ) * (ε / 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hm_real : (m i).real Set.univ = (w i : ℝ) := by
          simp [Measure.real, hm_univ i]
        rw [← hm_real]
        refine abs_integral_sub_const_le_of_compl_null (m i) (hm_compl i) fun x' hx'U ↦ ?_
        exact le_of_lt (Set.mem_iInter₂.mp hx'U f hfF)
    _ = (∑ i : Fin n, (w i : ℝ)) * (ε / 2) := (Finset.sum_mul _ _ _).symm
    _ = ε / 2 := by rw [hw1_real, one_mul]
    _ < ε := by linarith

/-- For a continuous map `π : X → Y` between compact Hausdorff Borel spaces, the induced
pushforward map `measureMap π hπ_cont` on regular Borel probability measures is irreducible if and
only if `π` is irreducible. -/
theorem isIrreducibleMap_measureMap_iff {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) :
    TopologicalSpace.IsIrreducibleMap (measureMap π hπ_cont) ↔
      TopologicalSpace.IsIrreducibleMap π :=
  ⟨isIrreducibleMap_of_measureMap hπ_cont, isIrreducibleMap_measureMap hπ_cont⟩

end Irreducible

/-! ### Almost One-to-One Stability of Probability Measure Pushforwards -/

section AlmostOneToOne

private lemma measure_eq_of_compl_finset_null {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (F : Finset X) {m₁ m₂ : Measure X}
    (hm₁ : m₁ (F : Set X)ᶜ = 0) (hm₂ : m₂ (F : Set X)ᶜ = 0)
    (hsing : ∀ s ∈ F, m₁ {s} = m₂ {s}) : m₁ = m₂ := by
  classical
  refine Measure.ext fun B hB ↦ ?_
  have hcalc : ∀ m : Measure X, m (F : Set X)ᶜ = 0 →
      m B = ∑ s ∈ F with s ∈ B, m {s} := by
    intro m hm
    have hF_meas : MeasurableSet (F : Set X) := F.finite_toSet.isClosed.measurableSet
    have hsplit : m B = m (B ∩ (F : Set X)) + m (B \ (F : Set X)) := by
      rw [← measure_union _ (hB.diff hF_meas), Set.inter_union_sdiff]
      exact disjoint_sdiff_self_right.mono_left Set.inter_subset_right
    have hdiff0 : m (B \ (F : Set X)) = 0 := measure_mono_null (fun x hx ↦ hx.2) hm
    have hunion : B ∩ (F : Set X) = ⋃ s ∈ F.filter (· ∈ B), ({s} : Set X) := by
      ext x
      simp [and_comm]
    have hdisj : ((F.filter (· ∈ B) : Finset X) : Set X).PairwiseDisjoint
        (fun s : X ↦ ({s} : Set X)) :=
      fun s₁ _ s₂ _ hne ↦ Set.disjoint_singleton.mpr hne
    rw [hsplit, hdiff0, add_zero, hunion,
      measure_biUnion_finset hdisj (fun _ _ ↦ isClosed_singleton.measurableSet)]
  rw [hcalc m₁ hm₁, hcalc m₂ hm₂]
  refine Finset.sum_congr rfl fun s hs ↦ hsing s (Finset.mem_of_mem_filter s hs)

/-- If `π : X → Y` is an almost one-to-one continuous surjection between compact Hausdorff Borel
spaces, then `measureMap π hπ_cont` is almost one-to-one. -/
theorem isAlmostOneToOne_measureMap {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ : IsAlmostOneToOne π) :
    IsAlmostOneToOne (measureMap π hπ_cont) := by
  classical
  refine ⟨continuous_measureMap hπ_cont, surjective_measureMap hπ_cont hπ.surjective, ?_⟩
  refine (dense_diracConvexHull_of_dense hπ.dense_injectivityPoints).mono fun μ hμ ↦ ?_
  rw [mem_injectivityPoints_iff_forall_eq]
  intro ν hνμ
  obtain ⟨n, w, x, hw1, hx_inj, hμ_eq⟩ := mem_diracConvexHull_iff.mp hμ
  let F : Finset X := Finset.univ.image x
  have hF_inj : (F : Set X) ⊆ injectivityPoints π := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
    exact hx_inj i
  have hpre_F : π ⁻¹' (π '' (F : Set X)) = (F : Set X) := by
    ext z
    refine ⟨?_, fun hz ↦ Set.mem_image_of_mem π hz⟩
    rintro ⟨s, hsF, hzs⟩
    have h_eq : z = s := (mem_injectivityPoints_iff_forall_eq.mp (hF_inj hsF)) z hzs.symm
    exact h_eq ▸ hsF
  have hμ_compl : μ.toMeasure (F : Set X)ᶜ = 0 := by
    rw [hμ_eq, finset_sum_measure_apply']
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hxi : x i ∉ (F : Set X)ᶜ := by simp [F]
    simp [Measure.dirac_apply' (x i) F.finite_toSet.isClosed.isOpen_compl.measurableSet, hxi]
  have hπF_meas : MeasurableSet (π '' (F : Set X)) :=
    (F.finite_toSet.image π).isClosed.measurableSet
  have hν_F : ν.toMeasure (F : Set X) = μ.toMeasure (F : Set X) := by
    rw [← hpre_F, ← measureMap_apply π hπ_cont ν hπF_meas, hνμ,
      measureMap_apply π hπ_cont μ hπF_meas]
  have hF_meas : MeasurableSet (F : Set X) := F.finite_toSet.isClosed.measurableSet
  have hμ_F_one : μ.toMeasure (F : Set X) = 1 := by
    have hadd := measure_add_measure_compl (μ := μ.toMeasure) hF_meas
    simpa [hμ_compl] using hadd
  have hν_compl : ν.toMeasure (F : Set X)ᶜ = 0 := by
    have hadd := measure_add_measure_compl (μ := ν.toMeasure) hF_meas
    rw [hν_F, hμ_F_one, measure_univ] at hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hadd.trans (add_zero 1).symm)
  ext1
  refine measure_eq_of_compl_finset_null F hν_compl hμ_compl fun s hsF ↦ ?_
  have hfib_s : π ⁻¹' {π s} = {s} := isInjectivityPoint_iff.mp (hF_inj hsF)
  rw [← hfib_s, ← measureMap_apply π hπ_cont ν isClosed_singleton.measurableSet, hνμ,
    measureMap_apply π hπ_cont μ isClosed_singleton.measurableSet]

/-- For a continuous map `π : X → Y` from a compact metrizable Borel space `X` to a compact
Hausdorff Borel space `Y`, `measureMap π hπ_cont` is almost one-to-one if and only if `π` is almost
one-to-one. -/
theorem isAlmostOneToOne_measureMap_iff_of_metrizable {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) :
    IsAlmostOneToOne (measureMap π hπ_cont) ↔ IsAlmostOneToOne π := by
  have _ : MetrizableSpace (RegularProbabilityMeasure X) :=
    (metrizableSpace_regularProbabilityMeasure_iff X).mpr inferInstance
  rw [← isIrreducibleMap_iff_isAlmostOneToOne, ← isIrreducibleMap_iff_isAlmostOneToOne,
    isIrreducibleMap_measureMap_iff hπ_cont]

end AlmostOneToOne

/-! ### Descent of Semi-Openness from Probability Measure Pushforwards -/

section SemiOpenDescent

/-- If `π : X → Y` is a continuous map between compact Hausdorff Borel spaces such that
`measureMap π hπ_cont` is semi-open, then `π` is semi-open. -/
theorem isSemiOpenMap_of_measureMap {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (h : IsSemiOpenMap (measureMap π hπ_cont)) :
    IsSemiOpenMap π := by
  rw [isSemiOpenMap_iff_forall_dense_preimage]
  intro D hD
  have hP_dense : Dense (measureMap π hπ_cont ⁻¹' diracConvexHull D) :=
    isSemiOpenMap_iff_forall_dense_preimage.mp h _ (dense_diracConvexHull_of_dense hD)
  let X' : Set X := closure (π ⁻¹' D)
  let C : Set (RegularProbabilityMeasure X) := {μ | μ.toMeasure X'ᶜ = 0}
  have hC_closed : IsClosed C :=
    isClosed_setOf_toMeasure_eq_zero_of_isOpen isClosed_closure.isOpen_compl
  have hP_sub_C : measureMap π hπ_cont ⁻¹' diracConvexHull D ⊆ C := by
    intro μ hμ
    obtain ⟨n, w, y, _, hyD, hmap_eq⟩ := mem_diracConvexHull_iff.mp hμ
    let S : Set Y := Set.range y
    have hS_closed : IsClosed S := (Set.finite_range y).isClosed
    have hsub : X'ᶜ ⊆ π ⁻¹' Sᶜ := by
      rw [Set.preimage_compl]
      refine Set.compl_subset_compl.mpr ?_
      calc
        π ⁻¹' S ⊆ π ⁻¹' D := Set.preimage_mono (Set.range_subset_iff.mpr hyD)
        _ ⊆ X' := subset_closure
    have hnull : μ.toMeasure (π ⁻¹' Sᶜ) = 0 := by
      rw [← measureMap_apply π hπ_cont μ hS_closed.isOpen_compl.measurableSet, hmap_eq,
        finset_sum_measure_apply']
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hyi : y i ∉ Sᶜ := fun hnot ↦ hnot (Set.mem_range_self i)
      simp [Measure.dirac_apply' (y i) hS_closed.isOpen_compl.measurableSet, hyi]
    exact measure_mono_null hsub hnull
  have hC_univ : C = Set.univ := by
    rw [← Set.univ_subset_iff, ← hP_dense.closure_eq]
    exact closure_minimal hP_sub_C hC_closed
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  have hx_mem_C : diracProbMeasure x ∈ C := hC_univ ▸ Set.mem_univ _
  change (diracProbMeasure x).toMeasure X'ᶜ = 0 at hx_mem_C
  rw [toMeasure_diracProbMeasure,
    Measure.dirac_apply' x isClosed_closure.isOpen_compl.measurableSet] at hx_mem_C
  by_contra hx_not
  simp [hx_not] at hx_mem_C

end SemiOpenDescent

end Papers.arxiv_2509_23015
