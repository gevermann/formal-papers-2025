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

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Milman's Converse Theorem and the Space of Regular Borel Probability Measures

This module formalizes Milman's partial converse to the Krein–Milman theorem in locally convex
Hausdorff topological vector spaces and constructs the topological space $\mathcal{M}(X)$ of
regular Borel probability measures (`RegularProbabilityMeasure X`) on a compact Hausdorff space
`X`, together with its weak-star duality with `WeakDual ℝ C(X, ℝ)`, Banach–Alaoglu compactness,
the Dirac embedding $\delta^{(X)}$, finite convex combinations and dense Dirac convex hulls,
metrizability equivalence with `X`, and the continuous affine pushforward surjection
$\mathcal{M}(\pi)$ (`measureMap`), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_23015.milman_extremePoints_subset_closure`: Milman's theorem showing that
  if a compact convex set `M` in a locally convex Hausdorff space equals `closure (convexHull ℝ A)`
  for `A ⊆ M`, then `M.extremePoints ℝ ⊆ closure A`.
* `Papers.arxiv_2509_23015.RegularProbabilityMeasure`: the type $\mathcal{M}(X)$ of regular Borel
  probability measures equipped with the topology of weak convergence of measures.
* `Papers.arxiv_2509_23015.toWeakDual`, `Papers.arxiv_2509_23015.stateSimplex`,
  `Papers.arxiv_2509_23015.range_toWeakDual_eq_stateSimplex`,
  `Papers.arxiv_2509_23015.isClosedEmbedding_toWeakDual`: Riesz–Markov–Kakutani identification
  of `RegularProbabilityMeasure X` with the weak-star compact state simplex in
  `WeakDual ℝ C(X, ℝ)`, yielding `T2Space` and `CompactSpace` instances on
  `RegularProbabilityMeasure X`.
* `Papers.arxiv_2509_23015.diracProbMeasure`,
  `Papers.arxiv_2509_23015.isClosedEmbedding_diracProbMeasure`: the closed topological embedding
  $\delta^{(X)} : X \to \mathcal{M}(X)$ sending `x` to the Dirac probability measure $\delta_x$.
* `Papers.arxiv_2509_23015.finsetConvexComb`,
  `Papers.arxiv_2509_23015.extremePoints_stateSimplex_eq_range_dirac`,
  `Papers.arxiv_2509_23015.closure_convexHull_dirac_eq_stateSimplex`,
  `Papers.arxiv_2509_23015.diracConvexHull`,
  `Papers.arxiv_2509_23015.dense_diracConvexHull_of_dense`: finite convex combinations of regular
  probability measures, identification of extreme points with Dirac measures, and density of finite
  convex combinations of Dirac measures supported on any dense subset.
* `Papers.arxiv_2509_23015.homeomorphProbabilityMeasure`,
  `Papers.arxiv_2509_23015.metrizableSpace_regularProbabilityMeasure_iff`:
  `RegularProbabilityMeasure X` is metrizable if and only if `X` is metrizable, and coincides
  homeomorphically with `MeasureTheory.ProbabilityMeasure X` when `X` is compact and metrizable.
* `Papers.arxiv_2509_23015.measureMap`,
  `Papers.arxiv_2509_23015.continuous_measureMap`,
  `Papers.arxiv_2509_23015.surjective_measureMap`: the pushforward map
  $\mathcal{M}(\pi) : \mathcal{M}(X) \to \mathcal{M}(Y)$ induced by a continuous map
  $\pi : X \to Y$, its functoriality and affinity, and its surjectivity when $\pi$ is surjective.

## Source correspondence

* `main.tex`, Section 1 (lines 90–98): definition of
  $\mathcal{M}(X)$, Banach–Alaoglu compactness and Hausdorff property, metrizability iff `X` is
  metrizable, and the continuous affine surjection $\mathcal{M}(\pi)$.
* `main.tex`, Section 2 (lines 162–163): Dirac map
  $\delta^{(X)} : X \to \mathcal{M}(X)$ and dense convex hull of Dirac measures.
* `main.tex`, Section 2, Lemma 2.2 (`\label{lem:milman}`,
  lines 175–178): `milman_extremePoints_subset_closure`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2509_23015

/-! ### Milman's converse to the Krein–Milman theorem -/

section Milman

private lemma eq_of_extremePoints_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {M : Set E} (hM_conv : Convex ℝ M) {x : E} (hx : x ∈ M.extremePoints ℝ)
    (s : Finset ι) {w : ι → ℝ} {c : ι → E} (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hc : ∀ i ∈ s, c i ∈ M) (hsum : ∑ i ∈ s, w i • c i = x) :
    ∀ i ∈ s, 0 < w i → c i = x := by
  classical
  induction s using Finset.induction generalizing w with
  | empty =>
    simp at hw1
  | insert j t hjt ih =>
    intro i hi hwi_pos
    have hcj : c j ∈ M := hc j (Finset.mem_insert_self j t)
    have hct : ∀ k ∈ t, c k ∈ M := fun k hk ↦ hc k (Finset.mem_insert_of_mem hk)
    have hwt0 : ∀ k ∈ t, 0 ≤ w k := fun k hk ↦ hw0 k (Finset.mem_insert_of_mem hk)
    have hwj0 : 0 ≤ w j := hw0 j (Finset.mem_insert_self j t)
    rw [Finset.sum_insert hjt] at hw1 hsum
    let r : ℝ := ∑ k ∈ t, w k
    change w j + r = 1 at hw1
    have hr0 : 0 ≤ r := Finset.sum_nonneg hwt0
    rcases eq_or_lt_of_le hwj0 with hwj_eq | hwj_pos
    · rw [← hwj_eq, zero_add] at hw1
      rw [← hwj_eq, zero_smul, zero_add] at hsum
      rcases Finset.mem_insert.mp hi with rfl | hit
      · linarith
      · exact ih hwt0 hw1 hct hsum i hit hwi_pos
    · rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
      · have hwt_zero : ∀ k ∈ t, w k = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hwt0).mp hr_eq.symm
        rw [← hr_eq, add_zero] at hw1
        rcases Finset.mem_insert.mp hi with rfl | hit
        · have hsum_t : ∑ k ∈ t, w k • c k = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by simp [hwt_zero k hk]
          rw [hw1, one_smul, hsum_t, add_zero] at hsum
          exact hsum
        · linarith [hwt_zero i hit]
      · let y : E := t.centerMass w c
        have hyM : y ∈ M := hM_conv.centerMass_mem hwt0 hr_pos hct
        have hseg : x ∈ openSegment ℝ (c j) y := by
          refine ⟨w j, r, hwj_pos, hr_pos, hw1, ?_⟩
          have hy_smul : r • y = ∑ k ∈ t, w k • c k := by
            dsimp only [y, r, Finset.centerMass]
            rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
          rw [hy_smul]
          exact hsum
        have hj_eq : c j = x ∧ y = x := (mem_extremePoints.mp hx).2 (c j) hcj y hyM hseg
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hj_eq.1
        · let w' : ι → ℝ := fun k ↦ r⁻¹ * w k
          have hw'0 : ∀ k ∈ t, 0 ≤ w' k :=
            fun k hk ↦ mul_nonneg (inv_nonneg.mpr hr0) (hwt0 k hk)
          have hw'1 : ∑ k ∈ t, w' k = 1 := by
            rw [← Finset.mul_sum, inv_mul_cancel₀ hr_pos.ne']
          have hsum' : ∑ k ∈ t, w' k • c k = x := by
            simpa [y, w', Finset.centerMass, Finset.smul_sum, smul_smul] using hj_eq.2
          exact ih hw'0 hw'1 hct hsum' i hit (mul_pos (inv_pos.mpr hr_pos) hwi_pos)

private lemma convexHull_iUnion_fintype_eq_image {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] {C : ι → Set E} (hC_conv : ∀ i, Convex ℝ (C i))
    (hC_ne : ∀ i, (C i).Nonempty) :
    convexHull ℝ (⋃ i, C i) =
      (fun p : (ι → ℝ) × (ι → E) ↦ ∑ i, p.1 i • p.2 i) ''
        ({w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} ×ˢ Set.univ.pi C) := by
  classical
  set S : Set (ι → ℝ) := {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  set P : Set (ι → E) := Set.univ.pi C
  set Φ : (ι → ℝ) × (ι → E) → E := fun p ↦ ∑ i, p.1 i • p.2 i
  refine Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ ?_
    · rintro x hx
      obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp hx
      choose c₀ hc₀ using hC_ne
      refine ⟨(Pi.single i₀ 1, Function.update c₀ i₀ x), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro i
        by_cases h : i = i₀ <;> simp [h]
      · simp
      · intro i _
        by_cases h : i = i₀
        · subst h; simpa using hxi₀
        · simpa [h] using hc₀ i
      · simp [Φ]
    · rintro _ ⟨⟨w₁, c₁⟩, ⟨⟨hw₁0, hw₁1⟩, hc₁⟩, rfl⟩ _ ⟨⟨w₂, c₂⟩, ⟨⟨hw₂0, hw₂1⟩, hc₂⟩, rfl⟩
        a b ha hb hab
      let w : ι → ℝ := fun i ↦ a * w₁ i + b * w₂ i
      have hw0 : ∀ i, 0 ≤ w i :=
        fun i ↦ add_nonneg (mul_nonneg ha (hw₁0 i)) (mul_nonneg hb (hw₂0 i))
      have hw1 : ∑ i, w i = 1 := by
        simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab]
      let c : ι → E := fun i ↦
        if w i = 0 then c₁ i else (a * w₁ i / w i) • c₁ i + (b * w₂ i / w i) • c₂ i
      have hc : c ∈ P := by
        intro i _
        dsimp only [c]
        split_ifs with hwi
        · exact hc₁ i trivial
        · have hwi_pos : 0 < w i := lt_of_le_of_ne (hw0 i) (Ne.symm hwi)
          refine (hC_conv i) (hc₁ i trivial) (hc₂ i trivial)
            (div_nonneg (mul_nonneg ha (hw₁0 i)) hwi_pos.le)
            (div_nonneg (mul_nonneg hb (hw₂0 i)) hwi_pos.le) ?_
          rw [← add_div, div_self hwi]
      refine ⟨(w, c), ⟨⟨hw0, hw1⟩, hc⟩, ?_⟩
      simp only [Φ, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]
      split_ifs with hwi
      · have ha0 : a * w₁ i = 0 := by
          linarith [mul_nonneg ha (hw₁0 i), mul_nonneg hb (hw₂0 i)]
        have hb0 : b * w₂ i = 0 := by
          linarith [mul_nonneg ha (hw₁0 i), mul_nonneg hb (hw₂0 i)]
        simp [hwi, smul_smul, ha0, hb0]
      · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hwi, mul_div_cancel₀ _ hwi,
          mul_smul, mul_smul]
  · rintro _ ⟨⟨w, c⟩, ⟨⟨hw0, hw1⟩, hc⟩, rfl⟩
    exact (convex_convexHull ℝ (⋃ i, C i)).sum_mem (fun i _ ↦ hw0 i) hw1
      fun i _ ↦ subset_convexHull ℝ _ (mem_iUnion.mpr ⟨i, hc i trivial⟩)

private lemma isCompact_convexHull_iUnion_fintype {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Finite ι]
    {C : ι → Set E} (hC_comp : ∀ i, IsCompact (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    (hC_ne : ∀ i, (C i).Nonempty) :
    IsCompact (convexHull ℝ (⋃ i, C i)) := by
  cases nonempty_fintype ι
  rw [convexHull_iUnion_fintype_eq_image hC_conv hC_ne]
  have hS_eq : {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} =
      Set.Icc (0 : ι → ℝ) 1 ∩ (fun w : ι → ℝ ↦ ∑ i, w i) ⁻¹' {1} := by
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Icc, Pi.zero_apply, Pi.one_apply, Pi.le_def,
      mem_preimage, mem_singleton_iff]
    refine ⟨fun ⟨hw0, hw1⟩ ↦ ⟨⟨hw0, fun i ↦ ?_⟩, hw1⟩, fun ⟨⟨hw0, _⟩, hw1⟩ ↦ ⟨hw0, hw1⟩⟩
    rw [← hw1]
    exact Finset.single_le_sum (fun j _ ↦ hw0 j) (Finset.mem_univ i)
  have hsum_w_cont : Continuous (fun w : ι → ℝ ↦ ∑ i, w i) := by
    classical
    refine (Finset.univ : Finset ι).induction_on ?_ ?_
    · simpa using continuous_const
    · intro i s hi ih
      convert (continuous_apply i).add ih using 1
      ext w
      exact Finset.sum_insert hi
  have hS_comp : IsCompact {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
    rw [hS_eq]
    exact isCompact_Icc.inter_right (isClosed_singleton.preimage hsum_w_cont)
  have hP_comp : IsCompact (Set.univ.pi C) := isCompact_univ_pi hC_comp
  have hΦ_cont : Continuous (fun p : (ι → ℝ) × (ι → E) ↦ ∑ i, p.1 i • p.2 i) := by
    classical
    refine (Finset.univ : Finset ι).induction_on ?_ ?_
    · simpa using continuous_const
    · intro i s hi ih
      have hi_cont : Continuous (fun p : (ι → ℝ) × (ι → E) ↦ p.1 i • p.2 i) :=
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
      convert hi_cont.add ih using 1
      ext p
      exact Finset.sum_insert hi
  exact (hS_comp.prod hP_comp).image hΦ_cont

/-- **Milman's Theorem** (converse to Krein–Milman): if `M` is a compact convex subset of a
locally convex Hausdorff topological vector space over `ℝ`, `A ⊆ M`, and `M` is the closed convex
hull of `A`, then every extreme point of `M` lies in `closure A`. -/
theorem milman_extremePoints_subset_closure {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {M A : Set E} (hM_comp : IsCompact M) (hM_conv : Convex ℝ M)
    (hAM : A ⊆ M) (hM_eq : M = closure (convexHull ℝ A)) :
    M.extremePoints ℝ ⊆ closure A := by
  classical
  have hclA_sub : closure A ⊆ M := closure_minimal hAM hM_comp.isClosed
  have hclA_comp : IsCompact (closure A) :=
    hM_comp.of_isClosed_subset isClosed_closure hclA_sub
  intro x hx
  by_contra hx_not
  have hU_nhds : (x + ·) ⁻¹' (closure A)ᶜ ∈ 𝓝 (0 : E) := by
    apply ContinuousAt.preimage_mem_nhds (continuous_const.add continuous_id).continuousAt
    simpa using isClosed_closure.isOpen_compl.mem_nhds hx_not
  obtain ⟨D, ⟨hD_nhds, hD_closed, hD_abs⟩, hDU⟩ :=
    (nhds_hasBasis_absConvex_closed ℝ E).mem_iff.mp hU_nhds
  have h0_int : (0 : E) ∈ interior D := mem_interior_iff_mem_nhds.mpr hD_nhds
  obtain ⟨t, ht_cover⟩ := hclA_comp.elim_finite_subcover
    (fun a : closure A ↦ (a.1 + ·) '' interior D)
    (fun a ↦ isOpenMap_add_left a.1 _ isOpen_interior)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, 0, h0_int, add_zero y⟩)
  let C : closure A → Set E := fun a ↦ ((a.1 + ·) '' D) ∩ M
  let F : Finset (closure A) := {a ∈ t | (C a).Nonempty}
  have hA_sub_F : A ⊆ ⋃ a : F, C a.1 := by
    intro y hyA
    have hy_cov := ht_cover (subset_closure hyA)
    simp only [mem_iUnion, exists_prop] at hy_cov
    obtain ⟨a, hat, d, hd_int, rfl⟩ := hy_cov
    have hyC : a.1 + d ∈ C a := ⟨⟨d, interior_subset hd_int, rfl⟩, hAM hyA⟩
    have haF : a ∈ F := Finset.mem_filter.mpr ⟨hat, ⟨a.1 + d, hyC⟩⟩
    exact mem_iUnion.mpr ⟨⟨a, haF⟩, hyC⟩
  have hC_comp : ∀ a : F, IsCompact (C a.1) := fun a ↦
    hM_comp.inter_left ((Homeomorph.addLeft a.1.1).isClosed_image.mpr hD_closed)
  have hC_conv : ∀ a : F, Convex ℝ (C a.1) := by
    intro a
    refine Convex.inter ?_ hM_conv
    rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩ u v hu hv huv
    refine ⟨u • d₁ + v • d₂, hD_abs.2 hd₁ hd₂ hu hv huv, ?_⟩
    dsimp only
    calc
      a.1.1 + (u • d₁ + v • d₂)
        = (u + v) • a.1.1 + (u • d₁ + v • d₂) := by rw [huv, one_smul]
      _ = u • (a.1.1 + d₁) + v • (a.1.1 + d₂) := by
            rw [add_smul, smul_add, smul_add, add_add_add_comm]
  have hC_ne : ∀ a : F, (C a.1).Nonempty := fun a ↦ (Finset.mem_filter.mp a.2).2
  have hK_comp : IsCompact (convexHull ℝ (⋃ a : F, C a.1)) :=
    isCompact_convexHull_iUnion_fintype hC_comp hC_conv hC_ne
  have hM_sub_K : M ⊆ convexHull ℝ (⋃ a : F, C a.1) := by
    rw [hM_eq]
    exact closure_minimal (convexHull_mono hA_sub_F) hK_comp.isClosed
  have hxK : x ∈ convexHull ℝ (⋃ a : F, C a.1) := hM_sub_K hx.1
  rw [convexHull_iUnion_fintype_eq_image hC_conv hC_ne] at hxK
  obtain ⟨⟨w, c⟩, ⟨⟨hw0, hw1⟩, hc⟩, hsum⟩ := hxK
  obtain ⟨a₀, _, hw_pos⟩ : ∃ a₀ ∈ (Finset.univ : Finset F), 0 < w a₀ := by
    by_contra! hle
    have : ∑ a : F, w a ≤ 0 := Finset.sum_nonpos hle
    linarith
  have hcM : ∀ a ∈ (Finset.univ : Finset F), c a ∈ M := fun a _ ↦ (hc a trivial).2
  have hca_eq : c a₀ = x :=
    eq_of_extremePoints_finset_sum hM_conv hx Finset.univ (fun a _ ↦ hw0 a) hw1 hcM hsum
      a₀ (Finset.mem_univ a₀) hw_pos
  have hx_in_trans : x ∈ (a₀.1.1 + ·) '' D := hca_eq ▸ (hc a₀ trivial).1
  obtain ⟨d, hdD, hd_eq⟩ := hx_in_trans
  have hneg_d : -d ∈ D := hD_abs.1.neg_mem_iff.mpr hdD
  have hx_not_cl : x + -d ∉ closure A := hDU hneg_d
  have hx_eq_a : x + -d = a₀.1.1 := by
    rw [← hd_eq, add_neg_cancel_right]
  exact hx_not_cl (hx_eq_a ▸ a₀.1.2)

end Milman

/-! ### The space of regular Borel probability measures -/

/-- A regular Borel probability measure on a topological measurable space `X`, modeling the space
$\mathcal{M}(X)$ of regular Borel probability measures. -/
@[ext]
structure RegularProbabilityMeasure (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  /-- The underlying Borel probability measure. -/
  toProbabilityMeasure : MeasureTheory.ProbabilityMeasure X
  /-- Regularity of the underlying Borel measure. -/
  regular' : (toProbabilityMeasure : MeasureTheory.Measure X).Regular

section BasicAPI

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The underlying `MeasureTheory.Measure X` of a `RegularProbabilityMeasure X`. -/
@[coe]
def RegularProbabilityMeasure.toMeasure (μ : RegularProbabilityMeasure X) :
    MeasureTheory.Measure X :=
  (μ.toProbabilityMeasure : MeasureTheory.Measure X)

/-- Coercion from `RegularProbabilityMeasure X` to `MeasureTheory.Measure X`. -/
instance : Coe (RegularProbabilityMeasure X) (MeasureTheory.Measure X) :=
  ⟨RegularProbabilityMeasure.toMeasure⟩

/-- Definitional unfolding of `RegularProbabilityMeasure.toMeasure`. -/
lemma RegularProbabilityMeasure.toMeasure_def (μ : RegularProbabilityMeasure X) :
    μ.toMeasure = (μ.toProbabilityMeasure : MeasureTheory.Measure X) := rfl

/-- Coercing `μ.toProbabilityMeasure` to `Measure X` yields `μ.toMeasure`. -/
@[simp, grind =]
lemma RegularProbabilityMeasure.coe_toProbabilityMeasure (μ : RegularProbabilityMeasure X) :
    (μ.toProbabilityMeasure : MeasureTheory.Measure X) = μ.toMeasure := rfl

/-- The underlying measure of a constructed `RegularProbabilityMeasure`. -/
@[simp, grind =]
lemma RegularProbabilityMeasure.toMeasure_mk (p : MeasureTheory.ProbabilityMeasure X)
    (hp : (p : MeasureTheory.Measure X).Regular) :
    (RegularProbabilityMeasure.mk p hp).toMeasure = (p : MeasureTheory.Measure X) := rfl

/-- The underlying measure of a `RegularProbabilityMeasure` is a probability measure. -/
instance RegularProbabilityMeasure.instIsProbabilityMeasure (μ : RegularProbabilityMeasure X) :
    IsProbabilityMeasure μ.toMeasure :=
  μ.toProbabilityMeasure.prop

/-- The underlying measure of a `RegularProbabilityMeasure` is regular. -/
instance RegularProbabilityMeasure.instRegularToMeasure (μ : RegularProbabilityMeasure X) :
    μ.toMeasure.Regular :=
  μ.regular'

/-- Any space admitting a regular probability measure is nonempty. -/
theorem RegularProbabilityMeasure.nonempty (μ : RegularProbabilityMeasure X) : Nonempty X :=
  μ.toProbabilityMeasure.nonempty

/-- The forgetful projection `toProbabilityMeasure` is injective. -/
theorem RegularProbabilityMeasure.toProbabilityMeasure_injective :
    Function.Injective (RegularProbabilityMeasure.toProbabilityMeasure (X := X)) :=
  fun _ _ h ↦ RegularProbabilityMeasure.ext h

/-- The coercion `toMeasure` to `MeasureTheory.Measure X` is injective. -/
theorem RegularProbabilityMeasure.toMeasure_injective :
    Function.Injective (RegularProbabilityMeasure.toMeasure (X := X)) :=
  ProbabilityMeasure.toMeasure_injective.comp
    RegularProbabilityMeasure.toProbabilityMeasure_injective

/-- Two regular probability measures are equal if and only if their underlying measures are
equal. -/
@[ext]
theorem RegularProbabilityMeasure.ext_measure {μ ν : RegularProbabilityMeasure X}
    (h : μ.toMeasure = ν.toMeasure) : μ = ν :=
  RegularProbabilityMeasure.toMeasure_injective h

/-- Equality of `toMeasure` characterizes equality in `RegularProbabilityMeasure X`. -/
@[simp, grind =]
theorem RegularProbabilityMeasure.toMeasure_inj {μ ν : RegularProbabilityMeasure X} :
    μ.toMeasure = ν.toMeasure ↔ μ = ν :=
  RegularProbabilityMeasure.toMeasure_injective.eq_iff

/-- Equality of `toProbabilityMeasure` characterizes equality in `RegularProbabilityMeasure X`. -/
@[simp, grind =]
theorem RegularProbabilityMeasure.toProbabilityMeasure_inj {μ ν : RegularProbabilityMeasure X} :
    μ.toProbabilityMeasure = ν.toProbabilityMeasure ↔ μ = ν :=
  RegularProbabilityMeasure.toProbabilityMeasure_injective.eq_iff

/-- The weak-star topology on `RegularProbabilityMeasure X`, induced from weak convergence on
`MeasureTheory.ProbabilityMeasure X`. -/
noncomputable instance RegularProbabilityMeasure.instTopologicalSpace [OpensMeasurableSpace X] :
    TopologicalSpace (RegularProbabilityMeasure X) :=
  TopologicalSpace.induced RegularProbabilityMeasure.toProbabilityMeasure inferInstance

/-- The inclusion of `RegularProbabilityMeasure X` into `ProbabilityMeasure X` is a topological
embedding. -/
theorem isEmbedding_toProbabilityMeasure [OpensMeasurableSpace X] :
    IsEmbedding (RegularProbabilityMeasure.toProbabilityMeasure (X := X)) :=
  ⟨⟨rfl⟩, RegularProbabilityMeasure.toProbabilityMeasure_injective⟩

/-- The forgetful map `toProbabilityMeasure` is continuous. -/
theorem continuous_toProbabilityMeasure [OpensMeasurableSpace X] :
    Continuous (RegularProbabilityMeasure.toProbabilityMeasure (X := X)) :=
  isEmbedding_toProbabilityMeasure.continuous

end BasicAPI

/-! ### Weak-star duality, the state simplex, and Banach–Alaoglu compactness -/

section WeakDualStateSimplex

private lemma integrable_continuousMap_of_isFiniteMeasure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : C(X, ℝ)) : Integrable f μ :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)

/-- Integration of continuous functions against `μ : RegularProbabilityMeasure X` as an element of
`WeakDual ℝ C(X, ℝ)`. -/
noncomputable def toWeakDual {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : RegularProbabilityMeasure X) :
    WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual <|
    LinearMap.mkContinuous
      { toFun f := ∫ x, f x ∂μ.toMeasure
        map_add' f g := by
          exact integral_add (integrable_continuousMap_of_isFiniteMeasure μ.toMeasure f)
            (integrable_continuousMap_of_isFiniteMeasure μ.toMeasure g)
        map_smul' c f := by exact integral_smul c f }
      1
      (fun f ↦ by
        calc
          ‖∫ x, f x ∂μ.toMeasure‖
            ≤ ∫ x, ‖f x‖ ∂μ.toMeasure := norm_integral_le_integral_norm f
          _ ≤ ∫ _, ‖f‖ ∂μ.toMeasure :=
            integral_mono (integrable_continuousMap_of_isFiniteMeasure μ.toMeasure f).norm
              (integrable_const ‖f‖) (fun x ↦ f.norm_coe_le_norm x)
          _ = 1 * ‖f‖ := by simp)

/-- Definitional unfolding of `toWeakDual` on continuous functions. -/
lemma toWeakDual_def {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : RegularProbabilityMeasure X) :
    ⇑(toWeakDual μ) = fun f : C(X, ℝ) ↦ ∫ x, f x ∂μ.toMeasure := rfl

/-- Evaluation of `toWeakDual μ` on `f : C(X, ℝ)` is the Bochner integral
`∫ x, f x ∂μ.toMeasure`. -/
@[simp, grind =]
theorem toWeakDual_apply {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : RegularProbabilityMeasure X) (f : C(X, ℝ)) :
    toWeakDual μ f = ∫ x, f x ∂μ.toMeasure := rfl

/-- Convergence in `RegularProbabilityMeasure X` on a compact space is equivalent to convergence of
integrals against all continuous functions `f : C(X, ℝ)`. -/
theorem tendsto_iff_forall_integral_continuousMap_tendsto {X ι : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι}
    {μs : ι → RegularProbabilityMeasure X} {μ : RegularProbabilityMeasure X} :
    Tendsto μs l (𝓝 μ) ↔
      ∀ f : C(X, ℝ),
        Tendsto (fun i ↦ ∫ x, f x ∂(μs i).toMeasure) l (𝓝 (∫ x, f x ∂μ.toMeasure)) := by
  rw [isEmbedding_toProbabilityMeasure.tendsto_nhds_iff,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  exact (ContinuousMap.equivBoundedOfCompact X ℝ).symm.forall_congr_left

/-- The map `toWeakDual : RegularProbabilityMeasure X → WeakDual ℝ C(X, ℝ)` is continuous. -/
theorem continuous_toWeakDual {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    Continuous (toWeakDual (X := X)) :=
  WeakDual.continuous_of_continuous_eval fun f ↦
    (ProbabilityMeasure.continuous_integral_continuousMap f).comp continuous_toProbabilityMeasure

/-- The map `toWeakDual` induces the topology of `RegularProbabilityMeasure X`. -/
theorem isInducing_toWeakDual {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    IsInducing (toWeakDual (X := X)) := by
  rw [isInducing_iff_nhds]
  intro μ
  refine le_antisymm (tendsto_iff_comap.mp (continuous_toWeakDual.tendsto μ)) ?_
  change Tendsto id (comap toWeakDual (𝓝 (toWeakDual μ))) (𝓝 μ)
  rw [tendsto_iff_forall_integral_continuousMap_tendsto]
  intro f
  have hcomap : Tendsto toWeakDual (comap toWeakDual (𝓝 (toWeakDual μ))) (𝓝 (toWeakDual μ)) :=
    tendsto_comap
  exact (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hcomap) f

/-- The simplex of positive normalized linear functionals (states) in `WeakDual ℝ C(X, ℝ)`. -/
def stateSimplex (X : Type*) [TopologicalSpace X] : Set (WeakDual ℝ C(X, ℝ)) :=
  {φ | φ 1 = 1 ∧ ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ φ f}

/-- Definitional unfolding of `stateSimplex X`. -/
lemma stateSimplex_def (X : Type*) [TopologicalSpace X] :
    stateSimplex X = {φ : WeakDual ℝ C(X, ℝ) | φ 1 = 1 ∧ ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ φ f} := rfl

/-- Membership criterion for `stateSimplex X`. -/
@[simp, grind =]
theorem mem_stateSimplex_iff {X : Type*} [TopologicalSpace X] (φ : WeakDual ℝ C(X, ℝ)) :
    φ ∈ stateSimplex X ↔ φ 1 = 1 ∧ ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ φ f := Iff.rfl

private lemma weakDual_add_apply {X : Type*} [TopologicalSpace X]
    (φ₁ φ₂ : WeakDual ℝ C(X, ℝ)) (f : C(X, ℝ)) :
    (φ₁ + φ₂) f = φ₁ f + φ₂ f := rfl

private lemma weakDual_smul_apply {X : Type*} [TopologicalSpace X]
    (c : ℝ) (φ : WeakDual ℝ C(X, ℝ)) (f : C(X, ℝ)) :
    (c • φ) f = c * φ f := rfl

private lemma weakDual_sum_apply {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (φ : ι → WeakDual ℝ C(X, ℝ)) (f : C(X, ℝ)) :
    (∑ i ∈ s, φ i) f = ∑ i ∈ s, φ i f := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, weakDual_add_apply, ih]

/-- The state simplex `stateSimplex X` is convex. -/
theorem convex_stateSimplex {X : Type*} [TopologicalSpace X] :
    Convex ℝ (stateSimplex X) := by
  rintro φ₁ ⟨h₁1, h₁pos⟩ φ₂ ⟨h₂1, h₂pos⟩ a b ha hb hab
  refine ⟨?_, fun f hf ↦ ?_⟩
  · rw [weakDual_add_apply, weakDual_smul_apply, weakDual_smul_apply, h₁1, h₂1, mul_one, mul_one,
      hab]
  · rw [weakDual_add_apply, weakDual_smul_apply, weakDual_smul_apply]
    exact add_nonneg (mul_nonneg ha (h₁pos f hf)) (mul_nonneg hb (h₂pos f hf))

/-- The state simplex `stateSimplex X` is closed in the weak-star topology. -/
theorem isClosed_stateSimplex {X : Type*} [TopologicalSpace X] :
    IsClosed (stateSimplex X) := by
  have hc1 : IsClosed {φ : WeakDual ℝ C(X, ℝ) | φ 1 = 1} :=
    isClosed_eq (WeakDual.eval_continuous 1) continuous_const
  have hc2 : IsClosed {φ : WeakDual ℝ C(X, ℝ) | ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ φ f} := by
    have heq : {φ : WeakDual ℝ C(X, ℝ) | ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ φ f} =
        ⋂ (f : C(X, ℝ)) (_ : 0 ≤ f), {φ : WeakDual ℝ C(X, ℝ) | 0 ≤ φ f} := by
      ext φ; simp
    rw [heq]
    exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (WeakDual.eval_continuous f)
  have heq_s : stateSimplex X = {φ : WeakDual ℝ C(X, ℝ) | φ 1 = 1} ∩
      {φ : WeakDual ℝ C(X, ℝ) | ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ φ f} := by
    ext φ; rfl
  rw [heq_s]
  exact hc1.inter hc2

/-- By the Banach–Alaoglu theorem, `stateSimplex X` is compact when `X` is compact. -/
theorem isCompact_stateSimplex {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    IsCompact (stateSimplex X) := by
  have hsub : stateSimplex X ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(X, ℝ)) 1 := by
    rintro φ ⟨hφ1, hφpos⟩
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    have hupper : 0 ≤ φ (‖f‖ • (1 : C(X, ℝ)) - f) :=
      hφpos _ fun x ↦ by
        simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.zero_apply, ContinuousMap.sub_apply,
          ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one, sub_nonneg]
        have hfx : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
        exact (le_abs_self (f x)).trans hfx
    have hlower : 0 ≤ φ (f + ‖f‖ • (1 : C(X, ℝ))) :=
      hφpos _ fun x ↦ by
        simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.zero_apply, ContinuousMap.add_apply,
          ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
        have hfx : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
        linarith [neg_le_of_abs_le hfx]
    have h1 : φ f ≤ ‖f‖ := by
      simp only [map_sub, map_smul, hφ1, smul_eq_mul, mul_one] at hupper
      linarith
    have h2 : -‖f‖ ≤ φ f := by
      simp only [map_add, map_smul, hφ1, smul_eq_mul, mul_one] at hlower
      linarith
    simpa [Real.norm_eq_abs, abs_le] using ⟨h2, h1⟩
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1).of_isClosed_subset
    isClosed_stateSimplex hsub

/-- Every regular probability measure maps into `stateSimplex X` under `toWeakDual`. -/
theorem toWeakDual_mem_stateSimplex {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : RegularProbabilityMeasure X) :
    toWeakDual μ ∈ stateSimplex X :=
  ⟨by simp, fun _ hf ↦ integral_nonneg hf⟩

section CompactT2Borel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X]

/-- On a compact Hausdorff Borel space, `toWeakDual` is injective by uniqueness in the
Riesz–Markov–Kakutani representation theorem. -/
theorem toWeakDual_injective : Function.Injective (toWeakDual (X := X)) := by
  intro μ ν h
  ext1
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  simpa using congr($h f.toContinuousMap)

/-- On a compact Hausdorff Borel space, `toWeakDual` is a topological embedding into
`WeakDual ℝ C(X, ℝ)`. -/
theorem isEmbedding_toWeakDual : IsEmbedding (toWeakDual (X := X)) :=
  ⟨isInducing_toWeakDual, toWeakDual_injective⟩

/-- By the Riesz–Markov–Kakutani theorem, the range of `toWeakDual` is `stateSimplex X`. -/
theorem range_toWeakDual_eq_stateSimplex :
    Set.range (toWeakDual (X := X)) = stateSimplex X := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨μ, rfl⟩
    exact toWeakDual_mem_stateSimplex μ
  · rintro φ ⟨hφ1, hφpos⟩
    obtain ⟨ν, hprob, hreg, hν⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div
      (WeakDual.toStrongDual φ).toLinearMap (by simp [hφ1]) (fun f hf ↦ hφpos f hf)
    refine ⟨⟨⟨ν, hprob⟩, hreg⟩, DFunLike.ext _ _ fun f ↦ ?_⟩
    change ∫ x, f x ∂ν = φ f
    simpa [hφ1] using hν f

/-- On a compact Hausdorff Borel space, `toWeakDual` is a closed embedding into
`WeakDual ℝ C(X, ℝ)`. -/
theorem isClosedEmbedding_toWeakDual : IsClosedEmbedding (toWeakDual (X := X)) :=
  ⟨isEmbedding_toWeakDual, by
    rw [range_toWeakDual_eq_stateSimplex]
    exact isClosed_stateSimplex⟩

/-- The space `RegularProbabilityMeasure X` of regular Borel probability measures on a compact
Hausdorff space `X` is Hausdorff. -/
instance instT2SpaceRegularProbabilityMeasure : T2Space (RegularProbabilityMeasure X) :=
  isEmbedding_toWeakDual.t2Space

/-- By Banach–Alaoglu and Riesz–Markov–Kakutani, `RegularProbabilityMeasure X` is compact when
`X` is a compact Hausdorff space. -/
instance instCompactSpaceRegularProbabilityMeasure : CompactSpace (RegularProbabilityMeasure X) :=
  ⟨by
    rw [isEmbedding_toWeakDual.isCompact_iff, image_univ, range_toWeakDual_eq_stateSimplex]
    exact isCompact_stateSimplex⟩

end CompactT2Borel

end WeakDualStateSimplex

/-! ### Dirac embedding -/

section Dirac

/-- The Dirac probability measure $\delta_x$ as a `RegularProbabilityMeasure X` on a Hausdorff
Borel space `X`. -/
noncomputable def diracProbMeasure {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (x : X) : RegularProbabilityMeasure X where
  toProbabilityMeasure := ⟨Measure.dirac x, inferInstance⟩
  regular' := by
    change (Measure.dirac x).Regular
    infer_instance

/-- Definitional unfolding of `diracProbMeasure` via its underlying measure. -/
lemma diracProbMeasure_def {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (x : X) :
    (diracProbMeasure x).toMeasure = Measure.dirac x := rfl

/-- The underlying measure of `diracProbMeasure x` is `Measure.dirac x`. -/
@[simp, grind =]
theorem toMeasure_diracProbMeasure {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (x : X) :
    (diracProbMeasure x).toMeasure = Measure.dirac x := rfl

/-- Evaluating `toWeakDual (diracProbMeasure x)` on `f : C(X, ℝ)` gives `f x`. -/
@[grind =]
theorem toWeakDual_diracProbMeasure {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (x : X) (f : C(X, ℝ)) :
    toWeakDual (diracProbMeasure x) f = f x := by
  simp [toWeakDual_apply]

/-- The topological support of `diracProbMeasure x` on a Hausdorff Borel space is `{x}`. -/
@[grind =]
theorem support_diracProbMeasure {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (x : X) :
    (diracProbMeasure x).toMeasure.support = {x} := by
  refine Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed isClosed_singleton ?_
    rw [mem_ae_iff, toMeasure_diracProbMeasure,
      Measure.dirac_apply' x isClosed_singleton.isOpen_compl.measurableSet]
    simp
  · rw [singleton_subset_iff, Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
    have hV1 : Measure.dirac x V = 1 := by
      rw [Measure.dirac_apply' x hVopen.measurableSet, indicator_of_mem hxV, Pi.one_apply]
    exact zero_lt_one.trans_le (hV1 ▸ measure_mono hVU)

/-- The Dirac map `diracProbMeasure : X → RegularProbabilityMeasure X` is continuous. -/
theorem continuous_diracProbMeasure {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] :
    Continuous (diracProbMeasure (X := X)) := by
  rw [isEmbedding_toProbabilityMeasure.continuous_iff,
    ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  simpa using f.continuous

/-- The Dirac map `diracProbMeasure : X → RegularProbabilityMeasure X` is injective on any
Hausdorff Borel space. -/
theorem diracProbMeasure_injective {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] :
    Function.Injective (diracProbMeasure (X := X)) := by
  intro x y h
  have hm : Measure.dirac x ({x} : Set X) = Measure.dirac y ({x} : Set X) :=
    congr($(congrArg RegularProbabilityMeasure.toMeasure h) {x})
  rw [Measure.dirac_apply' x isClosed_singleton.measurableSet,
    Measure.dirac_apply' y isClosed_singleton.measurableSet] at hm
  by_contra hne
  have hxy : y ∉ ({x} : Set X) := fun hy ↦ hne (mem_singleton_iff.mp hy).symm
  simp [hxy] at hm

/-- On a compact Hausdorff Borel space, `diracProbMeasure` is a closed embedding. -/
theorem isClosedEmbedding_diracProbMeasure {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] :
    IsClosedEmbedding (diracProbMeasure (X := X)) :=
  continuous_diracProbMeasure.isClosedEmbedding diracProbMeasure_injective

/-- An inhabited Hausdorff Borel space has a canonical `RegularProbabilityMeasure` given by the
Dirac measure at `default`. -/
noncomputable instance instInhabitedRegularProbabilityMeasure {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [Inhabited X] :
    Inhabited (RegularProbabilityMeasure X) :=
  ⟨diracProbMeasure default⟩

/-- `RegularProbabilityMeasure X` is nonempty whenever the Hausdorff Borel space `X` is
nonempty. -/
instance instNonemptyRegularProbabilityMeasure {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] :
    Nonempty (RegularProbabilityMeasure X) :=
  Nonempty.map diracProbMeasure ‹Nonempty X›

/-- `RegularProbabilityMeasure X` is nontrivial whenever the Hausdorff Borel space `X` is
nontrivial. -/
instance instNontrivialRegularProbabilityMeasure {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [Nontrivial X] :
    Nontrivial (RegularProbabilityMeasure X) :=
  diracProbMeasure_injective.nontrivial

end Dirac

/-! ### Normalized restrictions, convex combinations, extreme points, and dense Dirac hulls -/

section ConvexAndExtreme

/-- Normalized restriction of `μ : RegularProbabilityMeasure X` to a subset `B` of nonzero
measure. -/
noncomputable def restrictProbMeasure {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : RegularProbabilityMeasure X) (B : Set X)
    (hB : μ.toMeasure B ≠ 0) : RegularProbabilityMeasure X where
  toProbabilityMeasure :=
    ⟨(μ.toMeasure B)⁻¹ • μ.toMeasure.restrict B, by
      refine ⟨?_⟩
      simp [ENNReal.inv_mul_cancel hB (measure_ne_top μ.toMeasure B)]⟩
  regular' := by
    change ((μ.toMeasure B)⁻¹ • μ.toMeasure.restrict B).Regular
    have hreg : (μ.toMeasure.restrict B).Regular :=
      Measure.Regular.restrict_of_measure_ne_top (measure_ne_top μ.toMeasure B)
    exact Measure.Regular.smul (ENNReal.inv_ne_top.mpr hB)

/-- Underlying measure of `restrictProbMeasure μ B hB`. -/
@[simp, grind =]
theorem toMeasure_restrictProbMeasure {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : RegularProbabilityMeasure X) (B : Set X)
    (hB : μ.toMeasure B ≠ 0) :
    (restrictProbMeasure μ B hB).toMeasure = (μ.toMeasure B)⁻¹ • μ.toMeasure.restrict B := rfl

private lemma finset_sum_measure_apply {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (ν : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, add_apply, ih]

private lemma integral_finset_sum_measure {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (s : Finset ι) (ν : ι → Measure X)
    [∀ i, IsFiniteMeasure (ν i)] (f : C(X, ℝ)) :
    ∫ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hfin : IsFiniteMeasure (∑ i ∈ t, ν i) := by
      refine ⟨?_⟩
      rw [finset_sum_measure_apply]
      exact ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top (ν i) univ
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      integral_add_measure (integrable_continuousMap_of_isFiniteMeasure (ν a) f)
        (integrable_continuousMap_of_isFiniteMeasure (∑ i ∈ t, ν i) f),
      ih]

/-- Finite convex combination $\sum_{i \in s} w_i \mu_i$ of regular Borel probability measures on a
Hausdorff Borel space `X`. -/
noncomputable def finsetConvexComb {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (s : Finset ι) (w : ι → ℝ≥0) (hw : ∑ i ∈ s, w i = 1)
    (μ : ι → RegularProbabilityMeasure X) : RegularProbabilityMeasure X where
  toProbabilityMeasure :=
    ⟨∑ i ∈ s, (w i : ℝ≥0∞) • (μ i).toMeasure, by
      refine ⟨?_⟩
      rw [finset_sum_measure_apply]
      simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact_mod_cast hw⟩
  regular' := by
    change (∑ i ∈ s, (w i : ℝ≥0∞) • (μ i).toMeasure).Regular
    have hprob : IsProbabilityMeasure (∑ i ∈ s, (w i : ℝ≥0∞) • (μ i).toMeasure) := by
      refine ⟨?_⟩
      rw [finset_sum_measure_apply]
      simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact_mod_cast hw
    have hinner : ∀ i, ((w i : ℝ≥0∞) • (μ i).toMeasure).InnerRegular := fun i ↦ inferInstance
    have hsum_inner : (∑ i ∈ s, (w i : ℝ≥0∞) • (μ i).toMeasure).InnerRegular := inferInstance
    infer_instance

/-- Definitional characterization of the underlying measure of `finsetConvexComb`. -/
lemma finsetConvexComb_def {X ι : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (s : Finset ι) (w : ι → ℝ≥0) (hw : ∑ i ∈ s, w i = 1)
    (μ : ι → RegularProbabilityMeasure X) :
    (finsetConvexComb s w hw μ).toMeasure = ∑ i ∈ s, (w i : ℝ≥0∞) • (μ i).toMeasure := rfl

/-- Underlying measure of `finsetConvexComb s w hw μ`. -/
@[simp, grind =]
theorem toMeasure_finsetConvexComb {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (s : Finset ι) (w : ι → ℝ≥0) (hw : ∑ i ∈ s, w i = 1)
    (μ : ι → RegularProbabilityMeasure X) :
    (finsetConvexComb s w hw μ).toMeasure = ∑ i ∈ s, (w i : ℝ≥0∞) • (μ i).toMeasure := rfl

/-- Set evaluation of `finsetConvexComb s w hw μ`. -/
theorem finsetConvexComb_apply {X ι : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (s : Finset ι) (w : ι → ℝ≥0) (hw : ∑ i ∈ s, w i = 1)
    (μ : ι → RegularProbabilityMeasure X) (A : Set X) :
    (finsetConvexComb s w hw μ).toMeasure A = ∑ i ∈ s, (w i : ℝ≥0∞) * (μ i).toMeasure A := by
  rw [toMeasure_finsetConvexComb, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Integral of a continuous function against `finsetConvexComb s w hw μ`. -/
theorem integral_finsetConvexComb {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (s : Finset ι) (w : ι → ℝ≥0) (hw : ∑ i ∈ s, w i = 1)
    (μ : ι → RegularProbabilityMeasure X) (f : C(X, ℝ)) :
    ∫ x, f x ∂(finsetConvexComb s w hw μ).toMeasure =
      ∑ i ∈ s, (w i : ℝ) * ∫ x, f x ∂(μ i).toMeasure := by
  have hfin : ∀ i, IsFiniteMeasure ((w i : ℝ≥0∞) • (μ i).toMeasure) := fun i ↦ by
    change IsFiniteMeasure (w i • (μ i).toMeasure)
    infer_instance
  rw [toMeasure_finsetConvexComb, integral_finset_sum_measure s _ f]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]

/-- `toWeakDual` preserves finite convex combinations of regular probability measures. -/
@[simp, grind =]
theorem toWeakDual_finsetConvexComb {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (s : Finset ι) (w : ι → ℝ≥0) (hw : ∑ i ∈ s, w i = 1)
    (μ : ι → RegularProbabilityMeasure X) :
    toWeakDual (finsetConvexComb s w hw μ) = ∑ i ∈ s, (w i : ℝ) • toWeakDual (μ i) := by
  refine DFunLike.ext _ _ fun f ↦ ?_
  rw [toWeakDual_apply, integral_finsetConvexComb, weakDual_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weakDual_smul_apply, toWeakDual_apply]

/-- The extreme points of `stateSimplex X` are precisely the weak-star functionals induced by Dirac
probability measures on `X`. -/
theorem extremePoints_stateSimplex_eq_range_dirac {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] :
    (stateSimplex X).extremePoints ℝ = Set.range (toWeakDual ∘ diracProbMeasure (X := X)) := by
  refine Subset.antisymm ?_ ?_
  · intro φ hφ
    have hφ_mem : φ ∈ Set.range (toWeakDual (X := X)) := by
      rw [range_toWeakDual_eq_stateSimplex]
      exact hφ.1
    obtain ⟨μ, rfl⟩ := hφ_mem
    have hsupp_compl : μ.toMeasure μ.toMeasure.supportᶜ = 0 :=
      Measure.measure_compl_support_of_regular
    have hsupp_ne : μ.toMeasure.support.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty, compl_empty, measure_univ] at hsupp_compl
      exact one_ne_zero hsupp_compl
    obtain ⟨x, hx⟩ := hsupp_ne
    have hsupp_sub : μ.toMeasure.support ⊆ {x} := by
      intro y hy
      rw [mem_singleton_iff]
      by_contra hyx
      obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation (Ne.symm hyx)
      have hμU_pos : 0 < μ.toMeasure U :=
        (Measure.mem_support_iff_forall x).mp hx U (hU.mem_nhds hxU)
      have hμV_pos : 0 < μ.toMeasure V :=
        (Measure.mem_support_iff_forall y).mp hy V (hV.mem_nhds hyV)
      have hV_sub_Uc : V ⊆ Uᶜ := hUV.subset_compl_left
      have hμUc_pos : 0 < μ.toMeasure Uᶜ := hμV_pos.trans_le (measure_mono hV_sub_Uc)
      let μ₁ := restrictProbMeasure μ U hμU_pos.ne'
      let μ₂ := restrictProbMeasure μ Uᶜ hμUc_pos.ne'
      have hμ₁_U : μ₁.toMeasure U = 1 := by
        simp [μ₁, Measure.restrict_apply hU.measurableSet,
          ENNReal.inv_mul_cancel hμU_pos.ne' (measure_ne_top μ.toMeasure U)]
      have hμ₂_U : μ₂.toMeasure U = 0 := by
        simp [μ₂, Measure.restrict_apply hU.measurableSet]
      have hne_12 : toWeakDual μ₁ ≠ toWeakDual μ₂ := fun heq ↦ by
        have hm := congrArg RegularProbabilityMeasure.toMeasure (toWeakDual_injective heq)
        have h10 : (1 : ℝ≥0∞) = 0 := by
          calc
            (1 : ℝ≥0∞) = μ₁.toMeasure U := hμ₁_U.symm
            _ = μ₂.toMeasure U := congr($hm U)
            _ = 0 := hμ₂_U
        exact one_ne_zero h10
      let p : ℝ := (μ.toMeasure U).toReal
      let q : ℝ := (μ.toMeasure Uᶜ).toReal
      have hp_pos : 0 < p :=
        ENNReal.toReal_pos hμU_pos.ne' (measure_ne_top μ.toMeasure U)
      have hq_pos : 0 < q :=
        ENNReal.toReal_pos hμUc_pos.ne' (measure_ne_top μ.toMeasure Uᶜ)
      have hpq_enn : μ.toMeasure U + μ.toMeasure Uᶜ = 1 := by
        simpa using measure_add_measure_compl (μ := μ.toMeasure) hU.measurableSet
      have hpq : p + q = 1 := by
        rw [← ENNReal.toReal_add (measure_ne_top μ.toMeasure U) (measure_ne_top μ.toMeasure Uᶜ),
          hpq_enn, ENNReal.toReal_one]
      have hdecomp : μ.toMeasure =
          μ.toMeasure U • μ₁.toMeasure + μ.toMeasure Uᶜ • μ₂.toMeasure := by
        have h1 : μ.toMeasure U • μ₁.toMeasure = μ.toMeasure.restrict U := by
          simp [μ₁, smul_smul, ENNReal.mul_inv_cancel hμU_pos.ne' (measure_ne_top μ.toMeasure U)]
        have h2 : μ.toMeasure Uᶜ • μ₂.toMeasure = μ.toMeasure.restrict Uᶜ := by
          simp [μ₂, smul_smul,
            ENNReal.mul_inv_cancel hμUc_pos.ne' (measure_ne_top μ.toMeasure Uᶜ)]
        rw [h1, h2, Measure.restrict_add_restrict_compl hU.measurableSet]
      have hseg : toWeakDual μ ∈ openSegment ℝ (toWeakDual μ₁) (toWeakDual μ₂) := by
        refine ⟨p, q, hp_pos, hq_pos, hpq, DFunLike.ext _ _ fun f ↦ ?_⟩
        have hf1 : Integrable f (μ.toMeasure U • μ₁.toMeasure) := by
          have : IsFiniteMeasure (μ.toMeasure U • μ₁.toMeasure) := ⟨by simp⟩
          exact integrable_continuousMap_of_isFiniteMeasure _ f
        have hf2 : Integrable f (μ.toMeasure Uᶜ • μ₂.toMeasure) := by
          have : IsFiniteMeasure (μ.toMeasure Uᶜ • μ₂.toMeasure) := ⟨by simp⟩
          exact integrable_continuousMap_of_isFiniteMeasure _ f
        rw [weakDual_add_apply, weakDual_smul_apply, weakDual_smul_apply, toWeakDual_apply,
          toWeakDual_apply, toWeakDual_apply]
        conv_rhs => rw [hdecomp]
        rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure]
        rfl
      have hex := (mem_extremePoints.mp hφ).2
        (toWeakDual μ₁) (toWeakDual_mem_stateSimplex μ₁)
        (toWeakDual μ₂) (toWeakDual_mem_stateSimplex μ₂) hseg
      exact hne_12 (hex.1.trans hex.2.symm)
    have hcompl_x : μ.toMeasure {x}ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsupp_sub) hsupp_compl
    have hμ_eq_dirac : μ = diracProbMeasure x := by
      ext1
      refine Measure.ext fun A hA ↦ ?_
      by_cases hxA : x ∈ A
      · have hAc : μ.toMeasure Aᶜ = 0 :=
          measure_mono_null (compl_subset_compl.mpr (singleton_subset_iff.mpr hxA)) hcompl_x
        have hA1 : μ.toMeasure A = 1 := by
          have hadd := measure_add_measure_compl (μ := μ.toMeasure) hA
          simpa [hAc] using hadd
        rw [hA1, toMeasure_diracProbMeasure, Measure.dirac_apply' x hA, indicator_of_mem hxA,
          Pi.one_apply]
      · have hA0 : μ.toMeasure A = 0 :=
          measure_mono_null (subset_compl_singleton_iff.mpr hxA) hcompl_x
        rw [hA0, toMeasure_diracProbMeasure, Measure.dirac_apply' x hA, indicator_of_notMem hxA]
    exact ⟨x, by simp [hμ_eq_dirac]⟩
  · rintro _ ⟨x, rfl⟩
    rw [Function.comp_apply, mem_extremePoints_iff_left]
    refine ⟨toWeakDual_mem_stateSimplex (diracProbMeasure x), ?_⟩
    rintro φ₁ ⟨hφ₁1, hφ₁pos⟩ φ₂ ⟨_, hφ₂pos⟩ ⟨a, b, ha, hb, _, hab⟩
    refine DFunLike.ext _ _ fun f ↦ ?_
    let g : C(X, ℝ) := ⟨fun y ↦ |f y - f x|, (f.continuous.sub continuous_const).abs⟩
    have hg0 : (0 : C(X, ℝ)) ≤ g := fun y ↦ abs_nonneg _
    have hgx : g x = 0 := by simp [g]
    have h1g : 0 ≤ φ₁ g := hφ₁pos g hg0
    have h2g : 0 ≤ φ₂ g := hφ₂pos g hg0
    have hab_g : a * φ₁ g + b * φ₂ g = 0 := by
      have h_eval := congr($hab g)
      rw [weakDual_add_apply, weakDual_smul_apply, weakDual_smul_apply,
        toWeakDual_diracProbMeasure, hgx] at h_eval
      exact h_eval
    have hφ₁g : φ₁ g = 0 := by nlinarith
    have h_up : 0 ≤ φ₁ (g - (f - f x • (1 : C(X, ℝ)))) :=
      hφ₁pos _ fun y ↦ by
        simp only [g, ContinuousMap.toFun_eq_coe, ContinuousMap.zero_apply,
          ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          ContinuousMap.coe_mk, smul_eq_mul, mul_one, sub_nonneg]
        exact le_abs_self (f y - f x)
    have h_lo : 0 ≤ φ₁ ((f - f x • (1 : C(X, ℝ))) + g) :=
      hφ₁pos _ fun y ↦ by
        simp only [g, ContinuousMap.toFun_eq_coe, ContinuousMap.zero_apply,
          ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
          ContinuousMap.one_apply, ContinuousMap.coe_mk, smul_eq_mul, mul_one]
        linarith [neg_abs_le (f y - f x)]
    simp only [map_sub, map_add, map_smul, hφ₁1, hφ₁g, smul_eq_mul, mul_one] at h_up h_lo
    simp only [toWeakDual_diracProbMeasure]
    linarith

/-- By the Krein–Milman theorem, `stateSimplex X` is the weak-star closed convex hull of the Dirac
evaluations. -/
theorem closure_convexHull_dirac_eq_stateSimplex {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] :
    closure (convexHull ℝ (Set.range (toWeakDual ∘ diracProbMeasure (X := X)))) =
      stateSimplex X := by
  rw [← extremePoints_stateSimplex_eq_range_dirac]
  exact closure_convexHull_extremePoints isCompact_stateSimplex convex_stateSimplex

/-- The convex hull $c\delta(S)$ in `RegularProbabilityMeasure X` of the Dirac measures supported on
a subset `S ⊆ X`, pulled back from `WeakDual ℝ C(X, ℝ)`. -/
noncomputable def diracConvexHull {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (S : Set X) : Set (RegularProbabilityMeasure X) :=
  toWeakDual ⁻¹' convexHull ℝ ((toWeakDual ∘ diracProbMeasure) '' S)

/-- Definitional unfolding of `diracConvexHull S`. -/
lemma diracConvexHull_def {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (S : Set X) :
    diracConvexHull S = toWeakDual ⁻¹' convexHull ℝ ((toWeakDual ∘ diracProbMeasure) '' S) := rfl

/-- Membership in `diracConvexHull S` in terms of `toWeakDual`. -/
@[simp, grind =]
theorem mem_diracConvexHull_weakDual_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {S : Set X} {μ : RegularProbabilityMeasure X} :
    μ ∈ diracConvexHull S ↔
      toWeakDual μ ∈ convexHull ℝ ((toWeakDual ∘ diracProbMeasure) '' S) := Iff.rfl

/-- For `x ∈ S`, `diracProbMeasure x` belongs to `diracConvexHull S`. -/
theorem diracProbMeasure_mem_diracConvexHull {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {S : Set X} {x : X} (hx : x ∈ S) :
    diracProbMeasure x ∈ diracConvexHull S :=
  subset_convexHull ℝ _ (mem_image_of_mem (toWeakDual ∘ diracProbMeasure) hx)

/-- Image of `diracConvexHull S` under `toWeakDual`. -/
theorem image_toWeakDual_diracConvexHull {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] (S : Set X) :
    toWeakDual '' diracConvexHull S = convexHull ℝ ((toWeakDual ∘ diracProbMeasure) '' S) := by
  apply image_preimage_eq_of_subset
  rw [range_toWeakDual_eq_stateSimplex]
  refine convexHull_min ?_ convex_stateSimplex
  rintro _ ⟨x, _, rfl⟩
  exact toWeakDual_mem_stateSimplex (diracProbMeasure x)

/-- Explicit finite convex combination characterization of `diracConvexHull S`. -/
theorem mem_diracConvexHull_iff {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} {μ : RegularProbabilityMeasure X} :
    μ ∈ diracConvexHull S ↔
      ∃ (n : ℕ) (w : Fin n → ℝ≥0) (x : Fin n → X),
        (∑ i, w i = 1) ∧ (∀ i, x i ∈ S) ∧
          μ.toMeasure = ∑ i, (w i : ℝ≥0∞) • Measure.dirac (x i) := by
  rw [mem_diracConvexHull_weakDual_iff]
  constructor
  · intro h
    rw [mem_convexHull_iff_exists_fintype] at h
    obtain ⟨ι, hfin, w', z, hw'0, hw'1, hz, hsum⟩ := h
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let w : Fin (Fintype.card ι) → ℝ≥0 := fun i ↦ ⟨w' (e i), hw'0 (e i)⟩
    have hw1_real : ∑ i : Fin (Fintype.card ι), (w i : ℝ) = 1 := by
      change ∑ i, w' (e i) = 1
      rw [e.sum_comp, hw'1]
    have hw1 : ∑ i, w i = 1 := by exact_mod_cast hw1_real
    choose x hxS hxz using fun i ↦ hz (e i)
    let ν := finsetConvexComb Finset.univ w hw1 (fun i ↦ diracProbMeasure (x i))
    have hν_eq : toWeakDual ν = toWeakDual μ := by
      rw [toWeakDual_finsetConvexComb]
      calc
        ∑ i : Fin (Fintype.card ι), (w i : ℝ) • toWeakDual (diracProbMeasure (x i))
          = ∑ i : Fin (Fintype.card ι), w' (e i) • z (e i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← hxz i]; rfl
        _ = ∑ j : ι, w' j • z j := e.sum_comp (fun j ↦ w' j • z j)
        _ = toWeakDual μ := hsum
    have hνμ : ν = μ := toWeakDual_injective hν_eq
    refine ⟨Fintype.card ι, w, x, hw1, hxS, ?_⟩
    simpa [ν, toMeasure_finsetConvexComb] using
      congrArg RegularProbabilityMeasure.toMeasure hνμ.symm
  · rintro ⟨n, w, x, hw1, hxS, hμ_eq⟩
    have hμ_comb : μ = finsetConvexComb Finset.univ w hw1 (fun i ↦ diracProbMeasure (x i)) := by
      ext1
      simpa [toMeasure_finsetConvexComb] using hμ_eq
    rw [hμ_comb, toWeakDual_finsetConvexComb]
    have hw1_real : ∑ i : Fin n, (w i : ℝ) = 1 := by exact_mod_cast hw1
    exact mem_convexHull_of_exists_fintype (fun i : Fin n ↦ (w i : ℝ))
      (fun i ↦ toWeakDual (diracProbMeasure (x i))) (fun i ↦ (w i).coe_nonneg) hw1_real
      (fun i ↦ mem_image_of_mem (toWeakDual ∘ diracProbMeasure) (hxS i)) rfl

/-- If `S` is dense in `X`, then `diracConvexHull S` is dense in `RegularProbabilityMeasure X`. -/
theorem dense_diracConvexHull_of_dense {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {S : Set X} (hS : Dense S) :
    Dense (diracConvexHull S) := by
  let g : X → WeakDual ℝ C(X, ℝ) := toWeakDual ∘ diracProbMeasure
  have hg_cont : Continuous g := continuous_toWeakDual.comp continuous_diracProbMeasure
  have hrange_sub : Set.range g ⊆ closure (convexHull ℝ (g '' S)) := by
    calc
      Set.range g = g '' univ := image_univ.symm
      _ = g '' closure S := by rw [hS.closure_eq]
      _ ⊆ closure (g '' S) := image_closure_subset_closure_image hg_cont
      _ ⊆ closure (convexHull ℝ (g '' S)) := closure_mono (subset_convexHull ℝ _)
  have hstate_sub : stateSimplex X ⊆ closure (convexHull ℝ (g '' S)) := by
    rw [← closure_convexHull_dirac_eq_stateSimplex]
    exact closure_minimal
      (convexHull_min hrange_sub (convex_convexHull ℝ (g '' S)).closure) isClosed_closure
  intro μ
  rw [mem_closure_iff]
  intro U hU hμU
  obtain ⟨V, hVopen, rfl⟩ := isEmbedding_toWeakDual.isOpen_iff.mp hU
  have hμ_cl : toWeakDual μ ∈ closure (toWeakDual '' diracConvexHull S) := by
    rw [image_toWeakDual_diracConvexHull]
    exact hstate_sub (toWeakDual_mem_stateSimplex μ)
  obtain ⟨_, ⟨hφV, ν, hνH, rfl⟩⟩ := mem_closure_iff.mp hμ_cl V hVopen hμU
  exact ⟨ν, hφV, hνH⟩

/-- Finite convex combinations of Dirac probability measures are dense in
`RegularProbabilityMeasure X`. -/
theorem dense_diracConvexHull_univ {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] :
    Dense (diracConvexHull (Set.univ : Set X)) :=
  dense_diracConvexHull_of_dense dense_univ

end ConvexAndExtreme

/-! ### Metrizability of the space of regular probability measures -/

section Metrizability

/-- On a compact metrizable Borel space `X`, every Borel probability measure is regular, so
`RegularProbabilityMeasure X` is homeomorphic to `MeasureTheory.ProbabilityMeasure X`. -/
noncomputable def homeomorphProbabilityMeasure (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] :
    RegularProbabilityMeasure X ≃ₜ MeasureTheory.ProbabilityMeasure X where
  toFun := RegularProbabilityMeasure.toProbabilityMeasure
  invFun p := ⟨p, by infer_instance⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  continuous_toFun := by exact continuous_toProbabilityMeasure
  continuous_invFun := by
    rw [isEmbedding_toProbabilityMeasure.continuous_iff]
    exact continuous_id

/-- Forward application of `homeomorphProbabilityMeasure X`. -/
@[simp, grind =]
theorem homeomorphProbabilityMeasure_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] (μ : RegularProbabilityMeasure X) :
    homeomorphProbabilityMeasure X μ = μ.toProbabilityMeasure := rfl

/-- Underlying measure of `(homeomorphProbabilityMeasure X).symm p`. -/
@[simp, grind =]
theorem toMeasure_homeomorphProbabilityMeasure_symm {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (p : MeasureTheory.ProbabilityMeasure X) :
    ((homeomorphProbabilityMeasure X).symm p).toMeasure = (p : Measure X) := rfl

/-- On a compact Hausdorff Borel space `X`, `RegularProbabilityMeasure X` is metrizable if and only
if `X` is metrizable. -/
theorem metrizableSpace_regularProbabilityMeasure_iff (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] :
    MetrizableSpace (RegularProbabilityMeasure X) ↔ MetrizableSpace X :=
  ⟨fun _ ↦ isClosedEmbedding_diracProbMeasure.toIsEmbedding.metrizableSpace,
   fun _ ↦ isEmbedding_toProbabilityMeasure.metrizableSpace⟩

end Metrizability

/-! ### Pushforward of regular Borel probability measures -/

section MeasureMap

/-- The pushforward map $\mathcal{M}(\pi) : \mathcal{M}(X) \to \mathcal{M}(Y)$ sending a regular
Borel probability measure `μ` on a Borel space `X` to its pushforward along a continuous map
`π : X → Y` into a Hausdorff Borel space `Y`. -/
noncomputable def measureMap {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (π : X → Y) (hπ : Continuous π)
    (μ : RegularProbabilityMeasure X) : RegularProbabilityMeasure Y where
  toProbabilityMeasure := μ.toProbabilityMeasure.map π
  regular' := by
    change (μ.toMeasure.map π).Regular
    have hinner : (μ.toMeasure.map π).InnerRegularCompactLTTop :=
      Measure.InnerRegularCompactLTTop.map_of_continuous hπ
    have hprob : IsProbabilityMeasure (μ.toMeasure.map π) :=
      (μ.toProbabilityMeasure.map π).prop
    infer_instance

/-- Definitional characterization of `measureMap` via its underlying measure. -/
lemma measureMap_def {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (π : X → Y) (hπ : Continuous π) (μ : RegularProbabilityMeasure X) :
    (measureMap π hπ μ).toMeasure = μ.toMeasure.map π := rfl

/-- The underlying `Measure Y` of `measureMap π hπ μ` is `μ.toMeasure.map π`. -/
@[simp, grind =]
theorem toMeasure_measureMap {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (π : X → Y) (hπ : Continuous π)
    (μ : RegularProbabilityMeasure X) :
    (measureMap π hπ μ).toMeasure = μ.toMeasure.map π := rfl

/-- The underlying `ProbabilityMeasure Y` of `measureMap π hπ μ` is
`μ.toProbabilityMeasure.map π`. -/
@[simp, grind =]
theorem toProbabilityMeasure_measureMap {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (π : X → Y) (hπ : Continuous π)
    (μ : RegularProbabilityMeasure X) :
    (measureMap π hπ μ).toProbabilityMeasure = μ.toProbabilityMeasure.map π := rfl

/-- Evaluation of `(measureMap π hπ μ).toMeasure` on a measurable set `B ⊆ Y`. -/
theorem measureMap_apply {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (π : X → Y) (hπ : Continuous π) (μ : RegularProbabilityMeasure X) {B : Set Y}
    (hB : MeasurableSet B) :
    (measureMap π hπ μ).toMeasure B = μ.toMeasure (π ⁻¹' B) :=
  Measure.map_apply hπ.measurable hB

/-- Change-of-variables formula for integrating `f : C(Y, ℝ)` against `measureMap π hπ μ`. -/
theorem integral_measureMap {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] (π : X → Y) (hπ : Continuous π) (μ : RegularProbabilityMeasure X)
    (f : C(Y, ℝ)) :
    ∫ y, f y ∂(measureMap π hπ μ).toMeasure = ∫ x, f (π x) ∂μ.toMeasure :=
  integral_map hπ.measurable.aemeasurable f.continuous.aestronglyMeasurable

/-- Weak-star action of `measureMap π hπ μ` on `f : C(Y, ℝ)` pulls back by `⟨π, hπ⟩`. -/
@[grind =]
theorem toWeakDual_measureMap {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (π : X → Y) (hπ : Continuous π)
    (μ : RegularProbabilityMeasure X) (f : C(Y, ℝ)) :
    toWeakDual (measureMap π hπ μ) f = toWeakDual μ (f.comp ⟨π, hπ⟩) := by
  rw [toWeakDual_apply, toWeakDual_apply, integral_measureMap]
  rfl

/-- Pushforward along the identity map is the identity on `RegularProbabilityMeasure X`. -/
@[simp, grind =]
theorem measureMap_id {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : RegularProbabilityMeasure X) :
    measureMap (id : X → X) continuous_id μ = μ := by
  ext1
  simp

/-- Functoriality of `measureMap` under composition of continuous maps. -/
theorem measureMap_comp {X Y Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    {φ : X → Y} {ψ : Y → Z} (hφ : Continuous φ) (hψ : Continuous ψ)
    (μ : RegularProbabilityMeasure X) :
    measureMap (ψ ∘ φ) (hψ.comp hφ) μ = measureMap ψ hψ (measureMap φ hφ μ) := by
  ext1
  simp [Measure.map_map hψ.measurable hφ.measurable]

/-- Pushforward of a Dirac probability measure along `π` is the Dirac probability measure at
`π x`. -/
@[simp, grind =]
theorem measureMap_diracProbMeasure {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (π : X → Y) (hπ : Continuous π) (x : X) :
    measureMap π hπ (diracProbMeasure x) = diracProbMeasure (π x) := by
  ext1
  simp [Measure.map_dirac' hπ.measurable]

/-- `measureMap π hπ` is affine: it commutes with finite convex combinations. -/
theorem measureMap_finsetConvexComb {X Y ι : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (π : X → Y) (hπ : Continuous π) (s : Finset ι)
    (w : ι → ℝ≥0) (hw : ∑ i ∈ s, w i = 1) (μ : ι → RegularProbabilityMeasure X) :
    measureMap π hπ (finsetConvexComb s w hw μ) =
      finsetConvexComb s w hw (fun i ↦ measureMap π hπ (μ i)) := by
  ext1
  refine Measure.ext fun B hB ↦ ?_
  rw [toMeasure_measureMap, Measure.map_apply hπ.measurable hB, finsetConvexComb_apply,
    finsetConvexComb_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toMeasure_measureMap, Measure.map_apply hπ.measurable hB]

/-- Image of `diracConvexHull S` under `measureMap π hπ` equals `diracConvexHull (π '' S)`. -/
theorem image_measureMap_diracConvexHull {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (π : X → Y) (hπ : Continuous π) (S : Set X) :
    measureMap π hπ '' diracConvexHull S = diracConvexHull (π '' S) := by
  ext ν
  simp only [mem_image]
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    obtain ⟨n, w, x, hw1, hxS, hμ_eq⟩ := mem_diracConvexHull_iff.mp hμ
    have hμ_comb : μ = finsetConvexComb Finset.univ w hw1 (fun i ↦ diracProbMeasure (x i)) := by
      ext1
      simpa [toMeasure_finsetConvexComb] using hμ_eq
    rw [hμ_comb, measureMap_finsetConvexComb]
    refine mem_diracConvexHull_iff.mpr ⟨n, w, fun i ↦ π (x i), hw1,
      fun i ↦ mem_image_of_mem π (hxS i), ?_⟩
    simp [toMeasure_finsetConvexComb]
  · intro hν
    obtain ⟨n, w, y, hw1, hyS, hν_eq⟩ := mem_diracConvexHull_iff.mp hν
    choose x hxS hxy using fun i ↦ hyS i
    refine ⟨finsetConvexComb Finset.univ w hw1 (fun i ↦ diracProbMeasure (x i)),
      mem_diracConvexHull_iff.mpr ⟨n, w, x, hw1, hxS, by simp [toMeasure_finsetConvexComb]⟩, ?_⟩
    ext1
    simpa [measureMap_finsetConvexComb, toMeasure_finsetConvexComb, hxy] using hν_eq.symm

/-- The topological support of `measureMap π hπ μ` equals `π '' μ.toMeasure.support`. -/
theorem support_measureMap {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (π : X → Y) (hπ : Continuous π) (μ : RegularProbabilityMeasure X) :
    (measureMap π hπ μ).toMeasure.support = π '' μ.toMeasure.support := by
  refine Subset.antisymm ?_ ?_
  · have hcomp : IsCompact (π '' μ.toMeasure.support) :=
      Measure.isClosed_support.isCompact.image hπ
    refine Measure.support_subset_of_isClosed hcomp.isClosed ?_
    rw [mem_ae_iff, measureMap_apply π hπ μ hcomp.isClosed.isOpen_compl.measurableSet]
    have hsub : π ⁻¹' (π '' μ.toMeasure.support)ᶜ ⊆ μ.toMeasure.supportᶜ :=
      fun x hx hx_supp ↦ hx (mem_image_of_mem π hx_supp)
    exact measure_mono_null hsub Measure.measure_compl_support_of_regular
  · rintro _ ⟨x, hx, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro V hV
    obtain ⟨W, hWV, hWopen, hπxW⟩ := mem_nhds_iff.mp hV
    have hpos : 0 < μ.toMeasure (π ⁻¹' W) :=
      (Measure.mem_support_iff_forall x).mp hx (π ⁻¹' W) ((hWopen.preimage hπ).mem_nhds hπxW)
    rw [← measureMap_apply π hπ μ hWopen.measurableSet] at hpos
    exact hpos.trans_le (measure_mono hWV)

/-- The pushforward map `measureMap π hπ` is continuous. -/
theorem continuous_measureMap {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {π : X → Y} (hπ : Continuous π) :
    Continuous (measureMap π hπ) := by
  rw [isEmbedding_toProbabilityMeasure.continuous_iff]
  have heq : RegularProbabilityMeasure.toProbabilityMeasure ∘ measureMap π hπ =
      (fun p : ProbabilityMeasure X ↦ p.map π) ∘
        RegularProbabilityMeasure.toProbabilityMeasure := rfl
  rw [heq]
  exact (ProbabilityMeasure.continuous_map hπ).comp continuous_toProbabilityMeasure

/-- If `π : X → Y` is a continuous surjection between compact Hausdorff spaces, then the induced
pushforward map `measureMap π hπ_cont` is surjective. -/
theorem surjective_measureMap {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {π : X → Y} (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) :
    Function.Surjective (measureMap π hπ_cont) := by
  rw [← range_eq_univ, ← univ_subset_iff]
  have hclosed : IsClosed (Set.range (measureMap π hπ_cont)) :=
    (isCompact_range (continuous_measureMap hπ_cont)).isClosed
  have hdense_sub : diracConvexHull (Set.univ : Set Y) ⊆ Set.range (measureMap π hπ_cont) := by
    have himg : π '' (Set.univ : Set X) = Set.univ :=
      image_univ.trans hπ_surj.range_eq
    rw [← himg, ← image_measureMap_diracConvexHull π hπ_cont Set.univ]
    exact image_subset_range _ _
  calc
    (Set.univ : Set (RegularProbabilityMeasure Y))
      = closure (diracConvexHull (Set.univ : Set Y)) := dense_diracConvexHull_univ.closure_eq.symm
    _ ⊆ Set.range (measureMap π hπ_cont) := closure_minimal hdense_sub hclosed

end MeasureMap

end Papers.arxiv_2509_23015
