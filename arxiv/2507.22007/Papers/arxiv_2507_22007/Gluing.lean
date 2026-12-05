module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Vojtěch Kaluža, "Extending Bilipschitz Mappings between Separated Nets",
arXiv:2507.22007 (Annales Fennici Mathematici 51(1), 2026, 237-260,
DOI: 10.54330/afm.181562), https://arxiv.org/abs/2507.22007. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Gluing Lemmas for Bi-Lipschitz Mappings

This module establishes gluing principles for bi-Lipschitz mappings on finite-dimensional real
normed spaces using Brouwer's invariance of domain and line-segment intersections with topological
frontiers.

## Main declarations

- `Papers.arxiv_2507_22007.exists_mem_segment_inter_frontier`: any line segment joining a
  point of an open set `U` to a point outside `U` meets `frontier U` at a point achieving the
  additive distance identity.
- `Papers.arxiv_2507_22007.simple_gluing`: a map on a finite-dimensional real normed space
  that fixes (setwise) and is `(C, C)`-bi-Lipschitz on the complement of a pairwise disjoint open
  family and on the closure of each piece is globally `(C, C)`-bi-Lipschitz.
- `Papers.arxiv_2507_22007.gluing`: a map on the union of closures of a pairwise disjoint
  open family in a finite-dimensional real normed space that maps the open pieces to pairwise
  disjoint sets and is `(L, L)`-bi-Lipschitz on the union of frontiers and on each piece closure is
  `(L, L)`-bi-Lipschitz on the union of all piece closures.
- `Papers.arxiv_2507_22007.gluing_of_continuousOn`: variant of `gluing` assuming
  `(L, L)`-bi-Lipschitzness on each open piece and continuity on its closure.
- `Papers.arxiv_2507_22007.gluing_literal_counterexample`: counterexample in every
  dimension `d ≥ 1` showing that omitting continuity on piece closures (or bi-Lipschitzness on
  closures) allows a map satisfying all remaining hypotheses of `gluing` to fail to be injective on
  the union of closures.

## Source correspondence

- `ddim_p.tex` (`arXiv:2507.22007`):
  `\label{lemma:simple_gluing}` (`simple_gluing`),
  `\label{lemma:gluing}` (`gluing`, `gluing_of_continuousOn`, `gluing_literal_counterexample`).

## Formalization Notes

In `ddim_p.tex`, the literal statement
assumes that `G` is `L`-bi-Lipschitz on `⋃ i, frontier (A i)` and on each open set `A i`, without
assuming continuity (or `L`-bi-Lipschitzness) on `closure (A i)`. Without relating boundary values
to interior values, `G` can jump across `frontier (A i)` and even fail to be injective on
`⋃ i, closure (A i)`, as formalized in `gluing_literal_counterexample`. Adding the hypothesis that
`G` is `L`-bi-Lipschitz on each `closure (A i)` (or equivalently, continuous on each `closure (A i)`
by `BiLipschitzOnWith.closure`) repairs the statement and yields `gluing` and
`gluing_of_continuousOn`.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2507_22007

section SegmentFrontier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any line segment from a point `x` in an open subset `U` of a real normed space to a point
`y ∉ U` intersects `frontier U` at a point `z` satisfying `dist x z + dist z y = dist x y`. -/
theorem exists_mem_segment_inter_frontier {U : Set E} (hU : IsOpen U) {x y : E}
    (hx : x ∈ U) (hy : y ∉ U) :
    ∃ z ∈ segment ℝ x y ∩ frontier U, dist x z + dist z y = dist x y := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ := by fun_prop
  let S : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' Uᶜ
  have h1S : (1 : ℝ) ∈ S := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    simpa [γ] using hy
  have hS_ne : S.Nonempty := ⟨1, h1S⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (hU.isClosed_compl.preimage hγ_cont)
  set t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_ge : 0 ≤ t₀ := ht₀_mem.1.1
  have ht₀_le : t₀ ≤ 1 := ht₀_mem.1.2
  have ht₀_notU : γ t₀ ∉ U := ht₀_mem.2
  have ht₀_pos : 0 < t₀ := by
    rcases ht₀_ge.eq_or_lt with h0 | hpos
    · exfalso
      apply ht₀_notU
      simpa [γ, ← h0] using hx
    · exact hpos
  have ht₀_closure : γ t₀ ∈ closure U := by
    let a : ℕ → ℝ := fun n ↦ (1 - (1 : ℝ) / (n + 2 : ℝ)) * t₀
    have ha_tendsto : Tendsto a atTop (𝓝 t₀) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / ((n : ℝ) + 2)) * t₀) atTop
          (𝓝 ((1 - 0) * t₀)) := (tendsto_const_nhds.sub hdiv).mul_const t₀
      simpa [a] using h1
    have hγa_tendsto : Tendsto (fun n ↦ γ (a n)) atTop (𝓝 (γ t₀)) :=
      (hγ_cont.tendsto t₀).comp ha_tendsto
    refine mem_closure_of_tendsto hγa_tendsto (Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hfrac_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos one_pos hn_pos
    have hfrac_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hn_pos]
      linarith
    have ha_nonneg : 0 ≤ a n := by
      dsimp only [a]
      nlinarith
    have ha_lt : a n < t₀ := by
      dsimp only [a]
      nlinarith
    have ha_notS : a n ∉ S := notMem_of_lt_csInf ha_lt hS_bdd
    by_contra hnotU
    exact ha_notS ⟨⟨ha_nonneg, ha_lt.le.trans ht₀_le⟩, hnotU⟩
  refine ⟨γ t₀, ⟨⟨1 - t₀, t₀, by linarith, ht₀_ge, by ring, rfl⟩,
    ht₀_closure, by rwa [hU.interior_eq]⟩, ?_⟩
  have h1 : dist x (γ t₀) = t₀ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : x - γ t₀ = t₀ • (x - y) := by
      dsimp only [γ]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg ht₀_ge]
  have h2 : dist (γ t₀) y = (1 - t₀) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : γ t₀ - y = (1 - t₀) • (x - y) := by
      dsimp only [γ]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₀_le)]
  rw [h1, h2]
  ring

end SegmentFrontier

section TopologyHelpers

variable {E : Type*} [TopologicalSpace E]

/-- For a pairwise disjoint family of open sets `A i`, the closure of `A i` is disjoint from `A j`
whenever `i ≠ j`. -/
private lemma disjoint_closure_of_pairwise_disjoint {I : Type*} {A : I → Set E}
    (hopen : ∀ i, IsOpen (A i)) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    {i j : I} (hij : i ≠ j) : Disjoint (closure (A i)) (A j) :=
  (hdisj hij).closure_left (hopen j)

/-- For a pairwise disjoint family of open sets `A i`, each frontier `frontier (A i)` lies in the
complement of `⋃ k, A k`. -/
private lemma frontier_subset_compl_iUnion {I : Type*} {A : I → Set E}
    (hopen : ∀ i, IsOpen (A i)) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j)) (i : I) :
    frontier (A i) ⊆ (⋃ k, A k)ᶜ := by
  intro z hz hmem
  rw [mem_iUnion] at hmem
  obtain ⟨j, hj⟩ := hmem
  by_cases hij : i = j
  · subst hij
    exact hz.2 ((hopen i).interior_eq.symm ▸ hj)
  · exact Set.disjoint_left.mp (disjoint_closure_of_pairwise_disjoint hopen hdisj hij) hz.1 hj

end TopologyHelpers

section PiecewiseLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Piecewise Lipschitz gluing across the complement and closures of a pairwise disjoint open
family in a real normed space. -/
private lemma lipschitzWith_of_piecewise {I : Type*} {A : I → Set E}
    (hopen : ∀ i, IsOpen (A i)) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    {C : ℝ≥0} {f : E → E}
    (hcompl : LipschitzOnWith C f (⋃ i, A i)ᶜ)
    (hpiece : ∀ i, LipschitzOnWith C f (closure (A i))) :
    LipschitzWith C f := by
  set S : Set E := (⋃ i, A i)ᶜ
  have hS_A : ∀ {i : I} {x y : E}, x ∈ A i → y ∈ S → dist (f x) (f y) ≤ C * dist x y := by
    intro i x y hx hy
    have hy_not : y ∉ A i := fun h ↦ hy (mem_iUnion.mpr ⟨i, h⟩)
    obtain ⟨z, ⟨_, hz_fr⟩, hdist⟩ := exists_mem_segment_inter_frontier (hopen i) hx hy_not
    have hz_S : z ∈ S := frontier_subset_compl_iUnion hopen hdisj i hz_fr
    have h1 : dist (f x) (f z) ≤ C * dist x z :=
      (hpiece i).dist_le_mul x (subset_closure hx) z hz_fr.1
    have h2 : dist (f z) (f y) ≤ C * dist z y := hcompl.dist_le_mul z hz_S y hy
    calc
      dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
      _ ≤ C * dist x z + C * dist z y := add_le_add h1 h2
      _ = C * (dist x z + dist z y) := (mul_add _ _ _).symm
      _ = C * dist x y := by rw [hdist]
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · exact hcompl.dist_le_mul x hx y hy
  · rw [mem_compl_iff, not_not, mem_iUnion] at hy
    obtain ⟨j, hj⟩ := hy
    rw [dist_comm (f x) (f y), dist_comm x y]
    exact hS_A hj hx
  · rw [mem_compl_iff, not_not, mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    exact hS_A hi hy
  · rw [mem_compl_iff, not_not, mem_iUnion] at hx hy
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    by_cases hij : i = j
    · subst hij
      exact (hpiece i).dist_le_mul x (subset_closure hi) y (subset_closure hj)
    · have hy_not_i : y ∉ A i := Set.disjoint_right.mp (hdisj hij) hj
      obtain ⟨z₁, ⟨_, hz₁_fr⟩, hdist₁⟩ := exists_mem_segment_inter_frontier (hopen i) hi hy_not_i
      have hz₁_S : z₁ ∈ S := frontier_subset_compl_iUnion hopen hdisj i hz₁_fr
      have hz₁_not_j : z₁ ∉ A j := fun h ↦ hz₁_S (mem_iUnion.mpr ⟨j, h⟩)
      obtain ⟨z₂, ⟨_, hz₂_fr⟩, hdist₂⟩ :=
        exists_mem_segment_inter_frontier (hopen j) hj hz₁_not_j
      have hz₂_S : z₂ ∈ S := frontier_subset_compl_iUnion hopen hdisj j hz₂_fr
      have h1 : dist (f x) (f z₁) ≤ C * dist x z₁ :=
        (hpiece i).dist_le_mul x (subset_closure hi) z₁ hz₁_fr.1
      have h2 : dist (f z₁) (f z₂) ≤ C * dist z₁ z₂ := hcompl.dist_le_mul z₁ hz₁_S z₂ hz₂_S
      have h3 : dist (f z₂) (f y) ≤ C * dist z₂ y :=
        (hpiece j).dist_le_mul z₂ hz₂_fr.1 y (subset_closure hj)
      have hsum : dist x z₁ + dist z₁ z₂ + dist z₂ y = dist x y := by
        rw [dist_comm z₁ z₂, dist_comm z₂ y, add_assoc, add_comm (dist z₂ z₁) (dist y z₂),
          hdist₂, dist_comm y z₁, hdist₁]
      calc
        dist (f x) (f y) ≤ dist (f x) (f z₁) + dist (f z₁) (f z₂) + dist (f z₂) (f y) :=
          dist_triangle4 _ _ _ _
        _ ≤ C * dist x z₁ + C * dist z₁ z₂ + C * dist z₂ y :=
          add_le_add (add_le_add h1 h2) h3
        _ = C * (dist x z₁ + dist z₁ z₂ + dist z₂ y) := by ring
        _ = C * dist x y := by rw [hsum]

/-- Piecewise Lipschitz gluing on the union of closures of a pairwise disjoint open family in a
real normed space. -/
private lemma lipschitzOnWith_iUnion_closure {I : Type*} {A : I → Set E}
    (hopen : ∀ i, IsOpen (A i)) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    {L : ℝ≥0} {G : E → E}
    (hbdy : LipschitzOnWith L G (⋃ i, frontier (A i)))
    (hpiece : ∀ i, LipschitzOnWith L G (closure (A i))) :
    LipschitzOnWith L G (⋃ i, closure (A i)) := by
  have hA_fr : ∀ {i j : I} {x y : E}, i ≠ j → x ∈ A i → y ∈ frontier (A j) →
      dist (G x) (G y) ≤ L * dist x y := by
    intro i j x y hij hx hy
    have hy_not_i : y ∉ A i :=
      Set.disjoint_left.mp (disjoint_closure_of_pairwise_disjoint hopen hdisj hij.symm) hy.1
    obtain ⟨z, ⟨_, hz_fr⟩, hdist⟩ := exists_mem_segment_inter_frontier (hopen i) hx hy_not_i
    have h1 : dist (G x) (G z) ≤ L * dist x z :=
      (hpiece i).dist_le_mul x (subset_closure hx) z hz_fr.1
    have h2 : dist (G z) (G y) ≤ L * dist z y :=
      hbdy.dist_le_mul z (mem_iUnion.mpr ⟨i, hz_fr⟩) y (mem_iUnion.mpr ⟨j, hy⟩)
    calc
      dist (G x) (G y) ≤ dist (G x) (G z) + dist (G z) (G y) := dist_triangle _ _ _
      _ ≤ L * dist x z + L * dist z y := add_le_add h1 h2
      _ = L * (dist x z + dist z y) := (mul_add _ _ _).symm
      _ = L * dist x y := by rw [hdist]
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  rw [mem_iUnion] at hx hy
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  by_cases hij : i = j
  · subst hij
    exact (hpiece i).dist_le_mul x hi y hj
  · by_cases hxA : x ∈ A i <;> by_cases hyA : y ∈ A j
    · have hy_not_i : y ∉ A i := Set.disjoint_right.mp (hdisj hij) hyA
      obtain ⟨z₁, ⟨_, hz₁_fr⟩, hdist₁⟩ := exists_mem_segment_inter_frontier (hopen i) hxA hy_not_i
      have hz₁_not_j : z₁ ∉ A j :=
        Set.disjoint_left.mp (disjoint_closure_of_pairwise_disjoint hopen hdisj hij) hz₁_fr.1
      obtain ⟨z₂, ⟨_, hz₂_fr⟩, hdist₂⟩ :=
        exists_mem_segment_inter_frontier (hopen j) hyA hz₁_not_j
      have h1 : dist (G x) (G z₁) ≤ L * dist x z₁ :=
        (hpiece i).dist_le_mul x hi z₁ hz₁_fr.1
      have h2 : dist (G z₁) (G z₂) ≤ L * dist z₁ z₂ :=
        hbdy.dist_le_mul z₁ (mem_iUnion.mpr ⟨i, hz₁_fr⟩) z₂ (mem_iUnion.mpr ⟨j, hz₂_fr⟩)
      have h3 : dist (G z₂) (G y) ≤ L * dist z₂ y :=
        (hpiece j).dist_le_mul z₂ hz₂_fr.1 y hj
      have hsum : dist x z₁ + dist z₁ z₂ + dist z₂ y = dist x y := by
        rw [dist_comm z₁ z₂, dist_comm z₂ y, add_assoc, add_comm (dist z₂ z₁) (dist y z₂),
          hdist₂, dist_comm y z₁, hdist₁]
      calc
        dist (G x) (G y) ≤ dist (G x) (G z₁) + dist (G z₁) (G z₂) + dist (G z₂) (G y) :=
          dist_triangle4 _ _ _ _
        _ ≤ L * dist x z₁ + L * dist z₁ z₂ + L * dist z₂ y :=
          add_le_add (add_le_add h1 h2) h3
        _ = L * (dist x z₁ + dist z₁ z₂ + dist z₂ y) := by ring
        _ = L * dist x y := by rw [hsum]
    · exact hA_fr hij hxA ⟨hj, by rwa [(hopen j).interior_eq]⟩
    · rw [dist_comm (G x) (G y), dist_comm x y]
      exact hA_fr (Ne.symm hij) hyA ⟨hi, by rwa [(hopen i).interior_eq]⟩
    · have hx_fr : x ∈ ⋃ k, frontier (A k) :=
        mem_iUnion.mpr ⟨i, hi, by rwa [(hopen i).interior_eq]⟩
      have hy_fr : y ∈ ⋃ k, frontier (A k) :=
        mem_iUnion.mpr ⟨j, hj, by rwa [(hopen j).interior_eq]⟩
      exact hbdy.dist_le_mul x hx_fr y hy_fr

end PiecewiseLipschitz

section FiniteDimensionalGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `G` is `(L, L)`-bi-Lipschitz on `closure s` in a finite-dimensional real normed space, then
`closure (G '' s) = G '' closure s`. -/
private lemma closure_image_eq_image_closure {s : Set E} {L : ℝ≥0} {G : E → E}
    (hG : BiLipschitzOnWith L L G (closure s)) :
    closure (G '' s) = G '' closure s := by
  have hclosed : IsClosed (G '' closure s) := by
    refine IsSeqClosed.isClosed fun u y hu hy ↦ ?_
    choose x hx_mem hx_eq using hu
    have hcauchy_u : CauchySeq u := hy.cauchySeq
    have hcauchy_x : CauchySeq x := by
      rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
      intro ε hε
      have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      obtain ⟨N, hN⟩ := hcauchy_u (ε / ((L : ℝ) + 1)) (div_pos hε hL1)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdist_u : dist (u m) (u n) < ε / ((L : ℝ) + 1) := hN m hm n hn
      have hdist_x : dist (x m) (x n) ≤ (L : ℝ) * dist (u m) (u n) := by
        simpa only [hx_eq m, hx_eq n] using hG.1.le_mul_dist (hx_mem m) (hx_mem n)
      have hmul : (L : ℝ) * dist (u m) (u n) < ε := by
        have hnonneg : 0 ≤ dist (u m) (u n) := dist_nonneg
        have hmul_le : (L : ℝ) * dist (u m) (u n) ≤ (L : ℝ) * (ε / ((L : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hdist_u.le (NNReal.coe_nonneg L)
        have hlt : (L : ℝ) * (ε / ((L : ℝ) + 1)) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hL1]
          nlinarith
        exact hmul_le.trans_lt hlt
      exact hdist_x.trans_lt hmul
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy_x
    have ha_mem : a ∈ closure s := isClosed_closure.mem_of_tendsto ha (Eventually.of_forall hx_mem)
    have hGa : Tendsto (G ∘ x) atTop (𝓝 (G a)) :=
      (hG.continuousOn a ha_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha
          (Eventually.of_forall hx_mem))
    have hGa' : Tendsto u atTop (𝓝 (G a)) := by
      refine hGa.congr fun n ↦ ?_
      exact hx_eq n
    rw [tendsto_nhds_unique hy hGa']
    exact ⟨a, ha_mem, rfl⟩
  refine Subset.antisymm (hclosed.closure_subset_iff.mpr (image_mono subset_closure)) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closure_iff_seq_limit] at hx ⊢
  obtain ⟨u, hu_mem, hu_tendsto⟩ := hx
  refine ⟨G ∘ u, fun n ↦ ⟨u n, hu_mem n, rfl⟩, ?_⟩
  exact (hG.continuousOn x (mem_closure_iff_seq_limit.mpr ⟨u, hu_mem, hu_tendsto⟩)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto
      (Eventually.of_forall fun n ↦ subset_closure (hu_mem n)))

/-- Simple gluing of a map on a finite-dimensional real normed space: if `(A i)` is a pairwise
disjoint family of open sets, and `f : E → E` is `(C, C)`-bi-Lipschitz and setwise invariant on
both `(⋃ i, A i)ᶜ` and each `closure (A i)`, then `f` is globally `(C, C)`-bi-Lipschitz. -/
theorem simple_gluing {I : Type*} {A : I → Set E}
    (hopen : ∀ i, IsOpen (A i)) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    {C : ℝ≥0} {f : E → E}
    (hcompl : BiLipschitzOnWith C C f (⋃ i, A i)ᶜ)
    (hcompl_img : f '' (⋃ i, A i)ᶜ = (⋃ i, A i)ᶜ)
    (hpiece : ∀ i, BiLipschitzOnWith C C f (closure (A i)))
    (hpiece_img : ∀ i, f '' closure (A i) = closure (A i)) :
    BiLipschitzWith C C f := by
  set S : Set E := (⋃ i, A i)ᶜ
  have hmaps_A : ∀ i, f '' A i ⊆ A i := by
    intro i
    rintro _ ⟨x, hx, rfl⟩
    by_contra hfx_not
    have hfx_cl : f x ∈ closure (A i) := hpiece_img i ▸ ⟨x, subset_closure hx, rfl⟩
    have hfx_fr : f x ∈ frontier (A i) := ⟨hfx_cl, by rwa [(hopen i).interior_eq]⟩
    have hfx_S : f x ∈ S := frontier_subset_compl_iUnion hopen hdisj i hfx_fr
    obtain ⟨y, hy_S, hfy_eq⟩ : ∃ y ∈ S, f y = f x := by rwa [← hcompl_img] at hfx_S
    have hy_not_cl : y ∉ closure (A i) := by
      intro hy_cl
      have hxy : x = y := (hpiece i).injOn (subset_closure hx) hy_cl hfy_eq.symm
      exact hy_S (mem_iUnion.mpr ⟨i, hxy ▸ hx⟩)
    have hopen_fA : IsOpen (f '' A i) :=
      (hopen i).image_of_continuousOn_of_injOn (E := E) (F := E)
        ((hpiece i).continuousOn.mono subset_closure)
        ((hpiece i).injOn.mono subset_closure) rfl
    by_cases hy_int : y ∈ interior S
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
      have hball_S : Metric.ball y ε ⊆ S := hball.trans interior_subset
      have hopen_fB : IsOpen (f '' Metric.ball y ε) :=
        Metric.isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := E)
          (hcompl.continuousOn.mono hball_S) (hcompl.injOn.mono hball_S) rfl
      have hfy_in : f x ∈ f '' Metric.ball y ε := ⟨y, Metric.mem_ball_self hε, hfy_eq⟩
      obtain ⟨u, hu_fB, hu_Ai⟩ :=
        _root_.mem_closure_iff.mp hfx_cl (f '' Metric.ball y ε) hopen_fB hfy_in
      have hu_S : u ∈ S := hcompl_img ▸ image_mono hball_S hu_fB
      exact hu_S (mem_iUnion.mpr ⟨i, hu_Ai⟩)
    · have hnhds : f ⁻¹' (f '' A i) ∈ 𝓝[S] y :=
        (hcompl.continuousOn y hy_S).preimage_mem_nhdsWithin
          (hopen_fA.mem_nhds ⟨x, hx, hfy_eq.symm⟩)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
      have hy_cl_compl : y ∈ closure (⋃ k, A k) := by
        have h : y ∈ (interior S)ᶜ := hy_int
        simpa only [S, interior_compl, compl_compl] using h
      have hV_open : IsOpen (Metric.ball y δ ∩ (closure (A i))ᶜ) :=
        Metric.isOpen_ball.inter isClosed_closure.isOpen_compl
      have hy_V : y ∈ Metric.ball y δ ∩ (closure (A i))ᶜ :=
        ⟨Metric.mem_ball_self hδ, hy_not_cl⟩
      obtain ⟨z, ⟨hz_ball, hz_not_cl⟩, hz_U⟩ :=
        _root_.mem_closure_iff.mp hy_cl_compl _ hV_open hy_V
      rw [mem_iUnion] at hz_U
      obtain ⟨j, hz_Aj⟩ := hz_U
      have hji : j ≠ i := fun h ↦ hz_not_cl (subset_closure (h ▸ hz_Aj))
      have hy_not_Aj : y ∉ A j := fun h ↦ hy_S (mem_iUnion.mpr ⟨j, h⟩)
      obtain ⟨w, ⟨_, hw_fr⟩, hw_dist⟩ :=
        exists_mem_segment_inter_frontier (hopen j) hz_Aj hy_not_Aj
      have hw_S : w ∈ S := frontier_subset_compl_iUnion hopen hdisj j hw_fr
      have hw_ball : w ∈ Metric.ball y δ := by
        rw [Metric.mem_ball] at hz_ball ⊢
        have h0 : 0 ≤ dist z w := dist_nonneg
        linarith
      have hfw_fAi : f w ∈ f '' A i := hδ_sub ⟨hw_ball, hw_S⟩
      have hfw_clAj : f w ∈ closure (A j) := hpiece_img j ▸ ⟨w, hw_fr.1, rfl⟩
      obtain ⟨v, hv_fAi, hv_Aj⟩ := _root_.mem_closure_iff.mp hfw_clAj (f '' A i) hopen_fA hfw_fAi
      have hv_clAi : v ∈ closure (A i) := hpiece_img i ▸ image_mono subset_closure hv_fAi
      exact Set.disjoint_left.mp
        (disjoint_closure_of_pairwise_disjoint hopen hdisj hji.symm) hv_clAi hv_Aj
  have himg_A : ∀ i, f '' A i = A i := by
    intro i
    refine Subset.antisymm (hmaps_A i) fun z hz ↦ ?_
    obtain ⟨x, hx_cl, rfl⟩ : z ∈ f '' closure (A i) := (hpiece_img i).symm ▸ subset_closure hz
    by_cases hx_Ai : x ∈ A i
    · exact ⟨x, hx_Ai, rfl⟩
    · exfalso
      have hx_S : x ∈ S :=
        frontier_subset_compl_iUnion hopen hdisj i ⟨hx_cl, by rwa [(hopen i).interior_eq]⟩
      have hfx_S : f x ∈ S := hcompl_img ▸ ⟨x, hx_S, rfl⟩
      exact hfx_S (mem_iUnion.mpr ⟨i, hz⟩)
  have hinj : Injective f := by
    intro x y hxy
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact hcompl.injOn hx hy hxy
    · exfalso
      rw [mem_compl_iff, not_not, mem_iUnion] at hy
      obtain ⟨j, hj⟩ := hy
      have hfx_S : f x ∈ S := hcompl_img ▸ ⟨x, hx, rfl⟩
      have hfy_Aj : f y ∈ A j := hmaps_A j ⟨y, hj, rfl⟩
      exact hfx_S (mem_iUnion.mpr ⟨j, hxy ▸ hfy_Aj⟩)
    · exfalso
      rw [mem_compl_iff, not_not, mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      have hfy_S : f y ∈ S := hcompl_img ▸ ⟨y, hy, rfl⟩
      have hfx_Ai : f x ∈ A i := hmaps_A i ⟨x, hi, rfl⟩
      exact hfy_S (mem_iUnion.mpr ⟨i, hxy.symm ▸ hfx_Ai⟩)
    · rw [mem_compl_iff, not_not, mem_iUnion] at hx hy
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      by_cases hij : i = j
      · subst hij
        exact (hpiece i).injOn (subset_closure hi) (subset_closure hj) hxy
      · exfalso
        have hfx_Ai : f x ∈ A i := hmaps_A i ⟨x, hi, rfl⟩
        have hfy_Aj : f y ∈ A j := hmaps_A j ⟨y, hj, rfl⟩
        exact Set.disjoint_left.mp (hdisj hij) hfx_Ai (hxy ▸ hfy_Aj)
  have hsurj : Surjective f := by
    intro y
    by_cases hy : y ∈ S
    · obtain ⟨x, _, rfl⟩ : y ∈ f '' S := hcompl_img.symm ▸ hy
      exact ⟨x, rfl⟩
    · rw [mem_compl_iff, not_not, mem_iUnion] at hy
      obtain ⟨i, hi⟩ := hy
      obtain ⟨x, _, rfl⟩ : y ∈ f '' A i := (himg_A i).symm ▸ hi
      exact ⟨x, rfl⟩
  have hlip : LipschitzWith C f :=
    lipschitzWith_of_piecewise hopen hdisj hcompl.2 fun i ↦ (hpiece i).2
  let e : E ≃ E := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have he_symm_lip_compl : LipschitzOnWith C e.symm S := by
    intro u hu v hv
    obtain ⟨a, ha, rfl⟩ : u ∈ f '' S := hcompl_img.symm ▸ hu
    obtain ⟨b, hb, rfl⟩ : v ∈ f '' S := hcompl_img.symm ▸ hv
    have ha' : e.symm (f a) = a := e.symm_apply_apply a
    have hb' : e.symm (f b) = b := e.symm_apply_apply b
    simpa only [ha', hb'] using hcompl.1 ha hb
  have he_symm_lip_piece : ∀ i, LipschitzOnWith C e.symm (closure (A i)) := by
    intro i u hu v hv
    obtain ⟨a, ha, rfl⟩ : u ∈ f '' closure (A i) := (hpiece_img i).symm ▸ hu
    obtain ⟨b, hb, rfl⟩ : v ∈ f '' closure (A i) := (hpiece_img i).symm ▸ hv
    have ha' : e.symm (f a) = a := e.symm_apply_apply a
    have hb' : e.symm (f b) = b := e.symm_apply_apply b
    simpa only [ha', hb'] using (hpiece i).1 ha hb
  have he_symm_lip : LipschitzWith C e.symm :=
    lipschitzWith_of_piecewise hopen hdisj he_symm_lip_compl he_symm_lip_piece
  have hantilip : AntilipschitzWith C f :=
    he_symm_lip.to_rightInverse e.leftInverse_symm
  exact ⟨hantilip, hlip⟩

/-- Gluing of a map on the union of closures of a pairwise disjoint open family in a
finite-dimensional real normed space: if the open images `G '' A i` are pairwise disjoint and `G`
is `(L, L)`-bi-Lipschitz on `⋃ i, frontier (A i)` and on each `closure (A i)`, then `G` is
`(L, L)`-bi-Lipschitz on `⋃ i, closure (A i)`. -/
theorem gluing {I : Type*} {A : I → Set E}
    (hopen : ∀ i, IsOpen (A i)) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    {L : ℝ≥0} {G : E → E}
    (hdisj_img : Pairwise fun i j ↦ Disjoint (G '' A i) (G '' A j))
    (hbdy : BiLipschitzOnWith L L G (⋃ i, frontier (A i)))
    (hpiece : ∀ i, BiLipschitzOnWith L L G (closure (A i))) :
    BiLipschitzOnWith L L G (⋃ i, closure (A i)) := by
  classical
  have hlip : LipschitzOnWith L G (⋃ i, closure (A i)) :=
    lipschitzOnWith_iUnion_closure hopen hdisj hbdy.2 fun i ↦ (hpiece i).2
  let B : I → Set E := fun i ↦ G '' A i
  have hopen_B : ∀ i, IsOpen (B i) := fun i ↦
    (hopen i).image_of_continuousOn_of_injOn (E := E) (F := E)
      ((hpiece i).continuousOn.mono subset_closure)
      ((hpiece i).injOn.mono subset_closure) rfl
  have hcl_B : ∀ i, closure (B i) = G '' closure (A i) := fun i ↦
    closure_image_eq_image_closure (hpiece i)
  have hfr_B : ∀ i, frontier (B i) = G '' frontier (A i) := by
    intro i
    ext z
    rw [frontier, (hopen_B i).interior_eq, hcl_B i]
    constructor
    · rintro ⟨⟨x, hx_cl, rfl⟩, hz_notB⟩
      refine ⟨x, ⟨hx_cl, ?_⟩, rfl⟩
      rw [(hopen i).interior_eq]
      exact fun hxA ↦ hz_notB ⟨x, hxA, rfl⟩
    · rintro ⟨x, hx_fr, rfl⟩
      refine ⟨⟨x, hx_fr.1, rfl⟩, ?_⟩
      rintro ⟨y, hyA, hyx⟩
      have hxy : y = x := (hpiece i).injOn (subset_closure hyA) hx_fr.1 hyx
      exact hx_fr.2 ((hopen i).interior_eq.symm ▸ (hxy ▸ hyA))
  set U : Set E := ⋃ i, closure (A i)
  have hinj_U : U.InjOn G := by
    intro x hx y hy hGxy
    rw [mem_iUnion] at hx hy
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    by_cases hij : i = j
    · subst hij
      exact (hpiece i).injOn hi hj hGxy
    · have hx_not : x ∉ A i := by
        intro hxA
        have hGx_Bi : G x ∈ B i := ⟨x, hxA, rfl⟩
        have hGx_clBj : G x ∈ closure (B j) := hcl_B j ▸ ⟨y, hj, hGxy.symm⟩
        exact Set.disjoint_left.mp
          (disjoint_closure_of_pairwise_disjoint hopen_B hdisj_img (Ne.symm hij)) hGx_clBj hGx_Bi
      have hy_not : y ∉ A j := by
        intro hyA
        have hGy_Bj : G y ∈ B j := ⟨y, hyA, rfl⟩
        have hGy_clBi : G y ∈ closure (B i) := hcl_B i ▸ ⟨x, hi, hGxy⟩
        exact Set.disjoint_left.mp
          (disjoint_closure_of_pairwise_disjoint hopen_B hdisj_img hij) hGy_clBi hGy_Bj
      have hx_fr : x ∈ ⋃ k, frontier (A k) :=
        mem_iUnion.mpr ⟨i, hi, by rwa [(hopen i).interior_eq]⟩
      have hy_fr : y ∈ ⋃ k, frontier (A k) :=
        mem_iUnion.mpr ⟨j, hj, by rwa [(hopen j).interior_eq]⟩
      exact hbdy.injOn hx_fr hy_fr hGxy
  let Ginv : E → E := fun y ↦ if h : ∃ x ∈ U, G x = y then h.choose else 0
  have hGinv_left : ∀ ⦃x : E⦄, x ∈ U → Ginv (G x) = x := by
    intro x hx
    have hex : ∃ a ∈ U, G a = G x := ⟨x, hx, rfl⟩
    have hspec := hex.choose_spec
    simp only [Ginv, hex, ↓reduceDIte]
    exact hinj_U hspec.1 hx hspec.2
  have hGinv_bdy : LipschitzOnWith L Ginv (⋃ i, frontier (B i)) := by
    intro u hu v hv
    rw [mem_iUnion] at hu hv
    obtain ⟨i, hi⟩ := hu
    obtain ⟨j, hj⟩ := hv
    rw [hfr_B i] at hi
    rw [hfr_B j] at hj
    obtain ⟨a, ha_fr, rfl⟩ := hi
    obtain ⟨b, hb_fr, rfl⟩ := hj
    have ha_U : a ∈ U := mem_iUnion.mpr ⟨i, ha_fr.1⟩
    have hb_U : b ∈ U := mem_iUnion.mpr ⟨j, hb_fr.1⟩
    rw [hGinv_left ha_U, hGinv_left hb_U]
    exact hbdy.1 (mem_iUnion.mpr ⟨i, ha_fr⟩) (mem_iUnion.mpr ⟨j, hb_fr⟩)
  have hGinv_piece : ∀ i, LipschitzOnWith L Ginv (closure (B i)) := by
    intro i u hu v hv
    rw [hcl_B i] at hu hv
    obtain ⟨a, ha_cl, rfl⟩ := hu
    obtain ⟨b, hb_cl, rfl⟩ := hv
    have ha_U : a ∈ U := mem_iUnion.mpr ⟨i, ha_cl⟩
    have hb_U : b ∈ U := mem_iUnion.mpr ⟨i, hb_cl⟩
    rw [hGinv_left ha_U, hGinv_left hb_U]
    exact (hpiece i).1 ha_cl hb_cl
  have hGinv_lip : LipschitzOnWith L Ginv (⋃ i, closure (B i)) :=
    lipschitzOnWith_iUnion_closure hopen_B hdisj_img hGinv_bdy hGinv_piece
  have hantilip : AntilipschitzOnWith L G U := by
    intro x hx y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    have hGx_mem : G x ∈ ⋃ k, closure (B k) := mem_iUnion.mpr ⟨i, hcl_B i ▸ ⟨x, hi, rfl⟩⟩
    have hGy_mem : G y ∈ ⋃ k, closure (B k) := mem_iUnion.mpr ⟨j, hcl_B j ▸ ⟨y, hj, rfl⟩⟩
    have hstep := hGinv_lip hGx_mem hGy_mem
    rwa [hGinv_left hx, hGinv_left hy] at hstep
  exact ⟨hantilip, hlip⟩

/-- Variant of `gluing` assuming `(L, L)`-bi-Lipschitzness on each open piece `A i` together with
continuity on `closure (A i)`. -/
theorem gluing_of_continuousOn {I : Type*} {A : I → Set E}
    (hopen : ∀ i, IsOpen (A i)) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    {L : ℝ≥0} {G : E → E}
    (hdisj_img : Pairwise fun i j ↦ Disjoint (G '' A i) (G '' A j))
    (hbdy : BiLipschitzOnWith L L G (⋃ i, frontier (A i)))
    (hpiece : ∀ i, BiLipschitzOnWith L L G (A i))
    (hcont : ∀ i, ContinuousOn G (closure (A i))) :
    BiLipschitzOnWith L L G (⋃ i, closure (A i)) :=
  gluing hopen hdisj hdisj_img hbdy fun i ↦ (hpiece i).closure (hcont i)

end FiniteDimensionalGluing

section Counterexample

/-- Counterexample in every dimension `d ≥ 1` showing that assuming `(1, 1)`-bi-Lipschitzness on
each open piece `A i` and on `⋃ i, frontier (A i)` separately (without continuity on piece
closures) does not imply that `G` is bi-Lipschitz on `⋃ i, closure (A i)`. -/
theorem gluing_literal_counterexample {d : ℕ} (hd : 1 ≤ d) :
    ∃ (A : Unit → Set (EuclideanSpace ℝ (Fin d)))
      (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ i, IsOpen (A i)) ∧
      (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
      (Pairwise fun i j ↦ Disjoint (G '' A i) (G '' A j)) ∧
      BiLipschitzOnWith 1 1 G (⋃ i, frontier (A i)) ∧
      (∀ i, BiLipschitzOnWith 1 1 G (A i)) ∧
      ∀ K₁ K₂ : ℝ≥0, ¬ BiLipschitzOnWith K₁ K₂ G (⋃ i, closure (A i)) := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  let A : Unit → Set (EuclideanSpace ℝ (Fin d)) := fun _ ↦ B
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ if x ∈ B then x else x + e₀
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  refine ⟨A, G, fun _ ↦ Metric.isOpen_ball, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_, ?_, ?_⟩
  · have heq : (⋃ i, frontier (A i)).EqOn (fun x ↦ x + e₀) G := by
      intro x hx
      rw [mem_iUnion] at hx
      obtain ⟨_, hx_fr⟩ := hx
      have hx_notB : x ∉ B := by
        have h : x ∉ interior B := hx_fr.2
        rwa [Metric.isOpen_ball.interior_eq] at h
      simp only [G, hx_notB, ↓reduceIte]
    exact (isometry_add_right e₀).biLipschitzOnWith.congr heq
  · intro i
    have heq : (A i).EqOn id G := by
      intro x hx
      have hxB : x ∈ B := hx
      simp only [G, id_eq, hxB, ↓reduceIte]
    exact BiLipschitzOnWith.id.congr heq
  · intro K₁ K₂ hbi
    have h0_B : (0 : EuclideanSpace ℝ (Fin d)) ∈ B := Metric.mem_ball_self one_pos
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ ⋃ i, closure (A i) :=
      mem_iUnion.mpr ⟨(), subset_closure h0_B⟩
    have hne0_notB : -e₀ ∉ B := by
      simp [B, Metric.mem_ball, dist_eq_norm, he₀_norm]
    have hne0_cl : -e₀ ∈ closure B := by
      rw [closure_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero, Metric.mem_closedBall,
        dist_zero_right, norm_neg, he₀_norm]
    have hne0_mem : -e₀ ∈ ⋃ i, closure (A i) := mem_iUnion.mpr ⟨(), hne0_cl⟩
    have hG_eq : G 0 = G (-e₀) := by
      simp [G, h0_B, hne0_notB]
    have h0_eq : (0 : EuclideanSpace ℝ (Fin d)) = -e₀ := hbi.injOn h0_mem hne0_mem hG_eq
    have hnorm : ‖(0 : EuclideanSpace ℝ (Fin d))‖ = ‖-e₀‖ := congrArg norm h0_eq
    rw [norm_zero, norm_neg, he₀_norm] at hnorm
    exact zero_ne_one hnorm

end Counterexample

end Papers.arxiv_2507_22007
