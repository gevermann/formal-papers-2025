/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Husam Ismaeel, "Rado's Graph has no Quantum
   Symmetry", arXiv:2511.17536 (v1), https://arxiv.org/abs/2511.17536. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.QuantumAutomorphism
public import PaperLib.Combinatorics.SimpleGraph.RadoGraph
public import Papers.arxiv_2511_17536.QuantumSymmetry
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty

import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Rado's Graph Has No Quantum Symmetry

Formalizes Section 3 (*Main Result*) of Husam Ismaeel, *"Rado's Graph has no Quantum Symmetry"*
(`arXiv:2511.17536v1`, 2025) inside `namespace Papers.arxiv_2511_17536`, proving unconditionally
under standard Lean axioms that every quantum automorphism of a simple graph with the extension
property (in particular `TauCeti.radoGraph` and `SimpleGraph.radoPrimesGraph`) has pairwise
commuting entries, and hence Rado's graph has no quantum symmetry.

## Main declarations

- `Papers.arxiv_2511_17536.lemma_finiteSum`: Lemma 3.1, generalized by
  omitting the unused distinctness assumption `y ≠ t` and working over any `[RCLike 𝕜]` and any
  graph `G` with `G.HasExtensionProperty`.
- `Papers.arxiv_2511_17536.commute_of_hasExtensionProperty`: Theorem 3.1 in general form — for any
  graph `G` with the extension property and any quantum automorphism `u` of `G`, all entries
  `u x y` and `u s t` commute.
- `Papers.arxiv_2511_17536.not_hasQuantumSymmetryOver_of_hasExtensionProperty`,
  `Papers.arxiv_2511_17536.not_hasQuantumSymmetry_of_hasExtensionProperty`: absence of quantum
  symmetry for every graph satisfying the extension property.
- `Papers.arxiv_2511_17536.radoGraph_commute`,
  `Papers.arxiv_2511_17536.radoGraph_no_quantumSymmetryOver`,
  `Papers.arxiv_2511_17536.radoGraph_no_quantumSymmetry`,
  `Papers.arxiv_2511_17536.radoPrimesGraph_commute`,
  `Papers.arxiv_2511_17536.radoPrimesGraph_no_quantumSymmetry`: Theorem 3.1 and the main
  corollary specialized to `TauCeti.radoGraph` and `SimpleGraph.radoPrimesGraph`.
- `Papers.arxiv_2511_17536.radoGraph_classicalQuantumAutomorphism`: joint satisfiability witness
  showing that `TauCeti.radoGraph` satisfies the extension property and admits concrete quantum
  automorphisms.

## Source correspondence

`main.tex` (`arXiv:2511.17536v1`):
- Lemma 3.1 (`main.tex:59-102`): `lemma_finiteSum`.
- Theorem 3.1 (`main.tex:103-159`): `commute_of_hasExtensionProperty`,
  `not_hasQuantumSymmetry_of_hasExtensionProperty`, `radoGraph_commute`,
  `radoGraph_no_quantumSymmetry`, `radoPrimesGraph_commute`, `radoPrimesGraph_no_quantumSymmetry`.
-/

public section

namespace Papers.arxiv_2511_17536

open Filter QuantumSymmetry SimpleGraph Topology
open scoped InnerProductSpace

section Helpers

private lemma isStarProjection_norm_le {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {p : H →L[𝕜] H} (hp : IsStarProjection p) (v : H) : ‖p v‖ ≤ ‖v‖ := by
  have hsq : ‖p v‖ ^ 2 + ‖(1 - p) v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hinner : ⟪p v, (1 - p) v⟫_𝕜 = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right p v ((1 - p) v),
        ← ContinuousLinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq]
      change ⟪v, (p * (1 - p)) v⟫_𝕜 = 0
      rw [mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self, zero_apply, inner_zero_right]
    have hadd : p v + (1 - p) v = v := by simp
    simp only [sq]
    conv_rhs => rw [← hadd, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner]
  nlinarith [norm_nonneg (p v), norm_nonneg v, sq_nonneg ‖(1 - p) v‖]

private lemma mem_range_one_sub_iff {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {p : H →L[𝕜] H} (hp : IsStarProjection p) (w : H) :
    w ∈ Set.range ⇑(1 - p : H →L[𝕜] H) ↔ p w = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    change (p * (1 - p)) x = 0
    rw [mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self, zero_apply]
  · intro hw
    refine ⟨w, ?_⟩
    simp [hw]

private lemma mem_range_iff_apply_eq_self {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {p : H →L[𝕜] H} (hp : IsStarProjection p) (v : H) :
    v ∈ Set.range ⇑p ↔ p v = v := by
  constructor
  · rintro ⟨x, rfl⟩
    change (p * p) x = p x
    rw [hp.isIdempotentElem.eq]
  · intro hv
    exact ⟨v, hv⟩

private def vPart {V : Type*} (G : SimpleGraph V) (y t : V) (α β : Bool) : Set V :=
  {j | (G.Adj y j ↔ α = false) ∧ (G.Adj t j ↔ β = false)}

private lemma vPart_disjoint {V : Type*} (G : SimpleGraph V) (y t : V)
    {α₁ β₁ α₂ β₂ : Bool} (hne : (α₁, β₁) ≠ (α₂, β₂)) :
    Disjoint (vPart G y t α₁ β₁) (vPart G y t α₂ β₂) := by
  rw [Set.disjoint_left]
  rintro j ⟨hy1, ht1⟩ ⟨hy2, ht2⟩
  apply hne
  ext <;> simp_all

end Helpers

section MainSection

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Orthogonal-splitting lemma for quantum automorphisms of graphs with the extension property:
given a quantum automorphism `u` of `G`, finite sets `P₀, P₁, Q₀, Q₁` such that `P₀ ∪ Q₀` and
`P₁ ∪ Q₁` are disjoint, and vertices `y, t ∈ V`, every vector `v` in the range of
`p₁ = ∑ x ∈ P₁, u x y` splits orthogonally as `v = v₀ + v₁` with `v₀` in the range of both
`1 - p₀` and `1 - q₀` and `v₁` in the range of both `1 - p₀` and `1 - q₁`, where
`p₀ = ∑ x ∈ P₀, u x y` and `q_β = ∑ x ∈ Q_β, u x t`. -/
theorem lemma_finiteSum {G : SimpleGraph V} (hG : G.HasExtensionProperty)
    {u : V → V → (H →L[𝕜] H)} (hu : G.IsQuantumAutomorphism u)
    (P₀ P₁ Q₀ Q₁ : Finset V) (hdisj : Disjoint ((P₀ : Set V) ∪ Q₀) ((P₁ : Set V) ∪ Q₁))
    (y t : V) {v : H} (hv : v ∈ Set.range ⇑(∑ x ∈ P₁, u x y)) :
    ∃ v₀ v₁ : H,
      v₀ ∈ Set.range ⇑(1 - ∑ x ∈ P₀, u x y) ∧
      v₀ ∈ Set.range ⇑(1 - ∑ x ∈ Q₀, u x t) ∧
      v₁ ∈ Set.range ⇑(1 - ∑ x ∈ P₀, u x y) ∧
      v₁ ∈ Set.range ⇑(1 - ∑ x ∈ Q₁, u x t) ∧
      v = v₀ + v₁ ∧ ⟪v₀, v₁⟫_𝕜 = 0 := by
  classical
  let p₀ : H →L[𝕜] H := ∑ x ∈ P₀, u x y
  let p₁ : H →L[𝕜] H := ∑ x ∈ P₁, u x y
  let q₀ : H →L[𝕜] H := ∑ x ∈ Q₀, u x t
  let q₁ : H →L[𝕜] H := ∑ x ∈ Q₁, u x t
  have hp0_proj : IsStarProjection p₀ := hu.toIsQuantumPermutation.isStarProjection_sum_col y P₀
  have hp1_proj : IsStarProjection p₁ := hu.toIsQuantumPermutation.isStarProjection_sum_col y P₁
  have hq0_proj : IsStarProjection q₀ := hu.toIsQuantumPermutation.isStarProjection_sum_col t Q₀
  have hq1_proj : IsStarProjection q₁ := hu.toIsQuantumPermutation.isStarProjection_sum_col t Q₁
  have hp1_v : p₁ v = v := (mem_range_iff_apply_eq_self hp1_proj v).mp hv
  have hdisj_fin : Disjoint (P₁ ∪ Q₁) (P₀ ∪ Q₀) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha0
    exact Set.disjoint_left.mp hdisj (by simpa using ha0) (by simpa using ha1)
  obtain ⟨i, -, hi_adj, hi_nadj⟩ :=
    hasExtensionProperty_def.mp hG (P₁ ∪ Q₁) (P₀ ∪ Q₀) hdisj_fin
  have h_p0_mul : ∀ {j : V}, G.Adj y j → p₀ * u i j = 0 := by
    intro j hyj
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun x hx ↦ hu.adj_compat x i y j ?_
    have hnx : ¬ G.Adj x i := fun hadj ↦ hi_nadj x (Finset.mem_union_left Q₀ hx) hadj.symm
    exact fun heq ↦ hnx (heq.mpr hyj)
  have h_q0_mul : ∀ {j : V}, G.Adj t j → q₀ * u i j = 0 := by
    intro j htj
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun x hx ↦ hu.adj_compat x i t j ?_
    have hnx : ¬ G.Adj x i := fun hadj ↦ hi_nadj x (Finset.mem_union_right P₀ hx) hadj.symm
    exact fun heq ↦ hnx (heq.mpr htj)
  have h_q1_mul : ∀ {j : V}, ¬ G.Adj t j → q₁ * u i j = 0 := by
    intro j hntj
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun x hx ↦ hu.adj_compat x i t j ?_
    have hx_adj : G.Adj x i := (hi_adj x (Finset.mem_union_right P₁ hx)).symm
    exact fun heq ↦ hntj (heq.mp hx_adj)
  have h_uij_p1 : ∀ {j : V}, ¬ G.Adj y j → u i j * p₁ = 0 := by
    intro j hnyj
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun x hx ↦ hu.adj_compat_symm (x₁ := x) (x₂ := i) (y₁ := y) (y₂ := j)
      ?_
    have hx_adj : G.Adj x i := (hi_adj x (Finset.mem_union_left Q₁ hx)).symm
    exact fun heq ↦ hnyj (heq.mp hx_adj)
  let V00 : Set V := vPart G y t false false
  let V01 : Set V := vPart G y t false true
  let f : V → H := fun j ↦ u i j v
  have hf_sum : Summable f := hu.toIsQuantumPermutation.row_summable_apply i v
  have hf0 : Summable (V00.indicator f) := hf_sum.indicator V00
  have hf1 : Summable (V01.indicator f) := hf_sum.indicator V01
  let v₀ : H := ∑' j : V, V00.indicator f j
  let v₁ : H := ∑' j : V, V01.indicator f j
  have hv0_p0 : p₀ v₀ = 0 := by
    rw [show v₀ = ∑' j : V, V00.indicator f j from rfl, p₀.map_tsum hf0]
    have hzero : ∀ j : V, p₀ (V00.indicator f j) = 0 := by
      intro j
      by_cases hj : j ∈ V00
      · rw [Set.indicator_of_mem hj]
        change (p₀ * u i j) v = 0
        rw [h_p0_mul (hj.1.mpr rfl), zero_apply]
      · simp [Set.indicator_of_notMem hj]
    simp [hzero]
  have hv0_q0 : q₀ v₀ = 0 := by
    rw [show v₀ = ∑' j : V, V00.indicator f j from rfl, q₀.map_tsum hf0]
    have hzero : ∀ j : V, q₀ (V00.indicator f j) = 0 := by
      intro j
      by_cases hj : j ∈ V00
      · rw [Set.indicator_of_mem hj]
        change (q₀ * u i j) v = 0
        rw [h_q0_mul (hj.2.mpr rfl), zero_apply]
      · simp [Set.indicator_of_notMem hj]
    simp [hzero]
  have hv1_p0 : p₀ v₁ = 0 := by
    rw [show v₁ = ∑' j : V, V01.indicator f j from rfl, p₀.map_tsum hf1]
    have hzero : ∀ j : V, p₀ (V01.indicator f j) = 0 := by
      intro j
      by_cases hj : j ∈ V01
      · rw [Set.indicator_of_mem hj]
        change (p₀ * u i j) v = 0
        rw [h_p0_mul (hj.1.mpr rfl), zero_apply]
      · simp [Set.indicator_of_notMem hj]
    simp [hzero]
  have hv1_q1 : q₁ v₁ = 0 := by
    rw [show v₁ = ∑' j : V, V01.indicator f j from rfl, q₁.map_tsum hf1]
    have hzero : ∀ j : V, q₁ (V01.indicator f j) = 0 := by
      intro j
      by_cases hj : j ∈ V01
      · rw [Set.indicator_of_mem hj]
        change (q₁ * u i j) v = 0
        have hnt : ¬ G.Adj t j := fun hadj ↦ Bool.noConfusion (hj.2.mp hadj)
        rw [h_q1_mul hnt, zero_apply]
      · simp [Set.indicator_of_notMem hj]
    simp [hzero]
  have hv_sum : v = v₀ + v₁ := by
    have hadd : v₀ + v₁ = ∑' j : V, (V00.indicator f j + V01.indicator f j) :=
      (hf0.tsum_add hf1).symm
    have hpt : ∀ j : V, V00.indicator f j + V01.indicator f j = f j := by
      intro j
      by_cases hyj : G.Adj y j
      · by_cases htj : G.Adj t j
        · have hj00 : j ∈ V00 := ⟨by simp [hyj], by simp [htj]⟩
          have hj01 : j ∉ V01 := fun h ↦ Bool.noConfusion (h.2.mp htj)
          simp [hj00, hj01]
        · have hj00 : j ∉ V00 := fun h ↦ htj (h.2.mpr rfl)
          have hj01 : j ∈ V01 := ⟨by simp [hyj], by simp [htj]⟩
          simp [hj00, hj01]
      · have hj00 : j ∉ V00 := fun h ↦ hyj (h.1.mpr rfl)
        have hj01 : j ∉ V01 := fun h ↦ hyj (h.1.mpr rfl)
        have hf0j : f j = 0 := by
          calc
            f j = u i j (p₁ v) := by rw [hp1_v]
            _ = (u i j * p₁) v := rfl
            _ = 0 := by rw [h_uij_p1 hyj, zero_apply]
        simp [hj00, hj01, hf0j]
    rw [hadd]
    simp_rw [hpt]
    exact (hu.toIsQuantumPermutation.row_tsum_apply i v).symm
  have hv_inner : ⟪v₀, v₁⟫_𝕜 = 0 := by
    have hdisj_V : Disjoint V00 V01 := vPart_disjoint G y t (by decide)
    have hterm : ∀ j₀ : V, ⟪V00.indicator f j₀, v₁⟫_𝕜 = 0 := by
      intro j₀
      change (innerSL 𝕜 (V00.indicator f j₀)) (∑' j₁ : V, V01.indicator f j₁) = 0
      rw [(innerSL 𝕜 (V00.indicator f j₀)).map_tsum hf1]
      have hzero : ∀ j₁ : V, (innerSL 𝕜 (V00.indicator f j₀)) (V01.indicator f j₁) = 0 := by
        intro j₁
        change ⟪V00.indicator f j₀, V01.indicator f j₁⟫_𝕜 = 0
        by_cases hj₀ : j₀ ∈ V00
        · by_cases hj₁ : j₁ ∈ V01
          · have hne : j₀ ≠ j₁ := fun heq ↦
              Set.disjoint_left.mp hdisj_V hj₀ (heq ▸ hj₁)
            rw [Set.indicator_of_mem hj₀, Set.indicator_of_mem hj₁]
            dsimp only [f]
            rw [← ContinuousLinearMap.adjoint_inner_right (u i j₀) v (u i j₁ v),
              ← ContinuousLinearMap.star_eq_adjoint,
              (hu.toIsQuantumPermutation.isSelfAdjoint i j₀).star_eq]
            change ⟪v, (u i j₀ * u i j₁) v⟫_𝕜 = 0
            rw [hu.toIsQuantumPermutation.row_ortho i hne, zero_apply, inner_zero_right]
          · simp [Set.indicator_of_notMem hj₁]
        · simp [Set.indicator_of_notMem hj₀]
      simp [hzero]
    have hsymm : ⟪v₁, v₀⟫_𝕜 = 0 := by
      change (innerSL 𝕜 v₁) (∑' j₀ : V, V00.indicator f j₀) = 0
      rw [(innerSL 𝕜 v₁).map_tsum hf0]
      have hzero : ∀ j₀ : V, (innerSL 𝕜 v₁) (V00.indicator f j₀) = 0 := by
        intro j₀
        change ⟪v₁, V00.indicator f j₀⟫_𝕜 = 0
        exact inner_eq_zero_symm.mp (hterm j₀)
      simp [hzero]
    exact inner_eq_zero_symm.mp hsymm
  refine ⟨v₀, v₁, (mem_range_one_sub_iff hp0_proj v₀).mpr hv0_p0,
    (mem_range_one_sub_iff hq0_proj v₀).mpr hv0_q0,
    (mem_range_one_sub_iff hp0_proj v₁).mpr hv1_p0,
    (mem_range_one_sub_iff hq1_proj v₁).mpr hv1_q1, hv_sum, hv_inner⟩

/-- Every quantum automorphism `u` of a simple graph `G` satisfying the extension property has
pairwise commuting entries. -/
theorem commute_of_hasExtensionProperty {G : SimpleGraph V} (hG : G.HasExtensionProperty)
    {u : V → V → (H →L[𝕜] H)} (hu : G.IsQuantumAutomorphism u) (x y s t : V) :
    Commute (u x y) (u s t) := by
  by_cases hxs : x = s
  · subst hxs
    by_cases hyt : y = t
    · subst hyt
      exact Commute.refl _
    · rw [Commute, SemiconjBy, hu.toIsQuantumPermutation.row_ortho x hyt,
        hu.toIsQuantumPermutation.row_ortho x (Ne.symm hyt)]
  · by_cases hyt : y = t
    · subst hyt
      rw [Commute, SemiconjBy, hu.toIsQuantumPermutation.col_ortho y hxs,
        hu.toIsQuantumPermutation.col_ortho y (Ne.symm hxs)]
    · classical
      let P₁ : Finset V := {x}
      let Q₁ : Finset V := {x, s}
      let p₁ : H →L[𝕜] H := ∑ r ∈ P₁, u r y
      let q₁ : H →L[𝕜] H := ∑ r ∈ Q₁, u r t
      have hp1_eq : p₁ = u x y := by simp [p₁, P₁]
      have hq1_eq : q₁ = u x t + u s t := by
        simp [q₁, Q₁, Finset.sum_pair hxs]
      have hp1_proj : IsStarProjection p₁ := hu.toIsQuantumPermutation.isStarProjection_sum_col y P₁
      have hq1_proj : IsStarProjection q₁ := hu.toIsQuantumPermutation.isStarProjection_sum_col t Q₁
      have hp1_mul_q1 : p₁ * q₁ = u x y * u s t := by
        rw [hp1_eq, hq1_eq, mul_add, hu.toIsQuantumPermutation.row_ortho x hyt, zero_add]
      have hq1_mul_p1 : q₁ * p₁ = u s t * u x y := by
        rw [hp1_eq, hq1_eq, add_mul, hu.toIsQuantumPermutation.row_ortho x (Ne.symm hyt), zero_add]
      have hprelim : ∀ z : V, z ∉ Q₁ → u z y * (q₁ * p₁) = 0 := by
        intro z hzQ1
        ext a
        rw [zero_apply]
        set v : H := p₁ a
        have hv_mem : v ∈ Set.range p₁ := (mem_range_iff_apply_eq_self hp1_proj v).mpr (by
          change (p₁ * p₁) a = p₁ a
          rw [hp1_proj.isIdempotentElem.eq])
        let P₀ : Finset V := {z}
        let p₀ : H →L[𝕜] H := ∑ r ∈ P₀, u r y
        have hp0_eq : p₀ = u z y := by simp [p₀, P₀]
        set y₀ : H := (u z y * (q₁ * p₁)) a
        have hy0_eq : y₀ = p₀ (q₁ v) := by
          simp [y₀, hp0_eq, v]
        by_contra hy0_ne
        have hy0_pos : 0 < ‖y₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0_ne)
        let ε : ℝ := ‖y₀‖ ^ 2 / (2 * (‖v‖ + 1))
        have hε_pos : 0 < ε := by positivity
        have h_tend :
            Tendsto (fun F : Finset V ↦ ∑ r ∈ F, u r t y₀) atTop (𝓝 y₀) :=
          hu.toIsQuantumPermutation.col_hasSum_apply t y₀
        rw [Metric.tendsto_atTop] at h_tend
        obtain ⟨F₀, hF₀⟩ := h_tend ε hε_pos
        let Q₀ : Finset V := F₀ \ Q₁
        have hdisj : Disjoint ((P₀ : Set V) ∪ Q₀) ((P₁ : Set V) ∪ Q₁) := by
          rw [Set.disjoint_left]
          intro r hr0 hr1
          have hrQ1 : r ∈ Q₁ := by
            rcases hr1 with hrP1 | hrQ1
            · rw [Finset.mem_coe, Finset.mem_singleton] at hrP1
              rw [hrP1]
              exact Finset.mem_insert_self x {s}
            · exact hrQ1
          rcases hr0 with hrP0 | hrQ0
          · rw [Finset.mem_coe, Finset.mem_singleton] at hrP0
            exact hzQ1 (hrP0 ▸ hrQ1)
          · exact (Finset.mem_sdiff.mp hrQ0).2 hrQ1
        obtain ⟨v₀, v₁, hv0_p0, hv0_q0, -, hv1_q1, hv_add, hv_inner⟩ :=
          lemma_finiteSum hG hu P₀ P₁ Q₀ Q₁ hdisj y t hv_mem
        let q₀ : H →L[𝕜] H := ∑ r ∈ Q₀, u r t
        have hp0_v0 : p₀ v₀ = 0 := (mem_range_one_sub_iff
          (hu.toIsQuantumPermutation.isStarProjection_sum_col y P₀) v₀).mp hv0_p0
        have hq0_v0 : q₀ v₀ = 0 := (mem_range_one_sub_iff
          (hu.toIsQuantumPermutation.isStarProjection_sum_col t Q₀) v₀).mp hv0_q0
        have hq1_v1 : q₁ v₁ = 0 := (mem_range_one_sub_iff hq1_proj v₁).mp hv1_q1
        have hq1_v : q₁ v = q₁ v₀ := by
          rw [hv_add, map_add, hq1_v1, add_zero]
        let w : H := v₀ - q₁ v
        have hw_eq : w = (1 - q₁) v₀ := by
          simp [w, hq1_v]
        have hw_q1 : q₁ w = 0 := by
          rw [hw_eq]
          change (q₁ * (1 - q₁)) v₀ = 0
          rw [mul_sub, mul_one, hq1_proj.isIdempotentElem.eq, sub_self, zero_apply]
        have hw_q0 : q₀ w = 0 := by
          have hdisjQ : Disjoint Q₀ Q₁ := Finset.sdiff_disjoint
          have hq01 : q₀ * q₁ = 0 :=
            hu.toIsQuantumPermutation.sum_col_mul_sum_col_of_disjoint t hdisjQ
          have hq0_q1v : q₀ (q₁ v) = 0 := by
            change (q₀ * q₁) v = 0
            rw [hq01, zero_apply]
          simp [w, map_sub, hq0_v0, hq0_q1v]
        let q : H →L[𝕜] H := ∑ r ∈ Q₀ ∪ Q₁, u r t
        have hq_eq : q = q₀ + q₁ := by
          simpa [q, q₀, q₁] using Finset.sum_union (s₁ := Q₀) (s₂ := Q₁)
            (f := fun r ↦ u r t) Finset.sdiff_disjoint
        have hq_proj : IsStarProjection q :=
          hu.toIsQuantumPermutation.isStarProjection_sum_col t (Q₀ ∪ Q₁)
        have hqw : q w = 0 := by
          rw [hq_eq]
          simp [hw_q0, hw_q1]
        have hqperp_w : (1 - q) w = w := by simp [hqw]
        have hw_norm_le_v0 : ‖w‖ ≤ ‖v₀‖ := by
          rw [hw_eq]
          exact isStarProjection_norm_le hq1_proj.one_sub v₀
        have hv0_norm_le_v : ‖v₀‖ ≤ ‖v‖ := by
          have hsq : ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 = ‖v‖ ^ 2 := by
            simp only [sq]
            rw [hv_add]
            exact (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v₀ v₁ hv_inner).symm
          nlinarith [norm_nonneg v₀, norm_nonneg v, sq_nonneg ‖v₁‖]
        have hw_norm_le_v : ‖w‖ ≤ ‖v‖ := hw_norm_le_v0.trans hv0_norm_le_v
        have hcs : ‖⟪w, y₀⟫_𝕜‖ ≤ ‖v‖ * ‖(1 - q) y₀‖ := by
          have hadj : ⟪w, y₀⟫_𝕜 = ⟪w, (1 - q) y₀⟫_𝕜 := by
            calc
              ⟪w, y₀⟫_𝕜 = ⟪(1 - q) w, y₀⟫_𝕜 := by rw [hqperp_w]
              _ = ⟪w, (1 - q) y₀⟫_𝕜 := by
                rw [← ContinuousLinearMap.adjoint_inner_right (1 - q) w y₀,
                  ← ContinuousLinearMap.star_eq_adjoint, hq_proj.one_sub.isSelfAdjoint.star_eq]
          rw [hadj]
          exact (norm_inner_le_norm w ((1 - q) y₀)).trans
            (mul_le_mul_of_nonneg_right hw_norm_le_v (norm_nonneg _))
        have hnorm_inner : ‖⟪w, y₀⟫_𝕜‖ = ‖y₀‖ ^ 2 := by
          have hp0_proj : IsStarProjection p₀ :=
            hu.toIsQuantumPermutation.isStarProjection_sum_col y P₀
          have hinner_val : ⟪w, y₀⟫_𝕜 = - ((‖y₀‖ ^ 2 : ℝ) : 𝕜) := by
            rw [hy0_eq]
            dsimp only [w]
            rw [inner_sub_left]
            have hp0_adj : ContinuousLinearMap.adjoint p₀ = p₀ := by
              rw [← ContinuousLinearMap.star_eq_adjoint, hp0_proj.isSelfAdjoint.star_eq]
            have hleft : ⟪v₀, p₀ (q₁ v)⟫_𝕜 = 0 := by
              calc
                ⟪v₀, p₀ (q₁ v)⟫_𝕜 = ⟪v₀, (ContinuousLinearMap.adjoint p₀) (q₁ v)⟫_𝕜 := by
                  rw [hp0_adj]
                _ = ⟪p₀ v₀, q₁ v⟫_𝕜 :=
                  ContinuousLinearMap.adjoint_inner_right p₀ v₀ (q₁ v)
                _ = 0 := by rw [hp0_v0, inner_zero_left]
            have hright : ⟪q₁ v, p₀ (q₁ v)⟫_𝕜 = ((‖p₀ (q₁ v)‖ ^ 2 : ℝ) : 𝕜) := by
              calc
                ⟪q₁ v, p₀ (q₁ v)⟫_𝕜 = ⟪q₁ v, (p₀ * p₀) (q₁ v)⟫_𝕜 := by
                  rw [hp0_proj.isIdempotentElem.eq]
                _ = ⟪q₁ v, (ContinuousLinearMap.adjoint p₀) (p₀ (q₁ v))⟫_𝕜 := by
                  change ⟪q₁ v, p₀ (p₀ (q₁ v))⟫_𝕜 = _
                  rw [hp0_adj]
                _ = ⟪p₀ (q₁ v), p₀ (q₁ v)⟫_𝕜 :=
                  ContinuousLinearMap.adjoint_inner_right p₀ (q₁ v) (p₀ (q₁ v))
                _ = ((‖p₀ (q₁ v)‖ ^ 2 : ℝ) : 𝕜) := by
                  simp [inner_self_eq_norm_sq_to_K]
            rw [hleft, hright, zero_sub]
          rw [hinner_val, norm_neg, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg ‖y₀‖)]
        have hF_sub : F₀ ⊆ Q₀ ∪ Q₁ := by
          intro r hr
          by_cases hrQ1 : r ∈ Q₁
          · exact Finset.mem_union_right Q₀ hrQ1
          · exact Finset.mem_union_left Q₁ (Finset.mem_sdiff.mpr ⟨hr, hrQ1⟩)
        have hq_dist : ‖(1 - q) y₀‖ < ε := by
          have hdist := hF₀ (Q₀ ∪ Q₁) hF_sub
          rw [dist_eq_norm] at hdist
          have hsum_eq : ∑ r ∈ Q₀ ∪ Q₁, u r t y₀ = q y₀ := by
            simp [q, sum_apply]
          rw [hsum_eq] at hdist
          simpa [sub_apply, one_apply_eq_self, norm_sub_rev] using hdist
        have hbound : ‖y₀‖ ^ 2 ≤ ‖v‖ * ‖(1 - q) y₀‖ := hnorm_inner ▸ hcs
        have hstrict : ‖v‖ * ‖(1 - q) y₀‖ < ‖y₀‖ ^ 2 := by
          calc
            ‖v‖ * ‖(1 - q) y₀‖ ≤ (‖v‖ + 1) * ‖(1 - q) y₀‖ := by
              nlinarith [norm_nonneg ((1 - q) y₀)]
            _ < (‖v‖ + 1) * ε := by
              exact mul_lt_mul_of_pos_left hq_dist (by positivity)
            _ = ‖y₀‖ ^ 2 / 2 := by
              dsimp only [ε]
              field_simp
            _ < ‖y₀‖ ^ 2 := half_lt_self hy0_pos
        linarith
      have husy : u s y * (q₁ * p₁) = 0 := by
        rw [hp1_eq, hq1_eq, add_mul, mul_add]
        have h1 : u s y * (u x t * u x y) = 0 := by
          rw [hu.toIsQuantumPermutation.row_ortho x (Ne.symm hyt), mul_zero]
        have h2 : u s y * (u s t * u x y) = 0 := by
          rw [← mul_assoc, hu.toIsQuantumPermutation.row_ortho s hyt, zero_mul]
        rw [h1, h2, add_zero]
      have hp1_q1_p1 : p₁ * (q₁ * p₁) = q₁ * p₁ := by
        ext a
        set b : H := (q₁ * p₁) a
        have hb_col : ∑' z : V, u z y b = b := hu.toIsQuantumPermutation.col_tsum_apply y b
        have hsingle : ∀ z : V, z ≠ x → u z y b = 0 := by
          intro z hzx
          change (u z y * (q₁ * p₁)) a = 0
          by_cases hzs : z = s
          · subst hzs
            exact congrArg (· a) husy
          · have hzQ1 : z ∉ Q₁ := by simp [Q₁, hzx, hzs]
            exact congrArg (· a) (hprelim z hzQ1)
        have hsum_single : ∑' z : V, u z y b = u x y b :=
          tsum_eq_single x hsingle
        rw [hsum_single] at hb_col
        change p₁ b = b
        rw [hp1_eq]
        exact hb_col
      have hcomm_pq : p₁ * q₁ = q₁ * p₁ := by
        have hstar : star (p₁ * (q₁ * p₁)) = star (q₁ * p₁) := congrArg star hp1_q1_p1
        simp only [star_mul, hp1_proj.isSelfAdjoint.star_eq, hq1_proj.isSelfAdjoint.star_eq,
          mul_assoc] at hstar
        calc
          p₁ * q₁ = p₁ * (q₁ * p₁) := hstar.symm
          _ = q₁ * p₁ := hp1_q1_p1
      rw [Commute, SemiconjBy, ← hp1_mul_q1, ← hq1_mul_p1, hcomm_pq]

/-- Every quantum automorphism of the canonical countable Rado graph `TauCeti.radoGraph` has
pairwise commuting entries. -/
theorem radoGraph_commute {u : ℕ → ℕ → (H →L[𝕜] H)}
    (hu : TauCeti.radoGraph.IsQuantumAutomorphism u) (x y s t : ℕ) :
    Commute (u x y) (u s t) :=
  commute_of_hasExtensionProperty TauCeti.hasExtensionProperty_radoGraph hu x y s t

/-- Every quantum automorphism of Rado's quadratic-residue prime graph
`SimpleGraph.radoPrimesGraph` has pairwise commuting entries. -/
theorem radoPrimesGraph_commute {u : RadoPrime → RadoPrime → (H →L[𝕜] H)}
    (hu : radoPrimesGraph.IsQuantumAutomorphism u) (x y s t : RadoPrime) :
    Commute (u x y) (u s t) :=
  commute_of_hasExtensionProperty hasExtensionProperty_radoPrimesGraph hu x y s t

end MainSection

section QuantumSymmetryCorollaries

universe u

/-- No simple graph with the extension property has quantum symmetry over any `RCLike` scalar
field `𝕜`. -/
theorem not_hasQuantumSymmetryOver_of_hasExtensionProperty (𝕜 : Type*) [RCLike 𝕜]
    {V : Type*} {G : SimpleGraph V} (hG : G.HasExtensionProperty) :
    ¬ G.HasQuantumSymmetryOver.{u} 𝕜 := by
  rw [SimpleGraph.hasQuantumSymmetryOver_def]
  rintro ⟨H, _, _, _, v, hv, x, y, s, t, hnc⟩
  exact hnc (commute_of_hasExtensionProperty hG hv x y s t)

/-- No simple graph with the extension property has quantum symmetry over `ℂ`. -/
theorem not_hasQuantumSymmetry_of_hasExtensionProperty {V : Type*} {G : SimpleGraph V}
    (hG : G.HasExtensionProperty) : ¬ G.HasQuantumSymmetry.{u} := by
  rw [SimpleGraph.hasQuantumSymmetry_def]
  exact not_hasQuantumSymmetryOver_of_hasExtensionProperty ℂ hG

/-- Rado's graph `TauCeti.radoGraph` has no quantum symmetry over any `𝕜`. -/
theorem radoGraph_no_quantumSymmetryOver (𝕜 : Type*) [RCLike 𝕜] :
    ¬ TauCeti.radoGraph.HasQuantumSymmetryOver.{u} 𝕜 :=
  not_hasQuantumSymmetryOver_of_hasExtensionProperty 𝕜 TauCeti.hasExtensionProperty_radoGraph

/-- The canonical countable Rado graph `TauCeti.radoGraph` has no quantum symmetry. -/
theorem radoGraph_no_quantumSymmetry : ¬ TauCeti.radoGraph.HasQuantumSymmetry.{u} :=
  not_hasQuantumSymmetry_of_hasExtensionProperty TauCeti.hasExtensionProperty_radoGraph

/-- Rado's quadratic-residue prime graph `SimpleGraph.radoPrimesGraph` has no quantum symmetry. -/
theorem radoPrimesGraph_no_quantumSymmetry : ¬ radoPrimesGraph.HasQuantumSymmetry.{u} :=
  not_hasQuantumSymmetry_of_hasExtensionProperty hasExtensionProperty_radoPrimesGraph

/-- Joint satisfiability witness on the canonical Rado graph: `TauCeti.radoGraph` satisfies the
extension property while admitting concrete quantum automorphisms (e.g. from classical
automorphisms acting on `ℂ`), and all entries of any such quantum automorphism commute. -/
theorem radoGraph_classicalQuantumAutomorphism (e : TauCeti.radoGraph ≃g TauCeti.radoGraph) :
    TauCeti.radoGraph.HasExtensionProperty ∧
      TauCeti.radoGraph.IsQuantumAutomorphism (classicalAutomorphismℂ e) ∧
      ∀ x y s t : ℕ, Commute (classicalAutomorphismℂ e x y) (classicalAutomorphismℂ e s t) :=
  ⟨TauCeti.hasExtensionProperty_radoGraph,
    isQuantumAutomorphism_classicalAutomorphismℂ e,
    commute_classicalAutomorphismℂ e⟩

end QuantumSymmetryCorollaries

end Papers.arxiv_2511_17536
