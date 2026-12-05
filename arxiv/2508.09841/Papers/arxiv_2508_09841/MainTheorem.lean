module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanne Santos, Mykhaylo Tyomkyn, "The
   Brown-Erdős-Sós conjecture in dense triple systems", arXiv:2508.09841,
   https://arxiv.org/abs/2508.09841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09841.Preliminaries
public import Papers.arxiv_2508_09841.Components

/-!
# Main Theorem: Brown-Erdős-Sós Conjecture Above Linear Density `4 / 5`

This module completes the formalization of Giovanne Santos and Mykhaylo Tyomkyn,
*"The Brown-Erdős-Sós conjecture in dense triple systems"* (`arXiv:2508.09841`,
`BES_dense.tex` lines 171–177 and 364–414) under standard Lean axioms:

- `bowTieGraph_averageDegree_le_six_add_dense`: Equation `eq:up_avg` (`BES_dense.tex:380–390`),
  bounding `d^{avg}(B_H) ≤ 6 + (2 / |B_H|) * ∑_{C dense} |C|`.
- `brown_erdos_sos_dense`: Theorem 1.2 (`thm:main`, `BES_dense.tex:171–177`) for any finite
  vertex type `V : Type u`.
- `brown_erdos_sos_dense_fin`: `Fin n` specialization matching `BESCLinearConjecture`.
- `nonvacuity_fanoLinearHypergraph`: joint non-vacuity witness on the Fano plane
  `TauCeti.UniformHypergraph.fanoLinearHypergraph` (`d^{lin} = 1`, linear, `HasConfig _ 4`,
  satisfying the hypotheses of Theorem 1.2 and the repaired Lemma 2.4).
-/

public section

namespace Papers.arxiv_2508_09841

open Finset TauCeti

/-! ### Component decomposition of edges and average degree -/

section ComponentDecomposition

private lemma card_vertices_eq_sum_components {W : Type*} [Fintype W] (G : SimpleGraph W)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C] :
    Fintype.card W = ∑ C : G.ConnectedComponent, Fintype.card C := by
  classical
  have heq : W ≃ Σ C : G.ConnectedComponent, C :=
    { toFun := fun w ↦ ⟨G.connectedComponentMk w, ⟨w, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨C, ⟨w, hw⟩⟩ ↦ by
        subst hw
        rfl }
  rw [Fintype.card_congr heq, Fintype.card_sigma]

private lemma card_edgeFinset_eq_sum_components {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ C : G.ConnectedComponent, Fintype C]
    [∀ C : G.ConnectedComponent, DecidableRel C.toSimpleGraph.Adj] :
    #G.edgeFinset = ∑ C : G.ConnectedComponent, #C.toSimpleGraph.edgeFinset := by
  classical
  let emb (C : G.ConnectedComponent) : Sym2 C ↪ Sym2 W :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hcov : G.edgeFinset =
      univ.biUnion fun C : G.ConnectedComponent ↦ C.toSimpleGraph.edgeFinset.map (emb C) := by
    ext E
    simp only [SimpleGraph.mem_edgeFinset, mem_biUnion, mem_univ, true_and, mem_map]
    induction E using Sym2.ind with
    | _ u v =>
      constructor
      · intro hadj
        have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
          SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)
        refine ⟨G.connectedComponentMk u, s(⟨u, rfl⟩, ⟨v, hcomp.symm⟩), hadj, rfl⟩
      · rintro ⟨C, e', he', hEq⟩
        induction e' using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x.1 y.1 := he'
          have hsym : s(x.1, y.1) = s(u, v) := hEq
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxy
          · exact hxy.symm
  have hdisj : ((univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent).PairwiseDisjoint
      (fun C ↦ C.toSimpleGraph.edgeFinset.map (emb C)) := by
    intro C₁ _ C₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro E hE₁ hE₂
    rcases mem_map.mp hE₁ with ⟨e₁, _, rfl⟩
    rcases mem_map.mp hE₂ with ⟨e₂, _, hEq⟩
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hsym : s(x₂.1, y₂.1) = s(x₁.1, y₁.1) := hEq
        rcases Sym2.eq_iff.mp hsym with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact hne (x₁.2.symm.trans (by rw [← hx]; exact x₂.2))
        · exact hne (y₁.2.symm.trans (by rw [← hx]; exact x₂.2))
  rw [hcov, card_biUnion hdisj]
  refine sum_congr rfl fun C _ ↦ ?_
  rw [card_map]

private lemma two_mul_card_component_edges_le_eight_mul {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) (C : (bowTieGraph H).ConnectedComponent)
    [Fintype C] [DecidableRel C.toSimpleGraph.Adj] :
    2 * #C.toSimpleGraph.edgeFinset ≤ 8 * Fintype.card C := by
  classical
  have hhand := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ u : C, C.toSimpleGraph.degree u ≤ 8 := fun u ↦ by
    have hle : C.toSimpleGraph.degree u ≤ (bowTieGraph H).degree u.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : (C.toSimpleGraph.neighborFinset u).image Subtype.val ⊆
          (bowTieGraph H).neighborFinset u.1 := by
        intro w hw
        rcases mem_image.mp hw with ⟨v, hv, rfl⟩
        exact (SimpleGraph.mem_neighborFinset (bowTieGraph H) u.1 v.1).mpr
          ((SimpleGraph.mem_neighborFinset C.toSimpleGraph u v).mp hv)
      calc #(C.toSimpleGraph.neighborFinset u)
          = #((C.toSimpleGraph.neighborFinset u).image Subtype.val) :=
              (card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ #((bowTieGraph H).neighborFinset u.1) := card_le_card hsub
    exact hle.trans (bowTieGraph_degree_le_eight hH u.1)
  calc 2 * #C.toSimpleGraph.edgeFinset
      = ∑ u : C, C.toSimpleGraph.degree u := hhand.symm
    _ ≤ ∑ _u : C, 8 := sum_le_sum fun u _ ↦ hdeg u
    _ = 8 * Fintype.card C := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-- Component average-degree decomposition: if `B_H` is nonempty, then
`d^{avg}(B_H) ≤ 6 + (2 / |B_H|) * ∑_{C dense} |C|`. -/
theorem bowTieGraph_averageDegree_le_six_add_dense {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) [DecidableRel (bowTieGraph H).Adj]
    [Fintype (bowTieGraph H).ConnectedComponent]
    [∀ C : (bowTieGraph H).ConnectedComponent, Fintype C]
    [DecidablePred (IsDenseComponent H)]
    (hBpos : 0 < Fintype.card (BowTieVertex H)) :
    (bowTieGraph H).averageDegree ≤
      6 + (2 : ℝ) / (Fintype.card (BowTieVertex H) : ℝ) *
        ∑ C ∈ univ.filter (IsDenseComponent H), (Fintype.card C : ℝ) := by
  classical
  let G := bowTieGraph H
  let I : Finset G.ConnectedComponent := univ.filter (IsDenseComponent H)
  have hsumV : Fintype.card (BowTieVertex H) = ∑ C : G.ConnectedComponent, Fintype.card C :=
    card_vertices_eq_sum_components G
  have hsumE : #G.edgeFinset = ∑ C : G.ConnectedComponent, #C.toSimpleGraph.edgeFinset :=
    card_edgeFinset_eq_sum_components G
  have hbound_nat :
      2 * #G.edgeFinset ≤
        6 * Fintype.card (BowTieVertex H) + 2 * ∑ C ∈ I, Fintype.card C := by
    have hsplit_E :
        2 * #G.edgeFinset =
          ∑ C ∈ I, 2 * #C.toSimpleGraph.edgeFinset +
          ∑ C ∈ univ \ I, 2 * #C.toSimpleGraph.edgeFinset := by
      rw [hsumE, mul_sum, ← sum_sdiff (subset_univ I), add_comm]
    have hsplit_V :
        Fintype.card (BowTieVertex H) =
          ∑ C ∈ I, Fintype.card C + ∑ C ∈ univ \ I, Fintype.card C := by
      rw [hsumV, ← sum_sdiff (subset_univ I), add_comm]
    have hI_le : ∑ C ∈ I, 2 * #C.toSimpleGraph.edgeFinset ≤ ∑ C ∈ I, 8 * Fintype.card C :=
      sum_le_sum fun C _ ↦ two_mul_card_component_edges_le_eight_mul hH C
    have hIc_le :
        ∑ C ∈ univ \ I, 2 * #C.toSimpleGraph.edgeFinset ≤
          ∑ C ∈ univ \ I, 6 * Fintype.card C := by
      refine sum_le_sum fun C hC ↦ ?_
      have hnot : ¬ IsDenseComponent H C := by
        intro hd
        exact (mem_sdiff.mp hC).2 (mem_filter.mpr ⟨mem_univ C, hd⟩)
      rw [isDenseComponent_iff_three_mul_card_le] at hnot
      omega
    have hI_mul : ∑ C ∈ I, 8 * Fintype.card C = 8 * ∑ C ∈ I, Fintype.card C := by
      rw [mul_sum]
    have hIc_mul : ∑ C ∈ univ \ I, 6 * Fintype.card C = 6 * ∑ C ∈ univ \ I, Fintype.card C := by
      rw [mul_sum]
    omega
  have hbound_real :
      (2 : ℝ) * (#G.edgeFinset : ℝ) ≤
        6 * (Fintype.card (BowTieVertex H) : ℝ) +
          2 * ∑ C ∈ I, (Fintype.card C : ℝ) := by
    have hcast :
        ((2 * #G.edgeFinset : ℕ) : ℝ) ≤
          ((6 * Fintype.card (BowTieVertex H) + 2 * ∑ C ∈ I, Fintype.card C : ℕ) : ℝ) := by
      exact_mod_cast hbound_nat
    push_cast at hcast
    exact hcast
  have hBposR : (0 : ℝ) < (Fintype.card (BowTieVertex H) : ℝ) := Nat.cast_pos.mpr hBpos
  rw [SimpleGraph.averageDegree_def]
  have hdiv :
      (2 : ℝ) * (#G.edgeFinset : ℝ) / (Fintype.card (BowTieVertex H) : ℝ) ≤
        (6 * (Fintype.card (BowTieVertex H) : ℝ) + 2 * ∑ C ∈ I, (Fintype.card C : ℝ)) /
          (Fintype.card (BowTieVertex H) : ℝ) :=
    div_le_div_of_nonneg_right hbound_real (le_of_lt hBposR)
  have hrhs :
      (6 * (Fintype.card (BowTieVertex H) : ℝ) + 2 * ∑ C ∈ I, (Fintype.card C : ℝ)) /
          (Fintype.card (BowTieVertex H) : ℝ) =
        6 + (2 : ℝ) / (Fintype.card (BowTieVertex H) : ℝ) *
          ∑ C ∈ I, (Fintype.card C : ℝ) := by
    field_simp [ne_of_gt hBposR]
  linarith

end ComponentDecomposition

/-! ### Proof of Theorem 1.2 (`thm:main`) -/

section MainTheorem

/-- For every `k ≥ 4` and `ε > 0`, there exists `n₀ = n₀(k, ε)` such that every linear `3`-graph
`H` on `n ≥ n₀` vertices with linear density `d^{lin}(H) ≥ 4 / 5 + ε` contains a
`(k + 3, k)`-configuration. -/
theorem brown_erdos_sos_dense.{u} {k : ℕ} (hk : 4 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V),
      H.IsLinear → n₀ ≤ Fintype.card V → (4 : ℝ) / 5 + ε ≤ linearDensity H →
      HasConfig H k := by
  by_cases hbig : (1 : ℝ) / 5 < ε
  · refine ⟨0, fun {V} _ _ H hH _ hd ↦ ?_⟩
    have hle1 : linearDensity H ≤ 1 := linearDensity_le_one hH
    linarith
  · push Not at hbig
    let β : ℝ := ε / ((3 : ℝ) ^ (11 * k ^ 2))
    have hβ : 0 < β := by positivity
    have hδ : (0 : ℝ) < (4 : ℝ) / 5 + ε := by positivity
    obtain ⟨n₁, hn₁⟩ := exists_card_bowTieVertex_ge.{u} hδ
    obtain ⟨n₂, hn₂⟩ := hasConfig_of_many_dense_components.{u} (by omega : 3 ≤ k) hβ
    obtain ⟨n₃, hn₃⟩ := exists_bowTieGraph_averageDegree_ge_six_add.{u} hε
    refine ⟨max (max n₁ n₂) (max n₃ 1), fun {V} _ _ H hH hn hd ↦ ?_⟩
    classical
    have hcard_n₁ : n₁ ≤ Fintype.card V :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hcard_n₂ : n₂ ≤ Fintype.card V :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hcard_n₃ : n₃ ≤ Fintype.card V :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hcard_1 : 1 ≤ Fintype.card V :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have havg : 6 + ε ≤ (bowTieGraph H).averageDegree := hn₃ H hH hcard_n₃ hd
    have hB_lb : (((4 : ℝ) / 5 + ε) ^ 2 / 16) * (Fintype.card V : ℝ) ^ 3 ≤
        (Fintype.card (BowTieVertex H) : ℝ) := hn₁ H hH hcard_n₁ hd
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_25 : (Fintype.card V : ℝ) ^ 3 / 25 ≤ (Fintype.card (BowTieVertex H) : ℝ) := by
      have hsq : (1 : ℝ) / 25 ≤ ((4 : ℝ) / 5 + ε) ^ 2 / 16 := by nlinarith
      have hpow : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by positivity
      nlinarith
    have hB_posR : (0 : ℝ) < (Fintype.card (BowTieVertex H) : ℝ) := by
      have hpow : (0 : ℝ) < (Fintype.card V : ℝ) ^ 3 := by positivity
      linarith
    have hB_pos : 0 < Fintype.card (BowTieVertex H) := by exact_mod_cast hB_posR
    by_cases hlarge : ∃ C : (bowTieGraph H).ConnectedComponent,
        3 ^ (10 * k ^ 2) ≤ Fintype.card C
    · rcases hlarge with ⟨C, hC⟩
      exact hasConfig_of_large_component (by omega : 3 ≤ k) C hC
    · push Not at hlarge
      let 𝒟 : Finset (bowTieGraph H).ConnectedComponent := univ.filter (IsDenseComponent H)
      have hup := bowTieGraph_averageDegree_le_six_add_dense hH hB_pos
      have hsum_lb : ε * (Fintype.card (BowTieVertex H) : ℝ) / 2 ≤
          ∑ C ∈ 𝒟, (Fintype.card C : ℝ) := by
        have hstep : ε ≤ (2 : ℝ) / (Fintype.card (BowTieVertex H) : ℝ) *
            ∑ C ∈ 𝒟, (Fintype.card C : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hB_posR)
        have hcancel : (Fintype.card (BowTieVertex H) : ℝ) *
            ((2 : ℝ) / (Fintype.card (BowTieVertex H) : ℝ) *
              ∑ C ∈ 𝒟, (Fintype.card C : ℝ)) =
            2 * ∑ C ∈ 𝒟, (Fintype.card C : ℝ) := by
          field_simp [ne_of_gt hB_posR]
        linarith
      have hsum_ub : ∑ C ∈ 𝒟, (Fintype.card C : ℝ) ≤
          (#𝒟 : ℝ) * ((3 : ℝ) ^ (10 * k ^ 2)) := by
        calc ∑ C ∈ 𝒟, (Fintype.card C : ℝ)
            ≤ ∑ _C ∈ 𝒟, ((3 : ℝ) ^ (10 * k ^ 2)) := by
                refine sum_le_sum fun C _ ↦ ?_
                exact_mod_cast le_of_lt (hlarge C)
          _ = (#𝒟 : ℝ) * ((3 : ℝ) ^ (10 * k ^ 2)) := by
                rw [sum_const, nsmul_eq_mul]
      have hpow50 : (50 : ℝ) ≤ (3 : ℝ) ^ (k ^ 2) := by
        have hk2 : 4 ≤ k ^ 2 := by nlinarith
        have h34 : (50 : ℝ) ≤ (3 : ℝ) ^ 4 := by norm_num
        have hmono : (3 : ℝ) ^ 4 ≤ (3 : ℝ) ^ (k ^ 2) :=
          pow_le_pow_right₀ (by norm_num) hk2
        exact h34.trans hmono
      have hpow_mul : (3 : ℝ) ^ (10 * k ^ 2) * (3 : ℝ) ^ (k ^ 2) = (3 : ℝ) ^ (11 * k ^ 2) := by
        rw [← pow_add]
        congr 1
        ring
      have h𝒟_lb : β * (Fintype.card V : ℝ) ^ 3 ≤ (#𝒟 : ℝ) := by
        have hpos1 : (0 : ℝ) < (3 : ℝ) ^ (10 * k ^ 2) := by positivity
        have hpos2 : (0 : ℝ) < (3 : ℝ) ^ (11 * k ^ 2) := by positivity
        have h1 : ε * (Fintype.card V : ℝ) ^ 3 / 50 ≤
            (#𝒟 : ℝ) * (3 : ℝ) ^ (10 * k ^ 2) := by nlinarith
        have h2 : ε * (Fintype.card V : ℝ) ^ 3 ≤
            (#𝒟 : ℝ) * (50 * (3 : ℝ) ^ (10 * k ^ 2)) := by linarith
        have h3 : (50 : ℝ) * (3 : ℝ) ^ (10 * k ^ 2) ≤ (3 : ℝ) ^ (11 * k ^ 2) := by
          nlinarith
        have h4 : ε * (Fintype.card V : ℝ) ^ 3 ≤ (#𝒟 : ℝ) * (3 : ℝ) ^ (11 * k ^ 2) := by
          have h𝒟_nn : (0 : ℝ) ≤ (#𝒟 : ℝ) := by positivity
          nlinarith
        dsimp only [β]
        rw [div_mul_eq_mul_div, div_le_iff₀ hpos2]
        exact h4
      have h𝒟_prop : ∀ C ∈ 𝒟, IsDenseComponent H C ∧
          ∀ [Fintype C], Fintype.card C ≤ 3 ^ (10 * k ^ 2) := by
        intro C hC
        refine ⟨(mem_filter.mp hC).2, ?_⟩
        intro inst
        exact Subsingleton.elim inst _ ▸ le_of_lt (hlarge C)
      exact hn₂ H hH hcard_n₂ 𝒟 h𝒟_prop h𝒟_lb

/-- `Fin n` specialization of `brown_erdos_sos_dense`. -/
theorem brown_erdos_sos_dense_fin {k : ℕ} (hk : 4 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n →
      ∀ H : UniformHypergraph 3 (Fin n),
        H.IsLinear → (4 : ℝ) / 5 + ε ≤ linearDensity H → HasConfig H k := by
  obtain ⟨n₀, hn₀⟩ := brown_erdos_sos_dense.{0} hk hε
  refine ⟨n₀, fun {n} hn H hH hd ↦ hn₀ H hH ?_ hd⟩
  simpa using hn

end MainTheorem

/-! ### Non-vacuity witness on the Fano plane -/

section NonVacuity

/-- Joint non-vacuity witness on the canonical Fano plane (`fanoLinearHypergraph`, `7` vertices
and `7` edges): it is linear, has linear density `1 ≥ 4 / 5 + 1 / 10`, satisfies
`1 < 1 * (|V| - 1)`, and contains a `(7, 4)`-configuration (`HasConfig _ 4`). -/
theorem nonvacuity_fanoLinearHypergraph :
    let H := UniformHypergraph.fanoLinearHypergraph
    H.IsLinear ∧ linearDensity H = 1 ∧ (4 : ℝ) / 5 + (1 : ℝ) / 10 ≤ linearDensity H ∧
      (1 : ℝ) < 1 * ((Fintype.card (Fin 7) : ℝ) - 1) ∧ HasConfig H 4 := by
  dsimp only
  have hlin : UniformHypergraph.fanoLinearHypergraph.IsLinear :=
    UniformHypergraph.isLinear_fanoLinearHypergraph
  have hcard : #UniformHypergraph.fanoLinearHypergraph.edges = 7 :=
    UniformHypergraph.card_edges_fanoLinearHypergraph
  have hdens : linearDensity UniformHypergraph.fanoLinearHypergraph = 1 := by
    rw [linearDensity_def, hcard, Fintype.card_fin]
    norm_num [Nat.choose]
  refine ⟨hlin, hdens, by linarith, by simp; norm_num, ?_⟩
  rw [hasConfig_iff]
  obtain ⟨F, hFsub, hFcard⟩ :=
    exists_subset_card_eq (by omega : 4 ≤ #UniformHypergraph.fanoLinearHypergraph.edges)
  refine ⟨F, hFsub, hFcard, ?_⟩
  have hle : #(F.biUnion id) ≤ Fintype.card (Fin 7) := card_le_univ _
  simpa using hle

end NonVacuity

end Papers.arxiv_2508_09841
