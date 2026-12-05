module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Veronica Phan, "A simple proof that the edge density of Fon-der-Flaass (3,4)-graph is >=
(7/16)(1-o(1))", arXiv:2507.17666v1 (2025-07-23), https://arxiv.org/abs/2507.17666v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2507_17666/README.md. -/

public import Papers.arxiv_2507_17666.Defs

/-!
# Reduction of `L_{CF}(Γ)` to `L_{BF}(G(Γ))` (`arXiv:2507.17666`, Section 2)

Proves the directed-to-undirected Lagrangian inequality (Lemma  of
`arXiv:2507.17666`):
for every oriented digraph `Γ` on a finite vertex type `V` and every probability weight assignment
`w : V → ℝ` (`∀ x, 0 ≤ w x`, `∑ x, w x = 1`),
`cfLagrangian Γ w ≤ bfLagrangian Γ.toSimpleGraphInclusive w`.

## Main declarations

- `complFdfHypergraph_edges_subset_bfHypergraph`: every edge of `complFdfHypergraph Γ` is an edge of
  `bfHypergraph Γ.toSimpleGraphInclusive`.
- `mem_edges_bfHypergraph_sdiff_complFdfHypergraph_iff`: characterization of `3`-subsets in
  `(bfHypergraph Γ.toSimpleGraphInclusive).edges \ (complFdfHypergraph Γ).edges` for oriented `Γ`.
- `bfLagrangian_sub_cfLagrangian_eq`: exact algebraic difference identity expressing
  `bfLagrangian Γ.toSimpleGraphInclusive w - cfLagrangian Γ w` as
  `(1 / 2) * ∑ x, w x * (∑ y, [Γ.Adj x y] * w y) ^ 2` minus
  `(1 / 2) * (∑ x, ∑ y, [Γ.Adj x y] * w x * w y) ^ 2`.
- `cfLagrangian_le_bfLagrangian`: Lemma
  (`cfLagrangian Γ w ≤ bfLagrangian Γ.toSimpleGraphInclusive w` on probability weights for
  oriented `Γ`).
- `cfLagrangian_le_bfLagrangian_fin3_witness`: concrete non-vacuous witness on `Fin 3` showing
  both strict inequality on a directed `2`-path and equality on a directed `3`-cycle.

## Source correspondence

`main.tex`:
- Section 2: `complFdfHypergraph_edges_subset_bfHypergraph`,
  `mem_edges_bfHypergraph_sdiff_complFdfHypergraph_iff`, `bfLagrangian_sub_cfLagrangian_eq`,
  `cfLagrangian_le_bfLagrangian`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2507_17666

section UndirectedReduction

variable {V : Type*}

/-- Every edge of `complFdfHypergraph Γ` is an edge of
`bfHypergraph Γ.toSimpleGraphInclusive`. -/
lemma complFdfHypergraph_edges_subset_bfHypergraph [Fintype V] (Γ : Digraph V) :
    (complFdfHypergraph Γ).edges ⊆ (bfHypergraph Γ.toSimpleGraphInclusive).edges := by
  classical
  intro e he
  rw [Digraph.mem_complFdfHypergraph_edges_iff] at he
  exact mem_bfHypergraph_edges_iff.mpr ⟨he.1, he.2.1⟩

/-- For an oriented digraph `Γ`, the edges in `BF(G(Γ)) \ CF(Γ)` are precisely the `3`-subsets
`e` containing a unique vertex `x` with outgoing arcs to both other vertices in `e`. -/
lemma mem_edges_bfHypergraph_sdiff_complFdfHypergraph_iff [Fintype V] [DecidableEq V]
    {Γ : Digraph V} (hΓ : Γ.IsOriented) {e : Finset V} :
    e ∈ (bfHypergraph Γ.toSimpleGraphInclusive).edges \ (complFdfHypergraph Γ).edges ↔
      #e = 3 ∧ ∃! x ∈ e, ∃ y ∈ e, ∃ z ∈ e, y ≠ z ∧ Γ.Adj x y ∧ Γ.Adj x z := by
  classical
  simp only [mem_sdiff, mem_bfHypergraph_edges_iff, Digraph.mem_complFdfHypergraph_edges_iff]
  constructor
  · rintro ⟨⟨he3, he2⟩, hnot⟩
    refine ⟨he3, ?_⟩
    have hhex : ∃ x ∈ e, ∃ y ∈ e, ∃ z ∈ e,
        x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Γ.Adj x y ∧ Γ.Adj x z := by
      by_contra hno
      push Not at hno
      exact hnot ⟨he3, he2, fun x hx y hy z hz hxy hyz hxz hadj ↦
        hno x hx y hy z hz hxy hyz hxz hadj.1 hadj.2⟩
    rcases hhex with ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hadj1, hadj2⟩
    refine ⟨x, ⟨hx, y, hy, z, hz, hyz, hadj1, hadj2⟩, ?_⟩
    rintro x' ⟨hx', y', hy', z', hz', hyz', hadj1', hadj2'⟩
    by_contra hne
    have he_eq : e = {x, y, z} := by
      symm
      refine eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      · simp [he3, hxy, hxz, hyz]
    rw [he_eq] at hx' hy' hz'
    simp only [mem_insert, mem_singleton] at hx' hy' hz'
    have hxy' : x' ≠ y' := hΓ.isLoopless.ne_of_adj hadj1'
    have hxz' : x' ≠ z' := hΓ.isLoopless.ne_of_adj hadj2'
    rcases hx' with rfl | rfl | rfl
    · exact hne rfl
    · rcases hy' with rfl | rfl | rfl
      · exact hΓ.not_adj_symm hadj1 hadj1'
      · exact hxy' rfl
      · rcases hz' with rfl | rfl | rfl
        · exact hΓ.not_adj_symm hadj1 hadj2'
        · exact hxz' rfl
        · exact hyz' rfl
    · rcases hy' with rfl | rfl | rfl
      · exact hΓ.not_adj_symm hadj2 hadj1'
      · rcases hz' with rfl | rfl | rfl
        · exact hΓ.not_adj_symm hadj2 hadj2'
        · exact hyz' rfl
        · exact hxz' rfl
      · exact hxy' rfl
  · rintro ⟨he3, x, ⟨hx, y, hy, z, hz, hyz, hadj1, hadj2⟩, -⟩
    have hxy : x ≠ y := hΓ.isLoopless.ne_of_adj hadj1
    have hxz : x ≠ z := hΓ.isLoopless.ne_of_adj hadj2
    have hGxy : Γ.toSimpleGraphInclusive.Adj x y := ⟨hxy, .inl hadj1⟩
    have hGxz : Γ.toSimpleGraphInclusive.Adj x z := ⟨hxz, .inl hadj2⟩
    have he2 : 2 ≤ inducedEdgeCount Γ.toSimpleGraphInclusive e :=
      (two_le_inducedEdgeCount_iff_three he3).mpr
        ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hGxy, hGxz⟩
    refine ⟨⟨he3, he2⟩, fun h ↦ ?_⟩
    exact h.2.2 x hx y hy z hz hxy hyz hxz ⟨hadj1, hadj2⟩

private lemma two_mul_sum_powersetCard_two (S : Finset V) (w : V → ℝ) :
    2 * ∑ p ∈ S.powersetCard 2, ∏ v ∈ p, w v + ∑ y ∈ S, (w y) ^ 2 = (∑ y ∈ S, w y) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hempty : (∅ : Finset V).powersetCard 2 = ∅ := by
      ext p
      simp only [mem_powersetCard, subset_empty, notMem_empty, iff_false]
      rintro ⟨rfl, h⟩
      simp at h
    simp [hempty]
  | @insert a S ha ih =>
    have hpow : (insert a S).powersetCard 2 =
        S.powersetCard 2 ∪ S.image (fun y ↦ ({a, y} : Finset V)) := by
      ext p
      simp only [mem_powersetCard, mem_union, mem_image]
      constructor
      · rintro ⟨hpSub, hp2⟩
        by_cases ha_mem : a ∈ p
        · right
          have hecard : #(p.erase a) = 1 := by rw [card_erase_of_mem ha_mem, hp2]
          rcases card_eq_one.mp hecard with ⟨y, hy⟩
          have hyS : y ∈ S := by
            have hmem : y ∈ p := mem_of_mem_erase (by rw [hy]; exact mem_singleton_self y)
            rcases mem_insert.mp (hpSub hmem) with hya | hyS
            · exfalso
              have hmem_erase : a ∈ p.erase a := by
                rw [hy, hya]
                exact mem_singleton_self a
              exact notMem_erase a p hmem_erase
            · exact hyS
          refine ⟨y, hyS, ?_⟩
          rw [← insert_erase ha_mem, hy]
        · refine Or.inl ⟨fun x hx ↦ ?_, hp2⟩
          exact (mem_insert.mp (hpSub hx)).resolve_left fun hxa ↦ ha_mem (hxa ▸ hx)
      · rintro (⟨hpS, hp2⟩ | ⟨y, hyS, rfl⟩)
        · exact ⟨hpS.trans (subset_insert a S), hp2⟩
        · have hay : a ≠ y := fun h ↦ ha (h ▸ hyS)
          refine ⟨insert_subset_iff.mpr ⟨mem_insert_self _ _, fun z hz ↦ ?_⟩, card_pair hay⟩
          rw [mem_singleton.mp hz]
          exact mem_insert_of_mem hyS
    have hdisj : Disjoint (S.powersetCard 2) (S.image (fun y ↦ ({a, y} : Finset V))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases mem_image.mp hp2 with ⟨y, _, rfl⟩
      exact ha ((mem_powersetCard.mp hp1).1 (mem_insert_self a {y}))
    have hinj : Set.InjOn (fun y ↦ ({a, y} : Finset V)) S := by
      intro y₁ hy₁ y₂ hy₂ hEq
      have hy1_mem : y₁ ∈ ({a, y₂} : Finset V) := by
        change y₁ ∈ (fun y ↦ ({a, y} : Finset V)) y₂
        rw [← hEq]
        simp
      simp only [mem_insert, mem_singleton] at hy1_mem
      rcases hy1_mem with rfl | rfl
      · exact absurd hy₁ ha
      · rfl
    have hsum_img :
        ∑ p ∈ S.image (fun y ↦ ({a, y} : Finset V)), ∏ v ∈ p, w v = w a * ∑ y ∈ S, w y := by
      rw [sum_image hinj, mul_sum]
      refine sum_congr rfl fun y hy ↦ ?_
      exact prod_pair (fun h ↦ ha (h ▸ hy))
    rw [hpow, sum_union hdisj, hsum_img, sum_insert ha, sum_insert ha]
    linarith [ih]

private lemma sum_adj_toSimpleGraphInclusive_eq [Fintype V] {Γ : Digraph V} (hΓ : Γ.IsOriented)
    [DecidableRel Γ.Adj] [DecidableRel Γ.toSimpleGraphInclusive.Adj] (f : V → V → ℝ) :
    ∑ x : V, ∑ y : V, (if Γ.toSimpleGraphInclusive.Adj x y then f x y else 0) =
      (∑ x : V, ∑ y : V, if Γ.Adj x y then f x y else 0) +
        (∑ x : V, ∑ y : V, if Γ.Adj x y then f y x else 0) := by
  have hterm : ∀ x y : V,
      (if Γ.toSimpleGraphInclusive.Adj x y then f x y else 0) =
        (if Γ.Adj x y then f x y else 0) + (if Γ.Adj y x then f x y else 0) := by
    intro x y
    have hiff : Γ.toSimpleGraphInclusive.Adj x y ↔ Γ.Adj x y ∨ Γ.Adj y x := by
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      exact ⟨And.right, fun h ↦ ⟨h.elim hΓ.isLoopless.ne_of_adj
        (fun hvu ↦ (hΓ.isLoopless.ne_of_adj hvu).symm), h⟩⟩
    by_cases hxy : Γ.Adj x y <;> by_cases hyx : Γ.Adj y x
    · exact absurd hyx (hΓ.not_adj_symm hxy)
    · simp [hiff, hxy, hyx]
    · simp [hiff, hxy, hyx]
    · simp [hiff, hxy, hyx]
  simp_rw [hterm, sum_add_distrib]
  congr 1
  exact sum_comm

private lemma mem_sdiff_of_out_pair [Fintype V] [DecidableEq V] {Γ : Digraph V}
    (hΓ : Γ.IsOriented) [DecidableRel Γ.Adj] {x : V} {p : Finset V}
    (hp : p ∈ (univ.filter fun y : V ↦ Γ.Adj x y).powersetCard 2) :
    insert x p ∈ (bfHypergraph Γ.toSimpleGraphInclusive).edges \ (complFdfHypergraph Γ).edges ∧
      (∀ x', x' ∈ insert x p ∧
        (∃ y ∈ insert x p, ∃ z ∈ insert x p, y ≠ z ∧ Γ.Adj x' y ∧ Γ.Adj x' z) → x' = x) := by
  rcases mem_powersetCard.mp hp with ⟨hpSub, hp2⟩
  have hxnot : x ∉ p := fun hx ↦
    hΓ.isLoopless.not_adj_self x (mem_filter.mp (hpSub hx)).2
  have he3 : #(insert x p) = 3 := by rw [card_insert_of_notMem hxnot, hp2]
  rcases card_eq_two.mp hp2 with ⟨y, z, hyz, hp_eq⟩
  have hy_mem : y ∈ p := by rw [hp_eq]; exact mem_insert_self y {z}
  have hz_mem : z ∈ p := by rw [hp_eq]; exact mem_insert_of_mem (mem_singleton_self z)
  have hy_adj : Γ.Adj x y := (mem_filter.mp (hpSub hy_mem)).2
  have hz_adj : Γ.Adj x z := (mem_filter.mp (hpSub hz_mem)).2
  have huniq : ∀ x', x' ∈ insert x p ∧
      (∃ y' ∈ insert x p, ∃ z' ∈ insert x p, y' ≠ z' ∧ Γ.Adj x' y' ∧ Γ.Adj x' z') → x' = x := by
    rintro x' ⟨hx', y', hy', z', hz', hyz', hadj1', hadj2'⟩
    by_contra hne
    rw [hp_eq] at hx' hy' hz'
    simp only [mem_insert, mem_singleton] at hx' hy' hz'
    have hxy' : x' ≠ y' := hΓ.isLoopless.ne_of_adj hadj1'
    have hxz' : x' ≠ z' := hΓ.isLoopless.ne_of_adj hadj2'
    rcases hx' with rfl | rfl | rfl
    · exact hne rfl
    · rcases hy' with rfl | rfl | rfl
      · exact hΓ.not_adj_symm hy_adj hadj1'
      · exact hxy' rfl
      · rcases hz' with rfl | rfl | rfl
        · exact hΓ.not_adj_symm hy_adj hadj2'
        · exact hxz' rfl
        · exact hyz' rfl
    · rcases hy' with rfl | rfl | rfl
      · exact hΓ.not_adj_symm hz_adj hadj1'
      · rcases hz' with rfl | rfl | rfl
        · exact hΓ.not_adj_symm hz_adj hadj2'
        · exact hyz' rfl
        · exact hxz' rfl
      · exact hxy' rfl
  refine ⟨(mem_edges_bfHypergraph_sdiff_complFdfHypergraph_iff hΓ).mpr ⟨he3, ?_⟩, huniq⟩
  refine ⟨x, ⟨mem_insert_self _ _, y, mem_insert_of_mem hy_mem, z, mem_insert_of_mem hz_mem,
    hyz, hy_adj, hz_adj⟩, fun x' hx' ↦ huniq x' hx'⟩

private lemma sum_edges_bfHypergraph_sdiff_complFdfHypergraph_eq [Fintype V] [DecidableEq V]
    {Γ : Digraph V} (hΓ : Γ.IsOriented) [DecidableRel Γ.Adj] (w : V → ℝ) :
    ∑ e ∈ (bfHypergraph Γ.toSimpleGraphInclusive).edges \ (complFdfHypergraph Γ).edges,
        ∏ v ∈ e, w v =
      ∑ x : V, w x * ∑ p ∈ (univ.filter fun y : V ↦ Γ.Adj x y).powersetCard 2, ∏ v ∈ p, w v := by
  let N : V → Finset (Finset V) := fun x ↦ (univ.filter fun y : V ↦ Γ.Adj x y).powersetCard 2
  have hsigma :
      ∑ x : V, w x * ∑ p ∈ N x, ∏ v ∈ p, w v =
        ∑ s ∈ (univ : Finset V).sigma N, ∏ v ∈ insert s.1 s.2, w v := by
    rw [sum_sigma]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    have hxnot : x ∉ p := fun hx ↦
      hΓ.isLoopless.not_adj_self x (mem_filter.mp ((mem_powersetCard.mp hp).1 hx)).2
    rw [prod_insert hxnot]
  rw [hsigma]
  symm
  refine sum_bij (fun s _ ↦ insert s.1 s.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨x, p⟩ hs
    exact (mem_sdiff_of_out_pair hΓ (mem_sigma.mp hs).2).1
  · rintro ⟨x₁, p₁⟩ hs₁ ⟨x₂, p₂⟩ hs₂ hEq
    rcases mem_sigma.mp hs₁ with ⟨_, hp₁⟩
    rcases mem_sigma.mp hs₂ with ⟨_, hp₂⟩
    dsimp only at hEq hp₁ hp₂
    have hx1not : x₁ ∉ p₁ := fun hx ↦
      hΓ.isLoopless.not_adj_self x₁ (mem_filter.mp ((mem_powersetCard.mp hp₁).1 hx)).2
    have hx2not : x₂ ∉ p₂ := fun hx ↦
      hΓ.isLoopless.not_adj_self x₂ (mem_filter.mp ((mem_powersetCard.mp hp₂).1 hx)).2
    obtain ⟨_, huniq1⟩ := mem_sdiff_of_out_pair hΓ hp₁
    rcases mem_powersetCard.mp hp₂ with ⟨hsub2, hp2⟩
    rcases card_eq_two.mp hp2 with ⟨y₂, z₂, hyz2, hp2_eq⟩
    have hy2_mem : y₂ ∈ p₂ := by rw [hp2_eq]; exact mem_insert_self y₂ {z₂}
    have hz2_mem : z₂ ∈ p₂ := by rw [hp2_eq]; exact mem_insert_of_mem (mem_singleton_self z₂)
    have hx_eq : x₂ = x₁ := by
      refine huniq1 x₂ ⟨?_, y₂, ?_, z₂, ?_, hyz2,
        (mem_filter.mp (hsub2 hy2_mem)).2, (mem_filter.mp (hsub2 hz2_mem)).2⟩
      · rw [hEq]; exact mem_insert_self _ _
      · rw [hEq]; exact mem_insert_of_mem hy2_mem
      · rw [hEq]; exact mem_insert_of_mem hz2_mem
    subst hx_eq
    have hp_eq : p₁ = p₂ := by
      have h := congrArg (fun t ↦ t.erase x₂) hEq
      simpa [erase_insert hx1not, erase_insert hx2not] using h
    subst hp_eq
    rfl
  · intro e he
    rcases (mem_edges_bfHypergraph_sdiff_complFdfHypergraph_iff hΓ).mp he with
      ⟨he3, x, ⟨hx, y, hy, z, hz, hyz, hadj1, hadj2⟩, _⟩
    refine ⟨⟨x, e.erase x⟩, mem_sigma.mpr ⟨mem_univ x, mem_powersetCard.mpr ⟨?_, ?_⟩⟩,
      insert_erase hx⟩
    · intro u hu
      rcases mem_erase.mp hu with ⟨hux, hue⟩
      have hxy : x ≠ y := hΓ.isLoopless.ne_of_adj hadj1
      have hxz : x ≠ z := hΓ.isLoopless.ne_of_adj hadj2
      have he_eq : e = {x, y, z} := by
        symm
        refine eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        · simp [he3, hxy, hxz, hyz]
      rw [he_eq] at hue
      simp only [mem_insert, mem_singleton] at hue
      refine mem_filter.mpr ⟨mem_univ u, ?_⟩
      rcases hue with rfl | rfl | rfl
      · exact absurd rfl hux
      · exact hadj1
      · exact hadj2
    · rw [card_erase_of_mem hx, he3]

/-- Exact algebraic identity for `bfLagrangian Γ.toSimpleGraphInclusive w - cfLagrangian Γ w`
on any oriented digraph `Γ`. -/
theorem bfLagrangian_sub_cfLagrangian_eq [Fintype V] {Γ : Digraph V} (hΓ : Γ.IsOriented)
    [DecidableRel Γ.Adj] (w : V → ℝ) :
    bfLagrangian Γ.toSimpleGraphInclusive w - cfLagrangian Γ w =
      ((1 : ℝ) / 2) * ∑ x : V, w x * (∑ y : V, if Γ.Adj x y then w y else 0) ^ 2 -
        ((1 : ℝ) / 2) * (∑ x : V, ∑ y : V, if Γ.Adj x y then w x * w y else 0) ^ 2 := by
  classical
  rw [bfLagrangian_eq_double_sum, cfLagrangian_eq_sum,
    TauCeti.UniformHypergraph.lagrangianPoly_def, TauCeti.UniformHypergraph.lagrangianPoly_def]
  have hsdiff :
      (∑ e ∈ (bfHypergraph Γ.toSimpleGraphInclusive).edges, ∏ v ∈ e, w v) -
          (∑ e ∈ (complFdfHypergraph Γ).edges, ∏ v ∈ e, w v) =
        ∑ e ∈ (bfHypergraph Γ.toSimpleGraphInclusive).edges \ (complFdfHypergraph Γ).edges,
          ∏ v ∈ e, w v := by
    rw [← sum_sdiff (complFdfHypergraph_edges_subset_bfHypergraph Γ)]
    ring
  have hpair_sq :
      ∑ x : V, ∑ y : V, (if Γ.toSimpleGraphInclusive.Adj x y then (w x) ^ 2 * w y else 0) -
          ∑ x : V, ∑ y : V, (if Γ.Adj x y then (w x) ^ 2 * w y else 0) =
        ∑ x : V, w x * ∑ y ∈ univ.filter (fun y ↦ Γ.Adj x y), (w y) ^ 2 := by
    rw [sum_adj_toSimpleGraphInclusive_eq hΓ (fun x y ↦ (w x) ^ 2 * w y)]
    rw [add_sub_cancel_left]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum, ← sum_filter]
    refine sum_congr rfl fun y _ ↦ ?_
    ring
  have hprod_sum :
      ((1 : ℝ) / 8) *
          (∑ x : V, ∑ y : V, if Γ.toSimpleGraphInclusive.Adj x y then w x * w y else 0) ^ 2 =
        ((1 : ℝ) / 2) * (∑ x : V, ∑ y : V, if Γ.Adj x y then w x * w y else 0) ^ 2 := by
    rw [sum_adj_toSimpleGraphInclusive_eq hΓ (fun x y ↦ w x * w y)]
    have hcomm :
        ∑ x : V, ∑ y : V, (if Γ.Adj x y then w y * w x else 0) =
          ∑ x : V, ∑ y : V, (if Γ.Adj x y then w x * w y else 0) := by
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    rw [hcomm]
    ring
  have hhyp :
      (∑ e ∈ (bfHypergraph Γ.toSimpleGraphInclusive).edges \ (complFdfHypergraph Γ).edges,
          ∏ v ∈ e, w v) +
          ((1 : ℝ) / 2) *
            ∑ x : V, w x * ∑ y ∈ univ.filter (fun y ↦ Γ.Adj x y), (w y) ^ 2 =
        ((1 : ℝ) / 2) * ∑ x : V, w x * (∑ y : V, if Γ.Adj x y then w y else 0) ^ 2 := by
    rw [sum_edges_bfHypergraph_sdiff_complFdfHypergraph_eq hΓ]
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    have h2 := two_mul_sum_powersetCard_two (univ.filter fun y : V ↦ Γ.Adj x y) w
    have hfilt : ∑ y ∈ univ.filter (fun y : V ↦ Γ.Adj x y), w y =
        ∑ y : V, if Γ.Adj x y then w y else 0 := by
      rw [sum_filter]
    rw [hfilt] at h2
    calc w x * ∑ p ∈ (univ.filter fun y : V ↦ Γ.Adj x y).powersetCard 2, ∏ v ∈ p, w v +
          ((1 : ℝ) / 2) * (w x * ∑ y ∈ univ.filter (fun y : V ↦ Γ.Adj x y), (w y) ^ 2)
        = ((1 : ℝ) / 2) * (w x *
            (2 * ∑ p ∈ (univ.filter fun y : V ↦ Γ.Adj x y).powersetCard 2, ∏ v ∈ p, w v +
              ∑ y ∈ univ.filter (fun y : V ↦ Γ.Adj x y), (w y) ^ 2)) := by ring
      _ = ((1 : ℝ) / 2) * (w x * (∑ y : V, if Γ.Adj x y then w y else 0) ^ 2) := by rw [h2]
  have hmain_sub :
      (∑ e ∈ (bfHypergraph Γ.toSimpleGraphInclusive).edges, ∏ v ∈ e, w v +
          (1 : ℝ) / 2 *
            ∑ x : V, ∑ y : V, (if Γ.toSimpleGraphInclusive.Adj x y then w x ^ 2 * w y else 0) -
          (1 : ℝ) / 8 *
            (∑ x : V, ∑ y : V, if Γ.toSimpleGraphInclusive.Adj x y then w x * w y else 0) ^ 2) -
        (∑ e ∈ (complFdfHypergraph Γ).edges, ∏ v ∈ e, w v +
          (1 : ℝ) / 2 * ∑ x : V, ∑ y : V, if Γ.Adj x y then w x ^ 2 * w y else 0) =
        ((∑ e ∈ (bfHypergraph Γ.toSimpleGraphInclusive).edges, ∏ v ∈ e, w v -
            ∑ e ∈ (complFdfHypergraph Γ).edges, ∏ v ∈ e, w v) +
          ((1 : ℝ) / 2) *
            (∑ x : V, ∑ y : V, (if Γ.toSimpleGraphInclusive.Adj x y then w x ^ 2 * w y else 0) -
              ∑ x : V, ∑ y : V, if Γ.Adj x y then w x ^ 2 * w y else 0)) -
          ((1 : ℝ) / 8 *
            (∑ x : V, ∑ y : V, if Γ.toSimpleGraphInclusive.Adj x y then w x * w y else 0) ^ 2) := by
    ring
  rw [hmain_sub, hsdiff, hpair_sq, hhyp, hprod_sum]

/-- **Directed-to-undirected Lagrangian inequality**: for any oriented digraph
`Γ` on a finite vertex type `V` and any probability weight assignment `w : V → ℝ` (`∀ x, 0 ≤ w x`,
`∑ x, w x = 1`), `cfLagrangian Γ w ≤ bfLagrangian Γ.toSimpleGraphInclusive w`. -/
theorem cfLagrangian_le_bfLagrangian [Fintype V] {Γ : Digraph V} (hΓ : Γ.IsOriented)
    {w : V → ℝ} (hw_nonneg : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) :
    cfLagrangian Γ w ≤ bfLagrangian Γ.toSimpleGraphInclusive w := by
  classical
  rw [← sub_nonneg, bfLagrangian_sub_cfLagrangian_eq hΓ]
  let d : V → ℝ := fun x ↦ ∑ y : V, if Γ.Adj x y then w y else 0
  have hcs_nonneg : 0 ≤ ∑ x : V, ∑ y : V, w x * w y * (d x - d y) ^ 2 :=
    sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg (hw_nonneg x) (hw_nonneg y)) (sq_nonneg _)
  have hexpand :
      ∑ x : V, ∑ y : V, w x * w y * (d x - d y) ^ 2 =
        2 * (∑ x : V, w x) * (∑ x : V, w x * (d x) ^ 2) -
          2 * (∑ x : V, w x * d x) ^ 2 := by
    have hterm : ∀ x y : V,
        w x * w y * (d x - d y) ^ 2 =
          w x * (d x) ^ 2 * w y + w x * (w y * (d y) ^ 2) - 2 * ((w x * d x) * (w y * d y)) := by
      intro x y; ring
    simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  have hwd : ∑ x : V, w x * d x = ∑ x : V, ∑ y : V, if Γ.Adj x y then w x * w y else 0 := by
    refine sum_congr rfl fun x _ ↦ ?_
    dsimp only [d]
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring
  rw [hexpand, hw_sum, mul_one, hwd] at hcs_nonneg
  dsimp only [d] at hcs_nonneg
  linarith

/-- Non-vacuous witness on `Fin 3` verifying `cfLagrangian_le_bfLagrangian` with both strict
inequality (on a directed `2`-path `0 → 1 → 2`) and equality (on the balanced `3`-cycle
`0 → 1 → 2 → 0` with uniform weights `1 / 3`). -/
theorem cfLagrangian_le_bfLagrangian_fin3_witness :
    let P2 : Digraph (Fin 3) := ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)⟩
    let C3 : Digraph (Fin 3) := ⟨fun i j ↦ (i.val + 1) % 3 = j.val⟩
    let w : Fin 3 → ℝ := fun _ ↦ (1 : ℝ) / 3
    P2.IsOriented ∧ C3.IsOriented ∧
      cfLagrangian P2 w < bfLagrangian P2.toSimpleGraphInclusive w ∧
      cfLagrangian C3 w = bfLagrangian C3.toSimpleGraphInclusive w := by
  intro P2 C3 w
  have hP2 : P2.IsOriented := by
    intro i j hij hji
    fin_cases i <;> fin_cases j <;> simp_all [P2]
  have hC3 : C3.IsOriented := by
    intro i j hij hji
    fin_cases i <;> fin_cases j <;> simp_all [C3]
  have hdiffP2 := bfLagrangian_sub_cfLagrangian_eq hP2 w
  have hdiffC3 := bfLagrangian_sub_cfLagrangian_eq hC3 w
  have hltP2 : cfLagrangian P2 w < bfLagrangian P2.toSimpleGraphInclusive w := by
    have hcalc : bfLagrangian P2.toSimpleGraphInclusive w - cfLagrangian P2 w = (1 : ℝ) / 81 := by
      rw [hdiffP2]
      simp only [Fin.sum_univ_three, P2, w, Fin.isValue, Fin.ext_iff, Fin.val_zero, Fin.val_one,
        Fin.val_two]
      norm_num
    linarith
  have heqC3 : cfLagrangian C3 w = bfLagrangian C3.toSimpleGraphInclusive w := by
    have hcalc : bfLagrangian C3.toSimpleGraphInclusive w - cfLagrangian C3 w = 0 := by
      rw [hdiffC3]
      simp only [Fin.sum_univ_three, C3, w, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
    linarith
  exact ⟨hP2, hC3, hltP2, heqC3⟩

end UndirectedReduction

end Papers.arxiv_2507_17666
