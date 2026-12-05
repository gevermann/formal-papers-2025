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

public import Papers.arxiv_2508_09841.Defs

/-!
# Preliminary Counting and Degree Bounds for the Bow-Tie Graph

Formalization of Section 2 of Giovanne Santos and Mykhaylo Tyomkyn, "The Brown-Erdős-Sós
conjecture in dense triple systems" (`arXiv:2508.09841`, `BES_dense.tex` lines 192–338), under
standard Lean axioms:

- **Lemma 2.1 (`lemma:triangles`)**: `two_mul_cherryCount_le_three_mul_triangleCount_add` and
  `three_mul_triangleCount_ge`.
- **Lemma 2.2 (`obs:upper_vtx_b`)**: `four_mul_card_bowTieVertex_le_cherryCount`.
- **Lemma 2.3 (`lemma:eB`)**: `bowTieGraph_degree_le_eight`, `bowTieGraph_maxDegree_le_eight`,
  `card_bowTieGraph_edges_add_three_mul`, and `card_bowTieGraph_edges_eq_real`.
- **Lemma 2.5 (`lemma:bowties`)**: `card_bowTieVertex_eq_sum_choose`,
  `card_bowTieVertex_ge_of_linearDensity`, and `exists_card_bowTieVertex_ge`.
- **Lemma 2.4 (`lemma:avg_degree`)**: counterexample `lemma_avg_degree_counterexample` on `Fin 5`
  (when `δ * (n - 1) ≤ 1`), sharp repair `bowTieGraph_averageDegree_ge` (requiring `0 < δ` and
  `1 < δ * (n - 1)`), and second assertion `exists_bowTieGraph_averageDegree_ge_six_add`.
-/

public section

namespace Papers.arxiv_2508_09841

open Finset TauCeti

variable {V : Type*}

/-! ### File-local combinatorial helpers -/

private lemma pair_eq_pair_cases {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b)
    (h : ({a, b} : Finset α) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Finset α) := h ▸ mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self b)
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩

private lemma sym2_ne_triple {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    s(a, b) ≠ s(b, c) ∧ s(a, b) ≠ s(a, c) ∧ s(b, c) ≠ s(a, c) :=
  ⟨fun h ↦ Or.elim (Sym2.eq_iff.mp h) (fun p ↦ hab p.1) (fun p ↦ hac p.1),
   fun h ↦ Or.elim (Sym2.eq_iff.mp h) (fun p ↦ hbc p.2) (fun p ↦ hac p.1),
   fun h ↦ Or.elim (Sym2.eq_iff.mp h) (fun p ↦ hab p.1.symm) (fun p ↦ hbc p.1)⟩

private lemma bowTie_pair_props [DecidableEq V] {H : UniformHypergraph 3 V}
    {u : BowTieVertex H} {e f : Finset V} (hu : u.pair = {e, f}) :
    e ∈ H.edges ∧ f ∈ H.edges ∧ e ≠ f := by
  rcases Finset.mem_powersetCard.mp u.mem_powersetCard with ⟨hsub, hcard⟩
  refine ⟨hsub (hu ▸ mem_insert_self e {f}),
    hsub (hu ▸ mem_insert_of_mem (mem_singleton_self f)), fun h ↦ ?_⟩
  subst h; rw [hu, pair_eq_singleton, card_singleton] at hcard; omega

private lemma inter_eq_singleton_of_isLinear [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) {e f : Finset V} {z : V}
    (he : e ∈ H.edges) (hf : f ∈ H.edges) (hne : e ≠ f) (hze : z ∈ e) (hzf : z ∈ f) :
    e ∩ f = {z} := by
  ext y; simp only [mem_inter, mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ by_contra fun hy ↦ hne (hH.eq_of_pair_subset he hf hy h1 hze h2 hzf),
    fun h ↦ h ▸ ⟨hze, hzf⟩⟩

/-! ### Triangle and cherry inequality for finite simple graphs -/

private lemma local_three_vertex_ineq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {s : Finset V} (hs : #s = 3) :
    2 * #((cherryFinset G).filter fun c ↦ insert c.1 c.2 = s) ≤
      3 * (if s ∈ G.cliqueFinset 3 then 1 else 0) +
        #(G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ s) := by
  rcases Finset.card_eq_three.mp hs with ⟨a, b, c, hab, hac, hbc, rfl⟩
  rcases sym2_ne_triple hab hac hbc with ⟨hne1, hne2, hne3⟩
  have he_set : G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ ({a, b, c} : Finset V)) =
      ({s(a, b), s(b, c), s(a, c)} : Finset (Sym2 V)).filter (· ∈ G.edgeFinset) := by
    ext e; induction e using Sym2.ind with
    | _ u w =>
      simp only [mem_filter, SimpleGraph.mem_edgeFinset, mem_insert, mem_singleton, Sym2.mem_iff,
        forall_eq_or_imp, forall_eq, Sym2.eq_iff]
      refine ⟨fun ⟨hadj, hu, hw⟩ ↦ ⟨?_, hadj⟩, fun ⟨heq, hadj⟩ ↦ ⟨hadj, ?_⟩⟩
      · have hne := G.ne_of_adj hadj
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
          first | exact absurd rfl hne | tauto
      · rcases heq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hcard_e : #(G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ ({a, b, c} : Finset V)) =
      (if G.Adj a b then 1 else 0) + (if G.Adj b c then 1 else 0) +
        (if G.Adj a c then 1 else 0) := by
    rw [he_set, filter_insert, filter_insert, filter_singleton]
    simp only [SimpleGraph.mem_edgeFinset]
    by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj b c <;> by_cases h3 : G.Adj a c <;>
      simp [h1, h2, h3, hne1, hne2, hne3]
  have hc_set : (cherryFinset G).filter (fun p ↦ insert p.1 p.2 = ({a, b, c} : Finset V)) =
      ({(a, {b, c}), (b, {a, c}), (c, {a, b})} : Finset (V × Finset V)).filter
        (· ∈ cherryFinset G) := by
    ext ⟨v, p⟩; simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨hmem, hins⟩ ↦ ⟨?_, hmem⟩, fun ⟨heq, hmem⟩ ↦ ⟨hmem, ?_⟩⟩
    · rcases mem_cherryFinset_iff.mp hmem with ⟨_, hadj⟩
      have hp_eq : p = ({a, b, c} : Finset V).erase v := by
        rw [← hins, erase_insert (fun hv ↦ G.loopless.irrefl v (hadj v hv))]
      have hv_in : v ∈ ({a, b, c} : Finset V) := hins ▸ mem_insert_self v p
      simp only [mem_insert, mem_singleton] at hv_in
      rcases hv_in with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, by rw [hp_eq, erase_insert (by simp [hab, hac])]⟩
      · exact Or.inr (Or.inl ⟨rfl, by
          rw [hp_eq, insert_comm a v {c}, erase_insert (by simp [hab.symm, hbc])]⟩)
      · have hrew : ({a, b, v} : Finset V) = insert v {a, b} := by ext u; simp; tauto
        exact Or.inr (Or.inr ⟨rfl, by
          rw [hp_eq, hrew, erase_insert (by simp [hac.symm, hbc.symm])]⟩)
    · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ext u; simp only [mem_insert, mem_singleton]; tauto
      · ext u; simp only [mem_insert, mem_singleton]; tauto
  have hcard_c : #((cherryFinset G).filter fun p ↦ insert p.1 p.2 = ({a, b, c} : Finset V)) =
      (if G.Adj a b ∧ G.Adj a c then 1 else 0) + (if G.Adj a b ∧ G.Adj b c then 1 else 0) +
        (if G.Adj a c ∧ G.Adj b c then 1 else 0) := by
    rw [hc_set, filter_insert, filter_insert, filter_singleton]
    have ha_m : (a, ({b, c} : Finset V)) ∈ cherryFinset G ↔ G.Adj a b ∧ G.Adj a c := by
      rw [mem_cherryFinset_iff, card_pair hbc]; simp
    have hb_m : (b, ({a, c} : Finset V)) ∈ cherryFinset G ↔ G.Adj a b ∧ G.Adj b c := by
      rw [mem_cherryFinset_iff, card_pair hac]; simp [G.adj_comm]
    have hc_m : (c, ({a, b} : Finset V)) ∈ cherryFinset G ↔ G.Adj a c ∧ G.Adj b c := by
      rw [mem_cherryFinset_iff, card_pair hab]; simp [G.adj_comm]
    have hp1 : (a, ({b, c} : Finset V)) ≠ (b, ({a, c} : Finset V)) := by simp [hab]
    have hp2 : (a, ({b, c} : Finset V)) ≠ (c, ({a, b} : Finset V)) := by simp [hac]
    have hp3 : (b, ({a, c} : Finset V)) ≠ (c, ({a, b} : Finset V)) := by simp [hbc]
    by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj b c <;> by_cases h3 : G.Adj a c <;>
      simp [ha_m, hb_m, hc_m, h1, h2, h3, hp1, hp2, hp3]
  have hclique : ({a, b, c} : Finset V) ∈ G.cliqueFinset 3 ↔
      G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
    have hcard3 : #({a, b, c} : Finset V) = 3 := by
      rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
    simp only [hcard3, and_true, SimpleGraph.IsClique, Set.Pairwise, mem_coe, mem_insert,
      mem_singleton]
    refine ⟨fun h ↦ ⟨h (Or.inl rfl) (Or.inr (Or.inl rfl)) hab,
      h (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hbc,
      h (Or.inl rfl) (Or.inr (Or.inr rfl)) hac⟩, fun ⟨h1, h2, h3⟩ u hu w hw huw ↦ ?_⟩
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first | exact absurd rfl huw | exact h1 | exact h2 | exact h3 |
        exact h1.symm | exact h2.symm | exact h3.symm
  rw [hcard_e, hcard_c]; simp only [hclique]
  by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj b c <;> by_cases h3 : G.Adj a c <;>
    simp [h1, h2, h3]

private lemma sum_edgesIn_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ s ∈ (univ : Finset V).powersetCard 3, #(G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ s) =
      #G.edgeFinset * (Fintype.card V - 2) := by
  have hswap :
      ∑ s ∈ (univ : Finset V).powersetCard 3, #(G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ s) =
      ∑ e ∈ G.edgeFinset, #(((univ : Finset V).powersetCard 3).filter fun s ↦ ∀ v ∈ e, v ∈ s) := by
    simp only [card_filter]; exact sum_comm
  rw [hswap, ← sum_const_nat (m := Fintype.card V - 2)]
  intro e he; induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
    have hcard_er : #(((univ : Finset V).erase a).erase b) = Fintype.card V - 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
        card_erase_of_mem (mem_univ a), card_univ]; omega
    rw [← hcard_er]; symm
    refine card_bij (fun c _ ↦ ({a, b, c} : Finset V)) ?_ ?_ ?_
    · intro c hc
      refine mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, fun v hv ↦ ?_⟩
      · rw [card_insert_of_notMem (by simp [hab, (mem_erase.mp (mem_erase.mp hc).2).1.symm]),
          card_pair (mem_erase.mp hc).1.symm]
      · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
    · intro c₁ hc₁ c₂ _ hEq
      have hmem : c₁ ∈ ({a, b, c₂} : Finset V) := by rw [← hEq]; simp
      simp only [mem_insert, mem_singleton, (mem_erase.mp (mem_erase.mp hc₁).2).1,
        (mem_erase.mp hc₁).1, false_or] at hmem; exact hmem
    · intro s hs
      rcases mem_filter.mp hs with ⟨hpow, hmem⟩
      have ha_s := hmem a (Sym2.mem_mk_left a b); have hb_s := hmem b (Sym2.mem_mk_right a b)
      have hcard1 : #((s.erase a).erase b) = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb_s⟩), card_erase_of_mem ha_s,
          (Finset.mem_powersetCard.mp hpow).2]
      rcases Finset.card_eq_one.mp hcard1 with ⟨c, hc_eq⟩
      have hc_in : c ∈ (s.erase a).erase b := hc_eq ▸ mem_singleton_self c
      have hcb := (mem_erase.mp hc_in).1; have hca := (mem_erase.mp (mem_erase.mp hc_in).2).1
      have hc_s := (mem_erase.mp (mem_erase.mp hc_in).2).2
      refine ⟨c, mem_erase.mpr ⟨hcb, mem_erase.mpr ⟨hca, mem_univ c⟩⟩, ?_⟩
      have hsub : ({a, b, c} : Finset V) ⊆ s := fun x hx ↦ by
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
      have hcard_abc : #({a, b, c} : Finset V) = 3 := by
        rw [card_insert_of_notMem (by simp [hab, hca.symm]), card_pair hcb.symm]
      exact eq_of_subset_of_card_le hsub (by rw [(Finset.mem_powersetCard.mp hpow).2, hcard_abc])

/-- Natural-number form of the triangle-cherry inequality:
`2 * κ_cherry(G) ≤ 3 * κ_△(G) + e(G) * (|V| - 2)`. -/
theorem two_mul_cherryCount_le_three_mul_triangleCount_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * cherryCount G ≤ 3 * G.triangleCount + #G.edgeFinset * (Fintype.card V - 2) := by
  rw [cherryCount_eq_card_cherryFinset, SimpleGraph.triangleCount_def]
  let T3 : Finset (Finset V) := (univ : Finset V).powersetCard 3
  have hsum_cherry :
      ∑ s ∈ T3, #((cherryFinset G).filter fun c ↦ insert c.1 c.2 = s) = #(cherryFinset G) := by
    rw [← card_biUnion]
    · congr 1; ext c
      simp only [mem_biUnion, mem_filter, T3, Finset.mem_powersetCard, subset_univ, true_and]
      refine ⟨fun ⟨_, _, hc, _⟩ ↦ hc, fun hc ↦ ?_⟩
      rcases mem_cherryFinset_iff.mp hc with ⟨hcard, hadj⟩
      exact ⟨insert c.1 c.2, by
        rw [card_insert_of_notMem (fun h ↦ G.loopless.irrefl c.1 (hadj c.1 h)), hcard], hc, rfl⟩
    · intro s₁ _ s₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro c hc₁ hc₂; exact hne ((mem_filter.mp hc₁).2.symm.trans (mem_filter.mp hc₂).2)
  have hsum_tri :
      ∑ s ∈ T3, (if s ∈ G.cliqueFinset 3 then 1 else 0) = #(G.cliqueFinset 3) := by
    rw [← card_filter]; congr 1; ext s
    simp only [mem_filter, T3, Finset.mem_powersetCard, subset_univ, true_and,
      SimpleGraph.mem_cliqueFinset_iff]
    exact ⟨And.right, fun hs ↦ ⟨hs.card_eq, hs⟩⟩
  calc
    2 * #(cherryFinset G)
      = ∑ s ∈ T3, 2 * #((cherryFinset G).filter fun c ↦ insert c.1 c.2 = s) := by
          rw [← mul_sum, hsum_cherry]
    _ ≤ ∑ s ∈ T3, (3 * (if s ∈ G.cliqueFinset 3 then 1 else 0) +
          #(G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ s)) :=
          sum_le_sum fun s hs ↦ local_three_vertex_ineq G (Finset.mem_powersetCard.mp hs).2
    _ = 3 * #(G.cliqueFinset 3) + #G.edgeFinset * (Fintype.card V - 2) := by
          rw [sum_add_distrib, ← mul_sum, hsum_tri, sum_edgesIn_eq G]

/-- Real-valued triangle-cherry inequality:
`2 * κ_cherry(G) - e(G) * (|V| - 2) ≤ 3 * κ_△(G)`. -/
theorem three_mul_triangleCount_ge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (2 : ℝ) * (cherryCount G : ℝ) - (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 2) ≤
      3 * (G.triangleCount : ℝ) := by
  by_cases h2 : 2 ≤ Fintype.card V
  · have hreal : (2 : ℝ) * (cherryCount G : ℝ) ≤
        3 * (G.triangleCount : ℝ) + (#G.edgeFinset : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_cherryCount_le_three_mul_triangleCount_add G
    rw [Nat.cast_sub h2, Nat.cast_ofNat] at hreal; linarith
  · have hedge0 : #G.edgeFinset = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hle := card_le_univ ({a, b} : Finset V)
        rw [card_pair (G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he))] at hle; omega
    have hcherry0 : cherryCount G = 0 := by
      rw [cherryCount_eq_sum_choose]; refine sum_eq_zero fun v _ ↦ ?_
      have hdeg0 : G.degree v = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
        intro u hu; have hle := card_le_univ ({v, u} : Finset V)
        rw [card_pair (G.ne_of_adj ((G.mem_neighborFinset v u).mp hu))] at hle; omega
      simp [hdeg0]
    simp only [hedge0, hcherry0, Nat.cast_zero, mul_zero, zero_mul, sub_zero]; positivity

/-! ### Bow-tie vertices and cherries of the primal graph -/

private def bowTieCherries [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V)
    (u : BowTieVertex H) : Finset (V × Finset V) := by
  classical
  exact (cherryFinset H.primalGraph).filter fun c ↦
    ∃ e f, u.pair = {e, f} ∧ c.1 ∈ e ∩ f ∧
      ∃ a b, c.2 = {a, b} ∧ a ∈ e.erase c.1 ∧ b ∈ f.erase c.1

/-- For any linear `3`-graph `H`, `4 * |B_H| ≤ κ_cherry(U_H)`. -/
theorem four_mul_card_bowTieVertex_le_cherryCount {V : Type*} [Finite V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) :
    4 * Fintype.card (BowTieVertex H) ≤ cherryCount H.primalGraph := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [cherryCount_eq_card_cherryFinset]
  have hsub : (univ : Finset (BowTieVertex H)).biUnion (bowTieCherries H) ⊆
      cherryFinset H.primalGraph := fun c hc ↦
    let ⟨_, _, hcu⟩ := mem_biUnion.mp hc; (mem_filter.mp hcu).1
  have hdisj : ((univ : Finset (BowTieVertex H)) : Set (BowTieVertex H)).PairwiseDisjoint
      (bowTieCherries H) := fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ by
    rcases (mem_filter.mp hc₁).2 with ⟨e₁, f₁, hu₁, hx₁, a₁, b₁, hc2₁, ha₁, hb₁⟩
    rcases (mem_filter.mp hc₂).2 with ⟨e₂, f₂, hu₂, hx₂, a₂, b₂, hc2₂, ha₂, hb₂⟩
    rcases bowTie_pair_props hu₁ with ⟨he₁, hf₁, hne₁⟩
    rcases bowTie_pair_props hu₂ with ⟨he₂, hf₂, _⟩
    have hab₁ : a₁ ≠ b₁ := fun h ↦
      hne₁ (hH.eq_of_pair_subset he₁ hf₁ (mem_erase.mp ha₁).1 (mem_erase.mp ha₁).2
        (mem_inter.mp hx₁).1 (h ▸ (mem_erase.mp hb₁).2) (mem_inter.mp hx₁).2)
    rcases pair_eq_pair_cases hab₁ (hc2₁.symm.trans hc2₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have he_eq := hH.eq_of_pair_subset he₁ he₂ (mem_erase.mp ha₁).1 (mem_erase.mp ha₁).2
        (mem_inter.mp hx₁).1 (mem_erase.mp ha₂).2 (mem_inter.mp hx₂).1
      have hf_eq := hH.eq_of_pair_subset hf₁ hf₂ (mem_erase.mp hb₁).1 (mem_erase.mp hb₁).2
        (mem_inter.mp hx₁).2 (mem_erase.mp hb₂).2 (mem_inter.mp hx₂).2
      exact hne (BowTieVertex.ext (by rw [hu₁, hu₂, he_eq, hf_eq]))
    · have he_eq := hH.eq_of_pair_subset he₁ hf₂ (mem_erase.mp ha₁).1 (mem_erase.mp ha₁).2
        (mem_inter.mp hx₁).1 (mem_erase.mp hb₂).2 (mem_inter.mp hx₂).2
      have hf_eq := hH.eq_of_pair_subset hf₁ he₂ (mem_erase.mp hb₁).1 (mem_erase.mp hb₁).2
        (mem_inter.mp hx₁).2 (mem_erase.mp ha₂).2 (mem_inter.mp hx₂).1
      exact hne (BowTieVertex.ext (by rw [hu₁, hu₂, he_eq, hf_eq, pair_comm]))
  have hfour : ∀ u : BowTieVertex H, 4 ≤ #(bowTieCherries H u) := fun u ↦ by
    rcases u.exists_pair with ⟨e, f, hu, he, hf, _, hinter⟩
    rcases Finset.card_eq_one.mp hinter with ⟨x, hx_eq⟩
    have hx_inter : x ∈ e ∩ f := hx_eq ▸ mem_singleton_self x
    have hdisj_ef : Disjoint (e.erase x) (f.erase x) := Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
      have hy : y ∈ e ∩ f := mem_inter.mpr ⟨(mem_erase.mp hy₁).2, (mem_erase.mp hy₂).2⟩
      rw [hx_eq, mem_singleton] at hy; exact (mem_erase.mp hy₁).1 hy
    have hcard_prod : #((e.erase x) ×ˢ (f.erase x)) = 4 := by
      rw [card_product, card_erase_of_mem (mem_inter.mp hx_inter).1, H.edge_card e he,
        card_erase_of_mem (mem_inter.mp hx_inter).2, H.edge_card f hf]
    rw [← hcard_prod]
    refine card_le_card_of_injOn (fun p : V × V ↦ (x, ({p.1, p.2} : Finset V))) ?_ ?_
    · intro p hp
      rcases mem_product.mp (mem_coe.mp hp) with ⟨hp1, hp2⟩
      have hne12 : p.1 ≠ p.2 := fun h ↦ Finset.disjoint_left.mp hdisj_ef hp1 (h ▸ hp2)
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_cherryFinset_iff.mpr ⟨card_pair hne12, fun w hw ↦ ?_⟩,
        e, f, hu, hx_inter, p.1, p.2, rfl, hp1, hp2⟩)
      rcases mem_insert.mp hw with rfl | hw'
      · exact UniformHypergraph.primalGraph_adj.mpr
          ⟨(mem_erase.mp hp1).1.symm, e, he, (mem_inter.mp hx_inter).1, (mem_erase.mp hp1).2⟩
      · rw [mem_singleton.mp hw']
        exact UniformHypergraph.primalGraph_adj.mpr
          ⟨(mem_erase.mp hp2).1.symm, f, hf, (mem_inter.mp hx_inter).2, (mem_erase.mp hp2).2⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      rcases mem_product.mp (mem_coe.mp hp₁) with ⟨hp1a, hp1b⟩
      rcases mem_product.mp (mem_coe.mp hp₂) with ⟨hp2a, hp2b⟩
      have hne1 : p₁.1 ≠ p₁.2 := fun h ↦ Finset.disjoint_left.mp hdisj_ef hp1a (h ▸ hp1b)
      rcases pair_eq_pair_cases hne1 (Prod.mk.inj hEq).2 with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h1 h2
      · exact absurd h1 (fun h ↦ Finset.disjoint_left.mp hdisj_ef hp1a (h ▸ hp2b))
  calc
    4 * Fintype.card (BowTieVertex H)
      = ∑ _u : BowTieVertex H, 4 := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ u : BowTieVertex H, #(bowTieCherries H u) := sum_le_sum fun u _ ↦ hfour u
    _ = #((univ : Finset (BowTieVertex H)).biUnion (bowTieCherries H)) := (card_biUnion hdisj).symm
    _ ≤ #(cherryFinset H.primalGraph) := card_le_card hsub

/-! ### Degree bound and edge count of the bow-tie graph -/

/-- Every vertex of the bow-tie graph of a linear `3`-graph has degree at most `8`. -/
theorem bowTieGraph_degree_le_eight {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) [DecidableRel (bowTieGraph H).Adj]
    (u : BowTieVertex H) :
    (bowTieGraph H).degree u ≤ 8 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases u.exists_pair with ⟨e, f, hu, he, hf, _, hinter⟩
  rcases Finset.card_eq_one.mp hinter with ⟨x, hx_eq⟩
  have hx_inter : x ∈ e ∩ f := hx_eq ▸ mem_singleton_self x
  have hdisj_ef : Disjoint (e.erase x) (f.erase x) := Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
    have hy : y ∈ e ∩ f := mem_inter.mpr ⟨(mem_erase.mp hy₁).2, (mem_erase.mp hy₂).2⟩
    rw [hx_eq, mem_singleton] at hy; exact (mem_erase.mp hy₁).1 hy
  let S : Finset ((V × V) × Bool) := ((e.erase x) ×ˢ (f.erase x)) ×ˢ ({false, true} : Finset Bool)
  have hcard_S : #S = 8 := by
    rw [card_product, card_product, card_erase_of_mem (mem_inter.mp hx_inter).1, H.edge_card e he,
      card_erase_of_mem (mem_inter.mp hx_inter).2, H.edge_card f hf]; decide
  have hex : ∀ v ∈ (bowTieGraph H).neighborFinset u,
      ∃ s ∈ S, ∃ g ∈ H.edges, s.1.1 ∈ g ∧ s.1.2 ∈ g ∧
        v.pair = {(if s.2 then f else e), g} := fun v hv ↦ by
    rcases bowTieGraph_adj_iff.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hv) with
      ⟨e₁, f₁, g, hu₁, hv₁, _, hf₁g, he₁g, hemp⟩
    have hg := (bowTie_pair_props hv₁).2.1
    have hcases := pair_eq_pair_cases (bowTie_pair_props hu₁).2.2 (hu₁.symm.trans hu)
    have heg_c : #(e ∩ g) = 1 := by rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hfg_c : #(f ∩ g) = 1 := by rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hemp_ef : e ∩ f ∩ g = ∅ := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hemp
      · rw [← hemp]; ext y; simp [and_left_comm]
    rcases Finset.card_eq_one.mp heg_c with ⟨a, ha_eq⟩
    rcases Finset.card_eq_one.mp hfg_c with ⟨b, hb_eq⟩
    have ha_in : a ∈ e ∩ g := ha_eq ▸ mem_singleton_self a
    have hb_in : b ∈ f ∩ g := hb_eq ▸ mem_singleton_self b
    have hnot_x : ∀ y ∈ g, y ≠ x := fun y hyg h ↦ by
      subst h; exact notMem_empty y (hemp_ef ▸ mem_inter.mpr ⟨hx_inter, hyg⟩)
    have hab_prod : (a, b) ∈ (e.erase x) ×ˢ (f.erase x) := mem_product.mpr
      ⟨mem_erase.mpr ⟨hnot_x a (mem_inter.mp ha_in).2, (mem_inter.mp ha_in).1⟩,
       mem_erase.mpr ⟨hnot_x b (mem_inter.mp hb_in).2, (mem_inter.mp hb_in).1⟩⟩
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨((a, b), true), mem_product.mpr ⟨hab_prod, by simp⟩,
        g, hg, (mem_inter.mp ha_in).2, (mem_inter.mp hb_in).2, by simpa using hv₁⟩
    · exact ⟨((a, b), false), mem_product.mpr ⟨hab_prod, by simp⟩,
        g, hg, (mem_inter.mp ha_in).2, (mem_inter.mp hb_in).2, by simpa using hv₁⟩
  let φ : BowTieVertex H → (V × V) × Bool := fun v ↦
    if hv : v ∈ (bowTieGraph H).neighborFinset u then (hex v hv).choose else ((x, x), false)
  rw [← hcard_S]
  refine card_le_card_of_injOn φ ?_ ?_
  · intro v hv; rw [mem_coe] at hv ⊢; simp only [φ, hv, ↓reduceDIte]; exact (hex v hv).choose_spec.1
  · intro v₁ hv₁ v₂ hv₂ hEq
    rw [mem_coe] at hv₁ hv₂; simp only [φ, hv₁, hv₂, ↓reduceDIte] at hEq
    have hs₁ := (hex v₁ hv₁).choose_spec; have hs₂ := (hex v₂ hv₂).choose_spec
    rw [hEq] at hs₁
    rcases hs₁ with ⟨hmemS, g₁, hg₁, ha₁, hb₁, hv₁_pair⟩
    rcases hs₂ with ⟨_, g₂, hg₂, ha₂, hb₂, hv₂_pair⟩
    have hprod := (mem_product.mp hmemS).1
    have hne_ab : (hex v₂ hv₂).choose.1.1 ≠ (hex v₂ hv₂).choose.1.2 := fun h ↦
      Finset.disjoint_left.mp hdisj_ef (mem_product.mp hprod).1 (h ▸ (mem_product.mp hprod).2)
    have hg_eq := hH.eq_of_pair_subset hg₁ hg₂ hne_ab ha₁ hb₁ ha₂ hb₂
    exact BowTieVertex.ext (hv₁_pair.trans
      ((congrArg (fun g ↦ ({(if (hex v₂ hv₂).choose.2 then f else e), g} : Finset (Finset V)))
        hg_eq).trans hv₂_pair.symm))

/-- The maximum degree of the bow-tie graph of a linear `3`-graph is at most `8`. -/
theorem bowTieGraph_maxDegree_le_eight {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) [DecidableRel (bowTieGraph H).Adj] :
    (bowTieGraph H).maxDegree ≤ 8 :=
  (bowTieGraph H).maxDegree_le_of_forall_degree_le 8 fun u ↦ bowTieGraph_degree_le_eight hH u

private def triEdges [DecidableEq V] (H : UniformHypergraph 3 V) (t : Finset V) :
    Finset (Finset V) :=
  H.edges.filter fun e ↦ 2 ≤ #(e ∩ t)

private noncomputable def edgesOfTri [DecidableEq V] (H : UniformHypergraph 3 V)
    [DecidableRel (bowTieGraph H).Adj] (t : Finset V) :
    Finset (Sym2 (BowTieVertex H)) :=
  (bowTieGraph H).edgeFinset.filter fun E ↦ ∀ u ∈ E, u.pair ⊆ triEdges H t

private lemma nonEdge_triangle_structure [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear)
    {t : Finset V} (ht : t ∈ H.primalGraph.cliqueFinset 3 \ H.edges) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t = {a, b, c} ∧
      ∃ e_ab e_bc e_ca : Finset V,
        e_ab ∈ H.edges ∧ e_bc ∈ H.edges ∧ e_ca ∈ H.edges ∧
        e_ab ≠ e_bc ∧ e_bc ≠ e_ca ∧ e_ab ≠ e_ca ∧
        triEdges H t = {e_ab, e_bc, e_ca} ∧
        e_ab ∩ e_bc = {b} ∧ e_bc ∩ e_ca = {c} ∧ e_ab ∩ e_ca = {a} ∧
        e_ab ∩ e_bc ∩ e_ca = ∅ := by
  rcases mem_sdiff.mp ht with ⟨ht_cl, ht_not⟩
  rcases SimpleGraph.mem_cliqueFinset_iff.mp ht_cl with ⟨ht_adj, ht_card⟩
  rcases Finset.card_eq_three.mp ht_card with ⟨a, b, c, hab, hac, hbc, rfl⟩
  rcases (UniformHypergraph.primalGraph_adj.mp (ht_adj (by simp) (by simp) hab)).2 with
    ⟨e_ab, he_ab, ha_ab, hb_ab⟩
  rcases (UniformHypergraph.primalGraph_adj.mp (ht_adj (by simp) (by simp) hbc)).2 with
    ⟨e_bc, he_bc, hb_bc, hc_bc⟩
  rcases (UniformHypergraph.primalGraph_adj.mp (ht_adj (by simp) (by simp) hac.symm)).2 with
    ⟨e_ca, he_ca, hc_ca, ha_ca⟩
  have hnot_all : ∀ e ∈ H.edges, a ∈ e → b ∈ e → c ∈ e → False := fun e he ha hb hc ↦ by
    have hsub : ({a, b, c} : Finset V) ⊆ e := fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    exact ht_not ((eq_of_subset_of_card_le hsub (by rw [H.edge_card e he, ht_card])) ▸ he)
  have hne1 : e_ab ≠ e_bc := fun h ↦ hnot_all e_ab he_ab ha_ab hb_ab (h ▸ hc_bc)
  have hne2 : e_bc ≠ e_ca := fun h ↦ hnot_all e_bc he_bc (h ▸ ha_ca) hb_bc hc_bc
  have hne3 : e_ab ≠ e_ca := fun h ↦ hnot_all e_ab he_ab ha_ab hb_ab (h ▸ hc_ca)
  have hinter1 := inter_eq_singleton_of_isLinear hH he_ab he_bc hne1 hb_ab hb_bc
  have hinter2 := inter_eq_singleton_of_isLinear hH he_bc he_ca hne2 hc_bc hc_ca
  have hinter3 := inter_eq_singleton_of_isLinear hH he_ab he_ca hne3 ha_ab ha_ca
  have hemp : e_ab ∩ e_bc ∩ e_ca = ∅ := by
    rw [hinter1]; ext y; simp only [mem_inter, mem_singleton, notMem_empty, iff_false]
    rintro ⟨rfl, hy⟩; exact hnot_all e_ca he_ca ha_ca hy hc_ca
  have htri : triEdges H {a, b, c} = {e_ab, e_bc, e_ca} := by
    ext e; simp only [triEdges, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨he, h2⟩
      rcases Finset.one_lt_card.mp (by omega : 1 < #(e ∩ {a, b, c})) with ⟨u, hu, v, hv, huv⟩
      have hu1 := (mem_inter.mp hu).1; have hv1 := (mem_inter.mp hv).1
      have hu2 := (mem_inter.mp hu).2; have hv2 := (mem_inter.mp hv).2
      simp only [mem_insert, mem_singleton] at hu2 hv2
      rcases hu2 with rfl | rfl | rfl <;> rcases hv2 with rfl | rfl | rfl <;>
        first
        | exact absurd rfl huv
        | exact Or.inl (hH.eq_of_pair_subset he he_ab huv hu1 hv1 ha_ab hb_ab)
        | exact Or.inl (hH.eq_of_pair_subset he he_ab huv hu1 hv1 hb_ab ha_ab)
        | exact Or.inr (Or.inl (hH.eq_of_pair_subset he he_bc huv hu1 hv1 hb_bc hc_bc))
        | exact Or.inr (Or.inl (hH.eq_of_pair_subset he he_bc huv hu1 hv1 hc_bc hb_bc))
        | exact Or.inr (Or.inr (hH.eq_of_pair_subset he he_ca huv hu1 hv1 ha_ca hc_ca))
        | exact Or.inr (Or.inr (hH.eq_of_pair_subset he he_ca huv hu1 hv1 hc_ca ha_ca))
    · have hmk : ∀ {p : Finset V} {x y : V}, p ∈ H.edges → x ≠ y →
          x ∈ p → y ∈ p → x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) →
          p ∈ H.edges ∧ 2 ≤ #(p ∩ {a, b, c}) := fun hp hxy hx hy hxt hyt ↦
        ⟨hp, (card_pair hxy).symm.le.trans (card_le_card fun z hz ↦ by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;>
            exact mem_inter.mpr ⟨by assumption, by assumption⟩)⟩
      rintro (rfl | rfl | rfl)
      · exact hmk he_ab hab ha_ab hb_ab (by simp) (by simp)
      · exact hmk he_bc hbc hb_bc hc_bc (by simp) (by simp)
      · exact hmk he_ca hac ha_ca hc_ca (by simp) (by simp)
  exact ⟨a, b, c, hab, hac, hbc, rfl, e_ab, e_bc, e_ca, he_ab, he_bc, he_ca,
    hne1, hne2, hne3, htri, hinter1, hinter2, hinter3, hemp⟩

private lemma card_edgesOfTri_eq_three [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear)
    [DecidableRel (bowTieGraph H).Adj] {t : Finset V}
    (ht : t ∈ H.primalGraph.cliqueFinset 3 \ H.edges) :
    #(edgesOfTri H t) = 3 := by
  rcases nonEdge_triangle_structure hH ht with
    ⟨a, b, c, _, _, _, rfl, e_ab, e_bc, e_ca, he_ab, he_bc, he_ca,
     hne1, hne2, hne3, htri, hinter1, hinter2, hinter3, hemp⟩
  have hc1 : #(e_ab ∩ e_bc) = 1 := by rw [hinter1, card_singleton]
  have hc2 : #(e_bc ∩ e_ca) = 1 := by rw [hinter2, card_singleton]
  have hc3 : #(e_ab ∩ e_ca) = 1 := by rw [hinter3, card_singleton]
  obtain ⟨u₁, hu₁⟩ : ∃ u : BowTieVertex H, u.pair = {e_ab, e_bc} :=
    ⟨BowTieVertex.mkPair he_ab he_bc hc1, BowTieVertex.mkPair_pair _ _ _⟩
  obtain ⟨u₂, hu₂⟩ : ∃ u : BowTieVertex H, u.pair = {e_bc, e_ca} :=
    ⟨BowTieVertex.mkPair he_bc he_ca hc2, BowTieVertex.mkPair_pair _ _ _⟩
  obtain ⟨u₃, hu₃⟩ : ∃ u : BowTieVertex H, u.pair = {e_ab, e_ca} :=
    ⟨BowTieVertex.mkPair he_ab he_ca hc3, BowTieVertex.mkPair_pair _ _ _⟩
  have hu12 : u₁ ≠ u₂ := fun h ↦ Or.elim
    (pair_eq_pair_cases hne1 (hu₁.symm.trans ((congrArg BowTieVertex.pair h).trans hu₂)))
    (fun p ↦ hne1 p.1) (fun p ↦ hne3 p.1)
  have hu23 : u₂ ≠ u₃ := fun h ↦ Or.elim
    (pair_eq_pair_cases hne2 (hu₂.symm.trans ((congrArg BowTieVertex.pair h).trans hu₃)))
    (fun p ↦ hne1 p.1.symm) (fun p ↦ hne2 p.1)
  have hu13 : u₁ ≠ u₃ := fun h ↦ Or.elim
    (pair_eq_pair_cases hne1 (hu₁.symm.trans ((congrArg BowTieVertex.pair h).trans hu₃)))
    (fun p ↦ hne2 p.2) (fun p ↦ hne3 p.1)
  have hadj12 : (bowTieGraph H).Adj u₁ u₂ :=
    bowTieGraph_adj_iff.mpr ⟨e_ab, e_bc, e_ca, hu₁, hu₂, hc1, hc2, hc3, hemp⟩
  have hadj23 : (bowTieGraph H).Adj u₂ u₃ :=
    bowTieGraph_adj_iff.mpr ⟨e_bc, e_ca, e_ab, hu₂, hu₃.trans (pair_comm _ _), hc2,
      by rwa [inter_comm], by rwa [inter_comm],
      by rw [← hemp]; ext y; simp [and_comm, and_left_comm]⟩
  have hadj13 : (bowTieGraph H).Adj u₁ u₃ :=
    bowTieGraph_adj_iff.mpr ⟨e_bc, e_ab, e_ca, hu₁.trans (pair_comm _ _), hu₃,
      by rwa [inter_comm], hc3, hc2, by rw [← hemp]; ext y; simp [and_left_comm]⟩
  have hset : edgesOfTri H {a, b, c} = {s(u₁, u₂), s(u₂, u₃), s(u₁, u₃)} := by
    ext E; induction E using Sym2.ind with
    | _ w₁ w₂ =>
      simp only [edgesOfTri, mem_filter, SimpleGraph.mem_edgeFinset, mem_insert, mem_singleton,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq, Sym2.eq_iff]
      constructor
      · rintro ⟨hadj, hw1, hw2⟩
        have hw_cases : ∀ w : BowTieVertex H, w.pair ⊆ triEdges H {a, b, c} →
            w = u₁ ∨ w = u₂ ∨ w = u₃ := fun w hw ↦ by
          rw [htri] at hw
          rcases w.exists_pair with ⟨p, q, hwp, _, _, hpq, _⟩
          have hp_m := hw (hwp ▸ mem_insert_self p {q})
          have hq_m := hw (hwp ▸ mem_insert_of_mem (mem_singleton_self q))
          simp only [mem_insert, mem_singleton] at hp_m hq_m
          rcases hp_m with rfl | rfl | rfl <;> rcases hq_m with rfl | rfl | rfl <;>
            first
            | exact absurd rfl hpq
            | exact Or.inl (BowTieVertex.ext (hwp.trans hu₁.symm))
            | exact Or.inl (BowTieVertex.ext ((hwp.trans (pair_comm _ _)).trans hu₁.symm))
            | exact Or.inr (Or.inl (BowTieVertex.ext (hwp.trans hu₂.symm)))
            | exact Or.inr (Or.inl (BowTieVertex.ext ((hwp.trans (pair_comm _ _)).trans hu₂.symm)))
            | exact Or.inr (Or.inr (BowTieVertex.ext (hwp.trans hu₃.symm)))
            | exact Or.inr (Or.inr (BowTieVertex.ext ((hwp.trans (pair_comm _ _)).trans hu₃.symm)))
        have hne_w := (bowTieGraph H).ne_of_adj hadj
        rcases hw_cases w₁ hw1 with rfl | rfl | rfl <;>
          rcases hw_cases w₂ hw2 with rfl | rfl | rfl <;>
          first | exact absurd rfl hne_w | simp
      · intro heq
        have hsub : ∀ {w : BowTieVertex H} {p q : Finset V}, w.pair = {p, q} →
            p ∈ ({e_ab, e_bc, e_ca} : Finset (Finset V)) →
            q ∈ ({e_ab, e_bc, e_ca} : Finset (Finset V)) →
            w.pair ⊆ triEdges H {a, b, c} := fun hwp hp hq ↦ by
          rw [htri, hwp]; intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hs1 := hsub hu₁ (by simp) (by simp); have hs2 := hsub hu₂ (by simp) (by simp)
        have hs3 := hsub hu₃ (by simp) (by simp)
        rcases heq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          first | exact ⟨hadj12, hs1, hs2⟩ | exact ⟨hadj12.symm, hs2, hs1⟩ |
            exact ⟨hadj23, hs2, hs3⟩ | exact ⟨hadj23.symm, hs3, hs2⟩ |
            exact ⟨hadj13, hs1, hs3⟩ | exact ⟨hadj13.symm, hs3, hs1⟩
  rcases sym2_ne_triple hu12 hu13 hu23 with ⟨h1, h2, h3⟩
  rw [hset, card_insert_of_notMem (by simp [h1, h2]), card_pair h3]

/-- Exact edge count identity `e(B_H) + 3 * e(H) = 3 * κ_△(U_H)` for any linear `3`-graph `H`. -/
theorem card_bowTieGraph_edges_add_three_mul {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) [DecidableRel (bowTieGraph H).Adj] :
    #(bowTieGraph H).edgeFinset + 3 * #H.edges = 3 * H.primalGraph.triangleCount := by
  rw [SimpleGraph.triangleCount_def]
  let T_non : Finset (Finset V) := H.primalGraph.cliqueFinset 3 \ H.edges
  have hsub_edges : H.edges ⊆ H.primalGraph.cliqueFinset 3 := fun e he ↦ by
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
    exact ⟨fun u hu v hv huv ↦ UniformHypergraph.primalGraph_adj.mpr ⟨huv, e, he, hu, hv⟩,
      H.edge_card e he⟩
  have hpart : #T_non + #H.edges = #(H.primalGraph.cliqueFinset 3) :=
    card_sdiff_add_card_eq_card hsub_edges
  suffices hmain : #(bowTieGraph H).edgeFinset = 3 * #T_non by omega
  have hcov : (bowTieGraph H).edgeFinset = T_non.biUnion (edgesOfTri H) := by
    ext E; simp only [mem_biUnion, edgesOfTri, mem_filter]
    refine ⟨fun hE ↦ ?_, fun ⟨_, _, hE, _⟩ ↦ hE⟩
    induction E using Sym2.ind with
    | _ u v =>
      rcases bowTieGraph_adj_iff.mp (SimpleGraph.mem_edgeFinset.mp hE) with
        ⟨e, f, g, hu, hv, hef, hfg, heg, hemp⟩
      have he := (bowTie_pair_props hu).1; have hf := (bowTie_pair_props hu).2.1
      have hg := (bowTie_pair_props hv).2.1
      rcases Finset.card_eq_one.mp hef with ⟨c, hc_eq⟩
      rcases Finset.card_eq_one.mp hfg with ⟨a, ha_eq⟩
      rcases Finset.card_eq_one.mp heg with ⟨b, hb_eq⟩
      have hc_in : c ∈ e ∩ f := hc_eq ▸ mem_singleton_self c
      have ha_in : a ∈ f ∩ g := ha_eq ▸ mem_singleton_self a
      have hb_in : b ∈ e ∩ g := hb_eq ▸ mem_singleton_self b
      have ha1 := (mem_inter.mp ha_in).1; have ha2 := (mem_inter.mp ha_in).2
      have hb1 := (mem_inter.mp hb_in).1; have hb2 := (mem_inter.mp hb_in).2
      have hc1 := (mem_inter.mp hc_in).1; have hc2 := (mem_inter.mp hc_in).2
      have hab : a ≠ b := fun h ↦ by
        subst h; exact notMem_empty a (hemp ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨hb1, ha1⟩, ha2⟩)
      have hac : a ≠ c := fun h ↦ by
        subst h; exact notMem_empty a (hemp ▸ mem_inter.mpr ⟨hc_in, ha2⟩)
      have hbc : b ≠ c := fun h ↦ by
        subst h; exact notMem_empty b (hemp ▸ mem_inter.mpr ⟨hc_in, hb2⟩)
      let t : Finset V := {a, b, c}
      have ht_cl : t ∈ H.primalGraph.cliqueFinset 3 := by
        rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
        refine ⟨fun x hx y hy hxy ↦ UniformHypergraph.primalGraph_adj.mpr ⟨hxy, ?_⟩,
          by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]⟩
        simp only [t, mem_coe, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hxy | exact ⟨g, hg, ha2, hb2⟩ | exact ⟨g, hg, hb2, ha2⟩
          | exact ⟨f, hf, ha1, hc2⟩ | exact ⟨f, hf, hc2, ha1⟩
          | exact ⟨e, he, hb1, hc1⟩ | exact ⟨e, he, hc1, hb1⟩
      have ht_not : t ∉ H.edges := fun htH ↦ by
        have heq := hH.eq_of_pair_subset htH he hbc (by simp [t]) (by simp [t]) hb1 hc1
        exact notMem_empty a (hemp ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨heq ▸ (by simp [t]), ha1⟩, ha2⟩)
      have hmk : ∀ {p : Finset V} {x y : V}, p ∈ H.edges → x ≠ y →
          x ∈ p → y ∈ p → x ∈ t → y ∈ t → p ∈ triEdges H t := fun hp hxy hx hy hxt hyt ↦
        mem_filter.mpr ⟨hp, (card_pair hxy).symm.le.trans (card_le_card fun z hz ↦ by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;>
            exact mem_inter.mpr ⟨by assumption, by assumption⟩)⟩
      have he_tri := hmk he hbc hb1 hc1 (by simp [t]) (by simp [t])
      have hf_tri := hmk hf hac ha1 hc2 (by simp [t]) (by simp [t])
      have hg_tri := hmk hg hab ha2 hb2 (by simp [t]) (by simp [t])
      refine ⟨t, mem_sdiff.mpr ⟨ht_cl, ht_not⟩, hE, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · rw [hu]; intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [hv]; intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
  have hdisj : (T_non : Set (Finset V)).PairwiseDisjoint (edgesOfTri H) :=
    fun t₁ ht₁ t₂ ht₂ hne ↦ Finset.disjoint_left.mpr fun E hE₁ hE₂ ↦ by
      induction E using Sym2.ind with
      | _ u v =>
        rcases mem_filter.mp hE₁ with ⟨hE, hsub₁⟩; rcases mem_filter.mp hE₂ with ⟨_, hsub₂⟩
        rcases bowTieGraph_adj_iff.mp (SimpleGraph.mem_edgeFinset.mp hE) with
          ⟨e, f, g, hu, hv, hef, hfg, heg, _⟩
        have he := (bowTie_pair_props hu).1; have hf := (bowTie_pair_props hu).2.1
        have hne_ef : e ≠ f := fun h ↦ by subst h; rw [inter_self, H.edge_card e he] at hef; omega
        have hne_fg : f ≠ g := fun h ↦ by subst h; rw [inter_self, H.edge_card f hf] at hfg; omega
        have hne_eg : e ≠ g := fun h ↦ by subst h; rw [inter_self, H.edge_card e he] at heg; omega
        have hrecover : ∀ t ∈ T_non, (∀ w ∈ s(u, v), w.pair ⊆ triEdges H t) →
            t = (e ∩ f) ∪ (f ∩ g) ∪ (e ∩ g) := fun t ht hsub ↦ by
          rcases nonEdge_triangle_structure hH ht with
            ⟨a, b, c, hab, hac, hbc, rfl, e_ab, e_bc, e_ca, _, _, _,
             hne1, hne2, hne3, htri, hinter1, hinter2, hinter3, _⟩
          have hsub3 : ({e, f, g} : Finset (Finset V)) ⊆ {e_ab, e_bc, e_ca} := by
            rw [← htri]; intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hsub u (Sym2.mem_mk_left u v) (hu ▸ mem_insert_self z {f})
            · exact hsub u (Sym2.mem_mk_left u v) (hu ▸ mem_insert_of_mem (mem_singleton_self z))
            · exact hsub v (Sym2.mem_mk_right u v) (hv ▸ mem_insert_of_mem (mem_singleton_self z))
          have hcard_efg : #({e, f, g} : Finset (Finset V)) = 3 := by
            rw [card_insert_of_notMem (by simp [hne_ef, hne_eg]), card_pair hne_fg]
          have hcard_abc : #({e_ab, e_bc, e_ca} : Finset (Finset V)) = 3 := by
            rw [card_insert_of_notMem (by simp [hne1, hne3]), card_pair hne2]
          have hset_eq : ({e, f, g} : Finset (Finset V)) = {e_ab, e_bc, e_ca} :=
            eq_of_subset_of_card_le hsub3 (by omega)
          have hsub_t : ({a, b, c} : Finset V) ⊆ (e ∩ f) ∪ (f ∩ g) ∪ (e ∩ g) := fun x hx ↦ by
            have hpair : ∃ p ∈ ({e_ab, e_bc, e_ca} : Finset (Finset V)),
                ∃ q ∈ ({e_ab, e_bc, e_ca} : Finset (Finset V)), p ≠ q ∧ x ∈ p ∩ q := by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact ⟨e_ab, by simp, e_ca, by simp, hne3, hinter3.symm ▸ mem_singleton_self x⟩
              · exact ⟨e_ab, by simp, e_bc, by simp, hne1, hinter1.symm ▸ mem_singleton_self x⟩
              · exact ⟨e_bc, by simp, e_ca, by simp, hne2, hinter2.symm ▸ mem_singleton_self x⟩
            rcases hpair with ⟨p, hp, q, hq, hpq, hxpq⟩
            rw [← hset_eq] at hp hq; simp only [mem_insert, mem_singleton] at hp hq
            simp only [mem_union, mem_inter] at hxpq ⊢
            rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
            · exact absurd rfl hpq
            · exact Or.inl (Or.inl hxpq)
            · exact Or.inr hxpq
            · exact Or.inl (Or.inl hxpq.symm)
            · exact absurd rfl hpq
            · exact Or.inl (Or.inr hxpq)
            · exact Or.inr hxpq.symm
            · exact Or.inl (Or.inr hxpq.symm)
            · exact absurd rfl hpq
          have hcard_rhs : #((e ∩ f) ∪ (f ∩ g) ∪ (e ∩ g)) ≤ 3 := by
            have := card_union_le ((e ∩ f) ∪ (f ∩ g)) (e ∩ g)
            have := card_union_le (e ∩ f) (f ∩ g); omega
          have hcard_lhs : #({a, b, c} : Finset V) = 3 := by
            rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
          exact eq_of_subset_of_card_le hsub_t (by omega)
        exact hne ((hrecover t₁ ht₁ hsub₁).trans (hrecover t₂ ht₂ hsub₂).symm)
  rw [hcov, card_biUnion hdisj, sum_const_nat (fun t ht ↦ card_edgesOfTri_eq_three hH ht)]; ring

/-- Real-valued edge count identity `e(B_H) = 3 * κ_△(U_H) - 3 * e(H)` for any linear `3`-graph
`H`. -/
theorem card_bowTieGraph_edges_eq_real {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) [DecidableRel (bowTieGraph H).Adj] :
    (#(bowTieGraph H).edgeFinset : ℝ) =
      3 * (H.primalGraph.triangleCount : ℝ) - 3 * (#H.edges : ℝ) := by
  have hreal : (#(bowTieGraph H).edgeFinset : ℝ) + 3 * (#H.edges : ℝ) =
      3 * (H.primalGraph.triangleCount : ℝ) := by
    exact_mod_cast card_bowTieGraph_edges_add_three_mul hH
  linarith

/-! ### Order lower bound for the bow-tie graph -/

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sq_nonneg _
  have h1 : ∑ i ∈ s, ∑ _j ∈ s, (f i) ^ 2 = (#s : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
    simp [sum_const, nsmul_eq_mul, mul_sum]
  have h2 : ∑ _i ∈ s, ∑ j ∈ s, (f j) ^ 2 = (#s : ℝ) * ∑ j ∈ s, (f j) ^ 2 := by
    simp [sum_const, nsmul_eq_mul]
  have h3 : ∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
    calc ∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j
        = ∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j := sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm
      _ = (∑ i ∈ s, 2 * f i) * ∑ j ∈ s, f j := (sum_mul _ _ _).symm
      _ = 2 * (∑ i ∈ s, f i) ^ 2 := by rw [← mul_sum, sq]; ring
  have hsub : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, ((f i) ^ 2 - 2 * f i * f j + (f j) ^ 2) :=
    sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  rw [hsub] at hnonneg; simp only [sum_add_distrib, sum_sub_distrib, h1, h2, h3] at hnonneg
  linarith

private lemma two_mul_choose_two_real (k : ℕ) :
    (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  have h2 : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  cases k with
  | zero => simp
  | succ m =>
    have hcast : ((2 * (m + 1).choose 2 : ℕ) : ℝ) = (((m + 1) * m : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at hcast ⊢; linarith

private noncomputable def bowTiesAt [DecidableEq V] (H : UniformHypergraph 3 V) (v : V) :
    Finset (BowTieVertex H) := by
  classical
  exact (univ : Finset (BowTieVertex H)).filter fun u ↦ ∃ e f, u.pair = {e, f} ∧ v ∈ e ∩ f

private lemma mem_bowTiesAt_iff [DecidableEq V] {H : UniformHypergraph 3 V} {v : V}
    {u : BowTieVertex H} : u ∈ bowTiesAt H v ↔ ∃ e f, u.pair = {e, f} ∧ v ∈ e ∩ f := by
  classical simp [bowTiesAt]

/-- Exact vertex count of the bow-tie graph: `|B_H| = ∑ v, choose(d_H(v), 2)` for any linear
`3`-graph `H`. -/
theorem card_bowTieVertex_eq_sum_choose {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) :
    Fintype.card (BowTieVertex H) = ∑ v : V, (H.degree v).choose 2 := by
  classical
  have hcov : (univ : Finset (BowTieVertex H)) = univ.biUnion (bowTiesAt H) := by
    ext u; simp only [mem_univ, mem_biUnion, true_and, true_iff, mem_bowTiesAt_iff]
    rcases u.exists_pair with ⟨e, f, hu, _, _, _, hinter⟩
    rcases Finset.card_eq_one.mp hinter with ⟨v, hv⟩
    exact ⟨v, e, f, hu, hv ▸ mem_singleton_self v⟩
  have hdisj : ((univ : Finset V) : Set V).PairwiseDisjoint (bowTiesAt H) :=
    fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
      rcases u.exists_pair with ⟨e, f, hu, _, _, _, hinter⟩
      have hv_in : ∀ {v : V}, u ∈ bowTiesAt H v → v ∈ e ∩ f := fun h ↦ by
        rcases mem_bowTiesAt_iff.mp h with ⟨e', f', hp, hv'⟩
        rcases pair_eq_pair_cases (bowTie_pair_props hp).2.2 (hp.symm.trans hu) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv'
        · rwa [inter_comm]
      rcases Finset.card_eq_one.mp hinter with ⟨x, hx⟩
      have h1 := hv_in hu₁; have h2 := hv_in hu₂
      rw [hx, mem_singleton] at h1 h2; exact hne (h1.trans h2.symm)
  have hcard_at : ∀ v : V, #(bowTiesAt H v) = (H.degree v).choose 2 := fun v ↦ by
    rw [H.degree_def, ← card_powersetCard]
    refine card_bij (fun u _ ↦ u.pair) ?_ (fun _ _ _ _ hEq ↦ BowTieVertex.ext hEq) ?_
    · intro u hu
      rcases mem_bowTiesAt_iff.mp hu with ⟨e, f, hup, hv⟩
      rcases bowTie_pair_props hup with ⟨he, hf, _⟩
      refine Finset.mem_powersetCard.mpr
        ⟨fun g hg ↦ ?_, (Finset.mem_powersetCard.mp u.mem_powersetCard).2⟩
      rw [hup] at hg; rw [H.incEdges_def, mem_filter]
      simp only [mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact ⟨he, (mem_inter.mp hv).1⟩
      · exact ⟨hf, (mem_inter.mp hv).2⟩
    · intro p hp
      rcases Finset.mem_powersetCard.mp hp with ⟨hsub, hcard⟩
      rcases Finset.card_eq_two.mp hcard with ⟨e, f, hne, rfl⟩
      have he_inc := hsub (mem_insert_self e {f})
      have hf_inc := hsub (mem_insert_of_mem (mem_singleton_self f))
      rw [H.incEdges_def, mem_filter] at he_inc hf_inc
      have hinter : #(e ∩ f) = 1 := by
        rw [inter_eq_singleton_of_isLinear hH he_inc.1 hf_inc.1 hne he_inc.2 hf_inc.2,
          card_singleton]
      refine ⟨BowTieVertex.mkPair he_inc.1 hf_inc.1 hinter, mem_bowTiesAt_iff.mpr
        ⟨e, f, BowTieVertex.mkPair_pair _ _ _, mem_inter.mpr ⟨he_inc.2, hf_inc.2⟩⟩,
        BowTieVertex.mkPair_pair _ _ _⟩
  rw [← card_univ, hcov, card_biUnion hdisj]
  exact sum_congr rfl fun v _ ↦ hcard_at v

private lemma two_mul_card_bowTieVertex_real [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) :
    (2 : ℝ) * (Fintype.card (BowTieVertex H) : ℝ) =
      (∑ v : V, (H.degree v : ℝ) ^ 2) - 3 * (#H.edges : ℝ) := by
  have hS : (∑ v : V, (H.degree v : ℝ)) = 3 * (#H.edges : ℝ) := by
    exact_mod_cast H.sum_degree_eq_mul_card_edges
  rw [card_bowTieVertex_eq_sum_choose hH]; push_cast; rw [mul_sum]
  have hterm : ∑ v : V, (2 : ℝ) * ((H.degree v).choose 2 : ℝ) =
      ∑ v : V, ((H.degree v : ℝ) ^ 2 - (H.degree v : ℝ)) :=
    sum_congr rfl fun v _ ↦ by rw [two_mul_choose_two_real]; ring
  rw [hterm, sum_sub_distrib, hS]

/-- Quantitative order lower bound for the bow-tie graph: if `0 < δ ≤ d^{lin}(H)` and
`12 / δ ≤ |V|`, then `|B_H| ≥ (δ^2 / 16) * |V|^3`. -/
theorem card_bowTieVertex_ge_of_linearDensity {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) {δ : ℝ} (hδ : 0 < δ)
    (hd : δ ≤ linearDensity H) (hn : (12 : ℝ) / δ ≤ (Fintype.card V : ℝ)) :
    (δ ^ 2 / 16) * (Fintype.card V : ℝ) ^ 3 ≤ (Fintype.card (BowTieVertex H) : ℝ) := by
  let n : ℝ := (Fintype.card V : ℝ); let S : ℝ := 3 * (#H.edges : ℝ)
  have hδ_le_one : δ ≤ 1 := hd.trans (linearDensity_le_one hH)
  have hδn : (12 : ℝ) ≤ δ * n := by have := (div_le_iff₀ hδ).mp hn; linarith
  have hn_ge_12 : (12 : ℝ) ≤ n := by nlinarith
  have hcard2 : 2 ≤ Fintype.card V := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
    exact_mod_cast this
  have hchoose_pos : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hcard2
  have h2choose := two_mul_choose_two_real (Fintype.card V)
  have hS_ge : δ * n * (n - 1) / 2 ≤ S := by
    rw [linearDensity_def, le_div_iff₀ hchoose_pos] at hd; nlinarith
  have h2B := two_mul_card_bowTieVertex_real hH
  have hS_sum : (∑ v : V, (H.degree v : ℝ)) = S := by
    change (∑ v : V, (H.degree v : ℝ)) = 3 * (#H.edges : ℝ)
    exact_mod_cast H.sum_degree_eq_mul_card_edges
  have hcs : S ^ 2 ≤ n * ∑ v : V, (H.degree v : ℝ) ^ 2 := by
    simpa [n, hS_sum] using
      sq_sum_le_card_mul_sum_sq_real (univ : Finset V) (fun v ↦ (H.degree v : ℝ))
  have h2nB : S * (S - n) ≤ 2 * n * (Fintype.card (BowTieVertex H) : ℝ) := by nlinarith
  have hS_lb : (11 / 24 : ℝ) * δ * n ^ 2 ≤ S := by nlinarith
  have hSn_lb : (3 / 8 : ℝ) * δ * n ^ 2 ≤ S - n := by nlinarith
  have hprod : (11 / 64 : ℝ) * δ ^ 2 * n ^ 4 ≤ S * (S - n) := by
    have hmul := mul_le_mul hS_lb hSn_lb (by positivity : (0 : ℝ) ≤ (3 / 8 : ℝ) * δ * n ^ 2)
      (le_trans (by positivity) hS_lb)
    linarith
  have hfinal : 2 * n * ((δ ^ 2 / 16) * n ^ 3) ≤ 2 * n * (Fintype.card (BowTieVertex H) : ℝ) := by
    have : (0 : ℝ) ≤ δ ^ 2 * n ^ 4 := by positivity
    nlinarith
  exact le_of_mul_le_mul_left hfinal (by positivity)

/-- For every `δ > 0`, there exists `n₁` such that every linear `3`-graph on `n ≥ n₁` vertices
with linear density at least `δ` has at least `(δ^2 / 16) * n^3` bow-tie vertices. -/
theorem exists_card_bowTieVertex_ge.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₁ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V),
      H.IsLinear → n₁ ≤ Fintype.card V → δ ≤ linearDensity H →
      (δ ^ 2 / 16) * (Fintype.card V : ℝ) ^ 3 ≤ (Fintype.card (BowTieVertex H) : ℝ) := by
  refine ⟨Nat.ceil ((12 : ℝ) / δ), fun {V} _ _ H hH hn hd ↦ ?_⟩
  have hnR : (12 : ℝ) / δ ≤ (Fintype.card V : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  exact card_bowTieVertex_ge_of_linearDensity hH hδ hd hnR

/-! ### Average degree of the bow-tie graph: erratum, sharp repair, and threshold bound -/

section BowTieAverageDegree

variable {V : Type*}

/-- Counterexample showing that the lower bound `16 - 8n / (δ(n - 1) - 1) ≤ d^{avg}(B_H)` fails
without the assumption `1 < δ(n - 1)`: on `Fin 5` with two intersecting edges and `δ = 1 / 5`,
`B_H` has `1` vertex and `0` edges (`d^{avg}(B_H) = 0`), while the right-hand side equals `216`. -/
theorem lemma_avg_degree_counterexample :
    ∃ (H : UniformHypergraph 3 (Fin 5)) (δ : ℝ),
      H.IsLinear ∧ 0 < δ ∧ δ ≤ 1 ∧ δ ≤ linearDensity H ∧
      0 < Fintype.card (BowTieVertex H) ∧
      δ * ((Fintype.card (Fin 5) : ℝ) - 1) - 1 ≠ 0 ∧
      ∀ [DecidableRel (bowTieGraph H).Adj],
        (bowTieGraph H).averageDegree <
          16 - 8 * (Fintype.card (Fin 5) : ℝ) / (δ * ((Fintype.card (Fin 5) : ℝ) - 1) - 1) := by
  let e₁ : Finset (Fin 5) := {0, 1, 2}; let e₂ : Finset (Fin 5) := {0, 3, 4}
  let H : UniformHypergraph 3 (Fin 5) :=
    { edges := {e₁, e₂}
      edge_card := fun e he ↦ by
        rcases mem_insert.mp he with rfl | he'
        · decide
        · rw [mem_singleton.mp he']; decide }
  have hlin : H.IsLinear := by decide
  have he₁ : e₁ ∈ H.edges := mem_insert_self e₁ {e₂}
  have he₂ : e₂ ∈ H.edges := mem_insert_of_mem (mem_singleton_self e₂)
  have hinter : #(e₁ ∩ e₂) = 1 := by decide
  let u₀ : BowTieVertex H := BowTieVertex.mkPair he₁ he₂ hinter
  have hu₀ : u₀.pair = {e₁, e₂} := BowTieVertex.mkPair_pair he₁ he₂ hinter
  have huniq : ∀ u : BowTieVertex H, u = u₀ := fun u ↦ by
    rcases u.exists_pair with ⟨a, b, hup, ha, hb, hab, _⟩
    have ha' : a = e₁ ∨ a = e₂ := by simpa [H] using ha
    have hb' : b = e₁ ∨ b = e₂ := by simpa [H] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd rfl hab
    · exact BowTieVertex.ext (hup.trans hu₀.symm)
    · exact BowTieVertex.ext ((hup.trans (pair_comm _ _)).trans hu₀.symm)
    · exact absurd rfl hab
  have hcardB : 0 < Fintype.card (BowTieVertex H) := by
    have : Nonempty (BowTieVertex H) := ⟨u₀⟩; exact Fintype.card_pos
  have hcardE : #H.edges = 2 := card_pair (by decide : e₁ ≠ e₂)
  refine ⟨H, (1 : ℝ) / 5, hlin, by norm_num, by norm_num, ?_, hcardB, ?_, ?_⟩
  · rw [linearDensity_def, hcardE, Fintype.card_fin]; norm_num [Nat.choose]
  · simp only [Fintype.card_fin]; norm_num
  · intro _
    have hno_edge : #(bowTieGraph H).edgeFinset = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro E hE
      induction E using Sym2.ind with
      | _ u v =>
        exact (bowTieGraph H).ne_of_adj (SimpleGraph.mem_edgeFinset.mp hE)
          ((huniq u).trans (huniq v).symm)
    rw [SimpleGraph.averageDegree_def, hno_edge, Fintype.card_fin]; norm_num

/-- Sharp repaired average-degree lower bound for the bow-tie graph: for any linear `3`-graph `H`
with `0 < δ ≤ d^{lin}(H)` and `1 < δ * (|V| - 1)`,
`16 - 8 * |V| / (δ * (|V| - 1) - 1) ≤ d^{avg}(B_H)`. -/
theorem bowTieGraph_averageDegree_ge {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) [DecidableRel (bowTieGraph H).Adj]
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ linearDensity H)
    (hpos : 1 < δ * ((Fintype.card V : ℝ) - 1)) :
    16 - 8 * (Fintype.card V : ℝ) / (δ * ((Fintype.card V : ℝ) - 1) - 1) ≤
      (bowTieGraph H).averageDegree := by
  classical
  let n : ℝ := (Fintype.card V : ℝ); let d : ℝ := linearDensity H; let e : ℝ := (#H.edges : ℝ)
  have hd_le_one : d ≤ 1 := linearDensity_le_one hH
  have hδ_le_one : δ ≤ 1 := hδ.trans hd_le_one
  have hn_gt_two : (2 : ℝ) < n := by nlinarith
  have hcard2 : 2 ≤ Fintype.card V := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < δ * (n - 1) - 1 := by linarith
  have hd_den_ge : δ * (n - 1) - 1 ≤ d * (n - 1) - 1 := by nlinarith
  have hd_den_pos : (0 : ℝ) < d * (n - 1) - 1 := by linarith
  by_cases hcase : 2 * (δ * (n - 1) - 1) ≤ n
  · have hdiv : (16 : ℝ) ≤ 8 * n / (δ * (n - 1) - 1) := by rw [le_div_iff₀ hden_pos]; linarith
    exact (by linarith : 16 - 8 * n / (δ * (n - 1) - 1) ≤ 0).trans
      (SimpleGraph.averageDegree_nonneg (bowTieGraph H))
  · push Not at hcase
    have hn_lt_d : n < 2 * (d * (n - 1) - 1) := by linarith
    have hn_gt_4 : (4 : ℝ) < n := by nlinarith
    have hn_pos : (0 : ℝ) < n := by linarith
    have hchoose_pos : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos hcard2
    have h2choose := two_mul_choose_two_real (Fintype.card V)
    have h6e : 6 * e = d * n * (n - 1) := by
      have hmul := (eq_div_iff (ne_of_gt hchoose_pos)).mp (linearDensity_def H)
      nlinarith
    have he_pos : (0 : ℝ) < e := by
      have : (0 : ℝ) < d * n * (n - 1) := by nlinarith
      linarith
    have hS_eq : ∑ v : V, (H.degree v : ℝ) = 3 * e := by
      change (∑ v : V, (H.degree v : ℝ)) = 3 * (#H.edges : ℝ)
      exact_mod_cast H.sum_degree_eq_mul_card_edges
    have hcs : (3 * e) ^ 2 ≤ n * ∑ v : V, (H.degree v : ℝ) ^ 2 := by
      simpa [n, hS_eq] using
        sq_sum_le_card_mul_sum_sq_real (univ : Finset V) (fun v ↦ (H.degree v : ℝ))
    have hB_pos : (0 : ℝ) < (Fintype.card (BowTieVertex H) : ℝ) := by
      have h2B := two_mul_card_bowTieVertex_real hH
      have h3e_gt_n : n < 3 * e := by nlinarith
      have h2nB_pos : (0 : ℝ) < 2 * n * (Fintype.card (BowTieVertex H) : ℝ) := by nlinarith
      nlinarith
    let κc : ℝ := (cherryCount H.primalGraph : ℝ)
    have h4B_le : 4 * (Fintype.card (BowTieVertex H) : ℝ) ≤ κc := by
      change 4 * (Fintype.card (BowTieVertex H) : ℝ) ≤ (cherryCount H.primalGraph : ℝ)
      exact_mod_cast four_mul_card_bowTieVertex_le_cherryCount hH
    have hκc_pos : (0 : ℝ) < κc := by linarith
    have hκc_lb : 3 * e * (d * (n - 1) - 1) ≤ κc := by
      have hκc_sum : κc = 2 * (∑ v : V, (H.degree v : ℝ) ^ 2) - 3 * e := by
        have h1 : cherryCount H.primalGraph = ∑ v : V, (2 * H.degree v).choose 2 := by
          rw [cherryCount_eq_sum_choose]
          exact sum_congr rfl fun v _ ↦ by rw [hH.primalGraph_degree_eq_two_mul v]
        have h2 : (2 : ℝ) * κc = ∑ v : V, (2 : ℝ) * ((2 * H.degree v).choose 2 : ℝ) := by
          simp only [κc, h1]; push_cast; rw [mul_sum]
        have hterm : ∑ v : V, (2 : ℝ) * ((2 * H.degree v).choose 2 : ℝ) =
            ∑ v : V, (4 * (H.degree v : ℝ) ^ 2 - 2 * (H.degree v : ℝ)) :=
          sum_congr rfl fun v _ ↦ by rw [two_mul_choose_two_real]; push_cast; ring
        rw [hterm, sum_sub_distrib, ← mul_sum, ← mul_sum, hS_eq] at h2; linarith
      exact le_of_mul_le_mul_left (by nlinarith : n * (3 * e * (d * (n - 1) - 1)) ≤ n * κc) hn_pos
    have heB_lb : 2 * κc - 3 * e * n ≤ (#(bowTieGraph H).edgeFinset : ℝ) := by
      have heq := card_bowTieGraph_edges_eq_real hH
      have htri := three_mul_triangleCount_ge H.primalGraph
      have hedgeU : (#H.primalGraph.edgeFinset : ℝ) = 3 * e := by
        change (#H.primalGraph.edgeFinset : ℝ) = 3 * (#H.edges : ℝ)
        exact_mod_cast card_primalGraph_edgeFinset hH
      rw [hedgeU] at htri; linarith
    have hnum_nonneg : (0 : ℝ) ≤ 2 * κc - 3 * e * n := by nlinarith
    have hstep1 : 16 - 24 * e * n / κc ≤ (bowTieGraph H).averageDegree := by
      rw [SimpleGraph.averageDegree_def]
      have hsub_eq : 16 - 24 * e * n / κc = (16 * κc - 24 * e * n) / κc := by
        field_simp [ne_of_gt hκc_pos]
      rw [hsub_eq, div_le_div_iff₀ hκc_pos hB_pos]; nlinarith
    have hstep2 : 24 * e * n / κc ≤ 8 * n / (d * (n - 1) - 1) := by
      rw [div_le_div_iff₀ hκc_pos hd_den_pos]; nlinarith
    have hstep3 : 8 * n / (d * (n - 1) - 1) ≤ 8 * n / (δ * (n - 1) - 1) := by
      rw [div_le_div_iff₀ hd_den_pos hden_pos]; nlinarith
    linarith

/-- If `d^{lin}(H) ≥ 4 / 5 + ε` for `ε > 0` and `|V|` is sufficiently large, then
`d^{avg}(B_H) ≥ 6 + ε`. -/
theorem exists_bowTieGraph_averageDegree_ge_six_add.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ n₃ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V)
      [DecidableRel (bowTieGraph H).Adj],
      H.IsLinear → n₃ ≤ Fintype.card V → (4 : ℝ) / 5 + ε ≤ linearDensity H →
      6 + ε ≤ (bowTieGraph H).averageDegree := by
  by_cases hbig : (1 : ℝ) / 5 < ε
  · refine ⟨0, fun {V} _ _ H _ hH _ hd ↦ ?_⟩
    have hle1 := linearDensity_le_one hH; linarith
  · push Not at hbig
    refine ⟨Nat.ceil ((3 : ℝ) / ε) + 3, fun {V} _ _ H _ hH hn hd ↦ ?_⟩
    let n : ℝ := (Fintype.card V : ℝ); let δ : ℝ := (4 : ℝ) / 5 + ε
    have hδ_pos : 0 < δ := by positivity
    have hn_ge_3 : (3 : ℝ) ≤ n := by
      have : 3 ≤ Fintype.card V := le_trans (Nat.le_add_left 3 _) hn
      change (3 : ℝ) ≤ (Fintype.card V : ℝ); exact_mod_cast this
    have hn_ge_eps : (3 : ℝ) / ε ≤ n := by
      have hceil : Nat.ceil ((3 : ℝ) / ε) ≤ Fintype.card V :=
        le_trans (Nat.le_add_right _ 3) hn
      have hceilR : (Nat.ceil ((3 : ℝ) / ε) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hceil
      exact (Nat.le_ceil _).trans hceilR
    have hεn : (3 : ℝ) ≤ ε * n := by have := (div_le_iff₀ hε).mp hn_ge_eps; linarith
    have hpos : 1 < δ * (n - 1) := by dsimp only [δ]; nlinarith
    have hden_pos : (0 : ℝ) < δ * (n - 1) - 1 := by linarith
    have havg := bowTieGraph_averageDegree_ge hH hδ_pos hd hpos
    have hfrac : 8 * n / (δ * (n - 1) - 1) ≤ 10 - ε := by
      rw [div_le_iff₀ hden_pos]; dsimp only [δ]
      have hε2n : ε ^ 2 * n ≤ (1 / 5 : ℝ) * (ε * n) := by nlinarith
      nlinarith
    linarith

end BowTieAverageDegree

end Papers.arxiv_2508_09841
