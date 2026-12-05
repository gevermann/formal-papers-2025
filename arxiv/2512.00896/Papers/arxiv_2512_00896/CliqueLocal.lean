module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, Changjiang Bu, "Spectral
   characterizations of local structures of graphs and hypergraphs", arXiv:2512.00896 (v1),
   https://arxiv.org/abs/2512.00896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import Papers.arxiv_2512_00896.Defs

import PaperLib.Combinatorics.SpectralGraph.CliqueLagrangian
import Papers.arxiv_2512_00896.HypergraphLocal

/-!
# Local Structures and $r$-Clique Spectral Radius of Graphs (`arXiv:2512.00896v1`, Section 4)

Lean 4 formalization of Lemma 2.5 (Section 2) and Section 4 of Jiang Zhou and Changjiang Bu,
*Spectral characterizations of local structures of graphs and hypergraphs* (`arXiv:2512.00896v1`),
under standard Lean axioms:

- **Lemma 2.5 (`lem_2_5`)**: Cooper–Dutle clique-count bound
  $|C_r(G)| \le \frac{|V(G)|}{r} \rho_r(G)$ for $r \ge 2$.
- **Theorem 4.1 (`thm_4_1`)**: For $3 \le r \le \omega(G)$, existence of a vertex $u$ with
  $\rho_{r-1}(G_u) \ge (r - 1)\gamma_r(G)$ and $p = \lceil (r - 1)\gamma_r(G) \rceil$ distinct
  $r$-cliques sharing at least two vertices including $u$. (Note: `\label{thm4.1}` in the source
  writes $\beta_r(G)$ for $\gamma_r(G) = \beta(H_r)$.)
- **Corollary 4.2 (`cor_4_2`)**: Book subgraph containment $B_p \sqsubseteq G$ for graphs with a
  triangle, with $p = \lceil 2\gamma_3(G) \rceil \ge \lceil 2\rho_3(G)/\rho_2(G) \rceil$.
- **Theorem 4.3 (`thm_4_3`, `thm_4_3_part1`–`3`)**: Cone embedding $K_1 \vee F \sqsubseteq G$
  for any graph $F$ without isolated vertices from $\gamma_3(G)$, $|C_3(G)|$, or $\rho_3(G)$
  relative to $\mathrm{spex}(\Delta(H), F)$.
- **Theorem 4.4 (`thm_4_4`)**: For $3 \le r \le \omega(G)$,
  $\rho_r(G) \le \rho(\widetilde{G})^{r-1} \binom{\omega(G)-1}{r-1} (\omega(G)-1)^{-(r-1)}$.

## Main declarations

- `Papers.arxiv_2512_00896.lem_2_5`
- `Papers.arxiv_2512_00896.thm_4_1`
- `Papers.arxiv_2512_00896.cor_4_2`
- `Papers.arxiv_2512_00896.thm_4_3_part1`, `thm_4_3_part2`, `thm_4_3_part3`, `thm_4_3`
- `Papers.arxiv_2512_00896.thm_4_4`
-/

public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_2512_00896

private lemma exists_clique_of_le_cliqueNum {r : ℕ} {V : Type*}
    {G : SimpleGraph V} (hω : r ≤ G.cliqueNum) :
    ∃ C : Finset V, G.IsNClique r C := by
  classical
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  have hrK : r ≤ #K := by rw [hK.card_eq]; exact hω
  obtain ⟨C, hCK, hCcard⟩ := Finset.exists_subset_card_eq hrK
  exact ⟨C, hK.isClique.subset hCK, hCcard⟩

private lemma cliqueHypergraph_edges_nonempty_of_le_cliqueNum {r : ℕ} {V : Type*}
    [DecidableEq V] [Fintype V] {G : SimpleGraph V} (hω : r ≤ G.cliqueNum) :
    (cliqueHypergraph r G).edges.Nonempty := by
  obtain ⟨C, hC⟩ := exists_clique_of_le_cliqueNum hω
  exact ⟨C, mem_cliqueHypergraph_edges_iff.mpr hC⟩

private lemma three_le_cliqueNum_of_not_cliqueFree_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (htri : ¬ G.CliqueFree 3) : 3 ≤ G.cliqueNum := by
  classical
  let φ := SimpleGraph.topEmbeddingOfNotCliqueFree htri
  have hclq : G.IsNClique 3 {φ 0, φ 1, φ 2} :=
    SimpleGraph.is3Clique_iff.mpr ⟨φ 0, φ 1, φ 2,
      φ.map_rel_iff.mpr (by decide), φ.map_rel_iff.mpr (by decide),
      φ.map_rel_iff.mpr (by decide), rfl⟩
  exact hclq.card_eq ▸ hclq.isClique.card_le_cliqueNum

private lemma cliqueEdgeSubgraph_three_adjSpectralRadius_pos {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (htri : ¬ G.CliqueFree 3)
    [DecidableRel (cliqueEdgeSubgraph 3 G).Adj] :
    0 < (cliqueEdgeSubgraph 3 G).adjSpectralRadius := by
  have hne : (cliqueHypergraph 3 G).edges.Nonempty :=
    cliqueHypergraph_edges_nonempty_of_le_cliqueNum
      (three_le_cliqueNum_of_not_cliqueFree_three htri)
  let _ : DecidableRel (cliqueHypergraph 3 G).primalGraph.Adj :=
    Classical.decRel (cliqueHypergraph 3 G).primalGraph.Adj
  have hpos := primalGraph_adjSpectralRadius_pos_of_edges_nonempty (by decide : 2 ≤ 3) hne
  have hiso : (cliqueHypergraph 3 G).primalGraph ≃g cliqueEdgeSubgraph 3 G :=
    { toEquiv := Equiv.refl V
      map_rel_iff' := by
        intro a b
        simp [cliqueEdgeSubgraph_eq_primalGraph] }
  simpa [SimpleGraph.Iso.adjSpectralRadius_eq hiso] using hpos

/-- **Lemma 2.5** (Liu–Bu 2023; `arXiv:2512.00896v1`, Section 2): for every `r ≥ 2` and finite
simple graph `G` on `V`, `|C_r(G)| ≤ (|V| / r) * ρ_r(G)`. -/
theorem lem_2_5 {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#(G.cliqueFinset r) : ℝ) ≤ (Fintype.card V : ℝ) / (r : ℝ) * cliqueSpectralRadius r G := by
  rcases isEmpty_or_nonempty V with hEmp | _
  · have hcf : G.cliqueFinset r = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C hC
      rw [SimpleGraph.mem_cliqueFinset_iff] at hC
      have hpos : 0 < #C := by rw [hC.card_eq]; omega
      obtain ⟨v, _⟩ := Finset.card_pos.mp hpos
      exact IsEmpty.false v
    simp [hcf]
  · have hcd := Hypergraph.mul_size_div_card_le_spectralRadius hr
      (cliqueHypergraph r G).isUniform_toHypergraph
    rw [TauCeti.UniformHypergraph.toHypergraph_size, card_edges_cliqueHypergraph,
      ← cliqueSpectralRadius_def] at hcd
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hmul : (r : ℝ) * (#(G.cliqueFinset r) : ℝ) ≤
        (Fintype.card V : ℝ) * cliqueSpectralRadius r G :=
      ((div_le_iff₀ hV_pos).mp hcd).trans_eq (mul_comm _ _)
    calc (#(G.cliqueFinset r) : ℝ)
        = ((r : ℝ) * (#(G.cliqueFinset r) : ℝ)) / (r : ℝ) := by field_simp [hr_pos.ne']
      _ ≤ ((Fintype.card V : ℝ) * cliqueSpectralRadius r G) / (r : ℝ) :=
          div_le_div_of_nonneg_right hmul hr_pos.le
      _ = (Fintype.card V : ℝ) / (r : ℝ) * cliqueSpectralRadius r G := by ring

/-- **Theorem 4.1** (Zhou–Bu, Section 4): for any finite simple graph `G` and integer `r` with
`3 ≤ r ≤ ω(G)`, there exists a vertex `u` such that `(r - 1) * γ_r(G) ≤ ρ_{r-1}(G_u)` and `G` has
`p = ⌈(r - 1) * γ_r(G)⌉` distinct `r`-cliques whose common intersection contains `u` and has size
at least `2`. (The source `\label{thm4.1}` writes `\beta_r(G)` for `\gamma_r(G) = \beta(H_r)`.) -/
theorem thm_4_1 {r : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hω : r ≤ G.cliqueNum) :
    ∃ u : V,
      (r - 1 : ℝ) * cliqueSpectralRatio r G ≤
        cliqueSpectralRadius (r - 1) (localInducedGraph G u) ∧
      ∃ (S : Finset (Finset V)) (hS : S.Nonempty),
        (∀ C ∈ S, G.IsNClique r C) ∧
        #S = Nat.ceil ((r - 1 : ℝ) * cliqueSpectralRatio r G) ∧
        u ∈ S.inf' hS id ∧ 2 ≤ #(S.inf' hS id) := by
  classical
  let H := cliqueHypergraph r G
  have hne : H.edges.Nonempty := cliqueHypergraph_edges_nonempty_of_le_cliqueNum hω
  obtain ⟨u, hlink, _, S, hS, hSub, hScard, hu_inf, hinf_card⟩ := thm_3_1 hr H hne
  refine ⟨u, ?_, S, hS, fun C hC ↦ mem_cliqueHypergraph_edges_iff.mp (hSub hC), ?_, hu_inf,
    hinf_card⟩
  · rw [cliqueSpectralRatio_def]
    exact hlink.trans (linkHypergraph_cliqueHypergraph_spectralRadius_le hr G u)
  · rw [cliqueSpectralRatio_def]; exact hScard

/-- **Corollary 4.2** (Zhou–Bu, Section 4): if a finite simple graph `G` contains a triangle, then
the book graph `B_p` is a subgraph of `G`, where
`p = ⌈2 * γ_3(G)⌉ ≥ ⌈2 * ρ_3(G) / ρ_2(G)⌉`. -/
theorem cor_4_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (htri : ¬ G.CliqueFree 3) [DecidableRel G.Adj] :
    let p := Nat.ceil (2 * cliqueSpectralRatio 3 G)
    SimpleGraph.bookGraph p ⊑ G ∧
      Nat.ceil (2 * cliqueSpectralRadius 3 G / G.adjSpectralRadius) ≤ p := by
  classical
  intro p
  have hω : 3 ≤ G.cliqueNum := three_le_cliqueNum_of_not_cliqueFree_three htri
  obtain ⟨u, _, S, hS, hS_clq, hScard, _, hinf_card⟩ := thm_4_1 (by decide : 3 ≤ 3) G hω
  have hp_eq : #S = p := by
    simpa [p, show ((3 : ℝ) - 1) = 2 by norm_num] using hScard
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #(S.inf' hS id))
  have ha_mem : ∀ C ∈ S, a ∈ C := fun C hC ↦ Finset.inf'_le id hC ha
  have hb_mem : ∀ C ∈ S, b ∈ C := fun C hC ↦ Finset.inf'_le id hC hb
  have hex_tip : ∀ C ∈ S, ∃ w : V, w ≠ a ∧ w ≠ b ∧ C = {a, b, w} := fun C hC ↦ by
    have hclq : G.IsNClique 3 C := hS_clq C hC
    have haC : a ∈ C := ha_mem C hC
    have hbC : b ∈ C := hb_mem C hC
    have hcard_er : #((C.erase a).erase b) = 1 := by
      have hb_er : b ∈ C.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbC⟩
      rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haC, hclq.card_eq]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hw_mem : w ∈ (C.erase a).erase b := hw_eq ▸ Finset.mem_singleton_self w
    have hwb : w ≠ b := (Finset.mem_erase.mp hw_mem).1
    have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
    refine ⟨w, hwa, hwb, ?_⟩
    have h1 : C.erase a = insert b {w} := by
      rw [← hw_eq, Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hbC⟩)]
    rw [← Finset.insert_erase haC, h1]
  choose tip htip_ne_a htip_ne_b htip_eq using hex_tip
  let eS : Fin p ≃ ↥S := (S.equivFinOfCardEq hp_eq).symm
  let f : Fin 2 ⊕ Fin p → V
    | .inl ⟨0, _⟩ => a
    | .inl ⟨1, _⟩ => b
    | .inr k => tip (eS k).1 (eS k).2
  have hfinj : Function.Injective f := by
    rintro (i | k) (j | l) heq
    · fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (hab heq)
      · exact False.elim (hab heq.symm)
      · rfl
    · fin_cases i
      · exact False.elim ((htip_ne_a (eS l).1 (eS l).2) heq.symm)
      · exact False.elim ((htip_ne_b (eS l).1 (eS l).2) heq.symm)
    · fin_cases j
      · exact False.elim ((htip_ne_a (eS k).1 (eS k).2) heq)
      · exact False.elim ((htip_ne_b (eS k).1 (eS k).2) heq)
    · dsimp only [f] at heq
      have hC_eq : (eS k).1 = (eS l).1 := by
        rw [htip_eq (eS k).1 (eS k).2, htip_eq (eS l).1 (eS l).2, heq]
      exact congrArg Sum.inr (eS.injective (Subtype.ext hC_eq))
  have hadj_ab : G.Adj a b := by
    obtain ⟨C₀, hC₀⟩ := hS
    exact (hS_clq C₀ hC₀).isClique (ha_mem C₀ hC₀) (hb_mem C₀ hC₀) hab
  let hhom : SimpleGraph.bookGraph p →g G :=
    { toFun := f
      map_rel' := by
        rintro (i | k) (j | l) hrel
        · fin_cases i <;> fin_cases j
          · exact False.elim (hrel rfl)
          · exact hadj_ab
          · exact hadj_ab.symm
          · exact False.elim (hrel rfl)
        · have hC := hS_clq (eS l).1 (eS l).2
          have htip_mem : tip (eS l).1 (eS l).2 ∈ (eS l).1 :=
            (Finset.ext_iff.mp (htip_eq (eS l).1 (eS l).2) _).mpr
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          fin_cases i
          · exact hC.isClique (ha_mem (eS l).1 (eS l).2) htip_mem
              (htip_ne_a (eS l).1 (eS l).2).symm
          · exact hC.isClique (hb_mem (eS l).1 (eS l).2) htip_mem
              (htip_ne_b (eS l).1 (eS l).2).symm
        · have hC := hS_clq (eS k).1 (eS k).2
          have htip_mem : tip (eS k).1 (eS k).2 ∈ (eS k).1 :=
            (Finset.ext_iff.mp (htip_eq (eS k).1 (eS k).2) _).mpr
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          fin_cases j
          · exact hC.isClique htip_mem (ha_mem (eS k).1 (eS k).2)
              (htip_ne_a (eS k).1 (eS k).2)
          · exact hC.isClique htip_mem (hb_mem (eS k).1 (eS k).2)
              (htip_ne_b (eS k).1 (eS k).2)
        · simp at hrel }
  refine ⟨⟨⟨hhom, hfinj⟩⟩, ?_⟩
  let _ : DecidableRel (cliqueEdgeSubgraph 3 G).Adj := Classical.decRel _
  have hρH_pos : 0 < (cliqueEdgeSubgraph 3 G).adjSpectralRadius :=
    cliqueEdgeSubgraph_three_adjSpectralRadius_pos htri
  have hρH_le : (cliqueEdgeSubgraph 3 G).adjSpectralRadius ≤ G.adjSpectralRadius :=
    SimpleGraph.adjSpectralRadius_mono (cliqueEdgeSubgraph_le 3 G)
  have hdiv : 2 * cliqueSpectralRadius 3 G / G.adjSpectralRadius ≤ 2 * cliqueSpectralRatio 3 G := by
    rw [cliqueSpectralRatio_eq_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (cliqueSpectralRadius_nonneg 3 G) hρH_pos hρH_le) (by norm_num)
  exact Nat.ceil_mono hdiv

/-- **Theorem 4.3 (part 1)** (Zhou–Bu, Section 4): let `G` be a graph with a triangle, `H` be
the `3`-clique edge subgraph of `G`, and `F` be a graph without isolated vertices. If
`(1 / 2) * spex (Δ(H)) F < γ_3(G)`, then `K_1 ∨ F` is a subgraph of `G`. -/
theorem thm_4_3_part1 {V W : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (htri : ¬ G.CliqueFree 3) [DecidableRel (cliqueEdgeSubgraph 3 G).Adj]
    (F : SimpleGraph W) (hF : ∀ w : W, ∃ w' : W, F.Adj w w')
    (h : (1 / 2 : ℝ) * spex (cliqueEdgeSubgraph 3 G).maxDegree F < cliqueSpectralRatio 3 G) :
    (⊤ : SimpleGraph Unit).join F ⊑ G := by
  classical
  let H := cliqueEdgeSubgraph 3 G
  have hne : (cliqueHypergraph 3 G).edges.Nonempty :=
    cliqueHypergraph_edges_nonempty_of_le_cliqueNum
      (three_le_cliqueNum_of_not_cliqueFree_three htri)
  obtain ⟨u, hlink, _⟩ := thm_3_1 (by decide : 3 ≤ 3) (cliqueHypergraph 3 G) hne
  have hspec_eq : (linkHypergraph (cliqueHypergraph 3 G) u).toHypergraph.spectralRadius 2 =
      (localInducedGraph H u).adjSpectralRadius :=
    linkHypergraph_cliqueHypergraph_three_spectralRadius_eq G u
  have hspex_lt : spex (Fintype.card ↥(H.neighborSet u)) F <
      (localInducedGraph H u).adjSpectralRadius := by
    have hdeg_le : Fintype.card ↥(H.neighborSet u) ≤ H.maxDegree := by
      rw [SimpleGraph.card_neighborSet_eq_degree]
      exact H.degree_le_maxDegree u
    have hmono : spex (Fintype.card ↥(H.neighborSet u)) F ≤ spex H.maxDegree F :=
      spex_mono_of_no_isolated hF hdeg_le
    have h2 : 2 * cliqueSpectralRatio 3 G ≤
        (linkHypergraph (cliqueHypergraph 3 G) u).toHypergraph.spectralRadius 2 := by
      rw [cliqueSpectralRatio_def]
      simpa [show ((3 : ℝ) - 1) = 2 by norm_num] using hlink
    linarith [hmono, h2, hspec_eq]
  obtain ⟨φ⟩ := SimpleGraph.not_free.mp (not_free_of_spex_lt hspex_lt)
  let ψ : Unit ⊕ W → V
    | .inl () => u
    | .inr w => (φ w).1
  have hψinj : Function.Injective ψ := by
    rintro (⟨⟩ | w₁) (⟨⟩ | w₂) heq
    · rfl
    · exact False.elim (H.ne_of_adj (φ w₂).2 heq)
    · exact False.elim (H.ne_of_adj (φ w₁).2 heq.symm)
    · exact congrArg Sum.inr (φ.injective (Subtype.ext heq))
  let hψhom : (⊤ : SimpleGraph Unit).join F →g G :=
    { toFun := ψ
      map_rel' := by
        rintro (⟨⟩ | w₁) (⟨⟩ | w₂) hrel
        · exact False.elim ((⊤ : SimpleGraph Unit).irrefl hrel)
        · exact cliqueEdgeSubgraph_le 3 G (φ w₂).2
        · exact (cliqueEdgeSubgraph_le 3 G (φ w₁).2).symm
        · have hadj' : (localInducedGraph H u).Adj (φ w₁) (φ w₂) :=
            φ.toHom.map_adj (by simpa using hrel)
          exact cliqueEdgeSubgraph_le 3 G ((localInducedGraph_adj (φ w₁) (φ w₂)).mp hadj') }
  exact ⟨⟨hψhom, hψinj⟩⟩

/-- **Theorem 4.3 (part 2)** (Zhou–Bu, Section 4): sufficient condition for `K_1 ∨ F ⊑ G` in
terms of `|C_3(G)|`, `|V(G)|`, `ρ_2(H)`, and `spex (Δ(H)) F`. -/
theorem thm_4_3_part2 {V W : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (htri : ¬ G.CliqueFree 3) [DecidableRel (cliqueEdgeSubgraph 3 G).Adj]
    (F : SimpleGraph W) (hF : ∀ w : W, ∃ w' : W, F.Adj w w')
    (h : (Fintype.card V : ℝ) * (cliqueEdgeSubgraph 3 G).adjSpectralRadius *
        spex (cliqueEdgeSubgraph 3 G).maxDegree F < 6 * (#(G.cliqueFinset 3) : ℝ)) :
    (⊤ : SimpleGraph Unit).join F ⊑ G := by
  have _ : Nonempty V := ⟨SimpleGraph.topEmbeddingOfNotCliqueFree htri 0⟩
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hρH_pos : 0 < (cliqueEdgeSubgraph 3 G).adjSpectralRadius :=
    cliqueEdgeSubgraph_three_adjSpectralRadius_pos htri
  have hlem := lem_2_5 (by decide : 2 ≤ 3) G
  have h1 : (1 / 2 : ℝ) * spex (cliqueEdgeSubgraph 3 G).maxDegree F < cliqueSpectralRatio 3 G := by
    rw [cliqueSpectralRatio_eq_div, lt_div_iff₀ hρH_pos]
    have hlt : (1 / 2 : ℝ) * spex (cliqueEdgeSubgraph 3 G).maxDegree F *
        (cliqueEdgeSubgraph 3 G).adjSpectralRadius <
        3 * (#(G.cliqueFinset 3) : ℝ) / (Fintype.card V : ℝ) := by
      rw [lt_div_iff₀ hV_pos]
      linarith [h]
    have hle : 3 * (#(G.cliqueFinset 3) : ℝ) / (Fintype.card V : ℝ) ≤
        cliqueSpectralRadius 3 G := by
      rw [div_le_iff₀ hV_pos]
      have hmul := mul_le_mul_of_nonneg_left hlem (by norm_num : (0 : ℝ) ≤ 3)
      calc 3 * (#(G.cliqueFinset 3) : ℝ)
          ≤ 3 * ((Fintype.card V : ℝ) / 3 * cliqueSpectralRadius 3 G) := hmul
        _ = cliqueSpectralRadius 3 G * (Fintype.card V : ℝ) := by ring
    exact hlt.trans_le hle
  exact thm_4_3_part1 G htri F hF h1

/-- **Theorem 4.3 (part 3)** (Zhou–Bu, Section 4): sufficient condition for `K_1 ∨ F ⊑ G` in
terms of `ρ_3(G)`, `Δ(H)`, and `spex (Δ(H)) F`. -/
theorem thm_4_3_part3 {V W : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (htri : ¬ G.CliqueFree 3) [DecidableRel (cliqueEdgeSubgraph 3 G).Adj]
    (F : SimpleGraph W) (hF : ∀ w : W, ∃ w' : W, F.Adj w w')
    (h : (1 / 2 : ℝ) * ((cliqueEdgeSubgraph 3 G).maxDegree : ℝ) *
        spex (cliqueEdgeSubgraph 3 G).maxDegree F < cliqueSpectralRadius 3 G) :
    (⊤ : SimpleGraph Unit).join F ⊑ G := by
  have hρH_pos : 0 < (cliqueEdgeSubgraph 3 G).adjSpectralRadius :=
    cliqueEdgeSubgraph_three_adjSpectralRadius_pos htri
  have hρH_le : (cliqueEdgeSubgraph 3 G).adjSpectralRadius ≤
      ((cliqueEdgeSubgraph 3 G).maxDegree : ℝ) :=
    (cliqueEdgeSubgraph 3 G).adjSpectralRadius_le_maxDegree
  have hspex_nn : 0 ≤ spex (cliqueEdgeSubgraph 3 G).maxDegree F :=
    spex_nonneg (cliqueEdgeSubgraph 3 G).maxDegree F
  have h1 : (1 / 2 : ℝ) * spex (cliqueEdgeSubgraph 3 G).maxDegree F < cliqueSpectralRatio 3 G := by
    rw [cliqueSpectralRatio_eq_div, lt_div_iff₀ hρH_pos]
    calc (1 / 2 : ℝ) * spex (cliqueEdgeSubgraph 3 G).maxDegree F *
          (cliqueEdgeSubgraph 3 G).adjSpectralRadius
        = (1 / 2 : ℝ) * (cliqueEdgeSubgraph 3 G).adjSpectralRadius *
            spex (cliqueEdgeSubgraph 3 G).maxDegree F := by ring
      _ ≤ (1 / 2 : ℝ) * ((cliqueEdgeSubgraph 3 G).maxDegree : ℝ) *
            spex (cliqueEdgeSubgraph 3 G).maxDegree F :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hρH_le (by norm_num)) hspex_nn
      _ < cliqueSpectralRadius 3 G := h
  exact thm_4_3_part1 G htri F hF h1

/-- **Theorem 4.3 (combined)** (Zhou–Bu, Section 4): if any of parts (1), (2), or (3) holds for
a graph `G` with a triangle and a graph `F` without isolated vertices, then `K_1 ∨ F ⊑ G`. -/
theorem thm_4_3 {V W : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : ¬ G.CliqueFree 3) [DecidableRel (cliqueEdgeSubgraph 3 G).Adj]
    (F : SimpleGraph W) (hF : ∀ w : W, ∃ w' : W, F.Adj w w')
    (h :
      (1 / 2 : ℝ) * spex (cliqueEdgeSubgraph 3 G).maxDegree F < cliqueSpectralRatio 3 G ∨
      (Fintype.card V : ℝ) * (cliqueEdgeSubgraph 3 G).adjSpectralRadius *
          spex (cliqueEdgeSubgraph 3 G).maxDegree F < 6 * (#(G.cliqueFinset 3) : ℝ) ∨
      (1 / 2 : ℝ) * ((cliqueEdgeSubgraph 3 G).maxDegree : ℝ) *
          spex (cliqueEdgeSubgraph 3 G).maxDegree F < cliqueSpectralRadius 3 G) :
    (⊤ : SimpleGraph Unit).join F ⊑ G := by
  rcases h with h1 | h2 | h3
  · exact thm_4_3_part1 G htri F hF h1
  · exact thm_4_3_part2 G htri F hF h2
  · exact thm_4_3_part3 G htri F hF h3

private lemma factorial_mul_choose_mul_inv_pow (t k : ℕ) (htk : t ≤ k) (hk : 1 ≤ k) :
    (t.factorial : ℝ) * ((k.choose t : ℕ) : ℝ) * (k : ℝ)⁻¹ ^ t =
      ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdesc : (t.factorial : ℝ) * ((k.choose t : ℕ) : ℝ) =
      ∏ i ∈ Finset.range t, ((k : ℝ) - (i : ℝ)) := by
    have hnat : t.factorial * k.choose t = k.descFactorial t :=
      (Nat.descFactorial_eq_factorial_mul_choose k t).symm
    have hcast : ((t.factorial * k.choose t : ℕ) : ℝ) = (k.descFactorial t : ℝ) :=
      congrArg Nat.cast hnat
    rw [Nat.cast_mul] at hcast
    rw [hcast, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := (Finset.mem_range.mp hi).le.trans htk
    rw [Nat.cast_sub hik]
  calc (t.factorial : ℝ) * ((k.choose t : ℕ) : ℝ) * (k : ℝ)⁻¹ ^ t
      = (∏ i ∈ Finset.range t, ((k : ℝ) - (i : ℝ))) * (k : ℝ)⁻¹ ^ t := by rw [hdesc]
    _ = (∏ i ∈ Finset.range t, ((k : ℝ) - (i : ℝ))) * ∏ _i ∈ Finset.range t, (k : ℝ)⁻¹ := by
        rw [Finset.prod_const, Finset.card_range, inv_pow]
    _ = ∏ i ∈ Finset.range t, (((k : ℝ) - (i : ℝ)) * (k : ℝ)⁻¹) := Finset.prod_mul_distrib.symm
    _ = ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        field_simp [hk_pos.ne']

private lemma choose_mul_inv_pow_mono_of_le {t m n : ℕ} (ht : 1 ≤ t) (htm : t ≤ m) (hmn : m ≤ n) :
    (m.choose t : ℝ) * (m : ℝ)⁻¹ ^ t ≤ (n.choose t : ℝ) * (n : ℝ)⁻¹ ^ t := by
  have hm : 1 ≤ m := ht.trans htm
  have hn : 1 ≤ n := hm.trans hmn
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  have hprod : ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (m : ℝ)) ≤
      ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (n : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
    · have hi_le : (i : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.mem_range.mp hi).le.trans htm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      exact sub_nonneg.mpr ((div_le_one hm_pos).mpr hi_le)
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hmn_real : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hdiv : (i : ℝ) / (n : ℝ) ≤ (i : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg i) hm_pos hmn_real
      linarith
  rw [← factorial_mul_choose_mul_inv_pow t m htm hm,
    ← factorial_mul_choose_mul_inv_pow t n (htm.trans hmn) hn,
    mul_assoc, mul_assoc] at hprod
  exact le_of_mul_le_mul_left hprod hfac_pos

private lemma localInducedGraph_cliqueNum_le_pred {V : Type*} [Finite V] (G : SimpleGraph V)
    (u : V) : (localInducedGraph G u).cliqueNum ≤ G.cliqueNum - 1 := by
  classical
  obtain ⟨S, hS⟩ := (localInducedGraph G u).exists_isNClique_cliqueNum
  have hu_not : u ∉ S.image Subtype.val := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨v, _, hv⟩
    exact G.ne_of_adj (hv ▸ v.2) rfl
  let S' : Finset V := insert u (S.image Subtype.val)
  have hS'_clq : G.IsClique (S' : Set V) := by
    intro a ha b hb hab
    simp only [S', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image,
      Subtype.exists] at ha hb
    rcases ha with rfl | ⟨v₁, hv₁, hv₁S, rfl⟩ <;> rcases hb with rfl | ⟨v₂, hv₂, hv₂S, rfl⟩
    · exact absurd rfl hab
    · exact hv₂
    · exact hv₁.symm
    · exact (localInducedGraph_adj ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩).mp
        (hS.isClique hv₁S hv₂S (fun h ↦ hab (congrArg Subtype.val h)))
  have hS'_card : #S' = (localInducedGraph G u).cliqueNum + 1 := by
    rw [Finset.card_insert_of_notMem hu_not,
      Finset.card_image_of_injective _ Subtype.val_injective, hS.card_eq]
  have hle := hS'_clq.card_le_cliqueNum
  omega

/-- **Theorem 4.4** (Zhou–Bu, Section 4): for any finite simple graph `G` and integer `r` with
`3 ≤ r ≤ ω(G)`,
`ρ_r(G) ≤ ρ(G~)^(r - 1) * choose (ω(G) - 1) (r - 1) * (ω(G) - 1) ^ (-(r - 1))`,
where `G~ = cliqueEdgeSubgraph r G`. -/
theorem thm_4_4 {r : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hω : r ≤ G.cliqueNum)
    [DecidableRel (cliqueEdgeSubgraph r G).Adj] :
    cliqueSpectralRadius r G ≤
      (cliqueEdgeSubgraph r G).adjSpectralRadius ^ (r - 1) *
        ((((G.cliqueNum - 1).choose (r - 1) : ℕ) : ℝ) *
          ((G.cliqueNum - 1 : ℕ) : ℝ)⁻¹ ^ (r - 1)) := by
  classical
  let H := cliqueHypergraph r G
  have hne : H.edges.Nonempty := cliqueHypergraph_edges_nonempty_of_le_cliqueNum hω
  let _ : DecidableRel H.primalGraph.Adj := Classical.decRel H.primalGraph.Adj
  obtain ⟨u, hu⟩ := thm_3_4 hr H hne
  have hiso : H.primalGraph ≃g cliqueEdgeSubgraph r G :=
    { toEquiv := Equiv.refl V
      map_rel_iff' := by intro a b; simp [H, cliqueEdgeSubgraph_eq_primalGraph] }
  rw [SimpleGraph.Iso.adjSpectralRadius_eq hiso] at hu
  rw [cliqueSpectralRadius_def]
  let Gu := localInducedGraph G u
  let C := cliqueHypergraph (r - 1) Gu
  have hlag_embed : (linkHypergraph H u).simplexLagrangian ≤ C.simplexLagrangian :=
    TauCeti.UniformHypergraph.simplexLagrangian_mono_of_embeds
      (linkHypergraph_cliqueHypergraph_embeds G u)
  have hlag_bound : C.simplexLagrangian ≤
      (((G.cliqueNum - 1).choose (r - 1) : ℕ) : ℝ) * ((G.cliqueNum - 1 : ℕ) : ℝ)⁻¹ ^ (r - 1) := by
    have hGu_le : Gu.cliqueNum ≤ G.cliqueNum - 1 := localInducedGraph_cliqueNum_le_pred G u
    rcases lt_or_ge Gu.cliqueNum (r - 1) with hlt | hge
    · have hzero : C.simplexLagrangian = 0 := by
        refine le_antisymm ?_ C.simplexLagrangian_nonneg
        rw [TauCeti.UniformHypergraph.simplexLagrangian_def]
        refine Real.sSup_le ?_ le_rfl
        rintro _ ⟨x, _, rfl⟩
        have hsum : C.lagrangianEval x = Gu.cliqueLagPoly (r - 1) x := by
          rw [TauCeti.UniformHypergraph.lagrangianEval_def, SimpleGraph.cliqueLagPoly_apply]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext e
          rw [mem_cliqueHypergraph_edges_iff, SimpleGraph.mem_cliqueFinset_iff]
        rw [hsum, Gu.cliqueLagPoly_eq_zero_of_cliqueNum_lt hlt x]
      rw [hzero]
      positivity
    · have hGu_ne : Nonempty ↥(G.neighborSet u) := by
        obtain ⟨s, hs⟩ := Gu.exists_isNClique_cliqueNum
        have hpos : 0 < #s := by rw [hs.card_eq]; omega
        obtain ⟨v, _⟩ := Finset.card_pos.mp hpos
        exact ⟨v⟩
      have hC_le : C.simplexLagrangian ≤
          ((Gu.cliqueNum.choose (r - 1) : ℕ) : ℝ) * (Gu.cliqueNum : ℝ)⁻¹ ^ (r - 1) := by
        rw [TauCeti.UniformHypergraph.simplexLagrangian_le_iff]
        intro x hx
        have hsum : C.lagrangianEval x = Gu.cliqueLagPoly (r - 1) x := by
          rw [TauCeti.UniformHypergraph.lagrangianEval_def, SimpleGraph.cliqueLagPoly_apply]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext e
          rw [mem_cliqueHypergraph_edges_iff, SimpleGraph.mem_cliqueFinset_iff]
        rw [hsum]
        exact Gu.cliqueLagPoly_le_choose_mul_inv_pow (by omega) hge hx
      exact hC_le.trans (choose_mul_inv_pow_mono_of_le (by omega) hge hGu_le)
  have hpow_nn : 0 ≤ (cliqueEdgeSubgraph r G).adjSpectralRadius ^ (r - 1) :=
    pow_nonneg (cliqueEdgeSubgraph r G).adjSpectralRadius_nonneg (r - 1)
  exact hu.trans (mul_le_mul_of_nonneg_left (hlag_embed.trans hlag_bound) hpow_nn)

end Papers.arxiv_2512_00896
