module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, Peleg Michaeli, "A
   generalised Ramsey--Turán problem for matchings", arXiv:2509.10679 (v1),
   https://arxiv.org/abs/2509.10679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10679.Dissolution
public import Papers.arxiv_2509_10679.ColorMerge

/-!
# Peeling (Algorithm 8 and Lemma 3.10)

Formalizes Algorithm 8 (`alg:peel`, `peel`) and Lemma 3.10 (`lem:peel`, `lem_peel`) from
Subsection 3.2 (`sec:peel`) of Peter Keevash and Peleg Michaeli, *"A generalised Ramsey–Turán
problem for matchings"* (`arXiv:2509.10679v1`, `monomatch.tex:2135-2175, 2326-2363`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_10679

open Finset

/-! ### 1. Internal Leaf Extraction and Single-Step Properties -/

private lemma exists_peel_leaves {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hacyc : IsDAcyclic G)
    (h2 : 2 ≤ (nontrivialComps G).card) :
    ∃ (j : Fin q) (L : Finset V) (j₂ : Fin q) (K₂ : Finset V),
      L ∈ geComps (G.color j) ∧ 2 ≤ L.card ∧
        IsLeafEdge (cliqueHypergraph G) (some (j, L)) ∧
      (∀ e' ∈ (cliqueHypergraph G).edges, IsLeafEdge (cliqueHypergraph G) e' →
        L.card ≤ ((cliqueHypergraph G).inc e').card) ∧
      K₂ ∈ geComps (G.color j₂) ∧ 2 ≤ K₂.card ∧
        IsLeafEdge (cliqueHypergraph G) (some (j₂, K₂)) ∧
      (j₂, K₂) ≠ (j, L) ∧ L.card ≤ K₂.card := by
  have hhf : IsHyperforest (cliqueHypergraph G) := (isDAcyclic_iff.mp hacyc).2
  have he2 : 2 ≤ (cliqueHypergraph G).edges.card :=
    (card_cliqueHypergraph_edges_ge_two_iff G).mpr h2
  obtain ⟨e₁, hl₁, hmin, e₂, hne, hl₂, hle⟩ := exists_isLeafEdge_card_le hhf he2
  obtain ⟨j, L, rfl, hL, hL2, hinc₁⟩ :=
    cliqueHypergraph_edge_is_some_of_two_le he2 hl₁.mem_edges
  obtain ⟨j₂, K₂, rfl, hK₂, hK₂2, hinc₂⟩ :=
    cliqueHypergraph_edge_is_some_of_two_le he2 hl₂.mem_edges
  rw [hinc₁] at hmin hle
  rw [hinc₂] at hle
  refine ⟨j, L, j₂, K₂, hL, hL2, hl₁, hmin, hK₂, hK₂2, hl₂, ?_, hle⟩
  intro heq
  exact hne (congrArg some heq)

private noncomputable def peelLeaves {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hacyc : IsDAcyclic G)
    (h2 : 2 ≤ (nontrivialComps G).card) : (Fin q × Finset V) × (Fin q × Finset V) :=
  let h := exists_peel_leaves hacyc h2
  ((h.choose, h.choose_spec.choose),
    (h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose))

private lemma peelLeaves_spec {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hacyc : IsDAcyclic G)
    (h2 : 2 ≤ (nontrivialComps G).card) :
    let p := peelLeaves hacyc h2
    p.1.2 ∈ geComps (G.color p.1.1) ∧ 2 ≤ p.1.2.card ∧
      IsLeafEdge (cliqueHypergraph G) (some p.1) ∧
    (∀ e' ∈ (cliqueHypergraph G).edges, IsLeafEdge (cliqueHypergraph G) e' →
      p.1.2.card ≤ ((cliqueHypergraph G).inc e').card) ∧
    p.2.2 ∈ geComps (G.color p.2.1) ∧ 2 ≤ p.2.2.card ∧
      IsLeafEdge (cliqueHypergraph G) (some p.2) ∧
    p.2 ≠ p.1 ∧ p.1.2.card ≤ p.2.2.card := by
  exact (exists_peel_leaves hacyc h2).choose_spec.choose_spec.choose_spec.choose_spec

private lemma peel_first_inc_nonempty {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hacyc : IsDAcyclic G)
    (h2 : 2 ≤ (nontrivialComps G).card) :
    ((cliqueHypergraph G).inc (some (peelLeaves hacyc h2).1)).Nonempty := by
  have hspec := peelLeaves_spec hacyc h2
  have hp : (peelLeaves hacyc h2).1 ∈ nontrivialComps G :=
    mem_nontrivialComps.mpr ⟨hspec.1, hspec.2.1⟩
  rw [cliqueHypergraph_inc_some_of_mem hp]
  exact card_pos.mp (by have := hspec.2.1; omega)

private lemma peel_dissolve_props {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (hacyc : IsDAcyclic G)
    (h2 : 2 ≤ (nontrivialComps G).card)
    (hcross : ∃ p ∈ nontrivialComps G,
      p.1 ≠ (peelLeaves hacyc h2).1.1 ∧ (peelLeaves hacyc h2).1.2.card ≤ p.2.card) :
    let leaves := peelLeaves hacyc h2
    let res := dissolve G leaves.1.1 leaves.1.2 hcross.choose.2
    IsProper res.1 ∧ IsDAcyclic res.1 ∧
      matchingNumSum res.1 + res.2.card ≤ matchingNumSum G ∧
      (cliqueHypergraph res.1).edges.card < (cliqueHypergraph G).edges.card ∧
      (∀ i : Fin q, (res.1.color i).maxMatchingSize ≤ (G.color i).maxMatchingSize) ∧
      Disjoint G.theta res.2 ∧
      res.1.theta = G.theta ∪ res.2 ∧
      (∀ ℓ : ℕ, G.copyCount ℓ ≤ res.1.copyCount ℓ) ∧
      res.2 = dissolveS G leaves.1.1 leaves.1.2 ∧
      res.2.card = (leaves.1.2.card - 1) / 2 ∧
      (nontrivialComps res.1).card < (nontrivialComps G).card := by
  have hspec := peelLeaves_spec hacyc h2
  have hp : hcross.choose ∈ nontrivialComps G := hcross.choose_spec.1
  have hne : hcross.choose.1 ≠ (peelLeaves hacyc h2).1.1 := hcross.choose_spec.2.1
  have hle : (peelLeaves hacyc h2).1.2.card ≤ hcross.choose.2.card := hcross.choose_spec.2.2
  exact lem_dissol hprop hacyc hspec.1 hspec.2.1 hspec.2.2.1
    (mem_nontrivialComps.mp hp).1 hne hle

private lemma peel_merge_props {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (hacyc : IsDAcyclic G)
    (h2 : 2 ≤ (nontrivialComps G).card)
    (hnot : ¬ ∃ p ∈ nontrivialComps G,
      p.1 ≠ (peelLeaves hacyc h2).1.1 ∧ (peelLeaves hacyc h2).1.2.card ≤ p.2.card) :
    let leaves := peelLeaves hacyc h2
    let heL := peel_first_inc_nonempty hacyc h2
    let w := linkVert (cliqueHypergraph G) (some leaves.1) heL
    let G' := mergeColor G leaves.1.1 leaves.1.2 w leaves.2.2
    (∀ i : Fin q, (G'.color i).maxMatchingSize = (G.color i).maxMatchingSize) ∧
      matchingNumSum G' = matchingNumSum G ∧
      G'.theta = G.theta ∧
      IsProper G' ∧
      IsDAcyclic G' ∧
      (cliqueHypergraph G').edges.card < (cliqueHypergraph G).edges.card ∧
      (nontrivialComps G').card < (nontrivialComps G).card ∧
      ∀ ℓ : ℕ, G.copyCount ℓ ≤ G'.copyCount ℓ := by
  have hspec := peelLeaves_spec hacyc h2
  set leaves := peelLeaves hacyc h2
  have hj₂ : leaves.2.1 = leaves.1.1 := by
    by_contra hne
    exact hnot ⟨leaves.2, mem_nontrivialComps.mpr ⟨hspec.2.2.2.2.1, hspec.2.2.2.2.2.1⟩,
      hne, hspec.2.2.2.2.2.2.2.2⟩
  have hK₂ : leaves.2.2 ∈ geComps (G.color leaves.1.1) := by
    rw [← hj₂]; exact hspec.2.2.2.2.1
  have hneLK : leaves.1.2 ≠ leaves.2.2 := fun h ↦
    hspec.2.2.2.2.2.2.2.1 (Prod.ext hj₂ h.symm)
  exact lem_mergeColor hprop hacyc leaves.1.1 leaves.1.2 leaves.2.2
    hspec.1 hK₂ hneLK hspec.2.1 hspec.2.2.2.2.2.1 hspec.2.2.1
    (peel_first_inc_nonempty hacyc h2) rfl

/-! ### 2. Algorithm 8 (`alg:peel`, `monomatch.tex:2149-2171`) -/

/-- **Algorithm 8 (`\label{alg:peel}`, `monomatch.tex:2149-2171`)**: Iteratively peels leaves
from `cliqueHypergraph G` via `dissolve` (cross-colour step) or `mergeColor` (same-colour step)
until at most one nontrivial component remains, returning `(G', S)`. Returns `(G, ∅)` outside
proper $D$-acyclic inputs with at least two nontrivial components. -/
noncomputable def peel {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) : PartialMultiColoring V q × Finset V :=
  @dite _ (IsProper G ∧ IsDAcyclic G ∧ 2 ≤ (nontrivialComps G).card) (Classical.dec _)
    (fun h ↦
      let leaves := peelLeaves h.2.1 h.2.2
      let j := leaves.1.1
      let L := leaves.1.2
      let K₂ := leaves.2.2
      @dite _ (∃ p ∈ nontrivialComps G, p.1 ≠ j ∧ L.card ≤ p.2.card) (Classical.dec _)
        (fun hcross ↦
          let res := dissolve G j L hcross.choose.2
          let next := peel res.1
          (next.1, res.2 ∪ next.2))
        (fun _ ↦
          let heL := peel_first_inc_nonempty h.2.1 h.2.2
          let w := linkVert (cliqueHypergraph G) (some leaves.1) heL
          peel (mergeColor G j L w K₂)))
    (fun _ ↦ (G, ∅))
termination_by (nontrivialComps G).card
decreasing_by
  · exact (peel_dissolve_props h.1 h.2.1 h.2.2 hcross).2.2.2.2.2.2.2.2.2.2
  · exact (peel_merge_props h.1 h.2.1 h.2.2 ‹_›).2.2.2.2.2.2.1

theorem peel_eq_self_of_not {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q}
    (h : ¬ (IsProper G ∧ IsDAcyclic G ∧ 2 ≤ (nontrivialComps G).card)) :
    peel G = (G, ∅) := by
  rw [peel.eq_def]
  exact @dite_eq_right_of_eq_false _ _ (Classical.dec _) _ _ (eq_false h)

theorem peel_eq_self_of_card_le_one {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (h : (nontrivialComps G).card ≤ 1) :
    peel G = (G, ∅) :=
  peel_eq_self_of_not fun hc ↦ by have := hc.2.2; omega

theorem peel_eq_self_of_card_edges_le_one {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (h : (cliqueHypergraph G).edges.card ≤ 1) :
    peel G = (G, ∅) :=
  peel_eq_self_of_card_le_one <| by
    by_contra hlt
    have := (card_cliqueHypergraph_edges_ge_two_iff G).mpr (by omega)
    omega

private lemma peel_unfold_step {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q}
    (h : IsProper G ∧ IsDAcyclic G ∧ 2 ≤ (nontrivialComps G).card) :
    peel G =
      @dite _ (∃ p ∈ nontrivialComps G,
          p.1 ≠ (peelLeaves h.2.1 h.2.2).1.1 ∧ (peelLeaves h.2.1 h.2.2).1.2.card ≤ p.2.card)
        (Classical.dec _)
        (fun hcross ↦
          let leaves := peelLeaves h.2.1 h.2.2
          let res := dissolve G leaves.1.1 leaves.1.2 hcross.choose.2
          let next := peel res.1
          (next.1, res.2 ∪ next.2))
        (fun _ ↦
          let leaves := peelLeaves h.2.1 h.2.2
          let heL := peel_first_inc_nonempty h.2.1 h.2.2
          let w := linkVert (cliqueHypergraph G) (some leaves.1) heL
          peel (mergeColor G leaves.1.1 leaves.1.2 w leaves.2.2)) := by
  conv_lhs => rw [peel.eq_def]
  exact @dite_eq_left_of_eq_true _ _ (Classical.dec _) _ _ (eq_true h)

theorem peel_def_of_step {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (hacyc : IsDAcyclic G)
    (h2 : 2 ≤ (nontrivialComps G).card) :
    ∃ (j : Fin q) (L : Finset V),
      L ∈ geComps (G.color j) ∧ 2 ≤ L.card ∧
        IsLeafEdge (cliqueHypergraph G) (some (j, L)) ∧
      (∀ e' ∈ (cliqueHypergraph G).edges, IsLeafEdge (cliqueHypergraph G) e' →
        L.card ≤ ((cliqueHypergraph G).inc e').card) ∧
      ((∃ (j' : Fin q) (K : Finset V), K ∈ geComps (G.color j') ∧ 2 ≤ K.card ∧
          j' ≠ j ∧ L.card ≤ K.card ∧
          let res := dissolve G j L K
          let next := peel res.1
          peel G = (next.1, res.2 ∪ next.2)) ∨
        ((¬ ∃ p ∈ nontrivialComps G, p.1 ≠ j ∧ L.card ≤ p.2.card) ∧
          ∃ K ∈ geComps (G.color j), L ≠ K ∧ 2 ≤ K.card ∧ L.card ≤ K.card ∧
            ∃ heL : ((cliqueHypergraph G).inc (some (j, L))).Nonempty,
              peel G = peel (mergeColor G j L
                (linkVert (cliqueHypergraph G) (some (j, L)) heL) K))) := by
  have h : IsProper G ∧ IsDAcyclic G ∧ 2 ≤ (nontrivialComps G).card := ⟨hprop, hacyc, h2⟩
  let leaves := peelLeaves hacyc h2
  have hspec := peelLeaves_spec hacyc h2
  refine ⟨leaves.1.1, leaves.1.2, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, ?_⟩
  rw [peel_unfold_step h]
  split_ifs with hcross
  · refine Or.inl ⟨hcross.choose.1, hcross.choose.2,
      (mem_nontrivialComps.mp hcross.choose_spec.1).1,
      (mem_nontrivialComps.mp hcross.choose_spec.1).2,
      hcross.choose_spec.2.1, hcross.choose_spec.2.2, rfl⟩
  · have hj₂ : leaves.2.1 = leaves.1.1 := by
      by_contra hne
      exact hcross ⟨leaves.2, mem_nontrivialComps.mpr ⟨hspec.2.2.2.2.1, hspec.2.2.2.2.2.1⟩,
        hne, hspec.2.2.2.2.2.2.2.2⟩
    have hK₂ : leaves.2.2 ∈ geComps (G.color leaves.1.1) := by
      rw [← hj₂]; exact hspec.2.2.2.2.1
    have hneLK : leaves.1.2 ≠ leaves.2.2 := fun heq ↦
      hspec.2.2.2.2.2.2.2.1 (Prod.ext hj₂ heq.symm)
    exact Or.inr ⟨hcross, leaves.2.2, hK₂, hneLK, hspec.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2, peel_first_inc_nonempty hacyc h2, rfl⟩

/-! ### 3. Main Theorem: Lemma 3.10 (`lem:peel`, `monomatch.tex:2328-2363`) -/

/-- **Lemma 3.10 (`\label{lem:peel}`, `monomatch.tex:2328-2363`)**: Peeling a proper
$D$-acyclic partial multi-colouring `G` produces `(G', S) = peel G` such that `G'` is proper
and $D$-acyclic, $|\mathcal{K}(G')| \le 1$, `(nontrivialComps G').card ≤ 1`,
$m_\ell(G') \ge m_\ell(G)$ for all $\ell$, $\nu(G'_i) \le \nu(G_i)$ for all $i$,
$\nu_\Sigma(G') + |S| \le \nu_\Sigma(G)$, $S$ is disjoint from $\Theta(G)$, and
$\Theta(G') = \Theta(G) \cup S$. -/
theorem lem_peel {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (hacyc : IsDAcyclic G) :
    let G' := (peel G).1
    let S := (peel G).2
    IsProper G' ∧ IsDAcyclic G' ∧
      (cliqueHypergraph G').edges.card ≤ 1 ∧
      (nontrivialComps G').card ≤ 1 ∧
      (∀ ℓ : ℕ, G.copyCount ℓ ≤ G'.copyCount ℓ) ∧
      (∀ i : Fin q, (G'.color i).maxMatchingSize ≤ (G.color i).maxMatchingSize) ∧
      matchingNumSum G' + S.card ≤ matchingNumSum G ∧
      Disjoint G.theta S ∧
      G'.theta = G.theta ∪ S := by
  induction hn : (nontrivialComps G).card using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have hle1 : (nontrivialComps G).card ≤ 1 := by omega
      have hpeel : peel G = (G, ∅) := peel_eq_self_of_card_le_one hle1
      have hedges : (cliqueHypergraph G).edges.card ≤ 1 := by
        by_contra hlt
        have := (card_cliqueHypergraph_edges_ge_two_iff G).mp (by omega)
        omega
      dsimp only
      rw [hpeel]
      refine ⟨hprop, hacyc, hedges, hle1, fun _ ↦ le_rfl, fun _ ↦ le_rfl, by simp,
        disjoint_empty_right _, (union_empty _).symm⟩
    · have h2 : 2 ≤ (nontrivialComps G).card := hn ▸ hn2
      have h : IsProper G ∧ IsDAcyclic G ∧ 2 ≤ (nontrivialComps G).card := ⟨hprop, hacyc, h2⟩
      dsimp only
      rw [peel_unfold_step h]
      split_ifs with hcross
      · let leaves := peelLeaves hacyc h2
        let res := dissolve G leaves.1.1 leaves.1.2 hcross.choose.2
        have hd := peel_dissolve_props hprop hacyc h2 hcross
        have hih := ih (nontrivialComps res.1).card (hn ▸ hd.2.2.2.2.2.2.2.2.2.2)
          hd.1 hd.2.1 rfl
        have hdisj_union : Disjoint (G.theta ∪ res.2) (peel res.1).2 :=
          hd.2.2.2.2.2.2.1 ▸ hih.2.2.2.2.2.2.2.1
        obtain ⟨hdisj_G, hdisj_T⟩ := disjoint_union_left.mp hdisj_union
        have hcard_union : (res.2 ∪ (peel res.1).2).card = res.2.card + (peel res.1).2.card :=
          card_union_of_disjoint hdisj_T
        refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1,
          fun ℓ ↦ (hd.2.2.2.2.2.2.2.1 ℓ).trans (hih.2.2.2.2.1 ℓ),
          fun i ↦ (hih.2.2.2.2.2.1 i).trans (hd.2.2.2.2.1 i), ?_,
          disjoint_union_right.mpr ⟨hd.2.2.2.2.2.1, hdisj_G⟩, ?_⟩
        · have hm1 := hd.2.2.1
          have hm2 := hih.2.2.2.2.2.2.1
          dsimp only [res, leaves] at hm1 hm2 hcard_union ⊢
          rw [hcard_union]
          omega
        · rw [hih.2.2.2.2.2.2.2.2, hd.2.2.2.2.2.2.1, union_assoc]
      · let leaves := peelLeaves hacyc h2
        let heL := peel_first_inc_nonempty hacyc h2
        let w := linkVert (cliqueHypergraph G) (some leaves.1) heL
        let G₁ := mergeColor G leaves.1.1 leaves.1.2 w leaves.2.2
        have hm := peel_merge_props hprop hacyc h2 hcross
        have hih := ih (nontrivialComps G₁).card (hn ▸ hm.2.2.2.2.2.2.1)
          hm.2.2.2.1 hm.2.2.2.2.1 rfl
        refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1,
          fun ℓ ↦ (hm.2.2.2.2.2.2.2 ℓ).trans (hih.2.2.2.2.1 ℓ),
          fun i ↦ (hih.2.2.2.2.2.1 i).trans_eq (hm.1 i), ?_, ?_, ?_⟩
        · have hm1 := hm.2.1
          have hm2 := hih.2.2.2.2.2.2.1
          dsimp only [G₁, w, heL, leaves] at hm1 hm2 ⊢
          omega
        · exact hm.2.2.1 ▸ hih.2.2.2.2.2.2.2.1
        · exact hm.2.2.1 ▸ hih.2.2.2.2.2.2.2.2

end Papers.arxiv_2509_10679
