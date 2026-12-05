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

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Generalised Ramsey–Turán Matchings

This module formalizes the foundational definitions, canonical-carrier bridges, target matching
parameters, and multi-colouring characterizations from Section 1 of Peter Keevash and Peleg
Michaeli, *"A generalised Ramsey–Turán problem for matchings"* (`arXiv:2509.10679v1`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.10679».matchingGraph`: the matching graph $t K_2$ of size $t$, defined via
  `SimpleGraph.cliqueUnion`.
* `Papers.«arxiv-2509.10679».generalizedRamseyTuranNumber`: the generalised Ramsey–Turán number
  $\mathbf{GRT}_T(n \to (H_1, \dots, H_q))$.
* `Papers.«arxiv-2509.10679».cliqueGeneralizedRamseyTuranNumber`: the clique specialisation
  $\mathbf{GRT}_\ell(n \to (H_1, \dots, H_q))$.
* `Papers.«arxiv-2509.10679».ramseyTuranNumber`: the classical Ramsey–Turán number
  $\mathbf{RT}(n; H_1, \dots, H_q, \alpha)$.
* `Papers.«arxiv-2509.10679».matchingTargetMax`,
  `Papers.«arxiv-2509.10679».matchingTargetExcess`: $\|\mathbf{t}\|_\infty$ and
  $\Lambda_{\mathbf{t}} = \sum_i (t_i - 1)$.
* `Papers.«arxiv-2509.10679».IsMultiColoring`: $q$-multi-colourings $\mathcal{G} = (G_1, \dots,
  G_q)$ and equivalence with $\neg (G \to (H_1, \dots, H_q))$.

## Source correspondence

* `monomatch.tex:422-437` — $m_T(G)$, $G \to H$, $\mathbf{GRT}_T$, $\mathbf{GRT}_\ell$.
* `monomatch.tex:460-461` — $\|\mathbf{t}\|_\infty$ and $\Lambda_{\mathbf{t}}$.
* `monomatch.tex:486-506` — $q$-multi-colourings and equivalence with Ramsey avoidance.
* `monomatch.tex:563-634` — bridges to $\mathrm{ex}(n, H)$, $\mathrm{ex}(n, T, H)$,
  $R(H_1, \dots, H_q)$, and $\mathbf{RT}(n; H_1, \dots, H_q, \alpha)$.
-/

public section

namespace Papers.arxiv_2509_10679

open SimpleGraph
open scoped BigOperators

/-! ### Matchings $t K_2$ and Copy Counts of Cliques -/

/-- A matching $t K_2$ consisting of $t$ vertex-disjoint edges, represented canonically as
`SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2)`. -/
def matchingGraph (t : ℕ) : SimpleGraph (Σ _ : Fin t, Fin 2) :=
  SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2)

theorem matchingGraph_def (t : ℕ) :
    matchingGraph t = SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2) := by
  rw [matchingGraph]

@[simp, grind =]
theorem matchingGraph_adj {t : ℕ} {u v : Σ _ : Fin t, Fin 2} :
    (matchingGraph t).Adj u v ↔ u ≠ v ∧ u.1 = v.1 := by
  rw [matchingGraph, SimpleGraph.cliqueUnion_adj]

/-- Indexed family $(t_1 K_2, \dots, t_q K_2)$ of matching target graphs. -/
def matchingTargetFam {κ : Type*} (t : κ → ℕ) (i : κ) :
    SimpleGraph (Σ _ : Fin (t i), Fin 2) :=
  matchingGraph (t i)

theorem matchingTargetFam_def {κ : Type*} (t : κ → ℕ) :
    matchingTargetFam t = fun i ↦ matchingGraph (t i) := by
  unfold matchingTargetFam
  rfl

@[simp, grind =]
theorem matchingTargetFam_apply {κ : Type*} (t : κ → ℕ) (i : κ) :
    matchingTargetFam t i = matchingGraph (t i) := by
  rw [matchingTargetFam]

/-- A graph $G$ contains a copy of $t K_2$ if and only if $G$ has a matching of size $t$. -/
theorem isContained_matchingGraph_iff {V : Type*} {G : SimpleGraph V} {t : ℕ} :
    matchingGraph t ⊑ G ↔ G.HasMatchingOfSize t := by
  classical
  constructor
  · rintro ⟨f⟩
    let edgeOf : Fin t ↪ Sym2 V :=
      { toFun i := s(f ⟨i, 0⟩, f ⟨i, 1⟩)
        inj' i j hij := by
          rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact congrArg Sigma.fst (f.injective h1)
          · exact absurd (f.injective h1) (by simp) }
    refine ⟨Finset.univ.map edgeOf, ?_, by simp⟩
    rw [isMatchingSet_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨i, _, rfl⟩
      have hne01 : (⟨i, 0⟩ : Σ _ : Fin t, Fin 2) ≠ ⟨i, 1⟩ := by simp
      exact f.toHom.map_adj (matchingGraph_adj.mpr ⟨hne01, rfl⟩)
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h ↦ hne (congrArg edgeOf h)
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      rw [SetLike.mem_coe] at hv₁ hv₂
      change v ∈ s(f ⟨i, 0⟩, f ⟨i, 1⟩) at hv₁
      change v ∈ s(f ⟨j, 0⟩, f ⟨j, 1⟩) at hv₂
      rw [Sym2.mem_iff] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;>
        exact hij (congrArg Sigma.fst (f.injective h))
  · rintro ⟨M, hM, rfl⟩
    let eqv : Fin M.card ≃ M := M.equivFin.symm
    let endpt : ∀ e : M, Fin 2 → V := fun e b ↦
      if b = 0 then (Quot.out e.1).1 else (Quot.out e.1).2
    have hend_mem : ∀ (e : M) (b : Fin 2), endpt e b ∈ e.1 := by
      intro e b
      set p := Quot.out e.1
      have hp : s(p.1, p.2) = e.1 := Quot.out_eq e.1
      fin_cases b
      · change p.1 ∈ e.1
        rw [← hp]; exact Sym2.mem_mk_left p.1 p.2
      · change (if (1 : Fin 2) = 0 then p.1 else p.2) ∈ e.1
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10, ← hp]
        exact Sym2.mem_mk_right p.1 p.2
    have hend_adj : ∀ e : M, G.Adj (endpt e 0) (endpt e 1) := by
      intro e
      set p := Quot.out e.1
      have hp : s(p.1, p.2) = e.1 := Quot.out_eq e.1
      have heG : e.1 ∈ G.edgeSet := hM.1 e.2
      rw [← hp] at heG
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      change G.Adj p.1 (if (1 : Fin 2) = 0 then p.1 else p.2)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10]
      exact heG
    refine ⟨⟨⟨fun p ↦ endpt (eqv p.1) p.2, ?_⟩, ?_⟩⟩
    · intro p q hpq
      rcases matchingGraph_adj.mp hpq with ⟨hne, hfst⟩
      obtain ⟨i, b₁⟩ := p; obtain ⟨j, b₂⟩ := q
      dsimp only at hfst; subst hfst
      have hb : b₁ ≠ b₂ := fun h ↦ hne (congrArg (Sigma.mk i) h)
      fin_cases b₁ <;> fin_cases b₂
      · exact absurd rfl hb
      · exact hend_adj (eqv i)
      · exact (hend_adj (eqv i)).symm
      · exact absurd rfl hb
    · intro p q hpq
      obtain ⟨i, b₁⟩ := p; obtain ⟨j, b₂⟩ := q
      change endpt (eqv i) b₁ = endpt (eqv j) b₂ at hpq
      by_cases hij : i = j
      · subst hij
        by_cases hb : b₁ = b₂
        · exact congrArg (Sigma.mk i) hb
        · exfalso
          have hadj := hend_adj (eqv i)
          fin_cases b₁ <;> fin_cases b₂
          · exact hb rfl
          · exact hadj.ne hpq
          · exact hadj.ne hpq.symm
          · exact hb rfl
      · exfalso
        have hne_e : (eqv i).1 ≠ (eqv j).1 := fun h ↦ hij (eqv.injective (Subtype.ext h))
        have hdisj := hM.2 (eqv i).2 (eqv j).2 hne_e
        have hm₁ : endpt (eqv i) b₁ ∈ ((eqv i).1 : Set V) := hend_mem (eqv i) b₁
        have hm₂ : endpt (eqv i) b₁ ∈ ((eqv j).1 : Set V) := by
          rw [SetLike.mem_coe, hpq]
          exact hend_mem (eqv j) b₂
        exact Set.disjoint_left.mp hdisj hm₁ hm₂

/-- In a finite graph $G$, $t K_2 \sqsubseteq G$ iff $t \le \nu(G)$. -/
@[simp, grind =]
theorem isContained_matchingGraph_iff_le_maxMatchingSize {V : Type*} [Fintype V]
    {G : SimpleGraph V} {t : ℕ} :
    matchingGraph t ⊑ G ↔ t ≤ G.maxMatchingSize := by
  rw [isContained_matchingGraph_iff, hasMatchingOfSize_iff_le_maxMatchingSize]

/-- A finite graph $G$ is $t K_2$-free iff $\nu(G) < t$. -/
theorem free_matchingGraph_iff_maxMatchingSize_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} {t : ℕ} :
    (matchingGraph t).Free G ↔ G.maxMatchingSize < t := by
  rw [SimpleGraph.Free, isContained_matchingGraph_iff_le_maxMatchingSize, not_le]

@[simp]
theorem isEmpty_copy_matchingGraph_iff_maxMatchingSize_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} {t : ℕ} :
    IsEmpty ((matchingGraph t).Copy G) ↔ G.maxMatchingSize < t := by
  rw [← not_nonempty_iff]
  exact free_matchingGraph_iff_maxMatchingSize_lt

/-- For $t \ge 1$, a finite graph $G$ is $t K_2$-free iff $\nu(G) \le t - 1$. -/
theorem free_matchingGraph_iff_maxMatchingSize_le_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) :
    (matchingGraph t).Free G ↔ G.maxMatchingSize ≤ t - 1 := by
  rw [free_matchingGraph_iff_maxMatchingSize_lt]
  omega

/-- The unlabelled copy count $m_{K_\ell}(G)$ of $K_\ell$ in a finite graph $G$ equals the
cardinality of `G.cliqueFinset ℓ`. -/
theorem copyCount_top_eq_card_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) :
    G.copyCount (⊤ : SimpleGraph (Fin ℓ)) = (G.cliqueFinset ℓ).card := by
  rename_i instFintype instDecV instDecAdj
  have h1 : instDecV = Classical.decEq V := Subsingleton.elim _ _
  have h2 : instDecAdj = Classical.decRel G.Adj := Subsingleton.elim _ _
  subst h1; subst h2
  classical
  let toClique : {G' : G.Subgraph // Nonempty ((⊤ : SimpleGraph (Fin ℓ)) ≃g G'.coe)} →
      G.cliqueFinset ℓ := fun ⟨G', hiso⟩ ↦
    ⟨G'.verts.toFinset, by
      rcases hiso with ⟨e⟩
      rw [mem_cliqueFinset_iff, isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv
        rw [Finset.mem_coe, Set.mem_toFinset] at hu hv
        obtain ⟨i, hi⟩ := e.surjective ⟨u, hu⟩
        obtain ⟨j, hj⟩ := e.surjective ⟨v, hv⟩
        have hij : i ≠ j := fun h ↦ huv (congrArg Subtype.val (hi.symm.trans (h ▸ hj)))
        have hadj : G'.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ := hi ▸ hj ▸ e.map_rel_iff.mpr hij
        exact G'.adj_sub hadj
      · rw [Set.toFinset_card]
        exact (Fintype.card_congr e.toEquiv).symm.trans (Fintype.card_fin ℓ)⟩
  let ofClique : G.cliqueFinset ℓ →
      {G' : G.Subgraph // Nonempty ((⊤ : SimpleGraph (Fin ℓ)) ≃g G'.coe)} := fun ⟨s, hs⟩ ↦
    let G' : G.Subgraph :=
      { verts := (s : Set V)
        Adj u v := u ∈ s ∧ v ∈ s ∧ u ≠ v
        adj_sub := by
          rintro u v ⟨hu, hv, huv⟩
          exact (mem_cliqueFinset_iff.mp hs).1 hu hv huv
        edge_vert := fun h ↦ h.1
        symm := ⟨fun _ _ ⟨hu, hv, huv⟩ ↦ ⟨hv, hu, huv.symm⟩⟩ }
    ⟨G', by
      have hcard : Fintype.card s = ℓ := by
        rw [Fintype.card_coe]; exact (mem_cliqueFinset_iff.mp hs).2
      let e0 : Fin ℓ ≃ G'.verts := (Fintype.equivFinOfCardEq hcard).symm
      refine ⟨⟨e0, ?_⟩⟩
      intro i j
      simp only [top_adj, G', Subgraph.coe_adj]
      exact ⟨fun ⟨_, _, hne⟩ ↦ fun h ↦ hne (congrArg Subtype.val (congrArg e0 h)),
        fun hij ↦ ⟨(e0 i).2, (e0 j).2, fun h ↦ hij (e0.injective (Subtype.ext h))⟩⟩⟩
  have hbij : Function.Bijective toClique := by
    refine ⟨?_, ?_⟩
    · rintro ⟨G₁, ⟨e₁⟩⟩ ⟨G₂, ⟨e₂⟩⟩ heq
      have hverts : G₁.verts = G₂.verts := by
        have htf : G₁.verts.toFinset = G₂.verts.toFinset := congrArg Subtype.val heq
        simpa using congrArg (fun t : Finset V ↦ (t : Set V)) htf
      refine Subtype.ext (Subgraph.ext hverts ?_)
      ext u v
      have hfull : ∀ (G' : G.Subgraph) (_ : (⊤ : SimpleGraph (Fin ℓ)) ≃g G'.coe),
          G'.Adj u v ↔ u ∈ G'.verts ∧ v ∈ G'.verts ∧ u ≠ v := by
        intro G' e
        refine ⟨fun h ↦ ⟨G'.edge_vert h, G'.edge_vert h.symm, (G'.adj_sub h).ne⟩, ?_⟩
        rintro ⟨hu, hv, huv⟩
        obtain ⟨i, hi⟩ := e.surjective ⟨u, hu⟩
        obtain ⟨j, hj⟩ := e.surjective ⟨v, hv⟩
        have hij : i ≠ j := fun h ↦ huv (congrArg Subtype.val (hi.symm.trans (h ▸ hj)))
        have hadj : G'.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ := hi ▸ hj ▸ e.map_rel_iff.mpr hij
        exact hadj
      rw [hfull G₁ e₁, hfull G₂ e₂, hverts]
    · intro ⟨s, hs⟩
      refine ⟨ofClique ⟨s, hs⟩, Subtype.ext ?_⟩
      simp [toClique, ofClique]
  rw [SimpleGraph.copyCount, ← Fintype.card_subtype, Fintype.card_of_bijective hbij,
    Fintype.card_coe]

/-- Monotonicity of $m_{K_\ell}(G)$ with respect to the subgraph order. -/
theorem copyCount_top_mono {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (ℓ : ℕ) :
    G₁.copyCount (⊤ : SimpleGraph (Fin ℓ)) ≤ G₂.copyCount (⊤ : SimpleGraph (Fin ℓ)) := by
  classical
  rw [copyCount_top_eq_card_cliqueFinset, copyCount_top_eq_card_cliqueFinset]
  refine Finset.card_le_card fun s hs ↦ ?_
  rw [mem_cliqueFinset_iff] at hs ⊢
  exact ⟨hs.1.mono hle, hs.2⟩

/-- Complete-graph copy count $m_{K_\ell}(K_n) = \binom{n}{\ell}$. -/
@[simp, grind =]
theorem copyCount_top_completeGraph {V : Type*} [Fintype V] (ℓ : ℕ) :
    (⊤ : SimpleGraph V).copyCount (⊤ : SimpleGraph (Fin ℓ)) = (Fintype.card V).choose ℓ := by
  classical
  rw [copyCount_top_eq_card_cliqueFinset]
  have h : ((⊤ : SimpleGraph V).cliqueFinset ℓ) = (Finset.univ : Finset V).powersetCard ℓ := by
    ext s
    simp [mem_cliqueFinset_iff, isNClique_iff, Finset.mem_powersetCard]
  rw [h, Finset.card_powersetCard, Finset.card_univ]

/-! ### Generalised Ramsey–Turán Numbers and Specialisations -/

/-- The **generalised Ramsey–Turán number** $\mathbf{GRT}_T(n \to (H_1, \dots, H_q))$, defined as
$\max \{ m_T(G) : G \not\to (H_1, \dots, H_q),\ |V(G)| = n \}$. -/
noncomputable def generalizedRamseyTuranNumber {U κ : Type*} {W : κ → Type*}
    (T : SimpleGraph U) (n : ℕ) (H : ∀ i : κ, SimpleGraph (W i)) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), ¬ G.IsEdgeRamsey H ∧ G.copyCount T = m}

theorem generalizedRamseyTuranNumber_def {U κ : Type*} {W : κ → Type*}
    (T : SimpleGraph U) (n : ℕ) (H : ∀ i : κ, SimpleGraph (W i)) :
    generalizedRamseyTuranNumber T n H =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), ¬ G.IsEdgeRamsey H ∧ G.copyCount T = m} := by
  rw [generalizedRamseyTuranNumber]

private lemma bddAbove_generalizedRamseyTuranSet {U κ : Type*} {W : κ → Type*}
    (T : SimpleGraph U) (n : ℕ) (H : ∀ i : κ, SimpleGraph (W i)) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), ¬ G.IsEdgeRamsey H ∧ G.copyCount T = m} := by
  classical
  refine ⟨(Finset.univ : Finset (SimpleGraph (Fin n))).sup fun G ↦ G.copyCount T, ?_⟩
  rintro m ⟨G, _, rfl⟩
  exact Finset.le_sup (f := fun G : SimpleGraph (Fin n) ↦ G.copyCount T) (Finset.mem_univ G)

/-- Every $n$-vertex graph $G$ satisfying $G \not\to H$ has at most
$\mathbf{GRT}_T(n \to H)$ unlabelled copies of $T$. -/
theorem copyCount_le_generalizedRamseyTuranNumber {U V κ : Type*} [Fintype V] {W : κ → Type*}
    {T : SimpleGraph U} {n : ℕ} {H : ∀ i : κ, SimpleGraph (W i)} {G : SimpleGraph V}
    (hcard : Fintype.card V = n) (hG : ¬ G.IsEdgeRamsey H) :
    G.copyCount T ≤ generalizedRamseyTuranNumber T n H := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin n) := G.map e.toEmbedding
  have hIso : G ≃g G' := Iso.map e G
  have hG' : ¬ G'.IsEdgeRamsey H := fun hR ↦ hG ((hIso.isEdgeRamsey_iff).mpr hR)
  have hcnt : G.copyCount T = G'.copyCount T := copyCount_iso_congr hIso Iso.refl
  rw [hcnt, generalizedRamseyTuranNumber_def]
  exact le_csSup (bddAbove_generalizedRamseyTuranSet T n H) ⟨G', hG', rfl⟩

/-- When at least one $n$-vertex graph avoids $H$ in the Ramsey sense, the maximum in
$\mathbf{GRT}_T(n \to H)$ is attained by some `G : SimpleGraph (Fin n)`. -/
theorem exists_not_isEdgeRamsey_copyCount_eq_generalizedRamseyTuranNumber
    {U κ : Type*} {W : κ → Type*} (T : SimpleGraph U) (n : ℕ)
    (H : ∀ i : κ, SimpleGraph (W i))
    (hex : ∃ G : SimpleGraph (Fin n), ¬ G.IsEdgeRamsey H) :
    ∃ G : SimpleGraph (Fin n),
      ¬ G.IsEdgeRamsey H ∧ G.copyCount T = generalizedRamseyTuranNumber T n H := by
  rcases hex with ⟨G₀, hG₀⟩
  have hne : {m : ℕ | ∃ G : SimpleGraph (Fin n), ¬ G.IsEdgeRamsey H ∧ G.copyCount T = m}.Nonempty :=
    ⟨G₀.copyCount T, G₀, hG₀, rfl⟩
  rw [generalizedRamseyTuranNumber_def]
  exact Nat.sSup_mem hne (bddAbove_generalizedRamseyTuranSet T n H)

/-- Upper-bound characterization of $\mathbf{GRT}_T(n \to H)$. -/
theorem generalizedRamseyTuranNumber_le_iff {U κ : Type*} {W : κ → Type*}
    {T : SimpleGraph U} {n m : ℕ} {H : ∀ i : κ, SimpleGraph (W i)}
    (hex : ∃ G : SimpleGraph (Fin n), ¬ G.IsEdgeRamsey H) :
    generalizedRamseyTuranNumber T n H ≤ m ↔
      ∀ G : SimpleGraph (Fin n), ¬ G.IsEdgeRamsey H → G.copyCount T ≤ m := by
  refine ⟨fun hle G hG ↦
    (copyCount_le_generalizedRamseyTuranNumber (Fintype.card_fin n) hG).trans hle, ?_⟩
  intro hall
  obtain ⟨G, hG, hEq⟩ :=
    exists_not_isEdgeRamsey_copyCount_eq_generalizedRamseyTuranNumber T n H hex
  exact hEq ▸ hall G hG

/-- The clique specialisation $\mathbf{GRT}_\ell(n \to (H_1, \dots, H_q)) :=
\mathbf{GRT}_{K_\ell}(n \to (H_1, \dots, H_q))$. -/
noncomputable def cliqueGeneralizedRamseyTuranNumber {κ : Type*} {W : κ → Type*}
    (ℓ n : ℕ) (H : ∀ i : κ, SimpleGraph (W i)) : ℕ :=
  generalizedRamseyTuranNumber (⊤ : SimpleGraph (Fin ℓ)) n H

theorem cliqueGeneralizedRamseyTuranNumber_def {κ : Type*} {W : κ → Type*}
    (ℓ n : ℕ) (H : ∀ i : κ, SimpleGraph (W i)) :
    cliqueGeneralizedRamseyTuranNumber ℓ n H =
      generalizedRamseyTuranNumber (⊤ : SimpleGraph (Fin ℓ)) n H := by
  rw [cliqueGeneralizedRamseyTuranNumber]

/-- The **Ramsey–Turán number** $\mathbf{RT}(n; H_1, \dots, H_q, \alpha)$, maximizing the number of
edges in an $n$-vertex graph $G$ with $G \not\to (H_1, \dots, H_q)$ and $\alpha(G) \le \alpha$. -/
noncomputable def ramseyTuranNumber {κ : Type*} {W : κ → Type*}
    (n : ℕ) (H : ∀ i : κ, SimpleGraph (W i)) (α : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n),
    ¬ G.IsEdgeRamsey H ∧ G.indepNum ≤ α ∧ G.copyCount (⊤ : SimpleGraph (Fin 2)) = m}

theorem ramseyTuranNumber_def {κ : Type*} {W : κ → Type*}
    (n : ℕ) (H : ∀ i : κ, SimpleGraph (W i)) (α : ℕ) :
    ramseyTuranNumber n H α =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n),
        ¬ G.IsEdgeRamsey H ∧ G.indepNum ≤ α ∧ G.copyCount (⊤ : SimpleGraph (Fin 2)) = m} := by
  rw [ramseyTuranNumber]

/-- For $n$-vertex graphs, $\mathbf{GRT}_2(n \to H) = \mathbf{RT}(n; H, n + 1)$. -/
theorem cliqueGeneralizedRamseyTuranNumber_two_eq_ramseyTuranNumber {κ : Type*} {W : κ → Type*}
    (n : ℕ) (H : ∀ i : κ, SimpleGraph (W i)) :
    cliqueGeneralizedRamseyTuranNumber 2 n H = ramseyTuranNumber n H (n + 1) := by
  rw [cliqueGeneralizedRamseyTuranNumber_def, generalizedRamseyTuranNumber_def,
    ramseyTuranNumber_def]
  congr 1; ext m
  constructor
  · rintro ⟨G, hG, hm⟩
    refine ⟨G, hG, ?_, hm⟩
    obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    have hle : s.card ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
    rw [hs.2] at hle; omega
  · rintro ⟨G, hG, _, hm⟩
    exact ⟨G, hG, hm⟩

private lemma isEdgeRamsey_fin_one_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    G.IsEdgeRamsey (fun _ : Fin 1 ↦ H) ↔ H ⊑ G := by
  have hlabel : ∀ (C : G.EdgeLabeling (Fin 1)) (i : Fin 1), C.labelGraph i = G := by
    intro C i
    ext u v
    simp only [EdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨hadj, _⟩ ↦ hadj, fun hadj ↦ ⟨hadj, Subsingleton.elim _ _⟩⟩
  rw [isEdgeRamsey_iff]
  constructor
  · intro h
    let C : G.EdgeLabeling (Fin 1) := EdgeLabeling.mk (fun _ _ _ ↦ 0) (fun _ _ _ ↦ rfl)
    obtain ⟨i, hi⟩ := h C
    rwa [hlabel C i] at hi
  · intro h C
    refine ⟨0, ?_⟩
    rwa [hlabel C 0]

/-- Single-colour specialisation $\mathbf{GRT}_T(n \to (H)) = \mathrm{ex}(n, T, H)$. -/
theorem generalizedRamseyTuranNumber_fin_one_eq_generalizedExtremalNumber
    {U W : Type*} (T : SimpleGraph U) (n : ℕ) (H : SimpleGraph W) :
    generalizedRamseyTuranNumber T n (fun _ : Fin 1 ↦ H) = generalizedExtremalNumber n T H := by
  rw [generalizedRamseyTuranNumber_def, generalizedExtremalNumber_def]
  congr 1; ext m
  have hfree : ∀ G : SimpleGraph (Fin n),
      ¬ G.IsEdgeRamsey (fun _ : Fin 1 ↦ H) ↔ H.Free G := by
    intro G
    rw [isEdgeRamsey_fin_one_iff, SimpleGraph.Free]
  constructor
  · rintro ⟨G, hG, hm⟩
    exact ⟨G, (hfree G).mp hG, hm⟩
  · rintro ⟨G, hG, hm⟩
    exact ⟨G, (hfree G).mpr hG, hm⟩

/-- Single-colour edge specialisation $\mathbf{GRT}_2(n \to (H)) = \mathrm{ex}(n, H)$. -/
theorem cliqueGeneralizedRamseyTuranNumber_two_fin_one_eq_extremalNumber
    {W : Type*} (n : ℕ) (H : SimpleGraph W) :
    cliqueGeneralizedRamseyTuranNumber 2 n (fun _ : Fin 1 ↦ H) = extremalNumber n H := by
  rw [cliqueGeneralizedRamseyTuranNumber_def,
    generalizedRamseyTuranNumber_fin_one_eq_generalizedExtremalNumber,
    generalizedExtremalNumber_top_fin_two_eq_extremalNumber]

/-- When the empty graph on $n$ vertices avoids $H$ (for instance whenever $q \ge 1$ and every
$H_i$ has at least one edge), $\mathbf{GRT}_2(n \to H) < \binom{n}{2}$ iff $K_n \to H$. -/
theorem cliqueGeneralizedRamseyTuranNumber_two_lt_choose_iff_isEdgeRamsey_top
    {κ : Type*} {W : κ → Type*} {n : ℕ} {H : ∀ i : κ, SimpleGraph (W i)}
    (hbot : ¬ (⊥ : SimpleGraph (Fin n)).IsEdgeRamsey H) :
    cliqueGeneralizedRamseyTuranNumber 2 n H < n.choose 2 ↔
      (⊤ : SimpleGraph (Fin n)).IsEdgeRamsey H := by
  classical
  have hex : ∃ G : SimpleGraph (Fin n), ¬ G.IsEdgeRamsey H := ⟨⊥, hbot⟩
  constructor
  · intro hlt
    by_contra hnot
    have hle := copyCount_le_generalizedRamseyTuranNumber
      (T := (⊤ : SimpleGraph (Fin 2))) (Fintype.card_fin n) hnot
    rw [copyCount_top_completeGraph, Fintype.card_fin,
      ← cliqueGeneralizedRamseyTuranNumber_def] at hle
    exact (hlt.trans_le hle).false
  · intro htop
    obtain ⟨G, hG, hEq⟩ :=
      exists_not_isEdgeRamsey_copyCount_eq_generalizedRamseyTuranNumber
        (⊤ : SimpleGraph (Fin 2)) n H hex
    rw [cliqueGeneralizedRamseyTuranNumber_def, ← hEq, copyCount_top_fin_two]
    have hne : G ≠ ⊤ := fun h ↦ hG (h ▸ htop)
    have hsub : G.edgeFinset ⊂ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      refine ssubset_iff_subset_ne.mpr ⟨edgeFinset_subset_edgeFinset.mpr le_top, ?_⟩
      intro heq
      exact hne (edgeFinset_inj.mp heq)
    have hcard : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
      rw [← copyCount_top_fin_two, copyCount_top_completeGraph, Fintype.card_fin]
    exact (Finset.card_lt_card hsub).trans_eq hcard

/-! ### Matching Target Vector Parameters $\|\mathbf{t}\|_\infty$ and $\Lambda_{\mathbf{t}}$ -/

/-- The maximum target matching size $\|\mathbf{t}\|_\infty = \max_{i} t_i$. -/
def matchingTargetMax {q : ℕ} (t : Fin q → ℕ) : ℕ :=
  Finset.univ.sup t

theorem matchingTargetMax_def {q : ℕ} (t : Fin q → ℕ) :
    matchingTargetMax t = Finset.univ.sup t := by
  rw [matchingTargetMax]

/-- The target excess sum $\Lambda_{\mathbf{t}} = \|\mathbf{t} - \mathbf{1}_q\|_1 =
\sum_{i=1}^q (t_i - 1)$. -/
def matchingTargetExcess {q : ℕ} (t : Fin q → ℕ) : ℕ :=
  ∑ i : Fin q, (t i - 1)

theorem matchingTargetExcess_def {q : ℕ} (t : Fin q → ℕ) :
    matchingTargetExcess t = ∑ i : Fin q, (t i - 1) := by
  rw [matchingTargetExcess]

theorem le_matchingTargetMax {q : ℕ} (t : Fin q → ℕ) (i : Fin q) :
    t i ≤ matchingTargetMax t := by
  rw [matchingTargetMax]
  exact Finset.le_sup (Finset.mem_univ i)

theorem exists_eq_matchingTargetMax {q : ℕ} (hq : 1 ≤ q) (t : Fin q → ℕ) :
    ∃ i : Fin q, t i = matchingTargetMax t := by
  rw [matchingTargetMax]
  have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne t
  exact ⟨i, hi.symm⟩

theorem one_le_matchingTargetMax {q : ℕ} (hq : 1 ≤ q) {t : Fin q → ℕ}
    (ht : ∀ i, 1 ≤ t i) : 1 ≤ matchingTargetMax t := by
  obtain ⟨i, hi⟩ := exists_eq_matchingTargetMax hq t
  exact hi ▸ ht i

theorem matchingTargetMax_sub_one_le_matchingTargetExcess {q : ℕ} (hq : 1 ≤ q)
    (t : Fin q → ℕ) :
    matchingTargetMax t - 1 ≤ matchingTargetExcess t := by
  obtain ⟨i, hi⟩ := exists_eq_matchingTargetMax hq t
  rw [← hi, matchingTargetExcess_def]
  exact Finset.single_le_sum (f := fun j : Fin q ↦ t j - 1)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

@[simp]
theorem matchingTargetMax_fin_one (t₀ : ℕ) :
    matchingTargetMax (fun _ : Fin 1 ↦ t₀) = t₀ := by
  simp [matchingTargetMax_def]

@[simp]
theorem matchingTargetExcess_fin_one (t₀ : ℕ) :
    matchingTargetExcess (fun _ : Fin 1 ↦ t₀) = t₀ - 1 := by
  simp [matchingTargetExcess_def]

@[simp]
theorem matchingTargetMax_const {q : ℕ} (hq : 1 ≤ q) (t₀ : ℕ) :
    matchingTargetMax (fun _ : Fin q ↦ t₀) = t₀ := by
  obtain ⟨i, hi⟩ := exists_eq_matchingTargetMax hq (fun _ : Fin q ↦ t₀)
  exact hi.symm

@[simp]
theorem matchingTargetExcess_const (q t₀ : ℕ) :
    matchingTargetExcess (fun _ : Fin q ↦ t₀) = q * (t₀ - 1) := by
  simp [matchingTargetExcess_def]

/-! ### $q$-Multi-Colourings and Vertex-Cover Matching Bounds -/

/-- A **$q$-multi-colouring** of a graph $G$ is an indexed family $c = (G_i)_{i \in \kappa}$ of
simple graphs on $V$ whose union of edge sets equals $G$ ($\bigsqcup_i G_i = G$). -/
def IsMultiColoring {V κ : Type*} (G : SimpleGraph V) (c : κ → SimpleGraph V) : Prop :=
  (⨆ i : κ, c i) = G

@[simp, grind =]
theorem isMultiColoring_iff {V κ : Type*} {G : SimpleGraph V} {c : κ → SimpleGraph V} :
    IsMultiColoring G c ↔ (⨆ i : κ, c i) = G := by
  rw [IsMultiColoring]

theorem IsMultiColoring.le {V κ : Type*} {G : SimpleGraph V} {c : κ → SimpleGraph V}
    (hc : IsMultiColoring G c) (i : κ) : c i ≤ G := by
  rw [isMultiColoring_iff] at hc
  exact hc ▸ le_iSup c i

theorem isMultiColoring_iff_adj {V κ : Type*} {G : SimpleGraph V} {c : κ → SimpleGraph V} :
    IsMultiColoring G c ↔ ∀ u v : V, G.Adj u v ↔ ∃ i : κ, (c i).Adj u v := by
  rw [isMultiColoring_iff]
  constructor
  · rintro rfl u v
    simp
  · intro h
    ext u v
    simp [h u v]

/-- Equivalence between usual $q$-edge-colourings and $q$-multi-colourings in Ramsey avoidance:
for nonempty $\kappa$, $G \not\to H$ iff there exists a $\kappa$-multi-colouring $c$ of $G$ such
that $c_i$ is $H_i$-free for every $i \in \kappa$. -/
theorem not_isEdgeRamsey_iff_exists_isMultiColoring {V κ : Type*} [Nonempty κ]
    {W : κ → Type*} {G : SimpleGraph V} {H : ∀ i : κ, SimpleGraph (W i)} :
    ¬ G.IsEdgeRamsey H ↔
      ∃ c : κ → SimpleGraph V, IsMultiColoring G c ∧ ∀ i : κ, (H i).Free (c i) := by
  classical
  rw [isEdgeRamsey_iff, not_forall]
  simp only [not_exists]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨fun i ↦ C.labelGraph i, ?_, fun i ↦ hC i⟩
    rw [isMultiColoring_iff_adj]
    intro u v
    simp only [EdgeLabeling.labelGraph_adj]
    exact ⟨fun hadj ↦ ⟨C.get u v hadj, hadj, rfl⟩, fun ⟨_, hadj, _⟩ ↦ hadj⟩
  · rintro ⟨c, hc, hfree⟩
    have hadj_iff := isMultiColoring_iff_adj.mp hc
    let pickColor : Sym2 V → κ := fun e ↦
      if h : ∃ i : κ, e ∈ (c i).edgeSet then Classical.choose h else Classical.arbitrary κ
    let C : G.EdgeLabeling κ := fun e ↦ pickColor e.1
    refine ⟨C, fun i hcont ↦ hfree i ?_⟩
    have hle : C.labelGraph i ≤ c i := by
      intro u v huv
      rw [EdgeLabeling.labelGraph_adj] at huv
      obtain ⟨hadjG, hget⟩ := huv
      have hex : ∃ j : κ, s(u, v) ∈ (c j).edgeSet := by
        obtain ⟨j, hj⟩ := (hadj_iff u v).mp hadjG
        exact ⟨j, hj⟩
      change (if h : ∃ j : κ, s(u, v) ∈ (c j).edgeSet then Classical.choose h
        else Classical.arbitrary κ) = i at hget
      split at hget
      · next hex' =>
        rw [← hget]
        exact Classical.choose_spec hex'
      · next hnot =>
        exact absurd hex hnot
    rcases hcont with ⟨f⟩
    exact ⟨⟨⟨f, fun h ↦ hle (f.toHom.map_adj h)⟩, f.injective⟩⟩

/-- Matching-number characterization of $G \not\to \mathbf{t} K_2$: for $q \ge 1$ and
$\mathbf{t} \in \mathbb{N}_+^q$, $G \not\to \mathbf{t} K_2$ iff $G$ admits a $q$-multi-colouring
$c$ with $\nu(c_i) \le t_i - 1$ for all $i \in \mathrm{Fin}\, q$. -/
theorem not_isEdgeRamsey_matchingTargetFam_iff {V : Type*} [Fintype V] {q : ℕ} (hq : 1 ≤ q)
    {t : Fin q → ℕ} (ht : ∀ i, 1 ≤ t i) {G : SimpleGraph V} :
    ¬ G.IsEdgeRamsey (matchingTargetFam t) ↔
      ∃ c : Fin q → SimpleGraph V,
        IsMultiColoring G c ∧ ∀ i : Fin q, (c i).maxMatchingSize ≤ t i - 1 := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  rw [not_isEdgeRamsey_iff_exists_isMultiColoring]
  simp only [matchingTargetFam_apply]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦
    free_matchingGraph_iff_maxMatchingSize_le_sub_one (ht i)

/-- If every edge of $H$ is incident to $S$, then $\nu(H) \le |S|$. -/
theorem maxMatchingSize_le_card_of_isVertexCover {V : Type*} [Fintype V]
    {H : SimpleGraph V} {S : Finset V} (hcov : H.IsVertexCover (S : Set V)) :
    H.maxMatchingSize ≤ S.card := by
  classical
  rw [maxMatchingSize_le_iff]
  intro M hM
  have hex : ∀ e : M, ∃ u ∈ S, u ∈ e.1 := by
    rintro ⟨e, heM⟩
    have heH : e ∈ H.edgeSet := hM.1 heM
    induction e using Sym2.ind with | _ a b =>
    rcases hcov heH with ha | hb
    · exact ⟨a, ha, Sym2.mem_mk_left a b⟩
    · exact ⟨b, hb, Sym2.mem_mk_right a b⟩
  let pick : M → S := fun e ↦ ⟨Classical.choose (hex e), (Classical.choose_spec (hex e)).1⟩
  have hinj : Function.Injective pick := by
    intro e₁ e₂ heq
    have hv : (pick e₁).1 = (pick e₂).1 := congrArg Subtype.val heq
    have hm₁ : (pick e₁).1 ∈ e₁.1 := (Classical.choose_spec (hex e₁)).2
    have hm₂ : (pick e₂).1 ∈ e₂.1 := (Classical.choose_spec (hex e₂)).2
    have hm₂' : (pick e₁).1 ∈ e₂.1 := by rw [hv]; exact hm₂
    exact Subtype.ext (hM.eq_of_mem e₁.2 e₂.2 hm₁ hm₂')
  have hle := Fintype.card_le_of_injective pick hinj
  simpa using hle

/-- If every edge of $H$ has both endpoints in $S$, then $\nu(H) \le \lfloor |S|/2 \rfloor$. -/
theorem maxMatchingSize_le_half_of_adj_mem {V : Type*} [Fintype V]
    {H : SimpleGraph V} {S : Finset V} (hsub : ∀ ⦃u v : V⦄, H.Adj u v → u ∈ S ∧ v ∈ S) :
    H.maxMatchingSize ≤ S.card / 2 := by
  classical
  rw [maxMatchingSize_le_iff]
  intro M hM
  have hvsub : edgeMatchingVerts M ⊆ S := by
    intro w hw
    rcases mem_edgeMatchingVerts_iff.mp hw with ⟨e, heM, hwe⟩
    have heH : e ∈ H.edgeSet := hM.1 heM
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨haS, hbS⟩ := hsub heH
    rcases Sym2.mem_iff.mp hwe with rfl | rfl <;> assumption
  have h2 := hM.card_edgeMatchingVerts.symm.trans_le (Finset.card_le_card hvsub)
  omega

/-- Any finite set $S$ with $|S| \le \sum_{i=1}^q s_i$ can be covered by $q$ subsets
$P_i \subseteq S$ satisfying $|P_i| \le s_i$. -/
theorem exists_finset_cover_card_le {V : Type*} [DecidableEq V] {q : ℕ}
    (S : Finset V) (s : Fin q → ℕ) (hsum : S.card ≤ ∑ i : Fin q, s i) :
    ∃ P : Fin q → Finset V,
      (∀ i, P i ⊆ S) ∧ S ⊆ Finset.univ.biUnion P ∧ ∀ i, (P i).card ≤ s i := by
  induction q generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp (by simpa using hsum)
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp [hS], fun i ↦ Fin.elim0 i⟩
  | succ q ih =>
    obtain ⟨P₀, hP₀sub, hP₀card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left S.card (s 0))
    let S' := S \ P₀
    have hS'card : S'.card ≤ ∑ i : Fin q, s i.succ := by
      have h1 : S'.card + P₀.card = S.card := Finset.card_sdiff_add_card_eq_card hP₀sub
      rw [hP₀card] at h1
      rw [Fin.sum_univ_succ] at hsum
      have hm1 : min S.card (s 0) = S.card ∨ min S.card (s 0) = s 0 := min_choice S.card (s 0)
      rcases hm1 with hm | hm <;> omega
    obtain ⟨P', hP'sub, hS'cov, hP'card⟩ := ih S' (fun i ↦ s i.succ) hS'card
    let P : Fin (q + 1) → Finset V := Fin.cases P₀ P'
    refine ⟨P, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases hP₀sub (fun j ↦ (hP'sub j).trans Finset.sdiff_subset) i
    · intro x hx
      by_cases hx0 : x ∈ P₀
      · refine Finset.mem_biUnion.mpr ⟨(0 : Fin (q + 1)), Finset.mem_univ _, ?_⟩
        simpa [P] using hx0
      · obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (hS'cov (Finset.mem_sdiff.mpr ⟨hx, hx0⟩))
        refine Finset.mem_biUnion.mpr ⟨j.succ, Finset.mem_univ _, ?_⟩
        simpa [P] using hxj
    · intro i
      refine Fin.cases ?_ (fun j ↦ by simpa [P] using hP'card j) i
      simp [P, hP₀card]

/-- The empty graph on $n$ vertices never satisfies $\perp \to \mathbf{t} K_2$ when $q \ge 1$ and
$\mathbf{t} \in \mathbb{N}_+^q$. -/
theorem not_isEdgeRamsey_bot_matchingTargetFam {q n : ℕ} (hq : 1 ≤ q) {t : Fin q → ℕ}
    (ht : ∀ i, 1 ≤ t i) :
    ¬ (⊥ : SimpleGraph (Fin n)).IsEdgeRamsey (matchingTargetFam t) := by
  rw [not_isEdgeRamsey_matchingTargetFam_iff hq ht]
  refine ⟨fun _ ↦ ⊥, ?_, fun i ↦ ?_⟩
  · rw [isMultiColoring_iff]
    have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    simp
  · have h0 : (⊥ : SimpleGraph (Fin n)).maxMatchingSize ≤ 0 := by
      rw [maxMatchingSize_le_iff]
      intro M hM
      have hempty : M = ∅ := by
        ext e; simp only [Finset.notMem_empty, iff_false]
        intro he
        exact Set.notMem_empty e (by simpa using hM.1 he)
      simp [hempty]
    have hti := ht i
    dsimp only
    omega

end Papers.arxiv_2509_10679
