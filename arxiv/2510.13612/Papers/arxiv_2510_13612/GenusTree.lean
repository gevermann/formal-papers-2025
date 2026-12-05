module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. I. Farrán, J. C. Rosales, R.
   Tapia-Ramos, A. Vigneron-Tenorio, "On some affine semigroups characterized by a finite-state
   automata", arXiv:2510.13612 (v1), https://arxiv.org/abs/2510.13612. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.InTree
public import Papers.arxiv_2510_13612.MonomialInvariants

import Mathlib.Tactic.Linarith

/-!
# The Genus Tree of $\mathcal{C}$-Semigroups in $\mathcal{S}(P)$

This module formalizes Section 3 (`\label{Sec3}`, `Csemig_and_automata_arXiv.tex` lines 397–473)
of J. I. Farrán, J. C. Rosales, R. Tapia-Ramos, and A. Vigneron-Tenorio, *On some affine
semigroups characterized by a finite-state automata* (`arXiv:2510.13612v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2510_13612.infinite_cpSemigroup`, `Papers.arxiv_2510_13612.cpRoot`,
  `Papers.arxiv_2510_13612.isGreatest_cpSemigroup`,
  `Papers.arxiv_2510_13612.le_max_cpSemigroup`: standing facts that $\mathcal{S}(P)$ is
  infinite (under $(P \cap \mathcal{C}) \neq \emptyset$, $0 \notin P$, and finite initial
  segments) and has $\mathcal{C}$ as its greatest element.
- `Papers.arxiv_2510_13612.isCPSemigroup_insertFrobenius`,
  `Papers.arxiv_2510_13612.cpInsertFrobenius`: closure of $\mathcal{S}(P)$ under adjoining
  $\mathrm{Fb}(S)$ (Lemma 9).
- `Papers.arxiv_2510_13612.genusTreeDigraph`,
  `Papers.arxiv_2510_13612.genusTreeDigraph_isStrictRootedInTree`,
  `Papers.arxiv_2510_13612.genusTreeDigraph_reverse_isRootedTree`,
  `Papers.arxiv_2510_13612.genusTreeDigraph_isTree`,
  `Papers.arxiv_2510_13612.childrenSet_genusTreeDigraph`: the rooted tree
  $G(\mathcal{S}(P))$ with root $\mathcal{C}$ and its child characterization (Theorem 10).
- `Papers.arxiv_2510_13612.not_isCPSemigroup_eraseGenerator_iff`,
  `Papers.arxiv_2510_13612.not_isCPSemigroup_eraseGenerator_iff_exists`: characterization of
  minimal-generator removals that leave $\mathcal{S}(P)$ (Proposition 11).
- `Papers.arxiv_2510_13612.genusChildFilter`, `Papers.arxiv_2510_13612.genusStep`,
  `Papers.arxiv_2510_13612.computePSemigroupsByGenus`,
  `Papers.arxiv_2510_13612.mem_computePSemigroupsByGenus_iff`,
  `Papers.arxiv_2510_13612.literalAlg1Filter`,
  `Papers.arxiv_2510_13612.literalAlg1_drops_genus1_counterexample`: the repaired fixed-genus
  algorithm (Algorithm 1), its exactness proof, and a concrete
  2D cone witness showing that line 461's literal `a - p ∈ S` (without `\ {0}`) omits valid
  genus-1 $P$-semigroups.

## Source correspondence

- Section 3 (`\label{Sec3}`, `Csemig_and_automata_arXiv.tex` lines 399–404):
  `infinite_cpSemigroup`, `cpRoot`, `isGreatest_cpSemigroup`, `le_max_cpSemigroup`.
- Lemma 9 (`\label{lemma:SUfb}`, lines 406–412): `isCPSemigroup_insertFrobenius`,
  `cpInsertFrobenius`.
- Theorem 10 (`\label{thr:tree}`, lines 414–428): `genusTreeDigraph`,
  `genusTreeDigraph_isStrictRootedInTree`, `genusTreeDigraph_isRootedInTree`,
  `genusTreeDigraph_reverse_isRootedTree`, `genusTreeDigraph_isTree`,
  `mem_childrenSet_genusTreeDigraph_iff`, `childrenSet_genusTreeDigraph`.
- Proposition 11 (`\label{prop:caracREMOVEelement}`, lines 430–442):
  `not_isCPSemigroup_eraseGenerator_iff`, `not_isCPSemigroup_eraseGenerator_iff_exists`.
- Algorithm 1 (`\label{ComputeCaA(P)fixgenus}`, lines 446–472) & Example 12 (lines 475–504):
  `genusChildFilter`, `genusStep`, `computePSemigroupsByGenus`,
  `mem_computePSemigroupsByGenus_iff`, `literalAlg1Filter`,
  `literalAlg1_drops_genus1_counterexample`.

## Formalization Notes

- Algorithm 1 (`\label{ComputeCaA(P)fixgenus}`, line 461): the literal condition
  `a - p ∈ S ...` omits `\ {0}` (unlike Proposition 11, line 433) and refers to `S` instead of
  `T`. In Example 12 (`\label{example:treeGenus}`, line 476), `literalAlg1Filter` erroneously
  discards `a = (3, 1) ∈ P ∩ msg(C)` even though `C \ {(3, 1)}` is a genus-1 $P$-semigroup; see
  `literalAlg1_drops_genus1_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

section StandingAndInsertFrobenius

/-- Assuming `C` has finite initial segments for `m`, `(P ∩ C).Nonempty`, and `0 ∉ P`, the
collection `CPSemigroup C P` is infinite, witnessed by ordinary $\mathcal{C}$-semigroups
$\Delta((k + 1)p)$ for $p \in P \cap \mathcal{C}$ (`Csemig_and_automata_arXiv.tex`, Section 3). -/
theorem infinite_cpSemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    (hfis : HasFiniteInitialSegments C m)
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty)
    (h0 : (0 : Fin d →₀ ℕ) ∉ P) : Infinite (CPSemigroup C P) := by
  obtain ⟨p, hpP, hpC⟩ := hPC
  have hp0 : p ≠ 0 := fun hp ↦ h0 (hp ▸ hpP)
  have hdegp : 0 < totalDeg p := totalDeg_pos_of_ne_zero hp0
  let f : ℕ → CPSemigroup C P := fun k ↦
    ⟨ordinarySemigroup C m ((k + 1) • p),
      isCPSemigroup_ordinarySemigroup hfis ⟨p, hpP, hpC⟩ ((k + 1) • p)⟩
  have hne_zero : ∀ k : ℕ, (k + 1) • p ≠ 0 := by
    intro k hk
    have hdeg := congrArg totalDeg hk
    rw [totalDeg_nsmul, totalDeg_zero] at hdeg
    rcases mul_eq_zero.mp hdeg with h0' | h0'
    · omega
    · exact hp0 (totalDeg_eq_zero_iff.mp h0')
  refine Infinite.of_injective f fun k₁ k₂ hfk ↦ ?_
  have hsub : ordinarySemigroup C m ((k₁ + 1) • p) = ordinarySemigroup C m ((k₂ + 1) • p) :=
    congrArg Subtype.val hfk
  have hfb := congrArg (frobeniusElem C m) hsub
  rw [frobeniusElem_ordinarySemigroup hfis (nsmul_mem hpC _) (hne_zero k₁),
    frobeniusElem_ordinarySemigroup hfis (nsmul_mem hpC _) (hne_zero k₂)] at hfb
  have hdeg := congrArg totalDeg hfb
  rw [totalDeg_nsmul, totalDeg_nsmul] at hdeg
  have hsucc := Nat.eq_of_mul_eq_mul_right hdegp hdeg
  omega

/-- Unconditional infinitude of `CPSemigroup C P` under `(P ∩ C).Nonempty` and `0 ∉ P`, using
`MonomialOrder.degLex`. -/
theorem infinite_cpSemigroup_of_nonempty {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty)
    (h0 : (0 : Fin d →₀ ℕ) ∉ P) : Infinite (CPSemigroup C P) :=
  infinite_cpSemigroup (hasFiniteInitialSegments_degLex C) hPC h0

/-- The ambient cone `C` viewed as the canonical root vertex of `CPSemigroup C P` when
`(P ∩ C).Nonempty`. -/
def cpRoot {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) : CPSemigroup C P :=
  ⟨C, isCPSemigroup_self hPC⟩

lemma cpRoot_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) :
    cpRoot C P hPC = ⟨C, isCPSemigroup_self hPC⟩ := by
  rfl

@[simp]
theorem coe_cpRoot {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) :
    (cpRoot C P hPC : AddSubmonoid (Fin d →₀ ℕ)) = C := by
  rfl

/-- `C` is the greatest element of `{S | IsCPSemigroup C P S}` with respect to inclusion. -/
theorem isGreatest_cpSemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) :
    IsGreatest {S : AddSubmonoid (Fin d →₀ ℕ) | IsCPSemigroup C P S} C :=
  ⟨isCPSemigroup_self hPC, fun _ hS ↦ hS.isCSemigroup.le⟩

/-- Every `S : CPSemigroup C P` is bounded above by the root `cpRoot C P hPC`. -/
theorem le_max_cpSemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty)
    (S : CPSemigroup C P) : S ≤ cpRoot C P hPC := by
  rw [cpRoot_def]
  exact S.2.isCSemigroup.le

/-- `cpRoot C P hPC` is the greatest element of `CPSemigroup C P`. -/
theorem isGreatest_subtype_cpSemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) :
    IsGreatest (Set.univ : Set (CPSemigroup C P)) (cpRoot C P hPC) :=
  ⟨Set.mem_univ _, fun S _ ↦ le_max_cpSemigroup hPC S⟩

/-- Adjoining the Frobenius element $\mathrm{Fb}(S)$ to a proper $P$-semigroup $S \ne \mathcal{C}$
yields a $P$-semigroup (`Csemig_and_automata_arXiv.tex`). -/
theorem isCPSemigroup_insertFrobenius {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {S : AddSubmonoid (Fin d →₀ ℕ)}
    (hS : IsCPSemigroup C P S) (hne : S ≠ C)
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) :
    IsCPSemigroup C P (insertFrobenius C m S hS.isCSemigroup hne) := by
  rw [isCPSemigroup_iff]
  refine ⟨isCSemigroup_insertFrobenius hS.isCSemigroup hne, fun s hs hs0 ↦ ?_⟩
  rcases (mem_insertFrobenius_iff hS.isCSemigroup hne).mp hs with rfl | hsS
  · obtain ⟨p, hpP, hpC⟩ := hPC
    refine ⟨p, hpP, (mem_insertFrobenius_iff hS.isCSemigroup hne).mpr ?_⟩
    by_cases hp0 : p = 0
    · left; simp [hp0]
    · right
      have hfbC : frobeniusElem C m S ∈ C :=
        (mem_gaps_iff.mp (frobeniusElem_mem_gaps hS.isCSemigroup hne)).1
      have hlt : frobeniusElem C m S ≺[m] frobeniusElem C m S + p := by
        have hp_pos : (0 : m.syn) < m.toSyn p := by
          rw [m.toSyn_lt_iff_ne_zero]
          exact fun h ↦ hp0 ((m.toSyn_eq_zero_iff p).mp h)
        rw [map_add]
        exact lt_add_of_pos_right _ hp_pos
      exact mem_of_frobeniusElem_lt hS.isCSemigroup (add_mem hfbC hpC) hlt
  · obtain ⟨p, hpP, hspS⟩ := hS.exists_add_mem hsS hs0
    exact ⟨p, hpP, (mem_insertFrobenius_iff hS.isCSemigroup hne).mpr (.inr hspS)⟩

/-- Parent map on `CPSemigroup C P` sending `cpRoot` to itself and every proper `S ≠ C` to
`S ∪ {Fb(S)}`. -/
def cpInsertFrobenius {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty)
    (S : CPSemigroup C P) : CPSemigroup C P := by
  classical
  exact if h : S.1 = C then cpRoot C P hPC
  else ⟨insertFrobenius C m S.1 S.2.isCSemigroup h,
    isCPSemigroup_insertFrobenius S.2 h hPC⟩

lemma cpInsertFrobenius_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty)
    (S : CPSemigroup C P) :
    cpInsertFrobenius C P m hPC S =
      @dite (CPSemigroup C P) (S.1 = C) (Classical.dec _) (fun _ ↦ cpRoot C P hPC)
        (fun h ↦ ⟨insertFrobenius C m S.1 S.2.isCSemigroup h,
          isCPSemigroup_insertFrobenius S.2 h hPC⟩) := by
  classical
  dsimp only [cpInsertFrobenius]

@[simp]
theorem cpInsertFrobenius_root {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) :
    cpInsertFrobenius C P m hPC (cpRoot C P hPC) = cpRoot C P hPC := by
  classical
  dsimp only [cpInsertFrobenius]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

theorem cpInsertFrobenius_of_ne {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) {S : CPSemigroup C P} (hne : S.1 ≠ C) :
    (cpInsertFrobenius C P m hPC S).1 = insertFrobenius C m S.1 S.2.isCSemigroup hne := by
  classical
  dsimp only [cpInsertFrobenius]
  split_ifs with h
  · exact (hne h).elim
  · rfl

theorem genus_cpInsertFrobenius_of_ne {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) {S : CPSemigroup C P} (hne : S.1 ≠ C) :
    genus C (cpInsertFrobenius C P m hPC S).1 + 1 = genus C S.1 := by
  rw [cpInsertFrobenius_of_ne hPC hne]
  exact genus_insertFrobenius S.2.isCSemigroup hne

theorem genus_cpInsertFrobenius_lt {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) {S : CPSemigroup C P}
    (hne : S ≠ cpRoot C P hPC) :
    genus C (cpInsertFrobenius C P m hPC S).1 < genus C S.1 := by
  have hne1 : S.1 ≠ C := fun h ↦ hne (Subtype.ext (by rw [coe_cpRoot]; exact h))
  have hadd := genus_cpInsertFrobenius_of_ne (m := m) hPC hne1
  omega

end StandingAndInsertFrobenius

section GenusTree

/-- The directed genus tree $G(\mathcal{S}(P))$ on `CPSemigroup C P`, with a directed arc
`S → T` whenever $S \ne \mathcal{C}$ and $T = S \cup \{\mathrm{Fb}(S)\}$. -/
def genusTreeDigraph {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) : Digraph (CPSemigroup C P) where
  Adj S T :=
    S.1 ≠ C ∧
      (T.1 : Set (Fin d →₀ ℕ)) = insert (frobeniusElem C m S.1) (S.1 : Set (Fin d →₀ ℕ))

lemma genusTreeDigraph_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) :
    genusTreeDigraph C P m =
      ⟨fun S T ↦ S.1 ≠ C ∧
        (T.1 : Set (Fin d →₀ ℕ)) = insert (frobeniusElem C m S.1) (S.1 : Set (Fin d →₀ ℕ))⟩ := by
  rfl

@[simp, grind =]
theorem genusTreeDigraph_adj {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S T : CPSemigroup C P) :
    (genusTreeDigraph C P m).Adj S T ↔
      S.1 ≠ C ∧
        (T.1 : Set (Fin d →₀ ℕ)) = insert (frobeniusElem C m S.1) (S.1 : Set (Fin d →₀ ℕ)) := by
  rfl

theorem genusTreeDigraph_adj_iff_insertFrobenius {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {S T : CPSemigroup C P} :
    (genusTreeDigraph C P m).Adj S T ↔
      ∃ hne : S.1 ≠ C, T.1 = insertFrobenius C m S.1 S.2.isCSemigroup hne := by
  rw [genusTreeDigraph_adj]
  constructor
  · rintro ⟨hne, hset⟩
    refine ⟨hne, SetLike.coe_injective ?_⟩
    rw [coe_insertFrobenius]
    exact hset
  · rintro ⟨hne, hT⟩
    refine ⟨hne, ?_⟩
    rw [hT, coe_insertFrobenius]

theorem genusTreeDigraph_adj_iff_cpInsertFrobenius {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) {S T : CPSemigroup C P} :
    (genusTreeDigraph C P m).Adj S T ↔
      S ≠ cpRoot C P hPC ∧ T = cpInsertFrobenius C P m hPC S := by
  rw [genusTreeDigraph_adj_iff_insertFrobenius]
  constructor
  · rintro ⟨hne, hT⟩
    refine ⟨fun h ↦ hne ((congrArg Subtype.val h).trans (coe_cpRoot C P hPC)), Subtype.ext ?_⟩
    rw [cpInsertFrobenius_of_ne hPC hne]
    exact hT
  · rintro ⟨hne, rfl⟩
    have hne1 : S.1 ≠ C := fun h ↦ hne (Subtype.ext (by rw [coe_cpRoot]; exact h))
    exact ⟨hne1, cpInsertFrobenius_of_ne hPC hne1⟩

/-- The digraph `genusTreeDigraph C P m` is a strict rooted in-tree with root `cpRoot C P hPC`
(`Csemig_and_automata_arXiv.tex`). -/
theorem genusTreeDigraph_isStrictRootedInTree {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) :
    (genusTreeDigraph C P m).IsStrictRootedInTree (cpRoot C P hPC) := by
  refine Digraph.isStrictRootedInTree_of_parentMap (genusTreeDigraph C P m) (cpRoot C P hPC)
    (cpInsertFrobenius C P m hPC) (fun S ↦ genus C S.1) ?_ ?_
  · intro S T
    rw [genusTreeDigraph_adj_iff_cpInsertFrobenius hPC, eq_comm]
  · intro S hne
    exact genus_cpInsertFrobenius_lt hPC hne

/-- The digraph `genusTreeDigraph C P m` is a rooted in-tree at `cpRoot C P hPC`. -/
theorem genusTreeDigraph_isRootedInTree {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) :
    (genusTreeDigraph C P m).IsRootedInTree (cpRoot C P hPC) :=
  (genusTreeDigraph_isStrictRootedInTree C P m hPC).isRootedInTree

/-- Reversing all arcs of `genusTreeDigraph C P m` yields a rooted tree (arborescence)
(`Digraph.IsRootedTree`). -/
theorem genusTreeDigraph_reverse_isRootedTree {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) :
    (genusTreeDigraph C P m).reverse.IsRootedTree :=
  (genusTreeDigraph_isStrictRootedInTree C P m hPC).isRootedTree_reverse

/-- The underlying undirected simple graph of `genusTreeDigraph C P m` is a tree
(`SimpleGraph.IsTree`). -/
theorem genusTreeDigraph_isTree {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) :
    (genusTreeDigraph C P m).toSimpleGraphInclusive.IsTree :=
  (genusTreeDigraph_isStrictRootedInTree C P m hPC).isTree_toSimpleGraphInclusive

/-- Iterating `cpInsertFrobenius` exactly `genus C S.1` times reaches the root `C`. -/
theorem iterate_cpInsertFrobenius_genus {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) (S : CPSemigroup C P) :
    (cpInsertFrobenius C P m hPC)^[genus C S.1] S = cpRoot C P hPC := by
  have hgen : ∀ g : ℕ, ∀ T : CPSemigroup C P, genus C T.1 = g →
      (cpInsertFrobenius C P m hPC)^[g] T = cpRoot C P hPC := by
    intro g
    induction g with
    | zero =>
      intro T hT
      exact Subtype.ext (by rw [coe_cpRoot]; exact T.2.isCSemigroup.genus_eq_zero_iff.mp hT)
    | succ g ih =>
      intro T hT
      have hne1 : T.1 ≠ C := fun hC ↦ by
        rw [hC, genus_self] at hT
        omega
      have hparent : genus C (cpInsertFrobenius C P m hPC T).1 = g := by
        have hadd := genus_cpInsertFrobenius_of_ne (m := m) hPC hne1
        omega
      rw [Function.iterate_succ_apply]
      exact ih (cpInsertFrobenius C P m hPC T) hparent
  exact hgen (genus C S.1) S rfl

/-- Stabilization, unique sink, unique hitting time, and directed reachability to `C` in
`genusTreeDigraph C P m`. -/
theorem genusTreeDigraph_tree_properties {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) :
    (∀ S : CPSemigroup C P, (genusTreeDigraph C P m).IsSink S ↔ S = cpRoot C P hPC) ∧
      (∀ S : CPSemigroup C P,
        ∃! n : ℕ, (cpInsertFrobenius C P m hPC)^[n] S = cpRoot C P hPC ∧
          ∀ k < n, (cpInsertFrobenius C P m hPC)^[k] S ≠ cpRoot C P hPC) ∧
      ∀ S : CPSemigroup C P, Relation.ReflTransGen (genusTreeDigraph C P m).Adj S
        (cpRoot C P hPC) := by
  have hmain := isRootedTree_reverse_of_parent_rank (genusTreeDigraph C P m) (cpRoot C P hPC)
    (cpInsertFrobenius C P m hPC) (fun S ↦ genus C S.1)
    (fun S T ↦ genusTreeDigraph_adj_iff_cpInsertFrobenius hPC)
    (fun S hne ↦ genus_cpInsertFrobenius_lt hPC hne)
  exact ⟨hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

/-- The in-tree depth of `S` in `genusTreeDigraph C P m` relative to root `C` equals
`genus C S.1`. -/
theorem inTreeDepth_genusTreeDigraph {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) (S : CPSemigroup C P) :
    (genusTreeDigraph C P m).inTreeDepth (cpRoot C P hPC) S = genus C S.1 := by
  have hgen : ∀ g : ℕ, ∀ T : CPSemigroup C P, genus C T.1 = g →
      (genusTreeDigraph C P m).inTreeDepth (cpRoot C P hPC) T = g := by
    intro g
    induction g with
    | zero =>
      intro T hT
      have hroot : T = cpRoot C P hPC :=
        Subtype.ext (by rw [coe_cpRoot]; exact T.2.isCSemigroup.genus_eq_zero_iff.mp hT)
      rw [hroot]
      exact Digraph.inTreeDepth_root (genusTreeDigraph C P m) (cpRoot C P hPC)
    | succ g ih =>
      intro T hT
      have hne : T ≠ cpRoot C P hPC := fun hroot ↦ by
        rw [hroot, coe_cpRoot, genus_self] at hT
        omega
      have hne1 : T.1 ≠ C := fun hC ↦ hne (Subtype.ext (by rw [coe_cpRoot]; exact hC))
      have hparent : genus C (cpInsertFrobenius C P m hPC T).1 = g := by
        have hadd := genus_cpInsertFrobenius_of_ne (m := m) hPC hne1
        omega
      have hdepth := Digraph.inTreeDepth_of_parentMap_ne (genusTreeDigraph C P m) (cpRoot C P hPC)
        (cpInsertFrobenius C P m hPC) (fun X ↦ genus C X.1)
        (fun X Y ↦ (genusTreeDigraph_adj_iff_cpInsertFrobenius hPC).trans
          (and_congr_right fun _ ↦ eq_comm))
        (fun X hX ↦ genus_cpInsertFrobenius_lt hPC hX) T hne
      rw [hdepth, ih _ hparent]
  exact hgen (genus C S.1) S rfl

/-- The `g`-th depth level of `genusTreeDigraph C P m` consists of the $P$-semigroups of genus
`g`. -/
theorem inTreeLevel_genusTreeDigraph {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) (g : ℕ) :
    (genusTreeDigraph C P m).inTreeLevel (cpRoot C P hPC) g =
      {S : CPSemigroup C P | genus C S.1 = g} := by
  ext S
  simp [inTreeDepth_genusTreeDigraph C P m hPC S]

/-- Membership characterization for children of `T` in `genusTreeDigraph C P m`
(`Csemig_and_automata_arXiv.tex`). -/
theorem mem_childrenSet_genusTreeDigraph_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {S T : CPSemigroup C P} :
    S ∈ (genusTreeDigraph C P m).childrenSet T ↔
      ∃ (a : Fin d →₀ ℕ) (ha : a ∈ msg T.1),
        m.toWithBotSyn (frobeniusWithBot C m T.1) < (m.toSyn a : WithBot m.syn) ∧
          S.1 = eraseGenerator T.1 a ha := by
  rw [Digraph.mem_childrenSet_iff, genusTreeDigraph_adj_iff_insertFrobenius]
  constructor
  · rintro ⟨hne, hT⟩
    let a : Fin d →₀ ℕ := frobeniusElem C m S.1
    have ha : a ∈ msg T.1 := by
      rw [hT]
      exact frobeniusElem_mem_msg_insertFrobenius S.2.isCSemigroup hne
    have hgt : m.toWithBotSyn (frobeniusWithBot C m T.1) < (m.toSyn a : WithBot m.syn) := by
      have hlt := frobeniusWithBot_insertFrobenius_lt (m := m) S.2.isCSemigroup hne
      rw [← hT, frobeniusWithBot_eq_coe (m := m) S.2.isCSemigroup hne,
        MonomialOrder.toWithBotSyn_apply_coe] at hlt
      exact hlt
    refine ⟨a, ha, hgt, SetLike.coe_injective ?_⟩
    have ha_not : a ∉ (S.1 : Set (Fin d →₀ ℕ)) :=
      (mem_gaps_iff.mp (frobeniusElem_mem_gaps (m := m) S.2.isCSemigroup hne)).2
    rw [coe_eraseGenerator, hT, coe_insertFrobenius]
    exact (Set.insert_sdiff_self_of_notMem ha_not).symm
  · rintro ⟨a, ha, hgt, hS⟩
    have haT : a ∈ T.1 := (mem_msg_iff.mp ha).1
    have haC : a ∈ C := T.2.isCSemigroup.le haT
    have ha_notS : a ∉ S.1 := by
      rw [hS, mem_eraseGenerator_iff]
      exact fun h ↦ h.2 rfl
    have hne : S.1 ≠ C := fun hC ↦ ha_notS (by rw [hC]; exact haC)
    have hfb : frobeniusElem C m S.1 = a := by
      rw [hS]
      exact frobeniusElem_eraseGenerator_of_gt T.2.isCSemigroup ha hgt
    refine ⟨hne, SetLike.coe_injective ?_⟩
    rw [coe_insertFrobenius, hfb, hS, coe_eraseGenerator]
    exact (Set.insert_sdiff_self_of_mem haT).symm

/-- Exact set of children of `T` in `genusTreeDigraph C P m` coerced to `AddSubmonoid`
(`Csemig_and_automata_arXiv.tex`). -/
theorem childrenSet_genusTreeDigraph {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (T : CPSemigroup C P) :
    Subtype.val '' (genusTreeDigraph C P m).childrenSet T =
      {S : AddSubmonoid (Fin d →₀ ℕ) | IsCPSemigroup C P S ∧
        ∃ (a : Fin d →₀ ℕ) (ha : a ∈ msg T.1),
          m.toWithBotSyn (frobeniusWithBot C m T.1) < (m.toSyn a : WithBot m.syn) ∧
            S = eraseGenerator T.1 a ha} := by
  ext S
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
  constructor
  · rintro ⟨S', hS', hchild, rfl⟩
    exact ⟨hS', (mem_childrenSet_genusTreeDigraph_iff (S := ⟨S', hS'⟩)).mp hchild⟩
  · rintro ⟨hS, a, ha, hgt, hEq⟩
    exact ⟨_, hEq ▸ hS, (mem_childrenSet_genusTreeDigraph_iff
      (S := ⟨eraseGenerator T.1 a ha, hEq ▸ hS⟩)).mpr ⟨a, ha, hgt, rfl⟩, hEq.symm⟩

/-- When `C` is finitely generated, every node of `genusTreeDigraph C P m` has finitely many
children. -/
theorem finite_childrenSet_genusTreeDigraph {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    (hC : C.FG) (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (T : CPSemigroup C P) :
    ((genusTreeDigraph C P m).childrenSet T).Finite := by
  have hmsg_fin : (msg T.1).Finite := finite_msg (T.2.isCSemigroup.fg hC)
  have : Finite (msg T.1) := Set.finite_coe_iff.mpr hmsg_fin
  have himg : (Subtype.val '' (genusTreeDigraph C P m).childrenSet T).Finite := by
    refine (Set.finite_range fun a : msg T.1 ↦ eraseGenerator T.1 a.1 a.2).subset ?_
    intro S hS
    rw [childrenSet_genusTreeDigraph] at hS
    obtain ⟨_, a, ha, _, rfl⟩ := hS
    exact ⟨⟨a, ha⟩, rfl⟩
  exact (Set.finite_image_iff Subtype.val_injective.injOn).mp himg

end GenusTree

section RemoveGeneratorCharacterization

/-- Characterization of minimal-generator deletions $S \setminus \{a\}$ that leave
$\mathcal{S}(P)$, in additive $\mathbb{N}^d$ form (`Csemig_and_automata_arXiv.tex`). -/
theorem not_isCPSemigroup_eraseGenerator_iff_exists {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {S : AddSubmonoid (Fin d →₀ ℕ)}
    (hS : IsCPSemigroup C P S) (h0 : (0 : Fin d →₀ ℕ) ∉ P) {a : Fin d →₀ ℕ}
    (ha : a ∈ msg S) :
    ¬ IsCPSemigroup C P (eraseGenerator S a ha) ↔
      ∃ p ∈ P, ∃ t ∈ S, t ≠ 0 ∧ t + p = a ∧ ∀ p' ∈ P, p' ≠ p → t + p' ∉ S := by
  rw [isCPSemigroup_iff]
  have hCS' : IsCSemigroup C (eraseGenerator S a ha) :=
    isCSemigroup_eraseGenerator hS.isCSemigroup ha
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨t, ht_erase, ht0, ht_miss⟩ := hnot hCS'
    obtain ⟨htS, hta⟩ := (mem_eraseGenerator_iff ha).mp ht_erase
    obtain ⟨p, hpP, htpS⟩ := hS.exists_add_mem htS ht0
    have htp_eq : t + p = a := by
      by_contra hne
      exact ht_miss p hpP ((mem_eraseGenerator_iff ha).mpr ⟨htpS, hne⟩)
    refine ⟨p, hpP, t, htS, ht0, htp_eq, fun p' hp'P hne hp'S ↦ ?_⟩
    have htp'_eq : t + p' = a := by
      by_contra hne_a
      exact ht_miss p' hp'P ((mem_eraseGenerator_iff ha).mpr ⟨hp'S, hne_a⟩)
    exact hne (add_left_cancel (htp'_eq.trans htp_eq.symm))
  · rintro ⟨p, hpP, t, htS, ht0, htp_eq, hmiss⟩ ⟨_, hP'⟩
    have hp0 : p ≠ 0 := fun hp ↦ h0 (hp ▸ hpP)
    have hta : t ≠ a := fun hta ↦ by
      have : t + p = t := htp_eq.trans hta.symm
      exact hp0 (add_left_cancel (this.trans (add_zero t).symm))
    obtain ⟨p', hp'P, hp'erase⟩ := hP' t ((mem_eraseGenerator_iff ha).mpr ⟨htS, hta⟩) ht0
    obtain ⟨hp'S, hp'ne⟩ := (mem_eraseGenerator_iff ha).mp hp'erase
    by_cases heq : p' = p
    · subst heq; exact hp'ne htp_eq
    · exact hmiss p' hp'P heq hp'S

private lemma exists_add_diff_eq_iff_natToIntFinsupp {d : ℕ}
    {P : Set (Fin d →₀ ℕ)} (S T : Set (Fin d →₀ ℕ)) (a : Fin d →₀ ℕ) :
    (∃ p ∈ P, ∃ t ∈ S, t + p = a ∧ ∀ p' ∈ P, p' ≠ p → t + p' ∉ T) ↔
      ∃ p ∈ P,
        (natToIntFinsupp d a - natToIntFinsupp d p ∈ natToIntFinsupp d '' S) ∧
        ∀ p' ∈ P, p' ≠ p →
          natToIntFinsupp d a - natToIntFinsupp d p + natToIntFinsupp d p' ∉
            natToIntFinsupp d '' T := by
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
  rw [sub_mem_range_natToIntFinsupp_iff S a p]
  constructor
  · rintro ⟨t, htS, htp, hmiss⟩
    refine ⟨⟨t, htS, htp⟩, fun p' hp'P hne ⟨u, huT, hu_eq⟩ ↦ ?_⟩
    have hsub : natToIntFinsupp d a - natToIntFinsupp d p = natToIntFinsupp d t := by
      rw [← htp, map_add, add_sub_cancel_right]
    rw [hsub, ← map_add] at hu_eq
    exact hmiss p' hp'P hne ((natToIntFinsupp_injective d hu_eq).symm ▸ huT)
  · rintro ⟨⟨t, htS, htp⟩, hmiss⟩
    refine ⟨t, htS, htp, fun p' hp'P hne hp'T ↦ ?_⟩
    have hsub : natToIntFinsupp d a - natToIntFinsupp d p = natToIntFinsupp d t := by
      rw [← htp, map_add, add_sub_cancel_right]
    exact hmiss p' hp'P hne ⟨t + p', hp'T, by rw [hsub, map_add]⟩

/-- Characterization of minimal-generator deletions $S \setminus \{a\}$ that leave
$\mathcal{S}(P)$, in exact $\mathbb{Z}^d$-difference form (`Csemig_and_automata_arXiv.tex`). -/
theorem not_isCPSemigroup_eraseGenerator_iff {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {S : AddSubmonoid (Fin d →₀ ℕ)}
    (hS : IsCPSemigroup C P S) (h0 : (0 : Fin d →₀ ℕ) ∉ P) {a : Fin d →₀ ℕ}
    (ha : a ∈ msg S) :
    ¬ IsCPSemigroup C P (eraseGenerator S a ha) ↔
      ∃ p ∈ P,
        (natToIntFinsupp d a - natToIntFinsupp d p ∈
          natToIntFinsupp d '' ((S : Set (Fin d →₀ ℕ)) \ {0})) ∧
        ∀ p' ∈ P, p' ≠ p →
          natToIntFinsupp d a - natToIntFinsupp d p + natToIntFinsupp d p' ∉
            natToIntFinsupp d '' (S : Set (Fin d →₀ ℕ)) := by
  rw [not_isCPSemigroup_eraseGenerator_iff_exists hS h0 ha]
  simpa [and_assoc] using exists_add_diff_eq_iff_natToIntFinsupp (P := P)
    ((S : Set (Fin d →₀ ℕ)) \ {0}) (S : Set (Fin d →₀ ℕ)) a

/-- Positive characterization of minimal-generator deletions $S \setminus \{a\}$ remaining in
$\mathcal{S}(P)$. -/
theorem isCPSemigroup_eraseGenerator_iff {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {S : AddSubmonoid (Fin d →₀ ℕ)}
    (hS : IsCPSemigroup C P S) (h0 : (0 : Fin d →₀ ℕ) ∉ P) {a : Fin d →₀ ℕ}
    (ha : a ∈ msg S) :
    IsCPSemigroup C P (eraseGenerator S a ha) ↔
      ¬ ∃ p ∈ P, ∃ t ∈ S, t ≠ 0 ∧ t + p = a ∧ ∀ p' ∈ P, p' ≠ p → t + p' ∉ S := by
  rw [← not_not (a := IsCPSemigroup C P (eraseGenerator S a ha)),
    not_isCPSemigroup_eraseGenerator_iff_exists hS h0 ha]

end RemoveGeneratorCharacterization

section AlgorithmAndErratum

/-- Repaired child-acceptance filter for the fixed-genus algorithm: a minimal generator `a` of
`T` is kept iff no `p ∈ P` yields
`t = a - p ∈ T \ {0}` with `t + p' ∉ T` for all `p' ∈ P \ {p}`. -/
def genusChildFilter {d : ℕ} (P : Set (Fin d →₀ ℕ)) (T : AddSubmonoid (Fin d →₀ ℕ))
    (a : Fin d →₀ ℕ) : Prop :=
  ¬ ∃ p ∈ P, ∃ t ∈ T, t ≠ 0 ∧ t + p = a ∧ ∀ p' ∈ P, p' ≠ p → t + p' ∉ T

lemma genusChildFilter_def {d : ℕ} (P : Set (Fin d →₀ ℕ)) (T : AddSubmonoid (Fin d →₀ ℕ))
    (a : Fin d →₀ ℕ) :
    genusChildFilter P T a =
      (¬ ∃ p ∈ P, ∃ t ∈ T, t ≠ 0 ∧ t + p = a ∧ ∀ p' ∈ P, p' ≠ p → t + p' ∉ T) := by
  rfl

@[simp, grind =]
theorem genusChildFilter_iff {d : ℕ} {P : Set (Fin d →₀ ℕ)} {T : AddSubmonoid (Fin d →₀ ℕ)}
    {a : Fin d →₀ ℕ} :
    genusChildFilter P T a ↔
      ¬ ∃ p ∈ P, ∃ t ∈ T, t ≠ 0 ∧ t + p = a ∧ ∀ p' ∈ P, p' ≠ p → t + p' ∉ T := by
  rfl

theorem genusChildFilter_iff_isCPSemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {T : AddSubmonoid (Fin d →₀ ℕ)} (hT : IsCPSemigroup C P T)
    (h0 : (0 : Fin d →₀ ℕ) ∉ P) {a : Fin d →₀ ℕ} (ha : a ∈ msg T) :
    genusChildFilter P T a ↔ IsCPSemigroup C P (eraseGenerator T a ha) := by
  rw [genusChildFilter_iff, isCPSemigroup_eraseGenerator_iff hT h0 ha]

/-- One genus-increment step of the fixed-genus procedure:
expand every `T ∈ X` by all `T \ {a}` where `a ∈ msg T`, `Fb(T) < a`, and
`genusChildFilter P T a`. -/
def genusStep {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (X : Set (AddSubmonoid (Fin d →₀ ℕ))) :
    Set (AddSubmonoid (Fin d →₀ ℕ)) :=
  {S : AddSubmonoid (Fin d →₀ ℕ) | ∃ T ∈ X, ∃ (a : Fin d →₀ ℕ) (ha : a ∈ msg T),
    m.toWithBotSyn (frobeniusWithBot C m T) < (m.toSyn a : WithBot m.syn) ∧
      genusChildFilter P T a ∧ S = eraseGenerator T a ha}

lemma genusStep_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (X : Set (AddSubmonoid (Fin d →₀ ℕ))) :
    genusStep C P m X =
      {S : AddSubmonoid (Fin d →₀ ℕ) | ∃ T ∈ X, ∃ (a : Fin d →₀ ℕ) (ha : a ∈ msg T),
        m.toWithBotSyn (frobeniusWithBot C m T) < (m.toSyn a : WithBot m.syn) ∧
          genusChildFilter P T a ∧ S = eraseGenerator T a ha} := by
  rfl

@[simp, grind =]
theorem mem_genusStep_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {X : Set (AddSubmonoid (Fin d →₀ ℕ))}
    {S : AddSubmonoid (Fin d →₀ ℕ)} :
    S ∈ genusStep C P m X ↔
      ∃ T ∈ X, ∃ (a : Fin d →₀ ℕ) (ha : a ∈ msg T),
        m.toWithBotSyn (frobeniusWithBot C m T) < (m.toSyn a : WithBot m.syn) ∧
          genusChildFilter P T a ∧ S = eraseGenerator T a ha := by
  rfl

/-- Repaired fixed-genus enumeration algorithm, starting from
`{C}` at genus `0` and iterating `genusStep` `g` times. -/
def computePSemigroupsByGenus {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) : ℕ → Set (AddSubmonoid (Fin d →₀ ℕ))
  | 0 => {C}
  | g + 1 => genusStep C P m (computePSemigroupsByGenus C P m g)

@[simp]
theorem computePSemigroupsByGenus_zero {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) :
    computePSemigroupsByGenus C P m 0 = {C} := by
  rfl

theorem computePSemigroupsByGenus_succ {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (g : ℕ) :
    computePSemigroupsByGenus C P m (g + 1) =
      genusStep C P m (computePSemigroupsByGenus C P m g) := by
  rfl

/-- Exactness of the repaired fixed-genus algorithm:
`computePSemigroupsByGenus C P m g` computes `{S ∈ S(P) | g(S) = g}` for all `g : ℕ`. -/
theorem mem_computePSemigroupsByGenus_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    (h0 : (0 : Fin d →₀ ℕ) ∉ P) (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty)
    {g : ℕ} {S : AddSubmonoid (Fin d →₀ ℕ)} :
    S ∈ computePSemigroupsByGenus C P m g ↔ IsCPSemigroup C P S ∧ genus C S = g := by
  induction g generalizing S with
  | zero =>
    rw [computePSemigroupsByGenus_zero, Set.mem_singleton_iff]
    constructor
    · intro hSC
      subst hSC
      exact ⟨isCPSemigroup_self hPC, genus_self S⟩
    · rintro ⟨hS, hg⟩
      exact hS.isCSemigroup.genus_eq_zero_iff.mp hg
  | succ g ih =>
    rw [computePSemigroupsByGenus_succ, mem_genusStep_iff]
    constructor
    · rintro ⟨T, hT_mem, a, ha, _, hflt, rfl⟩
      obtain ⟨hT, hTg⟩ := ih.mp hT_mem
      refine ⟨(genusChildFilter_iff_isCPSemigroup hT h0 ha).mp hflt, ?_⟩
      rw [genus_eraseGenerator hT.isCSemigroup ha, hTg]
    · rintro ⟨hS, hg⟩
      have hne : S ≠ C := fun hC ↦ by rw [hC, genus_self] at hg; omega
      let T : AddSubmonoid (Fin d →₀ ℕ) := insertFrobenius C m S hS.isCSemigroup hne
      have hT : IsCPSemigroup C P T := isCPSemigroup_insertFrobenius hS hne hPC
      have hTg : genus C T = g := by
        have hadd := genus_insertFrobenius (m := m) hS.isCSemigroup hne
        change genus C T + 1 = genus C S at hadd
        omega
      have hT_mem : T ∈ computePSemigroupsByGenus C P m g := ih.mpr ⟨hT, hTg⟩
      let a : Fin d →₀ ℕ := frobeniusElem C m S
      have ha : a ∈ msg T := frobeniusElem_mem_msg_insertFrobenius hS.isCSemigroup hne
      have hgt : m.toWithBotSyn (frobeniusWithBot C m T) < (m.toSyn a : WithBot m.syn) := by
        have hlt := frobeniusWithBot_insertFrobenius_lt (m := m) hS.isCSemigroup hne
        rw [frobeniusWithBot_eq_coe (m := m) hS.isCSemigroup hne,
          MonomialOrder.toWithBotSyn_apply_coe] at hlt
        exact hlt
      have hS_eq : S = eraseGenerator T a ha := by
        apply SetLike.coe_injective
        have ha_not : a ∉ (S : Set (Fin d →₀ ℕ)) :=
          (mem_gaps_iff.mp (frobeniusElem_mem_gaps (m := m) hS.isCSemigroup hne)).2
        rw [coe_eraseGenerator, coe_insertFrobenius]
        exact (Set.insert_sdiff_self_of_notMem ha_not).symm
      have hS_cp : IsCPSemigroup C P (eraseGenerator T a ha) := hS_eq ▸ hS
      have hflt : genusChildFilter P T a :=
        (genusChildFilter_iff_isCPSemigroup hT h0 ha).mpr hS_cp
      exact ⟨T, hT_mem, a, ha, hgt, hflt, hS_eq⟩

/-- Equivalence between `computePSemigroupsByGenus C P m g` and the `g`-th depth level of
`genusTreeDigraph C P m`. -/
theorem computePSemigroupsByGenus_eq_image_inTreeLevel {d : ℕ}
    (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (h0 : (0 : Fin d →₀ ℕ) ∉ P) (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) (g : ℕ) :
    computePSemigroupsByGenus C P m g =
      Subtype.val '' (genusTreeDigraph C P m).inTreeLevel (cpRoot C P hPC) g := by
  ext S
  rw [mem_computePSemigroupsByGenus_iff h0 hPC, inTreeLevel_genusTreeDigraph C P m hPC g]
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
  exact ⟨fun ⟨hS, hg⟩ ↦ ⟨S, hS, hg, rfl⟩, fun ⟨_, hS, hg, rfl⟩ ↦ ⟨hS, hg⟩⟩

/-- When `C` is finitely generated, `computePSemigroupsByGenus C P m g` is finite for every
`g`. -/
theorem finite_computePSemigroupsByGenus {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    (hC : C.FG) (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (h0 : (0 : Fin d →₀ ℕ) ∉ P) (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) (g : ℕ) :
    (computePSemigroupsByGenus C P m g).Finite := by
  induction g with
  | zero =>
    rw [computePSemigroupsByGenus_zero]
    exact Set.finite_singleton C
  | succ g ih =>
    rw [computePSemigroupsByGenus_succ]
    have hstep_sub : genusStep C P m (computePSemigroupsByGenus C P m g) ⊆
        ⋃ T ∈ computePSemigroupsByGenus C P m g,
          Set.range (fun a : msg T ↦ eraseGenerator T a.1 a.2) := by
      intro S hS
      rw [mem_genusStep_iff] at hS
      obtain ⟨T, hT, a, ha, _, _, rfl⟩ := hS
      exact Set.mem_iUnion₂.mpr ⟨T, hT, ⟨a, ha⟩, rfl⟩
    refine (ih.biUnion fun T hT ↦ ?_).subset hstep_sub
    have hT_cp := ((mem_computePSemigroupsByGenus_iff h0 hPC).mp hT).1
    have hmsg_fin : (msg T).Finite := finite_msg (hT_cp.isCSemigroup.fg hC)
    have : Finite (msg T) := Set.finite_coe_iff.mpr hmsg_fin
    exact Set.finite_range _

/-- Literal child-acceptance predicate from the fixed-genus pseudocode, which tests `a - p ∈ T`
(omitting `\ {0}`). -/
def literalAlg1Filter {d : ℕ} (P : Set (Fin d →₀ ℕ)) (T : AddSubmonoid (Fin d →₀ ℕ))
    (a : Fin d →₀ ℕ) : Prop :=
  ¬ ∃ p ∈ P,
    (natToIntFinsupp d a - natToIntFinsupp d p ∈ natToIntFinsupp d '' (T : Set (Fin d →₀ ℕ))) ∧
    ∀ p' ∈ P, p' ≠ p →
      natToIntFinsupp d a - natToIntFinsupp d p + natToIntFinsupp d p' ∉
        natToIntFinsupp d '' (T : Set (Fin d →₀ ℕ))

lemma literalAlg1Filter_def {d : ℕ} (P : Set (Fin d →₀ ℕ)) (T : AddSubmonoid (Fin d →₀ ℕ))
    (a : Fin d →₀ ℕ) :
    literalAlg1Filter P T a =
      (¬ ∃ p ∈ P,
        (natToIntFinsupp d a - natToIntFinsupp d p ∈
          natToIntFinsupp d '' (T : Set (Fin d →₀ ℕ))) ∧
        ∀ p' ∈ P, p' ≠ p →
          natToIntFinsupp d a - natToIntFinsupp d p + natToIntFinsupp d p' ∉
            natToIntFinsupp d '' (T : Set (Fin d →₀ ℕ))) := by
  rfl

@[simp, grind =]
theorem literalAlg1Filter_iff {d : ℕ} {P : Set (Fin d →₀ ℕ)} {T : AddSubmonoid (Fin d →₀ ℕ)}
    {a : Fin d →₀ ℕ} :
    literalAlg1Filter P T a ↔
      ¬ ∃ p ∈ P, ∃ t ∈ T, t + p = a ∧ ∀ p' ∈ P, p' ≠ p → t + p' ∉ T := by
  rw [literalAlg1Filter_def]
  exact not_congr (exists_add_diff_eq_iff_natToIntFinsupp
    (T : Set (Fin d →₀ ℕ)) (T : Set (Fin d →₀ ℕ)) a).symm

/-- Concrete 2D cone counterexample showing that the literal
pseudocode test `literalAlg1Filter` omits valid genus-1 $P$-semigroups: for
`C = integerCone {(5,1), (3,1)}`, `P = {(1,4), (3,1)}`, and `a = (3,1) ∈ msg(C)`, `C \ {(3,1)}`
is a genus-1 $P$-semigroup accepted by `genusChildFilter`, yet `literalAlg1Filter` rejects `a`. -/
theorem literalAlg1_drops_genus1_counterexample :
    let C := integerCone ({![(5 : ℚ), 1], ![(3 : ℚ), 1]} : Finset (Fin 2 → ℚ))
    let p₁ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 4]
    let a : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![3, 1]
    let P : Set (Fin 2 →₀ ℕ) := {p₁, a}
    ∃ ha : a ∈ msg C,
      (0 : Fin 2 →₀ ℕ) ∉ P ∧
      (P ∩ (C : Set (Fin 2 →₀ ℕ))).Nonempty ∧
      IsCPSemigroup C P (eraseGenerator C a ha) ∧
      genus C (eraseGenerator C a ha) = 1 ∧
      eraseGenerator C a ha ∈ computePSemigroupsByGenus C P MonomialOrder.degLex 1 ∧
      genusChildFilter P C a ∧
      ¬ literalAlg1Filter P C a := by
  intro C p₁ a P
  let K : PointedCone ℚ (Fin 2 → ℚ) := PointedCone.ofConeComb
    {v : Fin 2 → ℚ | 3 * v 1 ≤ v 0 ∧ v 0 ≤ 5 * v 1}
    ⟨0, by simp⟩
    (fun x hx y hy c hc d hd ↦ by
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      exact ⟨by nlinarith, by nlinarith⟩)
  have hC_bounds : ∀ x ∈ C, 3 * x 1 ≤ x 0 ∧ x 0 ≤ 5 * x 1 := by
    intro x hx
    have hx_hull : natConeCast 2 x ∈
        PointedCone.hull ℚ ({![(5 : ℚ), 1], ![(3 : ℚ), 1]} : Set (Fin 2 → ℚ)) := by
      simpa [C] using mem_integerCone_iff.mp hx
    have hsub : PointedCone.hull ℚ ({![(5 : ℚ), 1], ![(3 : ℚ), 1]} : Set (Fin 2 → ℚ)) ≤ K := by
      rw [PointedCone.hull, Submodule.span_le]
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv'
      · exact ⟨by norm_num, by norm_num⟩
      · rw [Set.mem_singleton_iff.mp hv']
        exact ⟨by norm_num, by norm_num⟩
    have hxK := hsub hx_hull
    change 3 * natConeCast 2 x 1 ≤ natConeCast 2 x 0 ∧
      natConeCast 2 x 0 ≤ 5 * natConeCast 2 x 1 at hxK
    rw [natConeCast_apply, natConeCast_apply] at hxK
    exact ⟨by exact_mod_cast hxK.1, by exact_mod_cast hxK.2⟩
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by
    intro i
    rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with h0 | h1
    · left; exact Fin.ext (Nat.lt_one_iff.mp h0)
    · right; exact Fin.ext h1
  have ha0_val : a 0 = 3 := by simp [a]
  have ha1_val : a 1 = 1 := by simp [a]
  have hp1_0_val : p₁ 0 = 1 := by simp [p₁]
  have hp1_1_val : p₁ 1 = 4 := by simp [p₁]
  have haC : a ∈ C := by
    rw [show C = integerCone ({![(5 : ℚ), 1], ![(3 : ℚ), 1]} : Finset (Fin 2 → ℚ)) from rfl,
      mem_integerCone_iff]
    have hcast : natConeCast 2 a = ![(3 : ℚ), 1] := by
      ext i
      rcases hfin2 i with rfl | rfl <;> simp [ha0_val, ha1_val]
    rw [hcast]
    exact PointedCone.subset_hull
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 1
    simp [ha1_val] at h1
  have ha_msg : a ∈ msg C := by
    rw [mem_msg_iff]
    refine ⟨haC, ha0, fun u hu v hv hu0 hv0 huv ↦ ?_⟩
    have hu_b := hC_bounds u hu
    have hv_b := hC_bounds v hv
    have hu1 : u 1 ≠ 0 := by
      intro hu1
      apply hu0
      ext i
      rcases hfin2 i with rfl | rfl
      · simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      · simpa using hu1
    have hv1 : v 1 ≠ 0 := by
      intro hv1
      apply hv0
      ext i
      rcases hfin2 i with rfl | rfl
      · simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      · simpa using hv1
    have hsum1 := DFunLike.congr_fun huv 1
    simp only [Finsupp.coe_add, Pi.add_apply, ha1_val] at hsum1
    omega
  have hp1_notC : p₁ ∉ C := by
    intro hp1C
    have hp1_b := hC_bounds p₁ hp1C
    omega
  have hp1_ne0 : p₁ ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 1
    simp [hp1_1_val] at h1
  have h0_notP : (0 : Fin 2 →₀ ℕ) ∉ P := by
    rintro (h | h)
    · exact hp1_ne0 h.symm
    · exact ha0 h.symm
  have hPC : (P ∩ (C : Set (Fin 2 →₀ ℕ))).Nonempty :=
    ⟨a, Set.mem_insert_of_mem _ rfl, haC⟩
  have hcp : IsCPSemigroup C P (eraseGenerator C a ha_msg) := by
    rw [isCPSemigroup_iff]
    refine ⟨isCSemigroup_eraseGenerator (isCSemigroup_self C) ha_msg, fun s hs hs0 ↦ ?_⟩
    obtain ⟨hsC, _⟩ := (mem_eraseGenerator_iff ha_msg).mp hs
    refine ⟨a, Set.mem_insert_of_mem _ rfl, (mem_eraseGenerator_iff ha_msg).mpr
      ⟨add_mem hsC haC, fun heq ↦ hs0 (add_right_cancel (heq.trans (zero_add a).symm))⟩⟩
  have hgen : genus C (eraseGenerator C a ha_msg) = 1 := by
    rw [genus_eraseGenerator (isCSemigroup_self C) ha_msg, genus_self]
  have hmem1 : eraseGenerator C a ha_msg ∈
      computePSemigroupsByGenus C P MonomialOrder.degLex 1 :=
    (mem_computePSemigroupsByGenus_iff h0_notP hPC).mpr ⟨hcp, hgen⟩
  have hflt : genusChildFilter P C a :=
    (genusChildFilter_iff_isCPSemigroup (isCPSemigroup_self hPC) h0_notP ha_msg).mpr hcp
  have hlit_not : ¬ literalAlg1Filter P C a := by
    rw [literalAlg1Filter_iff, not_not]
    refine ⟨a, Set.mem_insert_of_mem _ rfl, 0, zero_mem C, zero_add a, fun p' hp'P hne ↦ ?_⟩
    rcases hp'P with rfl | rfl
    · simpa using hp1_notC
    · exact (hne rfl).elim
  exact ⟨ha_msg, h0_notP, hPC, hcp, hgen, hmem1, hflt, hlit_not⟩

end AlgorithmAndErratum

end Papers.arxiv_2510_13612
