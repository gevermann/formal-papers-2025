module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijun Wang, "Borel Kernels in Borel
   Directed Graphs", arXiv:2509.01948, https://arxiv.org/abs/2509.01948. Original paper
   copyright (c) 2025-2026 Ruijun Wang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2509_01948.BernoulliSchreier
public import Papers.arxiv_2509_01948.Defs

import PaperLib.SetTheory.Descriptive.BoundedDegreeColoring
import Mathlib.Data.ZMod.Basic

/-!
# Paley Tournament, Regular $5$-Tournament, and Schreier Chromatic Bounds

This module formalizes the finite tournament counterexamples and Borel Schreier chromatic bounds
accompanying the study of Borel kernels, dominating sets of bounded induced chromatic number, and
bounded-out-degree Borel directed graphs (under standard Lean axioms):
1. **Paley tournament $\mathrm{PTr}(7)$ on `ZMod 7`**: irreflexivity, Borel measurability, local
   countability, tournament totality (`Papers.arxiv_2509_01948.adj_or_adj_paleyTournament7`),
   uniform out-degree $3$, Borel chromatic number $7$, the size-$3$ domination lower bound
   (`Papers.arxiv_2509_01948.three_le_ncard_of_setEdist_le_one_paleyTournament7`) and induced
   Borel chromatic lower bound
   (`Papers.arxiv_2509_01948.three_le_borelChromaticNumber_induce_paleyTournament7`), the sharp
   dominating triple `{0, 1, 3}` (`Papers.arxiv_2509_01948.paleyDominatingTriple`), and
   nonexistence of kernels (`Papers.arxiv_2509_01948.not_exists_isKernel_paleyTournament7`).
2. **Regular $5$-tournament on `ZMod 5`**: concrete $2$-regular witness
   (`Papers.arxiv_2509_01948.regularTournament5`) with bounded out-degree $2$ and Borel
   chromatic number $5$.
3. **Bernoulli Schreier degree and Borel chromatic bounds**: bridges from
   `Papers.arxiv_2509_01948.bernoulliFreeSchreierDigraph` to
   `Papers.arxiv_2509_01948.IsLocallyCountable` and
   `Papers.arxiv_2509_01948.HasBoundedOutDegree`, together with the Kechris–Solecki–Todorcevic
   $(2|S| + 1)$ and $(2n + 1)$ Borel chromatic upper bounds on $\vec{F}(\Gamma, S, A^\Gamma)$ and
   $\vec{F}(\mathbb{F}_n, S_n, 2^{\mathbb{F}_n})$.

## Main declarations

- `Papers.arxiv_2509_01948.paleyTournament7`,
  `Papers.arxiv_2509_01948.isIrrefl_paleyTournament7`,
  `Papers.arxiv_2509_01948.isBorel_paleyTournament7`,
  `Papers.arxiv_2509_01948.isLocallyCountable_paleyTournament7`,
  `Papers.arxiv_2509_01948.adj_or_adj_paleyTournament7`,
  `Papers.arxiv_2509_01948.outDegree_paleyTournament7`,
  `Papers.arxiv_2509_01948.hasBoundedOutDegree_paleyTournament7`,
  `Papers.arxiv_2509_01948.borelChromaticNumber_paleyTournament7`.
- `Papers.arxiv_2509_01948.three_le_ncard_of_setEdist_le_one_paleyTournament7`,
  `Papers.arxiv_2509_01948.three_le_borelChromaticNumber_induce_paleyTournament7`,
  `Papers.arxiv_2509_01948.paleyDominatingTriple`,
  `Papers.arxiv_2509_01948.ncard_paleyDominatingTriple`,
  `Papers.arxiv_2509_01948.setEdist_paleyDominatingTriple_le_one`,
  `Papers.arxiv_2509_01948.borelChromaticNumber_induce_paleyDominatingTriple`,
  `Papers.arxiv_2509_01948.not_exists_isKernel_paleyTournament7`.
- `Papers.arxiv_2509_01948.regularTournament5`,
  `Papers.arxiv_2509_01948.isIrrefl_regularTournament5`,
  `Papers.arxiv_2509_01948.isBorel_regularTournament5`,
  `Papers.arxiv_2509_01948.isLocallyCountable_regularTournament5`,
  `Papers.arxiv_2509_01948.hasBoundedOutDegree_regularTournament5`,
  `Papers.arxiv_2509_01948.borelChromaticNumber_regularTournament5`.
- `Papers.arxiv_2509_01948.isLocallyCountable_bernoulliFreeSchreierDigraph`,
  `Papers.arxiv_2509_01948.hasBoundedOutDegree_bernoulliFreeSchreierDigraph`,
  `Papers.arxiv_2509_01948.hasBoundedOutDegree_bernoulliFreeSchreierDigraph_freeGroupFin`,
  `Papers.arxiv_2509_01948.outDegree_bernoulliFreeSchreierDigraph_freeGroupFin`,
  `Papers.arxiv_2509_01948.borelChromaticNumber_bernoulliFreeSchreierDigraph_le`,
  `Papers.arxiv_2509_01948.borelChromaticNumber_bernoulliFreeSchreierDigraph_freeGroupFin_le`,
  and (in `Papers.arxiv_2509_01948`)
  `borelChromaticNumber_bernoulliFreeSchreierDigraph_freeGroupFin_lt_aleph0`.

## Source correspondence

- `main.tex` (arXiv:2509.01948):
  - Section 5 (`\label{sec:5}`, lines 200–204, Paley tournament $\mathrm{PTr}(7)$ and
    domination bound): `paleyTournament7`, `isIrrefl_paleyTournament7`,
    `isBorel_paleyTournament7`, `isLocallyCountable_paleyTournament7`,
    `adj_or_adj_paleyTournament7`, `outDegree_paleyTournament7`,
    `hasBoundedOutDegree_paleyTournament7`, `borelChromaticNumber_paleyTournament7`,
    `three_le_ncard_of_setEdist_le_one_paleyTournament7`,
    `three_le_borelChromaticNumber_induce_paleyTournament7`, `paleyDominatingTriple`,
    `ncard_paleyDominatingTriple`, `setEdist_paleyDominatingTriple_le_one`,
    `borelChromaticNumber_induce_paleyDominatingTriple`,
    `not_exists_isKernel_paleyTournament7`.
  - Section 5 (`\label{sec:5}`, line 212, bounded out-degree $2$ and Borel chromatic number $5$):
    `regularTournament5`, `isIrrefl_regularTournament5`, `isBorel_regularTournament5`,
    `isLocallyCountable_regularTournament5`, `hasBoundedOutDegree_regularTournament5`,
    `borelChromaticNumber_regularTournament5`.
  - Section 1 (line 80) and Section 2 (`\label{sec:2}`, lines 114–130,
    $\vec{F}(\Gamma, S, A^\Gamma)$ and $\vec{F}(2^{\mathbb{F}_n})$):
    `isLocallyCountable_bernoulliFreeSchreierDigraph`,
    `hasBoundedOutDegree_bernoulliFreeSchreierDigraph`,
    `hasBoundedOutDegree_bernoulliFreeSchreierDigraph_freeGroupFin`,
    `outDegree_bernoulliFreeSchreierDigraph_freeGroupFin`,
    `borelChromaticNumber_bernoulliFreeSchreierDigraph_le`,
    `borelChromaticNumber_bernoulliFreeSchreierDigraph_freeGroupFin_le`,
    `borelChromaticNumber_bernoulliFreeSchreierDigraph_freeGroupFin_lt_aleph0`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2509_01948

open Descriptive

public section

open Cardinal Function Set

/-! ### Private Tournament Helpers -/

section TournamentHelpers

private lemma borelChromaticNumber_eq_card_of_tournament {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Fintype X] {D : RelDigraph X} (hirr : D.IsIrrefl)
    (htour : ∀ ⦃x y : X⦄, x ≠ y → D.Adj x y ∨ D.Adj y x) :
    (symmetrize D).borelChromaticNumber = (Fintype.card X : Cardinal) := by
  apply le_antisymm
  · let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    refine ((symmetrize D).borelChromaticNumber_le_natCast_iff (Fintype.card X)).mpr ⟨e, ?_, ?_⟩
    · exact measurable_of_countable e
    · intro x y hadj heq
      have hxy : x = y := e.injective heq
      exact isIrrefl_symmetrize hirr x (hxy ▸ hadj)
  · by_contra! hlt
    have hlt_aleph : (symmetrize D).borelChromaticNumber < ℵ₀ :=
      hlt.trans (Cardinal.natCast_lt_aleph0 (n := Fintype.card X))
    obtain ⟨k, hk_eq⟩ := Cardinal.lt_aleph0.mp hlt_aleph
    obtain ⟨c, hc⟩ := ((symmetrize D).borelChromaticNumber_le_natCast_iff k).mp hk_eq.le
    have hinj : Injective c := by
      intro x y hxy
      by_contra hne
      exact hc.2 (adj_symmetrize_iff.mpr (htour hne)) hxy
    have hcard : Fintype.card X ≤ k := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c hinj
    have hlt_nat : k < Fintype.card X := by
      rw [hk_eq] at hlt
      exact Nat.cast_lt.mp hlt
    omega

private lemma borelChromaticNumber_induce_eq_ncard_of_tournament {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Finite X] {D : RelDigraph X} (hirr : D.IsIrrefl)
    (htour : ∀ ⦃x y : X⦄, x ≠ y → D.Adj x y ∨ D.Adj y x) (M : Set X) :
    ((symmetrize D).induce M).borelChromaticNumber = (M.ncard : Cardinal) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  have hcard : Fintype.card M = M.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [← symmetrize_induce, ← hcard]
  exact borelChromaticNumber_eq_card_of_tournament (hirr.induce M)
    fun x y hne ↦ htour fun hval ↦ hne (Subtype.ext hval)

end TournamentHelpers

/-! ### Paley Tournament $\mathrm{PTr}(7)$ on `ZMod 7` -/

section PaleyTournament7

/-- The Paley tournament $\mathrm{PTr}(7)$ on `ZMod 7`, with directed arcs $(x, y)$ whenever
$y - x \in \{1, 2, 4\}$ represents a nonzero quadratic residue modulo $7$. -/
@[expose]
def paleyTournament7 : RelDigraph (ZMod 7) :=
  ⟨{p : ZMod 7 × ZMod 7 | p.2 - p.1 = 1 ∨ p.2 - p.1 = 2 ∨ p.2 - p.1 = 4}⟩

lemma paleyTournament7_def :
    paleyTournament7 =
      ⟨{p : ZMod 7 × ZMod 7 | p.2 - p.1 = 1 ∨ p.2 - p.1 = 2 ∨ p.2 - p.1 = 4}⟩ := rfl

@[simp, grind =]
lemma adj_paleyTournament7_iff {x y : ZMod 7} :
    paleyTournament7.Adj x y ↔ y - x = 1 ∨ y - x = 2 ∨ y - x = 4 := Iff.rfl

/-- The Paley tournament `paleyTournament7` on `ZMod 7` is irreflexive. -/
theorem isIrrefl_paleyTournament7 : paleyTournament7.IsIrrefl := by
  intro x hx
  rw [adj_paleyTournament7_iff, sub_self] at hx
  revert hx
  decide

/-- The Paley tournament `paleyTournament7` on discrete `ZMod 7` is a Borel directed graph. -/
theorem isBorel_paleyTournament7 : paleyTournament7.IsBorel :=
  DiscreteMeasurableSpace.forall_measurableSet _

/-- The Paley tournament `paleyTournament7` on `ZMod 7` is locally countable. -/
theorem isLocallyCountable_paleyTournament7 : IsLocallyCountable paleyTournament7 :=
  isLocallyCountable_of_countable paleyTournament7

/-- Tournament totality of `paleyTournament7`: any two distinct vertices in `ZMod 7` are joined by
a directed arc in at least one direction. -/
theorem adj_or_adj_paleyTournament7 {x y : ZMod 7} (hne : x ≠ y) :
    paleyTournament7.Adj x y ∨ paleyTournament7.Adj y x := by
  simp only [adj_paleyTournament7_iff]
  revert x y hne
  decide

/-- Every vertex of `paleyTournament7` has out-degree $3$. -/
theorem outDegree_paleyTournament7 (x : ZMod 7) : outDegree paleyTournament7 x = 3 := by
  have hcard : ({x + 1, x + 2, x + 4} : Finset (ZMod 7)).card = 3 := by
    revert x
    decide
  rw [outDegree_def]
  have heq : outSet paleyTournament7 x =
      ((({x + 1, x + 2, x + 4} : Finset (ZMod 7)) : Set (ZMod 7))) := by
    ext y
    simp only [mem_outSet, adj_paleyTournament7_iff, Finset.coe_insert,
      Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    revert x y
    decide
  rw [heq, encard_coe_eq_coe_finsetCard, hcard]
  rfl

/-- The Paley tournament `paleyTournament7` has bounded out-degree $3$. -/
theorem hasBoundedOutDegree_paleyTournament7 : HasBoundedOutDegree paleyTournament7 3 :=
  fun x ↦ (outDegree_paleyTournament7 x).le

/-- The underlying graph of `paleyTournament7` has Borel chromatic number $7$. -/
theorem borelChromaticNumber_paleyTournament7 :
    (symmetrize paleyTournament7).borelChromaticNumber = 7 := by
  simpa [ZMod.card] using
    borelChromaticNumber_eq_card_of_tournament isIrrefl_paleyTournament7
      (fun _ _ hne ↦ adj_or_adj_paleyTournament7 hne)

private lemma inSet_ncard_paleyTournament7 (y : ZMod 7) :
    (inSet paleyTournament7 y).ncard = 3 := by
  have hcard : ({y - 1, y - 2, y - 4} : Finset (ZMod 7)).card = 3 := by
    revert y
    decide
  have heq : inSet paleyTournament7 y =
      ((({y - 1, y - 2, y - 4} : Finset (ZMod 7)) : Set (ZMod 7))) := by
    ext x
    simp only [mem_inSet, adj_paleyTournament7_iff, Finset.coe_insert,
      Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    revert x y
    decide
  rw [heq, ncard_coe_finset, hcard]

private lemma not_forall_dom_pair_paleyTournament7 {a b : ZMod 7}
    (hadj : paleyTournament7.Adj a b) :
    ¬ ∀ x : ZMod 7, x = a ∨ x = b ∨ paleyTournament7.Adj x a ∨ paleyTournament7.Adj x b := by
  simp only [adj_paleyTournament7_iff] at hadj ⊢
  revert a b hadj
  decide

/-- Every dominating vertex set $M \subseteq \mathrm{ZMod}\,7$ in `paleyTournament7` satisfying
$\rho(x, M) \le 1$ for all $x$ has cardinality at least $3$. -/
theorem three_le_ncard_of_setEdist_le_one_paleyTournament7 {M : Set (ZMod 7)}
    (hdom : ∀ x : ZMod 7, setEdist paleyTournament7 x M ≤ 1) : 3 ≤ M.ncard := by
  have hall : ∀ x : ZMod 7, x ∈ M ∨ ∃ y ∈ M, paleyTournament7.Adj x y := fun x ↦ by
    simpa only [setEdist_le_one_iff, mem_inNeighborhood] using hdom x
  by_contra! hlt
  have hfin : M.Finite := toFinite M
  match hM : M.ncard with
  | 0 =>
    rw [ncard_eq_zero hfin] at hM
    rcases hall 0 with h0 | ⟨y, hy, -⟩
    · exact notMem_empty 0 (hM ▸ h0)
    · exact notMem_empty y (hM ▸ hy)
  | 1 =>
    obtain ⟨a, rfl⟩ := ncard_eq_one.mp hM
    have huniv : (univ : Set (ZMod 7)) ⊆ insert a (inSet paleyTournament7 a) := by
      intro x _
      rcases hall x with hx | ⟨y, hy, hadj⟩
      · exact mem_insert_iff.mpr (Or.inl (mem_singleton_iff.mp hx))
      · rw [mem_singleton_iff.mp hy] at hadj
        exact mem_insert_of_mem a hadj
    have hle := (ncard_le_ncard huniv (toFinite _)).trans (ncard_insert_le a _)
    rw [ncard_univ, Nat.card_eq_fintype_card, ZMod.card 7, inSet_ncard_paleyTournament7] at hle
    omega
  | 2 =>
    obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.mp hM
    have hpair : ∀ x : ZMod 7,
        x = a ∨ x = b ∨ paleyTournament7.Adj x a ∨ paleyTournament7.Adj x b := by
      intro x
      rcases hall x with hx | ⟨y, hy, hadj⟩
      · rcases hx with rfl | hxb
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (mem_singleton_iff.mp hxb))
      · rcases hy with rfl | hyb
        · exact Or.inr (Or.inr (Or.inl hadj))
        · rw [mem_singleton_iff.mp hyb] at hadj
          exact Or.inr (Or.inr (Or.inr hadj))
    rcases adj_or_adj_paleyTournament7 hab with hadj | hadj
    · exact not_forall_dom_pair_paleyTournament7 hadj hpair
    · refine not_forall_dom_pair_paleyTournament7 hadj fun x ↦ ?_
      rcases hpair x with rfl | rfl | hxa | hxb
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr hxa))
      · exact Or.inr (Or.inr (Or.inl hxb))
  | k + 3 => omega

/-- Every dominating vertex set $M \subseteq \mathrm{ZMod}\,7$ in `paleyTournament7` induces a
subgraph whose Borel chromatic number is at least $3$. -/
theorem three_le_borelChromaticNumber_induce_paleyTournament7 {M : Set (ZMod 7)}
    (hdom : ∀ x : ZMod 7, setEdist paleyTournament7 x M ≤ 1) :
    3 ≤ ((symmetrize paleyTournament7).induce M).borelChromaticNumber := by
  rw [borelChromaticNumber_induce_eq_ncard_of_tournament isIrrefl_paleyTournament7
    (fun _ _ hne ↦ adj_or_adj_paleyTournament7 hne) M]
  exact_mod_cast three_le_ncard_of_setEdist_le_one_paleyTournament7 hdom

/-- Sharp size-$3$ dominating vertex set `{0, 1, 3}` in `paleyTournament7`. -/
@[expose]
def paleyDominatingTriple : Set (ZMod 7) := {0, 1, 3}

lemma paleyDominatingTriple_def : paleyDominatingTriple = ({0, 1, 3} : Set (ZMod 7)) := rfl

@[simp, grind =]
lemma mem_paleyDominatingTriple_iff {x : ZMod 7} :
    x ∈ paleyDominatingTriple ↔ x = 0 ∨ x = 1 ∨ x = 3 := by
  simp [paleyDominatingTriple_def]

/-- The dominating triple `paleyDominatingTriple` has cardinality $3$. -/
theorem ncard_paleyDominatingTriple : paleyDominatingTriple.ncard = 3 := by
  have heq : paleyDominatingTriple = ((({0, 1, 3} : Finset (ZMod 7)) : Set (ZMod 7))) := by
    ext x
    simp
  rw [heq, ncard_coe_finset]
  decide

/-- Every vertex of `paleyTournament7` lies at directed distance at most $1$ from
`paleyDominatingTriple`. -/
theorem setEdist_paleyDominatingTriple_le_one (x : ZMod 7) :
    setEdist paleyTournament7 x paleyDominatingTriple ≤ 1 := by
  rw [setEdist_le_one_iff]
  simp only [mem_paleyDominatingTriple_iff, mem_inNeighborhood, adj_paleyTournament7_iff]
  revert x
  decide

/-- The subgraph of `symmetrize paleyTournament7` induced on `paleyDominatingTriple` has Borel
chromatic number $3$. -/
theorem borelChromaticNumber_induce_paleyDominatingTriple :
    ((symmetrize paleyTournament7).induce paleyDominatingTriple).borelChromaticNumber = 3 := by
  rw [borelChromaticNumber_induce_eq_ncard_of_tournament isIrrefl_paleyTournament7
    (fun _ _ hne ↦ adj_or_adj_paleyTournament7 hne) paleyDominatingTriple,
    ncard_paleyDominatingTriple]
  rfl

/-- The Paley tournament `paleyTournament7` admits no kernel. -/
theorem not_exists_isKernel_paleyTournament7 :
    ¬ ∃ A : Set (ZMod 7), IsKernel paleyTournament7 A := by
  rintro ⟨A, hInd, hDom⟩
  have hsub : A.Subsingleton := by
    intro x hx y hy
    by_contra hne
    rcases adj_or_adj_paleyTournament7 hne with hadj | hadj
    · exact isIndependent_iff.mp hInd hx hy hadj
    · exact isIndependent_iff.mp hInd hy hx hadj
  have hle1 : A.ncard ≤ 1 := ncard_le_one_iff_subsingleton.mpr hsub
  have hge3 : 3 ≤ A.ncard := three_le_ncard_of_setEdist_le_one_paleyTournament7 fun x ↦ by
    simpa using hDom x
  omega

end PaleyTournament7

/-! ### Regular $5$-Tournament on `ZMod 5` -/

section RegularTournament5

/-- Regular $5$-tournament on `ZMod 5` with directed arcs $(x, y)$ whenever $y - x \in \{1, 2\}$. -/
@[expose]
def regularTournament5 : RelDigraph (ZMod 5) :=
  ⟨{p : ZMod 5 × ZMod 5 | p.2 - p.1 = 1 ∨ p.2 - p.1 = 2}⟩

lemma regularTournament5_def :
    regularTournament5 = ⟨{p : ZMod 5 × ZMod 5 | p.2 - p.1 = 1 ∨ p.2 - p.1 = 2}⟩ := rfl

@[simp, grind =]
lemma adj_regularTournament5_iff {x y : ZMod 5} :
    regularTournament5.Adj x y ↔ y - x = 1 ∨ y - x = 2 := Iff.rfl

/-- The regular $5$-tournament `regularTournament5` on `ZMod 5` is irreflexive. -/
theorem isIrrefl_regularTournament5 : regularTournament5.IsIrrefl := by
  intro x hx
  rw [adj_regularTournament5_iff, sub_self] at hx
  revert hx
  decide

/-- The regular $5$-tournament `regularTournament5` on discrete `ZMod 5` is Borel. -/
theorem isBorel_regularTournament5 : regularTournament5.IsBorel :=
  DiscreteMeasurableSpace.forall_measurableSet _

/-- The regular $5$-tournament `regularTournament5` on `ZMod 5` is locally countable. -/
theorem isLocallyCountable_regularTournament5 : IsLocallyCountable regularTournament5 :=
  isLocallyCountable_of_countable regularTournament5

private lemma adj_or_adj_regularTournament5 {x y : ZMod 5} (hne : x ≠ y) :
    regularTournament5.Adj x y ∨ regularTournament5.Adj y x := by
  simp only [adj_regularTournament5_iff]
  revert x y hne
  decide

/-- The regular $5$-tournament `regularTournament5` has bounded out-degree $2$. -/
theorem hasBoundedOutDegree_regularTournament5 : HasBoundedOutDegree regularTournament5 2 := by
  intro x
  rw [outDegree_def]
  have heq : outSet regularTournament5 x =
      ((({x + 1, x + 2} : Finset (ZMod 5)) : Set (ZMod 5))) := by
    ext y
    simp only [mem_outSet, adj_regularTournament5_iff, Finset.coe_insert,
      Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    revert x y
    decide
  rw [heq, encard_coe_eq_coe_finsetCard]
  exact ENat.natCast_le_natCast.mpr ((Finset.card_insert_le _ _).trans (by simp))

/-- The underlying graph of `regularTournament5` has Borel chromatic number $5$. -/
theorem borelChromaticNumber_regularTournament5 :
    (symmetrize regularTournament5).borelChromaticNumber = 5 := by
  simpa [ZMod.card] using
    borelChromaticNumber_eq_card_of_tournament isIrrefl_regularTournament5
      (fun _ _ hne ↦ adj_or_adj_regularTournament5 hne)

end RegularTournament5

/-! ### Bernoulli Schreier Degree Bridges and Borel Chromatic Bounds -/

section BernoulliSchreierChromatic

section GeneralGroup

variable {Γ A : Type*} [Group Γ] {S : Set Γ}

/-- For any finite subset `S : Set Γ`, the Bernoulli free Schreier digraph
`bernoulliFreeSchreierDigraph Γ A S` is locally countable. -/
theorem isLocallyCountable_bernoulliFreeSchreierDigraph (hS : S.Finite) :
    IsLocallyCountable (bernoulliFreeSchreierDigraph Γ A S) := by
  rw [isLocallyCountable_iff_countable_outSet_and_inSet]
  intro x
  constructor
  · refine (finite_of_encard_le_coe (k := S.ncard) ?_).countable
    rw [outSet_def, encard_outNeighbors_bernoulliFreeSchreierDigraph, ← hS.cast_ncard_eq]
  · refine (finite_of_encard_le_coe (k := S.ncard) ?_).countable
    rw [inSet_def, encard_inNeighbors_bernoulliFreeSchreierDigraph, ← hS.cast_ncard_eq]

/-- For any finite subset `S : Set Γ`, `bernoulliFreeSchreierDigraph Γ A S` has bounded
out-degree `S.ncard`. -/
theorem hasBoundedOutDegree_bernoulliFreeSchreierDigraph (hS : S.Finite) :
    HasBoundedOutDegree (bernoulliFreeSchreierDigraph Γ A S) S.ncard := by
  intro x
  rw [outDegree_def, outSet_def, encard_outNeighbors_bernoulliFreeSchreierDigraph,
    ← hS.cast_ncard_eq]

end GeneralGroup

/-- On `FreeGroup (Fin n)` with standard generators `Set.range FreeGroup.of`, every vertex of the
Bernoulli free Schreier digraph has exact out-degree $n$. -/
theorem outDegree_bernoulliFreeSchreierDigraph_freeGroupFin (n : ℕ)
    (x : bernoulliFreePart (FreeGroup (Fin n)) Bool) :
    outDegree (bernoulliFreeSchreierDigraph (FreeGroup (Fin n)) Bool (Set.range FreeGroup.of)) x =
      n := by
  rw [outDegree_def, outSet_def]
  exact encard_outNeighbors_bernoulliFreeSchreierDigraph_freeGroupFin n x

/-- On `FreeGroup (Fin n)` with standard generators `Set.range FreeGroup.of`, the Bernoulli free
Schreier digraph has bounded out-degree $n$. -/
theorem hasBoundedOutDegree_bernoulliFreeSchreierDigraph_freeGroupFin (n : ℕ) :
    HasBoundedOutDegree
      (bernoulliFreeSchreierDigraph (FreeGroup (Fin n)) Bool (Set.range FreeGroup.of)) n :=
  fun x ↦ (outDegree_bernoulliFreeSchreierDigraph_freeGroupFin n x).le

/-- **Kechris–Solecki–Todorcevic Borel `(2|S| + 1)`-coloring bound for Bernoulli free Schreier
digraphs**: for any countable group $\Gamma$, Polish Borel alphabet $A$, and finite subset
$S \subseteq \Gamma$ with $1 \notin S$, the underlying graph of $\vec{F}(\Gamma, S, A^\Gamma)$ has
Borel chromatic number at most $2|S| + 1$. -/
theorem borelChromaticNumber_bernoulliFreeSchreierDigraph_le {Γ A : Type*} [Group Γ] [Countable Γ]
    [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A] {S : Set Γ}
    (hS : S.Finite) (h1 : (1 : Γ) ∉ S) :
    (symmetrize (bernoulliFreeSchreierDigraph Γ A S)).borelChromaticNumber ≤
      ((2 * S.ncard + 1 : ℕ) : Cardinal.{0}) := by
  let D := bernoulliFreeSchreierDigraph Γ A S
  have hirr : D.IsIrrefl := isIrrefl_bernoulliFreeSchreierDigraph A h1
  let G : SimpleGraph (bernoulliFreePart Γ A) := toSimpleGraph D hirr
  have hG_borel : G.IsBorelGraph := by
    rw [SimpleGraph.isBorelGraph_iff, ← RelDigraph.isBorel_ofSimpleGraph_iff,
      ofSimpleGraph_toSimpleGraph]
    exact isBorel_symmetrize (isBorel_bernoulliFreeSchreierDigraph hS)
  have hG_deg : G.HasBoundedDegree (2 * S.ncard) := by
    intro x
    have hnei : G.neighborSet x = outSet D x ∪ inSet D x := rfl
    rw [hnei]
    refine (encard_union_le _ _).trans ?_
    rw [outSet_def, inSet_def,
      encard_outNeighbors_bernoulliFreeSchreierDigraph,
      encard_inNeighbors_bernoulliFreeSchreierDigraph, ← hS.cast_ncard_eq, two_mul, Nat.cast_add]
  obtain ⟨c, hc⟩ := hG_borel.exists_isBorelProperColoring_fin hG_deg
  rw [← ofSimpleGraph_toSimpleGraph D hirr, RelDigraph.borelChromaticNumber_le_natCast_iff]
  exact ⟨c, hc.measurable, fun _ _ hadj ↦ hc.ne_of_adj hadj⟩

/-- For every rank $n \in \mathbb{N}$, the underlying graph of the free-group Bernoulli Schreier
digraph $\vec{F}(\mathbb{F}_n, S_n, 2^{\mathbb{F}_n})$ has Borel chromatic number at most
$2n + 1$. -/
theorem borelChromaticNumber_bernoulliFreeSchreierDigraph_freeGroupFin_le (n : ℕ) :
    (symmetrize (bernoulliFreeSchreierDigraph (FreeGroup (Fin n)) Bool
      (Set.range FreeGroup.of))).borelChromaticNumber ≤
      ((2 * n + 1 : ℕ) : Cardinal.{0}) := by
  have : Countable (FreeGroup (Fin n)) := countable_freeGroup _
  have hS : (Set.range (FreeGroup.of : Fin n → FreeGroup (Fin n))).Finite :=
    finite_range FreeGroup.of
  have hcard : (Set.range (FreeGroup.of : Fin n → FreeGroup (Fin n))).ncard = n := by
    rw [← ENat.natCast_inj, hS.cast_ncard_eq, encard_range_freeGroupOf_fin]
  simpa only [hcard] using
    borelChromaticNumber_bernoulliFreeSchreierDigraph_le (A := Bool) hS
      (MarkedGroup.isLoopFree_freeGroupFin n)

/-- For every rank $n \in \mathbb{N}$, the underlying graph of the free-group Bernoulli Schreier
digraph $\vec{F}(\mathbb{F}_n, S_n, 2^{\mathbb{F}_n})$ has finite Borel chromatic number. -/
theorem borelChromaticNumber_bernoulliFreeSchreierDigraph_freeGroupFin_lt_aleph0 (n : ℕ) :
    (symmetrize (bernoulliFreeSchreierDigraph (FreeGroup (Fin n)) Bool
      (Set.range FreeGroup.of))).borelChromaticNumber < ℵ₀ :=
  lt_of_le_of_lt (borelChromaticNumber_bernoulliFreeSchreierDigraph_freeGroupFin_le n)
    (Cardinal.natCast_lt_aleph0 (n := 2 * n + 1))

end BernoulliSchreierChromatic

end

end Papers.arxiv_2509_01948
