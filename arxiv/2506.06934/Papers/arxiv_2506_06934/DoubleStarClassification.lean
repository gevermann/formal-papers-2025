module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Barranca, Michael D. Barrus, "A
   characterization of all graphs cospectral to the double star $P_2(1,n)$", arXiv:2506.06934,
   https://arxiv.org/abs/2506.06934v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06934.DoubleStarStructure
import Papers.arxiv_2506_06934.DoubleNestedSachsCount
import Papers.arxiv_2506_06934.SchwenkGraphSpectra

/-!
# Classification of All Graphs Cospectral to the Double Star $P_2(1, n)$

This module completes the classification of all finite simple graphs cospectral to the double star
$P_2(1, n)$ (`SimpleGraph.doubleStar 1 n`) and characterizes when $P_2(1, n)$ is determined by its
adjacency spectrum under standard Lean axioms, integrating the Sachs $2$-matching coefficient
equations (`DoubleNestedSachsCount`) and Schwenk-recurrence spectra (`SchwenkGraphSpectra`):

1. **Height-`2` double nested graph isomorphisms**: explicit graph isomorphisms reversing the four
   chain parts $(a, b, c, d) \leftrightarrow (d, c, b, a)$ (`doubleNestedGraphTwoRevIso`) and
   identifying the three canonical parameter families $(1, 1, 1, n)$, $(1, m, 1, 2)$, and
   $(1, 2, m, 2)$ with `doubleStar 1 n`, `graphA m`, and `graphB m`.
2. **Diophantine classification and structural trichotomy**: complete resolution of the rank-`4`
   characteristic-polynomial coefficient equations for $P_2(1, n)$ via Sachs $2$-matching counts,
   yielding the full structural trichotomy
   (`induce_support_trichotomy_of_areCospectral_doubleStar_one`),
   the classification of nonisomorphic cospectral mates
   (`restructure_of_areCospectral_doubleStar_one_of_isEmpty_iso`), and the exact cospectrality
   equivalence (`areCospectral_doubleStar_one_iff`).
3. **Parity of $n$ for cospectral mates**: proof that the existence of any finite simple graph
   cospectral to $P_2(1, n)$ and not isomorphic to $P_2(1, n)$ forces $4 \le n$ and `Even n`.
4. **Exact mate counts modulo `4`**: unique nonisomorphic cospectral mate
   $A_{n/2} + (n/2 - 1) K_1$ when $n = 4$ or ($n \equiv 2 \pmod 4$ and $n \neq 2$), and exact two
   pairwise nonisomorphic cospectral mates $A_{n/2} + (n/2 - 1) K_1$ and
   $B_{n/4} + (3(n/4) - 2) K_1$ when $n \equiv 0 \pmod 4$ with $n \notin \{0, 4\}$.
5. **Main spectral determination theorem and small witnesses**: proof that $P_2(1, n)$ is
   determined by its spectrum for every odd $n$, the $1 \le n$ equivalence `Odd n ∨ n = 2`, the
   unconditional equivalence `Odd n ∨ n = 0 ∨ n = 2`, explicit spectral determination of
   $P_2(1, 3)$, $P_2(1, 5)$, $P_2(1, 7)$, and $P_2(1, 9)$, and Section 1 discrepancy witnesses
   (`counterexample_sec1_doubleStar_zero_zero`, `counterexample_sec1_charpoly_sign`).

## Main declarations

- **Height-`2` isomorphisms**: `doubleNestedGraphTwoRevIso`,
  `doubleNestedGraphTwoIsoDoubleStarOne`, `doubleNestedGraphTwoIsoGraphA`,
  `doubleNestedGraphTwoIsoGraphB`.
- **Diophantine & structural classification**: `counterexample_thm39`,
  `counterexample_thm39_partition`, `two_le_d_of_doubleStar_one_relations_of_three_le`,
  `eq_params_of_doubleStar_one_relations_of_a_eq_one`,
  `eq_one_or_eq_one_of_areCospectral_doubleStar_one`,
  `induce_support_trichotomy_of_areCospectral_doubleStar_one`,
  `restructure_of_areCospectral_doubleStar_one_of_isEmpty_iso`,
  `areCospectral_doubleStar_one_iff`.
- **Parity necessary condition**: `four_le_and_even_of_areCospectral_doubleStar_one_of_isEmpty_iso`,
  `even_of_areCospectral_doubleStar_one_of_isEmpty_iso`,
  `even_of_doubleStar_one_areCospectral_of_isEmpty_iso`.
- **Mate-count classification**: `unique_mate_doubleStar_one`, `counterexample_thm24_k_eq_two`,
  `two_mates_doubleStar_one`.
- **Main DS characterization & Section 1 witnesses**: `counterexample_thm311_zero`,
  `isDeterminedBySpectrum_doubleStar_one_of_odd`,
  `isDeterminedBySpectrum_doubleStar_one_iff_of_one_le`,
  `isDeterminedBySpectrum_doubleStar_one_iff`,
  `isDeterminedBySpectrum_doubleStar_one_three`, `isDeterminedBySpectrum_doubleStar_one_five`,
  `isDeterminedBySpectrum_doubleStar_one_seven`, `isDeterminedBySpectrum_doubleStar_one_nine`,
  `counterexample_sec1_doubleStar_zero_zero`, `counterexample_sec1_charpoly_sign`.

## Source correspondence

Corresponds to `double_star_DS.tex` (`arXiv:2506.06934v1`):
- `\label{sec: intro}` (Section 1, lines 69 and 132): `counterexample_sec1_charpoly_sign`,
  `counterexample_sec1_doubleStar_zero_zero`.
- `\label{thm: restructure}`, and `\label{fig: structure b=2}`
  (Theorem 3.9, Figures 3.4 & 3.5, lines 509–696): `doubleNestedGraphTwoRevIso`,
  `doubleNestedGraphTwoIsoDoubleStarOne`, `doubleNestedGraphTwoIsoGraphA`,
  `doubleNestedGraphTwoIsoGraphB`, `counterexample_thm39`, `counterexample_thm39_partition`,
  `two_le_d_of_doubleStar_one_relations_of_three_le`,
  `eq_params_of_doubleStar_one_relations_of_a_eq_one`,
  `eq_one_or_eq_one_of_areCospectral_doubleStar_one`,
  `induce_support_trichotomy_of_areCospectral_doubleStar_one`,
  `restructure_of_areCospectral_doubleStar_one_of_isEmpty_iso`,
  `areCospectral_doubleStar_one_iff`.
- Unlabelled parity theorem (`double_star_DS.tex` lines 699–710, Theorem 3.10):
  `four_le_and_even_of_areCospectral_doubleStar_one_of_isEmpty_iso`,
  `even_of_areCospectral_doubleStar_one_of_isEmpty_iso`,
  `even_of_doubleStar_one_areCospectral_of_isEmpty_iso`.
- Complete cospectral mate summary (`double_star_DS.tex` line 271) and `\label{thm: P_2(1,even)}`
  (Theorem 2.4) at $k = 2$: `unique_mate_doubleStar_one`, `counterexample_thm24_k_eq_two`,
  `two_mates_doubleStar_one`.
- `\label{thm: big boy}` (Theorem 3.11, lines 714–716) and small DS double stars on lines 138 and
  282: `counterexample_thm311_zero`, `isDeterminedBySpectrum_doubleStar_one_of_odd`,
  `isDeterminedBySpectrum_doubleStar_one_iff_of_one_le`,
  `isDeterminedBySpectrum_doubleStar_one_iff`,
  `isDeterminedBySpectrum_doubleStar_one_three`, `isDeterminedBySpectrum_doubleStar_one_five`,
  `isDeterminedBySpectrum_doubleStar_one_seven`, `isDeterminedBySpectrum_doubleStar_one_nine`.

## Formalization Notes

- In `\label{sec: intro}` (`double_star_DS.tex` line 69, `arXiv:2506.06934v1`), $\phi(G)$ is
  defined as $\det(A(G) - xI)$, whereas Theorems 2.1, 2.2, 2.4, 3.1, and Lemma 3.8 use the
  standard monic characteristic polynomial $\det(xI - A(G))$ (`counterexample_sec1_charpoly_sign`
  verifies the sign difference at odd order $P_2(1, 2)$).
- In `\label{sec: intro}` (`double_star_DS.tex` line 132, `arXiv:2506.06934v1`), at $n = 0$ the
  star $P_2(0, 0) \cong K_2$ is determined by its spectrum even though $0 + 1 = 1$ is not prime
  (`counterexample_sec1_doubleStar_zero_zero`).
- In `\label{thm: restructure}` (Theorem 3.9, `double_star_DS.tex` lines 509–515,
  `arXiv:2506.06934v1`), the standing assumption of Section 3 is only that $G$ is cospectral to
  $P_2(1, n)$ with $n \ge 3$ (lines 298, 370); the proof at lines 680–685 notes the third case
  $b = 1, c = 1, d = n$ where $G \cong P_2(1, n)$ itself, which is omitted from the two-clause
  theorem statement (`counterexample_thm39` at $n = 3$, $G = P_2(1, 3)$). Both the full three-way
  trichotomy for all cospectral graphs
  (`induce_support_trichotomy_of_areCospectral_doubleStar_one`) and the two-way classification
  under `IsEmpty (G ≃g doubleStar 1 n)`
  (`restructure_of_areCospectral_doubleStar_one_of_isEmpty_iso`) are formalized.
- In `\label{thm: P_2(1,even)}` (Theorem 2.4, `double_star_DS.tex` lines 185–187,
  `arXiv:2506.06934v1`), at the even parameter $k = 2$ ($n = 4$) the two constructed mates
  $A_2 + K_1$ and $B_1 + K_1$ are isomorphic and in fact every graph cospectral to $P_2(1, 4)$ and
  not isomorphic to $P_2(1, 4)$ is isomorphic to $A_2 + K_1$ (`counterexample_thm24_k_eq_two`),
  matching the paper's own summary on line 271.
- In `\label{thm: big boy}` (Theorem 3.11, `double_star_DS.tex` lines 714–716,
  `arXiv:2506.06934v1`), at $n = 0$ the graph $P_2(1, 0) \cong K_{1, 2}$ is determined by its
  spectrum even though $0$ is neither odd nor equal to $2$ (`counterexample_thm311_zero`), as
  already noted in the paper's mate summary on line 271. Both the $1 \le n$ equivalence and the
  unconditional $n \in \mathbb{N}$ equivalence are proved.
-/

public section

namespace Papers.arxiv_2506_06934

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Height-`2` Double Nested Graph Isomorphisms -/

section HeightTwoIsomorphisms

/-- Graph isomorphism reversing the four-part chain $(a, b, c, d) \leftrightarrow (d, c, b, a)$ in
`doubleNestedGraph ![c, a] ![b, d]` by swapping the two partite sides. -/
def doubleNestedGraphTwoRevIso (a b c d : ℕ) :
    doubleNestedGraph ![c, a] ![b, d] ≃g doubleNestedGraph ![b, d] ![c, a] :=
  doubleNestedGraphCommIso ![c, a] ![b, d]

theorem doubleNestedGraphTwoRevIso_def (a b c d : ℕ) :
    doubleNestedGraphTwoRevIso a b c d = doubleNestedGraphCommIso ![c, a] ![b, d] := by rfl

@[simp] theorem doubleNestedGraphTwoRevIso_apply_inl (a b c d : ℕ)
    (u : Σ i : Fin 2, Fin (![c, a] i)) :
    doubleNestedGraphTwoRevIso a b c d (.inl u) = .inr u := by
  exact doubleNestedGraphCommIso_apply_inl ![c, a] ![b, d] u

@[simp] theorem doubleNestedGraphTwoRevIso_apply_inr (a b c d : ℕ)
    (w : Σ j : Fin 2, Fin (![b, d] j)) :
    doubleNestedGraphTwoRevIso a b c d (.inr w) = .inl w := by
  exact doubleNestedGraphCommIso_apply_inr ![c, a] ![b, d] w

@[simp] theorem doubleNestedGraphTwoRevIso_symm (a b c d : ℕ) :
    (doubleNestedGraphTwoRevIso a b c d).symm = doubleNestedGraphTwoRevIso d c b a := by
  exact doubleNestedGraphCommIso_symm ![c, a] ![b, d]

/-- Explicit graph isomorphism identifying `doubleNestedGraph ![1, 1] ![1, n]` ($a = b = c = 1$,
$d = n$) with the double star `doubleStar 1 n`. -/
def doubleNestedGraphTwoIsoDoubleStarOne (n : ℕ) :
    doubleNestedGraph ![1, 1] ![1, n] ≃g doubleStar 1 n :=
  (doubleStarIsoDoubleNestedGraph 1 n).symm

theorem doubleNestedGraphTwoIsoDoubleStarOne_def (n : ℕ) :
    doubleNestedGraphTwoIsoDoubleStarOne n = (doubleStarIsoDoubleNestedGraph 1 n).symm := by rfl

@[simp] theorem doubleNestedGraphTwoIsoDoubleStarOne_apply_inl_zero (n : ℕ) (i : Fin 1) :
    doubleNestedGraphTwoIsoDoubleStarOne n (.inl ⟨0, i⟩) = .inr none := by
  exact doubleStarIsoDoubleNestedGraph_symm_apply_inl_zero 1 n i

@[simp] theorem doubleNestedGraphTwoIsoDoubleStarOne_apply_inl_one (n : ℕ) (i : Fin 1) :
    doubleNestedGraphTwoIsoDoubleStarOne n (.inl ⟨1, i⟩) = .inl (some i) := by
  exact doubleStarIsoDoubleNestedGraph_symm_apply_inl_one 1 n i

@[simp] theorem doubleNestedGraphTwoIsoDoubleStarOne_apply_inr_zero (n : ℕ) (j : Fin 1) :
    doubleNestedGraphTwoIsoDoubleStarOne n (.inr ⟨0, j⟩) = .inl none := by
  exact doubleStarIsoDoubleNestedGraph_symm_apply_inr_zero 1 n j

@[simp] theorem doubleNestedGraphTwoIsoDoubleStarOne_apply_inr_one (n : ℕ) (j : Fin n) :
    doubleNestedGraphTwoIsoDoubleStarOne n (.inr ⟨1, j⟩) = .inr (some j) := by
  exact doubleStarIsoDoubleNestedGraph_symm_apply_inr_one 1 n j

@[simp] theorem doubleNestedGraphTwoIsoDoubleStarOne_symm (n : ℕ) :
    (doubleNestedGraphTwoIsoDoubleStarOne n).symm = doubleStarIsoDoubleNestedGraph 1 n := by rfl

/-- Explicit graph isomorphism identifying `doubleNestedGraph ![1, 1] ![m, 2]` ($a = 1$, $b = m$,
$c = 1$, $d = 2$) with `graphA m`. -/
def doubleNestedGraphTwoIsoGraphA (m : ℕ) :
    doubleNestedGraph ![1, 1] ![m, 2] ≃g graphA m :=
  (doubleNestedGraphTwoIsoFiveBlock 1 m 1 2).trans (graphAIsoFiveBlock m).symm

theorem doubleNestedGraphTwoIsoGraphA_def (m : ℕ) :
    doubleNestedGraphTwoIsoGraphA m =
      (doubleNestedGraphTwoIsoFiveBlock 1 m 1 2).trans (graphAIsoFiveBlock m).symm := by rfl

@[simp] theorem doubleNestedGraphTwoIsoGraphA_apply_inl_zero (m : ℕ) (i : Fin 1) :
    doubleNestedGraphTwoIsoGraphA m (.inl ⟨0, i⟩) = .inl 1 := by
  rw [doubleNestedGraphTwoIsoGraphA_def, Subsingleton.elim i 0, RelIso.trans_apply,
    doubleNestedGraphTwoIsoFiveBlock_apply_inl_zero, ← graphAIsoFiveBlock_apply_inl_one m,
    RelIso.symm_apply_apply]
@[simp] theorem doubleNestedGraphTwoIsoGraphA_apply_inl_one (m : ℕ) (i : Fin 1) :
    doubleNestedGraphTwoIsoGraphA m (.inl ⟨1, i⟩) = .inl 0 := by
  rw [doubleNestedGraphTwoIsoGraphA_def, Subsingleton.elim i 0, RelIso.trans_apply,
    doubleNestedGraphTwoIsoFiveBlock_apply_inl_one, ← graphAIsoFiveBlock_apply_inl_zero m,
    RelIso.symm_apply_apply]
@[simp] theorem doubleNestedGraphTwoIsoGraphA_apply_inr_zero (m : ℕ) (j : Fin m) :
    doubleNestedGraphTwoIsoGraphA m (.inr ⟨0, j⟩) = .inr (.inl j) := by
  rw [doubleNestedGraphTwoIsoGraphA_def, RelIso.trans_apply,
    doubleNestedGraphTwoIsoFiveBlock_apply_inr_zero, ← graphAIsoFiveBlock_apply_inr m (.inl j),
    RelIso.symm_apply_apply]
@[simp] theorem doubleNestedGraphTwoIsoGraphA_apply_inr_one (m : ℕ) (j : Fin 2) :
    doubleNestedGraphTwoIsoGraphA m (.inr ⟨1, j⟩) = .inr (.inr j) := by
  rw [doubleNestedGraphTwoIsoGraphA_def, RelIso.trans_apply,
    doubleNestedGraphTwoIsoFiveBlock_apply_inr_one, ← graphAIsoFiveBlock_apply_inr m (.inr j),
    RelIso.symm_apply_apply]
@[simp] theorem doubleNestedGraphTwoIsoGraphA_symm_apply_inl_zero (m : ℕ) :
    (doubleNestedGraphTwoIsoGraphA m).symm (.inl 0) = .inl ⟨1, (0 : Fin 1)⟩ := by
  rw [doubleNestedGraphTwoIsoGraphA_def]; simp
@[simp] theorem doubleNestedGraphTwoIsoGraphA_symm_apply_inl_one (m : ℕ) :
    (doubleNestedGraphTwoIsoGraphA m).symm (.inl 1) = .inl ⟨0, (0 : Fin 1)⟩ := by
  rw [doubleNestedGraphTwoIsoGraphA_def]; simp
@[simp] theorem doubleNestedGraphTwoIsoGraphA_symm_apply_inr_inl (m : ℕ) (j : Fin m) :
    (doubleNestedGraphTwoIsoGraphA m).symm (.inr (.inl j)) = .inr ⟨0, j⟩ := by
  rw [doubleNestedGraphTwoIsoGraphA_def]; simp
@[simp] theorem doubleNestedGraphTwoIsoGraphA_symm_apply_inr_inr (m : ℕ) (j : Fin 2) :
    (doubleNestedGraphTwoIsoGraphA m).symm (.inr (.inr j)) = .inr ⟨1, j⟩ := by
  rw [doubleNestedGraphTwoIsoGraphA_def]; simp

/-- Explicit graph isomorphism identifying `doubleNestedGraph ![m, 1] ![2, 2]` ($a = 1$, $b = 2$,
$c = m$, $d = 2$) with `graphB m`. -/
def doubleNestedGraphTwoIsoGraphB (m : ℕ) :
    doubleNestedGraph ![m, 1] ![2, 2] ≃g graphB m :=
  ((doubleNestedGraphTwoRevIso 1 2 m 2).trans
    (doubleNestedGraphTwoIsoFiveBlock 2 m 2 1)).trans (graphBIsoFiveBlock m).symm

theorem doubleNestedGraphTwoIsoGraphB_def (m : ℕ) :
    doubleNestedGraphTwoIsoGraphB m =
      ((doubleNestedGraphTwoRevIso 1 2 m 2).trans
        (doubleNestedGraphTwoIsoFiveBlock 2 m 2 1)).trans (graphBIsoFiveBlock m).symm := by rfl

@[simp] theorem doubleNestedGraphTwoIsoGraphB_apply_inl_zero (m : ℕ) (i : Fin m) :
    doubleNestedGraphTwoIsoGraphB m (.inl ⟨0, i⟩) = .inr (.inr i) := by
  rw [doubleNestedGraphTwoIsoGraphB_def, RelIso.trans_apply, RelIso.trans_apply,
    doubleNestedGraphTwoRevIso_apply_inl, doubleNestedGraphTwoIsoFiveBlock_apply_inr_zero,
    ← graphBIsoFiveBlock_apply_inr_inr m i, RelIso.symm_apply_apply]
@[simp] theorem doubleNestedGraphTwoIsoGraphB_apply_inl_one (m : ℕ) (i : Fin 1) :
    doubleNestedGraphTwoIsoGraphB m (.inl ⟨1, i⟩) = .inl 0 := by
  rw [doubleNestedGraphTwoIsoGraphB_def, Subsingleton.elim i 0, RelIso.trans_apply,
    RelIso.trans_apply, doubleNestedGraphTwoRevIso_apply_inl,
    doubleNestedGraphTwoIsoFiveBlock_apply_inr_one, ← graphBIsoFiveBlock_apply_inl m,
    RelIso.symm_apply_apply]
@[simp] theorem doubleNestedGraphTwoIsoGraphB_apply_inr_zero_zero (m : ℕ) :
    doubleNestedGraphTwoIsoGraphB m (.inr ⟨0, (0 : Fin 2)⟩) = .inr (.inl 2) := by
  have h : graphBIsoFiveBlock m (.inr (.inl 2)) = .inl (.inr (.inl 0)) := rfl
  rw [doubleNestedGraphTwoIsoGraphB_def]; simp [← h]
@[simp] theorem doubleNestedGraphTwoIsoGraphB_apply_inr_zero_one (m : ℕ) :
    doubleNestedGraphTwoIsoGraphB m (.inr ⟨0, (1 : Fin 2)⟩) = .inr (.inl 3) := by
  have h : graphBIsoFiveBlock m (.inr (.inl 3)) = .inl (.inr (.inl 1)) := rfl
  rw [doubleNestedGraphTwoIsoGraphB_def]; simp [← h]
@[simp] theorem doubleNestedGraphTwoIsoGraphB_apply_inr_one_zero (m : ℕ) :
    doubleNestedGraphTwoIsoGraphB m (.inr ⟨1, (0 : Fin 2)⟩) = .inr (.inl 0) := by
  have h : graphBIsoFiveBlock m (.inr (.inl 0)) = .inl (.inl 0) := rfl
  rw [doubleNestedGraphTwoIsoGraphB_def]; simp [← h]
@[simp] theorem doubleNestedGraphTwoIsoGraphB_apply_inr_one_one (m : ℕ) :
    doubleNestedGraphTwoIsoGraphB m (.inr ⟨1, (1 : Fin 2)⟩) = .inr (.inl 1) := by
  have h : graphBIsoFiveBlock m (.inr (.inl 1)) = .inl (.inl 1) := rfl
  rw [doubleNestedGraphTwoIsoGraphB_def]; simp [← h]
@[simp] theorem doubleNestedGraphTwoIsoGraphB_symm_apply_inl (m : ℕ) :
    (doubleNestedGraphTwoIsoGraphB m).symm (.inl 0) = .inl ⟨1, (0 : Fin 1)⟩ := by
  rw [doubleNestedGraphTwoIsoGraphB_def]; simp
@[simp] theorem doubleNestedGraphTwoIsoGraphB_symm_apply_inr_inr (m : ℕ) (i : Fin m) :
    (doubleNestedGraphTwoIsoGraphB m).symm (.inr (.inr i)) = .inl ⟨0, i⟩ := by
  rw [doubleNestedGraphTwoIsoGraphB_def]; simp

end HeightTwoIsomorphisms

/-! ### 2. Diophantine Classification and Structural Trichotomy -/

section DiophantineAndTrichotomy

private def induceSupportIsoSelfOfForallAdj {V : Type*} (H : SimpleGraph V)
    (hadj : ∀ v : V, ∃ w : V, H.Adj v w) : H.induce H.support ≃g H where
  toFun x := x.1
  invFun v := ⟨v, (H.mem_support).mpr (hadj v)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma exists_adj_doubleStar (a b : ℕ) (v : Option (Fin a) ⊕ Option (Fin b)) :
    ∃ w, (doubleStar a b).Adj v w :=
  match v with
  | .inl none => ⟨.inr none, by simp⟩
  | .inl (some _) => ⟨.inl none, by simp⟩
  | .inr none => ⟨.inl none, by simp⟩
  | .inr (some _) => ⟨.inr none, by simp⟩

private lemma isoBotIsolated {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nonempty ((⊥ : SimpleGraph {v : V // G.IsIsolated v}) ≃g
      (⊥ : SimpleGraph (Fin {v : V | G.IsIsolated v}.ncard))) := by
  cases nonempty_fintype V
  classical
  have hk : Fintype.card {v : V // G.IsIsolated v} = {v : V | G.IsIsolated v}.ncard := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_coe_set_eq {v : V | G.IsIsolated v}
  exact ⟨{ toEquiv := Fintype.equivFinOfCardEq hk, map_rel_iff' := by simp }⟩

private def botFinCongrIso {k k' : ℕ} (hk : k = k') :
    (⊥ : SimpleGraph (Fin k)) ≃g (⊥ : SimpleGraph (Fin k')) := by
  subst hk
  exact Iso.refl

private def sumBotZeroIso {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : k = 0) :
    G ⊕g (⊥ : SimpleGraph (Fin k)) ≃g G where
  toFun
    | .inl u => u
    | .inr i => (hk ▸ i : Fin 0).elim0
  invFun u := .inl u
  left_inv
    | .inl _ => rfl
    | .inr i => (hk ▸ i : Fin 0).elim0
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with u | i
    · rcases y with v | j
      · exact sum_adj_inl.symm
      · exact (hk ▸ j : Fin 0).elim0
    · exact (hk ▸ i : Fin 0).elim0

private lemma isEmpty_iso_doubleStar_sum_bot_of_pos {V : Type*} (H : SimpleGraph V) (a b : ℕ)
    {k : ℕ} (hk : 1 ≤ k) : IsEmpty (doubleStar a b ≃g (H ⊕g (⊥ : SimpleGraph (Fin k)))) :=
  ⟨fun e ↦ by
    have hno : ∀ w, ¬ (H ⊕g (⊥ : SimpleGraph (Fin k))).Adj (.inr ⟨0, hk⟩) w := fun
      | .inl u, h => not_adj_sum_inl_inr u _ h.symm
      | .inr _, h => sum_adj_inr.mp h
    obtain ⟨y, hy⟩ := exists_adj_doubleStar a b (e.symm (.inr ⟨0, hk⟩))
    have hadj := e.map_adj_iff.mpr hy
    rw [e.apply_symm_apply] at hadj
    exact hno (e y) hadj⟩

private lemma charpoly_bot_fin_local (k : ℕ) :
    ((⊥ : SimpleGraph (Fin k)).adjMatrix ℤ).charpoly = Polynomial.X ^ k := by
  have h0 : (⊥ : SimpleGraph (Fin k)).adjMatrix ℤ = 0 := by ext i j; simp [adjMatrix_apply]
  rw [h0, Matrix.charpoly_zero, Fintype.card_fin]

private lemma areCospectral_doubleStar_graphA_via_schwenk {m : ℕ} (hm : 1 ≤ m) :
    (doubleStar 1 (2 * m)).AreCospectral
      (graphA m ⊕g (⊥ : SimpleGraph (Fin (m - 1)))) := by
  rw [areCospectral_iff_charpoly_int, charpoly_doubleStar, charpoly_adjMatrix_sum,
    charpoly_graphA_via_schwenk, charpoly_bot_fin_local]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left, show 1 + 2 * (1 + r) + 2 = 2 * r + 5 by omega,
    show 1 + 2 * (1 + r) + 1 = 2 * (1 + r) + 2 by omega,
    show 1 + 2 * (1 + r) - 2 = 2 * r + 1 by omega, show 1 + 2 * (1 + r) = 2 * r + 3 by omega,
    show 1 * (2 * (1 + r)) = 2 * (1 + r) by omega, show 1 + r + 4 = r + 5 by omega,
    show 1 + r + 2 = r + 3 by omega]
  simp only [pow_add]; ring

private lemma areCospectral_doubleStar_graphB_via_schwenk {m : ℕ} (hm : 1 ≤ m) :
    (doubleStar 1 (4 * m)).AreCospectral
      (graphB m ⊕g (⊥ : SimpleGraph (Fin (3 * m - 2)))) := by
  rw [areCospectral_iff_charpoly_int, charpoly_doubleStar, charpoly_adjMatrix_sum,
    charpoly_graphB_via_schwenk, charpoly_bot_fin_local]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 3 * (1 + r) - 2 = 3 * r + 1 by omega, show 1 + 4 * (1 + r) + 2 = 4 * r + 7 by omega,
    show 1 + 4 * (1 + r) + 1 = 4 * (1 + r) + 2 by omega,
    show 1 + 4 * (1 + r) - 2 = 4 * r + 3 by omega, show 1 + 4 * (1 + r) = 4 * r + 5 by omega,
    show 1 * (4 * (1 + r)) = 4 * (1 + r) by omega, show 1 + r + 5 = r + 6 by omega,
    show 1 + r + 3 = r + 4 by omega, show 1 + r + 1 = r + 2 by omega]
  simp only [pow_add]; ring

/-- At $n = 3$, the graph $G = P_2(1, 3)$ satisfies $3 \le 3$ and is cospectral to $P_2(1, 3)$,
yet its nontrivial component $G[G.\mathrm{support}] \cong P_2(1, 3)$ is isomorphic to neither
`graphA m` nor `graphB m` for any $2 \le m$. -/
theorem counterexample_thm39 :
    3 ≤ 3 ∧ (doubleStar 1 3).AreCospectral (doubleStar 1 3) ∧
      Nonempty ((doubleStar 1 3).induce (doubleStar 1 3).support ≃g doubleStar 1 3) ∧
      ∀ m : ℕ, 2 ≤ m →
        IsEmpty ((doubleStar 1 3).induce (doubleStar 1 3).support ≃g graphA m) ∧
        IsEmpty ((doubleStar 1 3).induce (doubleStar 1 3).support ≃g graphB m) := by
  let eSelf := induceSupportIsoSelfOfForallAdj (doubleStar 1 3) (exists_adj_doubleStar 1 3)
  refine ⟨le_rfl, AreCospectral.refl _, ⟨eSelf⟩, fun m hm ↦ ⟨⟨fun eA ↦ ?_⟩, ⟨fun eB ↦ ?_⟩⟩⟩
  · let e : doubleStar 1 3 ≃g graphA m := eSelf.symm.trans eA
    have hcard := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hcard
    obtain rfl : m = 2 := by omega
    have hp := congrArg (fun p : ℤ[X] ↦ p.coeff 2) (Iso.charpoly_adjMatrix_eq e ℤ)
    rw [charpoly_doubleStar, charpoly_graphA_via_schwenk] at hp
    norm_num at hp
  · let e : doubleStar 1 3 ≃g graphB m := eSelf.symm.trans eB
    have hcard := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hcard
    omega

/-- For any four-set partition $A, B, C, D$ of the support of $P_2(1, 3)$ with complete bipartite
adjacencies across $(A, B)$, $(B, C)$, and $(C, D)$ and no remaining edges, neither
$(|C|, |D|) = (1, 2)$ nor $(|B|, |D|) = (2, 2)$ can occur. -/
theorem counterexample_thm39_partition
    (A B C D : Set (doubleStar 1 3).support)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty)
    (hABd : Disjoint A B) (hACd : Disjoint A C) (hADd : Disjoint A D)
    (hBCd : Disjoint B C) (hBDd : Disjoint B D) (hCDd : Disjoint C D)
    (huniv : A ∪ B ∪ C ∪ D = Set.univ)
    (hAB : ∀ u ∈ A, ∀ v ∈ B, ((doubleStar 1 3).induce (doubleStar 1 3).support).Adj u v)
    (hBC : ∀ u ∈ B, ∀ v ∈ C, ((doubleStar 1 3).induce (doubleStar 1 3).support).Adj u v)
    (hCD : ∀ u ∈ C, ∀ v ∈ D, ((doubleStar 1 3).induce (doubleStar 1 3).support).Adj u v)
    (hAC : ∀ u ∈ A ∪ C, ∀ v ∈ A ∪ C,
      ¬ ((doubleStar 1 3).induce (doubleStar 1 3).support).Adj u v)
    (hBD : ∀ u ∈ B ∪ D, ∀ v ∈ B ∪ D,
      ¬ ((doubleStar 1 3).induce (doubleStar 1 3).support).Adj u v)
    (hAD : ∀ u ∈ A, ∀ v ∈ D,
      ¬ ((doubleStar 1 3).induce (doubleStar 1 3).support).Adj u v) :
    ¬ (C.ncard = 1 ∧ D.ncard = 2) ∧ ¬ (B.ncard = 2 ∧ D.ncard = 2) := by
  obtain ⟨ha, hb, hc, hd, ⟨e⟩⟩ := nonempty_iso_doubleNestedGraph_of_four_partition
    hA hB hC hD hABd hACd hADd hBCd hBDd hCDd huniv hAB hBC hCD hAC hBD hAD
  let eSelf := induceSupportIsoSelfOfForallAdj (doubleStar 1 3) (exists_adj_doubleStar 1 3)
  have hcard : A.ncard + B.ncard + C.ncard + D.ncard = 6 := by
    have h0 := Fintype.card_congr (eSelf.symm.trans e).toEquiv
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_sigma,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    omega
  have ha_or_hd : A.ncard = 1 ∨ D.ncard = 1 := by
    by_contra hnot
    have ha2 : 2 ≤ A.ncard := by omega
    have hd2 : 2 ≤ D.ncard := by omega
    have hfree := isInducedSubgraphFree_doubleStar_two_two_of_areCospectral_doubleStar_one
      eSelf.areCospectral
    exact not_isInducedSubgraphFree_doubleStar_two_two_doubleNestedGraph_two ha2 hb hc hd2
      ((e.isInducedSubgraphFree_iff_left (doubleStar 2 2)).mp hfree)
  refine ⟨?_, ?_⟩
  · rintro ⟨hc1, hd2⟩
    have ha1 : A.ncard = 1 := by omega
    have hb2 : B.ncard = 2 := by omega
    rw [ha1, hb2, hc1, hd2] at e
    exact (counterexample_thm39.2.2.2 2 le_rfl).1.false
      (e.trans (doubleNestedGraphTwoIsoGraphA 2))
  · rintro ⟨hb2, hd2⟩
    have ha1 : A.ncard = 1 := by omega
    have hc1 : C.ncard = 1 := by omega
    rw [ha1, hb2, hc1, hd2] at e
    have hp := congrArg (fun p : ℤ[X] ↦ p.coeff 2)
      (Iso.charpoly_adjMatrix_eq (eSelf.symm.trans (e.trans (doubleNestedGraphTwoIsoGraphB 1))) ℤ)
    rw [charpoly_doubleStar, charpoly_graphB_via_schwenk] at hp
    norm_num at hp

/-- Whenever $3 \le n$, $1 \le b, c, d$, $b + b c + c d = n + 2$, and $b c d = n$, one has
$2 \le d$. -/
theorem two_le_d_of_doubleStar_one_relations_of_three_le {n b c d : ℕ}
    (hn : 3 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hsum : b + b * c + c * d = n + 2) (hprod : b * c * d = n) :
    2 ≤ d := by
  by_contra hd2
  obtain rfl : d = 1 := by omega
  have hbc : b + c = 2 := by linarith
  obtain ⟨rfl, rfl⟩ : b = 1 ∧ c = 1 := by omega
  omega

/-- Complete resolution of the Diophantine system $b + b c + c d = n + 2$, $b c d = n$ for
positive integers $1 \le b, c, d$ (corresponding to $a = 1$). -/
theorem eq_params_of_doubleStar_one_relations_of_a_eq_one {n b c d : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hsum : b + b * c + c * d = n + 2) (hprod : b * c * d = n) :
    (b = 1 ∧ c = 1 ∧ d = n) ∨
      (c = 1 ∧ d = 2 ∧ 2 ≤ b ∧ n = 2 * b) ∨
      (b = 2 ∧ d = 2 ∧ 2 ≤ c ∧ n = 4 * c) := by
  rcases eq_or_ne d 1 with rfl | hd_ne
  · have hbc : b + c = 2 := by linarith
    obtain ⟨rfl, rfl⟩ : b = 1 ∧ c = 1 := by omega
    exact Or.inl ⟨rfl, rfl, by omega⟩
  · have hd2 : 2 ≤ d := by omega
    rcases lt_trichotomy b 2 with hb1 | rfl | hb3
    · obtain rfl : b = 1 := by omega
      obtain rfl : c = 1 := by linarith
      exact Or.inl ⟨rfl, rfl, by omega⟩
    · have hcd : c * d = 2 * c := by linarith
      obtain rfl : d = 2 := by nlinarith
      rcases eq_or_ne c 1 with rfl | hc_ne
      · exact Or.inr (Or.inl ⟨rfl, rfl, le_rfl, by omega⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, by omega, by omega⟩)
    · have hb3' : 3 ≤ b := by omega
      have hid : (c : ℤ) * ((d : ℤ) - 2) * ((b : ℤ) - 1) +
          ((c : ℤ) - 1) * ((b : ℤ) - 2) = 0 := by zify at hsum hprod; linarith
      have hterm1 : 0 ≤ (c : ℤ) * ((d : ℤ) - 2) * ((b : ℤ) - 1) := by
        zify at hc hd2 hb3'; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      obtain rfl : c = 1 := by zify at hc hb3' ⊢; nlinarith
      obtain rfl : d = 2 := by nlinarith
      exact Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega⟩)

/-- For any finite simple graph `G` cospectral to $P_2(1, n)$ whose support induces
`doubleNestedGraph ![c, a] ![b, d]` with $1 \le a, b, c, d$, one of the outer parameters $a$ or
$d$ equals `1`. -/
theorem eq_one_or_eq_one_of_areCospectral_doubleStar_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n a b c d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : G.AreCospectral (doubleStar 1 n))
    (eSup : G.induce G.support ≃g doubleNestedGraph ![c, a] ![b, d]) :
    a = 1 ∨ d = 1 := by
  by_contra hnot
  have ha2 : 2 ≤ a := by omega
  have hd2 : 2 ≤ d := by omega
  have hfree := isInducedSubgraphFree_doubleStar_two_two_of_areCospectral_doubleStar_one h
  have hfreeSup : (G.induce G.support).IsInducedSubgraphFree (doubleStar 2 2) := by
    rw [isInducedSubgraphFree_iff] at hfree ⊢
    exact ⟨fun f ↦ hfree.false ((Embedding.induce G.support).comp f)⟩
  exact not_isInducedSubgraphFree_doubleStar_two_two_doubleNestedGraph_two ha2 hb hc hd2
    ((eSup.isInducedSubgraphFree_iff_left (doubleStar 2 2)).mp hfreeSup)

private lemma trichotomy_of_iso_doubleNestedGraph_two_of_a_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n b c d : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : G.AreCospectral (doubleStar 1 n))
    (eSup : G.induce G.support ≃g doubleNestedGraph ![c, 1] ![b, d]) :
    (Nonempty (G.induce G.support ≃g doubleStar 1 n) ∧ Nonempty (G ≃g doubleStar 1 n)) ∨
      (∃ m : ℕ, 2 ≤ m ∧ n = 2 * m ∧ Nonempty (G.induce G.support ≃g graphA m) ∧
        Nonempty (G ≃g graphA m ⊕g (⊥ : SimpleGraph (Fin (m - 1))))) ∨
      (∃ m : ℕ, 2 ≤ m ∧ n = 4 * m ∧ Nonempty (G.induce G.support ≃g graphB m) ∧
        Nonempty (G ≃g graphB m ⊕g (⊥ : SimpleGraph (Fin (3 * m - 2))))) := by
  obtain ⟨eBot⟩ := isoBotIsolated G
  set k := {v : V | G.IsIsolated v}.ncard
  let eAll : G ≃g doubleNestedGraph ![c, 1] ![b, d] ⊕g (⊥ : SimpleGraph (Fin k)) :=
    (isoSupportSumBot G).trans (Iso.sumCongr eSup eBot)
  have hcos : (doubleStar 1 n).AreCospectral
      (doubleNestedGraph ![c, 1] ![b, d] ⊕g (⊥ : SimpleGraph (Fin k))) :=
    h.symm.trans eAll.areCospectral
  obtain ⟨hcard, hsum, hprod, _⟩ :=
    coeff_relations_and_charpoly_via_sachs (R := ℤ) le_rfl hb hc hd hcos
  rw [one_mul] at hsum hprod
  rcases eq_params_of_doubleStar_one_relations_of_a_eq_one hb hc hd hsum hprod with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hb2, hn_eq⟩ | ⟨rfl, rfl, hc2, hn_eq⟩
  · have hk0 : k = 0 := by omega
    exact Or.inl ⟨⟨eSup.trans (doubleNestedGraphTwoIsoDoubleStarOne d)⟩,
      ⟨eAll.trans ((Iso.sumCongr (doubleNestedGraphTwoIsoDoubleStarOne d) Iso.refl).trans
        (sumBotZeroIso (doubleStar 1 d) hk0))⟩⟩
  · have hk : k = b - 1 := by omega
    exact Or.inr (Or.inl ⟨b, hb2, hn_eq, ⟨eSup.trans (doubleNestedGraphTwoIsoGraphA b)⟩,
      ⟨eAll.trans (Iso.sumCongr (doubleNestedGraphTwoIsoGraphA b) (botFinCongrIso hk))⟩⟩)
  · have hk : k = 3 * c - 2 := by omega
    exact Or.inr (Or.inr ⟨c, hc2, hn_eq, ⟨eSup.trans (doubleNestedGraphTwoIsoGraphB c)⟩,
      ⟨eAll.trans (Iso.sumCongr (doubleNestedGraphTwoIsoGraphB c) (botFinCongrIso hk))⟩⟩)

/-- Full structural trichotomy for every finite simple graph `G` cospectral to $P_2(1, n)$ with
$1 \le n$: either `G` is isomorphic to $P_2(1, n)$, or $n = 2m$ ($2 \le m$) and
$G \cong A_m + (m - 1) K_1$, or $n = 4m$ ($2 \le m$) and $G \cong B_m + (3m - 2) K_1$. -/
theorem induce_support_trichotomy_of_areCospectral_doubleStar_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n)
    (h : G.AreCospectral (doubleStar 1 n)) :
    (Nonempty (G.induce G.support ≃g doubleStar 1 n) ∧ Nonempty (G ≃g doubleStar 1 n)) ∨
      (∃ m : ℕ, 2 ≤ m ∧ n = 2 * m ∧ Nonempty (G.induce G.support ≃g graphA m) ∧
        Nonempty (G ≃g graphA m ⊕g (⊥ : SimpleGraph (Fin (m - 1))))) ∨
      (∃ m : ℕ, 2 ≤ m ∧ n = 4 * m ∧ Nonempty (G.induce G.support ≃g graphB m) ∧
        Nonempty (G ≃g graphB m ⊕g (⊥ : SimpleGraph (Fin (3 * m - 2))))) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, ⟨eSup⟩⟩ :=
    exists_iso_doubleNestedGraph_two_induce_support_of_areCospectral_doubleStar_one hn h
  rcases eq_one_or_eq_one_of_areCospectral_doubleStar_one ha hb hc hd h eSup with rfl | rfl
  · exact trichotomy_of_iso_doubleNestedGraph_two_of_a_eq_one hb hc hd h eSup
  · exact trichotomy_of_iso_doubleNestedGraph_two_of_a_eq_one hc hb ha h
      (eSup.trans (doubleNestedGraphTwoRevIso a b c 1))

/-- Structural classification of every finite simple graph `G` cospectral to $P_2(1, n)$ and not
isomorphic to $P_2(1, n)$: there exists $2 \le m$ such that either $n = 2m$ and
$G \cong A_m + (m - 1) K_1$ (with nontrivial component $A_m$), or $n = 4m$ and
$G \cong B_m + (3m - 2) K_1$ (with nontrivial component $B_m$). -/
theorem restructure_of_areCospectral_doubleStar_one_of_isEmpty_iso {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (h : G.AreCospectral (doubleStar 1 n)) (hni : IsEmpty (G ≃g doubleStar 1 n)) :
    ∃ m : ℕ, 2 ≤ m ∧
      ((n = 2 * m ∧ Nonempty (G.induce G.support ≃g graphA m) ∧
          Nonempty (G ≃g graphA m ⊕g (⊥ : SimpleGraph (Fin (m - 1))))) ∨
        (n = 4 * m ∧ Nonempty (G.induce G.support ≃g graphB m) ∧
          Nonempty (G ≃g graphB m ⊕g (⊥ : SimpleGraph (Fin (3 * m - 2)))))) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain ⟨e⟩ := isDeterminedBySpectrum_doubleStar_one_zero.nonempty_iso h.symm
    exact False.elim (hni.false e.symm)
  · rcases induce_support_trichotomy_of_areCospectral_doubleStar_one (Nat.pos_of_ne_zero hn0) h with
      ⟨_, ⟨e⟩⟩ | ⟨m, hm2, hn2m, hSup, hG⟩ | ⟨m, hm2, hn4m, hSup, hG⟩
    · exact False.elim (hni.false e)
    · exact ⟨m, hm2, Or.inl ⟨hn2m, hSup, hG⟩⟩
    · exact ⟨m, hm2, Or.inr ⟨hn4m, hSup, hG⟩⟩

/-- Complete characterization of all finite simple graphs cospectral to $P_2(1, n)$ for every
$n \in \mathbb{N}$: `G` is cospectral to `doubleStar 1 n` if and only if `G` is isomorphic to
`doubleStar 1 n`, to `graphA m ⊕g ⊥` with $2 \le m$ and $n = 2m$, or to `graphB m ⊕g ⊥` with
$2 \le m$ and $n = 4m$. -/
theorem areCospectral_doubleStar_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    G.AreCospectral (doubleStar 1 n) ↔
      Nonempty (G ≃g doubleStar 1 n) ∨
        (∃ m : ℕ, 2 ≤ m ∧ n = 2 * m ∧
          Nonempty (G ≃g graphA m ⊕g (⊥ : SimpleGraph (Fin (m - 1))))) ∨
        (∃ m : ℕ, 2 ≤ m ∧ n = 4 * m ∧
          Nonempty (G ≃g graphB m ⊕g (⊥ : SimpleGraph (Fin (3 * m - 2))))) := by
  constructor
  · intro h
    by_cases hIso : Nonempty (G ≃g doubleStar 1 n)
    · exact Or.inl hIso
    · rw [not_nonempty_iff] at hIso
      obtain ⟨m, hm2, ⟨hn2m, _, hG⟩ | ⟨hn4m, _, hG⟩⟩ :=
        restructure_of_areCospectral_doubleStar_one_of_isEmpty_iso h hIso
      · exact Or.inr (Or.inl ⟨m, hm2, hn2m, hG⟩)
      · exact Or.inr (Or.inr ⟨m, hm2, hn4m, hG⟩)
  · rintro (hIso | ⟨m, hm2, rfl, ⟨e⟩⟩ | ⟨m, hm2, rfl, ⟨e⟩⟩)
    · obtain ⟨e⟩ := hIso
      exact e.areCospectral
    · exact e.areCospectral.trans
        (areCospectral_doubleStar_graphA_via_schwenk (by omega)).symm
    · exact e.areCospectral.trans
        (areCospectral_doubleStar_graphB_via_schwenk (by omega)).symm

end DiophantineAndTrichotomy

/-! ### 3. Parity Necessary Condition for Cospectral Mates -/

section ParityCondition

/-- If there exists a finite simple graph `G` cospectral to $P_2(1, n)$ and not isomorphic to
$P_2(1, n)$, then $4 \le n$ and $n$ is even. -/
theorem four_le_and_even_of_areCospectral_doubleStar_one_of_isEmpty_iso {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (h : G.AreCospectral (doubleStar 1 n)) (hni : IsEmpty (G ≃g doubleStar 1 n)) :
    4 ≤ n ∧ Even n := by
  obtain ⟨m, hm2, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ :=
    restructure_of_areCospectral_doubleStar_one_of_isEmpty_iso h hni
  · exact ⟨by omega, ⟨m, by omega⟩⟩
  · exact ⟨by omega, ⟨2 * m, by omega⟩⟩

/-- If a finite simple graph `G` is cospectral to $P_2(1, n)$ and not isomorphic to $P_2(1, n)$,
then $n$ is even. -/
theorem even_of_areCospectral_doubleStar_one_of_isEmpty_iso {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (h : G.AreCospectral (doubleStar 1 n)) (hni : IsEmpty (G ≃g doubleStar 1 n)) :
    Even n :=
  (four_le_and_even_of_areCospectral_doubleStar_one_of_isEmpty_iso h hni).2

/-- Symmetric orientation of `even_of_areCospectral_doubleStar_one_of_isEmpty_iso`: if $P_2(1, n)$
is cospectral to `G` and not isomorphic to `G`, then $n$ is even. -/
theorem even_of_doubleStar_one_areCospectral_of_isEmpty_iso {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (h : (doubleStar 1 n).AreCospectral G) (hni : IsEmpty (doubleStar 1 n ≃g G)) :
    Even n :=
  even_of_areCospectral_doubleStar_one_of_isEmpty_iso h.symm ⟨fun e ↦ hni.false e.symm⟩

end ParityCondition

/-! ### 4. Complete Characterization of Cospectral Mates of $P_2(1, n)$ -/

section MateClassification

/-- Whenever $n = 4$ or ($n \equiv 2 \pmod 4$ and $n \neq 2$), the graph
$A_{n/2} + (n/2 - 1) K_1$ is the unique finite simple graph (up to isomorphism) cospectral to
$P_2(1, n)$ and not isomorphic to $P_2(1, n)$. -/
theorem unique_mate_doubleStar_one {n : ℕ} (hn : n = 4 ∨ (n % 4 = 2 ∧ n ≠ 2)) :
    (doubleStar 1 n).AreCospectral (graphA (n / 2) ⊕g (⊥ : SimpleGraph (Fin (n / 2 - 1)))) ∧
      IsEmpty (doubleStar 1 n ≃g (graphA (n / 2) ⊕g (⊥ : SimpleGraph (Fin (n / 2 - 1))))) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.AreCospectral (doubleStar 1 n) → IsEmpty (G ≃g doubleStar 1 n) →
          Nonempty (G ≃g (graphA (n / 2) ⊕g (⊥ : SimpleGraph (Fin (n / 2 - 1))))) := by
  rcases (⟨n / 2, by omega, by omega⟩ : ∃ k : ℕ, 2 ≤ k ∧ n = 2 * k) with ⟨k, hk2, rfl⟩
  have hdiv2 : 2 * k / 2 = k := by omega
  rw [hdiv2]
  refine ⟨areCospectral_doubleStar_one_even_graphA_sum_bot (by omega),
    isEmpty_iso_doubleStar_sum_bot_of_pos _ 1 (2 * k) (by omega), fun G _ hcos hni ↦ ?_⟩
  obtain ⟨m, hm2, ⟨hn2m, _, hG⟩ | ⟨hn4m, _, _⟩⟩ :=
    restructure_of_areCospectral_doubleStar_one_of_isEmpty_iso hcos hni
  · obtain rfl : k = m := by omega
    exact hG
  · omega

/-- At $k = 2$ ($P_2(1, 2k) = P_2(1, 4)$), $1 < 2$ and `Even 2` hold, yet any two finite simple
graphs cospectral to $P_2(1, 4)$ and not isomorphic to $P_2(1, 4)$ are isomorphic to each other. -/
theorem counterexample_thm24_k_eq_two :
    (1 < (2 : ℕ) ∧ Even (2 : ℕ)) ∧
      ∀ {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
        (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
        (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj],
        G₁.AreCospectral (doubleStar 1 (2 * 2)) → IsEmpty (G₁ ≃g doubleStar 1 (2 * 2)) →
        G₂.AreCospectral (doubleStar 1 (2 * 2)) → IsEmpty (G₂ ≃g doubleStar 1 (2 * 2)) →
        Nonempty (G₁ ≃g G₂) := by
  refine ⟨⟨by omega, ⟨1, rfl⟩⟩, fun G₁ _ G₂ _ hcos₁ hni₁ hcos₂ hni₂ ↦ ?_⟩
  obtain ⟨e₁⟩ := (unique_mate_doubleStar_one (n := 2 * 2) (Or.inl rfl)).2.2 G₁ hcos₁ hni₁
  obtain ⟨e₂⟩ := (unique_mate_doubleStar_one (n := 2 * 2) (Or.inl rfl)).2.2 G₂ hcos₂ hni₂
  exact ⟨e₁.trans e₂.symm⟩

/-- Whenever $n \equiv 0 \pmod 4$ and $n \notin \{0, 4\}$, the graphs
$A_{n/2} + (n/2 - 1) K_1$ and $B_{n/4} + (3(n/4) - 2) K_1$ are two pairwise nonisomorphic
cospectral mates of $P_2(1, n)$, and every finite simple graph cospectral to $P_2(1, n)$ and not
isomorphic to $P_2(1, n)$ is isomorphic to one of them. -/
theorem two_mates_doubleStar_one {n : ℕ} (hn : n % 4 = 0 ∧ n ≠ 0 ∧ n ≠ 4) :
    ((doubleStar 1 n).AreCospectral
        (graphA (n / 2) ⊕g (⊥ : SimpleGraph (Fin (n / 2 - 1)))) ∧
      (doubleStar 1 n).AreCospectral
        (graphB (n / 4) ⊕g (⊥ : SimpleGraph (Fin (3 * (n / 4) - 2))))) ∧
    (IsEmpty (doubleStar 1 n ≃g
        (graphA (n / 2) ⊕g (⊥ : SimpleGraph (Fin (n / 2 - 1))))) ∧
      IsEmpty (doubleStar 1 n ≃g
        (graphB (n / 4) ⊕g (⊥ : SimpleGraph (Fin (3 * (n / 4) - 2))))) ∧
      IsEmpty ((graphA (n / 2) ⊕g (⊥ : SimpleGraph (Fin (n / 2 - 1)))) ≃g
        (graphB (n / 4) ⊕g (⊥ : SimpleGraph (Fin (3 * (n / 4) - 2)))))) ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.AreCospectral (doubleStar 1 n) → IsEmpty (G ≃g doubleStar 1 n) →
        Nonempty (G ≃g (graphA (n / 2) ⊕g (⊥ : SimpleGraph (Fin (n / 2 - 1))))) ∨
          Nonempty (G ≃g (graphB (n / 4) ⊕g (⊥ : SimpleGraph (Fin (3 * (n / 4) - 2))))) := by
  rcases (⟨n / 4, by omega, by omega⟩ : ∃ q : ℕ, 2 ≤ q ∧ n = 4 * q) with ⟨q, hq2, rfl⟩
  have hdiv2 : 4 * q / 2 = 2 * q := by omega
  have hdiv4 : 4 * q / 4 = q := by omega
  rw [hdiv2, hdiv4]
  have hmates := exists_two_mates_doubleStar_one_even_of_two_lt (k := 2 * q) (by omega)
    ⟨q, by omega⟩
  have hq_half : 2 * q / 2 = q := by omega
  have hmul : 2 * (2 * q) = 4 * q := by omega
  rw [hq_half, hmul] at hmates
  rcases hmates with ⟨hcosA, hcosB, hniA, hniB, hniAB⟩
  refine ⟨⟨hcosA, hcosB⟩, ⟨hniA, hniB, hniAB⟩, fun G _ hcos hni ↦ ?_⟩
  obtain ⟨m, hm2, ⟨hn2m, _, hGA⟩ | ⟨hn4m, _, hGB⟩⟩ :=
    restructure_of_areCospectral_doubleStar_one_of_isEmpty_iso hcos hni
  · obtain rfl : 2 * q = m := by omega
    exact Or.inl hGA
  · obtain rfl : q = m := by omega
    exact Or.inr hGB

end MateClassification

/-! ### 5. Spectral Determination of $P_2(1, n)$ and Small Witnesses -/

section SpectralDetermination

/-- At $n = 0$, the double star $P_2(1, 0) \cong K_{1, 2}$ is determined by its spectrum, whereas
`Odd 0 ∨ 0 = 2` is false. -/
theorem counterexample_thm311_zero :
    (doubleStar 1 0).IsDeterminedBySpectrum ∧ ¬ (Odd 0 ∨ 0 = 2) :=
  ⟨isDeterminedBySpectrum_doubleStar_one_zero, fun h ↦ by rcases h with ⟨k, hk⟩ | h <;> omega⟩

/-- For every odd natural number $n$, the double star $P_2(1, n)$ is determined by its adjacency
spectrum. -/
theorem isDeterminedBySpectrum_doubleStar_one_of_odd {n : ℕ} (hodd : Odd n) :
    (doubleStar 1 n).IsDeterminedBySpectrum := by
  rw [isDeterminedBySpectrum_def]
  intro m H _ hcos
  by_contra hni
  rw [not_nonempty_iff] at hni
  exact (Nat.not_even_iff_odd.mpr hodd)
    (even_of_doubleStar_one_areCospectral_of_isEmpty_iso hcos hni)

/-- For every $n \ge 1$, the double star $P_2(1, n)$ is determined by its spectrum if and only if
$n$ is odd or $n = 2$. -/
theorem isDeterminedBySpectrum_doubleStar_one_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (doubleStar 1 n).IsDeterminedBySpectrum ↔ Odd n ∨ n = 2 := by
  constructor
  · intro hds
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases eq_or_ne k 1 with rfl | hk1
      · exact Or.inr rfl
      · exact False.elim
          (not_isDeterminedBySpectrum_doubleStar_one_even (by omega : 1 < k) hds)
    · exact Or.inl ⟨k, rfl⟩
  · rintro (hodd | rfl)
    · exact isDeterminedBySpectrum_doubleStar_one_of_odd hodd
    · exact isDeterminedBySpectrum_doubleStar_one_two

/-- Unconditional spectral determination criterion for $P_2(1, n)$ across all $n \in \mathbb{N}$:
`doubleStar 1 n` is determined by its spectrum if and only if $n$ is odd, $n = 0$, or $n = 2$. -/
theorem isDeterminedBySpectrum_doubleStar_one_iff (n : ℕ) :
    (doubleStar 1 n).IsDeterminedBySpectrum ↔ Odd n ∨ n = 0 ∨ n = 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact iff_of_true isDeterminedBySpectrum_doubleStar_one_zero (Or.inr (Or.inl rfl))
  · rw [isDeterminedBySpectrum_doubleStar_one_iff_of_one_le (Nat.pos_of_ne_zero hn0)]
    exact ⟨fun | .inl h => .inl h | .inr h => .inr (.inr h),
      fun | .inl h => .inl h | .inr (.inl h) => absurd h hn0 | .inr (.inr h) => .inr h⟩

/-- Exhaustive modulo-`4` trichotomy for all $n \in \mathbb{N}$: either $n = 4$ or
($n \equiv 2 \pmod 4$ and $n \neq 2$) with a unique cospectral mate, or
($n \equiv 0 \pmod 4$ and $n \notin \{0, 4\}$) with exact two cospectral mates, or $P_2(1, n)$ is
determined by its spectrum. -/
theorem mate_count_trichotomy_doubleStar_one (n : ℕ) :
    (n = 4 ∨ (n % 4 = 2 ∧ n ≠ 2)) ∨
      (n % 4 = 0 ∧ n ≠ 0 ∧ n ≠ 4) ∨
      (doubleStar 1 n).IsDeterminedBySpectrum := by
  rw [isDeterminedBySpectrum_doubleStar_one_iff]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · by_cases hk0 : k = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · by_cases hk1 : k = 1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
      · by_cases hk2 : k = 2
        · exact Or.inl (Or.inl (by omega))
        · rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
          · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
          · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))

/-- The $6$-vertex double star $P_2(1, 3)$ is determined by its adjacency spectrum. -/
theorem isDeterminedBySpectrum_doubleStar_one_three :
    (doubleStar 1 3).IsDeterminedBySpectrum :=
  isDeterminedBySpectrum_doubleStar_one_of_odd ⟨1, rfl⟩

/-- The $8$-vertex double star $P_2(1, 5)$ is determined by its adjacency spectrum. -/
theorem isDeterminedBySpectrum_doubleStar_one_five :
    (doubleStar 1 5).IsDeterminedBySpectrum :=
  isDeterminedBySpectrum_doubleStar_one_of_odd ⟨2, rfl⟩

/-- The $10$-vertex double star $P_2(1, 7)$ is determined by its adjacency spectrum. -/
theorem isDeterminedBySpectrum_doubleStar_one_seven :
    (doubleStar 1 7).IsDeterminedBySpectrum :=
  isDeterminedBySpectrum_doubleStar_one_of_odd ⟨3, rfl⟩

/-- The $12$-vertex double star $P_2(1, 9)$ is determined by its adjacency spectrum. -/
theorem isDeterminedBySpectrum_doubleStar_one_nine :
    (doubleStar 1 9).IsDeterminedBySpectrum :=
  isDeterminedBySpectrum_doubleStar_one_of_odd ⟨4, rfl⟩

end SpectralDetermination

/-! ### 6. Section 1 Boundary and Convention Witnesses -/

section SectionOneErrata

/-- At $n = 0$, the star $P_2(0, 0) \cong K_2$ is determined by its adjacency spectrum, whereas
`Nat.Prime (0 + 1)` is false. -/
theorem counterexample_sec1_doubleStar_zero_zero :
    (doubleStar 0 0).IsDeterminedBySpectrum ∧ ¬ Nat.Prime (0 + 1) :=
  ⟨(isDeterminedBySpectrum_doubleStar_zero_iff 0).mpr (Or.inl rfl), Nat.not_prime_one⟩

/-- For the $5$-vertex double star $P_2(1, 2)$, the alternating polynomial $\det(A(G) - X \cdot I)$
equals the negative of the monic characteristic polynomial $\det(X \cdot I - A(G))$ and therefore
differs from the monic characteristic polynomial used in the explicit spectral formulas. -/
theorem counterexample_sec1_charpoly_sign :
    ((doubleStar 1 2).adjMatrix ℤ[X] -
      (Polynomial.X : ℤ[X]) • (1 : Matrix (Option (Fin 1) ⊕ Option (Fin 2))
        (Option (Fin 1) ⊕ Option (Fin 2)) ℤ[X])).det =
      -((doubleStar 1 2).adjMatrix ℤ).charpoly ∧
    ((doubleStar 1 2).adjMatrix ℤ[X] -
      (Polynomial.X : ℤ[X]) • (1 : Matrix (Option (Fin 1) ⊕ Option (Fin 2))
        (Option (Fin 1) ⊕ Option (Fin 2)) ℤ[X])).det ≠
      ((doubleStar 1 2).adjMatrix ℤ).charpoly := by
  have hmap : (doubleStar 1 2).adjMatrix ℤ[X] =
      ((doubleStar 1 2).adjMatrix ℤ).map Polynomial.C := by
    ext i j; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
  have hneg : ((doubleStar 1 2).adjMatrix ℤ[X] -
      (Polynomial.X : ℤ[X]) • (1 : Matrix (Option (Fin 1) ⊕ Option (Fin 2))
        (Option (Fin 1) ⊕ Option (Fin 2)) ℤ[X])) =
      -((doubleStar 1 2).adjMatrix ℤ).charmatrix := by
    rw [hmap, Matrix.charmatrix, Matrix.scalar_apply]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hdet : ((doubleStar 1 2).adjMatrix ℤ[X] -
      (Polynomial.X : ℤ[X]) • (1 : Matrix (Option (Fin 1) ⊕ Option (Fin 2))
        (Option (Fin 1) ⊕ Option (Fin 2)) ℤ[X])).det =
      -((doubleStar 1 2).adjMatrix ℤ).charpoly := by
    rw [hneg, Matrix.det_neg, Matrix.charpoly]
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    norm_num
  refine ⟨hdet, fun heq ↦ ?_⟩
  rw [hdet] at heq
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 5) heq
  rw [charpoly_doubleStar] at hc
  norm_num [Polynomial.coeff_X_of_ne_one (by decide : (5 : ℕ) ≠ 1)] at hc

end SectionOneErrata

end Papers.arxiv_2506_06934
