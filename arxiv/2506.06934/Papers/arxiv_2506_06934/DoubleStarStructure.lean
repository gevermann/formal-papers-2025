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

public import Papers.arxiv_2506_06934.ForbiddenSubgraphs
public import Papers.arxiv_2506_06934.NonDSDoubleStars

/-!
# Structural Characterization of Graphs Cospectral to the Double Star $P_2(1, n)$

This module formalizes the eigenvalue bounds, forbidden induced subgraphs, four-part chain-graph
structure, diameter calculation, and rank-`4` characteristic polynomial for simple graphs cospectral
to the double star $P_2(1, n)$ (`SimpleGraph.doubleStar 1 n`) under standard Lean axioms:

1. **Second and third eigenvalues of $P_2(1, n)$**: simplified radical formula for
   `doubleStarEig2 1 n`, strict monotonicity in `n`, strict upper bound `doubleStarEig2 1 n < 1`,
   and the sorted-eigenvalue bounds `G.adjEigenvalues 1 < 1` and `G.adjEigenvalues 2 ≤ 0` for every
   finite simple graph `G` cospectral to `doubleStar 1 n`.
2. **Forbidden induced subgraphs**: every finite simple graph cospectral to `doubleStar 1 n` is
   induced-free of `twoK2Graph`, `graphR`, and `doubleStar 2 2`.
3. **Structure of graphs cospectral to $P_2(1, n)$**: every finite simple graph `G` cospectral to
   `doubleStar 1 n` is a chain graph with connected support; whenever `1 ≤ n`, its nontrivial
   component `G.induce G.support` is isomorphic to `doubleNestedGraph ![c, a] ![b, d]` with
   `1 ≤ a, b, c, d`, has diameter `3`, yields `G ≃g doubleNestedGraph ![c, a] ![b, d] ⊕g ⊥`, and
   partitions `G.support` into four nonempty pairwise disjoint sets `A, B, C, D` with `G[A ∪ B]`,
   `G[B ∪ C]`, and `G[C ∪ D]` complete bipartite and no remaining edges.
4. **Characteristic polynomial of height-`2` double nested graphs**: explicit isomorphism
   `doubleNestedGraph ![c, a] ![b, d] ≃g fiveBlockGraph a b c d 0`, factored and expanded
   characteristic polynomials over any commutative ring `R`, and the vertex-, edge-, and
   fourth-coefficient Diophantine identities for cospectrality with `doubleStar 1 n`.

## Main declarations

- **Eigenvalues**: `doubleStarEig2_one_eq`, `counterexample_lemma33_formula`,
  `doubleStarEig2_one_strictMono`, `doubleStarEig2_one_lt_one`,
  `adjEigenvalues_one_lt_one_of_areCospectral_doubleStar_one`,
  `adjEigenvalues_two_nonpos_of_areCospectral_doubleStar_one`.
- **Forbidden subgraphs**: `isInducedSubgraphFree_twoK2Graph_of_areCospectral_doubleStar_one`,
  `isInducedSubgraphFree_graphR_of_areCospectral_doubleStar_one`,
  `isInducedSubgraphFree_doubleStar_two_two_of_areCospectral_doubleStar_one`,
  `isInducedSubgraphFree_forbidden_of_areCospectral_doubleStar_one`.
- **Structure & diameter**: `isChainGraph_of_areCospectral_doubleStar_one`,
  `connected_induce_support_of_areCospectral_doubleStar_one`,
  `exists_iso_doubleNestedGraph_two_induce_support_of_areCospectral_doubleStar_one`,
  `exists_iso_doubleNestedGraph_two_sum_bot_of_areCospectral_doubleStar_one`,
  `diam_doubleNestedGraph_two_eq_three`,
  `diam_induce_support_eq_three_of_areCospectral_doubleStar_one`,
  `exists_four_partition_of_areCospectral_doubleStar_one`.
- **Height-`2` charpoly**: `doubleNestedGraphTwoIsoFiveBlock`,
  `charpoly_doubleNestedGraph_two_factored`, `charpoly_doubleNestedGraph_two`,
  `nonempty_iso_doubleNestedGraph_of_four_partition`, `charpoly_of_four_partition`,
  `coeff_relations_of_areCospectral_doubleStar_one_doubleNestedGraph_two`.

## Source correspondence

Corresponds to `double_star_DS.tex`
(`arXiv:2506.06934v1`, Section 3):
- `\label{thm: lambda2 less 1}` (Lemma 3.3): `doubleStarEig2_one_eq`,
  `counterexample_lemma33_formula`, `doubleStarEig2_one_strictMono`, `doubleStarEig2_one_lt_one`,
  `adjEigenvalues_one_lt_one_of_areCospectral_doubleStar_one`,
  `adjEigenvalues_two_nonpos_of_areCospectral_doubleStar_one`.
- `\label{cor: forbidden subgraphs}` (Corollary 3.4):
  `isInducedSubgraphFree_twoK2Graph_of_areCospectral_doubleStar_one`,
  `isInducedSubgraphFree_graphR_of_areCospectral_doubleStar_one`,
  `isInducedSubgraphFree_doubleStar_two_two_of_areCospectral_doubleStar_one`,
  `isInducedSubgraphFree_forbidden_of_areCospectral_doubleStar_one`.
- `\label{thm: structure}` & `\label{fig: structure}` (Theorem 3.6 and Figure 3.3, generalized from
  $n \ge 3$ to all $n \ge 1$): `isChainGraph_of_areCospectral_doubleStar_one`,
  `connected_induce_support_of_areCospectral_doubleStar_one`,
  `exists_iso_doubleNestedGraph_two_induce_support_of_areCospectral_doubleStar_one`,
  `exists_iso_doubleNestedGraph_two_sum_bot_of_areCospectral_doubleStar_one`,
  `diam_doubleNestedGraph_two_eq_three`,
  `diam_induce_support_eq_three_of_areCospectral_doubleStar_one`,
  `exists_four_partition_of_areCospectral_doubleStar_one`.
- `\label{lem: char poly complete minus edge}` (Lemma 3.8): `doubleNestedGraphTwoIsoFiveBlock`,
  `charpoly_doubleNestedGraph_two_factored`, `charpoly_doubleNestedGraph_two`,
  `nonempty_iso_doubleNestedGraph_of_four_partition`, `charpoly_of_four_partition`,
  `coeff_relations_of_areCospectral_doubleStar_one_doubleNestedGraph_two`.

## Formalization Notes

In the proof of `\label{thm: lambda2 less 1}` (Lemma 3.3, `double_star_DS.tex` line 305,
`arXiv:2506.06934v1`), the displayed formula for the second largest eigenvalue of $P_2(1, n)$ reads
$\sqrt{(n + 1 - \sqrt{n^2 + 4}) / 2}$, where $n + 1$ is a typographical slip for $n + 2$
(matching `doubleStarEig2 1 n` from Theorem 2.1). At $n = 1$ the printed radicand
$(1 + 1 - \sqrt{1^2 + 4}) / 2 = (2 - \sqrt{5}) / 2$ is negative (`counterexample_lemma33_formula`);
the lemma's conclusion $\lambda_2 < 1$ holds as stated using $(n + 2 - \sqrt{n^2 + 4}) / 2$.
-/

public section

namespace Papers.arxiv_2506_06934

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Second and Third Eigenvalue Bounds for $P_2(1, n)$ -/

section SecondEigenvalue

/-- Closed-form expression for the second nonnegative eigenvalue of $P_2(1, n)$:
$\lambda_2(P_2(1, n)) = \sqrt{(n + 2 - \sqrt{n^2 + 4}) / 2}$. -/
theorem doubleStarEig2_one_eq (n : ℕ) :
    doubleStarEig2 1 n = Real.sqrt (((n : ℝ) + 2 - Real.sqrt ((n : ℝ) ^ 2 + 4)) / 2) := by
  rw [doubleStarEig2_def]; congr 1
  have h1 : (1 : ℝ) + (n : ℝ) + 1 = (n : ℝ) + 2 := by ring
  have h2 : ((1 : ℝ) - (n : ℝ)) ^ 2 + 2 * ((1 : ℝ) + (n : ℝ)) + 1 = (n : ℝ) ^ 2 + 4 := by ring
  push_cast; rw [h1, h2]

/-- At $n = 1$, replacing $n + 2$ by $n + 1$ in the radicand of $\lambda_2(P_2(1, n))$ yields a
strictly negative quantity $(2 - \sqrt{5}) / 2 < 0$. -/
theorem counterexample_lemma33_formula :
    ((1 : ℝ) + 1 - Real.sqrt ((1 : ℝ) ^ 2 + 4)) / 2 < 0 := by
  have h : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [show (1 : ℝ) ^ 2 + 4 = 5 by norm_num]; linarith

private lemma radicand_doubleStarEig2_one_eq (n : ℕ) :
    ((n : ℝ) + 2 - Real.sqrt ((n : ℝ) ^ 2 + 4)) / 2 =
      2 * (n : ℝ) / ((n : ℝ) + 2 + Real.sqrt ((n : ℝ) ^ 2 + 4)) := by
  have hpos : 0 < (n : ℝ) + 2 + Real.sqrt ((n : ℝ) ^ 2 + 4) := by positivity
  rw [div_eq_div_iff (by norm_num) hpos.ne']
  have hsq : Real.sqrt ((n : ℝ) ^ 2 + 4) ^ 2 = (n : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  nlinarith

/-- The sequence $n \mapsto \lambda_2(P_2(1, n))$ is strictly increasing on $\mathbb{N}$. -/
theorem doubleStarEig2_one_strictMono : StrictMono (doubleStarEig2 1) := by
  intro m n hmn
  have hmnR : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  rw [doubleStarEig2_one_eq, doubleStarEig2_one_eq,
    radicand_doubleStarEig2_one_eq, radicand_doubleStarEig2_one_eq]
  have hdm : 0 < (m : ℝ) + 2 + Real.sqrt ((m : ℝ) ^ 2 + 4) := by positivity
  have hdn : 0 < (n : ℝ) + 2 + Real.sqrt ((n : ℝ) ^ 2 + 4) := by positivity
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  rw [div_lt_div_iff₀ hdm hdn]
  have hmul_sq : ((m : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + 4)) ^ 2 <
      ((n : ℝ) * Real.sqrt ((m : ℝ) ^ 2 + 4)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; nlinarith
  have hmul := lt_of_pow_lt_pow_left₀ 2 (by positivity) hmul_sq
  nlinarith

/-- For every $n \in \mathbb{N}$, the second nonnegative eigenvalue of $P_2(1, n)$ satisfies
$\lambda_2(P_2(1, n)) < 1$. -/
theorem doubleStarEig2_one_lt_one (n : ℕ) : doubleStarEig2 1 n < 1 := by
  rw [doubleStarEig2_one_eq, radicand_doubleStarEig2_one_eq]
  have hdn : 0 < (n : ℝ) + 2 + Real.sqrt ((n : ℝ) ^ 2 + 4) := by positivity
  have hlt : 2 * (n : ℝ) / ((n : ℝ) + 2 + Real.sqrt ((n : ℝ) ^ 2 + 4)) < 1 := by
    rw [div_lt_one hdn]
    linarith [(Real.lt_sqrt (by positivity)).mpr (by linarith : (n : ℝ) ^ 2 < (n : ℝ) ^ 2 + 4)]
  exact (Real.sqrt_lt_sqrt (by positivity) hlt).trans_eq Real.sqrt_one

private lemma not_pred_adjEigenvalues_of_card_filter_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ℝ → Prop} [DecidablePred P]
    (hP : ∀ ⦃x y : ℝ⦄, P x → x ≤ y → P y) (j : Fin (Fintype.card V))
    (hfilt : (G.spectrumMultiset.filter P).card ≤ j.val) : ¬ P (G.adjEigenvalues j) := by
  intro hjP
  have hsub : (Finset.univ : Finset (Fin (j.val + 1))).map (Fin.castLEEmb j.isLt) ⊆
      Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ P (G.adjEigenvalues i)) := by
    intro i hi; rcases Finset.mem_map.mp hi with ⟨k, _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hP hjP (G.adjEigenvalues_antitone (Fin.le_def.mpr (Nat.lt_succ_iff.mp k.isLt)))
  have hcard : j.val + 1 ≤ (G.spectrumMultiset.filter P).card := by
    rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.filter_map, Multiset.card_map]
    change j.val + 1 ≤
      (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ P (G.adjEigenvalues i))).card
    simpa using Finset.card_le_card hsub
  omega

private lemma card_filter_spectrum_doubleStar_one_le {n k : ℕ} {P : ℝ → Prop} [DecidablePred P]
    (h0 : ¬ P 0) (hneg : ∀ x : ℝ, 0 ≤ x → ¬ P (-x)) (hk0 : 1 ≤ k)
    (hpos : 1 ≤ n → (if P (doubleStarEig1 1 n) then 1 else 0) +
      (if P (doubleStarEig2 1 n) then 1 else 0) ≤ k) :
    ((doubleStar 1 n).spectrumMultiset.filter P).card ≤ k := by
  have hrep : ∀ m : ℕ, (Multiset.replicate m (0 : ℝ)).filter P = 0 := fun m ↦ by
    rw [Multiset.filter_eq_nil]; intro a ha; rw [(Multiset.mem_replicate.mp ha).2]; exact h0
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [(doubleStarCommIso 1 0).spectrumMultiset_eq, spectrumMultiset_doubleStar_zero,
      Multiset.filter_add, hrep, add_zero]
    have hns := hneg _ (Real.sqrt_nonneg ((1 : ℕ) + 1 : ℝ))
    simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton,
      hns, ↓reduceIte]
    split_ifs <;> simp [hk0]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rw [spectrumMultiset_doubleStar_of_pos le_rfl hn1, Multiset.filter_add, hrep, add_zero]
    have hn1' : ¬ P (-doubleStarEig1 1 n) :=
      hneg _ (by rw [doubleStarEig1_def]; exact Real.sqrt_nonneg _)
    have hn2' : ¬ P (-doubleStarEig2 1 n) :=
      hneg _ (by rw [doubleStarEig2_def]; exact Real.sqrt_nonneg _)
    have hsum := hpos hn1
    simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton,
      hn1', hn2', ↓reduceIte, Multiset.zero_add]
    split_ifs at hsum ⊢ <;> simp <;> omega

/-- Every finite simple graph cospectral to $P_2(1, n)$ has second largest real adjacency
eigenvalue (index `1`) strictly less than `1`. -/
theorem adjEigenvalues_one_lt_one_of_areCospectral_doubleStar_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (h : G.AreCospectral (doubleStar 1 n)) (j : Fin (Fintype.card V)) (hj : j.val = 1) :
    G.adjEigenvalues j < 1 := by
  refine lt_of_not_ge (not_pred_adjEigenvalues_of_card_filter_le (P := (1 ≤ ·))
    (fun _ _ hx hxy ↦ hx.trans hxy) j ?_)
  rw [hj, (areCospectral_iff_spectrumMultiset_eq _ _).mp h]
  refine card_filter_spectrum_doubleStar_one_le (by norm_num) (fun x hx ↦ by linarith) le_rfl
    fun _ ↦ ?_
  have h2 : ¬ (1 : ℝ) ≤ doubleStarEig2 1 n := not_le.mpr (doubleStarEig2_one_lt_one n)
  simp only [h2, ↓reduceIte, add_zero]; split_ifs <;> omega

/-- Every finite simple graph cospectral to $P_2(1, n)$ has third largest real adjacency
eigenvalue (index `2`) less than or equal to `0`. -/
theorem adjEigenvalues_two_nonpos_of_areCospectral_doubleStar_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (h : G.AreCospectral (doubleStar 1 n)) (j : Fin (Fintype.card V)) (hj : j.val = 2) :
    G.adjEigenvalues j ≤ 0 := by
  refine le_of_not_gt (not_pred_adjEigenvalues_of_card_filter_le (P := (0 < ·))
    (fun _ _ hx hxy ↦ hx.trans_le hxy) j ?_)
  rw [hj, (areCospectral_iff_spectrumMultiset_eq _ _).mp h]
  refine card_filter_spectrum_doubleStar_one_le (by norm_num) (fun x hx ↦ by linarith) (by omega)
    fun _ ↦ ?_
  split_ifs <;> omega

end SecondEigenvalue

/-! ### 2. Forbidden Induced Subgraphs for Graphs Cospectral to $P_2(1, n)$ -/

section ForbiddenInducedSubgraphs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}

/-- Every finite simple graph cospectral to $P_2(1, n)$ is induced-free of $2K_2$. -/
theorem isInducedSubgraphFree_twoK2Graph_of_areCospectral_doubleStar_one
    (h : G.AreCospectral (doubleStar 1 n)) : G.IsInducedSubgraphFree twoK2Graph :=
  isInducedSubgraphFree_twoK2Graph_of_adjEigenvalues_one_lt_one G
    (adjEigenvalues_one_lt_one_of_areCospectral_doubleStar_one h)

/-- Every finite simple graph cospectral to $P_2(1, n)$ is induced-free of the $6$-vertex
graph $R$. -/
theorem isInducedSubgraphFree_graphR_of_areCospectral_doubleStar_one
    (h : G.AreCospectral (doubleStar 1 n)) : G.IsInducedSubgraphFree graphR :=
  isInducedSubgraphFree_graphR_of_adjEigenvalues_two_nonpos G
    (adjEigenvalues_two_nonpos_of_areCospectral_doubleStar_one h)

/-- Every finite simple graph cospectral to $P_2(1, n)$ is induced-free of $P_2(2, 2)$. -/
theorem isInducedSubgraphFree_doubleStar_two_two_of_areCospectral_doubleStar_one
    (h : G.AreCospectral (doubleStar 1 n)) : G.IsInducedSubgraphFree (doubleStar 2 2) :=
  isInducedSubgraphFree_doubleStar_two_two_of_adjEigenvalues_one_lt_one G
    (adjEigenvalues_one_lt_one_of_areCospectral_doubleStar_one h)

/-- Every finite simple graph cospectral to $P_2(1, n)$ is simultaneously induced-free of
$2K_2$, $R$, and $P_2(2, 2)$. -/
theorem isInducedSubgraphFree_forbidden_of_areCospectral_doubleStar_one
    (h : G.AreCospectral (doubleStar 1 n)) :
    G.IsInducedSubgraphFree twoK2Graph ∧ G.IsInducedSubgraphFree graphR ∧
      G.IsInducedSubgraphFree (doubleStar 2 2) :=
  ⟨isInducedSubgraphFree_twoK2Graph_of_areCospectral_doubleStar_one h,
    isInducedSubgraphFree_graphR_of_areCospectral_doubleStar_one h,
    isInducedSubgraphFree_doubleStar_two_two_of_areCospectral_doubleStar_one h⟩

end ForbiddenInducedSubgraphs

/-! ### 3. Chain-Graph Structure, Diameter, and Four-Set Partition -/

section Structure

private lemma charpoly_bot_fin_local (k : ℕ) (R : Type*) [CommRing R]
    [DecidableRel (⊥ : SimpleGraph (Fin k)).Adj] :
    ((⊥ : SimpleGraph (Fin k)).adjMatrix R).charpoly = Polynomial.X ^ k := by
  have h0 : (⊥ : SimpleGraph (Fin k)).adjMatrix R = 0 := by ext i j; simp [adjMatrix_apply]
  rw [h0, Matrix.charpoly_zero, Fintype.card_fin]

private lemma iso_bot_isolated {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nonempty ((⊥ : SimpleGraph {v : V // G.IsIsolated v}) ≃g
      (⊥ : SimpleGraph (Fin {v : V | G.IsIsolated v}.ncard))) := by
  cases nonempty_fintype V; classical
  have hk_card : Fintype.card {v : V // G.IsIsolated v} = {v : V | G.IsIsolated v}.ncard := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_coe_set_eq {v : V | G.IsIsolated v}
  exact ⟨{ toEquiv := Fintype.equivFinOfCardEq hk_card, map_rel_iff' := by simp }⟩

private lemma iso_edist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u v : V) : G.edist u v = H.edist (e u) (e v) := by
  apply le_antisymm
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨p, rfl⟩
    exact sInf_le ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v),
      by simp⟩
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_; rintro _ ⟨p, rfl⟩; exact sInf_le ⟨p.map e.toHom, by simp⟩

private lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.diam = H.diam := by
  rw [SimpleGraph.diam, SimpleGraph.diam]; congr 1
  rw [SimpleGraph.ediam_def, SimpleGraph.ediam_def,
    ← (Equiv.prodCongr e.toEquiv e.toEquiv).iSup_comp (g := fun p : W × W ↦ H.edist p.1 p.2)]
  exact iSup_congr fun ⟨u, v⟩ ↦ iso_edist_eq e u v

private noncomputable def induceUnionIsoCompleteBipartite {V : Type*} (G : SimpleGraph V)
    {X Y : Set V} (hdisj : Disjoint X Y)
    (hXX : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) (hYY : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v)
    (hXY : ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v) :
    G.induce (X ∪ Y) ≃g completeBipartiteGraph X Y := by
  classical
  refine ({
    toEquiv :=
      { toFun := fun | .inl x => ⟨x.1, Or.inl x.2⟩ | .inr y => ⟨y.1, Or.inr y.2⟩
        invFun := fun v ↦ if hv : v.1 ∈ X then .inl ⟨v.1, hv⟩
          else .inr ⟨v.1, v.2.resolve_left hv⟩
        left_inv := by
          rintro (⟨v, hv⟩ | ⟨v, hv⟩)
          · simp [hv]
          · have hvX : v ∉ X := Set.disjoint_right.mp hdisj hv; simp [hvX]
        right_inv := fun ⟨v, hv⟩ ↦ by by_cases hvX : v ∈ X <;> simp [hvX] }
    map_rel_iff' := fun {x y} ↦ ?_ } : completeBipartiteGraph X Y ≃g G.induce (X ∪ Y)).symm
  rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases y with ⟨v, hv⟩ | ⟨v, hv⟩
  · simpa [completeBipartiteGraph_adj] using hXX u hu v hv
  · simpa [completeBipartiteGraph_adj] using hXY u hu v hv
  · simpa [completeBipartiteGraph_adj] using (hXY v hv u hu).symm
  · simpa [completeBipartiteGraph_adj] using hYY u hu v hv

/-- Every height-`2` double nested graph `doubleNestedGraph ![c, a] ![b, d]` with positive cell
sizes $1 \le a, b, c, d$ has diameter `3`. -/
theorem diam_doubleNestedGraph_two_eq_three {a b c d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    (doubleNestedGraph ![c, a] ![b, d]).diam = 3 := by
  let D := doubleNestedGraph ![c, a] ![b, d]
  let vc : DoubleNestedVert ![c, a] ![b, d] := .inl ⟨0, ⟨0, hc⟩⟩
  let va : DoubleNestedVert ![c, a] ![b, d] := .inl ⟨1, ⟨0, ha⟩⟩
  let vb : DoubleNestedVert ![c, a] ![b, d] := .inr ⟨0, ⟨0, hb⟩⟩
  let vd : DoubleNestedVert ![c, a] ![b, d] := .inr ⟨1, ⟨0, hd⟩⟩
  have hL_vb : ∀ u : Σ i : Fin 2, Fin (![c, a] i), D.Adj (.inl u) vb :=
    fun ⟨i, _⟩ ↦ by change i.val + 0 < 2; omega
  have hR_vc : ∀ w : Σ j : Fin 2, Fin (![b, d] j), D.Adj (.inr w) vc :=
    fun ⟨j, _⟩ ↦ by change 0 + j.val < 2; omega
  have hbc : D.Adj vb vc := by change 0 + 0 < 2; omega
  have hdist : ∀ x y : DoubleNestedVert ![c, a] ![b, d], D.dist x y ≤ 3 := by
    rintro (u | w) (u' | w')
    · exact (dist_le (.cons (hL_vb u) (.cons (hL_vb u').symm .nil))).trans (by simp)
    · exact (dist_le (.cons (hL_vb u) (.cons hbc (.cons (hR_vc w').symm .nil)))).trans (by simp)
    · exact (dist_le (.cons (hR_vc w) (.cons hbc.symm (.cons (hL_vb u').symm .nil)))).trans
        (by simp)
    · exact (dist_le (.cons (hR_vc w) (.cons (hR_vc w').symm .nil))).trans (by simp)
  have hconn : D.Connected := connected_doubleNestedGraph (by omega)
    (fun i ↦ by fin_cases i <;> simpa) (fun j ↦ by fin_cases j <;> simpa)
  have : Nonempty (DoubleNestedVert ![c, a] ![b, d]) := ⟨vc⟩
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := D.exists_dist_eq_diam; exact huv ▸ hdist u v
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist va vd
    have hlen : ∀ {x y : DoubleNestedVert ![c, a] ![b, d]} (q : D.Walk x y),
        x = va → y = vd → 3 ≤ q.length := by
      intro x y q hx hy
      rcases q with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨_, _⟩⟩⟩
      · subst hx; simp [va, vd] at hy
      · subst hx hy; simp [D, va, vd] at h₁
      · subst hx hy; rename_i z; rcases z with _ | _ <;> simp [D, va, vd] at h₁ h₂
      · simp only [Walk.length_cons]; omega
    exact (hp ▸ hlen p rfl rfl).trans (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))

section CospectralStructure

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}

private lemma ne_bot_of_areCospectral_doubleStar_one
    (h : G.AreCospectral (doubleStar 1 n)) : G ≠ ⊥ := by
  intro hbot
  have hedge := h.card_edgeFinset_eq
  have htree := (isTree_doubleStar 1 n).card_edgeFinset
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at htree
  have h0 : G.edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he; rcases Sym2.mk_surjective e with ⟨⟨u, v⟩, rfl⟩
    have hadj := mem_edgeFinset.mp he; subst hbot; exact hadj
  omega

/-- Every finite simple graph cospectral to $P_2(1, n)$ is a chain graph. -/
theorem isChainGraph_of_areCospectral_doubleStar_one
    (h : G.AreCospectral (doubleStar 1 n)) : G.IsChainGraph :=
  isChainGraph_iff_isBipartite_and_isEmpty_twoK2Graph.mpr
    ⟨h.isBipartite_iff.mpr (isChainGraph_doubleStar 1 n).isBipartite,
      (isInducedSubgraphFree_iff G twoK2Graph).mp
        (isInducedSubgraphFree_twoK2Graph_of_areCospectral_doubleStar_one h)⟩

/-- The induced subgraph on the nonisolated vertices (`G.support`) of any finite simple graph
cospectral to $P_2(1, n)$ is connected. -/
theorem connected_induce_support_of_areCospectral_doubleStar_one
    (h : G.AreCospectral (doubleStar 1 n)) : (G.induce G.support).Connected :=
  (isChainGraph_of_areCospectral_doubleStar_one h).connected_induce_support
    (ne_bot_of_areCospectral_doubleStar_one h)

/-- For every $1 \le n$, the induced subgraph on `G.support` of any finite simple graph `G`
cospectral to $P_2(1, n)$ is isomorphic to a height-`2` double nested graph
`doubleNestedGraph ![c, a] ![b, d]` with $1 \le a, b, c, d$. -/
theorem exists_iso_doubleNestedGraph_two_induce_support_of_areCospectral_doubleStar_one
    (hn : 1 ≤ n) (h : G.AreCospectral (doubleStar 1 n)) :
    ∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧
      Nonempty (G.induce G.support ≃g doubleNestedGraph ![c, a] ![b, d]) := by
  classical
  have hchain := isChainGraph_of_areCospectral_doubleStar_one h
  have hne := ne_bot_of_areCospectral_doubleStar_one h
  have : Nonempty G.support :=
    (Set.nonempty_iff_ne_empty.mpr (mt G.support_eq_bot_iff.mp hne)).to_subtype
  obtain ⟨m, hm, s, t, hs, ht, ⟨eSup⟩⟩ :=
    (hchain.induce G.support).exists_iso_doubleNestedGraph not_isIsolated_induce_support
  have hR := isInducedSubgraphFree_graphR_of_areCospectral_doubleStar_one h
  have hm_lt : m < 3 := by
    by_contra hm3
    have hRsup : (G.induce G.support).IsInducedSubgraphFree graphR := by
      rw [isInducedSubgraphFree_iff] at hR ⊢
      exact ⟨fun f ↦ hR.false ((Embedding.induce G.support).comp f)⟩
    exact not_isInducedSubgraphFree_graphR_doubleNestedGraph_of_three_le (by omega) hs ht
      ((eSup.isInducedSubgraphFree_iff_left graphR).mp hRsup)
  have hm_ne1 : m ≠ 1 := by
    rintro rfl; obtain ⟨eBot⟩ := iso_bot_isolated G; set k := {v : V | G.IsIsolated v}.ncard
    let eKB : G ≃g completeBipartiteGraph (Fin (s 0)) (Fin (t 0)) ⊕g (⊥ : SimpleGraph (Fin k)) :=
      (isoSupportSumBot G).trans (Iso.sumCongr
        (eSup.trans ((doubleNestedGraphCongrIso rfl (fun i ↦ by fin_cases i; rfl)
          (fun j ↦ by fin_cases j; rfl)).trans
          (doubleNestedGraphOneIsoCompleteBipartite (s 0) (t 0)))) eBot)
    have hcard : s 0 + t 0 + k = n + 3 := by
      have hc1 := h.card_eq; have hc2 := Fintype.card_congr eKB.toEquiv
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hc1 hc2; omega
    have hpoly : ((doubleStar 1 n).adjMatrix ℤ).charpoly =
        ((completeBipartiteGraph (Fin (s 0)) (Fin (t 0)) ⊕g
          (⊥ : SimpleGraph (Fin k))).adjMatrix ℤ).charpoly :=
      ((areCospectral_iff_charpoly_int _ _).mp h).symm.trans (eKB.charpoly_adjMatrix_eq ℤ)
    rw [charpoly_doubleStar, charpoly_adjMatrix_sum,
      charpoly_adjMatrix_completeBipartiteGraph_int (hs 0) (ht 0), charpoly_bot_fin_local] at hpoly
    have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff (n - 1)) hpoly
    have hexp : s 0 + t 0 - 2 + k = n + 1 := by have := hs 0; have := ht 0; omega
    have hrhs : Polynomial.X ^ (s 0 + t 0 - 2) *
        (Polynomial.X ^ 2 - Polynomial.C ((s 0 * t 0 : ℕ) : ℤ)) * Polynomial.X ^ k =
        Polynomial.X ^ (n + 3) - Polynomial.C ((s 0 * t 0 : ℕ) : ℤ) * Polynomial.X ^ (n + 1) := by
      rw [mul_right_comm, ← pow_add, hexp, mul_sub, ← pow_add,
        show n + 1 + 2 = n + 3 by omega, mul_comm (Polynomial.X ^ (n + 1))]
    rw [hrhs, show 1 + n - 2 = n - 1 by omega, show 1 + n + 2 = n + 3 by omega,
      show 1 + n = n + 1 by omega, show 1 * n = n by omega] at hcoeff
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, show n - 1 ≠ n + 3 by omega, show n - 1 ≠ n + 1 by omega,
      ↓reduceIte, mul_zero, sub_zero, zero_add, mul_one] at hcoeff
    omega
  obtain rfl : m = 2 := by omega
  refine ⟨s 1, t 0, s 0, t 1, hs 1, ht 0, hs 0, ht 1, ⟨eSup.trans
    (doubleNestedGraphCongrIso rfl (fun i ↦ by fin_cases i <;> rfl)
      (fun j ↦ by fin_cases j <;> rfl))⟩⟩

/-- For every $1 \le n$, any finite simple graph `G` cospectral to $P_2(1, n)$ is isomorphic to
`doubleNestedGraph ![c, a] ![b, d] ⊕g ⊥` for some $1 \le a, b, c, d$, where the edgeless summand
has size `{v : V | G.IsIsolated v}.ncard`. -/
theorem exists_iso_doubleNestedGraph_two_sum_bot_of_areCospectral_doubleStar_one
    (hn : 1 ≤ n) (h : G.AreCospectral (doubleStar 1 n)) :
    ∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧
      Nonempty (G ≃g doubleNestedGraph ![c, a] ![b, d] ⊕g
        (⊥ : SimpleGraph (Fin {v : V | G.IsIsolated v}.ncard))) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, ⟨eSup⟩⟩ :=
    exists_iso_doubleNestedGraph_two_induce_support_of_areCospectral_doubleStar_one hn h
  obtain ⟨eBot⟩ := iso_bot_isolated G
  exact ⟨a, b, c, d, ha, hb, hc, hd, ⟨(isoSupportSumBot G).trans (Iso.sumCongr eSup eBot)⟩⟩

/-- For every $1 \le n$, the nontrivial component `G.induce G.support` of any finite simple graph
`G` cospectral to $P_2(1, n)$ has diameter `3`. -/
theorem diam_induce_support_eq_three_of_areCospectral_doubleStar_one
    (hn : 1 ≤ n) (h : G.AreCospectral (doubleStar 1 n)) : (G.induce G.support).diam = 3 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, ⟨eSup⟩⟩ :=
    exists_iso_doubleNestedGraph_two_induce_support_of_areCospectral_doubleStar_one hn h
  exact (iso_diam_eq eSup).trans (diam_doubleNestedGraph_two_eq_three ha hb hc hd)

/-- For every $1 \le n$ and every finite simple graph `G` cospectral to $P_2(1, n)$, the set of
nonisolated vertices `G.support` partitions into four nonempty pairwise disjoint sets `A, B, C, D`
such that `G[A ∪ B]`, `G[B ∪ C]`, and `G[C ∪ D]` are complete bipartite graphs, while `A ∪ C`,
`B ∪ D`, and `A × D` span no edges. -/
theorem exists_four_partition_of_areCospectral_doubleStar_one
    (hn : 1 ≤ n) (h : G.AreCospectral (doubleStar 1 n)) :
    ∃ A B C D : Set V,
      A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ D.Nonempty ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
      Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
      A ∪ B ∪ C ∪ D = G.support ∧
      (∀ u ∈ A, ∀ v ∈ B, G.Adj u v) ∧
      (∀ u ∈ B, ∀ v ∈ C, G.Adj u v) ∧
      (∀ u ∈ C, ∀ v ∈ D, G.Adj u v) ∧
      (∀ u ∈ A ∪ C, ∀ v ∈ A ∪ C, ¬ G.Adj u v) ∧
      (∀ u ∈ B ∪ D, ∀ v ∈ B ∪ D, ¬ G.Adj u v) ∧
      (∀ u ∈ A, ∀ v ∈ D, ¬ G.Adj u v) ∧
      Nonempty (G.induce (A ∪ B) ≃g completeBipartiteGraph A B) ∧
      Nonempty (G.induce (B ∪ C) ≃g completeBipartiteGraph B C) ∧
      Nonempty (G.induce (C ∪ D) ≃g completeBipartiteGraph C D) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, ⟨e⟩⟩ :=
    exists_iso_doubleNestedGraph_two_induce_support_of_areCospectral_doubleStar_one hn h
  let A : Set V := {v | ∃ hv : v ∈ G.support, ∃ i : Fin a, e ⟨v, hv⟩ = .inl ⟨1, i⟩}
  let B : Set V := {v | ∃ hv : v ∈ G.support, ∃ j : Fin b, e ⟨v, hv⟩ = .inr ⟨0, j⟩}
  let C : Set V := {v | ∃ hv : v ∈ G.support, ∃ i : Fin c, e ⟨v, hv⟩ = .inl ⟨0, i⟩}
  let D : Set V := {v | ∃ hv : v ∈ G.support, ∃ j : Fin d, e ⟨v, hv⟩ = .inr ⟨1, j⟩}
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦
    Sum.inl_ne_inr (h1.symm.trans h2)
  have hAC_disj : Disjoint A C := Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦
    absurd (Sigma.mk.inj (Sum.inl.inj (h1.symm.trans h2))).1 (by decide)
  have hAD_disj : Disjoint A D := Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦
    Sum.inl_ne_inr (h1.symm.trans h2)
  have hBC_disj : Disjoint B C := Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦
    Sum.inr_ne_inl (h1.symm.trans h2)
  have hBD_disj : Disjoint B D := Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦
    absurd (Sigma.mk.inj (Sum.inr.inj (h1.symm.trans h2))).1 (by decide)
  have hCD_disj : Disjoint C D := Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦
    Sum.inl_ne_inr (h1.symm.trans h2)
  have hunion : A ∪ B ∪ C ∪ D = G.support := by
    ext v; constructor
    · rintro (((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    · intro hv; rcases hx : e ⟨v, hv⟩ with ⟨i, idx⟩ | ⟨j, idx⟩
      · fin_cases i <;> [exact .inl (.inr ⟨hv, idx, hx⟩); exact .inl (.inl (.inl ⟨hv, idx, hx⟩))]
      · fin_cases j <;> [exact .inl (.inl (.inr ⟨hv, idx, hx⟩)); exact .inr ⟨hv, idx, hx⟩]
  have hAB : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v := fun u ⟨hu, _, h1⟩ v ⟨hv, _, h2⟩ ↦ by
    change (G.induce G.support).Adj ⟨u, hu⟩ ⟨v, hv⟩; rw [← e.map_adj_iff, h1, h2]; simp
  have hBC : ∀ u ∈ B, ∀ v ∈ C, G.Adj u v := fun u ⟨hu, _, h1⟩ v ⟨hv, _, h2⟩ ↦ by
    change (G.induce G.support).Adj ⟨u, hu⟩ ⟨v, hv⟩; rw [← e.map_adj_iff, h1, h2]; simp
  have hCD : ∀ u ∈ C, ∀ v ∈ D, G.Adj u v := fun u ⟨hu, _, h1⟩ v ⟨hv, _, h2⟩ ↦ by
    change (G.induce G.support).Adj ⟨u, hu⟩ ⟨v, hv⟩; rw [← e.map_adj_iff, h1, h2]; simp
  have hAC_indep : ∀ u ∈ A ∪ C, ∀ v ∈ A ∪ C, ¬ G.Adj u v := by
    rintro u (⟨hu, _, h1⟩ | ⟨hu, _, h1⟩) v (⟨hv, _, h2⟩ | ⟨hv, _, h2⟩) hadj <;>
      · have h' := (e.map_adj_iff (v := ⟨u, hu⟩) (w := ⟨v, hv⟩)).mpr hadj
        rw [h1, h2] at h'; exact h'
  have hBD_indep : ∀ u ∈ B ∪ D, ∀ v ∈ B ∪ D, ¬ G.Adj u v := by
    rintro u (⟨hu, _, h1⟩ | ⟨hu, _, h1⟩) v (⟨hv, _, h2⟩ | ⟨hv, _, h2⟩) hadj <;>
      · have h' := (e.map_adj_iff (v := ⟨u, hu⟩) (w := ⟨v, hv⟩)).mpr hadj
        rw [h1, h2] at h'; exact h'
  have hAD_none : ∀ u ∈ A, ∀ v ∈ D, ¬ G.Adj u v := fun u ⟨hu, _, h1⟩ v ⟨hv, _, h2⟩ hadj ↦ by
    have h' := (e.map_adj_iff (v := ⟨u, hu⟩) (w := ⟨v, hv⟩)).mpr hadj
    rw [h1, h2] at h'; simp at h'
  refine ⟨A, B, C, D,
    ⟨(e.symm (.inl ⟨1, ⟨0, ha⟩⟩)).1, (e.symm (.inl ⟨1, ⟨0, ha⟩⟩)).2, ⟨0, ha⟩, e.apply_symm_apply _⟩,
    ⟨(e.symm (.inr ⟨0, ⟨0, hb⟩⟩)).1, (e.symm (.inr ⟨0, ⟨0, hb⟩⟩)).2, ⟨0, hb⟩, e.apply_symm_apply _⟩,
    ⟨(e.symm (.inl ⟨0, ⟨0, hc⟩⟩)).1, (e.symm (.inl ⟨0, ⟨0, hc⟩⟩)).2, ⟨0, hc⟩, e.apply_symm_apply _⟩,
    ⟨(e.symm (.inr ⟨1, ⟨0, hd⟩⟩)).1, (e.symm (.inr ⟨1, ⟨0, hd⟩⟩)).2, ⟨0, hd⟩, e.apply_symm_apply _⟩,
    hAB_disj, hAC_disj, hAD_disj, hBC_disj, hBD_disj, hCD_disj,
    hunion, hAB, hBC, hCD, hAC_indep, hBD_indep, hAD_none,
    ⟨induceUnionIsoCompleteBipartite G hAB_disj
      (fun u hu v hv ↦ hAC_indep u (.inl hu) v (.inl hv))
      (fun u hu v hv ↦ hBD_indep u (.inl hu) v (.inl hv)) hAB⟩,
    ⟨induceUnionIsoCompleteBipartite G hBC_disj
      (fun u hu v hv ↦ hBD_indep u (.inl hu) v (.inl hv))
      (fun u hu v hv ↦ hAC_indep u (.inr hu) v (.inr hv)) hBC⟩,
    ⟨induceUnionIsoCompleteBipartite G hCD_disj
      (fun u hu v hv ↦ hAC_indep u (.inr hu) v (.inr hv))
      (fun u hu v hv ↦ hBD_indep u (.inr hu) v (.inr hv)) hCD⟩⟩

end CospectralStructure
end Structure

/-! ### 4. Characteristic Polynomial of Height-`2` Double Nested Graphs -/

section HeightTwoCharpoly

/-- Explicit isomorphism identifying the height-`2` double nested graph
`doubleNestedGraph ![c, a] ![b, d]` with the $5$-block graph `fiveBlockGraph a b c d 0`. -/
def doubleNestedGraphTwoIsoFiveBlock (a b c d : ℕ) :
    doubleNestedGraph ![c, a] ![b, d] ≃g fiveBlockGraph a b c d 0 where
  toFun
    | .inl ⟨0, i⟩ => .inl (.inr (.inl i))
    | .inl ⟨1, i⟩ => .inl (.inl i)
    | .inr ⟨0, j⟩ => .inr (.inl j)
    | .inr ⟨1, j⟩ => .inr (.inr j)
  invFun
    | .inl (.inl i) => .inl ⟨1, i⟩
    | .inl (.inr (.inl i)) => .inl ⟨0, i⟩
    | .inl (.inr (.inr z)) => z.elim0
    | .inr (.inl j) => .inr ⟨0, j⟩
    | .inr (.inr j) => .inr ⟨1, j⟩
  left_inv | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inr ⟨0, _⟩ | .inr ⟨1, _⟩ => rfl
  right_inv
    | .inl (.inl _) | .inl (.inr (.inl _)) | .inr (.inl _) | .inr (.inr _) => rfl
    | .inl (.inr (.inr z)) => z.elim0
  map_rel_iff' {x y} := by
    rcases x with ⟨i, _⟩ | ⟨j, _⟩ <;> rcases y with ⟨i', _⟩ | ⟨j', _⟩
    · fin_cases i <;> fin_cases i' <;> simp
    · fin_cases i <;> fin_cases j' <;> simp [fiveBlockGraph_def]
    · fin_cases j <;> fin_cases i' <;> simp [fiveBlockGraph_def]
    · fin_cases j <;> fin_cases j' <;> simp

@[simp] theorem doubleNestedGraphTwoIsoFiveBlock_apply_inl_zero (a b c d : ℕ) (i : Fin c) :
    doubleNestedGraphTwoIsoFiveBlock a b c d (.inl ⟨0, i⟩) = .inl (.inr (.inl i)) := by rfl
@[simp] theorem doubleNestedGraphTwoIsoFiveBlock_apply_inl_one (a b c d : ℕ) (i : Fin a) :
    doubleNestedGraphTwoIsoFiveBlock a b c d (.inl ⟨1, i⟩) = .inl (.inl i) := by rfl
@[simp] theorem doubleNestedGraphTwoIsoFiveBlock_apply_inr_zero (a b c d : ℕ) (j : Fin b) :
    doubleNestedGraphTwoIsoFiveBlock a b c d (.inr ⟨0, j⟩) = .inr (.inl j) := by rfl
@[simp] theorem doubleNestedGraphTwoIsoFiveBlock_apply_inr_one (a b c d : ℕ) (j : Fin d) :
    doubleNestedGraphTwoIsoFiveBlock a b c d (.inr ⟨1, j⟩) = .inr (.inr j) := by rfl
@[simp] theorem doubleNestedGraphTwoIsoFiveBlock_symm_apply_inl_inl (a b c d : ℕ) (i : Fin a) :
    (doubleNestedGraphTwoIsoFiveBlock a b c d).symm (.inl (.inl i)) = .inl ⟨1, i⟩ := by rfl
@[simp] theorem doubleNestedGraphTwoIsoFiveBlock_symm_apply_inl_inr_inl (a b c d : ℕ) (i : Fin c) :
    (doubleNestedGraphTwoIsoFiveBlock a b c d).symm (.inl (.inr (.inl i))) = .inl ⟨0, i⟩ := by rfl
@[simp] theorem doubleNestedGraphTwoIsoFiveBlock_symm_apply_inr_inl (a b c d : ℕ) (j : Fin b) :
    (doubleNestedGraphTwoIsoFiveBlock a b c d).symm (.inr (.inl j)) = .inr ⟨0, j⟩ := by rfl
@[simp] theorem doubleNestedGraphTwoIsoFiveBlock_symm_apply_inr_inr (a b c d : ℕ) (j : Fin d) :
    (doubleNestedGraphTwoIsoFiveBlock a b c d).symm (.inr (.inr j)) = .inr ⟨1, j⟩ := by rfl

private lemma charpoly_adjMatrix_int_map_local {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℤ).charpoly).map (Int.castRingHom R) = (G.adjMatrix R).charpoly := by
  rw [← Matrix.charpoly_map]; congr 1; ext i j
  simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp

/-- Factored monic adjacency characteristic polynomial of `doubleNestedGraph ![c, a] ![b, d]` over
any commutative ring `R` whenever $1 \le a, b, c, d$. -/
theorem charpoly_doubleNestedGraph_two_factored {R : Type*} [CommRing R] {a b c d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    ((doubleNestedGraph ![c, a] ![b, d]).adjMatrix R).charpoly =
      Polynomial.X ^ (a + b + c + d - 4) *
        (Polynomial.X ^ 4 -
          Polynomial.C ((a * b + b * c + c * d : ℕ) : R) * Polynomial.X ^ 2 +
          Polynomial.C ((a * b * c * d : ℕ) : R)) := by
  rw [← charpoly_adjMatrix_int_map_local,
    (doubleNestedGraphTwoIsoFiveBlock a b c d).charpoly_adjMatrix_eq ℤ,
    charpoly_fiveBlockGraph_int (by omega)]
  rw [show a + c + 0 + b + d - 4 = a + b + c + d - 4 by omega,
    show (a + c) * b + (0 + c) * d = a * b + b * c + c * d by ring,
    show b * d * (a * 0 + a * c + 0 * c) = a * b * c * d by ring]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast]

/-- Expanded monic adjacency characteristic polynomial of `doubleNestedGraph ![c, a] ![b, d]` over
any commutative ring `R` whenever $1 \le a, b, c, d$:
$X^{a+b+c+d} - (ab + bc + cd) X^{a+b+c+d-2} + abcd X^{a+b+c+d-4}$. -/
theorem charpoly_doubleNestedGraph_two {R : Type*} [CommRing R] {a b c d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    ((doubleNestedGraph ![c, a] ![b, d]).adjMatrix R).charpoly =
      Polynomial.X ^ (a + b + c + d) -
        Polynomial.C ((a * b + b * c + c * d : ℕ) : R) * Polynomial.X ^ (a + b + c + d - 2) +
        Polynomial.C ((a * b * c * d : ℕ) : R) * Polynomial.X ^ (a + b + c + d - 4) := by
  rw [charpoly_doubleNestedGraph_two_factored ha hb hc hd]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ a + b + c + d)
  rw [hm, show 4 + m - 4 = m by omega, show 4 + m - 2 = m + 2 by omega,
    show 4 + m = m + 4 by omega]
  simp only [pow_add]
  ring

/-- Any finite simple graph `H` whose vertex set `Set.univ` partitions into four nonempty
pairwise disjoint sets `A, B, C, D` with complete bipartite adjacency across `(A, B)`, `(B, C)`,
and `(C, D)` and no edges inside `A ∪ C`, inside `B ∪ D`, or between `A` and `D` satisfies
$1 \le |A|, |B|, |C|, |D|$ and is isomorphic to
`doubleNestedGraph ![C.ncard, A.ncard] ![B.ncard, D.ncard]`. -/
theorem nonempty_iso_doubleNestedGraph_of_four_partition
    {W : Type*} [Finite W] {H : SimpleGraph W} {A B C D : Set W}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty)
    (hABd : Disjoint A B) (hACd : Disjoint A C) (hADd : Disjoint A D)
    (hBCd : Disjoint B C) (hBDd : Disjoint B D) (hCDd : Disjoint C D)
    (huniv : A ∪ B ∪ C ∪ D = Set.univ)
    (hAB : ∀ u ∈ A, ∀ v ∈ B, H.Adj u v)
    (hBC : ∀ u ∈ B, ∀ v ∈ C, H.Adj u v)
    (hCD : ∀ u ∈ C, ∀ v ∈ D, H.Adj u v)
    (hAC : ∀ u ∈ A ∪ C, ∀ v ∈ A ∪ C, ¬ H.Adj u v)
    (hBD : ∀ u ∈ B ∪ D, ∀ v ∈ B ∪ D, ¬ H.Adj u v)
    (hAD : ∀ u ∈ A, ∀ v ∈ D, ¬ H.Adj u v) :
    1 ≤ A.ncard ∧ 1 ≤ B.ncard ∧ 1 ≤ C.ncard ∧ 1 ≤ D.ncard ∧
      Nonempty (H ≃g doubleNestedGraph ![C.ncard, A.ncard] ![B.ncard, D.ncard]) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have eqFin : ∀ S : Set W, S ≃ Fin S.ncard := fun S ↦
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact Nat.card_coe_set_eq S)
  let eA := eqFin A; let eB := eqFin B; let eC := eqFin C; let eD := eqFin D
  have hmem : ∀ w : W, w ∈ A ∨ w ∈ B ∨ w ∈ C ∨ w ∈ D := by
    intro w
    rcases (huniv ▸ Set.mem_univ w : w ∈ A ∪ B ∪ C ∪ D) with ((hwA | hwB) | hwC) | hwD
    · exact .inl hwA
    · exact .inr (.inl hwB)
    · exact .inr (.inr (.inl hwC))
    · exact .inr (.inr (.inr hwD))
  let fwd : DoubleNestedVert ![C.ncard, A.ncard] ![B.ncard, D.ncard] → W
    | .inl ⟨0, i⟩ => (eC.symm i).1 | .inl ⟨1, i⟩ => (eA.symm i).1
    | .inr ⟨0, j⟩ => (eB.symm j).1 | .inr ⟨1, j⟩ => (eD.symm j).1
  let bwd : W → DoubleNestedVert ![C.ncard, A.ncard] ![B.ncard, D.ncard] := fun w ↦
    if hwA : w ∈ A then .inl ⟨1, eA ⟨w, hwA⟩⟩
    else if hwB : w ∈ B then .inr ⟨0, eB ⟨w, hwB⟩⟩
    else if hwC : w ∈ C then .inl ⟨0, eC ⟨w, hwC⟩⟩
    else .inr ⟨1, eD ⟨w, (hmem w).resolve_left hwA |>.resolve_left hwB |>.resolve_left hwC⟩⟩
  refine ⟨hA.ncard_pos, hB.ncard_pos, hC.ncard_pos, hD.ncard_pos, ⟨({
    toEquiv :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun
          | .inl ⟨0, idx⟩ => by
            have hw : (eC.symm idx).1 ∈ C := (eC.symm idx).2
            have hnA := Set.disjoint_right.mp hACd hw
            have hnB := Set.disjoint_right.mp hBCd hw
            simp only [fwd, bwd, hnA, hnB, hw, ↓reduceDIte, Subtype.coe_eta]
            rw [eC.apply_symm_apply idx]
          | .inl ⟨1, idx⟩ => by
            have hw : (eA.symm idx).1 ∈ A := (eA.symm idx).2
            simp only [fwd, bwd, hw, ↓reduceDIte, Subtype.coe_eta]
            rw [eA.apply_symm_apply idx]
          | .inr ⟨0, idx⟩ => by
            have hw : (eB.symm idx).1 ∈ B := (eB.symm idx).2
            have hnA := Set.disjoint_right.mp hABd hw
            simp only [fwd, bwd, hnA, hw, ↓reduceDIte, Subtype.coe_eta]
            rw [eB.apply_symm_apply idx]
          | .inr ⟨1, idx⟩ => by
            have hw : (eD.symm idx).1 ∈ D := (eD.symm idx).2
            have hnA := Set.disjoint_right.mp hADd hw
            have hnB := Set.disjoint_right.mp hBDd hw
            have hnC := Set.disjoint_right.mp hCDd hw
            simp only [fwd, bwd, hnA, hnB, hnC, ↓reduceDIte, Subtype.coe_eta]
            rw [eD.apply_symm_apply idx]
        right_inv := fun w ↦ by dsimp only [bwd]; split_ifs <;> simp [fwd] }
    map_rel_iff' := fun {x y} ↦ by
      have hAC' : ∀ u : Σ i : Fin 2, Fin (![C.ncard, A.ncard] i), fwd (.inl u) ∈ A ∪ C
        | ⟨0, idx⟩ => .inr (eC.symm idx).2
        | ⟨1, idx⟩ => .inl (eA.symm idx).2
      have hBD' : ∀ v : Σ j : Fin 2, Fin (![B.ncard, D.ncard] j), fwd (.inr v) ∈ B ∪ D
        | ⟨0, idx⟩ => .inl (eB.symm idx).2
        | ⟨1, idx⟩ => .inr (eD.symm idx).2
      change H.Adj (fwd x) (fwd y) ↔ _
      rcases x with u | v <;> rcases y with u' | v'
      · exact iff_of_false (hAC _ (hAC' u) _ (hAC' u')) (not_doubleNestedGraph_adj_inl_inl _ _)
      · exact match u, v' with
        | ⟨0, idx⟩, ⟨0, idx'⟩ =>
          iff_of_true (hBC _ (eB.symm idx').2 _ (eC.symm idx).2).symm (by simp)
        | ⟨0, idx⟩, ⟨1, idx'⟩ =>
          iff_of_true (hCD _ (eC.symm idx).2 _ (eD.symm idx').2) (by simp)
        | ⟨1, idx⟩, ⟨0, idx'⟩ =>
          iff_of_true (hAB _ (eA.symm idx).2 _ (eB.symm idx').2) (by simp)
        | ⟨1, idx⟩, ⟨1, idx'⟩ =>
          iff_of_false (hAD _ (eA.symm idx).2 _ (eD.symm idx').2) (by simp)
      · exact match v, u' with
        | ⟨0, idx⟩, ⟨0, idx'⟩ =>
          iff_of_true (hBC _ (eB.symm idx).2 _ (eC.symm idx').2) (by simp)
        | ⟨0, idx⟩, ⟨1, idx'⟩ =>
          iff_of_true (hAB _ (eA.symm idx').2 _ (eB.symm idx).2).symm (by simp)
        | ⟨1, idx⟩, ⟨0, idx'⟩ =>
          iff_of_true (hCD _ (eC.symm idx').2 _ (eD.symm idx).2).symm (by simp)
        | ⟨1, idx⟩, ⟨1, idx'⟩ =>
          iff_of_false (fun h ↦ hAD _ (eA.symm idx').2 _ (eD.symm idx).2 h.symm) (by simp)
      · exact iff_of_false (hBD _ (hBD' v) _ (hBD' v'))
          (not_doubleNestedGraph_adj_inr_inr _ _) } :
      doubleNestedGraph ![C.ncard, A.ncard] ![B.ncard, D.ncard] ≃g H).symm⟩⟩

/-- Monic adjacency characteristic polynomial over any commutative ring `R` of a finite simple
graph `H` admitting a four-part chain-graph partition `A, B, C, D` of `Set.univ`:
$X^{|A|+|B|+|C|+|D|} - (|A||B| + |B||C| + |C||D|) X^{|A|+|B|+|C|+|D|-2}
  + |A||B||C||D| X^{|A|+|B|+|C|+|D|-4}$. -/
theorem charpoly_of_four_partition
    {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (R : Type*) [CommRing R] {A B C D : Set W}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty)
    (hABd : Disjoint A B) (hACd : Disjoint A C) (hADd : Disjoint A D)
    (hBCd : Disjoint B C) (hBDd : Disjoint B D) (hCDd : Disjoint C D)
    (huniv : A ∪ B ∪ C ∪ D = Set.univ)
    (hAB : ∀ u ∈ A, ∀ v ∈ B, H.Adj u v)
    (hBC : ∀ u ∈ B, ∀ v ∈ C, H.Adj u v)
    (hCD : ∀ u ∈ C, ∀ v ∈ D, H.Adj u v)
    (hAC : ∀ u ∈ A ∪ C, ∀ v ∈ A ∪ C, ¬ H.Adj u v)
    (hBD : ∀ u ∈ B ∪ D, ∀ v ∈ B ∪ D, ¬ H.Adj u v)
    (hAD : ∀ u ∈ A, ∀ v ∈ D, ¬ H.Adj u v) :
    (H.adjMatrix R).charpoly =
      Polynomial.X ^ (A.ncard + B.ncard + C.ncard + D.ncard) -
        Polynomial.C ((A.ncard * B.ncard + B.ncard * C.ncard + C.ncard * D.ncard : ℕ) : R) *
          Polynomial.X ^ (A.ncard + B.ncard + C.ncard + D.ncard - 2) +
        Polynomial.C ((A.ncard * B.ncard * C.ncard * D.ncard : ℕ) : R) *
          Polynomial.X ^ (A.ncard + B.ncard + C.ncard + D.ncard - 4) := by
  obtain ⟨ha, hb, hc, hd, ⟨e⟩⟩ := nonempty_iso_doubleNestedGraph_of_four_partition
    hA hB hC hD hABd hACd hADd hBCd hBDd hCDd huniv hAB hBC hCD hAC hBD hAD
  exact (e.charpoly_adjMatrix_eq R).trans (charpoly_doubleNestedGraph_two ha hb hc hd)

/-- Vertex-count, edge-count, and fourth-coefficient Diophantine identities forced by
cospectrality between $P_2(1, n)$ and `doubleNestedGraph ![c, a] ![b, d] ⊕g ⊥` with
$1 \le a, b, c, d$. -/
theorem coeff_relations_of_areCospectral_doubleStar_one_doubleNestedGraph_two {n a b c d k : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : (doubleStar 1 n).AreCospectral
      (doubleNestedGraph ![c, a] ![b, d] ⊕g (⊥ : SimpleGraph (Fin k)))) :
    a + b + c + d + k = n + 3 ∧
      a * b + b * c + c * d = n + 2 ∧
      a * b * c * d = n := by
  have hcard : a + b + c + d + k = n + 3 := by
    have hc0 := h.card_eq
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0
    omega
  have hn1 : 1 ≤ n := by omega
  have hpoly : ((doubleStar 1 n).adjMatrix ℤ).charpoly =
      ((doubleNestedGraph ![c, a] ![b, d] ⊕g (⊥ : SimpleGraph (Fin k))).adjMatrix ℤ).charpoly :=
    (areCospectral_iff_charpoly_int _ _).mp h
  rw [charpoly_doubleStar, charpoly_adjMatrix_sum,
    charpoly_doubleNestedGraph_two ha hb hc hd, charpoly_bot_fin_local,
    show 1 + n - 2 = n - 1 by omega, show 1 + n + 2 = n + 3 by omega,
    show 1 + n + 1 = n + 2 by omega, show 1 + n = n + 1 by omega, show 1 * n = n by omega,
    add_mul, sub_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add, ← pow_add,
    show a + b + c + d + k = n + 3 by omega,
    show a + b + c + d - 2 + k = n + 1 by omega,
    show a + b + c + d - 4 + k = n - 1 by omega] at hpoly
  have hc2 := congrArg (fun p : ℤ[X] ↦ p.coeff (n + 1)) hpoly
  have hc4 := congrArg (fun p : ℤ[X] ↦ p.coeff (n - 1)) hpoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, show n + 1 ≠ n + 3 by omega, show n + 1 ≠ n - 1 by omega,
    show n - 1 ≠ n + 3 by omega, show n - 1 ≠ n + 1 by omega, ↓reduceIte,
    mul_zero, mul_one, zero_sub, add_zero, sub_zero, zero_add] at hc2 hc4
  exact ⟨hcard, by omega, by omega⟩

end HeightTwoCharpoly

end Papers.arxiv_2506_06934
