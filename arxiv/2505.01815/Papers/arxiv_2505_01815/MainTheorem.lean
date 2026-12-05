module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Michael A. Henning, "Paired
   domination in graphs with minimum degree four", arXiv:2505.01815,
   https://arxiv.org/abs/2505.01815, DOI: https://doi.org/10.1016/j.disc.2025.114923. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01815.ComponentClaims
public import Papers.arxiv_2505_01815.ExtremalH8
public import Papers.arxiv_2505_01815.TypeClaims

/-!
# Upper Bound 10/17 n on Paired Domination for Minimum Degree Four

This module completes the formalization of the $\frac{10}{17} n$ upper bound on the paired
domination number of a finite graph with minimum degree at least $4$, its consequence for the
asymptotic paired domination constant $c_{\mathrm{pdom}, 4}$, bridges to the $\frac{4}{7} n$ and
bipartite $4$-regular $\frac{1}{2} n$ conjectures, and intended-domain non-vacuity witnesses on the
non-bipartite $4$-regular graph $H_8$ and the bipartite $4$-regular graph $K_{4,4}$:

- **Existence of $D$-desirable augmenting sets**: when $4 \le \delta(G)$,
  $\{v \mid 5 \le \deg_G(v)\}$ is independent in $G$, $G[D]$ admits a perfect matching, and
  $\mathrm{w}(G_D) > 0$, combining the post-Claim-10 component dichotomy with the elimination of
  type-1 and type-2 components yields a $D$-desirable set
  (`exists_isDesirableSet_of_pdGraphWeight_pos`).
- **Main upper bound $\gamma_{\mathrm{pr}}(G) \le \frac{10}{17} n < 0.5883 n$**: edge-deletion
  reduction to a spanning subgraph $G' \le G$ with $\delta(G') = 4$ and high-degree vertices
  independent, followed by greedy $D$-desirable augmentation from $D_0 = \emptyset$ and monotonic
  lifting of paired dominating sets, establishes
  $17\,\gamma_{\mathrm{pr}}(G) \le 10 |V|$ and
  $\gamma_{\mathrm{pr}}(G) \le \frac{10}{17}|V| < 0.5883 |V|$ for every finite graph $G$ with
  $\delta(G) \ge 4$ (`exists_isPairedDominatingSet_card_le_of_four_le_minDegree`,
  `seventeen_mul_pairedDominationNumber_le_ten_mul_card`,
  `pairedDominationNumber_le_ten_seventeenth_card`,
  `pairedDominationNumber_le_ten_seventeenth_and_lt_of_four_le_minDegree`,
  `pairedDominationNumber_lt_of_four_le_minDegree`).
- **Bounds on $c_{\mathrm{pdom}, 4}$**: combining the lower-bound witness $H_8 \in \mathcal{G}_4$
  with the $\frac{10}{17} n$ upper bound yields
  $\frac{1}{2} \le c_{\mathrm{pdom}, 4} \le \frac{10}{17} = \frac{1}{2} + \frac{3}{34}$
  (`pairedDominationConst_four_le_ten_seventeenth`,
  `one_half_le_pairedDominationConst_four_and_le_ten_seventeenth`).
- **Conjecture consequences and intended-domain witnesses**: quantitative strengthening of
  $\frac{10}{17} n$ by $\frac{2}{119} n$ under `PairedDomFourSeventhFor`, conditional constant
  window $\frac{1}{2} \le c_{\mathrm{pdom}, 4} \le \frac{4}{7}$ under
  `PairedDomMinDegreeFourConjecture`, implication from `BipartiteFourRegularPairedDomConjecture` to
  `PairedDomFourSeventhFor` on bipartite $4$-regular graphs, and unconditional non-vacuity checks on
  $H_8$ and $K_{4,4}$.

## Main declarations

- **Existence of $D$-desirable sets**:
  `exists_isDesirableSet_of_pdGraphWeight_pos`.
- **Paired domination upper bound for $\delta(G) \ge 4$**:
  `exists_isPairedDominatingSet_card_le_of_four_le_minDegree`,
  `seventeen_mul_pairedDominationNumber_le_ten_mul_card`,
  `pairedDominationNumber_le_ten_seventeenth_card`,
  `pairedDominationNumber_le_ten_seventeenth_and_lt_of_four_le_minDegree`,
  `pairedDominationNumber_lt_of_four_le_minDegree`.
- **Asymptotic constant $c_{\mathrm{pdom}, 4}$ bounds**:
  `pairedDominationConst_four_le_ten_seventeenth`,
  `one_half_le_pairedDominationConst_four_and_le_ten_seventeenth`.
- **Conjecture bridges and intended-domain non-vacuity witnesses**:
  `pairedDomFourSeventhFor_le_ten_seventeenth_card`,
  `one_half_le_and_le_four_seventh_of_conjecture`,
  `pairedDomFourSeventhFor_of_pairedDomHalfFor`,
  `pairedDomFourSeventhFor_of_bipartite_conjecture`,
  `exists_isDesirableSet_empty_bujtasHenningH8`,
  `pairedDominationNumber_bujtasHenningH8_le_ten_seventeenth_and_lt`,
  `pairedDominationNumber_completeBipartiteGraph_fin_four_le_ten_seventeenth_and_lt`.

## Source correspondence

Corresponds to `main.tex` (Sections 3–5):
- `\label{f:fact1}` (existence of a $D$-desirable set whenever $\mathrm{w}(G_D) > 0$):
  `exists_isDesirableSet_of_pdGraphWeight_pos`,
  `exists_isDesirableSet_empty_bujtasHenningH8`.
- `\label{thm:main}` ($\gamma_{\mathrm{pr}}(G) \le \frac{10}{17} n < 0.5883 n$ for
  $\delta(G) \ge 4$):
  `exists_isPairedDominatingSet_card_le_of_four_le_minDegree`,
  `seventeen_mul_pairedDominationNumber_le_ten_mul_card`,
  `pairedDominationNumber_le_ten_seventeenth_card`,
  `pairedDominationNumber_le_ten_seventeenth_and_lt_of_four_le_minDegree`,
  `pairedDominationNumber_lt_of_four_le_minDegree`,
  `pairedDominationNumber_bujtasHenningH8_le_ten_seventeenth_and_lt`,
  `pairedDominationNumber_completeBipartiteGraph_fin_four_le_ten_seventeenth_and_lt`.
- `\label{cor:main}` ($\frac{1}{2} \le c_{\mathrm{pdom}, 4} \le \frac{10}{17} = \frac{1}{2} +
  \frac{3}{34}$):
  `pairedDominationConst_four_le_ten_seventeenth`,
  `one_half_le_pairedDominationConst_four_and_le_ten_seventeenth`.
- `\label{conj:paired-dom}` (conjecture $\gamma_{\mathrm{pr}}(G) \le \frac{4}{7} n =
  (\frac{10}{17} - \frac{2}{119}) n$ for $\delta(G) \ge 4$, canonically defined as
  `SimpleGraph.PairedDomMinDegreeFourConjecture` in `PaperLib.Combinatorics.Domination.Paired`):
  `pairedDomFourSeventhFor_le_ten_seventeenth_card`,
  `one_half_le_and_le_four_seventh_of_conjecture`.
- `\label{conj:Pdom-3}` (conjecture $\gamma_{\mathrm{pr}}(G) \le \frac{1}{2} n$ for bipartite
  $4$-regular graphs, canonically defined as
  `SimpleGraph.BipartiteFourRegularPairedDomConjecture` in
  `PaperLib.Combinatorics.Domination.Paired`):
  `pairedDomFourSeventhFor_of_pairedDomHalfFor`,
  `pairedDomFourSeventhFor_of_bipartite_conjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01815

open SimpleGraph

/-! ### 1. Existence of a $D$-Desirable Set When $\mathrm{w}(G_D) > 0$ -/

/-- If `4 ≤ G.minDegree`, `{v | 5 ≤ G.degree v}` is independent in `G`, `G[D]` admits a perfect
matching, and `0 < pdGraphWeight G D`, then `G` contains a $D$-desirable set. -/
theorem exists_isDesirableSet_of_pdGraphWeight_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V}
    (hδ : 4 ≤ G.minDegree)
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hw : 0 < pdGraphWeight G D) :
    ∃ S : Finset V, IsDesirableSet G D S := by
  by_contra hno
  obtain ⟨v₀, hv₀⟩ := (pdGraphWeight_pos_iff_amberFinset_nonempty hD).mp hw
  have hv₀A : v₀ ∈ amberSet G D := mem_amberFinset.mp hv₀
  let Q := (activeColoredGraph G D).connectedComponentMk ⟨v₀, Or.inl hv₀A⟩
  rcases isTypeOneComponent_or_isTypeTwoComponent_of_no_desirableSet hδ hindep hD hno Q with
    hQ₁ | hQ₂
  · exact not_isTypeOneComponent hδ hindep hD hno Q hQ₁
  · exact not_isTypeTwoComponent hδ hD hno Q hQ₂

/-! ### 2. Main Upper Bound $\gamma_{\mathrm{pr}}(G) \le \frac{10}{17} n < 0.5883 n$ -/

private lemma card_pos_of_four_le_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hδ : 4 ≤ G.minDegree) :
    0 < Fintype.card V := by
  have : Nonempty V := by
    by_contra! hE
    have h0 := G.minDegree_of_subsingleton
    omega
  exact Fintype.card_pos

/-- For any finite graph `G` with `4 ≤ G.minDegree`, there exists a paired dominating finset
`S : Finset V` of `G` satisfying `17 * S.card ≤ 10 * Fintype.card V`. -/
theorem exists_isPairedDominatingSet_card_le_of_four_le_minDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 4 ≤ G.minDegree) :
    ∃ S : Finset V, G.IsPairedDominatingSet (S : Set V) ∧
      17 * S.card ≤ 10 * Fintype.card V := by
  obtain ⟨G', hdec, hle, hmin, -, hindep⟩ :=
    exists_le_minDegree_eq_and_isIndepSet_highDegree G (by omega : 1 ≤ 4) hδ
  obtain ⟨S, hPD, hcard⟩ :=
    exists_isPairedDominatingSet_of_forall_exists_isDesirableSet (G := G') fun D hD hw ↦
      exists_isDesirableSet_of_pdGraphWeight_pos hmin.symm.le hindep hD hw
  exact ⟨S, hPD.of_le hle, hcard⟩

/-- Cleared-denominator paired-domination upper bound for any finite graph `G` with
`4 ≤ G.minDegree`: `17 * G.pairedDominationNumber ≤ 10 * Fintype.card V`. -/
theorem seventeen_mul_pairedDominationNumber_le_ten_mul_card
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 4 ≤ G.minDegree) :
    17 * G.pairedDominationNumber ≤ 10 * Fintype.card V := by
  obtain ⟨S, hPD, hcard⟩ := exists_isPairedDominatingSet_card_le_of_four_le_minDegree G hδ
  have hmin := pairedDominationNumber_le_of_isPairedDominatingSet hPD
  omega

/-- If `G` is a finite graph with `4 ≤ G.minDegree`, then
`(G.pairedDominationNumber : ℝ) ≤ (10 / 17 : ℝ) * (Fintype.card V : ℝ)`. -/
theorem pairedDominationNumber_le_ten_seventeenth_card
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 4 ≤ G.minDegree) :
    (G.pairedDominationNumber : ℝ) ≤ (10 / 17 : ℝ) * (Fintype.card V : ℝ) := by
  have h : ((17 * G.pairedDominationNumber : ℕ) : ℝ) ≤ (10 * Fintype.card V : ℕ) :=
    Nat.cast_le.mpr (seventeen_mul_pairedDominationNumber_le_ten_mul_card G hδ)
  push_cast at h
  linarith

/-- If `G` is a finite graph of order $n = |V|$ with `4 ≤ G.minDegree`, then
$\gamma_{\mathrm{pr}}(G) \le \frac{10}{17} n < 0.5883 n$. -/
theorem pairedDominationNumber_le_ten_seventeenth_and_lt_of_four_le_minDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 4 ≤ G.minDegree) :
    (G.pairedDominationNumber : ℝ) ≤ (10 / 17 : ℝ) * (Fintype.card V : ℝ) ∧
      (10 / 17 : ℝ) * (Fintype.card V : ℝ) < (0.5883 : ℝ) * (Fintype.card V : ℝ) := by
  refine ⟨pairedDominationNumber_le_ten_seventeenth_card G hδ, ?_⟩
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (card_pos_of_four_le_minDegree hδ)
  linarith

/-- Strict decimal upper bound `(G.pairedDominationNumber : ℝ) < 0.5883 * (Fintype.card V : ℝ)`
for any finite graph `G` with `4 ≤ G.minDegree`. -/
theorem pairedDominationNumber_lt_of_four_le_minDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 4 ≤ G.minDegree) :
    (G.pairedDominationNumber : ℝ) < (0.5883 : ℝ) * (Fintype.card V : ℝ) := by
  obtain ⟨hle, hlt⟩ := pairedDominationNumber_le_ten_seventeenth_and_lt_of_four_le_minDegree G hδ
  exact hle.trans_lt hlt

/-! ### 3. Bounds on the Asymptotic Constant $c_{\mathrm{pdom}, 4}$ -/

/-- Upper bound $c_{\mathrm{pdom}, 4} \le \frac{10}{17}$ on the asymptotic paired domination
constant for minimum degree `4`. -/
theorem pairedDominationConst_four_le_ten_seventeenth :
    pairedDominationConst 4 ≤ 10 / 17 := by
  rw [pairedDominationConst_le_iff (by omega)]
  intro n G _ hG
  simpa [Fintype.card_fin] using
    pairedDominationNumber_le_ten_seventeenth_card G (isInPairedDomClass_iff.mp hG).2.1

/-- Bounds $\frac{1}{2} \le c_{\mathrm{pdom}, 4} \le \frac{10}{17} = \frac{1}{2} + \frac{3}{34}$
on the asymptotic paired domination constant for minimum degree `4`. -/
theorem one_half_le_pairedDominationConst_four_and_le_ten_seventeenth :
    (1 / 2 : ℝ) ≤ pairedDominationConst 4 ∧
      pairedDominationConst 4 ≤ 10 / 17 ∧
      (10 / 17 : ℝ) = 1 / 2 + 3 / 34 :=
  ⟨one_half_le_pairedDominationConst_four, pairedDominationConst_four_le_ten_seventeenth,
    by norm_num⟩

/-! ### 4. Conjecture Consequences and Intended-Domain Non-Vacuity Witnesses -/

/-- The $\frac{4}{7}|V|$ paired-domination bound (`PairedDomFourSeventhFor`, equal to
$(\frac{10}{17} - \frac{2}{119})|V|$) strengthens the $\frac{10}{17}|V|$ upper bound. -/
theorem pairedDomFourSeventhFor_le_ten_seventeenth_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : G.PairedDomFourSeventhFor) :
    (G.pairedDominationNumber : ℝ) ≤ (10 / 17 : ℝ) * (Fintype.card V : ℝ) := by
  have hsub := pairedDomFourSeventhFor_iff_sub.mp h
  have hnn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  linarith

/-- Assuming `PairedDomMinDegreeFourConjecture`, the asymptotic paired domination constant for
minimum degree `4` satisfies $\frac{1}{2} \le c_{\mathrm{pdom}, 4} \le \frac{4}{7}$. -/
theorem one_half_le_and_le_four_seventh_of_conjecture
    (h : PairedDomMinDegreeFourConjecture) :
    (1 / 2 : ℝ) ≤ pairedDominationConst 4 ∧ pairedDominationConst 4 ≤ 4 / 7 :=
  ⟨one_half_le_pairedDominationConst_four, h.pairedDominationConst_four_le⟩

/-- The $\frac{1}{2}|V|$ paired-domination bound (`PairedDomHalfFor`) implies the $\frac{4}{7}|V|$
bound (`PairedDomFourSeventhFor`). -/
theorem pairedDomFourSeventhFor_of_pairedDomHalfFor {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : G.PairedDomHalfFor) :
    G.PairedDomFourSeventhFor := by
  have hle := pairedDomHalfFor_iff.mp h
  have hnn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  exact pairedDomFourSeventhFor_iff.mpr (by linarith)

/-- Assuming `BipartiteFourRegularPairedDomConjecture`, every finite bipartite $4$-regular graph
`G` satisfies `G.PairedDomFourSeventhFor`. -/
theorem pairedDomFourSeventhFor_of_bipartite_conjecture
    (h : BipartiteFourRegularPairedDomConjecture) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite)
    (hreg : G.IsRegularOfDegree 4) :
    G.PairedDomFourSeventhFor :=
  pairedDomFourSeventhFor_of_pairedDomHalfFor (h.bound G hbip hreg)

/-- Joint non-vacuity witness on the connected non-bipartite $4$-regular graph `bujtasHenningH8` at
$D = \emptyset$: all four hypotheses of `exists_isDesirableSet_of_pdGraphWeight_pos` hold
simultaneously, yielding an $\emptyset$-desirable set in $H_8$. -/
theorem exists_isDesirableSet_empty_bujtasHenningH8 :
    ∃ S : Finset (Fin 4 × Bool), IsDesirableSet bujtasHenningH8 ∅ S := by
  have hemp : ∃ M : (bujtasHenningH8.induce (∅ : Set (Fin 4 × Bool))).Subgraph,
      M.IsPerfectMatching :=
    ⟨⊥, Subgraph.isPerfectMatching_iff.mpr fun x ↦ x.2.elim⟩
  have hw : 0 < pdGraphWeight bujtasHenningH8 ∅ := by
    rw [pdGraphWeight_empty bujtasHenningH8]
    simp
  exact exists_isDesirableSet_of_pdGraphWeight_pos
    minDegree_bujtasHenningH8.symm.le
    isIndepSet_highDegree_bujtasHenningH8
    hemp
    hw

/-- Intended-domain instantiation of the $\frac{10}{17} n < 0.5883 n$ paired-domination bound on
the connected non-bipartite $4$-regular graph `bujtasHenningH8`
($\gamma_{\mathrm{pr}}(H_8) = 4$). -/
theorem pairedDominationNumber_bujtasHenningH8_le_ten_seventeenth_and_lt :
    (bujtasHenningH8.pairedDominationNumber : ℝ) ≤
        (10 / 17 : ℝ) * (Fintype.card (Fin 4 × Bool) : ℝ) ∧
      (10 / 17 : ℝ) * (Fintype.card (Fin 4 × Bool) : ℝ) <
        (0.5883 : ℝ) * (Fintype.card (Fin 4 × Bool) : ℝ) :=
  pairedDominationNumber_le_ten_seventeenth_and_lt_of_four_le_minDegree
    bujtasHenningH8 minDegree_bujtasHenningH8.symm.le

/-- Intended-domain instantiation of the $\frac{10}{17} n < 0.5883 n$ paired-domination bound on
the connected bipartite $4$-regular graph $K_{4,4}$
(`completeBipartiteGraph (Fin 4) (Fin 4)`, $\gamma_{\mathrm{pr}}(K_{4,4}) = 2$). -/
theorem pairedDominationNumber_completeBipartiteGraph_fin_four_le_ten_seventeenth_and_lt :
    ((completeBipartiteGraph (Fin 4) (Fin 4)).pairedDominationNumber : ℝ) ≤
        (10 / 17 : ℝ) * (Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) ∧
      (10 / 17 : ℝ) * (Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) <
        (0.5883 : ℝ) * (Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) := by
  classical
  exact pairedDominationNumber_le_ten_seventeenth_and_lt_of_four_le_minDegree
    (completeBipartiteGraph (Fin 4) (Fin 4))
    (isRegularOfDegree_completeBipartiteGraph_fin_four inferInstance).minDegree_eq.symm.le

end Papers.arxiv_2505_01815
