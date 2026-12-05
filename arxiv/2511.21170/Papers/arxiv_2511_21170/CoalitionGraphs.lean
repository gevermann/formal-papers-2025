module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, Sayinath Udupa N. V., B. R.
   Rakshith, "Secure coalitions in graphs", arXiv:2511.21170, https://arxiv.org/abs/2511.21170.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21170.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Secure Coalition Graphs

Complete formalization under standard Lean axioms of the results on secure coalition graphs
$\mathrm{SCG}(G, \pi)$:
- uniqueness of the `sec`-partition of $K_n$ and isomorphism of $\mathrm{SCG}(K_n, \bot)$ with
  $\overline{K_n}$;
- exact evaluation of $\gamma_s(C_5) = 3$, verification that the singleton partition of $C_5$ is not
  a `sec`-partition and induces the edgeless graph on $5$ vertices, and verification that the
  $4$-part partition $\pi_2 = \{\{0, 4\}, \{2\}, \{1\}, \{3\}\}$ is a `sec`-partition of $C_5$ whose
  secure coalition graph is isomorphic to the star graph $S_4$;
- realization of every finite graph without isolated vertices as $\mathrm{SCG}(H, \pi)$ for a finite
  graph $H$ and a `sec`-partition $\pi$ of $H$;
- the explicit base-plus-auxiliary-plus-non-edge graph construction of order $2n + \overline{m}$ and
  its exact vertex-count and edge-count formulas;
- non-realizability of any finite graph with minimum degree $\delta(G) = 0$ and at least one edge as
  a secure coalition graph, together with the resulting complete characterization of finite graphs
  realizable as secure coalition graphs.

## Main declarations

- **Complete graph and $C_5$ secure coalition graphs**:
  `Papers.arxiv_2511_21170.isSecPartition_top_unique_and_secCoalitionGraph_eq_bot`,
  `Papers.arxiv_2511_21170.secCoalitionGraph_top_bot_iso_bot`,
  `Papers.arxiv_2511_21170.secureDominationNumber_cycleGraph_five`,
  `Papers.arxiv_2511_21170.not_isSecPartition_cycleGraph_five_bot`,
  `Papers.arxiv_2511_21170.secCoalitionGraph_cycleGraph_five_bot_eq_bot`,
  `Papers.arxiv_2511_21170.c5Pi2`,
  `Papers.arxiv_2511_21170.c5Pi2_parts`,
  `Papers.arxiv_2511_21170.isSecPartition_cycleGraph_five_c5Pi2`,
  `Papers.arxiv_2511_21170.secCoalitionGraphCycleGraphFiveC5Pi2IsoStar`,
  `Papers.arxiv_2511_21170.secCoalitionGraph_cycleGraph_five_c5Pi2_iso_starGraph`,
  `Papers.arxiv_2511_21170.card_edgeFinset_secCoalitionGraph_cycleGraph_five_c5Pi2`.
- **Realization of graphs without isolated vertices**:
  `Papers.arxiv_2511_21170.exists_secCoalitionGraph_iso`.
- **Explicit $2n + \overline{m}$ graph construction and order/size formulas**:
  `Papers.arxiv_2511_21170.PaperRealizerVert`,
  `Papers.arxiv_2511_21170.paperRealizerGraph`,
  `Papers.arxiv_2511_21170.paperRealizerGraph_adj_inl_inl`,
  `Papers.arxiv_2511_21170.paperRealizerGraph_adj_inl_inr`,
  `Papers.arxiv_2511_21170.paperRealizerGraph_adj_inr_inl`,
  `Papers.arxiv_2511_21170.paperRealizerGraph_adj_inr_inr`,
  `Papers.arxiv_2511_21170.card_edgeFinset_add_compl_eq_choose_two`,
  `Papers.arxiv_2511_21170.card_paperRealizerVert`,
  `Papers.arxiv_2511_21170.card_edgeFinset_paperRealizerGraph`,
  `Papers.arxiv_2511_21170.paperRealizerK2Partition`,
  `Papers.arxiv_2511_21170.isSecureDominatingSet_paperRealizerGraph_top_fin_two_part`,
  `Papers.arxiv_2511_21170.not_isSecPartition_paperRealizerGraph_top_fin_two`,
  `Papers.arxiv_2511_21170.secCoalitionGraph_paperRealizerGraph_top_fin_two_eq_bot`.
- **Non-realizability for $\delta(G) = 0$ with edges and full characterization**:
  `Papers.arxiv_2511_21170.not_exists_secCoalitionGraph_iso_of_minDegree_eq_zero`,
  `Papers.arxiv_2511_21170.exists_secCoalitionGraph_iso_iff`.

## Source correspondence

Corresponds to Section 5 of `securecoalitioningraphsupdated.tex`
(`arXiv:2511.21170`, lines 532–579):
- Section 5 introductory examples on $K_n$ and $C_5$ (line 536):
  `isSecPartition_top_unique_and_secCoalitionGraph_eq_bot`, `secCoalitionGraph_top_bot_iso_bot`,
  `secureDominationNumber_cycleGraph_five`, `not_isSecPartition_cycleGraph_five_bot`,
  `secCoalitionGraph_cycleGraph_five_bot_eq_bot`, `c5Pi2`, `isSecPartition_cycleGraph_five_c5Pi2`,
  `secCoalitionGraph_cycleGraph_five_c5Pi2_iso_starGraph`.
- Section 5, Theorem 5.1 (`\label{spi}`, lines 539–569): `exists_secCoalitionGraph_iso`.
- Section 5, explicit graph $H$ of order $2n + \overline{m}$ and size formula (lines 551–570):
  `PaperRealizerVert`, `paperRealizerGraph`, `card_edgeFinset_add_compl_eq_choose_two`,
  `card_paperRealizerVert`, `card_edgeFinset_paperRealizerGraph`.
- Section 5, Theorem 5.2 (lines 571–578): `not_exists_secCoalitionGraph_iso_of_minDegree_eq_zero`,
  together with the combined characterization `exists_secCoalitionGraph_iso_iff`.

## Formalization Notes

Two discrepancies in Section 5 of `arXiv:2511.21170` are documented and verified by compiling
witnesses:
1. **Section 5 introductory examples on $C_5$ (line 536)**: The text states that the singleton
   partition $\pi_1$ of $C_5 = (v_1, v_2, v_3, v_4, v_5, v_1)$ gives
   $\mathrm{SCG}(C_5, \pi_1) \cong 2 P_3$ and that
   $\pi_2 = \{\{v_1, v_5\}, \{v_3\}, \{v_2\}, \{v_4\}\}$ gives
   $\mathrm{SCG}(C_5, \pi_2) \cong S_4 + e$. Those coalition graphs correspond to ordinary
   dominating coalitions ($\gamma(C_5) = 2$): for secure domination one has $\gamma_s(C_5) = 3$
   (`secureDominationNumber_cycleGraph_five`), so no two singletons form a secure coalition in
   $C_5$. Consequently, the singleton partition $\bot$ is not a `sec`-partition of $C_5$
   (`not_isSecPartition_cycleGraph_five_bot`) and $\mathrm{SCG}(C_5, \bot)$ is edgeless on $5$
   vertices (`secCoalitionGraph_cycleGraph_five_bot_eq_bot`, whereas $2 P_3$ has $6$ vertices),
   while $\pi_2$ is a `sec`-partition of $C_5$ (`isSecPartition_cycleGraph_five_c5Pi2`) with
   $\mathrm{SCG}(C_5, \pi_2) \cong S_4$ of size $3$
   (`secCoalitionGraph_cycleGraph_five_c5Pi2_iso_starGraph`,
   `card_edgeFinset_secCoalitionGraph_cycleGraph_five_c5Pi2`) rather than $S_4 + e$ of size $4$.
2. **Proof construction in Theorem 5.1 (`\label{spi}`, lines 551–569) for $G = K_2$**: The
   theorem statement holds for every finite graph without isolated vertices, including $K_2$, and is
   proved in full generality in `exists_secCoalitionGraph_iso`. In the specific graph $H$ of order
   $2n + \overline{m}$ constructed on lines 551–562 (`paperRealizerGraph`), when $G = K_2$
   ($n = 2$, $\overline{m} = 0$, $\delta(K_2) = 1$) there are no non-edge vertices $y_{jk}$, so the
   constructed partition $\pi = \{V_1, V_2\}$ with $V_i = \{v_i, u_i\}$ (`paperRealizerK2Partition`)
   is uniquely determined, and each part $V_i$ already securely dominates $H \cong P_4$
   (`isSecureDominatingSet_paperRealizerGraph_top_fin_two_part`). Hence $\pi$ is not a
   `sec`-partition of $H$ (`not_isSecPartition_paperRealizerGraph_top_fin_two`) and
   $\mathrm{SCG}(H, \pi)$ is edgeless (`secCoalitionGraph_paperRealizerGraph_top_fin_two_eq_bot`).
   Adding two guard vertices per vertex of $G$ (`exists_secCoalitionGraph_iso`) prevents individual
   parts from securely dominating $H$ uniformly for all orders, including $K_2$ and graphs with
   universal vertices.
-/

@[expose] public section

namespace Papers.arxiv_2511_21170

universe u w

/-! ### 1. Surjective Fiber Partitions -/

section FiberPartition

/-- The fiber of `proj : W → V` over `v : V` as a `Finset W`. -/
private def fiberFinset {W V : Type*} [Fintype W] [DecidableEq V] (proj : W → V) (v : V) :
    Finset W :=
  Finset.univ.filter fun w ↦ proj w = v

@[simp]
private lemma mem_fiberFinset {W V : Type*} [Fintype W] [DecidableEq V]
    {proj : W → V} {v : V} {w : W} :
    w ∈ fiberFinset proj v ↔ proj w = v := by
  simp [fiberFinset]

private lemma coe_fiberFinset {W V : Type*} [Fintype W] [DecidableEq V]
    (proj : W → V) (v : V) :
    (fiberFinset proj v : Set W) = {w : W | proj w = v} := by
  ext w
  simp

private lemma fiberFinset_nonempty {W V : Type*} [Fintype W] [DecidableEq V]
    {proj : W → V} (hsurj : Function.Surjective proj) (v : V) :
    (fiberFinset proj v).Nonempty := by
  obtain ⟨w, hw⟩ := hsurj v
  exact ⟨w, mem_fiberFinset.mpr hw⟩

private lemma fiberFinset_injective {W V : Type*} [Fintype W] [DecidableEq V]
    {proj : W → V} (hsurj : Function.Surjective proj) :
    Function.Injective (fiberFinset proj) := by
  intro u v huv
  obtain ⟨w, hw⟩ := hsurj u
  have hmem : w ∈ fiberFinset proj v := huv ▸ mem_fiberFinset.mpr hw
  exact hw.symm.trans (mem_fiberFinset.mp hmem)

private lemma disjoint_fiberFinset {W V : Type*} [Fintype W] [DecidableEq V]
    {proj : W → V} {u v : V} (huv : u ≠ v) :
    Disjoint (fiberFinset proj u : Set W) (fiberFinset proj v : Set W) := by
  refine Set.disjoint_left.mpr fun w hwu hwv ↦ huv ?_
  rw [Finset.mem_coe, mem_fiberFinset] at hwu hwv
  exact hwu.symm.trans hwv

/-- Partition of `Finset.univ : Finset W` into the fibers of a surjective map `proj : W → V`. -/
private def fiberFinpartition {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (proj : W → V) (hsurj : Function.Surjective proj) :
    Finpartition (Finset.univ : Finset W) :=
  Finpartition.ofExistsUnique
    (Finset.univ.image (fiberFinset proj))
    (by intro _ _; exact Finset.subset_univ _)
    (by
      intro w _
      refine ⟨fiberFinset proj (proj w),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), mem_fiberFinset.mpr rfl⟩,
        fun t ⟨ht, hwt⟩ ↦ ?_⟩
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
      rw [mem_fiberFinset.mp hwt])
    (by
      intro hempty
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hempty
      exact (fiberFinset_nonempty hsurj v).ne_empty hv)

@[simp]
private lemma parts_fiberFinpartition {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V]
    [DecidableEq V] (proj : W → V) (hsurj : Function.Surjective proj) :
    (fiberFinpartition proj hsurj).parts = Finset.univ.image (fiberFinset proj) := rfl

/-- Canonical bijection between `V` and the parts of `fiberFinpartition proj hsurj`. -/
private noncomputable def fiberPartsEquiv {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V]
    [DecidableEq V] (proj : W → V) (hsurj : Function.Surjective proj) :
    V ≃ (fiberFinpartition proj hsurj).parts where
  toFun v := ⟨fiberFinset proj v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  invFun A :=
    have hmem : ∃ v : V, fiberFinset proj v = A.1 := by
      simpa [parts_fiberFinpartition] using A.2
    Classical.choose hmem
  left_inv v := by
    dsimp only
    exact fiberFinset_injective hsurj (Classical.choose_spec
      (show ∃ u : V, fiberFinset proj u = fiberFinset proj v from ⟨v, rfl⟩))
  right_inv A := by
    ext1
    exact Classical.choose_spec (by simpa [parts_fiberFinpartition] using A.2)

private lemma coe_fiberPartsEquiv_apply {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V]
    [DecidableEq V] (proj : W → V) (hsurj : Function.Surjective proj) (v : V) :
    ((fiberPartsEquiv proj hsurj v).1 : Finset W) = fiberFinset proj v := rfl

end FiberPartition

/-! ### 2. Complete Graph Uniqueness and Cycle $C_5$ Examples -/

section Examples

/-- The complete graph `⊤` admits `⊥` as its unique `sec`-partition, and its associated secure
coalition graph is edgeless (`⊥`). -/
theorem isSecPartition_top_unique_and_secCoalitionGraph_eq_bot
    {V : Type*} [Fintype V] [DecidableEq V] :
    (∀ π : Finpartition (Finset.univ : Finset V), IsSecPartition (⊤ : SimpleGraph V) π ↔ π = ⊥) ∧
      secCoalitionGraph (⊤ : SimpleGraph V) ⊥ = ⊥ :=
  ⟨isSecPartition_top_iff, secCoalitionGraph_top ⊥⟩

/-- The secure coalition graph of the complete graph `⊤` with respect to its unique `sec`-partition
`⊥` is isomorphic to the edgeless graph `⊥` on `V`. -/
theorem secCoalitionGraph_top_bot_iso_bot {V : Type*} [Fintype V] [DecidableEq V] :
    Nonempty (secCoalitionGraph (⊤ : SimpleGraph V) ⊥ ≃g (⊥ : SimpleGraph V)) := by
  let toPart : V → (⊥ : Finpartition (Finset.univ : Finset V)).parts := fun v ↦
    ⟨{v}, Finpartition.mem_bot_iff.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  have hbij : Function.Bijective toPart := by
    refine ⟨fun u v huv ↦ ?_, fun A ↦ ?_⟩
    · have hset : ({u} : Finset V) = {v} := congrArg Subtype.val huv
      exact Finset.singleton_injective hset
    · obtain ⟨v, _, hv⟩ := Finpartition.mem_bot_iff.mp A.2
      exact ⟨v, Subtype.ext hv⟩
  refine ⟨{ toEquiv := (Equiv.ofBijective toPart hbij).symm, map_rel_iff' := ?_ }⟩
  intro A B
  simp [secCoalitionGraph_top]

private lemma cycleGraph_five_ne_top : SimpleGraph.cycleGraph 5 ≠ ⊤ := by
  simp [SimpleGraph.cycleGraph_eq_top_iff]

private lemma not_isDominatingSet_cycleGraph_five_adj_pair (i : Fin 5) :
    ¬ (SimpleGraph.cycleGraph 5).IsDominatingSet ({i, i + 1} : Set (Fin 5)) := by
  intro hdom
  have hnotMem : i + 3 ∉ ({i, i + 1} : Set (Fin 5)) := by
    fin_cases i <;> decide
  obtain ⟨w, hw, hadj⟩ := ((SimpleGraph.cycleGraph 5).isDominatingSet_iff _).mp hdom (i + 3) hnotMem
  revert hw hadj
  fin_cases i <;> intro hw hadj <;> revert hw hadj <;> fin_cases w <;> decide

private lemma not_isSecureDominatingSet_cycleGraph_five_dist_two_pair (i : Fin 5) :
    ¬ IsSecureDominatingSet (SimpleGraph.cycleGraph 5) ({i, i + 2} : Set (Fin 5)) := by
  intro hsd
  have hnotMem : i + 1 ∉ ({i, i + 2} : Set (Fin 5)) := by
    fin_cases i <;> decide
  obtain ⟨v, hv, _, hdom⟩ := hsd.2 (i + 1) hnotMem
  rcases hv with rfl | hvi2
  · have hswap : (({v, v + 2} : Set (Fin 5)) \ {v}) ∪ {v + 1} = {v + 1, (v + 1) + 1} := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert x
      fin_cases v <;> decide
    rw [hswap] at hdom
    exact not_isDominatingSet_cycleGraph_five_adj_pair (v + 1) hdom
  · rw [Set.mem_singleton_iff] at hvi2
    subst hvi2
    have hswap : (({i, i + 2} : Set (Fin 5)) \ {i + 2}) ∪ {i + 1} = {i, i + 1} := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert x
      fin_cases i <;> decide
    rw [hswap] at hdom
    exact not_isDominatingSet_cycleGraph_five_adj_pair i hdom

private lemma not_isSecureDominatingSet_cycleGraph_five_pair {x y : Fin 5} (hxy : x ≠ y) :
    ¬ IsSecureDominatingSet (SimpleGraph.cycleGraph 5) ({x, y} : Set (Fin 5)) := by
  have hcases :
      y = x + 1 ∨ x = y + 1 ∨ y = x + 2 ∨ x = y + 2 := by
    revert hxy
    fin_cases x <;> fin_cases y <;> decide
  rcases hcases with rfl | rfl | rfl | rfl
  · exact fun h ↦ not_isDominatingSet_cycleGraph_five_adj_pair x h.isDominatingSet
  · rw [Set.pair_comm]
    exact fun h ↦ not_isDominatingSet_cycleGraph_five_adj_pair y h.isDominatingSet
  · exact not_isSecureDominatingSet_cycleGraph_five_dist_two_pair x
  · rw [Set.pair_comm]
    exact not_isSecureDominatingSet_cycleGraph_five_dist_two_pair y

private lemma not_isSecureDominatingSet_cycleGraph_five_of_card_le_two
    {S : Finset (Fin 5)} (hcard : S.card ≤ 2) :
    ¬ IsSecureDominatingSet (SimpleGraph.cycleGraph 5) (S : Set (Fin 5)) := by
  intro hsd
  rcases h : S.card with _ | _ | _ | n
  · rw [Finset.card_eq_zero.mp h, Finset.coe_empty, isSecureDominatingSet_empty_iff] at hsd
    exact not_isEmpty_of_nonempty (Fin 5) hsd
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
    rw [Finset.coe_singleton, isSecureDominatingSet_singleton_iff] at hsd
    exact cycleGraph_five_ne_top hsd
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    have hpair : (({x, y} : Finset (Fin 5)) : Set (Fin 5)) = {x, y} := by simp
    rw [hpair] at hsd
    exact not_isSecureDominatingSet_cycleGraph_five_pair hxy hsd
  · omega

private lemma isSecureDominatingSet_cycleGraph_five_zero_four_two :
    IsSecureDominatingSet (SimpleGraph.cycleGraph 5)
      (({0, 4, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
  decide

/-- The secure domination number of the $5$-cycle `SimpleGraph.cycleGraph 5` is `3`. -/
theorem secureDominationNumber_cycleGraph_five :
    secureDominationNumber (SimpleGraph.cycleGraph 5) = 3 := by
  refine le_antisymm ?_ ?_
  · have hcard : ({0, 4, 2} : Finset (Fin 5)).card = 3 := by decide
    exact hcard ▸ secureDominationNumber_le_of_isSecureDominatingSet
      isSecureDominatingSet_cycleGraph_five_zero_four_two
  · obtain ⟨S, hS, hcard⟩ :=
      exists_isSecureDominatingSet_card_eq_secureDominationNumber (SimpleGraph.cycleGraph 5)
    rw [← hcard]
    by_contra! hlt
    exact not_isSecureDominatingSet_cycleGraph_five_of_card_le_two (by omega) hS

/-- On `SimpleGraph.cycleGraph 5`, the secure coalition graph of the singleton partition `⊥` is
edgeless (`⊥`), because every union of two singletons has cardinality `2 < 3 = γ_s(C_5)`. -/
theorem secCoalitionGraph_cycleGraph_five_bot_eq_bot :
    secCoalitionGraph (SimpleGraph.cycleGraph 5) ⊥ = ⊥ := by
  ext A B
  simp only [secCoalitionGraph_adj_iff, SimpleGraph.bot_adj, iff_false]
  intro hcoal
  obtain ⟨x, _, hx⟩ := Finpartition.mem_bot_iff.mp A.2
  obtain ⟨y, _, hy⟩ := Finpartition.mem_bot_iff.mp B.2
  have hle := hcoal.secureDominationNumber_le_card_add_card
  rw [secureDominationNumber_cycleGraph_five, ← hx, ← hy, Finset.card_singleton,
    Finset.card_singleton] at hle
  omega

/-- The singleton partition `⊥` is not a `sec`-partition of `SimpleGraph.cycleGraph 5`. -/
theorem not_isSecPartition_cycleGraph_five_bot :
    ¬ IsSecPartition (SimpleGraph.cycleGraph 5) ⊥ := by
  rw [isSecPartition_iff_of_ne_top cycleGraph_five_ne_top]
  intro h
  have hmem : ({0} : Finset (Fin 5)) ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 5))).parts :=
    Finpartition.mem_bot_iff.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  obtain ⟨B, hB, hcoal⟩ := h {0} hmem
  have hadj : (secCoalitionGraph (SimpleGraph.cycleGraph 5) ⊥).Adj ⟨{0}, hmem⟩ ⟨B, hB⟩ := hcoal
  rw [secCoalitionGraph_cycleGraph_five_bot_eq_bot] at hadj
  exact hadj

/-- The $4$-part vertex partition `{{0, 4}, {2}, {1}, {3}}` of `SimpleGraph.cycleGraph 5`. -/
def c5Pi2 : Finpartition (Finset.univ : Finset (Fin 5)) where
  parts := {{0, 4}, {2}, {1}, {3}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    revert a ha b hb hab
    decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Explicit part set of `c5Pi2`, matching `{{0, 4}, {2}, {1}, {3}}`. -/
theorem c5Pi2_parts : c5Pi2.parts = {{0, 4}, {2}, {1}, {3}} := rfl

private def c5Pi2PartOf : Fin 4 → Finset (Fin 5)
  | 0 => {0, 4}
  | 1 => {2}
  | 2 => {1}
  | 3 => {3}

private lemma c5Pi2PartOf_mem (i : Fin 4) : c5Pi2PartOf i ∈ c5Pi2.parts := by
  revert i
  decide

private lemma isSecureCoalition_cycleGraph_five_c5Pi2_iff (i j : Fin 4) :
    IsSecureCoalition (SimpleGraph.cycleGraph 5)
      (c5Pi2PartOf i : Set (Fin 5))
      (c5Pi2PartOf j : Set (Fin 5)) ↔
      i ≠ j ∧ (i = 0 ∨ j = 0) := by
  revert i j
  decide

/-- The partition `c5Pi2` (`{{0, 4}, {2}, {1}, {3}}`) is a `sec`-partition of
`SimpleGraph.cycleGraph 5`. -/
theorem isSecPartition_cycleGraph_five_c5Pi2 :
    IsSecPartition (SimpleGraph.cycleGraph 5) c5Pi2 := by
  refine IsSecPartition.of_forall_partner fun A hA ↦ ?_
  have hidx : ∃ i : Fin 4, c5Pi2PartOf i = A := by
    revert A hA
    decide
  obtain ⟨i, rfl⟩ := hidx
  by_cases hi : i = 0
  · subst hi
    refine ⟨c5Pi2PartOf 1, c5Pi2PartOf_mem 1, ?_⟩
    exact (isSecureCoalition_cycleGraph_five_c5Pi2_iff 0 1).mpr ⟨by decide, Or.inl rfl⟩
  · refine ⟨c5Pi2PartOf 0, c5Pi2PartOf_mem 0, ?_⟩
    exact (isSecureCoalition_cycleGraph_five_c5Pi2_iff i 0).mpr ⟨hi, Or.inr rfl⟩

/-- Explicit isomorphism between `secCoalitionGraph (SimpleGraph.cycleGraph 5) c5Pi2` and the
$4$-vertex star graph `SimpleGraph.starGraph (0 : Fin 4)`. -/
def secCoalitionGraphCycleGraphFiveC5Pi2IsoStar :
    secCoalitionGraph (SimpleGraph.cycleGraph 5) c5Pi2 ≃g SimpleGraph.starGraph (0 : Fin 4) where
  toFun A :=
    if A.1 = {0, 4} then 0
    else if A.1 = {2} then 1
    else if A.1 = {1} then 2
    else 3
  invFun i :=
    match i with
    | 0 => ⟨{0, 4}, by decide⟩
    | 1 => ⟨{2}, by decide⟩
    | 2 => ⟨{1}, by decide⟩
    | 3 => ⟨{3}, by decide⟩
  left_inv := by
    rintro ⟨A, hA⟩
    ext1
    revert A hA
    decide
  right_inv := by
    intro i
    fin_cases i <;> decide
  map_rel_iff' := by
    rintro ⟨A, hA⟩ ⟨B, hB⟩
    revert A hA B hB
    decide

/-- The secure coalition graph of `SimpleGraph.cycleGraph 5` with respect to `c5Pi2` is isomorphic
to the star graph `SimpleGraph.starGraph (0 : Fin 4)`. -/
theorem secCoalitionGraph_cycleGraph_five_c5Pi2_iso_starGraph :
    Nonempty (secCoalitionGraph (SimpleGraph.cycleGraph 5) c5Pi2 ≃g
      SimpleGraph.starGraph (0 : Fin 4)) :=
  ⟨secCoalitionGraphCycleGraphFiveC5Pi2IsoStar⟩

/-- The secure coalition graph `secCoalitionGraph (SimpleGraph.cycleGraph 5) c5Pi2` has `3` edges
(rather than `4`). -/
theorem card_edgeFinset_secCoalitionGraph_cycleGraph_five_c5Pi2 :
    (secCoalitionGraph (SimpleGraph.cycleGraph 5) c5Pi2).edgeFinset.card = 3 := by
  have hcard :
      (secCoalitionGraph (SimpleGraph.cycleGraph 5) c5Pi2).edgeFinset.card =
        (SimpleGraph.starGraph (0 : Fin 4)).edgeFinset.card := by
    simp only [SimpleGraph.edgeFinset_card]
    exact Fintype.card_congr secCoalitionGraphCycleGraphFiveC5Pi2IsoStar.mapEdgeSet
  rw [hcard]
  decide

end Examples

/-! ### 3. Every Graph Without Isolated Vertices is a Secure Coalition Graph -/

section Realization

/-- Non-edge blocker triples `(r, j, k)` for a graph `G`: `j` and `k` are distinct non-adjacent
vertices of `G`, and `r` is a third vertex distinct from `j` and `k` designating the fiber part into
which the blocker is placed. -/
private def RealizerBlocker {V : Type u} (G : SimpleGraph V) : Type u :=
  { t : V × V × V // t.2.1 ≠ t.2.2 ∧ ¬ G.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 }

/-- Carrier vertex type `(V × Fin 4) ⊕ RealizerBlocker G` (in the same universe `Type u`) for
realizing an arbitrary isolate-free finite graph `G` as a secure coalition graph. -/
private abbrev RealizerVert {V : Type u} (G : SimpleGraph V) : Type u :=
  (V × Fin 4) ⊕ RealizerBlocker G

/-- Symmetric adjacency relation on `RealizerVert G`:
- base vertices `(v, 0)` form a clique and are adjacent to all `(u, c)` with `u ≠ v`;
- guard layers `c ∈ {1, 2, 3}` have no internal edges among themselves;
- each blocker `(r, j, k)` is adjacent to `(w, 0)` and `(w, 1)` for all `w ∉ {j, k}`. -/
private def realizerAdj {V : Type u} (G : SimpleGraph V) :
    RealizerVert G → RealizerVert G → Prop
  | .inl (u, a), .inl (v, b) => u ≠ v ∧ (a = 0 ∨ b = 0)
  | .inl (w, c), .inr b => (c = 0 ∨ c = 1) ∧ w ≠ b.1.2.1 ∧ w ≠ b.1.2.2
  | .inr b, .inl (w, c) => (c = 0 ∨ c = 1) ∧ w ≠ b.1.2.1 ∧ w ≠ b.1.2.2
  | .inr _, .inr _ => False

/-- The realization graph on `RealizerVert G`. -/
private def realizerGraph {V : Type u} (G : SimpleGraph V) : SimpleGraph (RealizerVert G) where
  Adj := realizerAdj G
  symm := ⟨fun x y h ↦ by
    cases x with
    | inl ua =>
      cases y with
      | inl vb => exact ⟨h.1.symm, h.2.symm⟩
      | inr b => exact h
    | inr b =>
      cases y with
      | inl wc => exact h
      | inr b' => exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl ua => exact h.1 rfl
    | inr b => exact h⟩

/-- Fiber projection `RealizerVert G → V` assigning `(v, c) ↦ v` and `(r, j, k) ↦ r`. -/
private def realizerProj {V : Type u} {G : SimpleGraph V} : RealizerVert G → V
  | .inl (v, _) => v
  | .inr b => b.1.1

private lemma realizerProj_surjective {V : Type u} (G : SimpleGraph V) :
    Function.Surjective (realizerProj (G := G)) :=
  fun v ↦ ⟨.inl (v, 0), rfl⟩

private instance instFintypeRealizerBlocker {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype (RealizerBlocker G) :=
  Subtype.fintype fun t : V × V × V ↦
    t.2.1 ≠ t.2.2 ∧ ¬ G.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2

private instance instDecidableEqRealizerBlocker {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) :
    DecidableEq (RealizerBlocker G) :=
  inferInstanceAs (DecidableEq { t : V × V × V //
    t.2.1 ≠ t.2.2 ∧ ¬ G.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 })

section RealizerLemmas

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No individual fiber `fiberFinset realizerProj v` is a secure dominating set of
`realizerGraph G` when `v` has at least one neighbor in `G`. -/
private lemma not_isSecureDominatingSet_realizer_fiber
    (hiso : ∀ x : V, ∃ y : V, G.Adj x y) (v : V) :
    ¬ IsSecureDominatingSet (realizerGraph G)
      (fiberFinset (realizerProj (G := G)) v : Set (RealizerVert G)) := by
  obtain ⟨u, hadj_vu⟩ := hiso v
  have huv : u ≠ v := (G.ne_of_adj hadj_vu).symm
  intro hsd
  set S : Set (RealizerVert G) :=
    (fiberFinset (realizerProj (G := G)) v : Set (RealizerVert G))
  have hx_notMem : (Sum.inl (u, 2) : RealizerVert G) ∉ S := by
    simp [S, coe_fiberFinset, realizerProj, huv]
  obtain ⟨y, hyS, hadj_xy, hdom⟩ := hsd.2 (.inl (u, 2)) hx_notMem
  have hy_eq : y = .inl (v, 0) := by
    cases y with
    | inl wc =>
      rcases wc with ⟨w, c⟩
      have hwv : w = v := by simpa [S, coe_fiberFinset, realizerProj] using hyS
      subst hwv
      have hc : (2 : Fin 4) = 0 ∨ c = 0 := hadj_xy.2
      rcases hc with h20 | rfl
      · exact absurd h20 (by decide)
      · rfl
    | inr b =>
      have hc : (2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1 := hadj_xy.1
      exact absurd hc (by decide)
  subst hy_eq
  have hz_notMem : (Sum.inl (u, 3) : RealizerVert G) ∉ (S \ {.inl (v, 0)}) ∪ {.inl (u, 2)} := by
    simp [S, coe_fiberFinset, realizerProj, huv]
  obtain ⟨q, hqMem, hadj_zq⟩ := ((realizerGraph G).isDominatingSet_iff _).mp hdom
    (.inl (u, 3)) hz_notMem
  cases q with
  | inl wc =>
    rcases wc with ⟨w, c⟩
    have hc : (3 : Fin 4) = 0 ∨ c = 0 := hadj_zq.2
    have hc0 : c = 0 := hc.resolve_left (by decide)
    subst hc0
    rcases hqMem with ⟨hqS, hqNe⟩ | hqEq
    · have hwv : w = v := by simpa [S, coe_fiberFinset, realizerProj] using hqS
      exact hqNe (by simp [hwv])
    · simp at hqEq
  | inr b =>
    have hc : (3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1 := hadj_zq.1
    exact absurd hc (by decide)

/-- If `j ≠ k` and `¬ G.Adj j k`, the union of fibers over `j` and `k` fails to dominate the
blocker vertex `(r, j, k)` obtained from a neighbor `r` of `j` in `G`. -/
private lemma not_isSecureCoalition_realizer_of_not_adj
    (hiso : ∀ x : V, ∃ y : V, G.Adj x y) {j k : V} (hjk : j ≠ k) (hnadj : ¬ G.Adj j k) :
    ¬ IsSecureCoalition (realizerGraph G)
      (fiberFinset (realizerProj (G := G)) j : Set (RealizerVert G))
      (fiberFinset (realizerProj (G := G)) k : Set (RealizerVert G)) := by
  obtain ⟨r, hadj_jr⟩ := hiso j
  have hrj : r ≠ j := (G.ne_of_adj hadj_jr).symm
  have hrk : r ≠ k := fun heq ↦ hnadj (heq ▸ hadj_jr)
  let b : RealizerBlocker G := ⟨(r, j, k), hjk, hnadj, hrj, hrk⟩
  intro hcoal
  have hdom := hcoal.isSecureDominatingSet_union.isDominatingSet
  have hb_notMem :
      (Sum.inr b : RealizerVert G) ∉
        (fiberFinset (realizerProj (G := G)) j : Set (RealizerVert G)) ∪
          (fiberFinset (realizerProj (G := G)) k : Set (RealizerVert G)) := by
    simp [coe_fiberFinset, realizerProj, b, hrj, hrk]
  obtain ⟨q, hqMem, hadj_bq⟩ :=
    ((realizerGraph G).isDominatingSet_iff _).mp hdom (.inr b) hb_notMem
  cases q with
  | inl wc =>
    rcases wc with ⟨w, c⟩
    have hw_not : w ≠ j ∧ w ≠ k := ⟨hadj_bq.2.1, hadj_bq.2.2⟩
    rcases hqMem with hqj | hqk
    · have hwj : w = j := by simpa [coe_fiberFinset, realizerProj] using hqj
      exact hw_not.1 hwj
    · have hwk : w = k := by simpa [coe_fiberFinset, realizerProj] using hqk
      exact hw_not.2 hwk
  | inr b' =>
    exact hadj_bq

/-- For any edge `G.Adj a b`, the set `insert (.inl (a, 1)) (fiberFinset realizerProj b)` already
dominates all of `realizerGraph G`. -/
private lemma isDominatingSet_insert_guard_union_fiber {a b : V} (hab : G.Adj a b) :
    (realizerGraph G).IsDominatingSet
      (insert (Sum.inl (a, 1) : RealizerVert G)
        (fiberFinset (realizerProj (G := G)) b : Set (RealizerVert G))) := by
  have hne_ab : a ≠ b := G.ne_of_adj hab
  rw [(realizerGraph G).isDominatingSet_iff]
  intro z hz
  cases z with
  | inl wc =>
    rcases wc with ⟨w, c⟩
    have hwb : w ≠ b := fun heq ↦ hz (Or.inr (by simp [coe_fiberFinset, realizerProj, heq]))
    refine ⟨.inl (b, 0), Or.inr (by simp [coe_fiberFinset, realizerProj]), ?_⟩
    exact ⟨hwb, Or.inr rfl⟩
  | inr d =>
    have hd_not_adj : ¬ G.Adj d.1.2.1 d.1.2.2 := d.2.2.1
    by_cases hb_avoid : b ≠ d.1.2.1 ∧ b ≠ d.1.2.2
    · refine ⟨.inl (b, 0), Or.inr (by simp [coe_fiberFinset, realizerProj]), ?_⟩
      exact ⟨Or.inl rfl, hb_avoid.1, hb_avoid.2⟩
    · have ha_avoid : a ≠ d.1.2.1 ∧ a ≠ d.1.2.2 := by
        constructor <;> intro ha_eq
        · subst ha_eq
          have hb_eq : b = d.1.2.2 := by
            by_contra hbn
            exact hb_avoid ⟨hne_ab.symm, hbn⟩
          subst hb_eq
          exact hd_not_adj hab
        · subst ha_eq
          have hb_eq : b = d.1.2.1 := by
            by_contra hbn
            exact hb_avoid ⟨hbn, hne_ab.symm⟩
          subst hb_eq
          exact hd_not_adj hab.symm
      exact ⟨.inl (a, 1), Or.inl rfl, Or.inr rfl, ha_avoid.1, ha_avoid.2⟩

/-- If `G.Adj j k`, the fibers over `j` and `k` form a secure coalition in `realizerGraph G`. -/
private lemma isSecureCoalition_realizer_of_adj
    (hiso : ∀ x : V, ∃ y : V, G.Adj x y) {j k : V} (hjk_adj : G.Adj j k) :
    IsSecureCoalition (realizerGraph G)
      (fiberFinset (realizerProj (G := G)) j : Set (RealizerVert G))
      (fiberFinset (realizerProj (G := G)) k : Set (RealizerVert G)) := by
  have hjk : j ≠ k := G.ne_of_adj hjk_adj
  set Sj : Set (RealizerVert G) := (fiberFinset (realizerProj (G := G)) j : Set (RealizerVert G))
  set Sk : Set (RealizerVert G) := (fiberFinset (realizerProj (G := G)) k : Set (RealizerVert G))
  refine ⟨disjoint_fiberFinset hjk,
    not_isSecureDominatingSet_realizer_fiber hiso j,
    not_isSecureDominatingSet_realizer_fiber hiso k, ?_⟩
  rw [isSecureDominatingSet_iff_forall]
  intro u hu
  have hdom_drop_j : ∀ w : RealizerVert G,
      (realizerGraph G).IsDominatingSet (((Sj ∪ Sk) \ {.inl (j, 0)}) ∪ {w}) := by
    intro w
    refine (isDominatingSet_insert_guard_union_fiber hjk_adj).mono ?_
    rintro x (rfl | hxk)
    · exact Or.inl ⟨Or.inl (by simp [Sj, coe_fiberFinset, realizerProj]), by simp⟩
    · refine Or.inl ⟨Or.inr hxk, ?_⟩
      have hproj : realizerProj x = k := by simpa [Sk, coe_fiberFinset] using hxk
      intro hxeq
      rw [Set.mem_singleton_iff] at hxeq
      rw [hxeq] at hproj
      exact hjk hproj
  have hdom_drop_k : ∀ w : RealizerVert G,
      (realizerGraph G).IsDominatingSet (((Sj ∪ Sk) \ {.inl (k, 0)}) ∪ {w}) := by
    intro w
    refine (isDominatingSet_insert_guard_union_fiber hjk_adj.symm).mono ?_
    rintro x (rfl | hxj)
    · exact Or.inl ⟨Or.inr (by simp [Sk, coe_fiberFinset, realizerProj]), by simp⟩
    · refine Or.inl ⟨Or.inl hxj, ?_⟩
      have hproj : realizerProj x = j := by simpa [Sj, coe_fiberFinset] using hxj
      intro hxeq
      rw [Set.mem_singleton_iff] at hxeq
      rw [hxeq] at hproj
      exact hjk hproj.symm
  cases u with
  | inl wc =>
    rcases wc with ⟨w, c⟩
    have hwj : w ≠ j := fun heq ↦ hu (Or.inl (by simp [Sj, coe_fiberFinset, realizerProj, heq]))
    refine ⟨.inl (j, 0), Or.inl (by simp [Sj, coe_fiberFinset, realizerProj]), ?_, hdom_drop_j _⟩
    exact ⟨hwj, Or.inr rfl⟩
  | inr d =>
    have hd_not_adj : ¬ G.Adj d.1.2.1 d.1.2.2 := d.2.2.1
    by_cases hj_avoid : j ≠ d.1.2.1 ∧ j ≠ d.1.2.2
    · refine ⟨.inl (j, 0), Or.inl (by simp [Sj, coe_fiberFinset, realizerProj]), ?_, hdom_drop_j _⟩
      exact ⟨Or.inl rfl, hj_avoid.1, hj_avoid.2⟩
    · have hk_avoid : k ≠ d.1.2.1 ∧ k ≠ d.1.2.2 := by
        constructor <;> intro hk_eq
        · subst hk_eq
          have hj_eq : j = d.1.2.2 := by
            by_contra hjn
            exact hj_avoid ⟨hjk, hjn⟩
          subst hj_eq
          exact hd_not_adj hjk_adj.symm
        · subst hk_eq
          have hj_eq : j = d.1.2.1 := by
            by_contra hjn
            exact hj_avoid ⟨hjn, hjk⟩
          subst hj_eq
          exact hd_not_adj hjk_adj
      refine ⟨.inl (k, 0), Or.inr (by simp [Sk, coe_fiberFinset, realizerProj]), ?_, hdom_drop_k _⟩
      exact ⟨Or.inl rfl, hk_avoid.1, hk_avoid.2⟩

end RealizerLemmas

/-- Every finite graph `G` without isolated vertices is isomorphic to the secure coalition graph
`secCoalitionGraph H π` of some finite graph `H` (in the same universe) and some `sec`-partition
`π` of `H`. -/
theorem exists_secCoalitionGraph_iso {V : Type u} [Finite V] (G : SimpleGraph V)
    (hiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
      (π : Finpartition (Finset.univ : Finset W)),
      IsSecPartition H π ∧ Nonempty (secCoalitionGraph H π ≃g G) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let π : Finpartition (Finset.univ : Finset (RealizerVert G)) :=
    fiberFinpartition (realizerProj (G := G)) (realizerProj_surjective G)
  have hcoal_iff : ∀ j k : V,
      IsSecureCoalition (realizerGraph G)
        (fiberFinset (realizerProj (G := G)) j : Set (RealizerVert G))
        (fiberFinset (realizerProj (G := G)) k : Set (RealizerVert G)) ↔ G.Adj j k := by
    intro j k
    refine ⟨fun hcoal ↦ ?_, isSecureCoalition_realizer_of_adj hiso⟩
    by_cases hjk : j = k
    · subst hjk
      exact absurd rfl hcoal.ne
    · by_contra hnadj
      exact not_isSecureCoalition_realizer_of_not_adj hiso hjk hnadj hcoal
  have hsec : IsSecPartition (realizerGraph G) π := by
    refine IsSecPartition.of_forall_partner fun A hA ↦ ?_
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨w, hadj_vw⟩ := hiso v
    exact ⟨fiberFinset (realizerProj (G := G)) w,
      Finset.mem_image_of_mem _ (Finset.mem_univ w),
      isSecureCoalition_realizer_of_adj hiso hadj_vw⟩
  let e := fiberPartsEquiv (realizerProj (G := G)) (realizerProj_surjective G)
  let iso : secCoalitionGraph (realizerGraph G) π ≃g G :=
    { toEquiv := e.symm
      map_rel_iff' := fun {A B} ↦ by
        obtain ⟨j, rfl⟩ := e.surjective A
        obtain ⟨k, rfl⟩ := e.surjective B
        change G.Adj (e.symm (e j)) (e.symm (e k)) ↔
          IsSecureCoalition (realizerGraph G)
            (fiberFinset (realizerProj (G := G)) j : Set (RealizerVert G))
            (fiberFinset (realizerProj (G := G)) k : Set (RealizerVert G))
        rw [e.symm_apply_apply, e.symm_apply_apply]
        exact (hcoal_iff j k).symm }
  exact ⟨RealizerVert G, inferInstance, inferInstance, realizerGraph G, π, hsec, ⟨iso⟩⟩

end Realization

/-! ### 4. Explicit $2n + \overline{m}$ Graph Construction and Order/Size Formulas -/

section PaperRealizerConstruction

/-- Vertex type `(V × Fin 2) ⊕ { e : Sym2 V // ¬ e.IsDiag ∧ e ∉ G.edgeSet }` of the explicit
base-plus-auxiliary-plus-non-edge graph construction: `(v, 0)` represents the base vertex $v_i$,
`(v, 1)` represents the auxiliary vertex $u_i$, and `Sum.inr q` represents the non-edge vertex
$y_{jk}$ for $q \in E(\overline{G})$. -/
abbrev PaperRealizerVert {V : Type*} (G : SimpleGraph V) : Type _ :=
  (V × Fin 2) ⊕ { e : Sym2 V // ¬ e.IsDiag ∧ e ∉ G.edgeSet }

/-- Explicit base-plus-auxiliary-plus-non-edge graph on `PaperRealizerVert G`:
- base vertices `(v, 0)` form a clique;
- each auxiliary vertex `(u, 1)` is adjacent to every base vertex `(v, 0)` with `v ≠ u`;
- each non-edge vertex `q` (`q.1 = s(v_j, v_k)`) is adjacent to `(w, 0)` and `(w, 1)` for every
  `w ∉ q.1`. -/
def paperRealizerGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (PaperRealizerVert G) where
  Adj x y :=
    match x, y with
    | .inl (u, a), .inl (v, b) => u ≠ v ∧ (a = 0 ∨ b = 0)
    | .inl (w, _), .inr q => w ∉ q.1
    | .inr q, .inl (w, _) => w ∉ q.1
    | .inr _, .inr _ => False
  symm := ⟨by
    intro x y h
    cases x with
    | inl ua =>
      cases y with
      | inl vb => exact ⟨h.1.symm, h.2.symm⟩
      | inr q => exact h
    | inr q =>
      cases y with
      | inl wc => exact h
      | inr q' => exact h⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl ua => exact h.1 rfl
    | inr q => exact h⟩

@[simp, grind =]
lemma paperRealizerGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u v : V) (a b : Fin 2) :
    (paperRealizerGraph G).Adj (.inl (u, a)) (.inl (v, b)) ↔ u ≠ v ∧ (a = 0 ∨ b = 0) :=
  Iff.rfl

@[simp, grind =]
lemma paperRealizerGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V) (w : V) (c : Fin 2)
    (q : { e : Sym2 V // ¬ e.IsDiag ∧ e ∉ G.edgeSet }) :
    (paperRealizerGraph G).Adj (.inl (w, c)) (.inr q) ↔ w ∉ q.1 :=
  Iff.rfl

@[simp, grind =]
lemma paperRealizerGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V) (w : V) (c : Fin 2)
    (q : { e : Sym2 V // ¬ e.IsDiag ∧ e ∉ G.edgeSet }) :
    (paperRealizerGraph G).Adj (.inr q) (.inl (w, c)) ↔ w ∉ q.1 :=
  Iff.rfl

@[simp]
lemma paperRealizerGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V)
    (q₁ q₂ : { e : Sym2 V // ¬ e.IsDiag ∧ e ∉ G.edgeSet }) :
    ¬ (paperRealizerGraph G).Adj (.inr q₁) (.inr q₂) :=
  id

instance decidableRelPaperRealizerGraphAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel (paperRealizerGraph G).Adj
  | .inl (u, a), .inl (v, b) => inferInstanceAs (Decidable (u ≠ v ∧ (a = 0 ∨ b = 0)))
  | .inl (w, _), .inr q => inferInstanceAs (Decidable (w ∉ q.1))
  | .inr q, .inl (w, _) => inferInstanceAs (Decidable (w ∉ q.1))
  | .inr _, .inr _ => isFalse id

/-- Equivalence between `{ e : Sym2 V // ¬ e.IsDiag ∧ e ∉ G.edgeSet }` and `Gᶜ.edgeSet`. -/
private def nonEdgeSubtypeEquivComplEdgeSet {V : Type*} (G : SimpleGraph V) :
    { e : Sym2 V // ¬ e.IsDiag ∧ e ∉ G.edgeSet } ≃ Gᶜ.edgeSet where
  toFun q := ⟨q.1, by
    obtain ⟨e, hdiag, hnot⟩ := q
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet] at hdiag hnot ⊢
      exact ⟨hdiag, hnot⟩⟩
  invFun e := ⟨e.1, by
    obtain ⟨q, hq⟩ := e
    induction q using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, Sym2.mk_isDiag_iff] at hq ⊢
      exact hq⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_nonEdgeSubtype {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card { e : Sym2 V // ¬ e.IsDiag ∧ e ∉ G.edgeSet } = Gᶜ.edgeFinset.card := by
  rw [Fintype.card_congr (nonEdgeSubtypeEquivComplEdgeSet G), SimpleGraph.card_edgeSet]

/-- For any finite graph `G` on `V`, the sizes of `G` and `Gᶜ` sum to `(Fintype.card V).choose 2`
($m + \overline{m} = \binom{n}{2}$). -/
theorem card_edgeFinset_add_compl_eq_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset :=
    SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.compl_adj, SimpleGraph.top_adj]
      exact ⟨fun h ↦ h.elim G.ne_of_adj And.left,
        fun huv ↦ if hadj : G.Adj u v then Or.inl hadj else Or.inr ⟨huv, hadj⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

/-- Exact vertex-count formula $n(H) = 2n + \overline{m}$ for `PaperRealizerVert G`. -/
theorem card_paperRealizerVert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (PaperRealizerVert G) = 2 * Fintype.card V + (Gᶜ.edgeFinset).card := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm, card_nonEdgeSubtype]

private lemma card_offDiag_univ {V : Type*} [Fintype V] [DecidableEq V] :
    (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2).card =
      Fintype.card V * (Fintype.card V - 1) := by
  have htop := SimpleGraph.two_mul_card_edgeFinset (⊤ : SimpleGraph V)
  have heq : (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2) =
      (Finset.univ.filter fun (x, y) ↦ (⊤ : SimpleGraph V).Adj x y) := by
    ext ⟨x, y⟩
    simp
  rw [heq, ← htop, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd]

private lemma card_inl_inl_adj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Fintype.card { p : (V × Fin 2) × (V × Fin 2) //
      (paperRealizerGraph G).Adj (.inl p.1) (.inl p.2) } =
      3 * (Fintype.card V * (Fintype.card V - 1)) := by
  rw [Fintype.card_subtype]
  let Svv := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2
  let Sab := Finset.univ.filter fun ab : Fin 2 × Fin 2 ↦ ab.1 = 0 ∨ ab.2 = 0
  have hSab : Sab.card = 3 := by decide
  have hbij :
      (Finset.univ.filter fun p : (V × Fin 2) × (V × Fin 2) ↦
        (paperRealizerGraph G).Adj (.inl p.1) (.inl p.2)).card = (Sab ×ˢ Svv).card := by
    refine Finset.card_bij
      (fun p _ ↦ ((p.1.2, p.2.2), (p.1.1, p.2.1)))
      (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ heq ↦ ?_)
      (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩⟩
    · rcases p₁ with ⟨⟨u₁, a₁⟩, ⟨v₁, b₁⟩⟩
      rcases p₂ with ⟨⟨u₂, a₂⟩, ⟨v₂, b₂⟩⟩
      cases heq
      rfl
    · rcases q with ⟨⟨a, b⟩, ⟨u, v⟩⟩
      rcases Finset.mem_product.mp hq with ⟨hab, huv⟩
      simp only [Sab, Svv, Finset.mem_filter, Finset.mem_univ, true_and] at hab huv
      exact ⟨((u, a), (v, b)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hab⟩, rfl⟩
  rw [hbij, Finset.card_product, hSab, card_offDiag_univ]

private lemma card_not_mem_nonEdge {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (q : Sym2 V) (hq : ¬ q.IsDiag) :
    (Finset.univ.filter fun w : V ↦ w ∉ q).card = Fintype.card V - 2 := by
  have heq : (Finset.univ.filter fun w : V ↦ w ∉ q) = Finset.univ \ q.toFinset := by
    ext w
    simp [Sym2.mem_toFinset]
  have hcard_q : q.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag q hq
  have hsub : q.toFinset ⊆ Finset.univ := Finset.subset_univ _
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_univ, hcard_q] at hadd
  rw [heq]
  have := Nat.sub_add_cancel hV
  omega

private lemma card_inl_inr_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    Fintype.card { p : (V × Fin 2) × { e : Sym2 V // ¬ e.IsDiag ∧ e ∉ G.edgeSet } //
      (paperRealizerGraph G).Adj (.inl p.1) (.inr p.2) } =
      2 * (Gᶜ.edgeFinset).card * (Fintype.card V - 2) := by
  rw [Fintype.card_subtype]
  let B := { e : Sym2 V // ¬ e.IsDiag ∧ e ∉ G.edgeSet }
  have hfiber : ∀ q : B,
      (Finset.univ.filter fun wc : V × Fin 2 ↦ wc.1 ∉ q.1).card = 2 * (Fintype.card V - 2) := by
    intro q
    have hprod :
        (Finset.univ.filter fun wc : V × Fin 2 ↦ wc.1 ∉ q.1) =
          (Finset.univ.filter fun w : V ↦ w ∉ q.1) ×ˢ (Finset.univ : Finset (Fin 2)) := by
      ext ⟨w, c⟩
      simp
    rw [hprod, Finset.card_product, card_not_mem_nonEdge hV q.1 q.2.1, Finset.card_univ,
      Fintype.card_fin, mul_comm]
  have hsum :
      (Finset.univ.filter fun p : (V × Fin 2) × B ↦ p.1.1 ∉ p.2.1).card =
        ∑ q : B, (Finset.univ.filter fun wc : V × Fin 2 ↦ wc.1 ∉ q.1).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := Prod.snd) (t := (Finset.univ : Finset B)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    refine Finset.card_bij
      (fun p _ ↦ p.1)
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun wc hwc ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2 ▸ hp.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwc
      exact ⟨(wc, q), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc⟩, rfl⟩,
        rfl⟩
  have hflt :
      (Finset.univ.filter fun x : (V × Fin 2) × B ↦
          (paperRealizerGraph G).Adj (.inl x.1) (.inr x.2)) =
        (Finset.univ.filter fun p : (V × Fin 2) × B ↦ p.1.1 ∉ p.2.1) := by
    ext ⟨⟨w, c⟩, q⟩
    simp
  rw [hflt, hsum, Finset.sum_congr rfl fun q _ ↦ hfiber q, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, card_nonEdgeSubtype G]
  ring

/-- Decomposition of the darts of `paperRealizerGraph G` into `(inl, inl)`, `(inl, inr)`, and
`(inr, inl)` blocks. -/
private def paperRealizerDartEquiv {V : Type*} (G : SimpleGraph V) :
    (paperRealizerGraph G).Dart ≃
      ({ p : (V × Fin 2) × (V × Fin 2) // (paperRealizerGraph G).Adj (.inl p.1) (.inl p.2) } ⊕
        { p : (V × Fin 2) × { e : Sym2 V // ¬ e.IsDiag ∧ e ∉ G.edgeSet } //
          (paperRealizerGraph G).Adj (.inl p.1) (.inr p.2) }) ⊕
        { p : (V × Fin 2) × { e : Sym2 V // ¬ e.IsDiag ∧ e ∉ G.edgeSet } //
          (paperRealizerGraph G).Adj (.inl p.1) (.inr p.2) } where
  toFun d :=
    match d with
    | ⟨(.inl a₁, .inl a₂), h⟩ => .inl (.inl ⟨(a₁, a₂), h⟩)
    | ⟨(.inl a, .inr b), h⟩ => .inl (.inr ⟨(a, b), h⟩)
    | ⟨(.inr b, .inl a), h⟩ => .inr ⟨(a, b), h.symm⟩
    | ⟨(.inr _, .inr _), h⟩ => False.elim h
  invFun s :=
    match s with
    | .inl (.inl ⟨(a₁, a₂), h⟩) => ⟨(.inl a₁, .inl a₂), h⟩
    | .inl (.inr ⟨(a, b), h⟩) => ⟨(.inl a, .inr b), h⟩
    | .inr ⟨(a, b), h⟩ => ⟨(.inr b, .inl a), h.symm⟩
  left_inv d := by
    rcases d with ⟨⟨a₁ | b₁, a₂ | b₂⟩, h⟩
    · rfl
    · rfl
    · rfl
    · exact False.elim h
  right_inv s := by
    rcases s with (⟨⟨a₁, a₂⟩, h⟩ | ⟨⟨a, b⟩, h⟩) | ⟨⟨a, b⟩, h⟩ <;> rfl

/-- Exact edge-count formula
$m(H) = \binom{n}{2} + n(n - 1) + 2 \overline{m} (n - 2)$
for `paperRealizerGraph G` when `2 ≤ Fintype.card V`. -/
theorem card_edgeFinset_paperRealizerGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    (paperRealizerGraph G).edgeFinset.card =
      (Fintype.card V).choose 2 + Fintype.card V * (Fintype.card V - 1) +
        2 * (Gᶜ.edgeFinset).card * (Fintype.card V - 2) := by
  have hdarts := (paperRealizerGraph G).dart_card_eq_twice_card_edges
  rw [Fintype.card_congr (paperRealizerDartEquiv G), Fintype.card_sum, Fintype.card_sum,
    card_inl_inl_adj G, card_inl_inr_adj G hV] at hdarts
  have hchoose : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd]
  have htotal : 2 * (paperRealizerGraph G).edgeFinset.card =
      2 * ((Fintype.card V).choose 2 + Fintype.card V * (Fintype.card V - 1) +
        2 * (Gᶜ.edgeFinset).card * (Fintype.card V - 2)) := by
    omega
  exact Nat.mul_left_cancel Nat.zero_lt_two htotal

/-! #### Witness for $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`) on `paperRealizerGraph` -/

private lemma empty_nonEdge_top_fin_two
    (q : { e : Sym2 (Fin 2) // ¬ e.IsDiag ∧ e ∉ (⊤ : SimpleGraph (Fin 2)).edgeSet }) : False := by
  obtain ⟨e, hdiag, hnot⟩ := q
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hdiag hnot
    exact hnot hdiag

/-- The uniquely determined $2$-part partition `{{(0, 0), (0, 1)}, {(1, 0), (1, 1)}}` of
`PaperRealizerVert (⊤ : SimpleGraph (Fin 2))` ($K_2$, where $\overline{m} = 0$). -/
def paperRealizerK2Partition :
    Finpartition (Finset.univ : Finset (PaperRealizerVert (⊤ : SimpleGraph (Fin 2)))) :=
  Finpartition.ofExistsUnique
    ({{.inl (0, 0), .inl (0, 1)}, {.inl (1, 0), .inl (1, 1)}} :
      Finset (Finset (PaperRealizerVert (⊤ : SimpleGraph (Fin 2)))))
    (by intro _ _; exact Finset.subset_univ _)
    (by
      rintro (⟨i, c⟩ | q) _
      · have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
        fin_cases i
        · refine ⟨{.inl (0, 0), .inl (0, 1)}, ⟨by simp, by rcases hc with rfl | rfl <;> simp⟩, ?_⟩
          rintro t ⟨ht, hmem⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · rfl
          · rw [Finset.mem_singleton.mp ht'] at hmem
            simp at hmem
        · refine ⟨{.inl (1, 0), .inl (1, 1)}, ⟨by simp, by rcases hc with rfl | rfl <;> simp⟩, ?_⟩
          rintro t ⟨ht, hmem⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · simp at hmem
          · exact Finset.mem_singleton.mp ht'
      · exact False.elim (empty_nonEdge_top_fin_two q))
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.insert_nonempty _ _).ne_empty.symm,
        (Finset.insert_nonempty _ _).ne_empty.symm⟩)

private lemma isSecureDominatingSet_paperRealizerK2_part (i : Fin 2) :
    IsSecureDominatingSet (paperRealizerGraph (⊤ : SimpleGraph (Fin 2)))
      (({.inl (i, 0), .inl (i, 1)} : Finset (PaperRealizerVert (⊤ : SimpleGraph (Fin 2)))) :
        Set _) := by
  rw [isSecureDominatingSet_iff_forall]
  rintro (⟨u, c⟩ | q) hu
  · have hui : u ≠ i := fun heq ↦ hu <| by
      subst heq
      fin_cases c <;> simp
    fin_cases c
    · refine ⟨.inl (i, 1), by simp, ⟨hui, Or.inl rfl⟩, ?_⟩
      rw [(paperRealizerGraph _).isDominatingSet_iff]
      rintro (⟨w, d⟩ | q) hw
      · by_cases hwi : w = i
        · exact ⟨.inl (u, 0), Or.inr (Set.mem_singleton _), hwi ▸ hui.symm, Or.inr rfl⟩
        · refine ⟨.inl (i, 0), Or.inl ⟨by simp, by simp⟩, hwi, Or.inr rfl⟩
      · exact False.elim (empty_nonEdge_top_fin_two q)
    · refine ⟨.inl (i, 0), by simp, ⟨hui, Or.inr rfl⟩, ?_⟩
      rw [(paperRealizerGraph _).isDominatingSet_iff]
      rintro (⟨w, d⟩ | q) hw
      · have hd0 : d = 0 := by
          fin_cases d
          · rfl
          · exfalso
            by_cases hwi : w = i
            · subst hwi
              exact hw (Or.inl ⟨by simp, by simp⟩)
            · have hwu : w = u := by
                revert hwi hui
                fin_cases w <;> fin_cases i <;> fin_cases u <;> decide
              subst hwu
              exact hw (Or.inr (Set.mem_singleton _))
        subst hd0
        by_cases hwi : w = i
        · exact ⟨.inl (u, 1), Or.inr (Set.mem_singleton _), hwi ▸ hui.symm, Or.inl rfl⟩
        · exact ⟨.inl (i, 1), Or.inl ⟨by simp, by simp⟩, hwi, Or.inl rfl⟩
      · exact False.elim (empty_nonEdge_top_fin_two q)
  · exact False.elim (empty_nonEdge_top_fin_two q)

/-- For $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`), each part $V_i = \{(i, 0), (i, 1)\}$ of
`paperRealizerK2Partition` is already a secure dominating set of `paperRealizerGraph ⊤`. -/
theorem isSecureDominatingSet_paperRealizerGraph_top_fin_two_part
    {A : Finset (PaperRealizerVert (⊤ : SimpleGraph (Fin 2)))}
    (hA : A ∈ paperRealizerK2Partition.parts) :
    IsSecureDominatingSet (paperRealizerGraph (⊤ : SimpleGraph (Fin 2))) (A : Set _) := by
  simp only [paperRealizerK2Partition, Finpartition.ofExistsUnique_parts, Finset.mem_insert,
    Finset.mem_singleton] at hA
  rcases hA with rfl | rfl
  · exact isSecureDominatingSet_paperRealizerK2_part 0
  · exact isSecureDominatingSet_paperRealizerK2_part 1

/-- For $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`), `paperRealizerK2Partition` is not a
`sec`-partition of `paperRealizerGraph ⊤`. -/
theorem not_isSecPartition_paperRealizerGraph_top_fin_two :
    ¬ IsSecPartition (paperRealizerGraph (⊤ : SimpleGraph (Fin 2))) paperRealizerK2Partition := by
  have hne_top : paperRealizerGraph (⊤ : SimpleGraph (Fin 2)) ≠ ⊤ := fun htop ↦ by
    have hadj : (paperRealizerGraph (⊤ : SimpleGraph (Fin 2))).Adj (.inl (0, 0)) (.inl (0, 1)) := by
      rw [htop]
      simp
    exact hadj.1 rfl
  intro hsec
  have hmem :
      ({.inl (0, 0), .inl (0, 1)} : Finset (PaperRealizerVert (⊤ : SimpleGraph (Fin 2)))) ∈
        paperRealizerK2Partition.parts := by
    simp [paperRealizerK2Partition]
  exact not_isSecureDominatingSet_of_mem_parts_of_ne_top hne_top hsec hmem
    (isSecureDominatingSet_paperRealizerGraph_top_fin_two_part hmem)

/-- For $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`), the secure coalition graph of
`paperRealizerGraph ⊤` with respect to `paperRealizerK2Partition` is edgeless (`⊥`), rather than
isomorphic to $K_2$. -/
theorem secCoalitionGraph_paperRealizerGraph_top_fin_two_eq_bot :
    secCoalitionGraph (paperRealizerGraph (⊤ : SimpleGraph (Fin 2))) paperRealizerK2Partition =
      ⊥ := by
  ext A B
  simp only [secCoalitionGraph_adj_iff, SimpleGraph.bot_adj, iff_false]
  intro hcoal
  exact hcoal.not_isSecureDominatingSet_left
    (isSecureDominatingSet_paperRealizerGraph_top_fin_two_part A.2)

end PaperRealizerConstruction

/-! ### 5. Non-Realizability of Graphs with $\delta(G) = 0$ and Edges -/

section NonRealizability

/-- If a nonempty finite graph `G` has minimum degree `G.minDegree = 0` and at least one edge, then
no finite graph `H` (in any universe) and `sec`-partition `π` of `H` satisfy
`secCoalitionGraph H π ≃g G`. -/
theorem not_exists_secCoalitionGraph_iso_of_minDegree_eq_zero
    {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : G.minDegree = 0) (hedge : ∃ u v : V, G.Adj u v) :
    ¬ ∃ (W : Type w) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
      (π : Finpartition (Finset.univ : Finset W)),
      IsSecPartition H π ∧ Nonempty (secCoalitionGraph H π ≃g G) := by
  rintro ⟨W, _, _, H, π, hπ, ⟨e⟩⟩
  obtain ⟨z, hz⟩ := G.minDegree_eq_zero_iff.mp hδ
  let A : π.parts := e.symm z
  have hno_partner : ∀ B ∈ π.parts, ¬ IsSecureCoalition H (A.1 : Set W) (B : Set W) := by
    intro B hB hcoal
    have hadj_scg : (secCoalitionGraph H π).Adj A ⟨B, hB⟩ := hcoal
    have hadj_G : G.Adj (e A) (e ⟨B, hB⟩) := e.map_adj_iff.mpr hadj_scg
    rw [e.apply_symm_apply z] at hadj_G
    exact hz (e ⟨B, hB⟩) hadj_G
  rcases hπ A.1 A.2 with ⟨v₀, _, hsv₀, _⟩ | ⟨_, B, hB, hcoal⟩
  · have hHtop : H = ⊤ := (isSecureDominatingSet_singleton_iff H v₀).mp hsv₀
    subst hHtop
    obtain ⟨u, v, huv⟩ := hedge
    have hadj_scg : (secCoalitionGraph (⊤ : SimpleGraph W) π).Adj (e.symm u) (e.symm v) :=
      e.symm.map_adj_iff.mpr huv
    exact not_isSecureCoalition_top _ _ hadj_scg
  · exact hno_partner B hB hcoal

/-- Complete characterization of finite graphs realizable as secure coalition graphs: a finite
graph `G : SimpleGraph V` is isomorphic to `secCoalitionGraph H π` for some finite graph `H` (in
the same universe) and some `sec`-partition `π` of `H` if and only if `G = ⊥` or `G` has no
isolated vertices. -/
theorem exists_secCoalitionGraph_iso_iff {V : Type u} [Finite V] (G : SimpleGraph V) :
    (∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
      (π : Finpartition (Finset.univ : Finset W)),
      IsSecPartition H π ∧ Nonempty (secCoalitionGraph H π ≃g G)) ↔
      G = ⊥ ∨ ∀ v : V, ∃ w : V, G.Adj v w := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun hreal ↦ ?_, fun h ↦ ?_⟩
  · by_cases hbot : G = ⊥
    · exact Or.inl hbot
    · refine Or.inr fun v ↦ ?_
      by_contra hiso_v
      push Not at hiso_v
      obtain ⟨u, w, huw⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hbot
      have _ : Nonempty V := ⟨v⟩
      have hδ : G.minDegree = 0 := G.minDegree_eq_zero_iff.mpr ⟨v, hiso_v⟩
      exact not_exists_secCoalitionGraph_iso_of_minDegree_eq_zero G hδ ⟨u, w, huw⟩ hreal
  · rcases h with rfl | hiso
    · obtain ⟨iso⟩ := secCoalitionGraph_top_bot_iso_bot (V := V)
      exact ⟨V, inferInstance, inferInstance, ⊤, ⊥, isSecPartition_top_bot, ⟨iso⟩⟩
    · exact exists_secCoalitionGraph_iso G hiso

end NonRealizability

end Papers.arxiv_2511_21170
