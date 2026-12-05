module
/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Jun Gao, Hong Liu, "Bipartite Turán problems via graph gluing",
   arXiv:2501.12953, https://arxiv.org/abs/2501.12953 (DOI: https://doi.org/10.1112/blms.70243).
   Copyright © 2025 Zichao Dong, Jun Gao, Hong Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
import PaperLib.Combinatorics.ExtremalGraphTheory.DenseHighGirth
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Basic Extremal, Probabilistic, and Supersaturation Lemmas

Foundational graph-theoretic and probabilistic lemmas for *Bipartite Turán problems via graph
gluing* by Zichao Dong, Jun Gao, and Hong Liu (`arXiv:2501.12953`): balanced bipartite subgraphs,
minimum-degree subgraphs by vertex peeling, two-sided multiplicative Chernoff concentration and
`ε`-good bipartitions, forest versus cyclic extremal bounds, Erdős–Simonovits `4`-cycle
supersaturation, and `P_t □ K_2` ladder embedding in asymmetric dense bipartite graphs.

## Main declarations

- `SimpleGraph.exists_balanced_bipartite_subgraph`: balanced bipartition carrying `≥ |E(G)| / 2`
  edges.
- `SimpleGraph.exists_subgraph_card_edgeFinset_ge_half_and_minDegree`: nonempty induced subgraph
  with `2 * |E(G[S])| ≥ |E(G)|` and minimum degree `≥ |E(G)| / (2 * |V(G)|)`.
- `SimpleGraph.IsEpsGoodPartition`, `SimpleGraph.isEpsGoodPartition_def`,
  `SimpleGraph.isEpsGoodPartition_iff`, `SimpleGraph.chernoff_two_sided_bernoulli`,
  `SimpleGraph.exists_isEpsGoodPartition`: two-sided Chernoff bound and `ε`-good partitions.
- `SimpleGraph.extremalNumber_le_of_isAcyclic`,
  `SimpleGraph.half_le_extremalNumber_of_two_le_card_edgeSet`,
  `SimpleGraph.exists_rpow_le_extremalNumber_of_not_isAcyclic`: forest vs. cyclic extremal bounds.
- `SimpleGraph.fourCycleTuples`, `SimpleGraph.mem_fourCycleTuples`,
  `SimpleGraph.card_fourCycleTuples_ge_of_avgDegree`, `SimpleGraph.card_fourCycleTuples_ge`:
  labeled `4`-cycles and Erdős–Simonovits supersaturation bounds.
- `SimpleGraph.exists_copy_pathProdK2`: embedding of `pathGraph (t + 1) □ completeGraph (Fin 2)`.

## Source correspondence

Corresponds to `turan_merge_arxiv.tex` (`arXiv:2501.12953`):
`\label{fact: bipartite subgraph}`, `\label{chernoff}`, `\label{fact: min-degree}`,
`\label{lem: good partition}`, `\label{Supersaturation of cycles}`, and `\label{lem:p2timespt}`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ProbabilityTheory unitInterval

namespace Papers.arxiv_2501_12953

/-! ### Balanced bipartite subgraph -/

section BalancedBipartite

private lemma choose_le_four_mul_choose {n : ℕ} (hn : 2 ≤ n) :
    n.choose (n / 2) ≤ 4 * (n - 2).choose (n / 2 - 1) := by
  set k := n / 2
  have h1 : (n - 1) * (n - 2).choose (k - 1) = k * (n - 1).choose k := by
    have h := Nat.add_one_mul_choose_eq (n - 2) (k - 1)
    rw [show n - 2 + 1 = n - 1 by omega, show k - 1 + 1 = k by omega] at h; linarith
  have h2 : n * (n - 1).choose k = (n - k) * n.choose k := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (n - 1 - k)
    rw [show n - 1 + 1 = n by omega, show n - 1 - k + 1 = n - k by omega,
      Nat.choose_symm (by omega : k ≤ n - 1), Nat.choose_symm (by omega : k ≤ n)] at h; linarith
  have hmul : k * (n - k) * n.choose k = n * (n - 1) * (n - 2).choose (k - 1) := by
    calc k * (n - k) * n.choose k = k * (n * (n - 1).choose k) := by rw [mul_assoc, h2]
      _ = n * (k * (n - 1).choose k) := by ring
      _ = n * (n - 1) * (n - 2).choose (k - 1) := by rw [← h1, mul_assoc]
  have hquad : n * (n - 1) ≤ 4 * k * (n - k) := by
    have hr : n = 2 * k + n % 2 := (Nat.div_add_mod n 2).symm
    have hsub1 : k + (n - k) = n := by omega
    have hsub2 : n - 1 + 1 = n := by omega
    obtain h | h : n % 2 = 0 ∨ n % 2 = 1 := by omega
    · nlinarith
    · nlinarith
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (by omega : 0 < k) (by omega : 0 < n - k))
  calc k * (n - k) * n.choose k = n * (n - 1) * (n - 2).choose (k - 1) := hmul
    _ ≤ 4 * k * (n - k) * (n - 2).choose (k - 1) := Nat.mul_le_mul_right _ hquad
    _ = k * (n - k) * (4 * (n - 2).choose (k - 1)) := by ring

private lemma card_powersetCard_mem_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) {k : ℕ} (hk : 1 ≤ k) :
    #((Finset.univ.powersetCard k).filter fun S : Finset V ↦ u ∈ S ∧ v ∉ S) =
      (Fintype.card V - 2).choose (k - 1) := by
  let B : Finset V := (Finset.univ.erase u).erase v
  have hBcard : B.card = Fintype.card V - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, mem_univ v⟩),
      card_erase_of_mem (mem_univ u), card_univ]; omega
  have hnotu : ∀ T ⊆ B, u ∉ T := fun T hT hu ↦ (mem_erase.mp (mem_erase.mp (hT hu)).2).1 rfl
  have heq : (Finset.univ.powersetCard k).filter (fun S : Finset V ↦ u ∈ S ∧ v ∉ S) =
      (B.powersetCard (k - 1)).image (insert u) := by
    ext S; simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨hScard, huS, hvS⟩
      refine ⟨S.erase u, ⟨fun x hx ↦ ?_, by rw [card_erase_of_mem huS, hScard]⟩, insert_erase huS⟩
      rw [mem_erase] at hx
      exact mem_erase.mpr ⟨fun hxv ↦ hvS (hxv ▸ hx.2), mem_erase.mpr ⟨hx.1, mem_univ x⟩⟩
    · rintro ⟨T, ⟨hTB, hTcard⟩, rfl⟩
      have hvT : v ∉ T := fun hv ↦ (mem_erase.mp (hTB hv)).1 rfl
      exact ⟨by rw [card_insert_of_notMem (hnotu T hTB), hTcard]; omega, mem_insert_self u T,
        by simp [huv.symm, hvT]⟩
  rw [heq, card_image_of_injOn, card_powersetCard, hBcard]
  intro T₁ hT₁ T₂ hT₂ h
  simpa [erase_insert (hnotu T₁ (mem_powersetCard.mp hT₁).1),
    erase_insert (hnotu T₂ (mem_powersetCard.mp hT₂).1)] using congrArg (·.erase u) h

/-- Every finite simple graph `G` admits a balanced bipartition `(L, R)` with `L.card = |V| / 2`
such that at least half the edges of `G` cross between `L` and `R`. -/
theorem exists_balanced_bipartite_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ L R : Finset V, Disjoint L R ∧ L ∪ R = Finset.univ ∧
      L.card = Fintype.card V / 2 ∧
      G.edgeFinset.card ≤ 2 * (G.between (L : Set V) (R : Set V)).edgeFinset.card := by
  classical
  by_cases hn : Fintype.card V < 2
  · refine ⟨∅, Finset.univ, disjoint_empty_left _, empty_union _, by simp; omega, ?_⟩
    have hempty : G.edgeFinset = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
        have : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, (mem_edgeFinset.mp he).ne⟩
        omega
    simp [hempty]
  · push Not at hn
    set n := Fintype.card V; set k := n / 2
    let Ω : Finset (Finset V) := Finset.univ.powersetCard k
    let cut : Finset V → ℕ :=
      fun S ↦ (G.between (S : Set V) ((Sᶜ : Finset V) : Set V)).edgeFinset.card
    have hsum_cut : ∑ S ∈ Ω, cut S = G.edgeFinset.card * (2 * (n - 2).choose (k - 1)) := by
      have hcut_eq : ∀ S : Finset V, cut S = ∑ e ∈ G.edgeFinset,
          if e ∈ (G.between (S : Set V) ((Sᶜ : Finset V) : Set V)).edgeFinset then 1 else 0 :=
        fun S ↦ by
          rw [Finset.sum_boole, Nat.cast_id]
          exact congrArg Finset.card (by
            ext e; simp only [mem_filter, mem_edgeFinset]
            exact ⟨fun h ↦ ⟨edgeSet_mono between_le h, h⟩, fun h ↦ h.2⟩)
      simp_rw [hcut_eq]; rw [Finset.sum_comm]
      have hedge : ∀ e ∈ G.edgeFinset, (∑ S ∈ Ω,
          if e ∈ (G.between (S : Set V) ((Sᶜ : Finset V) : Set V)).edgeFinset then 1 else 0) =
          2 * (n - 2).choose (k - 1) := fun e he ↦ by
        induction e using Sym2.ind with | _ u v =>
          rw [mem_edgeFinset, mem_edgeSet] at he; rw [Finset.sum_boole, Nat.cast_id]
          have hflt : Ω.filter (fun S : Finset V ↦
              s(u, v) ∈ (G.between (S : Set V) ((Sᶜ : Finset V) : Set V)).edgeFinset) =
              Ω.filter (fun S : Finset V ↦ u ∈ S ∧ v ∉ S) ∪
              Ω.filter (fun S : Finset V ↦ v ∈ S ∧ u ∉ S) := by
            ext S; simp only [mem_filter, mem_union, mem_edgeFinset, mem_edgeSet, between_adj,
              mem_coe, mem_compl]; tauto
          have hdisj : Disjoint (Ω.filter fun S : Finset V ↦ u ∈ S ∧ v ∉ S)
              (Ω.filter fun S : Finset V ↦ v ∈ S ∧ u ∉ S) :=
            Finset.disjoint_left.mpr fun S h1 h2 ↦ (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.1
          rw [hflt, card_union_of_disjoint hdisj,
            card_powersetCard_mem_notMem he.ne (by omega : 1 ≤ k),
            card_powersetCard_mem_notMem he.ne.symm (by omega : 1 ≤ k), two_mul]
      rw [Finset.sum_congr rfl hedge, sum_const, smul_eq_mul]
    have hΩ_card : Ω.card = n.choose k := by rw [card_powersetCard, card_univ]
    have hsum_le : ∑ _S ∈ Ω, G.edgeFinset.card ≤ ∑ S ∈ Ω, 2 * cut S := by
      rw [sum_const, smul_eq_mul, hΩ_card, ← mul_sum, hsum_cut]
      calc n.choose k * G.edgeFinset.card
          ≤ 4 * (n - 2).choose (k - 1) * G.edgeFinset.card :=
            Nat.mul_le_mul_right _ (choose_le_four_mul_choose hn)
        _ = 2 * (G.edgeFinset.card * (2 * (n - 2).choose (k - 1))) := by ring
    obtain ⟨S, hSΩ, hSle⟩ :=
      exists_le_of_sum_le (card_pos.mp (hΩ_card ▸ Nat.choose_pos (by omega))) hsum_le
    exact ⟨S, Sᶜ, disjoint_compl_right, union_compl S, (mem_powersetCard.mp hSΩ).2, hSle⟩

end BalancedBipartite

/-! ### Minimum-degree subgraph by vertex peeling -/

section MinDegreeSubgraph

private lemma card_edgeFinset_induce_erase_add_degree {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V} (hx : x ∈ S) :
    (G.induce ((S.erase x : Finset V) : Set V)).edgeFinset.card +
      (G.induce (S : Set V)).degree ⟨x, hx⟩ = (G.induce (S : Set V)).edgeFinset.card := by
  let e : G.induce ((S.erase x : Finset V) : Set V) ≃g
      (G.induce (S : Set V)).induce ({⟨x, hx⟩}ᶜ : Set S) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨⟨y, mem_of_mem_erase hy⟩, by
        simpa [Subtype.ext_iff] using ne_of_mem_erase hy⟩
      invFun := fun ⟨⟨y, hyS⟩, hne⟩ ↦ ⟨y, mem_erase.mpr ⟨by simpa [Subtype.ext_iff] using hne, hyS⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, map_rel_iff' := Iff.rfl }
  have h1 := e.card_edgeFinset_eq
  have h2 := card_edgeFinset_induce_compl_singleton (G.induce (S : Set V)) ⟨x, hx⟩
  have h3 := card_edgeFinset_deleteIncidenceSet (G.induce (S : Set V)) ⟨x, hx⟩
  have heq_inst : ∀ (H : SimpleGraph ({⟨x, hx⟩}ᶜ : Set S)) (i₁ i₂ : Fintype H.edgeSet),
      (@edgeFinset _ H i₁).card = (@edgeFinset _ H i₂).card := fun _ _ _ ↦
    congrArg Finset.card (by ext a; simp only [mem_edgeFinset])
  have h1' : (G.induce ((S.erase x : Finset V) : Set V)).edgeFinset.card =
      ((G.induce (S : Set V)).deleteIncidenceSet ⟨x, hx⟩).edgeFinset.card := by
    rw [h1, ← h2]; exact heq_inst _ _ _
  rw [h1', h3]
  have hle : (G.induce (S : Set V)).degree ⟨x, hx⟩ ≤ (G.induce (S : Set V)).edgeFinset.card := by
    rw [← card_incidenceFinset_eq_degree]
    exact card_le_card ((G.induce (S : Set V)).incidenceFinset_subset ⟨x, hx⟩)
  exact Nat.sub_add_cancel hle

private lemma exists_subset_induce_half_edges_and_minDegree {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (U : Finset V) (hinv : (n + U.card) * m ≤ 2 * n * (G.induce (U : Set V)).edgeFinset.card) :
    ∃ S : Finset V, S.Nonempty ∧
      m ≤ 2 * (G.induce (S : Set V)).edgeFinset.card ∧
      ∀ v : S, m ≤ 2 * n * (G.induce (S : Set V)).degree v := by
  classical
  induction hk : U.card using Nat.strongRecOn generalizing U with
  | ind k ih =>
    by_cases hall : ∀ v : U, m ≤ 2 * n * (G.induce (U : Set V)).degree v
    · have hhalf : m ≤ 2 * (G.induce (U : Set V)).edgeFinset.card := by
        refine Nat.le_of_mul_le_mul_left ?_ hn
        calc n * m ≤ (n + U.card) * m := Nat.mul_le_mul_right m (Nat.le_add_right n U.card)
          _ ≤ 2 * n * (G.induce (U : Set V)).edgeFinset.card := hinv
          _ = n * (2 * (G.induce (U : Set V)).edgeFinset.card) := by ring
      have hUne : U.Nonempty := by
        by_contra hU; rw [not_nonempty_iff_eq_empty] at hU; subst hU
        have hempty : (G.induce ((∅ : Finset V) : Set V)).edgeFinset = ∅ := by
          ext e; rcases e with ⟨⟨_, ha⟩, _⟩; simp at ha
        simp [hempty] at hhalf; omega
      exact ⟨U, hUne, hhalf, hall⟩
    · push Not at hall; obtain ⟨⟨v, hv⟩, hdeg⟩ := hall
      have hcard : (U.erase v).card = U.card - 1 := card_erase_of_mem hv
      have hpos : 1 ≤ U.card := card_pos.mpr ⟨v, hv⟩
      have hsplit := card_edgeFinset_induce_erase_add_degree G U hv
      have hinv' : (n + (U.erase v).card) * m ≤
          2 * n * (G.induce ((U.erase v : Finset V) : Set V)).edgeFinset.card := by
        have hstep : (n + (U.erase v).card) * m + m = (n + U.card) * m := by
          rw [show (n + (U.erase v).card) * m + m = (n + (U.erase v).card + 1) * m by ring,
            show n + (U.erase v).card + 1 = n + U.card by omega]
        have hmul : 2 * n * (G.induce ((U.erase v : Finset V) : Set V)).edgeFinset.card +
            2 * n * (G.induce (U : Set V)).degree ⟨v, hv⟩ =
            2 * n * (G.induce (U : Set V)).edgeFinset.card := by rw [← Nat.mul_add, hsplit]
        omega
      exact ih (U.erase v).card (by omega) (U.erase v) hinv' rfl

/-- Every finite simple graph `G` with at least one edge contains a nonempty induced subgraph
`G[S]` retaining at least half of the edges of `G` and having minimum degree at least
`|E(G)| / (2 * |V(G)|)`. -/
theorem exists_subgraph_card_edgeFinset_ge_half_and_minDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : 0 < G.edgeFinset.card) :
    ∃ S : Finset V, S.Nonempty ∧
      G.edgeFinset.card ≤ 2 * (G.induce (S : Set V)).edgeFinset.card ∧
      ∀ v : S, G.edgeFinset.card ≤ 2 * Fintype.card V * (G.induce (S : Set V)).degree v := by
  have hn : 0 < Fintype.card V := by
    obtain ⟨e, _⟩ := card_pos.mp hG
    induction e using Sym2.ind with | _ u _ => exact Fintype.card_pos_iff.mpr ⟨u⟩
  let e : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, mem_univ v⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hinv : (Fintype.card V + (Finset.univ : Finset V).card) * G.edgeFinset.card ≤
      2 * Fintype.card V * (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card := by
    rw [card_univ, e.card_edgeFinset_eq]; exact le_of_eq (by ring)
  exact exists_subset_induce_half_edges_and_minDegree G hn hG Finset.univ hinv

end MinDegreeSubgraph

/-! ### Two-sided Chernoff bound and `ε`-good partitions -/

section ChernoffAndGoodPartition

/-- A partition `(L₁, L₂)` of `L` is `ε`-good with respect to `(G, L, R)` if every vertex `v ∈ R`
has `(1 / 2 ± ε) * deg_G(v)` neighbors in each part `L₁` and `L₂`. -/
def IsEpsGoodPartition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L R L₁ L₂ : Finset V) (ε : ℝ) : Prop :=
  Disjoint L₁ L₂ ∧ L₁ ∪ L₂ = L ∧
    ∀ v ∈ R,
      |((G.neighborFinset v ∩ L₁).card : ℝ) - (G.degree v : ℝ) / 2| ≤ ε * (G.degree v : ℝ) ∧
      |((G.neighborFinset v ∩ L₂).card : ℝ) - (G.degree v : ℝ) / 2| ≤ ε * (G.degree v : ℝ)

theorem isEpsGoodPartition_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L R L₁ L₂ : Finset V) (ε : ℝ) :
    IsEpsGoodPartition G L R L₁ L₂ ε ↔
      Disjoint L₁ L₂ ∧ L₁ ∪ L₂ = L ∧
        ∀ v ∈ R,
          |((G.neighborFinset v ∩ L₁).card : ℝ) - (G.degree v : ℝ) / 2| ≤ ε * (G.degree v : ℝ) ∧
          |((G.neighborFinset v ∩ L₂).card : ℝ) - (G.degree v : ℝ) / 2| ≤ ε * (G.degree v : ℝ) :=
  Iff.rfl

theorem isEpsGoodPartition_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L R L₁ L₂ : Finset V) (ε : ℝ) :
    IsEpsGoodPartition G L R L₁ L₂ ε ↔
      Disjoint L₁ L₂ ∧ L₁ ∪ L₂ = L ∧
        ∀ v ∈ R,
          |((G.neighborFinset v ∩ L₁).card : ℝ) - (G.degree v : ℝ) / 2| ≤ ε * (G.degree v : ℝ) ∧
          |((G.neighborFinset v ∩ L₂).card : ℝ) - (G.degree v : ℝ) / 2| ≤ ε * (G.degree v : ℝ) :=
  Iff.rfl

/-- **Two-sided multiplicative Chernoff bound**: for mutually independent `[0, 1]`-valued random
variables `(X i)_{i ∈ s}` with total expectation `m = ∑ i ∈ s, ∫ ω, X i ω ∂μ` and `δ ∈ [0, 1]`,
`μ.real {ω | δ * m ≤ |∑ i ∈ s, X i ω - m|} ≤ 2 * exp (-(δ ^ 2 * m / 3))`. -/
theorem chernoff_two_sided_bernoulli {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | δ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      2 * Real.exp (-(δ ^ 2 * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, ∫ ω', X i ω' ∂μ
  have hm : 0 ≤ m :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  have hsub : {ω | δ * m ≤ |∑ i ∈ s, X i ω - m|} ⊆
      {ω | (1 + δ) * m ≤ ∑ i ∈ s, X i ω} ∪ {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * m} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · left; linarith
    · right; linarith
  have hup := h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three hX h01 hδ.1 hδ.2
  have hlo := h_indep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hδ.1
  have hexp_le : Real.exp (-m * δ ^ 2 / 2) ≤ Real.exp (-(δ ^ 2 * m / 3)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ δ ^ 2 * m := by positivity
    linarith
  calc μ.real {ω | δ * m ≤ |∑ i ∈ s, X i ω - m|}
      ≤ μ.real ({ω | (1 + δ) * m ≤ ∑ i ∈ s, X i ω} ∪
          {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * m}) := measureReal_mono hsub
    _ ≤ μ.real {ω | (1 + δ) * m ≤ ∑ i ∈ s, X i ω} +
          μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * m} := measureReal_union_le _ _
    _ ≤ Real.exp (-m * δ ^ 2 / 3) + Real.exp (-m * δ ^ 2 / 2) := add_le_add hup hlo
    _ ≤ 2 * Real.exp (-(δ ^ 2 * m / 3)) := by
      rw [show -m * δ ^ 2 / 3 = -(δ ^ 2 * m / 3) by ring]; linarith

private lemma exists_nat_two_mul_exp_lt_one {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → 2 * (n : ℝ) * Real.exp (-(c * (n : ℝ) ^ α)) < 1 := by
  let k : ℕ := Nat.ceil (2 / α) + 1
  have hk_alpha : (2 : ℝ) ≤ (k : ℝ) * α := by
    have h2 := mul_le_mul_of_nonneg_right
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _ : _ ≤ (k : ℝ))) hα.le
    rwa [div_mul_cancel₀ 2 hα.ne'] at h2
  have hck_pos : 0 < c ^ k := pow_pos hc k
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  refine ⟨max 1 (Nat.ceil (2 * (Nat.factorial k : ℝ) / c ^ k) + 1), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_large : 2 * (Nat.factorial k : ℝ) < c ^ k * (n : ℝ) := by
    have hge : (Nat.ceil (2 * (Nat.factorial k : ℝ) / c ^ k) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right 1 _).trans hn
    have h1 : 2 * (Nat.factorial k : ℝ) / c ^ k < (n : ℝ) := by
      linarith [Nat.le_ceil (2 * (Nat.factorial k : ℝ) / c ^ k)]
    linarith [(div_lt_iff₀ hck_pos).mp h1]
  have hpow_le : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ α) ^ k := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ α) k, ← Real.rpow_mul hn_pos.le,
      show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hexp_gt : 2 * (n : ℝ) < Real.exp (c * (n : ℝ) ^ α) := by
    have h2 : 2 * (n : ℝ) < (c ^ k / (Nat.factorial k : ℝ)) * (n : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hfac_pos]; nlinarith
    have h3 : (c ^ k / (Nat.factorial k : ℝ)) * (n : ℝ) ^ 2 ≤
        (c * (n : ℝ) ^ α) ^ k / (Nat.factorial k : ℝ) := by
      rw [mul_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hck_pos.le) hfac_pos.le
    linarith [Real.pow_div_factorial_le_exp (c * (n : ℝ) ^ α) (by positivity) k]
  have hmul := mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos (-(c * (n : ℝ) ^ α)))
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul

private lemma ae_zero_or_one_pi_bernoulli {ι : Type*} [Fintype ι] (p : unitInterval) (x : ι) :
    ∀ᵐ ω ∂(Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)), ω x = 0 ∨ ω x = 1 := by
  let P : Measure (ι → ℕ) := Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)
  have hlaw := hasLaw_eval_pi_bernoulliMeasure p x
  have hdisj : Disjoint ({ω : ι → ℕ | ω x = 0}) ({ω : ι → ℕ | ω x = 1}) :=
    Set.disjoint_left.mpr fun ω h0 h1 ↦ by simp only [Set.mem_ofPred_eq] at h0 h1; omega
  have hm0 : MeasurableSet ({ω : ι → ℕ | ω x = 0}) :=
    (measurableSet_singleton 0).preimage (measurable_pi_apply x)
  have hm1 : MeasurableSet ({ω : ι → ℕ | ω x = 1}) :=
    (measurableSet_singleton 1).preimage (measurable_pi_apply x)
  have hcompl : P.real ({ω | ω x = 0} ∪ {ω | ω x = 1})ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (hm0.union hm1), measureReal_union hdisj hm1,
      measureReal_eq_zero_of_hasLaw_bernoulliMeasure hlaw,
      measureReal_eq_one_of_hasLaw_bernoulliMeasure hlaw]; ring
  have hnull : P ({ω | ω x = 0} ∪ {ω | ω x = 1})ᶜ = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp (by rwa [← measureReal_def]) |>.resolve_right
      (measure_ne_top P _)
  rw [ae_iff]; exact (congrArg P (by ext ω; simp [not_or])).trans hnull

universe u

/-- For any `ε, C, α > 0`, every sufficiently large bipartite graph `G` with bipartition `(L, R)`
and minimum degree at least `C * |V(G)| ^ α` admits an `ε`-good partition `(L₁, L₂)` of `L`. -/
theorem exists_isEpsGoodPartition {ε C α : ℝ} (hε : 0 < ε) (hC : 0 < C) (hα : 0 < α) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (L R : Finset V),
      Disjoint L R → L ∪ R = Finset.univ →
      (∀ u v, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L)) →
      N ≤ Fintype.card V →
      (∀ v : V, C * (Fintype.card V : ℝ) ^ α ≤ (G.degree v : ℝ)) →
      ∃ L₁ L₂ : Finset V, IsEpsGoodPartition G L R L₁ L₂ ε := by
  by_cases hε_half : 1 / 2 ≤ ε
  · refine ⟨0, fun {V} _ _ G _ L R hdisj _ hbip _ _ ↦
      ⟨L, ∅, disjoint_empty_right L, union_empty L, fun v hv ↦ ?_⟩⟩
    have hsub : G.neighborFinset v ⊆ L := fun w hw ↦ by
      rcases hbip v w ((G.mem_neighborFinset v w).mp hw) with ⟨hvL, _⟩ | ⟨_, hwL⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj hvL hv)
      · exact hwL
    rw [inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, inter_empty, card_empty,
      Nat.cast_zero]
    have hd : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
    rw [show (G.degree v : ℝ) - (G.degree v : ℝ) / 2 = (G.degree v : ℝ) / 2 by ring,
      abs_of_nonneg (by positivity), zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    exact ⟨by nlinarith, by nlinarith⟩
  · push Not at hε_half
    obtain ⟨N, _, hNbound⟩ :=
      exists_nat_two_mul_exp_lt_one (by positivity : 0 < 2 * ε ^ 2 * C / 3) hα
    refine ⟨N, fun {V} _ _ G _ L R hdisj _ hbip hcard hmindeg ↦ ?_⟩
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    let P : Measure (L → ℕ) := Measure.pi fun _ : L ↦ Ber((1 : ℕ), 0, pHalf)
    let X : L → (L → ℕ) → ℝ := fun x ω ↦ (ω x : ℝ)
    have hindep : iIndepFun X P := by
      simpa [X, Function.comp_def] using (iIndepFun_eval_pi_bernoulliMeasure L pHalf).comp
        (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
    have hlaw_cast : ∀ x : L, HasLaw (X x) Ber((1 : ℝ), 0, pHalf) P :=
      TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : L ↦ pHalf)
    have hX_01 : ∀ x : L, ∀ᵐ ω ∂P, ω x = 0 ∨ ω x = 1 := ae_zero_or_one_pi_bernoulli pHalf
    have hX_Icc : ∀ x : L, ∀ᵐ ω ∂P, X x ω ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
      (hX_01 x).mono fun ω hω ↦ by rcases hω with h | h <;> simp [X, h]
    have hX_int : ∀ x : L, ∫ ω, X x ω ∂P = 1 / 2 := fun x ↦ by
      simpa [pHalf] using TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw_cast x)
    have hnb_sub : ∀ v ∈ R, G.neighborFinset v ⊆ L := fun v hv w hw ↦ by
      rcases hbip v w ((G.mem_neighborFinset v w).mp hw) with ⟨hvL, _⟩ | ⟨_, hwL⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj hvL hv)
      · exact hwL
    let sv : V → Finset L := fun v ↦ Finset.univ.filter fun x : L ↦ G.Adj v x.1
    have hsv_card : ∀ v ∈ R, (sv v).card = G.degree v := fun v hv ↦ by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ (G.mem_neighborFinset v x.1).mpr (mem_filter.mp hx).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, hnb_sub v hv hw⟩,
          mem_filter.mpr ⟨mem_univ _, (G.mem_neighborFinset v w).mp hw⟩, rfl⟩)
    let bad0 : Set (L → ℕ) := {ω | ∃ x : L, ω x ≠ 0 ∧ ω x ≠ 1}
    have hbad0_null : P.real bad0 = 0 := by
      have hnull : P bad0 = 0 := by
        rw [show bad0 = ⋃ x : L, {ω | ¬ (ω x = 0 ∨ ω x = 1)} by ext ω; simp [bad0, not_or],
          measure_iUnion_null_iff]
        exact fun x ↦ ae_iff.mp (hX_01 x)
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    let badV : V → Set (L → ℕ) := fun v ↦
      {ω | ε * (G.degree v : ℝ) ≤ |∑ x ∈ sv v, X x ω - (G.degree v : ℝ) / 2|}
    have hbadV_le : ∀ v ∈ R, P.real (badV v) ≤
        2 * Real.exp (-(2 * ε ^ 2 * C / 3 * (Fintype.card V : ℝ) ^ α)) := fun v hv ↦ by
      have hsum_int : (∑ x ∈ sv v, ∫ ω, X x ω ∂P) = (G.degree v : ℝ) / 2 := by
        simp_rw [hX_int]; rw [sum_const, hsv_card v hv, nsmul_eq_mul]; ring
      have hch := chernoff_two_sided_bernoulli hindep (s := sv v) (δ := 2 * ε)
        (fun x _ ↦ (hlaw_cast x).aemeasurable) (fun x _ ↦ hX_Icc x) ⟨by linarith, by linarith⟩
      rw [hsum_int, show 2 * ε * ((G.degree v : ℝ) / 2) = ε * (G.degree v : ℝ) by ring] at hch
      refine hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      linarith [mul_le_mul_of_nonneg_left (hmindeg v) (by positivity : 0 ≤ 2 * ε ^ 2 / 3)]
    have hbad_lt : P.real (bad0 ∪ ⋃ v ∈ R, badV v) < 1 := by
      have h1 := measureReal_union_le (μ := P) bad0 (⋃ v ∈ R, badV v)
      have h2 := measureReal_biUnion_finset_le (μ := P) R badV
      have h3 := (Finset.sum_le_sum hbadV_le).trans_eq (by rw [sum_const, nsmul_eq_mul])
      have hR_le : (R.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast card_le_univ R
      have hexp_nn := (Real.exp_pos (-(2 * ε ^ 2 * C / 3 * (Fintype.card V : ℝ) ^ α))).le
      have h5 := hNbound (Fintype.card V) hcard; nlinarith
    obtain ⟨ω, hω⟩ : ∃ ω : L → ℕ, ω ∉ bad0 ∪ ⋃ v ∈ R, badV v := by
      by_contra hall; push Not at hall
      rw [Set.eq_univ_of_forall hall, probReal_univ] at hbad_lt; exact lt_irrefl 1 hbad_lt
    have hω01 : ∀ x : L, ω x = 0 ∨ ω x = 1 := fun x ↦ by
      by_contra hx; push Not at hx; exact hω (Or.inl ⟨x, hx⟩)
    let L₁ : Finset V := (Finset.univ.filter fun x : L ↦ ω x = 1).map
      ⟨Subtype.val, Subtype.val_injective⟩
    have hL₁_sub : L₁ ⊆ L := fun u hu ↦ by rcases mem_map.mp hu with ⟨x, _, rfl⟩; exact x.2
    refine ⟨L₁, L \ L₁, disjoint_sdiff, union_sdiff_of_subset hL₁_sub, fun v hv ↦ ?_⟩
    have hsum_eq : ∑ x ∈ sv v, X x ω = ((G.neighborFinset v ∩ L₁).card : ℝ) := by
      have hcard_eq : (G.neighborFinset v ∩ L₁).card = ((sv v).filter fun x : L ↦ ω x = 1).card :=
        Finset.card_bij (fun u hu ↦ ⟨u, hL₁_sub (mem_inter.mp hu).2⟩)
          (fun u hu ↦ by
            rcases mem_inter.mp hu with ⟨huN, huL₁⟩; rcases mem_map.mp huL₁ with ⟨x, hx, hxu⟩
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (G.mem_neighborFinset v u).mp huN⟩,
              (Subtype.ext hxu.symm : (⟨u, hL₁_sub huL₁⟩ : L) = x) ▸ (mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun x hx ↦ by
            rcases mem_filter.mp hx with ⟨hxsv, hx1⟩
            exact ⟨x.1, mem_inter.mpr ⟨(G.mem_neighborFinset v x.1).mpr (mem_filter.mp hxsv).2,
              mem_map.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx1⟩, rfl⟩⟩, rfl⟩)
      rw [hcard_eq, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rcases hω01 x with h | h <;> simp [X, h]
    have hnotbadV : ω ∉ badV v := fun h ↦ hω (Or.inr (Set.mem_biUnion hv h))
    simp only [badV, Set.mem_ofPred_eq, not_le, hsum_eq] at hnotbadV
    have hpart : (G.neighborFinset v ∩ L₁).card + (G.neighborFinset v ∩ (L \ L₁)).card =
        G.degree v := by
      rw [← card_union_of_disjoint (disjoint_sdiff.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left, union_sdiff_of_subset hL₁_sub,
        inter_eq_left.mpr (hnb_sub v hv), card_neighborFinset_eq_degree]
    have hpartR : ((G.neighborFinset v ∩ L₁).card : ℝ) +
        ((G.neighborFinset v ∩ (L \ L₁)).card : ℝ) = (G.degree v : ℝ) := by exact_mod_cast hpart
    have hL₂_abs : |((G.neighborFinset v ∩ (L \ L₁)).card : ℝ) - (G.degree v : ℝ) / 2| =
        |((G.neighborFinset v ∩ L₁).card : ℝ) - (G.degree v : ℝ) / 2| := by
      rw [show ((G.neighborFinset v ∩ (L \ L₁)).card : ℝ) - (G.degree v : ℝ) / 2 =
        -(((G.neighborFinset v ∩ L₁).card : ℝ) - (G.degree v : ℝ) / 2) by linarith, abs_neg]
    exact ⟨hnotbadV.le, hL₂_abs ▸ hnotbadV.le⟩

end ChernoffAndGoodPartition

/-! ### Extremal numbers of forests versus graphs with cycles -/

section ForestVsCycleExtremal

private lemma isContained_of_isAcyclic_of_minDegree {V : Type*} [Fintype V] [Nonempty V]
    {K : SimpleGraph V} [DecidableRel K.Adj] :
    ∀ (m : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = m → H.IsAcyclic → (∀ x : V, m ≤ K.degree x) → H ⊑ K
  | 0, W, _, _, hcard, _, _ => by
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard; exact IsContained.of_isEmpty
  | m + 1, W, _, H, hcard, hacyc, hdeg => by
    classical
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨w, hw_deg⟩ := hacyc.exists_degree_le_one
    let W' := {u : W // u ≠ w}
    have hcard' : Fintype.card W' = m := by
      have h1 : Fintype.card W' = (Finset.univ.erase w).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr ⟨fun ⟨u, hu⟩ ↦ ⟨u, mem_erase.mpr ⟨hu, mem_univ u⟩⟩,
          fun ⟨u, hu⟩ ↦ ⟨u, (mem_erase.mp hu).1⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      rw [h1, card_erase_of_mem (mem_univ w), card_univ, hcard]; omega
    obtain ⟨f⟩ := isContained_of_isAcyclic_of_minDegree m (H.induce {u : W | u ≠ w}) hcard'
      (hacyc.embedding (Embedding.induce _)) (fun x ↦ Nat.le_of_succ_le (hdeg x))
    have hpick : ∀ x₀ : V, ∃ y ∈ K.neighborFinset x₀, y ∉ Finset.univ.image (fun u : W' ↦ f u) := by
      intro x₀
      have hlt : (Finset.univ.image (fun u : W' ↦ f u)).card < (K.neighborFinset x₀).card := by
        have h1 : (Finset.univ.image (fun u : W' ↦ f u)).card ≤ m :=
          card_image_le.trans (by rw [card_univ, hcard'])
        rw [card_neighborFinset_eq_degree]; have := hdeg x₀; omega
      exact Finset.exists_mem_notMem_of_card_lt_card hlt
    have hexists_y : ∃ y : V, y ∉ Finset.univ.image (fun u : W' ↦ f u) ∧
        ∀ u : W', H.Adj w u.1 → K.Adj y (f u) := by
      by_cases hnb : (H.neighborFinset w).Nonempty
      · obtain ⟨u₀, hu₀⟩ := hnb
        let u₀' : W' := ⟨u₀, ((H.mem_neighborFinset w u₀).mp hu₀).ne.symm⟩
        obtain ⟨y, hyN, hyNot⟩ := hpick (f u₀')
        refine ⟨y, hyNot, fun u hu ↦ ?_⟩
        rw [← card_neighborFinset_eq_degree] at hw_deg
        have hu_eq : u = u₀' := Subtype.ext
          (Finset.card_le_one.mp hw_deg u.1 ((H.mem_neighborFinset w u.1).mpr hu) u₀ hu₀)
        exact hu_eq ▸ ((K.mem_neighborFinset (f u₀') y).mp hyN).symm
      · obtain ⟨x₀⟩ := ‹Nonempty V›; obtain ⟨y, _, hyNot⟩ := hpick x₀
        exact ⟨y, hyNot, fun u hu ↦ False.elim (hnb ⟨u.1, (H.mem_neighborFinset w u.1).mpr hu⟩)⟩
    obtain ⟨y, hyNot, hyAdj⟩ := hexists_y
    let g : W → V := fun u ↦ if hu : u = w then y else f ⟨u, hu⟩
    have hginj : Function.Injective g := fun a b hab ↦ by
      by_cases ha : a = w <;> by_cases hb : b = w <;> simp only [g, ha, hb, ↓reduceDIte] at hab
      · exact ha.trans hb.symm
      · exact False.elim (hyNot (mem_image.mpr ⟨⟨b, hb⟩, mem_univ _, hab.symm⟩))
      · exact False.elim (hyNot (mem_image.mpr ⟨⟨a, ha⟩, mem_univ _, hab⟩))
      · exact congrArg Subtype.val (f.injective hab)
    refine ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, hginj⟩⟩
    by_cases ha : a = w
    · subst ha; simp only [g, hab.ne.symm, ↓reduceDIte]; exact hyAdj ⟨b, hab.ne.symm⟩ hab
    · by_cases hb : b = w
      · subst hb; simp only [g, ha, ↓reduceDIte]; exact (hyAdj ⟨a, ha⟩ hab.symm).symm
      · simp only [g, ha, hb, ↓reduceDIte]; exact f.toHom.map_rel' hab

/-- Every finite acyclic graph `H` satisfies `extremalNumber n H ≤ Fintype.card W * n`. -/
theorem extremalNumber_le_of_isAcyclic {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hH : H.IsAcyclic) (n : ℕ) :
    extremalNumber n H ≤ Fintype.card W * n := by
  classical
  rw [← Fintype.card_fin n, extremalNumber_le_iff]; intro G _ hfree
  by_contra hgt; push Not at hgt; rw [Fintype.card_fin] at hgt
  obtain ⟨S, hSne, hmin⟩ := exists_induce_minDegree_ge_of_card_edgeFinset_gt (G := G)
    (d := Fintype.card W) (by simpa [Fintype.card_fin] using hgt)
  have : Nonempty S := S.nonempty_coe_sort.mpr hSne
  exact hfree ((isContained_of_isAcyclic_of_minDegree (Fintype.card W) H rfl hH fun x ↦
    Nat.le_of_succ_le (hmin.trans (minDegree_le_degree _ x))).trans
    ⟨Copy.induce G (S : Set (Fin n))⟩)

private def matchingGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val % 2 = 0 ∧ v.val = u.val + 1) ∨ (v.val % 2 = 0 ∧ u.val = v.val + 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩

private instance instDecidableRelMatchingGraph (n : ℕ) : DecidableRel (matchingGraph n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma card_edgeFinset_matchingGraph (n : ℕ) :
    (matchingGraph n).edgeFinset.card = n / 2 := by
  have heq : (matchingGraph n).edgeFinset = (Finset.univ : Finset (Fin (n / 2))).image
      (fun k ↦ s(⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩)) := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, mem_image, mem_univ, true_and, Sym2.eq_iff,
        Fin.ext_iff]
      change ((u.val % 2 = 0 ∧ v.val = u.val + 1) ∨ (v.val % 2 = 0 ∧ u.val = v.val + 1)) ↔ _
      refine ⟨?_, fun ⟨k, h⟩ ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> [left; right] <;> omega⟩
      rintro (⟨_, _⟩ | ⟨_, _⟩)
      · exact ⟨⟨u.val / 2, by omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩⟩
      · exact ⟨⟨v.val / 2, by omega⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩⟩
  rw [heq, card_image_of_injective, card_univ, Fintype.card_fin]
  intro k₁ k₂ h; rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    have hval := congrArg Fin.val h1 <;> exact Fin.ext (by dsimp at hval; omega)

private def starGraphLocal (n : ℕ) [NeZero n] : SimpleGraph (Fin n) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.2 h1.1) (fun h1 ↦ h1.2 h1.1)⟩

private instance instDecidableRelStarGraphLocal (n : ℕ) [NeZero n] :
    DecidableRel (starGraphLocal n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma card_edgeFinset_starGraphLocal (n : ℕ) [NeZero n] :
    (starGraphLocal n).edgeFinset.card = n - 1 := by
  have heq : (starGraphLocal n).edgeFinset =
      (Finset.univ.erase (0 : Fin n)).image (fun i ↦ s((0 : Fin n), i)) := by
    ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, mem_image, mem_erase, mem_univ, and_true, Sym2.eq_iff]
      change ((a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)) ↔ _
      constructor
      · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
        · exact ⟨b, hb, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨a, ha, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, hi⟩
        · exact Or.inr ⟨rfl, hi⟩
  rw [heq, card_image_of_injective, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  intro i j hij; rw [Sym2.eq_iff] at hij
  rcases hij with ⟨-, hij⟩ | ⟨h0j, hi0⟩ <;> [exact hij; exact hi0.trans h0j]

/-- Every simple graph `H` with at least two edges satisfies `n / 2 ≤ extremalNumber n H`. -/
theorem half_le_extremalNumber_of_two_le_card_edgeSet {W : Type*} (H : SimpleGraph W)
    (hH : 2 ≤ H.edgeSet.ncard) (n : ℕ) :
    n / 2 ≤ extremalNumber n H := by
  classical
  have hfin : H.edgeSet.Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := (Set.one_lt_ncard hfin).mp (by omega)
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      rw [mem_edgeSet] at he₁ he₂
      by_cases hshare : u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂
      · have hcherry : ∃ a b c : W, b ≠ c ∧ H.Adj a b ∧ H.Adj a c := by
          rcases hshare with rfl | rfl | rfl | rfl
          · exact ⟨u₁, v₁, v₂, fun h ↦ hne (by rw [h]), he₁, he₂⟩
          · exact ⟨u₁, v₁, u₂, fun h ↦ hne (by rw [h, Sym2.eq_swap]), he₁, he₂.symm⟩
          · exact ⟨v₁, u₁, v₂, fun h ↦ hne (by rw [h, Sym2.eq_swap]), he₁.symm, he₂⟩
          · exact ⟨v₁, u₁, u₂, fun h ↦ hne (by rw [h]), he₁.symm, he₂.symm⟩
        obtain ⟨a, b, c, hbc, hab, hac⟩ := hcherry
        have hfree : H.Free (matchingGraph n) := fun ⟨f⟩ ↦ by
          have h1 : (matchingGraph n).Adj (f a) (f b) := f.toHom.map_rel' hab
          have h2 : (matchingGraph n).Adj (f a) (f c) := f.toHom.map_rel' hac
          have hfb : f b ≠ f c := fun h ↦ hbc (f.injective h)
          dsimp only [matchingGraph] at h1 h2
          rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        have hle := card_edgeFinset_le_extremalNumber (G := matchingGraph n) hfree
        rwa [card_edgeFinset_matchingGraph, Fintype.card_fin] at hle
      · push Not at hshare; rcases hshare with ⟨h12, h14, h32, h34⟩
        by_cases hn2 : n < 2
        · rw [show n / 2 = 0 by omega]; exact Nat.zero_le _
        · have : NeZero n := ⟨by omega⟩
          have hfree : H.Free (starGraphLocal n) := fun ⟨f⟩ ↦ by
            have h1 : (starGraphLocal n).Adj (f u₁) (f v₁) := f.toHom.map_rel' he₁
            have h2 : (starGraphLocal n).Adj (f u₂) (f v₂) := f.toHom.map_rel' he₂
            dsimp only [starGraphLocal] at h1 h2
            rcases h1 with ⟨h1a, _⟩ | ⟨h1b, _⟩ <;> rcases h2 with ⟨h2a, _⟩ | ⟨h2b, _⟩
            · exact h12 (f.injective (h1a.trans h2a.symm))
            · exact h14 (f.injective (h1a.trans h2b.symm))
            · exact h32 (f.injective (h1b.trans h2a.symm))
            · exact h34 (f.injective (h1b.trans h2b.symm))
          have hle := card_edgeFinset_le_extremalNumber (G := starGraphLocal n) hfree
          rw [card_edgeFinset_starGraphLocal, Fintype.card_fin] at hle; omega

/-- Every simple graph `H` that contains a cycle has superlinear extremal number: there exist
constants `K > 0` and `α > 0` such that `K * n ^ (1 + α) ≤ extremalNumber n H` for all `n ≥ 2`. -/
theorem exists_rpow_le_extremalNumber_of_not_isAcyclic {W : Type*} (H : SimpleGraph W)
    (hH : ¬ H.IsAcyclic) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ n : ℕ, 2 ≤ n → K * (n : ℝ) ^ (1 + α) ≤ (extremalNumber n H : ℝ) := by
  classical
  obtain ⟨a, w, hw, hwl⟩ := exists_egirth_eq_length.mpr hH
  have hℓ : 3 ≤ w.length := hw.three_le_length
  have hℓR : (3 : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast hℓ
  refine ⟨1 / 9, 1 / ((w.length : ℝ) - 1), by norm_num, div_pos one_pos (by linarith),
    fun n hn ↦ ?_⟩
  obtain ⟨G, _, hgirth, hedges⟩ := exists_egirth_gt_and_card_edgeFinset_ge hℓ hn
  have hfree : H.Free G := fun hsub ↦ not_lt_of_ge (hwl ▸ hsub.egirth_le) hgirth
  have hex := card_edgeFinset_le_extremalNumber (G := G) hfree
  rw [Fintype.card_fin] at hex
  exact hedges.trans (by exact_mod_cast hex)

end ForestVsCycleExtremal

/-! ### Four-cycle supersaturation -/

section FourCycleSupersaturation

/-- The finset of labeled `4`-cycles `(x, y, z, w)` in `G`: ordered `4`-tuples with `x ≠ z`,
`y ≠ w`, and edges `xy, yz, zw, wx`. Each unordered `4`-cycle contributes `8` tuples. -/
def fourCycleTuples {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (V × V × V × V) :=
  Finset.univ.filter fun p ↦
    p.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧
      G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2.1 ∧ G.Adj p.2.2.1 p.2.2.2 ∧ G.Adj p.2.2.2 p.1

theorem mem_fourCycleTuples {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y z w : V} :
    (x, y, z, w) ∈ fourCycleTuples G ↔
      x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x := by
  simp [fourCycleTuples]

private lemma nat_mul_pred_cast (a : ℕ) : ((a * (a - 1) : ℕ) : ℝ) = (a : ℝ) ^ 2 - (a : ℝ) := by
  cases a with | zero => simp | succ k => push_cast; ring

private lemma card_fourCycleTuples_eq_sum_codeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (fourCycleTuples G).card =
      ∑ p ∈ (Finset.univ : Finset V).offDiag,
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card *
          ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card - 1) := by
  have hcard : ∀ p : V × V,
      ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).offDiag).card =
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card *
          ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card - 1) := fun p ↦ by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  simp_rw [← hcard, ← Finset.card_sigma]
  refine Finset.card_bij
    (fun q _ ↦ (⟨(q.1, q.2.2.1), (q.2.1, q.2.2.2)⟩ : Σ _ : V × V, V × V)) ?_ ?_ ?_
  · rintro ⟨x, y, z, w⟩ hq
    rcases (mem_fourCycleTuples G).mp hq with ⟨hxz, hyw, hxy, hyz, hzw, hwx⟩
    exact mem_sigma.mpr ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hxz⟩,
      mem_offDiag.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy,
          (G.mem_neighborFinset z y).mpr hyz.symm⟩,
        mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr hwx.symm,
          (G.mem_neighborFinset z w).mpr hzw⟩, hyw⟩⟩
  · rintro ⟨x₁, y₁, z₁, w₁⟩ _ ⟨x₂, y₂, z₂, w₂⟩ _ h
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
  · rintro ⟨⟨x, z⟩, ⟨y, w⟩⟩ hmem
    rcases mem_sigma.mp hmem with ⟨hxz, hyw⟩; rw [mem_offDiag] at hxz hyw
    rcases mem_inter.mp hyw.1 with ⟨hxy, hzy⟩; rcases mem_inter.mp hyw.2.1 with ⟨hxw, hzw⟩
    exact ⟨(x, y, z, w), (mem_fourCycleTuples G).mpr ⟨hxz.2.2, hyw.2.2,
      (G.mem_neighborFinset x y).mp hxy, ((G.mem_neighborFinset z y).mp hzy).symm,
      (G.mem_neighborFinset z w).mp hzw, ((G.mem_neighborFinset x w).mp hxw).symm⟩, rfl⟩

private lemma sum_codeg_eq_sum_deg_mul_pred {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ p ∈ (Finset.univ : Finset V).offDiag,
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card =
      ∑ y : V, G.degree y * (G.degree y - 1) := by
  have hright : ∑ y : V, G.degree y * (G.degree y - 1) =
      ((Finset.univ : Finset V).sigma fun y ↦ (G.neighborFinset y).offDiag).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [Finset.offDiag_card, card_neighborFinset_eq_degree, Nat.mul_sub_left_distrib, mul_one]
  rw [← Finset.card_sigma, hright]
  refine Finset.card_bij (fun q _ ↦ (⟨q.2, q.1⟩ : Σ _ : V, V × V)) ?_ ?_ ?_
  · rintro ⟨⟨x, z⟩, y⟩ hq
    rcases mem_sigma.mp hq with ⟨hxz, hy⟩; rcases mem_inter.mp hy with ⟨hxy, hzy⟩
    exact mem_sigma.mpr ⟨mem_univ _, mem_offDiag.mpr
      ⟨(G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hxy).symm,
        (G.mem_neighborFinset y z).mpr ((G.mem_neighborFinset z y).mp hzy).symm,
        (mem_offDiag.mp hxz).2.2⟩⟩
  · rintro ⟨⟨x₁, z₁⟩, y₁⟩ _ ⟨⟨x₂, z₂⟩, y₂⟩ _ h
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · rintro ⟨y, ⟨x, z⟩⟩ hq
    rcases mem_sigma.mp hq with ⟨_, hxz⟩; rw [mem_offDiag] at hxz
    exact ⟨⟨(x, z), y⟩, mem_sigma.mpr ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hxz.2.2⟩,
      mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr ((G.mem_neighborFinset y x).mp hxz.1).symm,
        (G.mem_neighborFinset z y).mpr ((G.mem_neighborFinset y z).mp hxz.2.1).symm⟩⟩, rfl⟩

/-- **Four-cycle supersaturation (average-degree form)**: if a finite graph `G` on `n` vertices
has average degree `d = 2 * |E(G)| / n ≥ 20 * √n`, then `G` contains at least `8 * (2⁻⁵ * d⁴)`
labeled `4`-cycles (i.e., at least `2⁻⁵ * d⁴` unordered `4`-cycles). -/
theorem card_fourCycleTuples_ge_of_avgDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 20 * Real.sqrt (Fintype.card V : ℝ) ≤
      2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) :
    8 * ((2⁻¹ : ℝ) ^ 5 * (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ^ 4) ≤
      ((fourCycleTuples G).card : ℝ) := by
  set n : ℕ := Fintype.card V; set e : ℕ := G.edgeFinset.card
  set d : ℝ := 2 * (e : ℝ) / (n : ℝ)
  by_cases hn0 : n = 0
  · simp [d, hn0]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have h2e_le : 2 * e ≤ n * (n - 1) := by
      calc 2 * e = ∑ v : V, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
        _ ≤ ∑ _v : V, (n - 1) := Finset.sum_le_sum fun v _ ↦ by
            have := G.degree_lt_card_verts v; omega
        _ = n * (n - 1) := by rw [sum_const, card_univ, smul_eq_mul]
    have hd_le_n : d ≤ (n : ℝ) - 1 := by
      have h2eR : 2 * (e : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        have := (Nat.cast_le (α := ℝ)).mpr h2e_le
        rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (Nat.pos_of_ne_zero hn0),
          Nat.cast_one] at this
      rw [show d = 2 * (e : ℝ) / (n : ℝ) from rfl, div_le_iff₀ hn_pos]; nlinarith
    have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hsqrt_gt : (20 : ℝ) < Real.sqrt (n : ℝ) := by
      have hnn := Real.sqrt_nonneg (n : ℝ); nlinarith
    have hn_ge2 : 2 ≤ n := by exact_mod_cast (by nlinarith : (2 : ℝ) ≤ (n : ℝ))
    have hd_ge400 : (400 : ℝ) ≤ d := by linarith
    have hd_sq_ge : 400 * (n : ℝ) ≤ d ^ 2 := by nlinarith
    set S : ℝ := ∑ p ∈ (Finset.univ : Finset V).offDiag,
      ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card : ℝ)
    have hS_eq : S = ∑ y : V, ((G.degree y : ℝ) ^ 2 - (G.degree y : ℝ)) := by
      dsimp only [S]; rw [← Nat.cast_sum, sum_codeg_eq_sum_deg_mul_pred G, Nat.cast_sum]
      exact Finset.sum_congr rfl fun y _ ↦ nat_mul_pred_cast (G.degree y)
    have hsum_deg : (∑ y : V, (G.degree y : ℝ)) = (n : ℝ) * d := by
      rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
      change 2 * (e : ℝ) = (n : ℝ) * (2 * (e : ℝ) / (n : ℝ)); field_simp [hn_pos.ne']
    have hcs1 : ((n : ℝ) * d) ^ 2 ≤ (n : ℝ) * ∑ y : V, (G.degree y : ℝ) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
        (f := fun y : V ↦ (G.degree y : ℝ))
      rwa [card_univ, hsum_deg] at h
    have hS_ge34 : (3 / 4 : ℝ) * (n : ℝ) * d ^ 2 ≤ S := by
      rw [hS_eq, Finset.sum_sub_distrib, hsum_deg]
      have : (n : ℝ) * d ^ 2 ≤ ∑ y : V, (G.degree y : ℝ) ^ 2 := by nlinarith
      nlinarith
    set M : ℝ := ((Finset.univ : Finset V).offDiag.card : ℝ)
    have hM_eq : M = (n : ℝ) * ((n : ℝ) - 1) := by
      have hnat : (Finset.univ : Finset V).offDiag.card = n * (n - 1) := by
        rw [Finset.offDiag_card, card_univ, Nat.mul_sub_left_distrib, mul_one]
      rw [show M = ((Finset.univ : Finset V).offDiag.card : ℝ) from rfl, hnat, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hM_pos : 0 < M := by
      rw [hM_eq]
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
      nlinarith
    have hM_le : M ≤ (n : ℝ) ^ 2 := by rw [hM_eq]; nlinarith
    have hcs2 : S ^ 2 ≤ M * ∑ p ∈ (Finset.univ : Finset V).offDiag,
        ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h4c_ge : S ^ 2 / M - S ≤ ((fourCycleTuples G).card : ℝ) := by
      have h4c_eq : ((fourCycleTuples G).card : ℝ) =
          (∑ p ∈ (Finset.univ : Finset V).offDiag,
            ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card : ℝ) ^ 2) - S := by
        rw [card_fourCycleTuples_eq_sum_codeg, Nat.cast_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ nat_mul_pred_cast _
      rw [h4c_eq]
      have hdiv : S ^ 2 / M ≤ ∑ p ∈ (Finset.univ : Finset V).offDiag,
          ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card : ℝ) ^ 2 := by
        rwa [div_le_iff₀ hM_pos, mul_comm]
      linarith
    have hS_div_ge : (3 / 4 : ℝ) * (d ^ 2 / (n : ℝ)) ≤ S / M := by
      rw [mul_div_assoc', div_le_div_iff₀ hn_pos hM_pos]
      have := mul_le_mul_of_nonneg_left hM_le (by positivity : 0 ≤ (3 / 4 : ℝ) * d ^ 2)
      nlinarith
    have hd2_div_ge : (400 : ℝ) ≤ d ^ 2 / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; linarith
    have hSM_sub : (9 / 16 : ℝ) * (d ^ 2 / (n : ℝ)) ≤ S / M - 1 := by linarith
    have hprod : (27 / 64 : ℝ) * d ^ 4 ≤ S * (S / M - 1) := by
      have hS_nn : 0 ≤ S := by
        have : (0 : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) * d ^ 2 := by positivity
        linarith
      have hmul := mul_le_mul hS_ge34 hSM_sub (by positivity) hS_nn
      have halg : (3 / 4 : ℝ) * (n : ℝ) * d ^ 2 * ((9 / 16 : ℝ) * (d ^ 2 / (n : ℝ))) =
          (27 / 64 : ℝ) * d ^ 4 := by
        rw [show (3 / 4 : ℝ) * (n : ℝ) * d ^ 2 * ((9 / 16 : ℝ) * (d ^ 2 / (n : ℝ))) =
          (27 / 64 : ℝ) * d ^ 4 * ((n : ℝ) / (n : ℝ)) by ring, div_self hn_pos.ne', mul_one]
      linarith
    have hrew : S * (S / M - 1) = S ^ 2 / M - S := by ring
    rw [show 8 * ((2⁻¹ : ℝ) ^ 5 * d ^ 4) = (1 / 4 : ℝ) * d ^ 4 by ring]
    have : 0 ≤ d ^ 4 := by positivity
    linarith

/-- **Four-cycle supersaturation (Erdős–Simonovits)**: if `C ≥ 10` and an `n`-vertex simple graph
`G` has at least `C * n ^ (3 / 2)` edges, then `G` contains at least `8 * (C ^ 4 * n ^ 2 / 2)`
labeled `4`-cycles (i.e., at least `C ^ 4 * n ^ 2 / 2` unordered `4`-cycles). -/
theorem card_fourCycleTuples_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : ℝ} (hC : 10 ≤ C)
    (he : C * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) ≤ (G.edgeFinset.card : ℝ)) :
    8 * (C ^ 4 * (Fintype.card V : ℝ) ^ 2 / 2) ≤ ((fourCycleTuples G).card : ℝ) := by
  set n : ℕ := Fintype.card V
  by_cases hn0 : n = 0
  · simp [hn0]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow] at he
    have hd_ge_2C : 2 * C * Real.sqrt (n : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]; nlinarith
    have hd_ge_20 : 20 * Real.sqrt (n : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) / (n : ℝ) := by
      have := Real.sqrt_nonneg (n : ℝ); nlinarith
    have h4c := card_fourCycleTuples_ge_of_avgDegree G hd_ge_20
    have hpow4 := pow_le_pow_left₀ (by positivity) hd_ge_2C 4
    have hpow4_eq : (2 * C * Real.sqrt (n : ℝ)) ^ 4 = 16 * C ^ 4 * (n : ℝ) ^ 2 := by
      calc (2 * C * Real.sqrt (n : ℝ)) ^ 4 = 16 * C ^ 4 * (Real.sqrt (n : ℝ) ^ 2) ^ 2 := by ring
        _ = 16 * C ^ 4 * (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
    linarith

end FourCycleSupersaturation

/-! ### Ladder embedding (`P_t □ K_2`) in bipartite graphs -/

section PathProdK2

private lemma card_edgeFinset_bipartite_eq_sum_left {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V} (hXY : Disjoint X Y)
    (hbip : ∀ u v, H.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) :
    H.edgeFinset.card = ∑ x ∈ X, H.degree x := by
  classical
  have hnb : ∀ x ∈ X, H.neighborFinset x ⊆ Y := fun x hx y hy ↦ by
    rcases hbip x y ((H.mem_neighborFinset x y).mp hy) with ⟨_, hyY⟩ | ⟨hxY, _⟩
    · exact hyY
    · exact False.elim (Finset.disjoint_left.mp hXY hx hxY)
  have hsum : ∑ x ∈ X, H.degree x = (X.sigma fun x ↦ H.neighborFinset x).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun x _ ↦ (card_neighborFinset_eq_degree H x).symm
  rw [hsum]
  refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).symm
  · intro p hp
    exact mem_edgeFinset.mpr ((H.mem_neighborFinset p.1 p.2).mp (mem_sigma.mp hp).2)
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    rw [Sym2.eq_iff] at heq
    rcases mem_sigma.mp hp₁ with ⟨hx₁, hy₁⟩; rcases mem_sigma.mp hp₂ with ⟨hx₂, hy₂⟩
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hXY hx₁ (hnb _ hx₂ hy₂))
  · intro e he
    induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rcases hbip u v he with ⟨huX, _⟩ | ⟨_, hvX⟩
      · exact ⟨⟨u, v⟩, mem_sigma.mpr ⟨huX, (H.mem_neighborFinset u v).mpr he⟩, rfl⟩
      · exact ⟨⟨v, u⟩, mem_sigma.mpr ⟨hvX, (H.mem_neighborFinset v u).mpr he.symm⟩, Sym2.eq_swap⟩

private lemma peel_triples_aux {V : Type*} [DecidableEq V]
    (A₀ : Finset (V × Finset V)) (P₂ : Finset (Finset V)) (E₁ : Finset (V × V)) (t : ℕ)
    (A : Finset (V × Finset V)) (D₁ : Finset (Finset V)) (D₂ : Finset (V × V))
    (hsub : A ⊆ A₀) (hD₁_sub : D₁ ⊆ P₂) (hD₂_sub : D₂ ⊆ E₁)
    (hD₁_empty : ∀ p ∈ D₁, ∀ q ∈ A, q.2 ≠ p)
    (hD₂_empty : ∀ r ∈ D₂, ∀ q ∈ A, ¬ (q.1 = r.1 ∧ r.2 ∈ q.2))
    (hcount : A₀.card ≤ A.card + 2 * t * D₁.card + 2 * t * D₂.card) :
    ∃ A' ⊆ A₀,
      A₀.card ≤ A'.card + 2 * t * P₂.card + 2 * t * E₁.card ∧
      (∀ p ∈ P₂, (∃ q ∈ A', q.2 = p) → 2 * t ≤ (A'.filter fun q ↦ q.2 = p).card) ∧
      (∀ r ∈ E₁, (∃ q ∈ A', q.1 = r.1 ∧ r.2 ∈ q.2) →
        2 * t ≤ (A'.filter fun q ↦ q.1 = r.1 ∧ r.2 ∈ q.2).card) := by
  induction hk : A.card using Nat.strongRecOn generalizing A D₁ D₂ with
  | ind k ih =>
    by_cases h1 : ∃ p ∈ P₂, (∃ q ∈ A, q.2 = p) ∧ (A.filter fun q ↦ q.2 = p).card < 2 * t
    · obtain ⟨p, hpP₂, ⟨q₀, hq₀A, hq₀p⟩, hflt_lt⟩ := h1
      have hp_notMem : p ∉ D₁ := fun hpD ↦ hD₁_empty p hpD q₀ hq₀A hq₀p
      let A₁ := A.filter fun q ↦ q.2 ≠ p
      have hcard_add : A₁.card + (A.filter fun q ↦ q.2 = p).card = A.card := by
        rw [add_comm]
        exact Finset.card_filter_add_card_filter_not (fun q : V × Finset V ↦ q.2 = p)
      have hpos : 0 < (A.filter fun q ↦ q.2 = p).card :=
        card_pos.mpr ⟨q₀, mem_filter.mpr ⟨hq₀A, hq₀p⟩⟩
      refine ih A₁.card (by omega) A₁ (insert p D₁) D₂
        ((filter_subset _ _).trans hsub) (insert_subset hpP₂ hD₁_sub) hD₂_sub
        (fun p' hp' q hq ↦ (mem_insert.mp hp').elim (fun h ↦ h ▸ (mem_filter.mp hq).2)
          fun h ↦ hD₁_empty p' h q (mem_filter.mp hq).1)
        (fun r hr q hq ↦ hD₂_empty r hr q (mem_filter.mp hq).1) ?_ rfl
      rw [card_insert_of_notMem hp_notMem]
      have : 2 * t * (D₁.card + 1) = 2 * t * D₁.card + 2 * t := by ring
      omega
    · by_cases h2 : ∃ r ∈ E₁, (∃ q ∈ A, q.1 = r.1 ∧ r.2 ∈ q.2) ∧
          (A.filter fun q ↦ q.1 = r.1 ∧ r.2 ∈ q.2).card < 2 * t
      · obtain ⟨r, hrE₁, ⟨q₀, hq₀A, hq₀r⟩, hflt_lt⟩ := h2
        have hr_notMem : r ∉ D₂ := fun hrD ↦ hD₂_empty r hrD q₀ hq₀A hq₀r
        let A₁ := A.filter fun q ↦ ¬ (q.1 = r.1 ∧ r.2 ∈ q.2)
        have hcard_add : A₁.card + (A.filter fun q ↦ q.1 = r.1 ∧ r.2 ∈ q.2).card = A.card := by
          rw [add_comm]
          exact Finset.card_filter_add_card_filter_not
            (fun q : V × Finset V ↦ q.1 = r.1 ∧ r.2 ∈ q.2)
        have hpos : 0 < (A.filter fun q ↦ q.1 = r.1 ∧ r.2 ∈ q.2).card :=
          card_pos.mpr ⟨q₀, mem_filter.mpr ⟨hq₀A, hq₀r⟩⟩
        refine ih A₁.card (by omega) A₁ D₁ (insert r D₂)
          ((filter_subset _ _).trans hsub) hD₁_sub (insert_subset hrE₁ hD₂_sub)
          (fun p hp q hq ↦ hD₁_empty p hp q (mem_filter.mp hq).1)
          (fun r' hr' q hq ↦ (mem_insert.mp hr').elim (fun h ↦ h ▸ (mem_filter.mp hq).2)
            fun h ↦ hD₂_empty r' h q (mem_filter.mp hq).1) ?_ rfl
        rw [card_insert_of_notMem hr_notMem]
        have : 2 * t * (D₂.card + 1) = 2 * t * D₂.card + 2 * t := by ring
        omega
      · push Not at h1 h2
        have hmul1 := Nat.mul_le_mul_left (2 * t) (card_le_card hD₁_sub)
        have hmul2 := Nat.mul_le_mul_left (2 * t) (card_le_card hD₂_sub)
        exact ⟨A, hsub, by omega, h1, h2⟩

private lemma exists_fresh_y_for_pair {V : Type*} [DecidableEq V]
    {Y' : Finset V} {A : Finset (V × Finset V)} (p forbid : Finset V)
    (hA₁ : ∀ q ∈ A, q.1 ∈ Y') (hcard : forbid.card < (A.filter fun q ↦ q.2 = p).card) :
    ∃ y ∈ Y', y ∉ forbid ∧ (y, p) ∈ A := by
  let W : Finset V := Y'.filter fun w ↦ (w, p) ∈ A
  have hW_ge : (A.filter fun q ↦ q.2 = p).card ≤ W.card :=
    Finset.card_le_card_of_injOn Prod.fst
      (fun q hq ↦ by
        rcases mem_filter.mp hq with ⟨hqA, hqp⟩
        exact mem_filter.mpr ⟨hA₁ q hqA, by rw [← hqp]; exact hqA⟩)
      (fun q₁ hq₁ q₂ hq₂ hfst ↦
        Prod.ext hfst ((mem_filter.mp hq₁).2.trans (mem_filter.mp hq₂).2.symm))
  obtain ⟨y, hyW, hyNot⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcard.trans_le hW_ge)
  rcases mem_filter.mp hyW with ⟨hyY, hyA⟩
  exact ⟨y, hyY, hyNot, hyA⟩

private lemma injOn_Iic_one {V : Type*} {a b : V} (hab : a ≠ b) :
    Set.InjOn (fun i : ℕ ↦ if i = 0 then a else b) (Set.Iic 1) := by
  intro i hi j hj hij
  simp only [Set.mem_Iic] at hi hj
  have hi' : i = 0 ∨ i = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · rfl
  · exact False.elim (hab (by simpa using hij))
  · exact False.elim (hab (by simpa using hij.symm))
  · rfl

private lemma injOn_ite_Iic {V : Type*} {f : ℕ → V} {m : ℕ} {v : V}
    (hf : Set.InjOn f (Set.Iic m)) (hfresh : ∀ i ≤ m, v ≠ f i) :
    Set.InjOn (fun i ↦ if i = m + 1 then v else f i) (Set.Iic (m + 1)) := by
  intro i hi j hj hij
  simp only [Set.mem_Iic] at hi hj
  by_cases h1 : i = m + 1 <;> by_cases h2 : j = m + 1 <;> simp only [h1, h2, ↓reduceIte] at hij
  · exact h1.trans h2.symm
  · exact False.elim (hfresh j (by omega) hij)
  · exact False.elim (hfresh i (by omega) hij.symm)
  · exact hf (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) hij

private lemma build_ladder_sequences {V : Type*} [DecidableEq V]
    {H₁ : SimpleGraph V} {X Y' : Finset V} {A : Finset (V × Finset V)} {t : ℕ}
    (hAne : A.Nonempty)
    (hA_mem : ∀ q ∈ A, q.1 ∈ Y' ∧ q.2 ∈ X.powersetCard 2 ∧ ∀ x ∈ q.2, H₁.Adj x q.1)
    (hA₁ : ∀ p ∈ X.powersetCard 2, (∃ q ∈ A, q.2 = p) → 2 * t ≤ (A.filter fun q ↦ q.2 = p).card)
    (hA₂ : ∀ y ∈ Y', ∀ x ∈ X, (∃ q ∈ A, q.1 = y ∧ x ∈ q.2) →
      2 * t ≤ (A.filter fun q ↦ q.1 = y ∧ x ∈ q.2).card) :
    ∀ k : ℕ, 1 ≤ k → k ≤ t →
      ∃ x y : ℕ → V,
        (∀ i ≤ k, x i ∈ X) ∧ Set.InjOn x (Set.Iic k) ∧
        (∀ i ≤ k, y i ∈ Y') ∧ Set.InjOn y (Set.Iic k) ∧
        (∀ i ≤ k, H₁.Adj (x i) (y i)) ∧ (∀ i < k, H₁.Adj (x i) (y (i + 1))) ∧
        (∀ i < k, H₁.Adj (x (i + 1)) (y i)) ∧ (y k, {x (k - 1), x k}) ∈ A := by
  intro k hk1 hkt
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      obtain ⟨⟨y₀, p₀⟩, hq₀⟩ := hAne
      rcases hA_mem (y₀, p₀) hq₀ with ⟨hy₀Y, hp₀P₂, hp₀adj⟩
      rcases mem_powersetCard.mp hp₀P₂ with ⟨hp₀X, hp₀card⟩
      obtain ⟨x₀, x₁, hx01, rfl⟩ := Finset.card_eq_two.mp hp₀card
      have hcard_y := hA₁ {x₀, x₁} hp₀P₂ ⟨(y₀, {x₀, x₁}), hq₀, rfl⟩
      obtain ⟨y₁, hy₁Y, hy₁ne, hq₁⟩ := exists_fresh_y_for_pair {x₀, x₁} {y₀}
        (fun q hq ↦ (hA_mem q hq).1) (by rw [card_singleton]; omega)
      have hy01 : y₀ ≠ y₁ := fun h ↦ hy₁ne (mem_singleton.mpr h.symm)
      refine ⟨fun i ↦ if i = 0 then x₀ else x₁, fun i ↦ if i = 0 then y₀ else y₁,
        fun i hi ↦ by have hi' : i = 0 ∨ i = 1 := by omega
                      rcases hi' with rfl | rfl <;> exact hp₀X (by simp),
        injOn_Iic_one hx01,
        fun i hi ↦ by have hi' : i = 0 ∨ i = 1 := by omega
                      rcases hi' with rfl | rfl <;> simp [hy₀Y, hy₁Y],
        injOn_Iic_one hy01, ?_, ?_, ?_, by simpa using hq₁⟩
      · intro i hi; have hi' : i = 0 ∨ i = 1 := by omega
        rcases hi' with rfl | rfl
        · exact hp₀adj x₀ (by simp)
        · exact (hA_mem _ hq₁).2.2 x₁ (by simp)
      · intro i hi; have hi0 : i = 0 := by omega
        subst hi0; exact (hA_mem _ hq₁).2.2 x₀ (by simp)
      · intro i hi; have hi0 : i = 0 := by omega
        subst hi0; exact hp₀adj x₁ (by simp)
    · obtain ⟨x, y, hxX, hxInj, hyY, hyInj, hadj_diag, hadj_up, hadj_dn, hlast⟩ :=
        ih (by omega) (by omega)
      have hcard_x := hA₂ (y m) (hyY m le_rfl) (x m) (hxX m le_rfl)
        ⟨(y m, {x (m - 1), x m}), hlast, rfl, by simp⟩
      let Z : Finset V := X.filter fun z ↦ z ≠ x m ∧ (y m, {x m, z}) ∈ A
      have hZ_ge : 2 * t ≤ Z.card := by
        have hsurj : (A.filter fun q ↦ q.1 = y m ∧ x m ∈ q.2) ⊆
            Z.image (fun z ↦ (y m, {x m, z})) := fun q hq ↦ by
          rcases mem_filter.mp hq with ⟨hqA, hq1, hxm⟩
          rcases mem_powersetCard.mp (hA_mem q hqA).2.1 with ⟨hqX, hqcard⟩
          obtain ⟨a, b, hab, hq2⟩ := Finset.card_eq_two.mp hqcard
          rw [hq2] at hxm hqX
          rcases mem_insert.mp hxm with rfl | hb
          · exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hqX (by simp), hab.symm,
              by rw [← hq1, ← hq2]; exact hqA⟩, Prod.ext hq1.symm hq2.symm⟩
          · have hbm : x m = b := mem_singleton.mp hb
            have hswap : ({x m, a} : Finset V) = {a, b} := by rw [hbm, Finset.pair_comm]
            exact mem_image.mpr ⟨a, mem_filter.mpr ⟨hqX (by simp), hbm ▸ hab,
              by rw [hswap, ← hq1, ← hq2]; exact hqA⟩, Prod.ext hq1.symm (hswap.trans hq2.symm)⟩
        exact hcard_x.trans ((card_le_card hsurj).trans card_image_le)
      have hlt_x : ((Finset.range (m + 1)).image x).card < Z.card := by
        have := card_image_le (f := x) (s := Finset.range (m + 1)); rw [card_range] at this; omega
      obtain ⟨x_next, hx_nextZ, hx_nextNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_x
      rcases mem_filter.mp hx_nextZ with ⟨hx_nextX, hx_next_ne, hq_xm⟩
      have hpair_sub : ({x m, x_next} : Finset V) ⊆ X := fun z hz ↦
        (mem_insert.mp hz).elim (fun h ↦ h ▸ hxX m le_rfl) fun h ↦ (mem_singleton.mp h) ▸ hx_nextX
      have hcard_y := hA₁ {x m, x_next} (mem_powersetCard.mpr ⟨hpair_sub,
        card_pair hx_next_ne.symm⟩) ⟨(y m, {x m, x_next}), hq_xm, rfl⟩
      have hforb_y : ((Finset.range (m + 1)).image y).card <
          (A.filter fun q ↦ q.2 = {x m, x_next}).card := by
        have := card_image_le (f := y) (s := Finset.range (m + 1)); rw [card_range] at this; omega
      obtain ⟨y_next, hy_nextY, hy_nextNot, hq_ynext⟩ :=
        exists_fresh_y_for_pair {x m, x_next} ((Finset.range (m + 1)).image y)
          (fun q hq ↦ (hA_mem q hq).1) hforb_y
      have hx_fresh : ∀ i ≤ m, x_next ≠ x i := fun i hi heq ↦
        hx_nextNot (mem_image.mpr ⟨i, mem_range.mpr (by omega), heq.symm⟩)
      have hy_fresh : ∀ i ≤ m, y_next ≠ y i := fun i hi heq ↦
        hy_nextNot (mem_image.mpr ⟨i, mem_range.mpr (by omega), heq.symm⟩)
      let x' : ℕ → V := fun i ↦ if i = m + 1 then x_next else x i
      let y' : ℕ → V := fun i ↦ if i = m + 1 then y_next else y i
      refine ⟨x', y',
        fun i hi ↦ by by_cases h : i = m + 1
                      · simp [x', h, hx_nextX]
                      · simp [x', h, hxX i (by omega)],
        injOn_ite_Iic hxInj hx_fresh,
        fun i hi ↦ by by_cases h : i = m + 1
                      · simp [y', h, hy_nextY]
                      · simp [y', h, hyY i (by omega)],
        injOn_ite_Iic hyInj hy_fresh, ?_, ?_, ?_,
        by simpa [x', y', show m ≠ m + 1 by omega] using hq_ynext⟩
      · intro i hi; by_cases h : i = m + 1 <;> simp only [x', y', h, ↓reduceIte]
        · exact (hA_mem _ hq_ynext).2.2 x_next (by simp)
        · exact hadj_diag i (by omega)
      · intro i hi; by_cases h : i = m
        · rw [h]; simp only [x', y', show m ≠ m + 1 by omega, ↓reduceIte]
          exact (hA_mem _ hq_ynext).2.2 (x m) (by simp)
        · simp only [x', y', show i ≠ m + 1 by omega, show i + 1 ≠ m + 1 by omega, ↓reduceIte]
          exact hadj_up i (by omega)
      · intro i hi; by_cases h : i = m
        · rw [h]; simp only [x', y', show m ≠ m + 1 by omega, ↓reduceIte]
          exact (hA_mem _ hq_xm).2.2 x_next (by simp)
        · simp only [x', y', show i ≠ m + 1 by omega, show i + 1 ≠ m + 1 by omega, ↓reduceIte]
          exact hadj_dn i (by omega)

private lemma copy_pathProdK2_of_ladder {V : Type*} {H : SimpleGraph V} {X Y : Finset V}
    (hXY : Disjoint X Y) {t : ℕ} {x y : ℕ → V}
    (hxX : ∀ i ≤ t, x i ∈ X) (hxInj : Set.InjOn x (Set.Iic t))
    (hyY : ∀ i ≤ t, y i ∈ Y) (hyInj : Set.InjOn y (Set.Iic t))
    (hdiag : ∀ i ≤ t, H.Adj (x i) (y i)) (hup : ∀ i < t, H.Adj (x i) (y (i + 1)))
    (hdn : ∀ i < t, H.Adj (x (i + 1)) (y i)) :
    (pathGraph (t + 1) □ completeGraph (Fin 2)) ⊑ H := by
  let φ : Fin (t + 1) × Fin 2 → V := fun p ↦
    if (p.1.val + p.2.val) % 2 = 0 then x p.1.val else y p.1.val
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt; have hb₁ := b₁.isLt; have hb₂ := b₂.isLt
    dsimp only [φ] at h
    split_ifs at h with h1 h2
    · have hi := hxInj (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) h
      exact Prod.ext (Fin.ext hi) (Fin.ext (by dsimp; omega))
    · exact False.elim (Finset.disjoint_left.mp hXY (hxX i₁.val (by omega))
        (h ▸ hyY i₂.val (by omega)))
    · exact False.elim (Finset.disjoint_left.mp hXY (hxX i₂.val (by omega))
        (h.symm ▸ hyY i₁.val (by omega)))
    · have hi := hyInj (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) h
      exact Prod.ext (Fin.ext hi) (Fin.ext (by dsimp; omega))
  refine ⟨⟨⟨φ, fun {p q} hpq ↦ ?_⟩, hφ_inj⟩⟩
  rcases p with ⟨i, b⟩; rcases q with ⟨j, c⟩
  have hi := i.isLt; have hj := j.isLt; have hb := b.isLt; have hc := c.isLt
  rw [boxProd_adj] at hpq; dsimp only at hpq
  rcases hpq with ⟨hij, rfl⟩ | ⟨hbc, rfl⟩
  · rw [pathGraph_adj] at hij; dsimp only [φ]
    rcases hij with hstep | hstep <;> split_ifs with h1 h2
    · omega
    · rw [← hstep]; exact hup i.val (by omega)
    · rw [← hstep]; exact (hdn i.val (by omega)).symm
    · omega
    · omega
    · rw [← hstep]; exact hdn j.val (by omega)
    · rw [← hstep]; exact (hup j.val (by omega)).symm
    · omega
  · have hne : b.val ≠ c.val := fun h ↦ hbc (Fin.ext h)
    dsimp only [φ]; split_ifs with h1 h2
    · omega
    · exact hdiag i.val (by omega)
    · exact (hdiag i.val (by omega)).symm
    · omega

private lemma exists_peeled_cherries {V : Type*} [Fintype V] [DecidableEq V]
    (H₁ : SimpleGraph V) [DecidableRel H₁.Adj] {X Y Y' : Finset V} {t : ℕ}
    (hXY' : Disjoint X Y') (hY'_sub : Y' ⊆ Y) (hY : Y.Nonempty) (ht : 1 ≤ t)
    (hbip₁ : ∀ u v, H₁.Adj u v → (u ∈ X ∧ v ∈ Y') ∨ (u ∈ Y' ∧ v ∈ X))
    (hdegY' : ∀ y ∈ Y', 10 * t ≤ H₁.degree y)
    (he₁_ge : 10 * t * Y.card ≤ H₁.edgeFinset.card)
    (hX_bound : (X.card : ℝ) * (10 * (t : ℝ) * Real.sqrt (Y.card : ℝ)) ≤
      (H₁.edgeFinset.card : ℝ)) :
    ∃ A : Finset (V × Finset V), A.Nonempty ∧
      (∀ q ∈ A, q.1 ∈ Y' ∧ q.2 ∈ X.powersetCard 2 ∧ ∀ x ∈ q.2, H₁.Adj x q.1) ∧
      (∀ p ∈ X.powersetCard 2, (∃ q ∈ A, q.2 = p) → 2 * t ≤ (A.filter fun q ↦ q.2 = p).card) ∧
      (∀ y ∈ Y', ∀ x ∈ X, (∃ q ∈ A, q.1 = y ∧ x ∈ q.2) →
        2 * t ≤ (A.filter fun q ↦ q.1 = y ∧ x ∈ q.2).card) := by
  let P₂ : Finset (Finset V) := X.powersetCard 2
  let E₁ : Finset (V × V) := (Y' ×ˢ X).filter fun r ↦ H₁.Adj r.2 r.1
  let A₀ : Finset (V × Finset V) := (Y' ×ˢ P₂).filter fun q ↦ ∀ x ∈ q.2, H₁.Adj x q.1
  have hnbX : ∀ y ∈ Y', H₁.neighborFinset y ⊆ X := fun y hy x hx ↦ by
    rcases hbip₁ y x ((H₁.mem_neighborFinset y x).mp hx) with ⟨hyX, _⟩ | ⟨_, hxX⟩
    · exact False.elim (Finset.disjoint_left.mp hXY' hyX hy)
    · exact hxX
  have hE₁_right : H₁.edgeFinset.card = ∑ y ∈ Y', H₁.degree y :=
    card_edgeFinset_bipartite_eq_sum_left H₁ hXY'.symm fun _ _ h ↦ (hbip₁ _ _ h).symm
  have hA₀_card : A₀.card = ∑ y ∈ Y', (H₁.degree y).choose 2 := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [← Finset.card_filter, ← card_neighborFinset_eq_degree, ← card_powersetCard]
    refine congrArg Finset.card (by
      ext p; simp only [mem_filter, mem_powersetCard, P₂]
      refine ⟨fun ⟨⟨_, hp2⟩, hadj⟩ ↦ ⟨fun x hx ↦ (H₁.mem_neighborFinset y x).mpr (hadj x hx).symm,
        hp2⟩, fun ⟨hpN, hp2⟩ ↦ ⟨⟨hpN.trans (hnbX y hy), hp2⟩,
        fun x hx ↦ ((H₁.mem_neighborFinset y x).mp (hpN hx)).symm⟩⟩)
  have hE₁_card : E₁.card = H₁.edgeFinset.card := by
    rw [hE₁_right, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [← Finset.card_filter, ← card_neighborFinset_eq_degree]
    refine congrArg Finset.card (by
      ext x; simp only [mem_filter, mem_neighborFinset]
      exact ⟨fun ⟨_, hadj⟩ ↦ hadj.symm,
        fun hadj ↦ ⟨hnbX y hy ((H₁.mem_neighborFinset y x).mpr hadj), hadj.symm⟩⟩)
  set m : ℝ := (H₁.edgeFinset.card : ℝ); set ny : ℝ := (Y.card : ℝ)
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hny_pos : 0 < ny := by dsimp only [ny]; exact_mod_cast card_pos.mpr hY
  have hm_ge : 10 * (t : ℝ) * ny ≤ m := by
    change 10 * (t : ℝ) * (Y.card : ℝ) ≤ (H₁.edgeFinset.card : ℝ); exact_mod_cast he₁_ge
  have hm_pos : 0 < m := by nlinarith
  have hA₀_ge : (9 / 20 : ℝ) * (m ^ 2 / ny) ≤ (A₀.card : ℝ) := by
    have hcs : m ^ 2 ≤ ny * ∑ y ∈ Y', (H₁.degree y : ℝ) ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := Y') (f := fun y ↦ (H₁.degree y : ℝ))
      rw [show (∑ y ∈ Y', (H₁.degree y : ℝ)) = m by rw [← Nat.cast_sum, ← hE₁_right]] at h1
      have hY'_le : (Y'.card : ℝ) ≤ ny := by
        change (Y'.card : ℝ) ≤ (Y.card : ℝ); exact_mod_cast card_le_card hY'_sub
      have hnn : 0 ≤ ∑ y ∈ Y', (H₁.degree y : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    rw [hA₀_card, Nat.cast_sum]
    calc (9 / 20 : ℝ) * (m ^ 2 / ny) ≤ (9 / 20 : ℝ) * ∑ y ∈ Y', (H₁.degree y : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hny_pos).mpr (by linarith)) (by norm_num)
      _ = ∑ y ∈ Y', (9 / 20 : ℝ) * (H₁.degree y : ℝ) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ y ∈ Y', ((H₁.degree y).choose 2 : ℝ) := Finset.sum_le_sum fun y hy ↦ by
          have hd10R : (10 : ℝ) ≤ (H₁.degree y : ℝ) := by
            have := hdegY' y hy; exact_mod_cast (by omega : 10 ≤ H₁.degree y)
          rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num),
            nat_mul_pred_cast, Nat.cast_ofNat]; nlinarith
  obtain ⟨A, hA_sub, hA_count, hA₁, hA₂⟩ :=
    peel_triples_aux A₀ P₂ E₁ t A₀ ∅ ∅ Subset.rfl (empty_subset _) (empty_subset _)
      (fun _ h ↦ False.elim (notMem_empty _ h)) (fun _ h ↦ False.elim (notMem_empty _ h)) (by simp)
  have hAne : A.Nonempty := by
    rw [← card_pos]
    have hP₂_card : (P₂.card : ℝ) ≤ (X.card : ℝ) ^ 2 / 2 := by
      rw [card_powersetCard, Nat.choose_two_right,
        Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num),
        nat_mul_pred_cast, Nat.cast_ofNat]; linarith [Nat.cast_nonneg (α := ℝ) X.card]
    have hX_sq : (X.card : ℝ) ^ 2 * (100 * (t : ℝ) * ny) ≤ m ^ 2 := by
      have h1 : (X.card : ℝ) ^ 2 * (100 * (t : ℝ) ^ 2 * ny) ≤ m ^ 2 := by
        calc (X.card : ℝ) ^ 2 * (100 * (t : ℝ) ^ 2 * ny)
            = ((X.card : ℝ) * (10 * (t : ℝ) * Real.sqrt ny)) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hny_pos.le]; ring
          _ ≤ m ^ 2 := pow_le_pow_left₀ (by positivity) hX_bound 2
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith : (t : ℝ) ≤ (t : ℝ) ^ 2)
          (by norm_num : (0 : ℝ) ≤ 100)) hny_pos.le) (sq_nonneg (X.card : ℝ))
      linarith
    have hP₂_le : (2 * (t : ℝ)) * (P₂.card : ℝ) ≤ (1 / 100 : ℝ) * (m ^ 2 / ny) := by
      rw [mul_div_assoc', le_div_iff₀ hny_pos]
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP₂_card (by positivity : 0 ≤ 2 * (t : ℝ))) hny_pos.le]
    have hE₁_le : (2 * (t : ℝ)) * (E₁.card : ℝ) ≤ (1 / 5 : ℝ) * (m ^ 2 / ny) := by
      rw [hE₁_card, mul_div_assoc', le_div_iff₀ hny_pos]; nlinarith
    have hcountR : (A₀.card : ℝ) ≤ (A.card : ℝ) +
        (2 * (t : ℝ)) * (P₂.card : ℝ) + (2 * (t : ℝ)) * (E₁.card : ℝ) := by exact_mod_cast hA_count
    have hq : 0 < m ^ 2 / ny := by positivity
    exact_mod_cast (by linarith : (0 : ℝ) < (A.card : ℝ))
  have hA_mem : ∀ q ∈ A, q.1 ∈ Y' ∧ q.2 ∈ X.powersetCard 2 ∧ ∀ x ∈ q.2, H₁.Adj x q.1 := fun q hq ↦
    let ⟨hqP, hadj⟩ := mem_filter.mp (hA_sub hq); let ⟨hy, hp⟩ := mem_product.mp hqP; ⟨hy, hp, hadj⟩
  exact ⟨A, hAne, hA_mem, hA₁, fun y hy x hx ⟨q, hqA, hq1, hq2⟩ ↦
    hA₂ (y, x) (mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, hq1 ▸ (hA_mem q hqA).2.2 x hq2⟩)
      ⟨q, hqA, hq1, hq2⟩⟩

/-- **Ladder embedding in asymmetric dense bipartite graphs**: if `H` is bipartite with parts
`(X, Y)`, `1 ≤ t`, `Y` is nonempty, `|E(H)| ≥ 20 * t * |Y|`, and every vertex `x ∈ X` has
`deg_H(x) ≥ 20 * t * √|Y|`, then `H` contains a copy of `pathGraph (t + 1) □ completeGraph (Fin 2)`.
-/
theorem exists_copy_pathProdK2 {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V}
    (hXY : Disjoint X Y) (hbip : ∀ u v, H.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
    {t : ℕ} (ht : 1 ≤ t) (hY : Y.Nonempty)
    (he : 20 * (t : ℝ) * (Y.card : ℝ) ≤ (H.edgeFinset.card : ℝ))
    (hdegX : ∀ x ∈ X, 20 * (t : ℝ) * Real.sqrt (Y.card : ℝ) ≤ (H.degree x : ℝ)) :
    (pathGraph (t + 1) □ completeGraph (Fin 2)) ⊑ H := by
  classical
  let Y' : Finset V := Y.filter fun y ↦ 10 * t ≤ H.degree y
  let H₁ : SimpleGraph V := H.between (X : Set V) (Y' : Set V)
  have hXY' : Disjoint X Y' := hXY.mono_right (filter_subset _ _)
  have hbip₁ : ∀ u v, H₁.Adj u v → (u ∈ X ∧ v ∈ Y') ∨ (u ∈ Y' ∧ v ∈ X) := fun _ _ h ↦
    (between_adj.mp h).2
  have hdeg₁_eq : ∀ y ∈ Y', H₁.degree y = H.degree y := fun y hy ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    exact congrArg Finset.card (by
      ext x; simp only [mem_neighborFinset, H₁, between_adj, mem_coe]
      refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, Or.inr ⟨hy, ?_⟩⟩⟩
      rcases hbip y x hadj with ⟨hyX, _⟩ | ⟨_, hxX⟩
      · exact False.elim (Finset.disjoint_left.mp hXY' hyX hy)
      · exact hxX)
  have he_nat : 20 * t * Y.card ≤ H.edgeFinset.card :=
    Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
  have hsum_low : ∑ y ∈ Y \ Y', H.degree y ≤ 10 * t * Y.card := by
    calc ∑ y ∈ Y \ Y', H.degree y ≤ ∑ _y ∈ Y \ Y', (10 * t) := Finset.sum_le_sum fun y hy ↦ by
          have : ¬ (10 * t ≤ H.degree y) := fun h ↦
            (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, h⟩)
          omega
      _ = (Y \ Y').card * (10 * t) := by rw [sum_const, smul_eq_mul]
      _ ≤ Y.card * (10 * t) := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
      _ = 10 * t * Y.card := by ring
  have he_split : H.edgeFinset.card = H₁.edgeFinset.card + ∑ y ∈ Y \ Y', H.degree y := by
    rw [card_edgeFinset_bipartite_eq_sum_left H hXY.symm (fun _ _ h ↦ (hbip _ _ h).symm),
      card_edgeFinset_bipartite_eq_sum_left H₁ hXY'.symm (fun _ _ h ↦ (hbip₁ _ _ h).symm),
      Finset.sum_congr rfl hdeg₁_eq, ← Finset.sum_union disjoint_sdiff,
      union_sdiff_of_subset (filter_subset _ _)]
  have h20 : 20 * t * Y.card = 2 * (10 * t * Y.card) := by ring
  have he₁_ge_half : H.edgeFinset.card ≤ 2 * H₁.edgeFinset.card := by omega
  have he₁_ge_10 : 10 * t * Y.card ≤ H₁.edgeFinset.card := by omega
  have hX_bound : (X.card : ℝ) * (10 * (t : ℝ) * Real.sqrt (Y.card : ℝ)) ≤
      (H₁.edgeFinset.card : ℝ) := by
    have hsumX : (X.card : ℝ) * (20 * (t : ℝ) * Real.sqrt (Y.card : ℝ)) ≤
        (H.edgeFinset.card : ℝ) := by
      rw [card_edgeFinset_bipartite_eq_sum_left H hXY hbip, Nat.cast_sum, ← nsmul_eq_mul,
        ← sum_const]; exact Finset.sum_le_sum hdegX
    linarith [show (H.edgeFinset.card : ℝ) ≤ 2 * (H₁.edgeFinset.card : ℝ) by
      exact_mod_cast he₁_ge_half]
  obtain ⟨A, hAne, hA_mem, hA₁, hA₂⟩ := exists_peeled_cherries H₁ hXY' (filter_subset _ _) hY ht
    hbip₁ (fun y hy ↦ (hdeg₁_eq y hy).symm ▸ (mem_filter.mp hy).2) he₁_ge_10 hX_bound
  obtain ⟨x, y, hxX, hxInj, hyY, hyInj, hdiag, hup, hdn, _⟩ :=
    build_ladder_sequences hAne hA_mem hA₁ hA₂ t ht le_rfl
  exact copy_pathProdK2_of_ladder hXY' hxX hxInj hyY hyInj
    (fun i hi ↦ between_le (hdiag i hi)) (fun i hi ↦ between_le (hup i hi))
    (fun i hi ↦ between_le (hdn i hi))

end PathProdK2

end Papers.arxiv_2501_12953
