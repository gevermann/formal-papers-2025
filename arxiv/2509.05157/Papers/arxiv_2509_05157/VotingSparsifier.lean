module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.TwoOutContraction
public import CslibFrontier.Probability.IID
import CslibFrontier.Algorithms.Lean.Karger.MinCutCount
import CslibFrontier.Probability.Concentration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Quotient

/-!
# Voting NMC Sparsifier Construction (`theorem:contractedgraph`, Algorithm 1)

This module proves Theorem `theorem:contractedgraph` and Algorithm 1 (`algorithm:contraction`) of
`main.tex` (Section 4, lines 322–359, citing Ghaffari, Nowicki, and
Thorup SODA 2020 Theorem 2.1) unconditionally under standard Lean axioms.

Given a simple graph `G` on `Fin n` (`n ≥ 2`) with minimum degree `δ = G.minDegree ≥ 1` and any
user-chosen reliability exponent `c ≥ 1`, Algorithm 1 draws `q = votingNumSamples n c = Θ_c(log n)`
independent random 2-out contractions `G₁, ..., G_q`, computes a `(δ + 1)`-forest decomposition
`F i` of each `G_i`, keeps all edges `E_{≥ r}` appearing in at least `r = votingThreshold n c`
decompositions (`q = 512 * r`), and contracts `E_{< r} = E(G) \ E_{≥ r}`.

## Main definitions

* `votingNumSamples`, `votingThreshold`: sample count `q = Θ_c(log n)` and threshold `r = q / 512`.
* `votingPreservedEdges`, `votingContractEdges`: edge sets `E_{≥ r}` and `E_{< r}` of Algorithm 1.
* `VotingSparsifierGood`: event on `ω : Fin q → TwoOutChoice G` that guarantees the size bounds
  and exact NMC sparsifier property for **every** choice of `(δ + 1)`-forest decompositions.

## Main results

* `multigraphWeight_edgeFinset_eq_adjWeight`: `multigraphWeight id G.edgeFinset = adjWeight G`.
* `voting_edge_bound`: double counting gives `|E_{≥ r}| ≤ 1024 * B * n`.
* `voting_vertex_bound`: the handshaking lemma on small vs large components of `G[E_{< r}]` gives
  `|V(G / E_{< r})| * δ ≤ n + 2 * |E_{≥ r}|`.
* `voting_isNMCSparsifier`: when every non-trivial minimum cut survives at least `r` 2-out draws,
  `G / E_{< r}` is an `IsNMCSparsifier` of `G`.
* `theorem_contractedgraph`: under `q` independent random 2-out draws, Algorithm 1 succeeds with
  probability at least `1 - 1 / n ^ c` (producing `O_c(n / δ)` vertices, `O_c(n)` edges, and
  preserving all non-trivial minimum cuts of `G`).
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open scoped ENNReal
open Cslib.Multigraph Cslib.WeightedCut Cslib.Probability

/-- Number of independent 2-out samples `q = Θ_c(log n)` in Algorithm 1 (`main.tex:333`). -/
def votingNumSamples (n c : ℕ) : ℕ :=
  131072 * (c + 3) * (Nat.log 2 n + 1)

/-- Voting threshold `r = q / 512 = Θ_c(log n)` in Algorithm 1 (`main.tex:338`). -/
def votingThreshold (n c : ℕ) : ℕ :=
  256 * (c + 3) * (Nat.log 2 n + 1)

/-- Exact divisibility `votingNumSamples n c = 512 * votingThreshold n c`. -/
theorem votingNumSamples_eq_mul_threshold (n c : ℕ) :
    votingNumSamples n c = 512 * votingThreshold n c := by
  unfold votingNumSamples votingThreshold
  ring

/-- `votingThreshold n c` is strictly positive for all `n, c`. -/
theorem votingThreshold_pos (n c : ℕ) : 0 < votingThreshold n c := by
  unfold votingThreshold
  positivity

/-- Exact formula for `votingNumSamples n c`. -/
theorem votingNumSamples_eq (n c : ℕ) :
    votingNumSamples n c = 131072 * (c + 3) * (Nat.log 2 n + 1) := by
  unfold votingNumSamples; rfl

/-- `n ↦ votingNumSamples n c` is polylogarithmic for every fixed `c`. -/
theorem isPolyLog_votingNumSamples (c : ℕ) : IsPolyLog (fun n => votingNumSamples n c) :=
  isPolyLog_iff.mpr ⟨131072 * (c + 3), 1, fun n => by rw [votingNumSamples_eq, pow_one]⟩

/-- Edges `E_{≥ r}` of `G` appearing in at least `r` of the `q` forest decompositions `F i`
(Algorithm 1, `main.tex:339`). -/
def votingPreservedEdges {n q k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (F : Fin q → Fin k → Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter fun e => r ≤ (Finset.univ.filter fun i : Fin q => e ∈ forestUnion (F i)).card

/-- Edges `E_{< r} = E(G) \ E_{≥ r}` contracted in Algorithm 1 (`main.tex:340`). -/
def votingContractEdges {n q k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (F : Fin q → Fin k → Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset \ votingPreservedEdges G r F

/-- Membership characterization for `votingPreservedEdges`. -/
theorem mem_votingPreservedEdges_iff {n q k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (F : Fin q → Fin k → Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    e ∈ votingPreservedEdges G r F ↔
      e ∈ G.edgeFinset ∧
        r ≤ (Finset.univ.filter fun i : Fin q => e ∈ forestUnion (F i)).card := by
  unfold votingPreservedEdges
  simp

/-- Membership characterization for `votingContractEdges`. -/
theorem mem_votingContractEdges_iff {n q k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (F : Fin q → Fin k → Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    e ∈ votingContractEdges G r F ↔ e ∈ G.edgeFinset ∧ e ∉ votingPreservedEdges G r F := by
  unfold votingContractEdges
  simp

/-- `votingPreservedEdges G r F` is a subset of `G.edgeFinset`. -/
theorem votingPreservedEdges_subset {n q k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (F : Fin q → Fin k → Finset (Sym2 (Fin n))) :
    votingPreservedEdges G r F ⊆ G.edgeFinset := fun _ he =>
  ((mem_votingPreservedEdges_iff G r F _).mp he).1

/-- `votingContractEdges G r F` is a subset of `G.edgeFinset`. -/
theorem votingContractEdges_subset {n q k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (F : Fin q → Fin k → Finset (Sym2 (Fin n))) :
    votingContractEdges G r F ⊆ G.edgeFinset := fun _ he =>
  ((mem_votingContractEdges_iff G r F _).mp he).1

/-- Every preserved edge under contracting `E_{< r}` belongs to `E_{≥ r}`. -/
theorem preservedEdges_votingContract_subset {n q k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : ℕ) (F : Fin q → Fin k → Finset (Sym2 (Fin n))) :
    preservedEdges id G.edgeFinset (votingContractEdges G r F : Set (Sym2 (Fin n))) ⊆
      votingPreservedEdges G r F := by
  intro e he
  have heG : e ∈ G.edgeFinset := preservedEdges_subset id G.edgeFinset _ he
  have hnot : e ∉ votingContractEdges G r F := by
    intro hmem
    exact disjoint_preservedEdges_con id G.edgeFinset _ he (Finset.mem_coe.mpr hmem)
  by_contra hnp
  exact hnot ((mem_votingContractEdges_iff G r F e).mpr ⟨heG, hnp⟩)

/-- For any symmetric loopless weight matrix `W` and distinct vertices `u ≠ v`,
`cutWeight W {u} + cutWeight W {v} = cutWeight W {u, v} + 2 * W u v`. -/
private theorem cutWeight_pair_identity {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) {u v : V} (huv : u ≠ v) :
    cutWeight W {u} + cutWeight W {v} = cutWeight W {u, v} + 2 * W u v := by
  have hu_rest : Finset.univ \ ({u} : Finset V) = Insert.insert v (Finset.univ \ {u, v}) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_insert, not_or]
    by_cases hxv : x = v
    · subst hxv; simp [huv.symm]
    · simp [hxv]
  have hv_rest : Finset.univ \ ({v} : Finset V) = Insert.insert u (Finset.univ \ {u, v}) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_insert, not_or]
    by_cases hxu : x = u
    · subst hxu; simp [huv]
    · simp [hxu]
  have hv_not : v ∉ Finset.univ \ ({u, v} : Finset V) := by simp
  have hu_not : u ∉ Finset.univ \ ({u, v} : Finset V) := by simp
  have hc_u : cutWeight W {u} = W u v + ∑ x ∈ Finset.univ \ {u, v}, W u x := by
    rw [cutWeight, Finset.sum_singleton, hu_rest, Finset.sum_insert hv_not]
  have hc_v : cutWeight W {v} = W v u + ∑ x ∈ Finset.univ \ {u, v}, W v x := by
    rw [cutWeight, Finset.sum_singleton, hv_rest, Finset.sum_insert hu_not]
  have hc_uv : cutWeight W {u, v} =
      (∑ x ∈ Finset.univ \ {u, v}, W u x) + ∑ x ∈ Finset.univ \ {u, v}, W v x := by
    rw [cutWeight, Finset.sum_pair huv]
  have hsym : W v u = W u v := hW.1 v u
  omega

/-- For a simple graph `G`, `multigraphWeight id G.edgeFinset` coincides with `adjWeight G`. -/
theorem multigraphWeight_edgeFinset_eq_adjWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    multigraphWeight id G.edgeFinset = adjWeight G := by
  have hcut_eq : ∀ S : Finset V, cutWeight (multigraphWeight id G.edgeFinset) S =
      cutWeight (adjWeight G) S := by
    intro S
    rw [cutWeight_multigraphWeight, ← card_simpleEdgeCut_eq_cutWeight]
    refine Finset.card_bij (fun e _ => e) ?_ (fun _ _ _ _ h => h) ?_
    · intro e he
      refine Sym2.ind (fun a b => ?_) e he
      intro hab
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hab
      rw [mem_simpleEdgeCut_iff G]
      obtain ⟨hadj, u, hu, v, hv, heq⟩ := hab
      have hv' : v ∉ S := (Finset.mem_sdiff.mp hv).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Or.inl ⟨hu, hv'⟩⟩
      · exact ⟨hadj, Or.inr ⟨hu, hv'⟩⟩
    · intro e he
      refine Sym2.ind (fun a b => ?_) e he
      intro hab
      obtain ⟨hadj, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := (mem_simpleEdgeCut_iff G).mp hab
      · refine ⟨s(a, b), ?_, rfl⟩
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨hadj, a, ha, b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩, rfl⟩
      · refine ⟨s(a, b), ?_, rfl⟩
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨hadj, b, hb, a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩, Sym2.eq_swap⟩
  funext u v
  by_cases huv : u = v
  · subst huv
    rw [(isMultigraph_multigraphWeight id G.edgeFinset).2 u, (isMultigraph_adjWeight G).2 u]
  · have h1 := cutWeight_pair_identity (isMultigraph_multigraphWeight id G.edgeFinset) huv
    have h2 := cutWeight_pair_identity (isMultigraph_adjWeight G) huv
    rw [hcut_eq {u}, hcut_eq {v}, hcut_eq {u, v}] at h1
    omega

/-! ### Deterministic properties of Algorithm 1 (edge bound, vertex bound, NMC preservation) -/

section Deterministic

/-- Double-counting edge bound of Algorithm 1 (`main.tex:345–347`): if `q = 512 * r` with `r > 0`
and each of the `q` 2-out contractions has at most `B * (n / δ)` components, then the preserved
edge set `E_{≥ r}` satisfies `|E_{≥ r}| ≤ 1024 * B * n`. -/
theorem voting_edge_bound {n q r δ B : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hδ : 1 ≤ δ) (hr : 0 < r) (hq : q = 512 * r)
    (ω : Fin q → TwoOutChoice G)
    (hcomp : ∀ i : Fin q, twoOutCompCount G (ω i) ≤ B * (n / δ))
    (F : Fin q → Fin (δ + 1) → Finset (Sym2 (Fin n)))
    (hF : ∀ i : Fin q, IsKForestDecomposition
      (Sym2.map (contractMap id (twoOutEdges G (ω i) : Set (Sym2 (Fin n)))))
      G.edgeFinset (δ + 1) (F i)) :
    (votingPreservedEdges G r F).card ≤ 1024 * B * n := by
  classical
  have hFi_le : ∀ i : Fin q, (forestUnion (F i)).card ≤ 2 * B * n := by
    intro i
    have : Fintype (Quotient (joinsSetoid id (twoOutEdges G (ω i) : Set (Sym2 (Fin n))))) :=
      Fintype.ofFinite _
    have h1 := (hF i).card_forestUnion_le
    rw [← twoOutCompCount_eq_card G (ω i)] at h1
    have h2 : twoOutCompCount G (ω i) - 1 ≤ B * (n / δ) :=
      le_trans (Nat.sub_le _ 1) (hcomp i)
    have h3 : δ + 1 ≤ 2 * δ := by omega
    have h4 : δ * (n / δ) ≤ n := Nat.mul_div_le n δ
    calc (forestUnion (F i)).card
        ≤ (δ + 1) * (twoOutCompCount G (ω i) - 1) := h1
      _ ≤ (2 * δ) * (B * (n / δ)) := Nat.mul_le_mul h3 h2
      _ = 2 * B * (δ * (n / δ)) := by ring
      _ ≤ 2 * B * n := Nat.mul_le_mul_left (2 * B) h4
  have hdouble :
      r * (votingPreservedEdges G r F).card ≤ ∑ i : Fin q, (forestUnion (F i)).card := by
    calc r * (votingPreservedEdges G r F).card
        = ∑ _e ∈ votingPreservedEdges G r F, r := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ votingPreservedEdges G r F,
            (Finset.univ.filter fun i : Fin q => e ∈ forestUnion (F i)).card :=
            Finset.sum_le_sum fun e he => ((mem_votingPreservedEdges_iff G r F e).mp he).2
      _ = ∑ i : Fin q,
            ((votingPreservedEdges G r F).filter fun e => e ∈ forestUnion (F i)).card := by
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
      _ ≤ ∑ i : Fin q, (forestUnion (F i)).card := by
            refine Finset.sum_le_sum fun i _ => Finset.card_le_card fun e he => ?_
            exact (Finset.mem_filter.mp he).2
  have hsum_le : ∑ i : Fin q, (forestUnion (F i)).card ≤ q * (2 * B * n) := by
    calc ∑ i : Fin q, (forestUnion (F i)).card
        ≤ ∑ _i : Fin q, (2 * B * n) := Finset.sum_le_sum fun i _ => hFi_le i
      _ = q * (2 * B * n) := by simp
  have hmul : r * (votingPreservedEdges G r F).card ≤ r * (1024 * B * n) := by
    calc r * (votingPreservedEdges G r F).card
        ≤ q * (2 * B * n) := hdouble.trans hsum_le
      _ = r * (1024 * B * n) := by rw [hq]; ring
  exact Nat.le_of_mul_le_mul_left hmul hr

/-- Handshaking vertex-count bound of Algorithm 1 (`main.tex:348–353`): contracting
`E_{< r} = E(G) \ E_{≥ r}` yields a multigraph whose vertex count satisfies
`|V(G / E_{< r})| * δ ≤ n + 2 * |E_{≥ r}|`. -/
theorem voting_vertex_bound {n q r δ k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmin : ∀ v : Fin n, δ ≤ G.degree v)
    (F : Fin q → Fin k → Finset (Sym2 (Fin n)))
    [Fintype (Quotient (joinsSetoid id (votingContractEdges G r F : Set (Sym2 (Fin n)))))] :
    Fintype.card (Quotient (joinsSetoid id (votingContractEdges G r F : Set (Sym2 (Fin n))))) * δ ≤
      n + 2 * (votingPreservedEdges G r F).card := by
  classical
  let E_ge := votingPreservedEdges G r F
  let E_lt := votingContractEdges G r F
  let π := contractMap id (E_lt : Set (Sym2 (Fin n)))
  let fiber (x : Quotient (joinsSetoid id (E_lt : Set (Sym2 (Fin n))))) : Finset (Fin n) :=
    Finset.univ.filter fun v : Fin n => π v = x
  have hfib_disj :
      (↑(Finset.univ : Finset (Quotient (joinsSetoid id (E_lt : Set (Sym2 (Fin n)))))) :
        Set _).PairwiseDisjoint fiber := by
    intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvx hvy
    exact hxy ((Finset.mem_filter.mp hvx).2.symm.trans (Finset.mem_filter.mp hvy).2)
  have hfib_union : Finset.univ.biUnion fiber = (Finset.univ : Finset (Fin n)) := by
    ext v; simp [fiber]
  let large := Finset.univ.filter fun x => δ < (fiber x).card
  let small := Finset.univ.filter fun x => (fiber x).card ≤ δ
  have hpart_card :
      Fintype.card (Quotient (joinsSetoid id (E_lt : Set (Sym2 (Fin n))))) =
        large.card + small.card := by
    have hdisj : Disjoint large small := Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [large, small, Finset.mem_filter] at h1 h2
      omega
    have hunion : large ∪ small = Finset.univ := by
      ext x; simp only [large, small, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact lt_or_ge δ (fiber x).card
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hlarge_bound : large.card * δ ≤ n := by
    calc large.card * δ
        = ∑ _x ∈ large, δ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ large, (fiber x).card :=
          Finset.sum_le_sum fun x hx => le_of_lt (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x : Quotient (joinsSetoid id (E_lt : Set (Sym2 (Fin n)))), (fiber x).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = (Finset.univ.biUnion fiber).card := (Finset.card_biUnion hfib_disj).symm
      _ = n := by rw [hfib_union, Finset.card_univ, Fintype.card_fin]
  have hsmall_step : ∀ x ∈ small,
      δ ≤ ∑ v ∈ fiber x, (E_ge.filter fun e => v ∈ e).card := by
    intro x hx
    have hleδ : (fiber x).card ≤ δ := (Finset.mem_filter.mp hx).2
    have hne : (fiber x).Nonempty := by
      obtain ⟨v, hv⟩ := contractMap_surjective id (E_lt : Set (Sym2 (Fin n))) x
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    have h1s : 1 ≤ (fiber x).card := Finset.card_pos.mpr hne
    have hdeg_out : ∀ v ∈ fiber x,
        δ + 1 - (fiber x).card ≤ (E_ge.filter fun e => v ∈ e).card := by
      intro v hv
      have hin : (G.neighborFinset v ∩ fiber x).card ≤ (fiber x).card - 1 := by
        have hsub : G.neighborFinset v ∩ fiber x ⊆ (fiber x).erase v := by
          intro w hw
          obtain ⟨hwN, hwF⟩ := Finset.mem_inter.mp hw
          have hne_wv : w ≠ v := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v w).mp hwN)).symm
          exact Finset.mem_erase.mpr ⟨hne_wv, hwF⟩
        calc (G.neighborFinset v ∩ fiber x).card
            ≤ ((fiber x).erase v).card := Finset.card_le_card hsub
          _ = (fiber x).card - 1 := Finset.card_erase_of_mem hv
      have hout : δ + 1 - (fiber x).card ≤ (G.neighborFinset v \ fiber x).card := by
        have hsum := Finset.card_sdiff_add_card_inter (G.neighborFinset v) (fiber x)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hsum
        have hdv := hmin v
        omega
      have hinj : (G.neighborFinset v \ fiber x).card ≤ (E_ge.filter fun e => v ∈ e).card := by
        refine Finset.card_le_card_of_injOn (fun w => s(v, w)) ?_ ?_
        · intro w hw
          obtain ⟨hwN, hwF⟩ := Finset.mem_sdiff.mp hw
          have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hwN
          have heG : s(v, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
          have hnotLt : s(v, w) ∉ E_lt := by
            intro hmem
            have hj : Joins id (E_lt : Set (Sym2 (Fin n))) v w :=
              Joins.of_mem (Finset.mem_coe.mpr hmem) rfl
            have hπeq : π v = π w := (contractMap_eq_iff id _).mpr hj
            have hπv : π v = x := (Finset.mem_filter.mp hv).2
            exact hwF (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hπeq.symm.trans hπv⟩)
          have heGe : s(v, w) ∈ E_ge := by
            by_contra hnp
            exact hnotLt ((mem_votingContractEdges_iff G r F _).mpr ⟨heG, hnp⟩)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨heGe, Sym2.mem_mk_left v w⟩)
        · intro w₁ _ w₂ _ heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
          · exact h
          · exact h2.trans h1
      exact hout.trans hinj
    have hprod : δ ≤ (fiber x).card * (δ + 1 - (fiber x).card) := by
      have hleδ1 : (fiber x).card ≤ δ + 1 := by omega
      have hnn : 0 ≤ ((fiber x).card - 1) * (δ - (fiber x).card) := Nat.zero_le _
      zify [h1s, hleδ, hleδ1] at hnn ⊢
      nlinarith
    calc δ ≤ (fiber x).card * (δ + 1 - (fiber x).card) := hprod
      _ = ∑ _v ∈ fiber x, (δ + 1 - (fiber x).card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ fiber x, (E_ge.filter fun e => v ∈ e).card := Finset.sum_le_sum hdeg_out
  have hhand : ∑ v : Fin n, (E_ge.filter fun e => v ∈ e).card = 2 * E_ge.card := by
    have hswap :
        ∑ v : Fin n, (E_ge.filter fun e => v ∈ e).card =
          ∑ e ∈ E_ge, (Finset.univ.filter fun v : Fin n => v ∈ e).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have htwo : ∀ e ∈ E_ge, (Finset.univ.filter fun v : Fin n => v ∈ e).card = 2 := by
      intro e he
      have heG : e ∈ G.edgeFinset := votingPreservedEdges_subset G r F he
      refine Sym2.ind (fun a b => ?_) e heG
      intro hab
      have hne : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hab)
      have hset : (Finset.univ.filter fun v : Fin n => v ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      rw [hset, Finset.card_pair hne]
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsmall_bound : small.card * δ ≤ 2 * E_ge.card := by
    calc small.card * δ
        = ∑ _x ∈ small, δ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ small, ∑ v ∈ fiber x, (E_ge.filter fun e => v ∈ e).card :=
          Finset.sum_le_sum hsmall_step
      _ ≤ ∑ x : Quotient (joinsSetoid id (E_lt : Set (Sym2 (Fin n)))),
            ∑ v ∈ fiber x, (E_ge.filter fun e => v ∈ e).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = ∑ v ∈ Finset.univ.biUnion fiber, (E_ge.filter fun e => v ∈ e).card :=
          (Finset.sum_biUnion hfib_disj).symm
      _ = 2 * E_ge.card := by rw [hfib_union]; exact hhand
  rw [hpart_card, add_mul]
  exact Nat.add_le_add hlarge_bound hsmall_bound

/-- NMC preservation of Algorithm 1 (`main.tex:354–357`): if `δ = G.minDegree` (so
`minCut (adjWeight G) ≤ δ`) and every non-trivial minimum cut of `G` survives at least `r` of the
`q` 2-out contractions, then contracting `E_{< r}` yields an `IsNMCSparsifier` of `adjWeight G`. -/
theorem voting_isNMCSparsifier {n q r δ : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hδ_eq : G.minDegree = δ)
    (ω : Fin q → TwoOutChoice G)
    (hcuts : ∀ S : Finset (Fin n), IsNonTrivialMinCut (adjWeight G) S →
      ∃ I : Finset (Fin q), r ≤ I.card ∧ ∀ i ∈ I, TwoOutPreservesCut G S (ω i))
    (F : Fin q → Fin (δ + 1) → Finset (Sym2 (Fin n)))
    (hF : ∀ i : Fin q, IsKForestDecomposition
      (Sym2.map (contractMap id (twoOutEdges G (ω i) : Set (Sym2 (Fin n)))))
      G.edgeFinset (δ + 1) (F i))
    [DecidableEq (Quotient (joinsSetoid id (votingContractEdges G r F : Set (Sym2 (Fin n)))))] :
    IsNMCSparsifier (adjWeight G)
      (contractMap id (votingContractEdges G r F : Set (Sym2 (Fin n))))
      (contractedWeight id G.edgeFinset (votingContractEdges G r F : Set (Sym2 (Fin n)))) := by
  classical
  rw [← multigraphWeight_edgeFinset_eq_adjWeight G]
  refine isNMCSparsifier_of_disjoint_nonTrivialMinCuts id G.edgeFinset
    (votingContractEdges G r F : Set (Sym2 (Fin n))) ?_
  intro S hS e he u v huv
  rw [multigraphWeight_edgeFinset_eq_adjWeight G] at hS
  have he_mem := (mem_votingContractEdges_iff G r F e).mp (Finset.mem_coe.mp he)
  have heG : e ∈ G.edgeFinset := he_mem.1
  have hnotGe : e ∉ votingPreservedEdges G r F := he_mem.2
  have hmin_le_δ : minCut (adjWeight G) ≤ δ := by
    have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
    rw [← hδ_eq, hv₀, ← rowDeg_adjWeight G v₀]
    exact minCut_le_rowDeg (by simpa using hn) (isMultigraph_adjWeight G) v₀
  suffices hcross : ∀ a b : Fin n, e = s(a, b) → a ∈ S → b ∉ S → False by
    constructor
    · intro hu; by_contra hv; exact hcross u v huv hu hv
    · intro hv; by_contra hu; exact hcross v u (huv.trans Sym2.eq_swap) hv hu
  intro a b hab ha hb
  obtain ⟨I, hIcard, hIpres⟩ := hcuts S hS
  have hsub : I ⊆ Finset.univ.filter fun i : Fin q => e ∈ forestUnion (F i) := by
    intro i hi
    have hpres : TwoOutPreservesCut G S (ω i) := hIpres i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    let πi := contractMap id (twoOutEdges G (ω i) : Set (Sym2 (Fin n)))
    have : Fintype (Quotient (joinsSetoid id (twoOutEdges G (ω i) : Set (Sym2 (Fin n))))) :=
      Fintype.ofFinite _
    let Si := S.image πi
    have hpull : ∀ x : Fin n, πi x ∈ Si ↔ x ∈ S := by
      intro x
      simp only [Si, Finset.mem_image]
      constructor
      · rintro ⟨y, hyS, hyx⟩
        have hj : Joins id (twoOutEdges G (ω i) : Set (Sym2 (Fin n))) y x :=
          (contractMap_eq_iff id _).mp hyx
        clear hyx
        induction hj with
        | refl => exact hyS
        | @tail p q' _ hstep ih =>
          obtain ⟨g, hg, hpq⟩ := hstep
          exact (hpres.no_crossing (Finset.mem_coe.mp hg) hpq).mp ih
      · intro hxS; exact ⟨x, hxS, rfl⟩
    have haSi : πi a ∈ Si := (hpull a).mpr ha
    have hbSi : πi b ∉ Si := fun hmem => hb ((hpull b).mp hmem)
    have hcut_eq :
        cutWeight (multigraphWeight (Sym2.map πi) G.edgeFinset) Si = cutWeight (adjWeight G) S := by
      rw [cutWeight_multigraphWeight, ← card_simpleEdgeCut_eq_cutWeight]
      refine Finset.card_bij (fun g _ => g) ?_ (fun _ _ _ _ h => h) ?_
      · intro g hg
        refine Sym2.ind (fun x y => ?_) g hg
        intro hxy
        simp only [Finset.mem_filter] at hxy
        obtain ⟨hgG, c, hc, d, hd, hmap⟩ := hxy
        have hd' : d ∉ Si := (Finset.mem_sdiff.mp hd).2
        rw [Sym2.map_mk, Sym2.eq_iff] at hmap
        rw [mem_simpleEdgeCut_iff G]
        rcases hmap with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨SimpleGraph.mem_edgeFinset.mp hgG,
            Or.inl ⟨(hpull x).mp (hx ▸ hc), fun hyS => hd' (hy ▸ (hpull y).mpr hyS)⟩⟩
        · exact ⟨SimpleGraph.mem_edgeFinset.mp hgG,
            Or.inr ⟨(hpull y).mp (hy ▸ hc), fun hxS => hd' (hx ▸ (hpull x).mpr hxS)⟩⟩
      · intro g hg
        refine Sym2.ind (fun x y => ?_) g hg
        intro hxy
        obtain ⟨hadj, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ := (mem_simpleEdgeCut_iff G).mp hxy
        · refine ⟨s(x, y), ?_, rfl⟩
          simp only [Finset.mem_filter]
          exact ⟨SimpleGraph.mem_edgeFinset.mpr hadj, πi x, (hpull x).mpr hx, πi y,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hy ((hpull y).mp h)⟩, rfl⟩
        · refine ⟨s(x, y), ?_, rfl⟩
          simp only [Finset.mem_filter]
          exact ⟨SimpleGraph.mem_edgeFinset.mpr hadj, πi y, (hpull y).mpr hy, πi x,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hx ((hpull x).mp h)⟩,
            Sym2.eq_swap⟩
    have hcut_le : cutWeight (multigraphWeight (Sym2.map πi) G.edgeFinset) Si ≤ δ + 1 := by
      rw [hcut_eq, (isNonTrivialMinCut_iff.mp hS).2]
      omega
    have hend : Sym2.map πi e = s(πi a, πi b) := by rw [hab, Sym2.map_mk]
    exact (hF i).mem_forestUnion_of_cutWeight_le hcut_le heG hend haSi hbSi
  have hr_le : r ≤ (Finset.univ.filter fun i : Fin q => e ∈ forestUnion (F i)).card :=
    hIcard.trans (Finset.card_le_card hsub)
  exact hnotGe ((mem_votingPreservedEdges_iff G r F e).mpr ⟨heG, hr_le⟩)

end Deterministic

/-! ### Probabilistic success bound (`theorem:contractedgraph`, Algorithm 1) -/

section Probabilistic

/-- Good event on `q` independent 2-out samples `ω`: every sample has `≤ (1045 + 2 * c) * (n / δ)`
components and every non-trivial minimum cut of `G` survives at least `votingThreshold n c` samples.
Whenever `VotingSparsifierGood` holds, **every** valid choice of `(δ + 1)`-forest decompositions
yields an NMC sparsifier with `O_c(n / δ)` vertices and `O_c(n)` edges. -/
def VotingSparsifierGood {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (δ c : ℕ) (ω : Fin (votingNumSamples n c) → TwoOutChoice G) : Prop :=
  (∀ i : Fin (votingNumSamples n c), twoOutCompCount G (ω i) ≤ (1045 + 2 * c) * (n / δ)) ∧
  (∀ S : Finset (Fin n), IsNonTrivialMinCut (adjWeight G) S →
    ∃ I : Finset (Fin (votingNumSamples n c)),
      votingThreshold n c ≤ I.card ∧ ∀ i ∈ I, TwoOutPreservesCut G S (ω i))

/-- Semantic unfolding of `VotingSparsifierGood`. -/
theorem votingSparsifierGood_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (δ c : ℕ) (ω : Fin (votingNumSamples n c) → TwoOutChoice G) :
    VotingSparsifierGood G δ c ω ↔
      (∀ i : Fin (votingNumSamples n c), twoOutCompCount G (ω i) ≤ (1045 + 2 * c) * (n / δ)) ∧
      (∀ S : Finset (Fin n), IsNonTrivialMinCut (adjWeight G) S →
        ∃ I : Finset (Fin (votingNumSamples n c)),
          votingThreshold n c ≤ I.card ∧ ∀ i ∈ I, TwoOutPreservesCut G S (ω i)) := by
  unfold VotingSparsifierGood; rfl

/-- Elementary bound: for `n ≥ 2` and `c ≥ 1`, `2 * votingNumSamples n c ≤ n ^ (c + 21)`. -/
private theorem two_mul_votingNumSamples_le_pow {n c : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c) :
    2 * votingNumSamples n c ≤ n ^ (c + 21) := by
  have hc_pow : c + 3 ≤ 2 ^ (c + 2) := by
    clear hn
    induction c with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · norm_num
      · have ih' := ih (by omega)
        have h1 : k + 1 + 1 + 2 = (k + 1 + 2) + 1 := by omega
        rw [h1, pow_succ]
        have heq : k + 1 + 2 = k + 3 := by omega
        rw [heq] at ih' ⊢
        omega
  have hlog_le : Nat.log 2 n + 1 ≤ n := by
    have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
    omega
  have h2pow : 2 ^ (c + 20) ≤ n ^ (c + 20) := Nat.pow_le_pow_left hn (c + 20)
  have h2_18 : 2 * 131072 = 2 ^ 18 := by norm_num
  have hpow_mul : 2 ^ 18 * 2 ^ (c + 2) = 2 ^ (c + 20) := by
    rw [← pow_add, show 18 + (c + 2) = c + 20 by omega]
  unfold votingNumSamples
  calc 2 * (131072 * (c + 3) * (Nat.log 2 n + 1))
      = (2 * 131072) * (c + 3) * (Nat.log 2 n + 1) := by ring
    _ = 2 ^ 18 * (c + 3) * (Nat.log 2 n + 1) := by rw [h2_18]
    _ ≤ (2 ^ 18 * 2 ^ (c + 2)) * n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 18) hc_pow) hlog_le
    _ = 2 ^ (c + 20) * n := by rw [hpow_mul]
    _ ≤ n ^ (c + 20) * n := Nat.mul_le_mul_right n h2pow
    _ = n ^ (c + 21) := by rw [← pow_succ]

/-- Abstract Hoeffding tail bound for `q` independent random 2-out samples with `q = 512 * r`
and `q = 131072 * (c + 3) * (Nat.log 2 n + 1)` (parameterized over abstract `q, r` so Lean never
unfolds the large constant into `PMF.iid`). -/
private theorem voting_single_cut_fail_le_aux {n q r : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 1 ≤ δ) (hmin : ∀ v : Fin n, δ ≤ G.degree v)
    (c : ℕ) (hr : 0 < r) (hq_mul : q = 512 * r)
    (hq_val : q = 131072 * (c + 3) * (Nat.log 2 n + 1))
    {S : Finset (Fin n)} (hS : IsNonTrivialMinCut (adjWeight G) S) :
    (PMF.pi (fun _ : Fin q => twoOutPMF G hδ hmin)).toOuterMeasure
        {ω | ¬∃ I : Finset (Fin q), r ≤ I.card ∧ ∀ i ∈ I, TwoOutPreservesCut G S (ω i)} ≤
      (1 : ℝ≥0∞) / ((n ^ (c + 3) : ℕ) : ℝ≥0∞) := by
  classical
  have : ∀ s, Nonempty (TwoOutFiber G s) := nonempty_twoOutFiber hδ hmin
  let μ := twoOutPMF G hδ hmin
  let score : Fin q → TwoOutChoice G → ℝ :=
    fun _ ω => if TwoOutPreservesCut G S ω then 1 else 0
  have hscore : ∀ (i : Fin q) (a : TwoOutChoice G), a ∈ μ.support →
      score i a ∈ Set.Icc 0 1 := fun _ _ _ => by
    dsimp only [score]; split_ifs <;> simp
  have hhoeff := PMF.pi_sum_le_mean_sub_card_mul (p := fun _ : Fin q => μ) score hscore
    (γ := (1 : ℝ) / 512) (by norm_num)
  have hmean_one :
      (1 : ℝ) / 256 ≤ ∑ a : TwoOutChoice G, (μ a).toReal * score ⟨0, by omega⟩ a := by
    have hprob := twoOut_preserves_cut_prob_ge hδ hmin hS
    have hsum_eq :
        ∑ a : TwoOutChoice G, (μ a).toReal * (if TwoOutPreservesCut G S a then (1 : ℝ) else 0) =
          (μ.toOuterMeasure {ω | TwoOutPreservesCut G S ω}).toReal := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum (fun a _ => by
          by_cases h : TwoOutPreservesCut G S a <;> simp [h, PMF.apply_ne_top])]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : TwoOutPreservesCut G S a <;> simp [h]
    dsimp only [score]
    rw [hsum_eq]
    have htoReal : ((1 : ℝ≥0∞) / 256).toReal ≤
        (μ.toOuterMeasure {ω | TwoOutPreservesCut G S ω}).toReal :=
      ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hprob
    simpa [ENNReal.toReal_div] using htoReal
  have hmean_sum :
      (q : ℝ) / 256 ≤ ∑ i : Fin q, ∑ a : TwoOutChoice G, (μ a).toReal * score i a := by
    calc (q : ℝ) / 256
        = ∑ _i : Fin q, ((1 : ℝ) / 256) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun _ _ => hmean_one
  have hsub_ev :
      {ω : Fin q → TwoOutChoice G |
        ¬∃ I : Finset (Fin q), r ≤ I.card ∧ ∀ i ∈ I, TwoOutPreservesCut G S (ω i)} ⊆
      {ω : Fin q → TwoOutChoice G |
        ∑ i : Fin q, score i (ω i) ≤
          (∑ i : Fin q, ∑ a : TwoOutChoice G, (μ a).toReal * score i a) -
            (Fintype.card (Fin q) : ℝ) * (1 / 512)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hlt_nat :
        (Finset.univ.filter fun i : Fin q => TwoOutPreservesCut G S (ω i)).card < r := by
      by_contra hge
      push Not at hge
      exact hω ⟨Finset.univ.filter fun i : Fin q => TwoOutPreservesCut G S (ω i),
        hge, fun i hi => (Finset.mem_filter.mp hi).2⟩
    have hsum_card :
        ∑ i : Fin q, score i (ω i) =
          ((Finset.univ.filter fun i : Fin q => TwoOutPreservesCut G S (ω i)).card : ℝ) := by
      dsimp only [score]
      rw [Finset.sum_boole]
    rw [hsum_card, Fintype.card_fin]
    have hq_eq : (q : ℝ) = 512 * (r : ℝ) := by exact_mod_cast hq_mul
    have hlt_r : ((Finset.univ.filter fun i : Fin q => TwoOutPreservesCut G S (ω i)).card : ℝ) ≤
        (r : ℝ) := Nat.cast_le.mpr hlt_nat.le
    linarith
  have htoReal_le :
      ((PMF.pi (fun _ : Fin q => μ)).toOuterMeasure
        {ω | ¬∃ I : Finset (Fin q), r ≤ I.card ∧ ∀ i ∈ I, TwoOutPreservesCut G S (ω i)}).toReal ≤
      Real.exp (-2 * (Fintype.card (Fin q) : ℝ) * (1 / 512 : ℝ) ^ 2) :=
    (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      ((PMF.pi (fun _ : Fin q => μ)).toOuterMeasure.mono hsub_ev)).trans hhoeff
  have hexp_le :
      Real.exp (-2 * (Fintype.card (Fin q) : ℝ) * (1 / 512 : ℝ) ^ 2) ≤
        (1 : ℝ) / ((n ^ (c + 3) : ℕ) : ℝ) := by
    have hlog_le : Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
      have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnr : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt.le
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
          _ = 1 := Real.log_exp 1
      calc Real.log (n : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) := Real.log_le_log hn_pos hnr
        _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
        _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
        _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) := mul_one _
    have hexp_arg :
        -2 * (Fintype.card (Fin q) : ℝ) * (1 / 512 : ℝ) ^ 2 ≤
          -(((c + 3 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      rw [Fintype.card_fin]
      have hq_r : (q : ℝ) = 131072 * ((c + 3 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
        rw [hq_val]; push_cast; ring
      rw [hq_r]
      have hmul : ((c + 3 : ℕ) : ℝ) * Real.log (n : ℝ) ≤
          ((c + 3 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc Real.exp (-2 * (Fintype.card (Fin q) : ℝ) * (1 / 512 : ℝ) ^ 2)
        ≤ Real.exp (-(((c + 3 : ℕ) : ℝ) * Real.log (n : ℝ))) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp (((c + 3 : ℕ) : ℝ) * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
      _ = ((n : ℝ) ^ (c + 3))⁻¹ := by
          rw [Real.exp_nat_mul, Real.exp_log hn_pos]
      _ = (1 : ℝ) / ((n ^ (c + 3) : ℕ) : ℝ) := by rw [Nat.cast_pow, one_div]
  have hreal_final :
      ((PMF.pi (fun _ : Fin q => μ)).toOuterMeasure
        {ω | ¬∃ I : Finset (Fin q), r ≤ I.card ∧ ∀ i ∈ I, TwoOutPreservesCut G S (ω i)}).toReal ≤
      ((1 : ℝ≥0∞) / ((n ^ (c + 3) : ℕ) : ℝ≥0∞)).toReal := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
    exact htoReal_le.trans hexp_le
  have hne_top : (1 : ℝ≥0∞) / ((n ^ (c + 3) : ℕ) : ℝ≥0∞) ≠ ⊤ := by
    refine ENNReal.div_ne_top ENNReal.one_ne_top ?_
    exact Nat.cast_ne_zero.mpr (pow_pos (by omega : 0 < n) _).ne'
  exact (ENNReal.toReal_le_toReal (PMF.toOuterMeasure_ne_top _ _) hne_top).mp hreal_final

/-- Abstract probabilistic bound for `theorem_contractedgraph` (keeps `q` and `r` opaque). -/
private theorem voting_good_prob_aux {n q r : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {δ : ℕ} (hδ : 1 ≤ δ) (hmin : ∀ v : Fin n, δ ≤ G.degree v)
    (c : ℕ) (hr : 0 < r) (hq_mul : q = 512 * r)
    (hq_val : q = 131072 * (c + 3) * (Nat.log 2 n + 1))
    (h2q_pow : 2 * q ≤ n ^ (c + 21)) :
    (PMF.pi (fun _ : Fin q => twoOutPMF G hδ hmin)).toOuterMeasure
        {ω | ¬((∀ i : Fin q, twoOutCompCount G (ω i) ≤ (1045 + 2 * c) * (n / δ)) ∧
          (∀ S : Finset (Fin n), IsNonTrivialMinCut (adjWeight G) S →
            ∃ I : Finset (Fin q), r ≤ I.card ∧ ∀ i ∈ I, TwoOutPreservesCut G S (ω i)))} ≤
      (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) := by
  classical
  let μ := twoOutPMF G hδ hmin
  let πμ := PMF.pi (fun _ : Fin q => μ)
  let E_comp : Set (Fin q → TwoOutChoice G) :=
    {ω | ∃ i : Fin q, (1045 + 2 * c) * (n / δ) < twoOutCompCount G (ω i)}
  let E_cut : Set (Fin q → TwoOutChoice G) :=
    {ω | ∃ S : Finset (Fin n), IsNonTrivialMinCut (adjWeight G) S ∧
      ¬∃ I : Finset (Fin q), r ≤ I.card ∧ ∀ i ∈ I, TwoOutPreservesCut G S (ω i)}
  have hsub_union :
      {ω | ¬((∀ i : Fin q, twoOutCompCount G (ω i) ≤ (1045 + 2 * c) * (n / δ)) ∧
        (∀ S : Finset (Fin n), IsNonTrivialMinCut (adjWeight G) S →
          ∃ I : Finset (Fin q), r ≤ I.card ∧ ∀ i ∈ I, TwoOutPreservesCut G S (ω i)))} ⊆
      E_comp ∪ E_cut := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hω
    rcases hω with ⟨i, hi⟩ | ⟨S, hS, hno⟩
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr ⟨S, hS, hno⟩
  have hcomp_bound :
      πμ.toOuterMeasure E_comp ≤ (1 : ℝ≥0∞) / (2 * ((n ^ c : ℕ) : ℝ≥0∞)) := by
    have hcov : E_comp ⊆ ⋃ i : Fin q,
        {ω : Fin q → TwoOutChoice G | (1045 + 2 * c) * (n / δ) < twoOutCompCount G (ω i)} := by
      intro ω ⟨i, hi⟩; exact Set.mem_iUnion.mpr ⟨i, hi⟩
    have hmarg : ∀ i : Fin q,
        πμ.toOuterMeasure
          {ω : Fin q → TwoOutChoice G | (1045 + 2 * c) * (n / δ) < twoOutCompCount G (ω i)} ≤
        (1 : ℝ≥0∞) / ((n ^ (2 * c + 21) : ℕ) : ℝ≥0∞) := by
      intro i
      have hmap : πμ.map (fun ω : Fin q → TwoOutChoice G => ω i) = μ := by
        dsimp only [πμ]
        rw [← PMF.iid_eq_pi, ← PMF.piFin_const]
        exact PMF.piFin_map_eval (fun _ : Fin q => μ) i
      have hpre :
          πμ.toOuterMeasure
            {ω : Fin q → TwoOutChoice G | (1045 + 2 * c) * (n / δ) < twoOutCompCount G (ω i)} =
          μ.toOuterMeasure {ω₀ | (1045 + 2 * c) * (n / δ) < twoOutCompCount G ω₀} := by
        conv_rhs => rw [← hmap]
        rw [PMF.toOuterMeasure_map_apply]
        rfl
      rw [hpre]
      have h1045 : 1045 + 2 * c = 1024 + (2 * c + 21) := by omega
      rw [h1045]
      exact twoOut_compCount_whp hn hδ hmin (2 * c + 21) (by omega)
    have hsum_le :
        πμ.toOuterMeasure E_comp ≤
          (q : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n ^ (2 * c + 21) : ℕ) : ℝ≥0∞)) := by
      calc πμ.toOuterMeasure E_comp
          ≤ πμ.toOuterMeasure
              (⋃ i : Fin q, {ω | (1045 + 2 * c) * (n / δ) < twoOutCompCount G (ω i)}) :=
            πμ.toOuterMeasure.mono hcov
        _ ≤ ∑' i : Fin q, πμ.toOuterMeasure
              {ω | (1045 + 2 * c) * (n / δ) < twoOutCompCount G (ω i)} :=
            MeasureTheory.measure_iUnion_le _
        _ = ∑ i : Fin q, πμ.toOuterMeasure
              {ω | (1045 + 2 * c) * (n / δ) < twoOutCompCount G (ω i)} := tsum_fintype _
        _ ≤ ∑ _i : Fin q, ((1 : ℝ≥0∞) / ((n ^ (2 * c + 21) : ℕ) : ℝ≥0∞)) :=
            Finset.sum_le_sum fun i _ => hmarg i
        _ = (q : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n ^ (2 * c + 21) : ℕ) : ℝ≥0∞)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine hsum_le.trans ?_
    have h2q : 2 * q * n ^ c ≤ n ^ (2 * c + 21) := by
      calc 2 * q * n ^ c
          ≤ n ^ (c + 21) * n ^ c := Nat.mul_le_mul_right _ h2q_pow
        _ = n ^ (2 * c + 21) := by rw [← pow_add]; congr 1; omega
    have hne1 : ((n ^ (2 * c + 21) : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_pos (by omega : 0 < n) _).ne'
    have hne2 : (2 : ℝ≥0∞) * ((n ^ c : ℕ) : ℝ≥0∞) ≠ 0 :=
      mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (pow_pos (by omega : 0 < n) _).ne')
    have htop2 : (2 : ℝ≥0∞) * ((n ^ c : ℕ) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)
    rw [mul_one_div, ENNReal.div_le_iff hne1 (ENNReal.natCast_ne_top _),
      one_div, mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl hne2) (Or.inl htop2)]
    have hcast : ((q : ℝ≥0∞) * (2 * ((n ^ c : ℕ) : ℝ≥0∞))) = ((2 * q * n ^ c : ℕ) : ℝ≥0∞) := by
      push_cast; ring
    rw [hcast]
    exact_mod_cast h2q
  have hcut_bound :
      πμ.toOuterMeasure E_cut ≤ (1 : ℝ≥0∞) / (2 * ((n ^ c : ℕ) : ℝ≥0∞)) := by
    by_cases hmc0 : minCut (adjWeight G) = 0
    · have hempty : E_cut = ∅ := by
        ext ω
        simp only [E_cut, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro S hS hno
        apply hno Finset.univ (by rw [Finset.card_univ, Fintype.card_fin, hq_mul]; omega)
        intro i _
        rw [twoOutPreservesCut_iff]
        intro s
        have hadj : G.Adj s.1 (ω i s).1 := (ω i s).2
        have h0 : (simpleEdgeCut G S).card = 0 := by
          rw [card_simpleEdgeCut_eq_cutWeight, (isNonTrivialMinCut_iff.mp hS).2, hmc0]
        have hmem_empty : s(s.1, (ω i s).1) ∉ simpleEdgeCut G S := by
          rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty _
        rw [mem_simpleEdgeCut_iff G] at hmem_empty
        tauto
      rw [hempty]
      simp
    · have hmc_pos : 0 < minCut (adjWeight G) := Nat.pos_of_ne_zero hmc0
      let x₀ : Fin n := ⟨0, by omega⟩
      let M : Finset (Finset (Fin n)) :=
        Finset.univ.filter fun S : Finset (Fin n) =>
          x₀ ∉ S ∧ IsNonTrivialMinCut (adjWeight G) S
      have hM_card : M.card ≤ n.choose 2 := by
        have hsub : M ⊆ Finset.univ.filter fun S : Finset (Fin n) =>
            x₀ ∉ S ∧ cutWeight (adjWeight G) S = minCut (adjWeight G) := by
          intro S hS
          obtain ⟨_, hx₀, hnt⟩ := Finset.mem_filter.mp hS
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hx₀, (isNonTrivialMinCut_iff.mp hnt).2⟩
        exact (Finset.card_le_card hsub).trans
          (Cslib.Algorithms.Lean.Karger.card_minCuts_le_choose_two
            (isMultigraph_adjWeight G) hmc_pos x₀)
      have hcov : E_cut ⊆ ⋃ S ∈ (M : Set (Finset (Fin n))),
          {ω : Fin q → TwoOutChoice G |
            ¬∃ I : Finset (Fin q), r ≤ I.card ∧ ∀ i ∈ I, TwoOutPreservesCut G S (ω i)} := by
        intro ω ⟨S, hS, hno⟩
        by_cases hx₀ : x₀ ∈ S
        · let S' := Finset.univ \ S
          have hS' : IsNonTrivialMinCut (adjWeight G) S' := by
            rw [isNonTrivialMinCut_iff] at hS ⊢
            exact ⟨hS.1.compl, by rw [cutWeight_compl (isMultigraph_adjWeight G), hS.2]⟩
          have hpres_iff : ∀ i : Fin q,
              TwoOutPreservesCut G S' (ω i) ↔ TwoOutPreservesCut G S (ω i) := by
            intro i
            simp only [twoOutPreservesCut_iff, S', Finset.mem_sdiff, Finset.mem_univ, true_and]
            constructor <;> intro h s <;> have := h s <;> tauto
          refine Set.mem_biUnion (Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ S', by simp [S', hx₀], hS'⟩)) ?_
          intro ⟨I, hIc, hIp⟩
          exact hno ⟨I, hIc, fun i hi => (hpres_iff i).mp (hIp i hi)⟩
        · exact Set.mem_biUnion (Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hx₀, hS⟩)) hno
      have hsum_le :
          πμ.toOuterMeasure E_cut ≤
            (M.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n ^ (c + 3) : ℕ) : ℝ≥0∞)) := by
        calc πμ.toOuterMeasure E_cut
            ≤ πμ.toOuterMeasure
                (⋃ S ∈ (M : Set (Finset (Fin n))),
                  {ω | ¬∃ I : Finset (Fin q),
                    r ≤ I.card ∧ ∀ i ∈ I, TwoOutPreservesCut G S (ω i)}) :=
              πμ.toOuterMeasure.mono hcov
          _ ≤ ∑ S ∈ M, πμ.toOuterMeasure
                {ω | ¬∃ I : Finset (Fin q),
                  r ≤ I.card ∧ ∀ i ∈ I, TwoOutPreservesCut G S (ω i)} :=
              MeasureTheory.measure_biUnion_finset_le M _
          _ ≤ ∑ _S ∈ M, ((1 : ℝ≥0∞) / ((n ^ (c + 3) : ℕ) : ℝ≥0∞)) :=
              Finset.sum_le_sum fun S hS =>
                voting_single_cut_fail_le_aux hn hδ hmin c hr hq_mul hq_val
                  (Finset.mem_filter.mp hS).2.2
          _ = (M.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n ^ (c + 3) : ℕ) : ℝ≥0∞)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      refine hsum_le.trans ?_
      have h2M : 2 * M.card * n ^ c ≤ n ^ (c + 3) := by
        have hch : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel']
          exact Nat.even_mul_pred_self n |>.two_dvd
        have h1 : 2 * M.card ≤ n ^ 2 := by
          calc 2 * M.card ≤ 2 * n.choose 2 := Nat.mul_le_mul_left 2 hM_card
            _ = n * (n - 1) := hch
            _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
            _ = n ^ 2 := (sq n).symm
        calc 2 * M.card * n ^ c
            ≤ n ^ 2 * n ^ c := Nat.mul_le_mul_right _ h1
          _ = n ^ (c + 2) := by rw [← pow_add, add_comm]
          _ ≤ n ^ (c + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      have hne1 : ((n ^ (c + 3) : ℕ) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_pos (by omega : 0 < n) _).ne'
      have hne2 : (2 : ℝ≥0∞) * ((n ^ c : ℕ) : ℝ≥0∞) ≠ 0 :=
        mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (pow_pos (by omega : 0 < n) _).ne')
      have htop2 : (2 : ℝ≥0∞) * ((n ^ c : ℕ) : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)
      rw [mul_one_div, ENNReal.div_le_iff hne1 (ENNReal.natCast_ne_top _),
        one_div, mul_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (Or.inl hne2) (Or.inl htop2)]
      have hcast : ((M.card : ℝ≥0∞) * (2 * ((n ^ c : ℕ) : ℝ≥0∞))) =
          ((2 * M.card * n ^ c : ℕ) : ℝ≥0∞) := by
        push_cast; ring
      rw [hcast]
      exact_mod_cast h2M
  calc πμ.toOuterMeasure _
      ≤ πμ.toOuterMeasure (E_comp ∪ E_cut) := πμ.toOuterMeasure.mono hsub_union
    _ ≤ πμ.toOuterMeasure E_comp + πμ.toOuterMeasure E_cut :=
        MeasureTheory.measure_union_le E_comp E_cut
    _ ≤ (1 : ℝ≥0∞) / (2 * ((n ^ c : ℕ) : ℝ≥0∞)) + (1 : ℝ≥0∞) / (2 * ((n ^ c : ℕ) : ℝ≥0∞)) :=
        add_le_add hcomp_bound hcut_bound
    _ = (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) := by
        rw [← two_mul, mul_one_div]
        have h2eq : (2 : ℝ≥0∞) / (2 * ((n ^ c : ℕ) : ℝ≥0∞)) =
            (2 * 1) / (2 * ((n ^ c : ℕ) : ℝ≥0∞)) := by rw [mul_one]
        rw [h2eq, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

/-- **Theorem `theorem:contractedgraph` (Algorithm 1, `main.tex`,
lines 322–359; Ghaffari–Nowicki–Thorup SODA 2020 Theorem 2.1)**:
Given a simple graph `G` on `Fin n` (`n ≥ 2`) with minimum degree `δ = G.minDegree ≥ 1` and any
user-chosen reliability exponent `c ≥ 1`, drawing `q = votingNumSamples n c = Θ_c(log n)`
independent random 2-out contractions satisfies `VotingSparsifierGood G δ c` with probability at
least `1 - 1 / n ^ c`. Whenever this event occurs, for **every** choice of `(δ + 1)`-forest
decompositions `F i` of the `q` contractions, Algorithm 1 produces an NMC sparsifier of `G` with
at most `1024 * (1045 + 2 * c) * n` edges and at most `2 * (1 + 2048 * (1045 + 2 * c)) * (n / δ)`
vertices. -/
theorem theorem_contractedgraph {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 1 ≤ δ) (hδ_eq : G.minDegree = δ) (c : ℕ) (hc : 1 ≤ c) :
    let hmin : ∀ v : Fin n, δ ≤ G.degree v := fun v => hδ_eq ▸ G.minDegree_le_degree v
    (PMF.iid (twoOutPMF G hδ hmin) (votingNumSamples n c)).toOuterMeasure
        {ω | ¬VotingSparsifierGood G δ c ω} ≤
      (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) ∧
    (∀ ω : Fin (votingNumSamples n c) → TwoOutChoice G,
      VotingSparsifierGood G δ c ω →
      ∀ F : Fin (votingNumSamples n c) → Fin (δ + 1) → Finset (Sym2 (Fin n)),
        (∀ i, IsKForestDecomposition
          (Sym2.map (contractMap id (twoOutEdges G (ω i) : Set (Sym2 (Fin n)))))
          G.edgeFinset (δ + 1) (F i)) →
        let E_ge := votingPreservedEdges G (votingThreshold n c) F
        let E_lt := votingContractEdges G (votingThreshold n c) F
        E_ge.card ≤ 1024 * (1045 + 2 * c) * n ∧
        (∀ [Fintype (Quotient (joinsSetoid id (E_lt : Set (Sym2 (Fin n)))))],
          Fintype.card (Quotient (joinsSetoid id (E_lt : Set (Sym2 (Fin n))))) ≤
            2 * (1 + 2048 * (1045 + 2 * c)) * (n / δ)) ∧
        (∀ [DecidableEq (Quotient (joinsSetoid id (E_lt : Set (Sym2 (Fin n)))))],
          IsNMCSparsifier (adjWeight G) (contractMap id (E_lt : Set (Sym2 (Fin n))))
            (contractedWeight id G.edgeFinset (E_lt : Set (Sym2 (Fin n)))))) := by
  classical
  intro hmin
  have hδlt : δ < n := by
    have h0 := G.degree_lt_card_verts ⟨0, by omega⟩
    rw [Fintype.card_fin] at h0
    exact lt_of_le_of_lt (hmin ⟨0, by omega⟩) h0
  have hndiv1 : 1 ≤ n / δ := Nat.div_pos hδlt.le (by omega)
  constructor
  · have hpi := PMF.iid_eq_pi (twoOutPMF G hδ hmin) (votingNumSamples n c)
    rw [hpi]
    have haux := voting_good_prob_aux (q := votingNumSamples n c) (r := votingThreshold n c)
      hn hδ hmin c (votingThreshold_pos n c) (votingNumSamples_eq_mul_threshold n c)
      rfl (two_mul_votingNumSamples_le_pow hn hc)
    simpa only [votingSparsifierGood_iff] using haux
  · intro ω hgood F hF
    obtain ⟨hcomp, hcuts⟩ := (votingSparsifierGood_iff G δ c ω).mp hgood
    have hedge : (votingPreservedEdges G (votingThreshold n c) F).card ≤
        1024 * (1045 + 2 * c) * n :=
      voting_edge_bound hδ (votingThreshold_pos n c) (votingNumSamples_eq_mul_threshold n c)
        ω hcomp F hF
    refine ⟨hedge, ?_, ?_⟩
    · intro _
      have hv := voting_vertex_bound (r := votingThreshold n c) hmin F
      have h1 :
          Fintype.card (Quotient (joinsSetoid id
              (votingContractEdges G (votingThreshold n c) F : Set (Sym2 (Fin n))))) * δ ≤
            (1 + 2048 * (1045 + 2 * c)) * n := by
        calc _ ≤ n + 2 * (votingPreservedEdges G (votingThreshold n c) F).card := hv
          _ ≤ n + 2 * (1024 * (1045 + 2 * c) * n) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left 2 hedge) n
          _ = (1 + 2048 * (1045 + 2 * c)) * n := by ring
      have hn_lt : n < 2 * (n / δ) * δ := by
        have := Nat.div_add_mod n δ
        have := Nat.mod_lt n (by omega : 0 < δ)
        nlinarith
      have h2 :
          Fintype.card (Quotient (joinsSetoid id
              (votingContractEdges G (votingThreshold n c) F : Set (Sym2 (Fin n))))) * δ <
            (2 * (1 + 2048 * (1045 + 2 * c)) * (n / δ)) * δ := by
        calc _ ≤ (1 + 2048 * (1045 + 2 * c)) * n := h1
          _ < (1 + 2048 * (1045 + 2 * c)) * (2 * (n / δ) * δ) :=
              Nat.mul_lt_mul_of_pos_left hn_lt (by omega)
          _ = (2 * (1 + 2048 * (1045 + 2 * c)) * (n / δ)) * δ := by ring
      exact le_of_lt (Nat.lt_of_mul_lt_mul_right h2)
    · intro _
      exact voting_isNMCSparsifier hn hδ_eq ω hcuts F hF

end Probabilistic

end Papers.arxiv_2509_05157
