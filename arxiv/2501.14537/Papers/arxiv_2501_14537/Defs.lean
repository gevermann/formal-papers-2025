module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Joachim Böckenhauer, Melvin Jahn,
   Dennis Komm, Moritz Stocker, "Forbidden Subgraph Problems with Predictions",
   arXiv:2501.14537, https://arxiv.org/abs/2501.14537. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Forbidden Subgraph Problems with Predictions

This module formalizes Section 2 of Hans-Joachim Böckenhauer, Melvin
Jahn, Dennis Komm, and Moritz Stocker, *"Forbidden Subgraph Problems with Predictions"*
(`arXiv:2501.14537`).

## Main definitions

* `IsInducedFree H G`: `G` contains no induced subgraph isomorphic to `H` (`IsEmpty (H ↪g G)`).
* `prefixGraph G h`: the online prefix `G_t = G[v_1, ..., v_t]` induced by the first `t` vertices.
* `IsHittingSet H G S`: vertex deletion set `S` such that `G - S` is `H`-free.
* `optCost H G`, `IsOptimalSolution H G S`: offline optimum deletion cost and optimal sets.
* `adviceSet u`, `IsCorrectAdvice H G u`: 1-bit-per-vertex advice encoding an optimal solution.
* `OnlineAlg H`, `OnlinePredictionAlg H`: deterministic online algorithms for the Delayed
  `H`-Node-Deletion Problem without and with untrusted 1-bit predictions.
* `IsCompetitive`, `competitiveRatio`, `IsConsistent`, `IsRobust`, `IsRWCompetitive`,
  `consistency`, `robustness`, `Dominates`, `IsParetoOptimal`.
-/

public section

namespace Papers.arxiv_2501_14537

open SimpleGraph

/-! ### Induced-subgraph freeness -/

section InducedFree

variable {W V V' : Type*}

/-- A simple graph `G` is `H`-free if it contains no induced copy of `H`, i.e., no graph
embedding `H ↪g G`. -/
def IsInducedFree (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  IsEmpty (H ↪g G)

/-- `G` is `H`-free iff no induced subgraph `G.induce S` is isomorphic to `H`. -/
theorem isInducedFree_iff_not_exists_induce_iso (H : SimpleGraph W) (G : SimpleGraph V) :
    IsInducedFree H G ↔ ¬ ∃ S : Set V, Nonempty (G.induce S ≃g H) := by
  constructor
  · rintro hfree ⟨S, ⟨e⟩⟩
    exact hfree.false ((Embedding.induce S).comp e.symm.toEmbedding)
  · intro h
    refine ⟨fun f ↦ h ⟨Set.range f, ⟨f.isoInduceRange.symm⟩⟩⟩

/-- `G` fails to be `H`-free iff there is a graph embedding `H ↪g G`. -/
theorem not_isInducedFree_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    ¬ IsInducedFree H G ↔ Nonempty (H ↪g G) := by
  unfold IsInducedFree
  exact not_isEmpty_iff

/-- Induced-subgraph freeness pulls back along graph embeddings. -/
theorem IsInducedFree.of_embedding {H : SimpleGraph W} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (hG' : IsInducedFree H G') (e : G ↪g G') : IsInducedFree H G :=
  ⟨fun f ↦ hG'.false (e.comp f)⟩

/-- Induced-subgraph freeness is hereditary on induced subgraphs. -/
theorem IsInducedFree.induce {H : SimpleGraph W} {G : SimpleGraph V}
    (hG : IsInducedFree H G) (S : Set V) : IsInducedFree H (G.induce S) :=
  hG.of_embedding (Embedding.induce S)

/-- Induced-subgraph freeness is invariant under graph isomorphism. -/
theorem isInducedFree_congr {H : SimpleGraph W} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : IsInducedFree H G ↔ IsInducedFree H G' :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Induced-subgraph freeness is invariant under isomorphism of the forbidden graph `H`. -/
theorem isInducedFree_congr_left {W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {G : SimpleGraph V} (e : H ≃g H') : IsInducedFree H G ↔ IsInducedFree H' G :=
  ⟨fun h ↦ ⟨fun f ↦ h.false (f.comp e.toEmbedding)⟩,
    fun h ↦ ⟨fun f ↦ h.false (f.comp e.symm.toEmbedding)⟩⟩

/-- Any graph on an empty vertex type is `H`-free whenever `H` has at least one vertex. -/
theorem isInducedFree_of_isEmpty {H : SimpleGraph W} [Nonempty W] {G : SimpleGraph V}
    [IsEmpty V] : IsInducedFree H G :=
  ⟨fun f ↦ IsEmpty.false (f (Classical.arbitrary W))⟩

/-- A finite graph with fewer vertices than `H` is `H`-free. -/
theorem isInducedFree_of_card_lt [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    (hlt : Fintype.card V < Fintype.card W) : IsInducedFree H G :=
  ⟨fun f ↦ hlt.not_ge (Fintype.card_le_of_injective f f.injective)⟩

end InducedFree

/-! ### Online prefixes, hitting sets, optimal solutions, and advice -/

section OnlineGraphs

variable {W : Type*}

/-- The prefix graph `G_t = G[v_1, ..., v_t]` induced by the first `n` vertices of an online
graph `G` on `m` vertices (`n ≤ m`). -/
def prefixGraph {n m : ℕ} (G : SimpleGraph (Fin m)) (h : n ≤ m) : SimpleGraph (Fin n) :=
  G.comap (Fin.castLE h)

/-- Adjacency in a prefix graph agrees with adjacency in the full graph. -/
@[simp]
theorem prefixGraph_adj {n m : ℕ} (G : SimpleGraph (Fin m)) (h : n ≤ m) (u v : Fin n) :
    (prefixGraph G h).Adj u v ↔ G.Adj (Fin.castLE h u) (Fin.castLE h v) :=
  Iff.rfl

/-- Taking the full prefix `n ≤ n` returns `G` unchanged. -/
@[simp]
theorem prefixGraph_refl {n : ℕ} (G : SimpleGraph (Fin n)) :
    prefixGraph G (le_refl n) = G := by
  ext u v
  simp

/-- Prefixes compose transitively. -/
theorem prefixGraph_trans {n₁ n₂ n₃ : ℕ} (G : SimpleGraph (Fin n₃))
    (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃) :
    prefixGraph (prefixGraph G h₂₃) h₁₂ = prefixGraph G (h₁₂.trans h₂₃) := by
  ext u v
  simp

/-- The canonical graph embedding of a prefix `G_n` into `G_m`. -/
def prefixGraphEmbedding {n m : ℕ} (G : SimpleGraph (Fin m)) (h : n ≤ m) :
    prefixGraph G h ↪g G where
  toEmbedding := Fin.castLEEmb h
  map_rel_iff' := Iff.rfl

@[simp]
theorem prefixGraphEmbedding_apply {n m : ℕ} (G : SimpleGraph (Fin m)) (h : n ≤ m) (v : Fin n) :
    prefixGraphEmbedding G h v = Fin.castLE h v := by
  rfl

/-- Restricting a deletion set `S` to a prefix `Fin n` (`n ≤ m`). -/
def restrictFinset {n m : ℕ} (h : n ≤ m) (S : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ Fin.castLE h v ∈ S

@[simp]
theorem mem_restrictFinset {n m : ℕ} (h : n ≤ m) (S : Finset (Fin m)) (v : Fin n) :
    v ∈ restrictFinset h S ↔ Fin.castLE h v ∈ S := by
  simp [restrictFinset]

/-- A set `S` of vertices of `G` is an `H`-hitting set (valid deletion set) if `G - S` is
`H`-free. -/
def IsHittingSet (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : Prop :=
  IsInducedFree H (G.induce ((S : Set (Fin n))ᶜ))

/-- `S` is an `H`-hitting set iff every induced copy `f : H ↪g G` contains a vertex in `S`. -/
theorem isHittingSet_iff_forall_embedding (H : SimpleGraph W) {n : ℕ}
    (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    IsHittingSet H G S ↔ ∀ f : H ↪g G, ∃ w : W, f w ∈ S := by
  constructor
  · intro hS f
    by_contra h
    push Not at h
    let f' : H ↪g G.induce ((S : Set (Fin n))ᶜ) :=
      { toFun := fun w ↦ ⟨f w, h w⟩
        inj' := fun w₁ w₂ heq ↦ f.injective (congrArg Subtype.val heq)
        map_rel_iff' := by
          intro a b
          exact f.map_adj_iff }
    exact hS.false f'
  · intro hall
    refine ⟨fun f ↦ ?_⟩
    obtain ⟨w, hw⟩ := hall ((Embedding.induce ((S : Set (Fin n))ᶜ)).comp f)
    exact (f w).2 hw

/-- The restriction of an `H`-hitting set of `G` to any prefix `prefixGraph G h` is an
`H`-hitting set of the prefix. -/
theorem IsHittingSet.restrict {H : SimpleGraph W} {n m : ℕ} {G : SimpleGraph (Fin m)}
    {S : Finset (Fin m)} (hS : IsHittingSet H G S) (h : n ≤ m) :
    IsHittingSet H (prefixGraph G h) (restrictFinset h S) := by
  rw [isHittingSet_iff_forall_embedding] at hS ⊢
  intro f
  obtain ⟨w, hw⟩ := hS ((prefixGraphEmbedding G h).comp f)
  exact ⟨w, (mem_restrictFinset h S (f w)).mpr hw⟩

/-- Hitting sets are upward-closed under inclusion. -/
theorem IsHittingSet.mono {H : SimpleGraph W} {n : ℕ} {G : SimpleGraph (Fin n)}
    {S T : Finset (Fin n)} (hST : S ⊆ T) (hS : IsHittingSet H G S) : IsHittingSet H G T := by
  rw [isHittingSet_iff_forall_embedding] at hS ⊢
  intro f
  obtain ⟨w, hw⟩ := hS f
  exact ⟨w, hST hw⟩

/-- Deleting all vertices makes `G` `H`-free whenever `H` has at least one vertex. -/
theorem isHittingSet_univ (H : SimpleGraph W) [Nonempty W] {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsHittingSet H G Finset.univ := by
  rw [isHittingSet_iff_forall_embedding]
  intro f
  exact ⟨Classical.arbitrary W, Finset.mem_univ _⟩

/-- The empty set is a hitting set iff `G` is already `H`-free. -/
theorem isHittingSet_empty_iff (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsHittingSet H G ∅ ↔ IsInducedFree H G := by
  rw [isHittingSet_iff_forall_embedding]
  constructor
  · intro h
    refine ⟨fun f ↦ ?_⟩
    obtain ⟨w, hw⟩ := h f
    exact (Finset.notMem_empty _ hw).elim
  · intro h f
    exact (h.false f).elim

/-- The offline optimal deletion cost `cost(Opt(G))`: the minimum number of vertices whose
deletion makes `G` `H`-free. -/
noncomputable def optCost (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {c : ℕ | ∃ S : Finset (Fin n), S.card = c ∧ IsHittingSet H G S}

/-- A deletion set `S` is an optimal offline solution for `G` if `G - S` is `H`-free and
`|S| = cost(Opt(G))`. -/
def IsOptimalSolution (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : Prop :=
  IsHittingSet H G S ∧ S.card = optCost H G

/-- Characterization of `IsOptimalSolution`. -/
theorem isOptimalSolution_iff (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    IsOptimalSolution H G S ↔ IsHittingSet H G S ∧ S.card = optCost H G :=
  Iff.rfl

/-- Every finite graph admits an optimal `H`-hitting set when `H` is nonempty. -/
theorem exists_isOptimalSolution (H : SimpleGraph W) [Nonempty W] {n : ℕ}
    (G : SimpleGraph (Fin n)) : ∃ S : Finset (Fin n), IsOptimalSolution H G S := by
  have hne : {c : ℕ | ∃ S : Finset (Fin n), S.card = c ∧ IsHittingSet H G S}.Nonempty :=
    ⟨n, Finset.univ, Finset.card_fin n, isHittingSet_univ H G⟩
  obtain ⟨S, hcard, hhit⟩ := Nat.sInf_mem hne
  exact ⟨S, hhit, hcard⟩

/-- Any hitting set gives an upper bound on `optCost`. -/
theorem optCost_le_of_isHittingSet {H : SimpleGraph W} {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} (hS : IsHittingSet H G S) : optCost H G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- `optCost H G = 0` iff `G` is already `H`-free (for nonempty `H`). -/
theorem optCost_eq_zero_iff (H : SimpleGraph W) [Nonempty W] {n : ℕ} (G : SimpleGraph (Fin n)) :
    optCost H G = 0 ↔ IsInducedFree H G := by
  constructor
  · intro h0
    obtain ⟨S, hhit, hcard⟩ := exists_isOptimalSolution H G
    rw [h0, Finset.card_eq_zero] at hcard
    subst hcard
    exact (isHittingSet_empty_iff H G).mp hhit
  · intro hfree
    exact Nat.eq_zero_of_le_zero (optCost_le_of_isHittingSet
      ((isHittingSet_empty_iff H G).mpr hfree))

/-- `optCost H G > 0` iff `G` contains an induced copy of `H` (for nonempty `H`). -/
theorem optCost_pos_iff (H : SimpleGraph W) [Nonempty W] {n : ℕ} (G : SimpleGraph (Fin n)) :
    0 < optCost H G ↔ ¬ IsInducedFree H G := by
  rw [Nat.pos_iff_ne_zero, ne_eq, optCost_eq_zero_iff]

/-- If `G` contains `m` pairwise vertex-disjoint induced copies of `H`, then `optCost H G ≥ m`. -/
theorem card_le_optCost_of_disjoint_copies {H : SimpleGraph W} [Nonempty W] {n m : ℕ}
    {G : SimpleGraph (Fin n)} (copies : Fin m → H ↪g G)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.range (copies i)) (Set.range (copies j))) :
    m ≤ optCost H G := by
  classical
  obtain ⟨S, hhit, hcard⟩ := exists_isOptimalSolution H G
  rw [← hcard]
  have hpick : ∀ i : Fin m, ∃ v : Fin n, v ∈ S ∧ v ∈ Set.range (copies i) := by
    intro i
    obtain ⟨w, hw⟩ := (isHittingSet_iff_forall_embedding H G S).mp hhit (copies i)
    exact ⟨copies i w, hw, ⟨w, rfl⟩⟩
  choose f hfS hfrange using hpick
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hfrange i) (hij ▸ hfrange j)
  have hsub : Finset.univ.image f ⊆ S := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hfS i
  calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- The set of vertices given advice bit `1` (`true`) by `u : Fin n → Bool`. -/
def adviceSet {n : ℕ} (u : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ u v = true

@[simp]
theorem mem_adviceSet {n : ℕ} (u : Fin n → Bool) (v : Fin n) :
    v ∈ adviceSet u ↔ u v = true := by
  simp [adviceSet]

/-- Advice `u : Fin n → Bool` is correct for `G` if the vertices with advice `1` form an optimal
offline `H`-node-deletion solution for `G`. -/
def IsCorrectAdvice (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n))
    (u : Fin n → Bool) : Prop :=
  IsOptimalSolution H G (adviceSet u)

/-- Characterization of `IsCorrectAdvice`. -/
theorem isCorrectAdvice_iff (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n))
    (u : Fin n → Bool) :
    IsCorrectAdvice H G u ↔ IsOptimalSolution H G (adviceSet u) :=
  Iff.rfl

/-- Every finite graph admits at least one correct advice string when `H` is nonempty. -/
theorem exists_isCorrectAdvice (H : SimpleGraph W) [Nonempty W] {n : ℕ}
    (G : SimpleGraph (Fin n)) : ∃ u : Fin n → Bool, IsCorrectAdvice H G u := by
  classical
  obtain ⟨S, hopt⟩ := exists_isOptimalSolution H G
  refine ⟨fun v ↦ decide (v ∈ S), ?_⟩
  have hset : adviceSet (fun v ↦ decide (v ∈ S)) = S := by
    ext v
    simp
  simpa only [IsCorrectAdvice, hset] using hopt

end OnlineGraphs

/-! ### Online algorithms, competitive ratios, consistency, robustness, and Pareto optimality -/

section AlgorithmsAndRatios

variable {W : Type*}

/-- A deterministic online algorithm solving the Delayed `H`-Node-Deletion Problem without
advice: at each prefix `G_t`, it outputs a deletion set `S_t ⊆ V(G_t)` keeping `G_t - S_t`
`H`-free, with irrevocable decisions `S_{t₁} ⊆ S_{t₂}` for `t₁ ≤ t₂`. -/
@[ext]
structure OnlineAlg (H : SimpleGraph W) where
  /-- Deletion set output on the online prefix graph `G`. -/
  run : ∀ {n : ℕ}, SimpleGraph (Fin n) → Finset (Fin n)
  /-- At every step, removing `run G` leaves `G` `H`-free. -/
  isHittingSet : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsHittingSet H G (run G)
  /-- Decisions are irrevocable across prefixes. -/
  mono : ∀ {n m : ℕ} (h : n ≤ m) (G : SimpleGraph (Fin m)) (v : Fin n),
    v ∈ run (prefixGraph G h) → Fin.castLE h v ∈ run G

/-- The cost (number of deleted vertices) of `alg` on online graph `G`. -/
def OnlineAlg.cost {H : SimpleGraph W} (alg : OnlineAlg H) {n : ℕ}
    (G : SimpleGraph (Fin n)) : ℕ :=
  (alg.run G).card

theorem OnlineAlg.cost_eq {H : SimpleGraph W} (alg : OnlineAlg H) {n : ℕ}
    (G : SimpleGraph (Fin n)) : alg.cost G = (alg.run G).card := by
  rfl

/-- Any online algorithm deletes at least `optCost H G` vertices. -/
theorem optCost_le_onlineAlg_cost {H : SimpleGraph W} (alg : OnlineAlg H) {n : ℕ}
    (G : SimpleGraph (Fin n)) : optCost H G ≤ alg.cost G :=
  optCost_le_of_isHittingSet (alg.isHittingSet G)

/-- A deterministic online algorithm solving the Delayed `H`-Node-Deletion Problem with
1-bit-per-vertex predictions (untrusted advice). -/
@[ext]
structure OnlinePredictionAlg (H : SimpleGraph W) where
  /-- Deletion set output on prefix graph `G` with prefix advice `u`. -/
  run : ∀ {n : ℕ}, SimpleGraph (Fin n) → (Fin n → Bool) → Finset (Fin n)
  /-- At every step, removing `run G u` leaves `G` `H`-free. -/
  isHittingSet : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool),
    IsHittingSet H G (run G u)
  /-- Decisions are irrevocable across prefixes. -/
  mono : ∀ {n m : ℕ} (h : n ≤ m) (G : SimpleGraph (Fin m)) (u : Fin m → Bool) (v : Fin n),
    v ∈ run (prefixGraph G h) (u ∘ Fin.castLE h) → Fin.castLE h v ∈ run G u

/-- The cost (number of deleted vertices) of `alg` on online graph `G` with predictions `u`. -/
def OnlinePredictionAlg.cost {H : SimpleGraph W} (alg : OnlinePredictionAlg H) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) : ℕ :=
  (alg.run G u).card

theorem OnlinePredictionAlg.cost_eq {H : SimpleGraph W} (alg : OnlinePredictionAlg H) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) : alg.cost G u = (alg.run G u).card := by
  rfl

/-- Any online prediction algorithm deletes at least `optCost H G` vertices. -/
theorem optCost_le_onlinePredictionAlg_cost {H : SimpleGraph W} (alg : OnlinePredictionAlg H)
    {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool) : optCost H G ≤ alg.cost G u :=
  optCost_le_of_isHittingSet (alg.isHittingSet G u)

/-- Every advice-free online algorithm embeds as a prediction algorithm that ignores advice. -/
def OnlineAlg.toPredictionAlg {H : SimpleGraph W} (alg : OnlineAlg H) :
    OnlinePredictionAlg H where
  run G _ := alg.run G
  isHittingSet G _ := alg.isHittingSet G
  mono h G _ v hv := alg.mono h G v hv

@[simp]
theorem OnlineAlg.toPredictionAlg_run {H : SimpleGraph W} (alg : OnlineAlg H) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) :
    alg.toPredictionAlg.run G u = alg.run G := by
  rfl

@[simp]
theorem OnlineAlg.toPredictionAlg_cost {H : SimpleGraph W} (alg : OnlineAlg H) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) :
    alg.toPredictionAlg.cost G u = alg.cost G := by
  rfl

/-- An advice-free algorithm `alg` is `c`-competitive if there is `α ≥ 0` such that
`cost(alg(G)) ≤ c * cost(Opt(G)) + α` for every online graph `G`. -/
def IsCompetitive (H : SimpleGraph W) (alg : OnlineAlg H) (c : ℝ) : Prop :=
  ∃ α : ℝ, 0 ≤ α ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    (alg.cost G : ℝ) ≤ c * (optCost H G : ℝ) + α

/-- Characterization of `IsCompetitive`. -/
theorem isCompetitive_iff (H : SimpleGraph W) (alg : OnlineAlg H) (c : ℝ) :
    IsCompetitive H alg c ↔
      ∃ α : ℝ, 0 ≤ α ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
        (alg.cost G : ℝ) ≤ c * (optCost H G : ℝ) + α :=
  Iff.rfl

/-- Competitive ratio `c_Alg = inf { c ≥ 1 | Alg is c-competitive }` in `ℝ≥0∞` (so non-competitive
algorithms have ratio `⊤`). -/
noncomputable def competitiveRatio (H : SimpleGraph W) (alg : OnlineAlg H) : ENNReal :=
  ⨅ (c : ℝ) (_ : 1 ≤ c) (_ : IsCompetitive H alg c), ENNReal.ofReal c

/-- A prediction algorithm `alg` is `r`-consistent if there is `α ≥ 0` such that for every online
graph `G`, some correct advice `u` achieves `cost(alg^u(G)) ≤ r * cost(Opt(G)) + α`. -/
def IsConsistent (H : SimpleGraph W) (alg : OnlinePredictionAlg H) (r : ℝ) : Prop :=
  ∃ α : ℝ, 0 ≤ α ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    ∃ u : Fin n → Bool, IsCorrectAdvice H G u ∧
      (alg.cost G u : ℝ) ≤ r * (optCost H G : ℝ) + α

/-- Characterization of `IsConsistent`. -/
theorem isConsistent_iff (H : SimpleGraph W) (alg : OnlinePredictionAlg H) (r : ℝ) :
    IsConsistent H alg r ↔
      ∃ α : ℝ, 0 ≤ α ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
        ∃ u : Fin n → Bool, IsCorrectAdvice H G u ∧
          (alg.cost G u : ℝ) ≤ r * (optCost H G : ℝ) + α :=
  Iff.rfl

/-- A prediction algorithm `alg` is `w`-robust if there is `α ≥ 0` such that for every online
graph `G` and every advice `u`, `cost(alg^u(G)) ≤ w * cost(Opt(G)) + α`. -/
def IsRobust (H : SimpleGraph W) (alg : OnlinePredictionAlg H) (w : ℝ) : Prop :=
  ∃ α : ℝ, 0 ≤ α ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool),
    (alg.cost G u : ℝ) ≤ w * (optCost H G : ℝ) + α

/-- Characterization of `IsRobust`. -/
theorem isRobust_iff (H : SimpleGraph W) (alg : OnlinePredictionAlg H) (w : ℝ) :
    IsRobust H alg w ↔
      ∃ α : ℝ, 0 ≤ α ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool),
        (alg.cost G u : ℝ) ≤ w * (optCost H G : ℝ) + α :=
  Iff.rfl

/-- A prediction algorithm `alg` is `(r, w)`-competitive if it is `r`-consistent and `w`-robust
(equivalently, with a single shared additive constant `α ≥ 0`). -/
def IsRWCompetitive (H : SimpleGraph W) (alg : OnlinePredictionAlg H) (r w : ℝ) : Prop :=
  IsConsistent H alg r ∧ IsRobust H alg w

/-- Characterization of `IsRWCompetitive`. -/
theorem isRWCompetitive_iff (H : SimpleGraph W) (alg : OnlinePredictionAlg H) (r w : ℝ) :
    IsRWCompetitive H alg r w ↔ IsConsistent H alg r ∧ IsRobust H alg w :=
  Iff.rfl

/-- `(r, w)`-competitiveness is equivalent to having a single shared additive constant `α ≥ 0`. -/
theorem isRWCompetitive_iff_exists_const (H : SimpleGraph W) (alg : OnlinePredictionAlg H)
    (r w : ℝ) :
    IsRWCompetitive H alg r w ↔
      ∃ α : ℝ, 0 ≤ α ∧
        (∀ {n : ℕ} (G : SimpleGraph (Fin n)),
          ∃ u : Fin n → Bool, IsCorrectAdvice H G u ∧
            (alg.cost G u : ℝ) ≤ r * (optCost H G : ℝ) + α) ∧
        (∀ {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool),
          (alg.cost G u : ℝ) ≤ w * (optCost H G : ℝ) + α) := by
  constructor
  · rintro ⟨⟨α₁, hα₁, hcon⟩, ⟨α₂, hα₂, hrob⟩⟩
    refine ⟨max α₁ α₂, le_trans hα₁ (le_max_left _ _), ?_, ?_⟩
    · intro n G
      obtain ⟨u, hu, hle⟩ := hcon G
      exact ⟨u, hu, hle.trans (by linarith [le_max_left α₁ α₂])⟩
    · intro n G u
      exact (hrob G u).trans (by linarith [le_max_right α₁ α₂])
  · rintro ⟨α, hα, hcon, hrob⟩
    exact ⟨⟨α, hα, hcon⟩, ⟨α, hα, hrob⟩⟩

/-- Consistency `r_Alg = inf { r ≥ 1 | Alg is r-consistent }` in `ℝ≥0∞`. -/
noncomputable def consistency (H : SimpleGraph W) (alg : OnlinePredictionAlg H) : ENNReal :=
  ⨅ (r : ℝ) (_ : 1 ≤ r) (_ : IsConsistent H alg r), ENNReal.ofReal r

/-- Robustness `w_Alg = inf { w ≥ 1 | Alg is w-robust }` in `ℝ≥0∞`. -/
noncomputable def robustness (H : SimpleGraph W) (alg : OnlinePredictionAlg H) : ENNReal :=
  ⨅ (w : ℝ) (_ : 1 ≤ w) (_ : IsRobust H alg w), ENNReal.ofReal w

/-- Algorithm `alg₁` dominates `alg₂` if its consistency and robustness are both at most those of
`alg₂`. -/
def Dominates (H : SimpleGraph W) (alg₁ alg₂ : OnlinePredictionAlg H) : Prop :=
  consistency H alg₁ ≤ consistency H alg₂ ∧ robustness H alg₁ ≤ robustness H alg₂

/-- Characterization of `Dominates`. -/
theorem dominates_iff (H : SimpleGraph W) (alg₁ alg₂ : OnlinePredictionAlg H) :
    Dominates H alg₁ alg₂ ↔
      consistency H alg₁ ≤ consistency H alg₂ ∧ robustness H alg₁ ≤ robustness H alg₂ :=
  Iff.rfl

/-- A family `ℱ` of prediction algorithms is Pareto-optimal if its elements are pairwise
incomparable (no distinct member dominates another, or strictly dominates another — here matching
Section 1: pairwise incomparable in `(consistency, robustness)` and dominating every algorithm). -/
def IsParetoOptimal (H : SimpleGraph W) (ℱ : Set (OnlinePredictionAlg H)) : Prop :=
  (∀ alg₁ ∈ ℱ, ∀ alg₂ ∈ ℱ, alg₁ ≠ alg₂ → ¬ Dominates H alg₁ alg₂) ∧
    ∀ alg' : OnlinePredictionAlg H, ∃ alg ∈ ℱ, Dominates H alg alg'

/-- Characterization of `IsParetoOptimal`. -/
theorem isParetoOptimal_iff (H : SimpleGraph W) (ℱ : Set (OnlinePredictionAlg H)) :
    IsParetoOptimal H ℱ ↔
      (∀ alg₁ ∈ ℱ, ∀ alg₂ ∈ ℱ, alg₁ ≠ alg₂ → ¬ Dominates H alg₁ alg₂) ∧
        ∀ alg' : OnlinePredictionAlg H, ∃ alg ∈ ℱ, Dominates H alg alg' :=
  Iff.rfl

/-- If `alg` is `c`-competitive with `1 ≤ c`, then `competitiveRatio H alg ≤ ENNReal.ofReal c`. -/
theorem competitiveRatio_le {H : SimpleGraph W} {alg : OnlineAlg H} {c : ℝ}
    (hc1 : 1 ≤ c) (hc : IsCompetitive H alg c) :
    competitiveRatio H alg ≤ ENNReal.ofReal c :=
  iInf_le_of_le c (iInf_le_of_le hc1 (iInf_le_of_le hc le_rfl))

/-- `competitiveRatio H alg < ENNReal.ofReal c₀` iff `alg` is `c`-competitive for some
`1 ≤ c < c₀`. -/
theorem competitiveRatio_lt_iff {H : SimpleGraph W} {alg : OnlineAlg H} {c₀ : ℝ} :
    competitiveRatio H alg < ENNReal.ofReal c₀ ↔
      ∃ c : ℝ, 1 ≤ c ∧ c < c₀ ∧ IsCompetitive H alg c := by
  simp only [competitiveRatio, iInf_lt_iff]
  constructor
  · rintro ⟨c, hc1, hcomp, hlt⟩
    have hc0_pos : 0 < c₀ := by
      by_contra hle
      push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at hlt
      exact not_lt_zero hlt
    exact ⟨c, hc1, (ENNReal.ofReal_lt_ofReal_iff hc0_pos).mp hlt, hcomp⟩
  · rintro ⟨c, hc1, hlt, hcomp⟩
    exact ⟨c, hc1, hcomp, (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt⟩

/-- If `alg` is `r`-consistent with `1 ≤ r`, then `consistency H alg ≤ ENNReal.ofReal r`. -/
theorem consistency_le {H : SimpleGraph W} {alg : OnlinePredictionAlg H} {r : ℝ}
    (hr1 : 1 ≤ r) (hr : IsConsistent H alg r) :
    consistency H alg ≤ ENNReal.ofReal r :=
  iInf_le_of_le r (iInf_le_of_le hr1 (iInf_le_of_le hr le_rfl))

/-- `consistency H alg < ENNReal.ofReal r₀` iff `alg` is `r`-consistent for some
`1 ≤ r < r₀`. -/
theorem consistency_lt_iff {H : SimpleGraph W} {alg : OnlinePredictionAlg H} {r₀ : ℝ} :
    consistency H alg < ENNReal.ofReal r₀ ↔
      ∃ r : ℝ, 1 ≤ r ∧ r < r₀ ∧ IsConsistent H alg r := by
  simp only [consistency, iInf_lt_iff]
  constructor
  · rintro ⟨r, hr1, hcon, hlt⟩
    have hr0_pos : 0 < r₀ := by
      by_contra hle
      push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at hlt
      exact not_lt_zero hlt
    exact ⟨r, hr1, (ENNReal.ofReal_lt_ofReal_iff hr0_pos).mp hlt, hcon⟩
  · rintro ⟨r, hr1, hlt, hcon⟩
    exact ⟨r, hr1, hcon, (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt⟩

/-- If `alg` is `w`-robust with `1 ≤ w`, then `robustness H alg ≤ ENNReal.ofReal w`. -/
theorem robustness_le {H : SimpleGraph W} {alg : OnlinePredictionAlg H} {w : ℝ}
    (hw1 : 1 ≤ w) (hw : IsRobust H alg w) :
    robustness H alg ≤ ENNReal.ofReal w :=
  iInf_le_of_le w (iInf_le_of_le hw1 (iInf_le_of_le hw le_rfl))

/-- `robustness H alg < ENNReal.ofReal w₀` iff `alg` is `w`-robust for some `1 ≤ w < w₀`. -/
theorem robustness_lt_iff {H : SimpleGraph W} {alg : OnlinePredictionAlg H} {w₀ : ℝ} :
    robustness H alg < ENNReal.ofReal w₀ ↔
      ∃ w : ℝ, 1 ≤ w ∧ w < w₀ ∧ IsRobust H alg w := by
  simp only [robustness, iInf_lt_iff]
  constructor
  · rintro ⟨w, hw1, hrob, hlt⟩
    have hw0_pos : 0 < w₀ := by
      by_contra hle
      push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at hlt
      exact not_lt_zero hlt
    exact ⟨w, hw1, (ENNReal.ofReal_lt_ofReal_iff hw0_pos).mp hlt, hrob⟩
  · rintro ⟨w, hw1, hlt, hrob⟩
    exact ⟨w, hw1, hrob, (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt⟩

/-- Every valid prediction algorithm has consistency at least `1`. -/
theorem one_le_consistency {H : SimpleGraph W} (alg : OnlinePredictionAlg H) :
    1 ≤ consistency H alg := by
  refine le_iInf fun r ↦ le_iInf fun hr1 ↦ le_iInf fun _ ↦ ?_
  simpa using ENNReal.ofReal_le_ofReal hr1

/-- Every valid prediction algorithm has robustness at least `1`. -/
theorem one_le_robustness {H : SimpleGraph W} (alg : OnlinePredictionAlg H) :
    1 ≤ robustness H alg := by
  refine le_iInf fun w ↦ le_iInf fun hw1 ↦ le_iInf fun _ ↦ ?_
  simpa using ENNReal.ofReal_le_ofReal hw1

/-- Consistency is monotone in the ratio parameter. -/
theorem IsConsistent.mono {H : SimpleGraph W} {alg : OnlinePredictionAlg H} {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (h : IsConsistent H alg r₁) : IsConsistent H alg r₂ := by
  obtain ⟨α, hα, hbound⟩ := h
  refine ⟨α, hα, fun G ↦ ?_⟩
  obtain ⟨u, hu, hle⟩ := hbound G
  refine ⟨u, hu, hle.trans ?_⟩
  have hnn : (0 : ℝ) ≤ (optCost H G : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Robustness is monotone in the ratio parameter. -/
theorem IsRobust.mono {H : SimpleGraph W} {alg : OnlinePredictionAlg H} {w₁ w₂ : ℝ}
    (hw : w₁ ≤ w₂) (h : IsRobust H alg w₁) : IsRobust H alg w₂ := by
  obtain ⟨α, hα, hbound⟩ := h
  refine ⟨α, hα, fun G u ↦ (hbound G u).trans ?_⟩
  have hnn : (0 : ℝ) ≤ (optCost H G : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Competitive ratio predicate is monotone in the ratio parameter. -/
theorem IsCompetitive.mono {H : SimpleGraph W} {alg : OnlineAlg H} {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) (h : IsCompetitive H alg c₁) : IsCompetitive H alg c₂ := by
  obtain ⟨α, hα, hbound⟩ := h
  refine ⟨α, hα, fun G ↦ (hbound G).trans ?_⟩
  have hnn : (0 : ℝ) ≤ (optCost H G : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- If an advice-free algorithm is `c`-competitive, then its advice-ignoring lift is `c`-robust. -/
theorem IsCompetitive.toPredictionAlg_isRobust {H : SimpleGraph W} {alg : OnlineAlg H} {c : ℝ}
    (h : IsCompetitive H alg c) : IsRobust H alg.toPredictionAlg c := by
  obtain ⟨α, hα, hbound⟩ := h
  exact ⟨α, hα, fun G _ ↦ hbound G⟩

end AlgorithmsAndRatios

end Papers.arxiv_2501_14537
