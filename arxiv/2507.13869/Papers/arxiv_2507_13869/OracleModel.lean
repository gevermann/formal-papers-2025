module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avi Kadria, Liam Roditty, Aaron Sidford,
   Virginia Vassilevska Williams, Uri Zwick, "Improved girth approximation in weighted
   undirected graphs", arXiv:2507.13869, https://arxiv.org/abs/2507.13869. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Control.Monad.Free
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2507_13869.Initialize

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Sorted-Adjacency Oracle Model & Erdős Girth Conjecture (`arXiv:2507.13869`, §5)

Formalizes the Erdős Girth Conjecture hypothesis `ErdosGirthConjectureFor k` (together with an
unconditional proof for `k = 1` via balanced complete bipartite graphs) and the sequential
sorted-adjacency edge oracle model of Section 5 (`main.tex:738-746`) built on `Cslib.FreeM`.

## Main definitions

- `ErdosGirthConjectureFor`: explicit `Prop` hypothesis for the Erdős Girth Conjecture at
  integer parameter `k ≥ 1`.
- `SeqEdgeQuery`, `SeqEdgeAlg`: adaptive deterministic algorithms in the sequential
  sorted-adjacency oracle model built on `Cslib.FreeM`.
- `SortedAdjOracle`: valid sorted adjacency-list oracle representation for a
  `WeightedGraph (Fin n)`.
- `runSeqAlg`: stateful interpreter tracking per-vertex query counters `c(v)` and total query
  count.
- `cycleListEdges`, `IsValidCycle`, `cycleListWeight`, `ComputesApproxGirthCycle`: valid simple
  cycle outputs and `α`-approximation correctness in the sequential oracle model.

## Main results

- `erdosGirthConjectureFor_one`: unconditional proof of `ErdosGirthConjectureFor 1` via balanced
  complete bipartite graphs `K_{⌊n₀/2⌋, ⌈n₀/2⌉}`.
- `runSeqAlg_counters_le_queries`: counter monotonicity and query-count accounting.
- `runSeqAlg_eq_of_prefix_agree`: adversary fooling lemma for agreeing oracle prefixes.
- `exists_walk_isCycle_of_isValidCycle`: soundness of `IsValidCycle` with respect to
  `SimpleGraph.Walk.IsCycle` and `walkLength`.
-/

public section

namespace Papers.arxiv_2507_13869

open SimpleGraph Cslib

section ErdosGirthConjecture

/-- **Erdős Girth Conjecture** at integer parameter `k ≥ 1` (`main.tex:236`, footnote 4):
there exist constants `c > 0` and `N₀` such that for all `n₀ ≥ N₀`, there is an `n₀`-vertex
unweighted simple graph with girth at least `2k + 2` and at least `c * n₀^{1 + 1/k}` edges. -/
@[expose] def ErdosGirthConjectureFor (k : ℕ) : Prop :=
  ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
    ∀ n₀ : ℕ, N₀ ≤ n₀ →
      ∃ G₀ : SimpleGraph (Fin n₀),
        ((2 * k + 2 : ℕ) : ℕ∞) ≤ G₀.egirth ∧
        c * (n₀ : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) ≤ (edgeCount G₀ : ℝ)

/-- Unconditional proof of `ErdosGirthConjectureFor 1` via balanced complete bipartite graphs
`K_{⌊n₀/2⌋, ⌈n₀/2⌉}` (triangle-free, hence girth `≥ 4`, with `⌊n₀/2⌋ * ⌈n₀/2⌉ ≥ n₀² / 5` edges
for all `n₀ ≥ 4`). -/
theorem erdosGirthConjectureFor_one : ErdosGirthConjectureFor 1 := by
  refine ⟨1 / 5, 4, by positivity, fun n₀ hn₀ ↦ ?_⟩
  let h := n₀ / 2
  let G₀ : SimpleGraph (Fin n₀) :=
    { Adj := fun i j ↦ (i.val < h ∧ h ≤ j.val) ∨ (j.val < h ∧ h ≤ i.val)
      symm := ⟨fun _ _ hab ↦ hab.symm⟩
      loopless := ⟨fun i hii ↦ by rcases hii with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
  refine ⟨G₀, ?_, ?_⟩
  · -- `G₀` is bipartite, hence triangle-free, so `4 ≤ G₀.egirth`.
    rw [SimpleGraph.le_egirth]
    intro v c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hne3 : c.length ≠ 3 := by
      intro hlen3
      cases h1 : c with
      | nil => rw [h1] at hlen3; simp at hlen3
      | @cons _ b _ hab p1 =>
        cases h2 : p1 with
        | nil => rw [h1, h2] at hlen3; simp at hlen3
        | @cons _ d _ hbd p2 =>
          cases h3' : p2 with
          | nil => rw [h1, h2, h3'] at hlen3; simp at hlen3
          | @cons _ e _ hde p3 =>
            cases h4 : p3 with
            | cons _ _ => rw [h1, h2, h3', h4] at hlen3; simp at hlen3
            | nil =>
              rcases hab with ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩ <;>
              rcases hbd with ⟨h2b, h2d⟩ | ⟨h2d, h2b⟩ <;>
              rcases hde with ⟨h3d, h3v⟩ | ⟨h3v, h3d⟩ <;> omega
    have h4 : 4 ≤ c.length := by omega
    exact_mod_cast h4
  · -- Edge count of `G₀` equals `h * (n₀ - h) ≥ n₀^2 / 5` for `n₀ ≥ 4`.
    classical
    let _ := Classical.decRel G₀.Adj
    have hdeg_lt : ∀ i : Fin n₀, i.val < h → G₀.degree i = n₀ - h := by
      intro i hi
      rw [← card_neighborFinset_eq_degree]
      have hset : G₀.neighborFinset i = Finset.univ.filter fun j : Fin n₀ ↦ h ≤ j.val := by
        ext j
        simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, G₀]
        constructor
        · rintro (⟨_, hj⟩ | ⟨hj, hi'⟩)
          · exact hj
          · omega
        · intro hj; exact Or.inl ⟨hi, hj⟩
      rw [hset]
      have hbij : (Finset.univ.filter fun j : Fin n₀ ↦ h ≤ j.val).card =
          (Finset.univ : Finset (Fin (n₀ - h))).card := by
        refine Finset.card_bij
          (fun j hj ↦ ⟨j.val - h, by
            have := j.isLt; have := (Finset.mem_filter.mp hj).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ heq ↦ by
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            have hv := congrArg Fin.val heq
            dsimp only at hv; ext; omega)
          (fun t _ ↦ ⟨⟨t.val + h, by have := t.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            by ext; dsimp only; omega⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hdeg_ge : ∀ i : Fin n₀, h ≤ i.val → G₀.degree i = h := by
      intro i hi
      rw [← card_neighborFinset_eq_degree]
      have hset : G₀.neighborFinset i = Finset.univ.filter fun j : Fin n₀ ↦ j.val < h := by
        ext j
        simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, G₀]
        constructor
        · rintro (⟨hi', _⟩ | ⟨hj, _⟩)
          · omega
          · exact hj
        · intro hj; exact Or.inr ⟨hj, hi⟩
      rw [hset]
      have hbij : (Finset.univ.filter fun j : Fin n₀ ↦ j.val < h).card =
          (Finset.univ : Finset (Fin h)).card := by
        refine Finset.card_bij
          (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ by ext; exact congrArg (fun x : Fin h ↦ x.val) heq)
          (fun t _ ↦ ⟨⟨t.val, by have := t.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hsum : ∑ i : Fin n₀, G₀.degree i = 2 * (h * (n₀ - h)) := by
      have hsplit : ∑ i : Fin n₀, G₀.degree i =
          (∑ i ∈ Finset.univ.filter fun j : Fin n₀ ↦ j.val < h, G₀.degree i) +
          (∑ i ∈ Finset.univ.filter fun j : Fin n₀ ↦ ¬ j.val < h, G₀.degree i) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n₀ ↦ j.val < h) _).symm
      rw [hsplit]
      have hc1 : (Finset.univ.filter fun j : Fin n₀ ↦ j.val < h).card = h := by
        refine (Finset.card_bij
          (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin h))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ by ext; exact congrArg (fun x : Fin h ↦ x.val) heq)
          (fun t _ ↦ ⟨⟨t.val, by have := t.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩)).trans (by simp)
      have h1 : (∑ i ∈ Finset.univ.filter fun j : Fin n₀ ↦ j.val < h, G₀.degree i) =
          h * (n₀ - h) := by
        calc (∑ i ∈ Finset.univ.filter fun j : Fin n₀ ↦ j.val < h, G₀.degree i)
            = ∑ _i ∈ Finset.univ.filter fun j : Fin n₀ ↦ j.val < h, (n₀ - h) :=
              Finset.sum_congr rfl fun i hi ↦ hdeg_lt i (Finset.mem_filter.mp hi).2
          _ = h * (n₀ - h) := by rw [Finset.sum_const, hc1, smul_eq_mul]
      have h2 : (∑ i ∈ Finset.univ.filter fun j : Fin n₀ ↦ ¬ j.val < h, G₀.degree i) =
          (n₀ - h) * h := by
        have hc : (Finset.univ.filter fun j : Fin n₀ ↦ ¬ j.val < h).card = n₀ - h := by
          have hadd := Finset.sum_filter_add_sum_filter_not
            (Finset.univ : Finset (Fin n₀)) (fun j : Fin n₀ ↦ j.val < h) (fun _ ↦ (1 : ℕ))
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
            Fintype.card_fin] at hadd
          omega
        calc (∑ i ∈ Finset.univ.filter fun j : Fin n₀ ↦ ¬ j.val < h, G₀.degree i)
            = ∑ _i ∈ Finset.univ.filter fun j : Fin n₀ ↦ ¬ j.val < h, h :=
              Finset.sum_congr rfl fun i hi ↦ hdeg_ge i (not_lt.mp (Finset.mem_filter.mp hi).2)
          _ = (n₀ - h) * h := by rw [Finset.sum_const, hc, smul_eq_mul]
      rw [h1, h2]; ring
    have hedge : edgeCount G₀ = h * (n₀ - h) := by
      rw [edgeCount_eq_card_edgeFinset]
      have hhs := G₀.sum_degrees_eq_twice_card_edges
      omega
    have h5 : n₀ * n₀ ≤ 5 * (h * (n₀ - h)) := by
      have hq : 2 * h ≤ n₀ ∧ n₀ ≤ 2 * h + 1 := by omega
      have hsub : h + (n₀ - h) = n₀ := by omega
      have hh2 : 2 ≤ h := by omega
      nlinarith
    have hrpow : (n₀ : ℝ) ^ (1 + (1 : ℝ) / ((1 : ℕ) : ℝ)) = (n₀ : ℝ) * (n₀ : ℝ) := by
      have h2 : (1 : ℝ) + (1 : ℝ) / ((1 : ℕ) : ℝ) = (2 : ℕ) := by norm_num
      rw [h2, Real.rpow_natCast, sq]
    rw [hrpow, hedge]
    have h5r : ((n₀ * n₀ : ℕ) : ℝ) ≤ ((5 * (h * (n₀ - h)) : ℕ) : ℝ) := by exact_mod_cast h5
    push_cast at h5r ⊢
    linarith

end ErdosGirthConjecture

section SequentialOracleModel

/-- Query signature for the sequential sorted-adjacency edge oracle model (`main.tex:738-746`):
- `degree v`: returns the degree of vertex `v`,
- `nextEdge v`: returns the `c(v)`-th incident weighted edge `(w, ℓ(v, w))` of `v` in sorted
  non-decreasing weight order (or `none` if exhausted) and increments `c(v)`. -/
inductive SeqEdgeQuery (n : ℕ) : Type → Type where
  /-- Query the degree `deg(v)` of vertex `v`. -/
  | degree (v : Fin n) : SeqEdgeQuery n ℕ
  /-- Query the next incident weighted edge `(w, ℓ(v, w))` of vertex `v`. -/
  | nextEdge (v : Fin n) : SeqEdgeQuery n (Option (Fin n × ℝ))

/-- An adaptive deterministic algorithm in the sequential sorted-adjacency edge oracle model on `n`
vertices, represented via `Cslib.FreeM` and outputting a candidate simple cycle as a list of
vertices `List (Fin n)`. -/
abbrev SeqEdgeAlg (n : ℕ) := FreeM (SeqEdgeQuery n) (List (Fin n))

/-- A valid sorted-adjacency oracle representation for a weighted undirected graph `W` on `Fin n`:
for every vertex `v`, `adj v` is a duplicate-free list of all neighbors of `v` sorted in
non-decreasing order of edge length `W.weight s(v, ·)`. -/
structure SortedAdjOracle {n : ℕ} (W : WeightedGraph (Fin n)) where
  /-- Sorted adjacency list for each vertex. -/
  adj : Fin n → List (Fin n)
  /-- Each adjacency list has no duplicate neighbors. -/
  nodup : ∀ v : Fin n, (adj v).Nodup
  /-- Membership in `adj v` matches adjacency in `W.graph`. -/
  mem_iff : ∀ v w : Fin n, w ∈ adj v ↔ W.graph.Adj v w
  /-- Neighbors of `v` are ordered by non-decreasing edge length. -/
  sorted : ∀ v : Fin n, (adj v).Pairwise fun w₁ w₂ ↦ W.weight s(v, w₁) ≤ W.weight s(v, w₂)

/-- Stateful interpreter executing `A : SeqEdgeAlg n` against `(W, O)` starting from per-vertex
query counters `c : Fin n → ℕ`. Returns `(output, finalCounters, totalQueries)`. -/
noncomputable def runSeqAlg {n : ℕ} (W : WeightedGraph (Fin n)) (O : SortedAdjOracle W) :
    SeqEdgeAlg n → (Fin n → ℕ) → List (Fin n) × (Fin n → ℕ) × ℕ
  | .pure out, c => (out, c, 0)
  | .liftBind (.degree v) cont, c =>
    let r := runSeqAlg W O (cont (O.adj v).length) c
    (r.1, r.2.1, r.2.2 + 1)
  | .liftBind (.nextEdge v) cont, c =>
    let resp : Option (Fin n × ℝ) :=
      match (O.adj v)[c v]? with
      | none => none
      | some w => some (w, W.weight s(v, w))
    let c' : Fin n → ℕ := fun x ↦ if x = v then c v + 1 else c x
    let r := runSeqAlg W O (cont resp) c'
    (r.1, r.2.1, r.2.2 + 1)

/-- Executing a `pure` sequential algorithm returns its output with zero queries. -/
theorem runSeqAlg_pure {n : ℕ} (W : WeightedGraph (Fin n)) (O : SortedAdjOracle W)
    (out : List (Fin n)) (c : Fin n → ℕ) :
    runSeqAlg W O (.pure out) c = (out, c, 0) := by rfl

/-- Executing a `degree` query advances the query count by `1` without changing edge counters. -/
theorem runSeqAlg_degree {n : ℕ} (W : WeightedGraph (Fin n)) (O : SortedAdjOracle W)
    (v : Fin n) (cont : ℕ → SeqEdgeAlg n) (c : Fin n → ℕ) :
    runSeqAlg W O (.liftBind (.degree v) cont) c =
      let r := runSeqAlg W O (cont (O.adj v).length) c
      (r.1, r.2.1, r.2.2 + 1) := by rfl

/-- Counter monotonicity and total-query accounting for `runSeqAlg`: every counter only increases,
and the sum of counter increments is at most the total number of queries. -/
theorem runSeqAlg_counters_le_queries {n : ℕ} (W : WeightedGraph (Fin n)) (O : SortedAdjOracle W)
    (A : SeqEdgeAlg n) (c : Fin n → ℕ) :
    (∀ v : Fin n, c v ≤ (runSeqAlg W O A c).2.1 v) ∧
    (∑ v : Fin n, ((runSeqAlg W O A c).2.1 v - c v)) ≤ (runSeqAlg W O A c).2.2 := by
  induction A generalizing c with
  | pure out =>
    simp [runSeqAlg]
  | liftBind op cont ih =>
    cases op with
    | degree v =>
      obtain ⟨hle, hsum⟩ := ih (O.adj v).length c
      simp only [runSeqAlg]
      exact ⟨hle, Nat.le_succ_of_le hsum⟩
    | nextEdge v =>
      set resp : Option (Fin n × ℝ) :=
        match (O.adj v)[c v]? with
        | none => none
        | some w => some (w, W.weight s(v, w))
      set c' : Fin n → ℕ := fun x ↦ if x = v then c v + 1 else c x
      obtain ⟨hle, hsum⟩ := ih resp c'
      simp only [runSeqAlg]
      constructor
      · intro x
        have h1 : c x ≤ c' x := by
          dsimp only [c']; split_ifs with hxv
          · subst hxv; omega
          · exact le_rfl
        exact h1.trans (hle x)
      · have hdiff : (∑ x : Fin n, ((runSeqAlg W O (cont resp) c').2.1 x - c x)) =
            (∑ x : Fin n, ((runSeqAlg W O (cont resp) c').2.1 x - c' x)) + 1 := by
          have hterm : ∀ x : Fin n,
              ((runSeqAlg W O (cont resp) c').2.1 x - c x) =
              ((runSeqAlg W O (cont resp) c').2.1 x - c' x) + if x = v then 1 else 0 := by
            intro x
            have hle_x := hle x
            dsimp only [c'] at hle_x ⊢
            split_ifs with hxv
            · subst hxv; simp only [ite_true] at hle_x; omega
            · simp only [hxv, ite_false] at hle_x; omega
          simp_rw [hterm, Finset.sum_add_distrib]
          simp
        change (∑ x : Fin n, ((runSeqAlg W O (cont resp) c').2.1 x - c x)) ≤
          (runSeqAlg W O (cont resp) c').2.2 + 1
        rw [hdiff]
        exact Nat.add_le_add_right hsum 1

/-- Fooling / indistinguishability lemma: if `(W₁, O₁)` and `(W₂, O₂)` have identical degrees
everywhere and agree on every edge entry `(v, j)` queried during `runSeqAlg W₁ O₁ A c`
(`c v ≤ j < finalCounters v`), then `A` behaves identically on `(W₁, O₁)` and `(W₂, O₂)`. -/
theorem runSeqAlg_eq_of_prefix_agree {n : ℕ}
    {W₁ W₂ : WeightedGraph (Fin n)} (O₁ : SortedAdjOracle W₁) (O₂ : SortedAdjOracle W₂)
    (hdeg : ∀ v : Fin n, (O₁.adj v).length = (O₂.adj v).length)
    (A : SeqEdgeAlg n) (c : Fin n → ℕ)
    (hagree : ∀ (v : Fin n) (j : ℕ), c v ≤ j → j < (runSeqAlg W₁ O₁ A c).2.1 v →
      (O₁.adj v)[j]? = (O₂.adj v)[j]? ∧
      ∀ w : Fin n, (O₁.adj v)[j]? = some w → W₁.weight s(v, w) = W₂.weight s(v, w)) :
    runSeqAlg W₁ O₁ A c = runSeqAlg W₂ O₂ A c := by
  induction A generalizing c with
  | pure out =>
    simp [runSeqAlg]
  | liftBind op cont ih =>
    cases op with
    | degree v =>
      simp only [runSeqAlg]
      rw [← hdeg v]
      have hrec := ih (O₁.adj v).length c fun x j h1 h2 ↦ hagree x j h1 h2
      rw [hrec]
    | nextEdge v =>
      simp only [runSeqAlg]
      set c' : Fin n → ℕ := fun x ↦ if x = v then c v + 1 else c x
      set resp₁ : Option (Fin n × ℝ) :=
        match (O₁.adj v)[c v]? with
        | none => none
        | some w => some (w, W₁.weight s(v, w))
      have hcv_lt : c v < (runSeqAlg W₁ O₁ (cont resp₁) c').2.1 v := by
        have hmono := (runSeqAlg_counters_le_queries W₁ O₁ (cont resp₁) c').1 v
        dsimp only [c'] at hmono
        simp only [ite_true] at hmono
        exact lt_of_lt_of_le (Nat.lt_succ_self (c v)) hmono
      have hv_ag := hagree v (c v) le_rfl (by simpa [runSeqAlg, resp₁, c'] using hcv_lt)
      have hresp_eq : resp₁ =
          (match (O₂.adj v)[c v]? with
          | none => none
          | some w => some (w, W₂.weight s(v, w))) := by
        dsimp only [resp₁]
        rw [← hv_ag.1]
        cases hopt : (O₁.adj v)[c v]? with
        | none => rfl
        | some w =>
          dsimp only
          rw [hv_ag.2 w hopt]
      rw [← hresp_eq]
      have hrec := ih resp₁ c' fun x j h1 h2 ↦ by
        have hcx_le : c x ≤ c' x := by
          dsimp only [c']; split_ifs with hxv
          · subst hxv; omega
          · exact le_rfl
        exact hagree x j (hcx_le.trans h1) (by simpa [runSeqAlg, resp₁, c'] using h2)
      rw [hrec]

/-- Cyclic list of undirected edges traversed by a vertex sequence `cyc = [v₀, ..., v_{L-1}]`. -/
def cycleListEdges {n : ℕ} (cyc : List (Fin n)) : List (Sym2 (Fin n)) :=
  (List.finRange cyc.length).map fun i ↦
    s(cyc[i.val]'i.isLt, cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))

/-- Characterization of membership in `cycleListEdges cyc`. -/
theorem mem_cycleListEdges_iff {n : ℕ} {cyc : List (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ cycleListEdges cyc ↔
      ∃ i : Fin cyc.length,
        s(cyc[i.val]'i.isLt,
          cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) = e := by
  simp [cycleListEdges]

/-- Explicit edge list of a 3-vertex cycle `[a, b, c]`. -/
theorem cycleListEdges_triple {n : ℕ} (a b c : Fin n) :
    cycleListEdges [a, b, c] = [s(a, b), s(b, c), s(c, a)] := by
  simp [cycleListEdges, List.finRange]

/-- Predicate asserting that `cyc : List (Fin n)` represents a genuine simple cycle in `W.graph`. -/
@[expose] def IsValidCycle {n : ℕ} (W : WeightedGraph (Fin n)) (cyc : List (Fin n)) : Prop :=
  3 ≤ cyc.length ∧ cyc.Nodup ∧
    ∀ i : Fin cyc.length,
      W.graph.Adj (cyc[i.val]'i.isLt)
        (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))

/-- Total edge length `ℓ(cyc)` of a cycle list `cyc` in `W`. -/
def cycleListWeight {n : ℕ} (W : WeightedGraph (Fin n)) (cyc : List (Fin n)) : ℝ :=
  ((cycleListEdges cyc).map W.weight).sum

/-- Characterization of `cycleListWeight` as the sum of edge weights along `cycleListEdges`. -/
theorem cycleListWeight_eq_sum {n : ℕ} (W : WeightedGraph (Fin n)) (cyc : List (Fin n)) :
    cycleListWeight W cyc = ((cycleListEdges cyc).map W.weight).sum := by rfl

/-- Helper: build the walk segment `v k → v (k + m)` of length `m` along a periodic sequence `v`. -/
private def buildCycleWalkSeg {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hv_adj : ∀ k : ℕ, G.Adj (v k) (v (k + 1))) (k : ℕ) :
    (m : ℕ) → G.Walk (v k) (v (k + m))
  | 0 => .nil
  | m + 1 =>
    (Walk.cons (hv_adj k) (buildCycleWalkSeg v hv_adj (k + 1) m)).copy rfl (by congr 1; omega)

private lemma buildCycleWalkSeg_edges {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hv_adj : ∀ k : ℕ, G.Adj (v k) (v (k + 1))) (k m : ℕ) :
    (buildCycleWalkSeg v hv_adj k m).edges =
      (List.range m).map fun j ↦ s(v (k + j), v (k + j + 1)) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [buildCycleWalkSeg, Walk.edges_copy, Walk.edges_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map, add_zero]
    congr 1
    rw [ih (k + 1)]
    refine List.map_congr_left fun j _ ↦ ?_
    have h1 : k + 1 + j = k + (j + 1) := by omega
    simp [Function.comp, h1]

private lemma buildCycleWalkSeg_support {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hv_adj : ∀ k : ℕ, G.Adj (v k) (v (k + 1))) (k m : ℕ) :
    (buildCycleWalkSeg v hv_adj k m).support =
      v k :: (List.range m).map fun j ↦ v (k + j + 1) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [buildCycleWalkSeg, Walk.support_copy, Walk.support_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map, add_zero]
    congr 1
    rw [ih (k + 1)]
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    have h1 : k + 1 + j = k + (j + 1) := by omega
    simp [Function.comp, h1]

/-- Every valid cycle list `cyc` (`IsValidCycle W cyc`) reconstructs a genuine `W.graph.Walk`
satisfying `Walk.IsCycle` whose `walkLength` equals `cycleListWeight W cyc`. -/
theorem exists_walk_isCycle_of_isValidCycle {n : ℕ} {W : WeightedGraph (Fin n)}
    {cyc : List (Fin n)} (hcyc : IsValidCycle W cyc) :
    ∃ (v₀ : Fin n) (c : W.graph.Walk v₀ v₀),
      c.IsCycle ∧ walkLength W.weight c = cycleListWeight W cyc := by
  obtain ⟨hlen3, hnd, hadj⟩ := hcyc
  have hpos : 0 < cyc.length := by omega
  let v : ℕ → Fin n := fun k ↦ cyc[k % cyc.length]'(Nat.mod_lt k hpos)
  have hv_adj : ∀ k : ℕ, W.graph.Adj (v k) (v (k + 1)) := fun k ↦ by
    have hk := Nat.mod_lt k hpos
    have h1 := hadj ⟨k % cyc.length, hk⟩
    have hmod : (k % cyc.length + 1) % cyc.length = (k + 1) % cyc.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa only [v, hmod] using h1
  -- Close `buildCycleWalkSeg v hv_adj 1 (cyc.length - 1)` from `v 1` to `v cyc.length = v 0`.
  have hv_wrap : v (1 + (cyc.length - 1)) = v 0 := by
    dsimp only [v]
    have h1 : 1 + (cyc.length - 1) = cyc.length := by omega
    simp [h1]
  let p : W.graph.Walk (v 1) (v 0) :=
    (buildCycleWalkSeg v hv_adj 1 (cyc.length - 1)).copy rfl hv_wrap
  have hp_path : p.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_copy, buildCycleWalkSeg_support]
    have hform : (v 1 :: (List.range (cyc.length - 1)).map fun j ↦ v (1 + j + 1)) =
        (List.finRange cyc.length).map fun i ↦
          cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ hpos) := by
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 h2
        simp only [List.length_map, List.length_finRange] at h2
        cases idx with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_map, List.getElem_finRange,
            Fin.val_cast, zero_add]
          rfl
        | succ r =>
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range,
            List.getElem_finRange, Fin.val_cast]
          dsimp only [v]
          congr 2; omega
    rw [hform, List.nodup_map_iff_inj_on (List.nodup_finRange _)]
    intro i₁ _ i₂ _ heq
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
    ext
    have hi1 := i₁.isLt; have hi2 := i₂.isLt
    by_cases h1e : i₁.val + 1 < cyc.length <;> by_cases h2e : i₂.val + 1 < cyc.length
    · rw [Nat.mod_eq_of_lt h1e, Nat.mod_eq_of_lt h2e] at hidx; omega
    · have h2m : (i₂.val + 1) % cyc.length = 0 := by
        have : i₂.val + 1 = cyc.length := by omega
        rw [this, Nat.mod_self]
      rw [Nat.mod_eq_of_lt h1e, h2m] at hidx; omega
    · have h1m : (i₁.val + 1) % cyc.length = 0 := by
        have : i₁.val + 1 = cyc.length := by omega
        rw [this, Nat.mod_self]
      rw [h1m, Nat.mod_eq_of_lt h2e] at hidx; omega
    · omega
  have hp_not_mem : s(v 0, v 1) ∉ p.edges := by
    rw [Walk.edges_copy, buildCycleWalkSeg_edges, List.mem_map]
    rintro ⟨j, hj, heq⟩
    rw [List.mem_range] at hj
    rw [Sym2.eq_iff] at heq
    have hv_inj : ∀ a b : ℕ, a < cyc.length → b < cyc.length → v a = v b → a = b := by
      intro a b ha hb h
      dsimp only [v] at h
      have := (List.Nodup.getElem_inj_iff hnd).mp h
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hv_inj (1 + j) 0 (by omega) hpos h1; omega
    · have := hv_inj (1 + j) 1 (by omega) (by omega) h1
      have hj0 : j = 0 := by omega
      subst hj0
      have := hv_inj 2 0 (by omega) hpos h2
      omega
  let c : W.graph.Walk (v 0) (v 0) := Walk.cons (hv_adj 0) p
  have hc_cyc : c.IsCycle := (Walk.cons_isCycle_iff p (hv_adj 0)).mpr ⟨hp_path, hp_not_mem⟩
  have hc_edges : c.edges = cycleListEdges cyc := by
    rw [Walk.edges_cons, Walk.edges_copy, buildCycleWalkSeg_edges]
    unfold cycleListEdges
    apply List.ext_getElem
    · simp; omega
    · intro idx h1 h2
      simp only [List.length_map, List.length_finRange] at h2
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_map, List.getElem_finRange,
          Fin.val_cast, zero_add, v, Nat.zero_mod]
      | succ r =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range,
          List.getElem_finRange, Fin.val_cast]
        dsimp only [v]
        congr 1
        · congr 1
          rw [Nat.add_comm 1 r, Nat.mod_eq_of_lt (by omega)]
        · congr 2; omega
  refine ⟨v 0, c, hc_cyc, ?_⟩
  unfold walkLength cycleListWeight
  rw [hc_edges]

/-- Correctness specification for a deterministic sequential-oracle algorithm `A : SeqEdgeAlg n`:
on every connected `n`-vertex weighted graph `W` containing a cycle and every valid sorted
adjacency oracle `O`, `A` outputs a valid simple cycle of length at most `α * weightedGirth W`. -/
@[expose] def ComputesApproxGirthCycle (n : ℕ) (α : ℝ) (A : SeqEdgeAlg n) : Prop :=
  ∀ (W : WeightedGraph (Fin n)) (O : SortedAdjOracle W),
    ¬ W.graph.IsAcyclic →
    let cyc := (runSeqAlg W O A (fun _ ↦ 0)).1
    IsValidCycle W cyc ∧ cycleListWeight W cyc ≤ α * weightedGirth W

end SequentialOracleModel

end Papers.arxiv_2507_13869
