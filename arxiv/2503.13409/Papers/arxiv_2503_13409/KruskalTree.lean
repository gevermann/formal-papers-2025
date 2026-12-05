module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Guillaume Lagarde, "A
   $(1+ε)$-Approximation for Ultrametric Embedding in Subquadratic Time", arXiv:2503.13409,
   https://arxiv.org/abs/2503.13409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13409.Defs
public import CslibFrontier.Probability.LocalitySensitiveHash.Measure

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Real

/-!
# Section 4 (Part 1): Property `(*)` and Local-BFS (`algo:kt-bfs`)

This module formalizes Property `(*)`, computable Algorithm 2 (`algo:kt-bfs`), and its complexity,
correctness, and multi-run amplification bounds from Section 4 of `arXiv:2503.13409`
(`main.tex` lines 593–733):

1. **Property `(*)`** (`SatisfiesPropertyStar`, `main.tex` lines 593–595): every pair `(u, v)` is
   connected in `E` by a walk whose edges each have weight at most `γ * dist u v`.
2. **Algorithm 2 (`algo:kt-bfs`, `main.tex` lines 619–650)**: computable bucket-wise `localBfs`
   producing an edge list `E`, collision count `coll`, and step count `work`.
3. **Lemma 8 (`lemma:algo-kt-bfs-complexity`, `main.tex` lines 654–680)**: deterministic work
   `≤ 3 n + coll`, `coll ≤ #{far colliding unordered pairs}`, and expected collisions `≤ n / 2`
   under any LSH with far collision probability `≤ 1 / n`.
4. **Lemma 9 (`lemma:algo-kt-bfs-correct`, `main.tex` lines 683–708)**: `localBfs` outputs at most
   `n` edges of weight `≤ γ * R`, connecting every same-bucket pair at distance `≤ R`.
5. **Corollary 10 (`coro:kt-bfs`, `main.tex` lines 711–733)**: `L` independent runs connect all
   near pairs with probability `≥ 1 - 1 / (M * n)` in expected work `O(L * n)`.

Multi-scale composition (`prop:algo-property-star`), Kruskal reduction (`lemma:aux:kt`), and
Theorem 1 (`thm:gammakt`) live in `Papers.arxiv_2503_13409.KruskalTreeAlgo`.

## Main definitions

* `Papers.arxiv_2503_13409.SatisfiesPropertyStar`: Property `(*)` of `main.tex` line 593.
* `Papers.arxiv_2503_13409.localBfs`, `localBfsGraph`: computable Algorithm 2 (`algo:kt-bfs`).
* `Papers.arxiv_2503_13409.multiLocalBfsGraph`: union of `L` independent Algorithm 2 runs.

## Main results

* `Papers.arxiv_2503_13409.lemma_algo_kt_bfs_complexity`: Lemma 8
  (`lemma:algo-kt-bfs-complexity`).
* `Papers.arxiv_2503_13409.lemma_algo_kt_bfs_correct`: Lemma 9 (`lemma:algo-kt-bfs-correct`).
* `Papers.arxiv_2503_13409.coro_kt_bfs`: Corollary 10 (`coro:kt-bfs`).
-/

public section

namespace Papers.arxiv_2503_13409

open Cslib.Probability
open MeasureTheory SimpleGraph Real Set
open scoped ENNReal

/-! ### Property `(*)` (`main.tex` lines 593–595) -/

/-- **Property `(*)`** (`main.tex` lines 593–595): a graph `G` on a metric space `X` satisfies
Property `(*)` with parameter `γ` if every pair `u, v : X` is joined by a walk in `G` whose edges
all have metric length at most `γ * dist u v`. -/
def SatisfiesPropertyStar {X : Type*} [PseudoMetricSpace X]
    (γ : ℝ) (G : SimpleGraph X) : Prop :=
  ∀ u v : X, ∃ p : G.Walk u v, ∀ e ∈ p.edges, sym2Dist e ≤ γ * dist u v

/-- Semantic characterization of `SatisfiesPropertyStar`. -/
theorem satisfiesPropertyStar_iff {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ} {G : SimpleGraph X} :
    SatisfiesPropertyStar γ G ↔
      ∀ u v : X, ∃ p : G.Walk u v, ∀ e ∈ p.edges, sym2Dist e ≤ γ * dist u v := by
  rfl

/-- Any graph on a nonempty metric space satisfying Property `(*)` is connected. -/
theorem SatisfiesPropertyStar.connected {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    {γ : ℝ} {G : SimpleGraph X} (h : SatisfiesPropertyStar γ G) : G.Connected :=
  ⟨fun u v ↦ let ⟨p, _⟩ := h u v; ⟨p⟩⟩

/-! ### Algorithm 2: Local-BFS (`algo:kt-bfs`, `main.tex` lines 619–650) -/

section LocalBfs

variable {X Y : Type*}

/-- Partition a list by a boolean predicate in a single pass. -/
private def filterSplit (p : X → Bool) : List X → List X × List X
  | [] => ([], [])
  | a :: l =>
    let r := filterSplit p l
    if p a then (a :: r.1, r.2) else (r.1, a :: r.2)

private theorem filterSplit_fst (p : X → Bool) (S : List X) :
    (filterSplit p S).1 = S.filter p := by
  induction S with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [filterSplit, h, ih]

private theorem filterSplit_snd (p : X → Bool) (S : List X) :
    (filterSplit p S).2 = S.filter (fun v ↦ !(p v)) := by
  induction S with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [filterSplit, h, ih]

private theorem filter_length_add_not (p : X → Bool) (S : List X) :
    (S.filter p).length + (S.filter fun v ↦ !(p v)).length = S.length := by
  induction S with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [h] <;> omega

private theorem filterSplit_length_sum (p : X → Bool) (S : List X) :
    (filterSplit p S).1.length + (filterSplit p S).2.length = S.length := by
  rw [filterSplit_fst, filterSplit_snd]
  exact filter_length_add_not p S

/-- Inner BFS loop of Algorithm 2 (`algo:kt-bfs`, lines 635–646): pops `u` from FIFO queue `q`,
scans the remaining unvisited bucket vertices `S`, removes those satisfying `near u v` while
adding `(u, v)` to `E` and pushing `v` to `q`, and increments `coll` for each failed test.
Returns `(S_remaining, E_out, coll_out, work_out)`. -/
def localBfsQueueStep (near : X → X → Bool) :
    List X → List X → List (X × X) → ℕ → ℕ → List X × List (X × X) × ℕ × ℕ
  | [], S, E, coll, work => (S, E, coll, work)
  | u :: q, S, E, coll, work =>
    let sp := filterSplit (fun v ↦ near u v) S
    localBfsQueueStep near (q ++ sp.1) sp.2
      (E ++ sp.1.map fun v ↦ (u, v))
      (coll + sp.2.length)
      (work + S.length + 1)
termination_by q S _ _ _ => q.length + S.length
decreasing_by
  have hpart := filterSplit_length_sum (fun v ↦ near u v) S
  simp only [List.length_append, List.length_cons]
  omega

private theorem localBfsQueueStep_nil (near : X → X → Bool)
    (S : List X) (E : List (X × X)) (coll work : ℕ) :
    localBfsQueueStep near [] S E coll work = (S, E, coll, work) := by
  rw [localBfsQueueStep]

private theorem localBfsQueueStep_cons (near : X → X → Bool)
    (u : X) (q S : List X) (E : List (X × X)) (coll work : ℕ) :
    localBfsQueueStep near (u :: q) S E coll work =
      localBfsQueueStep near (q ++ S.filter fun v ↦ near u v) (S.filter fun v ↦ !(near u v))
        (E ++ (S.filter fun v ↦ near u v).map fun v ↦ (u, v))
        (coll + (S.filter fun v ↦ !(near u v)).length)
        (work + S.length + 1) := by
  conv_lhs => rw [localBfsQueueStep]
  simp only [filterSplit_fst, filterSplit_snd]

private theorem localBfsQueueStep_fst_length_le (near : X → X → Bool)
    (q S : List X) (E : List (X × X)) (coll work : ℕ) :
    (localBfsQueueStep near q S E coll work).1.length ≤ S.length := by
  induction hN : q.length + S.length using Nat.strong_induction_on
      generalizing q S E coll work with
  | ind N ih =>
    cases q with
    | nil => rw [localBfsQueueStep_nil]
    | cons u q' =>
      rw [localBfsQueueStep_cons]
      have hpart := filter_length_add_not (fun v ↦ near u v) S
      have hdec : (q' ++ S.filter fun v ↦ near u v).length +
          (S.filter fun v ↦ !(near u v)).length < N := by
        rw [← hN]; simp only [List.length_append, List.length_cons]; omega
      exact (ih _ hdec _ _ _ _ _ rfl).trans (List.length_filter_le _ _)

/-- Outer while loop of Algorithm 2 (`algo:kt-bfs`, lines 630–647) on a single bucket `B`:
repeatedly pops an unvisited vertex `x` and runs `localBfsQueueStep` to discover its component.
Returns `(E_bucket, coll_bucket, work_bucket)`. -/
def localBfsBucket (near : X → X → Bool) : List X → List (X × X) × ℕ × ℕ
  | [] => ([], 0, 0)
  | x :: rest =>
    let res := localBfsQueueStep near [x] rest [] 0 0
    let tail := localBfsBucket near res.1
    (res.2.1 ++ tail.1, res.2.2.1 + tail.2.1, res.2.2.2 + tail.2.2 + 1)
termination_by B => B.length
decreasing_by
  exact Nat.lt_succ_of_le (localBfsQueueStep_fst_length_le near [x] rest [] 0 0)

private theorem localBfsBucket_nil (near : X → X → Bool) :
    localBfsBucket near [] = ([], 0, 0) := by
  rw [localBfsBucket]

private theorem localBfsBucket_cons (near : X → X → Bool) (x : X) (rest : List X) :
    localBfsBucket near (x :: rest) =
      let res := localBfsQueueStep near [x] rest [] 0 0
      let tail := localBfsBucket near res.1
      (res.2.1 ++ tail.1, res.2.2.1 + tail.2.1, res.2.2.2 + tail.2.2 + 1) := by
  conv_lhs => rw [localBfsBucket]

/-- Partition a list `xs` into non-empty buckets induced by hash `h : X → Y`. -/
def bucketsOf [DecidableEq Y] (h : X → Y) (xs : List X) : List (List X) :=
  (xs.map h).dedup.map fun y ↦ xs.filter fun x ↦ decide (h x = y)

/-- **Algorithm 2 (`algo:kt-bfs`, `main.tex` lines 619–650)**: runs `localBfsBucket` on every
bucket of `h` over `xs` and accumulates `(E, totalColl, totalWork)`. -/
def localBfs [DecidableEq Y] (near : X → X → Bool) (h : X → Y) (xs : List X) :
    List (X × X) × ℕ × ℕ :=
  (bucketsOf h xs).foldr
    (fun B acc ↦
      let r := localBfsBucket near B
      (r.1 ++ acc.1, r.2.1 + acc.2.1, r.2.2 + acc.2.2))
    ([], 0, 0)

/-- Simple graph on `X` induced by the edges returned by `localBfs`. -/
def localBfsGraph [DecidableEq Y] (near : X → X → Bool) (h : X → Y) (xs : List X) :
    SimpleGraph X :=
  graphOfEdges (localBfs near h xs).1

/-! #### Deterministic Invariants of `localBfs` -/

/-- Number of ordered far pairs `(u, v) ∈ A × B` with `near u v = false`. -/
private def farPairCount (near : X → X → Bool) (A B : List X) : ℕ :=
  (A.map fun u ↦ B.countP fun v ↦ !(near u v)).sum

/-- Number of unordered far pairs inside `L` (upper-triangular count). -/
private def internalFarPairs (near : X → X → Bool) : List X → ℕ
  | [] => 0
  | x :: xs => (xs.countP fun v ↦ !(near x v)) + internalFarPairs near xs

private theorem farPairCount_append_left (near : X → X → Bool) (A₁ A₂ B : List X) :
    farPairCount near (A₁ ++ A₂) B = farPairCount near A₁ B + farPairCount near A₂ B := by
  simp [farPairCount, List.map_append, List.sum_append]

private theorem farPairCount_filter_le (near : X → X → Bool) (A S : List X) (p : X → Bool) :
    farPairCount near A (S.filter p) ≤ farPairCount near A S := by
  induction A with
  | nil => simp [farPairCount]
  | cons a as ih =>
    simp only [farPairCount, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add ((List.filter_sublist).countP_le) ih

private theorem internalFarPairs_partition (near : X → X → Bool)
    (hsym : ∀ a b, near a b = near b a) (p : X → Bool) (S : List X) :
    internalFarPairs near (S.filter p) + internalFarPairs near (S.filter fun v ↦ !(p v)) +
        farPairCount near (S.filter p) (S.filter fun v ↦ !(p v)) =
      internalFarPairs near S := by
  induction S with
  | nil => simp [internalFarPairs, farPairCount]
  | cons a l ih =>
    have hcount_part : ∀ (L : List X) (q : X → Bool),
        (L.filter p).countP q + (L.filter fun v ↦ !(p v)).countP q = L.countP q := fun L q ↦ by
      induction L with
      | nil => simp
      | cons b bs ihb =>
        cases hp : p b <;> cases hq : q b <;> simp [hp, hq] <;> omega
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
        internalFarPairs]
      have hadd_right : farPairCount near (l.filter p) (a :: l.filter fun v ↦ !(p v)) =
          farPairCount near (l.filter p) (l.filter fun v ↦ !(p v)) +
            (l.filter p).countP (fun v ↦ !(near a v)) := by
        have h1 : ∀ A : List X, farPairCount near A (a :: l.filter fun v ↦ !(p v)) =
            farPairCount near A (l.filter fun v ↦ !(p v)) +
              A.countP (fun v ↦ !(near a v)) := fun A ↦ by
          induction A with
          | nil => simp [farPairCount]
          | cons b bs ihA =>
            simp only [farPairCount, List.map_cons, List.sum_cons]
            dsimp only [farPairCount] at ihA
            rw [ihA]
            simp only [List.countP_cons, hsym b a]
            cases near a b <;> simp <;> omega
        exact h1 (l.filter p)
      have hcp := hcount_part l (fun v ↦ !(near a v))
      rw [hadd_right]
      omega
    · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        internalFarPairs, farPairCount, List.map_cons, List.sum_cons]
      have hcp := hcount_part l (fun v ↦ !(near a v))
      dsimp only [farPairCount] at ih
      omega

/-- Exact conservation, edge-validity, work, collision-potential, and reachability invariants of
`localBfsQueueStep`. -/
private theorem localBfsQueueStep_spec (near : X → X → Bool)
    (hsym : ∀ a b, near a b = near b a)
    (x : X) :
    ∀ (q S visited : List X) (E : List (X × X)) (coll work : ℕ),
      (∀ e ∈ E, near e.1 e.2 = true) →
      (∀ w ∈ q, (graphOfEdges E).Reachable x w) →
      (∀ w ∈ visited, (graphOfEdges E).Reachable x w) →
      (∀ u ∈ visited, ∀ v ∈ S, near u v = false) →
      let r := localBfsQueueStep near q S E coll work
      -- (1) Remaining `S` is a subset of input `S`.
      (∀ v ∈ r.1, v ∈ S) ∧
      -- (2) Exact edge-count conservation `E_out.length + S_out.length = E.length + S.length`.
      r.2.1.length + r.1.length = E.length + S.length ∧
      -- (3) Every edge in `E_out` satisfies `near`.
      (∀ e ∈ r.2.1, near e.1 e.2 = true) ∧
      -- (4) Work bound in terms of removed vertices and collisions.
      (r.2.2.2 ≤ work + q.length + 2 * (S.length - r.1.length) + (r.2.2.1 - coll)) ∧
      -- (5) Collision monotonicity and potential bound.
      coll ≤ r.2.2.1 ∧
      r.2.2.1 + internalFarPairs near r.1 ≤
        coll + farPairCount near q S + internalFarPairs near S ∧
      -- (6) Every removed, queued, or visited vertex is reachable from `x`.
      (∀ w, (w ∈ q ∨ w ∈ visited ∨ (w ∈ S ∧ w ∉ r.1)) → (graphOfEdges r.2.1).Reachable x w) ∧
      -- (7) No edge of `near` crosses from removed/queued/visited vertices to `S_out`.
      (∀ u, (u ∈ q ∨ u ∈ visited ∨ (u ∈ S ∧ u ∉ r.1)) → ∀ v ∈ r.1, near u v = false) := by
  intro q S visited E coll work hE hq hvis hcross
  induction hN : q.length + S.length using Nat.strong_induction_on
      generalizing q S visited E coll work with
  | ind N ih =>
    cases q with
    | nil =>
      rw [localBfsQueueStep_nil]
      refine ⟨fun _ h ↦ h, by simp, hE, by simp, le_rfl, by simp, ?_, ?_⟩
      · intro w hw
        rcases hw with hw | hw | ⟨hwS, hwn⟩
        · exact absurd hw List.not_mem_nil
        · exact hvis w hw
        · exact absurd hwS hwn
      · intro u hu v hv
        rcases hu with hu | hu | ⟨huS, hun⟩
        · exact absurd hu List.not_mem_nil
        · exact hcross u hu v hv
        · exact absurd huS hun
    | cons u q' =>
      rw [localBfsQueueStep_cons]
      set hit := S.filter (fun v ↦ near u v)
      set rem := S.filter (fun v ↦ !(near u v))
      set E' := E ++ hit.map fun v ↦ (u, v)
      have hpart : hit.length + rem.length = S.length :=
        filter_length_add_not (fun v ↦ near u v) S
      have hdec : (q' ++ hit).length + rem.length < N := by
        rw [← hN]; simp only [List.length_append, List.length_cons]; omega
      have hE_le : graphOfEdges E ≤ graphOfEdges E' := by
        intro a b hab
        rw [graphOfEdges_adj] at hab ⊢
        obtain ⟨⟨p, hp, hsym⟩, hne⟩ := hab
        exact ⟨⟨p, List.mem_append_left _ hp, hsym⟩, hne⟩
      have hE' : ∀ e ∈ E', near e.1 e.2 = true := by
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hE e h1
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h2
          exact (List.mem_filter.mp hv).2
      have hq' : ∀ w ∈ q' ++ hit, (graphOfEdges E').Reachable x w := by
        intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · exact (hq w (List.mem_cons_of_mem u h1)).mono hE_le
        · have hxu : (graphOfEdges E').Reachable x u := (hq u List.mem_cons_self).mono hE_le
          rcases eq_or_ne u w with rfl | hne
          · exact hxu
          · have hadj : (graphOfEdges E').Adj u w := by
              rw [graphOfEdges_adj]
              exact ⟨⟨(u, w), List.mem_append_right _ (List.mem_map.mpr ⟨w, h2, rfl⟩), rfl⟩, hne⟩
            exact hxu.trans hadj.reachable
      have hvis' : ∀ w ∈ u :: visited, (graphOfEdges E').Reachable x w := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | h2
        · exact (hq w List.mem_cons_self).mono hE_le
        · exact (hvis w h2).mono hE_le
      have hcross' : ∀ a ∈ u :: visited, ∀ b ∈ rem, near a b = false := by
        intro a ha b hb
        rcases List.mem_cons.mp ha with rfl | h2
        · simpa using (List.mem_filter.mp hb).2
        · exact hcross a h2 b (List.mem_filter.mp hb).1
      have hih := ih _ hdec (q' ++ hit) rem (u :: visited) E'
        (coll + rem.length) (work + S.length + 1) hE' hq' hvis' hcross' rfl
      obtain ⟨hsub_rem, hlen_cons, hE_out, hwork_out, hcoll_mono, hpot_out, hreach_out,
        hcross_out⟩ := hih
      have hrem_sub : ∀ v ∈ rem, v ∈ S := fun v hv ↦ (List.mem_filter.mp hv).1
      have hS_out_le : (localBfsQueueStep near (q' ++ hit) rem E' (coll + rem.length)
          (work + S.length + 1)).1.length ≤ rem.length :=
        localBfsQueueStep_fst_length_le near _ _ _ _ _
      have hpot_step : farPairCount near (q' ++ hit) rem + internalFarPairs near rem + rem.length ≤
          farPairCount near (u :: q') S + internalFarPairs near S := by
        rw [farPairCount_append_left]
        have h1 : farPairCount near (u :: q') S =
            (S.countP fun v ↦ !(near u v)) + farPairCount near q' S := by
          simp [farPairCount]
        have h2 : rem.length = S.countP fun v ↦ !(near u v) := by
          simp [rem, List.countP_eq_length_filter]
        have h3 : farPairCount near q' rem ≤ farPairCount near q' S :=
          farPairCount_filter_le near q' S (fun v ↦ !(near u v))
        have h4 := internalFarPairs_partition near hsym (fun v ↦ near u v) S
        dsimp only [hit, rem] at *
        omega
      have hE'_len : E'.length = E.length + hit.length := by simp [E']
      refine ⟨fun v hv ↦ hrem_sub v (hsub_rem v hv), ?_, hE_out, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · simp only [List.length_append, List.length_cons] at hwork_out ⊢
        omega
      · omega
      · omega
      · intro w hw
        refine hreach_out w ?_
        rcases hw with hw | hw | ⟨hwS, hwn⟩
        · rcases List.mem_cons.mp hw with rfl | hwq'
          · exact Or.inr (Or.inl List.mem_cons_self)
          · exact Or.inl (List.mem_append_left _ hwq')
        · exact Or.inr (Or.inl (List.mem_cons_of_mem u hw))
        · by_cases hnu : near u w = true
          · exact Or.inl (List.mem_append_right _ (List.mem_filter.mpr ⟨hwS, hnu⟩))
          · exact Or.inr (Or.inr ⟨List.mem_filter.mpr ⟨hwS, by simp [hnu]⟩, hwn⟩)
      · intro a ha b hb
        refine hcross_out a ?_ b hb
        rcases ha with ha | ha | ⟨haS, han⟩
        · rcases List.mem_cons.mp ha with rfl | haq'
          · exact Or.inr (Or.inl List.mem_cons_self)
          · exact Or.inl (List.mem_append_left _ haq')
        · exact Or.inr (Or.inl (List.mem_cons_of_mem u ha))
        · by_cases hnu : near u a = true
          · exact Or.inl (List.mem_append_right _ (List.mem_filter.mpr ⟨haS, hnu⟩))
          · exact Or.inr (Or.inr ⟨List.mem_filter.mpr ⟨haS, by simp [hnu]⟩, han⟩)

/-- Complete deterministic specification of `localBfsBucket` on a bucket `B`. -/
private theorem localBfsBucket_spec (near : X → X → Bool)
    (hsym : ∀ a b, near a b = near b a) (B : List X) :
    let r := localBfsBucket near B
    r.1.length ≤ B.length ∧
    (∀ e ∈ r.1, near e.1 e.2 = true) ∧
    r.2.2 ≤ 3 * B.length + r.2.1 ∧
    r.2.1 ≤ internalFarPairs near B ∧
    ∀ u ∈ B, ∀ v ∈ B, near u v = true → (graphOfEdges r.1).Reachable u v := by
  induction hN : B.length using Nat.strong_induction_on generalizing B with
  | ind N ih =>
    cases B with
    | nil =>
      rw [localBfsBucket_nil]
      simp [internalFarPairs]
    | cons x rest =>
      rw [localBfsBucket_cons]
      have hstep := localBfsQueueStep_spec near hsym x [x] rest [] [] 0 0
        (by simp) (by simp) (by simp) (by simp)
      obtain ⟨hsub, hlen, hE1, hwork1, _, hpot1, hreach1, hcross1⟩ := hstep
      set res := localBfsQueueStep near [x] rest [] 0 0
      have hlt : res.1.length < N := by
        rw [← hN]
        exact Nat.lt_succ_of_le (localBfsQueueStep_fst_length_le near [x] rest [] 0 0)
      obtain ⟨hlen2, hE2, hwork2, hpot2, hconn2⟩ := ih _ hlt res.1 rfl
      set tail := localBfsBucket near res.1
      have hE1_le : graphOfEdges res.2.1 ≤ graphOfEdges (res.2.1 ++ tail.1) := fun a b hab ↦ by
        rw [graphOfEdges_adj] at hab ⊢
        obtain ⟨⟨p, hp, hsym'⟩, hne⟩ := hab
        exact ⟨⟨p, List.mem_append_left _ hp, hsym'⟩, hne⟩
      have hE2_le : graphOfEdges tail.1 ≤ graphOfEdges (res.2.1 ++ tail.1) := fun a b hab ↦ by
        rw [graphOfEdges_adj] at hab ⊢
        obtain ⟨⟨p, hp, hsym'⟩, hne⟩ := hab
        exact ⟨⟨p, List.mem_append_right _ hp, hsym'⟩, hne⟩
      have hpot_init : farPairCount near [x] rest + internalFarPairs near rest =
          internalFarPairs near (x :: rest) := by
        simp [farPairCount, internalFarPairs]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change (res.2.1 ++ tail.1).length ≤ N
        rw [← hN, List.length_append, List.length_cons]
        simp only [List.length_nil, zero_add] at hlen
        omega
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hE1 e h1
        · exact hE2 e h2
      · change res.2.2.2 + tail.2.2 + 1 ≤ 3 * N + (res.2.2.1 + tail.2.1)
        rw [← hN, List.length_cons]
        simp only [List.length_nil, List.length_cons, zero_add, Nat.sub_zero] at hlen hwork1
        omega
      · change res.2.2.1 + tail.2.1 ≤ internalFarPairs near (x :: rest)
        omega
      · intro u hu v hv hnear
        by_cases hu_rem : u ∈ res.1
        · by_cases hv_rem : v ∈ res.1
          · exact (hconn2 u hu_rem v hv_rem hnear).mono hE2_le
          · exfalso
            have hv_vis : v ∈ [x] ∨ v ∈ ([] : List X) ∨ (v ∈ rest ∧ v ∉ res.1) := by
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact Or.inl List.mem_cons_self
              · exact Or.inr (Or.inr ⟨hv', hv_rem⟩)
            have hfalse := hcross1 v hv_vis u hu_rem
            rw [hsym] at hfalse
            rw [hnear] at hfalse
            cases hfalse
        · by_cases hv_rem : v ∈ res.1
          · exfalso
            have hu_vis : u ∈ [x] ∨ u ∈ ([] : List X) ∨ (u ∈ rest ∧ u ∉ res.1) := by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact Or.inl List.mem_cons_self
              · exact Or.inr (Or.inr ⟨hu', hu_rem⟩)
            have hfalse := hcross1 u hu_vis v hv_rem
            rw [hnear] at hfalse
            cases hfalse
          · have hu_vis : u ∈ [x] ∨ u ∈ ([] : List X) ∨ (u ∈ rest ∧ u ∉ res.1) := by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact Or.inl List.mem_cons_self
              · exact Or.inr (Or.inr ⟨hu', hu_rem⟩)
            have hv_vis : v ∈ [x] ∨ v ∈ ([] : List X) ∨ (v ∈ rest ∧ v ∉ res.1) := by
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact Or.inl List.mem_cons_self
              · exact Or.inr (Or.inr ⟨hv', hv_rem⟩)
            exact ((hreach1 u hu_vis).symm.trans (hreach1 v hv_vis)).mono hE1_le

/-- Double-counting identity: `2 * internalFarPairs near L` equals the ordered count of distinct
far pairs in `L` (when `near` is symmetric and `L` has no duplicates). -/
private theorem two_mul_internalFarPairs_le (near : X → X → Bool)
    (hsym : ∀ a b, near a b = near b a) :
    ∀ L : List X,
      2 * internalFarPairs near L =
        (L.map fun u ↦ L.countP fun v ↦ !(near u v)).sum -
          L.countP fun u ↦ !(near u u) := by
  intro L
  induction L with
  | nil => simp [internalFarPairs]
  | cons a l ih =>
    simp only [internalFarPairs, List.map_cons, List.sum_cons]
    have htail : (l.map fun u ↦ (a :: l).countP fun v ↦ !(near u v)).sum =
        (l.map fun u ↦ l.countP fun v ↦ !(near u v)).sum +
          l.countP fun u ↦ !(near a u) := by
      have h1 : ∀ M : List X, (M.map fun u ↦ (a :: l).countP fun v ↦ !(near u v)).sum =
          (M.map fun u ↦ l.countP fun v ↦ !(near u v)).sum +
            M.countP fun u ↦ !(near a u) := fun M ↦ by
        induction M with
        | nil => simp
        | cons b bs ihM =>
          simp only [List.map_cons, List.sum_cons]
          rw [ihM]
          simp only [List.countP_cons, hsym b a]
          cases near a b <;> simp <;> omega
      exact h1 l
    have hle : l.countP (fun u ↦ !(near u u)) ≤
        (l.map fun u ↦ l.countP fun v ↦ !(near u v)).sum := by
      have h1 : ∀ M : List X, (∀ u ∈ M, u ∈ l) →
          M.countP (fun u ↦ !(near u u)) ≤ (M.map fun u ↦ l.countP fun v ↦ !(near u v)).sum := by
        intro M hM
        induction M with
        | nil => simp
        | cons b bs ihM =>
          simp only [List.countP_cons, List.map_cons, List.sum_cons]
          have hb : b ∈ l := hM b List.mem_cons_self
          have hsub := ihM (fun u hu ↦ hM u (List.mem_cons_of_mem b hu))
          cases hnb : near b b
          · have hpos : 0 < l.countP fun v ↦ !(near b v) :=
              List.countP_pos_iff.mpr ⟨b, hb, by simp [hnb]⟩
            simp; omega
          · simp; omega
      exact h1 l (fun _ h ↦ h)
    rw [htail]
    simp only [List.countP_cons]
    cases near a a <;> simp <;> omega

/-- Sum of bucket lengths in `bucketsOf h xs` equals `xs.length`. -/
private theorem sum_length_bucketsOf [DecidableEq Y] (h : X → Y) (xs : List X) :
    ((bucketsOf h xs).map List.length).sum = xs.length := by
  have hgen : ∀ (ys : List Y), ys.Nodup → (∀ x ∈ xs, h x ∈ ys) →
      ((ys.map fun y ↦ (xs.filter fun x ↦ decide (h x = y)).length).sum) = xs.length := by
    intro ys hnd hcov
    induction ys generalizing xs with
    | nil =>
      cases xs with
      | nil => simp
      | cons a l => exfalso; exact List.not_mem_nil (hcov a List.mem_cons_self)
    | cons y ys' ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      have hpart := filter_length_add_not (fun x ↦ decide (h x = y)) xs
      have hrest_eq : ∀ y' ∈ ys',
          xs.filter (fun x ↦ decide (h x = y')) =
            (xs.filter fun x ↦ !(decide (h x = y))).filter (fun x ↦ decide (h x = y')) := by
        intro y' hy'
        rw [List.filter_filter]
        refine List.filter_congr fun x _ ↦ ?_
        have hne : y' ≠ y := fun heq ↦ hnd.1 (heq ▸ hy')
        by_cases hxy' : h x = y' <;> by_cases hxy : h x = y <;> simp [hxy', hxy, hne, hne.symm]
      have hmap_eq : ys'.map (fun y' ↦ (xs.filter fun x ↦ decide (h x = y')).length) =
          ys'.map (fun y' ↦ ((xs.filter fun x ↦ !(decide (h x = y))).filter
            fun x ↦ decide (h x = y')).length) :=
        List.map_congr_left fun y' hy' ↦ congrArg List.length (hrest_eq y' hy')
      rw [hmap_eq, ih (xs.filter fun x ↦ !(decide (h x = y))) hnd.2]
      · omega
      · intro x hx
        have hx' := List.mem_filter.mp hx
        rcases List.mem_cons.mp (hcov x hx'.1) with heq | hmem
        · exfalso; simp [heq] at hx'
        · exact hmem
  simpa [bucketsOf, List.map_map, Function.comp_def] using
    hgen (xs.map h).dedup (List.nodup_dedup _) (fun x hx ↦
      List.mem_dedup.mpr (List.mem_map_of_mem hx))

/-- **Deterministic properties of Algorithm 2 (`localBfs`)**:
1. Edge count `≤ xs.length`.
2. Every edge satisfies `near`.
3. Total work `≤ 3 * xs.length + coll`.
4. `2 * coll ≤ ∑ u ∈ xs, ∑ v ∈ xs, if h u = h v ∧ !near u v then 1 else 0` (when `near u u = true`).
5. Every same-bucket pair `(u, v)` with `near u v = true` is reachable in `localBfsGraph`. -/
theorem localBfs_deterministic [DecidableEq Y] (near : X → X → Bool)
    (hsym : ∀ a b, near a b = near b a) (hrefl : ∀ a, near a a = true)
    (h : X → Y) (xs : List X) :
    let r := localBfs near h xs
    r.1.length ≤ xs.length ∧
    (∀ e ∈ r.1, near e.1 e.2 = true) ∧
    r.2.2 ≤ 3 * xs.length + r.2.1 ∧
    2 * r.2.1 ≤ (xs.map fun u ↦ xs.countP fun v ↦ decide (h u = h v) && !(near u v)).sum ∧
    ∀ u ∈ xs, ∀ v ∈ xs, h u = h v → near u v = true →
      (localBfsGraph near h xs).Reachable u v := by
  have hfold : ∀ (Bs : List (List X)),
      let r := Bs.foldr
        (fun B acc ↦
          let s := localBfsBucket near B; (s.1 ++ acc.1, s.2.1 + acc.2.1, s.2.2 + acc.2.2))
        ([], 0, 0)
      r.1.length ≤ (Bs.map List.length).sum ∧
      (∀ e ∈ r.1, near e.1 e.2 = true) ∧
      r.2.2 ≤ 3 * (Bs.map List.length).sum + r.2.1 ∧
      r.2.1 ≤ (Bs.map (internalFarPairs near)).sum ∧
      ∀ B ∈ Bs, ∀ u ∈ B, ∀ v ∈ B, near u v = true → (graphOfEdges r.1).Reachable u v := by
    intro Bs
    induction Bs with
    | nil => simp
    | cons B Bs' ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hB := localBfsBucket_spec near hsym B
      obtain ⟨hB1, hB2, hB3, hB4, hB5⟩ := hB
      obtain ⟨hT1, hT2, hT3, hT4, hT5⟩ := ih
      set rB := localBfsBucket near B
      set rT := Bs'.foldr
        (fun B acc ↦
          let s := localBfsBucket near B; (s.1 ++ acc.1, s.2.1 + acc.2.1, s.2.2 + acc.2.2))
        ([], 0, 0)
      have hle1 : graphOfEdges rB.1 ≤ graphOfEdges (rB.1 ++ rT.1) := fun a b hab ↦ by
        rw [graphOfEdges_adj] at hab ⊢
        obtain ⟨⟨p, hp, hsym'⟩, hne⟩ := hab
        exact ⟨⟨p, List.mem_append_left _ hp, hsym'⟩, hne⟩
      have hle2 : graphOfEdges rT.1 ≤ graphOfEdges (rB.1 ++ rT.1) := fun a b hab ↦ by
        rw [graphOfEdges_adj] at hab ⊢
        obtain ⟨⟨p, hp, hsym'⟩, hne⟩ := hab
        exact ⟨⟨p, List.mem_append_right _ hp, hsym'⟩, hne⟩
      refine ⟨by simp [List.length_append]; omega, ?_, by omega, by omega, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hB2 e h1
        · exact hT2 e h2
      · intro B' hB' u hu v hv hnear
        rcases List.mem_cons.mp hB' with rfl | hmem
        · exact (hB5 u hu v hv hnear).mono hle1
        · exact (hT5 B' hmem u hu v hv hnear).mono hle2
  have hf := hfold (bucketsOf h xs)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have hsum_len := sum_length_bucketsOf h xs
  -- Bound `2 * ∑_{B ∈ bucketsOf h xs} internalFarPairs near B`.
  have hdouble : 2 * ((bucketsOf h xs).map (internalFarPairs near)).sum =
      (xs.map fun u ↦ xs.countP fun v ↦ decide (h u = h v) && !(near u v)).sum := by
    have hmul : ∀ Ls : List (List X),
        2 * (Ls.map (internalFarPairs near)).sum =
          (Ls.map fun B ↦ (B.map fun u ↦ B.countP fun v ↦ !(near u v)).sum).sum := by
      intro Ls
      induction Ls with
      | nil => simp
      | cons B Bs ih =>
        simp only [List.map_cons, List.sum_cons, Nat.mul_add]
        have hB := two_mul_internalFarPairs_le near hsym B
        have hzero : B.countP (fun u ↦ !(near u u)) = 0 := by
          rw [List.countP_eq_zero]; intro u _; simp [hrefl u]
        omega
    rw [hmul]
    -- Partition `xs` by bucket values `y ∈ (xs.map h).dedup`.
    have hsum_part : ∀ (ys : List Y), ys.Nodup → (∀ x ∈ xs, h x ∈ ys) →
        (ys.map fun y ↦
          let B := xs.filter fun x ↦ decide (h x = y)
          (B.map fun u ↦ B.countP fun v ↦ !(near u v)).sum).sum =
          (xs.map fun u ↦ xs.countP fun v ↦ decide (h u = h v) && !(near u v)).sum := by
      intro ys hnd hcov
      have hterm : ∀ y : Y,
          ((xs.filter fun x ↦ decide (h x = y)).map fun u ↦
            (xs.filter fun x ↦ decide (h x = y)).countP fun v ↦ !(near u v)).sum =
          ((xs.filter fun x ↦ decide (h x = y)).map fun u ↦
            xs.countP fun v ↦ decide (h u = h v) && !(near u v)).sum := fun y ↦ by
        refine congrArg List.sum (List.map_congr_left fun u hu ↦ ?_)
        have huy : h u = y := by simpa using (List.mem_filter.mp hu).2
        rw [List.countP_filter]
        refine List.countP_congr fun v _ ↦ ?_
        by_cases hvy : h v = y <;> simp [huy, hvy, Ne.symm]
      simp_rw [hterm]
      -- Now sum `f u` over disjoint buckets covering `xs`.
      let f : X → ℕ := fun u ↦ xs.countP fun v ↦ decide (h u = h v) && !(near u v)
      change (ys.map fun y ↦ ((xs.filter fun x ↦ decide (h x = y)).map f).sum).sum =
        (xs.map f).sum
      have hgen : ∀ (zs : List X) (ys' : List Y), ys'.Nodup → (∀ x ∈ zs, h x ∈ ys') →
          (ys'.map fun y ↦ ((zs.filter fun x ↦ decide (h x = y)).map f).sum).sum =
            (zs.map f).sum := by
        intro zs ys' hnd' hcov'
        induction ys' generalizing zs with
        | nil =>
          cases zs with
          | nil => simp
          | cons a l => exfalso; exact List.not_mem_nil (hcov' a List.mem_cons_self)
        | cons y ys'' ih =>
          rw [List.nodup_cons] at hnd'
          simp only [List.map_cons, List.sum_cons]
          have hsplit : ∀ L : List X, ((L.filter fun x ↦ decide (h x = y)).map f).sum +
              ((L.filter fun x ↦ !(decide (h x = y))).map f).sum = (L.map f).sum := fun L ↦ by
            induction L with
            | nil => simp
            | cons a l ihl =>
              by_cases hay : h a = y <;> simp [hay] <;> omega
          have hsplit_zs := hsplit zs
          have hrest : ∀ y' ∈ ys'',
              zs.filter (fun x ↦ decide (h x = y')) =
                (zs.filter fun x ↦ !(decide (h x = y))).filter (fun x ↦ decide (h x = y')) := by
            intro y' hy'
            rw [List.filter_filter]
            refine List.filter_congr fun x _ ↦ ?_
            have hne : y' ≠ y := fun heq ↦ hnd'.1 (heq ▸ hy')
            by_cases hxy' : h x = y' <;> by_cases hxy : h x = y <;> simp [hxy', hxy, hne, hne.symm]
          have hmap_eq : ys''.map (fun y' ↦ ((zs.filter fun x ↦ decide (h x = y')).map f).sum) =
              ys''.map (fun y' ↦ (((zs.filter fun x ↦ !(decide (h x = y))).filter
                fun x ↦ decide (h x = y')).map f).sum) :=
            List.map_congr_left fun y' hy' ↦ by rw [hrest y' hy']
          rw [hmap_eq, ih (zs.filter fun x ↦ !(decide (h x = y))) hnd'.2]
          · omega
          · intro x hx
            have hx' := List.mem_filter.mp hx
            rcases List.mem_cons.mp (hcov' x hx'.1) with heq | hmem
            · exfalso; simp [heq] at hx'
            · exact hmem
      exact hgen xs ys hnd hcov
    simpa only [bucketsOf, List.map_map, Function.comp_def] using
      hsum_part (xs.map h).dedup (List.nodup_dedup _)
        (fun x hx ↦ List.mem_dedup.mpr (List.mem_map_of_mem hx))
  refine ⟨by rw [← hsum_len]; exact h1, h2, by rw [← hsum_len]; exact h3, ?_, ?_⟩
  · change 2 * ((bucketsOf h xs).foldr _ ([], 0, 0)).2.1 ≤ _
    rw [← hdouble]
    exact Nat.mul_le_mul_left 2 h4
  intro u hu v hv huv hnear
  have hB_mem : xs.filter (fun x ↦ decide (h x = h u)) ∈ bucketsOf h xs :=
    List.mem_map.mpr ⟨h u, List.mem_dedup.mpr (List.mem_map_of_mem hu), rfl⟩
  exact h5 _ hB_mem u (List.mem_filter.mpr ⟨hu, by simp⟩)
    v (List.mem_filter.mpr ⟨hv, by simp [huv]⟩) hnear

end LocalBfs

/-! ### Lemma 8 (`lemma:algo-kt-bfs-complexity`) and Lemma 9 (`lemma:algo-kt-bfs-correct`) -/

section LocalBfsMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Metric threshold predicate `decide (dist u v ≤ thresh)` used by Algorithm 2. -/
noncomputable def nearPred (thresh : ℝ) (u v : X) : Bool :=
  let _ := Classical.dec
  decide (dist u v ≤ thresh)

/-- Symmetry of `nearPred`. -/
theorem nearPred_symm (thresh : ℝ) (u v : X) :
    nearPred thresh u v = nearPred thresh v u := by
  classical
  simp only [nearPred, _root_.dist_comm]

/-- Reflexivity of `nearPred` for nonnegative thresholds. -/
theorem nearPred_refl {thresh : ℝ} (ht : 0 ≤ thresh) (u : X) :
    nearPred thresh u u = true := by
  classical
  simp [nearPred, ht]

/-- **Lemma 9 (`lemma:algo-kt-bfs-correct`, `main.tex` lines 683–708)**: for any `γ ≥ 1`,
`R ≥ 0`, hash function `h : X → Y`, and finite point list `xs`, Algorithm 2 (`localBfs`) returns
at most `xs.length` edges, each of length `≤ γ * R`, such that every pair `u, v ∈ xs` with
`dist u v ≤ R` and `h u = h v` is connected by a path in `localBfsGraph`. -/
theorem lemma_algo_kt_bfs_correct {Y : Type*} [DecidableEq Y]
    {γ R : ℝ} (hγ : 1 ≤ γ) (hR : 0 ≤ R) (h : X → Y) (xs : List X) :
    let r := localBfs (nearPred (γ * R)) h xs
    r.1.length ≤ xs.length ∧
    (∀ e ∈ r.1, dist e.1 e.2 ≤ γ * R) ∧
    ∀ u ∈ xs, ∀ v ∈ xs, dist u v ≤ R → h u = h v →
      (localBfsGraph (nearPred (γ * R)) h xs).Reachable u v := by
  classical
  have hdet := localBfs_deterministic (nearPred (γ * R))
    (nearPred_symm (γ * R)) (nearPred_refl (mul_nonneg (by linarith) hR)) h xs
  refine ⟨hdet.1, fun e he ↦ ?_, fun u hu v hv hdist huv ↦ ?_⟩
  · have := hdet.2.1 e he
    simpa [nearPred] using this
  · have hnear : nearPred (γ * R) u v = true := by
      simp only [nearPred, decide_eq_true_eq]
      exact hdist.trans (le_mul_of_one_le_left hR hγ)
    exact hdet.2.2.2.2 u hu v hv huv hnear

/-- Measurability and expected value bound for the ordered far-colliding pair count
`∑ u ∈ xs, ∑ v ∈ xs, 1[hash i u = hash i v ∧ γ * R < dist u v]`. -/
theorem farCollidingSum_spec {ι Y : Type*} [MeasurableSpace ι] [DecidableEq Y]
    (seed : Measure ι) [IsProbabilityMeasure seed] (hash : ι → X → Y)
    {γ R : ℝ} (xs : List X) (hxs : 0 < xs.length)
    (hmeas : ∀ u ∈ xs, ∀ v ∈ xs, MeasurableSet {i | hash i u = hash i v})
    (hfar : ∀ u ∈ xs, ∀ v ∈ xs, γ * R ≤ dist u v →
      measureCollisionProb seed hash u v ≤ (xs.length : ℝ)⁻¹) :
    let F : ι → ℝ≥0∞ := fun i ↦
      ((xs.map fun u ↦ xs.countP fun v ↦
        decide (hash i u = hash i v) && !(nearPred (γ * R) u v)).sum : ℝ≥0∞)
    Measurable F ∧ ∫⁻ i, F i ∂seed ≤ ENNReal.ofReal (xs.length : ℝ) := by
  classical
  intro F
  set n := xs.length
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hxs
  have hm_inner : ∀ u ∈ xs, ∀ (ys : List X), (∀ v ∈ ys, v ∈ xs) →
      Measurable (fun i : ι ↦ ((ys.countP fun v ↦
        decide (hash i u = hash i v) && !(nearPred (γ * R) u v) : ℕ) : ℝ≥0∞)) := by
    intro u hu ys hys
    induction ys with
    | nil => simp
    | cons v vs ihv =>
      have hv := hys v List.mem_cons_self
      have hvs := fun w hw ↦ hys w (List.mem_cons_of_mem v hw)
      have heq : (fun i : ι ↦ (((v :: vs).countP fun w ↦
          decide (hash i u = hash i w) && !(nearPred (γ * R) u w) : ℕ) : ℝ≥0∞)) =
        fun i ↦ (if hash i u = hash i v ∧ γ * R < dist u v then (1 : ℝ≥0∞) else 0) +
          ((vs.countP fun w ↦
            decide (hash i u = hash i w) && !(nearPred (γ * R) u w) : ℕ) : ℝ≥0∞) := by
        funext i
        simp only [List.countP_cons, nearPred, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true', decide_eq_false_iff_not, not_le]
        split_ifs <;> simp [add_comm]
      rw [heq]
      refine Measurable.add ?_ (ihv hvs)
      by_cases hgt : γ * R < dist u v
      · have heq2 : (fun i : ι ↦
            if hash i u = hash i v ∧ γ * R < dist u v then (1 : ℝ≥0∞) else 0) =
            {i | hash i u = hash i v}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          funext i; by_cases hEq : hash i u = hash i v <;> simp [hgt, hEq]
        rw [heq2]; exact measurable_const.indicator (hmeas u hu v hv)
      · have heq2 : (fun i : ι ↦
            if hash i u = hash i v ∧ γ * R < dist u v then (1 : ℝ≥0∞) else 0) =
            fun _ ↦ 0 := by funext i; simp [hgt]
        rw [heq2]; exact measurable_const
  have hm_outer : ∀ (zs : List X), (∀ u ∈ zs, u ∈ xs) →
      Measurable (fun i : ι ↦ ((zs.map fun u ↦ xs.countP fun v ↦
        decide (hash i u = hash i v) && !(nearPred (γ * R) u v)).sum : ℝ≥0∞)) := by
    intro zs hzs
    induction zs with
    | nil => simp
    | cons u us ih =>
      have hu := hzs u List.mem_cons_self
      have hus := fun w hw ↦ hzs w (List.mem_cons_of_mem u hw)
      have hstep : (fun i : ι ↦ (((u :: us).map fun w ↦ xs.countP fun v ↦
          decide (hash i w = hash i v) && !(nearPred (γ * R) w v)).sum : ℝ≥0∞)) =
        fun i ↦ ((xs.countP fun v ↦
            decide (hash i u = hash i v) && !(nearPred (γ * R) u v) : ℕ) : ℝ≥0∞) +
          ((us.map fun w ↦ xs.countP fun v ↦
            decide (hash i w = hash i v) && !(nearPred (γ * R) w v)).sum : ℝ≥0∞) := by
        funext i; simp
      rw [hstep]
      exact (hm_inner u hu xs (fun _ h ↦ h)).add (ih hus)
  refine ⟨hm_outer xs (fun _ h ↦ h), ?_⟩
  have hcountP_lint : ∀ u ∈ xs,
      ∫⁻ i, ((xs.countP fun v ↦
        decide (hash i u = hash i v) && !(nearPred (γ * R) u v) : ℕ) : ℝ≥0∞) ∂seed ≤
        ENNReal.ofReal 1 := by
    intro u hu
    have hsum_list : ∀ (ys : List X), (∀ v ∈ ys, v ∈ xs) →
        ∫⁻ i, ((ys.countP fun v ↦
          decide (hash i u = hash i v) && !(nearPred (γ * R) u v) : ℕ) : ℝ≥0∞) ∂seed ≤
          (ys.length : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) := by
      intro ys hys
      induction ys with
      | nil => simp
      | cons v vs ih =>
        have hv : v ∈ xs := hys v List.mem_cons_self
        have hvs : ∀ w ∈ vs, w ∈ xs := fun w hw ↦ hys w (List.mem_cons_of_mem v hw)
        have hstep : ∀ i : ι,
            (((v :: vs).countP fun w ↦
                decide (hash i u = hash i w) && !(nearPred (γ * R) u w) : ℕ) : ℝ≥0∞) =
              (if hash i u = hash i v ∧ γ * R < dist u v then (1 : ℝ≥0∞) else 0) +
              ((vs.countP fun w ↦
                decide (hash i u = hash i w) && !(nearPred (γ * R) u w) : ℕ) : ℝ≥0∞) := by
          intro i
          simp only [List.countP_cons, nearPred, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true', decide_eq_false_iff_not, not_le]
          split_ifs <;> simp [add_comm]
        simp_rw [hstep]
        have hmeas_ind : Measurable (fun i : ι ↦
            if hash i u = hash i v ∧ γ * R < dist u v then (1 : ℝ≥0∞) else 0) := by
          by_cases hgt : γ * R < dist u v
          · have heq : (fun i : ι ↦
                if hash i u = hash i v ∧ γ * R < dist u v then (1 : ℝ≥0∞) else 0) =
                {i | hash i u = hash i v}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
              funext i; by_cases hEq : hash i u = hash i v <;> simp [hgt, hEq]
            rw [heq]; exact measurable_const.indicator (hmeas u hu v hv)
          · have heq : (fun i : ι ↦
                if hash i u = hash i v ∧ γ * R < dist u v then (1 : ℝ≥0∞) else 0) =
                fun _ ↦ 0 := by funext i; simp [hgt]
            rw [heq]; exact measurable_const
        rw [lintegral_add_left hmeas_ind]
        have hterm1 : ∫⁻ i, (if hash i u = hash i v ∧ γ * R < dist u v then (1 : ℝ≥0∞) else 0)
            ∂seed ≤ ENNReal.ofReal ((n : ℝ)⁻¹) := by
          by_cases hgt : γ * R < dist u v
          · have heq : (fun i : ι ↦
                if hash i u = hash i v ∧ γ * R < dist u v then (1 : ℝ≥0∞) else 0) =
                {i | hash i u = hash i v}.indicator 1 := by
              funext i; by_cases hEq : hash i u = hash i v <;> simp [hgt, hEq]
            rw [heq, lintegral_indicator_one (hmeas u hu v hv),
              ← ENNReal.ofReal_toReal (measure_ne_top seed _)]
            exact ENNReal.ofReal_le_ofReal (hfar u hu v hv hgt.le)
          · simp [hgt]
        have hih := ih hvs
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        calc _ ≤ ENNReal.ofReal ((n : ℝ)⁻¹) + (vs.length : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) :=
              add_le_add hterm1 hih
          _ = (vs.length : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) + ENNReal.ofReal ((n : ℝ)⁻¹) :=
              add_comm _ _
    calc _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) := hsum_list xs (fun _ h ↦ h)
      _ = ENNReal.ofReal ((n : ℝ) * (n : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal 1 := by rw [mul_inv_cancel₀ hn_pos.ne']
  have hsum_outer : ∀ (zs : List X), (∀ u ∈ zs, u ∈ xs) →
      ∫⁻ i, ((zs.map fun u ↦ xs.countP fun v ↦
        decide (hash i u = hash i v) && !(nearPred (γ * R) u v)).sum : ℝ≥0∞) ∂seed ≤
        (zs.length : ℝ≥0∞) := by
    intro zs hzs
    induction zs with
    | nil => simp
    | cons u us ih =>
      have hu : u ∈ xs := hzs u List.mem_cons_self
      have hus : ∀ w ∈ us, w ∈ xs := fun w hw ↦ hzs w (List.mem_cons_of_mem u hw)
      have hstep : ∀ i : ι,
          (((u :: us).map fun w ↦ xs.countP fun v ↦
            decide (hash i w = hash i v) && !(nearPred (γ * R) w v)).sum : ℝ≥0∞) =
          ((xs.countP fun v ↦
            decide (hash i u = hash i v) && !(nearPred (γ * R) u v) : ℕ) : ℝ≥0∞) +
          ((us.map fun w ↦ xs.countP fun v ↦
            decide (hash i w = hash i v) && !(nearPred (γ * R) w v)).sum : ℝ≥0∞) := fun i ↦ by
        simp
      simp_rw [hstep]
      rw [lintegral_add_left (hm_inner u hu xs (fun _ h ↦ h))]
      have h1 := hcountP_lint u hu
      rw [ENNReal.ofReal_one] at h1
      have h2 := ih hus
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      calc _ ≤ 1 + (us.length : ℝ≥0∞) := add_le_add h1 h2
        _ = (us.length : ℝ≥0∞) + 1 := add_comm _ _
  exact (hsum_outer xs (fun _ h ↦ h)).trans_eq (ENNReal.ofReal_natCast n).symm

/-- **Lemma 8 (`lemma:algo-kt-bfs-complexity`, `main.tex` lines 654–680)**: for any probability
measure `seed` and hash family `hash` whose far pairs (`γ * R ≤ dist u v`) collide with probability
at most `1 / xs.length`, the expected collision count of Algorithm 2 (`localBfs`) is at most
`xs.length / 2` and its expected work is at most `(7 / 2) * xs.length` (quasilinear `Õ(n)` after
adding `Õ(n)` hash evaluation cost). -/
theorem lemma_algo_kt_bfs_complexity {ι Y : Type*} [MeasurableSpace ι] [DecidableEq Y]
    (seed : Measure ι) [IsProbabilityMeasure seed] (hash : ι → X → Y)
    {γ R : ℝ} (hγ : 1 ≤ γ) (hR : 0 ≤ R) (xs : List X) (hxs : 0 < xs.length)
    (hmeas : ∀ u ∈ xs, ∀ v ∈ xs, MeasurableSet {i | hash i u = hash i v})
    (hfar : ∀ u ∈ xs, ∀ v ∈ xs, γ * R ≤ dist u v →
      measureCollisionProb seed hash u v ≤ (xs.length : ℝ)⁻¹) :
    ∫⁻ i, ((localBfs (nearPred (γ * R)) (hash i) xs).2.1 : ℝ≥0∞) ∂seed ≤
      ENNReal.ofReal ((xs.length : ℝ) / 2) ∧
    ∫⁻ i, ((localBfs (nearPred (γ * R)) (hash i) xs).2.2 : ℝ≥0∞) ∂seed ≤
      ENNReal.ofReal (7 / 2 * (xs.length : ℝ)) := by
  classical
  set n := xs.length
  have hdet_all : ∀ i : ι,
      2 * (localBfs (nearPred (γ * R)) (hash i) xs).2.1 ≤
        (xs.map fun u ↦ xs.countP fun v ↦
          decide (hash i u = hash i v) && !(nearPred (γ * R) u v)).sum :=
    fun i ↦ (localBfs_deterministic (nearPred (γ * R))
      (nearPred_symm (γ * R)) (nearPred_refl (mul_nonneg (by linarith) hR)) (hash i) xs).2.2.2.1
  have hF_lint := (farCollidingSum_spec seed hash xs hxs hmeas hfar).2
  -- Deduce `∫⁻ coll ≤ n / 2` and `∫⁻ work ≤ (7 / 2) * n`.
  have hcoll_le : ∫⁻ i, ((localBfs (nearPred (γ * R)) (hash i) xs).2.1 : ℝ≥0∞) ∂seed ≤
      ENNReal.ofReal ((n : ℝ) / 2) := by
    have h2 : (2 : ℝ≥0∞) * ∫⁻ i, ((localBfs (nearPred (γ * R)) (hash i) xs).2.1 : ℝ≥0∞) ∂seed ≤
        ENNReal.ofReal (n : ℝ) := by
      rw [← lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ⊤)]
      refine (lintegral_mono fun i ↦ ?_).trans hF_lint
      exact_mod_cast hdet_all i
    have hstep : ∫⁻ i, ((localBfs (nearPred (γ * R)) (hash i) xs).2.1 : ℝ≥0∞) ∂seed ≤
        ENNReal.ofReal (n : ℝ) / 2 :=
      (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
        (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))).mpr (by rwa [mul_comm])
    refine hstep.trans_eq ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos zero_lt_two]
  have hwork_le : ∫⁻ i, ((localBfs (nearPred (γ * R)) (hash i) xs).2.2 : ℝ≥0∞) ∂seed ≤
      ENNReal.ofReal (7 / 2 * (n : ℝ)) := by
    have hdet_w : ∀ i : ι,
        ((localBfs (nearPred (γ * R)) (hash i) xs).2.2 : ℝ≥0∞) ≤
          ((3 * n : ℕ) : ℝ≥0∞) + ((localBfs (nearPred (γ * R)) (hash i) xs).2.1 : ℝ≥0∞) := by
      intro i
      exact_mod_cast (localBfs_deterministic (nearPred (γ * R))
        (nearPred_symm (γ * R)) (nearPred_refl (mul_nonneg (by linarith) hR)) (hash i) xs).2.2.1
    calc ∫⁻ i, ((localBfs (nearPred (γ * R)) (hash i) xs).2.2 : ℝ≥0∞) ∂seed
        ≤ ∫⁻ i, (((3 * n : ℕ) : ℝ≥0∞) +
            ((localBfs (nearPred (γ * R)) (hash i) xs).2.1 : ℝ≥0∞)) ∂seed :=
          lintegral_mono hdet_w
      _ = (∫⁻ _i, ((3 * n : ℕ) : ℝ≥0∞) ∂seed) +
            ∫⁻ i, ((localBfs (nearPred (γ * R)) (hash i) xs).2.1 : ℝ≥0∞) ∂seed :=
          lintegral_add_left measurable_const _
      _ = ((3 * n : ℕ) : ℝ≥0∞) +
            ∫⁻ i, ((localBfs (nearPred (γ * R)) (hash i) xs).2.1 : ℝ≥0∞) ∂seed := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (3 * (n : ℝ)) + ENNReal.ofReal ((n : ℝ) / 2) := by
          refine add_le_add ?_ hcoll_le
          rw [Nat.cast_mul, Nat.cast_ofNat, ← ENNReal.ofReal_natCast n,
            ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
      _ = ENNReal.ofReal (7 / 2 * (n : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  exact ⟨hcoll_le, hwork_le⟩

/-! ### Corollary 10 (`coro:kt-bfs`, `main.tex` lines 711–733) -/

/-- Edge list obtained by running Algorithm 2 (`localBfs`) independently `L` times and taking the
concatenation of all edge lists. -/
noncomputable def multiLocalBfsEdges {ι Y : Type*} [DecidableEq Y]
    (hash : ι → X → Y) (thresh : ℝ) {L : ℕ} (seeds : Fin L → ι) (xs : List X) :
    List (X × X) :=
  (List.finRange L).flatMap fun j ↦ (localBfs (nearPred thresh) (hash (seeds j)) xs).1

/-- Simple graph formed by the union of `L` runs of Algorithm 2 (`localBfs`). -/
noncomputable def multiLocalBfsGraph {ι Y : Type*} [DecidableEq Y]
    (hash : ι → X → Y) (thresh : ℝ) {L : ℕ} (seeds : Fin L → ι) (xs : List X) :
    SimpleGraph X :=
  graphOfEdges (multiLocalBfsEdges hash thresh seeds xs)

/-- Equation lemma for `multiLocalBfsGraph`. -/
theorem multiLocalBfsGraph_eq {ι Y : Type*} [DecidableEq Y]
    (hash : ι → X → Y) (thresh : ℝ) {L : ℕ} (seeds : Fin L → ι) (xs : List X) :
    multiLocalBfsGraph hash thresh seeds xs =
      graphOfEdges (multiLocalBfsEdges hash thresh seeds xs) := by
  rfl

/-- Total work across `L` runs of Algorithm 2 (`localBfs`). -/
noncomputable def multiLocalBfsWork {ι Y : Type*} [DecidableEq Y]
    (hash : ι → X → Y) (thresh : ℝ) {L : ℕ} (seeds : Fin L → ι) (xs : List X) : ℕ :=
  ∑ j : Fin L, (localBfs (nearPred thresh) (hash (seeds j)) xs).2.2

/-- Equation lemma for `multiLocalBfsWork`. -/
theorem multiLocalBfsWork_eq {ι Y : Type*} [DecidableEq Y]
    (hash : ι → X → Y) (thresh : ℝ) {L : ℕ} (seeds : Fin L → ι) (xs : List X) :
    multiLocalBfsWork hash thresh seeds xs =
      ∑ j : Fin L, (localBfs (nearPred thresh) (hash (seeds j)) xs).2.2 := by
  rfl

/-- **Corollary 10 (`coro:kt-bfs`, `main.tex` lines 711–733)**: running Algorithm 2
`L = ⌈(3 * log n + log M) / p₁⌉₊` times independently with any `(dist ≤ R, γ * R ≤ dist, p₁, 1/n)`-
LSH family (`p₁ > 0`, `M ≥ 1`, `n = xs.length ≥ 2`) yields:
1. At most `L * n` edges, each of length `≤ γ * R`;
2. Expected BFS work at most `(7 / 2) * L * n`;
3. Failure probability at most `1 / (M * n)` (taking `M = 1` recovers the literal `1 / n` bound of
   `coro:kt-bfs`; taking `M = K` gives the union-bound-ready `1 / (K * n)` bound for Proposition 5).
-/
theorem coro_kt_bfs {ι Y : Type*} [MeasurableSpace ι] [DecidableEq Y]
    (seed : Measure ι) [IsProbabilityMeasure seed] (hash : ι → X → Y)
    {γ R p₁ : ℝ} (hγ : 1 ≤ γ) (hR : 0 ≤ R) (hp₁ : 0 < p₁)
    (xs : List X) (hxs : 2 ≤ xs.length) (M : ℕ) (hM : 1 ≤ M)
    (hmeas : ∀ u ∈ xs, ∀ v ∈ xs, MeasurableSet {i | hash i u = hash i v})
    (hLSH : IsLocalitySensitive (measureCollisionProb seed hash)
      (fun x y ↦ dist x y ≤ R) (fun x y ↦ γ * R ≤ dist x y) p₁ ((xs.length : ℝ)⁻¹)) :
    let L : ℕ := ⌈(3 * Real.log xs.length + Real.log M) / p₁⌉₊
    let μ := Measure.pi fun _ : Fin L ↦ seed
    (∀ seeds : Fin L → ι,
      (multiLocalBfsEdges hash (γ * R) seeds xs).length ≤ L * xs.length ∧
      ∀ e ∈ multiLocalBfsEdges hash (γ * R) seeds xs, dist e.1 e.2 ≤ γ * R) ∧
    (∫⁻ seeds, (multiLocalBfsWork hash (γ * R) seeds xs : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (7 / 2 * (L : ℝ) * (xs.length : ℝ))) ∧
    μ.real {seeds : Fin L → ι |
      ∃ u ∈ xs, ∃ v ∈ xs, dist u v ≤ R ∧
        ¬ (multiLocalBfsGraph hash (γ * R) seeds xs).Reachable u v} ≤
      ((M : ℝ) * (xs.length : ℝ))⁻¹ := by
  classical
  intro L μ
  set n := xs.length
  have hn_pos : 0 < n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hxs
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  -- (1) Deterministic edge count and weight bound.
  have hdet : ∀ seeds : Fin L → ι,
      (multiLocalBfsEdges hash (γ * R) seeds xs).length ≤ L * n ∧
      ∀ e ∈ multiLocalBfsEdges hash (γ * R) seeds xs, dist e.1 e.2 ≤ γ * R := by
    intro seeds
    constructor
    · rw [multiLocalBfsEdges, List.length_flatMap]
      calc ((List.finRange L).map fun j ↦
              (localBfs (nearPred (γ * R)) (hash (seeds j)) xs).1.length).sum
          ≤ ((List.finRange L).map fun _ ↦ n).sum :=
            List.sum_le_sum fun j _ ↦ (lemma_algo_kt_bfs_correct hγ hR (hash (seeds j)) xs).1
        _ = L * n := by simp [List.sum_replicate]
    · intro e he
      rw [multiLocalBfsEdges, List.mem_flatMap] at he
      obtain ⟨j, _, hj⟩ := he
      exact (lemma_algo_kt_bfs_correct hγ hR (hash (seeds j)) xs).2.1 e hj
  -- (2) Expected work via measurable far-pair upper bound + `measurePreserving_eval`.
  have hwork : ∫⁻ seeds, (multiLocalBfsWork hash (γ * R) seeds xs : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (7 / 2 * (L : ℝ) * (n : ℝ)) := by
    set F : ι → ℝ≥0∞ := fun i ↦
      ((xs.map fun u ↦ xs.countP fun v ↦
        decide (hash i u = hash i v) && !(nearPred (γ * R) u v)).sum : ℝ≥0∞)
    have ⟨hF_meas, hF_lint⟩ := farCollidingSum_spec seed hash xs hn_pos hmeas
      (fun u _ v _ hdist ↦ hLSH.le_of_far u v hdist)
    have hpt : ∀ seeds : Fin L → ι,
        (multiLocalBfsWork hash (γ * R) seeds xs : ℝ≥0∞) ≤
          ∑ j : Fin L, (((3 * n : ℕ) : ℝ≥0∞) + F (seeds j) / 2) := fun seeds ↦ by
      rw [multiLocalBfsWork, Nat.cast_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hdet_j := localBfs_deterministic (nearPred (γ * R))
        (nearPred_symm (γ * R)) (nearPred_refl (mul_nonneg (by linarith) hR))
        (hash (seeds j)) xs
      have hw_le : ((localBfs (nearPred (γ * R)) (hash (seeds j)) xs).2.2 : ℝ≥0∞) ≤
          ((3 * n : ℕ) : ℝ≥0∞) +
            ((localBfs (nearPred (γ * R)) (hash (seeds j)) xs).2.1 : ℝ≥0∞) := by
        exact_mod_cast hdet_j.2.2.1
      have hc_le : ((localBfs (nearPred (γ * R)) (hash (seeds j)) xs).2.1 : ℝ≥0∞) ≤
          F (seeds j) / 2 := by
        have h2 : (2 : ℝ≥0∞) * ((localBfs (nearPred (γ * R)) (hash (seeds j)) xs).2.1 : ℝ≥0∞) ≤
            F (seeds j) := by
          dsimp only [F]
          exact_mod_cast hdet_j.2.2.2.1
        exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
          (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))).mpr (by rwa [mul_comm])
      exact hw_le.trans (add_le_add le_rfl hc_le)
    have hterm_meas : ∀ j : Fin L,
        Measurable (fun seeds : Fin L → ι ↦ ((3 * n : ℕ) : ℝ≥0∞) + F (seeds j) / 2) := fun j ↦
      measurable_const.add ((hF_meas.comp (measurable_pi_apply j)).div_const 2)
    have hterm_le : ∀ j : Fin L,
        ∫⁻ seeds, (((3 * n : ℕ) : ℝ≥0∞) + F (seeds j) / 2) ∂μ ≤
          ENNReal.ofReal (7 / 2 * (n : ℝ)) := fun j ↦ by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      have hdiv_int : ∫⁻ seeds, F (seeds j) / 2 ∂μ = (∫⁻ seeds, F (seeds j) ∂μ) / 2 := by
        simp_rw [div_eq_mul_inv]
        exact lintegral_mul_const _ (hF_meas.comp (measurable_pi_apply j))
      rw [hdiv_int]
      have hmp := measurePreserving_eval (fun _ : Fin L ↦ seed) j
      have hcomp : ∫⁻ seeds, F (seeds j) ∂μ = ∫⁻ i, F i ∂seed :=
        hmp.lintegral_comp hF_meas
      rw [hcomp]
      calc ((3 * n : ℕ) : ℝ≥0∞) + (∫⁻ i, F i ∂seed) / 2
          ≤ ENNReal.ofReal (3 * (n : ℝ)) + ENNReal.ofReal (n : ℝ) / 2 := by
            refine add_le_add ?_ (ENNReal.div_le_div_right hF_lint 2)
            rw [Nat.cast_mul, Nat.cast_ofNat, ← ENNReal.ofReal_natCast n,
              ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
        _ = ENNReal.ofReal (3 * (n : ℝ)) + ENNReal.ofReal ((n : ℝ) / 2) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos zero_lt_two]
        _ = ENNReal.ofReal (7 / 2 * (n : ℝ)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hfinset_sum : ∀ s : Finset (Fin L),
        ∫⁻ seeds, (∑ j ∈ s, (((3 * n : ℕ) : ℝ≥0∞) + F (seeds j) / 2)) ∂μ =
          ∑ j ∈ s, ∫⁻ seeds, (((3 * n : ℕ) : ℝ≥0∞) + F (seeds j) / 2) ∂μ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [lintegral_add_left (hterm_meas a), ih]
    calc ∫⁻ seeds, (multiLocalBfsWork hash (γ * R) seeds xs : ℝ≥0∞) ∂μ
        ≤ ∫⁻ seeds, (∑ j : Fin L, (((3 * n : ℕ) : ℝ≥0∞) + F (seeds j) / 2)) ∂μ :=
          lintegral_mono hpt
      _ = ∑ j : Fin L, ∫⁻ seeds, (((3 * n : ℕ) : ℝ≥0∞) + F (seeds j) / 2) ∂μ :=
          hfinset_sum Finset.univ
      _ ≤ ∑ _j : Fin L, ENNReal.ofReal (7 / 2 * (n : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = (L : ℝ≥0∞) * ENNReal.ofReal (7 / 2 * (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal (7 / 2 * (L : ℝ) * (n : ℝ)) := by
          rw [← ENNReal.ofReal_natCast L, ← ENNReal.ofReal_mul (Nat.cast_nonneg L)]
          congr 1; ring
  -- (3) Failure probability via union bound over ordered pairs `(u, v) ∈ xs × xs`.
  have hfail : μ.real {seeds : Fin L → ι |
      ∃ u ∈ xs, ∃ v ∈ xs, Dist.dist u v ≤ R ∧
        ¬ (multiLocalBfsGraph hash (γ * R) seeds xs).Reachable u v} ≤
      ((M : ℝ) * (n : ℝ))⁻¹ := by
    -- If `u, v` collide in some run `j`, `lemma_algo_kt_bfs_correct` connects them in run `j`,
    -- hence in `multiLocalBfsGraph`.
    set nearPairs : Finset (X × X) :=
      (xs.product xs).toFinset.filter fun p : X × X ↦ Dist.dist p.1 p.2 ≤ R
    have hsub : {seeds : Fin L → ι |
        ∃ u ∈ xs, ∃ v ∈ xs, Dist.dist u v ≤ R ∧
          ¬ (multiLocalBfsGraph hash (γ * R) seeds xs).Reachable u v} ⊆
        ⋃ p ∈ nearPairs,
          Set.pi Set.univ (fun _ : Fin L ↦ {i : ι | hash i p.1 = hash i p.2}ᶜ) := by
      intro seeds ⟨u, hu, v, hv, hdist, hnot⟩
      rw [Set.mem_iUnion₂]
      refine ⟨(u, v), Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_product.mpr ⟨hu, hv⟩), hdist⟩, ?_⟩
      intro j _ hcoll
      apply hnot
      have hreach_j := (lemma_algo_kt_bfs_correct hγ hR (hash (seeds j)) xs).2.2
        u hu v hv hdist hcoll
      have hle_j : localBfsGraph (nearPred (γ * R)) (hash (seeds j)) xs ≤
          multiLocalBfsGraph hash (γ * R) seeds xs := by
        intro a b hab
        unfold localBfsGraph at hab
        unfold multiLocalBfsGraph
        rw [graphOfEdges_adj] at hab ⊢
        obtain ⟨⟨e, he, hsym'⟩, hne⟩ := hab
        exact ⟨⟨e, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, he⟩, hsym'⟩, hne⟩
      exact hreach_j.mono hle_j
    -- Each pair `(u, v)` with `dist u v ≤ R` has miss probability `≤ (1 - p₁)^L ≤ (M * n^3)⁻¹`.
    have hpair : ∀ p ∈ nearPairs,
        μ (Set.pi Set.univ fun _ : Fin L ↦ {i : ι | hash i p.1 = hash i p.2}ᶜ) ≤
          ENNReal.ofReal (((M : ℝ) * (n : ℝ) ^ 3)⁻¹) := by
      intro p hp
      obtain ⟨hmem, hdist⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hv⟩ := List.mem_product.mp (List.mem_toFinset.mp hmem)
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hcompl : seed {i : ι | hash i p.1 = hash i p.2}ᶜ ≤ ENNReal.ofReal (1 - p₁) := by
        have h1 : seed.real {i : ι | hash i p.1 = hash i p.2}ᶜ ≤ 1 - p₁ := by
          rw [probReal_compl_eq_one_sub (hmeas p.1 hu p.2 hv)]
          have hnear := hLSH.le_of_near p.1 p.2 hdist
          simp only [measureCollisionProb] at hnear
          linarith
        rw [← ENNReal.ofReal_toReal (measure_ne_top seed _)]
        exact ENNReal.ofReal_le_ofReal h1
      have hp₁_le1 : p₁ ≤ 1 :=
        (hLSH.le_of_near p.1 p.2 hdist).trans (measureCollisionProb_le_one seed hash p.1 p.2)
      have hexp : (1 - p₁) ^ L ≤ ((M : ℝ) * (n : ℝ) ^ 3)⁻¹ := by
        have hL_ge : (3 * Real.log n + Real.log M) / p₁ ≤ (L : ℝ) := Nat.le_ceil _
        have hLp : 3 * Real.log n + Real.log M ≤ (L : ℝ) * p₁ := by
          have := (div_le_iff₀ hp₁).mp hL_ge; linarith
        calc (1 - p₁) ^ L
            ≤ (Real.exp (-p₁)) ^ L :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p₁)]) L
          _ = Real.exp (-((L : ℝ) * p₁)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(3 * Real.log n + Real.log M)) := Real.exp_le_exp.mpr (by linarith)
          _ = ((M : ℝ) * (n : ℝ) ^ 3)⁻¹ := by
              rw [Real.exp_neg, Real.exp_add, Real.exp_log (by positivity),
                show 3 * Real.log n = ((3 : ℕ) : ℝ) * Real.log n by norm_num,
                ← Real.log_pow, Real.exp_log (by positivity), mul_comm]
      calc seed {i : ι | hash i p.1 = hash i p.2}ᶜ ^ L
          ≤ (ENNReal.ofReal (1 - p₁)) ^ L := pow_le_pow_left' hcompl L
        _ = ENNReal.ofReal ((1 - p₁) ^ L) := (ENNReal.ofReal_pow (by linarith) L).symm
        _ ≤ ENNReal.ofReal (((M : ℝ) * (n : ℝ) ^ 3)⁻¹) := ENNReal.ofReal_le_ofReal hexp
    have hcard : nearPairs.card ≤ n ^ 2 := by
      have hlen_prod : (xs.product xs).length = n ^ 2 := by
        simp [List.product, List.length_flatMap, List.map_const', List.sum_replicate, n, sq]
      calc nearPairs.card
          ≤ (xs.product xs).toFinset.card := Finset.card_filter_le _ _
        _ ≤ (xs.product xs).length := List.toFinset_card_le _
        _ = n ^ 2 := hlen_prod
    have hmeas_le : μ {seeds : Fin L → ι |
        ∃ u ∈ xs, ∃ v ∈ xs, Dist.dist u v ≤ R ∧
          ¬ (multiLocalBfsGraph hash (γ * R) seeds xs).Reachable u v} ≤
        ENNReal.ofReal (((M : ℝ) * (n : ℝ))⁻¹) := by
      calc μ _ ≤ μ (⋃ p ∈ nearPairs,
              Set.pi Set.univ fun _ : Fin L ↦ {i : ι | hash i p.1 = hash i p.2}ᶜ) :=
            measure_mono hsub
        _ ≤ ∑ p ∈ nearPairs,
              μ (Set.pi Set.univ fun _ : Fin L ↦ {i : ι | hash i p.1 = hash i p.2}ᶜ) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _p ∈ nearPairs,
              ENNReal.ofReal (((M : ℝ) * (n : ℝ) ^ 3)⁻¹) :=
            Finset.sum_le_sum hpair
        _ = (nearPairs.card : ℝ≥0∞) *
              ENNReal.ofReal (((M : ℝ) * (n : ℝ) ^ 3)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (((M : ℝ) * (n : ℝ) ^ 3)⁻¹) := by
            gcongr
        _ = ENNReal.ofReal (((M : ℝ) * (n : ℝ))⁻¹) := by
            rw [← ENNReal.ofReal_natCast (n ^ 2), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            push_cast
            field_simp [(by positivity : (M : ℝ) ≠ 0), (by positivity : (n : ℝ) ≠ 0)]
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  exact ⟨hdet, hwork, hfail⟩

end LocalBfsMetric

/-- `bucketsOf` depends only on the pairwise hash-collision equivalence relation on `xs`. -/
theorem bucketsOf_congr {X Y₁ Y₂ : Type*} [DecidableEq Y₁] [DecidableEq Y₂]
    {h₁ : X → Y₁} {h₂ : X → Y₂} {xs : List X}
    (heq : ∀ x ∈ xs, ∀ y ∈ xs, h₁ x = h₁ y ↔ h₂ x = h₂ y) :
    bucketsOf h₁ xs = bucketsOf h₂ xs := by
  have haux : ∀ l : List X, (∀ a ∈ l, a ∈ xs) →
      (l.map h₁).dedup.map (fun y ↦ xs.filter fun x ↦ decide (h₁ x = y)) =
      (l.map h₂).dedup.map (fun y ↦ xs.filter fun x ↦ decide (h₂ x = y)) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hsub
      have ha_xs : a ∈ xs := hsub a (List.mem_cons_self ..)
      have hrest_xs : ∀ b ∈ rest, b ∈ xs := fun b hb ↦ hsub b (List.mem_cons_of_mem a hb)
      have hmem_iff : h₁ a ∈ rest.map h₁ ↔ h₂ a ∈ rest.map h₂ := by
        simp only [List.mem_map]
        constructor
        · rintro ⟨b, hb, hba⟩
          exact ⟨b, hb, (heq b (hrest_xs b hb) a ha_xs).mp hba⟩
        · rintro ⟨b, hb, hba⟩
          exact ⟨b, hb, (heq b (hrest_xs b hb) a ha_xs).mpr hba⟩
      simp only [List.map_cons]
      by_cases h1 : h₁ a ∈ rest.map h₁
      · rw [List.dedup_cons_of_mem h1, List.dedup_cons_of_mem (hmem_iff.mp h1)]
        exact ih hrest_xs
      · rw [List.dedup_cons_of_notMem h1, List.dedup_cons_of_notMem (mt hmem_iff.mpr h1),
          List.map_cons, List.map_cons, ih hrest_xs]
        congr 1
        refine List.filter_congr fun x hx ↦ ?_
        simp only [decide_eq_decide]
        exact heq x hx a ha_xs
  exact haux xs fun _ hx ↦ hx

/-- `localBfs` depends only on the pairwise hash-collision equivalence relation on `xs`. -/
theorem localBfs_congr {X Y₁ Y₂ : Type*} [DecidableEq Y₁] [DecidableEq Y₂]
    {near : X → X → Bool} {h₁ : X → Y₁} {h₂ : X → Y₂} {xs : List X}
    (heq : ∀ x ∈ xs, ∀ y ∈ xs, h₁ x = h₁ y ↔ h₂ x = h₂ y) :
    localBfs near h₁ xs = localBfs near h₂ xs := by
  unfold localBfs
  rw [bucketsOf_congr heq]

/-- `multiLocalBfsEdges` depends only on pairwise hash collisions on `xs`. -/
theorem multiLocalBfsEdges_congr {X ι Y : Type*} [PseudoMetricSpace X] [DecidableEq Y]
    {L : ℕ} (hash : ι → X → Y) (thresh : ℝ) {s₁ s₂ : Fin L → ι} {xs : List X}
    (heq : ∀ (l : Fin L), ∀ x ∈ xs, ∀ y ∈ xs,
      hash (s₁ l) x = hash (s₁ l) y ↔ hash (s₂ l) x = hash (s₂ l) y) :
    multiLocalBfsEdges hash thresh s₁ xs = multiLocalBfsEdges hash thresh s₂ xs := by
  unfold multiLocalBfsEdges
  congr 1
  ext l
  rw [localBfs_congr (heq l)]

end Papers.arxiv_2503_13409
