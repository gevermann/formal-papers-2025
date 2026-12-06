module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukrit Chakraborty, Prasanta Choudhury,
   Arindam Mukherjee, "Shortest Paths in a Weighted Simplicial Complex", arXiv:2506.12921v1,
   https://arxiv.org/abs/2506.12921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12921.DPath

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Algorithm 1: Shortest `d`-Paths in Weighted Simplicial Complexes

This file formalizes Algorithm 1, Theorem 1, and the exact operation-count analysis from
Section 3 of Chakraborty,
Choudhury, and Mukherjee, *Shortest Paths in a Weighted Simplicial Complex* (`arXiv:2506.12921v1`):

- `DijkstraState`, `DijkstraState.init`, `relaxUnvisited`, `DijkstraStep`, and `DijkstraTrace`:
  line-by-line relational semantics of Algorithm 1 supporting arbitrary tie-breaking among
  unvisited `(d - 1)`-simplices minimizing `t(σ₁)`.
- `DijkstraInv` and `algorithm_correct` (Theorem 1, `main.tex:769`): every terminating execution of
  Algorithm 1 computes `t(σ) = d_w(σ₀, σ)` for every `σ ∈ X_{d-1}` under nonnegative weights.
- `runDijkstra` and `runDijkstra_correct`: a concrete deterministic recursive execution of
  Algorithm 1 proved to realize a valid `DijkstraTrace` and return `d_w(σ₀, σ)`.
- Operation-count bounds on any terminating execution:
  - `DijkstraTrace.length_le_card`: at most `n = |X_{d-1}|` extract-min iterations.
  - `relaxationCount_le` and `strictDecreaseKeyCount_le`: at most `Nat.choose (d + 1) 2 * m`
    inner-loop relaxations and strict decrease-key updates, where `m = |X^d|`.
  - `strictDecreaseKeys_exceeds_m_counterexample`: on a single weighted `2`-simplex (`d = 2`,
    `m = 1`), every execution of Algorithm 1 performs `2 > m` strict decrease-key updates (and
    `3 = Nat.choose 3 2` neighbor relaxations), clarifying the prose "up to `m` decrease-key
    operations" while showing the sharp bound is `Nat.choose (d + 1) 2 * m` (`O_d(m)`).
-/

public section

namespace Papers.arxiv_2506_12921

section AlgorithmSemantics

variable {ι : Type*} [DecidableEq ι]

/-- The state of Algorithm 1: the set `visited` of
finalized `(d - 1)`-simplices and the current tentative distance map `dist`. -/
@[ext]
structure DijkstraState (K : AbstractSimplicialComplex ι) (d : ℕ) where
  /-- The set `S` of visited (finalized) `(d - 1)`-simplices. -/
  visited : Finset (SimplexOfDim K (d - 1))
  /-- The current tentative distance function `t : X_{d-1} → WithTop ℝ`. -/
  dist : SimplexOfDim K (d - 1) → WithTop ℝ

/-- Initialization (Lines 1–3 of Algorithm 1): `t(σ₀) = 0`, `t(σ) = ∞` for `σ ≠ σ₀`, and all
`(d - 1)`-simplices unvisited (`visited = ∅`). -/
def DijkstraState.init (K : AbstractSimplicialComplex ι) (d : ℕ)
    (σ₀ : SimplexOfDim K (d - 1)) : DijkstraState K d where
  visited := ∅
  dist σ := if σ = σ₀ then (0 : ℝ) else ⊤

/-- Initial tentative distance at the source `σ₀` is `0`. -/
@[simp]
theorem DijkstraState.init_dist_self (K : AbstractSimplicialComplex ι) (d : ℕ)
    (σ₀ : SimplexOfDim K (d - 1)) :
    (DijkstraState.init K d σ₀).dist σ₀ = (0 : ℝ) := by
  simp [DijkstraState.init]

/-- Initial tentative distance away from the source `σ₀` is `⊤`. -/
@[simp]
theorem DijkstraState.init_dist_of_ne (K : AbstractSimplicialComplex ι) (d : ℕ)
    {σ₀ σ : SimplexOfDim K (d - 1)} (h : σ ≠ σ₀) :
    (DijkstraState.init K d σ₀).dist σ = ⊤ := by
  simp [DijkstraState.init, h]

/-- Initially no `(d - 1)`-simplex is visited. -/
@[simp]
theorem DijkstraState.init_visited (K : AbstractSimplicialComplex ι) (d : ℕ)
    (σ₀ : SimplexOfDim K (d - 1)) :
    (DijkstraState.init K d σ₀).visited = ∅ := by
  rfl

/-- Relaxation of all unvisited neighbors of `σ₁` (Lines 6–7 of Algorithm 1): for each unvisited
neighbor `σ₂` of `σ₁`, updates `t(σ₂) ← min(t(σ₂), t(σ₁) + w(σ₁ ∪ σ₂))`. -/
noncomputable def relaxUnvisited {d : ℕ} (W : WeightedDComplex ι d)
    (S : Finset (SimplexOfDim W.complex (d - 1)))
    (t : SimplexOfDim W.complex (d - 1) → WithTop ℝ)
    (σ₁ : SimplexOfDim W.complex (d - 1)) :
    SimplexOfDim W.complex (d - 1) → WithTop ℝ :=
  fun σ₂ =>
    let _ := Classical.propDecidable (σ₂ ∉ S ∧ IsNeighbor W.complex d σ₁ σ₂)
    if h : σ₂ ∉ S ∧ IsNeighbor W.complex d σ₁ σ₂ then
      min (t σ₂) (t σ₁ + (W.weight h.2.toDSimplex : ℝ))
    else
      t σ₂

/-- Relaxation leaves already-visited `(d - 1)`-simplices unchanged. -/
theorem relaxUnvisited_of_mem_visited {d : ℕ} (W : WeightedDComplex ι d)
    {S : Finset (SimplexOfDim W.complex (d - 1))}
    {t : SimplexOfDim W.complex (d - 1) → WithTop ℝ}
    {σ₁ σ₂ : SimplexOfDim W.complex (d - 1)} (hmem : σ₂ ∈ S) :
    relaxUnvisited W S t σ₁ σ₂ = t σ₂ := by
  change (let _ := Classical.propDecidable (σ₂ ∉ S ∧ IsNeighbor W.complex d σ₁ σ₂);
    if h : σ₂ ∉ S ∧ IsNeighbor W.complex d σ₁ σ₂ then
      min (t σ₂) (t σ₁ + (W.weight h.2.toDSimplex : ℝ))
    else t σ₂) = t σ₂
  split_ifs with h
  · exact absurd hmem h.1
  · rfl

/-- Relaxation leaves non-neighbors of `σ₁` unchanged. -/
theorem relaxUnvisited_of_not_neighbor {d : ℕ} (W : WeightedDComplex ι d)
    {S : Finset (SimplexOfDim W.complex (d - 1))}
    {t : SimplexOfDim W.complex (d - 1) → WithTop ℝ}
    {σ₁ σ₂ : SimplexOfDim W.complex (d - 1)} (hnot : ¬ IsNeighbor W.complex d σ₁ σ₂) :
    relaxUnvisited W S t σ₁ σ₂ = t σ₂ := by
  change (let _ := Classical.propDecidable (σ₂ ∉ S ∧ IsNeighbor W.complex d σ₁ σ₂);
    if h : σ₂ ∉ S ∧ IsNeighbor W.complex d σ₁ σ₂ then
      min (t σ₂) (t σ₁ + (W.weight h.2.toDSimplex : ℝ))
    else t σ₂) = t σ₂
  split_ifs with h
  · exact absurd h.2 hnot
  · rfl

/-- Relaxation at an unvisited neighbor `σ₂` of `σ₁` equals `min (t σ₂) (t σ₁ + w(σ₁ ∪ σ₂))`. -/
theorem relaxUnvisited_of_unvisited_neighbor {d : ℕ} (W : WeightedDComplex ι d)
    {S : Finset (SimplexOfDim W.complex (d - 1))}
    {t : SimplexOfDim W.complex (d - 1) → WithTop ℝ}
    {σ₁ σ₂ : SimplexOfDim W.complex (d - 1)} (hnot : σ₂ ∉ S)
    (hnb : IsNeighbor W.complex d σ₁ σ₂) :
    relaxUnvisited W S t σ₁ σ₂ = min (t σ₂) (t σ₁ + (W.weight hnb.toDSimplex : ℝ)) := by
  unfold relaxUnvisited
  split_ifs with h
  · rfl
  · exact absurd ⟨hnot, hnb⟩ h

/-- Relaxation never changes `σ₁` itself when `1 ≤ d` (since `σ₁` is not its own neighbor). -/
theorem relaxUnvisited_self {d : ℕ} (W : WeightedDComplex ι d) (hd : 1 ≤ d)
    (S : Finset (SimplexOfDim W.complex (d - 1)))
    (t : SimplexOfDim W.complex (d - 1) → WithTop ℝ)
    (σ₁ : SimplexOfDim W.complex (d - 1)) :
    relaxUnvisited W S t σ₁ σ₁ = t σ₁ :=
  relaxUnvisited_of_not_neighbor W (isNeighbor_irrefl hd σ₁)

/-- Relaxation never increases any tentative distance. -/
theorem relaxUnvisited_le {d : ℕ} (W : WeightedDComplex ι d)
    (S : Finset (SimplexOfDim W.complex (d - 1)))
    (t : SimplexOfDim W.complex (d - 1) → WithTop ℝ)
    (σ₁ σ₂ : SimplexOfDim W.complex (d - 1)) :
    relaxUnvisited W S t σ₁ σ₂ ≤ t σ₂ := by
  change (let _ := Classical.propDecidable (σ₂ ∉ S ∧ IsNeighbor W.complex d σ₁ σ₂);
    if h : σ₂ ∉ S ∧ IsNeighbor W.complex d σ₁ σ₂ then
      min (t σ₂) (t σ₁ + (W.weight h.2.toDSimplex : ℝ))
    else t σ₂) ≤ t σ₂
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- Successor state after extracting `σ₁` in Algorithm 1: marks `σ₁` as visited and relaxes all
of its unvisited neighbors. -/
noncomputable def stepState {d : ℕ} (W : WeightedDComplex ι d)
    (s : DijkstraState W.complex d) (σ₁ : SimplexOfDim W.complex (d - 1)) :
    DijkstraState W.complex d :=
  ⟨insert σ₁ s.visited, relaxUnvisited W s.visited s.dist σ₁⟩

/-- The visited set of `stepState W s σ₁` is `insert σ₁ s.visited`. -/
@[simp]
theorem stepState_visited {d : ℕ} (W : WeightedDComplex ι d)
    (s : DijkstraState W.complex d) (σ₁ : SimplexOfDim W.complex (d - 1)) :
    (stepState W s σ₁).visited = insert σ₁ s.visited := by rfl

/-- The tentative distance map of `stepState W s σ₁` is `relaxUnvisited W s.visited s.dist σ₁`. -/
@[simp]
theorem stepState_dist {d : ℕ} (W : WeightedDComplex ι d)
    (s : DijkstraState W.complex d) (σ₁ : SimplexOfDim W.complex (d - 1)) :
    (stepState W s σ₁).dist = relaxUnvisited W s.visited s.dist σ₁ := by rfl

/-- One iteration of the `while` loop in Algorithm 1 (Lines 4–8): select an unvisited `σ₁` with
finite minimal tentative distance `t(σ₁)`, relax all unvisited neighbors of `σ₁`, and mark `σ₁`
as visited. -/
structure DijkstraStep {d : ℕ} (W : WeightedDComplex ι d)
    (s s' : DijkstraState W.complex d) (σ₁ : SimplexOfDim W.complex (d - 1)) : Prop where
  /-- `σ₁` is currently unvisited. -/
  not_visited : σ₁ ∉ s.visited
  /-- `σ₁` has finite tentative distance (`t(σ₁) < ∞`). -/
  dist_lt_top : s.dist σ₁ < ⊤
  /-- `σ₁` minimizes `t` among all unvisited `(d - 1)`-simplices. -/
  is_min : ∀ σ, σ ∉ s.visited → s.dist σ₁ ≤ s.dist σ
  /-- The successor state marks `σ₁` visited and relaxes its unvisited neighbors. -/
  next_eq : s' = stepState W s σ₁

/-- Termination condition of the `while` loop in Algorithm 1 (Line 4): every unvisited
`(d - 1)`-simplex has tentative distance `∞`. -/
def DijkstraState.IsTerminal {K : AbstractSimplicialComplex ι} {d : ℕ}
    (s : DijkstraState K d) : Prop :=
  ∀ σ, σ ∉ s.visited → s.dist σ = ⊤

/-- A complete terminating execution trace of Algorithm 1 from state `s` to terminal state `sFinal`,
recording the sequence of extracted `(d - 1)`-simplices. -/
inductive DijkstraTrace {d : ℕ} (W : WeightedDComplex ι d) :
    DijkstraState W.complex d → DijkstraState W.complex d →
    List (SimplexOfDim W.complex (d - 1)) → Prop
  /-- The `while` loop terminates once every unvisited `(d - 1)`-simplex has distance `∞`. -/
  | done {s} (h : s.IsTerminal) : DijkstraTrace W s s []
  /-- One iteration extracting `σ₁` followed by a terminating suffix trace. -/
  | step {s s' s'' σ₁ rest} (hstep : DijkstraStep W s s' σ₁)
      (htrace : DijkstraTrace W s' s'' rest) :
      DijkstraTrace W s s'' (σ₁ :: rest)

end AlgorithmSemantics

section CorrectnessProof

variable {ι : Type*} [DecidableEq ι]

/-- The loop invariant of Algorithm 1 (Section 3, proof of Theorem 1, `main.tex:769–789` of
`arXiv:2506.12921v1`): `t(σ₀) = 0`, tentative distances upper-bound true weighted distances,
visited simplices hold exact shortest `d`-path distances, and every neighbor pair from visited to
unvisited is relaxed. -/
structure DijkstraInv [Finite ι] {d : ℕ} (W : WeightedDComplex ι d) (hd : 1 ≤ d)
    (σ₀ : SimplexOfDim W.complex (d - 1)) (s : DijkstraState W.complex d) : Prop where
  /-- The source `(d - 1)`-simplex has tentative distance `0`. -/
  source : s.dist σ₀ = (0 : ℝ)
  /-- Tentative distances bound true weighted distances from above. -/
  dist_le : ∀ σ, weightedDist W hd σ₀ σ ≤ s.dist σ
  /-- Tentative distances are exact on all visited `(d - 1)`-simplices. -/
  eq_of_visited : ∀ σ ∈ s.visited, s.dist σ = weightedDist W hd σ₀ σ
  /-- Every neighbor relation from a visited simplex to an unvisited simplex is relaxed. -/
  relaxed : ∀ σ₁ ∈ s.visited, ∀ σ₂ ∉ s.visited, ∀ h : IsNeighbor W.complex d σ₁ σ₂,
    s.dist σ₂ ≤ s.dist σ₁ + (W.weight h.toDSimplex : ℝ)

/-- Cut lemma: for any walk from an unvisited simplex `u` to the source `σ₀`, some unvisited
simplex `x` has tentative distance at most the walk weight. -/
private theorem dijkstraInv_cut [Finite ι] {d : ℕ} {W : WeightedDComplex ι d} (hw : W.NonnegWeight)
    {hd : 1 ≤ d} {σ₀ : SimplexOfDim W.complex (d - 1)} {s : DijkstraState W.complex d}
    (hinv : DijkstraInv W hd σ₀ s) {u : SimplexOfDim W.complex (d - 1)}
    (q : (neighborGraph W.complex d hd).Walk u σ₀) (hu : u ∉ s.visited) :
    ∃ x, x ∉ s.visited ∧ s.dist x ≤ (walkWeight W hd q : ℝ) := by
  suffices hgen : ∀ {u v : SimplexOfDim W.complex (d - 1)}
      (q : (neighborGraph W.complex d hd).Walk u v),
      v = σ₀ → u ∉ s.visited → ∃ x, x ∉ s.visited ∧ s.dist x ≤ (walkWeight W hd q : ℝ) from
    hgen q rfl hu
  intro u v q hv hu
  induction q with
  | nil =>
    subst hv
    exact ⟨_, hu, by rw [hinv.source, walkWeight_nil]⟩
  | @cons a b w hab q' ih =>
    subst hv
    by_cases hb : b ∈ s.visited
    · refine ⟨a, hu, ?_⟩
      have hba : IsNeighbor W.complex d b a := isNeighbor_symm (neighborGraph_adj.mp hab)
      have hrel := hinv.relaxed b hb a hu hba
      have hbeq := hinv.eq_of_visited b hb
      have hdw : weightedDist W hd w b ≤ (walkWeight W hd q'.reverse : ℝ) :=
        weightedDist_le_walk hw q'.reverse
      have hwrev : walkWeight W hd q'.reverse = walkWeight W hd q' := walkWeight_reverse W hd q'
      have hsym : hba.toDSimplex = (neighborGraph_adj.mp hab).toDSimplex :=
        IsNeighbor.toDSimplex_symm (neighborGraph_adj.mp hab)
      calc
        s.dist a ≤ s.dist b + (W.weight hba.toDSimplex : ℝ) := hrel
        _ = weightedDist W hd w b + (W.weight (neighborGraph_adj.mp hab).toDSimplex : ℝ) := by
          rw [hbeq, hsym]
        _ ≤ (walkWeight W hd q' : ℝ) + (W.weight (neighborGraph_adj.mp hab).toDSimplex : ℝ) := by
          rw [← hwrev]
          exact add_le_add_left hdw _
        _ = (walkWeight W hd (.cons hab q') : ℝ) := by
          rw [walkWeight_cons, WithTop.coe_add, add_comm]
    · obtain ⟨x, hx, hxq⟩ := ih rfl hb
      refine ⟨x, hx, hxq.trans ?_⟩
      rw [walkWeight_cons]
      exact WithTop.coe_le_coe.mpr
        (by linarith [hw.weight_nonneg (neighborGraph_adj.mp hab).toDSimplex])

/-- The initial state satisfies the Dijkstra loop invariant. -/
theorem dijkstraInv_init [Finite ι] {d : ℕ} {W : WeightedDComplex ι d} (hw : W.NonnegWeight)
    {hd : 1 ≤ d} (σ₀ : SimplexOfDim W.complex (d - 1)) :
    DijkstraInv W hd σ₀ (DijkstraState.init W.complex d σ₀) where
  source := DijkstraState.init_dist_self W.complex d σ₀
  dist_le σ := by
    by_cases h : σ = σ₀
    · subst h
      simp only [DijkstraState.init_dist_self, weightedDist_self hw, WithTop.coe_zero, le_refl]
    · simp only [DijkstraState.init_dist_of_ne W.complex d h, le_top]
  eq_of_visited σ hmem := by simp at hmem
  relaxed σ₁ hmem := by simp at hmem

/-- **Inductive step of Algorithm 1**: visiting an unvisited `(d - 1)`-simplex `σ₁` with minimal
finite tentative distance and relaxing its unvisited neighbors preserves `DijkstraInv`. -/
theorem dijkstraInv_step [Finite ι] {d : ℕ} {W : WeightedDComplex ι d} (hw : W.NonnegWeight)
    {hd : 1 ≤ d} {σ₀ : SimplexOfDim W.complex (d - 1)} {s s' : DijkstraState W.complex d}
    {σ₁ : SimplexOfDim W.complex (d - 1)} (hinv : DijkstraInv W hd σ₀ s)
    (hstep : DijkstraStep W s s' σ₁) :
    DijkstraInv W hd σ₀ s' := by
  have hexact : s.dist σ₁ = weightedDist W hd σ₀ σ₁ := by
    refine le_antisymm ?_ (hinv.dist_le σ₁)
    have hfin : weightedDist W hd σ₀ σ₁ < ⊤ :=
      lt_of_le_of_lt (hinv.dist_le σ₁) hstep.dist_lt_top
    obtain ⟨p, hp⟩ := exists_shortest_dPath hfin
    obtain ⟨x, hx, hxp⟩ := dijkstraInv_cut hw hinv p.1.reverse hstep.not_visited
    rw [walkWeight_reverse, hp] at hxp
    exact (hstep.is_min x hx).trans hxp
  rw [hstep.next_eq]
  have hlower : ∀ σ, weightedDist W hd σ₀ σ ≤ relaxUnvisited W s.visited s.dist σ₁ σ := by
    intro σ
    by_cases hmem : σ ∈ s.visited
    · rw [relaxUnvisited_of_mem_visited W hmem]
      exact hinv.dist_le σ
    · by_cases hnb : IsNeighbor W.complex d σ₁ σ
      · rw [relaxUnvisited_of_unvisited_neighbor W hmem hnb]
        refine le_min (hinv.dist_le σ) ?_
        rw [hexact]
        exact weightedDist_le_add_neighbor hw hnb
      · rw [relaxUnvisited_of_not_neighbor W hnb]
        exact hinv.dist_le σ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stepState_dist]
    refine le_antisymm ((relaxUnvisited_le W s.visited s.dist σ₁ σ₀).trans hinv.source.le) ?_
    simpa only [weightedDist_self hw, WithTop.coe_zero] using hlower σ₀
  · intro σ
    rw [stepState_dist]
    exact hlower σ
  · intro σ hσ
    rw [stepState_visited] at hσ
    rw [stepState_dist]
    rcases Finset.mem_insert.mp hσ with rfl | hmem
    · rw [relaxUnvisited_self W hd, hexact]
    · rw [relaxUnvisited_of_mem_visited W hmem, hinv.eq_of_visited σ hmem]
  · intro a ha b hb hnb
    rw [stepState_visited] at ha hb
    rw [stepState_dist]
    have hb_not : b ∉ s.visited := fun h => hb (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · rw [relaxUnvisited_self W hd, relaxUnvisited_of_unvisited_neighbor W hb_not hnb]
      exact min_le_right _ _
    · rw [relaxUnvisited_of_mem_visited W hmem]
      exact (relaxUnvisited_le W s.visited s.dist σ₁ b).trans (hinv.relaxed a hmem b hb_not hnb)

/-- At a terminal state satisfying `DijkstraInv`, tentative distances equal true weighted
distances for every `(d - 1)`-simplex (both reachable and unreachable). -/
theorem dijkstraInv_eq_weightedDist_of_isTerminal [Finite ι] {d : ℕ} {W : WeightedDComplex ι d}
    (hw : W.NonnegWeight) {hd : 1 ≤ d} {σ₀ : SimplexOfDim W.complex (d - 1)}
    {s : DijkstraState W.complex d} (hinv : DijkstraInv W hd σ₀ s) (hterm : s.IsTerminal)
    (σ : SimplexOfDim W.complex (d - 1)) :
    s.dist σ = weightedDist W hd σ₀ σ := by
  by_cases hmem : σ ∈ s.visited
  · exact hinv.eq_of_visited σ hmem
  · rw [hterm σ hmem]
    symm
    by_contra hne
    have hfin : weightedDist W hd σ₀ σ < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨p, hp⟩ := exists_shortest_dPath hfin
    obtain ⟨x, hx, hxp⟩ := dijkstraInv_cut hw hinv p.1.reverse hmem
    rw [hterm x hx, walkWeight_reverse, hp] at hxp
    exact (not_le_of_gt hfin) hxp

/-- **Theorem 1 (`main.tex:769` of `arXiv:2506.12921v1`) — Arbitrary Tie-Breaking**:
Given a finite weighted `d`-complex `(X, w)` (`1 ≤ d`) with nonnegative weight function `w` and a
starting `(d - 1)`-simplex `σ₀`, every terminating execution of Algorithm 1 computes `t(σ) =
d_w(σ₀, σ)` for every `σ ∈ X_{d-1}`. -/
theorem algorithm_correct [Finite ι] {d : ℕ} {W : WeightedDComplex ι d} (hw : W.NonnegWeight)
    {hd : 1 ≤ d} {σ₀ : SimplexOfDim W.complex (d - 1)} {sFinal : DijkstraState W.complex d}
    {trace : List (SimplexOfDim W.complex (d - 1))}
    (htrace : DijkstraTrace W (DijkstraState.init W.complex d σ₀) sFinal trace)
    (σ : SimplexOfDim W.complex (d - 1)) :
    sFinal.dist σ = weightedDist W hd σ₀ σ := by
  suffices h : ∀ {s sEnd tr}, DijkstraTrace W s sEnd tr →
      DijkstraInv W hd σ₀ s → sEnd.dist σ = weightedDist W hd σ₀ σ from
    h htrace (dijkstraInv_init hw σ₀)
  intro s sEnd tr ht
  induction ht with
  | done hterm => intro hinv; exact dijkstraInv_eq_weightedDist_of_isTerminal hw hinv hterm σ
  | step hstep _ ih => intro hinv; exact ih (dijkstraInv_step hw hinv hstep)

end CorrectnessProof

section DeterministicImplementation

variable {ι : Type*} [DecidableEq ι]

/-- Bounded recursive execution of Algorithm 1's `while` loop: while an unvisited `(d - 1)`-simplex
with finite tentative distance exists, selects one minimizing `s.dist`, relaxes its unvisited
neighbors, marks it visited, and recurses. -/
noncomputable def dijkstraLoop [Finite ι] {d : ℕ} (W : WeightedDComplex ι d) :
    ℕ → DijkstraState W.complex d → DijkstraState W.complex d
  | 0, s => s
  | fuel + 1, s =>
    let _ : DecidablePred (fun σ : SimplexOfDim W.complex (d - 1) => s.dist σ < ⊤) :=
      fun _ => Classical.propDecidable _
    let unvis := (allSimplices W.complex (d - 1) \ s.visited).filter (fun σ => s.dist σ < ⊤)
    if hne : unvis.Nonempty then
      let σ₁ := (Finset.exists_min_image unvis s.dist hne).choose
      dijkstraLoop W fuel (stepState W s σ₁)
    else
      s

/-- Concrete execution of Algorithm 1 on a finite weighted
`d`-complex `W` starting from `σ₀`. -/
noncomputable def runDijkstra [Finite ι] {d : ℕ} (W : WeightedDComplex ι d)
    (σ₀ : SimplexOfDim W.complex (d - 1)) : DijkstraState W.complex d :=
  dijkstraLoop W (Nat.card (SimplexOfDim W.complex (d - 1)))
    (DijkstraState.init W.complex d σ₀)

private theorem exists_dijkstraTrace_dijkstraLoop [Finite ι] {d : ℕ} (W : WeightedDComplex ι d) :
    ∀ (fuel : ℕ) (s : DijkstraState W.complex d),
      (allSimplices W.complex (d - 1) \ s.visited).card ≤ fuel →
      ∃ trace, DijkstraTrace W s (dijkstraLoop W fuel s) trace := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hcard
    have hemp : allSimplices W.complex (d - 1) \ s.visited = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hterm : s.IsTerminal := by
      intro σ hnot
      have hmem : σ ∈ allSimplices W.complex (d - 1) \ s.visited :=
        Finset.mem_sdiff.mpr ⟨mem_allSimplices σ, hnot⟩
      rw [hemp] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    exact ⟨[], DijkstraTrace.done hterm⟩
  | succ fuel ih =>
    intro s hcard
    unfold dijkstraLoop
    dsimp only
    let _ : DecidablePred (fun σ : SimplexOfDim W.complex (d - 1) => s.dist σ < ⊤) :=
      fun _ => Classical.propDecidable _
    set unvis := (allSimplices W.complex (d - 1) \ s.visited).filter (fun σ => s.dist σ < ⊤)
    by_cases hne : unvis.Nonempty
    · simp only [unvis, hne, ↓reduceDIte]
      set σ₁ := (Finset.exists_min_image unvis s.dist hne).choose
      have hspec := (Finset.exists_min_image unvis s.dist hne).choose_spec
      have hσ₁_mem : σ₁ ∈ unvis := hspec.1
      have hσ₁_sdiff : σ₁ ∈ allSimplices W.complex (d - 1) \ s.visited :=
        (Finset.mem_filter.mp hσ₁_mem).1
      have hσ₁_not : σ₁ ∉ s.visited := (Finset.mem_sdiff.mp hσ₁_sdiff).2
      have hσ₁_fin : s.dist σ₁ < ⊤ := (Finset.mem_filter.mp hσ₁_mem).2
      have hσ₁_min : ∀ σ, σ ∉ s.visited → s.dist σ₁ ≤ s.dist σ := by
        intro σ hnot
        by_cases htop : s.dist σ = ⊤
        · rw [htop]; exact le_top
        · have hmem : σ ∈ unvis := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨mem_allSimplices σ, hnot⟩, lt_top_iff_ne_top.mpr htop⟩
          exact hspec.2 σ hmem
      have hstep : DijkstraStep W s (stepState W s σ₁) σ₁ := ⟨hσ₁_not, hσ₁_fin, hσ₁_min, rfl⟩
      have hcard' : (allSimplices W.complex (d - 1) \ (stepState W s σ₁).visited).card ≤ fuel := by
        rw [stepState_visited]
        have hssub : allSimplices W.complex (d - 1) \ insert σ₁ s.visited ⊂
            allSimplices W.complex (d - 1) \ s.visited := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => ?_⟩
          · intro x hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨hx1, fun h => hx2 (Finset.mem_insert_of_mem h)⟩
          · have h1 : σ₁ ∈ allSimplices W.complex (d - 1) \ insert σ₁ s.visited := heq ▸ hσ₁_sdiff
            exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_self _ _)
        have hlt := Finset.card_lt_card hssub
        omega
      obtain ⟨rest, hrest⟩ := ih (stepState W s σ₁) hcard'
      exact ⟨σ₁ :: rest, DijkstraTrace.step hstep hrest⟩
    · simp only [unvis, hne, ↓reduceDIte]
      have hterm : s.IsTerminal := by
        intro σ hnot
        by_contra htop
        have hmem : σ ∈ unvis := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨mem_allSimplices σ, hnot⟩, lt_top_iff_ne_top.mpr htop⟩
        exact hne ⟨σ, hmem⟩
      exact ⟨[], DijkstraTrace.done hterm⟩

/-- `runDijkstra W σ₀` realizes a valid terminating `DijkstraTrace` from `DijkstraState.init`. -/
theorem exists_dijkstraTrace_runDijkstra [Finite ι] {d : ℕ} (W : WeightedDComplex ι d)
    (σ₀ : SimplexOfDim W.complex (d - 1)) :
    ∃ trace, DijkstraTrace W (DijkstraState.init W.complex d σ₀) (runDijkstra W σ₀) trace := by
  refine exists_dijkstraTrace_dijkstraLoop W _ _ ?_
  simp only [DijkstraState.init_visited, Finset.sdiff_empty, card_allSimplices, le_refl]

/-- **Theorem 1 (`main.tex:769–771` of `arXiv:2506.12921v1`) — Concrete Execution**:
`runDijkstra W σ₀` computes `d_w(σ₀, σ)` for every `σ ∈ X_{d-1}` whenever `W` has nonnegative
weights and `1 ≤ d`. -/
theorem runDijkstra_correct [Finite ι] {d : ℕ} {W : WeightedDComplex ι d} (hw : W.NonnegWeight)
    {hd : 1 ≤ d} (σ₀ σ : SimplexOfDim W.complex (d - 1)) :
    (runDijkstra W σ₀).dist σ = weightedDist W hd σ₀ σ := by
  obtain ⟨trace, htrace⟩ := exists_dijkstraTrace_runDijkstra W σ₀
  exact algorithm_correct hw htrace σ

/-- The distance function returned by `runDijkstra` takes values in `[0, ∞]`, matching Line 9 of
Algorithm 1. -/
theorem runDijkstra_dist_nonneg [Finite ι] {d : ℕ} {W : WeightedDComplex ι d}
    (hw : W.NonnegWeight) {hd : 1 ≤ d} (σ₀ σ : SimplexOfDim W.complex (d - 1)) :
    (0 : WithTop ℝ) ≤ (runDijkstra W σ₀).dist σ := by
  rw [runDijkstra_correct hw (hd := hd) σ₀ σ]
  exact weightedDist_nonneg hw σ₀ σ

end DeterministicImplementation

section OperationCounts

variable {ι : Type*} [DecidableEq ι]

/-- Every simplex extracted during a `DijkstraTrace` was not in the initial `visited` set. -/
private theorem extracted_not_mem_visited {d : ℕ} {W : WeightedDComplex ι d}
    {s sFinal : DijkstraState W.complex d} {trace : List (SimplexOfDim W.complex (d - 1))}
    (htrace : DijkstraTrace W s sFinal trace) :
    ∀ σ ∈ trace, σ ∉ s.visited := by
  induction htrace with
  | done _ => intro _ h; cases h
  | @step s s' s'' σ₁ rest hstep _ ih =>
    intro σ hmem
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact hstep.not_visited
    · have hnot' := ih σ hrest
      rw [hstep.next_eq, stepState_visited] at hnot'
      exact fun h => hnot' (Finset.mem_insert_of_mem h)

/-- No `(d - 1)`-simplex is ever extracted twice during an execution of Algorithm 1. -/
theorem DijkstraTrace.extracted_nodup {d : ℕ} {W : WeightedDComplex ι d}
    {s sFinal : DijkstraState W.complex d} {trace : List (SimplexOfDim W.complex (d - 1))}
    (htrace : DijkstraTrace W s sFinal trace) :
    trace.Nodup := by
  induction htrace with
  | done _ => exact List.nodup_nil
  | @step s s' s'' σ₁ rest hstep hrest ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    have hnot := extracted_not_mem_visited hrest σ₁ hmem
    rw [hstep.next_eq, stepState_visited] at hnot
    exact hnot (Finset.mem_insert_self _ _)

/-- **Extract-min count bound** (Section 3, Complexity of `arXiv:2506.12921v1`): any execution of
Algorithm 1 performs at most `n = |X_{d-1}|` extract-min iterations. -/
theorem DijkstraTrace.length_le_card [Finite ι] {d : ℕ} {W : WeightedDComplex ι d}
    {s sFinal : DijkstraState W.complex d} {trace : List (SimplexOfDim W.complex (d - 1))}
    (htrace : DijkstraTrace W s sFinal trace) :
    trace.length ≤ Nat.card (SimplexOfDim W.complex (d - 1)) := by
  classical
  have hfin : Finite (SimplexOfDim W.complex (d - 1)) := finite_simplexOfDim W.complex (d - 1)
  cases nonempty_fintype (SimplexOfDim W.complex (d - 1))
  rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup htrace.extracted_nodup]
  exact Finset.card_le_univ _

/-- The number of inner `foreach`-loop iterations (unvisited neighbor relaxations) executed across
a sequence `trace` of extracted `(d - 1)`-simplices starting from state `s`. -/
noncomputable def relaxationCount [Finite ι] {d : ℕ} (W : WeightedDComplex ι d) :
    DijkstraState W.complex d → List (SimplexOfDim W.complex (d - 1)) → ℕ
  | _, [] => 0
  | s, σ₁ :: rest =>
    (neighborSet W.complex d σ₁ \ s.visited).card + relaxationCount W (stepState W s σ₁) rest

/-- `relaxationCount` on an empty trace is `0`. -/
@[simp]
theorem relaxationCount_nil [Finite ι] {d : ℕ} (W : WeightedDComplex ι d)
    (s : DijkstraState W.complex d) :
    relaxationCount W s [] = 0 := by rfl

/-- `relaxationCount` on a nonempty trace adds the number of unvisited neighbors of `σ₁`. -/
@[simp]
theorem relaxationCount_cons [Finite ι] {d : ℕ} (W : WeightedDComplex ι d)
    (s : DijkstraState W.complex d) (σ₁ : SimplexOfDim W.complex (d - 1))
    (rest : List (SimplexOfDim W.complex (d - 1))) :
    relaxationCount W s (σ₁ :: rest) =
      (neighborSet W.complex d σ₁ \ s.visited).card +
        relaxationCount W (stepState W s σ₁) rest := by rfl

/-- The number of strict decrease-key updates (`t(σ₁) + w(σ₁ ∪ σ₂) < t(σ₂)`) executed across a
sequence `trace` of extracted `(d - 1)`-simplices starting from state `s`. -/
noncomputable def strictDecreaseKeyCount [Finite ι] {d : ℕ} (W : WeightedDComplex ι d) :
    DijkstraState W.complex d → List (SimplexOfDim W.complex (d - 1)) → ℕ
  | _, [] => 0
  | s, σ₁ :: rest =>
    let _ : DecidablePred (fun σ₂ : SimplexOfDim W.complex (d - 1) =>
        ∃ h : IsNeighbor W.complex d σ₁ σ₂,
          s.dist σ₁ + (W.weight h.toDSimplex : ℝ) < s.dist σ₂) :=
      fun _ => Classical.propDecidable _
    ((neighborSet W.complex d σ₁ \ s.visited).filter (fun σ₂ =>
      ∃ h : IsNeighbor W.complex d σ₁ σ₂,
        s.dist σ₁ + (W.weight h.toDSimplex : ℝ) < s.dist σ₂)).card +
      strictDecreaseKeyCount W (stepState W s σ₁) rest

/-- `strictDecreaseKeyCount` on an empty trace is `0`. -/
@[simp]
theorem strictDecreaseKeyCount_nil [Finite ι] {d : ℕ} (W : WeightedDComplex ι d)
    (s : DijkstraState W.complex d) :
    strictDecreaseKeyCount W s [] = 0 := by rfl

/-- `strictDecreaseKeyCount` on a nonempty trace adds the strict decrease-key count at `σ₁`. -/
@[simp]
theorem strictDecreaseKeyCount_cons [Finite ι] {d : ℕ} (W : WeightedDComplex ι d)
    (s : DijkstraState W.complex d) (σ₁ : SimplexOfDim W.complex (d - 1))
    (rest : List (SimplexOfDim W.complex (d - 1))) :
    let _ : DecidablePred (fun σ₂ : SimplexOfDim W.complex (d - 1) =>
        ∃ h : IsNeighbor W.complex d σ₁ σ₂,
          s.dist σ₁ + (W.weight h.toDSimplex : ℝ) < s.dist σ₂) :=
      fun _ => Classical.propDecidable _
    strictDecreaseKeyCount W s (σ₁ :: rest) =
      ((neighborSet W.complex d σ₁ \ s.visited).filter (fun σ₂ =>
        ∃ h : IsNeighbor W.complex d σ₁ σ₂,
          s.dist σ₁ + (W.weight h.toDSimplex : ℝ) < s.dist σ₂)).card +
        strictDecreaseKeyCount W (stepState W s σ₁) rest := by
  rfl

/-- Every strict decrease-key update occurs inside an inner-loop neighbor relaxation. -/
theorem strictDecreaseKeyCount_le_relaxationCount [Finite ι] {d : ℕ} (W : WeightedDComplex ι d)
    (s : DijkstraState W.complex d) (trace : List (SimplexOfDim W.complex (d - 1))) :
    strictDecreaseKeyCount W s trace ≤ relaxationCount W s trace := by
  induction trace generalizing s with
  | nil => exact le_rfl
  | cons σ₁ rest ih =>
    simp only [strictDecreaseKeyCount_cons, relaxationCount_cons]
    refine Nat.add_le_add ?_ (ih (stepState W s σ₁))
    exact @Finset.card_filter_le _ _ _ (fun _ => Classical.propDecidable _)

/-- The set of unordered neighbor pairs (`Sym2` edges of `neighborGraph`) relaxed along `trace`. -/
private noncomputable def relaxedEdges [Finite ι] {d : ℕ} (W : WeightedDComplex ι d) :
    DijkstraState W.complex d → List (SimplexOfDim W.complex (d - 1)) →
      Finset (Sym2 (SimplexOfDim W.complex (d - 1)))
  | _, [] => ∅
  | s, σ₁ :: rest =>
    ((neighborSet W.complex d σ₁ \ s.visited).image (fun σ₂ => s(σ₁, σ₂))) ∪
      relaxedEdges W (stepState W s σ₁) rest

private theorem relaxedEdges_disjoint_visited [Finite ι] {d : ℕ} (W : WeightedDComplex ι d) :
    ∀ {s sFinal : DijkstraState W.complex d} {trace : List (SimplexOfDim W.complex (d - 1))},
      DijkstraTrace W s sFinal trace →
      ∀ e ∈ relaxedEdges W s trace, ∀ v ∈ s.visited, v ∉ e := by
  intro s sFinal trace htrace
  induction htrace with
  | done _ => intro _ he; exact absurd he (Finset.notMem_empty _)
  | @step s s' s'' σ₁ rest hstep hrest ih =>
    intro e he v hv
    rw [relaxedEdges] at he
    rcases Finset.mem_union.mp he with hnow | hlater
    · obtain ⟨σ₂, hσ₂, rfl⟩ := Finset.mem_image.mp hnow
      have hσ₂_not : σ₂ ∉ s.visited := (Finset.mem_sdiff.mp hσ₂).2
      intro hv_in
      rcases Sym2.mem_iff.mp hv_in with rfl | rfl
      · exact hstep.not_visited hv
      · exact hσ₂_not hv
    · rw [← hstep.next_eq] at hlater
      have hv' : v ∈ s'.visited := by
        rw [hstep.next_eq, stepState_visited]
        exact Finset.mem_insert_of_mem hv
      exact ih e hlater v hv'

private theorem card_relaxedEdges_eq_relaxationCount [Finite ι] {d : ℕ} (W : WeightedDComplex ι d)
    {s sFinal : DijkstraState W.complex d} {trace : List (SimplexOfDim W.complex (d - 1))}
    (htrace : DijkstraTrace W s sFinal trace) :
    (relaxedEdges W s trace).card = relaxationCount W s trace := by
  induction htrace with
  | done _ => rfl
  | @step s s' s'' σ₁ rest hstep hrest ih =>
    simp only [relaxedEdges, relaxationCount_cons]
    have hdisj : Disjoint
        ((neighborSet W.complex d σ₁ \ s.visited).image (fun σ₂ => s(σ₁, σ₂)))
        (relaxedEdges W (stepState W s σ₁) rest) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨σ₂, _, rfl⟩ := Finset.mem_image.mp he1
      rw [← hstep.next_eq] at he2
      have hσ₁_in' : σ₁ ∈ s'.visited := by
        rw [hstep.next_eq, stepState_visited]
        exact Finset.mem_insert_self _ _
      exact relaxedEdges_disjoint_visited W hrest _ he2 σ₁ hσ₁_in' (Sym2.mem_mk_left _ _)
    rw [Finset.card_union_of_disjoint hdisj, ← hstep.next_eq, ih]
    congr 1
    refine Finset.card_image_of_injective _ ?_
    intro a b hab
    have h := Sym2.eq_iff.mp hab
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1

private theorem relaxedEdges_subset_edgeFinset [Finite ι] {d : ℕ} (hd : 1 ≤ d)
    {W : WeightedDComplex ι d} [Fintype (SimplexOfDim W.complex (d - 1))]
    [DecidableRel (neighborGraph W.complex d hd).Adj]
    {s sFinal : DijkstraState W.complex d} {trace : List (SimplexOfDim W.complex (d - 1))}
    (htrace : DijkstraTrace W s sFinal trace) :
    relaxedEdges W s trace ⊆ (neighborGraph W.complex d hd).edgeFinset := by
  induction htrace with
  | done _ => exact Finset.empty_subset _
  | @step s s' s'' σ₁ rest hstep _ ih =>
    intro e he
    rw [relaxedEdges] at he
    rcases Finset.mem_union.mp he with hnow | hlater
    · obtain ⟨σ₂, hσ₂, rfl⟩ := Finset.mem_image.mp hnow
      have hnb : IsNeighbor W.complex d σ₁ σ₂ := mem_neighborSet.mp (Finset.mem_sdiff.mp hσ₂).1
      rw [SimpleGraph.mem_edgeFinset]
      exact neighborGraph_adj.mpr hnb
    · rw [← hstep.next_eq] at hlater
      exact ih hlater

/-- **Sharp inner-loop relaxation bound**: across any execution of Algorithm 1 on a finite
weighted `d`-complex (`1 ≤ d`), each unordered neighbor pair `{σ₁, σ₂}` is relaxed at most once,
so the total number of inner-loop relaxations is at most `Nat.choose (d + 1) 2 * |X^d|`. -/
theorem relaxationCount_le [Finite ι] {d : ℕ} (hd : 1 ≤ d) {W : WeightedDComplex ι d}
    {s sFinal : DijkstraState W.complex d} {trace : List (SimplexOfDim W.complex (d - 1))}
    (htrace : DijkstraTrace W s sFinal trace) :
    relaxationCount W s trace ≤ Nat.choose (d + 1) 2 * Nat.card (SimplexOfDim W.complex d) := by
  classical
  have hfin : Finite (SimplexOfDim W.complex (d - 1)) := finite_simplexOfDim W.complex (d - 1)
  cases nonempty_fintype (SimplexOfDim W.complex (d - 1))
  rw [← card_relaxedEdges_eq_relaxationCount W htrace, ← card_neighborGraph_edgeFinset W.complex hd]
  exact Finset.card_le_card (relaxedEdges_subset_edgeFinset hd htrace)

/-- **Sharp decrease-key bound**: across any execution of Algorithm 1 on a finite weighted
`d`-complex (`1 ≤ d`), the total number of strict decrease-key updates is at most
`Nat.choose (d + 1) 2 * |X^d|`. -/
theorem strictDecreaseKeyCount_le [Finite ι] {d : ℕ} (hd : 1 ≤ d) {W : WeightedDComplex ι d}
    {s sFinal : DijkstraState W.complex d} {trace : List (SimplexOfDim W.complex (d - 1))}
    (htrace : DijkstraTrace W s sFinal trace) :
    strictDecreaseKeyCount W s trace ≤
      Nat.choose (d + 1) 2 * Nat.card (SimplexOfDim W.complex d) :=
  (strictDecreaseKeyCount_le_relaxationCount W s trace).trans (relaxationCount_le hd htrace)

/-- **Counterexample to the literal "`≤ m` decrease-key operations" prose bound**
(Section 3, Complexity paragraph of `arXiv:2506.12921v1`, `main.tex:793`):
On the complete-skeleton `2`-complex on `3` vertices with a single unit-weight `2`-simplex
(`d = 2`, `m = |X^2| = 1`), every terminating execution of Algorithm 1 from a `1`-simplex `σ₀`
performs `2 > 1 = m` strict decrease-key updates and `3 = Nat.choose 3 2` inner-loop relaxations
(confirming that for general `d`, the sharp count is `Nat.choose (d + 1) 2 * m`, which remains
`O_d(m)` for fixed `d`). -/
theorem strictDecreaseKeys_exceeds_m_counterexample :
    ∃ (W : WeightedDComplex (Fin 3) 2) (σ₀ : SimplexOfDim W.complex (2 - 1)),
      IsCompleteSkeletonDComplex W.complex 2 ∧
      W.NonnegWeight ∧
      Nat.card (SimplexOfDim W.complex 2) = 1 ∧
      ∀ (sFinal : DijkstraState W.complex 2) (trace : List (SimplexOfDim W.complex (2 - 1))),
        DijkstraTrace W (DijkstraState.init W.complex 2 σ₀) sFinal trace →
        Nat.card (SimplexOfDim W.complex 2) <
          strictDecreaseKeyCount W (DijkstraState.init W.complex 2 σ₀) trace ∧
        strictDecreaseKeyCount W (DijkstraState.init W.complex 2 σ₀) trace = 2 ∧
        relaxationCount W (DijkstraState.init W.complex 2 σ₀) trace = 3 := by
  classical
  let Xd : Set (Finset (Fin 3)) := {Finset.univ}
  have hXd : ∀ τ ∈ Xd, τ.card = 2 + 1 := by
    intro τ hτ
    rw [Set.mem_singleton_iff.mp hτ]
    decide
  let K := completeSkeletonComplex 2 (by omega) Xd hXd
  let W : WeightedDComplex (Fin 3) 2 := ⟨K, fun _ => 1⟩
  let e01 : Finset (Fin 3) := {0, 1}
  let e02 : Finset (Fin 3) := {0, 2}
  let e12 : Finset (Fin 3) := {1, 2}
  have he01 : e01 ∈ K ∧ e01.card = 2 :=
    ⟨mem_completeSkeletonComplex.mpr (Or.inl ⟨by decide, by decide⟩), by decide⟩
  have he02 : e02 ∈ K ∧ e02.card = 2 :=
    ⟨mem_completeSkeletonComplex.mpr (Or.inl ⟨by decide, by decide⟩), by decide⟩
  have he12 : e12 ∈ K ∧ e12.card = 2 :=
    ⟨mem_completeSkeletonComplex.mpr (Or.inl ⟨by decide, by decide⟩), by decide⟩
  let σ01 : SimplexOfDim K (2 - 1) := ⟨e01, he01⟩
  let σ02 : SimplexOfDim K (2 - 1) := ⟨e02, he02⟩
  let σ12 : SimplexOfDim K (2 - 1) := ⟨e12, he12⟩
  have hcard2 : Nat.card (SimplexOfDim K 2) = 1 := by
    rw [← card_kSimplices]
    have hset : kSimplices K 2 = {Finset.univ} := by
      ext τ
      rw [mem_kSimplices_completeSkeletonComplex (by omega) Xd hXd, Finset.mem_singleton,
        Set.mem_singleton_iff]
    rw [hset, Finset.card_singleton]
  have hnb_01_02 : IsNeighbor K 2 σ01 σ02 := by
    rw [isNeighbor_iff]
    have hunion : e01 ∪ e02 = Finset.univ := by decide
    exact ⟨mem_completeSkeletonComplex.mpr (Or.inr (by simpa [Xd] using hunion)),
      by rw [hunion]; decide⟩
  have hnb_01_12 : IsNeighbor K 2 σ01 σ12 := by
    rw [isNeighbor_iff]
    have hunion : e01 ∪ e12 = Finset.univ := by decide
    exact ⟨mem_completeSkeletonComplex.mpr (Or.inr (by simpa [Xd] using hunion)),
      by rw [hunion]; decide⟩
  have hnb_02_12 : IsNeighbor K 2 σ02 σ12 := by
    rw [isNeighbor_iff]
    have hunion : e02 ∪ e12 = Finset.univ := by decide
    exact ⟨mem_completeSkeletonComplex.mpr (Or.inr (by simpa [Xd] using hunion)),
      by rw [hunion]; decide⟩
  have hcard2_cases :
      ∀ s : Finset (Fin 3), s.card = 2 → s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} := by
    decide
  have hall_pred : ∀ σ : SimplexOfDim K (2 - 1), σ = σ01 ∨ σ = σ02 ∨ σ = σ12 := by
    intro σ
    rcases hcard2_cases σ.1 σ.2.2 with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have hne0102 : σ01 ≠ σ02 := fun h =>
    absurd (congrArg Subtype.val h) (show ({0, 1} : Finset (Fin 3)) ≠ {0, 2} by decide)
  have hne0112 : σ01 ≠ σ12 := fun h =>
    absurd (congrArg Subtype.val h) (show ({0, 1} : Finset (Fin 3)) ≠ {1, 2} by decide)
  have hne0212 : σ02 ≠ σ12 := fun h =>
    absurd (congrArg Subtype.val h) (show ({0, 2} : Finset (Fin 3)) ≠ {1, 2} by decide)
  have hnn : W.NonnegWeight := WeightedDComplex.nonnegWeight_iff.mpr fun _ => by norm_num [W]
  refine ⟨W, σ01, isCompleteSkeletonDComplex_completeSkeletonComplex (by omega) Xd hXd,
    hnn, hcard2, ?_⟩
  intro sFinal trace htrace
  cases htrace with
  | done hterm =>
    have h := hterm σ01 (by simp [DijkstraState.init])
    simp [DijkstraState.init] at h
  | @step _ s1 _ x1 rest1 hstep1 htrace1 =>
    have hx1 : x1 = σ01 := by
      by_contra hne
      have htop := DijkstraState.init_dist_of_ne K 2 hne
      exact (lt_irrefl ⊤) (htop ▸ hstep1.dist_lt_top)
    subst hx1
    have hnb_set01 : neighborSet K 2 σ01 = {σ02, σ12} := by
      ext σ
      rw [mem_neighborSet, Finset.mem_insert, Finset.mem_singleton]
      rcases hall_pred σ with rfl | rfl | rfl
      · exact ⟨fun h => absurd h (isNeighbor_irrefl (by omega) σ01),
          fun h => h.elim (fun h => absurd h hne0102) (fun h => absurd h hne0112)⟩
      · exact ⟨fun _ => Or.inl rfl, fun _ => hnb_01_02⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ => hnb_01_12⟩
    have hs1_eq : s1 = stepState W (DijkstraState.init K 2 σ01) σ01 := hstep1.next_eq
    have hs1_vis : s1.visited = {σ01} := by rw [hs1_eq, stepState_visited]; rfl
    have hs1_d02 : s1.dist σ02 = (1 : ℝ) := by
      rw [hs1_eq, stepState_dist,
        relaxUnvisited_of_unvisited_neighbor W (by simp) hnb_01_02,
        DijkstraState.init_dist_of_ne K 2 hne0102.symm, DijkstraState.init_dist_self]
      change min ⊤ ((0 : WithTop ℝ) + (1 : ℝ)) = (1 : ℝ)
      rw [zero_add, min_eq_right le_top]
    have hs1_d12 : s1.dist σ12 = (1 : ℝ) := by
      rw [hs1_eq, stepState_dist,
        relaxUnvisited_of_unvisited_neighbor W (by simp) hnb_01_12,
        DijkstraState.init_dist_of_ne K 2 hne0112.symm, DijkstraState.init_dist_self]
      change min ⊤ ((0 : WithTop ℝ) + (1 : ℝ)) = (1 : ℝ)
      rw [zero_add, min_eq_right le_top]
    have hrel1 : (neighborSet K 2 σ01 \ (DijkstraState.init K 2 σ01).visited).card = 2 := by
      rw [DijkstraState.init_visited, Finset.sdiff_empty, hnb_set01, Finset.card_pair hne0212]
    have hdec1 : ((neighborSet K 2 σ01 \ (DijkstraState.init K 2 σ01).visited).filter (fun σ₂ =>
        ∃ h : IsNeighbor K 2 σ01 σ₂,
          (DijkstraState.init K 2 σ01).dist σ01 + (W.weight h.toDSimplex : ℝ) <
            (DijkstraState.init K 2 σ01).dist σ₂)).card = 2 := by
      have heq : (neighborSet K 2 σ01 \ (DijkstraState.init K 2 σ01).visited).filter (fun σ₂ =>
          ∃ h : IsNeighbor K 2 σ01 σ₂,
            (DijkstraState.init K 2 σ01).dist σ01 + (W.weight h.toDSimplex : ℝ) <
              (DijkstraState.init K 2 σ01).dist σ₂) = {σ02, σ12} := by
        ext σ
        rw [Finset.mem_filter, DijkstraState.init_visited, Finset.sdiff_empty, hnb_set01,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl)
          · refine ⟨Or.inl rfl, hnb_01_02, ?_⟩
            rw [DijkstraState.init_dist_self, DijkstraState.init_dist_of_ne K 2 hne0102.symm]
            exact WithTop.coe_lt_top _
          · refine ⟨Or.inr rfl, hnb_01_12, ?_⟩
            rw [DijkstraState.init_dist_self, DijkstraState.init_dist_of_ne K 2 hne0112.symm]
            exact WithTop.coe_lt_top _
      rw [heq, Finset.card_pair hne0212]
    have hstep2_aux : ∀ (u v : SimplexOfDim K (2 - 1)),
        u ≠ σ01 → v ≠ σ01 → u ≠ v →
        (∀ σ : SimplexOfDim K (2 - 1), σ = σ01 ∨ σ = u ∨ σ = v) →
        IsNeighbor K 2 u v →
        s1.dist u = (1 : ℝ) → s1.dist v = (1 : ℝ) →
        ∀ (s2 : DijkstraState K 2) (rest2 : List (SimplexOfDim K (2 - 1))),
          DijkstraStep W s1 s2 u → DijkstraTrace W s2 sFinal rest2 →
          strictDecreaseKeyCount W s1 (u :: rest2) = 0 ∧
          relaxationCount W s1 (u :: rest2) = 1 := by
      intro u v hu01 hv01 huv hall_uv hnb_uv hdu hdv s2 rest2 hstep2 htrace2
      have hsdiff_u : neighborSet K 2 u \ s1.visited = {v} := by
        ext σ
        rw [Finset.mem_sdiff, mem_neighborSet, hs1_vis, Finset.mem_singleton, Finset.mem_singleton]
        rcases hall_uv σ with rfl | rfl | rfl
        · exact ⟨fun h => absurd rfl h.2, fun h => absurd h.symm hv01⟩
        · exact ⟨fun h => absurd h.1 (isNeighbor_irrefl (by omega) σ), fun h => absurd h huv⟩
        · exact ⟨fun _ => rfl, fun _ => ⟨hnb_uv, hv01⟩⟩
      have hrel2 : (neighborSet K 2 u \ s1.visited).card = 1 := by
        rw [hsdiff_u, Finset.card_singleton]
      have hdec2 : ((neighborSet K 2 u \ s1.visited).filter (fun σ₂ =>
          ∃ h : IsNeighbor K 2 u σ₂,
            s1.dist u + (W.weight h.toDSimplex : ℝ) < s1.dist σ₂)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ hσ
        rw [hsdiff_u, Finset.mem_singleton] at hσ
        subst hσ
        rintro ⟨hnb, hlt⟩
        rw [hdu, hdv] at hlt
        change ((1 : ℝ) : WithTop ℝ) + ((1 : ℝ) : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ) at hlt
        rw [← WithTop.coe_add, WithTop.coe_lt_coe] at hlt
        linarith
      have hs2_eq : s2 = stepState W s1 u := hstep2.next_eq
      subst hs2_eq
      have hs2_vis : (stepState W s1 u).visited = {u, σ01} := by rw [stepState_visited, hs1_vis]
      have hs2_dv : (stepState W s1 u).dist v = (1 : ℝ) := by
        rw [stepState_dist,
          relaxUnvisited_of_unvisited_neighbor W
            (by rw [hs1_vis, Finset.mem_singleton]; exact hv01) hnb_uv,
          hdu, hdv]
        change min ((1 : ℝ) : WithTop ℝ) ((1 : ℝ) + (1 : ℝ)) = (1 : ℝ)
        rw [← WithTop.coe_add, min_eq_left (WithTop.coe_le_coe.mpr (by norm_num))]
      cases htrace2 with
      | done hterm2 =>
        have hv_not : v ∉ (stepState W s1 u).visited := by
          rw [hs2_vis, Finset.mem_insert, Finset.mem_singleton]
          exact not_or.mpr ⟨huv.symm, hv01⟩
        have hv_top := hterm2 v hv_not
        rw [hs2_dv] at hv_top
        exact absurd hv_top WithTop.coe_ne_top
      | @step _ s3 _ x3 rest3 hstep3 htrace3 =>
        have hx3 : x3 = v := by
          rcases hall_uv x3 with rfl | rfl | rfl
          · exact absurd (by rw [hs2_vis]; simp) hstep3.not_visited
          · exact absurd (by rw [hs2_vis]; simp) hstep3.not_visited
          · rfl
        subst hx3
        have hsdiff_v : neighborSet K 2 x3 \ (stepState W s1 u).visited = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro σ hσ
          obtain ⟨hnb, hnot⟩ := Finset.mem_sdiff.mp hσ
          rcases hall_uv σ with rfl | rfl | rfl
          · exact hnot (by rw [hs2_vis]; simp)
          · exact hnot (by rw [hs2_vis]; simp)
          · exact isNeighbor_irrefl (by omega) σ (mem_neighborSet.mp hnb)
        have hs3_all : ∀ σ : SimplexOfDim K (2 - 1), σ ∈ s3.visited := by
          intro σ
          rw [hstep3.next_eq, stepState_visited, hs2_vis]
          rcases hall_uv σ with rfl | rfl | rfl <;> simp
        cases htrace3 with
        | done _ =>
          rw [strictDecreaseKeyCount_cons, relaxationCount_cons,
            strictDecreaseKeyCount_cons, relaxationCount_cons, strictDecreaseKeyCount_nil,
            relaxationCount_nil, hsdiff_v, Finset.filter_empty, Finset.card_empty]
          refine ⟨?_, by omega⟩
          rw [add_zero, add_zero]
          convert hdec2
        | step hstep4 _ =>
          exact absurd (hs3_all _) hstep4.not_visited
    cases htrace1 with
    | done hterm1 =>
      have h02_top := hterm1 σ02 (by rw [hs1_vis, Finset.mem_singleton]; exact hne0102.symm)
      rw [hs1_d02] at h02_top
      exact absurd h02_top WithTop.coe_ne_top
    | @step _ s2 _ x2 rest2 hstep2 htrace2 =>
      rcases hall_pred x2 with rfl | rfl | rfl
      · exact absurd (by rw [hs1_vis]; simp) hstep2.not_visited
      · obtain ⟨hdec_tail, hrel_tail⟩ :=
          hstep2_aux σ02 σ12 hne0102.symm hne0112.symm hne0212 hall_pred hnb_02_12
            hs1_d02 hs1_d12 s2 rest2 hstep2 htrace2
        have hdec_tot :
            strictDecreaseKeyCount W (DijkstraState.init K 2 σ01) (σ01 :: σ02 :: rest2) = 2 := by
          rw [strictDecreaseKeyCount_cons, ← hs1_eq, hdec_tail, add_zero]
          convert hdec1
        have hrel_tot :
            relaxationCount W (DijkstraState.init K 2 σ01) (σ01 :: σ02 :: rest2) = 3 := by
          rw [relaxationCount_cons, ← hs1_eq, hrel_tail, hrel1]
        exact ⟨by rw [hcard2, hdec_tot]; omega, hdec_tot, hrel_tot⟩
      · have hall_sw : ∀ σ : SimplexOfDim K (2 - 1), σ = σ01 ∨ σ = σ12 ∨ σ = σ02 := fun σ => by
          rcases hall_pred σ with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
        obtain ⟨hdec_tail, hrel_tail⟩ :=
          hstep2_aux σ12 σ02 hne0112.symm hne0102.symm hne0212.symm hall_sw
            (isNeighbor_symm hnb_02_12) hs1_d12 hs1_d02 s2 rest2 hstep2 htrace2
        have hdec_tot :
            strictDecreaseKeyCount W (DijkstraState.init K 2 σ01) (σ01 :: σ12 :: rest2) = 2 := by
          rw [strictDecreaseKeyCount_cons, ← hs1_eq, hdec_tail, add_zero]
          convert hdec1
        have hrel_tot :
            relaxationCount W (DijkstraState.init K 2 σ01) (σ01 :: σ12 :: rest2) = 3 := by
          rw [relaxationCount_cons, ← hs1_eq, hrel_tail, hrel1]
        exact ⟨by rw [hcard2, hdec_tot]; omega, hdec_tot, hrel_tot⟩

end OperationCounts

end Papers.arxiv_2506_12921
