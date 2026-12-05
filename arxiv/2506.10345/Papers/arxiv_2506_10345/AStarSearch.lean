module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bär, Moe T. Wynn, Sander J. J.
   Leemans, "Technical Report with Proofs for A Full Picture in Conformance Checking:
   Efficiently Summarizing All Optimal Alignments", arXiv:2506.10345 (v1),
   https://arxiv.org/abs/2506.10345v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10345.Search
public import PaperLib.Optimization.Combinatorial.HeuristicSearch.AStar

/-!
# Explicit Finite-Quiver A* Instantiation of Algorithm 1 (Lemma 16)

This module instantiates the canonical finite-quiver A* algorithm `Quiver.astarRun` from
`PaperLib.Optimization.HeuristicSearch.AStar` directly on Algorithm 1's finite reachable search
space from `Papers.arxiv_2506_10345.Search`, proving Lemma 16 of
`arXiv:2506.10345v1` under standard Lean axioms:

1. **Finite reachable state space (`Alg1ReachableSet`, `finite_alg1ReachableSet`,
   `Alg1ReachableState`, `Alg1Vertex`, `instQuiverAlg1Vertex`, `alg1Start`, `alg1EdgeCost`)**:
   proves that the set of search states reachable from `initialSearchState σ` under
   `Alg1Transition N` is finite (using `prefix_length_le_skipLangPrefixMaxLen` and
   `mem_allowedSkipAlignMoves_of_prefix` from `SkipAlignments.lean`), packages it with a synthetic
   zero-cost goal sink `Alg1Vertex.goalSink` into a finite quiver `Alg1Vertex N σ`, and assigns
   each transition its exact Algorithm 1 step cost.
2. **Exact shortest-path correspondence (`shortestPathDist_alg1_state_eq`,
   `le_shortestPathDist_alg1_goalSink_iff`, `coe_cost_eq_shortestPathDist_goalSink_iff`)**:
   proves that `Quiver.shortestPathDist` from `alg1Start N σ` to every reachable state `.state v`
   equals `skipAlignCost N v.1.partialAlign`, and to `.goalSink` equals the minimum cost over all
   normal-form skip alignments of `σ` on `N`.
3. **A* correctness and completeness (`alg1AStarAlignments`,
   `alg1AStarAlignments_eq_optimalNormalFormSkipAlignments`,
   `alg1AStarAlignments_zeroHeuristic_eq_optimalNormalFormSkipAlignments`,
   `alg1AStarAlignments_eq_extendedAStarSearch`)**:
   proves via `Quiver.astarRun_card_eq_shortestPathDist` that for **any** finite consistent
   heuristic `h : Alg1Vertex N σ → WithTop ℕ` (in particular, the zero heuristic
   `alg1ZeroHeuristic N σ`), the goal states settled at optimal cost by `Quiver.astarRun` coincide
   with `{δ | IsOptimalNormalFormSkipAlignment N σ δ}`.

## Main declarations
* `Papers.arxiv_2506_10345.Alg1ReachableSet`,
  `Papers.arxiv_2506_10345.finite_alg1ReachableSet`,
  `Papers.arxiv_2506_10345.Alg1Vertex`,
  `Papers.arxiv_2506_10345.alg1EdgeCost`,
  `Papers.arxiv_2506_10345.alg1Start`.
* `Papers.arxiv_2506_10345.shortestPathDist_alg1_state_eq`,
  `Papers.arxiv_2506_10345.alg1AStarAlignments`,
  `Papers.arxiv_2506_10345.alg1AStarAlignments_eq_optimalNormalFormSkipAlignments`,
  `Papers.arxiv_2506_10345.alg1AStarAlignments_zeroHeuristic_eq_optimalNormalFormSkipAlignments`.
-/

public section

namespace Papers.arxiv_2506_10345

open PaperLib

universe u
variable {A : Type u}

/-! ### 1. Finite Reachable State Space and Algorithm 1 Search Quiver -/

/-- The set of search states reachable from `initialSearchState σ` under `Alg1Transition N`. -/
def Alg1ReachableSet (N : SBWFNet A) (σ : Trace A) : Set (SearchState A) :=
  {s | ∃ c, SearchPath N (initialSearchState σ) s c}

/-- Definitional expansion of `Alg1ReachableSet`. -/
theorem alg1ReachableSet_def (N : SBWFNet A) (σ : Trace A) :
    Alg1ReachableSet N σ = {s | ∃ c, SearchPath N (initialSearchState σ) s c} := by rfl

@[simp, grind =] theorem mem_alg1ReachableSet_iff {N : SBWFNet A} {σ : Trace A}
    {s : SearchState A} :
    s ∈ Alg1ReachableSet N σ ↔ ∃ c, SearchPath N (initialSearchState σ) s c := Iff.rfl

/-- The initial search state belongs to `Alg1ReachableSet N σ`. -/
theorem initialSearchState_mem_alg1ReachableSet (N : SBWFNet A) (σ : Trace A) :
    initialSearchState σ ∈ Alg1ReachableSet N σ :=
  ⟨0, .refl (initialSearchState σ)⟩

/-- `Alg1ReachableSet N σ` is closed under `Alg1Transition N`. -/
theorem Alg1Transition.mem_alg1ReachableSet {N : SBWFNet A} {σ : Trace A}
    {s₁ s₂ : SearchState A} {c : ℕ}
    (hs₁ : s₁ ∈ Alg1ReachableSet N σ) (htrans : Alg1Transition N s₁ s₂ c) :
    s₂ ∈ Alg1ReachableSet N σ := by
  rcases hs₁ with ⟨c₀, hpath⟩
  exact ⟨c₀ + c, hpath.trans (.step htrans (.refl s₂))⟩

private lemma canExtendToNormalForm_initial (N : SBWFNet A) (σ : Trace A) :
    CanExtendToNormalForm N (initialSearchState σ).partialAlign := by
  rw [initialSearchState_partialAlign]
  exact canExtendToNormalForm_nil N

/-- Every state in `Alg1ReachableSet N σ` satisfies `CanExtendToNormalForm N`. -/
theorem canExtendToNormalForm_of_mem_alg1ReachableSet {N : SBWFNet A} {σ : Trace A}
    {s : SearchState A} (hs : s ∈ Alg1ReachableSet N σ) :
    CanExtendToNormalForm N s.partialAlign := by
  rcases hs with ⟨_, hpath⟩
  exact (hpath.invariants (canExtendToNormalForm_initial N σ)).2.1

/-- **Finiteness of Algorithm 1's reachable search space**: for any SBWF-net `N` and trace `σ`,
only finitely many `SearchState`s are reachable from `initialSearchState σ`. -/
theorem finite_alg1ReachableSet (N : SBWFNet A) (σ : Trace A) :
    (Alg1ReachableSet N σ).Finite := by
  let B := σ.length + skipLangPrefixMaxLen N σ.length
  let pairs := (listsUpToLength (allowedSkipAlignMoves N σ) B).product
    (listsUpToLength σ σ.length)
  have hprod : Set.Finite {p | p ∈ pairs} := pairs.finite_toSet
  let proj : SearchState A → List (SkipAlignMove A) × Trace A :=
    fun s ↦ (s.partialAlign, s.remainingTrace)
  have hinj : Function.Injective proj := by
    intro s₁ s₂ h
    cases s₁; cases s₂
    simp only [proj, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  refine (hprod.preimage (hinj.injOn)).subset ?_
  intro s hs
  rcases hs with ⟨_, hpath⟩
  rcases hpath.invariants (canExtendToNormalForm_initial N σ) with ⟨_, hcan, htrace, _⟩
  have hlog0 : logProj ([] : List (SkipAlignMove A)) = [] := rfl
  simp only [initialSearchState_partialAlign, initialSearchState_remainingTrace,
    hlog0, List.nil_append] at htrace
  rcases canExtendToNormalForm_iff.mp hcan with ⟨suffix, hskip, _⟩
  have hpref : modelProj s.partialAlign <+: modelProj (s.partialAlign ++ suffix) := by
    rw [modelProj_append]
    exact List.prefix_append _ _
  have hloglen : (logProj s.partialAlign).length ≤ σ.length := by
    have := congrArg List.length htrace
    rw [List.length_append] at this
    omega
  have hremlen : s.remainingTrace.length ≤ σ.length := by
    have := congrArg List.length htrace
    rw [List.length_append] at this
    omega
  rcases length_and_syncCount_le_of_proj s.partialAlign with ⟨hlen, hsync⟩
  have hmodlen :
      (modelProj s.partialAlign).length ≤ skipLangPrefixMaxLen N σ.length :=
    (prefix_length_le_skipLangPrefixMaxLen hskip hpref).trans
      (skipLangPrefixMaxLen_mono N (hsync.trans hloglen))
  have hmem_align :
      s.partialAlign ∈ listsUpToLength (allowedSkipAlignMoves N σ) B := by
    refine mem_listsUpToLength (by omega) ?_
    intro m hm
    refine mem_allowedSkipAlignMoves_of_prefix ?_
      ⟨modelProj (s.partialAlign ++ suffix), hskip, hpref⟩ hm
    intro e he
    rw [← htrace]
    exact List.mem_append_left _ he
  have hmem_rem : s.remainingTrace ∈ listsUpToLength σ σ.length := by
    refine mem_listsUpToLength hremlen ?_
    intro e he
    rw [← htrace]
    exact List.mem_append_right _ he
  exact List.mem_product.mpr ⟨hmem_align, hmem_rem⟩

/-- Subtype of reachable Algorithm 1 search states for `(N, σ)`. -/
abbrev Alg1ReachableState (N : SBWFNet A) (σ : Trace A) :=
  {s : SearchState A // s ∈ Alg1ReachableSet N σ}

/-- Vertices of the finite Algorithm 1 search quiver: either a reachable search state `.state v`
or the synthetic goal sink `.goalSink` entered at zero cost from every goal state. -/
inductive Alg1Vertex (N : SBWFNet A) (σ : Trace A) : Type u where
  | state (v : Alg1ReachableState N σ)
  | goalSink

/-- The start vertex of the Algorithm 1 search quiver. -/
def alg1Start (N : SBWFNet A) (σ : Trace A) : Alg1Vertex N σ :=
  .state ⟨initialSearchState σ, initialSearchState_mem_alg1ReachableSet N σ⟩

/-- Definitional expansion of `alg1Start`. -/
theorem alg1Start_def (N : SBWFNet A) (σ : Trace A) :
    alg1Start N σ =
      .state ⟨initialSearchState σ, initialSearchState_mem_alg1ReachableSet N σ⟩ := by rfl

/-- Directed edge predicate of the Algorithm 1 search quiver. -/
def Alg1Edge (N : SBWFNet A) (σ : Trace A) : Alg1Vertex N σ → Alg1Vertex N σ → Prop
  | .state u, .state v => ∃ c, Alg1Transition N u.1 v.1 c
  | .state u, .goalSink => IsSearchGoal N u.1
  | .goalSink, _ => False

/-- Definitional characterization of edges between reachable states. -/
@[simp, grind =] theorem alg1Edge_state_state (N : SBWFNet A) (σ : Trace A)
    (u v : Alg1ReachableState N σ) :
    Alg1Edge N σ (.state u) (.state v) ↔ ∃ c, Alg1Transition N u.1 v.1 c := Iff.rfl

/-- Definitional characterization of edges into `goalSink`. -/
@[simp, grind =] theorem alg1Edge_state_goalSink (N : SBWFNet A) (σ : Trace A)
    (u : Alg1ReachableState N σ) :
    Alg1Edge N σ (.state u) .goalSink ↔ IsSearchGoal N u.1 := Iff.rfl

/-- `goalSink` has no outgoing edges. -/
@[simp, grind =] theorem alg1Edge_goalSink (N : SBWFNet A) (σ : Trace A)
    (b : Alg1Vertex N σ) :
    Alg1Edge N σ .goalSink b ↔ False := Iff.rfl

/-- Canonical `Quiver` instance on `Alg1Vertex N σ` with `PLift (Alg1Edge N σ a b)` arrows. -/
instance instQuiverAlg1Vertex (N : SBWFNet A) (σ : Trace A) : Quiver (Alg1Vertex N σ) where
  Hom a b := PLift (Alg1Edge N σ a b)

/-- `Alg1Vertex N σ` is finite. -/
instance instFiniteAlg1Vertex (N : SBWFNet A) (σ : Trace A) : Finite (Alg1Vertex N σ) := by
  have : Finite (Alg1ReachableState N σ) := (finite_alg1ReachableSet N σ).to_subtype
  have h1 : (Set.range (Alg1Vertex.state (N := N) (σ := σ))).Finite := Set.finite_range _
  have huniv : (Set.univ : Set (Alg1Vertex N σ)).Finite := by
    refine (h1.union (Set.finite_singleton .goalSink)).subset ?_
    intro x _
    cases x with
    | state v => exact Or.inl ⟨v, rfl⟩
    | goalSink => exact Or.inr rfl
  exact Set.finite_univ_iff.mp huniv

/-- Classical `Fintype` instance on `Alg1Vertex N σ`. -/
noncomputable instance instFintypeAlg1Vertex (N : SBWFNet A) (σ : Trace A) :
    Fintype (Alg1Vertex N σ) :=
  Fintype.ofFinite (Alg1Vertex N σ)

/-- Every hom-set of `Alg1Vertex N σ` is a subsingleton (`PLift Prop`). -/
instance instSubsingletonAlg1Hom (N : SBWFNet A) (σ : Trace A)
    (a b : Alg1Vertex N σ) : Subsingleton (a ⟶ b) :=
  ⟨fun x y ↦ by cases x; cases y; rfl⟩

/-- Classical `Fintype` instance on every hom-set of `Alg1Vertex N σ` (each is a subsingleton). -/
noncomputable instance instFintypeAlg1Hom (N : SBWFNet A) (σ : Trace A)
    (a b : Alg1Vertex N σ) : Fintype (a ⟶ b) :=
  Fintype.ofFinite (a ⟶ b)

/-- Exact edge cost function on `Alg1Vertex N σ`: each Algorithm 1 transition carries its step
cost `skipAlignCost N v.1.partialAlign - skipAlignCost N u.1.partialAlign`, and each goal-sink
transition carries cost `0`. -/
def alg1EdgeCost (N : SBWFNet A) (σ : Trace A) :
    ∀ {a b : Alg1Vertex N σ}, (a ⟶ b) → ℕ
  | .state u, .state v, _ =>
      skipAlignCost N v.1.partialAlign - skipAlignCost N u.1.partialAlign
  | .state _, .goalSink, _ => 0
  | .goalSink, _, e => False.elim e.down

/-- For any Algorithm 1 transition `Alg1Transition N u.1 v.1 c` between reachable states, the
quiver edge cost `alg1EdgeCost N σ e` equals `c`. -/
theorem alg1EdgeCost_eq_of_alg1Transition {N : SBWFNet A} {σ : Trace A}
    {u v : Alg1ReachableState N σ} {c : ℕ}
    (htrans : Alg1Transition N u.1 v.1 c)
    (e : Alg1Vertex.state u ⟶ Alg1Vertex.state v) :
    alg1EdgeCost N σ e = c := by
  have hcost := (htrans.invariants (canExtendToNormalForm_of_mem_alg1ReachableSet u.2)).1
  change skipAlignCost N v.1.partialAlign - skipAlignCost N u.1.partialAlign = c
  omega

/-- Every edge cost on `Alg1Vertex N σ` is nonnegative. -/
theorem alg1EdgeCost_nonneg (N : SBWFNet A) (σ : Trace A)
    ⦃a b : Alg1Vertex N σ⦄ (e : a ⟶ b) :
    0 ≤ alg1EdgeCost N σ e :=
  Nat.zero_le _

/-- Zero heuristic on `Alg1Vertex N σ`. -/
def alg1ZeroHeuristic (N : SBWFNet A) (σ : Trace A) : Alg1Vertex N σ → WithTop ℕ :=
  fun _ ↦ (0 : WithTop ℕ)

/-- Definitional expansion of `alg1ZeroHeuristic`. -/
@[simp, grind =] theorem alg1ZeroHeuristic_apply (N : SBWFNet A) (σ : Trace A)
    (v : Alg1Vertex N σ) :
    alg1ZeroHeuristic N σ v = (0 : WithTop ℕ) := by rfl

/-- The zero heuristic is consistent for `(alg1EdgeCost N σ, .goalSink)`. -/
theorem isConsistentHeuristic_alg1ZeroHeuristic (N : SBWFNet A) (σ : Trace A) :
    Quiver.IsConsistentHeuristic (alg1EdgeCost N σ) .goalSink (alg1ZeroHeuristic N σ) :=
  Quiver.isConsistentHeuristic_zero (alg1EdgeCost_nonneg N σ) .goalSink

/-! ### 2. Path Equivalence and Exact Shortest-Path Distances -/

private lemma quiverPath_of_searchPath {N : SBWFNet A} {σ : Trace A}
    {s₁ s₂ : SearchState A} {c : ℕ}
    (hs₁ : s₁ ∈ Alg1ReachableSet N σ) (hpath : SearchPath N s₁ s₂ c) :
    ∃ (hs₂ : s₂ ∈ Alg1ReachableSet N σ)
      (p : Quiver.Path (Alg1Vertex.state ⟨s₁, hs₁⟩) (Alg1Vertex.state ⟨s₂, hs₂⟩)),
      p.addWeight (alg1EdgeCost N σ) = c := by
  induction hpath with
  | refl s =>
    exact ⟨hs₁, .nil, Quiver.Path.addWeight_nil _ _⟩
  | @step s₁ s₂ s₃ c₁ c₂ htrans hrest ih =>
    have hs₂ : s₂ ∈ Alg1ReachableSet N σ := htrans.mem_alg1ReachableSet hs₁
    rcases ih hs₂ with ⟨hs₃, p, hp⟩
    let e : Alg1Vertex.state ⟨s₁, hs₁⟩ ⟶ Alg1Vertex.state ⟨s₂, hs₂⟩ := ⟨⟨c₁, htrans⟩⟩
    have he : alg1EdgeCost N σ e = c₁ := alg1EdgeCost_eq_of_alg1Transition htrans e
    refine ⟨hs₃, (Quiver.Path.nil.cons e).comp p, ?_⟩
    rw [Quiver.Path.addWeight_comp, Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil,
      Nat.zero_add, he, hp]

private lemma searchPath_of_quiverPath_state {N : SBWFNet A} {σ : Trace A}
    {u : Alg1ReachableState N σ} :
    ∀ {b : Alg1Vertex N σ} (p : Quiver.Path (Alg1Vertex.state u) b),
      (∀ v : Alg1ReachableState N σ, b = .state v →
        SearchPath N u.1 v.1 (p.addWeight (alg1EdgeCost N σ))) ∧
      (b = .goalSink →
        ∃ w : Alg1ReachableState N σ,
          SearchPath N u.1 w.1 (p.addWeight (alg1EdgeCost N σ)) ∧ IsSearchGoal N w.1) := by
  intro b p
  induction p with
  | nil =>
    refine ⟨fun v hv ↦ ?_, fun h ↦ by cases h⟩
    cases hv
    rw [Quiver.Path.addWeight_nil]
    exact .refl u.1
  | @cons y z p' e ih =>
    cases y with
    | goalSink =>
      exact False.elim e.down
    | state w =>
      have hp' := ih.1 w rfl
      cases z with
      | state v =>
        refine ⟨fun v' hv' ↦ ?_, fun h ↦ by cases h⟩
        cases hv'
        rcases e.down with ⟨c, htrans⟩
        have he : alg1EdgeCost N σ e = c := alg1EdgeCost_eq_of_alg1Transition htrans e
        rw [Quiver.Path.addWeight_cons, he]
        exact hp'.trans (.step htrans (.refl v.1))
      | goalSink =>
        refine ⟨(fun _ h ↦ by cases h), fun _ ↦ ?_⟩
        have hgoal : IsSearchGoal N w.1 := e.down
        have he : alg1EdgeCost N σ e = 0 := rfl
        refine ⟨w, ?_, hgoal⟩
        rw [Quiver.Path.addWeight_cons, he, Nat.add_zero]
        exact hp'

/-- Every quiver path from `alg1Start N σ` to `.state v` has total weight equal to
`skipAlignCost N v.1.partialAlign`. -/
theorem addWeight_quiverPath_state_eq {N : SBWFNet A} {σ : Trace A}
    (v : Alg1ReachableState N σ)
    (p : Quiver.Path (alg1Start N σ) (.state v)) :
    p.addWeight (alg1EdgeCost N σ) = skipAlignCost N v.1.partialAlign := by
  have hpath := (searchPath_of_quiverPath_state p).1 v rfl
  have hcost := (hpath.invariants (canExtendToNormalForm_initial N σ)).1
  simp only [initialSearchState_partialAlign, skipAlignCost_nil, Nat.zero_add] at hcost
  exact hcost.symm

/-- Every reachable state `.state v` has a quiver path from `alg1Start N σ`. -/
theorem nonempty_quiverPath_state (N : SBWFNet A) (σ : Trace A)
    (v : Alg1ReachableState N σ) :
    Nonempty (Quiver.Path (alg1Start N σ) (.state v)) := by
  rcases v.2 with ⟨c, hpath⟩
  rcases quiverPath_of_searchPath (initialSearchState_mem_alg1ReachableSet N σ) hpath with
    ⟨_, p, _⟩
  exact ⟨p⟩

/-- The shortest-path distance in `Alg1Vertex N σ` from `alg1Start N σ` to any reachable state
`.state v` is exactly `((skipAlignCost N v.1.partialAlign : ℕ) : WithTop ℕ)`. -/
theorem shortestPathDist_alg1_state_eq (N : SBWFNet A) (σ : Trace A)
    (v : Alg1ReachableState N σ) :
    Quiver.shortestPathDist (alg1EdgeCost N σ) (alg1Start N σ) (.state v) =
      ((skipAlignCost N v.1.partialAlign : ℕ) : WithTop ℕ) := by
  apply Quiver.shortestPathDist_eq_of_isGLB
  rcases nonempty_quiverPath_state N σ v with ⟨p₀⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    dsimp only
    rw [addWeight_quiverPath_state_eq v p]
    exact le_rfl
  · intro y hy
    have hmem : ((p₀.addWeight (alg1EdgeCost N σ) : ℕ) : WithTop ℕ) ∈
        Set.range fun p : Quiver.Path (alg1Start N σ) (.state v) ↦
          ((p.addWeight (alg1EdgeCost N σ) : ℕ) : WithTop ℕ) := ⟨p₀, rfl⟩
    have hle := hy hmem
    rwa [addWeight_quiverPath_state_eq v p₀] at hle

/-- Every normal-form skip alignment `δ` induces a quiver path from `alg1Start N σ` to `.goalSink`
of exact weight `skipAlignCost N δ`. -/
theorem exists_quiverPath_goalSink_of_isNormalFormSkipAlignment
    {N : SBWFNet A} {σ : Trace A} {δ : List (SkipAlignMove A)}
    (hδ : IsNormalFormSkipAlignment N σ δ) :
    ∃ p : Quiver.Path (alg1Start N σ) .goalSink,
      p.addWeight (alg1EdgeCost N σ) = skipAlignCost N δ := by
  rcases reachesGoalWithCost_iff.mp (reachesGoalWithCost_of_isNormalFormSkipAlignment hδ) with
    ⟨hpath, hgoal⟩
  rcases quiverPath_of_searchPath (initialSearchState_mem_alg1ReachableSet N σ) hpath with
    ⟨hs, p', hp'⟩
  let e : Alg1Vertex.state ⟨⟨δ, []⟩, hs⟩ ⟶ .goalSink := ⟨hgoal⟩
  have hwt : (p'.cons e).addWeight (alg1EdgeCost N σ) = skipAlignCost N δ := by
    rw [Quiver.Path.addWeight_cons, hp']
    rfl
  exact ⟨p'.cons e, hwt⟩

/-- Lower-bound characterization of `Quiver.shortestPathDist` to `.goalSink`: a cost `y` is at
most the shortest-path distance to `.goalSink` iff it is at most `skipAlignCost N δ` for every
normal-form skip alignment `δ`. -/
theorem le_shortestPathDist_alg1_goalSink_iff (N : SBWFNet A) (σ : Trace A)
    (y : WithTop ℕ) :
    y ≤ Quiver.shortestPathDist (alg1EdgeCost N σ) (alg1Start N σ) .goalSink ↔
      ∀ δ, IsNormalFormSkipAlignment N σ δ →
        y ≤ ((skipAlignCost N δ : ℕ) : WithTop ℕ) := by
  have hcons := Quiver.isConservativeWeight_of_nonneg (alg1EdgeCost_nonneg N σ)
  rw [hcons.le_shortestPathDist_iff]
  constructor
  · intro h δ hδ
    rcases exists_quiverPath_goalSink_of_isNormalFormSkipAlignment hδ with ⟨p, hp⟩
    rw [← hp]
    exact h p
  · intro h p
    rcases (searchPath_of_quiverPath_state p).2 rfl with ⟨w, hpath, hgoal⟩
    have hrem : w.1.remainingTrace = [] := (isSearchGoal_iff.mp hgoal).1
    have hreach : ReachesGoalWithCost N σ w.1.partialAlign (p.addWeight (alg1EdgeCost N σ)) := by
      have hw : w.1 = ⟨w.1.partialAlign, []⟩ := by
        cases hw1 : w.1 with
        | mk δ r =>
          simp only [hw1] at hrem
          subst hrem
          rfl
      rw [hw] at hpath hgoal
      exact reachesGoalWithCost_iff.mpr ⟨hpath, hgoal⟩
    rcases isNormalFormSkipAlignment_and_cost_of_reachesGoalWithCost hreach with ⟨hnf, hcost⟩
    rw [hcost]
    exact h w.1.partialAlign hnf

/-- For any normal-form skip alignment `δ`, its cost equals the shortest-path distance to
`.goalSink` if and only if `δ` is an optimal normal-form skip alignment. -/
theorem coe_cost_eq_shortestPathDist_goalSink_iff {N : SBWFNet A} {σ : Trace A}
    {δ : List (SkipAlignMove A)} (hδ : IsNormalFormSkipAlignment N σ δ) :
    ((skipAlignCost N δ : ℕ) : WithTop ℕ) =
        Quiver.shortestPathDist (alg1EdgeCost N σ) (alg1Start N σ) .goalSink ↔
      IsOptimalNormalFormSkipAlignment N σ δ := by
  have hcons := Quiver.isConservativeWeight_of_nonneg (alg1EdgeCost_nonneg N σ)
  rcases exists_quiverPath_goalSink_of_isNormalFormSkipAlignment hδ with ⟨p₀, hp₀⟩
  have hle_goal :
      Quiver.shortestPathDist (alg1EdgeCost N σ) (alg1Start N σ) .goalSink ≤
        ((skipAlignCost N δ : ℕ) : WithTop ℕ) := by
    rw [← hp₀]
    exact hcons.shortestPathDist_le_addWeight p₀
  rw [isOptimalNormalFormSkipAlignment_iff]
  constructor
  · intro heq
    refine ⟨hδ, fun δ' hδ' ↦ ?_⟩
    have hle : ((skipAlignCost N δ : ℕ) : WithTop ℕ) ≤
        ((skipAlignCost N δ' : ℕ) : WithTop ℕ) :=
      (le_shortestPathDist_alg1_goalSink_iff N σ _).mp (le_of_eq heq) δ' hδ'
    exact WithTop.coe_le_coe.mp hle
  · rintro ⟨_, hmin⟩
    apply le_antisymm _ hle_goal
    exact (le_shortestPathDist_alg1_goalSink_iff N σ _).mpr fun δ' hδ' ↦
      WithTop.coe_le_coe.mpr (hmin δ' hδ')

/-! ### 3. Correctness and Completeness of `Quiver.astarRun` (Lemma 16) -/

private lemma mem_closedSet_of_path_of_openSet_eq_empty
    {N : SBWFNet A} {σ : Trace A} {h : Alg1Vertex N σ → WithTop ℕ}
    {st : Quiver.AStarState (Alg1Vertex N σ) ℕ}
    (hinv : Quiver.IsAStarInvariant (alg1EdgeCost N σ) (alg1Start N σ) h st)
    (hh_fin : ∀ x, h x ≠ ⊤)
    (hemp : st.openSet = ∅) :
    ∀ {x : Alg1Vertex N σ}, Quiver.Path (alg1Start N σ) x → x ∈ st.closedSet := by
  have hinv' := hinv
  rw [PaperLib.Quiver.isAStarInvariant_def] at hinv'
  intro x p
  induction p with
  | nil =>
    rcases hinv'.2.2.2.1 with hclosed | ⟨hopen, _⟩
    · exact hclosed
    · simp [hemp] at hopen
  | @cons y z _ e ih =>
    by_contra hz
    have hgy_ne : st.g y ≠ ⊤ := hinv.g_ne_top_of_mem_closedSet ih
    have hle : st.g z ≤ st.g y + (alg1EdgeCost N σ e : WithTop ℕ) :=
      hinv'.2.2.2.2 ih (hh_fin y) hz e
    have hsum_ne : st.g y + (alg1EdgeCost N σ e : WithTop ℕ) ≠ ⊤ :=
      WithTop.add_ne_top.mpr ⟨hgy_ne, WithTop.coe_ne_top⟩
    have hgz_ne : st.g z ≠ ⊤ := ne_top_of_le_ne_top hsum_ne hle
    have hz_open : z ∈ st.openSet := (hinv'.2.2.1 z).mpr ⟨hz, hgz_ne⟩
    simp [hemp] at hz_open

/-- The set of skip alignments returned by running `Quiver.astarRun` on the finite Algorithm 1
search quiver `(Alg1Vertex N σ, alg1EdgeCost N σ)` with heuristic `h` for
`Fintype.card (Alg1Vertex N σ)` iterations: every goal state `v` settled in `closedSet` at the
optimal goal cost `st.g .goalSink`. -/
noncomputable def alg1AStarAlignments (N : SBWFNet A) (σ : Trace A)
    (h : Alg1Vertex N σ → WithTop ℕ) : Set (List (SkipAlignMove A)) :=
  let st := Quiver.astarRun (alg1EdgeCost N σ) (alg1Start N σ) h
    (Fintype.card (Alg1Vertex N σ))
  {δ | ∃ v : Alg1ReachableState N σ,
    v.1.partialAlign = δ ∧
    IsSearchGoal N v.1 ∧
    Alg1Vertex.state v ∈ st.closedSet ∧
    st.g (.state v) = st.g .goalSink}

/-- Definitional expansion of `alg1AStarAlignments`. -/
theorem alg1AStarAlignments_def (N : SBWFNet A) (σ : Trace A)
    (h : Alg1Vertex N σ → WithTop ℕ) :
    alg1AStarAlignments N σ h =
      let st := Quiver.astarRun (alg1EdgeCost N σ) (alg1Start N σ) h
        (Fintype.card (Alg1Vertex N σ))
      {δ | ∃ v : Alg1ReachableState N σ,
        v.1.partialAlign = δ ∧
        IsSearchGoal N v.1 ∧
        Alg1Vertex.state v ∈ st.closedSet ∧
        st.g (.state v) = st.g .goalSink} := by rfl

/-- **Lemma 16 — Explicit A* Correctness and Completeness**: for any SBWF-net
`N`, trace `σ`, and finite consistent heuristic `h : Alg1Vertex N σ → WithTop ℕ`, running
`Quiver.astarRun` on the finite Algorithm 1 search quiver returns precisely the set of all optimal
skip alignments in normal form for `σ` on `N`. -/
theorem alg1AStarAlignments_eq_optimalNormalFormSkipAlignments
    (N : SBWFNet A) (σ : Trace A) (h : Alg1Vertex N σ → WithTop ℕ)
    (hh : Quiver.IsConsistentHeuristic (alg1EdgeCost N σ) .goalSink h)
    (hh_fin : ∀ x, h x ≠ ⊤) :
    alg1AStarAlignments N σ h = {δ | IsOptimalNormalFormSkipAlignment N σ δ} := by
  let st := Quiver.astarRun (alg1EdgeCost N σ) (alg1Start N σ) h
    (Fintype.card (Alg1Vertex N σ))
  have hinv : Quiver.IsAStarInvariant (alg1EdgeCost N σ) (alg1Start N σ) h st :=
    Quiver.isAStarInvariant_astarRun (alg1EdgeCost_nonneg N σ) hh _
  have hconv :=
    Quiver.astarRun_card_eq_shortestPathDist (s := alg1Start N σ) (alg1EdgeCost_nonneg N σ) hh
  have hemp : st.openSet = ∅ := hconv.1
  have hgoal_dist :
      st.g .goalSink =
        Quiver.shortestPathDist (alg1EdgeCost N σ) (alg1Start N σ) .goalSink := hconv.2.1
  ext δ
  simp only [alg1AStarAlignments_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, rfl, hgoal, hv_closed, hv_eq⟩
    rcases v.2 with ⟨c, hpath⟩
    have hrem : v.1.remainingTrace = [] := (isSearchGoal_iff.mp hgoal).1
    have hreach : ReachesGoalWithCost N σ v.1.partialAlign c := by
      have hv1 : v.1 = ⟨v.1.partialAlign, []⟩ := by
        cases hmk : v.1 with
        | mk d r =>
          simp only [hmk] at hrem
          subst hrem
          rfl
      rw [hv1] at hpath hgoal
      exact reachesGoalWithCost_iff.mpr ⟨hpath, hgoal⟩
    rcases isNormalFormSkipAlignment_and_cost_of_reachesGoalWithCost hreach with ⟨hnf, _⟩
    have hv_dist :
        st.g (.state v) = ((skipAlignCost N v.1.partialAlign : ℕ) : WithTop ℕ) := by
      rw [hconv.2.2.2 (.state v) hv_closed (hh_fin (.state v)),
        shortestPathDist_alg1_state_eq N σ v]
    have hcost_eq :
        ((skipAlignCost N v.1.partialAlign : ℕ) : WithTop ℕ) =
          Quiver.shortestPathDist (alg1EdgeCost N σ) (alg1Start N σ) .goalSink := by
      rw [← hv_dist, hv_eq, hgoal_dist]
    exact (coe_cost_eq_shortestPathDist_goalSink_iff hnf).mp hcost_eq
  · intro hopt
    have hnf : IsNormalFormSkipAlignment N σ δ :=
      (isOptimalNormalFormSkipAlignment_iff.mp hopt).1
    rcases reachesGoalWithCost_iff.mp
        (reachesGoalWithCost_of_isNormalFormSkipAlignment hnf) with ⟨hpath, hgoal⟩
    let v : Alg1ReachableState N σ := ⟨⟨δ, []⟩, ⟨skipAlignCost N δ, hpath⟩⟩
    rcases nonempty_quiverPath_state N σ v with ⟨pv⟩
    have hv_closed : Alg1Vertex.state v ∈ st.closedSet :=
      mem_closedSet_of_path_of_openSet_eq_empty hinv hh_fin hemp pv
    have hv_dist : st.g (.state v) = ((skipAlignCost N δ : ℕ) : WithTop ℕ) := by
      rw [hconv.2.2.2 (.state v) hv_closed (hh_fin (.state v)),
        shortestPathDist_alg1_state_eq N σ v]
    have hcost_eq :
        ((skipAlignCost N δ : ℕ) : WithTop ℕ) =
          Quiver.shortestPathDist (alg1EdgeCost N σ) (alg1Start N σ) .goalSink :=
      (coe_cost_eq_shortestPathDist_goalSink_iff hnf).mpr hopt
    refine ⟨v, rfl, hgoal, hv_closed, ?_⟩
    rw [hv_dist, hcost_eq, hgoal_dist]

/-- Zero-heuristic (Dijkstra) instantiation of Lemma 16: `Quiver.astarRun` with
`alg1ZeroHeuristic N σ` returns the exact set of all optimal skip alignments in normal form. -/
theorem alg1AStarAlignments_zeroHeuristic_eq_optimalNormalFormSkipAlignments
    (N : SBWFNet A) (σ : Trace A) :
    alg1AStarAlignments N σ (alg1ZeroHeuristic N σ) =
      {δ | IsOptimalNormalFormSkipAlignment N σ δ} :=
  alg1AStarAlignments_eq_optimalNormalFormSkipAlignments N σ (alg1ZeroHeuristic N σ)
    (isConsistentHeuristic_alg1ZeroHeuristic N σ) (fun _ ↦ WithTop.coe_ne_top)

/-- For any finite consistent heuristic `h`, `alg1AStarAlignments N σ h` agrees with the
search-space specification `extendedAStarSearch N σ`. -/
theorem alg1AStarAlignments_eq_extendedAStarSearch
    (N : SBWFNet A) (σ : Trace A) (h : Alg1Vertex N σ → WithTop ℕ)
    (hh : Quiver.IsConsistentHeuristic (alg1EdgeCost N σ) .goalSink h)
    (hh_fin : ∀ x, h x ≠ ⊤) :
    alg1AStarAlignments N σ h = extendedAStarSearch N σ := by
  rw [alg1AStarAlignments_eq_optimalNormalFormSkipAlignments N σ h hh hh_fin,
    extendedAStarSearch_eq_optimalNormalFormSkipAlignments N σ]

end Papers.arxiv_2506_10345

end
