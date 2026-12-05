module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heman Shakeri, Torben Amtoft, Behnaz
   Moradi-Jamei, Nathan Albin, Pietro Poggi-Corradini, "A Fast Algorithm for Finding Minimum
   Weight Cycles in Mining Cyclic Graph Topologies", arXiv:2512.01049 (v1),
   https://arxiv.org/abs/2512.01049. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01049.LoopModulusApplication
public import PaperLib.Combinatorics.SpectralGraph.TricklingDown

/-!
# Sections 4.3–4.4: Algorithm 2 Graph Pruning Heuristic and Periodic Full-Graph Reset Guarantees

This module formalizes Sections 4.3–4.4 (`\label{subsec:pruning_heuristic}`, Algorithm 2
`\label{alg:loop_mod}`) of H. Shakeri,
T. Amtoft, B. Moradi-Jamei, N. Albin, and P. Poggi-Corradini, *A Fast Algorithm for Finding Minimum
Weight Cycles in Mining Cyclic Graph Topologies* (`arXiv:2512.01049v1`) on canonical
`SimpleGraph` and `SimpleGraph.bfsBallFinset` carriers: `bfsFromNodes`, `isPruningTooAggressive`,
`restrictToUniv`, `Algo2State`, `algo2SelectSearch`, `algo2UpdateAfterQP`, `IsAlgo2Step`,
`Algo2Run`, `IsAlgo2Step.L'_subset_L`, `Algo2Run.L'_subset`, `Algo2Run.L'_subset_L`,
`Algo2Run.kPrune_le`, `algo2_periodic_full_graph_search`,
`algo2_convergence_of_full_graph_no_violation`, `Algo2Run_convergence`, `twoTriangleBridgeGraph`,
`algo2_nonvacuity_witness`, `nonvacuity_algo2_periodic_full_graph_search`,
`nonvacuity_algo2_run_convergence`, and `algo2_literal_break_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2512_01049

open SimpleGraph

variable {V : Type*}

/-! ### 1. Canonical BFS Neighborhood Expansion and Aggressiveness Test -/

/-- **Algorithm 2, compiled Line 25 (`main.tex:637`, text ref Line 46)**:
$P_{\mathrm{dist}}$-hop BFS neighborhood $\bigcup_{v \in \mathrm{seeds}} B_G(v, P_{\mathrm{dist}})$
around newly added cycle vertices. -/
noncomputable def bfsFromNodes [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (seeds : Finset V) (pDist : ℕ) : Finset V :=
  seeds.biUnion fun v ↦ G.bfsBallFinset v pDist

/-- Membership characterization for `bfsFromNodes`. -/
@[simp]
theorem mem_bfsFromNodes_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (seeds : Finset V) (pDist : ℕ) (w : V) :
    w ∈ bfsFromNodes G seeds pDist ↔ ∃ v ∈ seeds, G.edist v w ≤ pDist := by
  simp only [bfsFromNodes, Finset.mem_biUnion, G.mem_bfsBallFinset_iff]

/-- The seed vertex set is always contained in `bfsFromNodes G seeds pDist`. -/
theorem subset_bfsFromNodes [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (seeds : Finset V) (pDist : ℕ) :
    seeds ⊆ bfsFromNodes G seeds pDist := fun v hv ↦
  (mem_bfsFromNodes_iff G seeds pDist v).mpr ⟨v, hv, by simp⟩

/-- At hop radius $0$, `bfsFromNodes G seeds 0` coincides with `seeds`. -/
@[simp]
theorem bfsFromNodes_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (seeds : Finset V) :
    bfsFromNodes G seeds 0 = seeds := by
  ext w; rw [mem_bfsFromNodes_iff]
  simp only [Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff, exists_eq_right]

/-- **Algorithm 2, compiled Line 26 (`main.tex:638`, text ref Line 48)**:
checks $|V_{\mathrm{keep}}| < 0.3 |V|$ in exact integer arithmetic as
$10 |V_{\mathrm{keep}}| < 3 |V|$. -/
def isPruningTooAggressive (V : Type*) [Fintype V] (V_keep : Finset V) : Bool :=
  decide (10 * V_keep.card < 3 * Fintype.card V)

/-- Equivalence between `isPruningTooAggressive` and $|V_{\mathrm{keep}}| < (3 / 10) |V|$. -/
theorem isPruningTooAggressive_iff (V : Type*) [Fintype V] (V_keep : Finset V) :
    isPruningTooAggressive V V_keep = true ↔
      (V_keep.card : ℝ) < (3 / 10 : ℝ) * (Fintype.card V : ℝ) := by
  rw [isPruningTooAggressive, decide_eq_true_eq, ← @Nat.cast_lt ℝ]
  push_cast
  constructor <;> intro h <;> linarith

/-! ### 2. Full-Graph Cycle Restriction (`Finset.univ` Correspondence) -/

/-- Restricts a simple cycle $\gamma$ in $G$ to the induced subgraph $G[\mathrm{Finset.univ}]$. -/
def restrictToUniv (G : SimpleGraph V) [Fintype V] (γ : SimpleCycle G) :
    SimpleCycle (G.induce ((Finset.univ : Finset V) : Set V)) :=
  let toUniv : G →g G.induce ((Finset.univ : Finset V) : Set V) :=
    ⟨fun v ↦ ⟨v, Finset.mem_univ v⟩, fun h ↦ h⟩
  ⟨γ.edges.map ⟨Sym2.map toUniv, Sym2.map.injective fun _ _ h ↦ congrArg Subtype.val h⟩, by
    obtain ⟨u, c, hc, hmem⟩ := γ.isSimpleCycleEdgeSet
    refine ⟨toUniv u, c.map toUniv, hc.map fun _ _ h ↦ congrArg Subtype.val h, fun e ↦ ?_⟩
    rw [Finset.mem_map, Function.Embedding.coeFn_mk, Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨e', he', rfl⟩; exact ⟨e', (hmem e').mp he', rfl⟩
    · rintro ⟨e', he', rfl⟩; exact ⟨e', (hmem e').mpr he', rfl⟩⟩

/-- Lifting a restricted cycle from $G[\mathrm{Finset.univ}]$ back to $G$ recovers $\gamma$. -/
@[simp]
theorem liftInducedCycle_restrictToUniv (G : SimpleGraph V) [Fintype V] (γ : SimpleCycle G) :
    liftInducedCycle G ((Finset.univ : Finset V) : Set V) (restrictToUniv G γ) = γ := by
  ext e; rw [liftInducedCycle_edges, Finset.mem_map]
  simp only [restrictToUniv, SimpleCycle.edges_mk, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; induction a using Sym2.ind with | _ u v => exact ha
  · intro he; refine ⟨_, ⟨e, he, rfl⟩, ?_⟩; induction e using Sym2.ind with | _ u v => rfl

/-! ### 3. Graph-Coupled Algorithm 2 State Machine, Periodic Reset, and Convergence -/

/-- State of Algorithm 2 at the start of an outer-loop iteration. -/
structure Algo2State (G : SimpleGraph V) [Fintype V] [DecidableEq V] where
  /-- Current working constraint set $L' \subseteq L$. -/
  L' : Set (SimpleCycle G)
  /-- Current edge density $\rho : \mathrm{Sym2}\ V \to \mathbb{R}$. -/
  ρ : Sym2 V → ℝ
  /-- Current pruned subgraph vertex set $V_{\mathrm{view}}$ (`Finset.univ` when unpruned). -/
  viewVerts : Finset V
  /-- Consecutive pruned searches since the last full-graph search ($k_{\mathrm{prune}}$). -/
  kPrune : ℕ
  /-- Cumulative number of QP solves performed ($k_{\mathrm{QP}}$). -/
  kQP : ℕ

/-- Search-view selection outcome of Algorithm 2, compiled Lines 11–14 (`main.tex:618–621`, text ref
Lines 19–26). -/
structure Algo2SearchSel (V : Type*) where
  /-- Whether the iteration searches a strictly pruned subgraph (`true`) or $G$ (`false`). -/
  usePruned : Bool
  /-- Vertex subset $V_{\mathrm{search}}$ of the search subgraph $G[V_{\mathrm{search}}]$. -/
  searchVerts : Finset V
  /-- Updated counter $k_{\mathrm{prune}}$ immediately after compiled Lines 11–14
  (`main.tex:618–621`). -/
  nextKPrune : ℕ
  /-- Updated view $V_{\mathrm{view}}$ immediately after compiled Lines 11–14
  (`main.tex:618–621`). -/
  nextViewVerts : Finset V

/-- **Algorithm 2, compiled Lines 11–14 (`main.tex:618–621`, text ref Lines 19–26)**: selects the
pruned view $G[V_{\mathrm{view}}]$ when
$P_{\mathrm{use}} \wedge k_{\mathrm{prune}} < P_{\mathrm{int}} \wedge V_{\mathrm{view}} \neq V$,
or resets to $G$. -/
def algo2SelectSearch (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (pUse : Bool) (pInt : ℕ) (st : Algo2State G) : Algo2SearchSel V :=
  if pUse && decide (st.kPrune < pInt) && decide (st.viewVerts ≠ Finset.univ) then
    { usePruned := true, searchVerts := st.viewVerts,
      nextKPrune := st.kPrune + 1, nextViewVerts := st.viewVerts }
  else
    { usePruned := false, searchVerts := Finset.univ,
      nextKPrune := 0, nextViewVerts := Finset.univ }

/-- **Algorithm 2, compiled Lines 24–27 (`main.tex:636–640`, text ref Lines 45–52)**: after
re-solving the QP, if
$P_{\mathrm{use}} \wedge k_{\mathrm{prune}} = 0$, computes $V_{\mathrm{keep}} =
\mathrm{BFSFromNodes}(G, V_{\mathrm{last}}, P_{\mathrm{dist}})$ and sets $(P_{\mathrm{int}}, V)$
if too aggressive or $(1, V_{\mathrm{keep}})$ otherwise. -/
noncomputable def algo2UpdateAfterQP (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (pUse : Bool) (pInt pDist : ℕ) (V_last : Finset V)
    (kPruneAfterSel : ℕ) (viewVertsAfterSel : Finset V) : ℕ × Finset V :=
  if pUse && decide (kPruneAfterSel = 0) then
    let V_keep := bfsFromNodes G V_last pDist
    if isPruningTooAggressive V V_keep then (pInt, Finset.univ) else (1, V_keep)
  else
    (kPruneAfterSel, viewVertsAfterSel)

/-- Whenever $k_{\mathrm{prune}} \ge P_{\mathrm{int}}$, `algo2SelectSearch` resets to $G$. -/
theorem algo2SelectSearch_reset_of_ge_interval (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (pUse : Bool) (pInt : ℕ) (st : Algo2State G) (hge : pInt ≤ st.kPrune) :
    algo2SelectSearch G pUse pInt st =
      { usePruned := false, searchVerts := Finset.univ,
        nextKPrune := 0, nextViewVerts := Finset.univ } := by
  rw [algo2SelectSearch]
  simp [decide_eq_false (Nat.not_lt.mpr hge)]

/-- After an overly aggressive prune sets `viewVerts = Finset.univ`, `algo2SelectSearch` resets
to a full-graph search (`usePruned = false`, `nextKPrune = 0`). -/
theorem algo2SelectSearch_after_tooAggressive (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (pUse : Bool) (pInt : ℕ) (st : Algo2State G) (hv : st.viewVerts = Finset.univ) :
    algo2SelectSearch G pUse pInt st =
      { usePruned := false, searchVerts := Finset.univ,
        nextKPrune := 0, nextViewVerts := Finset.univ } := by
  rw [algo2SelectSearch]
  simp [decide_eq_false (not_not.mpr hv)]

/-- Whenever `algo2SelectSearch` selects a pruned search (`usePruned = true`), $P_{\mathrm{use}} =
\mathrm{true}$, $k_{\mathrm{prune}} < P_{\mathrm{int}}$, $V_{\mathrm{view}} \neq V$,
$k_{\mathrm{prune}}$ increments by $1$, and $P_{\mathrm{int}} - k_{\mathrm{prune}}$ decreases
strictly. -/
theorem algo2SelectSearch_strict_countdown (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (pUse : Bool) (pInt : ℕ) (st : Algo2State G)
    (hpruned : (algo2SelectSearch G pUse pInt st).usePruned = true) :
    pUse = true ∧ st.kPrune < pInt ∧ st.viewVerts ≠ Finset.univ ∧
    (algo2SelectSearch G pUse pInt st).searchVerts = st.viewVerts ∧
    (algo2SelectSearch G pUse pInt st).nextKPrune = st.kPrune + 1 ∧
    (algo2SelectSearch G pUse pInt st).nextKPrune ≤ pInt ∧
    pInt - (algo2SelectSearch G pUse pInt st).nextKPrune < pInt - st.kPrune ∧
    (algo2SelectSearch G pUse pInt st).nextViewVerts = st.viewVerts := by
  by_cases hcond :
      (pUse && decide (st.kPrune < pInt) && decide (st.viewVerts ≠ Finset.univ)) = true
  · have hcond' := hcond
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hcond'
    rcases hcond' with ⟨⟨hp, hlt⟩, hne⟩
    rw [algo2SelectSearch, ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]; dsimp only
    exact ⟨hp, hlt, hne, rfl, rfl, by omega, by omega, rfl⟩
  · rw [algo2SelectSearch, ite_eq_right_iff.mpr fun h ↦ (hcond h).elim] at hpruned
    exact Bool.noConfusion hpruned

private lemma algo2SelectSearch_of_not_usePruned (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (pUse : Bool) (pInt : ℕ) (st : Algo2State G)
    (hfull : (algo2SelectSearch G pUse pInt st).usePruned = false) :
    algo2SelectSearch G pUse pInt st =
      { usePruned := false, searchVerts := Finset.univ,
        nextKPrune := 0, nextViewVerts := Finset.univ } := by
  by_cases hcond :
      (pUse && decide (st.kPrune < pInt) && decide (st.viewVerts ≠ Finset.univ)) = true
  · rw [algo2SelectSearch, ite_eq_left_iff.mpr fun h ↦ (h hcond).elim] at hfull
    exact Bool.noConfusion hfull
  · rw [algo2SelectSearch, ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]

/-- **One Outer-Loop Iteration of Algorithm 2 (`\label{alg:loop_mod}`, compiled Lines 11–27,
`main.tex:618–640`)**: selects $G_{\mathrm{search}}$, adds a batch `newSub` of
$\epsilon_{\mathrm{tol}}$-violated cycles lifting into $L \setminus L'$, and either re-solves
the QP (`newSub.Nonempty`) or advances $(k_{\mathrm{prune}}, V_{\mathrm{view}})$ when
`newSub = ∅` on a pruned view (`sel.usePruned = true`, Section 3.2 `main.tex:470`). -/
structure IsAlgo2Step (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (L : Set (SimpleCycle G)) (ε_tol : ℝ) (pUse : Bool) (pInt pDist : ℕ)
    (st st' : Algo2State G) : Prop where
  /-- Exact transition specification for one iteration of Algorithm 2. -/
  step_spec :
    let sel := algo2SelectSearch G pUse pInt st
    ∃ newSub : Finset (SimpleCycle (G.induce (sel.searchVerts : Set V))),
      (∀ γ_sub ∈ newSub,
        IsViolatedCycle (fun e ↦ st.ρ (e.map Subtype.val)) ε_tol γ_sub ∧
        liftInducedCycle G (sel.searchVerts : Set V) γ_sub ∈ L \ st.L') ∧
      st'.L' =
        st.L' ∪ ((newSub : Set _).image (liftInducedCycle G (sel.searchVerts : Set V))) ∧
      let V_last :=
        newSub.biUnion fun γ_sub ↦
          cycleFinset (liftInducedCycle G (sel.searchVerts : Set V) γ_sub)
      ((newSub.Nonempty ∧ IsModulusFeasible G st'.L' st'.ρ ∧
          modulusEnergy G st'.ρ = loopModulus2 G st'.L' ∧ st'.kQP = st.kQP + 1 ∧
          (st'.kPrune, st'.viewVerts) =
            algo2UpdateAfterQP G pUse pInt pDist V_last sel.nextKPrune sel.nextViewVerts) ∨
        (newSub = ∅ ∧ sel.usePruned = true ∧ st'.ρ = st.ρ ∧ st'.kQP = st.kQP ∧
          st'.kPrune = sel.nextKPrune ∧ st'.viewVerts = sel.nextViewVerts))

/-- Multi-step execution trace of Algorithm 2 indexed by step count $n : \mathbb{N}$. -/
inductive Algo2Run (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (L : Set (SimpleCycle G)) (ε_tol : ℝ) (pUse : Bool) (pInt pDist : ℕ) :
    ℕ → Algo2State G → Algo2State G → Prop
  | zero (st : Algo2State G) : Algo2Run G L ε_tol pUse pInt pDist 0 st st
  | succ {n : ℕ} {st₀ st₁ st₂ : Algo2State G}
      (hrun : Algo2Run G L ε_tol pUse pInt pDist n st₀ st₁)
      (hstep : IsAlgo2Step G L ε_tol pUse pInt pDist st₁ st₂) :
      Algo2Run G L ε_tol pUse pInt pDist (n + 1) st₀ st₂

/-- Across any `IsAlgo2Step`, the active constraint family grows monotonically. -/
theorem IsAlgo2Step.L'_subset {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {L : Set (SimpleCycle G)} {ε_tol : ℝ} {pUse : Bool} {pInt pDist : ℕ}
    {st st' : Algo2State G} (hstep : IsAlgo2Step G L ε_tol pUse pInt pDist st st') :
    st.L' ⊆ st'.L' := by
  obtain ⟨_, _, hL', _⟩ := hstep.step_spec; rw [hL']; exact Set.subset_union_left

/-- Across any `IsAlgo2Step`, every added cycle comes from $L$, preserving $L' \subseteq L$. -/
theorem IsAlgo2Step.L'_subset_L {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {L : Set (SimpleCycle G)} {ε_tol : ℝ} {pUse : Bool} {pInt pDist : ℕ}
    {st st' : Algo2State G} (hstep : IsAlgo2Step G L ε_tol pUse pInt pDist st st')
    (hsub : st.L' ⊆ L) :
    st'.L' ⊆ L := by
  obtain ⟨newSub, hnew, hL', _⟩ := hstep.step_spec
  rw [hL']
  refine Set.union_subset hsub ?_
  rintro _ ⟨γ_sub, hγ, rfl⟩
  exact (hnew γ_sub hγ).2.1

private lemma IsAlgo2Step.kPrune_eq_succ_of_usePruned {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {L : Set (SimpleCycle G)} {ε_tol : ℝ} {pUse : Bool}
    {pInt pDist : ℕ} {st st' : Algo2State G}
    (hstep : IsAlgo2Step G L ε_tol pUse pInt pDist st st')
    (hpruned : (algo2SelectSearch G pUse pInt st).usePruned = true) :
    st'.kPrune = st.kPrune + 1 := by
  have hnext := (algo2SelectSearch_strict_countdown G pUse pInt st hpruned).2.2.2.2.1
  obtain ⟨_, _, _, hbranch⟩ := hstep.step_spec
  rcases hbranch with ⟨_, _, _, _, hupd⟩ | ⟨_, _, _, _, hk, _⟩
  · have hk' : st'.kPrune = (algo2UpdateAfterQP G pUse pInt pDist _
        (algo2SelectSearch G pUse pInt st).nextKPrune
        (algo2SelectSearch G pUse pInt st).nextViewVerts).1 := congrArg Prod.fst hupd
    have hnz : (algo2SelectSearch G pUse pInt st).nextKPrune ≠ 0 := by omega
    simp only [algo2UpdateAfterQP, decide_eq_false hnz, Bool.and_false] at hk'
    exact hk'.trans hnext
  · exact hk.trans hnext

/-- **Boundedness of $k_{\mathrm{prune}}$**: whenever $1 \le P_{\mathrm{int}}$ and
$k_{\mathrm{prune}} \le P_{\mathrm{int}}$, every `IsAlgo2Step` preserves
$k'_{\mathrm{prune}} \le P_{\mathrm{int}}$. -/
theorem IsAlgo2Step.kPrune_le {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {L : Set (SimpleCycle G)} {ε_tol : ℝ} {pUse : Bool} {pInt pDist : ℕ}
    {st st' : Algo2State G} (hstep : IsAlgo2Step G L ε_tol pUse pInt pDist st st')
    (hpInt : 1 ≤ pInt) (hle : st.kPrune ≤ pInt) :
    st'.kPrune ≤ pInt := by
  cases hpruned : (algo2SelectSearch G pUse pInt st).usePruned
  · have hnext0 : (algo2SelectSearch G pUse pInt st).nextKPrune = 0 := by
      rw [algo2SelectSearch_of_not_usePruned G pUse pInt st hpruned]
    obtain ⟨_, _, _, hbranch⟩ := hstep.step_spec
    rcases hbranch with ⟨_, _, _, _, hupd⟩ | ⟨_, htrue, _⟩
    · have hk' : st'.kPrune = (algo2UpdateAfterQP G pUse pInt pDist _
          (algo2SelectSearch G pUse pInt st).nextKPrune
          (algo2SelectSearch G pUse pInt st).nextViewVerts).1 := congrArg Prod.fst hupd
      rw [hnext0] at hk'; simp only [algo2UpdateAfterQP, decide_true, Bool.and_true] at hk'
      cases pUse
      · simp only [Bool.false_eq_true, ↓reduceIte] at hk'; omega
      · simp only [↓reduceIte] at hk'; split_ifs at hk' <;> omega
    · simp [hpruned] at htrue
  · have hsucc := hstep.kPrune_eq_succ_of_usePruned hpruned
    have hlt := (algo2SelectSearch_strict_countdown G pUse pInt st hpruned).2.1; omega

/-- Across any multi-step `Algo2Run`, the active constraint family grows monotonically. -/
theorem Algo2Run.L'_subset {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {L : Set (SimpleCycle G)} {ε_tol : ℝ} {pUse : Bool} {pInt pDist : ℕ}
    {n : ℕ} {st₀ st₁ : Algo2State G}
    (hrun : Algo2Run G L ε_tol pUse pInt pDist n st₀ st₁) :
    st₀.L' ⊆ st₁.L' := by
  induction hrun with
  | zero => exact Set.Subset.rfl
  | succ _ hstep ih => exact ih.trans hstep.L'_subset

/-- Along any multi-step `Algo2Run`, the invariant $L' \subseteq L$ is preserved. -/
theorem Algo2Run.L'_subset_L {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {L : Set (SimpleCycle G)} {ε_tol : ℝ} {pUse : Bool} {pInt pDist : ℕ}
    {n : ℕ} {st₀ st₁ : Algo2State G}
    (hrun : Algo2Run G L ε_tol pUse pInt pDist n st₀ st₁) (hsub : st₀.L' ⊆ L) :
    st₁.L' ⊆ L := by
  induction hrun with
  | zero => exact hsub
  | succ _ hstep ih => exact hstep.L'_subset_L (ih hsub)

/-- Along any multi-step `Algo2Run`, whenever $1 \le P_{\mathrm{int}}$ and
$k_{\mathrm{prune}} \le P_{\mathrm{int}}$ initially, $k_{\mathrm{prune}} \le P_{\mathrm{int}}$
at the reached state. -/
theorem Algo2Run.kPrune_le {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {L : Set (SimpleCycle G)} {ε_tol : ℝ} {pUse : Bool} {pInt pDist : ℕ}
    {n : ℕ} {st₀ st₁ : Algo2State G}
    (hrun : Algo2Run G L ε_tol pUse pInt pDist n st₀ st₁)
    (hpInt : 1 ≤ pInt) (hle : st₀.kPrune ≤ pInt) :
    st₁.kPrune ≤ pInt := by
  induction hrun with
  | zero => exact hle
  | succ _ hstep ih => exact hstep.kPrune_le hpInt (ih hle)

private lemma algo2_periodic_aux {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (L : Set (SimpleCycle G)) (ε_tol : ℝ) (pUse : Bool) (pInt pDist : ℕ)
    (run : ℕ → Algo2State G) :
    ∀ d m : ℕ, (run m).kPrune ≤ pInt → pInt - (run m).kPrune ≤ d →
      (∀ j, m ≤ j → j < m + (pInt - (run m).kPrune) →
        IsAlgo2Step G L ε_tol pUse pInt pDist (run j) (run (j + 1))) →
      ∃ k ≤ d, (algo2SelectSearch G pUse pInt (run (m + k))).usePruned = false ∧
        (algo2SelectSearch G pUse pInt (run (m + k))).searchVerts = Finset.univ := by
  intro d; induction d with
  | zero =>
    intro m hle hdiff _
    have hsel := algo2SelectSearch_reset_of_ge_interval G pUse pInt (run m) (by omega)
    exact ⟨0, le_rfl, by simp [hsel]⟩
  | succ d ih =>
    intro m hle hdiff hrun
    cases hpruned : (algo2SelectSearch G pUse pInt (run m)).usePruned
    · have hsel := algo2SelectSearch_of_not_usePruned G pUse pInt (run m) hpruned
      exact ⟨0, Nat.zero_le _, by simp [hsel]⟩
    · have hsc := algo2SelectSearch_strict_countdown G pUse pInt (run m) hpruned
      have hlt : (run m).kPrune < pInt := hsc.2.1
      have hsucc := (hrun m le_rfl (by omega)).kPrune_eq_succ_of_usePruned hpruned
      have hrun' : ∀ j, m + 1 ≤ j → j < (m + 1) + (pInt - (run (m + 1)).kPrune) →
          IsAlgo2Step G L ε_tol pUse pInt pDist (run j) (run (j + 1)) :=
        fun j hj1 hj2 ↦ hrun j (by omega) (by omega)
      obtain ⟨k', hk'le, hk'full, hk'verts⟩ := ih (m + 1) (by omega) (by omega) hrun'
      refine ⟨k' + 1, by omega, ?_, ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hk'full
      · simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hk'verts

/-- **Section 4.4 Periodic Full-Graph Reset Guarantee**:
from any step $n$ with $(run\ n).k_{\mathrm{prune}} \le P_{\mathrm{int}}$, along any finite
execution window $n \le m < n + (P_{\mathrm{int}} - (run\ n).k_{\mathrm{prune}})$ of valid
`IsAlgo2Step` transitions, within at most $P_{\mathrm{int}}$ steps
($\exists k \le P_{\mathrm{int}}$) Algorithm 2 executes a full-graph search (`usePruned = false`,
`searchVerts = Finset.univ`). -/
theorem algo2_periodic_full_graph_search (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (L : Set (SimpleCycle G)) (ε_tol : ℝ) (pUse : Bool) (pInt pDist : ℕ)
    (run : ℕ → Algo2State G) (n : ℕ) (hle : (run n).kPrune ≤ pInt)
    (hrun : ∀ m, n ≤ m → m < n + (pInt - (run n).kPrune) →
      IsAlgo2Step G L ε_tol pUse pInt pDist (run m) (run (m + 1))) :
    ∃ k ≤ pInt,
      (algo2SelectSearch G pUse pInt (run (n + k))).usePruned = false ∧
      (algo2SelectSearch G pUse pInt (run (n + k))).searchVerts = Finset.univ :=
  algo2_periodic_aux L ε_tol pUse pInt pDist run pInt n hle (Nat.sub_le pInt _) hrun

/-- **Section 4.4 Convergence Guarantee on Full-Graph Search**: whenever `st` triggers a
full-graph search (`usePruned = false`), satisfies $L' \subseteq L$, `IsModulusFeasible G st.L'
st.ρ`, and $\mathcal{E}_2(\rho) = \mathrm{Mod}_2(L')$, and no cycle in $G[V_{\mathrm{search}}]$
lifting into $L$ is $\epsilon_{\mathrm{tol}}$-violated, then `loopModulus2_eq_of_no_violation`
($\epsilon_{\mathrm{tol}} = 0$) and `loopModulus2_le_div_sq_of_no_eps_violation`
($\epsilon_{\mathrm{tol}} < 1$) apply on $L$. -/
theorem algo2_convergence_of_full_graph_no_violation
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (L : Set (SimpleCycle G)) (ε_tol : ℝ) (pUse : Bool) (pInt : ℕ) (st : Algo2State G)
    (hfull : (algo2SelectSearch G pUse pInt st).usePruned = false)
    (hsub : st.L' ⊆ L) (hfeas' : IsModulusFeasible G st.L' st.ρ)
    (hopt' : modulusEnergy G st.ρ = loopModulus2 G st.L')
    (hno_viol :
      ∀ γ_sub : SimpleCycle (G.induce ((algo2SelectSearch G pUse pInt st).searchVerts : Set V)),
        liftInducedCycle G ((algo2SelectSearch G pUse pInt st).searchVerts : Set V) γ_sub ∈ L →
          ¬ IsViolatedCycle (fun e ↦ st.ρ (e.map Subtype.val)) ε_tol γ_sub) :
    (ε_tol = 0 →
      IsModulusFeasible G L st.ρ ∧
      loopModulus2 G L = loopModulus2 G st.L' ∧
      loopModulus2 G L = modulusEnergy G st.ρ) ∧
    (ε_tol < 1 →
      IsModulusFeasible G L (fun e ↦ (1 - ε_tol)⁻¹ * st.ρ e) ∧
      loopModulus2 G st.L' ≤ loopModulus2 G L ∧
      loopModulus2 G L ≤ modulusEnergy G st.ρ / (1 - ε_tol) ^ 2) := by
  have hverts : (algo2SelectSearch G pUse pInt st).searchVerts = Finset.univ := by
    rw [algo2SelectSearch_of_not_usePruned G pUse pInt st hfull]
  rw [hverts] at hno_viol
  have hfull_no_viol : ∀ γ ∈ L, ¬ IsViolatedCycle st.ρ ε_tol γ := by
    intro γ hγ hviol
    have hmem :
        liftInducedCycle G ((Finset.univ : Finset V) : Set V) (restrictToUniv G γ) ∈ L := by
      simpa using hγ
    have hnv := hno_viol (restrictToUniv G γ) hmem
    rw [← isViolatedCycle_liftInducedCycle_iff ((Finset.univ : Finset V) : Set V) st.ρ ε_tol
      (restrictToUniv G γ), liftInducedCycle_restrictToUniv] at hnv
    exact hnv hviol
  refine ⟨?_, ?_⟩
  · rintro rfl; exact loopModulus2_eq_of_no_violation G hsub hfeas' hopt' hfull_no_viol
  · intro hε; exact loopModulus2_le_div_sq_of_no_eps_violation G hsub hfeas'.1 hε hfull_no_viol

/-- **Section 4.4 End-to-End Run Convergence Guarantee**: if a multi-step `Algo2Run` starting from
`st₀.L' ⊆ L` reaches a state `st` executing a full-graph search (`usePruned = false`) with
feasible optimal iterate `(st.L', st.ρ)` and no $\epsilon_{\mathrm{tol}}$-violated cycle in
$G[V_{\mathrm{search}}]$ lifting into $L$, then `loopModulus2_eq_of_no_violation`
($\epsilon_{\mathrm{tol}} = 0$) and `loopModulus2_le_div_sq_of_no_eps_violation`
($\epsilon_{\mathrm{tol}} < 1$) apply on $L$. -/
theorem Algo2Run_convergence
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (L : Set (SimpleCycle G)) (ε_tol : ℝ) (pUse : Bool) (pInt pDist n : ℕ)
    (st₀ st : Algo2State G)
    (hrun : Algo2Run G L ε_tol pUse pInt pDist n st₀ st)
    (hsub₀ : st₀.L' ⊆ L)
    (hfull : (algo2SelectSearch G pUse pInt st).usePruned = false)
    (hfeas' : IsModulusFeasible G st.L' st.ρ)
    (hopt' : modulusEnergy G st.ρ = loopModulus2 G st.L')
    (hno_viol :
      ∀ γ_sub : SimpleCycle (G.induce ((algo2SelectSearch G pUse pInt st).searchVerts : Set V)),
        liftInducedCycle G ((algo2SelectSearch G pUse pInt st).searchVerts : Set V) γ_sub ∈ L →
          ¬ IsViolatedCycle (fun e ↦ st.ρ (e.map Subtype.val)) ε_tol γ_sub) :
    (ε_tol = 0 →
      IsModulusFeasible G L st.ρ ∧
      loopModulus2 G L = loopModulus2 G st.L' ∧
      loopModulus2 G L = modulusEnergy G st.ρ) ∧
    (ε_tol < 1 →
      IsModulusFeasible G L (fun e ↦ (1 - ε_tol)⁻¹ * st.ρ e) ∧
      loopModulus2 G st.L' ≤ loopModulus2 G L ∧
      loopModulus2 G L ≤ modulusEnergy G st.ρ / (1 - ε_tol) ^ 2) :=
  algo2_convergence_of_full_graph_no_violation G L ε_tol pUse pInt st hfull
    (hrun.L'_subset_L hsub₀) hfeas' hopt' hno_viol

/-! ### 4. Concrete 6-Vertex Graph Witness and Section 3.2 Line 470 Non-Breaking Witness -/

/-- Canonical 6-vertex graph consisting of two triangles $\{0, 1, 2\}$ and $\{3, 4, 5\}$ joined by
the single bridge edge $(2, 3)$. -/
def twoTriangleBridgeGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u != v) &&
      ((u.val < 3 && v.val < 3) || (3 ≤ u.val && 3 ≤ v.val) ||
       (u == 2 && v == 3) || (u == 3 && v == 2))) = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

instance instDecidableRelTwoTriangleBridgeGraphAdj :
    DecidableRel twoTriangleBridgeGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (((u != v) &&
      ((u.val < 3 && v.val < 3) || (3 ≤ u.val && 3 ≤ v.val) ||
       (u == 2 && v == 3) || (u == 3 && v == 2))) = true))

private def triangle012Cycle : SimpleCycle twoTriangleBridgeGraph :=
  SimpleGraph.SimpleCycle.ofWalk (Walk.cons (by decide : twoTriangleBridgeGraph.Adj 0 1)
    (Walk.cons (by decide : twoTriangleBridgeGraph.Adj 1 2)
      (Walk.cons (by decide : twoTriangleBridgeGraph.Adj 2 0) Walk.nil)))
    (by rw [Walk.isCycle_def]; exact ⟨⟨by decide⟩, by decide, by decide⟩)

private def triangle345Cycle : SimpleCycle twoTriangleBridgeGraph :=
  SimpleGraph.SimpleCycle.ofWalk (Walk.cons (by decide : twoTriangleBridgeGraph.Adj 3 4)
    (Walk.cons (by decide : twoTriangleBridgeGraph.Adj 4 5)
      (Walk.cons (by decide : twoTriangleBridgeGraph.Adj 5 3) Walk.nil)))
    (by rw [Walk.isCycle_def]; exact ⟨⟨by decide⟩, by decide, by decide⟩)

private lemma triangle012Cycle_edges : triangle012Cycle.edges = {s(0, 1), s(1, 2), s(0, 2)} := by
  rw [triangle012Cycle, SimpleCycle.edges_ofWalk_eq_toFinset]; decide

private lemma triangle345Cycle_edges : triangle345Cycle.edges = {s(3, 4), s(4, 5), s(3, 5)} := by
  rw [triangle345Cycle, SimpleCycle.edges_ofWalk_eq_toFinset]; decide

private def bridgeSide (x : Fin 6) : Bool := decide (x.val < 3)

private lemma walk_noBridge_edges :
    ∀ {x y : Fin 6} (p : twoTriangleBridgeGraph.Walk x y),
      s((2 : Fin 6), 3) ∉ p.edges →
      bridgeSide x = bridgeSide y ∧
      (bridgeSide x = true → ∀ e ∈ p.edges, e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset _)) ∧
      (bridgeSide x = false → ∀ e ∈ p.edges, e ∈ ({s(3, 4), s(4, 5), s(3, 5)} : Finset _))
  | _, _, .nil, _ => ⟨rfl, fun _ _ h ↦ by simp at h, fun _ _ h ↦ by simp at h⟩
  | x, _, .cons (v := y) h q, hnot => by
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hside : bridgeSide x = bridgeSide y :=
      (by decide : ∀ a b : Fin 6, twoTriangleBridgeGraph.Adj a b →
        s(a, b) ≠ s((2 : Fin 6), 3) → bridgeSide a = bridgeSide b) x y h (Ne.symm hnot.1)
    obtain ⟨hyz, ihT, ihF⟩ := walk_noBridge_edges q hnot.2
    refine ⟨hside.trans hyz, fun hx e he ↦ ?_, fun hx e he ↦ ?_⟩
    · rcases List.mem_cons.mp he with rfl | heq
      · exact (by decide : ∀ a b : Fin 6, twoTriangleBridgeGraph.Adj a b →
          bridgeSide a = true → bridgeSide b = true →
          s(a, b) ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset _)) x y h hx (hside ▸ hx)
      · exact ihT (hside ▸ hx) e heq
    · rcases List.mem_cons.mp he with rfl | heq
      · exact (by decide : ∀ a b : Fin 6, twoTriangleBridgeGraph.Adj a b →
          bridgeSide a = false → bridgeSide b = false →
          s(a, b) ∈ ({s(3, 4), s(4, 5), s(3, 5)} : Finset _)) x y h hx (hside ▸ hx)
      · exact ihF (hside ▸ hx) e heq

private lemma trail_noBridge_or_diffSide :
    ∀ {x y : Fin 6} (p : twoTriangleBridgeGraph.Walk x y),
      p.IsTrail → s((2 : Fin 6), 3) ∉ p.edges ∨ bridgeSide x ≠ bridgeSide y
  | _, _, .nil, _ => Or.inl (by simp)
  | x, _, .cons (v := y) h q, hp => by
    rcases (Walk.isTrail_cons h q).mp hp with ⟨hq, hnot⟩
    rcases (by decide : ∀ a b : Fin 6, twoTriangleBridgeGraph.Adj a b →
        (s(a, b) ≠ s((2 : Fin 6), 3) ∧ bridgeSide a = bridgeSide b) ∨
        (s(a, b) = s((2 : Fin 6), 3) ∧ bridgeSide a ≠ bridgeSide b)) x y h with
      ⟨hne23, hsame⟩ | ⟨heq23, hdiff⟩
    · rcases trail_noBridge_or_diffSide q hq with hq23 | hqdiff
      · exact Or.inl (by simp [Walk.edges_cons, hne23.symm, hq23])
      · exact Or.inr (hsame ▸ hqdiff)
    · exact Or.inr ((walk_noBridge_edges q (heq23 ▸ hnot)).1 ▸ hdiff)

private lemma twoTriangleBridgeGraph_cycle_eq (γ : SimpleCycle twoTriangleBridgeGraph) :
    γ = triangle012Cycle ∨ γ = triangle345Cycle := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  obtain ⟨_, hT, hF⟩ := walk_noBridge_edges c
    ((trail_noBridge_or_diffSide c hc.isTrail).resolve_right (not_not.mpr rfl))
  have h3le : 3 ≤ (SimpleCycle.ofWalk c hc).edges.card := (SimpleCycle.ofWalk c hc).three_le_length
  cases hu : bridgeSide u
  · right; rw [SimpleCycle.ext_iff, triangle345Cycle_edges]
    refine Finset.eq_of_subset_of_card_le
      (fun e he ↦ hF hu e ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mp he)) ?_
    have hc3 : ({s((3 : Fin 6), 4), s(4, 5), s(3, 5)} : Finset (Sym2 (Fin 6))).card = 3 := by
      decide
    omega
  · left; rw [SimpleCycle.ext_iff, triangle012Cycle_edges]
    refine Finset.eq_of_subset_of_card_le
      (fun e he ↦ hT hu e ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mp he)) ?_
    have hc3 : ({s((0 : Fin 6), 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 6))).card = 3 := by
      decide
    omega

private lemma sum_twoTriangleBridge_edges (f : Sym2 (Fin 6) → ℝ) :
    ∑ e ∈ twoTriangleBridgeGraph.edgeFinset, f e =
      f s(0, 1) + f s(1, 2) + f s(0, 2) + f s(2, 3) + f s(3, 4) + f s(4, 5) + f s(3, 5) := by
  have hedges : twoTriangleBridgeGraph.edgeFinset =
      {s(0, 1), s(1, 2), s(0, 2), s(2, 3), s(3, 4), s(4, 5), s(3, 5)} := by decide
  rw [hedges, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private lemma rhoLength_triangle012 (ρ : Sym2 (Fin 6) → ℝ) :
    rhoLength ρ triangle012Cycle = ρ s(0, 1) + ρ s(1, 2) + ρ s(0, 2) := by
  rw [rhoLength_eq_sum_edges, triangle012Cycle_edges, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private lemma rhoLength_triangle345 (ρ : Sym2 (Fin 6) → ℝ) :
    rhoLength ρ triangle345Cycle = ρ s(3, 4) + ρ s(4, 5) + ρ s(3, 5) := by
  rw [rhoLength_eq_sum_edges, triangle345Cycle_edges, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private noncomputable def witnessRho1 (e : Sym2 (Fin 6)) : ℝ :=
  if e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 6))) then 1 / 3 else 0

private noncomputable def witnessRho2 (e : Sym2 (Fin 6)) : ℝ :=
  if e ∈ ({s(0, 1), s(1, 2), s(0, 2), s(3, 4), s(4, 5), s(3, 5)} : Finset (Sym2 (Fin 6))) then
    1 / 3 else 0

private lemma witnessRho1_modulus :
    IsModulusFeasible twoTriangleBridgeGraph {triangle012Cycle} witnessRho1 ∧
    modulusEnergy twoTriangleBridgeGraph witnessRho1 = 1 / 3 ∧
    loopModulus2 twoTriangleBridgeGraph {triangle012Cycle} = 1 / 3 := by
  have hfeas : IsModulusFeasible twoTriangleBridgeGraph {triangle012Cycle} witnessRho1 :=
    ⟨fun e _ ↦ by unfold witnessRho1; split_ifs <;> norm_num, fun γ hγ ↦ by
      rw [Set.mem_singleton_iff.mp hγ, rhoLength_triangle012]; simp only [witnessRho1]; norm_num⟩
  have henergy : modulusEnergy twoTriangleBridgeGraph witnessRho1 = 1 / 3 := by
    rw [modulusEnergy_def, sum_twoTriangleBridge_edges]; simp only [witnessRho1]; norm_num
  have hge : 1 / 3 ≤ loopModulus2 twoTriangleBridgeGraph {triangle012Cycle} := by
    rw [loopModulus2_def]; refine le_csInf ⟨1 / 3, witnessRho1, hfeas, henergy⟩ fun _ ⟨ρ, hρ,
      hE⟩ ↦ ?_
    have h1 := hρ.2 triangle012Cycle rfl
    rw [rhoLength_triangle012] at h1; rw [← hE, modulusEnergy_def, sum_twoTriangleBridge_edges]
    nlinarith [sq_nonneg (ρ s(0, 1) - ρ s(1, 2)), sq_nonneg (ρ s(1, 2) - ρ s(0, 2)),
      sq_nonneg (ρ s(0, 2) - ρ s(0, 1)), sq_nonneg (ρ s(2, 3)), sq_nonneg (ρ s(3, 4)),
      sq_nonneg (ρ s(4, 5)), sq_nonneg (ρ s(3, 5))]
  exact ⟨hfeas, henergy, le_antisymm
    ((loopModulus2_le_of_isModulusFeasible twoTriangleBridgeGraph hfeas).trans_eq henergy) hge⟩

private lemma witnessRho2_modulus :
    IsModulusFeasible twoTriangleBridgeGraph Set.univ witnessRho2 ∧
    modulusEnergy twoTriangleBridgeGraph witnessRho2 = 2 / 3 ∧
    loopModulus2 twoTriangleBridgeGraph Set.univ = 2 / 3 := by
  have hfeas : IsModulusFeasible twoTriangleBridgeGraph Set.univ witnessRho2 :=
    ⟨fun e _ ↦ by unfold witnessRho2; split_ifs <;> norm_num, fun γ _ ↦ by
      rcases twoTriangleBridgeGraph_cycle_eq γ with rfl | rfl
      · rw [rhoLength_triangle012]; simp only [witnessRho2]; norm_num
      · rw [rhoLength_triangle345]; simp only [witnessRho2]; norm_num⟩
  have henergy : modulusEnergy twoTriangleBridgeGraph witnessRho2 = 2 / 3 := by
    rw [modulusEnergy_def, sum_twoTriangleBridge_edges]; simp only [witnessRho2]; norm_num
  have hge : 2 / 3 ≤ loopModulus2 twoTriangleBridgeGraph Set.univ := by
    rw [loopModulus2_def]; refine le_csInf ⟨2 / 3, witnessRho2, hfeas, henergy⟩ fun _ ⟨ρ, hρ,
      hE⟩ ↦ ?_
    have h1 := hρ.2 triangle012Cycle (Set.mem_univ _)
    have h2 := hρ.2 triangle345Cycle (Set.mem_univ _)
    rw [rhoLength_triangle012] at h1; rw [rhoLength_triangle345] at h2
    rw [← hE, modulusEnergy_def, sum_twoTriangleBridge_edges]
    nlinarith [sq_nonneg (ρ s(0, 1) - ρ s(1, 2)), sq_nonneg (ρ s(1, 2) - ρ s(0, 2)),
      sq_nonneg (ρ s(0, 2) - ρ s(0, 1)), sq_nonneg (ρ s(3, 4) - ρ s(4, 5)),
      sq_nonneg (ρ s(4, 5) - ρ s(3, 5)), sq_nonneg (ρ s(3, 5) - ρ s(3, 4)), sq_nonneg (ρ s(2, 3))]
  exact ⟨hfeas, henergy, le_antisymm
    ((loopModulus2_le_of_isModulusFeasible twoTriangleBridgeGraph hfeas).trans_eq henergy) hge⟩

private noncomputable def witnessSt0 : Algo2State twoTriangleBridgeGraph :=
  { L' := ∅, ρ := fun _ ↦ 0, viewVerts := Finset.univ, kPrune := 0, kQP := 0 }
private noncomputable def witnessSt1 : Algo2State twoTriangleBridgeGraph :=
  { L' := {triangle012Cycle}, ρ := witnessRho1, viewVerts := {0, 1, 2}, kPrune := 1, kQP := 1 }
private noncomputable def witnessSt2 : Algo2State twoTriangleBridgeGraph :=
  { L' := {triangle012Cycle}, ρ := witnessRho1, viewVerts := {0, 1, 2}, kPrune := 2, kQP := 1 }
private noncomputable def witnessSt3 : Algo2State twoTriangleBridgeGraph :=
  { L' := Set.univ, ρ := witnessRho2, viewVerts := {3, 4, 5}, kPrune := 1, kQP := 2 }
private noncomputable def witnessSt4 : Algo2State twoTriangleBridgeGraph :=
  { L' := Set.univ, ρ := witnessRho2, viewVerts := {3, 4, 5}, kPrune := 2, kQP := 2 }

private lemma cycleFinset_triangle012 : cycleFinset triangle012Cycle = ({0, 1, 2} : Finset _) := by
  rw [cycleFinset_def, triangle012Cycle_edges]; decide
private lemma cycleFinset_triangle345 : cycleFinset triangle345Cycle = ({3, 4, 5} : Finset _) := by
  rw [cycleFinset_def, triangle345Cycle_edges]; decide

private lemma witness_full_step (st st' : Algo2State twoTriangleBridgeGraph)
    (c : SimpleCycle twoTriangleBridgeGraph)
    (hsel : algo2SelectSearch twoTriangleBridgeGraph true 2 st =
      { usePruned := false, searchVerts := Finset.univ,
        nextKPrune := 0, nextViewVerts := Finset.univ })
    (hviol : IsViolatedCycle st.ρ 0 c) (hcL' : c ∉ st.L') (hL' : st'.L' = st.L' ∪ {c})
    (hfeas : IsModulusFeasible twoTriangleBridgeGraph st'.L' st'.ρ)
    (heq : modulusEnergy twoTriangleBridgeGraph st'.ρ = loopModulus2 twoTriangleBridgeGraph st'.L')
    (hkQP : st'.kQP = st.kQP + 1)
    (hupd : (st'.kPrune, st'.viewVerts) =
      algo2UpdateAfterQP twoTriangleBridgeGraph true 2 0 (cycleFinset c) 0 Finset.univ) :
    IsAlgo2Step twoTriangleBridgeGraph Set.univ 0 true 2 0 st st' := by
  refine ⟨?_⟩; dsimp only; rw [hsel]
  refine ⟨{restrictToUniv twoTriangleBridgeGraph c}, ?_, ?_, ?_⟩
  · intro γ_sub hmem; rw [Finset.mem_singleton] at hmem; subst hmem
    rw [← isViolatedCycle_liftInducedCycle_iff, liftInducedCycle_restrictToUniv]
    exact ⟨hviol, Set.mem_univ _, hcL'⟩
  · simpa [Finset.coe_singleton, Set.image_singleton, liftInducedCycle_restrictToUniv] using hL'
  · left; refine ⟨Finset.singleton_nonempty _, hfeas, ?_, hkQP, ?_⟩
    · exact heq
    · dsimp only; rwa [Finset.singleton_biUnion, liftInducedCycle_restrictToUniv]

private lemma witness_step01 :
    IsAlgo2Step twoTriangleBridgeGraph Set.univ 0 true 2 0 witnessSt0 witnessSt1 := by
  have hagg : isPruningTooAggressive (Fin 6) ({0, 1, 2} : Finset (Fin 6)) = false := by decide
  refine witness_full_step witnessSt0 witnessSt1 triangle012Cycle
    (by simp [algo2SelectSearch, witnessSt0])
    (by rw [isViolatedCycle_iff, rhoLength_triangle012]; norm_num [witnessSt0])
    (Set.notMem_empty _) (by simp [witnessSt0, witnessSt1]) witnessRho1_modulus.1
    (witnessRho1_modulus.2.1.trans witnessRho1_modulus.2.2.symm) rfl ?_
  rw [cycleFinset_triangle012]; simp [witnessSt1, algo2UpdateAfterQP, hagg]

private lemma witness_step12 :
    IsAlgo2Step twoTriangleBridgeGraph Set.univ 0 true 2 0 witnessSt1 witnessSt2 := by
  have hne : ({0, 1, 2} : Finset (Fin 6)) ≠ Finset.univ := by decide
  refine ⟨?_⟩; dsimp only
  rw [show algo2SelectSearch twoTriangleBridgeGraph true 2 witnessSt1 =
    { usePruned := true, searchVerts := {0, 1, 2},
      nextKPrune := 2, nextViewVerts := {0, 1, 2} } by simp [algo2SelectSearch, witnessSt1, hne]]
  exact ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [witnessSt1, witnessSt2],
    Or.inr (by simp [witnessSt1, witnessSt2])⟩

private lemma witness_step23 :
    IsAlgo2Step twoTriangleBridgeGraph Set.univ 0 true 2 0 witnessSt2 witnessSt3 := by
  have hne_cycles : triangle345Cycle ≠ triangle012Cycle := fun h ↦ by
    have hmem : s((3 : Fin 6), 4) ∈ triangle345Cycle.edges := by rw [triangle345Cycle_edges]; decide
    rw [h, triangle012Cycle_edges] at hmem; exact absurd hmem (by decide)
  have hagg : isPruningTooAggressive (Fin 6) ({3, 4, 5} : Finset (Fin 6)) = false := by decide
  refine witness_full_step witnessSt2 witnessSt3 triangle345Cycle
    (algo2SelectSearch_reset_of_ge_interval twoTriangleBridgeGraph true 2 witnessSt2 le_rfl)
    (by rw [isViolatedCycle_iff, rhoLength_triangle345]; norm_num [witnessSt2, witnessRho1])
    hne_cycles ?_ witnessRho2_modulus.1
    (witnessRho2_modulus.2.1.trans witnessRho2_modulus.2.2.symm) rfl ?_
  · ext γ; simp only [witnessSt2, witnessSt3, Set.mem_union, Set.mem_singleton_iff, Set.mem_univ]
    exact (iff_true_intro (twoTriangleBridgeGraph_cycle_eq γ)).symm
  · rw [cycleFinset_triangle345]; simp [witnessSt3, algo2UpdateAfterQP, hagg]

private lemma witness_step34 :
    IsAlgo2Step twoTriangleBridgeGraph Set.univ 0 true 2 0 witnessSt3 witnessSt4 := by
  have hne : ({3, 4, 5} : Finset (Fin 6)) ≠ Finset.univ := by decide
  refine ⟨?_⟩; dsimp only
  rw [show algo2SelectSearch twoTriangleBridgeGraph true 2 witnessSt3 =
    { usePruned := true, searchVerts := {3, 4, 5},
      nextKPrune := 2, nextViewVerts := {3, 4, 5} } by simp [algo2SelectSearch, witnessSt3, hne]]
  exact ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [witnessSt3, witnessSt4],
    Or.inr (by simp [witnessSt3, witnessSt4])⟩

/-- **Non-Vacuity Witness for Algorithm 2**: on `twoTriangleBridgeGraph`
($P_{\mathrm{use}} = \mathrm{true}$, $P_{\mathrm{int}} = 2$, $P_{\mathrm{dist}} = 0$,
$\epsilon_{\mathrm{tol}} = 0$), a 3-step `Algo2Run` from $L' = \emptyset, \rho = 0$ adds
$\{0, 1, 2\}$, executes an empty pruned step ($k_{\mathrm{prune}} = 1 < 2$,
$V_{\mathrm{view}} = \{0, 1, 2\}$), resets to `Finset.univ` ($k_{\mathrm{prune}} = 2$),
adds $\{3, 4, 5\}$, attains $\mathrm{Mod}_2(L') = 2/3$, and directly instantiates
`algo2_periodic_full_graph_search` from the pruned step $n = 1$. -/
theorem algo2_nonvacuity_witness :
    ∃ st₀ st₁ st₂ st₃ : Algo2State twoTriangleBridgeGraph,
      st₀.L' = ∅ ∧ st₀.ρ = (fun _ ↦ 0) ∧ st₀.viewVerts = Finset.univ ∧
      st₀.kPrune = 0 ∧ st₀.kQP = 0 ∧
      Algo2Run twoTriangleBridgeGraph Set.univ 0 true 2 0 3 st₀ st₃ ∧
      IsAlgo2Step twoTriangleBridgeGraph Set.univ 0 true 2 0 st₀ st₁ ∧
      IsAlgo2Step twoTriangleBridgeGraph Set.univ 0 true 2 0 st₁ st₂ ∧
      IsAlgo2Step twoTriangleBridgeGraph Set.univ 0 true 2 0 st₂ st₃ ∧
      (algo2SelectSearch twoTriangleBridgeGraph true 2 st₀).searchVerts = Finset.univ ∧
      st₁.viewVerts = ({0, 1, 2} : Finset (Fin 6)) ∧ st₁.kPrune = 1 ∧ st₁.kQP = 1 ∧
      (algo2SelectSearch twoTriangleBridgeGraph true 2 st₁).usePruned = true ∧
      (algo2SelectSearch twoTriangleBridgeGraph true 2 st₁).searchVerts =
        ({0, 1, 2} : Finset (Fin 6)) ∧
      st₂.L' = st₁.L' ∧ st₂.ρ = st₁.ρ ∧ st₂.kPrune = 2 ∧ st₂.kQP = 1 ∧
      (algo2SelectSearch twoTriangleBridgeGraph true 2 st₂).usePruned = false ∧
      (algo2SelectSearch twoTriangleBridgeGraph true 2 st₂).searchVerts = Finset.univ ∧
      st₃.L' = Set.univ ∧ st₃.kQP = 2 ∧
      loopModulus2 twoTriangleBridgeGraph st₃.L' = 2 / 3 ∧
      modulusEnergy twoTriangleBridgeGraph st₃.ρ = 2 / 3 ∧
      (∃ run : ℕ → Algo2State twoTriangleBridgeGraph,
        run 0 = st₀ ∧ run 1 = st₁ ∧ run 2 = st₂ ∧ run 3 = st₃ ∧
        (run 1).kPrune ≤ 2 ∧
        (∀ m, 1 ≤ m → m < 1 + (2 - (run 1).kPrune) →
          IsAlgo2Step twoTriangleBridgeGraph Set.univ 0 true 2 0 (run m) (run (m + 1))) ∧
        ∃ k ≤ 2,
          (algo2SelectSearch twoTriangleBridgeGraph true 2 (run (1 + k))).usePruned = false ∧
          (algo2SelectSearch twoTriangleBridgeGraph true 2 (run (1 + k))).searchVerts =
            Finset.univ) := by
  have hrun : Algo2Run twoTriangleBridgeGraph Set.univ 0 true 2 0 3 witnessSt0 witnessSt3 :=
    Algo2Run.succ (Algo2Run.succ (Algo2Run.succ (Algo2Run.zero witnessSt0)
      witness_step01) witness_step12) witness_step23
  have hne : ({0, 1, 2} : Finset (Fin 6)) ≠ Finset.univ := by decide
  let run : ℕ → Algo2State twoTriangleBridgeGraph := fun
    | 0 => witnessSt0
    | 1 => witnessSt1
    | 2 => witnessSt2
    | _ => witnessSt3
  have hwin : ∀ m, 1 ≤ m → m < 1 + (2 - (run 1).kPrune) →
      IsAlgo2Step twoTriangleBridgeGraph Set.univ 0 true 2 0 (run m) (run (m + 1)) := by
    intro m hm1 hm2
    have hm_eq : m = 1 := by simp [run, witnessSt1] at hm2; omega
    subst hm_eq
    exact witness_step12
  have hper := algo2_periodic_full_graph_search twoTriangleBridgeGraph Set.univ 0 true 2 0
    run 1 (by simp [run, witnessSt1]) hwin
  refine ⟨witnessSt0, witnessSt1, witnessSt2, witnessSt3,
    rfl, rfl, rfl, rfl, rfl, hrun, witness_step01, witness_step12, witness_step23, ?_,
    rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl,
    witnessRho2_modulus.2.2, witnessRho2_modulus.2.1,
    ⟨run, rfl, rfl, rfl, rfl, by simp [run, witnessSt1], hwin, hper⟩⟩ <;>
    simp [algo2SelectSearch, witnessSt0, witnessSt1, witnessSt2, hne]

/-- **Non-Vacuity of `algo2_periodic_full_graph_search`**: on `twoTriangleBridgeGraph`
($P_{\mathrm{use}} = \mathrm{true}$, $P_{\mathrm{int}} = 2$), starting at the pruned state
`run 1` ($k_{\mathrm{prune}} = 1 < 2$, `usePruned = true`), the finite-window hypothesis on
$1 \le m < 2$ is jointly satisfied and `algo2_periodic_full_graph_search` produces $k \le 2$
reaching a full-graph search. -/
theorem nonvacuity_algo2_periodic_full_graph_search :
    ∃ run : ℕ → Algo2State twoTriangleBridgeGraph,
      (run 1).kPrune = 1 ∧
      (algo2SelectSearch twoTriangleBridgeGraph true 2 (run 1)).usePruned = true ∧
      (run 1).kPrune ≤ 2 ∧
      (∀ m, 1 ≤ m → m < 1 + (2 - (run 1).kPrune) →
        IsAlgo2Step twoTriangleBridgeGraph Set.univ 0 true 2 0 (run m) (run (m + 1))) ∧
      ∃ k ≤ 2,
        (algo2SelectSearch twoTriangleBridgeGraph true 2 (run (1 + k))).usePruned = false ∧
        (algo2SelectSearch twoTriangleBridgeGraph true 2 (run (1 + k))).searchVerts =
          Finset.univ := by
  let run : ℕ → Algo2State twoTriangleBridgeGraph := fun
    | 0 => witnessSt0
    | 1 => witnessSt1
    | 2 => witnessSt2
    | _ => witnessSt3
  have hne : ({0, 1, 2} : Finset (Fin 6)) ≠ Finset.univ := by decide
  have hwin : ∀ m, 1 ≤ m → m < 1 + (2 - (run 1).kPrune) →
      IsAlgo2Step twoTriangleBridgeGraph Set.univ 0 true 2 0 (run m) (run (m + 1)) := by
    intro m hm1 hm2
    have hm_eq : m = 1 := by simp [run, witnessSt1] at hm2; omega
    subst hm_eq
    exact witness_step12
  exact ⟨run, rfl, by simp [run, algo2SelectSearch, witnessSt1, hne], by simp [run, witnessSt1],
    hwin, algo2_periodic_full_graph_search twoTriangleBridgeGraph Set.univ 0 true 2 0
      run 1 (by simp [run, witnessSt1]) hwin⟩

/-- **Non-Vacuity of `Algo2Run_convergence`**: a 4-step `Algo2Run` on `twoTriangleBridgeGraph`
starting from `st₀.L' = ∅ ⊆ Set.univ` reaches `st₄` at a full-graph search (`usePruned = false`)
with no violated cycles, where `Algo2Run_convergence` yields `loopModulus2 G Set.univ = 2 / 3`. -/
theorem nonvacuity_algo2_run_convergence :
    ∃ st₀ st₄ : Algo2State twoTriangleBridgeGraph,
      st₀.L' = ∅ ∧ st₀.ρ = (fun _ ↦ 0) ∧ st₀.kPrune = 0 ∧
      Algo2Run twoTriangleBridgeGraph Set.univ 0 true 2 0 4 st₀ st₄ ∧
      (algo2SelectSearch twoTriangleBridgeGraph true 2 st₄).usePruned = false ∧
      (algo2SelectSearch twoTriangleBridgeGraph true 2 st₄).searchVerts = Finset.univ ∧
      IsModulusFeasible twoTriangleBridgeGraph Set.univ st₄.ρ ∧
      loopModulus2 twoTriangleBridgeGraph Set.univ = loopModulus2 twoTriangleBridgeGraph st₄.L' ∧
      loopModulus2 twoTriangleBridgeGraph Set.univ = modulusEnergy twoTriangleBridgeGraph st₄.ρ ∧
      modulusEnergy twoTriangleBridgeGraph st₄.ρ = 2 / 3 := by
  have hrun4 : Algo2Run twoTriangleBridgeGraph Set.univ 0 true 2 0 4 witnessSt0 witnessSt4 :=
    Algo2Run.succ (Algo2Run.succ (Algo2Run.succ (Algo2Run.succ (Algo2Run.zero witnessSt0)
      witness_step01) witness_step12) witness_step23) witness_step34
  have hfull4 : (algo2SelectSearch twoTriangleBridgeGraph true 2 witnessSt4).usePruned = false := by
    simp [algo2SelectSearch, witnessSt4]
  have hverts4 :
      (algo2SelectSearch twoTriangleBridgeGraph true 2 witnessSt4).searchVerts = Finset.univ := by
    simp [algo2SelectSearch, witnessSt4]
  have hno_viol4 :
      ∀ γ_sub : SimpleCycle (twoTriangleBridgeGraph.induce
        ((algo2SelectSearch twoTriangleBridgeGraph true 2 witnessSt4).searchVerts : Set (Fin 6))),
        liftInducedCycle twoTriangleBridgeGraph
          ((algo2SelectSearch twoTriangleBridgeGraph true 2 witnessSt4).searchVerts : Set (Fin 6))
          γ_sub ∈ Set.univ →
          ¬ IsViolatedCycle (fun e ↦ witnessSt4.ρ (e.map Subtype.val)) 0 γ_sub := by
    intro γ_sub _ hviol
    rw [← isViolatedCycle_liftInducedCycle_iff, isViolatedCycle_iff, sub_zero] at hviol
    have h1 := witnessRho2_modulus.1.2
      (liftInducedCycle twoTriangleBridgeGraph _ γ_sub) (Set.mem_univ _)
    change rhoLength witnessRho2 _ < 1 at hviol
    linarith
  have hconv := (Algo2Run_convergence twoTriangleBridgeGraph Set.univ 0 true 2 0 4
    witnessSt0 witnessSt4 hrun4 (Set.empty_subset _) hfull4 witnessRho2_modulus.1
    (witnessRho2_modulus.2.1.trans witnessRho2_modulus.2.2.symm) hno_viol4).1 rfl
  exact ⟨witnessSt0, witnessSt4, rfl, rfl, rfl, hrun4, hfull4, hverts4,
    hconv.1, hconv.2.1, hconv.2.2, witnessRho2_modulus.2.1⟩

/-- **Section 3.2 (`main.tex:470`) Non-Breaking Witness (Literal Algorithm 2 Compiled Lines 17
and 19 Counterexample, `main.tex:626, 629`)**: at `st₁` ($V_{\mathrm{view}} = \{0, 1, 2\}$,
$k_{\mathrm{prune}} = 1 < 2$), every cycle in $G[\{0, 1, 2\}]$ has $l_\rho = 1$ (no
$\epsilon_{\mathrm{tol}} = 0$ violation), while $\{3, 4, 5\}$ in $G$ has $l_\rho = 0 < 1$ and
$\mathrm{Mod}_2(L') = 1/3 < 2/3 = \mathrm{Mod}_2(L)$, proving literal compiled Lines 17 and 19
(`main.tex:626, 629`) must only break when `usePruned = false`. -/
theorem algo2_literal_break_counterexample :
    ∃ st₀ st₁ : Algo2State twoTriangleBridgeGraph,
      st₀.L' = ∅ ∧ st₀.ρ = (fun _ ↦ 0) ∧
      IsAlgo2Step twoTriangleBridgeGraph Set.univ 0 true 2 0 st₀ st₁ ∧
      st₁.viewVerts = ({0, 1, 2} : Finset (Fin 6)) ∧ st₁.kPrune = 1 ∧
      (algo2SelectSearch twoTriangleBridgeGraph true 2 st₁).usePruned = true ∧
      (algo2SelectSearch twoTriangleBridgeGraph true 2 st₁).searchVerts =
        ({0, 1, 2} : Finset (Fin 6)) ∧
      (∀ γ_sub : SimpleCycle (twoTriangleBridgeGraph.induce ({0, 1, 2} : Set (Fin 6))),
        rhoLength (fun e ↦ st₁.ρ (e.map Subtype.val)) γ_sub = 1 ∧
        ¬ IsViolatedCycle (fun e ↦ st₁.ρ (e.map Subtype.val)) 0 γ_sub) ∧
      (∃ γ_full : SimpleCycle twoTriangleBridgeGraph,
        cycleFinset γ_full = ({3, 4, 5} : Finset (Fin 6)) ∧
        rhoLength st₁.ρ γ_full = 0 ∧ IsViolatedCycle st₁.ρ 0 γ_full) ∧
      loopModulus2 twoTriangleBridgeGraph st₁.L' = 1 / 3 ∧
      loopModulus2 twoTriangleBridgeGraph Set.univ = 2 / 3 := by
  have hne : ({0, 1, 2} : Finset (Fin 6)) ≠ Finset.univ := by decide
  refine ⟨witnessSt0, witnessSt1, rfl, rfl, witness_step01, rfl, rfl,
    by simp [algo2SelectSearch, witnessSt1, hne],
    by simp [algo2SelectSearch, witnessSt1, hne], ?_,
    ⟨triangle345Cycle, cycleFinset_triangle345, by
      simp [rhoLength_triangle345, witnessSt1, witnessRho1], by
      simp [isViolatedCycle_iff, rhoLength_triangle345, witnessSt1, witnessRho1]⟩,
    witnessRho1_modulus.2.2, witnessRho2_modulus.2.2⟩
  intro γ_sub
  have hlift : liftInducedCycle twoTriangleBridgeGraph ({0, 1, 2} : Set (Fin 6)) γ_sub =
      triangle012Cycle := by
    refine (twoTriangleBridgeGraph_cycle_eq _).resolve_right fun h ↦ ?_
    have hmem : s((3 : Fin 6), 4) ∈
        (liftInducedCycle twoTriangleBridgeGraph ({0, 1, 2} : Set (Fin 6)) γ_sub).edges := by
      rw [h, triangle345Cycle_edges]; decide
    rw [liftInducedCycle_edges, Finset.mem_map] at hmem
    rcases hmem with ⟨e', _, he'⟩
    induction e' using Sym2.ind with
    | _ a b =>
      simp only [Function.Embedding.coeFn_mk, Sym2.map_mk] at he'
      have ha : a.1 ∈ ({0, 1, 2} : Set (Fin 6)) := a.2
      have hb : b.1 ∈ ({0, 1, 2} : Set (Fin 6)) := b.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp [ha, hb] at he'
  have hlen : rhoLength (fun e ↦ witnessSt1.ρ (e.map Subtype.val)) γ_sub = 1 := by
    rw [← rhoLength_liftInducedCycle ({0, 1, 2} : Set (Fin 6)) witnessSt1.ρ γ_sub, hlift,
      rhoLength_triangle012]
    simp only [witnessSt1, witnessRho1]; norm_num
  exact ⟨hlen, by rw [isViolatedCycle_iff, hlen]; norm_num⟩

end Papers.arxiv_2512_01049
