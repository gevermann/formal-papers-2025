module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kord Eickmeyer, Georg Schindling, "Deciding
   Sparseness of Regular Languages of Finite Trees and Infinite Words", arXiv:2507.03465,
   https://arxiv.org/abs/2507.03465. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DFS.SCC
public import Papers.arxiv_2507_03465.TreeDefs
public import Papers.arxiv_2507_03465.TreeSparseness

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Deciding Sparseness and Denseness of Regular Tree Languages

This module formalizes Corollary 3.9 (`cor:trees:decidable`, `main.tex:868-896`) of Eickmeyer and
Schindling, *Deciding Sparseness of Regular Languages of Finite Trees and Infinite Words*
(`arXiv:2507.03465`): deciding whether a regular tree language recognized by a complete
deterministic tree automaton has asymptotic density `0` or `1`, via strongly connected components
of the state graph `G_𝒜` (reusing Kosaraju's algorithm `Cslib.Algorithms.Lean.DFS.sccs`).

It also provides compiling counterexamples and an `Ω(n²)` adversary query lower bound documenting
three discrepancies in the literal proof/statement of Corollary 3.9:
1. the state graph `G_𝒜` must include sibling `⊥` (`none`), not only `s ∈ Q`;
2. an unreduced automaton must first be restricted to its reachable states;
3. the running time in terms of the state count `n = |Q|` is `O(n² |Σ|)` (linear in the transition
   table size `|Δ|`), whereas `o(n²)` time in `n` is impossible in the oracle model.

## Main definitions

* `Papers.arxiv_2507_03465.DetTreeAutomaton.reachableFinset`: computable fixed-point
  reachability set of a finite deterministic tree automaton.
* `Papers.arxiv_2507_03465.DetTreeAutomaton.stateGraphAdj`: adjacency lists of the state graph
  `G_𝒜` (including `⊥`-siblings).
* `Papers.arxiv_2507_03465.DetTreeAutomaton.decideSparseOnList`,
  `Papers.arxiv_2507_03465.DetTreeAutomaton.decideDenseOnList`: Kosaraju-SCC decision
  procedures for reduced deterministic tree automata.

## Main results

* `Papers.arxiv_2507_03465.cor_trees_decidable_sparse`,
  `Papers.arxiv_2507_03465.cor_trees_decidable_dense`: decidability of `ℙ_lim(L) = 0` and
  `ℙ_lim(L) = 1` for complete deterministic finite tree automata.
* `Papers.arxiv_2507_03465.outDegreeSum_stateGraphAdj`: exact `2 |Q| (|Q| + 1) |Σ|` edge-list
  size bound (linear in the transition-table size `|Δ|`).
* `Papers.arxiv_2507_03465.counterexample_cor_trees_decidable_missing_bot`,
  `Papers.arxiv_2507_03465.counterexample_cor_trees_decidable_unreduced`,
  `Papers.arxiv_2507_03465.cor_trees_decidable_query_lower_bound`: witnesses for the
  `## Formalization Notes` analysis of Corollary 3.9.
-/

public section

namespace Papers.arxiv_2507_03465

open Cslib.Algorithms.Lean.DFS Finset Set

namespace DetTreeAutomaton

/-! ### Computable Reachability for Deterministic Tree Automata -/

/-- Check whether an optional state is either `none` (`⊥`) or in the reachable finset `R`. -/
private def optMem {Q : Type*} [DecidableEq Q] (R : Finset Q) : Option Q → Bool
  | none => true
  | some q => decide (q ∈ R)

private theorem optMem_eq_true_iff {Q : Type*} [DecidableEq Q] (R : Finset Q) (o : Option Q) :
    optMem R o = true ↔ ∀ q : Q, o = some q → q ∈ R := by
  cases o with
  | none => simp [optMem]
  | some q => simp [optMem]

/-- One step of bottom-up reachability closure for a finite deterministic tree automaton. -/
def reachStep {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : DetTreeAutomaton α Q) (R : Finset Q) : Finset Q :=
  R ∪ ((Finset.univ : Finset (Option Q × Option Q × α)).filter (fun t =>
    optMem R t.1 && optMem R t.2.1)).image
      (fun t => A.delta t.1 t.2.1 t.2.2)

/-- Computable set of all reachable states of a finite complete deterministic tree automaton. -/
def reachableFinset {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : DetTreeAutomaton α Q) : Finset Q :=
  (A.reachStep)^[Fintype.card Q] ∅

private theorem subset_reachStep {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : DetTreeAutomaton α Q) (R : Finset Q) : R ⊆ A.reachStep R := by
  unfold reachStep
  exact Finset.subset_union_left

private theorem reachStep_mono {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : DetTreeAutomaton α Q) {R₁ R₂ : Finset Q} (h : R₁ ⊆ R₂) :
    A.reachStep R₁ ⊆ A.reachStep R₂ := by
  intro q hq
  simp only [reachStep, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Bool.and_eq_true, optMem_eq_true_iff] at hq ⊢
  rcases hq with hq | ⟨⟨ql, qr, a⟩, ⟨h1, h2⟩, rfl⟩
  · exact Or.inl (h hq)
  · exact Or.inr ⟨(ql, qr, a), ⟨fun x hx => h (h1 x hx), fun y hy => h (h2 y hy)⟩, rfl⟩

private theorem iterate_reachStep_subset {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : DetTreeAutomaton α Q) {k m : ℕ} (h : k ≤ m) :
    (A.reachStep)^[k] ∅ ⊆ (A.reachStep)^[m] ∅ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (A.subset_reachStep _)

private theorem isReachable_of_mem_iterate_reachStep {α Q : Type*} [Fintype α] [Fintype Q]
    [DecidableEq Q] (A : DetTreeAutomaton α Q) :
    ∀ (k : ℕ) (q : Q), q ∈ (A.reachStep)^[k] ∅ → A.toTreeAutomaton.IsReachable q := by
  intro k
  induction k with
  | zero => intro q hq; simp at hq
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply'] at hq
    simp only [reachStep, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Bool.and_eq_true, optMem_eq_true_iff] at hq
    rcases hq with hq | ⟨⟨ql, qr, a⟩, ⟨h1, h2⟩, rfl⟩
    · exact ih q hq
    · have htl : ∃ tl : BinaryTree α, A.eval tl = ql := by
        cases ql with
        | none => exact ⟨.nil, by simp⟩
        | some x =>
          obtain ⟨t, ht⟩ := (A.toTreeAutomaton.isReachable_iff x).mp (ih x (h1 x rfl))
          exact ⟨t, (A.hasRun_iff_eval_eq t (some x)).mp ht⟩
      have htr : ∃ tr : BinaryTree α, A.eval tr = qr := by
        cases qr with
        | none => exact ⟨.nil, by simp⟩
        | some y =>
          obtain ⟨t, ht⟩ := (A.toTreeAutomaton.isReachable_iff y).mp (ih y (h2 y rfl))
          exact ⟨t, (A.hasRun_iff_eval_eq t (some y)).mp ht⟩
      obtain ⟨tl, htl⟩ := htl
      obtain ⟨tr, htr⟩ := htr
      rw [A.toTreeAutomaton.isReachable_iff]
      exact ⟨.node a tl tr, (A.hasRun_iff_eval_eq _ _).mpr (by simp [htl, htr])⟩

private theorem reachStep_reachableFinset_eq {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : DetTreeAutomaton α Q) :
    A.reachStep A.reachableFinset = A.reachableFinset := by
  by_contra hne
  have hstrict : ∀ k ≤ Fintype.card Q, k ≤ ((A.reachStep)^[k] ∅).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub : (A.reachStep)^[k] ∅ ⊆ (A.reachStep)^[k + 1] ∅ :=
        A.iterate_reachStep_subset (Nat.le_succ k)
      have hneq : (A.reachStep)^[k] ∅ ≠ (A.reachStep)^[k + 1] ∅ := by
        intro heq
        have hfix : ∀ m, (A.reachStep)^[k + m] ∅ = (A.reachStep)^[k] ∅ := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [show k + (m + 1) = (k + m) + 1 by omega, Function.iterate_succ_apply', ihm]
            rw [← Function.iterate_succ_apply' A.reachStep k ∅]
            exact heq.symm
        have h1 := hfix (Fintype.card Q - k)
        have h2 := hfix (Fintype.card Q - k + 1)
        have hk1 : k + (Fintype.card Q - k) = Fintype.card Q := by omega
        have hk2 : k + (Fintype.card Q - k + 1) = Fintype.card Q + 1 := by omega
        rw [hk1] at h1
        rw [hk2, Function.iterate_succ_apply'] at h2
        exact hne (by rw [reachableFinset, h2, h1])
      have hlt : ((A.reachStep)^[k] ∅).card < ((A.reachStep)^[k + 1] ∅).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩)
      have := ih (by omega)
      omega
  have hcard : Fintype.card Q ≤ A.reachableFinset.card := hstrict (Fintype.card Q) le_rfl
  have huniv : A.reachableFinset = Finset.univ := Finset.eq_univ_of_card _ (le_antisymm
    (Finset.card_le_univ _) hcard)
  apply hne
  exact Finset.Subset.antisymm (by rw [huniv]; exact Finset.subset_univ _) (A.subset_reachStep _)

/-- Exact correctness of `reachableFinset`:
`q ∈ A.reachableFinset ↔ A.toTreeAutomaton.IsReachable q`. -/
theorem mem_reachableFinset_iff {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : DetTreeAutomaton α Q) (q : Q) :
    q ∈ A.reachableFinset ↔ A.toTreeAutomaton.IsReachable q := by
  constructor
  · exact A.isReachable_of_mem_iterate_reachStep (Fintype.card Q) q
  · intro hreach
    obtain ⟨t, ht⟩ := (A.toTreeAutomaton.isReachable_iff q).mp hreach
    have hev : A.eval t = some q := (A.hasRun_iff_eval_eq t (some q)).mp ht
    have hall : ∀ (u : BinaryTree α) (r : Q), A.eval u = some r → r ∈ A.reachableFinset := by
      intro u
      induction u with
      | nil => intro r hr; simp at hr
      | node a l r ihl ihr =>
        intro s hs
        rw [eval_node, Option.some.injEq] at hs
        subst hs
        rw [← A.reachStep_reachableFinset_eq]
        simp only [reachStep, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Bool.and_eq_true, optMem_eq_true_iff]
        refine Or.inr ⟨(A.eval l, A.eval r, a), ⟨?_, ?_⟩, rfl⟩
        · intro ql hql
          exact ihl ql hql
        · intro qr hqr
          exact ihr qr hqr
    exact hall t q hev

/-! ### State Graph and Kosaraju-SCC Sink Characterization -/

/-- Adjacency list of the state graph `G_𝒜` (including `⊥`-siblings `none`), given vertex and
alphabet enumerations `qs : List Q` and `as : List α`. -/
def stateGraphAdj {α Q : Type*} (A : DetTreeAutomaton α Q) (qs : List Q) (as : List α) (q : Q) :
    List Q :=
  (none :: qs.map some).flatMap fun s =>
    as.flatMap fun a => [A.delta s (some q) a, A.delta (some q) s a]

theorem mem_stateGraphAdj_iff {α Q : Type*} {A : DetTreeAutomaton α Q}
    {qs : List Q} {as : List α} (hqs : ∀ q, q ∈ qs) (has : ∀ a, a ∈ as) {q q' : Q} :
    q' ∈ A.stateGraphAdj qs as q ↔
      ∃ (s : Option Q) (a : α), A.delta s (some q) a = q' ∨ A.delta (some q) s a = q' := by
  simp only [stateGraphAdj, List.mem_flatMap, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨s, _, a, _, rfl | rfl⟩
    · exact ⟨s, a, Or.inl rfl⟩
    · exact ⟨s, a, Or.inr rfl⟩
  · rintro ⟨s, a, h | h⟩
    · refine ⟨s, ?_, a, has a, Or.inl h.symm⟩
      cases s with
      | none => exact Or.inl rfl
      | some r => exact Or.inr ⟨r, hqs r, rfl⟩
    · refine ⟨s, ?_, a, has a, Or.inr h.symm⟩
      cases s with
      | none => exact Or.inl rfl
      | some r => exact Or.inr ⟨r, hqs r, rfl⟩

/-- The total adjacency-list length of `G_𝒜` is `2 |Q| (|Q| + 1) |Σ|`, which is linear in the
size `(|Q| + 1)² |Σ|` of the transition table `δ`. -/
theorem outDegreeSum_stateGraphAdj {α Q : Type*} (A : DetTreeAutomaton α Q)
    (qs : List Q) (as : List α) :
    outDegreeSum (A.stateGraphAdj qs as) qs =
      qs.length * ((qs.length + 1) * (as.length * 2)) := by
  have hlen : ∀ q : Q, (A.stateGraphAdj qs as q).length = (qs.length + 1) * (as.length * 2) := by
    intro q
    simp only [stateGraphAdj, List.length_flatMap, List.map_cons, List.map_map,
      List.sum_cons, List.length_cons, List.length_nil]
    have h2 : (as.map fun _ => 0 + 1 + 1).sum = as.length * 2 := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul]
    rw [h2]
    simp only [Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul]
    ring
  unfold outDegreeSum
  have hrew : qs.map (fun q => (A.stateGraphAdj qs as q).length) =
      qs.map (fun _ => (qs.length + 1) * (as.length * 2)) :=
    List.map_congr_left fun q _ => hlen q
  rw [hrew, List.map_const', List.sum_replicate, smul_eq_mul]

/-- General graph-theoretic equivalence between having a nonempty sink inside `P` and having a
bottom SCC (with no outgoing edges) inside `P`, using
`Cslib.Algorithms.Lean.DFS.IsSCCCondensation`. -/
theorem exists_sink_subset_iff_exists_bottom_scc {Q : Type*}
    {adj : Q → List Q} {comps : List (List Q)} (hcond : IsSCCCondensation adj comps)
    (P : Q → Prop) :
    (∃ V : Set Q, V.Nonempty ∧ (∀ q ∈ V, ∀ q', Edge adj q q' → q' ∈ V) ∧ (∀ q ∈ V, P q)) ↔
      ∃ c ∈ comps, (∀ q ∈ c, ∀ q' ∈ adj q, q' ∈ c) ∧ (∀ q ∈ c, P q) := by
  classical
  constructor
  · rintro ⟨V, hVne, hVsink, hVP⟩
    have hreach_mem : ∀ {u v : Q}, u ∈ V → Relation.ReflTransGen (Edge adj) u v → v ∈ V := by
      intro u v hu huv
      induction huv with
      | refl => exact hu
      | tail _ hbc ih => exact hVsink _ ih _ hbc
    -- Choose a vertex `q* ∈ V` whose component index is maximal among all vertices of `V`.
    have hfin : (indexComponents comps '' V).Finite :=
      Set.Finite.subset (Set.finite_lt_nat comps.length) fun _ ⟨q, _, hq⟩ =>
        hq ▸ hcond.indexComponents_lt q
    have hne_img : (indexComponents comps '' V).Nonempty := hVne.image _
    obtain ⟨m, hm_mem, hm_max⟩ := hfin.exists_maximal hne_img
    obtain ⟨q₀, hq₀V, hq₀idx⟩ := hm_mem
    have hi : indexComponents comps q₀ < comps.length := hcond.indexComponents_lt q₀
    let c := comps[indexComponents comps q₀]'hi
    have hc_mem : c ∈ comps := List.getElem_mem hi
    have hq₀c : q₀ ∈ c := hcond.mem_getElem_indexComponents q₀
    have hc_sub_V : ∀ r ∈ c, r ∈ V := by
      intro r hr
      have hsc : StronglyConnected adj q₀ r := (hcond.same_comp_iff q₀ r).mp ⟨c, hc_mem, hq₀c, hr⟩
      exact hreach_mem hq₀V hsc.1
    refine ⟨c, hc_mem, ?_, fun r hr => hVP r (hc_sub_V r hr)⟩
    intro u hu v hv
    have huV : u ∈ V := hc_sub_V u hu
    have hvV : v ∈ V := hVsink u huV v hv
    have hidx_u : indexComponents comps u = m := by
      have hsc : StronglyConnected adj q₀ u := (hcond.same_comp_iff q₀ u).mp ⟨c, hc_mem, hq₀c, hu⟩
      rw [← hq₀idx]
      exact ((hcond.indexComponents_eq_iff q₀ u).mpr hsc).symm
    have hle : m ≤ indexComponents comps v := hidx_u ▸ hcond.indexComponents_le_of_edge hv
    have hge : indexComponents comps v ≤ m :=
      le_of_not_gt fun hgt =>
        not_lt_of_ge (hm_max (Set.mem_image_of_mem _ hvV) hgt.le) hgt
    have heq_idx : indexComponents comps u = indexComponents comps v := by omega
    have hsc_uv : StronglyConnected adj u v := (hcond.indexComponents_eq_iff u v).mp heq_idx
    have hsc_q₀v : StronglyConnected adj q₀ v :=
      ((hcond.same_comp_iff q₀ u).mp ⟨c, hc_mem, hq₀c, hu⟩).trans hsc_uv
    have hv_in : v ∈ comps[indexComponents comps v]'(hcond.indexComponents_lt v) :=
      hcond.mem_getElem_indexComponents v
    have hidx_eq : indexComponents comps v = indexComponents comps q₀ := by omega
    simpa [c, hidx_eq] using hv_in
  · rintro ⟨c, hc, hclosed, hP⟩
    obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil c (hcond.ne_nil c hc)
    exact ⟨{ q | q ∈ c }, ⟨q₀, hq₀⟩, fun q hq q' hqq' => hclosed q hq q' hqq', hP⟩

/-- Computable Kosaraju-SCC decision procedure for sparseness (`ℙ_lim(L) = 0`) of a reduced
complete deterministic tree automaton given vertex/alphabet lists `qs` and `as`. -/
def decideSparseOnList {α Q : Type*} [DecidableEq Q]
    (A : DetTreeAutomaton α Q) [DecidablePred (· ∈ A.accept)]
    (qs : List Q) (as : List α) : Bool :=
  let adj := A.stateGraphAdj qs as
  (sccs adj qs).any fun c =>
    c.all fun q => (adj q).all (· ∈ c) && decide (q ∉ A.accept)

/-- Computable Kosaraju-SCC decision procedure for denseness (`ℙ_lim(L) = 1`) of a reduced
complete deterministic tree automaton given vertex/alphabet lists `qs` and `as`. -/
def decideDenseOnList {α Q : Type*} [DecidableEq Q]
    (A : DetTreeAutomaton α Q) [DecidablePred (· ∈ A.accept)]
    (qs : List Q) (as : List α) : Bool :=
  let adj := A.stateGraphAdj qs as
  (sccs adj qs).any fun c =>
    c.all fun q => (adj q).all (· ∈ c) && decide (q ∈ A.accept)

theorem decideSparseOnList_eq_true_iff {α Q : Type*} [Fintype α] [Nonempty α] [Finite Q]
    [DecidableEq Q] (A : DetTreeAutomaton α Q) [DecidablePred (· ∈ A.accept)]
    (hred : A.IsReduced) {qs : List Q} {as : List α}
    (hqs : ∀ q, q ∈ qs) (has : ∀ a, a ∈ as) :
    A.decideSparseOnList qs as = true ↔ IsSparseTreeLang A.language := by
  rw [(thm_tree_condition A hred).out 1 3 rfl rfl]
  have hcond := isSCCCondensation_sccs (adj := A.stateGraphAdj qs as) hqs
  have hsink_eq : ∀ V : Set Q, A.IsSink V ↔
      (∀ q ∈ V, ∀ q', Edge (A.stateGraphAdj qs as) q q' → q' ∈ V) := by
    intro V
    rw [A.isSink_iff]
    constructor
    · intro h q hq q' hqq'
      obtain ⟨s, a, h1 | h2⟩ := (A.mem_stateGraphAdj_iff hqs has).mp hqq'
      · exact h1 ▸ (h q hq s a).1
      · exact h2 ▸ (h q hq s a).2
    · intro h q hq s a
      constructor
      · exact h q hq _ ((A.mem_stateGraphAdj_iff hqs has).mpr ⟨s, a, Or.inl rfl⟩)
      · exact h q hq _ ((A.mem_stateGraphAdj_iff hqs has).mpr ⟨s, a, Or.inr rfl⟩)
  have hiff := exists_sink_subset_iff_exists_bottom_scc hcond (fun q => q ∉ A.accept)
  have hdisj : ∀ V : Set Q, Disjoint V A.accept ↔ ∀ q ∈ V, q ∉ A.accept := fun V =>
    Set.disjoint_left
  simp only [decideSparseOnList, List.any_eq_true, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, forall_and]
  rw [← hiff]
  constructor
  · rintro ⟨V, hne, hcl, hP⟩
    exact ⟨V, hne, (hsink_eq V).mpr hcl, (hdisj V).mpr hP⟩
  · rintro ⟨V, hne, hs, hd⟩
    exact ⟨V, hne, (hsink_eq V).mp hs, (hdisj V).mp hd⟩

theorem decideDenseOnList_eq_true_iff {α Q : Type*} [Fintype α] [Nonempty α] [Finite Q]
    [DecidableEq Q] (A : DetTreeAutomaton α Q) [DecidablePred (· ∈ A.accept)]
    (hred : A.IsReduced) {qs : List Q} {as : List α}
    (hqs : ∀ q, q ∈ qs) (has : ∀ a, a ∈ as) :
    A.decideDenseOnList qs as = true ↔ HasAsymptoticDensity A.language 1 := by
  rw [(remark_tree_density_one A hred).out 1 3 rfl rfl]
  have hcond := isSCCCondensation_sccs (adj := A.stateGraphAdj qs as) hqs
  have hsink_eq : ∀ V : Set Q, A.IsSink V ↔
      (∀ q ∈ V, ∀ q', Edge (A.stateGraphAdj qs as) q q' → q' ∈ V) := by
    intro V
    rw [A.isSink_iff]
    constructor
    · intro h q hq q' hqq'
      obtain ⟨s, a, h1 | h2⟩ := (A.mem_stateGraphAdj_iff hqs has).mp hqq'
      · exact h1 ▸ (h q hq s a).1
      · exact h2 ▸ (h q hq s a).2
    · intro h q hq s a
      constructor
      · exact h q hq _ ((A.mem_stateGraphAdj_iff hqs has).mpr ⟨s, a, Or.inl rfl⟩)
      · exact h q hq _ ((A.mem_stateGraphAdj_iff hqs has).mpr ⟨s, a, Or.inr rfl⟩)
  have hiff := exists_sink_subset_iff_exists_bottom_scc hcond (fun q => q ∈ A.accept)
  simp only [decideDenseOnList, List.any_eq_true, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, forall_and]
  rw [← hiff]
  constructor
  · rintro ⟨V, hne, hcl, hP⟩
    exact ⟨V, hne, (hsink_eq V).mpr hcl, hP⟩
  · rintro ⟨V, hne, hs, hsub⟩
    exact ⟨V, hne, (hsink_eq V).mp hs, hsub⟩

end DetTreeAutomaton

/-! ### Corollary 3.9 (`cor:trees:decidable`): Decidability for Finite Tree Automata -/

/-- **Corollary 3.9** (`cor:trees:decidable`, `main.tex:868-874`): given a finite complete
deterministic tree automaton `A` over a finite nonempty alphabet `α`, it is decidable whether
`ℙ_lim(L(A)) = 0` (via `decideSparseOnList` on `A.reduce`). -/
def cor_trees_decidable_sparse {α Q : Type*} [Fintype α] [Nonempty α] [Fintype Q] [DecidableEq Q]
    (A : DetTreeAutomaton α Q) [DecidablePred (· ∈ A.accept)] :
    Decidable (IsSparseTreeLang A.language) := by
  let R := A.reachableFinset
  have hdecR : ∀ q : Q, Decidable (A.toTreeAutomaton.IsReachable q) := fun q =>
    decidable_of_iff (q ∈ R) (A.mem_reachableFinset_iff q)
  have hfinR : Fintype { q : Q // A.toTreeAutomaton.IsReachable q } :=
    @Subtype.fintype Q _ hdecR _
  let _ : Fintype { q : Q // A.toTreeAutomaton.IsReachable q } := hfinR
  have hiff : IsSparseTreeLang A.language ↔
      ∃ V : Finset { q : Q // A.toTreeAutomaton.IsReachable q },
        V.Nonempty ∧
        (∀ q ∈ V, ∀ (s : Option { q : Q // A.toTreeAutomaton.IsReachable q }) (a : α),
          A.reduce.delta s (some q) a ∈ V ∧ A.reduce.delta (some q) s a ∈ V) ∧
        (∀ q ∈ V, q.1 ∉ A.accept) := by
    rw [← A.language_reduce, (thm_tree_condition A.reduce A.isReduced_reduce).out 1 3 rfl rfl]
    constructor
    · rintro ⟨V, hne, hsink, hdisj⟩
      classical
      let Vf : Finset { q : Q // A.toTreeAutomaton.IsReachable q } :=
        Finset.univ.filter (· ∈ V)
      refine ⟨Vf, ?_, ?_, ?_⟩
      · obtain ⟨q, hq⟩ := hne
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
      · intro q hq s a
        have hqV : q ∈ V := (Finset.mem_filter.mp hq).2
        have h := (A.reduce.isSink_iff V).mp hsink q hqV s a
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
      · intro q hq hacc
        exact Set.disjoint_left.mp hdisj (Finset.mem_filter.mp hq).2
          ((A.mem_reduce_accept q).mpr hacc)
    · rintro ⟨V, hne, hcl, hrej⟩
      refine ⟨(V : Set _), Finset.coe_nonempty.mpr hne, ?_, Set.disjoint_left.mpr fun q hq hacc =>
        hrej q hq ((A.mem_reduce_accept q).mp hacc)⟩
      rw [A.reduce.isSink_iff]
      exact hcl
  exact decidable_of_iff' _ hiff

/-- **Corollary 3.9** (`cor:trees:decidable`, `main.tex:868-874`): given a finite complete
deterministic tree automaton `A` over a finite nonempty alphabet `α`, it is decidable whether
`ℙ_lim(L(A)) = 1`. -/
def cor_trees_decidable_dense {α Q : Type*} [Fintype α] [Nonempty α] [Fintype Q] [DecidableEq Q]
    (A : DetTreeAutomaton α Q) [DecidablePred (· ∈ A.accept)] :
    Decidable (HasAsymptoticDensity A.language 1) := by
  let R := A.reachableFinset
  have hdecR : ∀ q : Q, Decidable (A.toTreeAutomaton.IsReachable q) := fun q =>
    decidable_of_iff (q ∈ R) (A.mem_reachableFinset_iff q)
  have hfinR : Fintype { q : Q // A.toTreeAutomaton.IsReachable q } :=
    @Subtype.fintype Q _ hdecR _
  let _ : Fintype { q : Q // A.toTreeAutomaton.IsReachable q } := hfinR
  have hiff : HasAsymptoticDensity A.language 1 ↔
      ∃ V : Finset { q : Q // A.toTreeAutomaton.IsReachable q },
        V.Nonempty ∧
        (∀ q ∈ V, ∀ (s : Option { q : Q // A.toTreeAutomaton.IsReachable q }) (a : α),
          A.reduce.delta s (some q) a ∈ V ∧ A.reduce.delta (some q) s a ∈ V) ∧
        (∀ q ∈ V, q.1 ∈ A.accept) := by
    rw [← A.language_reduce, (remark_tree_density_one A.reduce A.isReduced_reduce).out 1 3 rfl rfl]
    constructor
    · rintro ⟨V, hne, hsink, hsub⟩
      classical
      let Vf : Finset { q : Q // A.toTreeAutomaton.IsReachable q } :=
        Finset.univ.filter (· ∈ V)
      refine ⟨Vf, ?_, ?_, ?_⟩
      · obtain ⟨q, hq⟩ := hne
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
      · intro q hq s a
        have hqV : q ∈ V := (Finset.mem_filter.mp hq).2
        have h := (A.reduce.isSink_iff V).mp hsink q hqV s a
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
      · intro q hq
        exact (A.mem_reduce_accept q).mp (hsub (Finset.mem_filter.mp hq).2)
    · rintro ⟨V, hne, hcl, hacc⟩
      refine ⟨(V : Set _), Finset.coe_nonempty.mpr hne, ?_,
        fun q hq => (A.mem_reduce_accept q).mpr (hacc q hq)⟩
      rw [A.reduce.isSink_iff]
      exact hcl
  exact decidable_of_iff' _ hiff

/-! ### Counterexamples and `Ω(n²)` Lower Bound for Corollary 3.9 -/

/-- Counterexample showing `s ∈ Q` alone (omitting `s = ⊥` in `G_𝒜` at `main.tex:877`) fails:
on a 2-state reduced complete deterministic automaton, `{false}` has no outgoing edges when
`s` ranges only over `Q`, yet `δ(false, ⊥, a) = true ∈ A.accept` makes `L(A)` non-sparse. -/
theorem counterexample_cor_trees_decidable_missing_bot :
    ∃ (A : DetTreeAutomaton (Fin 2) Bool),
      A.IsReduced ∧
      (∀ (s : Bool) (a : Fin 2),
        A.delta (some s) (some false) a = false ∧ A.delta (some false) (some s) a = false) ∧
      false ∉ A.accept ∧
      ¬ IsSparseTreeLang A.language := by
  let A : DetTreeAutomaton (Fin 2) Bool :=
    { delta := fun ql qr _ =>
        match ql, qr with
        | none, none => false
        | some false, none => true
        | none, some false => true
        | some true, some true => true
        | some true, none => true
        | none, some true => true
        | some false, some _ => false
        | some _, some false => false
      accept := {true} }
  refine ⟨A, ?_, ?_, by simp [A], ?_⟩
  · rw [A.isReduced_iff]
    intro q
    cases q with
    | false => exact ⟨.node 0 .nil .nil, by simp [A]⟩
    | true => exact ⟨.node 0 (.node 0 .nil .nil) .nil, by simp [A]⟩
  · intro s a
    cases s <;> simp [A]
  · intro hsparse
    have hforb := ((thm_tree_condition A (by
      rw [A.isReduced_iff]
      intro q
      cases q with
      | false => exact ⟨.node 0 .nil .nil, by simp [A]⟩
      | true => exact ⟨.node 0 (.node 0 .nil .nil) .nil, by simp [A]⟩)).out 1 3 rfl rfl).mp hsparse
    obtain ⟨V, ⟨q, hqV⟩, hVsink, hdisj⟩ := hforb
    cases q with
    | true => exact Set.disjoint_left.mp hdisj hqV (Set.mem_singleton true)
    | false =>
      have htrue : true ∈ V := ((A.isSink_iff V).mp hVsink false hqV none 0).2
      exact Set.disjoint_left.mp hdisj htrue (Set.mem_singleton true)

/-- Counterexample showing unreduced deterministic tree automata must be reduced first:
a 2-state complete deterministic automaton has a rejecting sink `{false}` (disjoint from
`A.accept = {true}`), yet `false` is unreachable and `ℙ_lim(L(A)) = 1`. -/
theorem counterexample_cor_trees_decidable_unreduced :
    ∃ (A : DetTreeAutomaton (Fin 2) Bool),
      (∃ V : Set Bool, V.Nonempty ∧ A.IsSink V ∧ Disjoint V A.accept) ∧
      HasAsymptoticDensity A.language 1 := by
  let A : DetTreeAutomaton (Fin 2) Bool :=
    { delta := fun ql qr _ =>
        if ql = some false ∨ qr = some false then false else true
      accept := {true} }
  have heval_true : ∀ t : BinaryTree (Fin 2), t ≠ .nil → A.eval t = some true := by
    intro t ht
    induction t with
    | nil => exact absurd rfl ht
    | node a l r ihl ihr =>
      rw [DetTreeAutomaton.eval_node]
      cases l with
      | nil =>
        cases r with
        | nil => simp [A]
        | node _ _ _ => rw [DetTreeAutomaton.eval_nil, ihr (by simp)]; simp [A]
      | node _ _ _ =>
        cases r with
        | nil => rw [ihl (by simp), DetTreeAutomaton.eval_nil]; simp [A]
        | node _ _ _ => rw [ihl (by simp), ihr (by simp)]; simp [A]
  refine ⟨A, ⟨{false}, Set.singleton_nonempty false, ?_, by simp [A]⟩, ?_⟩
  · rw [A.isSink_iff]
    intro q hq q' a
    rw [Set.mem_singleton_iff] at hq
    subst hq
    simp [A]
  · rw [hasAsymptoticDensity_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have heq : probTree n A.language = probTree n (Set.univ : Set (BinaryTree (Fin 2))) := by
      classical
      rw [probTree_eq_card_div, probTree_eq_card_div]
      have hfilt : (labelledTreesOfSize (Fin 2) n).filter (· ∈ A.language) =
          (labelledTreesOfSize (Fin 2) n).filter
            (· ∈ (Set.univ : Set (BinaryTree (Fin 2)))) := by
        refine Finset.filter_congr fun t ht => ?_
        have hne : t ≠ .nil := numNodes_pos_iff.mp (by rw [mem_labelledTreesOfSize.mp ht]; omega)
        rw [DetTreeAutomaton.mem_language_iff, heval_true t hne]
        simp [A]
      rw [hfilt]
    rw [heq, probTree_univ]

/-- **`Ω(n²)` adversary query lower bound** against the `O(n)` time claim in Corollary 3.9
(`main.tex:872, 893`): for every `m ≥ 1` (`n = 2m` states) and any set `S` of fewer than `m²`
queried transition triples `(ql, qr, a)`, there exist two reduced complete deterministic tree
automata `A₀, A₁` on `Fin (2 * m)` with identical accepting sets and identical transitions on
all triples in `S`, such that `L(A₀)` is sparse while `L(A₁)` is not sparse. -/
theorem cor_trees_decidable_query_lower_bound {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Option (Fin (2 * m)) × Option (Fin (2 * m)) × Fin 2))
    (hS : S.card < m ^ 2) :
    ∃ (A₀ A₁ : DetTreeAutomaton (Fin 2) (Fin (2 * m))),
      A₀.IsReduced ∧ A₁.IsReduced ∧
      A₀.accept = A₁.accept ∧
      (∀ t ∈ S, A₀.delta t.1 t.2.1 t.2.2 = A₁.delta t.1 t.2.1 t.2.2) ∧
      IsSparseTreeLang A₀.language ∧ ¬ IsSparseTreeLang A₁.language := by
  let q0 : Fin (2 * m) := ⟨0, by omega⟩
  let qm : Fin (2 * m) := ⟨m, by omega⟩
  let nextState : Fin (2 * m) → Fin (2 * m) := fun i =>
    if h : i.1 + 1 < 2 * m then ⟨i.1 + 1, h⟩ else qm
  let delta0 : Option (Fin (2 * m)) → Option (Fin (2 * m)) → Fin 2 → Fin (2 * m) :=
    fun ql qr _ =>
      match ql, qr with
      | none, none => q0
      | some i, none => nextState i
      | none, some j => if j.1 < m then q0 else qm
      | some i, some j => if i.1 < m ∧ j.1 < m then q0 else qm
  let acc : Set (Fin (2 * m)) := { q | q.1 < m }
  let A₀ : DetTreeAutomaton (Fin 2) (Fin (2 * m)) := ⟨delta0, acc⟩
  -- Count `m²` candidate triples `(some i, some j, 0)` with `i, j ∈ [m, 2m)`.
  let rejStates : Finset (Fin (2 * m)) := Finset.univ.filter (fun q => m ≤ q.1)
  have hrej_card : rejStates.card = m := by
    let f : Fin m ↪ Fin (2 * m) :=
      ⟨fun k => ⟨m + k.1, by omega⟩, fun k₁ k₂ h => by
        simp only [Fin.mk.injEq] at h
        exact Fin.ext (by omega)⟩
    have hEq : rejStates = Finset.univ.map f := by
      ext q
      simp only [rejStates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hq
        refine ⟨⟨q.1 - m, by omega⟩, ?_⟩
        apply Fin.ext
        change m + (q.1 - m) = q.1
        omega
      · rintro ⟨k, rfl⟩
        change m ≤ m + k.1
        omega
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let cand : Finset (Option (Fin (2 * m)) × Option (Fin (2 * m)) × Fin 2) :=
    (rejStates ×ˢ rejStates).image fun p => (some p.1, some p.2, (0 : Fin 2))
  have hcand_card : cand.card = m ^ 2 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_product, hrej_card, sq]
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      exact Prod.ext h.1 h.2.1
  have hnot_sub : ¬ cand ⊆ S := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨t, ht_cand, ht_notS⟩ := Finset.not_subset.mp hnot_sub
  simp only [cand, Finset.mem_image, Finset.mem_product, rejStates, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists] at ht_cand
  obtain ⟨iStar, jStar, ⟨hiStar, hjStar⟩, rfl⟩ := ht_cand
  let A₁ : DetTreeAutomaton (Fin 2) (Fin (2 * m)) :=
    { delta := fun ql qr a =>
        if ql = some iStar ∧ qr = some jStar ∧ a = 0 then q0 else delta0 ql qr a
      accept := acc }
  have hred_chain : ∀ (A : DetTreeAutomaton (Fin 2) (Fin (2 * m))),
      A.delta none none 0 = q0 →
      (∀ i : Fin (2 * m), A.delta (some i) none 0 = nextState i) →
      A.IsReduced := by
    intro A h0 hstep
    rw [A.isReduced_iff]
    have hind : ∀ (k : ℕ) (hk : k < 2 * m), ∃ t : BinaryTree (Fin 2),
        A.eval t = some ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact ⟨.node 0 .nil .nil, by simp [h0, q0]⟩
      | succ k ih =>
        intro hk
        obtain ⟨t, ht⟩ := ih (by omega)
        refine ⟨.node 0 t .nil, ?_⟩
        simp only [DetTreeAutomaton.eval_node, DetTreeAutomaton.eval_nil, ht, hstep, nextState,
          hk, ↓reduceDIte]
    intro q
    exact hind q.1 q.2
  have hred₀ : A₀.IsReduced := hred_chain A₀ rfl (fun _ => rfl)
  have hred₁ : A₁.IsReduced := hred_chain A₁ (by simp [A₁, delta0]) (fun _ => by simp [A₁, delta0])
  have hsparse₀ : IsSparseTreeLang A₀.language := by
    rw [(thm_tree_condition A₀ hred₀).out 1 3 rfl rfl]
    refine ⟨{ q : Fin (2 * m) | m ≤ q.1 }, ⟨qm, by change m ≤ m; exact le_rfl⟩, ?_, ?_⟩
    · rw [A₀.isSink_iff]
      intro q hq q' a
      have hq' : m ≤ q.1 := hq
      cases q' with
      | none =>
        constructor
        · simp [A₀, delta0, show ¬ q.1 < m by omega, qm]
        · simp only [A₀, delta0, nextState, Set.mem_ofPred_eq]
          split_ifs with hlt
          · simp only; omega
          · exact le_rfl
      | some r =>
        constructor
        · simp [A₀, delta0, show ¬ q.1 < m by omega, qm]
        · simp [A₀, delta0, show ¬ q.1 < m by omega, qm]
    · rw [Set.disjoint_left]
      intro q hq hacc
      simp only [Set.mem_ofPred_eq, A₀, acc] at hq hacc
      omega
  have hnot_sparse₁ : ¬ IsSparseTreeLang A₁.language := by
    intro hsp
    obtain ⟨V, ⟨q, hqV⟩, hVsink, hdisj⟩ := ((thm_tree_condition A₁ hred₁).out 1 3 rfl rfl).mp hsp
    have hV_rej : ∀ r ∈ V, m ≤ r.1 := by
      intro r hrV
      by_contra hlt
      exact Set.disjoint_left.mp hdisj hrV (by simp [A₁, acc]; omega)
    have hnext_mem : ∀ r ∈ V, nextState r ∈ V := by
      intro r hrV
      have h := ((A₁.isSink_iff V).mp hVsink r hrV none 0).2
      simpa [A₁, delta0] using h
    -- Starting from `q ∈ V`, iterating `nextState` reaches `qm`, and then every state in `[m, 2m)`.
    have hqm_mem : qm ∈ V := by
      have hreach_qm : ∀ d (r : Fin (2 * m)), r.1 + d = 2 * m → r ∈ V → qm ∈ V := by
        intro d
        induction d with
        | zero => intro r hr; omega
        | succ d ih =>
          intro r hr hrV
          have hnr := hnext_mem r hrV
          dsimp only [nextState] at hnr
          split_ifs at hnr with hlt
          · exact ih ⟨r.1 + 1, hlt⟩ (by change r.1 + 1 + d = 2 * m; omega) hnr
          · exact hnr
      exact hreach_qm (2 * m - q.1) q (by omega) hqV
    have hall_rej : ∀ k (hk : m + k < 2 * m), (⟨m + k, hk⟩ : Fin (2 * m)) ∈ V := by
      intro k
      induction k with
      | zero => intro hk; exact hqm_mem
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := hnext_mem ⟨m + k, by omega⟩ hprev
        dsimp only [nextState] at hstep
        have hlt : m + k + 1 < 2 * m := by omega
        simp only [hlt, ↓reduceDIte] at hstep
        exact hstep
    have hiStar_mem : iStar ∈ V := by
      have hk : m + (iStar.1 - m) < 2 * m := by omega
      have h := hall_rej (iStar.1 - m) hk
      convert h using 1
      apply Fin.ext
      change iStar.1 = m + (iStar.1 - m)
      omega
    have hq0_mem : q0 ∈ V := by
      have h := ((A₁.isSink_iff V).mp hVsink iStar hiStar_mem (some jStar) 0).2
      simpa [A₁] using h
    have := hV_rej q0 hq0_mem
    simp only [q0] at this
    omega
  refine ⟨A₀, A₁, hred₀, hred₁, rfl, ?_, hsparse₀, hnot_sparse₁⟩
  intro u hu
  have hne : u ≠ (some iStar, some jStar, (0 : Fin 2)) := fun h => ht_notS (h ▸ hu)
  simp only [A₀, A₁]
  split_ifs with hcond
  · exfalso
    apply hne
    rcases u with ⟨u1, u2, u3⟩
    rcases hcond with ⟨rfl, rfl, rfl⟩
    rfl
  · rfl

end Papers.arxiv_2507_03465
