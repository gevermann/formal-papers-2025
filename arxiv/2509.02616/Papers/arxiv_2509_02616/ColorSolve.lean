module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Manas, "Sorting with constraints",
   arXiv:2509.02616, https://arxiv.org/abs/2509.02616. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import Cslib.Algorithms.Lean.Query.Sort.Merge.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Relation
public import Papers.arxiv_2509_02616.Defs

import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.QueriedPairs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Generalized Sorting via the Chromatic Number `χ(H)` (`ColorSolve`)

Formalization of Section 3 (`AddEdges`, `ColorSolve`, Lemmas 3.1–3.3, Corollary 3.4, and Section 2
Item 1) of A. Manas, "Sorting with constraints" (`arXiv:2509.02616`).

## Main definitions

- `Papers.arxiv_2509_02616.addEdges`: prose-consistent two-pointer algorithm `AddEdges(i, j)`
  (`main.tex:105–130`).
- `Papers.arxiv_2509_02616.colorSolveAux`: constructs the auxiliary digraph `A` via `MergeSort`
  on color classes and `AddEdges` across ordered pairs of color classes.
- `Papers.arxiv_2509_02616.colorSolve`: full algorithm `ColorSolve` (`main.tex:134–161`).
- `Papers.arxiv_2509_02616.colorSolveByChromaticNumber`: `ColorSolve` instantiated at
  `k = χ(H)`.
- `Papers.arxiv_2509_02616.addEdgesLiteral`: literal-pseudocode variant of `AddEdges` with the
  inverted `probe = 1` break condition of `main.tex:113`, used to verify the formalization note.

## Main results

- `Papers.arxiv_2509_02616.lem_3_1`: every edge `(u, v)` of `D` has a directed path in `A`.
- `Papers.arxiv_2509_02616.colorSolve_correct`: `ColorSolve` recovers `D` exactly using only
  valid edges of `G`.
- `Papers.arxiv_2509_02616.lem_3_2`: total `MergeSort` probes are at most `n * Nat.clog 2 n`
  (`O(n log n)`).
- `Papers.arxiv_2509_02616.lem_3_3`: `AddEdges(i, j)` makes at most `|S_i| + |S_j|` probes.
- `Papers.arxiv_2509_02616.cor_3_4`: all `AddEdges` calls together make at most `2 * (k - 1) * n`
  probes (`O(n k)`).
- `Papers.arxiv_2509_02616.colorSolve_queries_le` and
  `Papers.arxiv_2509_02616.colorSolveByChromaticNumber_queries_le_real`: combined
  `O(n log n + n χ(H))` probe bound.
- `Papers.arxiv_2509_02616.addEdgesLiteral_counterexample` and
  `Papers.arxiv_2509_02616.colorSolveAux_not_subgraph_counterexample`: formalization-note
  counterexamples on a 3-vertex connected Hamiltonian instance with `χ(H) = 2`.
-/

public section

namespace Papers.arxiv_2509_02616

open Cslib Cslib.FreeM Cslib.Query

section SeqFin

variable {V : Type}

/-- Sequentially run a `Fin m`-indexed family of `FreeM (LEQuery V)` programs and return the
collected function of outputs. -/
def seqFinM {α : Type} : ∀ {m : ℕ}, (Fin m → FreeM (LEQuery V) α) →
    FreeM (LEQuery V) (Fin m → α)
  | 0, _ => pure Fin.elim0
  | m + 1, f => do
    let x ← f 0
    let xs ← seqFinM (fun i : Fin m ↦ f i.succ)
    pure (Fin.cons x xs)

/-- Evaluating `seqFinM f` evaluates each coordinate pointwise. -/
theorem eval_seqFinM {α : Type} (oracle : {ι : Type} → LEQuery V ι → ι) :
    ∀ {m : ℕ} (f : Fin m → FreeM (LEQuery V) α),
      (seqFinM f).eval oracle = fun i ↦ (f i).eval oracle
  | 0, f => by
    funext i
    exact Fin.elim0 i
  | m + 1, f => by
    simp only [seqFinM, FreeM.eval_bind, FreeM.eval_pure]
    rw [eval_seqFinM oracle (fun i : Fin m ↦ f i.succ)]
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl

/-- The query count of `seqFinM f` is the sum of query counts of its components. -/
theorem countQueries_seqFinM {α : Type} (oracle : {ι : Type} → LEQuery V ι → ι) :
    ∀ {m : ℕ} (f : Fin m → FreeM (LEQuery V) α),
      (seqFinM f).countQueries oracle = ∑ i : Fin m, (f i).countQueries oracle
  | 0, _ => by
    simp only [seqFinM, FreeM.countQueries_pure, Finset.univ_eq_empty, Finset.sum_empty]
  | m + 1, f => by
    have hstep : (seqFinM f).countQueries oracle =
        (f 0).countQueries oracle +
          (seqFinM (fun i : Fin m ↦ f i.succ)).countQueries oracle := by
      simp only [seqFinM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    rw [hstep, countQueries_seqFinM oracle (fun i : Fin m ↦ f i.succ), Fin.sum_univ_succ]

/-- `seqFinM f` makes only valid probes if every component program `f i` does. -/
theorem onlyValidProbes_seqFinM {α : Type} {G : SimpleGraph V}
    (oracle : {ι : Type} → LEQuery V ι → ι) :
    ∀ {m : ℕ} {f : Fin m → FreeM (LEQuery V) α},
      (∀ i, OnlyValidProbes G oracle (f i)) → OnlyValidProbes G oracle (seqFinM f)
  | 0, _, _ => onlyValidProbes_pure G oracle Fin.elim0
  | m + 1, f, hf => by
    refine onlyValidProbes_bind (hf 0) ?_
    refine onlyValidProbes_bind (onlyValidProbes_seqFinM oracle (fun i ↦ hf i.succ)) ?_
    exact onlyValidProbes_pure G oracle _

end SeqFin

/-! ### Algorithm `AddEdges` (Prose-Consistent) -/

section AddEdges

variable {V : Type}

/-- Inner right-to-left scan of `AddEdges` (`main.tex:111–117`, prose-consistent per
`main.tex:130`): scans indices `x < k` of chain `ci` in decreasing order, probing only neighbors of
`u` in `G`, updating `r` to `x` while `probe(u, ci[x]) = true` (`u ≺ ci[x]`), and breaking once
`probe(u, ci[x]) = false` (`ci[x] ≺ u`). -/
def addEdgesScan (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (ci : List V) :
    ℕ → ℕ → FreeM (LEQuery V) ℕ
  | 0, r => pure r
  | k + 1, r =>
    if hk : k < ci.length then
      if G.Adj u ci[k] then do
        let c ← LEQuery.ask u ci[k]
        if c then
          addEdgesScan G u ci k k
        else
          pure r
      else
        addEdgesScan G u ci k r
    else
      addEdgesScan G u ci k r

/-- Outer decreasing-`L` loop of `AddEdges` (`main.tex:110–121`), given the reverse of chain `cj`
and the current pointer `r` into `ci`. -/
def addEdgesLoop (G : SimpleGraph V) [DecidableRel G.Adj] (ci : List V) :
    List V → ℕ → FreeM (LEQuery V) (List (V × V))
  | [], _ => pure []
  | u :: rest, r => do
    let r' ← addEdgesScan G u ci r r
    let tail ← addEdgesLoop G ci rest r'
    if h : r' < ci.length then
      pure ((u, ci[r']) :: tail)
    else
      pure tail

/-- Algorithm `AddEdges(i, j)` (`main.tex:105–130`): given sorted chains `ci` and `cj`, scans
`cj` in reverse order with a non-increasing pointer `r` into `ci`, returning the cross-chain edges
to insert into the auxiliary digraph `A`. -/
def addEdges (G : SimpleGraph V) [DecidableRel G.Adj] (ci cj : List V) :
    FreeM (LEQuery V) (List (V × V)) :=
  addEdgesLoop G ci cj.reverse ci.length

/-- `addEdgesScan` never increases the pointer `r` when started with `k ≤ r`. -/
theorem addEdgesScan_eval_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (oracle : {ι : Type} → LEQuery V ι → ι) (u : V) (ci : List V) :
    ∀ k r, k ≤ r → (addEdgesScan G u ci k r).eval oracle ≤ r
  | 0, r, _ => le_rfl
  | k + 1, r, hkr => by
    simp only [addEdgesScan]
    split_ifs with hk hadj
    · rw [FreeM.eval_bind, LEQuery.eval_ask]
      split_ifs with hc
      · exact (addEdgesScan_eval_le G oracle u ci k k le_rfl).trans (by omega)
      · exact le_rfl
    · exact addEdgesScan_eval_le G oracle u ci k r (by omega)
    · exact addEdgesScan_eval_le G oracle u ci k r (by omega)

/-- `addEdgesScan` queries only edges of `G`. -/
theorem addEdgesScan_onlyValidProbes (G : SimpleGraph V) [DecidableRel G.Adj]
    (oracle : {ι : Type} → LEQuery V ι → ι) (u : V) (ci : List V) :
    ∀ k r, OnlyValidProbes G oracle (addEdgesScan G u ci k r)
  | 0, r => onlyValidProbes_pure G oracle r
  | k + 1, r => by
    simp only [addEdgesScan]
    split_ifs with hk hadj
    · refine onlyValidProbes_bind (onlyValidProbes_ask oracle hadj) ?_
      rw [LEQuery.eval_ask]
      split_ifs
      · exact addEdgesScan_onlyValidProbes G oracle u ci k k
      · exact onlyValidProbes_pure G oracle r
    · exact addEdgesScan_onlyValidProbes G oracle u ci k r
    · exact addEdgesScan_onlyValidProbes G oracle u ci k r

/-- `addEdgesLoop` queries only edges of `G`. -/
theorem addEdgesLoop_onlyValidProbes (G : SimpleGraph V) [DecidableRel G.Adj]
    (oracle : {ι : Type} → LEQuery V ι → ι) (ci : List V) :
    ∀ us r, OnlyValidProbes G oracle (addEdgesLoop G ci us r)
  | [], _ => onlyValidProbes_pure G oracle []
  | u :: rest, r => by
    simp only [addEdgesLoop]
    refine onlyValidProbes_bind (addEdgesScan_onlyValidProbes G oracle u ci r r) ?_
    refine onlyValidProbes_bind (addEdgesLoop_onlyValidProbes G oracle ci rest _) ?_
    split_ifs <;> exact onlyValidProbes_pure G oracle _

/-- `addEdges` queries only edges of `G`. -/
theorem addEdges_onlyValidProbes (G : SimpleGraph V) [DecidableRel G.Adj]
    (oracle : {ι : Type} → LEQuery V ι → ι) (ci cj : List V) :
    OnlyValidProbes G oracle (addEdges G ci cj) :=
  addEdgesLoop_onlyValidProbes G oracle ci cj.reverse ci.length

/-- Potential-function inequality for a single inner scan of `AddEdges`: if `k ≤ r`, then
`queries + r' ≤ r + 1`. -/
theorem addEdgesScan_queries_add_eval_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (oracle : {ι : Type} → LEQuery V ι → ι) (u : V) (ci : List V) :
    ∀ k r, k ≤ r →
      (addEdgesScan G u ci k r).countQueries oracle +
        (addEdgesScan G u ci k r).eval oracle ≤ r + 1
  | 0, r, _ => by
    simp only [addEdgesScan, FreeM.countQueries_pure, FreeM.eval_pure, zero_add]
    omega
  | k + 1, r, hkr => by
    simp only [addEdgesScan]
    split_ifs with hk hadj
    · rw [FreeM.countQueries_bind, FreeM.eval_bind, LEQuery.eval_ask]
      have hq : (LEQuery.ask u ci[k]).countQueries oracle = 1 :=
        FreeM.countQueries_lift oracle _
      rw [hq]
      split_ifs with hc
      · have ih := addEdgesScan_queries_add_eval_le G oracle u ci k k le_rfl
        omega
      · simp only [FreeM.countQueries_pure, FreeM.eval_pure]
        omega
    · exact addEdgesScan_queries_add_eval_le G oracle u ci k r (by omega)
    · exact addEdgesScan_queries_add_eval_le G oracle u ci k r (by omega)

/-- Telescoping probe bound for `addEdgesLoop`. -/
theorem addEdgesLoop_queries_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (oracle : {ι : Type} → LEQuery V ι → ι) (ci : List V) :
    ∀ us r, (addEdgesLoop G ci us r).countQueries oracle ≤ r + us.length
  | [], r => by
    simp only [addEdgesLoop, FreeM.countQueries_pure, List.length_nil, add_zero]
    exact Nat.zero_le r
  | u :: rest, r => by
    simp only [addEdgesLoop, FreeM.countQueries_bind, List.length_cons]
    have hfin : ∀ (t : List (V × V)),
        (if h : (addEdgesScan G u ci r r).eval oracle < ci.length then
            pure ((u, ci[(addEdgesScan G u ci r r).eval oracle]'h) :: t)
          else pure t : FreeM (LEQuery V) (List (V × V))).countQueries oracle = 0 := by
      intro t; split_ifs <;> exact FreeM.countQueries_pure oracle _
    rw [hfin, add_zero]
    have hscan := addEdgesScan_queries_add_eval_le G oracle u ci r r le_rfl
    have hrest := addEdgesLoop_queries_le G oracle ci rest ((addEdgesScan G u ci r r).eval oracle)
    omega

/-- **Lemma 3.3 (`lem:3:3`, `main.tex:194–197`)**: The total number of probes made by
`AddEdges(i, j)` is at most `|S_i| + |S_j|` (in particular `O(|S_i| + |S_j|)`). -/
theorem lem_3_3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (oracle : {ι : Type} → LEQuery V ι → ι) (ci cj : List V) :
    (addEdges G ci cj).countQueries oracle ≤ ci.length + cj.length := by
  have h := addEdgesLoop_queries_le G oracle ci cj.reverse ci.length
  simpa only [addEdges, List.length_reverse] using h

/-- If `addEdgesScan` strictly decreases `r` to `r' < r`, then `r' < ci.length` and `D.Adj u ci[r']`
was directly confirmed by the oracle. -/
theorem addEdgesScan_adj_of_lt {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V}
    {oracle : {ι : Type} → LEQuery V ι → ι} (hP : IsProbeOracle G D oracle)
    (u : V) (ci : List V) :
    ∀ k r, k ≤ r →
      (addEdgesScan G u ci k r).eval oracle < r →
        ∃ h : (addEdgesScan G u ci k r).eval oracle < ci.length,
          D.Adj u ci[(addEdgesScan G u ci k r).eval oracle]
  | 0, r, _, hlt => by
    simp only [addEdgesScan, FreeM.eval_pure] at hlt
    exact (Nat.lt_irrefl r hlt).elim
  | k + 1, r, hkr, hlt => by
    have hstep : (addEdgesScan G u ci (k + 1) r).eval oracle =
        if hk : k < ci.length then
          if G.Adj u ci[k] then
            if oracle (.le u ci[k]) = true then
              (addEdgesScan G u ci k k).eval oracle
            else r
          else (addEdgesScan G u ci k r).eval oracle
        else (addEdgesScan G u ci k r).eval oracle := by
      simp only [addEdgesScan]
      split_ifs with hk hadj hc
      · simp only [FreeM.eval_bind, LEQuery.eval_ask, hc, ↓reduceIte]
      · simp only [FreeM.eval_bind, LEQuery.eval_ask, hc, Bool.false_eq_true, ↓reduceIte,
          FreeM.eval_pure]
      · rfl
      · rfl
    generalize hres : (addEdgesScan G u ci (k + 1) r).eval oracle = res at hlt hstep ⊢
    split_ifs at hstep with hk hadj hc
    · rw [hstep] at hlt ⊢
      by_cases hlt' : (addEdgesScan G u ci k k).eval oracle < k
      · exact addEdgesScan_adj_of_lt hP u ci k k le_rfl hlt'
      · have hle : (addEdgesScan G u ci k k).eval oracle ≤ k :=
          addEdgesScan_eval_le G oracle u ci k k le_rfl
        have heq : (addEdgesScan G u ci k k).eval oracle = k := by omega
        refine ⟨by omega, ?_⟩
        have hadj_D : D.Adj u ci[k] := (hP.eq_true_iff hadj).mp hc
        simpa only [heq] using hadj_D
    · omega
    · rw [hstep] at hlt ⊢
      exact addEdgesScan_adj_of_lt hP u ci k r (by omega) hlt
    · rw [hstep] at hlt ⊢
      exact addEdgesScan_adj_of_lt hP u ci k r (by omega) hlt

/-- Every edge `(x, y)` emitted by `addEdgesLoop` lies in the transitive closure `D⁺` of `D`,
provided `us` is strictly decreasing in `D` and any prior pointer `r < ci.length` already lies
above every element of `us` in `D⁺`. -/
theorem addEdgesLoop_mem_transGen {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V}
    {oracle : {ι : Type} → LEQuery V ι → ι} (hP : IsProbeOracle G D oracle)
    (ci : List V) :
    ∀ us r, us.Pairwise (fun x y ↦ D.Adj y x) → r ≤ ci.length →
      (∀ hr : r < ci.length, ∀ w ∈ us, Relation.TransGen D.Adj w ci[r]) →
      ∀ x y, (x, y) ∈ (addEdgesLoop G ci us r).eval oracle → Relation.TransGen D.Adj x y
  | [], _, _, _, _, _, _, hmem => by
    simp only [addEdgesLoop, FreeM.eval_pure, List.not_mem_nil] at hmem
  | u :: rest, r, hpw, hrle, hinv, x, y, hmem => by
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hrest_lt_u, hpw_rest⟩
    simp only [addEdgesLoop, FreeM.eval_bind] at hmem
    set r' := (addEdgesScan G u ci r r).eval oracle
    have hr'_le_r : r' ≤ r := addEdgesScan_eval_le G oracle u ci r r le_rfl
    have hr'_le_len : r' ≤ ci.length := hr'_le_r.trans hrle
    have hu_trans : ∀ hr' : r' < ci.length, Relation.TransGen D.Adj u ci[r'] := by
      intro hr'
      by_cases hlt : r' < r
      · obtain ⟨_, hadj⟩ := addEdgesScan_adj_of_lt hP u ci r r le_rfl hlt
        exact Relation.TransGen.single hadj
      · have heq : r' = r := by omega
        have hr : r < ci.length := by omega
        simpa only [heq] using hinv hr u List.mem_cons_self
    have hrest_inv : ∀ hr' : r' < ci.length, ∀ w ∈ rest, Relation.TransGen D.Adj w ci[r'] := by
      intro hr' w hw
      exact Relation.TransGen.head (hrest_lt_u w hw) (hu_trans hr')
    split_ifs at hmem with hr'
    · simp only [FreeM.eval_pure, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hu_trans hr'
      · exact addEdgesLoop_mem_transGen hP ci rest r' hpw_rest hr'_le_len hrest_inv x y htail
    · simp only [FreeM.eval_pure] at hmem
      exact addEdgesLoop_mem_transGen hP ci rest r' hpw_rest hr'_le_len hrest_inv x y hmem

/-- Every cross-chain edge emitted by `addEdges` lies in `Relation.TransGen D.Adj`. -/
theorem addEdges_mem_transGen {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V}
    {oracle : {ι : Type} → LEQuery V ι → ι} (hP : IsProbeOracle G D oracle)
    {ci cj : List V} (hcj : cj.Pairwise D.Adj)
    {x y : V} (hmem : (x, y) ∈ (addEdges G ci cj).eval oracle) :
    Relation.TransGen D.Adj x y := by
  have hrev : cj.reverse.Pairwise (fun a b ↦ D.Adj b a) := List.pairwise_reverse.mpr hcj
  exact addEdgesLoop_mem_transGen hP ci cj.reverse ci.length hrev le_rfl
    (fun hlt ↦ (Nat.lt_irrefl ci.length hlt).elim) x y hmem

/-- Key scan lemma for Lemma 3.1: if `ci` is sorted by `D.Adj`, `D` is acyclic, `D.Adj u ci[t]`,
and `t < k ≤ r`, then `addEdgesScan` returns a pointer `r' ≤ t`. -/
theorem addEdgesScan_eval_le_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V}
    (hOD : IsAcyclicOrientation G D) {oracle : {ι : Type} → LEQuery V ι → ι}
    (hP : IsProbeOracle G D oracle) (u : V) {ci : List V} (hci : ci.Pairwise D.Adj)
    {t : ℕ} (ht : t < ci.length) (hD_ut : D.Adj u ci[t]) :
    ∀ k r, k ≤ r → t < k → (addEdgesScan G u ci k r).eval oracle ≤ t
  | 0, _, _, htk => by omega
  | k + 1, r, hkr, htk => by
    simp only [addEdgesScan]
    by_cases hkt : k = t
    · subst hkt
      have hG_uk : G.Adj u ci[k] := hOD.adj_of_dir hD_ut
      have hprobe : oracle (.le u ci[k]) = true := (hP.eq_true_iff hG_uk).mpr hD_ut
      simp only [ht, ↓reduceDIte, hG_uk, ↓reduceIte, FreeM.eval_bind, LEQuery.eval_ask, hprobe]
      exact addEdgesScan_eval_le G oracle u ci k k le_rfl
    · have htk' : t < k := by omega
      split_ifs with hk hadj
      · rw [FreeM.eval_bind, LEQuery.eval_ask]
        have hprobe : oracle (.le u ci[k]) = true := by
          cases hc : oracle (.le u ci[k])
          · have hD_ku : D.Adj ci[k] u :=
              (hP.eq_false_iff hOD.toIsOrientation hadj).mp hc
            have hD_tk : D.Adj ci[t] ci[k] :=
              List.pairwise_iff_getElem.mp hci t k ht hk htk'
            have hcyc : Relation.TransGen D.Adj u u :=
              Relation.TransGen.tail
                (Relation.TransGen.tail (Relation.TransGen.single hD_ut) hD_tk) hD_ku
            exact False.elim (hOD.acyclic.not_transGen_self u hcyc)
          · rfl
        simp only [hprobe, ↓reduceIte]
        exact addEdgesScan_eval_le_of_adj hOD hP u hci ht hD_ut k k le_rfl htk'
      · exact addEdgesScan_eval_le_of_adj hOD hP u hci ht hD_ut k r (by omega) htk'
      · exact addEdgesScan_eval_le_of_adj hOD hP u hci ht hD_ut k r (by omega) htk'

/-- For any `u ∈ us` and `t < ci.length` with `D.Adj u ci[t]`, `addEdgesLoop` emits an edge
`(u, ci[T])` for some `T ≤ t`. -/
theorem addEdgesLoop_exists_edge_le {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V}
    (hOD : IsAcyclicOrientation G D) {oracle : {ι : Type} → LEQuery V ι → ι}
    (hP : IsProbeOracle G D oracle) {ci : List V} (hci : ci.Pairwise D.Adj)
    {u : V} {t : ℕ} (ht : t < ci.length) (hD_ut : D.Adj u ci[t]) :
    ∀ us r, r ≤ ci.length → u ∈ us →
      ∃ T : ℕ, ∃ hT : T ≤ t,
        (u, ci[T]'(Nat.lt_of_le_of_lt hT ht)) ∈ (addEdgesLoop G ci us r).eval oracle
  | [], _, _, hu => (List.not_mem_nil hu).elim
  | w :: rest, r, hrle, hu => by
    simp only [addEdgesLoop, FreeM.eval_bind]
    set r' := (addEdgesScan G w ci r r).eval oracle
    have hr'_le_r : r' ≤ r := addEdgesScan_eval_le G oracle w ci r r le_rfl
    have hr'_le_len : r' ≤ ci.length := hr'_le_r.trans hrle
    rw [List.mem_cons] at hu
    rcases hu with rfl | hrest
    · have hr'_le_t : r' ≤ t := by
        by_cases hrt : r ≤ t
        · exact hr'_le_r.trans hrt
        · exact addEdgesScan_eval_le_of_adj hOD hP u hci ht hD_ut r r le_rfl (by omega)
      have hr'_lt : r' < ci.length := Nat.lt_of_le_of_lt hr'_le_t ht
      refine ⟨r', hr'_le_t, ?_⟩
      simp only [hr'_lt, ↓reduceDIte, FreeM.eval_pure, List.mem_cons, true_or]
    · obtain ⟨T, hT, hmem⟩ :=
        addEdgesLoop_exists_edge_le hOD hP hci ht hD_ut rest r' hr'_le_len hrest
      refine ⟨T, hT, ?_⟩
      split_ifs with hr'_lt
      · simp only [FreeM.eval_pure, List.mem_cons]
        exact Or.inr hmem
      · simp only [FreeM.eval_pure]
        exact hmem

/-- Lower-bound helper: if `u` has at least one neighbor in `ci` below index `k`, then
`addEdgesScan G u ci k r` issues at least one probe. -/
theorem addEdgesScan_queries_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (oracle : {ι : Type} → LEQuery V ι → ι) (u : V) (ci : List V) :
    ∀ k r, (∃ t < k, ∃ ht : t < ci.length, G.Adj u ci[t]) →
      1 ≤ (addEdgesScan G u ci k r).countQueries oracle
  | 0, _, ⟨t, ht0, _⟩ => by omega
  | k + 1, r, ⟨t, htk, htlen, hadj_t⟩ => by
    simp only [addEdgesScan]
    split_ifs with hk hadj
    · rw [FreeM.countQueries_bind]
      have hq : (LEQuery.ask u ci[k]).countQueries oracle = 1 :=
        FreeM.countQueries_lift oracle _
      omega
    · have htk' : t < k := by
        by_contra hge
        have heq : t = k := by omega
        subst heq
        exact hadj hadj_t
      exact addEdgesScan_queries_pos oracle u ci k r ⟨t, htk', htlen, hadj_t⟩
    · have htk' : t < k := by
        by_contra hge
        have heq : t = k := by omega
        subst heq
        exact hk htlen
      exact addEdgesScan_queries_pos oracle u ci k r ⟨t, htk', htlen, hadj_t⟩

/-- If `u` has no neighbor in `ci` below index `k`, then `addEdgesScan G u ci k r` leaves `r`
unchanged. -/
theorem addEdgesScan_eval_eq_of_no_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (oracle : {ι : Type} → LEQuery V ι → ι) (u : V) (ci : List V) :
    ∀ k r, (∀ t < k, ∀ ht : t < ci.length, ¬ G.Adj u ci[t]) →
      (addEdgesScan G u ci k r).eval oracle = r
  | 0, r, _ => rfl
  | k + 1, r, hno => by
    simp only [addEdgesScan]
    split_ifs with hk hadj
    · exact absurd hadj (hno k (Nat.lt_succ_self k) hk)
    · exact addEdgesScan_eval_eq_of_no_adj oracle u ci k r (fun t ht ↦ hno t (by omega))
    · exact addEdgesScan_eval_eq_of_no_adj oracle u ci k r (fun t ht ↦ hno t (by omega))

/-- If there exists an edge of `G` between `cj` and `ci`, then `addEdges G ci cj` issues at least
one probe. -/
theorem addEdges_queries_pos_of_crossEdge (G : SimpleGraph V) [DecidableRel G.Adj]
    (oracle : {ι : Type} → LEQuery V ι → ι) (ci cj : List V)
    (hcross : ∃ u ∈ cj, ∃ v ∈ ci, G.Adj u v) :
    1 ≤ (addEdges G ci cj).countQueries oracle := by
  have haux : ∀ us : List V, (∃ u ∈ us, ∃ v ∈ ci, G.Adj u v) →
      1 ≤ (addEdgesLoop G ci us ci.length).countQueries oracle := by
    intro us
    induction us with
    | nil =>
      rintro ⟨u, hu, _⟩
      exact (List.not_mem_nil hu).elim
    | cons w rest ih =>
      intro hex
      simp only [addEdgesLoop, FreeM.countQueries_bind]
      by_cases hw : ∃ v ∈ ci, G.Adj w v
      · obtain ⟨v, hv, hG⟩ := hw
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
        have hpos := addEdgesScan_queries_pos oracle w ci ci.length ci.length ⟨t, ht, ht, hG⟩
        omega
      · have hno : ∀ t < ci.length, ∀ ht : t < ci.length, ¬ G.Adj w ci[t] := fun t _ ht hadj ↦
          hw ⟨ci[t], List.getElem_mem ht, hadj⟩
        have heq := addEdgesScan_eval_eq_of_no_adj oracle w ci ci.length ci.length hno
        rw [heq]
        obtain ⟨u, hu, v, hv, hG⟩ := hex
        rw [List.mem_cons] at hu
        rcases hu with rfl | hrest
        · exact (hw ⟨v, hv, hG⟩).elim
        · have hih := ih ⟨u, hrest, v, hv, hG⟩
          omega
  obtain ⟨u, hu, v, hv, hG⟩ := hcross
  exact haux cj.reverse ⟨u, List.mem_reverse.mpr hu, v, hv, hG⟩

end AddEdges

/-! ### Algorithm `ColorSolve` -/

section ColorSolve

variable {V : Type}

/-- Consecutive chain edge `(l[t], l[t + 1])` along a sorted chain `l`. -/
def IsChainEdge (l : List V) (u v : V) : Prop :=
  ∃ t : ℕ, ∃ h : t + 1 < l.length, l[t] = u ∧ l[t + 1] = v

/-- Auxiliary digraph `A` built by `ColorSolve` (`main.tex:139–153`), containing all chain edges
along each sorted color class and all cross-chain edges emitted by `AddEdges(i, j)` (`i ≠ j`). -/
def colorSolveAuxDigraph {k : ℕ} (chains : Fin k → List V)
    (crossEdges : Fin k → Fin k → List (V × V)) : Digraph V where
  Adj u v :=
    (∃ i : Fin k, IsChainEdge (chains i) u v) ∨
    (∃ i j : Fin k, i ≠ j ∧ (u, v) ∈ crossEdges i j)

/-- Reconstruct the directed graph `K⃗` from `A` (`main.tex:154–159`): orient `(u, v) ∈ E` as
`u → v` iff there is a directed path from `u` to `v` in `A`. -/
def reconstructFromAux (G : SimpleGraph V) (A : Digraph V) : Digraph V where
  Adj u v := G.Adj u v ∧ Relation.TransGen A.Adj u v

/-- Color class `S_i = {v ∈ vs | f v = i}` extracted from a vertex list `vs`. -/
def colorClassList {G : SimpleGraph V} {k : ℕ} (f : Gᶜ.Coloring (Fin k))
    (vs : List V) (i : Fin k) : List V :=
  vs.filter fun v ↦ decide (f v = i)

/-- Phase 1 of `ColorSolve` (`main.tex:140–146`): sort every color class `S_i` using
`Cslib.Query.mergeSort`. -/
def sortColorClasses {G : SimpleGraph V} {k : ℕ} (f : Gᶜ.Coloring (Fin k))
    (vs : List V) : FreeM (LEQuery V) (Fin k → List V) :=
  seqFinM fun i : Fin k ↦ mergeSort (colorClassList f vs i)

/-- Phase 2 of `ColorSolve` (`main.tex:147–153`): run `AddEdges(i, j)` for all ordered pairs
`i ≠ j`. -/
def allAddEdges (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (chains : Fin k → List V) : FreeM (LEQuery V) (Fin k → Fin k → List (V × V)) :=
  seqFinM fun i : Fin k ↦
    seqFinM fun j : Fin k ↦
      if i = j then pure [] else addEdges G (chains i) (chains j)

/-- Auxiliary-graph phase of `ColorSolve` on a given vertex enumeration `vs`, returning `A`. -/
def colorSolveAuxList (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (f : Gᶜ.Coloring (Fin k)) (vs : List V) : FreeM (LEQuery V) (Digraph V) := do
  let chains ← sortColorClasses f vs
  let crossEdges ← allAddEdges G chains
  pure (colorSolveAuxDigraph chains crossEdges)

/-- Full algorithm `ColorSolve` (`main.tex:134–161`) on a given vertex enumeration `vs`. -/
def colorSolveList (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (f : Gᶜ.Coloring (Fin k)) (vs : List V) : FreeM (LEQuery V) (Digraph V) := do
  let A ← colorSolveAuxList G f vs
  pure (reconstructFromAux G A)

/-- Auxiliary-graph phase of `ColorSolve` for any finite vertex type `V`, using
`(Finset.univ : Finset V).toList`. -/
noncomputable def colorSolveAux [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (f : Gᶜ.Coloring (Fin k)) : FreeM (LEQuery V) (Digraph V) := by
  classical
  exact colorSolveAuxList G f (Finset.univ : Finset V).toList

/-- Full algorithm `ColorSolve` (`main.tex:134–161`) for any finite vertex type `V` and proper
`k`-coloring `f` of `H = Gᶜ`. -/
noncomputable def colorSolve [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (f : Gᶜ.Coloring (Fin k)) : FreeM (LEQuery V) (Digraph V) := by
  classical
  exact colorSolveList G f (Finset.univ : Finset V).toList

/-- `ColorSolve` instantiated at the exact chromatic number `k = χ(H)` (`main.tex:79`). -/
noncomputable def colorSolveByChromaticNumber [Fintype V] (G : SimpleGraph V) :
    FreeM (LEQuery V) (Digraph V) := by
  classical
  have hlt : Gᶜ.chromaticNumber < ⊤ :=
    lt_of_le_of_lt Gᶜ.chromaticNumber_le_card (ENat.natCast_lt_top (Fintype.card V))
  have hcol : Gᶜ.Colorable Gᶜ.chromaticNumber.toNat :=
    SimpleGraph.colorable_of_chromaticNumber_ne_top (ne_of_lt hlt)
  exact colorSolve G (Classical.choice hcol)

/-- Distinct vertices in the same color class of `Gᶜ` are adjacent in `G`. -/
theorem adj_of_same_color {G : SimpleGraph V} {k : ℕ} (f : Gᶜ.Coloring (Fin k))
    {u v : V} (hne : u ≠ v) (hf : f u = f v) : G.Adj u v := by
  by_contra hno
  exact f.valid ⟨hne, hno⟩ hf

private theorem colorClassList_nodup {G : SimpleGraph V} {k : ℕ} (f : Gᶜ.Coloring (Fin k))
    {vs : List V} (hnd : vs.Nodup) (i : Fin k) :
    (colorClassList f vs i).Nodup :=
  hnd.filter _

private theorem colorClassList_clique {G : SimpleGraph V} {k : ℕ} (f : Gᶜ.Coloring (Fin k))
    (vs : List V) (i : Fin k) :
    ∀ u ∈ colorClassList f vs i, ∀ v ∈ colorClassList f vs i, u ≠ v → G.Adj u v := by
  intro u hu v hv hne
  simp only [colorClassList, List.mem_filter, decide_eq_true_eq] at hu hv
  exact adj_of_same_color f hne (hu.2.trans hv.2.symm)

private theorem transGen_chain_of_lt {k : ℕ} (chains : Fin k → List V)
    (crossEdges : Fin k → Fin k → List (V × V)) (i : Fin k)
    {t₁ t₂ : ℕ} (h₂ : t₂ < (chains i).length) (hlt : t₁ < t₂) :
    Relation.TransGen (colorSolveAuxDigraph chains crossEdges).Adj
      (chains i)[t₁] (chains i)[t₂] := by
  induction t₂ with
  | zero => omega
  | succ m ih =>
    have hstep : (colorSolveAuxDigraph chains crossEdges).Adj
        (chains i)[m] (chains i)[m + 1] :=
      Or.inl ⟨i, m, h₂, rfl, rfl⟩
    by_cases heq : t₁ = m
    · subst heq
      exact Relation.TransGen.single hstep
    · exact Relation.TransGen.tail (ih (by omega) (by omega)) hstep

private theorem colorSolveAuxList_onlyValidProbes (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (f : Gᶜ.Coloring (Fin k)) {vs : List V} (hnd : vs.Nodup)
    (oracle : {ι : Type} → LEQuery V ι → ι) :
    OnlyValidProbes G oracle (colorSolveAuxList G f vs) := by
  refine onlyValidProbes_bind ?_ ?_
  · refine onlyValidProbes_seqFinM oracle fun i ↦ ?_
    exact onlyValidProbes_mergeSort_of_clique oracle (colorClassList_nodup f hnd i)
      (colorClassList_clique f vs i)
  · refine onlyValidProbes_bind ?_ (onlyValidProbes_pure G oracle _)
    refine onlyValidProbes_seqFinM oracle fun i ↦
      onlyValidProbes_seqFinM oracle fun j ↦ ?_
    split_ifs
    · exact onlyValidProbes_pure G oracle []
    · exact addEdges_onlyValidProbes G oracle _ _

/-- `ColorSolve` never queries a forbidden pair: every probe is an edge of `G`. -/
theorem colorSolve_onlyValidProbes [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (f : Gᶜ.Coloring (Fin k)) (oracle : {ι : Type} → LEQuery V ι → ι) :
    OnlyValidProbes G oracle (colorSolve G f) := by
  classical
  change OnlyValidProbes G oracle (colorSolveList G f (Finset.univ : Finset V).toList)
  refine onlyValidProbes_bind ?_ (onlyValidProbes_pure G oracle _)
  exact colorSolveAuxList_onlyValidProbes G f (Finset.nodup_toList _) oracle

private theorem colorSolveAuxList_le_transGen {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Digraph V} (hOD : IsAcyclicOrientation G D)
    {k : ℕ} (f : Gᶜ.Coloring (Fin k)) {vs : List V} (hnd : vs.Nodup)
    {oracle : {ι : Type} → LEQuery V ι → ι} (hP : IsProbeOracle G D oracle)
    {u v : V} (hA : ((colorSolveAuxList G f vs).eval oracle).Adj u v) :
    Relation.TransGen D.Adj u v := by
  simp only [colorSolveAuxList, FreeM.eval_bind, FreeM.eval_pure] at hA
  set chains := (sortColorClasses f vs).eval oracle
  have hchains : ∀ i : Fin k, (chains i).Pairwise D.Adj := fun i ↦ by
    have heq : chains i = (mergeSort (colorClassList f vs i)).eval oracle := by
      simp only [chains, sortColorClasses, eval_seqFinM]
    rw [heq]
    exact mergeSort_sorted_of_clique hOD hP (colorClassList_nodup f hnd i)
      (colorClassList_clique f vs i)
  rcases hA with ⟨i, t, ht, rfl, rfl⟩ | ⟨i, j, hij, hmem⟩
  · exact Relation.TransGen.single
      (List.pairwise_iff_getElem.mp (hchains i) t (t + 1) (by omega) ht (Nat.lt_succ_self t))
  · have hmem' : (u, v) ∈ (addEdges G (chains i) (chains j)).eval oracle := by
      simp only [allAddEdges, eval_seqFinM, hij, ↓reduceIte] at hmem
      exact hmem
    exact addEdges_mem_transGen hP (hchains j) hmem'

/-- Repaired invariant for `main.tex:165`: every directed edge of the auxiliary digraph `A`
constructed by `ColorSolve` lies in the transitive closure `D⁺` of `D`. -/
theorem colorSolveAux_le_transGen [Fintype V] {G : SimpleGraph V} {D : Digraph V}
    (hOD : IsAcyclicOrientation G D) {k : ℕ} (f : Gᶜ.Coloring (Fin k))
    {oracle : {ι : Type} → LEQuery V ι → ι} (hP : IsProbeOracle G D oracle)
    {u v : V} (hA : ((colorSolveAux G f).eval oracle).Adj u v) :
    Relation.TransGen D.Adj u v := by
  classical
  exact colorSolveAuxList_le_transGen hOD f (Finset.nodup_toList _) hP hA

private theorem colorSolveAuxList_reachable_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Digraph V} (hOD : IsAcyclicOrientation G D)
    {k : ℕ} (f : Gᶜ.Coloring (Fin k)) {vs : List V} (hnd : vs.Nodup)
    (hcomp : ∀ v : V, v ∈ vs)
    {oracle : {ι : Type} → LEQuery V ι → ι} (hP : IsProbeOracle G D oracle)
    {u v : V} (huv : D.Adj u v) :
    Relation.TransGen ((colorSolveAuxList G f vs).eval oracle).Adj u v := by
  simp only [colorSolveAuxList, FreeM.eval_bind, FreeM.eval_pure]
  set chains := (sortColorClasses f vs).eval oracle
  set crossEdges := (allAddEdges G chains).eval oracle
  have hchain_eq : ∀ i : Fin k, chains i = (mergeSort (colorClassList f vs i)).eval oracle :=
    fun i ↦ by simp only [chains, sortColorClasses, eval_seqFinM]
  have hchain_mem : ∀ (i : Fin k) (w : V), w ∈ chains i ↔ f w = i := fun i w ↦ by
    rw [hchain_eq i, (mergeSort_perm oracle _).mem_iff]
    simp only [colorClassList, List.mem_filter, decide_eq_true_eq, hcomp w, true_and]
  have hchain_sorted : ∀ i : Fin k, (chains i).Pairwise D.Adj := fun i ↦ by
    rw [hchain_eq i]
    exact mergeSort_sorted_of_clique hOD hP (colorClassList_nodup f hnd i)
      (colorClassList_clique f vs i)
  have hcross_eq : ∀ i j : Fin k, i ≠ j →
      crossEdges i j = (addEdges G (chains i) (chains j)).eval oracle := fun i j hij ↦ by
    simp only [crossEdges, allAddEdges, eval_seqFinM, hij, ↓reduceIte]
  by_cases hcol : f u = f v
  · -- Case (a): `u` and `v` lie in the same color class `i`.
    set i := f v
    have hu_mem : u ∈ chains i := (hchain_mem i u).mpr hcol
    have hv_mem : v ∈ chains i := (hchain_mem i v).mpr rfl
    obtain ⟨s, hs, hsu⟩ := List.getElem_of_mem hu_mem
    obtain ⟨t, ht, htv⟩ := List.getElem_of_mem hv_mem
    have hst : s < t := by
      by_contra hge
      rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hts | rfl
      · have hvu : D.Adj (chains i)[t] (chains i)[s] :=
          List.pairwise_iff_getElem.mp (hchain_sorted i) t s ht hs hts
        rw [hsu, htv] at hvu
        exact hOD.asymm huv hvu
      · have heqv : u = v := hsu.symm.trans htv
        rw [heqv] at huv
        exact hOD.acyclic.not_adj_self v huv
    rw [← hsu, ← htv]
    exact transGen_chain_of_lt chains crossEdges i ht hst
  · -- Case (b): `j = f u ≠ f v = i`.
    set i := f v
    set j := f u
    have hij : i ≠ j := Ne.symm hcol
    have hu_mem : u ∈ chains j := (hchain_mem j u).mpr rfl
    have hv_mem : v ∈ chains i := (hchain_mem i v).mpr rfl
    obtain ⟨t, ht, htv⟩ := List.getElem_of_mem hv_mem
    have huv' : D.Adj u (chains i)[t] := by simpa only [htv] using huv
    obtain ⟨T, hT, hmemT⟩ := addEdgesLoop_exists_edge_le hOD hP (hchain_sorted i) ht huv'
      (chains j).reverse (chains i).length le_rfl (List.mem_reverse.mpr hu_mem)
    have hT_lt : T < (chains i).length := Nat.lt_of_le_of_lt hT ht
    have hedge_uT : (colorSolveAuxDigraph chains crossEdges).Adj u (chains i)[T] := by
      refine Or.inr ⟨i, j, hij, ?_⟩
      rw [hcross_eq i j hij]
      exact hmemT
    rw [← htv]
    rcases lt_or_eq_of_le hT with hTlt | rfl
    · exact Relation.TransGen.head hedge_uT
        (transGen_chain_of_lt chains crossEdges i ht hTlt)
    · exact Relation.TransGen.single hedge_uT

/-- **Lemma 3.1 (`lem:3:1`, `main.tex:167–170`)**: If `(u, v)` is a directed edge in `D`, then
there is a directed path from `u` to `v` in the auxiliary digraph `A` constructed by
`ColorSolve`. -/
theorem lem_3_1 [Fintype V] {G : SimpleGraph V} {D : Digraph V}
    (hOD : IsAcyclicOrientation G D) {k : ℕ} (f : Gᶜ.Coloring (Fin k))
    {oracle : {ι : Type} → LEQuery V ι → ι} (hP : IsProbeOracle G D oracle)
    {u v : V} (huv : D.Adj u v) :
    Relation.TransGen ((colorSolveAux G f).eval oracle).Adj u v := by
  classical
  exact colorSolveAuxList_reachable_of_adj hOD f (Finset.nodup_toList _)
    (fun w ↦ Finset.mem_toList.mpr (Finset.mem_univ w)) hP huv

/-- **Correctness of `ColorSolve` (Section 3.3, `main.tex:163–183`)**: For every acyclic
orientation `D` of `G` (without requiring a Hamiltonian path) and every proper `k`-coloring `f` of
the forbidden graph `Gᶜ`, `ColorSolve` recovers `D` identically. -/
theorem colorSolve_correct [Fintype V] {G : SimpleGraph V} {D : Digraph V}
    (hOD : IsAcyclicOrientation G D) {k : ℕ} (f : Gᶜ.Coloring (Fin k))
    {oracle : {ι : Type} → LEQuery V ι → ι} (hP : IsProbeOracle G D oracle) :
    (colorSolve G f).eval oracle = D := by
  classical
  ext u v
  have hre : ((colorSolve G f).eval oracle).Adj u v ↔
      G.Adj u v ∧ Relation.TransGen ((colorSolveAux G f).eval oracle).Adj u v := by
    simp only [colorSolve, colorSolveList, colorSolveAux, FreeM.eval_bind, FreeM.eval_pure,
      reconstructFromAux]
  rw [hre]
  constructor
  · rintro ⟨hG, hpath⟩
    have hDpath : Relation.TransGen D.Adj u v :=
      Relation.TransGen.closed (fun _ _ hA ↦ colorSolveAux_le_transGen hOD f hP hA) u v hpath
    exact hOD.adj_of_transGen hG hDpath
  · intro huv
    exact ⟨hOD.adj_of_dir huv, lem_3_1 hOD f hP huv⟩

/-- Correctness of `colorSolveByChromaticNumber`: recovers `D` identically using only valid
probes. -/
theorem colorSolveByChromaticNumber_correct [Fintype V] {G : SimpleGraph V} {D : Digraph V}
    (hOD : IsAcyclicOrientation G D)
    {oracle : {ι : Type} → LEQuery V ι → ι} (hP : IsProbeOracle G D oracle) :
    (colorSolveByChromaticNumber G).eval oracle = D := by
  classical
  unfold colorSolveByChromaticNumber
  exact colorSolve_correct hOD _ hP

/-! ### Probe Complexity Analysis (Section 3.4) -/

private theorem sum_length_colorClassList [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (f : Gᶜ.Coloring (Fin k)) :
    ∑ i : Fin k, (colorClassList f (Finset.univ : Finset V).toList i).length = Fintype.card V := by
  classical
  have hlen : ∀ i : Fin k,
      (colorClassList f (Finset.univ : Finset V).toList i).length =
        (Finset.univ.filter fun v : V ↦ f v = i).card := by
    intro i
    have hnd : (colorClassList f (Finset.univ : Finset V).toList i).Nodup :=
      colorClassList_nodup f (Finset.nodup_toList _) i
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext v
    simp only [List.mem_toFinset, colorClassList, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_filter]
  simp_rw [hlen]
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun i : Fin k ↦ Finset.univ.filter fun v : V ↦ f v = i) =
        Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨f v, rfl⟩
    rw [huniv, Finset.card_univ]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (hvi.symm.trans hvj)

private theorem length_colorClassList_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (f : Gᶜ.Coloring (Fin k)) (i : Fin k) :
    (colorClassList f (Finset.univ : Finset V).toList i).length ≤ Fintype.card V := by
  calc (colorClassList f (Finset.univ : Finset V).toList i).length
      ≤ (Finset.univ : Finset V).toList.length := List.length_filter_le _ _
    _ = Fintype.card V := Finset.length_toList _

/-- **Lemma 3.2 (`lem:3:2`, `main.tex:187–190`)**: The total number of probes made by calls to
`MergeSort` in `ColorSolve` is at most `n * Nat.clog 2 n` (`O(n log n)`). -/
theorem lem_3_2 [Fintype V] {G : SimpleGraph V} {k : ℕ} (f : Gᶜ.Coloring (Fin k))
    (oracle : {ι : Type} → LEQuery V ι → ι) :
    (sortColorClasses f (Finset.univ : Finset V).toList).countQueries oracle ≤
      Fintype.card V * Nat.clog 2 (Fintype.card V) := by
  classical
  rw [sortColorClasses, countQueries_seqFinM]
  calc ∑ i : Fin k, (mergeSort (colorClassList f (Finset.univ : Finset V).toList i)).countQueries
          oracle
      ≤ ∑ i : Fin k, (colorClassList f (Finset.univ : Finset V).toList i).length *
          Nat.clog 2 (colorClassList f (Finset.univ : Finset V).toList i).length :=
        Finset.sum_le_sum fun i _ ↦ mergeSort_countQueries_le oracle _
    _ ≤ ∑ i : Fin k, (colorClassList f (Finset.univ : Finset V).toList i).length *
          Nat.clog 2 (Fintype.card V) :=
        Finset.sum_le_sum fun i _ ↦
          Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (length_colorClassList_le f i))
    _ = (∑ i : Fin k, (colorClassList f (Finset.univ : Finset V).toList i).length) *
          Nat.clog 2 (Fintype.card V) := (Finset.sum_mul ..).symm
    _ = Fintype.card V * Nat.clog 2 (Fintype.card V) := by
        rw [sum_length_colorClassList f]

/-- **Corollary 3.4 (`cor:3:4`, `main.tex:203–205`)**: The total number of probes made by all calls
to `AddEdges` in `ColorSolve` is at most `2 * (k - 1) * n` (and in particular `≤ 2 * n * k`,
i.e., `O(n k)`). -/
theorem cor_3_4 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (f : Gᶜ.Coloring (Fin k)) (oracle : {ι : Type} → LEQuery V ι → ι) :
    (allAddEdges G ((sortColorClasses f (Finset.univ : Finset V).toList).eval oracle)).countQueries
      oracle ≤ 2 * (k - 1) * Fintype.card V := by
  classical
  set chains := (sortColorClasses f (Finset.univ : Finset V).toList).eval oracle
  have hlen : ∀ i : Fin k, (chains i).length =
      (colorClassList f (Finset.univ : Finset V).toList i).length := fun i ↦ by
    have heq : chains i = (mergeSort (colorClassList f (Finset.univ : Finset V).toList i)).eval
        oracle := by
      simp only [chains, sortColorClasses, eval_seqFinM]
    rw [heq]
    exact (mergeSort_perm oracle _).length_eq
  have hsum_len : ∑ i : Fin k, (chains i).length = Fintype.card V := by
    simp_rw [hlen]
    exact sum_length_colorClassList f
  rw [allAddEdges, countQueries_seqFinM]
  have hinner : ∀ i : Fin k,
      (seqFinM fun j : Fin k ↦
        if i = j then pure [] else addEdges G (chains i) (chains j)).countQueries oracle ≤
        (k - 1) * (chains i).length + (Fintype.card V - (chains i).length) := by
    intro i
    rw [countQueries_seqFinM]
    have hterm : ∀ j : Fin k,
        (if i = j then (pure [] : FreeM (LEQuery V) (List (V × V)))
          else addEdges G (chains i) (chains j)).countQueries oracle ≤
        if i = j then 0 else (chains i).length + (chains j).length := by
      intro j
      split_ifs
      · simp only [FreeM.countQueries_pure, le_refl]
      · exact lem_3_3 G oracle (chains i) (chains j)
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
    have hsplit : ∑ j : Fin k, (if i = j then 0 else (chains i).length + (chains j).length) =
        ∑ j ∈ Finset.univ.erase i, ((chains i).length + (chains j).length) := by
      have h1 : ∀ j : Fin k,
          (if i = j then 0 else (chains i).length + (chains j).length) =
          (if j ≠ i then (chains i).length + (chains j).length else 0) := fun j ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji]
      simp_rw [h1]
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hsub : ∑ j ∈ Finset.univ.erase i, (chains j).length =
        Fintype.card V - (chains i).length := by
      have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin k ↦ (chains j).length)
        (Finset.mem_univ i)
      rw [hsum_len] at hadd
      omega
    rw [hsub]
  refine (Finset.sum_le_sum fun i _ ↦ hinner i).trans ?_
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · have hbound : ∀ i : Fin k,
        (chains i).length ≤ Fintype.card V := fun i ↦ by
      rw [hlen i]; exact length_colorClassList_le f i
    have heq_sum :
        ∑ i : Fin k, ((k - 1) * (chains i).length + (Fintype.card V - (chains i).length)) =
          2 * (k - 1) * Fintype.card V := by
      have h1 : ∀ i : Fin k,
          (k - 1) * (chains i).length + (Fintype.card V - (chains i).length) +
            (chains i).length =
          (k - 1) * (chains i).length + Fintype.card V := fun i ↦ by
        have := hbound i; omega
      have hsum1 :
          ∑ i : Fin k,
            ((k - 1) * (chains i).length + (Fintype.card V - (chains i).length)) +
            ∑ i : Fin k, (chains i).length =
          ∑ i : Fin k, ((k - 1) * (chains i).length + Fintype.card V) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ h1 i
      have hrhs : ∑ i : Fin k, ((k - 1) * (chains i).length + Fintype.card V) =
          (k - 1) * Fintype.card V + k * Fintype.card V := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_len, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hrhs, hsum_len] at hsum1
      have hkn : k * Fintype.card V = (k - 1) * Fintype.card V + Fintype.card V := by
        cases k with
        | zero => exact (hk0 rfl).elim
        | succ m => simp [Nat.succ_mul]
      have h2 : 2 * (k - 1) * Fintype.card V =
          (k - 1) * Fintype.card V + (k - 1) * Fintype.card V := by
        ring
      omega
    exact le_of_eq heq_sum

/-- **Combined probe bound for `ColorSolve` (Section 3.4, `main.tex:211`)**: `ColorSolve` makes at
most `n * Nat.clog 2 n + 2 * (k - 1) * n` probes (and hence `≤ n * Nat.clog 2 n + 2 * n * k`). -/
theorem colorSolve_queries_le [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (f : Gᶜ.Coloring (Fin k)) (oracle : {ι : Type} → LEQuery V ι → ι) :
    (colorSolve G f).countQueries oracle ≤
      Fintype.card V * Nat.clog 2 (Fintype.card V) + 2 * (k - 1) * Fintype.card V := by
  classical
  set vs := (Finset.univ : Finset V).toList
  have h1 : (colorSolve G f).countQueries oracle =
      (sortColorClasses f vs).countQueries oracle +
      (allAddEdges G ((sortColorClasses f vs).eval oracle)).countQueries oracle := by
    change (colorSolveList G f vs).countQueries oracle = _
    simp only [colorSolveList, colorSolveAuxList, FreeM.countQueries_bind,
      FreeM.countQueries_pure, add_zero]
  rw [h1]
  exact Nat.add_le_add (lem_3_2 f oracle) (cor_3_4 G f oracle)

/-- Elementary upper bound relating `Nat.clog 2 n` to `Real.log n` for `n ≥ 2`. -/
theorem nat_clog_two_le_four_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 4 * Real.log n := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [one_div, Real.log_inv] at h1
    linarith
  have hlogn : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hpos_clog : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  have hnat : 2 ^ (Nat.clog 2 n - 1) < n := by
    by_contra hle
    push Not at hle
    have hle' : Nat.clog 2 n ≤ Nat.clog 2 n - 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
    omega
  have hpow : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by exact_mod_cast hnat
  have hclog_sub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log n := by
    have h1 := Real.log_lt_log (by positivity) hpow
    rwa [Real.log_pow] at h1
  have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hpos_clog, Nat.cast_one]
  rw [hcast] at hclog_sub
  have hnonneg : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast hpos_clog
    linarith
  have hhalf : ((Nat.clog 2 n : ℝ) - 1) * (1 / 2) ≤ ((Nat.clog 2 n : ℝ) - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 hnonneg
  linarith

/-- **Section 2 Item 1 (`main.tex:79`)**: For `n ≥ 2`, `ColorSolve` with `k = χ(H)` makes at most
`4 * n * log n + 2 * n * χ(H)` probes (`O(n log n + n χ(H))`). -/
theorem colorSolveByChromaticNumber_queries_le_real [Fintype V] (G : SimpleGraph V)
    (hn : 2 ≤ Fintype.card V) (oracle : {ι : Type} → LEQuery V ι → ι) :
    ((colorSolveByChromaticNumber G).countQueries oracle : ℝ) ≤
      4 * (Fintype.card V : ℝ) * Real.log (Fintype.card V) +
        2 * (Fintype.card V : ℝ) * (Gᶜ.chromaticNumber.toNat : ℝ) := by
  classical
  unfold colorSolveByChromaticNumber
  dsimp only
  refine (Nat.cast_le (α := ℝ) |>.mpr (colorSolve_queries_le G _ oracle)).trans ?_
  push_cast
  have hsub : ((Gᶜ.chromaticNumber.toNat - 1 : ℕ) : ℝ) ≤ (Gᶜ.chromaticNumber.toNat : ℝ) := by
    exact_mod_cast Nat.sub_le _ 1
  have hlog := nat_clog_two_le_four_mul_log hn
  have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Probe lower bound for `ColorSolve`: every ordered pair `(i, j)` of distinct color classes
having at least one edge of `G` between them contributes at least one probe to `ColorSolve`. -/
theorem colorSolve_queries_ge_crossPairs [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (f : Gᶜ.Coloring (Fin k))
    (oracle : {ι : Type} → LEQuery V ι → ι) :
    (Finset.univ.filter fun p : Fin k × Fin k ↦
        p.1 ≠ p.2 ∧ ∃ u v : V, f u = p.2 ∧ f v = p.1 ∧ G.Adj u v).card ≤
      (colorSolve G f).countQueries oracle := by
  classical
  set vs := (Finset.univ : Finset V).toList
  set chains := (sortColorClasses f vs).eval oracle
  have hchain_mem : ∀ (i : Fin k) (w : V), w ∈ chains i ↔ f w = i := fun i w ↦ by
    have heq : chains i = (mergeSort (colorClassList f vs i)).eval oracle := by
      simp only [chains, sortColorClasses, eval_seqFinM]
    rw [heq, (mergeSort_perm oracle _).mem_iff]
    simp only [colorClassList, List.mem_filter, vs, Finset.mem_toList, Finset.mem_univ, true_and,
      decide_eq_true_eq]
  have hdecomp : (colorSolve G f).countQueries oracle =
      (sortColorClasses f vs).countQueries oracle +
      ∑ i : Fin k, ∑ j : Fin k,
        (if i = j then (pure [] : FreeM (LEQuery V) (List (V × V)))
          else @addEdges V G (Classical.decRel G.Adj) (chains i) (chains j)).countQueries
            oracle := by
    simp only [colorSolve, colorSolveList, colorSolveAuxList, FreeM.countQueries_bind,
      FreeM.countQueries_pure, add_zero, allAddEdges, countQueries_seqFinM, vs, chains]
  rw [hdecomp]
  have hcard_eq :
      (Finset.univ.filter fun p : Fin k × Fin k ↦
          p.1 ≠ p.2 ∧ ∃ u v : V, f u = p.2 ∧ f v = p.1 ∧ G.Adj u v).card =
        ∑ i : Fin k, ∑ j : Fin k,
          if i ≠ j ∧ ∃ u v : V, f u = j ∧ f v = i ∧ G.Adj u v then 1 else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
  rw [hcard_eq]
  refine le_add_of_nonneg_of_le (Nat.zero_le _) ?_
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h1 h2
  · exact (h1.1 h2).elim
  · obtain ⟨_, u, v, hu, hv, hG⟩ := h1
    exact @addEdges_queries_pos_of_crossEdge V G (Classical.decRel G.Adj) oracle (chains i)
      (chains j) ⟨u, (hchain_mem j u).mpr hu, v, (hchain_mem i v).mpr hv, hG⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _

end ColorSolve

/-! ### Formalization Notes Counterexamples for Section 3 -/

section FormalizationNotes

variable {V : Type}

/-- Literal-pseudocode inner scan of `AddEdges` (`main.tex:113`), breaking on `probe = 1`
(`true`) and updating `r` on `probe = 0` (`false`). -/
def addEdgesLiteralScan (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (ci : List V) :
    ℕ → ℕ → FreeM (LEQuery V) ℕ
  | 0, r => pure r
  | k + 1, r =>
    if hk : k < ci.length then
      if G.Adj u ci[k] then do
        let c ← LEQuery.ask u ci[k]
        if c then
          pure r
        else
          addEdgesLiteralScan G u ci k k
      else
        addEdgesLiteralScan G u ci k r
    else
      addEdgesLiteralScan G u ci k r

/-- Literal-pseudocode outer loop of `AddEdges` (`main.tex:110–121`). -/
def addEdgesLiteralLoop (G : SimpleGraph V) [DecidableRel G.Adj] (ci : List V) :
    List V → ℕ → FreeM (LEQuery V) (List (V × V))
  | [], _ => pure []
  | u :: rest, r => do
    let r' ← addEdgesLiteralScan G u ci r r
    let tail ← addEdgesLiteralLoop G ci rest r'
    if h : r' < ci.length then
      pure ((u, ci[r']) :: tail)
    else
      pure tail

/-- Literal-pseudocode `AddEdges(i, j)` (`main.tex:105–122`) with the inverted `probe = 1` break
condition of line 5 (`main.tex:113`). -/
def addEdgesLiteral (G : SimpleGraph V) [DecidableRel G.Adj] (ci cj : List V) :
    FreeM (LEQuery V) (List (V × V)) :=
  addEdgesLiteralLoop G ci cj.reverse ci.length

/-- Connected 3-vertex path graph `0 — 1 — 2` whose complement (forbidden graph `H`) has the
single edge `{0, 2}`, hence `χ(H) = 2`. -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> contradiction⟩

/-- Adjacency characterization for `pathThreeGraph`. -/
theorem pathThreeGraph_adj_iff (u v : Fin 3) :
    pathThreeGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) :=
  Iff.rfl

instance : DecidableRel pathThreeGraph.Adj := fun u v ↦
  decidable_of_iff' _ (pathThreeGraph_adj_iff u v)

/-- Acyclic Hamiltonian orientation `0 → 1 → 2` of `pathThreeGraph`. -/
def pathThreeDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Adjacency characterization for `pathThreeDigraph`. -/
theorem pathThreeDigraph_adj_iff (u v : Fin 3) :
    pathThreeDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) :=
  Iff.rfl

instance : DecidableRel pathThreeDigraph.Adj := fun u v ↦
  decidable_of_iff' _ (pathThreeDigraph_adj_iff u v)

/-- Proper 2-coloring of `pathThreeGraphᶜ`: color class `0` is `{0, 1}` and color class `1` is
`{2}`. -/
def pathThreeColoring : pathThreeGraphᶜ.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun v ↦ if v = 2 then 1 else 0) fun {u v} huv ↦ by
    rcases huv with ⟨hne, hno⟩
    fin_cases u <;> fin_cases v <;> simp_all [pathThreeGraph]

/-- `pathThreeDigraph` is an acyclic orientation of `pathThreeGraph` with a Hamiltonian path
`[0, 1, 2]`, and `pathThreeGraphᶜ` has chromatic number `2`. -/
theorem pathThree_valid_instance :
    IsAcyclicOrientation pathThreeGraph pathThreeDigraph ∧
    IsHamiltonianPath pathThreeDigraph [0, 1, 2] ∧
    pathThreeGraphᶜ.chromaticNumber = 2 := by
  have hO : IsOrientation pathThreeGraph pathThreeDigraph :=
    { adj_of_dir := fun {u v} h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pathThreeGraph]
      dir_of_adj := fun {u v} h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [pathThreeDigraph]
      asymm := fun {u v} h1 h2 ↦ by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> contradiction }
  have hlt : ∀ u v : Fin 3, pathThreeDigraph.Adj u v → u < v := fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hA : IsAcyclic pathThreeDigraph := by
    rw [isAcyclic_iff]
    intro v hv
    have hlt' : v < v :=
      Relation.transGen_minimal (r' := (· < ·)) hlt v v hv
    exact lt_irrefl v hlt'
  have hH : IsHamiltonianPath pathThreeDigraph [0, 1, 2] :=
    { nodup := by decide
      complete := fun v ↦ by fin_cases v <;> decide
      chain := by simp [pathThreeDigraph] }
  have hchi : pathThreeGraphᶜ.chromaticNumber = 2 := by
    apply le_antisymm
    · exact SimpleGraph.Colorable.chromaticNumber_le
        (show pathThreeGraphᶜ.Colorable 2 from ⟨pathThreeColoring⟩)
    · refine SimpleGraph.two_le_chromaticNumber_of_adj (u := 0) (v := 2) ?_
      exact ⟨by decide, by simp [pathThreeGraph]⟩
  exact ⟨⟨hO, hA⟩, hH, hchi⟩

/-- **Formalization Note Counterexample A (`main.tex:113`)**: On the 3-vertex connected Hamiltonian
instance `pathThreeGraph` / `pathThreeDigraph` (`χ(H) = 2`), the literal `probe = 1` break
condition of Algorithm `AddEdges` line 5 omits the forward edge `(1, 2)` in `AddEdges(1, 0)` and
emits the reversed edge `(2, 1)` in `AddEdges(0, 1)`. -/
theorem addEdgesLiteral_counterexample :
    ((1 : Fin 3), (2 : Fin 3)) ∉
      (addEdgesLiteral pathThreeGraph [2] [0, 1]).eval (probeOracle pathThreeDigraph) ∧
    ((2 : Fin 3), (1 : Fin 3)) ∈
      (addEdgesLiteral pathThreeGraph [0, 1] [2]).eval (probeOracle pathThreeDigraph) ∧
    ¬ pathThreeDigraph.Adj 2 1 := by
  have h12 : pathThreeGraph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h21 : pathThreeGraph.Adj 2 1 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have h02 : ¬ pathThreeGraph.Adj 0 2 := by simp [pathThreeGraph]
  have h20 : ¬ pathThreeGraph.Adj 2 0 := by simp [pathThreeGraph]
  have hp12 : probeOracle pathThreeDigraph (.le 1 2) = true := by
    rw [probeOracle_le]; simp [pathThreeDigraph]
  have hp21 : probeOracle pathThreeDigraph (.le 2 1) = false := by
    rw [probeOracle_le]; simp [pathThreeDigraph]
  have heval1 :
      (addEdgesLiteral pathThreeGraph [2] [0, 1]).eval (probeOracle pathThreeDigraph) = [] := by
    simp [addEdgesLiteral, addEdgesLiteralLoop, addEdgesLiteralScan, h12, h02, hp12]
  have heval2 :
      (addEdgesLiteral pathThreeGraph [0, 1] [2]).eval (probeOracle pathThreeDigraph) =
        [(2, 1)] := by
    simp [addEdgesLiteral, addEdgesLiteralLoop, addEdgesLiteralScan, h21, h20, hp21]
  refine ⟨?_, ?_, by simp [pathThreeDigraph]⟩
  · rw [heval1]; simp
  · rw [heval2]; simp

/-- **Formalization Note Counterexample B (`main.tex:165`)**: On the 3-vertex connected Hamiltonian
instance `pathThreeGraph` / `pathThreeDigraph` (`χ(H) = 2`), the prose-consistent `AddEdges(1, 0)`
inserts the forbidden pair `(0, 2)` into the auxiliary digraph `A` (since `0 → 1 → 2` in `D⁺`),
disproving the literal claim "`A` is a subgraph of `D`" at `main.tex:165`, while `A ⊆ D⁺` and
`ColorSolve` recovers `D` identically. -/
theorem colorSolveAux_not_subgraph_counterexample :
    ((0 : Fin 3), (2 : Fin 3)) ∈
      (addEdges pathThreeGraph [2] [0, 1]).eval (probeOracle pathThreeDigraph) ∧
    ¬ pathThreeDigraph.Adj 0 2 ∧
    ¬ pathThreeGraph.Adj 0 2 ∧
    Relation.TransGen pathThreeDigraph.Adj 0 2 ∧
    (colorSolve pathThreeGraph pathThreeColoring).eval (probeOracle pathThreeDigraph) =
      pathThreeDigraph := by
  have h12 : pathThreeGraph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hp12 : probeOracle pathThreeDigraph (.le 1 2) = true := by
    rw [probeOracle_le]; simp [pathThreeDigraph]
  have heval :
      (addEdges pathThreeGraph [2] [0, 1]).eval (probeOracle pathThreeDigraph) =
        [(1, 2), (0, 2)] := by
    simp [addEdges, addEdgesLoop, addEdgesScan, h12, hp12]
  refine ⟨?_, by simp [pathThreeDigraph], by simp [pathThreeGraph], ?_, ?_⟩
  · rw [heval]; simp
  · exact Relation.TransGen.tail
      (Relation.TransGen.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩)
  · exact colorSolve_correct pathThree_valid_instance.1 pathThreeColoring
      (isProbeOracle_probeOracle pathThreeGraph pathThreeDigraph)

end FormalizationNotes

end Papers.arxiv_2509_02616
