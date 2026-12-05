module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Federico Corò, Giacomo
   Paesani, "The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs",
   arXiv:2504.04897, https://arxiv.org/abs/2504.04897. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04897.EternalVertexCover
public import Papers.arxiv_2504_04897.MelonGraph
public import Papers.arxiv_2504_04897.SeriesParallel
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded Eternal Vertex Cover Gap on Biconnected Series-Parallel Graphs

This module formalizes **Lemma `lem:unbounded`** from Section 4 of Calamoneri–Corò–Paesani
(`arXiv:2504.04897`), showing that even among biconnected series-parallel graphs, `evc(G) - vc(G)`
can be arbitrarily large and `evc(G) / vc(G)` approaches the Klostermeyer–Mynhardt upper bound `2`:

* `GapVert k m` / `gapGraphAux k m`: the parallel composition of `K_{2, k+3}` with `m` copies of
  the series composition of a `2`-path and `K_{2, k+3}`.
* `gapGraph k := gapGraphAux k k`: the paper's graph `G_k`, proved biconnected
  (`gapGraph_isBiconnected`), two-terminal series-parallel (`gapGraph_isTwoTerminalSeriesParallel`),
  with exact vertex cover number `vc(G_k) = k + 2` (`gapGraph_vc_eq`) and lower bound
  `2 * k + 2 ≤ evc(G_k)` (`gapGraph_evc_ge`).
* `exists_biconnected_sp_evc_gap`: for every `k : ℕ`, `G_k` satisfies `vc(G_k) + k ≤ evc(G_k)` and
  `(evc(G_k) : ℝ) ≥ (2 - 2 / (k + 2 : ℝ)) * vc(G_k)`.
* `exists_biconnected_sp_evc_gap_ge_three`: for every `k ≥ 3`, the paper's weaker ratio
  `(2 - 2 / (k - 2 : ℝ)) * vc(G_k)` also holds.
* `not_exists_graph_literal_unbounded_ratio_zero_or_one`: compiles a refutation of the source
  paper's literal sign typo `2 - 2 / (k - 2)` at `k ∈ {0, 1}` (where the ratio equals `3` or `4`,
  impossible for any finite graph with an edge by
  `eternalVertexCoverNum_le_two_mul_vertexCoverNum`).
-/

namespace Papers.arxiv_2504_04897

public section

section GapGraphDefinition

/-- Vertices of the auxiliary graph `gapGraphAux k m`: one direct copy of `K_{2, k+3}` between
`source` and `sink` (midpoints `direct r`), together with `m` parallel copies of `H'_k` (each
having an intermediate vertex `mid i`, a midpoint `top i` between `source` and `mid i`, and
`k + 3` midpoints `bot i r` between `mid i` and `sink`). -/
inductive GapVert (k m : ℕ) : Type
  | source : GapVert k m
  | sink : GapVert k m
  | direct (r : Fin (k + 3)) : GapVert k m
  | mid (i : Fin m) : GapVert k m
  | top (i : Fin m) : GapVert k m
  | bot (i : Fin m) (r : Fin (k + 3)) : GapVert k m
  deriving DecidableEq

/-- Equivalence exhibiting `GapVert k m` as a finite type. -/
def gapVertEquiv (k m : ℕ) :
    GapVert k m ≃
      (Bool ⊕ Fin (k + 3)) ⊕ (Fin m ⊕ Fin m ⊕ (Fin m × Fin (k + 3))) where
  toFun
    | .source => .inl (.inl true)
    | .sink => .inl (.inl false)
    | .direct r => .inl (.inr r)
    | .mid i => .inr (.inl i)
    | .top i => .inr (.inr (.inl i))
    | .bot i r => .inr (.inr (.inr (i, r)))
  invFun
    | .inl (.inl true) => .source
    | .inl (.inl false) => .sink
    | .inl (.inr r) => .direct r
    | .inr (.inl i) => .mid i
    | .inr (.inr (.inl i)) => .top i
    | .inr (.inr (.inr (i, r))) => .bot i r
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with (b | r) | (i | i | ⟨i, r⟩)
    · cases b <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl

instance instFintypeGapVert (k m : ℕ) : Fintype (GapVert k m) :=
  Fintype.ofEquiv _ (gapVertEquiv k m).symm

/-- Adjacency predicate for `gapGraphAux k m`. -/
private def gapAdj (k m : ℕ) : GapVert k m → GapVert k m → Prop
  | .source, .direct _ => True
  | .direct _, .source => True
  | .sink, .direct _ => True
  | .direct _, .sink => True
  | .source, .top _ => True
  | .top _, .source => True
  | .top i, .mid j => i = j
  | .mid i, .top j => i = j
  | .mid i, .bot j _ => i = j
  | .bot i _, .mid j => i = j
  | .sink, .bot _ _ => True
  | .bot _ _, .sink => True
  | _, _ => False

/-- Auxiliary graph `gapGraphAux k m` with `m` copies of `H'_k` in parallel with `K_{2, k+3}`. -/
def gapGraphAux (k m : ℕ) : SimpleGraph (GapVert k m) where
  Adj := gapAdj k m
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- The biconnected series-parallel graph `G_k` of Lemma `lem:unbounded`. -/
abbrev gapGraph (k : ℕ) : SimpleGraph (GapVert k k) := gapGraphAux k k

end GapGraphDefinition

section GapGraphStructure

/-- Vertices of the single branch `H'_k` (series composition of a `2`-path and `K_{2, k+3}`). -/
private inductive BranchVert (k : ℕ) : Type
  | source : BranchVert k
  | sink : BranchVert k
  | mid : BranchVert k
  | top : BranchVert k
  | bot (r : Fin (k + 3)) : BranchVert k
  deriving DecidableEq

private def branchAdj (k : ℕ) : BranchVert k → BranchVert k → Prop
  | .source, .top => True
  | .top, .source => True
  | .top, .mid => True
  | .mid, .top => True
  | .mid, .bot _ => True
  | .bot _, .mid => True
  | .sink, .bot _ => True
  | .bot _, .sink => True
  | _, _ => False

private def branchGraph (k : ℕ) : SimpleGraph (BranchVert k) where
  Adj := branchAdj k
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- `H_k = K_{2, k+3}` (all `k + 3` paths of length `2`) is two-terminal series-parallel. -/
private lemma gapGraphAux_zero_isTTSP (k : ℕ) :
    IsTwoTerminalSeriesParallel (gapGraphAux k 0) .source .sink := by
  let len : Fin (k + 3) → ℕ := fun _ ↦ 2
  have hsp := melonGraph_isTwoTerminalSeriesParallel (k := k + 3) (by omega)
    (len := len) (fun _ ↦ by dsimp [len]; omega)
  let f : MelonVert len → GapVert k 0
    | .source => .source
    | .sink => .sink
    | .inner r _ => .direct r
  let g : GapVert k 0 → MelonVert len
    | .source => .source
    | .sink => .sink
    | .direct r => .inner r ⟨0, by decide⟩
    | .mid i => i.elim0
    | .top i => i.elim0
    | .bot i _ => i.elim0
  let e : melonGraph len ≃g gapGraphAux k 0 :=
    { toFun := f
      invFun := g
      left_inv := fun v ↦ by
        cases v with
        | source => rfl
        | sink => rfl
        | inner r j =>
          dsimp [f, g]
          exact congrArg (MelonVert.inner r)
            (Fin.ext (by have := j.isLt; dsimp [len] at this ⊢; omega))
      right_inv := fun v ↦ by
        cases v with
        | source => rfl
        | sink => rfl
        | direct r => rfl
        | mid i => exact i.elim0
        | top i => exact i.elim0
        | bot i _ => exact i.elim0
      map_rel_iff' := by
        intro u v
        cases u with
        | source =>
          cases v with
          | source =>
            dsimp [f]
            exact ⟨fun h ↦ False.elim h, fun h ↦ absurd h ((melonGraph len).loopless.irrefl _)⟩
          | sink =>
            constructor
            · intro h; exact False.elim h
            · intro h
              obtain ⟨r, hr⟩ := (melonGraph_adj_sink_source len).mp h.symm
              dsimp [len] at hr; omega
          | inner r j =>
            dsimp [f]
            rw [melonGraph_adj_source_inner]
            have := j.isLt; dsimp [len] at this ⊢
            exact ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩
        | sink =>
          cases v with
          | source =>
            constructor
            · intro h; exact False.elim h
            · intro h
              obtain ⟨r, hr⟩ := (melonGraph_adj_sink_source len).mp h
              dsimp [len] at hr; omega
          | sink =>
            dsimp [f]
            exact ⟨fun h ↦ False.elim h, fun h ↦ absurd h ((melonGraph len).loopless.irrefl _)⟩
          | inner r j =>
            dsimp [f]
            rw [melonGraph_adj_sink_inner]
            have := j.isLt; dsimp [len] at this ⊢
            exact ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩
        | inner r₁ j₁ =>
          cases v with
          | source =>
            dsimp [f]
            rw [SimpleGraph.adj_comm (G := melonGraph len), melonGraph_adj_source_inner]
            have := j₁.isLt; dsimp [len] at this ⊢
            exact ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩
          | sink =>
            dsimp [f]
            rw [SimpleGraph.adj_comm (G := melonGraph len), melonGraph_adj_sink_inner]
            have := j₁.isLt; dsimp [len] at this ⊢
            exact ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩
          | inner r₂ j₂ =>
            dsimp [f]
            rw [melonGraph_adj_inner_inner]
            have h1 := j₁.isLt; have h2 := j₂.isLt; dsimp [len] at h1 h2
            exact ⟨fun h ↦ False.elim h, fun ⟨_, h⟩ ↦ by omega⟩ }
  exact hsp.iso e rfl rfl

/-- The branch graph `H'_k` is two-terminal series-parallel (`2`-path in series with
`K_{2, k+3}`). -/
private lemma branchGraph_isTTSP (k : ℕ) :
    IsTwoTerminalSeriesParallel (branchGraph k) .source .sink := by
  have hp2 :
      IsTwoTerminalSeriesParallel (SimpleGraph.pathGraph 3) ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    isTwoTerminalSeriesParallel_pathGraph (n := 3) (by decide)
  have hH : IsTwoTerminalSeriesParallel (gapGraphAux k 0) .source .sink :=
    gapGraphAux_zero_isTTSP k
  have hser := IsTwoTerminalSeriesParallel.series hp2 hH (fun h ↦ by cases h)
  let f : Fin 3 ⊕ {y : GapVert k 0 // y ≠ .source} → BranchVert k
    | .inl ⟨0, _⟩ => .source
    | .inl ⟨1, _⟩ => .top
    | .inl ⟨2, _⟩ => .mid
    | .inr ⟨.sink, _⟩ => .sink
    | .inr ⟨.direct r, _⟩ => .bot r
    | .inr ⟨.source, h⟩ => (h rfl).elim
    | .inr ⟨.mid i, _⟩ => i.elim0
    | .inr ⟨.top i, _⟩ => i.elim0
    | .inr ⟨.bot i _, _⟩ => i.elim0
  let g : BranchVert k → Fin 3 ⊕ {y : GapVert k 0 // y ≠ .source}
    | .source => .inl ⟨0, by decide⟩
    | .top => .inl ⟨1, by decide⟩
    | .mid => .inl ⟨2, by decide⟩
    | .sink => .inr ⟨.sink, fun h ↦ by cases h⟩
    | .bot r => .inr ⟨.direct r, fun h ↦ by cases h⟩
  let e : seriesCompose (SimpleGraph.pathGraph 3) ⟨2, by decide⟩ (gapGraphAux k 0) .source ≃g
      branchGraph k :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ by
        rcases x with i | ⟨y, hy⟩
        · fin_cases i <;> rfl
        · cases y with
          | source => exact (hy rfl).elim
          | sink => rfl
          | direct r => rfl
          | mid i => exact i.elim0
          | top i => exact i.elim0
          | bot i _ => exact i.elim0
      right_inv := fun v ↦ by cases v <;> rfl
      map_rel_iff' := by
        rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩)
        · rw [seriesCompose_adj_inl_inl]
          fin_cases a <;> fin_cases b <;>
            simp [f, branchGraph, branchAdj, SimpleGraph.pathGraph_adj]
        · rw [seriesCompose_adj_inl_inr]
          cases b with
          | source => exact (hb rfl).elim
          | sink =>
            fin_cases a <;> simp [f, branchGraph, branchAdj, gapGraphAux, gapAdj]
          | direct r =>
            fin_cases a <;> simp [f, branchGraph, branchAdj, gapGraphAux, gapAdj]
          | mid i => exact i.elim0
          | top i => exact i.elim0
          | bot i _ => exact i.elim0
        · rw [seriesCompose_adj_inr_inl]
          cases a with
          | source => exact (ha rfl).elim
          | sink =>
            fin_cases b <;> simp [f, branchGraph, branchAdj, gapGraphAux, gapAdj]
          | direct r =>
            fin_cases b <;> simp [f, branchGraph, branchAdj, gapGraphAux, gapAdj]
          | mid i => exact i.elim0
          | top i => exact i.elim0
          | bot i _ => exact i.elim0
        · rw [seriesCompose_adj_inr_inr]
          cases a with
          | source => exact (ha rfl).elim
          | sink =>
            cases b with
            | source => exact (hb rfl).elim
            | sink => simp [f, branchGraph, gapGraphAux]
            | direct r => simp [f, branchGraph, branchAdj, gapGraphAux, gapAdj]
            | mid i => exact i.elim0
            | top i => exact i.elim0
            | bot i _ => exact i.elim0
          | direct r =>
            cases b with
            | source => exact (hb rfl).elim
            | sink => simp [f, branchGraph, branchAdj, gapGraphAux, gapAdj]
            | direct r' => simp [f, branchGraph, branchAdj, gapGraphAux, gapAdj]
            | mid i => exact i.elim0
            | top i => exact i.elim0
            | bot i _ => exact i.elim0
          | mid i => exact i.elim0
          | top i => exact i.elim0
          | bot i _ => exact i.elim0 }
  exact hser.iso e rfl rfl

/-- Every `gapGraphAux k m` is two-terminal series-parallel between `.source` and `.sink`. -/
theorem gapGraphAux_isTwoTerminalSeriesParallel (k m : ℕ) :
    IsTwoTerminalSeriesParallel (gapGraphAux k m) .source .sink := by
  induction m with
  | zero => exact gapGraphAux_zero_isTTSP k
  | succ m ih =>
    have hpar := IsTwoTerminalSeriesParallel.parallel ih (branchGraph_isTTSP k)
    let f : GapVert k m ⊕ {y : BranchVert k // y ≠ .source ∧ y ≠ .sink} → GapVert k (m + 1)
      | .inl .source => .source
      | .inl .sink => .sink
      | .inl (.direct r) => .direct r
      | .inl (.mid i) => .mid i.castSucc
      | .inl (.top i) => .top i.castSucc
      | .inl (.bot i r) => .bot i.castSucc r
      | .inr ⟨.mid, _⟩ => .mid (Fin.last m)
      | .inr ⟨.top, _⟩ => .top (Fin.last m)
      | .inr ⟨.bot r, _⟩ => .bot (Fin.last m) r
      | .inr ⟨.source, h⟩ => (h.1 rfl).elim
      | .inr ⟨.sink, h⟩ => (h.2 rfl).elim
    let g : GapVert k (m + 1) → GapVert k m ⊕ {y : BranchVert k // y ≠ .source ∧ y ≠ .sink}
      | .source => .inl .source
      | .sink => .inl .sink
      | .direct r => .inl (.direct r)
      | .mid i =>
        if hi : i.1 < m then .inl (.mid ⟨i.1, hi⟩)
        else .inr ⟨.mid, ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩⟩
      | .top i =>
        if hi : i.1 < m then .inl (.top ⟨i.1, hi⟩)
        else .inr ⟨.top, ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩⟩
      | .bot i r =>
        if hi : i.1 < m then .inl (.bot ⟨i.1, hi⟩ r)
        else .inr ⟨.bot r, ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩⟩
    let e : parallelCompose (gapGraphAux k m) .source .sink (branchGraph k) .source .sink ≃g
        gapGraphAux k (m + 1) :=
      { toFun := f
        invFun := g
        left_inv := fun x ↦ by
          rcases x with x | ⟨y, hy1, hy2⟩
          · cases x with
            | source => rfl
            | sink => rfl
            | direct r => rfl
            | mid i => simp [f, g, i.isLt]
            | top i => simp [f, g, i.isLt]
            | bot i r => simp [f, g, i.isLt]
          · cases y with
            | source => exact (hy1 rfl).elim
            | sink => exact (hy2 rfl).elim
            | mid => simp [f, g]
            | top => simp [f, g]
            | bot r => simp [f, g]
        right_inv := fun v ↦ by
          cases v with
          | source => rfl
          | sink => rfl
          | direct r => rfl
          | mid i =>
            dsimp [g]
            split_ifs with hi
            · rfl
            · exact congrArg GapVert.mid (Fin.ext (by dsimp [Fin.last]; omega))
          | top i =>
            dsimp [g]
            split_ifs with hi
            · rfl
            · exact congrArg GapVert.top (Fin.ext (by dsimp [Fin.last]; omega))
          | bot i r =>
            dsimp [g]
            split_ifs with hi
            · rfl
            · exact congrArg (fun j ↦ GapVert.bot j r) (Fin.ext (by dsimp [Fin.last]; omega))
        map_rel_iff' := by
          rintro (a | ⟨a, ha1, ha2⟩) (b | ⟨b, hb1, hb2⟩)
          · rw [parallelCompose_adj_inl_inl]
            cases a <;> cases b <;>
              simp [f, gapGraphAux, gapAdj, branchGraph, branchAdj, Fin.castSucc_inj]
          · rw [parallelCompose_adj_inl_inr]
            cases b with
            | source => exact (hb1 rfl).elim
            | sink => exact (hb2 rfl).elim
            | mid =>
              cases a <;> simp [f, gapGraphAux, gapAdj, branchGraph, branchAdj,
                Fin.castSucc_ne_last]
            | top =>
              cases a <;> simp [f, gapGraphAux, gapAdj, branchGraph, branchAdj,
                Fin.castSucc_ne_last]
            | bot r =>
              cases a <;> simp [f, gapGraphAux, gapAdj, branchGraph, branchAdj,
                Fin.castSucc_ne_last]
          · rw [parallelCompose_adj_inr_inl]
            cases a with
            | source => exact (ha1 rfl).elim
            | sink => exact (ha2 rfl).elim
            | mid =>
              cases b <;> simp [f, gapGraphAux, gapAdj, branchGraph, branchAdj,
                (Fin.castSucc_ne_last _).symm]
            | top =>
              cases b <;> simp [f, gapGraphAux, gapAdj, branchGraph, branchAdj,
                (Fin.castSucc_ne_last _).symm]
            | bot r =>
              cases b <;> simp [f, gapGraphAux, gapAdj, branchGraph, branchAdj,
                (Fin.castSucc_ne_last _).symm]
          · rw [parallelCompose_adj_inr_inr]
            cases a with
            | source => exact (ha1 rfl).elim
            | sink => exact (ha2 rfl).elim
            | mid =>
              cases b with
              | source => exact (hb1 rfl).elim
              | sink => exact (hb2 rfl).elim
              | mid => simp [f, gapGraphAux, branchGraph]
              | top => simp [f, gapGraphAux, gapAdj, branchGraph, branchAdj]
              | bot r => simp [f, gapGraphAux, gapAdj, branchGraph, branchAdj]
            | top =>
              cases b with
              | source => exact (hb1 rfl).elim
              | sink => exact (hb2 rfl).elim
              | mid => simp [f, gapGraphAux, gapAdj, branchGraph, branchAdj]
              | top => simp [f, gapGraphAux, branchGraph]
              | bot r => simp [f, gapGraphAux, gapAdj, branchGraph, branchAdj]
            | bot r =>
              cases b with
              | source => exact (hb1 rfl).elim
              | sink => exact (hb2 rfl).elim
              | mid => simp [f, gapGraphAux, gapAdj, branchGraph, branchAdj]
              | top => simp [f, gapGraphAux, gapAdj, branchGraph, branchAdj]
              | bot r' => simp [f, gapGraphAux, gapAdj, branchGraph, branchAdj] }
    exact hpar.iso e rfl rfl

/-- Every `gapGraph k` is two-terminal series-parallel, hence series-parallel. -/
theorem gapGraph_isTwoTerminalSeriesParallel (k : ℕ) :
    IsTwoTerminalSeriesParallel (gapGraph k) .source .sink :=
  gapGraphAux_isTwoTerminalSeriesParallel k k

/-- Every `gapGraph k` is series-parallel. -/
theorem gapGraph_isSeriesParallel (k : ℕ) : IsSeriesParallel (gapGraph k) :=
  (gapGraph_isTwoTerminalSeriesParallel k).isSeriesParallel

/-- Every `gapGraph k` (`k : ℕ`) is connected. -/
theorem gapGraph_connected (k : ℕ) : (gapGraph k).Connected := by
  have : Nonempty (GapVert k k) := ⟨.source⟩
  refine ⟨fun u v ↦ ?_⟩
  have to_sink : ∀ w : GapVert k k, (gapGraph k).Reachable w .sink := fun w ↦ by
    cases w with
    | sink => exact SimpleGraph.Reachable.refl _
    | direct r => exact SimpleGraph.Adj.reachable trivial
    | source =>
      exact (SimpleGraph.Adj.reachable (G := gapGraph k) (u := .source)
        (v := .direct ⟨0, by omega⟩) trivial).trans
        (SimpleGraph.Adj.reachable (G := gapGraph k) (u := .direct ⟨0, by omega⟩)
          (v := .sink) trivial)
    | bot i r => exact SimpleGraph.Adj.reachable trivial
    | mid i =>
      exact (SimpleGraph.Adj.reachable (G := gapGraph k) (u := .mid i)
        (v := .bot i ⟨0, by omega⟩) rfl).trans
        (SimpleGraph.Adj.reachable (G := gapGraph k) (u := .bot i ⟨0, by omega⟩)
          (v := .sink) trivial)
    | top i =>
      exact (SimpleGraph.Adj.reachable (G := gapGraph k) (u := .top i) (v := .mid i) rfl).trans
        ((SimpleGraph.Adj.reachable (G := gapGraph k) (u := .mid i)
          (v := .bot i ⟨0, by omega⟩) rfl).trans
          (SimpleGraph.Adj.reachable (G := gapGraph k) (u := .bot i ⟨0, by omega⟩)
            (v := .sink) trivial))
  exact (to_sink u).trans (to_sink v).symm

/-- Every `gapGraph k` (`k : ℕ`) is biconnected (`SimpleGraph.IsBiconnected`). -/
theorem gapGraph_isBiconnected (k : ℕ) : (gapGraph k).IsBiconnected := by
  have hconn := gapGraph_connected k
  refine ⟨hconn, fun v hv ↦ ?_⟩
  rw [hconn.isCutVertex_iff_not_preconnected] at hv
  apply hv
  let H := (gapGraph k).induce ({v}ᶜ : Set (GapVert k k))
  by_cases hvsink : v = .sink
  · subst hvsink
    have hs_mem : (GapVert.source : GapVert k k) ∈ ({GapVert.sink}ᶜ : Set _) := by
      intro h; cases h
    have hreach : ∀ x : ({GapVert.sink}ᶜ : Set (GapVert k k)),
        H.Reachable x ⟨.source, hs_mem⟩ := by
      rintro ⟨x, hx⟩
      cases x with
      | sink => exact (hx rfl).elim
      | source => exact SimpleGraph.Reachable.refl _
      | direct r => exact SimpleGraph.Adj.reachable trivial
      | top i => exact SimpleGraph.Adj.reachable trivial
      | mid i =>
        have hti : (GapVert.top i : GapVert k k) ∈ ({GapVert.sink}ᶜ : Set _) := by
          intro h; cases h
        exact (SimpleGraph.Adj.reachable (G := H) (u := ⟨.mid i, hx⟩) (v := ⟨.top i, hti⟩)
          rfl).trans (SimpleGraph.Adj.reachable (G := H) (u := ⟨.top i, hti⟩)
            (v := ⟨.source, hs_mem⟩) trivial)
      | bot i r =>
        have hmi : (GapVert.mid i : GapVert k k) ∈ ({GapVert.sink}ᶜ : Set _) := by
          intro h; cases h
        have hti : (GapVert.top i : GapVert k k) ∈ ({GapVert.sink}ᶜ : Set _) := by
          intro h; cases h
        exact (SimpleGraph.Adj.reachable (G := H) (u := ⟨.bot i r, hx⟩) (v := ⟨.mid i, hmi⟩)
          rfl).trans ((SimpleGraph.Adj.reachable (G := H) (u := ⟨.mid i, hmi⟩) (v := ⟨.top i, hti⟩)
            rfl).trans (SimpleGraph.Adj.reachable (G := H) (u := ⟨.top i, hti⟩)
              (v := ⟨.source, hs_mem⟩) trivial))
    intro a b
    exact (hreach a).trans (hreach b).symm
  · -- `v ≠ .sink`: every vertex `x ≠ v` can reach `.sink` in `H`.
    have ht_mem : (GapVert.sink : GapVert k k) ∈ ({v}ᶜ : Set _) := fun h ↦ hvsink h.symm
    have hs_to_t : ∀ hs : (GapVert.source : GapVert k k) ∈ ({v}ᶜ : Set _),
        H.Reachable ⟨.source, hs⟩ ⟨.sink, ht_mem⟩ := by
      intro hs
      -- Pick `r : Fin (k + 3)` with `.direct r ≠ v`.
      have hex : ∃ r : Fin (k + 3), (GapVert.direct r : GapVert k k) ≠ v := by
        by_cases h0 : (GapVert.direct ⟨0, by omega⟩ : GapVert k k) = v
        · refine ⟨⟨1, by omega⟩, fun h1 ↦ ?_⟩
          have := h1.trans h0.symm
          cases this
        · exact ⟨⟨0, by omega⟩, h0⟩
      obtain ⟨r, hr⟩ := hex
      exact (SimpleGraph.Adj.reachable (G := H) (u := ⟨.source, hs⟩) (v := ⟨.direct r, hr⟩)
        trivial).trans (SimpleGraph.Adj.reachable (G := H) (u := ⟨.direct r, hr⟩)
          (v := ⟨.sink, ht_mem⟩) trivial)
    have hmid_to_t : ∀ (i : Fin k) (hm : (GapVert.mid i : GapVert k k) ∈ ({v}ᶜ : Set _)),
        H.Reachable ⟨.mid i, hm⟩ ⟨.sink, ht_mem⟩ := by
      intro i hm
      have hex : ∃ r : Fin (k + 3), (GapVert.bot i r : GapVert k k) ≠ v := by
        by_cases h0 : (GapVert.bot i ⟨0, by omega⟩ : GapVert k k) = v
        · refine ⟨⟨1, by omega⟩, fun h1 ↦ ?_⟩
          have := h1.trans h0.symm
          cases this
        · exact ⟨⟨0, by omega⟩, h0⟩
      obtain ⟨r, hr⟩ := hex
      exact (SimpleGraph.Adj.reachable (G := H) (u := ⟨.mid i, hm⟩) (v := ⟨.bot i r, hr⟩)
        rfl).trans (SimpleGraph.Adj.reachable (G := H) (u := ⟨.bot i r, hr⟩)
          (v := ⟨.sink, ht_mem⟩) trivial)
    have hreach : ∀ x : ({v}ᶜ : Set (GapVert k k)), H.Reachable x ⟨.sink, ht_mem⟩ := by
      rintro ⟨x, hx⟩
      cases x with
      | sink => exact SimpleGraph.Reachable.refl _
      | direct r => exact SimpleGraph.Adj.reachable trivial
      | bot i r => exact SimpleGraph.Adj.reachable trivial
      | source => exact hs_to_t hx
      | mid i => exact hmid_to_t i hx
      | top i =>
        by_cases hm : (GapVert.mid i : GapVert k k) = v
        · have hs : (GapVert.source : GapVert k k) ∈ ({v}ᶜ : Set _) := fun h ↦ by
            have := h.trans hm.symm; cases this
          exact (SimpleGraph.Adj.reachable (G := H) (u := ⟨.top i, hx⟩) (v := ⟨.source, hs⟩)
            trivial).trans (hs_to_t hs)
        · exact (SimpleGraph.Adj.reachable (G := H) (u := ⟨.top i, hx⟩) (v := ⟨.mid i, hm⟩)
            rfl).trans (hmid_to_t i hm)
    intro a b
    exact (hreach a).trans (hreach b).symm

end GapGraphStructure

section GapGraphBounds

/-- The canonical minimum vertex cover `U = {source, sink} ∪ {mid i | i : Fin k}` of
`gapGraph k`. -/
def gapMinCover (k : ℕ) : Set (GapVert k k) :=
  { v | match v with
        | .source => True
        | .sink => True
        | .mid _ => True
        | _ => False }

private lemma gapMinCover_isVertexCover (k : ℕ) :
    (gapGraph k).IsVertexCover (gapMinCover k) := by
  intro u v hadj
  cases u <;> cases v <;>
    first | exact Or.inl trivial | exact Or.inr trivial | exact False.elim hadj

private lemma gapMinCover_card (k : ℕ) : (gapMinCover k).ncard = k + 2 := by
  classical
  let e : (Bool ⊕ Fin k) → GapVert k k
    | .inl true => .source
    | .inl false => .sink
    | .inr i => .mid i
  have he_inj : Function.Injective e := by
    intro a b hab
    rcases a with ba | ia <;> rcases b with bb | ib
    · cases ba <;> cases bb <;> first | rfl | cases hab
    · cases ba <;> cases hab
    · cases bb <;> cases hab
    · cases hab; rfl
  have hrange : gapMinCover k = Set.range e := by
    ext v
    simp only [gapMinCover, Set.mem_ofPred_eq, Set.mem_range]
    cases v with
    | source => exact ⟨fun _ ↦ ⟨.inl true, rfl⟩, fun _ ↦ trivial⟩
    | sink => exact ⟨fun _ ↦ ⟨.inl false, rfl⟩, fun _ ↦ trivial⟩
    | mid i => exact ⟨fun _ ↦ ⟨.inr i, rfl⟩, fun _ ↦ trivial⟩
    | direct r =>
      exact ⟨False.elim,
        fun ⟨a, ha⟩ ↦ by rcases a with b | i <;> [cases b <;> cases ha; cases ha]⟩
    | top i =>
      exact ⟨False.elim,
        fun ⟨a, ha⟩ ↦ by rcases a with b | j <;> [cases b <;> cases ha; cases ha]⟩
    | bot i r =>
      exact ⟨False.elim,
        fun ⟨a, ha⟩ ↦ by rcases a with b | j <;> [cases b <;> cases ha; cases ha]⟩
  rw [hrange, Set.ncard_range_of_injective he_inj, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_bool, Fintype.card_fin]
  omega

/-- Every vertex cover of `gapGraph k` that misses some vertex of `gapMinCover k` has cardinality
at least `2 * k + 5` when `k ≥ 1`, and at least `k + 3` for all `k : ℕ`. -/
private lemma gapGraph_cover_ge_of_not_subset (k : ℕ) {U : Set (GapVert k k)}
    (hU : (gapGraph k).IsVertexCover U) (hnot : ¬ gapMinCover k ⊆ U) :
    (k + 3 ≤ U.ncard) ∧ (1 ≤ k → 2 * k + 5 ≤ U.ncard) := by
  classical
  have hcard_eq : U.ncard = U.toFinset.card := Set.ncard_eq_toFinset_card' U
  rw [hcard_eq]
  -- Partition `GapVert k k` into disjoint witness families.
  let S_st : Finset (GapVert k k) := ({.source, .sink} : Finset (GapVert k k)).filter (· ∈ U)
  let S_dir : Finset (GapVert k k) :=
    (Finset.univ.image GapVert.direct).filter (· ∈ U)
  let S_branch (i : Fin k) : Finset (GapVert k k) :=
    (insert (.mid i) (insert (.top i) (Finset.univ.image (GapVert.bot i)))).filter (· ∈ U)
  have hsub_st : S_st ⊆ U.toFinset := fun x hx ↦ by
    simpa using (Finset.mem_filter.mp hx).2
  have hsub_dir : S_dir ⊆ U.toFinset := fun x hx ↦ by
    simpa using (Finset.mem_filter.mp hx).2
  have hsub_br : ∀ i : Fin k, S_branch i ⊆ U.toFinset := fun i x hx ↦ by
    simpa using (Finset.mem_filter.mp hx).2
  have hdisj_st_dir : Disjoint S_st S_dir := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hx1 := (Finset.mem_filter.mp h1).1
    have hx2 := (Finset.mem_filter.mp h2).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx2
    rcases hx1 with h | h <;> cases h
  have hdisj_br : Pairwise (fun i j : Fin k ↦ Disjoint (S_branch i) (S_branch j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hx1 := (Finset.mem_filter.mp h1).1
    have hx2 := (Finset.mem_filter.mp h2).1
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with rfl | rfl | ⟨r, rfl⟩ <;> rcases hx2 with h | h | ⟨r', h⟩
    · exact hij (GapVert.mid.inj h)
    · cases h
    · cases h
    · cases h
    · exact hij (GapVert.top.inj h)
    · cases h
    · cases h
    · cases h
    · exact hij (GapVert.bot.inj h).1.symm
  have hdisj_st_br : ∀ i : Fin k, Disjoint (S_st ∪ S_dir) (S_branch i) := by
    intro i
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hx2 := (Finset.mem_filter.mp h2).1
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx2
    rcases Finset.mem_union.mp h1 with hst | hdir
    · have hx1 := (Finset.mem_filter.mp hst).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h | ⟨r, h⟩ <;> cases h
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hdir).1
      rcases hx2 with h | h | ⟨r', h⟩ <;> cases h
  have htotal : S_st.card + S_dir.card + ∑ i : Fin k, (S_branch i).card ≤ U.toFinset.card := by
    have hdisj_all : Disjoint (S_st ∪ S_dir) (Finset.univ.biUnion S_branch) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx2
      exact Finset.disjoint_left.mp (hdisj_st_br i) hx1 hi
    have hsub_all : (S_st ∪ S_dir) ∪ Finset.univ.biUnion S_branch ⊆ U.toFinset := by
      refine Finset.union_subset (Finset.union_subset hsub_st hsub_dir) ?_
      exact Finset.biUnion_subset.mpr fun i _ ↦ hsub_br i
    have hc1 := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hdisj_all, Finset.card_union_of_disjoint hdisj_st_dir,
      Finset.card_biUnion (fun i _ j _ hij ↦ hdisj_br hij)] at hc1
    exact hc1
  -- Helpers for exact lower bounds on `S_dir` and `S_branch i`.
  have hdir_full : (GapVert.source ∉ U ∨ GapVert.sink ∉ U) → k + 3 ≤ S_dir.card := by
    intro hmiss
    have heq : S_dir = Finset.univ.image GapVert.direct := by
      apply Finset.filter_true_of_mem
      intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      rcases hmiss with hs | ht
      · exact (@hU .source (.direct r) trivial).resolve_left hs
      · exact (@hU .sink (.direct r) trivial).resolve_left ht
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ GapVert.direct.inj h),
      Finset.card_univ, Fintype.card_fin]
  have hbr_ge_one : ∀ i : Fin k, 1 ≤ (S_branch i).card := by
    intro i
    by_cases hmi : GapVert.mid i ∈ U
    · exact Finset.card_pos.mpr ⟨.mid i, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hmi⟩⟩
    · have htop : GapVert.top i ∈ U := (@hU (.mid i) (.top i) rfl).resolve_left hmi
      exact Finset.card_pos.mpr ⟨.top i, Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), htop⟩⟩
  have hbr_miss_mid : ∀ i : Fin k, GapVert.mid i ∉ U → k + 4 ≤ (S_branch i).card := by
    intro i hmi
    have htop : GapVert.top i ∈ U := (@hU (.mid i) (.top i) rfl).resolve_left hmi
    have hbot : ∀ r : Fin (k + 3), GapVert.bot i r ∈ U := fun r ↦
      (@hU (.mid i) (.bot i r) rfl).resolve_left hmi
    have hsub : insert (GapVert.top i) (Finset.univ.image (GapVert.bot i)) ⊆ S_branch i := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_insert_of_mem hx, ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hmem
      · exact htop
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hmem; exact hbot r
    have hnot : (GapVert.top i : GapVert k k) ∉ Finset.univ.image (GapVert.bot i) := by
      simp
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (fun a b h ↦ (GapVert.bot.inj h).2),
      Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hbr_miss_source : ∀ i : Fin k, GapVert.source ∉ U → 2 ≤ (S_branch i).card := by
    intro i hs
    have htop : GapVert.top i ∈ U := (@hU .source (.top i) trivial).resolve_left hs
    by_cases hmi : GapVert.mid i ∈ U
    · have hsub : ({.mid i, .top i} : Finset (GapVert k k)) ⊆ S_branch i := by
        intro x hx
        rw [Finset.mem_filter]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨Finset.mem_insert_self _ _, hmi⟩
        · rw [Finset.mem_singleton.mp hx']
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), htop⟩
      have hne : (GapVert.mid i : GapVert k k) ≠ .top i := by intro h; cases h
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hc
      exact hc
    · have := hbr_miss_mid i hmi; omega
  have hbr_miss_sink : ∀ i : Fin k, GapVert.sink ∉ U → k + 3 ≤ (S_branch i).card := by
    intro i ht
    have hsub : Finset.univ.image (GapVert.bot i) ⊆ S_branch i := by
      intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx),
          (@hU .sink (.bot i r) trivial).resolve_left ht⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (GapVert.bot.inj h).2),
      Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  -- Split on whether `source ∈ U` and `sink ∈ U`.
  by_cases hs : GapVert.source ∈ U
  · by_cases ht : GapVert.sink ∈ U
    · -- Both `source, sink ∈ U`, so some `mid i₀ ∉ U`.
      have hst2 : S_st.card = 2 := by
        have heq : S_st = {.source, .sink} := by
          apply Finset.filter_true_of_mem
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [heq, Finset.card_pair (by intro h; cases h)]
      have hex : ∃ i₀ : Fin k, GapVert.mid i₀ ∉ U := by
        by_contra hall
        push Not at hall
        apply hnot
        intro v hv
        cases v with
        | source => exact hs
        | sink => exact ht
        | mid i => exact hall i
        | _ => exact False.elim hv
      obtain ⟨i₀, hi₀⟩ := hex
      have hsum : k + (k + 3) ≤ ∑ i : Fin k, (S_branch i).card := by
        have h1 : ∑ i : Fin k, (1 + if i = i₀ then k + 3 else 0) ≤
            ∑ i : Fin k, (S_branch i).card := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with hi
          · subst hi; have := hbr_miss_mid i hi₀; omega
          · rw [Nat.add_zero]; exact hbr_ge_one i
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, Finset.sum_ite_eq' Finset.univ i₀ (fun _ ↦ k + 3),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ i₀) h)] at h1
        exact h1
      exact ⟨by omega, fun _ ↦ by omega⟩
    · -- `source ∈ U`, `sink ∉ U`.
      have hst1 : 1 ≤ S_st.card :=
        Finset.card_pos.mpr ⟨.source, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hs⟩⟩
      have hd := hdir_full (Or.inr ht)
      have hsum : k * (k + 3) ≤ ∑ i : Fin k, (S_branch i).card := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hbr_miss_sink i ht
        simpa [Finset.sum_const, smul_eq_mul] using h1
      refine ⟨by omega, fun hk1 ↦ ?_⟩
      have hmul : k + 3 ≤ k * (k + 3) := by nlinarith
      omega
  · by_cases ht : GapVert.sink ∈ U
    · -- `source ∉ U`, `sink ∈ U`.
      have hst1 : 1 ≤ S_st.card :=
        Finset.card_pos.mpr ⟨.sink, Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ht⟩⟩
      have hd := hdir_full (Or.inl hs)
      have hsum : 2 * k ≤ ∑ i : Fin k, (S_branch i).card := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hbr_miss_source i hs
        simpa [Finset.sum_const, smul_eq_mul, Nat.mul_comm] using h1
      exact ⟨by omega, fun hk1 ↦ by omega⟩
    · -- `source ∉ U`, `sink ∉ U`.
      have hd := hdir_full (Or.inl hs)
      have hsum : k * (k + 3) ≤ ∑ i : Fin k, (S_branch i).card := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hbr_miss_sink i ht
        simpa [Finset.sum_const, smul_eq_mul] using h1
      refine ⟨by omega, fun hk1 ↦ ?_⟩
      have hmul : k + 3 ≤ k * (k + 3) := by nlinarith
      omega

/-- Exact vertex cover number of `gapGraph k`: `vc(G_k) = k + 2`. -/
theorem gapGraph_vc_eq (k : ℕ) : (gapGraph k).vertexCoverNum = ((k + 2 : ℕ) : ℕ∞) := by
  classical
  apply le_antisymm
  · rw [SimpleGraph.vertexCoverNum]
    refine (iInf₂_le (gapMinCover k) (gapMinCover_isVertexCover k)).trans ?_
    rw [← (Set.toFinite _).cast_ncard_eq, gapMinCover_card k]
  · rw [SimpleGraph.vertexCoverNum]
    refine le_iInf₂ fun U hU ↦ ?_
    rw [← (Set.toFinite U).cast_ncard_eq]
    norm_cast
    by_cases hsub : gapMinCover k ⊆ U
    · calc k + 2 = (gapMinCover k).ncard := (gapMinCover_card k).symm
        _ ≤ U.ncard := Set.ncard_le_ncard hsub (Set.toFinite U)
    · have := (gapGraph_cover_ge_of_not_subset k hU hsub).1
      omega

/-- Lower bound on the eternal vertex cover number of `gapGraph k`: `2 * k + 2 ≤ evc(G_k)`. -/
theorem gapGraph_evc_ge (k : ℕ) : ((2 * k + 2 : ℕ) : ℕ∞) ≤ eternalVertexCoverNum (gapGraph k) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · -- `k = 0`: `2 ≤ vc(G_0) ≤ evc(G_0)`.
    calc ((2 * 0 + 2 : ℕ) : ℕ∞) = (gapGraph 0).vertexCoverNum := (gapGraph_vc_eq 0).symm
      _ ≤ eternalVertexCoverNum (gapGraph 0) := vertexCoverNum_le_eternalVertexCoverNum _
  · obtain ⟨𝒰, ⟨U₀, hU₀⟩, hcov, hdef⟩ := eternalVertexCoverNum_exists (gapGraph k)
    have hevc_le_two : eternalVertexCoverNum (gapGraph k) ≤ ((2 * (k + 2) : ℕ) : ℕ∞) := by
      have hkm := eternalVertexCoverNum_le_two_mul_vertexCoverNum (gapGraph k)
      rw [gapGraph_vc_eq k] at hkm
      simpa [Nat.cast_mul] using hkm
    -- Every configuration `U ∈ 𝒰` contains `gapMinCover k` (else `|U| ≥ 2k + 5 > 2(k + 2)`).
    have hall_sup : ∀ U ∈ 𝒰, gapMinCover k ⊆ U := by
      intro U hU
      by_contra hnot
      have hge := (gapGraph_cover_ge_of_not_subset k (hcov U hU).1 hnot).2 hkpos
      have hcard : (U.ncard : ℕ∞) = eternalVertexCoverNum (gapGraph k) := by
        rw [(Set.toFinite U).cast_ncard_eq, (hcov U hU).2]
      have hle_nat : U.ncard ≤ 2 * (k + 2) := by
        have : (U.ncard : ℕ∞) ≤ ((2 * (k + 2) : ℕ) : ℕ∞) := hcard ▸ hevc_le_two
        exact_mod_cast this
      omega
    -- For every `i : Fin k`, `U₀` contains at least one neighbor of `.mid i` (either `.top i` or
    -- some `.bot i r`), so it contains at least `2` vertices from `{.mid i, .top i} ∪ {.bot i r}`.
    let N_i (i : Fin k) : Finset (GapVert k k) :=
      insert (.top i) (Finset.univ.image (GapVert.bot i))
    have hU₀_extra : ∀ i : Fin k, ∃ w ∈ N_i i, w ∈ U₀ := by
      intro i
      by_cases htop : GapVert.top i ∈ U₀
      · exact ⟨.top i, Finset.mem_insert_self _ _, htop⟩
      · have hadj : (gapGraph k).Adj (.mid i) (.top i) := rfl
        obtain ⟨U', hU', _, φ, hφ_inj, hφ_range, hmove, hcross⟩ :=
          hdef U₀ hU₀ (.mid i) (.top i) hadj
        have hmid_U₀ : GapVert.mid i ∈ U₀ := hall_sup U₀ hU₀ trivial
        have hmid_U' : GapVert.mid i ∈ U' := hall_sup U' hU' trivial
        have hφ_mid : φ ⟨.mid i, hmid_U₀⟩ = .top i := by
          obtain ⟨x, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩ := hcross
          · have hxeq : x = ⟨.mid i, hmid_U₀⟩ := Subtype.ext hx1
            rw [← hxeq]; exact hx2
          · exact absurd (hx1 ▸ x.2) htop
        rw [← hφ_range] at hmid_U'
        obtain ⟨w, hw_eq⟩ := hmid_U'
        have hw_ne_mid : w.1 ≠ .mid i := by
          intro heq
          have hweq : w = ⟨.mid i, hmid_U₀⟩ := Subtype.ext heq
          rw [hweq, hφ_mid] at hw_eq
          cases hw_eq
        have hw_adj : (gapGraph k).Adj w.1 (.mid i) := by
          rcases hmove w with heq | hstep
          · exact absurd (heq.symm.trans hw_eq) hw_ne_mid
          · exact hw_eq ▸ hstep
        refine ⟨w.1, ?_, w.2⟩
        cases hw1 : w.1 with
        | top j =>
          rw [hw1] at hw_adj
          have hij : j = i := hw_adj
          subst hij; exact Finset.mem_insert_self _ _
        | bot j r =>
          rw [hw1] at hw_adj
          have hij : j = i := hw_adj
          subst hij
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
        | source => rw [hw1] at hw_adj; exact False.elim hw_adj
        | sink => rw [hw1] at hw_adj; exact False.elim hw_adj
        | direct _ => rw [hw1] at hw_adj; exact False.elim hw_adj
        | mid _ => rw [hw1] at hw_adj; exact False.elim hw_adj
    -- Count `gapMinCover k` (`k + 2` vertices) plus one witness `w_i ∈ N_i i ∩ U₀` per `i : Fin k`.
    let wit : Fin k → GapVert k k := fun i ↦ Classical.choose (hU₀_extra i)
    have hwit_mem_N : ∀ i, wit i ∈ N_i i := fun i ↦ (Classical.choose_spec (hU₀_extra i)).1
    have hwit_mem_U₀ : ∀ i, wit i ∈ U₀ := fun i ↦ (Classical.choose_spec (hU₀_extra i)).2
    have hwit_inj : Function.Injective wit := by
      intro i j hij
      have hi := hwit_mem_N i
      have hj := hwit_mem_N j
      rw [hij] at hi
      simp only [N_i, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hi hj
      rcases hi with h1 | ⟨r1, h1⟩ <;> rcases hj with h2 | ⟨r2, h2⟩
      · exact GapVert.top.inj (h1.symm.trans h2)
      · rw [← h2] at h1; cases h1
      · rw [← h1] at h2; cases h2
      · rw [← h1] at h2; exact (GapVert.bot.inj h2).1.symm
    have hdisj : Disjoint (gapMinCover k).toFinset (Finset.univ.image wit) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx2
      have hN := hwit_mem_N i
      simp only [N_i, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hN
      have hx1' : wit i ∈ gapMinCover k := (Set.mem_toFinset).mp hx1
      rcases hN with h | ⟨r, h⟩
      · rw [h] at hx1'; exact hx1'
      · rw [← h] at hx1'; exact hx1'
    have hsub : (gapMinCover k).toFinset ∪ Finset.univ.image wit ⊆ U₀.toFinset := by
      refine Finset.union_subset ?_ ?_
      · intro x hx; rw [Set.mem_toFinset] at hx ⊢; exact hall_sup U₀ hU₀ hx
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [Set.mem_toFinset]; exact hwit_mem_U₀ i
    have hcard_ge : 2 * k + 2 ≤ U₀.ncard := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hwit_inj,
        Finset.card_univ, Fintype.card_fin, ← Set.ncard_eq_toFinset_card',
        ← Set.ncard_eq_toFinset_card', gapMinCover_card k] at hc
      omega
    rw [← (hcov U₀ hU₀).2, ← (Set.toFinite U₀).cast_ncard_eq]
    exact_mod_cast hcard_ge

/-- **Lemma `lem:unbounded`** (repaired ratio denominator `k + 2`, valid for all `k : ℕ`):
for every `k : ℕ`, `gapGraph k` is a biconnected series-parallel graph satisfying
`vc(G_k) + k ≤ evc(G_k)` and `(evc(G_k) : ℝ) ≥ (2 - 2 / (k + 2 : ℝ)) * vc(G_k)`. -/
theorem exists_biconnected_sp_evc_gap (k : ℕ) :
    IsSeriesParallel (gapGraph k) ∧
    (gapGraph k).IsBiconnected ∧
    (gapGraph k).vertexCoverNum + k ≤ eternalVertexCoverNum (gapGraph k) ∧
    (2 - 2 / ((k : ℝ) + 2)) * ((gapGraph k).vertexCoverNum.toNat : ℝ) ≤
      ((eternalVertexCoverNum (gapGraph k)).toNat : ℝ) := by
  have hvc := gapGraph_vc_eq k
  have hevc := gapGraph_evc_ge k
  have hne : eternalVertexCoverNum (gapGraph k) ≠ ⊤ :=
    eternalVertexCoverNum_ne_top_of_finite (gapGraph k)
  have hvc_nat : (gapGraph k).vertexCoverNum.toNat = k + 2 := by rw [hvc]; rfl
  have hevc_nat : 2 * k + 2 ≤ (eternalVertexCoverNum (gapGraph k)).toNat := by
    rw [← ENat.natCast_toNat hne] at hevc
    exact_mod_cast hevc
  refine ⟨gapGraph_isSeriesParallel k, gapGraph_isBiconnected k, ?_, ?_⟩
  · rw [hvc]
    calc ((k + 2 : ℕ) : ℕ∞) + (k : ℕ∞) = ((2 * k + 2 : ℕ) : ℕ∞) := by norm_cast; omega
      _ ≤ eternalVertexCoverNum (gapGraph k) := hevc
  · rw [hvc_nat]
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hne0 : ((k : ℝ) + 2) ≠ 0 := ne_of_gt hpos
    have hlhs : (2 - 2 / ((k : ℝ) + 2)) * ((k + 2 : ℕ) : ℝ) = ((2 * k + 2 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [hlhs]
    exact_mod_cast hevc_nat

/-- **Lemma `lem:unbounded` (`k ≥ 3` corollary with the paper's literal `k - 2` denominator)**:
for every `k ≥ 3`, `2 - 2 / (k - 2) ≤ 2 - 2 / (k + 2)`, so the literal ratio bound also holds. -/
theorem exists_biconnected_sp_evc_gap_ge_three (k : ℕ) (hk : 3 ≤ k) :
    IsSeriesParallel (gapGraph k) ∧
    (gapGraph k).IsBiconnected ∧
    (gapGraph k).vertexCoverNum + k ≤ eternalVertexCoverNum (gapGraph k) ∧
    (2 - 2 / ((k : ℝ) - 2)) * ((gapGraph k).vertexCoverNum.toNat : ℝ) ≤
      ((eternalVertexCoverNum (gapGraph k)).toNat : ℝ) := by
  obtain ⟨hsp, hbi, hdiff, hrat⟩ := exists_biconnected_sp_evc_gap k
  refine ⟨hsp, hbi, hdiff, ?_⟩
  have h1 : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h2 : (k : ℝ) - 2 ≤ (k : ℝ) + 2 := by linarith
  have hdiv : 2 / ((k : ℝ) + 2) ≤ 2 / ((k : ℝ) - 2) :=
    div_le_div_of_nonneg_left (by norm_num) h1 h2
  have hcoeff : 2 - 2 / ((k : ℝ) - 2) ≤ 2 - 2 / ((k : ℝ) + 2) := by linarith
  have hvc_nn : (0 : ℝ) ≤ ((gapGraph k).vertexCoverNum.toNat : ℝ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right hcoeff hvc_nn).trans hrat

/-- **Counterexample to the literal `k - 2` typo at `k ∈ {0, 1}`**:
for `k = 0` or `k = 1`, `2 - 2 / (k - 2) ∈ {3, 4} > 2`, so by Klostermeyer–Mynhardt's upper bound
`evc(G) ≤ 2 * vc(G)`, NO finite graph with at least one edge satisfies the literal inequality
`(2 - 2 / (k - 2)) * vc(G) ≤ evc(G)`. -/
theorem not_exists_graph_literal_unbounded_ratio_zero_or_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (hedge : ∃ u v : V, G.Adj u v) {k : ℕ} (hk : k = 0 ∨ k = 1) :
    ¬ ((2 - 2 / ((k : ℝ) - 2)) * (G.vertexCoverNum.toNat : ℝ) ≤
        ((eternalVertexCoverNum G).toNat : ℝ)) := by
  have hvc_pos : 1 ≤ G.vertexCoverNum.toNat := by
    have hvc_ne : G.vertexCoverNum ≠ ⊤ :=
      ne_top_of_le_ne_top (eternalVertexCoverNum_ne_top_of_finite G)
        (vertexCoverNum_le_eternalVertexCoverNum G)
    have h1 : (1 : ℕ∞) ≤ G.vertexCoverNum := by
      rw [SimpleGraph.vertexCoverNum]
      refine le_iInf₂ fun U hU ↦ ?_
      obtain ⟨u, v, huv⟩ := hedge
      have hne : U.Nonempty := by
        rcases hU huv with hu | hv
        · exact ⟨u, hu⟩
        · exact ⟨v, hv⟩
      exact Set.one_le_encard_iff_nonempty.mpr hne
    rw [← ENat.natCast_toNat hvc_ne] at h1
    exact_mod_cast h1
  have hkm : (eternalVertexCoverNum G).toNat ≤ 2 * G.vertexCoverNum.toNat := by
    have h := eternalVertexCoverNum_le_two_mul_vertexCoverNum G
    have hvc_ne : G.vertexCoverNum ≠ ⊤ :=
      ne_top_of_le_ne_top (eternalVertexCoverNum_ne_top_of_finite G)
        (vertexCoverNum_le_eternalVertexCoverNum G)
    have hevc_ne : eternalVertexCoverNum G ≠ ⊤ := eternalVertexCoverNum_ne_top_of_finite G
    rw [← ENat.natCast_toNat hevc_ne, ← ENat.natCast_toNat hvc_ne] at h
    have h' : ((eternalVertexCoverNum G).toNat : ℕ∞) ≤ ((2 * G.vertexCoverNum.toNat : ℕ) : ℕ∞) := by
      simpa [Nat.cast_mul] using h
    exact_mod_cast h'
  have hkm_real : ((eternalVertexCoverNum G).toNat : ℝ) ≤ 2 * (G.vertexCoverNum.toNat : ℝ) := by
    exact_mod_cast hkm
  have hvc_real_pos : (0 : ℝ) < (G.vertexCoverNum.toNat : ℝ) := by exact_mod_cast hvc_pos
  intro hle
  rcases hk with rfl | rfl
  · norm_num at hle; linarith
  · norm_num at hle; linarith

end GapGraphBounds

end

end Papers.arxiv_2504_04897
