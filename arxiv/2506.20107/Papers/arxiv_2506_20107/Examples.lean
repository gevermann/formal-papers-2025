module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20107.LinearGreedy
public import Papers.arxiv_2506_20107.GrammarORSP
public import Papers.arxiv_2506_20107.RandomAccess
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Concrete Non-Degenerate Witnesses

Unconditional ground witnesses on intended-domain objects exercising all main structures and
theorems of the `arxiv-2506.20107` formalization:

- `paperExampleStr`: the running example `ababbababab` (`main.tex:222-233`, Figure 1) encoded over
  `Bool`, exercising `greedyLZSE`, `markedGreedyLZSE`, and `LZSERandomAccess.lzse_random_access`.
- `exampleCFG`: a non-trivial 3-nonterminal acyclic `SingleStringCFG Bool` expanding to `ababab`,
  exercising `SingleStringCFG.toContextFreeGrammar_language` and `minLZSESize_le_minCFGSize`.
- `exampleORSP` & `exampleORSPCircuit`: a non-trivial 3-element, 3-query `ORSPInstance 3` and a
  universal 3-gate `SemigroupCircuit 3 3`, exercising `SemigroupCircuit.SolvesUniv`,
  `greedyLZSESize_orspString`, and `minSemigroupOps_le_five_mul_minCFGSize`.
- `exampleIBST_and_rmq_witness`: non-uniform interval boundaries `[0, 2), [2, 6), [6, 12), [12, 20)`
  and a 5-element array exercising `IBSTIndex.searchWithHint_spec` and `RMQIndex.query_spec`.

(Complementing `algo1_char_exit_witness` in `RandomAccess.lean` and
`approxString_three_witness` in `GreedyApprox.lean`.)
-/

namespace Papers.arxiv_2506_20107

public section

/-- The paper's running example `ababbababab` (`main.tex:222-233`, Figure 1), with `false = a` and
`true = b`. -/
def paperExampleStr : List Bool :=
  [false, true, false, true, true, false, true, false, true, false, true]

/-- Unconditional witness on `ababbababab`: `markedGreedyLZSE` agrees with `greedyLZSE`, expands to
`paperExampleStr`, runs within `3 * 11 = 33` operations, and `LZSERandomAccess.build` recovers
every character in logarithmic time with linear-size IBST storage. -/
theorem paperExample_greedy_and_random_access_witness :
    let F := greedyLZSE paperExampleStr
    (markedGreedyLZSE paperExampleStr).factors = F.factors ∧
    F.expand = paperExampleStr ∧
    markedGreedyOps paperExampleStr ≤ 3 * paperExampleStr.length ∧
    let ra := LZSERandomAccess.build F
    ra.totalIBSTNodes ≤ 3 * F.size ∧
    ra.buildOps ≤ 84 * F.size + 6 ∧
    (∀ (p : ℕ) (hp : p < F.expand.length),
      (ra.access p).1 = some F.expand[p] ∧
      (ra.access p).2 ≤ 21 * Nat.log 2 F.expand.length + 6) := by
  dsimp only
  have hra := LZSERandomAccess.lzse_random_access (greedyLZSE paperExampleStr)
  exact ⟨markedGreedyLZSE_eq_greedyLZSE paperExampleStr,
    greedyLZSE_expand paperExampleStr,
    markedGreedyOps_le paperExampleStr,
    hra.1, hra.2.1, hra.2.2⟩

/-- A non-trivial 3-nonterminal acyclic single-string CFG expanding to `ababab`:
`X_0 → ab`, `X_1 → X_0 X_0`, `X_2 → X_1 X_0` (`size = 6`). -/
abbrev exampleCFG : SingleStringCFG Bool where
  NT := Fin 3
  start := ⟨2, by decide⟩
  rule
    | ⟨0, _⟩ => [.terminal false, .terminal true]
    | ⟨1, _⟩ => [.nonterminal ⟨0, by decide⟩, .nonterminal ⟨0, by decide⟩]
    | ⟨2, _⟩ => [.nonterminal ⟨1, by decide⟩, .nonterminal ⟨0, by decide⟩]
  acyclic := Subrelation.wf (r := InvImage (· < ·) Fin.val) (by
    intro Y X h
    fin_cases X <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    · rcases h with h | h <;> cases h
    · rcases h with h | h <;> cases h <;> exact Nat.zero_lt_one
    · rcases h with h | h <;> cases h
      · exact Nat.one_lt_two
      · exact Nat.zero_lt_two)
    (InvImage.wf Fin.val wellFounded_lt)

/-- Unconditional witness on `exampleCFG`: exact expansion to `ababab`, Mathlib `ContextFreeGrammar`
singleton language, size `6`, and Theorem 1 (`minLZSESize ≤ minCFGSize ≤ 6`). -/
theorem exampleCFG_witness :
    exampleCFG.expand exampleCFG.start = [false, true, false, true, false, true] ∧
    exampleCFG.toContextFreeGrammar.language = {[false, true, false, true, false, true]} ∧
    exampleCFG.size = 6 ∧
    minLZSESize [false, true, false, true, false, true] ≤ 6 := by
  have h0 : exampleCFG.expand ⟨0, by decide⟩ = [false, true] := by
    rw [SingleStringCFG.expand_eq]
    change exampleCFG.expandSymbols [.terminal false, .terminal true] = [false, true]
    rw [SingleStringCFG.expandSymbols_cons_terminal,
      SingleStringCFG.expandSymbols_cons_terminal, SingleStringCFG.expandSymbols_nil]
  have h1 : exampleCFG.expand ⟨1, by decide⟩ = [false, true, false, true] := by
    rw [SingleStringCFG.expand_eq]
    change exampleCFG.expandSymbols
      [.nonterminal ⟨0, by decide⟩, .nonterminal ⟨0, by decide⟩] = _
    rw [SingleStringCFG.expandSymbols_cons_nonterminal,
      SingleStringCFG.expandSymbols_cons_nonterminal, SingleStringCFG.expandSymbols_nil, h0]
    rfl
  have h2 : exampleCFG.expand exampleCFG.start = [false, true, false, true, false, true] := by
    rw [SingleStringCFG.expand_eq]
    change exampleCFG.expandSymbols
      [.nonterminal ⟨1, by decide⟩, .nonterminal ⟨0, by decide⟩] = _
    rw [SingleStringCFG.expandSymbols_cons_nonterminal,
      SingleStringCFG.expandSymbols_cons_nonterminal, SingleStringCFG.expandSymbols_nil, h1, h0]
    rfl
  have hsz : exampleCFG.size = 6 := by
    rw [SingleStringCFG.size_eq_sum, Fin.sum_univ_three]; rfl
  refine ⟨h2, ?_, hsz, ?_⟩
  · rw [exampleCFG.toContextFreeGrammar_language, h2]
  · calc minLZSESize [false, true, false, true, false, true]
        ≤ minCFGSize [false, true, false, true, false, true] :=
          minLZSESize_le_minCFGSize _
      _ ≤ exampleCFG.size := minCFGSize_le exampleCFG h2
      _ = 6 := hsz

/-- Non-trivial 3-element, 3-query ORSP instance with overlapping multi-element ranges
`[0, 1]`, `[1, 2]`, and `[0, 2]`. -/
abbrev exampleORSP : ORSPInstance 3 where
  queries
    | ⟨0, _⟩ => (0, 1)
    | ⟨1, _⟩ => (1, 2)
    | ⟨2, _⟩ => (0, 2)
  valid i := by fin_cases i <;> decide

/-- A 3-gate universal semigroup circuit solving `exampleORSP` over every semigroup `(X, *)`. -/
abbrev exampleORSPCircuit : SemigroupCircuit 3 3 where
  numGates := 3
  gates
    | ⟨0, _⟩ => (⟨0, by simp⟩, ⟨1, by simp⟩)
    | ⟨1, _⟩ => (⟨1, by simp⟩, ⟨2, by simp⟩)
    | ⟨2, _⟩ => (⟨3, by simp⟩, ⟨2, by simp⟩)
  outputs
    | ⟨0, _⟩ => ⟨3, by decide⟩
    | ⟨1, _⟩ => ⟨4, by decide⟩
    | ⟨2, _⟩ => ⟨5, by decide⟩

/-- `exampleORSPCircuit` solves `exampleORSP` over every semigroup `(X, *)` in every universe. -/
theorem exampleORSPCircuit_solvesUniv.{u} :
    SemigroupCircuit.SolvesUniv.{u} exampleORSPCircuit exampleORSP := by
  intro X _ a i
  have h01 : rangeProd a 0 1 (by decide) (by decide) = a ⟨0, by decide⟩ * a ⟨1, by decide⟩ := by
    rw [rangeProd_eq_listProd]
    change listProd a ([0] ++ [1]) _ _ = _
    rw [listProd_append, listProd_singleton, listProd_singleton] <;> decide
  have h12 : rangeProd a 1 2 (by decide) (by decide) = a ⟨1, by decide⟩ * a ⟨2, by decide⟩ := by
    rw [rangeProd_eq_listProd]
    change listProd a ([1] ++ [2]) _ _ = _
    rw [listProd_append, listProd_singleton, listProd_singleton] <;> decide
  have h02 : rangeProd a 0 2 (by decide) (by decide) =
      a ⟨0, by decide⟩ * a ⟨1, by decide⟩ * a ⟨2, by decide⟩ := by
    rw [rangeProd_eq_listProd]
    change listProd a (([0] ++ [1]) ++ [2]) _ _ = _
    rw [listProd_append, listProd_append, listProd_singleton, listProd_singleton,
      listProd_singleton] <;> decide
  have he0 := SemigroupCircuit.eval_input exampleORSPCircuit a ⟨0, by decide⟩
  have he1 := SemigroupCircuit.eval_input exampleORSPCircuit a ⟨1, by decide⟩
  have he2 := SemigroupCircuit.eval_input exampleORSPCircuit a ⟨2, by decide⟩
  fin_cases i
  · have h := SemigroupCircuit.eval_gate exampleORSPCircuit a ⟨0, by decide⟩
    exact h.trans (by rw [h01]; exact congrArg₂ (· * ·) he0 he1)
  · have h := SemigroupCircuit.eval_gate exampleORSPCircuit a ⟨1, by decide⟩
    exact h.trans (by rw [h12]; exact congrArg₂ (· * ·) he1 he2)
  · have h2 := SemigroupCircuit.eval_gate exampleORSPCircuit a ⟨2, by decide⟩
    have h0 := SemigroupCircuit.eval_gate exampleORSPCircuit a ⟨0, by decide⟩
    exact h2.trans (by
      rw [h02]
      exact congrArg₂ (· * ·) (h0.trans (congrArg₂ (· * ·) he0 he1)) he2)

/-- Unconditional witness on `exampleORSP`: universal semigroup circuit correctness, exact greedy
LZSE size `3 * 3 + 1 = 10` on `orspString exampleORSP`, and `lem:grammar_ORSP`. -/
theorem exampleORSP_witness :
    SemigroupCircuit.SolvesUniv.{0} exampleORSPCircuit exampleORSP ∧
    greedyLZSESize (orspString exampleORSP) = 10 ∧
    minSemigroupOps exampleORSP ≤ 3 ∧
    minSemigroupOps exampleORSP ≤ 5 * minCFGSize (orspString exampleORSP) :=
  ⟨exampleORSPCircuit_solvesUniv.{0}, greedyLZSESize_orspString exampleORSP,
    by simpa using minSemigroupOps_le exampleORSPCircuit exampleORSPCircuit_solvesUniv.{0}.solves,
    minSemigroupOps_le_five_mul_minCFGSize exampleORSP⟩

/-- Unconditional witness exercising `IBSTIndex` on non-uniform intervals
`[0, 2), [2, 6), [6, 12), [12, 20)` and `RMQIndex` on `[3, 7, 2, 9, 5]`. -/
theorem exampleIBST_and_rmq_witness :
    let a : ℕ → ℕ := fun i ↦ i * (i + 1)
    let idx := IBSTIndex.build 4 a
    let hint := idx.computeHint (i := 1) (j := 4) (by omega) (by omega)
    IsIBST a 0 4 idx.tree ∧
    (idx.searchWithHint hint 10).1 = some ⟨2, by omega⟩ ∧
    let vals : Fin 5 → ℕ := fun i ↦ [3, 7, 2, 9, 5][i.1]'i.2
    let rmq := RMQIndex.build vals
    vals (rmq.query ⟨1, by omega⟩ ⟨4, by omega⟩) = 9 := by
  dsimp only
  set a : ℕ → ℕ := fun i ↦ i * (i + 1)
  have hmono : ∀ i < 4, a i < a (i + 1) := by intro i hi; dsimp only [a]; nlinarith
  have hibst := IBSTIndex.build_isIBST (m := 4) (a := a) hmono
  have hsearch := IBSTIndex.searchWithHint_spec (m := 4) (a := a) hmono
    (i := 1) (j := 4) (q := 10) (by omega) (by omega) (by dsimp only [a]; omega)
    (by dsimp only [a]; omega)
  rcases hsearch with ⟨x, hx_eq, hax1, hax2, _⟩
  have ha01 : a (0 + 1) = 2 := rfl
  have ha11 : a (1 + 1) = 6 := rfl
  have ha3 : a 3 = 12 := rfl
  have hx2 : x = ⟨2, by omega⟩ := by
    have : x.1 = 2 := by
      have hlt := x.2
      interval_cases x.1 <;> omega
    exact Fin.ext this
  set vals : Fin 5 → ℕ := fun i ↦ [3, 7, 2, 9, 5][i.1]'i.2
  have hrmq :=
    RMQIndex.query_spec vals (l := ⟨1, by decide⟩) (r := ⟨4, by decide⟩) (by decide)
  have hge9 : 9 ≤ vals ((RMQIndex.build vals).query ⟨1, by decide⟩ ⟨4, by decide⟩) :=
    hrmq.2.2 ⟨3, by decide⟩ (by decide) (by decide)
  have hle9 : vals ((RMQIndex.build vals).query ⟨1, by decide⟩ ⟨4, by decide⟩) ≤ 9 := by
    generalize ((RMQIndex.build vals).query ⟨1, by decide⟩ ⟨4, by decide⟩) = q
    fin_cases q <;> decide
  exact ⟨hibst, by rw [hx_eq, hx2], le_antisymm hle9 hge9⟩

end

end Papers.arxiv_2506_20107
