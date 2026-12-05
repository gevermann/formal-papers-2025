module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New
   orientable sequences", arXiv:2507.02526, https://arxiv.org/abs/2507.02526, DOI:
   https://doi.org/10.1007/s00236-026-00528-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02526.LempelPullbackAndExample
public import Papers.arxiv_2507_02526.PseudoweightConstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Active-Vertex Connectivity of Lempel Pullbacks and Example 5.14

Active-vertex connectivity and Eulerianity of `lempelPullback k n (pseudoweightSubgraph k n)`,
the resulting infinite family of $k$-ary orientable sequences of order $n + 1$, and the ternary
order-$4$ period-$30$ witness from Example 5.14 (`arXiv:2507.02526v1`, Chris J. Mitchell and Peter
R. Wild, *New orientable sequences*, Lean with standard axioms):

1. **Isolated vs active vertices (`inDegree_and_outDegree_lempelPullback_pseudoweight_eq_zero_iff`,
   `isActive_lempelPullback_pseudoweight_iff`)**:
   a vertex $\mathbf{a} \in \mathbb{Z}_k^n$ has zero degree in $D^{-1}(E)$ if and only if
   $w^*(D(\mathbf{a})) \ge nk / 2 - 1$.
2. **Three-stage directed connectivity (`isActiveConnected_lempelPullback_pseudoweightSubgraph`,
   `isEulerianDigraph_lempelPullback_pseudoweightSubgraph`)**:
   every pair of active vertices is connected via `arithProgVertex`, yielding an antisymmetric
   Eulerian subdigraph of $B_k(n)$ and an $\mathcal{OS}_k(n + 1)$ of period
   $k \cdot (k^n - r_{k, n, nk / 2}) / 2$ for all $k \ge 3$ and $n \ge 2$
   (`exists_isOrientableSequence_from_pseudoweight`).
3. **Explicit ternary period-$30$ witness (`example514Seq`) and Tables 4–5**:
   `pseudoweightCount_three_three`, `arcCount_pseudoweightSubgraph_three_three`,
   `isOrientableSequence_and_edgeSubgraph_example514Seq`, and explicit verification of the
   $10$ triples in Table 4 (`table4Tuples`, `table4_verified`, `mem_table4Tuples_iff_adj`) and
   $30$ preimage $4$-tuples in Table 5 (`table5Groups`, `table5Tuples`, `table5_verified`,
   `mem_table5Tuples_iff_adj`).

## Main declarations

- `inDegree_and_outDegree_lempelPullback_pseudoweight_eq_zero_iff`,
  `isActive_lempelPullback_pseudoweight_iff`, `arithProgVertex`, `lempelDiff_arithProgVertex`,
  `reflTransGen_lempelPullback_pseudoweight_of_isActive`,
  `isActiveConnected_lempelPullback_pseudoweightSubgraph`,
  `isEulerianDigraph_lempelPullback_pseudoweightSubgraph`
- `exists_isOrientableSequence_with_edgeSubgraph_from_pseudoweight`,
  `exists_isOrientableSequence_from_pseudoweight`
- `pseudoweightCount_three_three`, `arcCount_pseudoweightSubgraph_three_three`,
  `example514Period`, `example514Seq`, `isOrientableSequence_and_edgeSubgraph_example514Seq`,
  `isOrientableSequence_example514Seq`, `edgeSubgraph_example514Seq`
- `table4Tuples`, `table4_verified`, `mem_table4Tuples_iff_adj`, `table5Groups`, `table5Tuples`,
  `table5_verified`, `mem_table5Tuples_iff_adj`

## Source correspondence

Formalizes Section 5.4 (`\label{lemma:degree-zero}`, Example 5.14, Table 4
`\label{table:3-ary_3_tuples}`, and
Table 5 `\label{table:3-ary_4_tuples}`, lines 1296–1453) of `arXiv:2507.02526`
(`Orientable_tuple_construction_250703_w_bbl.tex`, `arXiv:2507.02526v1`).

## Formalization notes

See `Papers/arxiv_2507_02526/README.md` (`## Formalization Notes`) for Example 5.14 (line 1414),
where $\mathcal{OS}_5(3)$ is printed for $\mathcal{OS}_3(4)$ in the specialization $k = 3$,
$n = 3$ of Corollary 5.12.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2507_02526

/-! ### 1. Establishing Connectivity and Orientable Sequence Construction (`Section 5.4`) -/

section ConnectivityAndMainConstruction

/-- For `[NeZero k]`, `3 ≤ k`, and `2 ≤ n`, a vertex `a : Fin n → ZMod k` has both in-degree zero
and out-degree zero in `lempelPullback k n (pseudoweightSubgraph k n)` if and only if
`n * k / 2 - 1 ≤ pseudoweight k (lempelDiff a)`. -/
theorem inDegree_and_outDegree_lempelPullback_pseudoweight_eq_zero_iff
    {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 2 ≤ n) (a : Fin n → ZMod k) :
    ((lempelPullback k n (pseudoweightSubgraph k n)).inDegree a = 0 ∧
        (lempelPullback k n (pseudoweightSubgraph k n)).outDegree a = 0) ↔
      (n : ℚ) * k / 2 - 1 ≤ pseudoweight k (lempelDiff a) := by
  have hle := pseudoweightSubgraph_le_zmodDeBruijnDigraph k n
  have hbal := isBalanced_lempelPullback hn hle (isBalanced_pseudoweightSubgraph hn)
  rw [hbal.outDegree_eq_inDegree a, and_self, inDegree_lempelPullback hn hle a,
    pseudoweightSubgraph_def, inDegree_wordSubdigraph hn, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  constructor
  · intro hemp
    have h1 := hemp (mem_univ (1 : ZMod k))
    rw [pseudoweight_consWord (by omega), symbolPseudoweight_one (by omega)] at h1
    linarith
  · intro hge d _
    rw [pseudoweight_consWord (by omega)]
    have hd := one_le_symbolPseudoweight (by omega) d
    linarith

/-- Active-vertex characterization in `lempelPullback k n (pseudoweightSubgraph k n)` (`3 ≤ k`,
`2 ≤ n`): a vertex `a : Fin n → ZMod k` is active if and only if
`pseudoweight k (lempelDiff a) < n * k / 2 - 1`. -/
theorem isActive_lempelPullback_pseudoweight_iff {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    (a : Fin n → ZMod k) :
    (lempelPullback k n (pseudoweightSubgraph k n)).IsActive a ↔
      pseudoweight k (lempelDiff a) < (n : ℚ) * k / 2 - 1 := by
  have : NeZero k := ⟨by omega⟩
  have hle := pseudoweightSubgraph_le_zmodDeBruijnDigraph k n
  have hbal := isBalanced_lempelPullback hn hle (isBalanced_pseudoweightSubgraph hn)
  rw [isActive_iff_inDegree_pos_of_isBalanced hbal]
  have hzero := inDegree_and_outDegree_lempelPullback_pseudoweight_eq_zero_iff hk hn a
  rw [hbal.outDegree_eq_inDegree a, and_self] at hzero
  rw [Nat.pos_iff_ne_zero, ne_eq, hzero, not_le]

/-- Arithmetic-progression vertex `(d, d + 1, ..., d + n - 1)` in `Fin n → ZMod k`. -/
def arithProgVertex {k n : ℕ} (d : ZMod k) : Fin n → ZMod k :=
  fun i ↦ d + (i.1 : ZMod k)

lemma arithProgVertex_def {k n : ℕ} (d : ZMod k) :
    arithProgVertex (n := n) d = fun i ↦ d + (i.1 : ZMod k) := rfl

@[simp, grind =] theorem arithProgVertex_apply {k n : ℕ} (d : ZMod k) (i : Fin n) :
    arithProgVertex d i = d + (i.1 : ZMod k) := rfl

/-- The Lempel difference of `arithProgVertex d` is the constant all-ones word. -/
theorem lempelDiff_arithProgVertex {k n : ℕ} (d : ZMod k) :
    lempelDiff (arithProgVertex (n := n) d) = fun _ ↦ 1 := by
  ext i
  simp only [lempelDiff_apply, arithProgVertex_apply, Nat.cast_add, Nat.cast_one]
  ring

private def forwardStep {k n : ℕ} (hn : 1 ≤ n) (c : Fin n → ZMod k) : Fin n → ZMod k :=
  wordSuffix (snocWord (n := n + 1) c (c ⟨n - 1, by omega⟩ + 1))

private lemma adj_and_pseudoweight_forwardStep {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    {c : Fin n → ZMod k} (hc : pseudoweight k (lempelDiff c) < (n : ℚ) * k / 2 - 1) :
    (lempelPullback k n (pseudoweightSubgraph k n)).Adj c (forwardStep (by omega) c) ∧
      pseudoweight k (lempelDiff (forwardStep (by omega) c)) ≤ pseudoweight k (lempelDiff c) := by
  let cPlus : Fin (n + 1) → ZMod k := snocWord (n := n + 1) c (c ⟨n - 1, by omega⟩ + 1)
  have hdiff : lempelDiff cPlus = snocWord (lempelDiff c) 1 := by
    have h := lempelDiff_snocWord (n := n + 1) (by omega) c (c ⟨n - 1, by omega⟩ + 1)
    simpa [cPlus, show n + 1 - 2 = n - 1 by omega, add_sub_cancel_left] using h
  have hpw_plus : pseudoweight k (lempelDiff cPlus) = pseudoweight k (lempelDiff c) + 1 := by
    rw [hdiff, pseudoweight_snocWord (by omega), symbolPseudoweight_one (by omega)]
  have hpre_cPlus : wordPrefix cPlus = c :=
    wordPrefix_snocWord (n := n + 1) c (c ⟨n - 1, by omega⟩ + 1)
  have hadj : (lempelPullback k n (pseudoweightSubgraph k n)).Adj c (forwardStep (by omega) c) := by
    rw [pseudoweightSubgraph_def, lempelPullback_wordSubdigraph hn, wordSubdigraph_adj]
    exact ⟨cPlus, by linarith, hpre_cPlus, rfl⟩
  refine ⟨hadj, ?_⟩
  have hsuf : lempelDiff (forwardStep (by omega) c) = wordSuffix (lempelDiff cPlus) :=
    (wordSuffix_lempelMap 1 cPlus).symm
  have hcons := consWord_mk_zero_wordSuffix (by omega : 1 ≤ n) (lempelDiff cPlus)
  have hpw_split : symbolPseudoweight k (lempelDiff cPlus ⟨0, by omega⟩) +
      pseudoweight k (lempelDiff (forwardStep (by omega) c)) =
      pseudoweight k (lempelDiff cPlus) := by
    rw [hsuf, ← pseudoweight_consWord (by omega), hcons]
  have hge1 := one_le_symbolPseudoweight (by omega) (lempelDiff cPlus ⟨0, by omega⟩)
  linarith

private lemma iterate_forwardStep_apply {k n : ℕ} (hn : 2 ≤ n) (a : Fin n → ZMod k) :
    ∀ (t : ℕ), t ≤ n - 1 → ∀ (i : ℕ) (hi : i < n),
      (forwardStep (by omega))^[t] a ⟨i, hi⟩ =
        if hit : i + t < n then a ⟨i + t, hit⟩
        else a ⟨n - 1, by omega⟩ + ((i + t - (n - 1) : ℕ) : ZMod k)
  | 0, _, i, hi => by simp [hi]
  | t + 1, ht, i, hi => by
    rw [Function.iterate_succ_apply']
    simp only [forwardStep, wordSuffix_apply, snocWord_apply]
    by_cases hi1 : i + 1 < n
    · simp only [show i + 1 < n + 1 - 1 by omega, ↓reduceDIte]
      have ih := iterate_forwardStep_apply hn a t (by omega) (i + 1) hi1
      rw [ih]
      have hiff : i + 1 + t < n ↔ i + (t + 1) < n := by omega
      by_cases hlt : i + (t + 1) < n
      · have hlt' : i + 1 + t < n := hiff.mpr hlt
        simp only [hlt, hlt', ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · have hlt' : ¬ i + 1 + t < n := mt hiff.mp hlt
        simp only [hlt, hlt', ↓reduceDIte]
        congr 2; omega
    · obtain rfl : i = n - 1 := by omega
      simp only [show ¬ (n - 1 + 1 < n + 1 - 1) by omega, ↓reduceDIte]
      have ih := iterate_forwardStep_apply hn a t (by omega) (n - 1) (by omega)
      rw [ih]
      have hnot : ¬ (n - 1 + (t + 1) < n) := by omega
      simp only [hnot, ↓reduceDIte]
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have hnot' : ¬ (n - 1 + t < n) := by omega
        simp only [hnot', ↓reduceDIte, show n - 1 + t - (n - 1) = t by omega,
          show n - 1 + (t + 1) - (n - 1) = t + 1 by omega, Nat.cast_add, Nat.cast_one, add_assoc]

private lemma reflTransGen_to_arithProgVertex {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    {a : Fin n → ZMod k} (ha : pseudoweight k (lempelDiff a) < (n : ℚ) * k / 2 - 1) :
    ReflTransGen (lempelPullback k n (pseudoweightSubgraph k n)).Adj
      a (arithProgVertex (a ⟨n - 1, by omega⟩)) := by
  have hchain : ∀ t : ℕ,
      ReflTransGen (lempelPullback k n (pseudoweightSubgraph k n)).Adj
        a ((forwardStep (by omega))^[t] a) ∧
        pseudoweight k (lempelDiff ((forwardStep (by omega))^[t] a)) ≤
          pseudoweight k (lempelDiff a) := by
    intro t; induction t with
    | zero => exact ⟨.refl, le_rfl⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have hlt : pseudoweight k (lempelDiff ((forwardStep (by omega))^[t] a)) <
          (n : ℚ) * k / 2 - 1 := lt_of_le_of_lt ih.2 ha
      obtain ⟨hadj, hle⟩ := adj_and_pseudoweight_forwardStep hk hn hlt
      exact ⟨ih.1.tail hadj, hle.trans ih.2⟩
  have hend : (forwardStep (by omega))^[n - 1] a = arithProgVertex (a ⟨n - 1, by omega⟩) := by
    ext ⟨i, hi⟩
    rw [iterate_forwardStep_apply hn a (n - 1) le_rfl i hi, arithProgVertex_apply]
    by_cases hit : i + (n - 1) < n
    · obtain rfl : i = 0 := by omega
      simp
    · simp only [hit, ↓reduceDIte, show i + (n - 1) - (n - 1) = i by omega]
  simpa only [hend] using (hchain (n - 1)).1

private lemma lempelPullback_pseudoweight_adj_arithProgVertex {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    (d : ZMod k) :
    (lempelPullback k n (pseudoweightSubgraph k n)).Adj
      (arithProgVertex d) (arithProgVertex (d + 1)) := by
  rw [pseudoweightSubgraph_def, lempelPullback_wordSubdigraph hn, wordSubdigraph_adj]
  refine ⟨arithProgVertex (n := n + 1) d, ?_, ?_, ?_⟩
  · rw [lempelDiff_arithProgVertex]
    have h1 : pseudoweight k (fun _ : Fin n ↦ (1 : ZMod k)) = (n : ℚ) :=
      pseudoweight_const_one (by omega)
    change pseudoweight k (fun _ : Fin n ↦ (1 : ZMod k)) < (n : ℚ) * k / 2
    rw [h1]
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    have hk_ge : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    nlinarith
  · ext i; rfl
  · ext i; simp only [wordSuffix_apply, arithProgVertex_apply, Nat.cast_add, Nat.cast_one]; ring

private lemma reflTransGen_arithProgVertex {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    (d e : ZMod k) :
    ReflTransGen (lempelPullback k n (pseudoweightSubgraph k n)).Adj
      (arithProgVertex d) (arithProgVertex e) := by
  have : NeZero k := ⟨by omega⟩
  have hnat : ∀ t : ℕ, ReflTransGen (lempelPullback k n (pseudoweightSubgraph k n)).Adj
      (arithProgVertex d) (arithProgVertex (d + (t : ZMod k))) := by
    intro t; induction t with
    | zero => simp only [Nat.cast_zero, add_zero]; exact .refl
    | succ t ih =>
      refine ih.tail ?_
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        lempelPullback_pseudoweight_adj_arithProgVertex hk hn (d + (t : ZMod k))
  have hval : d + ((e - d).val : ZMod k) = e := by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  simpa only [hval] using hnat (e - d).val

private def backwardStep {k n : ℕ} (hn : 1 ≤ n) (c : Fin n → ZMod k) : Fin n → ZMod k :=
  wordPrefix (consWord (n := n + 1) (c ⟨0, hn⟩ - 1) c)

private lemma adj_and_pseudoweight_backwardStep {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    {c : Fin n → ZMod k} (hc : pseudoweight k (lempelDiff c) < (n : ℚ) * k / 2 - 1) :
    (lempelPullback k n (pseudoweightSubgraph k n)).Adj (backwardStep (by omega) c) c ∧
      pseudoweight k (lempelDiff (backwardStep (by omega) c)) ≤ pseudoweight k (lempelDiff c) := by
  let cMinus : Fin (n + 1) → ZMod k := consWord (n := n + 1) (c ⟨0, by omega⟩ - 1) c
  have hdiff : lempelDiff cMinus = consWord 1 (lempelDiff c) := by
    have h := lempelDiff_consWord (n := n + 1) (by omega) (c ⟨0, by omega⟩ - 1) c
    simpa [cMinus, sub_sub_cancel] using h
  have hpw_minus : pseudoweight k (lempelDiff cMinus) = 1 + pseudoweight k (lempelDiff c) := by
    rw [hdiff, pseudoweight_consWord (by omega), symbolPseudoweight_one (by omega)]
  have hsuf_cMinus : wordSuffix cMinus = c :=
    wordSuffix_consWord (n := n + 1) (c ⟨0, by omega⟩ - 1) c
  have hadj : (lempelPullback k n (pseudoweightSubgraph k n)).Adj
      (backwardStep (by omega) c) c := by
    rw [pseudoweightSubgraph_def, lempelPullback_wordSubdigraph hn, wordSubdigraph_adj]
    exact ⟨cMinus, by linarith, rfl, hsuf_cMinus⟩
  refine ⟨hadj, ?_⟩
  have hpre : lempelDiff (backwardStep (by omega) c) = wordPrefix (lempelDiff cMinus) :=
    (wordPrefix_lempelMap 1 cMinus).symm
  have hsnoc := snocWord_wordPrefix_last (by omega : 1 ≤ n) (lempelDiff cMinus)
  have hpw_split : pseudoweight k (lempelDiff (backwardStep (by omega) c)) +
      symbolPseudoweight k (lempelDiff cMinus ⟨n - 1, by omega⟩) =
      pseudoweight k (lempelDiff cMinus) := by
    rw [hpre, ← pseudoweight_snocWord (by omega), hsnoc]
  have hge1 := one_le_symbolPseudoweight (by omega) (lempelDiff cMinus ⟨n - 1, by omega⟩)
  linarith

private lemma iterate_backwardStep_apply {k n : ℕ} (hn : 2 ≤ n) (b : Fin n → ZMod k) :
    ∀ (t : ℕ), t ≤ n - 1 → ∀ (i : ℕ) (hi : i < n),
      (backwardStep (by omega))^[t] b ⟨i, hi⟩ =
        if hit : i < t then b ⟨0, by omega⟩ - ((t - i : ℕ) : ZMod k)
        else b ⟨i - t, by omega⟩
  | 0, _, i, hi => by simp
  | t + 1, ht, i, hi => by
    rw [Function.iterate_succ_apply']
    simp only [backwardStep, wordPrefix_apply, consWord_apply]
    rcases i with _ | i'
    · simp only [↓reduceDIte, Nat.zero_lt_succ, Nat.sub_zero]
      have ih := iterate_backwardStep_apply hn b t (by omega) 0 (by omega)
      rw [ih]
      by_cases ht0 : 0 < t
      · simp only [ht0, ↓reduceDIte, Nat.sub_zero, Nat.cast_add, Nat.cast_one]; ring
      · obtain rfl : t = 0 := by omega
        simp
    · simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      have ih := iterate_backwardStep_apply hn b t (by omega) i' (by omega)
      rw [ih]
      have hiff : i' < t ↔ i' + 1 < t + 1 := by omega
      by_cases hlt : i' + 1 < t + 1
      · have hlt' : i' < t := hiff.mpr hlt
        simp only [hlt, hlt', ↓reduceDIte, Nat.succ_sub_succ_eq_sub]
      · have hlt' : ¬ i' < t := mt hiff.mp hlt
        simp only [hlt, hlt', ↓reduceDIte]
        congr 1; ext; dsimp; omega

private lemma reflTransGen_from_arithProgVertex {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    {b : Fin n → ZMod k} (hb : pseudoweight k (lempelDiff b) < (n : ℚ) * k / 2 - 1) :
    ReflTransGen (lempelPullback k n (pseudoweightSubgraph k n)).Adj
      (arithProgVertex (b ⟨0, by omega⟩ - ((n - 1 : ℕ) : ZMod k))) b := by
  have hchain : ∀ t : ℕ,
      ReflTransGen (lempelPullback k n (pseudoweightSubgraph k n)).Adj
        ((backwardStep (by omega))^[t] b) b ∧
        pseudoweight k (lempelDiff ((backwardStep (by omega))^[t] b)) ≤
          pseudoweight k (lempelDiff b) := by
    intro t; induction t with
    | zero => exact ⟨.refl, le_rfl⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have hlt : pseudoweight k (lempelDiff ((backwardStep (by omega))^[t] b)) <
          (n : ℚ) * k / 2 - 1 := lt_of_le_of_lt ih.2 hb
      obtain ⟨hadj, hle⟩ := adj_and_pseudoweight_backwardStep hk hn hlt
      exact ⟨.head hadj ih.1, hle.trans ih.2⟩
  have hstart : (backwardStep (by omega))^[n - 1] b =
      arithProgVertex (b ⟨0, by omega⟩ - ((n - 1 : ℕ) : ZMod k)) := by
    ext ⟨i, hi⟩
    rw [iterate_backwardStep_apply hn b (n - 1) le_rfl i hi, arithProgVertex_apply]
    by_cases hit : i < n - 1
    · simp only [hit, ↓reduceDIte, Nat.cast_sub (by omega : i ≤ n - 1)]; ring
    · obtain rfl : i = n - 1 := by omega
      simp only [lt_irrefl, ↓reduceDIte, Nat.sub_self]; ring
  simpa only [hstart] using (hchain (n - 1)).1

/-- For `3 ≤ k` and `2 ≤ n`, any two active vertices of
`lempelPullback k n (pseudoweightSubgraph k n)` are joined by a directed path. -/
theorem reflTransGen_lempelPullback_pseudoweight_of_isActive {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    {a b : Fin n → ZMod k}
    (ha : (lempelPullback k n (pseudoweightSubgraph k n)).IsActive a)
    (hb : (lempelPullback k n (pseudoweightSubgraph k n)).IsActive b) :
    ReflTransGen (lempelPullback k n (pseudoweightSubgraph k n)).Adj a b := by
  rw [isActive_lempelPullback_pseudoweight_iff hk hn] at ha hb
  exact (reflTransGen_to_arithProgVertex hk hn ha).trans
    ((reflTransGen_arithProgVertex hk hn _ _).trans (reflTransGen_from_arithProgVertex hk hn hb))

/-- For `3 ≤ k` and `2 ≤ n`, the Lempel pullback `lempelPullback k n (pseudoweightSubgraph k n)` is
active-connected in `B_k(n)`. -/
theorem isActiveConnected_lempelPullback_pseudoweightSubgraph {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    IsActiveConnected (lempelPullback k n (pseudoweightSubgraph k n)) :=
  isActiveConnected_of_reflTransGen_active
    ⟨arithProgVertex 0, Digraph.IsActive.of_adj_left
      (lempelPullback_pseudoweight_adj_arithProgVertex hk hn 0)⟩
    fun _ _ ha hb ↦ reflTransGen_lempelPullback_pseudoweight_of_isActive hk hn ha hb

/-- For `[NeZero k]`, `3 ≤ k`, and `2 ≤ n`, `lempelPullback k n (pseudoweightSubgraph k n)` is an
Eulerian subdigraph of `B_k(n)`. -/
theorem isEulerianDigraph_lempelPullback_pseudoweightSubgraph {k n : ℕ} [NeZero k]
    (hk : 3 ≤ k) (hn : 2 ≤ n) :
    IsEulerianDigraph (lempelPullback k n (pseudoweightSubgraph k n)) :=
  isEulerianDigraph_iff.mpr
    ⟨isActiveConnected_lempelPullback_pseudoweightSubgraph hk hn,
      isBalanced_lempelPullback hn (pseudoweightSubgraph_le_zmodDeBruijnDigraph k n)
        (isBalanced_pseudoweightSubgraph hn)⟩

/-- Unconditional construction of `k`-ary orientable sequences of order `n + 1` with explicit
edge-subgraph `lempelPullback k n (pseudoweightSubgraph k n)`: for all `3 ≤ k` and `2 ≤ n`, there
exists an orientable sequence `S : ℤ → ZMod k` of order `n + 1` and period
`k * ((k ^ n - pseudoweightCount k n (n * k / 2)) / 2)` whose edge-subgraph is
`lempelPullback k n (pseudoweightSubgraph k n)`. -/
theorem exists_isOrientableSequence_with_edgeSubgraph_from_pseudoweight {k n : ℕ}
    (hk : 3 ≤ k) (hn : 2 ≤ n) :
    ∃ S : ℤ → ZMod k,
      IsOrientableSequence k (n + 1)
        (k * ((k ^ n - pseudoweightCount k n ((n : ℚ) * k / 2)) / 2)) S ∧
        edgeSubgraph (n + 1) S = lempelPullback k n (pseudoweightSubgraph k n) := by
  have : NeZero k := ⟨by omega⟩
  have hanti : IsAntisymmetricSubgraph k ((n + 1) - 1)
      (lempelPullback k n (pseudoweightSubgraph k n)) :=
    isAntisymmetricSubgraph_lempelPullback
      (isAntinegasymmetricSubgraph_pseudoweightSubgraph (by omega) hn)
  have hEul := isEulerianDigraph_lempelPullback_pseudoweightSubgraph hk hn
  have harc : (lempelPullback k n (pseudoweightSubgraph k n)).arcCount =
      k * ((k ^ n - pseudoweightCount k n ((n : ℚ) * k / 2)) / 2) := by
    rw [arcCount_lempelPullback hn (pseudoweightSubgraph_le_zmodDeBruijnDigraph k n),
      arcCount_pseudoweightSubgraph (by omega) hn]
  exact exists_isOrientableSequence_of_isAntisymmetricSubgraph_of_isEulerianDigraph
    hanti hEul harc

/-- For all `3 ≤ k` and `2 ≤ n`, there exists a `k`-ary orientable sequence of order `n + 1` with
period `k * ((k ^ n - pseudoweightCount k n (n * k / 2)) / 2)`. -/
theorem exists_isOrientableSequence_from_pseudoweight {k n : ℕ}
    (hk : 3 ≤ k) (hn : 2 ≤ n) :
    ∃ S : ℤ → ZMod k,
      IsOrientableSequence k (n + 1)
        (k * ((k ^ n - pseudoweightCount k n ((n : ℚ) * k / 2)) / 2)) S := by
  obtain ⟨S, hS, -⟩ := exists_isOrientableSequence_with_edgeSubgraph_from_pseudoweight hk hn
  exact ⟨S, hS⟩

end ConnectivityAndMainConstruction

/-! ### 2. Explicit Ternary Period-30 Witness (`Example 5.14`) -/

section Example514

/-- For `k = 3` and `n = 3`, exactly `7` ternary `3`-tuples have pseudoweight `9 / 2`. -/
theorem pseudoweightCount_three_three :
    pseudoweightCount 3 3 (9 / 2) = 7 := by
  have heq : (fun u : Fin 3 → ZMod 3 ↦ pseudoweight 3 u = 9 / 2) =
      (fun u : Fin 3 → ZMod 3 ↦ doublePseudoweight 3 u = 9) := by
    ext u
    rw [pseudoweight_eq_doublePseudoweight_div_two]
    constructor
    · intro h
      have h' : (doublePseudoweight 3 u : ℚ) = 9 := by linarith
      exact_mod_cast h'
    · intro h; rw [h]; norm_num
  classical
  rw [pseudoweightCount_eq_card_filter]
  simp_rw [heq]
  rw [card_filter_zmodWord_eq_countP]
  decide

/-- For `k = 3` and `n = 3`, `pseudoweightSubgraph 3 3` has `10` arcs and its Lempel pullback in
`B_3(3)` has `30` arcs. -/
theorem arcCount_pseudoweightSubgraph_three_three :
    (pseudoweightSubgraph 3 3).arcCount = 10 ∧
      (lempelPullback 3 3 (pseudoweightSubgraph 3 3)).arcCount = 30 := by
  have harc : (pseudoweightSubgraph 3 3).arcCount = 10 := by
    rw [arcCount_pseudoweightSubgraph (by decide) (by decide)]
    have h9 : ((3 : ℕ) : ℚ) * ((3 : ℕ) : ℚ) / 2 = 9 / 2 := by norm_num
    rw [h9, pseudoweightCount_three_three]
    rfl
  refine ⟨harc, ?_⟩
  rw [arcCount_lempelPullback (by decide) (pseudoweightSubgraph_le_zmodDeBruijnDigraph 3 3), harc]

/-- Single-period list `[01201 21202 01012 22011 20011 12200]` for the ternary order-`4`
orientable sequence of period `30`. -/
def example514Period : List (ZMod 3) :=
  [0, 1, 2, 0, 1,
   2, 1, 2, 0, 2,
   0, 1, 0, 1, 2,
   2, 2, 0, 1, 1,
   2, 0, 0, 1, 1,
   1, 2, 2, 0, 0]

/-- Bi-infinite `30`-periodic ternary sequence extending `example514Period`. -/
def example514Seq (i : ℤ) : ZMod 3 :=
  example514Period.getD (i % 30).natAbs 0

lemma example514Seq_def (i : ℤ) :
    example514Seq i = example514Period.getD (i % 30).natAbs 0 := rfl

/-- `example514Seq` is a `3`-ary orientable sequence of order `4` and period `30` whose
edge-subgraph equals `lempelPullback 3 3 (pseudoweightSubgraph 3 3)`. -/
theorem isOrientableSequence_and_edgeSubgraph_example514Seq :
    IsOrientableSequence 3 4 30 example514Seq ∧
      edgeSubgraph 4 example514Seq = lempelPullback 3 3 (pseudoweightSubgraph 3 3) := by
  let Q : (Fin 4 → ZMod 3) → Prop := fun a ↦ doublePseudoweight 3 (lempelDiff a) < 9
  have hQ_iff : ∀ a : Fin 4 → ZMod 3,
      (pseudoweight 3 (lempelDiff a) < ((3 : ℕ) : ℚ) * ((3 : ℕ) : ℚ) / 2) ↔ Q a := fun a ↦ by
    dsimp only [Q]
    rw [pseudoweight_eq_doublePseudoweight_div_two]
    constructor
    · intro h
      have h' : (doublePseudoweight 3 (lempelDiff a) : ℚ) < 9 := by linarith
      exact_mod_cast h'
    · intro h
      have h' : (doublePseudoweight 3 (lempelDiff a) : ℚ) < 9 := by exact_mod_cast h
      linarith
  have hpull_eq : lempelPullback 3 3 (pseudoweightSubgraph 3 3) = wordSubdigraph 3 4 Q := by
    rw [pseudoweightSubgraph_def, lempelPullback_wordSubdigraph (by decide)]
    change wordSubdigraph 3 4 _ = wordSubdigraph 3 4 Q
    congr 1; ext a; exact hQ_iff a
  have hanti_pull : IsAntisymmetricSubgraph 3 3 (wordSubdigraph 3 4 Q) := by
    rw [← hpull_eq]
    exact isAntisymmetricSubgraph_lempelPullback
      (isAntinegasymmetricSubgraph_pseudoweightSubgraph (by decide) (by decide))
  have harc_word : (wordSubdigraph 3 4 Q).arcCount = 30 := by
    rw [← hpull_eq]; exact arcCount_pseudoweightSubgraph_three_three.2
  have hper : Periodic example514Seq 30 := fun i ↦ by
    simp only [example514Seq_def, Int.add_emod_right]
  have hmem : ∀ r : Fin 30, Q (seqWindow 4 example514Seq (r.1 : ℤ)) := by decide
  rw [hpull_eq]
  exact isOrientableSequence_and_edgeSubgraph_of_periodic_witness
    (by decide) (by decide) (by decide) hper hanti_pull harc_word hmem (by decide)

/-- `example514Seq` is a `3`-ary orientable sequence of order `4` and period `30`. -/
theorem isOrientableSequence_example514Seq :
    IsOrientableSequence 3 4 30 example514Seq :=
  isOrientableSequence_and_edgeSubgraph_example514Seq.1

/-- The edge-subgraph of `example514Seq` is `lempelPullback 3 3 (pseudoweightSubgraph 3 3)`. -/
theorem edgeSubgraph_example514Seq :
    edgeSubgraph 4 example514Seq = lempelPullback 3 3 (pseudoweightSubgraph 3 3) :=
  isOrientableSequence_and_edgeSubgraph_example514Seq.2

/-- Explicit `10`-element enumeration of ternary `3`-tuples with pseudoweight less than `9 / 2`
from Table 4. -/
def table4Tuples : List (Fin 3 → ZMod 3) :=
  [![1, 1, 1],
   ![0, 1, 1], ![1, 0, 1], ![1, 1, 0],
   ![0, 0, 1], ![0, 1, 0], ![1, 0, 0],
   ![1, 1, 2], ![1, 2, 1], ![2, 1, 1]]

/-- Machine-checked verification of Table 4: `table4Tuples` has length `10`, is duplicate-free,
and coincides with `{u : Fin 3 → ZMod 3 | pseudoweight 3 u < 9 / 2}`. -/
theorem table4_verified :
    table4Tuples.length = 10 ∧ table4Tuples.Nodup ∧
      ∀ u : Fin 3 → ZMod 3, u ∈ table4Tuples ↔ pseudoweight 3 u < 9 / 2 := by
  have hall : ∀ u : Fin 3 → ZMod 3, u ∈ table4Tuples ↔ doublePseudoweight 3 u < 9 := by
    rw [forall_zmodWord_iff_all]; decide
  refine ⟨by decide, by decide, fun u ↦ ?_⟩
  rw [hall u, pseudoweight_eq_doublePseudoweight_div_two]
  constructor
  · intro h
    have h' : (doublePseudoweight 3 u : ℚ) < 9 := by exact_mod_cast h
    linarith
  · intro h
    have h' : (doublePseudoweight 3 u : ℚ) < 9 := by linarith
    exact_mod_cast h'

/-- Membership in `table4Tuples` coincides with directed adjacency `(wordPrefix u, wordSuffix u)`
in `pseudoweightSubgraph 3 3`. -/
theorem mem_table4Tuples_iff_adj (u : Fin 3 → ZMod 3) :
    u ∈ table4Tuples ↔ (pseudoweightSubgraph 3 3).Adj (wordPrefix u) (wordSuffix u) := by
  have h9 : ((3 : ℕ) : ℚ) * ((3 : ℕ) : ℚ) / 2 = 9 / 2 := by norm_num
  rw [table4_verified.2.2 u, pseudoweightSubgraph_def,
    wordSubdigraph_adj_wordPrefix_wordSuffix_iff (by decide), h9]

/-- Grouped `3`-preimage blocks of `4`-tuples in `lempelPullback 3 3 (pseudoweightSubgraph 3 3)`
from Table 5, ordered by their `lempelDiff` images in `table4Tuples`. -/
def table5Groups : List ((Fin 3 → ZMod 3) × List (Fin 4 → ZMod 3)) :=
  [(![1, 1, 1], [![0, 1, 2, 0], ![1, 2, 0, 1], ![2, 0, 1, 2]]),
   (![0, 1, 1], [![0, 0, 1, 2], ![1, 1, 2, 0], ![2, 2, 0, 1]]),
   (![1, 0, 1], [![0, 1, 1, 2], ![1, 2, 2, 0], ![2, 0, 0, 1]]),
   (![1, 1, 0], [![0, 1, 2, 2], ![1, 2, 0, 0], ![2, 0, 1, 1]]),
   (![0, 0, 1], [![0, 0, 0, 1], ![1, 1, 1, 2], ![2, 2, 2, 0]]),
   (![0, 1, 0], [![0, 0, 1, 1], ![1, 1, 2, 2], ![2, 2, 0, 0]]),
   (![1, 0, 0], [![0, 1, 1, 1], ![1, 2, 2, 2], ![2, 0, 0, 0]]),
   (![1, 1, 2], [![0, 1, 2, 1], ![1, 2, 0, 2], ![2, 0, 1, 0]]),
   (![1, 2, 1], [![0, 1, 0, 1], ![1, 2, 1, 2], ![2, 0, 2, 0]]),
   (![2, 1, 1], [![0, 2, 0, 1], ![1, 0, 1, 2], ![2, 1, 2, 0]])]

/-- Flattened `30`-element enumeration of ternary `4`-tuples from Table 5. -/
def table5Tuples : List (Fin 4 → ZMod 3) := table5Groups.flatMap Prod.snd

/-- Machine-checked verification of Table 5: the groups align 1-to-1 with `table4Tuples` under
`lempelDiff` (three preimages per triple), and `table5Tuples` has length `30`, is duplicate-free,
and coincides with `{a : Fin 4 → ZMod 3 | pseudoweight 3 (lempelDiff a) < 9 / 2}`. -/
theorem table5_verified :
    table5Groups.map Prod.fst = table4Tuples ∧
      (∀ g ∈ table5Groups, g.2.length = 3 ∧ ∀ a ∈ g.2, lempelDiff a = g.1) ∧
      table5Tuples.length = 30 ∧ table5Tuples.Nodup ∧
      ∀ a : Fin 4 → ZMod 3, a ∈ table5Tuples ↔ pseudoweight 3 (lempelDiff a) < 9 / 2 := by
  have hall : ∀ a : Fin 4 → ZMod 3,
      a ∈ table5Tuples ↔ doublePseudoweight 3 (lempelDiff a) < 9 := by
    rw [forall_zmodWord_iff_all]; decide
  have hgrp : ∀ g ∈ table5Groups, g.2.length = 3 ∧ ∀ a ∈ g.2, lempelDiff a = g.1 := by
    have hdec : table5Groups.all (fun g ↦
        decide (g.2.length = 3) && g.2.all (fun a ↦ decide (lempelDiff a = g.1))) = true := by
      decide
    intro g hg
    have hg' := (List.all_eq_true.mp hdec) g hg
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg'
    exact ⟨hg'.1, fun a ha ↦ decide_eq_true_eq.mp (hg'.2 a ha)⟩
  refine ⟨by decide, hgrp, by decide, by decide, fun a ↦ ?_⟩
  rw [hall a, pseudoweight_eq_doublePseudoweight_div_two]
  constructor
  · intro h
    have h' : (doublePseudoweight 3 (lempelDiff a) : ℚ) < 9 := by exact_mod_cast h
    linarith
  · intro h
    have h' : (doublePseudoweight 3 (lempelDiff a) : ℚ) < 9 := by linarith
    exact_mod_cast h'

/-- Membership in `table5Tuples` coincides with directed adjacency `(wordPrefix a, wordSuffix a)`
in `lempelPullback 3 3 (pseudoweightSubgraph 3 3)`. -/
theorem mem_table5Tuples_iff_adj (a : Fin 4 → ZMod 3) :
    a ∈ table5Tuples ↔
      (lempelPullback 3 3 (pseudoweightSubgraph 3 3)).Adj (wordPrefix a) (wordSuffix a) := by
  have h9 : ((3 : ℕ) : ℚ) * ((3 : ℕ) : ℚ) / 2 = 9 / 2 := by norm_num
  rw [table5_verified.2.2.2.2 a, pseudoweightSubgraph_def,
    lempelPullback_wordSubdigraph (by decide),
    wordSubdigraph_adj_wordPrefix_wordSuffix_iff (by decide), h9]

end Example514

end Papers.arxiv_2507_02526
