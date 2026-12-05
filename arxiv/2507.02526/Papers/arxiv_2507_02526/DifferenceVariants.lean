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

public import Papers.arxiv_2507_02526.DifferenceConstruction
import Mathlib.Tactic.Ring

/-!
# Odd-Difference and Window-Sum-Difference Variants $C_k(n)$ and $A_k(n, t)$

Alternative antisymmetric Eulerian subdigraphs of $B_k(n - 1)$ with the same arc count
$k^{n - 1} \lfloor (k - 1) / 2 \rfloor$ as $A_k(n)$ (`arXiv:2507.02526v1`, Chris J. Mitchell and
Peter R. Wild, *New orientable sequences*, Lean with standard axioms):

1. **Odd-difference variant $C_k(n)$ (`oddDiffSubgraph`)**:
   retains $n$-tuples $(a_0, \dots, a_{n - 1})$ with odd modular residue
   $(a_{n - 1} - a_0).\mathrm{val}$ for odd $k \ge 5$, yielding an antisymmetric Eulerian
   subdigraph (`oddDiffSubgraph_eulerian`) distinct from $A_k(n)$
   (`oddDiffSubgraph_ne_diffRangeSubgraph`) and orientable sequences
   `exists_isOrientableSequence_oddDiff`.
2. **Window-sum-difference variant $A_k(n, t)$ (`windowSumDiffSubgraph`)**:
   retains $n$-tuples whose terminal-$t$-minus-initial-$t$ symbol sum
   $\sum_{i = n - t}^{n - 1} a_i - \sum_{i = 0}^{t - 1} a_i$ lies in
   $\{1, \dots, \lfloor (k - 1) / 2 \rfloor\}$ for $1 \le t$, $2t \le n$, and $k \ge 5$,
   recovering $A_k(n)$ at $t = 1$ (`windowSumDiffSubgraph_one`) while yielding distinct
   antisymmetric Eulerian subgraphs for $t \ge 2$ (`windowSumDiffSubgraph_ne_diffRangeSubgraph`)
   and orientable sequences `exists_isOrientableSequence_windowSumDiff`.

## Main declarations

- `IsDiffOdd`, `oddDiffSubgraph`, `inDegree_oddDiffSubgraph`, `outDegree_oddDiffSubgraph`,
  `isBalanced_oddDiffSubgraph`, `arcCount_oddDiffSubgraph`,
  `isAntisymmetricSubgraph_oddDiffSubgraph`, `isStronglyConnected_oddDiffSubgraph`,
  `isEulerianDigraph_oddDiffSubgraph`, `oddDiffSubgraph_eulerian`,
  `exists_isOrientableSequence_oddDiff`, `oddDiffSubgraph_ne_diffRangeSubgraph`
- `windowSumDiff`, `IsWindowSumDiffInHalfRange`, `windowSumDiffSubgraph`,
  `windowSumDiffSubgraph_one`, `inDegree_windowSumDiffSubgraph`, `outDegree_windowSumDiffSubgraph`,
  `isBalanced_windowSumDiffSubgraph`, `arcCount_windowSumDiffSubgraph`,
  `isAntisymmetricSubgraph_windowSumDiffSubgraph`, `isStronglyConnected_windowSumDiffSubgraph`,
  `isEulerianDigraph_windowSumDiffSubgraph`, `windowSumDiffSubgraph_eulerian`,
  `exists_isOrientableSequence_windowSumDiff`, `windowSumDiffSubgraph_ne_diffRangeSubgraph`

## Source correspondence

Formalizes Section 4.2 (`Variants`, lines 1093–1116) of `arXiv:2507.02526`
(`Orientable_tuple_construction_250703_w_bbl.tex`, `arXiv:2507.02526v1`).

## Formalization notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2507_02526

/-! ### 1. Odd-Difference Variant $C_k(n)$ (Section 4.2) -/

section OddDiffSubgraph

private lemma not_odd_neg_val_of_odd {k : ℕ} (hk_odd : Odd k) {z : ZMod k}
    (hz : Odd z.val) : ¬ Odd (-z).val := by
  have : NeZero k := ⟨by obtain ⟨m, rfl⟩ := hk_odd; omega⟩
  intro hneg
  have hz_pos : 1 ≤ z.val := by obtain ⟨q, hq⟩ := hz; omega
  have hneg_pos : 1 ≤ (-z).val := by obtain ⟨q, hq⟩ := hneg; omega
  have hz_lt : z.val < k := z.val_lt
  have hneg_lt : (-z).val < k := (-z).val_lt
  let m : ℕ := z.val + (-z).val
  have hm_cast : (m : ZMod k) = 0 := by
    dsimp [m]; push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff m k).mp hm_cast
  have hq1 : q = 1 := by
    rcases q with _ | _ | q'
    · dsimp [m] at hq; omega
    · rfl
    · have hge : 2 * k ≤ k * (q' + 1 + 1) := by
        calc 2 * k = k * 2 := Nat.mul_comm 2 k
          _ ≤ k * (q' + 1 + 1) := Nat.mul_le_mul_left k (by omega)
      dsimp [m] at hq; omega
  have hmk : z.val + (-z).val = k := by dsimp [m] at hq; rw [hq1, mul_one] at hq; exact hq
  have heven : Even k := hmk ▸ hz.add_odd hneg
  exact (Nat.not_even_iff_odd.mpr hk_odd) heven

private lemma card_odd_val {k : ℕ} [NeZero k] (hk_odd : Odd k) :
    #{z : ZMod k | Odd z.val} = (k - 1) / 2 := by
  obtain ⟨m, rfl⟩ := hk_odd
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  refine Eq.trans ?_ ((card_range m).trans hdiv.symm)
  symm
  refine Finset.card_bij (fun j _ ↦ ((2 * j + 1 : ℕ) : ZMod (2 * m + 1)))
    (fun j hj ↦ by
      rw [mem_range] at hj
      have hlt : 2 * j + 1 < 2 * m + 1 := by omega
      simp only [mem_filter, mem_univ, true_and, ZMod.val_natCast_of_lt hlt]
      exact ⟨j, rfl⟩)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      rw [mem_range] at hj₁ hj₂
      have h₁ : 2 * j₁ + 1 < 2 * m + 1 := by omega
      have h₂ : 2 * j₂ + 1 < 2 * m + 1 := by omega
      have hval := congrArg ZMod.val heq
      simp only [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] at hval
      omega)
    (fun z hz ↦ by
      simp only [mem_filter, mem_univ, true_and] at hz
      obtain ⟨j, hj⟩ := hz
      have zlt : z.val < 2 * m + 1 := z.val_lt
      refine ⟨j, mem_range.mpr (by omega), ?_⟩
      rw [← hj, ZMod.natCast_zmod_val])

/-- An `n`-letter word `a : Fin n → ZMod k` has odd endpoint difference if `1 ≤ n` and the
canonical representative `(a_{n - 1} - a_0).val` in `{0, ..., k - 1}` is odd. -/
def IsDiffOdd {k n : ℕ} (a : Fin n → ZMod k) : Prop :=
  ∃ hn : 1 ≤ n, Odd (a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩).val

lemma isDiffOdd_def {k n : ℕ} (a : Fin n → ZMod k) :
    IsDiffOdd a = ∃ hn : 1 ≤ n, Odd (a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩).val := rfl

@[grind =] theorem isDiffOdd_iff {k n : ℕ} {a : Fin n → ZMod k} :
    IsDiffOdd a ↔ ∃ hn : 1 ≤ n, Odd (a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩).val := .rfl

/-- For `1 ≤ n`, `IsDiffOdd a` holds if and only if `(a_{n - 1} - a_0).val` is odd. -/
theorem isDiffOdd_iff_of_one_le {k n : ℕ} (hn : 1 ≤ n) {a : Fin n → ZMod k} :
    IsDiffOdd a ↔ Odd (a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩).val :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hn, h⟩⟩

/-- Decidability of `IsDiffOdd`. -/
instance instDecidablePredIsDiffOdd {k n : ℕ} :
    DecidablePred (IsDiffOdd (k := k) (n := n)) :=
  fun a ↦
    if hn : 1 ≤ n then decidable_of_iff _ (isDiffOdd_iff_of_one_le (a := a) hn).symm
    else isFalse fun ⟨hn', _⟩ ↦ hn hn'

/-- The odd-difference spanning subdigraph `C_k(n)` of `B_k(n - 1)`, whose directed arcs
correspond to `n`-tuples `a : Fin n → ZMod k` for which `(a_{n - 1} - a_0).val` is odd. -/
def oddDiffSubgraph (k n : ℕ) : Digraph (Fin (n - 1) → ZMod k) :=
  wordSubdigraph k n IsDiffOdd

lemma oddDiffSubgraph_def (k n : ℕ) :
    oddDiffSubgraph k n = wordSubdigraph k n IsDiffOdd := rfl

@[simp, grind =] theorem oddDiffSubgraph_adj (k n : ℕ) (x y : Fin (n - 1) → ZMod k) :
    (oddDiffSubgraph k n).Adj x y ↔
      ∃ u : Fin n → ZMod k, IsDiffOdd u ∧ wordPrefix u = x ∧ wordSuffix u = y := by
  rw [oddDiffSubgraph_def, wordSubdigraph_adj]

/-- `oddDiffSubgraph k n` is a spanning subdigraph of `zmodDeBruijnDigraph k (n - 1)`. -/
theorem oddDiffSubgraph_le_zmodDeBruijnDigraph (k n : ℕ) :
    oddDiffSubgraph k n ≤ zmodDeBruijnDigraph k (n - 1) :=
  wordSubdigraph_le_zmodDeBruijnDigraph k n IsDiffOdd

/-- Decidability of adjacency in `oddDiffSubgraph k n` when `[NeZero k]`. -/
instance instDecidableRelOddDiffSubgraphAdj {k n : ℕ} [NeZero k] :
    DecidableRel (oddDiffSubgraph k n).Adj :=
  fun x y ↦ decidable_of_iff _ (oddDiffSubgraph_adj k n x y).symm

/-- For `[NeZero k]`, `2 ≤ n`, and `Odd k`, every vertex `y : Fin (n - 1) → ZMod k` has in-degree
`(k - 1) / 2` in `oddDiffSubgraph k n`. -/
theorem inDegree_oddDiffSubgraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (hk_odd : Odd k)
    (y : Fin (n - 1) → ZMod k) :
    (oddDiffSubgraph k n).inDegree y = (k - 1) / 2 := by
  have hn1 : 1 ≤ n := by omega
  rw [oddDiffSubgraph_def, inDegree_wordSubdigraph hn]
  have hpred : ∀ s : ZMod k,
      IsDiffOdd (consWord s y) ↔ Odd (y ⟨n - 2, by omega⟩ - s).val := by
    intro s
    rw [isDiffOdd_iff_of_one_le hn1, consWord_mk_zero (by omega : 0 < n)]
    have hlast : consWord s y ⟨n - 1, by omega⟩ = y ⟨n - 2, by omega⟩ := by
      simpa only [show n - 2 + 1 = n - 1 by omega] using
        consWord_mk_succ s y (n - 2) (by omega)
    rw [hlast]
  simp_rw [hpred]
  exact (card_filter_equiv (Equiv.subLeft (y ⟨n - 2, by omega⟩))
    (fun z : ZMod k ↦ Odd z.val)).trans (card_odd_val hk_odd)

/-- For `[NeZero k]`, `2 ≤ n`, and `Odd k`, every vertex `x : Fin (n - 1) → ZMod k` has out-degree
`(k - 1) / 2` in `oddDiffSubgraph k n`. -/
theorem outDegree_oddDiffSubgraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (hk_odd : Odd k)
    (x : Fin (n - 1) → ZMod k) :
    (oddDiffSubgraph k n).outDegree x = (k - 1) / 2 := by
  have hn1 : 1 ≤ n := by omega
  rw [oddDiffSubgraph_def, outDegree_wordSubdigraph hn]
  have hpred : ∀ t : ZMod k,
      IsDiffOdd (snocWord x t) ↔ Odd (t - x ⟨0, by omega⟩).val := by
    intro t
    rw [isDiffOdd_iff_of_one_le hn1, snocWord_last hn1,
      snocWord_mk_of_lt x t 0 (by omega)]
  simp_rw [hpred]
  exact (card_filter_equiv (Equiv.subRight (x ⟨0, by omega⟩))
    (fun z : ZMod k ↦ Odd z.val)).trans (card_odd_val hk_odd)

/-- For `[NeZero k]`, `2 ≤ n`, and `Odd k`, `oddDiffSubgraph k n` is degree-balanced. -/
theorem isBalanced_oddDiffSubgraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (hk_odd : Odd k) :
    (oddDiffSubgraph k n).IsBalanced := fun v ↦ by
  rw [inDegree_oddDiffSubgraph hn hk_odd, outDegree_oddDiffSubgraph hn hk_odd]

/-- For `[NeZero k]`, `2 ≤ n`, and `Odd k`, the number of directed arcs in `oddDiffSubgraph k n`
is `k ^ (n - 1) * ((k - 1) / 2)`. -/
theorem arcCount_oddDiffSubgraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (hk_odd : Odd k) :
    (oddDiffSubgraph k n).arcCount = k ^ (n - 1) * ((k - 1) / 2) := by
  rw [← Digraph.sum_outDegree_eq_arcCount]
  simp_rw [outDegree_oddDiffSubgraph hn hk_odd]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    smul_eq_mul]

/-- For `2 ≤ n`, `3 ≤ k`, and `Odd k`, `oddDiffSubgraph k n` is an antisymmetric subdigraph of
`zmodDeBruijnDigraph k (n - 1)`. -/
theorem isAntisymmetricSubgraph_oddDiffSubgraph {k n : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hk_odd : Odd k) :
    IsAntisymmetricSubgraph k (n - 1) (oddDiffSubgraph k n) := by
  have hn1 : 1 ≤ n := by omega
  rw [oddDiffSubgraph_def, isAntisymmetricSubgraph_wordSubdigraph_iff (by omega) hn]
  intro u hu hrev
  rw [isDiffOdd_iff_of_one_le hn1] at hu hrev
  rw [reverseWord_apply_mk u (n - 1) (by omega), reverseWord_apply_mk u 0 hn1] at hrev
  have hsub : u ⟨n - 1 - (n - 1), by omega⟩ - u ⟨n - 1 - 0, by omega⟩ =
      -(u ⟨n - 1, by omega⟩ - u ⟨0, hn1⟩) := by
    have h0 : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, hn1⟩ := by ext; dsimp; omega
    rw [h0, neg_sub]; rfl
  rw [hsub] at hrev
  exact not_odd_neg_val_of_odd hk_odd hu hrev

/-- For `2 ≤ n`, `5 ≤ k`, and `Odd k`, `oddDiffSubgraph k n` is strongly connected. -/
theorem isStronglyConnected_oddDiffSubgraph {k n : ℕ} (hn : 2 ≤ n) (hk : 5 ≤ k)
    (hk_odd : Odd k) :
    (oddDiffSubgraph k n).IsStronglyConnected := by
  have : NeZero k := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hbal := isBalanced_oddDiffSubgraph (n := n) hn hk_odd
  have hbump2 : ∀ v : Fin (n - 1) → ZMod k,
      ReflTransGen (oddDiffSubgraph k n).Adj v
        (Function.update v ⟨n - 2, by omega⟩ (v ⟨n - 2, by omega⟩ + 2)) := fun v ↦ by
    let b := v ⟨n - 2, by omega⟩
    have h₁ : IsDiffOdd (consWord (b - 1) v) := by
      rw [isDiffOdd_iff_of_one_le hn1, consWord_mk_zero (by omega : 0 < n)]
      have hlast : consWord (b - 1) v ⟨n - 1, by omega⟩ = b := by
        simpa only [show n - 2 + 1 = n - 1 by omega] using
          consWord_mk_succ (b - 1) v (n - 2) (by omega)
      have hdiff : b - (b - 1) = ((1 : ℕ) : ZMod k) := by push_cast; ring
      rw [hlast, hdiff, ZMod.val_natCast_of_lt (by omega : 1 < k)]
      exact odd_one
    have h₂ : IsDiffOdd (snocWord (wordPrefix (consWord (b - 1) v)) (b + 2)) := by
      rw [isDiffOdd_iff_of_one_le hn1, snocWord_last hn1,
        snocWord_mk_of_lt _ _ 0 (by omega), wordPrefix_apply,
        consWord_mk_zero (by omega : 0 < n)]
      have hdiff : (b + 2) - (b - 1) = ((3 : ℕ) : ZMod k) := by push_cast; ring
      rw [hdiff, ZMod.val_natCast_of_lt (by omega : 3 < k)]
      exact ⟨1, rfl⟩
    rw [oddDiffSubgraph_def]
    exact reflTransGen_update_last_of_common_pred hn hbal h₁ h₂
  refine isStronglyConnected_of_update_last_add_one hn
    (oddDiffSubgraph_le_zmodDeBruijnDigraph k n)
    (fun v ↦ by rw [outDegree_oddDiffSubgraph hn hk_odd]; omega)
    fun v ↦ ?_
  have hmul := reflTransGen_update_last_add_nsmul hn hbump2 ((k + 1) / 2) v
  obtain ⟨m, rfl⟩ := hk_odd
  have h2m : ((2 * m + 1 + 1) / 2) • (2 : ZMod (2 * m + 1)) = 1 := by
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv, nsmul_eq_mul]
    have hcast : ((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2 = ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1 :=
      by push_cast; ring
    rw [hcast, ZMod.natCast_self, zero_add]
  exact h2m ▸ hmul

/-- For `2 ≤ n`, `5 ≤ k`, and `Odd k`, `oddDiffSubgraph k n` is active-connected. -/
theorem isActiveConnected_oddDiffSubgraph {k n : ℕ} (hn : 2 ≤ n) (hk : 5 ≤ k)
    (hk_odd : Odd k) :
    IsActiveConnected (oddDiffSubgraph k n) := by
  have : NeZero k := ⟨by omega⟩
  refine isActiveConnected_of_isStronglyConnected
    (isStronglyConnected_oddDiffSubgraph hn hk hk_odd) fun v ↦ ?_
  have hout : 0 < (oddDiffSubgraph k n).outDegree v := by
    rw [outDegree_oddDiffSubgraph hn hk_odd]; omega
  obtain ⟨w, hvw⟩ := Digraph.outDegree_pos_iff.mp hout
  exact Digraph.IsActive.of_adj_left hvw

/-- For `[NeZero k]`, `2 ≤ n`, `5 ≤ k`, and `Odd k`, `oddDiffSubgraph k n` is an Eulerian
digraph. -/
theorem isEulerianDigraph_oddDiffSubgraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (hk : 5 ≤ k)
    (hk_odd : Odd k) :
    IsEulerianDigraph (oddDiffSubgraph k n) :=
  isEulerianDigraph_iff.mpr
    ⟨isActiveConnected_oddDiffSubgraph hn hk hk_odd, isBalanced_oddDiffSubgraph hn hk_odd⟩

/-- For `[NeZero k]`, `2 ≤ n`, `5 ≤ k`, and `Odd k`, `oddDiffSubgraph k n` is an antisymmetric
Eulerian subdigraph of `zmodDeBruijnDigraph k (n - 1)` containing `k ^ (n - 1) * ((k - 1) / 2)`
arcs. -/
theorem oddDiffSubgraph_eulerian {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (hk : 5 ≤ k)
    (hk_odd : Odd k) :
    IsAntisymmetricSubgraph k (n - 1) (oddDiffSubgraph k n) ∧
      IsEulerianDigraph (oddDiffSubgraph k n) ∧
      (oddDiffSubgraph k n).arcCount = k ^ (n - 1) * ((k - 1) / 2) :=
  ⟨isAntisymmetricSubgraph_oddDiffSubgraph hn (by omega) hk_odd,
    isEulerianDigraph_oddDiffSubgraph hn hk hk_odd,
    arcCount_oddDiffSubgraph hn hk_odd⟩

/-- For `2 ≤ n`, `5 ≤ k`, and `Odd k`, there exists a `k`-ary orientable sequence `S` of order `n`
and period `k ^ (n - 1) * ((k - 1) / 2)` whose edge-subgraph is `oddDiffSubgraph k n`. -/
theorem exists_isOrientableSequence_and_edgeSubgraph_oddDiff {k n : ℕ} (hn : 2 ≤ n)
    (hk : 5 ≤ k) (hk_odd : Odd k) :
    ∃ S : ℤ → ZMod k,
      IsOrientableSequence k n (k ^ (n - 1) * ((k - 1) / 2)) S ∧
        edgeSubgraph n S = oddDiffSubgraph k n := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨hanti, hEul, harc⟩ := oddDiffSubgraph_eulerian hn hk hk_odd
  exact exists_isOrientableSequence_of_isAntisymmetricSubgraph_of_isEulerianDigraph
    hanti hEul harc

/-- For `2 ≤ n`, `5 ≤ k`, and `Odd k`, there exists a `k`-ary orientable sequence of order `n`
with period `k ^ (n - 1) * ((k - 1) / 2)` arising from `oddDiffSubgraph k n`. -/
theorem exists_isOrientableSequence_oddDiff {k n : ℕ} (hn : 2 ≤ n) (hk : 5 ≤ k)
    (hk_odd : Odd k) :
    ∃ S : ℤ → ZMod k, IsOrientableSequence k n (k ^ (n - 1) * ((k - 1) / 2)) S :=
  let ⟨S, hS, _⟩ := exists_isOrientableSequence_and_edgeSubgraph_oddDiff hn hk hk_odd
  ⟨S, hS⟩

/-- For `2 ≤ n`, `5 ≤ k`, and `Odd k`, `oddDiffSubgraph k n` is genuinely distinct from
`diffRangeSubgraph k n` (witnessed by the arc `0 → ⋯ → (k - 2)` of odd difference `k - 2`). -/
theorem oddDiffSubgraph_ne_diffRangeSubgraph {k n : ℕ} (hn : 2 ≤ n) (hk : 5 ≤ k)
    (hk_odd : Odd k) :
    oddDiffSubgraph k n ≠ diffRangeSubgraph k n := by
  intro hEq
  let u : Fin n → ZMod k := snocWord 0 (((k - 2 : ℕ) : ZMod k))
  have hn1 : 1 ≤ n := by omega
  have hu_odd : IsDiffOdd u := by
    rw [isDiffOdd_iff_of_one_le hn1]
    dsimp only [u]
    rw [snocWord_last hn1, snocWord_mk_of_lt 0 _ 0 (by omega),
      Pi.zero_apply, sub_zero, ZMod.val_natCast_of_lt (by omega : k - 2 < k)]
    obtain ⟨m, rfl⟩ := hk_odd
    exact ⟨m - 1, by omega⟩
  have hadj : (oddDiffSubgraph k n).Adj (wordPrefix u) (wordSuffix u) := by
    rw [oddDiffSubgraph_def, wordSubdigraph_adj_wordPrefix_wordSuffix_iff hn]
    exact hu_odd
  rw [hEq, diffRangeSubgraph_def, wordSubdigraph_adj_wordPrefix_wordSuffix_iff hn,
    isDiffInHalfRange_iff_of_one_le hn1] at hadj
  dsimp only [u] at hadj
  rw [snocWord_last hn1, snocWord_mk_of_lt 0 _ 0 (by omega), Pi.zero_apply, sub_zero,
    ZMod.val_natCast_of_lt (by omega : k - 2 < k)] at hadj
  omega

end OddDiffSubgraph

/-! ### 2. Window-Sum-Difference Variant $A_k(n, t)$ (Section 4.2) -/

section WindowSumDiffSubgraph

/-- For `t ≤ n`, the difference `∑_{i = n - t}^{n - 1} a_i - ∑_{i = 0}^{t - 1} a_i` between the
sum of the last `t` entries and the sum of the first `t` entries of `a : Fin n → α`. -/
def windowSumDiff {α : Type*} [AddCommGroup α] {n : ℕ} (t : ℕ) (ht : t ≤ n)
    (a : Fin n → α) : α :=
  (∑ i : Fin t, a ⟨n - t + i.1, by omega⟩) - ∑ i : Fin t, a ⟨i.1, by omega⟩

lemma windowSumDiff_def {α : Type*} [AddCommGroup α] {n : ℕ} (t : ℕ) (ht : t ≤ n)
    (a : Fin n → α) :
    windowSumDiff t ht a =
      (∑ i : Fin t, a ⟨n - t + i.1, by omega⟩) - ∑ i : Fin t, a ⟨i.1, by omega⟩ := rfl

@[simp] theorem windowSumDiff_one {α : Type*} [AddCommGroup α] {n : ℕ} (ht : 1 ≤ n)
    (a : Fin n → α) :
    windowSumDiff 1 ht a = a ⟨n - 1, by omega⟩ - a ⟨0, ht⟩ := by
  rw [windowSumDiff_def, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, add_zero]

@[simp] theorem windowSumDiff_reverseWord {α : Type*} [AddCommGroup α] {n : ℕ} (t : ℕ)
    (ht : t ≤ n) (a : Fin n → α) :
    windowSumDiff t ht (reverseWord a) = -windowSumDiff t ht a := by
  rw [windowSumDiff_def, windowSumDiff_def, neg_sub]
  have h₁ : (∑ i : Fin t, reverseWord a ⟨n - t + i.1, by omega⟩) =
      ∑ i : Fin t, a ⟨i.1, by omega⟩ := by
    rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin t ↦ a ⟨j.1, by omega⟩)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [reverseWord_apply_mk]
    congr 1; ext; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  have h₂ : (∑ i : Fin t, reverseWord a ⟨i.1, by omega⟩) =
      ∑ i : Fin t, a ⟨n - t + i.1, by omega⟩ := by
    rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin t ↦ a ⟨n - t + j.1, by omega⟩)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [reverseWord_apply_mk]
    congr 1; ext; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [h₁, h₂]

private def windowSumInOffset {α : Type*} [AddCommGroup α] {n : ℕ} (t : ℕ) (ht1 : 1 ≤ t)
    (htn : 2 * t ≤ n) (y : Fin (n - 1) → α) : α :=
  (∑ i : Fin t, y ⟨n - t + i.1 - 1, by omega⟩) -
    ∑ j : Fin (t - 1), y ⟨j.1, by omega⟩

private lemma windowSumDiff_consWord {α : Type*} [AddCommGroup α] {n : ℕ} {t : ℕ} (ht1 : 1 ≤ t)
    (htn : 2 * t ≤ n) (s : α) (y : Fin (n - 1) → α) :
    windowSumDiff t (by omega) (consWord s y) = windowSumInOffset t ht1 htn y - s := by
  rw [windowSumDiff_def, windowSumInOffset]
  have h₁ : (∑ i : Fin t, consWord s y ⟨n - t + i.1, by omega⟩) =
      ∑ i : Fin t, y ⟨n - t + i.1 - 1, by omega⟩ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : (⟨n - t + i.1, by omega⟩ : Fin n) =
        ⟨(n - t + i.1 - 1) + 1, by omega⟩ := by ext; dsimp; omega
    rw [hidx, consWord_mk_succ]
  have h₂ : (∑ i : Fin t, consWord s y ⟨i.1, by omega⟩) =
      s + ∑ j : Fin (t - 1), y ⟨j.1, by omega⟩ := by
    rcases t with _ | t'
    · omega
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, consWord_mk_zero (by omega : 0 < n) s y,
        consWord_mk_succ]; rfl
  rw [h₁, h₂]; abel

private def windowSumOutOffset {α : Type*} [AddCommGroup α] {n : ℕ} (t : ℕ) (ht1 : 1 ≤ t)
    (htn : 2 * t ≤ n) (x : Fin (n - 1) → α) : α :=
  (∑ j : Fin (t - 1), x ⟨n - t + j.1, by omega⟩) -
    ∑ i : Fin t, x ⟨i.1, by omega⟩

private lemma windowSumDiff_snocWord {α : Type*} [AddCommGroup α] {n : ℕ} {t : ℕ} (ht1 : 1 ≤ t)
    (htn : 2 * t ≤ n) (x : Fin (n - 1) → α) (r : α) :
    windowSumDiff t (by omega) (snocWord x r) = r + windowSumOutOffset t ht1 htn x := by
  rw [windowSumDiff_def, windowSumOutOffset]
  have h₁ : (∑ i : Fin t, snocWord x r ⟨n - t + i.1, by omega⟩) =
      (∑ j : Fin (t - 1), x ⟨n - t + j.1, by omega⟩) + r := by
    rcases t with _ | t'
    · omega
    · rw [Fin.sum_univ_castSucc]
      have hlast : snocWord x r ⟨n - (t' + 1) + (Fin.last t').1, by omega⟩ = r := by
        have hidx : (⟨n - (t' + 1) + (Fin.last t').1, by omega⟩ : Fin n) =
            ⟨n - 1, by omega⟩ := by ext; simp only [Fin.val_last]; omega
        rw [hidx, snocWord_last (by omega : 1 ≤ n)]
      rw [hlast]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa only [Fin.val_castSucc] using snocWord_mk_of_lt x r (n - (t' + 1) + j.1) (by omega)
  have h₂ : (∑ i : Fin t, snocWord x r ⟨i.1, by omega⟩) =
      ∑ i : Fin t, x ⟨i.1, by omega⟩ :=
    Finset.sum_congr rfl fun i _ ↦ snocWord_mk_of_lt x r i.1 (by omega)
  rw [h₁, h₂]; abel

/-- An `n`-letter word `a : Fin n → ZMod k` has length-`t` terminal-minus-initial window-sum
difference in `{1, 2, ..., ⌊(k - 1) / 2⌋}` if `t ≤ n` and `(windowSumDiff t ht a).val` satisfies
`1 ≤ (windowSumDiff t ht a).val ≤ (k - 1) / 2`. -/
def IsWindowSumDiffInHalfRange {k n : ℕ} (t : ℕ) (a : Fin n → ZMod k) : Prop :=
  ∃ ht : t ≤ n,
    1 ≤ (windowSumDiff t ht a).val ∧ (windowSumDiff t ht a).val ≤ (k - 1) / 2

lemma isWindowSumDiffInHalfRange_def {k n : ℕ} (t : ℕ) (a : Fin n → ZMod k) :
    IsWindowSumDiffInHalfRange t a =
      ∃ ht : t ≤ n,
        1 ≤ (windowSumDiff t ht a).val ∧ (windowSumDiff t ht a).val ≤ (k - 1) / 2 := rfl

@[grind =] theorem isWindowSumDiffInHalfRange_iff {k n : ℕ} {t : ℕ} {a : Fin n → ZMod k} :
    IsWindowSumDiffInHalfRange t a ↔
      ∃ ht : t ≤ n,
        1 ≤ (windowSumDiff t ht a).val ∧ (windowSumDiff t ht a).val ≤ (k - 1) / 2 := .rfl

/-- For `t ≤ n`, `IsWindowSumDiffInHalfRange t a` holds if and only if `(windowSumDiff t ht a).val`
lies between `1` and `(k - 1) / 2`. -/
theorem isWindowSumDiffInHalfRange_iff_of_le {k n t : ℕ} (ht : t ≤ n) {a : Fin n → ZMod k} :
    IsWindowSumDiffInHalfRange t a ↔
      1 ≤ (windowSumDiff t ht a).val ∧ (windowSumDiff t ht a).val ≤ (k - 1) / 2 :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ht, h⟩⟩

@[simp] theorem isWindowSumDiffInHalfRange_one_iff {k n : ℕ} {a : Fin n → ZMod k} :
    IsWindowSumDiffInHalfRange 1 a ↔ IsDiffInHalfRange a := by
  rw [isWindowSumDiffInHalfRange_iff, isDiffInHalfRange_iff]
  exact exists_congr fun ht ↦ by rw [windowSumDiff_one ht]

/-- Decidability of `IsWindowSumDiffInHalfRange t`. -/
instance instDecidablePredIsWindowSumDiffInHalfRange {k n : ℕ} (t : ℕ) :
    DecidablePred (IsWindowSumDiffInHalfRange (k := k) (n := n) t) :=
  fun a ↦
    if ht : t ≤ n then decidable_of_iff _ (isWindowSumDiffInHalfRange_iff_of_le (a := a) ht).symm
    else isFalse fun ⟨ht', _⟩ ↦ ht ht'

/-- The window-sum-difference spanning subdigraph `A_k(n, t)` of `B_k(n - 1)`, whose directed
arcs correspond to `n`-tuples `a : Fin n → ZMod k` satisfying `IsWindowSumDiffInHalfRange t a`. -/
def windowSumDiffSubgraph (k n t : ℕ) : Digraph (Fin (n - 1) → ZMod k) :=
  wordSubdigraph k n (IsWindowSumDiffInHalfRange t)

lemma windowSumDiffSubgraph_def (k n t : ℕ) :
    windowSumDiffSubgraph k n t = wordSubdigraph k n (IsWindowSumDiffInHalfRange t) := rfl

@[simp, grind =] theorem windowSumDiffSubgraph_adj (k n t : ℕ) (x y : Fin (n - 1) → ZMod k) :
    (windowSumDiffSubgraph k n t).Adj x y ↔
      ∃ u : Fin n → ZMod k,
        IsWindowSumDiffInHalfRange t u ∧ wordPrefix u = x ∧ wordSuffix u = y := by
  rw [windowSumDiffSubgraph_def, wordSubdigraph_adj]

/-- `windowSumDiffSubgraph k n t` is a spanning subdigraph of `zmodDeBruijnDigraph k (n - 1)`. -/
theorem windowSumDiffSubgraph_le_zmodDeBruijnDigraph (k n t : ℕ) :
    windowSumDiffSubgraph k n t ≤ zmodDeBruijnDigraph k (n - 1) :=
  wordSubdigraph_le_zmodDeBruijnDigraph k n (IsWindowSumDiffInHalfRange t)

/-- At window width `t = 1`, `windowSumDiffSubgraph k n 1` recovers `diffRangeSubgraph k n`. -/
@[simp] theorem windowSumDiffSubgraph_one (k n : ℕ) :
    windowSumDiffSubgraph k n 1 = diffRangeSubgraph k n := by
  ext x y
  simp only [windowSumDiffSubgraph_adj, isWindowSumDiffInHalfRange_one_iff, diffRangeSubgraph_adj]

/-- Decidability of adjacency in `windowSumDiffSubgraph k n t` when `[NeZero k]`. -/
instance instDecidableRelWindowSumDiffSubgraphAdj {k n : ℕ} [NeZero k] (t : ℕ) :
    DecidableRel (windowSumDiffSubgraph k n t).Adj :=
  fun x y ↦ decidable_of_iff _ (windowSumDiffSubgraph_adj k n t x y).symm

/-- For `[NeZero k]`, `1 ≤ t`, and `2 * t ≤ n`, every vertex `y : Fin (n - 1) → ZMod k` has
in-degree `(k - 1) / 2` in `windowSumDiffSubgraph k n t`. -/
theorem inDegree_windowSumDiffSubgraph {k n t : ℕ} [NeZero k] (ht1 : 1 ≤ t) (htn : 2 * t ≤ n)
    (y : Fin (n - 1) → ZMod k) :
    (windowSumDiffSubgraph k n t).inDegree y = (k - 1) / 2 := by
  have hn : 2 ≤ n := by omega
  have ht : t ≤ n := by omega
  rw [windowSumDiffSubgraph_def, inDegree_wordSubdigraph hn]
  simp_rw [isWindowSumDiffInHalfRange_iff_of_le ht, windowSumDiff_consWord ht1 htn]
  exact (card_filter_equiv (Equiv.subLeft (windowSumInOffset t ht1 htn y))
    (fun z : ZMod k ↦ 1 ≤ z.val ∧ z.val ≤ (k - 1) / 2)).trans card_val_in_halfRange

/-- For `[NeZero k]`, `1 ≤ t`, and `2 * t ≤ n`, every vertex `x : Fin (n - 1) → ZMod k` has
out-degree `(k - 1) / 2` in `windowSumDiffSubgraph k n t`. -/
theorem outDegree_windowSumDiffSubgraph {k n t : ℕ} [NeZero k] (ht1 : 1 ≤ t) (htn : 2 * t ≤ n)
    (x : Fin (n - 1) → ZMod k) :
    (windowSumDiffSubgraph k n t).outDegree x = (k - 1) / 2 := by
  have hn : 2 ≤ n := by omega
  have ht : t ≤ n := by omega
  rw [windowSumDiffSubgraph_def, outDegree_wordSubdigraph hn]
  simp_rw [isWindowSumDiffInHalfRange_iff_of_le ht, windowSumDiff_snocWord ht1 htn]
  exact (card_filter_equiv (Equiv.addRight (windowSumOutOffset t ht1 htn x))
    (fun z : ZMod k ↦ 1 ≤ z.val ∧ z.val ≤ (k - 1) / 2)).trans card_val_in_halfRange

/-- For `[NeZero k]`, `1 ≤ t`, and `2 * t ≤ n`, `windowSumDiffSubgraph k n t` is
degree-balanced. -/
theorem isBalanced_windowSumDiffSubgraph {k n t : ℕ} [NeZero k] (ht1 : 1 ≤ t) (htn : 2 * t ≤ n) :
    (windowSumDiffSubgraph k n t).IsBalanced := fun v ↦ by
  rw [inDegree_windowSumDiffSubgraph ht1 htn, outDegree_windowSumDiffSubgraph ht1 htn]

/-- For `[NeZero k]`, `1 ≤ t`, and `2 * t ≤ n`, `windowSumDiffSubgraph k n t` contains
`k ^ (n - 1) * ((k - 1) / 2)` directed arcs. -/
theorem arcCount_windowSumDiffSubgraph {k n t : ℕ} [NeZero k] (ht1 : 1 ≤ t) (htn : 2 * t ≤ n) :
    (windowSumDiffSubgraph k n t).arcCount = k ^ (n - 1) * ((k - 1) / 2) := by
  rw [← Digraph.sum_outDegree_eq_arcCount]
  simp_rw [outDegree_windowSumDiffSubgraph ht1 htn]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    smul_eq_mul]

/-- For `2 ≤ n` and `3 ≤ k`, `windowSumDiffSubgraph k n t` is an antisymmetric subdigraph of
`zmodDeBruijnDigraph k (n - 1)` for every `t : ℕ`. -/
theorem isAntisymmetricSubgraph_windowSumDiffSubgraph {k n : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (t : ℕ) :
    IsAntisymmetricSubgraph k (n - 1) (windowSumDiffSubgraph k n t) := by
  have : NeZero k := ⟨by omega⟩
  rw [windowSumDiffSubgraph_def, isAntisymmetricSubgraph_wordSubdigraph_iff (by omega) hn]
  rintro u ⟨ht, hu₁, hu₂⟩ ⟨_, hrev⟩
  rw [windowSumDiff_reverseWord] at hrev
  exact not_neg_val_in_halfRange hu₁ hu₂ hrev

/-- For `5 ≤ k`, `1 ≤ t`, and `2 * t ≤ n`, `windowSumDiffSubgraph k n t` is strongly connected. -/
theorem isStronglyConnected_windowSumDiffSubgraph {k n t : ℕ} (hk : 5 ≤ k) (ht1 : 1 ≤ t)
    (htn : 2 * t ≤ n) :
    (windowSumDiffSubgraph k n t).IsStronglyConnected := by
  have : NeZero k := ⟨by omega⟩
  have hn : 2 ≤ n := by omega
  have ht : t ≤ n := by omega
  refine isStronglyConnected_of_update_last_add_one hn
    (windowSumDiffSubgraph_le_zmodDeBruijnDigraph k n t)
    (fun v ↦ by rw [outDegree_windowSumDiffSubgraph ht1 htn]; omega)
    fun v ↦ ?_
  let s : ZMod k := windowSumInOffset t ht1 htn v - 1
  let u₁ : Fin n → ZMod k := consWord s v
  let x : Fin (n - 1) → ZMod k := wordPrefix u₁
  let b : ZMod k := v ⟨n - 2, by omega⟩
  have hsum₁ : windowSumDiff t ht u₁ = ((1 : ℕ) : ZMod k) := by
    rw [windowSumDiff_consWord ht1 htn]
    dsimp [s]; push_cast; ring
  have h₁ : IsWindowSumDiffInHalfRange t u₁ := by
    rw [isWindowSumDiffInHalfRange_iff_of_le ht, hsum₁, ZMod.val_natCast_of_lt (by omega : 1 < k)]
    omega
  have hu₁_snoc : snocWord x b = u₁ := by
    have hlast : u₁ ⟨n - 1, by omega⟩ = b := by
      dsimp [u₁, b]
      simpa only [show n - 2 + 1 = n - 1 by omega] using
        consWord_mk_succ s v (n - 2) (by omega)
    simpa only [hlast] using snocWord_wordPrefix_last (by omega : 1 ≤ n) u₁
  have hsum₂ : windowSumDiff t ht (snocWord x (b + 1)) = ((2 : ℕ) : ZMod k) := by
    have hsnoc₁ := windowSumDiff_snocWord ht1 htn x b
    rw [hu₁_snoc, hsum₁] at hsnoc₁
    rw [windowSumDiff_snocWord ht1 htn x (b + 1)]
    calc b + 1 + windowSumOutOffset t ht1 htn x
        = (b + windowSumOutOffset t ht1 htn x) + 1 := by ring
      _ = ((1 : ℕ) : ZMod k) + 1 := by rw [← hsnoc₁]
      _ = ((2 : ℕ) : ZMod k) := by push_cast; ring
  have h₂ : IsWindowSumDiffInHalfRange t (snocWord x (b + 1)) := by
    rw [isWindowSumDiffInHalfRange_iff_of_le ht, hsum₂, ZMod.val_natCast_of_lt (by omega : 2 < k)]
    omega
  rw [windowSumDiffSubgraph_def]
  exact reflTransGen_update_last_of_common_pred hn
    (isBalanced_windowSumDiffSubgraph ht1 htn) h₁ h₂

/-- For `5 ≤ k`, `1 ≤ t`, and `2 * t ≤ n`, `windowSumDiffSubgraph k n t` is active-connected. -/
theorem isActiveConnected_windowSumDiffSubgraph {k n t : ℕ} (hk : 5 ≤ k) (ht1 : 1 ≤ t)
    (htn : 2 * t ≤ n) :
    IsActiveConnected (windowSumDiffSubgraph k n t) := by
  have : NeZero k := ⟨by omega⟩
  refine isActiveConnected_of_isStronglyConnected
    (isStronglyConnected_windowSumDiffSubgraph hk ht1 htn) fun v ↦ ?_
  have hout : 0 < (windowSumDiffSubgraph k n t).outDegree v := by
    rw [outDegree_windowSumDiffSubgraph ht1 htn]; omega
  obtain ⟨w, hvw⟩ := Digraph.outDegree_pos_iff.mp hout
  exact Digraph.IsActive.of_adj_left hvw

/-- For `[NeZero k]`, `5 ≤ k`, `1 ≤ t`, and `2 * t ≤ n`, `windowSumDiffSubgraph k n t` is an
Eulerian digraph. -/
theorem isEulerianDigraph_windowSumDiffSubgraph {k n t : ℕ} [NeZero k] (hk : 5 ≤ k)
    (ht1 : 1 ≤ t) (htn : 2 * t ≤ n) :
    IsEulerianDigraph (windowSumDiffSubgraph k n t) :=
  isEulerianDigraph_iff.mpr
    ⟨isActiveConnected_windowSumDiffSubgraph hk ht1 htn,
      isBalanced_windowSumDiffSubgraph ht1 htn⟩

/-- For `[NeZero k]`, `5 ≤ k`, `1 ≤ t`, and `2 * t ≤ n`, `windowSumDiffSubgraph k n t` is an
antisymmetric Eulerian subdigraph of `zmodDeBruijnDigraph k (n - 1)` containing
`k ^ (n - 1) * ((k - 1) / 2)` arcs. -/
theorem windowSumDiffSubgraph_eulerian {k n t : ℕ} [NeZero k] (hk : 5 ≤ k) (ht1 : 1 ≤ t)
    (htn : 2 * t ≤ n) :
    IsAntisymmetricSubgraph k (n - 1) (windowSumDiffSubgraph k n t) ∧
      IsEulerianDigraph (windowSumDiffSubgraph k n t) ∧
      (windowSumDiffSubgraph k n t).arcCount = k ^ (n - 1) * ((k - 1) / 2) :=
  ⟨isAntisymmetricSubgraph_windowSumDiffSubgraph (by omega) (by omega) t,
    isEulerianDigraph_windowSumDiffSubgraph hk ht1 htn,
    arcCount_windowSumDiffSubgraph ht1 htn⟩

/-- For `5 ≤ k`, `1 ≤ t`, and `2 * t ≤ n`, there exists a `k`-ary orientable sequence `S` of
order `n` and period `k ^ (n - 1) * ((k - 1) / 2)` whose edge-subgraph is
`windowSumDiffSubgraph k n t`. -/
theorem exists_isOrientableSequence_and_edgeSubgraph_windowSumDiff {k n t : ℕ} (hk : 5 ≤ k)
    (ht1 : 1 ≤ t) (htn : 2 * t ≤ n) :
    ∃ S : ℤ → ZMod k,
      IsOrientableSequence k n (k ^ (n - 1) * ((k - 1) / 2)) S ∧
        edgeSubgraph n S = windowSumDiffSubgraph k n t := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨hanti, hEul, harc⟩ := windowSumDiffSubgraph_eulerian hk ht1 htn
  exact exists_isOrientableSequence_of_isAntisymmetricSubgraph_of_isEulerianDigraph
    hanti hEul harc

/-- For `5 ≤ k`, `1 ≤ t`, and `2 * t ≤ n`, there exists a `k`-ary orientable sequence of order `n`
with period `k ^ (n - 1) * ((k - 1) / 2)` arising from `windowSumDiffSubgraph k n t`. -/
theorem exists_isOrientableSequence_windowSumDiff {k n t : ℕ} (hk : 5 ≤ k) (ht1 : 1 ≤ t)
    (htn : 2 * t ≤ n) :
    ∃ S : ℤ → ZMod k, IsOrientableSequence k n (k ^ (n - 1) * ((k - 1) / 2)) S :=
  let ⟨S, hS, _⟩ := exists_isOrientableSequence_and_edgeSubgraph_windowSumDiff hk ht1 htn
  ⟨S, hS⟩

/-- For `3 ≤ k`, `2 ≤ t`, and `2 * t ≤ n`, `windowSumDiffSubgraph k n t` is genuinely distinct
from `diffRangeSubgraph k n` (witnessed by the `n`-tuple with `1` at index `n - 2` and `0`
elsewhere). -/
theorem windowSumDiffSubgraph_ne_diffRangeSubgraph {k n t : ℕ} (hk : 3 ≤ k) (ht2 : 2 ≤ t)
    (htn : 2 * t ≤ n) :
    windowSumDiffSubgraph k n t ≠ diffRangeSubgraph k n := by
  intro hEq
  have hn : 2 ≤ n := by omega
  have ht : t ≤ n := by omega
  let u : Fin n → ZMod k := Function.update 0 ⟨n - 2, by omega⟩ 1
  have hu_sum : windowSumDiff t ht u = ((1 : ℕ) : ZMod k) := by
    rw [windowSumDiff_def]
    have h₂ : (∑ i : Fin t, u ⟨i.1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      dsimp only [u]
      rw [Function.update_of_ne (fun h ↦ by have := Fin.mk.inj h; omega)]
      rfl
    let idx : Fin t := ⟨t - 2, by omega⟩
    have h₁ : (∑ i : Fin t, u ⟨n - t + i.1, by omega⟩) = 1 := by
      rw [← Finset.add_sum_erase univ (fun i : Fin t ↦ u ⟨n - t + i.1, by omega⟩) (mem_univ idx)]
      have hhit : u ⟨n - t + idx.1, by omega⟩ = 1 := by
        have heq : (⟨n - t + idx.1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := by
          ext; dsimp [idx]; omega
        rw [heq]; dsimp only [u]; exact Function.update_self _ 1 _
      have hrest : (∑ i ∈ univ.erase idx, u ⟨n - t + i.1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne_i : i.1 ≠ t - 2 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
        dsimp only [u]
        rw [Function.update_of_ne (fun h ↦ by have := Fin.mk.inj h; omega)]
        rfl
      rw [hhit, hrest, add_zero]
    rw [h₁, h₂, sub_zero, Nat.cast_one]
  have hadj : (windowSumDiffSubgraph k n t).Adj (wordPrefix u) (wordSuffix u) := by
    rw [windowSumDiffSubgraph_def, wordSubdigraph_adj_wordPrefix_wordSuffix_iff hn,
      isWindowSumDiffInHalfRange_iff_of_le ht, hu_sum,
      ZMod.val_natCast_of_lt (by omega : 1 < k)]
    omega
  rw [hEq, diffRangeSubgraph_def, wordSubdigraph_adj_wordPrefix_wordSuffix_iff hn,
    isDiffInHalfRange_iff_of_one_le (by omega)] at hadj
  have hu0 : u ⟨0, by omega⟩ = 0 := by
    dsimp only [u]
    rw [Function.update_of_ne (fun h ↦ by have := Fin.mk.inj h; omega)]
    rfl
  have hulast : u ⟨n - 1, by omega⟩ = 0 := by
    dsimp only [u]
    rw [Function.update_of_ne (fun h ↦ by have := Fin.mk.inj h; omega)]
    rfl
  rw [hulast, hu0, sub_self, ZMod.val_zero] at hadj
  omega

end WindowSumDiffSubgraph

end Papers.arxiv_2507_02526
