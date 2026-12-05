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

public import Papers.arxiv_2507_02526.OrientableCorrespondence
import Mathlib.Tactic.Ring

/-!
# Endpoint-Difference Subgraph Construction $A_k(n)$

Graph-theoretic construction of the antisymmetric Eulerian spanning subdigraph $A_k(n)$ of the
order-$(n - 1)$ $k$-ary de Bruijn digraph $B_k(n - 1)$ and the resulting $k$-ary orientable
sequences of order $n$ and period $k^{n - 1} \lfloor (k - 1) / 2 \rfloor$ (`arXiv:2507.02526v1`,
Chris J. Mitchell and Peter R. Wild, *New orientable sequences*, Lean with standard axioms):

1. **Balanced de Bruijn connectivity and half-range arithmetic helpers**:
   `not_neg_val_in_halfRange`, `card_val_in_halfRange`,
   `reflTransGen_update_last_of_common_pred`, `reflTransGen_update_last_add_nsmul`, and
   `isStronglyConnected_of_update_last_add_one`.
2. **The endpoint-difference subgraph $A_k(n)$ (`diffRangeSubgraph`)**:
   retains those $n$-tuple arcs $(a_0, \dots, a_{n - 1})$ of $B_k(n - 1)$ whose modular endpoint
   difference $a_{n - 1} - a_0$ lies in $\{1, 2, \dots, \lfloor (k - 1) / 2 \rfloor\}$
   (`IsDiffInHalfRange`). Every vertex has in-degree and out-degree $\lfloor (k - 1) / 2 \rfloor$
   (`inDegree_diffRangeSubgraph`, `outDegree_diffRangeSubgraph`), giving total arc count
   $k^{n - 1} \lfloor (k - 1) / 2 \rfloor$ (`arcCount_diffRangeSubgraph`), degree balance
   (`isBalanced_diffRangeSubgraph`), and antisymmetry for $n \ge 2$, $k \ge 3$
   (`isAntisymmetricSubgraph_diffRangeSubgraph`).
3. **Strong connectivity, Eulerianity, and orientable sequences**:
   for $n \ge 2$ and $k \ge 5$, $A_k(n)$ is strongly connected
   (`isStronglyConnected_diffRangeSubgraph`) and Eulerian (`diffRangeSubgraph_eulerian`), yielding
   $k$-ary orientable sequences of order $n$ and period $k^{n - 1} \lfloor (k - 1) / 2 \rfloor$
   (`exists_isOrientableSequence_diffRange`).

## Main declarations

- `not_neg_val_in_halfRange`, `card_val_in_halfRange`,
  `reflTransGen_update_last_of_common_pred`, `reflTransGen_update_last_add_nsmul`,
  `isStronglyConnected_of_update_last_add_one`
- `IsDiffInHalfRange`, `isDiffInHalfRange_iff_exists_mem_Icc`, `diffRangeSubgraph`
- `inDegree_diffRangeSubgraph`, `outDegree_diffRangeSubgraph`, `isBalanced_diffRangeSubgraph`,
  `arcCount_diffRangeSubgraph`, `isAntisymmetricSubgraph_diffRangeSubgraph`
- `isStronglyConnected_diffRangeSubgraph`, `isActiveConnected_diffRangeSubgraph`,
  `isEulerianDigraph_diffRangeSubgraph`, `diffRangeSubgraph_eulerian`,
  `exists_isOrientableSequence_and_edgeSubgraph_diffRange`, `exists_isOrientableSequence_diffRange`

## Source correspondence

Formalizes Section 4.1 (`\label{definition:A_n(k)}`, lines 931–1033) of
`arXiv:2507.02526` (`Orientable_tuple_construction_250703_w_bbl.tex`,
`arXiv:2507.02526v1`).

## Formalization notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2507_02526

/-! ### 1. Modular Arithmetic and Balanced De Bruijn Connectivity Helpers -/

section ConnectivityHelpers

/-- If `z.val ∈ {1, ..., (k - 1) / 2}` in `ZMod k`, then `(-z).val` lies outside that range. -/
theorem not_neg_val_in_halfRange {k : ℕ} [NeZero k] {z : ZMod k}
    (hz₁ : 1 ≤ z.val) (hz₂ : z.val ≤ (k - 1) / 2) :
    ¬ (1 ≤ (-z).val ∧ (-z).val ≤ (k - 1) / 2) := by
  rintro ⟨hn₁, hn₂⟩
  have hk0 : k ≠ 0 := NeZero.ne k
  let m : ℕ := z.val + (-z).val
  have hm_lt : m < k := by dsimp [m]; omega
  have hm_cast : (m : ZMod k) = 0 := by
    dsimp [m]; push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
  have hm_zero : m = 0 := by
    rw [← ZMod.val_natCast_of_lt hm_lt, hm_cast, ZMod.val_zero]
  omega

/-- Cardinality of `{z : ZMod k | 1 ≤ z.val ≤ (k - 1) / 2}` is `(k - 1) / 2`. -/
theorem card_val_in_halfRange {k : ℕ} [NeZero k] :
    #{z : ZMod k | 1 ≤ z.val ∧ z.val ≤ (k - 1) / 2} = (k - 1) / 2 := by
  have hk0 : k ≠ 0 := NeZero.ne k
  refine Eq.trans ?_ (by simp only [Nat.card_Icc]; omega : #(Icc 1 ((k - 1) / 2)) = (k - 1) / 2)
  symm
  refine Finset.card_bij (fun d _ ↦ (d : ZMod k))
    (fun d hd ↦ by
      rw [mem_Icc] at hd
      have hlt : d < k := by omega
      simp only [mem_filter, mem_univ, true_and, ZMod.val_natCast_of_lt hlt]
      exact hd)
    (fun d₁ hd₁ d₂ hd₂ heq ↦ by
      rw [mem_Icc] at hd₁ hd₂
      have h₁ : d₁ < k := by omega
      have h₂ : d₂ < k := by omega
      simpa only [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] using
        congrArg ZMod.val heq)
    (fun z hz ↦ by
      simp only [mem_filter, mem_univ, true_and] at hz
      exact ⟨z.val, mem_Icc.mpr hz, ZMod.natCast_zmod_val z⟩)

private lemma wordSuffix_snocWord_wordPrefix_consWord {α : Type*} {n : ℕ}
    (hn : 2 ≤ n) (s : α) (v : Fin (n - 1) → α) (b : α) :
    wordSuffix (snocWord (wordPrefix (consWord s v)) b) =
      Function.update v ⟨n - 2, by omega⟩ b := by
  ext ⟨j, hj⟩
  by_cases hlast : j = n - 2
  · subst hlast
    rw [Function.update_self, wordSuffix_apply]
    simpa only [show n - 2 + 1 = n - 1 by omega] using
      snocWord_last (by omega : 1 ≤ n) (wordPrefix (consWord s v)) b
  · have hne : (⟨j, hj⟩ : Fin (n - 1)) ≠ ⟨n - 2, by omega⟩ := fun h ↦ hlast (Fin.mk.inj h)
    have hlt : j + 1 < n - 1 := by omega
    rw [Function.update_of_ne hne, wordSuffix_apply, snocWord_mk_of_lt _ b (j + 1) hlt,
      wordPrefix_apply, consWord_mk_succ s v j (by omega)]

/-- In a balanced `wordSubdigraph k n P`, a common predecessor `wordPrefix (consWord s v)` yields a
directed walk from `v` to `Function.update v ⟨n - 2, _⟩ b`. -/
theorem reflTransGen_update_last_of_common_pred {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {P : (Fin n → ZMod k) → Prop} (hbal : (wordSubdigraph k n P).IsBalanced)
    {v : Fin (n - 1) → ZMod k} {s b : ZMod k} (h₁ : P (consWord s v))
    (h₂ : P (snocWord (wordPrefix (consWord s v)) b)) :
    ReflTransGen (wordSubdigraph k n P).Adj v (Function.update v ⟨n - 2, by omega⟩ b) := by
  let x := wordPrefix (consWord s v)
  have hxv : (wordSubdigraph k n P).Adj x v :=
    ⟨consWord s v, h₁, rfl, wordSuffix_consWord s v⟩
  have hxv' : (wordSubdigraph k n P).Adj x (Function.update v ⟨n - 2, by omega⟩ b) :=
    ⟨snocWord x b, h₂, wordPrefix_snocWord x b,
      wordSuffix_snocWord_wordPrefix_consWord hn s v b⟩
  exact (hbal.reflTransGen_of_adj hxv).tail hxv'

/-- Iterated addition of `δ` to the last coordinate of `v` along `T`. -/
theorem reflTransGen_update_last_add_nsmul {k n : ℕ} (hn : 2 ≤ n)
    {T : Digraph (Fin (n - 1) → ZMod k)} {δ : ZMod k}
    (hbump : ∀ v : Fin (n - 1) → ZMod k,
      ReflTransGen T.Adj v (Function.update v ⟨n - 2, by omega⟩ (v ⟨n - 2, by omega⟩ + δ))) :
    ∀ (m : ℕ) (v : Fin (n - 1) → ZMod k),
      ReflTransGen T.Adj v
        (Function.update v ⟨n - 2, by omega⟩ (v ⟨n - 2, by omega⟩ + m • δ))
  | 0, v => by
    simp only [zero_nsmul, add_zero, Function.update_eq_self]
    exact .refl
  | m + 1, v => by
    let last : Fin (n - 1) := ⟨n - 2, by omega⟩
    let v' := Function.update v last (v last + m • δ)
    have h₁ := reflTransGen_update_last_add_nsmul hn hbump m v
    have h₂ := hbump v'
    have hv' : Function.update v' last (v' last + δ) =
        Function.update v last (v last + (m + 1) • δ) := by
      dsimp only [v']
      rw [Function.update_self, Function.update_idem, add_nsmul, one_nsmul, add_assoc]
    exact h₁.trans (hv' ▸ h₂)

/-- A spanning subdigraph `T ≤ B_k(n - 1)` with everywhere positive out-degree is strongly
connected whenever every vertex can reach its `+1` last-coordinate increment. -/
theorem isStronglyConnected_of_update_last_add_one {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {T : Digraph (Fin (n - 1) → ZMod k)} (hT : T ≤ zmodDeBruijnDigraph k (n - 1))
    (hout : ∀ v : Fin (n - 1) → ZMod k, 0 < T.outDegree v)
    (hbump : ∀ v : Fin (n - 1) → ZMod k,
      ReflTransGen T.Adj v (Function.update v ⟨n - 2, by omega⟩ (v ⟨n - 2, by omega⟩ + 1))) :
    T.IsStronglyConnected := by
  let last : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hset : ∀ (v : Fin (n - 1) → ZMod k) (c : ZMod k),
      ReflTransGen T.Adj v (Function.update v last c) := fun v c ↦ by
    have hstep := reflTransGen_update_last_add_nsmul hn hbump (c - v last).val v
    have hval : v last + (c - v last).val • (1 : ZMod k) = c := by
      rw [nsmul_one, ZMod.natCast_zmod_val, add_sub_cancel]
    exact hval ▸ hstep
  have hsim : ∀ {x y : Fin (n - 1) → ZMod k},
      (zmodDeBruijnDigraph k (n - 1)).Adj x y → ReflTransGen T.Adj x y := by
    intro x y hadj
    obtain ⟨z, hxz⟩ := Digraph.outDegree_pos_iff.mp (hout x)
    have hdb_z := (zmodDeBruijnDigraph_adj k (n - 1) x z).mp (hT hxz)
    have hdb_y := (zmodDeBruijnDigraph_adj k (n - 1) x y).mp hadj
    have hzy : Function.update z last (y last) = y := by
      ext ⟨j, hj⟩
      by_cases hlast : j = n - 2
      · subst hlast; exact Function.update_self last (y last) z
      · have hne : (⟨j, hj⟩ : Fin (n - 1)) ≠ last := fun h ↦ hlast (Fin.mk.inj h)
        rw [Function.update_of_ne hne, hdb_z j (by omega), ← hdb_y j (by omega)]
    exact (ReflTransGen.single hxz).trans (hzy ▸ hset z (y last))
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro u w
  induction isStronglyConnected_zmodDeBruijnDigraph k (n - 1) u w with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.trans (hsim hadj)

end ConnectivityHelpers

/-! ### 2. The Endpoint-Difference Subgraph $A_k(n)$ (Section 4.1) -/

section DiffRangeSubgraph

/-- An `n`-letter word `a : Fin n → ZMod k` has endpoint difference in the lower half-range
`{1, 2, ..., ⌊(k - 1) / 2⌋}` if `1 ≤ n` and the canonical representative
`(a_{n - 1} - a_0).val` satisfies `1 ≤ (a_{n - 1} - a_0).val ≤ (k - 1) / 2`. -/
def IsDiffInHalfRange {k n : ℕ} (a : Fin n → ZMod k) : Prop :=
  ∃ hn : 1 ≤ n,
    1 ≤ (a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩).val ∧
      (a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩).val ≤ (k - 1) / 2

lemma isDiffInHalfRange_def {k n : ℕ} (a : Fin n → ZMod k) :
    IsDiffInHalfRange a =
      ∃ hn : 1 ≤ n,
        1 ≤ (a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩).val ∧
          (a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩).val ≤ (k - 1) / 2 := rfl

@[grind =] theorem isDiffInHalfRange_iff {k n : ℕ} {a : Fin n → ZMod k} :
    IsDiffInHalfRange a ↔
      ∃ hn : 1 ≤ n,
        1 ≤ (a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩).val ∧
          (a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩).val ≤ (k - 1) / 2 := .rfl

/-- For `1 ≤ n`, `IsDiffInHalfRange a` holds if and only if `(a_{n - 1} - a_0).val` lies between
`1` and `(k - 1) / 2`. -/
theorem isDiffInHalfRange_iff_of_one_le {k n : ℕ} (hn : 1 ≤ n) {a : Fin n → ZMod k} :
    IsDiffInHalfRange a ↔
      1 ≤ (a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩).val ∧
        (a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩).val ≤ (k - 1) / 2 :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hn, h⟩⟩

@[simp] theorem not_isDiffInHalfRange_zero {k : ℕ} (a : Fin 0 → ZMod k) :
    ¬ IsDiffInHalfRange a := fun ⟨hn, _⟩ ↦ by omega

/-- Equivalence of `IsDiffInHalfRange` with membership of `a_{n - 1} - a_0` in the image of
`Finset.Icc 1 ((k - 1) / 2)` in `ZMod k` for `1 ≤ n`. -/
theorem isDiffInHalfRange_iff_exists_mem_Icc {k n : ℕ} (hn : 1 ≤ n) {a : Fin n → ZMod k} :
    IsDiffInHalfRange a ↔
      ∃ d ∈ Icc 1 ((k - 1) / 2), a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩ = (d : ZMod k) := by
  rw [isDiffInHalfRange_iff_of_one_le hn]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.zero_sub, Nat.zero_div, Icc_eq_empty (by decide : ¬ 1 ≤ 0), notMem_empty,
      false_and, exists_false, iff_false, not_and]
    intro h1 h2; omega
  · have : NeZero k := ⟨hk0⟩
    constructor
    · intro h
      exact ⟨(a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩).val, mem_Icc.mpr h,
        (ZMod.natCast_zmod_val _).symm⟩
    · rintro ⟨d, hd, heq⟩
      rw [mem_Icc] at hd
      have hlt : d < k := by omega
      rw [heq, ZMod.val_natCast_of_lt hlt]
      exact hd

/-- Decidability of `IsDiffInHalfRange`. -/
instance instDecidablePredIsDiffInHalfRange {k n : ℕ} :
    DecidablePred (IsDiffInHalfRange (k := k) (n := n)) :=
  fun a ↦
    if hn : 1 ≤ n then decidable_of_iff _ (isDiffInHalfRange_iff_of_one_le (a := a) hn).symm
    else isFalse fun ⟨hn', _⟩ ↦ hn hn'

/-- The endpoint-difference spanning subdigraph `A_k(n)` of `B_k(n - 1)`, whose directed arcs
correspond to `n`-tuples `a : Fin n → ZMod k` satisfying `IsDiffInHalfRange a`. -/
def diffRangeSubgraph (k n : ℕ) : Digraph (Fin (n - 1) → ZMod k) :=
  wordSubdigraph k n IsDiffInHalfRange

lemma diffRangeSubgraph_def (k n : ℕ) :
    diffRangeSubgraph k n = wordSubdigraph k n IsDiffInHalfRange := rfl

@[simp, grind =] theorem diffRangeSubgraph_adj (k n : ℕ) (x y : Fin (n - 1) → ZMod k) :
    (diffRangeSubgraph k n).Adj x y ↔
      ∃ u : Fin n → ZMod k, IsDiffInHalfRange u ∧ wordPrefix u = x ∧ wordSuffix u = y := by
  rw [diffRangeSubgraph_def, wordSubdigraph_adj]

/-- `diffRangeSubgraph k n` is a spanning subdigraph of `zmodDeBruijnDigraph k (n - 1)`. -/
theorem diffRangeSubgraph_le_zmodDeBruijnDigraph (k n : ℕ) :
    diffRangeSubgraph k n ≤ zmodDeBruijnDigraph k (n - 1) :=
  wordSubdigraph_le_zmodDeBruijnDigraph k n IsDiffInHalfRange

/-- Decidability of adjacency in `diffRangeSubgraph k n` when `[NeZero k]`. -/
instance instDecidableRelDiffRangeSubgraphAdj {k n : ℕ} [NeZero k] :
    DecidableRel (diffRangeSubgraph k n).Adj :=
  fun x y ↦ decidable_of_iff _ (diffRangeSubgraph_adj k n x y).symm

/-- For `[NeZero k]` and `2 ≤ n`, every vertex `y : Fin (n - 1) → ZMod k` has in-degree
`(k - 1) / 2` in `diffRangeSubgraph k n`. -/
theorem inDegree_diffRangeSubgraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (y : Fin (n - 1) → ZMod k) :
    (diffRangeSubgraph k n).inDegree y = (k - 1) / 2 := by
  have hn1 : 1 ≤ n := by omega
  rw [diffRangeSubgraph_def, inDegree_wordSubdigraph hn]
  have hpred : ∀ s : ZMod k,
      IsDiffInHalfRange (consWord s y) ↔
        1 ≤ (y ⟨n - 2, by omega⟩ - s).val ∧ (y ⟨n - 2, by omega⟩ - s).val ≤ (k - 1) / 2 := by
    intro s
    rw [isDiffInHalfRange_iff_of_one_le hn1, consWord_mk_zero (by omega : 0 < n)]
    have hlast : consWord s y ⟨n - 1, by omega⟩ = y ⟨n - 2, by omega⟩ := by
      simpa only [show n - 2 + 1 = n - 1 by omega] using
        consWord_mk_succ s y (n - 2) (by omega)
    rw [hlast]
  simp_rw [hpred]
  exact (card_filter_equiv (Equiv.subLeft (y ⟨n - 2, by omega⟩))
    (fun z : ZMod k ↦ 1 ≤ z.val ∧ z.val ≤ (k - 1) / 2)).trans card_val_in_halfRange

/-- For `[NeZero k]` and `2 ≤ n`, every vertex `x : Fin (n - 1) → ZMod k` has out-degree
`(k - 1) / 2` in `diffRangeSubgraph k n`. -/
theorem outDegree_diffRangeSubgraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (x : Fin (n - 1) → ZMod k) :
    (diffRangeSubgraph k n).outDegree x = (k - 1) / 2 := by
  have hn1 : 1 ≤ n := by omega
  rw [diffRangeSubgraph_def, outDegree_wordSubdigraph hn]
  have hpred : ∀ t : ZMod k,
      IsDiffInHalfRange (snocWord x t) ↔
        1 ≤ (t - x ⟨0, by omega⟩).val ∧ (t - x ⟨0, by omega⟩).val ≤ (k - 1) / 2 := by
    intro t
    rw [isDiffInHalfRange_iff_of_one_le hn1, snocWord_last hn1,
      snocWord_mk_of_lt x t 0 (by omega)]
  simp_rw [hpred]
  exact (card_filter_equiv (Equiv.subRight (x ⟨0, by omega⟩))
    (fun z : ZMod k ↦ 1 ≤ z.val ∧ z.val ≤ (k - 1) / 2)).trans card_val_in_halfRange

/-- For `[NeZero k]` and `2 ≤ n`, `diffRangeSubgraph k n` is degree-balanced. -/
theorem isBalanced_diffRangeSubgraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    (diffRangeSubgraph k n).IsBalanced := fun v ↦ by
  rw [inDegree_diffRangeSubgraph hn, outDegree_diffRangeSubgraph hn]

/-- For `[NeZero k]` and `2 ≤ n`, the number of directed arcs in `diffRangeSubgraph k n` is
`k ^ (n - 1) * ((k - 1) / 2)`. -/
theorem arcCount_diffRangeSubgraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    (diffRangeSubgraph k n).arcCount = k ^ (n - 1) * ((k - 1) / 2) := by
  rw [← Digraph.sum_outDegree_eq_arcCount]
  simp_rw [outDegree_diffRangeSubgraph hn]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    smul_eq_mul]

/-- For `2 ≤ n` and `3 ≤ k`, `diffRangeSubgraph k n` is an antisymmetric subdigraph of
`zmodDeBruijnDigraph k (n - 1)`. -/
theorem isAntisymmetricSubgraph_diffRangeSubgraph {k n : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    IsAntisymmetricSubgraph k (n - 1) (diffRangeSubgraph k n) := by
  have : NeZero k := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  rw [diffRangeSubgraph_def, isAntisymmetricSubgraph_wordSubdigraph_iff (by omega) hn]
  intro u hu hrev
  rw [isDiffInHalfRange_iff_of_one_le hn1] at hu hrev
  rw [reverseWord_apply_mk u (n - 1) (by omega), reverseWord_apply_mk u 0 hn1] at hrev
  have hsub : u ⟨n - 1 - (n - 1), by omega⟩ - u ⟨n - 1 - 0, by omega⟩ =
      -(u ⟨n - 1, by omega⟩ - u ⟨0, hn1⟩) := by
    have h0 : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, hn1⟩ := by ext; dsimp; omega
    rw [h0, neg_sub]; rfl
  rw [hsub] at hrev
  exact not_neg_val_in_halfRange hu.1 hu.2 hrev

/-- For `2 ≤ n` and `5 ≤ k`, `diffRangeSubgraph k n` is strongly connected. -/
theorem isStronglyConnected_diffRangeSubgraph {k n : ℕ} (hn : 2 ≤ n) (hk : 5 ≤ k) :
    (diffRangeSubgraph k n).IsStronglyConnected := by
  have : NeZero k := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  refine isStronglyConnected_of_update_last_add_one hn
    (diffRangeSubgraph_le_zmodDeBruijnDigraph k n)
    (fun v ↦ by rw [outDegree_diffRangeSubgraph hn]; omega)
    fun v ↦ ?_
  let b := v ⟨n - 2, by omega⟩
  have h₁ : IsDiffInHalfRange (consWord (b - 1) v) := by
    rw [isDiffInHalfRange_iff_of_one_le hn1, consWord_mk_zero (by omega : 0 < n)]
    have hlast : consWord (b - 1) v ⟨n - 1, by omega⟩ = b := by
      simpa only [show n - 2 + 1 = n - 1 by omega] using
        consWord_mk_succ (b - 1) v (n - 2) (by omega)
    have hdiff : b - (b - 1) = ((1 : ℕ) : ZMod k) := by push_cast; ring
    rw [hlast, hdiff, ZMod.val_natCast_of_lt (by omega : 1 < k)]
    omega
  have h₂ : IsDiffInHalfRange (snocWord (wordPrefix (consWord (b - 1) v)) (b + 1)) := by
    rw [isDiffInHalfRange_iff_of_one_le hn1, snocWord_last hn1,
      snocWord_mk_of_lt _ _ 0 (by omega), wordPrefix_apply, consWord_mk_zero (by omega : 0 < n)]
    have hdiff : (b + 1) - (b - 1) = ((2 : ℕ) : ZMod k) := by push_cast; ring
    rw [hdiff, ZMod.val_natCast_of_lt (by omega : 2 < k)]
    omega
  exact reflTransGen_update_last_of_common_pred hn (isBalanced_diffRangeSubgraph hn) h₁ h₂

/-- For `2 ≤ n` and `5 ≤ k`, `diffRangeSubgraph k n` is active-connected. -/
theorem isActiveConnected_diffRangeSubgraph {k n : ℕ} (hn : 2 ≤ n) (hk : 5 ≤ k) :
    IsActiveConnected (diffRangeSubgraph k n) := by
  have : NeZero k := ⟨by omega⟩
  refine isActiveConnected_of_isStronglyConnected
    (isStronglyConnected_diffRangeSubgraph hn hk) fun v ↦ ?_
  have hout : 0 < (diffRangeSubgraph k n).outDegree v := by
    rw [outDegree_diffRangeSubgraph hn]; omega
  obtain ⟨w, hvw⟩ := Digraph.outDegree_pos_iff.mp hout
  exact Digraph.IsActive.of_adj_left hvw

/-- For `[NeZero k]`, `2 ≤ n`, and `5 ≤ k`, `diffRangeSubgraph k n` is an Eulerian digraph. -/
theorem isEulerianDigraph_diffRangeSubgraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (hk : 5 ≤ k) :
    IsEulerianDigraph (diffRangeSubgraph k n) :=
  isEulerianDigraph_iff.mpr
    ⟨isActiveConnected_diffRangeSubgraph hn hk, isBalanced_diffRangeSubgraph hn⟩

/-- For `[NeZero k]`, `2 ≤ n`, and `5 ≤ k`, `diffRangeSubgraph k n` is an antisymmetric Eulerian
subdigraph of `zmodDeBruijnDigraph k (n - 1)` containing `k ^ (n - 1) * ((k - 1) / 2)` arcs. -/
theorem diffRangeSubgraph_eulerian {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (hk : 5 ≤ k) :
    IsAntisymmetricSubgraph k (n - 1) (diffRangeSubgraph k n) ∧
      IsEulerianDigraph (diffRangeSubgraph k n) ∧
      (diffRangeSubgraph k n).arcCount = k ^ (n - 1) * ((k - 1) / 2) :=
  ⟨isAntisymmetricSubgraph_diffRangeSubgraph hn (by omega),
    isEulerianDigraph_diffRangeSubgraph hn hk,
    arcCount_diffRangeSubgraph hn⟩

/-- For `2 ≤ n` and `5 ≤ k`, there exists a `k`-ary orientable sequence `S` of order `n` and
period `k ^ (n - 1) * ((k - 1) / 2)` whose edge-subgraph is `diffRangeSubgraph k n`. -/
theorem exists_isOrientableSequence_and_edgeSubgraph_diffRange {k n : ℕ} (hn : 2 ≤ n)
    (hk : 5 ≤ k) :
    ∃ S : ℤ → ZMod k,
      IsOrientableSequence k n (k ^ (n - 1) * ((k - 1) / 2)) S ∧
        edgeSubgraph n S = diffRangeSubgraph k n := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨hanti, hEul, harc⟩ := diffRangeSubgraph_eulerian hn hk
  exact exists_isOrientableSequence_of_isAntisymmetricSubgraph_of_isEulerianDigraph
    hanti hEul harc

/-- For `2 ≤ n` and `5 ≤ k`, there exists a `k`-ary orientable sequence of order `n` with period
`k ^ (n - 1) * ((k - 1) / 2)`. -/
theorem exists_isOrientableSequence_diffRange {k n : ℕ} (hn : 2 ≤ n) (hk : 5 ≤ k) :
    ∃ S : ℤ → ZMod k, IsOrientableSequence k n (k ^ (n - 1) * ((k - 1) / 2)) S :=
  let ⟨S, hS, _⟩ := exists_isOrientableSequence_and_edgeSubgraph_diffRange hn hk
  ⟨S, hS⟩

end DiffRangeSubgraph

end Papers.arxiv_2507_02526
