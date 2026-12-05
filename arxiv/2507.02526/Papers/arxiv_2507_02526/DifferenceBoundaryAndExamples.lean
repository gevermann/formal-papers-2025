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
# Boundary Behavior of $A_k(n)$ and Explicit Period-50 Witness

Sharpness of the `5 ≤ k` connectivity hypothesis in Theorem 4.4 together with the explicit
$5$-ary order-$3$ orientable sequence of period $50$ from Example 4.7 (`arXiv:2507.02526v1`,
Chris J. Mitchell and Peter R. Wild, *New orientable sequences*, Lean with standard axioms):

1. **Boundary order $n = 2$ and disconnection for $k \in \{3, 4\}, n \ge 3$**:
   at $n = 2$, $A_k(2)$ is a single directed $k$-cycle and is strongly connected and Eulerian for
   every $k \ge 3$ (`isStronglyConnected_diffRangeSubgraph_two`,
   `isEulerianDigraph_diffRangeSubgraph_two`, with concrete witnesses at $k = 3, 4$), whereas for
   every $n \ge 3$ and $k \in \{3, 4\}$, $A_k(n)$ fails to be strongly connected, active-connected,
   or Eulerian (`not_isStronglyConnected_diffRangeSubgraph_of_le_four`,
   `not_isActiveConnected_diffRangeSubgraph_of_le_four`,
   `not_isEulerianDigraph_diffRangeSubgraph_of_le_four`), with concrete witnesses at $n = 3$,
   $k \in \{3, 4\}$.
2. **Explicit $5$-ary order-$3$ witness of period $50$ (`example47Seq`) and Table 2**:
   the $50$-symbol periodic sequence over `ZMod 5` whose $50$ sliding $3$-tuples exhaust all arcs
   of $A_5(3)$ (`isOrientableSequence_example47Seq`), together with explicit enumeration and
   verification of all $50$ triples in Table 2 (`table2Triples`, `table2_verified`,
   `mem_table2Triples_iff_adj`).

## Main declarations

- `isStronglyConnected_diffRangeSubgraph_two`, `isEulerianDigraph_diffRangeSubgraph_two`,
  `isEulerianDigraph_diffRangeSubgraph_three_two`, `isEulerianDigraph_diffRangeSubgraph_four_two`
- `not_isStronglyConnected_diffRangeSubgraph_of_le_four`,
  `not_isActiveConnected_diffRangeSubgraph_of_le_four`,
  `not_isEulerianDigraph_diffRangeSubgraph_of_le_four`
- `not_isActiveConnected_diffRangeSubgraph_three_three`,
  `not_isEulerianDigraph_diffRangeSubgraph_three_three`,
  `not_isActiveConnected_diffRangeSubgraph_four_three`,
  `not_isEulerianDigraph_diffRangeSubgraph_four_three`
- `example47Period`, `example47Seq`, `isWindowSequence_example47Seq`,
  `edgeSubgraph_example47Seq`, `isOrientableSequence_example47Seq`
- `table2Triples`, `table2_verified`, `mem_table2Triples_iff_adj`

## Source correspondence

Formalizes Remark 4.5, Example 4.7, and Table 2 in Section 4.1
(`\label{theorem:A_n(k)_Eulerian}`, lines 1014–1056) of `arXiv:2507.02526`
(`Orientable_tuple_construction_250703_w_bbl.tex`, `arXiv:2507.02526v1`).

## Formalization notes

See `Papers/arxiv_2507_02526/README.md` (`## Formalization Notes`) for Remark 4.5 (line 1015).
At boundary order $n = 2$ under the standing bounds $n \ge 2$ and $k \ge 3$ of
`\label{definition:A_n(k)}`,
$A_k(2)$ is a directed $k$-cycle and is strongly connected and Eulerian for all $k \ge 3$
(`isEulerianDigraph_diffRangeSubgraph_three_two`, `isEulerianDigraph_diffRangeSubgraph_four_two`),
while disconnection holds for every $n \ge 3$ and $k \in \{3, 4\}$
(`not_isActiveConnected_diffRangeSubgraph_of_le_four`).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2507_02526

/-! ### 1. Boundary Behavior for $k \in \{3, 4\}$ and $n = 2$ -/

section BoundaryBehavior

/-- At the boundary order `n = 2`, `diffRangeSubgraph k 2` is strongly connected for every
`3 ≤ k` because `x ↦ x + 1` steps around a single directed `k`-cycle on `Fin 1 → ZMod k`. -/
theorem isStronglyConnected_diffRangeSubgraph_two {k : ℕ} (hk : 3 ≤ k) :
    (diffRangeSubgraph k 2).IsStronglyConnected := by
  have : NeZero k := ⟨by omega⟩
  refine isStronglyConnected_of_update_last_add_one (by decide : 2 ≤ 2)
    (diffRangeSubgraph_le_zmodDeBruijnDigraph k 2)
    (fun v ↦ by rw [outDegree_diffRangeSubgraph (by decide)]; omega)
    fun v ↦ ReflTransGen.single ?_
  rw [diffRangeSubgraph_adj]
  refine ⟨snocWord v (v ⟨0, by decide⟩ + 1), ?_, wordPrefix_snocWord v _, ?_⟩
  · rw [isDiffInHalfRange_iff_of_one_le (by decide), snocWord_last (by decide),
      snocWord_mk_of_lt v _ 0 (by decide)]
    have hdiff : v ⟨0, by decide⟩ + 1 - v ⟨0, by decide⟩ = ((1 : ℕ) : ZMod k) := by
      push_cast; ring
    rw [hdiff, ZMod.val_natCast_of_lt (by omega : 1 < k)]
    omega
  · ext ⟨j, hj⟩
    obtain rfl : j = 0 := by omega
    rw [Function.update_self, wordSuffix_apply]
    exact snocWord_last (by decide : 1 ≤ 2) v _

/-- At the boundary order `n = 2`, `diffRangeSubgraph k 2` is Eulerian for every `3 ≤ k`. -/
theorem isEulerianDigraph_diffRangeSubgraph_two {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    IsEulerianDigraph (diffRangeSubgraph k 2) := by
  refine isEulerianDigraph_iff.mpr ⟨?_, isBalanced_diffRangeSubgraph (by decide)⟩
  refine isActiveConnected_of_isStronglyConnected
    (isStronglyConnected_diffRangeSubgraph_two hk) fun v ↦ ?_
  have hout : 0 < (diffRangeSubgraph k 2).outDegree v := by
    rw [outDegree_diffRangeSubgraph (by decide)]; omega
  obtain ⟨w, hvw⟩ := Digraph.outDegree_pos_iff.mp hout
  exact Digraph.IsActive.of_adj_left hvw

/-- Concrete boundary witness at `k = 3, n = 2`: `diffRangeSubgraph 3 2` is Eulerian
(a single directed `3`-cycle on `Fin 1 → ZMod 3`). -/
theorem isEulerianDigraph_diffRangeSubgraph_three_two :
    IsEulerianDigraph (diffRangeSubgraph 3 2) :=
  isEulerianDigraph_diffRangeSubgraph_two (by decide)

/-- Concrete boundary witness at `k = 4, n = 2`: `diffRangeSubgraph 4 2` is Eulerian
(a single directed `4`-cycle on `Fin 1 → ZMod 4`). -/
theorem isEulerianDigraph_diffRangeSubgraph_four_two :
    IsEulerianDigraph (diffRangeSubgraph 4 2) :=
  isEulerianDigraph_diffRangeSubgraph_two (by decide)

private lemma not_reflTransGen_zero_update_two_of_le_four {k n : ℕ} (hn : 3 ≤ n)
    (hk₃ : 3 ≤ k) (hk₄ : k ≤ 4) :
    ¬ ReflTransGen (diffRangeSubgraph k n).Adj 0
        (Function.update (0 : Fin (n - 1) → ZMod k) ⟨1, by omega⟩ 2) := by
  have : NeZero k := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  let d : ℕ := n - 1
  have hd : 2 ≤ d := by omega
  let cyc (r : ℕ) : Fin d → ZMod k := fun i ↦ (((r + i.1) / d : ℕ) : ZMod k)
  have hcyc_zero : cyc 0 = 0 := by
    ext ⟨i, hi⟩
    simp only [cyc, zero_add, Nat.div_eq_of_lt hi, Nat.cast_zero, Pi.zero_apply]
  have hstep : ∀ (r : ℕ) {y : Fin d → ZMod k},
      (diffRangeSubgraph k n).Adj (cyc r) y → y = cyc (r + 1) := by
    rintro r y ⟨u, hu, hpre, rfl⟩
    rw [isDiffInHalfRange_iff_of_one_le hn1] at hu
    have hhalf : (k - 1) / 2 = 1 := by omega
    have hval1 : (u ⟨n - 1, by omega⟩ - u ⟨0, hn1⟩).val = 1 := by omega
    have hdiff : u ⟨n - 1, by omega⟩ - u ⟨0, hn1⟩ = 1 := by
      rw [← ZMod.natCast_zmod_val (u ⟨n - 1, by omega⟩ - u ⟨0, hn1⟩), hval1, Nat.cast_one]
    have hu0 : u ⟨0, hn1⟩ = cyc r ⟨0, by omega⟩ := by
      simpa only [wordPrefix_apply] using (congrFun hpre ⟨0, by omega⟩)
    have hulast : u ⟨n - 1, by omega⟩ = cyc r ⟨0, by omega⟩ + 1 := by
      rw [← hu0, ← hdiff, add_sub_cancel]
    ext ⟨j, hj⟩
    rw [wordSuffix_apply]
    by_cases hlt : j + 1 < d
    · have hpre_j := congrFun hpre ⟨j + 1, hlt⟩
      rw [wordPrefix_apply] at hpre_j
      rw [hpre_j]
      simp only [cyc, show r + (j + 1) = r + 1 + j by omega]
    · obtain rfl : j = d - 1 := by omega
      have hidx : (⟨d - 1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
      rw [hidx, hulast]
      have hdiv : (r + 1 + (d - 1)) / d = r / d + 1 := by
        rw [show r + 1 + (d - 1) = r + d by omega, Nat.add_div_right r (by omega : 0 < d)]
      simp only [cyc, add_zero, hdiv, Nat.cast_add, Nat.cast_one]
  have hreach_mem : ∀ {v : Fin d → ZMod k},
      ReflTransGen (diffRangeSubgraph k n).Adj 0 v → ∃ r : ℕ, v = cyc r := by
    intro v hv
    induction hv with
    | refl => exact ⟨0, hcyc_zero.symm⟩
    | tail _ hadj ih =>
      obtain ⟨r, rfl⟩ := ih
      exact ⟨r + 1, hstep r hadj⟩
  intro hcontra
  obtain ⟨r, hr⟩ := hreach_mem hcontra
  let w := Function.update (0 : Fin d → ZMod k) ⟨1, by omega⟩ 2
  have hw0 : w ⟨0, by omega⟩ = 0 := by
    dsimp only [w]
    rw [Function.update_of_ne (fun h ↦ by have := Fin.mk.inj h; omega)]
    rfl
  have hw1 : w ⟨1, by omega⟩ = 2 := by
    dsimp only [w]
    rw [Function.update_self]
  have hdiff_w : w ⟨1, by omega⟩ - w ⟨0, by omega⟩ = ((2 : ℕ) : ZMod k) := by
    rw [hw1, hw0, sub_zero]; norm_cast
  have hle₁ : r / d ≤ (r + 1) / d := Nat.div_le_div_right (by omega)
  have hle₂ : (r + 1) / d ≤ r / d + 1 := by
    calc (r + 1) / d ≤ (r + d) / d := Nat.div_le_div_right (by omega)
      _ = r / d + 1 := Nat.add_div_right r (by omega)
  have hcases : (r + 1) / d = r / d ∨ (r + 1) / d = r / d + 1 := by omega
  have hdiff_cyc : cyc r ⟨1, by omega⟩ - cyc r ⟨0, by omega⟩ = 0 ∨
      cyc r ⟨1, by omega⟩ - cyc r ⟨0, by omega⟩ = 1 := by
    simp only [cyc, add_zero]
    rcases hcases with h0 | h1
    · left; rw [h0, sub_self]
    · right; rw [h1, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  rw [← hr, hdiff_w] at hdiff_cyc
  rcases hdiff_cyc with h20 | h21
  · have hval := congrArg ZMod.val h20
    rw [ZMod.val_natCast_of_lt (by omega : 2 < k), ZMod.val_zero] at hval
    omega
  · have h1_eq : (1 : ZMod k) = ((1 : ℕ) : ZMod k) := Nat.cast_one.symm
    have hval := congrArg ZMod.val (h21.trans h1_eq)
    rw [ZMod.val_natCast_of_lt (by omega : 2 < k), ZMod.val_natCast_of_lt (by omega : 1 < k)]
      at hval
    omega

/-- Sharpness of `5 ≤ k`: for `3 ≤ n` and `k ∈ {3, 4}`, `diffRangeSubgraph k n` is not strongly
connected. -/
theorem not_isStronglyConnected_diffRangeSubgraph_of_le_four {k n : ℕ} (hn : 3 ≤ n)
    (hk₃ : 3 ≤ k) (hk₄ : k ≤ 4) :
    ¬ (diffRangeSubgraph k n).IsStronglyConnected := fun hsc ↦
  not_reflTransGen_zero_update_two_of_le_four hn hk₃ hk₄ (hsc.reflTransGen 0 _)

/-- Sharpness of `5 ≤ k`: for `3 ≤ n` and `k ∈ {3, 4}`, `diffRangeSubgraph k n` is not
active-connected. -/
theorem not_isActiveConnected_diffRangeSubgraph_of_le_four {k n : ℕ} (hn : 3 ≤ n)
    (hk₃ : 3 ≤ k) (hk₄ : k ≤ 4) :
    ¬ IsActiveConnected (diffRangeSubgraph k n) := by
  have : NeZero k := ⟨by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hbal := isBalanced_diffRangeSubgraph (k := k) hn2
  have hact : ∀ v : Fin (n - 1) → ZMod k, (diffRangeSubgraph k n).IsActive v := fun v ↦ by
    rw [isActive_iff_inDegree_pos_of_isBalanced hbal, inDegree_diffRangeSubgraph hn2]
    omega
  intro hconn
  obtain ⟨-, hreach⟩ := isActiveConnected_iff.mp hconn
  have hr := hbal.reflTransGen_iff_reachable.mpr
    (hreach 0 (Function.update 0 ⟨1, by omega⟩ 2) (hact 0) (hact _))
  exact not_reflTransGen_zero_update_two_of_le_four hn hk₃ hk₄ hr

/-- Sharpness of `5 ≤ k`: for `3 ≤ n` and `k ∈ {3, 4}`, `diffRangeSubgraph k n` is not an
Eulerian digraph. -/
theorem not_isEulerianDigraph_diffRangeSubgraph_of_le_four {k n : ℕ} [NeZero k] (hn : 3 ≤ n)
    (hk₃ : 3 ≤ k) (hk₄ : k ≤ 4) :
    ¬ IsEulerianDigraph (diffRangeSubgraph k n) :=
  fun hEul ↦ not_isActiveConnected_diffRangeSubgraph_of_le_four hn hk₃ hk₄ hEul.isActiveConnected

/-- Concrete sharpness witness at `k = 3, n = 3`: `diffRangeSubgraph 3 3` is not active-connected
(`(0, 0)` and `(0, 2)` lie in disconnected directed cycles of lengths `6` and `3`). -/
theorem not_isActiveConnected_diffRangeSubgraph_three_three :
    ¬ IsActiveConnected (diffRangeSubgraph 3 3) :=
  not_isActiveConnected_diffRangeSubgraph_of_le_four (by decide) (by decide) (by decide)

/-- Concrete sharpness witness at `k = 3, n = 3`: `diffRangeSubgraph 3 3` is not Eulerian. -/
theorem not_isEulerianDigraph_diffRangeSubgraph_three_three :
    ¬ IsEulerianDigraph (diffRangeSubgraph 3 3) :=
  not_isEulerianDigraph_diffRangeSubgraph_of_le_four (by decide) (by decide) (by decide)

/-- Concrete sharpness witness at `k = 4, n = 3`: `diffRangeSubgraph 4 3` is not active-connected.
-/
theorem not_isActiveConnected_diffRangeSubgraph_four_three :
    ¬ IsActiveConnected (diffRangeSubgraph 4 3) :=
  not_isActiveConnected_diffRangeSubgraph_of_le_four (by decide) (by decide) (by decide)

/-- Concrete sharpness witness at `k = 4, n = 3`: `diffRangeSubgraph 4 3` is not Eulerian. -/
theorem not_isEulerianDigraph_diffRangeSubgraph_four_three :
    ¬ IsEulerianDigraph (diffRangeSubgraph 4 3) :=
  not_isEulerianDigraph_diffRangeSubgraph_of_le_four (by decide) (by decide) (by decide)

end BoundaryBehavior

/-! ### 2. Explicit $5$-ary Orientable Sequence of Order $3$ and Period $50$ -/

section Example47

/-- Single-period list of `50` symbols over `ZMod 5` whose `50` cyclic `3`-tuples exhaust all
arcs of `diffRangeSubgraph 5 3`. -/
def example47Period : List (ZMod 5) :=
  [0, 0, 1, 2, 3, 4, 0, 1, 1, 2,
   2, 3, 3, 4, 4, 0, 0, 2, 1, 3,
   2, 4, 3, 0, 4, 2, 1, 4, 3, 1,
   0, 3, 1, 4, 2, 0, 3, 2, 0, 4,
   1, 0, 2, 2, 4, 4, 1, 1, 3, 3]

@[simp] theorem length_example47Period : example47Period.length = 50 := rfl

/-- Explicit `50`-periodic `5`-ary sequence `S : ℤ → ZMod 5` of order `3` generated by repeating
`example47Period`. -/
def example47Seq (i : ℤ) : ZMod 5 :=
  example47Period[(i % 50).natAbs]'(by rw [length_example47Period]; omega)

lemma example47Seq_def (i : ℤ) :
    example47Seq i =
      example47Period[(i % 50).natAbs]'(by rw [length_example47Period]; omega) := rfl

/-- `example47Seq` is periodic with period `50`. -/
theorem periodic_example47Seq : Periodic example47Seq 50 := fun i ↦ by
  simp only [example47Seq_def, Int.add_emod_right]

private lemma nodup_triples_example47Seq :
    ((List.finRange 50).map fun r : Fin 50 ↦
      (example47Seq r.1, example47Seq (r.1 + 1), example47Seq (r.1 + 2))).Nodup := by
  decide

private lemma all_isDiffInHalfRange_example47Seq :
    ((List.finRange 50).all fun r : Fin 50 ↦
      decide (1 ≤ (example47Seq (r.1 + 2) - example47Seq r.1).val ∧
        (example47Seq (r.1 + 2) - example47Seq r.1).val ≤ 2)) = true := by
  decide

/-- `example47Seq` is a `5`-ary `3`-window sequence of period `50`. -/
theorem isWindowSequence_example47Seq : IsWindowSequence 5 3 50 example47Seq := by
  refine isWindowSequence_iff.mpr
    ⟨by decide, by decide, by decide, periodic_example47Seq, fun i j hij ↦ ?_⟩
  have hinj : Injective (fun r : Fin 50 ↦
      (example47Seq r.1, example47Seq (r.1 + 1), example47Seq (r.1 + 2))) := by
    intro r₁ r₂ heq
    exact (List.nodup_map_iff_inj_on (List.nodup_finRange 50)).mp nodup_triples_example47Seq
      r₁ (List.mem_finRange r₁) r₂ (List.mem_finRange r₂) heq
  let ri : Fin 50 := ⟨(i % 50).natAbs, by omega⟩
  let rj : Fin 50 := ⟨(j % 50).natAbs, by omega⟩
  have hri_cast : (ri.1 : ℤ) = i % 50 :=
    Int.natAbs_of_nonneg (Int.emod_nonneg i (by decide))
  have hrj_cast : (rj.1 : ℤ) = j % 50 :=
    Int.natAbs_of_nonneg (Int.emod_nonneg j (by decide))
  have hwi : seqWindow 3 example47Seq ri.1 = seqWindow 3 example47Seq i :=
    seqWindow_eq_of_modEq periodic_example47Seq 3 (hri_cast ▸ Int.mod_modEq i 50)
  have hwj : seqWindow 3 example47Seq rj.1 = seqWindow 3 example47Seq j :=
    seqWindow_eq_of_modEq periodic_example47Seq 3 (hrj_cast ▸ Int.mod_modEq j 50)
  have hw_eq : seqWindow 3 example47Seq ri.1 = seqWindow 3 example47Seq rj.1 :=
    hwi.trans (hij.trans hwj.symm)
  have h0 : example47Seq ri.1 = example47Seq rj.1 := by
    simpa only [seqWindow_apply, Fin.val_zero, Nat.cast_zero, add_zero] using congrFun hw_eq 0
  have h1 : example47Seq (ri.1 + 1) = example47Seq (rj.1 + 1) := by
    simpa only [seqWindow_apply, Fin.val_one, Nat.cast_one] using congrFun hw_eq 1
  have h2 : example47Seq (ri.1 + 2) = example47Seq (rj.1 + 2) := by
    simpa only [seqWindow_apply, Fin.val_two, Nat.cast_ofNat] using congrFun hw_eq 2
  have hrij : ri = rj := hinj (Prod.ext h0 (Prod.ext h1 h2))
  change i % 50 = j % 50
  rw [← hri_cast, ← hrj_cast, congrArg (fun r : Fin 50 ↦ (r.1 : ℤ)) hrij]

/-- The edge-subgraph `edgeSubgraph 3 example47Seq` coincides with `diffRangeSubgraph 5 3`. -/
theorem edgeSubgraph_example47Seq :
    edgeSubgraph 3 example47Seq = diffRangeSubgraph 5 3 := by
  have hle : edgeSubgraph 3 example47Seq ≤ diffRangeSubgraph 5 3 := by
    rw [edgeSubgraph_eq_wordSubdigraph_lt_period (by decide : 1 ≤ 50) periodic_example47Seq,
      diffRangeSubgraph_def]
    refine wordSubdigraph_mono fun u ⟨r, hr, hu⟩ ↦ ?_
    subst hu
    have hmem := (List.all_eq_true.mp all_isDiffInHalfRange_example47Seq)
      ⟨r, hr⟩ (List.mem_finRange ⟨r, hr⟩)
    rw [decide_eq_true_iff] at hmem
    rw [isDiffInHalfRange_iff_of_one_le (by decide)]
    change 1 ≤ (seqWindow 3 example47Seq (r : ℤ) ⟨2, by decide⟩ -
        seqWindow 3 example47Seq (r : ℤ) ⟨0, by decide⟩).val ∧
      (seqWindow 3 example47Seq (r : ℤ) ⟨2, by decide⟩ -
        seqWindow 3 example47Seq (r : ℤ) ⟨0, by decide⟩).val ≤ 2
    simpa only [seqWindow_apply, Fin.val_mk, Nat.cast_zero, add_zero, Nat.cast_ofNat] using hmem
  refine eq_of_le_of_arcCount_eq hle ?_
  rw [isWindowSequence_example47Seq.arcCount_edgeSubgraph,
    arcCount_diffRangeSubgraph (by decide : 2 ≤ 3)]
  rfl

/-- `example47Seq` is a `5`-ary orientable sequence of order `3` and period `50` whose
edge-subgraph is `diffRangeSubgraph 5 3`. -/
theorem isOrientableSequence_example47Seq :
    IsOrientableSequence 5 3 50 example47Seq ∧
      edgeSubgraph 3 example47Seq = diffRangeSubgraph 5 3 := by
  refine ⟨?_, edgeSubgraph_example47Seq⟩
  rw [isOrientableSequence_iff_isAntisymmetricSubgraph isWindowSequence_example47Seq,
    edgeSubgraph_example47Seq]
  exact isAntisymmetricSubgraph_diffRangeSubgraph (by decide) (by decide)

/-- Explicit `50`-element enumeration of the `5`-ary `3`-tuples in `A_5(3)` from Table 2. -/
def table2Triples : List (Fin 3 → ZMod 5) :=
  [![0, 0, 1], ![0, 0, 2], ![1, 0, 2], ![1, 0, 3], ![2, 0, 3],
   ![2, 0, 4], ![3, 0, 4], ![3, 0, 0], ![4, 0, 0], ![4, 0, 1],
   ![0, 1, 1], ![0, 1, 2], ![1, 1, 2], ![1, 1, 3], ![2, 1, 3],
   ![2, 1, 4], ![3, 1, 4], ![3, 1, 0], ![4, 1, 0], ![4, 1, 1],
   ![0, 2, 1], ![0, 2, 2], ![1, 2, 2], ![1, 2, 3], ![2, 2, 3],
   ![2, 2, 4], ![3, 2, 4], ![3, 2, 0], ![4, 2, 0], ![4, 2, 1],
   ![0, 3, 1], ![0, 3, 2], ![1, 3, 2], ![1, 3, 3], ![2, 3, 3],
   ![2, 3, 4], ![3, 3, 4], ![3, 3, 0], ![4, 3, 0], ![4, 3, 1],
   ![0, 4, 1], ![0, 4, 2], ![1, 4, 2], ![1, 4, 3], ![2, 4, 3],
   ![2, 4, 4], ![3, 4, 4], ![3, 4, 0], ![4, 4, 0], ![4, 4, 1]]

/-- Machine-checked verification of Table 2: `table2Triples` has length `50`, is duplicate-free,
and coincides with `{u : Fin 3 → ZMod 5 | IsDiffInHalfRange u}`. -/
theorem table2_verified :
    table2Triples.length = 50 ∧ table2Triples.Nodup ∧
      ∀ u : Fin 3 → ZMod 5, u ∈ table2Triples ↔ IsDiffInHalfRange u := by
  have hall : (List.finRange 5).all (fun a : Fin 5 ↦
      (List.finRange 5).all (fun b : Fin 5 ↦
        (List.finRange 5).all (fun c : Fin 5 ↦
          decide (![(a.1 : ZMod 5), (b.1 : ZMod 5), (c.1 : ZMod 5)] ∈ table2Triples ↔
            IsDiffInHalfRange ![(a.1 : ZMod 5), (b.1 : ZMod 5), (c.1 : ZMod 5)])))) = true := by
    decide
  refine ⟨by decide, by decide, fun u ↦ ?_⟩
  let a : Fin 5 := ⟨(u 0).val, (u 0).val_lt⟩
  let b : Fin 5 := ⟨(u 1).val, (u 1).val_lt⟩
  let c : Fin 5 := ⟨(u 2).val, (u 2).val_lt⟩
  have hu : ![(a.1 : ZMod 5), (b.1 : ZMod 5), (c.1 : ZMod 5)] = u := by
    ext ⟨i, hi⟩
    rcases i with _ | _ | _ | i
    · simp [a]
    · simp [b]
    · simp [c]
    · omega
  have ha := (List.all_eq_true.mp hall) a (List.mem_finRange a)
  have hb := (List.all_eq_true.mp ha) b (List.mem_finRange b)
  have hc := (List.all_eq_true.mp hb) c (List.mem_finRange c)
  rw [← hu]
  exact decide_eq_true_eq.mp hc

/-- Membership in `table2Triples` coincides with directed adjacency `(wordPrefix u, wordSuffix u)`
in `diffRangeSubgraph 5 3`. -/
theorem mem_table2Triples_iff_adj (u : Fin 3 → ZMod 5) :
    u ∈ table2Triples ↔ (diffRangeSubgraph 5 3).Adj (wordPrefix u) (wordSuffix u) := by
  rw [table2_verified.2.2 u, diffRangeSubgraph_def,
    wordSubdigraph_adj_wordPrefix_wordSuffix_iff (by decide)]

end Example47

end Papers.arxiv_2507_02526
