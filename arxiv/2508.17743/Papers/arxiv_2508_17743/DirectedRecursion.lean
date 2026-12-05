module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangshuai Dong, Tingzeng Wu, HongJian Lai,
   "Hook immanantal equalities for linear combination matrices of (di)graphs and their
   applications", arXiv:2508.17743v1, https://arxiv.org/abs/2508.17743v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17743.PermExpansion
public import Papers.arxiv_2508_17743.DirectedCycles

import Mathlib.Tactic.Ring

/-!
# Directed Hook Immanantal Equalities and Arc-Deletion Recursions

This module formalizes the directed-graph vertex-expansion and arc-deletion recursions for hook
immanantal polynomials $\Phi_k(H(\overrightarrow{G}), x)$ and hook immanants
$d_k(H(\overrightarrow{G}))$ of $H(\overrightarrow{G}) = \beta D^+(\overrightarrow{G}) +
\gamma A(\overrightarrow{G})$ over commutative rings $R$, their $k = 1$ (`Matrix.charpoly`,
`Matrix.det`) and $k = |V|$ (`permanentPoly`, `Matrix.permanent`) boundary collapses, a
`directedCycle 2` non-vacuity witness, and a 3-vertex loopless digraph counterexample over
$\mathbb{R}$ refuting the length $l \ge 3$ cycle restriction.

## Main declarations

- **Linear-combination recursions**: `hookImmanantPoly_digraphLinearCombMatrix_expand_vertex`,
  `hookImmanantPoly_digraphLinearCombMatrix_deleteArc`,
  `hookImmanant_digraphLinearCombMatrix_expand_vertex`, and
  `hookImmanant_digraphLinearCombMatrix_deleteArc`.
- **Boundary collapses ($k = 1$ and $k = |V|$)**: vertex and arc-deletion recursions for
  `Matrix.charpoly`, `permanentPoly`, `Matrix.det`, and `Matrix.permanent` of
  `digraphLinearCombMatrix`.
- **Witnesses and counterexample**: `exists_directedCycle_directedCycle_fin2`,
  `hookImmanantPoly_digraphLinearCombMatrix_deleteArc_witness_fin2`, and
  `not_thm1_3_restrict_length_ge_three`.

## Source correspondence

Corresponds to Section 1 and Section 3 (`\label{thm1.3}`,
`\label{equa4.2}`–`\label{equa4.4}`) of `arXiv:2508.17743v1` under standard
Lean axioms.

## Formalization Notes

In `arXiv:2508.17743v1` Section 3 (lines 634–635), the proof of `\label{thm1.3}` restricts
$S_{\overrightarrow{C}}$ to length $l \ge 3$; for loopless digraphs, directed 2-cycles ($l = 2$)
must be included in `DirectedCycle D`, as proved over $\mathbb{R}$ in
`not_thm1_3_restrict_length_ge_three`. Line 641 writes $k - 1$ and $n - k - 1$ for $k - l$ and
$n - k - l$ (corrected in line 648), and line 358 writes $d_k(H(G))$ for
$d_k(H(\overrightarrow{G}))$.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2508_17743

open Digraph

attribute [local instance] instDecidablePredIsCycle

section Helpers

private theorem neg_one_pow_mul_neg_one_pow_sub_one {R : Type*} [CommRing R] {l : ℕ}
    (hl : 1 ≤ l) : (-1 : R) ^ l * (-1 : R) ^ (l - 1) = -1 := by
  rw [← pow_add, show l + (l - 1) = 2 * (l - 1) + 1 by omega, pow_succ, pow_mul]; simp

private theorem neg_neg_one_pow_eq_pow_sub_one {R : Type*} [CommRing R] {l : ℕ} (hl : 1 ≤ l) :
    -(-1 : R) ^ l = (-1 : R) ^ (l - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hl]
  rw [pow_succ]; ring

private theorem one_le_verts_card {V : Type*} [DecidableEq V] {D : Digraph V}
    (C : DirectedCycle D) : 1 ≤ C.verts.card := by
  have := C.two_le_length; rw [C.card_verts_eq_length]; omega

private theorem c_pow_mul_cycle_sub {R : Type*} [CommRing R] (γ : R) {l : ℕ} (hl : 1 ≤ l)
    (P Q : R[X]) :
    Polynomial.C (γ ^ l) * ((-1 : R[X]) ^ l * P - Q) =
      ((-1 : R[X]) ^ l * Polynomial.C (γ ^ l)) * (P + (-1 : R[X]) ^ (l - 1) * Q) := by
  have hneg := neg_one_pow_mul_neg_one_pow_sub_one (R := R[X]) hl
  calc Polynomial.C (γ ^ l) * ((-1 : R[X]) ^ l * P - Q)
      = Polynomial.C (γ ^ l) *
          ((-1 : R[X]) ^ l * P + ((-1 : R[X]) ^ l * (-1 : R[X]) ^ (l - 1)) * Q) := by
        rw [hneg]; ring
    _ = ((-1 : R[X]) ^ l * Polynomial.C (γ ^ l)) * (P + (-1 : R[X]) ^ (l - 1) * Q) := by ring

private theorem prod_neg_C_digraphLinearCombMatrix_of_adj {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (D : Digraph V) (β γ : R) {c : Equiv.Perm V}
    (hadj : ∀ i ∈ c.support, D.Adj i (c i)) :
    ∏ i ∈ c.support, (-Polynomial.C (digraphLinearCombMatrix D β γ i (c i))) =
      (-1 : R[X]) ^ c.support.card * Polynomial.C (γ ^ c.support.card) := by
  classical
  have hterm : ∀ i ∈ c.support, -Polynomial.C (digraphLinearCombMatrix D β γ i (c i)) =
      (-1 : R[X]) * Polynomial.C γ := fun i hi ↦ by
    rw [digraphLinearCombMatrix_apply_ne D β γ (Equiv.Perm.mem_support.mp hi).symm,
      ite_eq_left_iff.mpr fun hn ↦ (hn (hadj i hi)).elim]; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, mul_pow, ← map_pow]

private theorem prod_neg_C_digraphLinearCombMatrix_of_not_adj {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (D : Digraph V) (β γ : R) {c : Equiv.Perm V}
    (hnadj : ¬ ∀ i ∈ c.support, D.Adj i (c i)) :
    ∏ i ∈ c.support, (-Polynomial.C (digraphLinearCombMatrix D β γ i (c i))) = 0 := by
  classical
  push Not at hnadj; obtain ⟨i, hi, hnot⟩ := hnadj
  refine Finset.prod_eq_zero hi ?_
  rw [digraphLinearCombMatrix_apply_ne D β γ (Equiv.Perm.mem_support.mp hi).symm,
    ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, map_zero, neg_zero]

private theorem neg_one_pow_mul_self_ring {R : Type*} [CommRing R] (n : ℕ) :
    (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

private theorem neg_one_pow_card_mul_eval_zero_sub {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) (S : Finset V) (m : ℤ) :
    (-1 : R) ^ Fintype.card V * (hookImmanantPoly m (principalSubmatrix M S)).eval 0 =
      (-1 : R) ^ S.card * hookImmanant m (principalSubmatrix M S) := by
  have hcard : Fintype.card {w : V // w ∉ S} + S.card = Fintype.card V := by
    have hsum := Fintype.card_congr (Equiv.sumCompl fun w : V ↦ w ∈ S)
    rwa [Fintype.card_sum, Fintype.card_coe, add_comm] at hsum
  rw [eval_zero_hookImmanantPoly, ← hcard, pow_add, mul_comm ((-1 : R) ^ _), mul_assoc,
    ← mul_assoc ((-1 : R) ^ Fintype.card {w : V // w ∉ S}), neg_one_pow_mul_self_ring, one_mul]

private theorem neg_one_pow_card_mul_eval_zero_singleton {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) (v : V) (c : R) (a b : ℤ) :
    (-1 : R) ^ Fintype.card V * (c * ((hookImmanantPoly a (principalSubmatrix M {v})).eval 0 +
        (hookImmanantPoly b (principalSubmatrix M {v})).eval 0)) =
      -(c * (hookImmanant a (principalSubmatrix M {v}) +
        hookImmanant b (principalSubmatrix M {v}))) := by
  have ha := neg_one_pow_card_mul_eval_zero_sub M {v} a
  have hb := neg_one_pow_card_mul_eval_zero_sub M {v} b
  rw [Finset.card_singleton, pow_one] at ha hb
  linear_combination c * ha + c * hb

private theorem neg_one_pow_card_mul_eval_zero_cycleSum {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {R : Type*} [CommRing R] (γ : R) (k : ℤ) (M : Matrix V V R)
    (F : Finset (DirectedCycle D)) :
    (-1 : R) ^ Fintype.card V *
        (∑ C ∈ F, Polynomial.C (γ ^ C.length) *
          ((-1 : R[X]) ^ C.length *
              hookImmanantPoly (k - C.length) (principalSubmatrix M C.verts) -
            hookImmanantPoly k (principalSubmatrix M C.verts))).eval 0 =
      ∑ C ∈ F, γ ^ C.length *
        (hookImmanant (k - C.length) (principalSubmatrix M C.verts) -
          (-1 : R) ^ C.length * hookImmanant k (principalSubmatrix M C.verts)) := by
  rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one]
  have hA := neg_one_pow_card_mul_eval_zero_sub M C.verts (k - C.length)
  have hB := neg_one_pow_card_mul_eval_zero_sub M C.verts k
  have hsq := neg_one_pow_mul_self_ring (R := R) C.length
  rw [C.card_verts_eq_length] at hA hB
  linear_combination γ ^ C.length * (-1 : R) ^ C.length * hA - γ ^ C.length * hB +
    γ ^ C.length * hookImmanant (k - C.length) (principalSubmatrix M C.verts) * hsq

end Helpers

section RecursionsAndSpecializations

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- **Directed vertex-expansion recursion for the hook immanantal polynomial**: expands
`hookImmanantPoly k (digraphLinearCombMatrix D β γ)` along `v` and all directed cycles (length
`≥ 2`) of `D` passing through `v`. -/
theorem hookImmanantPoly_digraphLinearCombMatrix_expand_vertex {D : Digraph V}
    (hloop : D.IsLoopless) (β γ : R) (v : V) (k : ℤ) :
    hookImmanantPoly k (digraphLinearCombMatrix D β γ) =
      (Polynomial.X - Polynomial.C (β * D.outDegree v)) *
        (hookImmanantPoly (k - 1) (principalSubmatrix (digraphLinearCombMatrix D β γ) {v}) +
          hookImmanantPoly k (principalSubmatrix (digraphLinearCombMatrix D β γ) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        Polynomial.C (γ ^ C.length) *
          ((-1 : R[X]) ^ C.length *
              hookImmanantPoly (k - C.length)
                (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts) -
            hookImmanantPoly k (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts)) := by
  have hexp := hookImmanantPoly_principalSubmatrix_expand_vertex
    (digraphLinearCombMatrix D β γ) ∅ (Finset.notMem_empty v) k
  rw [hookImmanantPoly_principalSubmatrix_empty, show insert v (∅ : Finset V) = {v} from rfl,
    digraphLinearCombMatrix_apply_eq hloop β γ v] at hexp
  rw [hexp]; congr 1
  let f : Finset V → ℕ → R[X] := fun S l ↦ Polynomial.C (γ ^ l) *
    ((-1 : R[X]) ^ l *
        hookImmanantPoly (k - l) (principalSubmatrix (digraphLinearCombMatrix D β γ) S) -
      hookImmanantPoly k (principalSubmatrix (digraphLinearCombMatrix D β γ) S))
  have hsub :
      ∑ c ∈ Finset.univ.filter
          (fun c : Equiv.Perm V ↦ c.IsCycle ∧ v ∈ c.support ∧ Disjoint c.support ∅),
          (∏ i ∈ c.support, (-Polynomial.C (digraphLinearCombMatrix D β γ i (c i)))) *
            (hookImmanantPoly (k - c.support.card)
                (principalSubmatrix (digraphLinearCombMatrix D β γ) (∅ ∪ c.support)) +
              (-1 : R[X]) ^ (c.support.card - 1) *
                hookImmanantPoly k
                  (principalSubmatrix (digraphLinearCombMatrix D β γ) (∅ ∪ c.support))) =
        ∑ c ∈ digraphPermCyclesThrough D v, f c.support c.support.card := by
    symm; refine (Finset.sum_congr rfl fun c hc ↦ ?_).trans (Finset.sum_subset ?_ ?_)
    · rw [mem_digraphPermCyclesThrough_iff] at hc
      rw [Finset.empty_union, prod_neg_C_digraphLinearCombMatrix_of_adj D β γ hc.2.2]
      exact c_pow_mul_cycle_sub γ (Nat.one_le_of_lt hc.1.two_le_card_support) _ _
    · intro c hc; rw [mem_digraphPermCyclesThrough_iff] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1, hc.2.1, Finset.disjoint_empty_right _⟩
    · intro c hc hnot; rw [Finset.mem_filter] at hc; rw [mem_digraphPermCyclesThrough_iff] at hnot
      rw [prod_neg_C_digraphLinearCombMatrix_of_not_adj D β γ
        (fun hadj ↦ hnot ⟨hc.2.1, hc.2.2.1, hadj⟩), zero_mul]
  rw [hsub]; exact sum_digraphPermCyclesThrough_eq_sum_directedCycles D v f

/-- **Directed arc-deletion recursion for the hook immanantal polynomial**: relates
`hookImmanantPoly k` on `D` and `D.deleteArc v u` via the `{v}`-minor and all directed cycles of
`D` traversing `(v, u)`. -/
theorem hookImmanantPoly_digraphLinearCombMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    (β γ : R) {v u : V} (harc : D.Adj v u) (k : ℤ) :
    hookImmanantPoly k (digraphLinearCombMatrix D β γ) =
      hookImmanantPoly k (digraphLinearCombMatrix (D.deleteArc v u) β γ) -
        Polynomial.C β *
          (hookImmanantPoly k
              (principalSubmatrix (digraphLinearCombMatrix (D.deleteArc v u) β γ) {v}) +
            hookImmanantPoly (k - 1)
              (principalSubmatrix (digraphLinearCombMatrix (D.deleteArc v u) β γ) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        Polynomial.C (γ ^ C.length) *
          ((-1 : R[X]) ^ C.length *
              hookImmanantPoly (k - C.length)
                (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts) -
            hookImmanantPoly k (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts)) := by
  have hD := hookImmanantPoly_digraphLinearCombMatrix_expand_vertex hloop β γ v k
  have hD' := hookImmanantPoly_digraphLinearCombMatrix_expand_vertex
    (isLoopless_deleteArc hloop v u) β γ v k
  have hdeg : (D.outDegree v : R) = ((D.deleteArc v u).outDegree v : R) + 1 := by
    rw [← Digraph.outDegree_deleteArc_self_add_one harc, Nat.cast_add, Nat.cast_one]
  have hsub_v := principalSubmatrix_digraphLinearCombMatrix_deleteArc D β γ
    (Finset.mem_singleton_self v) (u := u)
  let fD : Finset V → ℕ → R[X] := fun S l ↦ Polynomial.C (γ ^ l) *
    ((-1 : R[X]) ^ l *
        hookImmanantPoly (k - l) (principalSubmatrix (digraphLinearCombMatrix D β γ) S) -
      hookImmanantPoly k (principalSubmatrix (digraphLinearCombMatrix D β γ) S))
  have hsplit := sum_allDirectedCycles_through_eq_deleteArc_add D v u fD
  have hcyc_eq :
      ∑ C ∈ (allDirectedCycles (D.deleteArc v u)).filter (fun C ↦ v ∈ C.verts),
          Polynomial.C (γ ^ C.length) *
            ((-1 : R[X]) ^ C.length * hookImmanantPoly (k - C.length)
                (principalSubmatrix (digraphLinearCombMatrix (D.deleteArc v u) β γ) C.verts) -
              hookImmanantPoly k
                (principalSubmatrix (digraphLinearCombMatrix (D.deleteArc v u) β γ) C.verts)) =
        ∑ C ∈ (allDirectedCycles (D.deleteArc v u)).filter (fun C ↦ v ∈ C.verts),
          fD C.verts C.length :=
    Finset.sum_congr rfl fun C hC ↦ by
      rw [principalSubmatrix_digraphLinearCombMatrix_deleteArc D β γ (Finset.mem_filter.mp hC).2]
  rw [hcyc_eq] at hD'
  change _ = _ + ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u), fD C.verts C.length
  change _ = _ + ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts), fD C.verts C.length
    at hD
  rw [hD, hD', hsplit, hdeg, hsub_v]; simp only [mul_add, mul_one, map_add]; ring

/-- **Directed vertex-expansion recursion for the hook immanant**: expands
`hookImmanant k (digraphLinearCombMatrix D β γ)` along `v` and all directed cycles through `v`. -/
theorem hookImmanant_digraphLinearCombMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (β γ : R) (v : V) (k : ℤ) :
    hookImmanant k (digraphLinearCombMatrix D β γ) =
      β * D.outDegree v *
        (hookImmanant (k - 1) (principalSubmatrix (digraphLinearCombMatrix D β γ) {v}) +
          hookImmanant k (principalSubmatrix (digraphLinearCombMatrix D β γ) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        γ ^ C.length *
          (hookImmanant (k - C.length)
              (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts) -
            (-1 : R) ^ C.length *
              hookImmanant k (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts)) := by
  have hmul := congrArg ((-1 : R) ^ Fintype.card V * Polynomial.eval 0 ·)
    (hookImmanantPoly_digraphLinearCombMatrix_expand_vertex hloop β γ v k)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, zero_sub] at hmul
  rw [eval_zero_hookImmanantPoly, ← mul_assoc, neg_one_pow_mul_self_ring, one_mul, mul_add,
    neg_one_pow_card_mul_eval_zero_singleton, neg_one_pow_card_mul_eval_zero_cycleSum] at hmul
  rw [hmul]; ring

/-- **Directed arc-deletion recursion for the hook immanant**: relates `hookImmanant k` on `D` and
`D.deleteArc v u` via the `{v}`-minor and all directed cycles of `D` traversing `(v, u)`. -/
theorem hookImmanant_digraphLinearCombMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    (β γ : R) {v u : V} (harc : D.Adj v u) (k : ℤ) :
    hookImmanant k (digraphLinearCombMatrix D β γ) =
      hookImmanant k (digraphLinearCombMatrix (D.deleteArc v u) β γ) +
        β *
          (hookImmanant k
              (principalSubmatrix (digraphLinearCombMatrix (D.deleteArc v u) β γ) {v}) +
            hookImmanant (k - 1)
              (principalSubmatrix (digraphLinearCombMatrix (D.deleteArc v u) β γ) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        γ ^ C.length *
          (hookImmanant (k - C.length)
              (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts) -
            (-1 : R) ^ C.length *
              hookImmanant k (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts)) := by
  have hmul := congrArg ((-1 : R) ^ Fintype.card V * Polynomial.eval 0 ·)
    (hookImmanantPoly_digraphLinearCombMatrix_deleteArc hloop β γ harc k)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    at hmul
  rw [eval_zero_hookImmanantPoly, ← mul_assoc, neg_one_pow_mul_self_ring, one_mul, mul_add,
    mul_sub, eval_zero_hookImmanantPoly, ← mul_assoc, neg_one_pow_mul_self_ring, one_mul,
    neg_one_pow_card_mul_eval_zero_singleton, neg_one_pow_card_mul_eval_zero_cycleSum] at hmul
  rw [hmul]; ring

/-- Directed characteristic-polynomial vertex-expansion recursion ($k = 1$). -/
theorem charpoly_digraphLinearCombMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (β γ : R) (v : V) :
    (digraphLinearCombMatrix D β γ).charpoly =
      (Polynomial.X - Polynomial.C (β * D.outDegree v)) *
        (principalSubmatrix (digraphLinearCombMatrix D β γ) {v}).charpoly -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        Polynomial.C (γ ^ C.length) *
          (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts).charpoly := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanantPoly_digraphLinearCombMatrix_expand_vertex hloop β γ v 1
  rw [hookImmanantPoly_one_eq_charpoly, show (1 : ℤ) - 1 = 0 from rfl,
    hookImmanantPoly_zero_add_one_principalSubmatrix_singleton] at h
  rw [h, sub_eq_add_neg _ (∑ C ∈ _, _), ← Finset.sum_neg_distrib]; congr 1
  exact Finset.sum_congr rfl fun C _ ↦ by
    rw [← C.card_verts_eq_length, hookImmanantPoly_one_sub_card_cycle_sign _ (one_le_verts_card C),
      mul_neg]

/-- Directed characteristic-polynomial arc-deletion recursion ($k = 1$). -/
theorem charpoly_digraphLinearCombMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    (β γ : R) {v u : V} (harc : D.Adj v u) :
    (digraphLinearCombMatrix D β γ).charpoly =
      (digraphLinearCombMatrix (D.deleteArc v u) β γ).charpoly -
        Polynomial.C β *
          (principalSubmatrix (digraphLinearCombMatrix (D.deleteArc v u) β γ) {v}).charpoly -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        Polynomial.C (γ ^ C.length) *
          (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts).charpoly := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanantPoly_digraphLinearCombMatrix_deleteArc hloop β γ harc 1
  rw [hookImmanantPoly_one_eq_charpoly, hookImmanantPoly_one_eq_charpoly,
    show (1 : ℤ) - 1 = 0 from rfl, add_comm (hookImmanantPoly 1 _),
    hookImmanantPoly_zero_add_one_principalSubmatrix_singleton] at h
  rw [h, sub_eq_add_neg _ (∑ C ∈ _, _), ← Finset.sum_neg_distrib]; congr 1
  exact Finset.sum_congr rfl fun C _ ↦ by
    rw [← C.card_verts_eq_length, hookImmanantPoly_one_sub_card_cycle_sign _ (one_le_verts_card C),
      mul_neg]

/-- Directed permanental-polynomial vertex-expansion recursion ($k = |V|$). -/
theorem permanentPoly_digraphLinearCombMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (β γ : R) (v : V) :
    permanentPoly (digraphLinearCombMatrix D β γ) =
      (Polynomial.X - Polynomial.C (β * D.outDegree v)) *
        permanentPoly (principalSubmatrix (digraphLinearCombMatrix D β γ) {v}) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (-1 : R[X]) ^ C.length * Polynomial.C (γ ^ C.length) *
          permanentPoly (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts) := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanantPoly_digraphLinearCombMatrix_expand_vertex hloop β γ v (Fintype.card V)
  rw [hookImmanantPoly_card_eq_permanentPoly,
    hookImmanantPoly_card_sub_one_add_card_principalSubmatrix_singleton] at h
  rw [h]; congr 1; refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← C.card_verts_eq_length, hookImmanantPoly_card_sub_principalSubmatrix,
    hookImmanantPoly_card_principalSubmatrix_eq_zero _ (one_le_verts_card C), sub_zero]; ring

/-- Directed permanental-polynomial arc-deletion recursion ($k = |V|$). -/
theorem permanentPoly_digraphLinearCombMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    (β γ : R) {v u : V} (harc : D.Adj v u) :
    permanentPoly (digraphLinearCombMatrix D β γ) =
      permanentPoly (digraphLinearCombMatrix (D.deleteArc v u) β γ) -
        Polynomial.C β *
          permanentPoly (principalSubmatrix (digraphLinearCombMatrix (D.deleteArc v u) β γ) {v}) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (-1 : R[X]) ^ C.length * Polynomial.C (γ ^ C.length) *
          permanentPoly (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts) := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanantPoly_digraphLinearCombMatrix_deleteArc hloop β γ harc (Fintype.card V)
  rw [hookImmanantPoly_card_eq_permanentPoly, hookImmanantPoly_card_eq_permanentPoly,
    add_comm (hookImmanantPoly (Fintype.card V) _),
    hookImmanantPoly_card_sub_one_add_card_principalSubmatrix_singleton] at h
  rw [h]; congr 1; refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← C.card_verts_eq_length, hookImmanantPoly_card_sub_principalSubmatrix,
    hookImmanantPoly_card_principalSubmatrix_eq_zero _ (one_le_verts_card C), sub_zero]; ring

/-- Directed determinant vertex-expansion recursion ($k = 1$). -/
theorem det_digraphLinearCombMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (β γ : R) (v : V) :
    (digraphLinearCombMatrix D β γ).det =
      β * D.outDegree v * (principalSubmatrix (digraphLinearCombMatrix D β γ) {v}).det +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (-1 : R) ^ (C.length - 1) * γ ^ C.length *
          (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts).det := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanant_digraphLinearCombMatrix_expand_vertex hloop β γ v 1
  rw [hookImmanant_one_eq_det, show (1 : ℤ) - 1 = 0 from rfl,
    hookImmanant_zero_add_one_principalSubmatrix_singleton] at h
  rw [h]; congr 1; refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← C.card_verts_eq_length, hookImmanant_one_sub_card_sub_pow_mul_one _ (one_le_verts_card C),
    neg_neg_one_pow_eq_pow_sub_one (one_le_verts_card C)]; ring

/-- Directed determinant arc-deletion recursion ($k = 1$). -/
theorem det_digraphLinearCombMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    (β γ : R) {v u : V} (harc : D.Adj v u) :
    (digraphLinearCombMatrix D β γ).det =
      (digraphLinearCombMatrix (D.deleteArc v u) β γ).det +
        β * (principalSubmatrix (digraphLinearCombMatrix (D.deleteArc v u) β γ) {v}).det +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (-1 : R) ^ (C.length - 1) * γ ^ C.length *
          (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts).det := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanant_digraphLinearCombMatrix_deleteArc hloop β γ harc 1
  rw [hookImmanant_one_eq_det, hookImmanant_one_eq_det, show (1 : ℤ) - 1 = 0 from rfl,
    add_comm (hookImmanant 1 _), hookImmanant_zero_add_one_principalSubmatrix_singleton] at h
  rw [h]; congr 1; refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← C.card_verts_eq_length, hookImmanant_one_sub_card_sub_pow_mul_one _ (one_le_verts_card C),
    neg_neg_one_pow_eq_pow_sub_one (one_le_verts_card C)]; ring

/-- Directed permanent vertex-expansion recursion ($k = |V|$). -/
theorem permanent_digraphLinearCombMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (β γ : R) (v : V) :
    (digraphLinearCombMatrix D β γ).permanent =
      β * D.outDegree v * (principalSubmatrix (digraphLinearCombMatrix D β γ) {v}).permanent +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        γ ^ C.length * (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts).permanent := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanant_digraphLinearCombMatrix_expand_vertex hloop β γ v (Fintype.card V)
  rw [hookImmanant_card_eq_permanent,
    hookImmanant_card_sub_one_add_card_principalSubmatrix_singleton] at h
  rw [h]; congr 1; refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← C.card_verts_eq_length, hookImmanant_card_sub_principalSubmatrix,
    hookImmanant_card_principalSubmatrix_eq_zero _ (one_le_verts_card C), mul_zero, sub_zero]

/-- Directed permanent arc-deletion recursion ($k = |V|$). -/
theorem permanent_digraphLinearCombMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    (β γ : R) {v u : V} (harc : D.Adj v u) :
    (digraphLinearCombMatrix D β γ).permanent =
      (digraphLinearCombMatrix (D.deleteArc v u) β γ).permanent +
        β * (principalSubmatrix (digraphLinearCombMatrix (D.deleteArc v u) β γ) {v}).permanent +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        γ ^ C.length * (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts).permanent := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanant_digraphLinearCombMatrix_deleteArc hloop β γ harc (Fintype.card V)
  rw [hookImmanant_card_eq_permanent, hookImmanant_card_eq_permanent,
    add_comm (hookImmanant (Fintype.card V) _),
    hookImmanant_card_sub_one_add_card_principalSubmatrix_singleton] at h
  rw [h]; congr 1; refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← C.card_verts_eq_length, hookImmanant_card_sub_principalSubmatrix,
    hookImmanant_card_principalSubmatrix_eq_zero _ (one_le_verts_card C), mul_zero, sub_zero]

end RecursionsAndSpecializations

section WitnessesAndCounterexample

/-- Positive non-vacuity witness on `Fin 2`: `directedCycle 2` is loopless and contains a directed
2-cycle traversing `(0, 1)`. -/
theorem exists_directedCycle_directedCycle_fin2 :
    (directedCycle 2).IsLoopless ∧ (directedCycle 2).Adj 0 1 ∧
      ∃ C : DirectedCycle (directedCycle 2), C.length = 2 ∧ C.hasArc 0 1 := by
  have hloop : (directedCycle 2).IsLoopless := fun v h ↦ by rw [directedCycle_adj] at h; omega
  have hadj01 : (directedCycle 2).Adj 0 1 := (directedCycle_adj 0 1).mpr (by decide)
  have hadj10 : (directedCycle 2).Adj 1 0 := (directedCycle_adj 1 0).mpr (by decide)
  have hcyc : (directedCycle 2).IsDirectedCycle ([0, 1] : List (Fin 2)) :=
    ⟨List.cons_ne_nil _ _, by decide,
      List.isChain_cons_cons.mpr ⟨hadj01, List.isChain_singleton _⟩, hadj10⟩
  let C := DirectedCycle.ofList hcyc hloop
  refine ⟨hloop, hadj01, C, DirectedCycle.length_ofList hcyc hloop, ?_⟩
  simp only [DirectedCycle.hasArc_iff, C, DirectedCycle.verts_ofList, List.mem_toFinset,
    List.mem_cons, Fin.isValue, true_or, true_and, DirectedCycle.toPerm_ofList]
  decide

/-- Intended-domain joint-satisfiability witness: the hypotheses of
`hookImmanantPoly_digraphLinearCombMatrix_deleteArc` hold simultaneously on `directedCycle 2`,
with a nonempty arc-cycle filter containing a directed 2-cycle through `(0, 1)`. -/
theorem hookImmanantPoly_digraphLinearCombMatrix_deleteArc_witness_fin2
    {R : Type*} [CommRing R] (β γ : R) (k : ℤ) :
    ((allDirectedCycles (directedCycle 2)).filter (fun C ↦ C.hasArc 0 1)).Nonempty ∧
      hookImmanantPoly k (digraphLinearCombMatrix (directedCycle 2) β γ) =
        hookImmanantPoly k (digraphLinearCombMatrix ((directedCycle 2).deleteArc 0 1) β γ) -
          Polynomial.C β *
            (hookImmanantPoly k
                (principalSubmatrix
                  (digraphLinearCombMatrix ((directedCycle 2).deleteArc 0 1) β γ) {0}) +
              hookImmanantPoly (k - 1)
                (principalSubmatrix
                  (digraphLinearCombMatrix ((directedCycle 2).deleteArc 0 1) β γ) {0})) +
        ∑ C ∈ (allDirectedCycles (directedCycle 2)).filter (fun C ↦ C.hasArc 0 1),
          Polynomial.C (γ ^ C.length) *
            ((-1 : R[X]) ^ C.length *
              hookImmanantPoly (k - C.length)
                (principalSubmatrix (digraphLinearCombMatrix (directedCycle 2) β γ) C.verts) -
              hookImmanantPoly k
                (principalSubmatrix (digraphLinearCombMatrix (directedCycle 2) β γ) C.verts)) := by
  obtain ⟨hloop, hadj, C, _, hC⟩ := exists_directedCycle_directedCycle_fin2
  exact ⟨⟨C, Finset.mem_filter.mpr ⟨mem_allDirectedCycles C, hC⟩⟩,
    hookImmanantPoly_digraphLinearCombMatrix_deleteArc hloop β γ hadj k⟩

/-- Concrete 3-vertex loopless digraph counterexample over `ℝ` showing that restricting the
directed-cycle sum to length `≥ 3` invalidates the directed vertex-expansion recursion: on `Fin 3`
with arcs `(0, 1)`, `(1, 0)`, and `(1, 2)`, vertex `0` lies on a unique directed 2-cycle `{0, 1}`
with a nonempty `1 × 1` complementary submatrix on `{2}`, no directed cycle of length `≥ 3`
contains `0`, and `hookImmanantPoly 1 (digraphLinearCombMatrix D (0 : ℝ) 1)` differs from the
length-`≥ 3` restricted right-hand side. -/
theorem not_thm1_3_restrict_length_ge_three :
    ∃ D : Digraph (Fin 3),
      D.IsLoopless ∧ D.Adj 0 1 ∧ D.Adj 1 0 ∧ D.Adj 1 2 ∧
        (allDirectedCycles D).filter (fun C ↦ (0 : Fin 3) ∈ C.verts ∧ 3 ≤ C.length) = ∅ ∧
        Nonempty {w : Fin 3 // w ∉ ({0, 1} : Finset (Fin 3))} ∧
        hookImmanantPoly 1 (digraphLinearCombMatrix D (0 : ℝ) 1) ≠
          (Polynomial.X - Polynomial.C ((0 : ℝ) * D.outDegree 0)) *
            (hookImmanantPoly (1 - 1)
                (principalSubmatrix (digraphLinearCombMatrix D (0 : ℝ) 1) {0}) +
              hookImmanantPoly 1
                (principalSubmatrix (digraphLinearCombMatrix D (0 : ℝ) 1) {0})) +
          ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ (0 : Fin 3) ∈ C.verts ∧ 3 ≤ C.length),
            Polynomial.C ((1 : ℝ) ^ C.length) *
              ((-1 : ℝ[X]) ^ C.length *
                hookImmanantPoly (1 - C.length)
                  (principalSubmatrix (digraphLinearCombMatrix D (0 : ℝ) 1) C.verts) -
                hookImmanantPoly 1
                  (principalSubmatrix (digraphLinearCombMatrix D (0 : ℝ) 1) C.verts)) := by
  let D : Digraph (Fin 3) := ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2)⟩
  have hloop : D.IsLoopless := fun v hv ↦ by
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.symm.trans h2) (by decide)
  have hadj01 : D.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have hadj10 : D.Adj 1 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hadj12 : D.Adj 1 2 := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hnot2 : ∀ C : DirectedCycle D, (2 : Fin 3) ∉ C.verts := fun C h2 ↦ by
    have hadj := DirectedCycle.hasArc_imp_adj (DirectedCycle.hasArc_iff.mpr ⟨h2, rfl⟩)
    rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  have hverts : ∀ C : DirectedCycle D, C.verts = {0, 1} := fun C ↦ by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · fin_cases x <;> [decide; decide; exact (hnot2 C hx).elim]
    · rw [C.card_verts_eq_length]
      exact le_trans (by decide : ({0, 1} : Finset (Fin 3)).card ≤ 2) C.two_le_length
  have hemp : (allDirectedCycles D).filter (fun C ↦ (0 : Fin 3) ∈ C.verts ∧ 3 ≤ C.length) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun C _ ⟨_, h3⟩ ↦ by
      have hlen : C.length = 2 := by rw [← C.card_verts_eq_length, hverts C]; decide
      omega
  have hcyc01 : D.IsDirectedCycle ([0, 1] : List (Fin 3)) :=
    ⟨List.cons_ne_nil _ _, by decide,
      List.isChain_cons_cons.mpr ⟨hadj01, List.isChain_singleton _⟩, hadj10⟩
  let C₀ : DirectedCycle D := DirectedCycle.ofList hcyc01 hloop
  have huniq : ∀ C : DirectedCycle D, C = C₀ := fun C ↦ by
    apply DirectedCycle.toPerm_injective; rw [DirectedCycle.toPerm_ofList hcyc01 hloop]
    have hmem : ∀ x ∈ ({0, 1} : Finset (Fin 3)),
        C.toPerm x ∈ ({0, 1} : Finset (Fin 3)) ∧ C.toPerm x ≠ x := fun x hx ↦
      ⟨by rwa [← hverts C, C.toPerm_mem_verts_iff, hverts C],
       by rwa [C.toPerm_apply_ne_self_iff, hverts C]⟩
    refine Equiv.ext fun x ↦ ?_
    fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · obtain ⟨hm, hne⟩ := hmem 0 (by decide)
      rcases Finset.mem_insert.mp hm with h0 | h1
      · exact (hne h0).elim
      · rw [Finset.mem_singleton.mp h1]; decide
    · obtain ⟨hm, hne⟩ := hmem 1 (by decide)
      rcases Finset.mem_insert.mp hm with h0 | h1
      · rw [h0]; decide
      · exact (hne (Finset.mem_singleton.mp h1)).elim
    · rw [C.toPerm_apply_of_notMem_verts (hnot2 C)]; decide
  have hfilt : (allDirectedCycles D).filter (fun C ↦ (0 : Fin 3) ∈ C.verts) = {C₀} := by
    ext C; simp only [Finset.mem_filter, mem_allDirectedCycles, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ huniq C, fun h ↦ h ▸ by rw [hverts C₀]; decide⟩
  refine ⟨D, hloop, hadj01, hadj10, hadj12, hemp, ⟨⟨2, by decide⟩⟩, fun heq ↦ ?_⟩
  let M := digraphLinearCombMatrix D (0 : ℝ) 1
  have htrue := hookImmanantPoly_digraphLinearCombMatrix_expand_vertex hloop (0 : ℝ) 1 (0 : Fin 3) 1
  rw [hemp, Finset.sum_empty, add_zero] at heq
  rw [heq, hfilt, Finset.sum_singleton, hverts C₀, DirectedCycle.length_ofList hcyc01 hloop,
    show ([0, 1] : List (Fin 3)).length = 2 from rfl, one_pow, map_one, one_mul] at htrue
  have hcoll := hookImmanantPoly_one_sub_card_cycle_sign M
    (S := ({0, 1} : Finset (Fin 3))) (by decide)
  rw [show (({0, 1} : Finset (Fin 3)).card : ℕ) = 2 by decide] at hcoll
  dsimp only [M] at hcoll
  rw [hcoll] at htrue
  have hzero : (principalSubmatrix M {0, 1}).charpoly = 0 := by linear_combination htrue
  exact (Matrix.charpoly_monic (principalSubmatrix M {0, 1})).ne_zero hzero

end WitnessesAndCounterexample

end Papers.arxiv_2508_17743
