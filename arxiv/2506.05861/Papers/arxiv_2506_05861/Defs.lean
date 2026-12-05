module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.SymplecticQuadrangle
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.LinearAlgebra.Matrix.BlockCyclicBand
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Core Definitions and Girth-Cycle Structural API for `arXiv:2506.05861v1`

This module defines the basic spectral and graph-theoretic predicates, the infinite cubic family
$X(n)$, Tutte's $8$-cage as the Levi graph of the symplectic generalized quadrangle $W(2)$, and the
strong open neighborhood $N_{\ge 2}(S)$ and thickening subgraph $\widetilde{S}$ for finite cubic
graphs used throughout the formalization of Krystal Guo and Gordon F. Royle, *"Cubic graphs with
no eigenvalues in the interval (-2,0)"* (`arXiv:2506.05861v1`).

## Main declarations

- `Papers.«arxiv-2506.05861».NoEigenvaluesInOpenNegTwoZero`: spectral gap predicate asserting that
  a finite simple graph has no adjacency eigenvalues in `(-2, 0)`.
- `Papers.«arxiv-2506.05861».tutteEightCage`: canonical realization of Tutte's `8`-cage as the
  Levi incidence graph of the symplectic quadrangle `W(2)`.
- `Papers.«arxiv-2506.05861».cubicFamilyGraph`: the `6n`-vertex cubic graph `X(n)` built from
  `n` copies of the `6`-vertex gadget, together with its `Matrix.IsBlockCirculant` adjacency
  matrix, `3`-regularity, and connectedness (`1 ≤ n`).
- `Papers.«arxiv-2506.05861».not_isAcyclic_of_isRegularOfDegree_three`,
  `Papers.«arxiv-2506.05861».three_le_girth_of_isRegularOfDegree_three`: non-acyclicity and finite
  girth `≥ 3` of nonempty finite cubic graphs.
- `Papers.«arxiv-2506.05861».strongOpenNeighborhood`,
  `Papers.«arxiv-2506.05861».thickeningSubgraph`: strong open neighborhood and thickening subgraph.

## Source correspondence

- `intro.tex` (`\label{fig:gadget}`, `\label{fig:xk5}`): `cubicFamilyGraph`.
- `outline.tex` (`\label{sec:overview}`): `NoEigenvaluesInOpenNegTwoZero`.
- `girth5X.tex` (`11-22`): `strongOpenNeighborhood`, `thickeningSubgraph`.

-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2506_05861

/-! ### 1. Spectral Gap Predicate and Canonical Tutte `8`-Cage -/

section SpectralPredicate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate asserting that the real adjacency spectrum of a finite simple graph `G` avoids the
open interval `(-2, 0)`. -/
def NoEigenvaluesInOpenNegTwoZero (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ i : Fin (Fintype.card V), G.adjEigenvalues i ∉ Set.Ioo (-2 : ℝ) 0

/-- Definitional expansion of `NoEigenvaluesInOpenNegTwoZero`. -/
theorem noEigenvaluesInOpenNegTwoZero_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    NoEigenvaluesInOpenNegTwoZero G ↔
      ∀ i : Fin (Fintype.card V), G.adjEigenvalues i ∉ Set.Ioo (-2 : ℝ) 0 := Iff.rfl

/-- Explicit inequality characterization of `NoEigenvaluesInOpenNegTwoZero`. -/
@[simp, grind =]
theorem noEigenvaluesInOpenNegTwoZero_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    NoEigenvaluesInOpenNegTwoZero G ↔
      ∀ i : Fin (Fintype.card V), ¬ (-2 < G.adjEigenvalues i ∧ G.adjEigenvalues i < 0) :=
  Iff.rfl

/-- Characterization of `NoEigenvaluesInOpenNegTwoZero` via disjointness of the real matrix
spectrum of `G.adjMatrix ℝ` from `Set.Ioo (-2) 0`. -/
theorem noEigenvaluesInOpenNegTwoZero_iff_disjoint_spectrum
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    NoEigenvaluesInOpenNegTwoZero G ↔
      Disjoint (spectrum ℝ (G.adjMatrix ℝ)) (Set.Ioo (-2 : ℝ) 0) := by
  rw [G.isHermitian_adjMatrix_real.spectrum_real_eq_range_eigenvalues, Set.disjoint_left]
  refine ⟨?_, ?_⟩
  · rintro h _ ⟨v, rfl⟩ hmem
    let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    exact h (e v) (by simpa [SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e]
      using hmem)
  · intro h i hmem
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    refine h (Set.mem_range_self (e i)) ?_
    simpa [SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e] using hmem

/-- Graph isomorphisms preserve `NoEigenvaluesInOpenNegTwoZero`. -/
theorem Iso.noEigenvaluesInOpenNegTwoZero_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    NoEigenvaluesInOpenNegTwoZero G ↔ NoEigenvaluesInOpenNegTwoZero H := by
  have heq := e.adjEigenvalues_eq
  let φ : Fin (Fintype.card V) ≃ Fin (Fintype.card W) :=
    finCongr (Fintype.card_congr e.toEquiv)
  simp only [noEigenvaluesInOpenNegTwoZero_def]
  constructor
  · intro h i
    simpa [heq, φ] using h (φ.symm i)
  · intro h i
    rw [heq]
    exact h (φ i)

/-- A finite simple graph avoids eigenvalues in `(-2, 0)` iff its adjacency characteristic
polynomial has no roots in `(-2, 0)`. -/
theorem noEigenvaluesInOpenNegTwoZero_iff_forall_eval_charpoly_ne_zero
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    NoEigenvaluesInOpenNegTwoZero G ↔
      ∀ x ∈ Set.Ioo (-2 : ℝ) 0, (G.adjMatrix ℝ).charpoly.eval x ≠ 0 := by
  constructor
  · intro h x hx hev
    have hmem : x ∈ ((G.adjMatrix ℝ).charpoly).roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hev
    rw [G.roots_charpoly_adjMatrix_real, Multiset.mem_map] at hmem
    obtain ⟨i, _, rfl⟩ := hmem
    exact h i hx
  · intro h i hi
    exact h (G.adjEigenvalues i) hi (G.eval_charpoly_adjMatrix_adjEigenvalues i)

/-- A finite simple graph avoids eigenvalues in `(-2, 0)` iff its signed adjacency
characteristic polynomial has no roots in `(-2, 0)`. -/
theorem noEigenvaluesInOpenNegTwoZero_iff_forall_eval_signedAdjCharpoly_ne_zero
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    NoEigenvaluesInOpenNegTwoZero G ↔
      ∀ x ∈ Set.Ioo (-2 : ℝ) 0, (G.signedAdjCharpoly ℝ).eval x ≠ 0 := by
  rw [noEigenvaluesInOpenNegTwoZero_iff_forall_eval_charpoly_ne_zero]
  refine forall₂_congr fun x _ ↦ ?_
  rw [G.signedAdjCharpoly_eq_neg_one_pow_mul_charpoly, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_one, mul_ne_zero_iff, and_iff_right]
  exact pow_ne_zero _ (by norm_num)

end SpectralPredicate

/-- Tutte's `8`-cage, realized canonically as the bipartite Levi incidence graph of the symplectic
generalized quadrangle $W(2)$. -/
abbrev tutteEightCage :
    SimpleGraph (Fin 15 ⊕ BlockIncidence.Line BlockIncidence.symplecticW2Lines) :=
  Configuration.leviGraph (Fin 15) (BlockIncidence.Line BlockIncidence.symplecticW2Lines)

/-! ### 2. The Infinite Cubic Family `X(n)` -/

section CubicFamily

/-- Directed adjacency test inside a single `6`-vertex gadget of `X(n)`. -/
def gadgetDirAdj (a b : Fin 6) : Bool :=
  (a == 0 && (b == 1 || b == 2)) ||
  (a == 1 && (b == 0 || b == 3)) ||
  (a == 2 && (b == 0 || b == 4 || b == 5)) ||
  (a == 3 && (b == 1 || b == 4 || b == 5)) ||
  (a == 4 && (b == 2 || b == 3)) ||
  (a == 5 && (b == 2 || b == 3))

/-- Symmetric boolean adjacency test for the `6n`-vertex graph `X(n)` on `Fin n × Fin 6`. -/
def cubicFamilyAdjBool (n : ℕ) (p q : Fin n × Fin 6) : Bool :=
  (p.1 == q.1 && gadgetDirAdj p.2 q.2) ||
  ((p.1.val + 1) % n == q.1.val && ((p.2 == 4 && q.2 == 0) || (p.2 == 5 && q.2 == 1))) ||
  ((q.1.val + 1) % n == p.1.val && ((q.2 == 4 && p.2 == 0) || (q.2 == 5 && p.2 == 1)))

private lemma cubicFamilyAdjBool_symm (n : ℕ) (p q : Fin n × Fin 6) :
    cubicFamilyAdjBool n p q = cubicFamilyAdjBool n q p := by
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  have hgad : gadgetDirAdj a b = gadgetDirAdj b a := by revert a b; decide
  have hbeq : (i == j) = (j == i) := by simp [eq_comm]
  simp only [cubicFamilyAdjBool, Bool.or_assoc]
  rw [hbeq, hgad]
  rcases Bool.dichotomy ((i.val + 1) % n == j.val) with h1 | h1 <;>
    rcases Bool.dichotomy ((j.val + 1) % n == i.val) with h2 | h2 <;>
    rcases Bool.dichotomy (j == i) with h0 | h0 <;>
    simp only [h0, h1, h2, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false] <;>
    revert a b <;> decide

private lemma cubicFamilyAdjBool_self (n : ℕ) (p : Fin n × Fin 6) :
    cubicFamilyAdjBool n p p = false := by
  rcases p with ⟨i, a⟩
  simp only [cubicFamilyAdjBool, beq_self_eq_true, Bool.true_and,
    show gadgetDirAdj a a = false from by revert a; decide,
    Bool.false_or, Bool.or_self, Bool.and_eq_false_imp, beq_iff_eq]
  intro _
  fin_cases a <;> decide

/-- The `6n`-vertex cubic graph $X(n)$ (`n ≥ 2` in the main theorem) constructed by cyclically
linking `n` copies of the `6`-vertex gadget along `(i, 4) ~ (i + 1, 0)` and
`(i, 5) ~ (i + 1, 1)`. -/
def cubicFamilyGraph (n : ℕ) : SimpleGraph (Fin n × Fin 6) where
  Adj p q := cubicFamilyAdjBool n p q = true
  symm := ⟨fun p q h ↦ by rwa [cubicFamilyAdjBool_symm]⟩
  loopless := ⟨fun p h ↦ by rw [cubicFamilyAdjBool_self] at h; contradiction⟩

/-- Decidable adjacency instance for `cubicFamilyGraph n`. -/
instance instDecidableRelCubicFamilyGraphAdj (n : ℕ) :
    DecidableRel (cubicFamilyGraph n).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (cubicFamilyAdjBool n p q = true))

/-- Definitional unfolding of adjacency in `cubicFamilyGraph n`. -/
theorem cubicFamilyGraph_def (n : ℕ) (p q : Fin n × Fin 6) :
    (cubicFamilyGraph n).Adj p q ↔ cubicFamilyAdjBool n p q = true := Iff.rfl

private lemma gadgetDirAdj_eq_true (a b : Fin 6) :
    gadgetDirAdj a b = true ↔
      (a = 0 ∧ (b = 1 ∨ b = 2)) ∨
      (a = 1 ∧ (b = 0 ∨ b = 3)) ∨
      (a = 2 ∧ (b = 0 ∨ b = 4 ∨ b = 5)) ∨
      (a = 3 ∧ (b = 1 ∨ b = 4 ∨ b = 5)) ∨
      (a = 4 ∧ (b = 2 ∨ b = 3)) ∨
      (a = 5 ∧ (b = 2 ∨ b = 3)) := by
  revert a b; decide

/-- Explicit combinatorial characterization of adjacency in `cubicFamilyGraph n`. -/
@[simp, grind =]
theorem cubicFamilyGraph_adj (n : ℕ) (p q : Fin n × Fin 6) :
    (cubicFamilyGraph n).Adj p q ↔
      (p.1 = q.1 ∧
        ((p.2 = 0 ∧ (q.2 = 1 ∨ q.2 = 2)) ∨
         (p.2 = 1 ∧ (q.2 = 0 ∨ q.2 = 3)) ∨
         (p.2 = 2 ∧ (q.2 = 0 ∨ q.2 = 4 ∨ q.2 = 5)) ∨
         (p.2 = 3 ∧ (q.2 = 1 ∨ q.2 = 4 ∨ q.2 = 5)) ∨
         (p.2 = 4 ∧ (q.2 = 2 ∨ q.2 = 3)) ∨
         (p.2 = 5 ∧ (q.2 = 2 ∨ q.2 = 3)))) ∨
      ((p.1.val + 1) % n = q.1.val ∧
        ((p.2 = 4 ∧ q.2 = 0) ∨ (p.2 = 5 ∧ q.2 = 1))) ∨
      ((q.1.val + 1) % n = p.1.val ∧
        ((q.2 = 4 ∧ p.2 = 0) ∨ (q.2 = 5 ∧ p.2 = 1))) := by
  rw [cubicFamilyGraph_def, cubicFamilyAdjBool]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, gadgetDirAdj_eq_true, or_assoc]

/-- The adjacency matrix of `cubicFamilyGraph n` over any semiring `R` is block circulant. -/
theorem isBlockCirculant_adjMatrix_cubicFamilyGraph (n : ℕ) (R : Type*) [Semiring R] :
    Matrix.IsBlockCirculant ((cubicFamilyGraph n).adjMatrix R) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · intro i; exact i.elim0
  have : NeZero n := ⟨hn0⟩
  intro i j k a c
  have hid : (i + k = j + k ↔ i = j) := ⟨add_right_cancel, fun h ↦ h ▸ rfl⟩
  have mod_add_k (x y : Fin n) :
      ((x + k).val + 1) % n = (y + k).val ↔ (x.val + 1) % n = y.val := by
    have hx : ((⟨(x.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) + k).val =
        ((x + k).val + 1) % n := by
      simp only [Fin.val_add]
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k.val, ← Nat.add_assoc,
        ← Nat.mod_add_mod (x.val + k.val) n 1]
    constructor
    · intro h
      have hfin : (⟨(x.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) + k = y + k :=
        Fin.ext (hx.trans h)
      exact congrArg Fin.val (add_right_cancel hfin)
    · intro h
      have hfin : (⟨(x.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = y := Fin.ext h
      calc ((x + k).val + 1) % n =
            ((⟨(x.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) + k).val := hx.symm
        _ = (y + k).val := by rw [hfin]
  have hadj : (cubicFamilyGraph n).Adj (i + k, a) (j + k, c) ↔
      (cubicFamilyGraph n).Adj (i, a) (j, c) := by
    simp only [cubicFamilyGraph_adj, hid, mod_add_k]
  simp only [SimpleGraph.adjMatrix_apply, hadj]

/-- Every vertex of `cubicFamilyGraph n` has degree `3`. -/
theorem isRegularOfDegree_cubicFamilyGraph (n : ℕ) :
    (cubicFamilyGraph n).IsRegularOfDegree 3 := by
  intro ⟨i, a⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · exact i.elim0
  have : NeZero n := ⟨hn0⟩
  let prev : Fin n := i - 1
  let next : Fin n := i + 1
  have hnext : (i.val + 1) % n = next.val := by
    simp [next, Fin.val_add]
  have hprev : (prev.val + 1) % n = i.val := by
    have : prev + 1 = i := sub_add_cancel i 1
    calc (prev.val + 1) % n = (prev + (1 : Fin n)).val := by
          simp [Fin.val_add]
      _ = i.val := congrArg Fin.val this
  have hnext_inj : ∀ j : Fin n, (i.val + 1) % n = j.val ↔ j = next := fun j ↦ by
    rw [hnext]; exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
  have hprev_inj : ∀ j : Fin n, (j.val + 1) % n = i.val ↔ j = prev := fun j ↦ by
    rw [← hprev]
    constructor
    · intro h
      have : j + 1 = prev + 1 := Fin.ext (by simp [Fin.val_add, h])
      exact add_right_cancel this
    · intro h; subst h; rfl
  let nb : Fin 6 → Finset (Fin n × Fin 6)
    | 0 => {(i, 1), (i, 2), (prev, 4)}
    | 1 => {(i, 0), (i, 3), (prev, 5)}
    | 2 => {(i, 0), (i, 4), (i, 5)}
    | 3 => {(i, 1), (i, 4), (i, 5)}
    | 4 => {(i, 2), (i, 3), (next, 0)}
    | 5 => {(i, 2), (i, 3), (next, 1)}
  have hset : (cubicFamilyGraph n).neighborFinset (i, a) = nb a := by
    ext ⟨j, b⟩
    rw [SimpleGraph.mem_neighborFinset, cubicFamilyGraph_adj, hnext_inj, hprev_inj]
    fin_cases a <;> fin_cases b <;>
      simp [nb, eq_comm (a := j) (b := i)]
  rw [← (cubicFamilyGraph n).card_neighborFinset_eq_degree (i, a), hset]
  fin_cases a <;>
    simp [nb, Finset.card_insert_of_notMem, Finset.card_singleton]

/-- For `1 ≤ n`, `cubicFamilyGraph n` is connected. -/
theorem connected_cubicFamilyGraph {n : ℕ} (hn : 1 ≤ n) :
    (cubicFamilyGraph n).Connected := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n × Fin 6) := ⟨(0, 0)⟩
  refine SimpleGraph.Connected.mk fun p q ↦ ?_
  have reach_in (i : Fin n) (k : Fin 6) :
      (cubicFamilyGraph n).Reachable (i, 0) (i, k) := by
    have h01 : (cubicFamilyGraph n).Adj (i, 0) (i, 1) := by simp
    have h02 : (cubicFamilyGraph n).Adj (i, 0) (i, 2) := by simp
    have h13 : (cubicFamilyGraph n).Adj (i, 1) (i, 3) := by simp
    have h24 : (cubicFamilyGraph n).Adj (i, 2) (i, 4) := by simp
    have h25 : (cubicFamilyGraph n).Adj (i, 2) (i, 5) := by simp
    fin_cases k
    · exact .refl _
    · exact h01.reachable
    · exact h02.reachable
    · exact h01.reachable.trans h13.reachable
    · exact h02.reachable.trans h24.reachable
    · exact h02.reachable.trans h25.reachable
  have reach_zero (i : Fin n) :
      (cubicFamilyGraph n).Reachable (0, 0) (i, 0) := by
    obtain ⟨m, hm, him⟩ : ∃ (m : ℕ) (hm : m < n), (⟨m, hm⟩ : Fin n) = i :=
      ⟨i.val, i.isLt, Fin.ext rfl⟩
    subst him
    induction m with
    | zero => exact .refl _
    | succ m ih =>
      have hm' : m < n := by omega
      have hstep : (cubicFamilyGraph n).Adj (⟨m, hm'⟩, 4) (⟨m + 1, hm⟩, 0) := by
        rw [cubicFamilyGraph_adj]
        right; left
        exact ⟨Nat.mod_eq_of_lt hm, Or.inl ⟨rfl, rfl⟩⟩
      exact (ih hm').trans ((reach_in ⟨m, hm'⟩ 4).trans hstep.reachable)
  exact ((reach_zero p.1).trans (reach_in p.1 p.2)).symm.trans
    ((reach_zero q.1).trans (reach_in q.1 q.2))

end CubicFamily

/-! ### 3. Non-Acyclicity, Strong Open Neighborhoods, and Thickenings -/

section SubgraphsAndGirth

variable {V : Type*}

/-- Any nonempty finite cubic graph contains a cycle (`¬ G.IsAcyclic`). -/
theorem not_isAcyclic_of_isRegularOfDegree_three [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) : ¬ G.IsAcyclic := by
  intro hacyc
  have hsum : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have hdeg : Fintype.card V * 3 = 2 * #G.edgeFinset := by
    have h1 : ∑ v : V, G.degree v = Fintype.card V * 3 := by
      calc ∑ v : V, G.degree v = ∑ _v : V, 3 := Finset.sum_congr rfl fun v _ ↦ hreg v
        _ = Fintype.card V * 3 := by simp
    omega
  have hcard : Nat.card V ≤ G.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, ← G.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  obtain ⟨v, c, hc⟩ := SimpleGraph.exists_isCycle_of_card_le hcard
  exact hacyc c hc

/-- Every nonempty finite cubic graph has finite girth at least `3` and an explicit girth cycle. -/
theorem three_le_girth_of_isRegularOfDegree_three [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) :
    3 ≤ G.girth ∧ (G.girth : ℕ∞) = G.egirth ∧
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = G.girth := by
  have hna := not_isAcyclic_of_isRegularOfDegree_three G hreg
  obtain ⟨v, c, hc, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hna
  refine ⟨SimpleGraph.three_le_girth hna, ?_, v, c, hc, hlen.symm⟩
  obtain ⟨v', c', hc', he⟩ := SimpleGraph.exists_egirth_eq_length.mpr hna
  rw [SimpleGraph.girth, he, ENat.toNat_natCast]

section Thickening

variable [Fintype V] [DecidableEq V]

/-- The strong open neighborhood $N_{\ge 2}(S) = \{v \in V \setminus S : |N(v) \cap S| \ge 2\}$. -/
def strongOpenNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ S ∧ 2 ≤ (G.neighborFinset v ∩ S).card

/-- Definitional unfolding of `strongOpenNeighborhood`. -/
theorem strongOpenNeighborhood_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    strongOpenNeighborhood G S =
      Finset.univ.filter fun v ↦ v ∉ S ∧ 2 ≤ (G.neighborFinset v ∩ S).card := rfl

/-- Membership characterization for `strongOpenNeighborhood`. -/
@[simp, grind =]
theorem mem_strongOpenNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v : V) :
    v ∈ strongOpenNeighborhood G S ↔ v ∉ S ∧ 2 ≤ (G.neighborFinset v ∩ S).card := by
  simp [strongOpenNeighborhood_def]

/-- The thickening subgraph $\widetilde{S}$ with vertex set $S \cup N_{\ge 2}(S)$ and edges
consisting of all edges of `G` with both endpoints in $S \cup N_{\ge 2}(S)$ and at least one
endpoint in $S$. -/
def thickeningSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : G.Subgraph where
  verts := (S ∪ strongOpenNeighborhood G S : Finset V)
  Adj u v :=
    u ∈ (S ∪ strongOpenNeighborhood G S : Finset V) ∧
    v ∈ (S ∪ strongOpenNeighborhood G S : Finset V) ∧
    G.Adj u v ∧ (u ∈ S ∨ v ∈ S)
  adj_sub h := h.2.2.1
  edge_vert h := h.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩

/-- Vertex set of `thickeningSubgraph G S`. -/
@[simp, grind =]
theorem thickeningSubgraph_verts (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (thickeningSubgraph G S).verts = (S ∪ strongOpenNeighborhood G S : Finset V) := rfl

/-- Adjacency characterization of `thickeningSubgraph G S`. -/
@[simp, grind =]
theorem thickeningSubgraph_adj (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (u v : V) :
    (thickeningSubgraph G S).Adj u v ↔
      (u ∈ S ∨ u ∈ strongOpenNeighborhood G S) ∧
      (v ∈ S ∨ v ∈ strongOpenNeighborhood G S) ∧
      G.Adj u v ∧ (u ∈ S ∨ v ∈ S) := by
  simp [thickeningSubgraph]

end Thickening

end SubgraphsAndGirth

end Papers.arxiv_2506_05861

