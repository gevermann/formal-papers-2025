module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00841.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.WithBot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worked Example Problems: Decomposability and `c`-Locality

Formalizes all five worked examples from Section 3 of Bampis et al.,
*Polynomial Time Learning-Augmented Algorithms for NP-hard Permutation Problems*
(`arXiv:2502.00841`), together with the decomposability of the NSWR agreement score:

1. **Maximum Acyclic Subgraph** (unweighted and weighted, Section 3.1) and **NSWR `score`**:
   decomposable via ordered-pair cut decomposition.
2. **Minimum Linear Arrangement** (Section 3.1, Figures 1–2): decomposable via
   `g = N₁ + N₂ + N₃` and `h = C₁ + C₂ + C₃`.
3. **Single-machine Sum of Completion Times `1|prec|∑ C_j`** (Section 3.1): decomposable over
   `WithTop ℕ`, assigning `⊤` to precedence-violating orderings.
4. **Traveling Salesperson Problem (TSP)** (Section 3.2): open-path TSP is position-independent
   `1`-local; start-pinned cyclic TSP is `1`-local over `WithTop ℕ`; `k`-position-enhanced cyclic
   TSP reduces to `min (k + 1) n` start-pinned `1`-local instances.
5. **Social Welfare Maximization in Keyword Auctions with Externalities** (Section 3.2):
   `c`-local with window size `c`.
-/

public section

namespace Papers.arxiv_2502_00841

open Finset

/-! ### Ordered-Pair Sum Machinery -/

/-- Sum of `w u v` over all ordered pairs `(u, v)` with `u` appearing strictly before `v` in `l`. -/
def orderedPairSum {n : ℕ} {α : Type*} [AddCommMonoid α]
    (w : Fin n → Fin n → α) : List (Fin n) → α
  | [] => 0
  | x :: xs => (xs.map (w x)).sum + orderedPairSum w xs

/-- `orderedPairSum` splits additively across list concatenation plus all cross-pairs. -/
theorem orderedPairSum_append {n : ℕ} {α : Type*} [AddCommMonoid α]
    (w : Fin n → Fin n → α) (l₁ l₂ : List (Fin n)) :
    orderedPairSum w (l₁ ++ l₂) =
      orderedPairSum w l₁ + orderedPairSum w l₂ +
        (l₁.map fun u ↦ (l₂.map (w u)).sum).sum := by
  induction l₁ with
  | nil => simp [orderedPairSum]
  | cons x xs ih =>
    simp only [List.cons_append, orderedPairSum, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]
    abel

/-- For duplicate-free lists `l₁, l₂`, the cross-pair list sum equals the `Finset` cut sum. -/
theorem crossSum_eq_finset {n : ℕ} {α : Type*} [AddCommMonoid α]
    (w : Fin n → Fin n → α) {l₁ l₂ : List (Fin n)} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) :
    (l₁.map fun u ↦ (l₂.map (w u)).sum).sum =
      ∑ u ∈ l₁.toFinset, ∑ v ∈ l₂.toFinset, w u v := by
  rw [← List.sum_toFinset _ h₁]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← List.sum_toFinset _ h₂]

/-- On `subperm σ 0 (n - 1)`, `orderedPairSum w` equals `∑ i, ∑ j with i < j, w (σ i) (σ j)`. -/
theorem orderedPairSum_subperm_full {n : ℕ} {α : Type*} [AddCommMonoid α]
    (w : Fin n → Fin n → α) (σ : Equiv.Perm (Fin n)) :
    orderedPairSum w (subperm σ 0 (n - 1)) =
      ∑ i : Fin n, ∑ j : Fin n with i < j, w (σ i) (σ j) := by
  rw [subperm_full]
  have hgen : ∀ l : List (Fin n), l.Pairwise (· < ·) →
      orderedPairSum w (l.map σ) =
        ∑ i ∈ l.toFinset, ∑ j ∈ l.toFinset with i < j, w (σ i) (σ j) := by
    intro l hl
    induction l with
    | nil => simp [orderedPairSum]
    | cons x xs ih =>
      rw [List.pairwise_cons] at hl
      have hnd_xs : xs.Nodup := hl.2.imp fun h ↦ ne_of_lt h
      have hx_not : x ∉ xs.toFinset := by
        simp only [List.mem_toFinset]
        intro hmem
        exact (hl.1 x hmem).ne rfl
      simp only [List.map_cons, orderedPairSum, ih hl.2, List.toFinset_cons,
        Finset.sum_insert hx_not]
      have hhead : ((xs.map σ).map (w (σ x))).sum =
          ∑ j ∈ insert x xs.toFinset with x < j, w (σ x) (σ j) := by
        rw [List.map_map, ← List.sum_toFinset _ hnd_xs]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
        constructor
        · intro hj
          exact ⟨Or.inr hj, hl.1 j hj⟩
        · rintro ⟨rfl | hj, hlt⟩
          · exact absurd hlt (lt_irrefl _)
          · exact hj
      have htail : ∑ i ∈ xs.toFinset, ∑ j ∈ xs.toFinset with i < j, w (σ i) (σ j) =
          ∑ i ∈ xs.toFinset, ∑ j ∈ insert x xs.toFinset with i < j, w (σ i) (σ j) := by
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset] at hi ⊢
        constructor
        · rintro ⟨hj, hij⟩
          exact ⟨Or.inr hj, hij⟩
        · rintro ⟨rfl | hj, hij⟩
          · exact absurd (hij.trans (hl.1 i hi)) (lt_irrefl _)
          · exact ⟨hj, hij⟩
      rw [hhead, htail]
  have hfin := hgen (List.finRange n) (List.pairwise_lt_finRange n)
  have hto : (List.finRange n).toFinset = Finset.univ := by
    ext x
    simp
  simpa only [hto] using hfin

/-- Any pairwise relative-order objective `∑_{i < j} w (σ i) (σ j)` satisfies the decomposition
property (`arXiv:2502.00841` Section 3.1, generalizing Maximum Acyclic Subgraph). -/
def decomposition_orderedPair {n : ℕ} {α : Type*} [AddCommMonoid α]
    (w : Fin n → Fin n → α) :
    Decomposition (fun σ : Equiv.Perm (Fin n) ↦
      ∑ i : Fin n, ∑ j : Fin n with i < j, w (σ i) (σ j)) where
  g _ _ _ _ l := orderedPairSum w l
  h _ _ S₁ S₂ := ∑ u ∈ S₁, ∑ v ∈ S₂, w u v
  root_eq σ := (orderedPairSum_subperm_full w σ).symm
  split_eq σ i s j his hsj _ := by
    rw [subperm_split σ (i := i) (s := s) (j := j) (by omega) (by omega), orderedPairSum_append,
      crossSum_eq_finset w (subperm_nodup σ i s) (subperm_nodup σ (s + 1) j),
      subperm_toFinset, subperm_toFinset]

/-! ### Example 1: Maximum Acyclic Subgraph & NSWR Score -/

/-- Weighted Maximum Acyclic Subgraph objective: sum of weights of arcs directed forward by `σ`. -/
def weightedMaxAcyclicObj {n : ℕ} {α : Type*} [AddCommMonoid α]
    (w : Fin n → Fin n → α) (σ : Equiv.Perm (Fin n)) : α :=
  ∑ i : Fin n, ∑ j : Fin n with i < j, w (σ i) (σ j)

/-- Unweighted Maximum Acyclic Subgraph objective (`arXiv:2502.00841` Section 3.1):
number of directed arcs `(v_{σ i}, v_{σ j})` with `i < j`. -/
def maxAcyclicObj {n : ℕ} (arc : Fin n → Fin n → Prop) [DecidableRel arc]
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n with i < j, if arc (σ i) (σ j) then 1 else 0

/-- Explicit formula for `maxAcyclicObj`. -/
theorem maxAcyclicObj_eq {n : ℕ} (arc : Fin n → Fin n → Prop) [DecidableRel arc]
    (σ : Equiv.Perm (Fin n)) :
    maxAcyclicObj arc σ =
      ∑ i : Fin n, ∑ j : Fin n with i < j, if arc (σ i) (σ j) then 1 else 0 := by rfl

/-- Weighted Maximum Acyclic Subgraph fulfills the decomposition property. -/
def decomposition_weightedMaxAcyclic {n : ℕ} {α : Type*} [AddCommMonoid α]
    (w : Fin n → Fin n → α) : Decomposition (weightedMaxAcyclicObj w) :=
  decomposition_orderedPair w

/-- Unweighted Maximum Acyclic Subgraph fulfills the decomposition property (`def:decomp`). -/
def decomposition_maxAcyclic {n : ℕ} (arc : Fin n → Fin n → Prop) [DecidableRel arc] :
    Decomposition (maxAcyclicObj arc) :=
  decomposition_orderedPair (fun u v ↦ if arc u v then (1 : ℕ) else 0)

/-- The NSWR agreement score `score q` fulfills the decomposition property (`def:decomp`). -/
def decomposition_score {n : ℕ} (q : QueryMatrix n) : Decomposition (score q) where
  g _ _ _ _ l := orderedPairSum q.val l
  h _ _ S₁ S₂ := ∑ u ∈ S₁, ∑ v ∈ S₂, q.val u v
  root_eq σ := by
    rw [score_eq_sum]
    exact (orderedPairSum_subperm_full q.val σ).symm
  split_eq σ i s j his hsj _ := by
    rw [subperm_split σ (i := i) (s := s) (j := j) (by omega) (by omega), orderedPairSum_append,
      crossSum_eq_finset q.val (subperm_nodup σ i s) (subperm_nodup σ (s + 1) j),
      subperm_toFinset, subperm_toFinset]

/-- Maximum Acyclic Subgraph is decomposable. -/
theorem isDecomposable_maxAcyclic {n : ℕ} (arc : Fin n → Fin n → Prop) [DecidableRel arc] :
    IsDecomposable (maxAcyclicObj arc) :=
  IsDecomposable.of_decomposition (decomposition_maxAcyclic arc)

/-! ### Example 2: Minimum Linear Arrangement (Section 3.1, Figures 1–2) -/

/-- Minimum Linear Arrangement objective (`arXiv:2502.00841` Section 3.1):
for a simple undirected graph `G` on `Fin n`, `∑_{i < j, G.Adj (σ i) (σ j)} (j - i)`. -/
def minLinearArrangementObj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n with i < j, if G.Adj (σ i) (σ j) then j.val - i.val else 0

/-- Explicit formula for `minLinearArrangementObj`. -/
theorem minLinearArrangementObj_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) :
    minLinearArrangementObj G σ =
      ∑ i : Fin n, ∑ j : Fin n with i < j, if G.Adj (σ i) (σ j) then j.val - i.val else 0 := by
  rfl

/-- Undirected graph cut size `cut(A, B) = |{(u, v) ∈ A × B : G.Adj u v}|`. -/
def graphCut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0

/-- Internal edge contribution `N₁` on a subpermutation `l` (Section 3.1, Figure 1). -/
def mlaN1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (l : List (Fin n)) : ℕ :=
  ∑ t₁ : Fin l.length, ∑ t₂ : Fin l.length with t₁ < t₂,
    if G.Adj l[t₁.val] l[t₂.val] then t₂.val - t₁.val else 0

/-- Left-crossing partial edge contribution `N₂` charging `r - i` (Section 3.1, Figure 1). -/
def mlaN2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (l : List (Fin n)) : ℕ :=
  ∑ t : Fin l.length, ∑ u ∈ L, if G.Adj u l[t.val] then t.val else 0

/-- Right-crossing partial edge contribution `N₃` charging `j - ℓ` (Section 3.1, Figure 1). -/
def mlaN3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Finset (Fin n)) (l : List (Fin n)) : ℕ :=
  ∑ t : Fin l.length, ∑ w ∈ R, if G.Adj l[t.val] w then l.length - 1 - t.val else 0

/-- Decomposition subproblem function `g = N₁ + N₂ + N₃` for Minimum Linear Arrangement. -/
def mlaG {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (_ _ : ℕ) (L R : Finset (Fin n)) (l : List (Fin n)) : ℕ :=
  mlaN1 G l + mlaN2 G L l + mlaN3 G R l

/-- Decomposition combination function `h = C₁ + C₂ + C₃` for Minimum Linear Arrangement, depending
solely on the four index sets `(L, R, S₁, S₂)` (using `|S₁| = s + 1 - i` and `|S₂| = j - s`). -/
def mlaH {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L R S₁ S₂ : Finset (Fin n)) : ℕ :=
  graphCut G S₁ S₂ + S₁.card * graphCut G L S₂ + S₂.card * graphCut G S₁ R

private theorem sum_fin_append {α : Type*} {β : Type*} [AddCommMonoid β]
    (l₁ l₂ : List α) (f : Fin (l₁ ++ l₂).length → β) :
    ∑ t : Fin (l₁ ++ l₂).length, f t =
      (∑ t₁ : Fin l₁.length, f ⟨t₁.val, by simp; omega⟩) +
      (∑ t₂ : Fin l₂.length, f ⟨l₁.length + t₂.val, by simp⟩) := by
  have hlen : (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append
  let e : Fin l₁.length ⊕ Fin l₂.length ≃ Fin (l₁ ++ l₂).length :=
    finSumFinEquiv.trans (finCongr hlen.symm)
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun t _ ↦ congrArg f (Fin.ext (by simp [e]))
  · refine Finset.sum_congr rfl fun t _ ↦ congrArg f (Fin.ext (by simp [e]))

private theorem sum_nodup_getElem {n : ℕ} {β : Type*} [AddCommMonoid β]
    {l : List (Fin n)} (hnd : l.Nodup) (f : Fin n → β) :
    (∑ t : Fin l.length, f l[t.val]) = ∑ x ∈ l.toFinset, f x := by
  rw [List.sum_toFinset f hnd]
  have hmap : l.map f = List.ofFn (fun t : Fin l.length ↦ f l[t.val]) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  rw [hmap, List.sum_ofFn]

private theorem mlaN1_append {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {l₁ l₂ : List (Fin n)} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) :
    mlaN1 G (l₁ ++ l₂) =
      mlaN1 G l₁ + mlaN1 G l₂ + mlaN3 G l₂.toFinset l₁ + mlaN2 G l₁.toFinset l₂ +
        graphCut G l₁.toFinset l₂.toFinset := by
  unfold mlaN1
  rw [sum_fin_append l₁ l₂]
  have hleft :
      (∑ t₁ : Fin l₁.length,
        ∑ t₂ : Fin (l₁ ++ l₂).length with (⟨t₁.val, by simp; omega⟩ : Fin (l₁ ++ l₂).length) < t₂,
          if G.Adj (l₁ ++ l₂)[t₁.val] (l₁ ++ l₂)[t₂.val] then t₂.val - t₁.val else 0) =
      (∑ t₁ : Fin l₁.length, ∑ t₂ : Fin l₁.length with t₁ < t₂,
        if G.Adj l₁[t₁.val] l₁[t₂.val] then t₂.val - t₁.val else 0) +
      (∑ t₁ : Fin l₁.length, ∑ t₂ : Fin l₂.length,
        if G.Adj l₁[t₁.val] l₂[t₂.val] then l₁.length + t₂.val - t₁.val else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    simp_rw [Finset.sum_filter]
    rw [sum_fin_append l₁ l₂]
    congr 1
    · refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
      simp only [Fin.lt_def, List.getElem_append_left t₁.isLt, List.getElem_append_left t₂.isLt]
    · refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
      have hlt : t₁.val < l₁.length + t₂.val := by omega
      simp only [Fin.lt_def, hlt, ↓reduceIte, List.getElem_append_left t₁.isLt,
        List.getElem_append_right (Nat.le_add_right l₁.length t₂.val), Nat.add_sub_cancel_left]
  have hright :
      (∑ t₁ : Fin l₂.length,
        ∑ t₂ : Fin (l₁ ++ l₂).length with
          (⟨l₁.length + t₁.val, by simp⟩ : Fin (l₁ ++ l₂).length) < t₂,
          if G.Adj (l₁ ++ l₂)[l₁.length + t₁.val] (l₁ ++ l₂)[t₂.val]
          then t₂.val - (l₁.length + t₁.val) else 0) =
      ∑ t₁ : Fin l₂.length, ∑ t₂ : Fin l₂.length with t₁ < t₂,
        if G.Adj l₂[t₁.val] l₂[t₂.val] then t₂.val - t₁.val else 0 := by
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    simp_rw [Finset.sum_filter]
    rw [sum_fin_append l₁ l₂]
    dsimp only
    have hzero :
        (∑ t₂ : Fin l₁.length,
          if (⟨l₁.length + t₁.val, by simp⟩ : Fin (l₁ ++ l₂).length) <
            ⟨t₂.val, by simp; omega⟩
          then if G.Adj (l₁ ++ l₂)[l₁.length + t₁.val] (l₁ ++ l₂)[t₂.val]
            then t₂.val - (l₁.length + t₁.val) else 0
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun t₂ _ ↦ ?_
      have hnot : ¬ l₁.length + t₁.val < t₂.val := by omega
      simp [Fin.lt_def, hnot]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    have hlt_iff : l₁.length + t₁.val < l₁.length + t₂.val ↔ t₁.val < t₂.val :=
      Nat.add_lt_add_iff_left
    simp only [Fin.lt_def, hlt_iff,
      List.getElem_append_right (Nat.le_add_right l₁.length t₁.val),
      List.getElem_append_right (Nat.le_add_right l₁.length t₂.val),
      Nat.add_sub_cancel_left, Nat.add_sub_add_left]
  have hcross :
      (∑ t₁ : Fin l₁.length, ∑ t₂ : Fin l₂.length,
        if G.Adj l₁[t₁.val] l₂[t₂.val] then l₁.length + t₂.val - t₁.val else 0) =
      mlaN3 G l₂.toFinset l₁ + mlaN2 G l₁.toFinset l₂ + graphCut G l₁.toFinset l₂.toFinset := by
    have hsplit : ∀ (t₁ : Fin l₁.length) (t₂ : Fin l₂.length),
        (if G.Adj l₁[t₁.val] l₂[t₂.val] then l₁.length + t₂.val - t₁.val else 0) =
        (if G.Adj l₁[t₁.val] l₂[t₂.val] then l₁.length - 1 - t₁.val else 0) +
        (if G.Adj l₁[t₁.val] l₂[t₂.val] then t₂.val else 0) +
        (if G.Adj l₁[t₁.val] l₂[t₂.val] then 1 else 0) := by
      intro t₁ t₂
      split_ifs
      · omega
      · rfl
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h3 : (∑ t₁ : Fin l₁.length, ∑ t₂ : Fin l₂.length,
        if G.Adj l₁[t₁.val] l₂[t₂.val] then l₁.length - 1 - t₁.val else 0) =
        mlaN3 G l₂.toFinset l₁ := by
      unfold mlaN3
      refine Finset.sum_congr rfl fun t₁ _ ↦
        sum_nodup_getElem h₂ (fun w ↦ if G.Adj l₁[t₁.val] w then l₁.length - 1 - t₁.val else 0)
    have h2 : (∑ t₁ : Fin l₁.length, ∑ t₂ : Fin l₂.length,
        if G.Adj l₁[t₁.val] l₂[t₂.val] then t₂.val else 0) = mlaN2 G l₁.toFinset l₂ := by
      rw [Finset.sum_comm]
      unfold mlaN2
      refine Finset.sum_congr rfl fun t₂ _ ↦
        sum_nodup_getElem h₁ (fun u ↦ if G.Adj u l₂[t₂.val] then t₂.val else 0)
    have hc : (∑ t₁ : Fin l₁.length, ∑ t₂ : Fin l₂.length,
        if G.Adj l₁[t₁.val] l₂[t₂.val] then 1 else 0) = graphCut G l₁.toFinset l₂.toFinset := by
      unfold graphCut
      rw [← sum_nodup_getElem h₁]
      refine Finset.sum_congr rfl fun t₁ _ ↦
        sum_nodup_getElem h₂ (fun v ↦ if G.Adj l₁[t₁.val] v then 1 else 0)
    rw [h3, h2, hc]
  dsimp only
  rw [hleft, hright, hcross]
  omega

private theorem mlaN2_append {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) {l₁ l₂ : List (Fin n)} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) :
    mlaN2 G L (l₁ ++ l₂) =
      mlaN2 G L l₁ + mlaN2 G L l₂ + l₁.toFinset.card * graphCut G L l₂.toFinset := by
  unfold mlaN2
  rw [sum_fin_append l₁ l₂]
  dsimp only
  have hleft :
      (∑ t₁ : Fin l₁.length, ∑ u ∈ L, if G.Adj u (l₁ ++ l₂)[t₁.val] then t₁.val else 0) =
      ∑ t₁ : Fin l₁.length, ∑ u ∈ L, if G.Adj u l₁[t₁.val] then t₁.val else 0 := by
    refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [List.getElem_append_left t₁.isLt]
  have hright :
      (∑ t₂ : Fin l₂.length, ∑ u ∈ L,
        if G.Adj u (l₁ ++ l₂)[l₁.length + t₂.val] then l₁.length + t₂.val else 0) =
      (∑ t₂ : Fin l₂.length, ∑ u ∈ L, if G.Adj u l₂[t₂.val] then t₂.val else 0) +
      l₁.toFinset.card * graphCut G L l₂.toFinset := by
    have hsplit : ∀ (t₂ : Fin l₂.length) (u : Fin n),
        (if G.Adj u (l₁ ++ l₂)[l₁.length + t₂.val] then l₁.length + t₂.val else 0) =
        (if G.Adj u l₂[t₂.val] then t₂.val else 0) +
        (if G.Adj u l₂[t₂.val] then l₁.length else 0) := by
      intro t₂ u
      simp only [List.getElem_append_right (Nat.le_add_right l₁.length t₂.val),
        Nat.add_sub_cancel_left]
      split_ifs <;> omega
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [List.toFinset_card_of_nodup h₁, graphCut, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, ← sum_nodup_getElem h₂]
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    split_ifs <;> simp
  rw [hleft, hright]
  omega

private theorem mlaN3_append {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Finset (Fin n)) {l₁ l₂ : List (Fin n)} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) :
    mlaN3 G R (l₁ ++ l₂) =
      mlaN3 G R l₁ + mlaN3 G R l₂ + l₂.toFinset.card * graphCut G l₁.toFinset R := by
  unfold mlaN3
  rw [sum_fin_append l₁ l₂]
  dsimp only
  have hright :
      (∑ t₂ : Fin l₂.length, ∑ w ∈ R,
        if G.Adj (l₁ ++ l₂)[l₁.length + t₂.val] w
        then (l₁ ++ l₂).length - 1 - (l₁.length + t₂.val) else 0) =
      ∑ t₂ : Fin l₂.length, ∑ w ∈ R, if G.Adj l₂[t₂.val] w then l₂.length - 1 - t₂.val else 0 := by
    refine Finset.sum_congr rfl fun t₂ _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [List.getElem_append_right (Nat.le_add_right l₁.length t₂.val),
      Nat.add_sub_cancel_left, List.length_append]
    have heq : l₁.length + l₂.length - 1 - (l₁.length + t₂.val) = l₂.length - 1 - t₂.val := by
      omega
    rw [heq]
  have hleft :
      (∑ t₁ : Fin l₁.length, ∑ w ∈ R,
        if G.Adj (l₁ ++ l₂)[t₁.val] w then (l₁ ++ l₂).length - 1 - t₁.val else 0) =
      (∑ t₁ : Fin l₁.length, ∑ w ∈ R, if G.Adj l₁[t₁.val] w then l₁.length - 1 - t₁.val else 0) +
      l₂.toFinset.card * graphCut G l₁.toFinset R := by
    have hsplit : ∀ (t₁ : Fin l₁.length) (w : Fin n),
        (if G.Adj (l₁ ++ l₂)[t₁.val] w then (l₁ ++ l₂).length - 1 - t₁.val else 0) =
        (if G.Adj l₁[t₁.val] w then l₁.length - 1 - t₁.val else 0) +
        (if G.Adj l₁[t₁.val] w then l₂.length else 0) := by
      intro t₁ w
      rw [List.getElem_append_left t₁.isLt, List.length_append]
      split_ifs
      · omega
      · rfl
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [List.toFinset_card_of_nodup h₂, graphCut, Finset.mul_sum, ← sum_nodup_getElem h₁]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> simp
  rw [hleft, hright]
  omega

/-- Minimum Linear Arrangement fulfills the decomposition property (`arXiv:2502.00841` Section 3.1,
Figures 1–2). -/
def decomposition_minLinearArrangement {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Decomposition (minLinearArrangementObj G) where
  g := mlaG G
  h := mlaH G
  root_eq σ := by
    unfold mlaG mlaN1 mlaN2 mlaN3 minLinearArrangementObj
    simp only [Finset.sum_empty, Finset.sum_const_zero, add_zero]
    rw [subperm_full]
    have hlen : ((List.finRange n).map σ).length = n := by simp
    let e : Fin n ≃ Fin ((List.finRange n).map σ).length := finCongr hlen.symm
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.sum_filter]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [e, finCongr_apply, Fin.lt_def, Fin.val_cast, List.getElem_map, List.getElem_finRange]
    congr 2
  split_eq σ i s j his hsj _ := by
    set l₁ := subperm σ i s
    set l₂ := subperm σ (s + 1) j
    have hnd₁ : l₁.Nodup := subperm_nodup σ i s
    have hnd₂ : l₂.Nodup := subperm_nodup σ (s + 1) j
    have hS₁ : l₁.toFinset = midSet σ i s := subperm_toFinset σ i s
    have hS₂ : l₂.toFinset = midSet σ (s + 1) j := subperm_toFinset σ (s + 1) j
    have hdisjL : Disjoint (leftSet σ i) (midSet σ i s) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_leftSet] at hx1
      rw [mem_midSet] at hx2
      omega
    have hdisjR : Disjoint (midSet σ (s + 1) j) (rightSet σ j) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_midSet] at hx1
      rw [mem_rightSet] at hx2
      omega
    have hN2_union : mlaN2 G (leftSet σ (s + 1)) l₂ =
        mlaN2 G (leftSet σ i) l₂ + mlaN2 G (midSet σ i s) l₂ := by
      unfold mlaN2
      rw [leftSet_union_midSet σ (i := i) (s := s) (by omega)]
      simp_rw [Finset.sum_union hdisjL, Finset.sum_add_distrib]
    have hN3_union : mlaN3 G (rightSet σ s) l₁ =
        mlaN3 G (midSet σ (s + 1) j) l₁ + mlaN3 G (rightSet σ j) l₁ := by
      unfold mlaN3
      rw [midSet_union_rightSet σ (s := s) (j := j) (by omega)]
      simp_rw [Finset.sum_union hdisjR, Finset.sum_add_distrib]
    unfold mlaG mlaH
    rw [subperm_split σ (i := i) (s := s) (j := j) (by omega) (by omega), mlaN1_append G hnd₁ hnd₂,
      mlaN2_append G (leftSet σ i) hnd₁ hnd₂, mlaN3_append G (rightSet σ j) hnd₁ hnd₂,
      hN2_union, hN3_union, hS₁, hS₂]
    omega

/-- Minimum Linear Arrangement is decomposable. -/
theorem isDecomposable_minLinearArrangement {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsDecomposable (minLinearArrangementObj G) :=
  IsDecomposable.of_decomposition (decomposition_minLinearArrangement G)

/-! ### Example 3: Single-Machine Sum of Completion Times `1|prec|∑ C_j` (Section 3.1) -/

/-- Sum of completion times for a subpermutation `l` given the set `L` of jobs preceding it. -/
def listCompletionSum {n : ℕ} (p : Fin n → ℕ) (L : Finset (Fin n)) (l : List (Fin n)) : ℕ :=
  (∑ u ∈ L, p u) * l.length +
    ∑ t : Fin l.length, ∑ s : Fin l.length with s ≤ t, p l[s.val]

/-- Precedence penalty on a list `l` in `WithTop ℕ`: `⊤` if any earlier job must follow a later
job according to `prec`, and `0` otherwise. -/
def precPenalty {n : ℕ} (prec : Fin n → Fin n → Prop) [DecidableRel prec]
    (l : List (Fin n)) : WithTop ℕ :=
  orderedPairSum (fun u v ↦ if prec v u then (⊤ : WithTop ℕ) else 0) l

/-- Single-machine Sum of Completion Times `1|prec|∑ C_j` objective (`arXiv:2502.00841`
Section 3.1) in `WithTop ℕ`: equals `⊤` if any precedence constraint `(u, v)` is violated (`v`
before `u`), and otherwise equals `∑_{r=0}^{n-1} ∑_{t ≤ r} p(σ t)`. -/
def completionTimeObj {n : ℕ} (p : Fin n → ℕ) (prec : Fin n → Fin n → Prop) [DecidableRel prec]
    (σ : Equiv.Perm (Fin n)) : WithTop ℕ :=
  ((∑ r : Fin n, ∑ t : Fin n with t ≤ r, p (σ t) : ℕ) : WithTop ℕ) +
    ∑ i : Fin n, ∑ j : Fin n with i < j, if prec (σ j) (σ i) then (⊤ : WithTop ℕ) else 0

/-- Explicit formula for `completionTimeObj`. -/
theorem completionTimeObj_eq {n : ℕ} (p : Fin n → ℕ) (prec : Fin n → Fin n → Prop)
    [DecidableRel prec] (σ : Equiv.Perm (Fin n)) :
    completionTimeObj p prec σ =
      ((∑ r : Fin n, ∑ t : Fin n with t ≤ r, p (σ t) : ℕ) : WithTop ℕ) +
        ∑ i : Fin n, ∑ j : Fin n with i < j,
          if prec (σ j) (σ i) then (⊤ : WithTop ℕ) else 0 := by
  rfl

private theorem listCompletionSum_append {n : ℕ} (p : Fin n → ℕ) (L : Finset (Fin n))
    {l₁ l₂ : List (Fin n)} (h₁ : l₁.Nodup) (hdisj : Disjoint L l₁.toFinset) :
    listCompletionSum p L (l₁ ++ l₂) =
      listCompletionSum p L l₁ + listCompletionSum p (L ∪ l₁.toFinset) l₂ := by
  unfold listCompletionSum
  rw [sum_fin_append l₁ l₂, Finset.sum_union hdisj]
  have hleft :
      (∑ t₁ : Fin l₁.length,
        ∑ s : Fin (l₁ ++ l₂).length with s ≤ ⟨t₁.val, by simp; omega⟩,
          p (l₁ ++ l₂)[s.val]) =
      ∑ t₁ : Fin l₁.length, ∑ s : Fin l₁.length with s ≤ t₁, p l₁[s.val] := by
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    simp_rw [Finset.sum_filter]
    rw [sum_fin_append l₁ l₂]
    dsimp only
    have hzero :
        (∑ s : Fin l₂.length,
          if (⟨l₁.length + s.val, by simp⟩ : Fin (l₁ ++ l₂).length) ≤
            ⟨t₁.val, by simp; omega⟩
          then p (l₁ ++ l₂)[l₁.length + s.val] else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hnot : ¬ l₁.length + s.val ≤ t₁.val := by omega
      simp [Fin.le_def, hnot]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Fin.le_def, List.getElem_append_left s.isLt]
  have hright :
      (∑ t₂ : Fin l₂.length,
        ∑ s : Fin (l₁ ++ l₂).length with s ≤ ⟨l₁.length + t₂.val, by simp⟩,
          p (l₁ ++ l₂)[s.val]) =
      (∑ u ∈ l₁.toFinset, p u) * l₂.length +
      ∑ t₂ : Fin l₂.length, ∑ s : Fin l₂.length with s ≤ t₂, p l₂[s.val] := by
    have hstep : ∀ t₂ : Fin l₂.length,
        (∑ s : Fin (l₁ ++ l₂).length with s ≤ ⟨l₁.length + t₂.val, by simp⟩,
          p (l₁ ++ l₂)[s.val]) =
        (∑ u ∈ l₁.toFinset, p u) + ∑ s : Fin l₂.length with s ≤ t₂, p l₂[s.val] := by
      intro t₂
      simp_rw [Finset.sum_filter]
      rw [sum_fin_append l₁ l₂]
      dsimp only
      congr 1
      · rw [← sum_nodup_getElem h₁]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hle : s.val ≤ l₁.length + t₂.val := by omega
        simp only [Fin.le_def, hle, ↓reduceIte, List.getElem_append_left s.isLt]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hle_iff : l₁.length + s.val ≤ l₁.length + t₂.val ↔ s.val ≤ t₂.val :=
          Nat.add_le_add_iff_left
        simp only [Fin.le_def, hle_iff,
          List.getElem_append_right (Nat.le_add_right l₁.length s.val), Nat.add_sub_cancel_left]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm l₂.length]
  rw [hleft, hright, List.length_append]
  ring

/-- Single-machine Sum of Completion Times `1|prec|∑ C_j` fulfills the decomposition property
(`arXiv:2502.00841` Section 3.1). -/
def decomposition_completionTime {n : ℕ} (p : Fin n → ℕ)
    (prec : Fin n → Fin n → Prop) [DecidableRel prec] :
    Decomposition (completionTimeObj p prec) where
  g _ _ L _ l := (listCompletionSum p L l : WithTop ℕ) + precPenalty prec l
  h _ _ S₁ S₂ := ∑ u ∈ S₁, ∑ v ∈ S₂, if prec v u then (⊤ : WithTop ℕ) else 0
  root_eq σ := by
    unfold completionTimeObj listCompletionSum precPenalty
    simp only [Finset.sum_empty, zero_mul, zero_add]
    congr 1
    · congr 1
      rw [subperm_full]
      have hlen : ((List.finRange n).map σ).length = n := by simp
      let e : Fin n ≃ Fin ((List.finRange n).map σ).length := finCongr hlen.symm
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [Finset.sum_filter]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [e, finCongr_apply, Fin.le_def, Fin.val_cast, List.getElem_map,
        List.getElem_finRange]
      have ht : (Fin.cast (List.length_finRange) ⟨t.val, by simp⟩ : Fin n) = t := Fin.ext rfl
      rw [ht]
    · exact (orderedPairSum_subperm_full
        (fun u v ↦ if prec v u then (⊤ : WithTop ℕ) else 0) σ).symm
  split_eq σ i s j his hsj _ := by
    set l₁ := subperm σ i s
    set l₂ := subperm σ (s + 1) j
    have hnd₁ : l₁.Nodup := subperm_nodup σ i s
    have hnd₂ : l₂.Nodup := subperm_nodup σ (s + 1) j
    have hS₁ : l₁.toFinset = midSet σ i s := subperm_toFinset σ i s
    have hS₂ : l₂.toFinset = midSet σ (s + 1) j := subperm_toFinset σ (s + 1) j
    have hdisjL : Disjoint (leftSet σ i) l₁.toFinset := by
      rw [hS₁, Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_leftSet] at hx1
      rw [mem_midSet] at hx2
      omega
    have hL : leftSet σ (s + 1) = leftSet σ i ∪ l₁.toFinset := by
      rw [hS₁]
      exact leftSet_union_midSet σ (i := i) (s := s) (by omega)
    rw [subperm_split σ (i := i) (s := s) (j := j) (by omega) (by omega),
      listCompletionSum_append p (leftSet σ i) hnd₁ hdisjL,
      ← hL, precPenalty, orderedPairSum_append,
      crossSum_eq_finset _ hnd₁ hnd₂, hS₁, hS₂]
    push_cast
    simp only [precPenalty]
    ac_rfl

/-- Single-machine Sum of Completion Times `1|prec|∑ C_j` is decomposable. -/
theorem isDecomposable_completionTime {n : ℕ} (p : Fin n → ℕ)
    (prec : Fin n → Fin n → Prop) [DecidableRel prec] :
    IsDecomposable (completionTimeObj p prec) :=
  IsDecomposable.of_decomposition (decomposition_completionTime p prec)

/-! ### Example 4: Traveling Salesperson Problem (TSP, Section 3.2) -/

/-- Open Hamiltonian path TSP cost `∑_{r=0}^{n-2} d(v_{σ r}, v_{σ (r+1)})`. -/
def openTspObj {n : ℕ} (d : Fin n → Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ r : Fin n, if h : 0 < r.val then d (σ ⟨r.val - 1, by omega⟩) (σ r) else 0

/-- Explicit formula for `openTspObj`. -/
theorem openTspObj_eq {n : ℕ} (d : Fin n → Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    openTspObj d σ =
      ∑ r : Fin n, if h : 0 < r.val then d (σ ⟨r.val - 1, by omega⟩) (σ r) else 0 := by rfl

/-- Cyclic TSP objective (`arXiv:2502.00841` Section 3.2):
`∑_{i=0}^{n-1} d(v_{σ i}, v_{σ ((i + 1) mod n)})`. -/
def cyclicTspObj {n : ℕ} (d : Fin n → Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, d (σ i) (σ ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩)

/-- Explicit formula for `cyclicTspObj`. -/
theorem cyclicTspObj_eq {n : ℕ} (d : Fin n → Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    cyclicTspObj d σ =
      ∑ i : Fin n, d (σ i) (σ ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩) := by rfl

/-- Start-pinned cyclic TSP objective in `WithTop ℕ`: restricts to permutations starting at `u`
(`σ 0 = u`, costing `⊤` otherwise), turning cyclic TSP into a `1`-local objective. -/
def pinnedCyclicTspObj {n : ℕ} (hn : 0 < n) (d : Fin n → Fin n → ℕ) (u : Fin n)
    (σ : Equiv.Perm (Fin n)) : WithTop ℕ :=
  if σ ⟨0, hn⟩ = u then (cyclicTspObj d σ : WithTop ℕ) else ⊤

/-- When `σ 0 = u`, `pinnedCyclicTspObj hn d u σ` equals `(cyclicTspObj d σ : WithTop ℕ)`. -/
theorem pinnedCyclicTspObj_eq_of_eq {n : ℕ} (hn : 0 < n) (d : Fin n → Fin n → ℕ) {u : Fin n}
    {σ : Equiv.Perm (Fin n)} (h : σ ⟨0, hn⟩ = u) :
    pinnedCyclicTspObj hn d u σ = (cyclicTspObj d σ : WithTop ℕ) := by
  unfold pinnedCyclicTspObj
  simp [h]

/-- A finite upper bound on `pinnedCyclicTspObj` transfers directly to `cyclicTspObj`. -/
theorem cyclicTspObj_le_of_pinnedCyclicTspObj_le {n : ℕ} (hn : 0 < n) (d : Fin n → Fin n → ℕ)
    {u : Fin n} {σ : Equiv.Perm (Fin n)} {b : ℕ}
    (h : pinnedCyclicTspObj hn d u σ ≤ (b : WithTop ℕ)) :
    cyclicTspObj d σ ≤ b := by
  unfold pinnedCyclicTspObj at h
  split_ifs at h with hstart
  · exact WithTop.coe_le_coe.mp h
  · exact absurd h (not_le_of_gt (WithTop.coe_lt_top _))

/-- Local `1`-window cost for open-path TSP. -/
private def openTspLocalCost {n : ℕ} (d : Fin n → Fin n → ℕ) : List (Fin n) → ℕ
  | [x, y] => d x y
  | _ => 0

/-- Open-path TSP is position-independent `1`-local (`def:c-local`). -/
def cLocalPosIndep_openTsp {n : ℕ} (d : Fin n → Fin n → ℕ) :
    CLocalPosIndep 1 (openTspObj d) where
  cost := openTspLocalCost d
  sum_eq σ := by
    unfold openTspObj
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [localWindow_eq_subperm]
    by_cases hr : 0 < r.val
    · have hsub : subperm σ (r.val - 1) r.val = [σ ⟨r.val - 1, by omega⟩, σ r] := by
        have hpair := subperm_pair σ (i := r.val - 1) (by omega)
        have h1 : r.val - 1 + 1 = r.val := by omega
        simpa only [h1, Fin.eta] using hpair
      simp [hr, hsub, openTspLocalCost]
    · have hr0 : r.val = 0 := by omega
      have hsing : subperm σ (r.val - 1) r.val = [σ r] := by
        have h1 : r.val - 1 = r.val := by omega
        rw [h1]
        simpa only [Fin.eta] using subperm_singleton σ r.isLt
      simp [hr, hsing, openTspLocalCost]

/-- Local `1`-window cost for start-pinned cyclic TSP (`arXiv:2502.00841` Section 3.2:
reformulating cyclic TSP to eliminate the wrap-around term `d(v_{σ n}, v_{σ 1})`). -/
private def pinnedTspLocalCost {n : ℕ} (d : Fin n → Fin n → ℕ) (u : Fin n)
    (r : Fin n) (w : List (Fin n)) : WithTop ℕ :=
  let startPen : WithTop ℕ :=
    if r.val = 0 then (if w = [u] then 0 else ⊤) else 0
  let stepCost : ℕ := match w with
    | [x, y] => d x y
    | _ => 0
  let closeCost : ℕ :=
    if r.val = n - 1 then
      match w.getLast? with
      | some z => d z u
      | none => 0
    else 0
  startPen + ((stepCost + closeCost : ℕ) : WithTop ℕ)

private theorem withTop_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((∑ i ∈ s, f i : ℕ) : WithTop ℕ) = ∑ i ∈ s, (f i : WithTop ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- Start-pinned cyclic TSP is `1`-local (`def:c-local`). -/
def cLocal_pinnedCyclicTsp {n : ℕ} (hn : 0 < n) (d : Fin n → Fin n → ℕ) (u : Fin n) :
    CLocal 1 (pinnedCyclicTspObj hn d u) where
  cost := pinnedTspLocalCost d u
  sum_eq σ := by
    have hsplit : ∀ r : Fin n, pinnedTspLocalCost d u r (localWindow 1 σ r) =
        (if r.val = 0 then if σ ⟨0, hn⟩ = u then (0 : WithTop ℕ) else ⊤ else 0) +
        (((if h : 0 < r.val then d (σ ⟨r.val - 1, by omega⟩) (σ r) else 0) +
          (if r.val = n - 1 then d (σ r) u else 0) : ℕ) : WithTop ℕ) := by
      intro r
      rw [localWindow_eq_subperm]
      unfold pinnedTspLocalCost
      by_cases hr : 0 < r.val
      · have hne0 : r.val ≠ 0 := by omega
        have hsub : subperm σ (r.val - 1) r.val = [σ ⟨r.val - 1, by omega⟩, σ r] := by
          have hpair := subperm_pair σ (i := r.val - 1) (by omega)
          have h1 : r.val - 1 + 1 = r.val := by omega
          simpa only [h1, Fin.eta] using hpair
        simp [hr, hne0, hsub]
      · have hr0 : r.val = 0 := by omega
        have hr_eq : r = ⟨0, hn⟩ := Fin.ext hr0
        subst hr_eq
        have hsing : subperm σ 0 0 = [σ ⟨0, hn⟩] := subperm_singleton σ hn
        simp [hsing]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hpen : (∑ r : Fin n,
        if r.val = 0 then if σ ⟨0, hn⟩ = u then (0 : WithTop ℕ) else ⊤ else 0) =
        if σ ⟨0, hn⟩ = u then 0 else ⊤ := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro r _ hne
        have : r.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpen]
    unfold pinnedCyclicTspObj
    by_cases hu : σ ⟨0, hn⟩ = u
    · simp only [hu, ↓reduceIte, zero_add]
      rw [← withTop_coe_sum]
      congr 1
      unfold cyclicTspObj
      rw [Finset.sum_add_distrib]
      have hclose : (∑ r : Fin n, if r.val = n - 1 then d (σ r) u else 0) =
          d (σ ⟨n - 1, by omega⟩) (σ ⟨0, hn⟩) := by
        rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
        · simp [hu]
        · intro r _ hne
          have : r.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hclose]
      have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hlast_mem]
      have hwrap : ((n - 1) + 1) % n = 0 := by
        rw [Nat.sub_add_cancel hn, Nat.mod_self]
      have hterm : d (σ ⟨n - 1, by omega⟩) (σ ⟨((n - 1) + 1) % n, Nat.mod_lt _ hn⟩) =
          d (σ ⟨n - 1, by omega⟩) (σ ⟨0, hn⟩) := by
        congr 2; exact Fin.ext hwrap
      rw [hterm, add_comm]
      congr 1
      have hzero_mem : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hzero_mem]
      simp only [lt_irrefl, ↓reduceDIte, zero_add]
      refine Finset.sum_bij (fun r hr ↦ ⟨r.val + 1, by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
        have hne : r.val ≠ n - 1 := fun h ↦ hr (Fin.ext h)
        omega⟩) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        omega
      · intro r₁ _ r₂ _ heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro r hr
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
        have hpos : 0 < r.val := Nat.pos_of_ne_zero (fun h ↦ hr (Fin.ext h))
        refine ⟨⟨r.val - 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        omega
      · intro r hr
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
        have hne : r.val ≠ n - 1 := fun h ↦ hr (Fin.ext h)
        have hlt : r.val + 1 < n := by omega
        have hpos : 0 < r.val + 1 := Nat.succ_pos _
        simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, Nat.mod_eq_of_lt hlt]
    · simp only [hu, ↓reduceIte, WithTop.top_add]

/-- Reduction of `k`-position-enhanced cyclic TSP to `min (k + 1) n` start-pinned `1`-local
instances: if `σ` is `k`-close, then `σ 0 ≤ k`, so optimizing `cyclicTspObj d` over `k`-close
permutations reduces to taking the minimum over `u : Fin n` with `u.val ≤ k` of the `1`-local
start-pinned problem `pinnedCyclicTspObj hn d u`. -/
theorem cyclicTsp_kClose_start_le {n k : ℕ} (hn : 0 < n) {σ : Equiv.Perm (Fin n)}
    (hk : IsKClose k σ) : (σ ⟨0, hn⟩).val ≤ k := by
  have h := hk.apply ⟨0, hn⟩
  simp only [CharP.cast_eq_zero, sub_zero, Int.natAbs_natCast] at h
  exact h

/-! ### Example 5: Social Welfare Maximization in Keyword Auctions with Externalities -/

/-- An instance of Social Welfare Maximization in Keyword Auctions with Externalities and
window size `c` (`arXiv:2502.00841` Section 3.2, following Fotakis–Krysta–Telelis 2011 and
Gatti–Rocco–Serafino–Ventre 2018). -/
structure KeywordAuctionInstance (n c : ℕ) where
  /-- Per-click valuation `v_i` of advertiser `i`. -/
  val : Fin n → ℝ
  /-- Intrinsic click probability `q_i ∈ (0, 1]` of ad `i`. -/
  clickProb : Fin n → ℝ
  /-- Slot click-through rate `λ_r` for slot `r`. -/
  slotCtr : Fin n → ℝ
  /-- Externality influence `w_{ji}(d)` of ad `j` on ad `i` at slot distance `d`. -/
  influence : Fin n → Fin n → ℕ → ℝ
  /-- Window-size cutoff: `w_{ji}(x) = 0` whenever `x = 0` or `x > c`. -/
  influence_window : ∀ j i x, x = 0 ∨ c < x → influence j i x = 0

/-- Overall click-through factor `Q_i(π)` of ad `i` under ad-to-slot assignment `π`
(`arXiv:2502.00841` Section 3.2, positive externalities formula). Note that for `π i = 0`
(the top slot), the product over `ℓ ∈ [max(0 - c, 0), 0)` is empty (equivalently the single
self-factor with `d = 0` equals `1` since `w_{ii}(0) = 0`), yielding `Q_i(π) = q_i`. -/
def overallClickProb {n c : ℕ} (inst : KeywordAuctionInstance n c)
    (π : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  1 - (1 - inst.clickProb i) *
    ∏ ℓ ∈ (Finset.univ : Finset (Fin n)).filter
        (fun ℓ ↦ (π i).val - c ≤ ℓ.val ∧ ℓ.val < (π i).val),
      (1 - inst.clickProb (π.symm ℓ) * inst.influence (π.symm ℓ) i ((π i).val - ℓ.val))

/-- Expected social welfare `∑_i v_i λ_{π(i)} Q_i(π)` under ad-to-slot assignment `π`. -/
def keywordAuctionWelfare {n c : ℕ} (inst : KeywordAuctionInstance n c)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, inst.val i * inst.slotCtr (π i) * overallClickProb inst π i

/-- Slot-ordered expected social welfare as a function of slot-to-ad permutation `σ = π⁻¹`,
where `σ r` is the ad placed in slot `r`. -/
def keywordAuctionWelfareSlot {n c : ℕ} (inst : KeywordAuctionInstance n c)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  keywordAuctionWelfare inst σ.symm

/-- Local `c`-window contribution at slot `r` for Keyword Auctions with Externalities. -/
private def keywordAuctionLocalCost {n c : ℕ} (inst : KeywordAuctionInstance n c)
    (r : Fin n) (w : List (Fin n)) : ℝ :=
  match w.getLast? with
  | none => 0
  | some a =>
    inst.val a * inst.slotCtr r *
      (1 - (1 - inst.clickProb a) *
        ∏ t : Fin (w.length - 1),
          (1 - inst.clickProb w[t.val] *
            inst.influence w[t.val] a (w.length - 1 - t.val)))

/-- Social Welfare Maximization in Keyword Auctions with Externalities and window size `c`
is `c`-local (`arXiv:2502.00841` Section 3.2). -/
def cLocal_keywordAuction {n c : ℕ} (inst : KeywordAuctionInstance n c) :
    CLocal c (keywordAuctionWelfareSlot inst) where
  cost := keywordAuctionLocalCost inst
  sum_eq σ := by
    unfold keywordAuctionWelfareSlot keywordAuctionWelfare
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [localWindow_eq_subperm]
    unfold overallClickProb keywordAuctionLocalCost
    simp only [Equiv.symm_apply_apply]
    set i₀ := r.val - c
    have hi₀r : i₀ ≤ r.val := Nat.sub_le r.val c
    have hlen : (subperm σ i₀ r.val).length = r.val + 1 - i₀ := subperm_length σ hi₀r r.isLt
    have hlast : (subperm σ i₀ r.val).getLast? = some (σ r) := by
      rw [List.getLast?_eq_getElem?]
      have hidx : (subperm σ i₀ r.val).length - 1 < (subperm σ i₀ r.val).length := by omega
      rw [List.getElem?_eq_getElem hidx, subperm_getElem σ hi₀r r.isLt]
      congr 2
      exact Fin.ext (by simp only [hlen]; omega)
    rw [hlast]
    dsimp only
    refine congrArg (fun x ↦
      inst.val (σ r) * inst.slotCtr r * (1 - (1 - inst.clickProb (σ r)) * x)) ?_
    refine Finset.prod_bij
      (fun ℓ hℓ ↦ (⟨ℓ.val - i₀, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        omega⟩ : Fin ((subperm σ i₀ r.val).length - 1))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ₁ hℓ₂
      have := congrArg Fin.val heq
      exact Fin.ext (by dsimp only at this; omega)
    · intro t _
      have ht : t.val < r.val - i₀ := by have := t.isLt; omega
      refine ⟨⟨i₀ + t.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Nat.le_add_right _ _, by omega⟩
      · exact Fin.ext (by dsimp only; omega)
    · intro ℓ hℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
      simp only [Equiv.symm_symm]
      have hidx : ℓ.val - i₀ < (subperm σ i₀ r.val).length := by omega
      have hget : (subperm σ i₀ r.val)[ℓ.val - i₀]'hidx = σ ℓ := by
        rw [subperm_getElem σ hi₀r r.isLt]
        congr 1
        exact Fin.ext (by dsimp only; omega)
      have hdist : (subperm σ i₀ r.val).length - 1 - (ℓ.val - i₀) = r.val - ℓ.val := by
        rw [hlen]; omega
      simp only [hget, hdist]

/-- Keyword Auctions with Externalities and window size `c` is `c`-local. -/
theorem isCLocal_keywordAuction {n c : ℕ} (inst : KeywordAuctionInstance n c) :
    IsCLocal c (keywordAuctionWelfareSlot inst) :=
  IsCLocal.of_cLocal (cLocal_keywordAuction inst)

end Papers.arxiv_2502_00841
