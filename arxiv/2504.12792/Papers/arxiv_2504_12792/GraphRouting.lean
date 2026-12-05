module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mahdi Shavarani, Bela Vizvari, Kovacs
   Gergely, "Open Loop Layout Optimization: Feasible Path Planning and Exact Door-to-Door
   Distance Calculation", arXiv:2504.12792 (v1), https://arxiv.org/abs/2504.12792v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Nodup
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Node–Arc Incidence Flow Conservation, Big-M Routing, and Floyd–Warshall Exactness

This module develops the graph-routing and shortest-path theory underlying open loop facility
layout optimization with exact door-to-door distances:
1. **Directed walks and cycle pruning**: directed walks `DirWalk V u v`, real and `ℝ≥0∞` walk
   costs, cycle pruning to simple walks of length `< Fintype.card V`, and exact attainment of
   `minWalkEDist` and `minWalkDist` on finite vertex sets.
2. **Node–arc incidence LP duality and Big-$M$ forbidden-arc exactness**: node–arc divergence
   `incidenceOp`, feasible unit $u \to v$ arc flows `IsFeasibleArcFlow`, LP duality
   `minWalkDist_le_arcFlowCost`, exact attainment `isLeast_arcFlowCost`, multi-commodity
   door-to-door equivalence `isLeast_weightedFlowObjective`, and Big-$M$ penalty exactness
   `minWalkDist_eq_of_bigM_penalty`.
3. **Floyd–Warshall all-pairs shortest-path exactness**: dynamic-programming stages
   `floydWarshallStage` and full update `floydWarshall`, stage invariant
   `floydWarshallStage_eq_iInf_internalLt`, and exactness `floydWarshall_eq_minWalkEDist` and
   `floydWarshallEquiv_eq_minWalkEDist`.

## Main declarations

* `Papers.arxiv_2504_12792.DirWalk`, `Papers.arxiv_2504_12792.exists_nodup_dirWalk`
* `Papers.arxiv_2504_12792.minWalkEDist`, `Papers.arxiv_2504_12792.minWalkDist`
* `Papers.arxiv_2504_12792.IsFeasibleArcFlow`, `Papers.arxiv_2504_12792.arcFlowCost`,
  `Papers.arxiv_2504_12792.minWalkDist_le_arcFlowCost`,
  `Papers.arxiv_2504_12792.isLeast_arcFlowCost`,
  `Papers.arxiv_2504_12792.isLeast_weightedFlowObjective`
* `Papers.arxiv_2504_12792.minWalkDist_eq_of_bigM_penalty`
* `Papers.arxiv_2504_12792.floydWarshallStage_eq_iInf_internalLt`,
  `Papers.arxiv_2504_12792.floydWarshall_eq_minWalkEDist`,
  `Papers.arxiv_2504_12792.floydWarshallEquiv_eq_minWalkEDist`

## Source correspondence

* `main.tex`, `\label{e171}`
  (lines 164–166, 206, 212–214): weighted multi-commodity flow objective
  $\min \sum_{i,j} F_{ij} \mathbf{d}_{ij}^{\mathsf{T}} \mathbf{g}_{ij}$ subject to
  $\mathbf{A}\mathbf{g}_{ij} = \mathbf{e}_{i_5} - \mathbf{e}_{j_5}$, $\mathbf{g}_{ij} \ge 0$, and
  Big-$M$ penalties (`IsFeasibleArcFlow`, `isLeast_weightedFlowObjective`,
  `minWalkDist_eq_of_bigM_penalty`).
* `main.tex`, `\label{solution_method}` (Section 5.2,
  lines 286–289): Floyd–Warshall shortest-path matrix $d_{ij}$ and total weighted door-to-door
  objective $Z = \sum_{i,j} w_{ij} d_{ij}$ (`floydWarshall`, `floydWarshall_eq_minWalkEDist`,
  `floydWarshallEquiv_eq_minWalkEDist`, `isLeast_weightedFlowObjective_floydWarshall`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2504_12792

/-! ### Directed Walks and Structural Operations -/

/-- A directed walk on the complete directed graph over vertex type `V` from `u` to `w`. -/
inductive DirWalk (V : Type*) : V → V → Type _ where
  /-- The zero-step trivial walk at vertex `u`. -/
  | nil (u : V) : DirWalk V u u
  /-- Prepend a directed step `(u, v)` to a walk from `v` to `w`. -/
  | cons (u : V) {v w : V} (rest : DirWalk V v w) : DirWalk V u w

namespace DirWalk
section Basic
variable {V : Type*}

/-- A single-edge directed walk from `u` to `v`. -/
def single (u v : V) : DirWalk V u v := cons u (nil v)

/-- Number of directed steps in a walk. -/
def length : ∀ {u v : V}, DirWalk V u v → ℕ
  | _, _, nil _ => 0
  | _, _, cons _ rest => rest.length + 1

@[simp, grind =] theorem length_nil (u : V) : (nil u).length = 0 := rfl
@[simp, grind =] theorem length_cons (u : V) {v w : V} (rest : DirWalk V v w) :
    (cons u rest).length = rest.length + 1 := rfl
@[simp, grind =] theorem length_single (u v : V) : (single u v).length = 1 := rfl

/-- Concatenation of two compatible directed walks. -/
def append : ∀ {u v w : V}, DirWalk V u v → DirWalk V v w → DirWalk V u w
  | _, _, _, nil _, W₂ => W₂
  | _, _, _, cons u rest, W₂ => cons u (rest.append W₂)

@[simp, grind =] theorem nil_append {u v : V} (W : DirWalk V u v) : (nil u).append W = W := rfl
@[simp, grind =] theorem cons_append (u : V) {v w z : V} (W₁ : DirWalk V v w)
    (W₂ : DirWalk V w z) : (cons u W₁).append W₂ = cons u (W₁.append W₂) := rfl
@[simp, grind =] theorem append_nil : ∀ {u v : V} (W : DirWalk V u v), W.append (nil v) = W
  | _, _, nil _ => rfl
  | _, _, cons u rest => congrArg (cons u) (append_nil rest)
@[simp, grind =] theorem length_append : ∀ {u v w : V} (W₁ : DirWalk V u v) (W₂ : DirWalk V v w),
    (W₁.append W₂).length = W₁.length + W₂.length
  | _, _, _, nil _, W₂ => by simp
  | _, _, _, cons _ rest, W₂ => by simp [length_append rest W₂, Nat.add_right_comm]

/-- Ordered sequence of visited vertices of a walk, including both endpoints. -/
def support : ∀ {u v : V}, DirWalk V u v → List V
  | _, _, nil u => [u]
  | _, _, cons u rest => u :: rest.support

@[simp, grind =] theorem support_nil (u : V) : (nil u).support = [u] := rfl
@[simp, grind =] theorem support_cons (u : V) {v w : V} (rest : DirWalk V v w) :
    (cons u rest).support = u :: rest.support := rfl
@[simp, grind =] theorem support_single (u v : V) : (single u v).support = [u, v] := rfl
@[simp, grind =] theorem length_support :
    ∀ {u v : V} (W : DirWalk V u v), W.support.length = W.length + 1
  | _, _, nil _ => rfl
  | _, _, cons _ rest => congrArg Nat.succ (length_support rest)

private lemma start_mem_support : ∀ {u v : V} (W : DirWalk V u v), u ∈ W.support
  | _, _, nil _ => List.mem_singleton_self _
  | _, _, cons _ _ => List.mem_cons_self
private lemma support_ne_nil : ∀ {u v : V} (W : DirWalk V u v), W.support ≠ []
  | _, _, nil _ => List.cons_ne_nil _ _
  | _, _, cons _ _ => List.cons_ne_nil _ _
private lemma head_support : ∀ {u v : V} (W : DirWalk V u v), W.support.head (support_ne_nil W) = u
  | _, _, nil _ => rfl
  | _, _, cons _ _ => rfl

private lemma support_injective :
    ∀ {u v : V} {W₁ W₂ : DirWalk V u v}, W₁.support = W₂.support → W₁ = W₂
  | _, _, nil _, nil _, _ => rfl
  | _, _, nil _, cons _ _, h => by have := congrArg List.length h; simp at this
  | _, _, cons _ _, nil _, h => by have := congrArg List.length h; simp at this
  | _, _, cons u (v := x₁) rest₁, cons _ (v := x₂) rest₂, h => by
      injection h with _ hrest
      have hh : rest₁.support.head (support_ne_nil rest₁) =
          rest₂.support.head (support_ne_nil rest₂) := by simp_rw [hrest]
      have hx : x₁ = x₂ := by simpa [head_support] using hh
      subst hx; exact congrArg (cons u) (support_injective hrest)

private lemma mem_support_append : ∀ {u v w : V} (W₁ : DirWalk V u v) (W₂ : DirWalk V v w) {x : V},
    x ∈ (W₁.append W₂).support ↔ x ∈ W₁.support ∨ x ∈ W₂.support
  | _, _, _, nil _, W₂, _ => by
      simp only [nil_append, support_nil, List.mem_singleton]
      exact ⟨Or.inr, fun h ↦ h.elim (fun hx ↦ hx ▸ start_mem_support W₂) id⟩
  | _, _, _, cons _ rest, W₂, _ => by
      simp only [cons_append, support_cons, List.mem_cons, mem_support_append rest W₂, or_assoc]

private lemma mem_support_split {u v : V} (W : DirWalk V u v) {x : V} (hx : x ∈ W.support) :
    ∃ (W₁ : DirWalk V u x) (W₂ : DirWalk V x v), W₁.append W₂ = W := by
  induction W with
  | nil _ => rw [support_nil, List.mem_singleton] at hx; subst hx; exact ⟨nil x, nil x, rfl⟩
  | cons u rest ih =>
      rw [support_cons, List.mem_cons] at hx
      exact hx.elim (fun h ↦ h ▸ ⟨nil x, cons x rest, rfl⟩)
        fun hx ↦ let ⟨R₁, R₂, hR⟩ := ih hx; ⟨cons u R₁, R₂, congrArg (cons u) hR⟩

/-- Strictly internal vertices visited along a walk (excluding the initial and terminal steps). -/
def internalVertices : ∀ {u v : V}, DirWalk V u v → List V
  | _, _, nil _ => []
  | _, _, cons _ (nil _) => []
  | _, _, cons _ (cons v rest) => v :: (cons v rest).internalVertices

@[simp, grind =] theorem internalVertices_nil (u : V) : (nil u).internalVertices = [] := rfl
@[simp, grind =] theorem internalVertices_single (u v : V) :
    (single u v).internalVertices = [] := rfl
@[simp, grind =] theorem internalVertices_cons_nil (u v : V) :
    (cons u (nil v)).internalVertices = [] := rfl
@[simp, grind =] theorem internalVertices_cons_cons (u v : V) {w z : V} (rest : DirWalk V w z) :
    (cons u (cons v rest)).internalVertices = v :: (cons v rest).internalVertices := rfl

private lemma support_cons_eq_internalVertices : ∀ {u v w : V} (rest : DirWalk V v w),
    (cons u rest).support = u :: (cons u rest).internalVertices ++ [w]
  | _, _, _, nil _ => rfl
  | _, _, _, cons _ rest => by simp [support_cons_eq_internalVertices rest]

private lemma mem_internalVertices_append_right :
    ∀ {u v w : V} (W₁ : DirWalk V u v) (W₂ : DirWalk V v w) {x : V},
      x ∈ W₂.internalVertices → x ∈ (W₁.append W₂).internalVertices
  | _, _, _, nil _, _, _, hx => hx
  | _, _, _, cons _ (nil _), nil _, _, hx => by simp at hx
  | _, _, _, cons _ (nil _), cons _ _, _, hx => List.mem_cons_of_mem _ hx
  | _, _, _, cons u (@cons _ y _ _ tail), W₂, x, hx => by
      have hmem := mem_internalVertices_append_right (cons y tail) W₂ hx; rw [cons_append] at hmem
      change x ∈ (cons u (cons y (tail.append W₂))).internalVertices
      exact List.mem_cons_of_mem _ hmem

private lemma mem_internalVertices_append_subset :
    ∀ {u v w : V} (W₁ : DirWalk V u v) (W₂ : DirWalk V v w) {x : V},
      x ∈ (W₁.append W₂).internalVertices →
        x ∈ W₁.internalVertices ∨ x = v ∨ x ∈ W₂.internalVertices
  | _, _, _, nil _, _, _, hx => Or.inr (Or.inr hx)
  | _, _, _, cons _ (nil _), nil _, _, hx => by
      rw [cons_append, nil_append, internalVertices_cons_nil] at hx; simp at hx
  | _, _, _, cons _ (nil _), cons _ _, _, hx => by
      rw [cons_append, nil_append, internalVertices_cons_cons, List.mem_cons] at hx
      exact hx.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
  | _, _, _, cons u (@cons _ y _ _ tail), W₂, x, hx => by
      change x ∈ (cons u (cons y (tail.append W₂))).internalVertices at hx
      rw [internalVertices_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inl List.mem_cons_self
      · rw [← cons_append y tail W₂] at hx
        exact (mem_internalVertices_append_subset (cons y tail) W₂ hx).imp
          (List.mem_cons_of_mem _) id

private lemma mem_internalVertices_split : ∀ {u v : V} (W : DirWalk V u v) {x : V},
    x ∈ W.internalVertices → ∃ (W₁ : DirWalk V u x) (W₂ : DirWalk V x v),
      W₁.append W₂ = W ∧ W.internalVertices = W₁.internalVertices ++ x :: W₂.internalVertices
  | _, _, nil _, _, hx => by simp at hx
  | _, _, cons _ (nil _), _, hx => by rw [internalVertices_cons_nil] at hx; simp at hx
  | _, _, cons u (@cons _ y _ _ tail), x, hx => by
      rw [internalVertices_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨single u x, cons x tail, rfl, rfl⟩
      · obtain ⟨R₁, R₂, hR, hInt⟩ := mem_internalVertices_split (cons y tail) hx
        refine ⟨cons u R₁, R₂, congrArg (cons u) hR, ?_⟩
        cases R₁ with
        | nil _ => cases hR; rfl
        | cons _ _ => rw [cons_append] at hR; cases hR; exact congrArg (List.cons y) hInt

/-- Real-valued edge-cost functional of a directed walk. -/
noncomputable def cost (d : V → V → ℝ) : ∀ {u v : V}, DirWalk V u v → ℝ
  | _, _, nil _ => 0
  | _, _, cons u (v := v) rest => d u v + rest.cost d

@[simp, grind =] theorem cost_nil (d : V → V → ℝ) (u : V) : (nil u).cost d = 0 := rfl
@[simp, grind =] theorem cost_cons (d : V → V → ℝ) (u : V) {v w : V} (rest : DirWalk V v w) :
    (cons u rest).cost d = d u v + rest.cost d := rfl
@[simp, grind =] theorem cost_single (d : V → V → ℝ) (u v : V) :
    (single u v).cost d = d u v := by simp [single]
@[simp, grind =] theorem cost_append (d : V → V → ℝ) :
    ∀ {u v w : V} (W₁ : DirWalk V u v) (W₂ : DirWalk V v w),
      (W₁.append W₂).cost d = W₁.cost d + W₂.cost d
  | _, _, _, nil _, W₂ => by simp
  | _, _, _, cons _ rest, W₂ => by simp [cost_append d rest W₂, add_assoc]

/-- Under nonnegative edge weights, every directed walk has nonnegative real cost. -/
theorem cost_nonneg {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y) :
    ∀ {u v : V} (W : DirWalk V u v), 0 ≤ W.cost d
  | _, _, nil _ => le_rfl
  | _, _, cons u rest => add_nonneg (hd u _) (cost_nonneg hd rest)

/-- Extended-nonnegative-real edge-cost functional of a directed walk. -/
noncomputable def ecost (w : V → V → ℝ≥0∞) : ∀ {u v : V}, DirWalk V u v → ℝ≥0∞
  | _, _, nil _ => 0
  | _, _, cons u (v := v) rest => w u v + rest.ecost w

@[simp, grind =] theorem ecost_nil (w : V → V → ℝ≥0∞) (u : V) : (nil u).ecost w = 0 := rfl
@[simp, grind =] theorem ecost_cons (w : V → V → ℝ≥0∞) (u : V) {v z : V} (rest : DirWalk V v z) :
    (cons u rest).ecost w = w u v + rest.ecost w := rfl
@[simp, grind =] theorem ecost_single (w : V → V → ℝ≥0∞) (u v : V) :
    (single u v).ecost w = w u v := by simp [single]
@[simp, grind =] theorem ecost_append (w : V → V → ℝ≥0∞) :
    ∀ {u v z : V} (W₁ : DirWalk V u v) (W₂ : DirWalk V v z),
      (W₁.append W₂).ecost w = W₁.ecost w + W₂.ecost w
  | _, _, _, nil _, W₂ => by simp
  | _, _, _, cons _ rest, W₂ => by simp [ecost_append w rest W₂, add_assoc]

private lemma ofReal_cost_eq_ecost {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y) :
    ∀ {u v : V} (W : DirWalk V u v),
      ENNReal.ofReal (W.cost d) = W.ecost (fun x y ↦ ENNReal.ofReal (d x y))
  | _, _, nil _ => by simp
  | _, _, cons u rest => by
      rw [cost_cons, ecost_cons, ENNReal.ofReal_add (hd u _) (cost_nonneg hd rest),
        ofReal_cost_eq_ecost hd rest]

/-- Predicate asserting that every directed step along a walk satisfies `P`. -/
def AllEdges (P : V → V → Prop) : ∀ {u v : V}, DirWalk V u v → Prop
  | _, _, nil _ => True
  | _, _, cons u (v := v) rest => P u v ∧ rest.AllEdges P

@[simp, grind =] theorem allEdges_nil (P : V → V → Prop) (u : V) :
    (nil u).AllEdges P ↔ True := Iff.rfl
@[simp, grind =] theorem allEdges_cons (P : V → V → Prop) (u : V) {v w : V}
    (rest : DirWalk V v w) : (cons u rest).AllEdges P ↔ P u v ∧ rest.AllEdges P := Iff.rfl
@[simp, grind =] theorem allEdges_single (P : V → V → Prop) (u v : V) :
    (single u v).AllEdges P ↔ P u v := by simp [single]
@[simp, grind =] theorem allEdges_append (P : V → V → Prop) :
    ∀ {u v w : V} (W₁ : DirWalk V u v) (W₂ : DirWalk V v w),
      (W₁.append W₂).AllEdges P ↔ W₁.AllEdges P ∧ W₂.AllEdges P
  | _, _, _, nil _, W₂ => by simp
  | _, _, _, cons _ rest, W₂ => by simp [allEdges_append P rest W₂, and_assoc]

private lemma cost_eq_of_allEdges {P : V → V → Prop} {d₀ d : V → V → ℝ}
    (hP : ∀ x y, P x y → d x y = d₀ x y) :
    ∀ {u v : V} {W : DirWalk V u v}, W.AllEdges P → W.cost d = W.cost d₀
  | _, _, nil _, _ => rfl
  | _, _, cons u rest, hW => by simp [hP u _ hW.1, cost_eq_of_allEdges hP hW.2]

private lemma ecost_eq_of_allEdges {P : V → V → Prop} {w₀ w : V → V → ℝ≥0∞}
    (hP : ∀ x y, P x y → w x y = w₀ x y) :
    ∀ {u v : V} {W : DirWalk V u v}, W.AllEdges P → W.ecost w = W.ecost w₀
  | _, _, nil _, _ => rfl
  | _, _, cons u rest, hW => by simp [hP u _ hW.1, ecost_eq_of_allEdges hP hW.2]

private lemma le_cost_of_not_allEdges {P : V → V → Prop} {d : V → V → ℝ} {M : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hinfeas : ∀ x y, ¬ P x y → M ≤ d x y) :
    ∀ {u v : V} {W : DirWalk V u v}, ¬ W.AllEdges P → M ≤ W.cost d
  | _, _, nil _, hW => (hW trivial).elim
  | _, _, @cons _ u y _ rest, hW => by
      classical
      rw [allEdges_cons] at hW; by_cases huy : P u y
      · have := le_cost_of_not_allEdges hd hinfeas (fun hr ↦ hW ⟨huy, hr⟩)
        simp only [cost_cons]; linarith [hd u y]
      · simp only [cost_cons]; linarith [hinfeas u y huy, cost_nonneg hd rest]

private lemma ecost_eq_top_of_not_allEdges {P : V → V → Prop} {w : V → V → ℝ≥0∞}
    (hinfeas : ∀ x y, ¬ P x y → w x y = ⊤) :
    ∀ {u v : V} {W : DirWalk V u v}, ¬ W.AllEdges P → W.ecost w = ⊤
  | _, _, nil _, hW => (hW trivial).elim
  | _, _, @cons _ u y _ rest, hW => by
      classical
      rw [allEdges_cons] at hW; by_cases huy : P u y
      · simp [ecost_eq_top_of_not_allEdges hinfeas (fun hr ↦ hW ⟨huy, hr⟩)]
      · simp [hinfeas u y huy]

/-- Pushforward of a directed walk along any map between vertex types. -/
def map {U : Type*} (f : V → U) : ∀ {u v : V}, DirWalk V u v → DirWalk U (f u) (f v)
  | _, _, nil u => nil (f u)
  | _, _, cons u rest => cons (f u) (rest.map f)

@[simp, grind =] theorem length_map {U : Type*} (f : V → U) :
    ∀ {u v : V} (W : DirWalk V u v), (W.map f).length = W.length
  | _, _, nil _ => rfl
  | _, _, cons _ rest => congrArg Nat.succ (length_map f rest)
@[simp, grind =] theorem ecost_map {U : Type*} (f : V → U) (w : U → U → ℝ≥0∞) :
    ∀ {u v : V} (W : DirWalk V u v), (W.map f).ecost w = W.ecost (fun x y ↦ w (f x) (f y))
  | _, _, nil _ => rfl
  | _, _, cons _ rest => by simp [map, ecost_map f w rest]

/-- Predicate on `Fin n` walks requiring all strictly internal vertices to have index `< k`. -/
def InternalLt {n : ℕ} (k : ℕ) {i j : Fin n} (W : DirWalk (Fin n) i j) : Prop :=
  ∀ x ∈ W.internalVertices, x.val < k

@[simp] theorem internalLt_nil {n : ℕ} (k : ℕ) (i : Fin n) : (nil i).InternalLt k := by
  simp [InternalLt]
@[simp] theorem internalLt_single {n : ℕ} (k : ℕ) (i j : Fin n) : (single i j).InternalLt k := by
  simp [InternalLt]
private lemma internalLt_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {i j : Fin n}
    {W : DirWalk (Fin n) i j} (hW : W.InternalLt k₁) : W.InternalLt k₂ :=
  fun x hx ↦ Nat.lt_of_lt_of_le (hW x hx) hk
private lemma internalLt_card {n : ℕ} {i j : Fin n} (W : DirWalk (Fin n) i j) : W.InternalLt n :=
  fun x _ ↦ x.isLt

/-- On a finite vertex set, a walk with duplicate-free support has length `< Fintype.card V`. -/
theorem length_lt_card_of_nodup [Fintype V] {u v : V} {W : DirWalk V u v}
    (h : W.support.Nodup) : W.length < Fintype.card V := by
  classical
  have hcard : W.support.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup h]; exact Finset.card_le_univ _
  have := W.length_support; omega

end Basic
end DirWalk

/-! ### Cycle Pruning and Simple-Walk Bounds -/

/-- Cycle-pruning theorem: every directed walk reduces to a vertex-simple walk (`support.Nodup`)
between the same endpoints without increasing length, `ℝ≥0∞` cost, or nonnegative real cost, and
without introducing new edges, support vertices, or internal vertices. -/
theorem exists_nodup_dirWalk {V : Type*} {u v : V} (W : DirWalk V u v) :
    ∃ W' : DirWalk V u v,
      W'.support.Nodup ∧ W'.length ≤ W.length ∧ (∀ z ∈ W'.support, z ∈ W.support) ∧
      (∀ w : V → V → ℝ≥0∞, W'.ecost w ≤ W.ecost w) ∧
      (∀ d : V → V → ℝ, (∀ x y, 0 ≤ d x y) → W'.cost d ≤ W.cost d) ∧
      (∀ P : V → V → Prop, W.AllEdges P → W'.AllEdges P) ∧
      (∀ x ∈ W'.internalVertices, x ∈ W.internalVertices) := by
  classical
  suffices ∀ n : ℕ, ∀ {u v : V} (W : DirWalk V u v), W.length = n →
      ∃ W' : DirWalk V u v,
        W'.support.Nodup ∧ W'.length ≤ W.length ∧ (∀ z ∈ W'.support, z ∈ W.support) ∧
        (∀ w : V → V → ℝ≥0∞, W'.ecost w ≤ W.ecost w) ∧
        (∀ d : V → V → ℝ, (∀ x y, 0 ≤ d x y) → W'.cost d ≤ W.cost d) ∧
        (∀ P : V → V → Prop, W.AllEdges P → W'.AllEdges P) ∧
        (∀ x ∈ W'.internalVertices, x ∈ W.internalVertices) from this W.length W rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v W hlen; by_cases hnodup : W.support.Nodup
    · exact ⟨W, hnodup, le_rfl, fun _ hz ↦ hz, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl,
        fun _ hP ↦ hP, fun _ hx ↦ hx⟩
    · cases W with
      | nil u => exact (hnodup (List.nodup_singleton u)).elim
      | @cons _ y _ rest =>
          by_cases hu : u ∈ rest.support
          · obtain ⟨R₁, R₂, hR⟩ := DirWalk.mem_support_split rest hu
            have hR₂_lt : R₂.length < n := by
              have hlenR := congrArg DirWalk.length hR
              rw [DirWalk.length_append] at hlenR; rw [← hlen, DirWalk.length_cons]; omega
            obtain ⟨W', hW'_nodup, hW'_len, hW'_sup, hW'_ecost, hW'_cost, hW'_edges, hW'_int⟩ :=
              ih R₂.length hR₂_lt R₂ rfl
            have hcat : (DirWalk.cons u R₁).append R₂ = DirWalk.cons u rest := by
              rw [DirWalk.cons_append, hR]
            refine ⟨W', hW'_nodup, by omega,
              fun z hz ↦ by rw [← hcat, DirWalk.mem_support_append]; exact Or.inr (hW'_sup z hz),
              fun w ↦ (hW'_ecost w).trans (by rw [← hcat, DirWalk.ecost_append]; exact le_add_self),
              fun d hd ↦ ?_,
              fun P hP ↦ hW'_edges P ((DirWalk.allEdges_append P _ _).mp (hcat ▸ hP)).2,
              fun x hx ↦ hcat ▸ DirWalk.mem_internalVertices_append_right _ R₂ (hW'_int x hx)⟩
            have hsum : (DirWalk.cons u rest).cost d = (DirWalk.cons u R₁).cost d + R₂.cost d := by
              rw [← hcat, DirWalk.cost_append]
            linarith [DirWalk.cost_nonneg hd (DirWalk.cons u R₁), hW'_cost d hd]
          · have hrest_not_nodup : ¬ rest.support.Nodup :=
              fun hnd ↦ hnodup (List.nodup_cons.mpr ⟨hu, hnd⟩)
            have hrest_lt : rest.length < n := by rw [← hlen, DirWalk.length_cons]; omega
            obtain ⟨R', hR'_nodup, hR'_len, hR'_sup, hR'_ecost, hR'_cost, hR'_edges, hR'_int⟩ :=
              ih rest.length hrest_lt rest rfl
            refine ⟨DirWalk.cons u R',
              List.nodup_cons.mpr ⟨fun hu' ↦ hu (hR'_sup u hu'), hR'_nodup⟩,
              by simp only [DirWalk.length_cons]; omega,
              fun z hz ↦ (List.mem_cons.mp hz).imp id (hR'_sup z) |> List.mem_cons.mpr,
              fun w ↦ by simp only [DirWalk.ecost_cons]; exact add_le_add_right (hR'_ecost w) _,
              fun d hd ↦ by simp only [DirWalk.cost_cons]; linarith [hR'_cost d hd],
              fun P hP ↦ ⟨hP.1, hR'_edges P hP.2⟩, fun x hx ↦ ?_⟩
            cases R' with
            | nil _ => rw [DirWalk.internalVertices_cons_nil] at hx; simp at hx
            | cons _ _ =>
                cases rest with
                | nil _ => exact (hrest_not_nodup (List.nodup_singleton _)).elim
                | cons _ _ =>
                    rw [DirWalk.internalVertices_cons_cons, List.mem_cons] at hx ⊢
                    exact hx.imp id (hR'_int x)

/-- On a finite vertex set, every walk can be shortened to length `< Fintype.card V` without
increasing its `ℝ≥0∞` cost or violating any edge predicate. -/
theorem exists_short_dirWalk_ecost_le {V : Type*} [Fintype V] (w : V → V → ℝ≥0∞)
    (P : V → V → Prop) {u v : V} (W : DirWalk V u v) :
    ∃ W' : DirWalk V u v,
      W'.length < Fintype.card V ∧ W'.ecost w ≤ W.ecost w ∧ (W.AllEdges P → W'.AllEdges P) := by
  obtain ⟨W', hnodup, _, _, hecost, _, hedges, _⟩ := exists_nodup_dirWalk W
  exact ⟨W', W'.length_lt_card_of_nodup hnodup, hecost w, hedges P⟩

/-- On a finite vertex set with nonnegative edge weights, every walk can be shortened to length
`< Fintype.card V` without increasing its real cost or violating any edge predicate. -/
theorem exists_short_dirWalk_cost_le {V : Type*} [Fintype V] {d : V → V → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (P : V → V → Prop) {u v : V} (W : DirWalk V u v) :
    ∃ W' : DirWalk V u v,
      W'.length < Fintype.card V ∧ W'.cost d ≤ W.cost d ∧ (W.AllEdges P → W'.AllEdges P) := by
  obtain ⟨W', hnodup, _, _, _, hcost, hedges, _⟩ := exists_nodup_dirWalk W
  exact ⟨W', W'.length_lt_card_of_nodup hnodup, hcost d hd, hedges P⟩

private lemma finite_dirWalk_length_lt {V : Type*} [Finite V] (u v : V) (m : ℕ) :
    Finite {W : DirWalk V u v // W.length < m} := by
  let enc : {W : DirWalk V u v // W.length < m} → Fin m × (Fin (m + 1) → V) :=
    fun W ↦ (⟨W.1.length, W.2⟩,
      fun i ↦ if hi : i.val < W.1.support.length then W.1.support[i.val]'hi else u)
  refine Finite.of_injective enc ?_; rintro ⟨W₁, h₁⟩ ⟨W₂, h₂⟩ heq
  have hlen : W₁.length = W₂.length := congrArg Fin.val (congrArg Prod.fst heq)
  have hsup : W₁.support = W₂.support := List.ext_getElem (by simp [hlen]) fun idx hi₁ hi₂ ↦ by
    have hidx : idx < m + 1 := by have := W₁.length_support; omega
    have hpt := congrFun (congrArg Prod.snd heq) ⟨idx, hidx⟩
    simp only [enc, hi₁, hi₂, dite_true] at hpt; exact hpt
  exact Subtype.ext (DirWalk.support_injective hsup)

private lemma nonempty_dirWalk_length_lt_card {V : Type*} [Fintype V] (u v : V) :
    Nonempty {W : DirWalk V u v // W.length < Fintype.card V} := by
  obtain ⟨W', hnodup, _, _, _, _, _, _⟩ := exists_nodup_dirWalk (DirWalk.single u v)
  exact ⟨⟨W', W'.length_lt_card_of_nodup hnodup⟩⟩

/-! ### Extended and Real Shortest-Walk Distances -/

/-- Infimum `ℝ≥0∞` walk cost between `u` and `v` over all directed walks on `V`. -/
noncomputable def minWalkEDist {V : Type*} (w : V → V → ℝ≥0∞) (u v : V) : ℝ≥0∞ :=
  ⨅ W : DirWalk V u v, W.ecost w

theorem minWalkEDist_def {V : Type*} (w : V → V → ℝ≥0∞) (u v : V) :
    minWalkEDist w u v = ⨅ W : DirWalk V u v, W.ecost w := rfl

/-- The shortest `ℝ≥0∞` walk distance from any vertex to itself is zero. -/
@[simp, grind =] theorem minWalkEDist_self {V : Type*} (w : V → V → ℝ≥0∞) (u : V) :
    minWalkEDist w u u = 0 := le_antisymm (iInf_le_of_le (DirWalk.nil u) le_rfl) zero_le

/-- Every directed walk from `u` to `v` upper-bounds `minWalkEDist w u v`. -/
theorem minWalkEDist_le_ecost {V : Type*} (w : V → V → ℝ≥0∞) {u v : V}
    (W : DirWalk V u v) : minWalkEDist w u v ≤ W.ecost w := iInf_le _ W

/-- Direct edge weight `w u v` upper-bounds `minWalkEDist w u v`. -/
theorem minWalkEDist_le_edge {V : Type*} (w : V → V → ℝ≥0∞) (u v : V) :
    minWalkEDist w u v ≤ w u v := by simpa using minWalkEDist_le_ecost w (DirWalk.single u v)

/-- Triangle inequality for `minWalkEDist`. -/
theorem minWalkEDist_triangle {V : Type*} (w : V → V → ℝ≥0∞) (u v w' : V) :
    minWalkEDist w u w' ≤ minWalkEDist w u v + minWalkEDist w v w' :=
  ENNReal.le_iInf_add_iInf fun W₁ W₂ ↦
    (DirWalk.ecost_append w W₁ W₂) ▸ minWalkEDist_le_ecost w (W₁.append W₂)

private lemma minWalkEDist_le_of_map {V U : Type*} (f : V → U) (w : U → U → ℝ≥0∞) (u v : V) :
    minWalkEDist w (f u) (f v) ≤ minWalkEDist (fun x y ↦ w (f x) (f y)) u v :=
  le_iInf fun W ↦ (DirWalk.ecost_map f w W) ▸ minWalkEDist_le_ecost w (W.map f)

private lemma minWalkEDist_equiv {V U : Type*} (e : V ≃ U) (w : V → V → ℝ≥0∞) (u v : V) :
    minWalkEDist (fun i j ↦ w (e.symm i) (e.symm j)) (e u) (e v) = minWalkEDist w u v :=
  le_antisymm (by simpa using minWalkEDist_le_of_map e (fun i j ↦ w (e.symm i) (e.symm j)) u v)
    (by simpa using minWalkEDist_le_of_map e.symm w (e u) (e v))

/-- On a finite vertex set, `minWalkEDist w u v` is attained by a walk of length
`< Fintype.card V`. -/
theorem exists_dirWalk_ecost_eq_minWalkEDist {V : Type*} [Fintype V]
    (w : V → V → ℝ≥0∞) (u v : V) :
    ∃ W : DirWalk V u v, W.length < Fintype.card V ∧ W.ecost w = minWalkEDist w u v := by
  have _ := finite_dirWalk_length_lt u v (Fintype.card V)
  have _ := nonempty_dirWalk_length_lt_card u v
  obtain ⟨⟨W₀, hW₀⟩, hmin⟩ := exists_eq_ciInf_of_finite
    (f := fun W : {W : DirWalk V u v // W.length < Fintype.card V} ↦ W.1.ecost w)
  refine ⟨W₀, hW₀, le_antisymm (hmin ▸ le_iInf fun W ↦ ?_) (minWalkEDist_le_ecost w W₀)⟩
  obtain ⟨W', hW'len, hW'le, _⟩ := exists_short_dirWalk_ecost_le w (fun _ _ ↦ True) W
  exact (iInf_le _ ⟨W', hW'len⟩).trans hW'le

/-- Shortest real walk distance between `u` and `v` on a finite vertex set, defined as the
infimum over the nonempty finite set of walks of length `< Fintype.card V`. -/
noncomputable def minWalkDist {V : Type*} [Fintype V] (d : V → V → ℝ) (u v : V) : ℝ :=
  ⨅ W : {W : DirWalk V u v // W.length < Fintype.card V}, W.1.cost d

theorem minWalkDist_def {V : Type*} [Fintype V] (d : V → V → ℝ) (u v : V) :
    minWalkDist d u v = ⨅ W : {W : DirWalk V u v // W.length < Fintype.card V}, W.1.cost d := rfl

/-- On a finite vertex set, `minWalkDist d u v` is attained by a walk of length
`< Fintype.card V`. -/
theorem exists_dirWalk_cost_eq_minWalkDist {V : Type*} [Fintype V] (d : V → V → ℝ) (u v : V) :
    ∃ W : DirWalk V u v, W.length < Fintype.card V ∧ W.cost d = minWalkDist d u v := by
  have _ := finite_dirWalk_length_lt u v (Fintype.card V)
  have _ := nonempty_dirWalk_length_lt_card u v
  obtain ⟨⟨W₀, hW₀⟩, hmin⟩ := exists_eq_ciInf_of_finite
    (f := fun W : {W : DirWalk V u v // W.length < Fintype.card V} ↦ W.1.cost d)
  exact ⟨W₀, hW₀, hmin⟩

/-- Under nonnegative edge weights, every directed walk upper-bounds `minWalkDist d u v`. -/
theorem minWalkDist_le_cost {V : Type*} [Fintype V] {d : V → V → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) {u v : V} (W : DirWalk V u v) : minWalkDist d u v ≤ W.cost d := by
  have _ := finite_dirWalk_length_lt u v (Fintype.card V)
  obtain ⟨W', hW'len, hW'le, _⟩ := exists_short_dirWalk_cost_le hd (fun _ _ ↦ True) W
  exact (Finite.ciInf_le _ ⟨W', hW'len⟩).trans hW'le

/-- Under nonnegative edge weights, `minWalkDist d u v` is nonnegative. -/
theorem minWalkDist_nonneg {V : Type*} [Fintype V] {d : V → V → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (u v : V) : 0 ≤ minWalkDist d u v := by
  obtain ⟨W, _, hW⟩ := exists_dirWalk_cost_eq_minWalkDist d u v; exact hW ▸ DirWalk.cost_nonneg hd W

/-- Under nonnegative edge weights, the shortest walk distance from a vertex to itself is zero. -/
theorem minWalkDist_self {V : Type*} [Fintype V] {d : V → V → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (u : V) : minWalkDist d u u = 0 :=
  le_antisymm (by simpa using minWalkDist_le_cost hd (DirWalk.nil u)) (minWalkDist_nonneg hd u u)

/-- Under nonnegative edge weights, the direct edge weight `d u v` upper-bounds
`minWalkDist d u v`. -/
theorem minWalkDist_le_edge {V : Type*} [Fintype V] {d : V → V → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (u v : V) : minWalkDist d u v ≤ d u v := by
  simpa using minWalkDist_le_cost hd (DirWalk.single u v)

/-- Under nonnegative edge weights, `minWalkDist` satisfies the triangle inequality. -/
theorem minWalkDist_triangle {V : Type*} [Fintype V] {d : V → V → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (u v z : V) :
    minWalkDist d u z ≤ minWalkDist d u v + minWalkDist d v z := by
  obtain ⟨W₁, _, hW₁⟩ := exists_dirWalk_cost_eq_minWalkDist d u v
  obtain ⟨W₂, _, hW₂⟩ := exists_dirWalk_cost_eq_minWalkDist d v z
  rw [← hW₁, ← hW₂, ← DirWalk.cost_append]; exact minWalkDist_le_cost hd (W₁.append W₂)

/-- Compatibility of `minWalkDist` and `minWalkEDist` under `ENNReal.ofReal` for nonnegative edge
weights. -/
theorem ofReal_minWalkDist_eq_minWalkEDist {V : Type*} [Fintype V] {d : V → V → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (u v : V) :
    ENNReal.ofReal (minWalkDist d u v) = minWalkEDist (fun x y ↦ ENNReal.ofReal (d x y)) u v := by
  refine le_antisymm (le_iInf fun W ↦ ?_) ?_
  · rw [← DirWalk.ofReal_cost_eq_ecost hd W]
    exact ENNReal.ofReal_le_ofReal (minWalkDist_le_cost hd W)
  · obtain ⟨W, _, hW⟩ := exists_dirWalk_cost_eq_minWalkDist d u v
    rw [← hW, DirWalk.ofReal_cost_eq_ecost hd W]; exact minWalkEDist_le_ecost _ W

/-! ### Node–Arc Incidence Flow Conservation, LP Duality, and Big-M Exactness -/

/-- Node–arc incidence divergence $(\mathbf{A}\mathbf{g})_x = \sum_y g_{xy} - \sum_y g_{yx}$ of an
arc-flow matrix $g$ at vertex $x$. -/
noncomputable def incidenceOp {V : Type*} [Fintype V] (g : V → V → ℝ) (x : V) : ℝ :=
  ∑ y : V, g x y - ∑ y : V, g y x

theorem incidenceOp_def {V : Type*} [Fintype V] (g : V → V → ℝ) (x : V) :
    incidenceOp g x = ∑ y : V, g x y - ∑ y : V, g y x := rfl
@[simp, grind =] theorem incidenceOp_zero {V : Type*} [Fintype V] (x : V) :
    incidenceOp (fun _ _ ↦ (0 : ℝ)) x = 0 := by simp [incidenceOp]
private lemma incidenceOp_add {V : Type*} [Fintype V] (g₁ g₂ : V → V → ℝ) (x : V) :
    incidenceOp (fun a b ↦ g₁ a b + g₂ a b) x = incidenceOp g₁ x + incidenceOp g₂ x := by
  simp only [incidenceOp, Finset.sum_add_distrib]; ring

/-- Standard basis vector $\mathbf{e}_u$ on vertex set `V`. -/
noncomputable def unitBasis {V : Type*} [DecidableEq V] (u x : V) : ℝ := if x = u then 1 else 0

theorem unitBasis_def {V : Type*} [DecidableEq V] (u x : V) :
    unitBasis u x = if x = u then 1 else 0 := rfl
@[simp, grind =] theorem unitBasis_self {V : Type*} [DecidableEq V] (u : V) :
    unitBasis u u = 1 := by simp [unitBasis]

/-- Nonnegative unit node–arc flow from source `u` to sink `v`, satisfying $\mathbf{g} \ge 0$ and
$\mathbf{A}\mathbf{g} = \mathbf{e}_u - \mathbf{e}_v$. -/
def IsFeasibleArcFlow {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (g : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ g x y) ∧ ∀ x, incidenceOp g x = unitBasis u x - unitBasis v x

theorem isFeasibleArcFlow_def {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (g : V → V → ℝ) :
    IsFeasibleArcFlow u v g =
      ((∀ x y, 0 ≤ g x y) ∧ ∀ x, incidenceOp g x = unitBasis u x - unitBasis v x) := rfl
@[simp, grind =] theorem isFeasibleArcFlow_iff {V : Type*} [Fintype V] [DecidableEq V] (u v : V)
    (g : V → V → ℝ) : IsFeasibleArcFlow u v g ↔
      (∀ x y, 0 ≤ g x y) ∧ ∀ x, incidenceOp g x = unitBasis u x - unitBasis v x := Iff.rfl

/-- Linear routing cost $\mathbf{d}^{\mathsf{T}}\mathbf{g} = \sum_{x,y} d_{xy} g_{xy}$ of an arc
flow $g$ under edge weights $d$. -/
noncomputable def arcFlowCost {V : Type*} [Fintype V] (d g : V → V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, d x y * g x y

theorem arcFlowCost_def {V : Type*} [Fintype V] (d g : V → V → ℝ) :
    arcFlowCost d g = ∑ x : V, ∑ y : V, d x y * g x y := rfl
@[simp, grind =] theorem arcFlowCost_zero {V : Type*} [Fintype V] (d : V → V → ℝ) :
    arcFlowCost d (fun _ _ ↦ 0) = 0 := by simp [arcFlowCost]
private lemma arcFlowCost_add {V : Type*} [Fintype V] (d g₁ g₂ : V → V → ℝ) :
    arcFlowCost d (fun x y ↦ g₁ x y + g₂ x y) = arcFlowCost d g₁ + arcFlowCost d g₂ := by
  simp only [arcFlowCost, mul_add, Finset.sum_add_distrib]

/-- Arc-multiplicity flow associated with a directed walk `W : DirWalk V u v`. -/
noncomputable def DirWalk.toArcFlow {V : Type*} [DecidableEq V] :
    ∀ {u v : V}, DirWalk V u v → V → V → ℝ
  | _, _, DirWalk.nil _ => fun _ _ ↦ 0
  | _, _, DirWalk.cons u (v := w) rest =>
      fun x y ↦ (if x = u ∧ y = w then 1 else 0) + rest.toArcFlow x y

@[simp, grind =] theorem toArcFlow_nil {V : Type*} [DecidableEq V] (u x y : V) :
    (DirWalk.nil u).toArcFlow x y = 0 := rfl
@[simp, grind =] theorem toArcFlow_cons {V : Type*} [DecidableEq V] (u : V) {v w : V}
    (rest : DirWalk V v w) (x y : V) : (DirWalk.cons u rest).toArcFlow x y =
      (if x = u ∧ y = v then 1 else 0) + rest.toArcFlow x y := rfl

private lemma incidenceOp_singleArc {V : Type*} [Fintype V] [DecidableEq V] (u w x : V) :
    incidenceOp (fun a b ↦ if a = u ∧ b = w then (1 : ℝ) else 0) x =
      unitBasis u x - unitBasis w x := by
  have hout : (∑ y : V, if x = u ∧ y = w then (1 : ℝ) else 0) = unitBasis u x := by
    by_cases hx : x = u <;> simp [hx, unitBasis]
  have hin : (∑ y : V, if y = u ∧ x = w then (1 : ℝ) else 0) = unitBasis w x := by
    by_cases hx : x = w <;> simp [hx, unitBasis]
  rw [incidenceOp, hout, hin]

private lemma arcFlowCost_singleArc {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (u w : V) :
    arcFlowCost d (fun a b ↦ if a = u ∧ b = w then (1 : ℝ) else 0) = d u w := by
  have hinner : ∀ x : V, (∑ y : V, d x y * (if x = u ∧ y = w then (1 : ℝ) else 0)) =
      if x = u then d u w else 0 := fun x ↦ by by_cases hx : x = u <;> simp [hx, mul_ite]
  rw [arcFlowCost]; simp_rw [hinner]; simp

/-- Every directed walk from `u` to `v` induces a feasible unit node–arc flow from `u` to `v`. -/
theorem isFeasibleArcFlow_toArcFlow {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ {u v : V} (W : DirWalk V u v), IsFeasibleArcFlow u v W.toArcFlow
  | _, _, DirWalk.nil u => by
      refine ⟨fun _ _ ↦ le_rfl, fun x ↦ ?_⟩
      change incidenceOp (fun _ _ ↦ (0 : ℝ)) x = unitBasis u x - unitBasis u x; simp
  | _, _, DirWalk.cons u (v := w) rest => by
      obtain ⟨hnn, hdiv⟩ := isFeasibleArcFlow_toArcFlow rest
      refine ⟨fun x y ↦ by simp only [toArcFlow_cons]; split_ifs <;> linarith [hnn x y], fun x ↦ ?_⟩
      change incidenceOp (fun a b ↦ (if a = u ∧ b = w then (1 : ℝ) else 0) +
          rest.toArcFlow a b) x = unitBasis u x - unitBasis _ x
      rw [incidenceOp_add, incidenceOp_singleArc, hdiv x]; ring

/-- The linear flow cost of a walk's arc-multiplicity flow equals the walk's edge cost. -/
@[simp, grind =] theorem arcFlowCost_toArcFlow_eq_cost {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) : ∀ {u v : V} (W : DirWalk V u v), arcFlowCost d W.toArcFlow = W.cost d
  | _, _, DirWalk.nil _ => by change arcFlowCost d (fun _ _ ↦ 0) = 0; simp
  | _, _, DirWalk.cons u (v := w) rest => by
      change arcFlowCost d (fun a b ↦ (if a = u ∧ b = w then (1 : ℝ) else 0) +
          rest.toArcFlow a b) = d u w + rest.cost d
      rw [arcFlowCost_add, arcFlowCost_singleArc, arcFlowCost_toArcFlow_eq_cost d rest]

/-- Shortest-path LP duality lower bound: for nonnegative edge weights $d$, every feasible unit
node–arc flow from $u$ to $v$ has cost at least `minWalkDist d u v`. -/
theorem minWalkDist_le_arcFlowCost {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y) {u v : V} {g : V → V → ℝ}
    (hg : IsFeasibleArcFlow u v g) : minWalkDist d u v ≤ arcFlowCost d g := by
  let φ : V → ℝ := fun x ↦ minWalkDist d u x
  have hbasis : ∀ w : V, ∑ x : V, φ x * unitBasis w x = φ w := fun w ↦ by simp [unitBasis, mul_ite]
  have hS₁ : ∑ x : V, φ x * incidenceOp g x = -minWalkDist d u v := calc
    ∑ x : V, φ x * incidenceOp g x
        = ∑ x : V, φ x * (unitBasis u x - unitBasis v x) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hg.2 x]
    _ = (∑ x : V, φ x * unitBasis u x) - ∑ x : V, φ x * unitBasis v x := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
    _ = -minWalkDist d u v := by rw [hbasis u, hbasis v]; simp [φ, minWalkDist_self hd u]
  have hS₂ : ∑ x : V, φ x * incidenceOp g x = ∑ x : V, ∑ y : V, (φ x - φ y) * g x y := by
    simp only [incidenceOp, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun x y ↦ φ x * g y x)]; simp_rw [← Finset.sum_sub_distrib, sub_mul]
  have hbound : -arcFlowCost d g ≤ ∑ x : V, ∑ y : V, (φ x - φ y) * g x y := by
    rw [arcFlowCost, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun y _ ↦ ?_
    have hdiff : -d x y ≤ φ x - φ y := by
      change -d x y ≤ minWalkDist d u x - minWalkDist d u y
      linarith [minWalkDist_triangle hd u x y, minWalkDist_le_edge hd x y]
    linarith [mul_le_mul_of_nonneg_right hdiff (hg.1 x y)]
  linarith

/-- Exact single-pair node–arc flow LP attainment: `minWalkDist d u v` is the minimum value of
$\mathbf{d}^{\mathsf{T}}\mathbf{g}$ over all feasible unit node–arc flows from $u$ to $v$. -/
theorem isLeast_arcFlowCost {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y) (u v : V) :
    IsLeast {val : ℝ | ∃ g : V → V → ℝ, IsFeasibleArcFlow u v g ∧ val = arcFlowCost d g}
      (minWalkDist d u v) := by
  refine ⟨?_, fun _ ⟨g, hg, hval⟩ ↦ hval ▸ minWalkDist_le_arcFlowCost hd hg⟩
  obtain ⟨W, _, hW⟩ := exists_dirWalk_cost_eq_minWalkDist d u v
  exact ⟨W.toArcFlow, isFeasibleArcFlow_toArcFlow W, by simp [hW]⟩

/-- Exact multi-commodity door-to-door objective equivalence: for nonnegative inter-cell flows
$F_{ij} \ge 0$ and nonnegative arc weights $d_{xy} \ge 0$, the minimum of
$\sum_{i,j} F_{ij} \mathbf{d}^{\mathsf{T}}\mathbf{g}_{ij}$ over feasible node–arc flows
$\mathbf{g}_{ij}$ between `doorOf i` and `doorOf j` equals the weighted shortest-path sum
$\sum_{i,j} F_{ij} \cdot \mathrm{minWalkDist}(d, \mathrm{doorOf}(i), \mathrm{doorOf}(j))$. -/
theorem isLeast_weightedFlowObjective {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (doorOf : ι → V) {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {F : ι → ι → ℝ} (hF : ∀ i j, 0 ≤ F i j) :
    IsLeast
      {val : ℝ | ∃ g : ι → ι → V → V → ℝ,
        (∀ i j, IsFeasibleArcFlow (doorOf i) (doorOf j) (g i j)) ∧
          val = ∑ i : ι, ∑ j : ι, F i j * arcFlowCost d (g i j)}
      (∑ i : ι, ∑ j : ι, F i j * minWalkDist d (doorOf i) (doorOf j)) := by
  refine ⟨?_, fun _ ⟨g, hg, hval⟩ ↦ hval ▸ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum
    fun j _ ↦ mul_le_mul_of_nonneg_left (minWalkDist_le_arcFlowCost hd (hg i j)) (hF i j)⟩
  let W : ∀ i j : ι, DirWalk V (doorOf i) (doorOf j) := fun i j ↦
    (exists_dirWalk_cost_eq_minWalkDist d (doorOf i) (doorOf j)).choose
  have hW : ∀ i j : ι, (W i j).cost d = minWalkDist d (doorOf i) (doorOf j) := fun i j ↦
    (exists_dirWalk_cost_eq_minWalkDist d (doorOf i) (doorOf j)).choose_spec.2
  exact ⟨fun i j ↦ (W i j).toArcFlow, fun i j ↦ isFeasibleArcFlow_toArcFlow (W i j),
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [hW i j]⟩

/-- Exactness of Big-$M$ obstacle/forbidden-arc penalties: if feasible arcs have nonnegative weight
$d = d_0$, infeasible arcs carry penalty $d \ge M$, and at least one feasible walk from $u$ to $v$
has unpenalized cost strictly below $M$, then every `d`-optimal walk uses only feasible arcs and
has `d₀`-cost `minWalkDist d u v`, and `ENNReal.ofReal (minWalkDist d u v)` coincides with the
exact forbidden-arc shortest-walk distance (`⊤` on infeasible arcs). -/
theorem minWalkDist_eq_of_bigM_penalty {V : Type*} [Fintype V]
    {feas : V → V → Prop} {d₀ d : V → V → ℝ} {M : ℝ}
    (hd₀ : ∀ x y, 0 ≤ d₀ x y) (hfeas : ∀ x y, feas x y → d x y = d₀ x y)
    (hinfeas : ∀ x y, ¬ feas x y → M ≤ d x y) {u v : V}
    (hW₀ : ∃ W₀ : DirWalk V u v, W₀.AllEdges feas ∧ W₀.cost d₀ < M) :
    (∀ W : DirWalk V u v, W.cost d = minWalkDist d u v →
      W.AllEdges feas ∧ W.cost d₀ = minWalkDist d u v) ∧
    ENNReal.ofReal (minWalkDist d u v) =
      minWalkEDist
        (fun x y ↦ by classical exact if feas x y then ENNReal.ofReal (d₀ x y) else ⊤) u v := by
  classical
  obtain ⟨W₀, hW₀_feas, hW₀_lt⟩ := hW₀
  have hd : ∀ x y, 0 ≤ d x y := fun x y ↦ by
    by_cases hxy : feas x y
    · rw [hfeas x y hxy]; exact hd₀ x y
    · linarith [hinfeas x y hxy, lt_of_le_of_lt (DirWalk.cost_nonneg hd₀ W₀) hW₀_lt]
  have hmin_lt : minWalkDist d u v < M :=
    (minWalkDist_le_cost hd W₀).trans_lt
      ((DirWalk.cost_eq_of_allEdges hfeas hW₀_feas).trans_lt hW₀_lt)
  have hpart₁ : ∀ W : DirWalk V u v, W.cost d = minWalkDist d u v →
      W.AllEdges feas ∧ W.cost d₀ = minWalkDist d u v := fun W hW ↦ by
    have hWf : W.AllEdges feas := by
      by_contra hnot; linarith [DirWalk.le_cost_of_not_allEdges hd hinfeas hnot]
    exact ⟨hWf, (DirWalk.cost_eq_of_allEdges hfeas hWf).symm.trans hW⟩
  refine ⟨hpart₁, ?_⟩
  let w : V → V → ℝ≥0∞ := fun x y ↦ if feas x y then ENNReal.ofReal (d₀ x y) else ⊤
  change ENNReal.ofReal (minWalkDist d u v) = minWalkEDist w u v
  refine le_antisymm (le_iInf fun W ↦ ?_) ?_
  · by_cases hWf : W.AllEdges feas
    · have hw_eq : W.ecost w = W.ecost (fun x y ↦ ENNReal.ofReal (d₀ x y)) :=
        DirWalk.ecost_eq_of_allEdges (fun x y hxy ↦ by simp [w, hxy]) hWf
      rw [hw_eq, ← DirWalk.ofReal_cost_eq_ecost hd₀ W, ← DirWalk.cost_eq_of_allEdges hfeas hWf]
      exact ENNReal.ofReal_le_ofReal (minWalkDist_le_cost hd W)
    · rw [DirWalk.ecost_eq_top_of_not_allEdges (fun x y hxy ↦ by simp [w, hxy]) hWf]; exact le_top
  · obtain ⟨Wopt, _, hWopt⟩ := exists_dirWalk_cost_eq_minWalkDist d u v
    obtain ⟨hWopt_feas, hWopt_d₀⟩ := hpart₁ Wopt hWopt
    have hw_eq : Wopt.ecost w = Wopt.ecost (fun x y ↦ ENNReal.ofReal (d₀ x y)) :=
      DirWalk.ecost_eq_of_allEdges (fun x y hxy ↦ by simp [w, hxy]) hWopt_feas
    rw [← hWopt_d₀, DirWalk.ofReal_cost_eq_ecost hd₀ Wopt, ← hw_eq]
    exact minWalkEDist_le_ecost w Wopt

/-! ### Floyd–Warshall All-Pairs Shortest-Path Algorithm and Exactness -/

/-- Single intermediate-vertex relaxation step of the Floyd–Warshall algorithm at pivot `k`. -/
noncomputable def floydWarshallStep (n : ℕ) (dp : Fin n → Fin n → ℝ≥0∞) (k : Fin n) :
    Fin n → Fin n → ℝ≥0∞ := fun i j ↦ min (dp i j) (dp i k + dp k j)

theorem floydWarshallStep_def (n : ℕ) (dp : Fin n → Fin n → ℝ≥0∞) (k : Fin n) :
    floydWarshallStep n dp k = fun i j ↦ min (dp i j) (dp i k + dp k j) := rfl
@[simp, grind =] theorem floydWarshallStep_apply (n : ℕ) (dp : Fin n → Fin n → ℝ≥0∞)
    (k i j : Fin n) : floydWarshallStep n dp k i j = min (dp i j) (dp i k + dp k j) := rfl

/-- Stage `k` of the Floyd–Warshall dynamic program on `Fin n`, relaxing paths through
intermediate vertices `{0, …, k - 1}`. -/
noncomputable def floydWarshallStage (n : ℕ) (w : Fin n → Fin n → ℝ≥0∞) :
    ℕ → Fin n → Fin n → ℝ≥0∞
  | 0 => fun i j ↦ if i = j then 0 else w i j
  | k + 1 =>
      if hk : k < n then floydWarshallStep n (floydWarshallStage n w k) ⟨k, hk⟩
      else floydWarshallStage n w k

@[simp, grind =] theorem floydWarshallStage_zero (n : ℕ) (w : Fin n → Fin n → ℝ≥0∞)
    (i j : Fin n) : floydWarshallStage n w 0 i j = if i = j then 0 else w i j := rfl
private lemma floydWarshallStage_succ_of_lt (n : ℕ) (w : Fin n → Fin n → ℝ≥0∞)
    {k : ℕ} (hk : k < n) :
    floydWarshallStage n w (k + 1) = floydWarshallStep n (floydWarshallStage n w k) ⟨k, hk⟩ := by
  simp [floydWarshallStage, hk]

/-- Full Floyd–Warshall all-pairs shortest-path operator after all `n` pivot stages. -/
noncomputable def floydWarshall (n : ℕ) (w : Fin n → Fin n → ℝ≥0∞) : Fin n → Fin n → ℝ≥0∞ :=
  floydWarshallStage n w n

theorem floydWarshall_def (n : ℕ) (w : Fin n → Fin n → ℝ≥0∞) :
    floydWarshall n w = floydWarshallStage n w n := rfl

/-- Exact stage invariant of Floyd–Warshall: after `k ≤ n` stages, `floydWarshallStage n w k i j`
equals the infimum of `W.ecost w` over all directed walks from `i` to `j` whose strictly internal
vertices have index `< k`. -/
theorem floydWarshallStage_eq_iInf_internalLt (n : ℕ) (w : Fin n → Fin n → ℝ≥0∞)
    (k : ℕ) (hk : k ≤ n) (i j : Fin n) :
    floydWarshallStage n w k i j = ⨅ (W : DirWalk (Fin n) i j) (_ : W.InternalLt k), W.ecost w := by
  induction k generalizing i j with
  | zero =>
    rw [floydWarshallStage_zero]; split_ifs with hij
    · subst hij
      exact le_antisymm zero_le (iInf₂_le_of_le (DirWalk.nil i) (DirWalk.internalLt_nil 0 i) le_rfl)
    · refine le_antisymm (le_iInf₂ fun W hW ↦ ?_)
        (iInf₂_le_of_le (DirWalk.single i j) (DirWalk.internalLt_single 0 i j) (by simp))
      obtain ⟨W', _, _, _, hecost, _, _, hint⟩ := exists_nodup_dirWalk W
      have hW'0 : W'.InternalLt 0 := fun x hx ↦ hW x (hint x hx)
      cases W' with
      | nil _ => exact (hij rfl).elim
      | cons _ rest =>
          cases rest with
          | nil _ => simpa using hecost w
          | @cons _ _ _ _ => have := hW'0 _ List.mem_cons_self; omega
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    let vk : Fin n := ⟨k, hkn⟩
    rw [floydWarshallStage_succ_of_lt n w hkn, floydWarshallStep_apply,
      ih (Nat.le_of_lt hkn) i j, ih (Nat.le_of_lt hkn) i vk, ih (Nat.le_of_lt hkn) vk j]
    refine le_antisymm (le_iInf₂ fun W hW ↦ ?_) ?_
    · obtain ⟨W', hnodup, _, _, hecost, _, _, hint⟩ := exists_nodup_dirWalk W
      have hW'k1 : W'.InternalLt (k + 1) := fun x hx ↦ hW x (hint x hx)
      by_cases hvk : vk ∈ W'.internalVertices
      · refine (min_le_right _ _).trans ?_
        obtain ⟨W₁, W₂, hcat, hsplit⟩ := DirWalk.mem_internalVertices_split W' hvk
        have hint_nodup : W'.internalVertices.Nodup := by
          cases W' with
          | nil _ => simp at hvk
          | cons _ _ =>
              rw [DirWalk.support_cons_eq_internalVertices] at hnodup
              exact ((List.nodup_cons.mp hnodup).2).sublist (List.sublist_append_left _ _)
        rw [hsplit, List.nodup_append] at hint_nodup
        have hW₁_lt : W₁.InternalLt k := fun x hx ↦ by
          have hlt := hW'k1 x (hsplit ▸ List.mem_append_left _ hx)
          have hne : x.val ≠ k := fun heq ↦
            hint_nodup.2.2 vk ((@Fin.ext n x vk heq) ▸ hx) vk List.mem_cons_self rfl
          omega
        have hW₂_lt : W₂.InternalLt k := fun x hx ↦ by
          have hlt := hW'k1 x (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
          have hne : x.val ≠ k := fun heq ↦
            (List.nodup_cons.mp hint_nodup.2.1).1 ((@Fin.ext n x vk heq) ▸ hx)
          omega
        calc
          (⨅ (P : DirWalk (Fin n) i vk) (_ : P.InternalLt k), P.ecost w) +
              ⨅ (Q : DirWalk (Fin n) vk j) (_ : Q.InternalLt k), Q.ecost w
              ≤ W₁.ecost w + W₂.ecost w := add_le_add (iInf₂_le W₁ hW₁_lt) (iInf₂_le W₂ hW₂_lt)
          _ = W'.ecost w := by rw [← DirWalk.ecost_append, hcat]
          _ ≤ W.ecost w := hecost w
      · refine (min_le_left _ _).trans ?_
        have hW'k : W'.InternalLt k := fun x hx ↦ by
          have hlt := hW'k1 x hx
          have hne : x.val ≠ k := fun heq ↦ hvk ((@Fin.ext n x vk heq) ▸ hx)
          omega
        exact (iInf₂_le W' hW'k).trans (hecost w)
    · refine le_min (le_iInf₂ fun W hW ↦ iInf₂_le W (DirWalk.internalLt_mono (Nat.le_succ k) hW)) ?_
      refine ENNReal.le_iInf₂_add_iInf₂ fun W₁ hW₁ W₂ hW₂ ↦ ?_
      have happ : (W₁.append W₂).InternalLt (k + 1) := fun x hx ↦ by
        rcases DirWalk.mem_internalVertices_append_subset W₁ W₂ hx with h₁ | rfl | h₂
        · exact Nat.lt_succ_of_lt (hW₁ x h₁)
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt (hW₂ x h₂)
      rw [← DirWalk.ecost_append]; exact iInf₂_le (W₁.append W₂) happ

/-- Exactness of the Floyd–Warshall algorithm: for every `n : ℕ`, weight matrix
`w : Fin n → Fin n → ℝ≥0∞`, and vertices `i, j : Fin n`, `floydWarshall n w i j` equals the exact
shortest directed-walk distance `minWalkEDist w i j`. -/
theorem floydWarshall_eq_minWalkEDist (n : ℕ) (w : Fin n → Fin n → ℝ≥0∞) (i j : Fin n) :
    floydWarshall n w i j = minWalkEDist w i j := by
  rw [floydWarshall, floydWarshallStage_eq_iInf_internalLt n w n le_rfl i j, minWalkEDist]
  exact iInf_congr fun W ↦ iInf_pos (DirWalk.internalLt_card W)

/-- Transport of the Floyd–Warshall all-pairs shortest-path operator along `e : V ≃ Fin n`. -/
noncomputable def floydWarshallEquiv {V : Type*} {n : ℕ} (e : V ≃ Fin n)
    (w : V → V → ℝ≥0∞) (u v : V) : ℝ≥0∞ :=
  floydWarshall n (fun i j ↦ w (e.symm i) (e.symm j)) (e u) (e v)

theorem floydWarshallEquiv_def {V : Type*} {n : ℕ} (e : V ≃ Fin n) (w : V → V → ℝ≥0∞) (u v : V) :
    floydWarshallEquiv e w u v = floydWarshall n (fun i j ↦ w (e.symm i) (e.symm j)) (e u) (e v) :=
  rfl

/-- Exactness of `floydWarshallEquiv` on any vertex type equipped with a bijection `e : V ≃ Fin n`.
-/
@[simp, grind =] theorem floydWarshallEquiv_eq_minWalkEDist {V : Type*} {n : ℕ} (e : V ≃ Fin n)
    (w : V → V → ℝ≥0∞) (u v : V) : floydWarshallEquiv e w u v = minWalkEDist w u v := by
  rw [floydWarshallEquiv, floydWarshall_eq_minWalkEDist, minWalkEDist_equiv]

/-- For nonnegative real edge weights, `toReal` of `floydWarshallEquiv` recovers `minWalkDist`. -/
theorem toReal_floydWarshallEquiv_eq_minWalkDist {V : Type*} [Fintype V] {n : ℕ}
    (e : V ≃ Fin n) {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y) (u v : V) :
    (floydWarshallEquiv e (fun x y ↦ ENNReal.ofReal (d x y)) u v).toReal = minWalkDist d u v := by
  rw [floydWarshallEquiv_eq_minWalkEDist, ← ofReal_minWalkDist_eq_minWalkEDist hd u v,
    ENNReal.toReal_ofReal (minWalkDist_nonneg hd u v)]

/-- Equivalence between the weighted multi-commodity node–arc incidence flow LP objective and the
total weighted door-to-door objective computed via `floydWarshallEquiv`. -/
theorem isLeast_weightedFlowObjective_floydWarshall {V ι : Type*} [Fintype V]
    [DecidableEq V] [Fintype ι] {n : ℕ} (e : V ≃ Fin n) (doorOf : ι → V)
    {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y) {F : ι → ι → ℝ} (hF : ∀ i j, 0 ≤ F i j) :
    IsLeast {val : ℝ | ∃ g : ι → ι → V → V → ℝ,
        (∀ i j, IsFeasibleArcFlow (doorOf i) (doorOf j) (g i j)) ∧
          val = ∑ i : ι, ∑ j : ι, F i j * arcFlowCost d (g i j)}
      (∑ i : ι, ∑ j : ι, F i j * (floydWarshallEquiv e (fun x y ↦ ENNReal.ofReal (d x y))
          (doorOf i) (doorOf j)).toReal) := by
  simp_rw [toReal_floydWarshallEquiv_eq_minWalkDist e hd]
  exact isLeast_weightedFlowObjective doorOf hd hF

end Papers.arxiv_2504_12792
