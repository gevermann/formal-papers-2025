module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kletzander, Tommaso Mannelli Mazzoli,
   Nysret Musliu, Pascal Van Hentenryck, "Integrating Column Generation and Large Neighborhood
   Search for Bus Driver Scheduling with Complex Break Constraints", arXiv:2505.02485v1,
   https://arxiv.org/abs/2505.02485v1, DOI: https://doi.org/10.1613/jair.1.19027. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02485.SubproblemPartitioning

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Dominated Label Elimination, k-d Trees, and Partitioned Column Generation Optimality

This module formalizes Section 4.5.4 of `arXiv:2505.02485v1` (`Improved Elimination of
Non-Dominated Labels`), including the 12-coordinate real embedding of `DominatesPartitioned`,
Bentley's multidimensional divide-and-conquer reduction, the two-stage forward-plus-reverse Pareto
elimination pass, and cyclic `ℓ mod k` `k`-d trees with subtree ideal-point bounding boxes `u_r`,
culminating in the end-to-end global LP/IP optimality synthesis for partitioned label-setting
column generation under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_02485.VecDom`, `partitionedDomVec`, `singleGraphDomVec`,
  `dominatesPartitioned_iff_vecDom`, `dominatesSingleGraph_iff_vecDom`: Componentwise Pareto
  dominance on `ℝ^k` and exact bijective coordinate embeddings for `DominatesPartitioned` (`ℝ^12`)
  and `DominatesSingleGraph` (`ℝ^10`).
* `Papers.arxiv_2505_02485.bentley_divide_and_conquer_iff`: Recursive reduction of `(k + 1)`-D
  dominance on `L ++ R` to two `(k + 1)`-D subproblems on `L` and `R` plus one `k`-D cross-problem.
* `Papers.arxiv_2505_02485.stage1Pass`, `stage2Pass`, `twoStageEliminate`,
  `twoStageEliminate_pairwise_nonDom`, `exists_dominates_of_mem_twoStageEliminate`: Executable
  two-stage forward-plus-reverse Pareto filter with mutual non-dominance and Pareto completeness for
  every reflexive, transitive dominance relation (including `DominatesPartitionedRepaired`).
* `Papers.arxiv_2505_02485.KDTree`, `kdPoints`, `IsValidKDTree`, `kdInsert`,
  `kdInsert_preserves_valid`, `kdTree_boundingBox_prune_sound`, `kdIsDominated`,
  `kdIsDominated_iff`: `k`-d tree storage with level `ℓ mod k` splitting, subtree ideal bounding
  boxes `u_r`, constructive insertion, bounding-box pruning soundness, and exact dominance search.
* `Papers.arxiv_2505_02485.partitioned_cg_global_optimality`,
  `partitioned_cg_integral_global_optimality`: End-to-end synthesis of partitioned label-setting
  pricing and master column generation global optimality.

## Source correspondence

* Section 4.5.4 (`Improved Elimination of Non-Dominated Labels`, `main_arxiv.tex` lines 733–738):
  `VecDom`, `partitionedDomVec`, `bentley_divide_and_conquer_iff`, `twoStageEliminate`,
  `twoStageEliminate_pairwise_nonDom`, `exists_dominates_of_mem_twoStageEliminate`, `KDTree`,
  `IsValidKDTree`, `kdTree_boundingBox_prune_sound`, `kdIsDominated_iff`.
* Sections 4.1, 4.2.4, and 4.5.1 synthesis: `partitioned_cg_global_optimality`,
  `partitioned_cg_integral_global_optimality`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_02485

/-! ### 1. Coordinate Embeddings and Bentley's Multidimensional Divide-and-Conquer -/

/-- Componentwise Pareto dominance `∀ i, p i ≤ q i` on `ℝ^k`. -/
def VecDom (k : ℕ) (p q : Fin k → ℝ) : Prop :=
  ∀ i : Fin k, p i ≤ q i

theorem vecDom_refl (k : ℕ) (p : Fin k → ℝ) : VecDom k p p := fun _ => le_rfl

theorem vecDom_trans {k : ℕ} {p q r : Fin k → ℝ} (hpq : VecDom k p q) (hqr : VecDom k q r) :
    VecDom k p r := fun i => le_trans (hpq i) (hqr i)

/-- Order-reversing real encoding `-1` for `true` and `0` for `false` so `b₁ = true ∨ b₂ = false`
becomes `boolDomCoord b₁ ≤ boolDomCoord b₂`. -/
def boolDomCoord (b : Bool) : ℝ :=
  if b then -1 else 0

private theorem boolDomCoord_le_iff (b₁ b₂ : Bool) :
    boolDomCoord b₁ ≤ boolDomCoord b₂ ↔ (b₂ = true → b₁ = true) := by
  cases b₁ <;> cases b₂ <;> simp [boolDomCoord]

/-- Canonical 10-coordinate embedding of single-graph dominance (`DominatesSingleGraph`) into
`Fin 10 → ℝ` (`y`-side offset vector paired with `singleGraphDomVecLhs` when asymmetric `u_x` terms
appear; for `u_x = 0` or partitioned dominance, see `partitionedDomVec`). -/
def singleGraphDomVecLhs (x : RCSPPLabel) : Fin 10 → ℝ
  | 0 => x.d
  | 1 => x.s
  | 2 => x.dc
  | 3 => -(x.b20 : ℝ)
  | 4 => -(x.b15 : ℝ)
  | 5 => x.w + x.u
  | 6 => -x.r
  | 7 => boolDomCoord x.b30
  | 8 => boolDomCoord x.bc30
  | 9 => x.cost + 2 * x.u

/-- Right-hand coordinate vector for `DominatesSingleGraph`. -/
def singleGraphDomVecRhs (y : RCSPPLabel) : Fin 10 → ℝ
  | 0 => y.d
  | 1 => y.s
  | 2 => y.dc
  | 3 => -(y.b20 : ℝ)
  | 4 => -(y.b15 : ℝ)
  | 5 => y.w
  | 6 => -y.r
  | 7 => boolDomCoord y.b30
  | 8 => boolDomCoord y.bc30
  | 9 => y.cost

/-- Exact coordinatewise characterization of `DominatesSingleGraph` in `ℝ^10`. -/
theorem dominatesSingleGraph_iff_vecDom (x y : RCSPPLabel) :
    DominatesSingleGraph x y ↔ VecDom 10 (singleGraphDomVecLhs x) (singleGraphDomVecRhs y) := by
  rw [dominatesSingleGraph_def]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ i
    fin_cases i <;> simp only [singleGraphDomVecLhs, singleGraphDomVecRhs, neg_le_neg_iff,
      Nat.cast_le, boolDomCoord_le_iff] <;> assumption
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
    simp only [singleGraphDomVecLhs, singleGraphDomVecRhs, neg_le_neg_iff, Nat.cast_le,
      boolDomCoord_le_iff] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Canonical symmetric 12-coordinate embedding of `RCSPPLabel` into `Fin 12 → ℝ` realizing
`DominatesPartitioned` as homogeneous componentwise `VecDom 12`. -/
def partitionedDomVec (x : RCSPPLabel) : Fin 12 → ℝ
  | 0 => x.d
  | 1 => x.s
  | 2 => x.dc
  | 3 => -(x.b20 : ℝ)
  | 4 => -(x.b15 : ℝ)
  | 5 => x.w
  | 6 => x.w + x.u
  | 7 => -x.r
  | 8 => boolDomCoord x.b30
  | 9 => boolDomCoord x.bc30
  | 10 => x.cost
  | 11 => x.cost + 2 * x.u

/-- Exact equivalence `DominatesPartitioned x y ↔ VecDom 12 (partitionedDomVec x)
(partitionedDomVec y)` (and hence every `DominatesPartitionedRepaired x y` pair also satisfies
`VecDom 12 (partitionedDomVec x) (partitionedDomVec y)`). -/
theorem dominatesPartitioned_iff_vecDom (x y : RCSPPLabel) :
    DominatesPartitioned x y ↔ VecDom 12 (partitionedDomVec x) (partitionedDomVec y) := by
  rw [dominatesPartitioned_def]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ i
    fin_cases i <;> simp only [partitionedDomVec, neg_le_neg_iff, Nat.cast_le,
      boolDomCoord_le_iff] <;> assumption
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    have h8 := h 8; have h9 := h 9; have h10 := h 10; have h11 := h 11
    simp only [partitionedDomVec, neg_le_neg_iff, Nat.cast_le,
      boolDomCoord_le_iff] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Bentley's multidimensional divide-and-conquer reduction: when `L` and `R` are strictly
separated on the last coordinate (`∀ p ∈ L, ∀ q ∈ R, p (Fin.last k) < q (Fin.last k)`), dominance
of `y ∈ L ++ R` by another point `x ∈ L ++ R` (`x ≠ y`) reduces to two `(k + 1)`-dimensional
subproblems on `L` and `R` plus one `k`-dimensional cross-problem (`VecDom k (Fin.init x)
(Fin.init y)`) from `L` to `R`. -/
theorem bentley_divide_and_conquer_iff {k : ℕ} {L R : List (Fin (k + 1) → ℝ)}
    (hsep : ∀ p ∈ L, ∀ q ∈ R, p (Fin.last k) < q (Fin.last k))
    {y : Fin (k + 1) → ℝ} (hy : y ∈ L ++ R) :
    (∃ x ∈ L ++ R, x ≠ y ∧ VecDom (k + 1) x y) ↔
      (y ∈ L ∧ ∃ x ∈ L, x ≠ y ∧ VecDom (k + 1) x y) ∨
      (y ∈ R ∧ ((∃ x ∈ R, x ≠ y ∧ VecDom (k + 1) x y) ∨
        ∃ x ∈ L, VecDom k (Fin.init x) (Fin.init y))) := by
  have hdisj : ∀ p ∈ L, p ∉ R := fun p hp hpR => lt_irrefl _ (hsep p hp p hpR)
  constructor
  · rintro ⟨x, hx, hne, hdom⟩
    rcases List.mem_append.mp hy with hyL | hyR
    · refine Or.inl ⟨hyL, ?_⟩
      rcases List.mem_append.mp hx with hxL | hxR
      · exact ⟨x, hxL, hne, hdom⟩
      · exact absurd (hdom (Fin.last k)) (not_le_of_gt (hsep y hyL x hxR))
    · refine Or.inr ⟨hyR, ?_⟩
      rcases List.mem_append.mp hx with hxL | hxR
      · exact Or.inr ⟨x, hxL, fun i => hdom (Fin.castSucc i)⟩
      · exact Or.inl ⟨x, hxR, hne, hdom⟩
  · rintro (⟨_, x, hxL, hne, hdom⟩ | ⟨hyR, ⟨x, hxR, hne, hdom⟩ | ⟨x, hxL, hdom_k⟩⟩)
    · exact ⟨x, List.mem_append_left R hxL, hne, hdom⟩
    · exact ⟨x, List.mem_append_right L hxR, hne, hdom⟩
    · refine ⟨x, List.mem_append_left R hxL, fun heq => hdisj x hxL (heq ▸ hyR), ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j => hdom_k j) i
      exact le_of_lt (hsep x hxL y hyR)

/-! ### 2. Two-Stage Reverse-Pass Pareto Elimination and k-d Trees with Bounding Boxes -/

/-- Stage 1 of the two-stage non-dominated filter: scans incoming labels, inserting `x` whenever no
previously accepted label dominates `x` (without deleting earlier labels), accumulating survivors in
reverse arrival order. -/
def stage1Pass {α : Type*} (R : α → α → Prop) [DecidableRel R] : List α → List α → List α
  | acc, [] => acc
  | acc, x :: xs =>
      if ∃ a ∈ acc, R a x then stage1Pass R acc xs else stage1Pass R (x :: acc) xs

/-- Stage 2 of the two-stage non-dominated filter: scans Stage-1 survivors in opposite order of
arrival, retaining `y` iff no later-arriving survivor dominates `y`. -/
def stage2Pass {α : Type*} (R : α → α → Prop) [DecidableRel R] : List α → List α → List α
  | out, [] => out
  | out, y :: ys =>
      if ∃ z ∈ out, R z y then stage2Pass R out ys else stage2Pass R (y :: out) ys

/-- Complete two-stage forward-plus-reverse Pareto elimination algorithm. -/
def twoStageEliminate {α : Type*} (R : α → α → Prop) [DecidableRel R] (xs : List α) : List α :=
  stage2Pass R [] (stage1Pass R [] xs)

private theorem stage1Pass_props {α : Type*} (R : α → α → Prop) [DecidableRel R]
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z) :
    ∀ (acc xs : List α),
      acc.Pairwise (fun later earlier => ¬ R earlier later) →
      (∀ a ∈ acc, a ∈ stage1Pass R acc xs) ∧
      (∀ z ∈ stage1Pass R acc xs, z ∈ acc ∨ z ∈ xs) ∧
      (stage1Pass R acc xs).Pairwise (fun later earlier => ¬ R earlier later) ∧
      (∀ y ∈ xs, ∃ w ∈ stage1Pass R acc xs, R w y)
  | acc, [], hpw =>
      ⟨fun _ h => h, fun _ h => Or.inl h, hpw, fun _ h => False.elim (List.not_mem_nil h)⟩
  | acc, x :: xs, hpw => by
      dsimp only [stage1Pass]
      split_ifs with hex
      · obtain ⟨hsub, hmem, hpw', hdom⟩ := stage1Pass_props R hrefl htrans acc xs hpw
        refine ⟨hsub, fun z hz => (hmem z hz).imp_right (List.mem_cons_of_mem x), hpw', ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · obtain ⟨a, ha, hax⟩ := hex; exact ⟨a, hsub a ha, hax⟩
        · exact hdom y hy'
      · simp only [not_exists, not_and] at hex
        have hpw_c : (x :: acc).Pairwise (fun later earlier => ¬ R earlier later) :=
          List.pairwise_cons.mpr ⟨hex, hpw⟩
        obtain ⟨hsub, hmem, hpw', hdom⟩ := stage1Pass_props R hrefl htrans (x :: acc) xs hpw_c
        refine ⟨fun a ha => hsub a (List.mem_cons_of_mem x ha),
          fun z hz => ?_, hpw', fun y hy => ?_⟩
        · rcases hmem z hz with hza | hzs
          · rcases List.mem_cons.mp hza with hzx | ha
            · rw [hzx]; exact Or.inr List.mem_cons_self
            · exact Or.inl ha
          · exact Or.inr (List.mem_cons_of_mem x hzs)
        · rcases List.mem_cons.mp hy with hyx | hy'
          · rw [hyx]; exact ⟨x, hsub x List.mem_cons_self, hrefl x⟩
          · exact hdom y hy'

private theorem stage2Pass_props {α : Type*} (R : α → α → Prop) [DecidableRel R]
    (hrefl : ∀ x, R x x) :
    ∀ (out ys : List α),
      out.Pairwise (fun a b => ¬ R a b ∧ ¬ R b a) →
      ys.Pairwise (fun later earlier => ¬ R earlier later) →
      (∀ o ∈ out, ∀ y ∈ ys, ¬ R y o) →
      (∀ o ∈ out, o ∈ stage2Pass R out ys) ∧
      (∀ z ∈ stage2Pass R out ys, z ∈ out ∨ z ∈ ys) ∧
      (stage2Pass R out ys).Pairwise (fun a b => ¬ R a b ∧ ¬ R b a) ∧
      (∀ y ∈ ys, ∃ x ∈ stage2Pass R out ys, R x y)
  | out, [], hpw_o, _, _ =>
      ⟨fun _ h => h, fun _ h => Or.inl h, hpw_o, fun _ h => False.elim (List.not_mem_nil h)⟩
  | out, y :: ys, hpw_o, hpw_y, hcross => by
      obtain ⟨hy_ys, hpw_ys⟩ := List.pairwise_cons.mp hpw_y
      dsimp only [stage2Pass]
      split_ifs with hex
      · obtain ⟨hsub, hmem, hpw', hdom⟩ := stage2Pass_props R hrefl out ys hpw_o hpw_ys
          (fun o ho w hw => hcross o ho w (List.mem_cons_of_mem y hw))
        refine ⟨hsub, fun z hz => (hmem z hz).imp_right (List.mem_cons_of_mem y), hpw', ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with hwy | hw'
        · rw [hwy]; obtain ⟨z, hz, hzy⟩ := hex; exact ⟨z, hsub z hz, hzy⟩
        · exact hdom w hw'
      · simp only [not_exists, not_and] at hex
        have hpw_c : (y :: out).Pairwise (fun a b => ¬ R a b ∧ ¬ R b a) :=
          List.pairwise_cons.mpr ⟨fun o ho => ⟨hcross o ho y List.mem_cons_self, hex o ho⟩, hpw_o⟩
        have hcross_c : ∀ o ∈ y :: out, ∀ w ∈ ys, ¬ R w o := by
          intro o ho w hw
          rcases List.mem_cons.mp ho with hoy | ho'
          · rw [hoy]; exact hy_ys w hw
          · exact hcross o ho' w (List.mem_cons_of_mem y hw)
        obtain ⟨hsub, hmem, hpw', hdom⟩ :=
          stage2Pass_props R hrefl (y :: out) ys hpw_c hpw_ys hcross_c
        refine ⟨fun o ho => hsub o (List.mem_cons_of_mem y ho),
          fun z hz => ?_, hpw', fun w hw => ?_⟩
        · rcases hmem z hz with hzo | hzs
          · rcases List.mem_cons.mp hzo with hzy | ho
            · rw [hzy]; exact Or.inr List.mem_cons_self
            · exact Or.inl ho
          · exact Or.inr (List.mem_cons_of_mem y hzs)
        · rcases List.mem_cons.mp hw with hwy | hw'
          · rw [hwy]; exact ⟨y, hsub y List.mem_cons_self, hrefl y⟩
          · exact hdom w hw'

/-- Subset and pairwise mutual non-dominance of `twoStageEliminate R xs` for any reflexive,
transitive dominance relation `R`: every element of `twoStageEliminate R xs` belongs to `xs`, and
no surviving element dominates any other surviving element (`¬ R a b ∧ ¬ R b a`). -/
theorem twoStageEliminate_pairwise_nonDom {α : Type*} (R : α → α → Prop) [DecidableRel R]
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z) (xs : List α) :
    (∀ x ∈ twoStageEliminate R xs, x ∈ xs) ∧
      (twoStageEliminate R xs).Pairwise (fun a b => ¬ R a b ∧ ¬ R b a) := by
  obtain ⟨_, hmem1, hpw1, _⟩ := stage1Pass_props R hrefl htrans [] xs List.Pairwise.nil
  obtain ⟨_, hmem2, hpw2, _⟩ := stage2Pass_props R hrefl [] (stage1Pass R [] xs)
    List.Pairwise.nil hpw1 (fun _ ho => False.elim (List.not_mem_nil ho))
  refine ⟨fun x hx => ?_, hpw2⟩
  rcases hmem2 x hx with hnil | hs1
  · exact False.elim (List.not_mem_nil hnil)
  · rcases hmem1 x hs1 with hnil | hxs
    · exact False.elim (List.not_mem_nil hnil)
    · exact hxs

/-- Pareto completeness of `twoStageEliminate R xs` for any reflexive, transitive dominance
relation `R`: every input label `y ∈ xs` is dominated by at least one retained survivor
`x ∈ twoStageEliminate R xs` (`R x y`). -/
theorem exists_dominates_of_mem_twoStageEliminate {α : Type*} (R : α → α → Prop) [DecidableRel R]
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z) {xs : List α} {y : α}
    (hy : y ∈ xs) : ∃ x ∈ twoStageEliminate R xs, R x y := by
  obtain ⟨_, _, hpw1, hdom1⟩ := stage1Pass_props R hrefl htrans [] xs List.Pairwise.nil
  obtain ⟨_, _, _, hdom2⟩ := stage2Pass_props R hrefl [] (stage1Pass R [] xs)
    List.Pairwise.nil hpw1 (fun _ ho => False.elim (List.not_mem_nil ho))
  obtain ⟨w, hw, hwy⟩ := hdom1 y hy
  obtain ⟨x, hx, hxw⟩ := hdom2 w hw
  exact ⟨x, hx, htrans hxw hwy⟩

/-- Cyclic splitting coordinate `ℓ mod k` at depth `ℓ` in a `k`-dimensional tree. -/
def kdSplitDim {k : ℕ} (hk : 0 < k) (ℓ : ℕ) : Fin k :=
  ⟨ℓ % k, Nat.mod_lt ℓ hk⟩

/-- A `k`-dimensional tree storing points in `Fin k → ℝ` together with a subtree componentwise
lower-bound vector `bound` (`u_r`). -/
inductive KDTree (k : ℕ) : Type
  /-- Empty subtree. -/
  | leaf : KDTree k
  /-- Internal node at `point` with subtree ideal bound `bound` and `left`/`right` children. -/
  | node (point : Fin k → ℝ) (bound : Fin k → ℝ) (left right : KDTree k) : KDTree k

/-- List of all points stored in a `KDTree k`. -/
def kdPoints {k : ℕ} : KDTree k → List (Fin k → ℝ)
  | .leaf => []
  | .node p _ l r => p :: (kdPoints l ++ kdPoints r)

/-- Structural invariant of a `k`-d tree rooted at level `ℓ`:
1. Left-child points are strictly better (`<`) on coordinate `ℓ mod k`, and right-child points are
   worse or equal (`≥`) on coordinate `ℓ mod k`.
2. Each coordinate `i` of `bound` (`u_r`) equals the minimum value of coordinate `i` across all
   points in the subtree rooted at the node. -/
def IsValidKDTree {k : ℕ} (hk : 0 < k) : ℕ → KDTree k → Prop
  | _, .leaf => True
  | ℓ, .node p u_r l r =>
      let d := kdSplitDim hk ℓ
      (∀ q ∈ kdPoints l, q d < p d) ∧
      (∀ q ∈ kdPoints r, p d ≤ q d) ∧
      (∀ i : Fin k, (∀ q ∈ p :: (kdPoints l ++ kdPoints r), u_r i ≤ q i) ∧
        ∃ q ∈ p :: (kdPoints l ++ kdPoints r), u_r i = q i) ∧
      IsValidKDTree hk (ℓ + 1) l ∧ IsValidKDTree hk (ℓ + 1) r

/-- Constructive insertion of a point `x` into a `KDTree k` at level `ℓ`, updating subtree ideal
bounds `u_r` componentwise. -/
noncomputable def kdInsert {k : ℕ} (hk : 0 < k) (ℓ : ℕ) (x : Fin k → ℝ) : KDTree k → KDTree k
  | .leaf => .node x x .leaf .leaf
  | .node p u_r l r => by
      classical
      exact if x (kdSplitDim hk ℓ) < p (kdSplitDim hk ℓ) then
        .node p (fun i => min (u_r i) (x i)) (kdInsert hk (ℓ + 1) x l) r
      else
        .node p (fun i => min (u_r i) (x i)) l (kdInsert hk (ℓ + 1) x r)

private theorem mem_kdPoints_kdInsert_iff {k : ℕ} (hk : 0 < k) :
    ∀ (ℓ : ℕ) (x : Fin k → ℝ) (t : KDTree k) (z : Fin k → ℝ),
      z ∈ kdPoints (kdInsert hk ℓ x t) ↔ z = x ∨ z ∈ kdPoints t
  | _, x, .leaf, z => by simp [kdInsert, kdPoints]
  | ℓ, x, .node p u_r l r, z => by
      classical
      dsimp only [kdInsert]
      split_ifs with hlt
      · simp only [kdPoints, List.mem_cons, List.mem_append,
          mem_kdPoints_kdInsert_iff hk (ℓ + 1) x l z]
        tauto
      · simp only [kdPoints, List.mem_cons, List.mem_append,
          mem_kdPoints_kdInsert_iff hk (ℓ + 1) x r z]
        tauto

/-- `kdInsert` preserves `IsValidKDTree` at every level `ℓ`, constructively inhabiting valid `k`-d
trees for arbitrary point sequences. -/
theorem kdInsert_preserves_valid {k : ℕ} (hk : 0 < k) :
    ∀ (ℓ : ℕ) (x : Fin k → ℝ) (t : KDTree k),
      IsValidKDTree hk ℓ t → IsValidKDTree hk ℓ (kdInsert hk ℓ x t)
  | _, x, .leaf, _ =>
      ⟨fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h),
        fun _ => ⟨fun _ h => by rw [List.mem_singleton.mp h], x, List.mem_cons_self, rfl⟩,
        trivial, trivial⟩
  | ℓ, x, .node p u_r l r, ⟨hl, hr, hbox, hvl, hvr⟩ => by
      classical
      dsimp only [kdInsert]
      split_ifs with hlt
      · refine ⟨fun q hq => ?_, hr, fun i => ⟨fun q hq => ?_, ?_⟩,
          kdInsert_preserves_valid hk (ℓ + 1) x l hvl, hvr⟩
        · rcases (mem_kdPoints_kdInsert_iff hk (ℓ + 1) x l q).mp hq with rfl | hql
          · exact hlt
          · exact hl q hql
        · simp only [List.mem_cons, List.mem_append,
            mem_kdPoints_kdInsert_iff hk (ℓ + 1) x l q] at hq
          rcases hq with hqp | (hqx | hql) | hqr
          · rw [hqp]; exact min_le_of_left_le ((hbox i).1 p List.mem_cons_self)
          · rw [hqx]; exact min_le_right _ _
          · exact min_le_of_left_le
              ((hbox i).1 q (List.mem_cons_of_mem p (List.mem_append_left _ hql)))
          · exact min_le_of_left_le
              ((hbox i).1 q (List.mem_cons_of_mem p (List.mem_append_right _ hqr)))
        · rcases le_total (u_r i) (x i) with hle | hle
          · obtain ⟨q, hq, hqi⟩ := (hbox i).2
            refine ⟨q, ?_, by dsimp only; rw [min_eq_left hle, hqi]⟩
            simp only [List.mem_cons, List.mem_append,
              mem_kdPoints_kdInsert_iff hk (ℓ + 1) x l q] at hq ⊢
            tauto
          · refine ⟨x, ?_, by dsimp only; exact min_eq_right hle⟩
            simp [mem_kdPoints_kdInsert_iff hk (ℓ + 1) x l x]
      · refine ⟨hl, fun q hq => ?_, fun i => ⟨fun q hq => ?_, ?_⟩, hvl,
          kdInsert_preserves_valid hk (ℓ + 1) x r hvr⟩
        · rcases (mem_kdPoints_kdInsert_iff hk (ℓ + 1) x r q).mp hq with hqx | hqr
          · rw [hqx]; exact not_lt.mp hlt
          · exact hr q hqr
        · simp only [List.mem_cons, List.mem_append,
            mem_kdPoints_kdInsert_iff hk (ℓ + 1) x r q] at hq
          rcases hq with hqp | hql | (hqx | hqr)
          · rw [hqp]; exact min_le_of_left_le ((hbox i).1 p List.mem_cons_self)
          · exact min_le_of_left_le
              ((hbox i).1 q (List.mem_cons_of_mem p (List.mem_append_left _ hql)))
          · rw [hqx]; exact min_le_right _ _
          · exact min_le_of_left_le
              ((hbox i).1 q (List.mem_cons_of_mem p (List.mem_append_right _ hqr)))
        · rcases le_total (u_r i) (x i) with hle | hle
          · obtain ⟨q, hq, hqi⟩ := (hbox i).2
            refine ⟨q, ?_, by dsimp only; rw [min_eq_left hle, hqi]⟩
            simp only [List.mem_cons, List.mem_append,
              mem_kdPoints_kdInsert_iff hk (ℓ + 1) x r q] at hq ⊢
            tauto
          · refine ⟨x, ?_, by dsimp only; exact min_eq_right hle⟩
            simp [mem_kdPoints_kdInsert_iff hk (ℓ + 1) x r x]

/-- Bounding-box pruning soundness: if a query point `q` is not dominated by the subtree lower
bound `u_r`, it is not dominated by any point in the subtree rooted at the node. -/
theorem kdTree_boundingBox_prune_sound {k : ℕ} (hk : 0 < k) {ℓ : ℕ}
    {p u_r : Fin k → ℝ} {l r : KDTree k} (hvalid : IsValidKDTree hk ℓ (.node p u_r l r))
    {q : Fin k → ℝ} (hnot_dom : ¬ VecDom k u_r q) :
    ∀ x ∈ kdPoints (.node p u_r l r), ¬ VecDom k x q := by
  intro x hx hdom
  exact hnot_dom fun i => le_trans ((hvalid.2.2.1 i).1 x hx) (hdom i)

/-- Pruned dominance query on a `KDTree k` using both the subtree ideal bounding box `u_r` and the
level-`ℓ mod k` split coordinate to skip `p` and the right subtree whenever
`q (ℓ mod k) < p (ℓ mod k)`. -/
noncomputable def kdIsDominated {k : ℕ} (hk : 0 < k) (ℓ : ℕ) (q : Fin k → ℝ) : KDTree k → Bool
  | .leaf => false
  | .node p u_r l r => by
      classical
      exact if VecDom k u_r q then
        if q (kdSplitDim hk ℓ) < p (kdSplitDim hk ℓ) then
          kdIsDominated hk (ℓ + 1) q l
        else
          decide (VecDom k p q) || kdIsDominated hk (ℓ + 1) q l ||
            kdIsDominated hk (ℓ + 1) q r
      else false

/-- Exactness of `kdIsDominated` on any valid `k`-d tree: bounding-box pruning (`u_r`) and
split-coordinate right-subtree skipping preserve 100% of dominance relationships. -/
theorem kdIsDominated_iff {k : ℕ} (hk : 0 < k) :
    ∀ (ℓ : ℕ) (q : Fin k → ℝ) (t : KDTree k), IsValidKDTree hk ℓ t →
      (kdIsDominated hk ℓ q t = true ↔ ∃ x ∈ kdPoints t, VecDom k x q)
  | _, _, .leaf, _ => by simp [kdIsDominated, kdPoints]
  | ℓ, q, .node p u_r l r, hvalid => by
      classical
      obtain ⟨hl_lt, hr_ge, hbox, hvl, hvr⟩ := hvalid
      dsimp only [kdIsDominated]
      split_ifs with hbox_dom hqd_lt
      · rw [kdIsDominated_iff hk (ℓ + 1) q l hvl]
        simp only [kdPoints, List.mem_cons, List.mem_append]
        constructor
        · rintro ⟨x, hxl, hdom⟩; exact ⟨x, Or.inr (Or.inl hxl), hdom⟩
        · rintro ⟨x, hxp | hxl | hxr, hdom⟩
          · rw [hxp] at hdom; exact absurd (hdom (kdSplitDim hk ℓ)) (not_le_of_gt hqd_lt)
          · exact ⟨x, hxl, hdom⟩
          · exact absurd (le_trans (hr_ge x hxr) (hdom (kdSplitDim hk ℓ)))
              (not_le_of_gt hqd_lt)
      · simp only [Bool.or_eq_true, decide_eq_true_eq,
          kdIsDominated_iff hk (ℓ + 1) q l hvl, kdIsDominated_iff hk (ℓ + 1) q r hvr,
          kdPoints, List.mem_cons, List.mem_append]
        constructor
        · rintro ((hpq | ⟨x, hxl, hdom⟩) | ⟨x, hxr, hdom⟩)
          · exact ⟨p, Or.inl rfl, hpq⟩
          · exact ⟨x, Or.inr (Or.inl hxl), hdom⟩
          · exact ⟨x, Or.inr (Or.inr hxr), hdom⟩
        · rintro ⟨x, hxp | hxl | hxr, hdom⟩
          · rw [hxp] at hdom; exact Or.inl (Or.inl hdom)
          · exact Or.inl (Or.inr ⟨x, hxl, hdom⟩)
          · exact Or.inr ⟨x, hxr, hdom⟩
      · constructor
        · intro hf; cases hf
        · rintro ⟨x, hx, hdom⟩
          exact kdTree_boundingBox_prune_sound hk ⟨hl_lt, hr_ge, hbox, hvl, hvr⟩ hbox_dom x hx hdom

/-! ### 3. End-to-End Synthesis: Partitioned Label-Setting Column Generation Optimality -/

/-- End-to-end synthesis of partitioned label-setting pricing and column generation global LP/IP
lower-bound optimality: if `x` is an optimal RMP solution with dual potentials `dual`, and in all
three partitioned subproblems (`noRest30`, `uncenteredRest30`, `centeredRest30`) every accepted
path/walk is Pareto-dominated (`DominatesPartitionedRepaired`) at `target` by a frontier label `f`
with `0 ≤ f.cost`, then `x` is globally LP-optimal across `allFeasibleShifts I` and
`masterObj I cols x ≤ objective I S` for every feasible BDSP solution `S`. -/
theorem partitioned_cg_global_optimality {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    {x : Finset I.legs → ℝ} {dual : I.legs → ℝ}
    (hpool : IsFeasibleColumnPool I cols) (hx : IsMasterLPFeasible I cols x)
    (hopt : masterObj I cols x = dualObj I dual)
    (F0 F60 F90 : List RCSPPLabel)
    (hdom0 : ∀ legs, AcceptsNoRest30Path I dual legs →
      ∃ f ∈ F0, DominatesPartitionedRepaired f (pathTargetLabel (extendLabel I 0 dual none) legs))
    (hdom60 : ∀ w, AcceptsUncenteredGraphWalk I dual w →
      ∃ f ∈ F60, DominatesPartitionedRepaired f (extWalkTargetLabel I 60 dual w))
    (hdom90 : ∀ w, AcceptsCenteredGraphWalk I dual w →
      ∃ f ∈ F90, DominatesPartitionedRepaired f (extWalkTargetLabel I 90 dual w))
    (hnonneg0 : ∀ f ∈ F0, 0 ≤ f.cost)
    (hnonneg60 : ∀ f ∈ F60, 0 ≤ f.cost)
    (hnonneg90 : ∀ f ∈ F90, 0 ≤ f.cost) :
    (∀ y : Finset I.legs → ℝ, IsMasterLPFeasible I (allFeasibleShifts I) y →
      masterObj I cols x ≤ masterObj I (allFeasibleShifts I) y) ∧
    (∀ S : Solution I, IsFeasibleSolution I S → masterObj I cols x ≤ objective I S) := by
  have hcost_dom : ∀ {a b : RCSPPLabel}, DominatesPartitionedRepaired a b → a.cost ≤ b.cost :=
    fun h => ((dominatesPartitioned_def _ _).mp
      ((dominatesPartitionedRepaired_def _ _).mp h).1).2.2.2.2.2.2.2.2.2.2.1
  have hno_neg : ∀ s ∈ allFeasibleShifts I, 0 ≤ shiftReducedCost I dual s :=
    (staged_pricing_stopping_sound I dual 0
      (fun legs ha => by
        obtain ⟨f, hf, hd⟩ := hdom0 legs ha; linarith [hnonneg0 f hf, hcost_dom hd])
      (fun w ha => by
        obtain ⟨f, hf, hd⟩ := hdom60 w ha; linarith [hnonneg60 f hf, hcost_dom hd])
      (fun w ha => by
        obtain ⟨f, hf, hd⟩ := hdom90 w ha; linarith [hnonneg90 f hf, hcost_dom hd])).2
  exact ⟨(cg_global_lp_optimality hpool hx hopt hno_neg).2.2,
    fun S hS => cg_global_lower_bound hpool hx hopt hno_neg hS⟩

/-- Integral specialization of `partitioned_cg_global_optimality`: when `x` is binary on `cols`
and all three partitioned Pareto frontiers have nonnegative cost, `masterVecToSolution` returns a
globally optimal feasible BDSP schedule minimizing `objective I`. -/
theorem partitioned_cg_integral_global_optimality {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ} {dual : I.legs → ℝ}
    (hpool : IsFeasibleColumnPool I cols) (hx : IsMasterLPFeasible I cols x)
    (hint : ∀ s ∈ cols, x s = 0 ∨ x s = 1) (hopt : masterObj I cols x = dualObj I dual)
    (F0 F60 F90 : List RCSPPLabel)
    (hdom0 : ∀ legs, AcceptsNoRest30Path I dual legs →
      ∃ f ∈ F0, DominatesPartitionedRepaired f (pathTargetLabel (extendLabel I 0 dual none) legs))
    (hdom60 : ∀ w, AcceptsUncenteredGraphWalk I dual w →
      ∃ f ∈ F60, DominatesPartitionedRepaired f (extWalkTargetLabel I 60 dual w))
    (hdom90 : ∀ w, AcceptsCenteredGraphWalk I dual w →
      ∃ f ∈ F90, DominatesPartitionedRepaired f (extWalkTargetLabel I 90 dual w))
    (hnonneg0 : ∀ f ∈ F0, 0 ≤ f.cost)
    (hnonneg60 : ∀ f ∈ F60, 0 ≤ f.cost)
    (hnonneg90 : ∀ f ∈ F90, 0 ≤ f.cost) :
    let hIP : IsMasterIPFeasible I cols x := ⟨hx.1, hint, hx.2.2⟩
    let S_star := masterVecToSolution I cols x hpool hIP
    IsFeasibleSolution I S_star ∧
      ∀ S : Solution I, IsFeasibleSolution I S → objective I S_star ≤ objective I S := by
  have hcost_dom : ∀ {a b : RCSPPLabel}, DominatesPartitionedRepaired a b → a.cost ≤ b.cost :=
    fun h => ((dominatesPartitioned_def _ _).mp
      ((dominatesPartitionedRepaired_def _ _).mp h).1).2.2.2.2.2.2.2.2.2.2.1
  have hno_neg : ∀ s ∈ allFeasibleShifts I, 0 ≤ shiftReducedCost I dual s :=
    (staged_pricing_stopping_sound I dual 0
      (fun legs ha => by
        obtain ⟨f, hf, hd⟩ := hdom0 legs ha; linarith [hnonneg0 f hf, hcost_dom hd])
      (fun w ha => by
        obtain ⟨f, hf, hd⟩ := hdom60 w ha; linarith [hnonneg60 f hf, hcost_dom hd])
      (fun w ha => by
        obtain ⟨f, hf, hd⟩ := hdom90 w ha; linarith [hnonneg90 f hf, hcost_dom hd])).2
  exact cg_integral_global_optimality hpool hx hint hopt hno_neg

end Papers.arxiv_2505_02485
