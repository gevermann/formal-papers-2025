module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elodie Maignant, Tim Conrad, Christoph von
   Tycowicz, "Tree inference with varifold distances", arXiv:2507.11313 (v1),
   https://arxiv.org/abs/2507.11313. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11313.EdgeOrthogonality
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

/-!
# Construction of a Shortest-Path Distance on Embedded Rooted Trees (Section 4, Proposition 1)

This module formalizes Section 4 of Maignant, Conrad, and von Tycowicz (*Tree inference with
varifold distances*, arXiv:2507.11313v1), constructing the varifold node similarity measure
$\Delta(i, j)$ on an embedded rooted tree $T$ and proving its asymptotic equivalence to the
canonical weighted tree shortest-path distance `E.T.weightedDist (E.nodeSimilarity σx σt)` in the
joint small-scale regime $\sigma_x, \sigma_t \to 0$ with $k_1 \sigma_x \le \sigma_t \le k_2
\sigma_x$ (**Proposition 1**), together with the resulting asymptotic triangle inequality
(Equation 9) and asymptotic Simões-Pereira / Buneman four-point condition (Equation 10).

## Main declarations

* `Papers.arxiv_2507_11313.EmbeddedRootedTree.nodeSimilarity`: The varifold node similarity
  measure $\Delta(i, j) = d_{W^\ast}([x_r, x_i], [x_r, x_j])^2$ (Equation 8).
* `Papers.arxiv_2507_11313.EmbeddedRootedTree.isPosEdgeWeight_nodeSimilarity`: Positivity and
  symmetry of `E.nodeSimilarity σx σt` as an edge weight on `E.T`.
* `Papers.arxiv_2507_11313.EmbeddedRootedTree.shortestPathDeltaSum`: The canonical weighted tree
  shortest-path distance `E.T.weightedDist (E.nodeSimilarity σx σt)`, equal to
  $\sum_{k=1}^{N-1} \Delta(i_k, i_{k+1})$ along the unique tree path $i = i_1, \dots, i_N = j$.
* `Papers.arxiv_2507_11313.EmbeddedRootedTree.nodeSimilarity_sub_shortestPathDeltaSum_isLittleO`,
  `Papers.arxiv_2507_11313.EmbeddedRootedTree.nodeSimilarity_isEquivalent_shortestPathDeltaSum`,
  `Papers.arxiv_2507_11313.EmbeddedRootedTree.nodeSimilarity_isEquivalent_sum_shortestPath`:
  **Proposition 1** — asymptotic equivalence
  $\Delta(i, j) \sim \sum_{k=1}^{N-1} \Delta(i_k, i_{k+1})$ as $\sigma_x, \sigma_t \to 0$ with
  $\sigma_x \asymp \sigma_t$.
* `Papers.arxiv_2507_11313.EmbeddedRootedTree.maxEdgeDelta`: Maximum edge similarity
  $\sup_{e \in E} \Delta(e)$ on a finite tree.
* `Papers.arxiv_2507_11313.EmbeddedRootedTree.nodeSimilarity_triangle_violation_isLittleO`,
  `Papers.arxiv_2507_11313.EmbeddedRootedTree.exists_isLittleO_nodeSimilarity_triangle`:
  Asymptotic triangle inequality (Equation 9).
* `Papers.arxiv_2507_11313.EmbeddedRootedTree.nodeSimilarity_four_point_violation_isLittleO`,
  `Papers.arxiv_2507_11313.EmbeddedRootedTree.exists_isLittleO_nodeSimilarity_four_point`:
  Asymptotic four-point condition (Equation 10).

## Source correspondence

* Section 4 (`GSI25-136.tex`, lines 165–289): Equation (8),
  Proposition 1, proof via common-ancestor prefix
  cancellation and Lemmas 1–2, Equation (9), and Equation (10).
-/

open Set Filter MeasureTheory intervalIntegral SimpleGraph Asymptotics
open scoped Topology BigOperators

public section

namespace Papers.arxiv_2507_11313

/-! ### 1. Degenerate-Interval and Prefix-Cancellation Helpers -/

section VarifoldHelpers

variable {n : ℕ}

private theorem varifoldInner_of_a_eq_b_left (σx σt : ℝ)
    {γ₁ : SmoothRegularCurve n} (h : γ₁.a = γ₁.b) (γ₂ : SmoothRegularCurve n) :
    varifoldInner σx σt γ₁ γ₂ = 0 := by
  rw [varifoldInner_def, h, intervalIntegral.integral_same]

private theorem varifoldNormSq_of_a_eq_b (σx σt : ℝ)
    {γ : SmoothRegularCurve n} (h : γ.a = γ.b) : varifoldNormSq σx σt γ = 0 := by
  rw [varifoldNormSq_def]
  exact varifoldInner_of_a_eq_b_left σx σt h γ

private theorem varifoldDistSq_of_a_eq_b_left (σx σt : ℝ)
    {γ₁ : SmoothRegularCurve n} (h : γ₁.a = γ₁.b) (γ₂ : SmoothRegularCurve n) :
    varifoldDistSq σx σt γ₁ γ₂ = varifoldNormSq σx σt γ₂ := by
  rw [varifoldDistSq_def, varifoldNormSq_of_a_eq_b σx σt h,
    varifoldInner_of_a_eq_b_left σx σt h γ₂]
  ring

/-- Congruence form of shared-prefix cancellation for the squared varifold distance: if $\gamma_1$
and $\gamma_2$ share the same starting parameter $a_1 = a_2$ and agree in position and derivative on
$[a_1, c]$ for $c \in [a_1, b_1] \cap [a_2, b_2]$, then $d_{W^\ast}(\gamma_1, \gamma_2)^2$ equals
the squared varifold distance between their suffix restrictions on $[c, b_1]$ and $[c, b_2]$. -/
theorem varifoldDistSq_cancel_shared_prefix_congr (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) {c : ℝ}
    (hc₁ : c ∈ Set.Icc γ₁.a γ₁.b) (hc₂ : c ∈ Set.Icc γ₂.a γ₂.b) (ha : γ₁.a = γ₂.a)
    (hfun : ∀ s ∈ Set.Icc γ₁.a c, γ₁.toFun s = γ₂.toFun s)
    (hderiv : ∀ s ∈ Set.Icc γ₁.a c, deriv γ₁.toFun s = deriv γ₂.toFun s) :
    varifoldDistSq σx σt γ₁ γ₂ =
      varifoldDistSq σx σt (γ₁.restrict c γ₁.b hc₁.1 hc₁.2 le_rfl)
        (γ₂.restrict c γ₂.b hc₂.1 hc₂.2 le_rfl) := by
  refine varifoldDistSq_cancel_shared_prefix σx σt γ₁ γ₂ hc₁ hc₂ ?_
  refine varifoldElem_congr σx σt (by simp [ha]) (by simp) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · simp only [SmoothRegularCurve.restrict_a, SmoothRegularCurve.restrict_b,
      SmoothRegularCurve.restrict_toFun] at hs ⊢
    exact hfun s hs
  · simp only [SmoothRegularCurve.restrict_a, SmoothRegularCurve.restrict_b,
      SmoothRegularCurve.restrict_toFun] at hs ⊢
    exact hderiv s hs

end VarifoldHelpers

namespace EmbeddedRootedTree

variable {V : Type*} {n : ℕ} (E : EmbeddedRootedTree V n)

/-! ### 2. Node Similarity Measure $\Delta(i, j)$ (Equation 8) and Edge Weights -/

/-- The varifold node similarity measure $\Delta(i, j) = d_{W^\ast}([x_r, x_i], [x_r, x_j])^2$
between nodes $i$ and $j$ of the embedded rooted tree (Equation 8). -/
noncomputable def nodeSimilarity (σx σt : ℝ) (i j : V) : ℝ :=
  varifoldDistSq σx σt (E.rootCurve i) (E.rootCurve j)

theorem nodeSimilarity_def (σx σt : ℝ) (i j : V) :
    E.nodeSimilarity σx σt i j = varifoldDistSq σx σt (E.rootCurve i) (E.rootCurve j) := by rfl

@[simp]
theorem nodeSimilarity_self (σx σt : ℝ) (i : V) : E.nodeSimilarity σx σt i i = 0 :=
  varifoldDistSq_self σx σt (E.rootCurve i)

theorem nodeSimilarity_comm (σx σt : ℝ) (i j : V) :
    E.nodeSimilarity σx σt i j = E.nodeSimilarity σx σt j i :=
  varifoldDistSq_comm σx σt (E.rootCurve i) (E.rootCurve j)

theorem nodeSimilarity_nonneg (σx σt : ℝ) (i j : V) :
    0 ≤ E.nodeSimilarity σx σt i j :=
  varifoldDistSq_nonneg σx σt (E.rootCurve i) (E.rootCurve j)

/-! ### 3. Root-Path Prefix Agreement and Edge-Sum Decomposition -/

/-- By induction on vertex depth from the root `E.r`, for any ancestor `m` of `u`
(`E.isTree.IsAncestor E.r m u`), `(E.rootCurve m).b ≤ (E.rootCurve u).b` and `E.rootCurve u` agrees
with `E.rootCurve m` in position and derivative on `[0, (E.rootCurve m).b]`. -/
theorem rootCurve_prefix_eq_of_mem_support {m u : V}
    (hm : E.isTree.IsAncestor E.r m u) :
    (E.rootCurve m).b ≤ (E.rootCurve u).b ∧
      (∀ s ∈ Set.Icc 0 (E.rootCurve m).b, (E.rootCurve u).toFun s = (E.rootCurve m).toFun s) ∧
      (∀ s ∈ Set.Icc 0 (E.rootCurve m).b,
        deriv (E.rootCurve u).toFun s = deriv (E.rootCurve m).toFun s) := by
  generalize hd : E.T.vertexLength E.r u = d
  induction d using Nat.strongRecOn generalizing u with
  | ind d ih =>
    by_cases hum : u = m
    · subst hum; exact ⟨le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · have hur : u ≠ E.r := by
        rintro rfl
        exact hum (E.isTree.isAncestor_root_iff.mp hm).symm
      let p := E.isTree.treeParent E.r u
      have hp : IsParent E.isTree E.r p u := E.isTree.isChild_treeParent hur
      have hm_p : E.isTree.IsAncestor E.r m p :=
        ((E.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hur).mp hm).resolve_left
          (Ne.symm hum)
      have hdist_p : E.T.vertexLength E.r p < d := by
        have := E.isTree.vertexLength_treeParent_add_one hur
        dsimp [p]
        omega
      obtain ⟨hbm_le, hfun_p, hderiv_p⟩ := ih (E.T.vertexLength E.r p) hdist_p hm_p rfl
      have hbp_lt : (E.rootCurve p).b < (E.rootCurve u).b := E.rootCurve_b_lt_of_isParent hp
      refine ⟨hbm_le.trans hbp_lt.le, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · rw [E.rootCurve_toFun_eq_of_isParent hp s ⟨hs.1, hs.2.trans hbm_le⟩, hfun_p s hs]
      · rw [E.rootCurve_deriv_eq_of_isParent hp s ⟨hs.1, hs.2.trans hbm_le⟩, hderiv_p s hs]

/-- If `m` is an ancestor of `u`, then `(E.rootCurve m).b ≤ (E.rootCurve u).b`. -/
theorem rootCurve_b_le_of_mem_support {m u : V} (hm : E.isTree.IsAncestor E.r m u) :
    (E.rootCurve m).b ≤ (E.rootCurve u).b :=
  (E.rootCurve_prefix_eq_of_mem_support hm).1

/-- If `m` is an ancestor of `u`, then `E.rootCurve u` agrees with `E.rootCurve m` on `[0, b_m]`. -/
theorem rootCurve_toFun_eq_of_mem_support {m u : V} (hm : E.isTree.IsAncestor E.r m u) :
    ∀ s ∈ Set.Icc 0 (E.rootCurve m).b, (E.rootCurve u).toFun s = (E.rootCurve m).toFun s :=
  (E.rootCurve_prefix_eq_of_mem_support hm).2.1

/-- If `m` is an ancestor of `u`, then `deriv (E.rootCurve u).toFun` agrees with
`deriv (E.rootCurve m).toFun` on `[0, b_m]`. -/
theorem rootCurve_deriv_eq_of_mem_support {m u : V} (hm : E.isTree.IsAncestor E.r m u) :
    ∀ s ∈ Set.Icc 0 (E.rootCurve m).b,
      deriv (E.rootCurve u).toFun s = deriv (E.rootCurve m).toFun s :=
  (E.rootCurve_prefix_eq_of_mem_support hm).2.2

/-- If `m` is an ancestor of `u`, then `(E.edgeCurve m u).a = (E.rootCurve m).b`. -/
theorem edgeCurve_a_of_mem_support {m u : V} (hm : E.isTree.IsAncestor E.r m u) :
    (E.edgeCurve m u).a = (E.rootCurve m).b :=
  E.edgeCurve_a_of_le (E.rootCurve_b_le_of_mem_support hm)

@[simp]
theorem edgeCurve_self_a_eq_b (m : V) : (E.edgeCurve m m).a = (E.edgeCurve m m).b := by
  rw [E.edgeCurve_a_of_le le_rfl, E.edgeCurve_b]

/-- If `m` is a common ancestor of `i` and `j`, canceling the shared curve prefix on `[0, b_m]`
reduces `E.nodeSimilarity σx σt i j` to the squared varifold distance between the suffix curves
`E.edgeCurve m i` and `E.edgeCurve m j`. -/
theorem nodeSimilarity_eq_varifoldDistSq_edgeCurve_of_common_ancestor
    (σx σt : ℝ) {m i j : V} (hmi : E.isTree.IsAncestor E.r m i)
    (hmj : E.isTree.IsAncestor E.r m j) :
    E.nodeSimilarity σx σt i j = varifoldDistSq σx σt (E.edgeCurve m i) (E.edgeCurve m j) := by
  have hbi : (E.rootCurve m).b ≤ (E.rootCurve i).b := E.rootCurve_b_le_of_mem_support hmi
  have hbj : (E.rootCurve m).b ≤ (E.rootCurve j).b := E.rootCurve_b_le_of_mem_support hmj
  have hci : (E.rootCurve m).b ∈ Set.Icc (E.rootCurve i).a (E.rootCurve i).b := by
    rw [E.rootCurve_a i]; exact ⟨E.rootCurve_b_nonneg m, hbi⟩
  have hcj : (E.rootCurve m).b ∈ Set.Icc (E.rootCurve j).a (E.rootCurve j).b := by
    rw [E.rootCurve_a j]; exact ⟨E.rootCurve_b_nonneg m, hbj⟩
  have ha : (E.rootCurve i).a = (E.rootCurve j).a := by rw [E.rootCurve_a i, E.rootCurve_a j]
  have hfun : ∀ s ∈ Set.Icc (E.rootCurve i).a (E.rootCurve m).b,
      (E.rootCurve i).toFun s = (E.rootCurve j).toFun s := by
    rw [E.rootCurve_a i]; intro s hs
    rw [E.rootCurve_toFun_eq_of_mem_support hmi s hs, E.rootCurve_toFun_eq_of_mem_support hmj s hs]
  have hderiv : ∀ s ∈ Set.Icc (E.rootCurve i).a (E.rootCurve m).b,
      deriv (E.rootCurve i).toFun s = deriv (E.rootCurve j).toFun s := by
    rw [E.rootCurve_a i]; intro s hs
    rw [E.rootCurve_deriv_eq_of_mem_support hmi s hs, E.rootCurve_deriv_eq_of_mem_support hmj s hs]
  have hcancel := varifoldDistSq_cancel_shared_prefix_congr σx σt
    (E.rootCurve i) (E.rootCurve j) hci hcj ha hfun hderiv
  have hri : (E.rootCurve i).restrict (E.rootCurve m).b (E.rootCurve i).b hci.1 hci.2 le_rfl =
      E.edgeCurve m i := by ext <;> simp [E.edgeCurve_a_of_le hbi]
  have hrj : (E.rootCurve j).restrict (E.rootCurve m).b (E.rootCurve j).b hcj.1 hcj.2 le_rfl =
      E.edgeCurve m j := by ext <;> simp [E.edgeCurve_a_of_le hbj]
  rw [nodeSimilarity_def, hcancel, hri, hrj]

/-- If `m` is an ancestor of `u`, then `E.nodeSimilarity σx σt m u` equals the squared varifold norm
of the suffix curve `E.edgeCurve m u`. -/
theorem nodeSimilarity_eq_varifoldNormSq_of_mem_support (σx σt : ℝ) {m u : V}
    (hm : E.isTree.IsAncestor E.r m u) :
    E.nodeSimilarity σx σt m u = varifoldNormSq σx σt (E.edgeCurve m u) := by
  rw [E.nodeSimilarity_eq_varifoldDistSq_edgeCurve_of_common_ancestor σx σt
    (E.isTree.isAncestor_refl E.r m) hm,
    varifoldDistSq_of_a_eq_b_left σx σt (E.edgeCurve_self_a_eq_b m)]

/-- Along a parent-child edge `i < j`, the node similarity `E.nodeSimilarity σx σt i j` equals the
squared varifold norm of `E.edgeCurve i j`. -/
theorem nodeSimilarity_of_isParent (σx σt : ℝ) {i j : V} (h : IsParent E.isTree E.r i j) :
    E.nodeSimilarity σx σt i j = varifoldNormSq σx σt (E.edgeCurve i j) :=
  E.nodeSimilarity_eq_varifoldNormSq_of_mem_support σx σt h.isAncestor

/-- Symmetric form of `nodeSimilarity_of_isParent`. -/
theorem nodeSimilarity_of_isParent_symm (σx σt : ℝ) {i j : V} (h : IsParent E.isTree E.r i j) :
    E.nodeSimilarity σx σt j i = varifoldNormSq σx σt (E.edgeCurve i j) := by
  rw [E.nodeSimilarity_comm, E.nodeSimilarity_of_isParent σx σt h]

/-- For any adjacent vertices `u` and `v` in `E.T`, either `u < v` with
`E.nodeSimilarity σx σt u v = varifoldNormSq σx σt (E.edgeCurve u v)` or `v < u` with
`E.nodeSimilarity σx σt u v = varifoldNormSq σx σt (E.edgeCurve v u)`. -/
theorem nodeSimilarity_eq_varifoldNormSq_or_of_adj (σx σt : ℝ) {u v : V} (hadj : E.T.Adj u v) :
    (IsParent E.isTree E.r u v ∧
        E.nodeSimilarity σx σt u v = varifoldNormSq σx σt (E.edgeCurve u v)) ∨
      (IsParent E.isTree E.r v u ∧
        E.nodeSimilarity σx σt u v = varifoldNormSq σx σt (E.edgeCurve v u)) := by
  rcases E.isTree.adj_iff_isChild_or_isChild.mp hadj with h | h
  · exact Or.inl ⟨h, E.nodeSimilarity_of_isParent σx σt h⟩
  · exact Or.inr ⟨h, E.nodeSimilarity_of_isParent_symm σx σt h⟩

/-- Along any tree edge `{u, v}`, the varifold node similarity `E.nodeSimilarity σx σt u v` is
strictly positive. -/
theorem nodeSimilarity_pos_of_adj (σx σt : ℝ) {u v : V} (hadj : E.T.Adj u v) :
    0 < E.nodeSimilarity σx σt u v := by
  rcases E.nodeSimilarity_eq_varifoldNormSq_or_of_adj σx σt hadj with ⟨h, heq⟩ | ⟨h, heq⟩ <;>
    · rw [heq]; exact varifoldNormSq_pos σx σt (E.edgeCurve_a_lt_b h)

/-- For every choice of kernel scales `σx, σt`, `E.nodeSimilarity σx σt` is a symmetric strictly
positive edge weight on `E.T`. -/
theorem isPosEdgeWeight_nodeSimilarity (σx σt : ℝ) :
    E.T.IsPosEdgeWeight (E.nodeSimilarity σx σt) :=
  (E.T.isPosEdgeWeight_iff _).mpr
    ⟨fun _ _ hadj ↦ E.nodeSimilarity_pos_of_adj σx σt hadj, E.nodeSimilarity_comm σx σt⟩

/-- Linear $\sigma_x$ lower bound on the node similarity of a parent-child pair $i < j$: for any
$k_1 > 0$, there exist $C > 0$ and $\sigma_0 > 0$ such that $\Delta(i, j) \ge C \sigma_x$ whenever
$0 < \sigma_x \le \sigma_0$ and $\sigma_t \ge k_1 \sigma_x$. -/
theorem exists_const_mul_le_nodeSimilarity_of_isParent {i j : V} (h : IsParent E.isTree E.r i j)
    {k₁ : ℝ} (hk₁ : 0 < k₁) :
    ∃ C > 0, ∃ σ₀ > 0, ∀ ⦃σx σt : ℝ⦄,
      0 < σx → σx ≤ σ₀ → k₁ * σx ≤ σt → C * σx ≤ E.nodeSimilarity σx σt i j := by
  obtain ⟨C, hC, σ₀, hσ₀, hbound⟩ :=
    exists_const_mul_le_varifoldNormSq (E.edgeCurve i j) (E.edgeCurve_a_lt_b h) hk₁
  refine ⟨C, hC, σ₀, hσ₀, fun σx σt h1 h2 h3 ↦ ?_⟩
  rw [E.nodeSimilarity_of_isParent σx σt h]
  exact hbound h1 h2 h3

/-- Linear $\sigma_x$ lower bound on the node similarity across any tree edge `{u, v}`. -/
theorem exists_const_mul_le_nodeSimilarity_of_adj {u v : V} (hadj : E.T.Adj u v)
    {k₁ : ℝ} (hk₁ : 0 < k₁) :
    ∃ C > 0, ∃ σ₀ > 0, ∀ ⦃σx σt : ℝ⦄,
      0 < σx → σx ≤ σ₀ → k₁ * σx ≤ σt → C * σx ≤ E.nodeSimilarity σx σt u v := by
  rcases E.isTree.adj_iff_isChild_or_isChild.mp hadj with h | h
  · exact E.exists_const_mul_le_nodeSimilarity_of_isParent h hk₁
  · obtain ⟨C, hC, σ₀, hσ₀, hbound⟩ := E.exists_const_mul_le_nodeSimilarity_of_isParent h hk₁
    refine ⟨C, hC, σ₀, hσ₀, fun σx σt h1 h2 h3 ↦ ?_⟩
    rw [E.nodeSimilarity_comm]
    exact hbound h1 h2 h3

/-! ### 4. Canonical Weighted Shortest-Path Distance on `E.T` -/

/-- The shortest-path sum $\sum_{k=1}^{N-1} \Delta(i_k, i_{k+1})$ of node similarities along the
unique tree path between `i` and `j`, defined as the canonical weighted graph distance
`E.T.weightedDist (E.nodeSimilarity σx σt) i j`. -/
noncomputable def shortestPathDeltaSum (σx σt : ℝ) (i j : V) : ℝ :=
  E.T.weightedDist (E.nodeSimilarity σx σt) i j

theorem shortestPathDeltaSum_def (σx σt : ℝ) (i j : V) :
    E.shortestPathDeltaSum σx σt i j = E.T.weightedDist (E.nodeSimilarity σx σt) i j := by rfl

theorem shortestPathDeltaSum_eq_uniquePath_weight (σx σt : ℝ) (i j : V) :
    E.shortestPathDeltaSum σx σt i j =
      (E.isTree.uniquePath i j).weight (E.nodeSimilarity σx σt) :=
  E.isTree.weightedDist_eq_uniquePath_weight
    (fun _ _ hadj ↦ (E.isPosEdgeWeight_nodeSimilarity σx σt).nonneg hadj) i j

@[simp]
theorem shortestPathDeltaSum_self (σx σt : ℝ) (i : V) : E.shortestPathDeltaSum σx σt i i = 0 :=
  E.T.weightedDist_self
    (fun _ _ hadj ↦ (E.isPosEdgeWeight_nodeSimilarity σx σt).nonneg hadj) i

theorem shortestPathDeltaSum_comm (σx σt : ℝ) (i j : V) :
    E.shortestPathDeltaSum σx σt i j = E.shortestPathDeltaSum σx σt j i :=
  E.T.weightedDist_symm (E.nodeSimilarity_comm σx σt) i j

theorem shortestPathDeltaSum_nonneg (σx σt : ℝ) (i j : V) :
    0 ≤ E.shortestPathDeltaSum σx σt i j :=
  E.T.weightedDist_nonneg
    (fun _ _ hadj ↦ (E.isPosEdgeWeight_nodeSimilarity σx σt).nonneg hadj) i j

theorem shortestPathDeltaSum_pos_of_ne (σx σt : ℝ) {i j : V} (hne : i ≠ j) :
    0 < E.shortestPathDeltaSum σx σt i j :=
  E.isTree.weightedDist_pos_of_ne (E.isPosEdgeWeight_nodeSimilarity σx σt) hne

theorem shortestPathDeltaSum_of_adj (σx σt : ℝ) {u v : V} (hadj : E.T.Adj u v) :
    E.shortestPathDeltaSum σx σt u v = E.nodeSimilarity σx σt u v :=
  E.isTree.weightedDist_adj (E.isPosEdgeWeight_nodeSimilarity σx σt) hadj

theorem shortestPathDeltaSum_of_isParent (σx σt : ℝ) {i j : V} (h : IsParent E.isTree E.r i j) :
    E.shortestPathDeltaSum σx σt i j = E.nodeSimilarity σx σt i j :=
  E.shortestPathDeltaSum_of_adj σx σt h.adj

theorem shortestPathDeltaSum_eq_add_of_mem_support (σx σt : ℝ) {u m v : V}
    (hm : m ∈ (E.isTree.uniquePath u v).support) :
    E.shortestPathDeltaSum σx σt u v =
      E.shortestPathDeltaSum σx σt u m + E.shortestPathDeltaSum σx σt m v :=
  (E.isTree.weightedDist_add_eq_of_mem_uniquePath
    (fun _ _ hadj ↦ (E.isPosEdgeWeight_nodeSimilarity σx σt).nonneg hadj) hm).symm

/-- Exact triangle inequality for the canonical weighted tree distance `shortestPathDeltaSum`. -/
theorem shortestPathDeltaSum_triangle (σx σt : ℝ) (i j k : V) :
    E.shortestPathDeltaSum σx σt i k ≤
      E.shortestPathDeltaSum σx σt i j + E.shortestPathDeltaSum σx σt j k :=
  E.T.weightedDist_triangle E.isTree.connected
    (fun _ _ hadj ↦ (E.isPosEdgeWeight_nodeSimilarity σx σt).nonneg hadj) i j k

/-- Exact Simões-Pereira / Buneman four-point condition for the canonical weighted tree distance
`shortestPathDeltaSum`. -/
theorem shortestPathDeltaSum_four_point (σx σt : ℝ) (i j k l : V) :
    E.shortestPathDeltaSum σx σt i k + E.shortestPathDeltaSum σx σt j l ≤
      max (E.shortestPathDeltaSum σx σt i j + E.shortestPathDeltaSum σx σt k l)
        (E.shortestPathDeltaSum σx σt j k + E.shortestPathDeltaSum σx σt l i) := by
  have h := E.isTree.weightedDist_four_point_of_isPosEdgeWeight
    (E.isPosEdgeWeight_nodeSimilarity σx σt) i k j l
  rw [E.T.weightedDist_symm (E.nodeSimilarity_comm σx σt) i l,
    E.T.weightedDist_symm (E.nodeSimilarity_comm σx σt) k j,
    add_comm (E.T.weightedDist _ l i)] at h
  exact h

/-- The shortest-path sum `E.shortestPathDeltaSum σx σt i j` equals the indexed sum
$\sum_{k=1}^{N-1} \Delta(i_k, i_{k+1})$ over consecutive vertices of `E.isTree.uniquePath i j`,
matching the right-hand side of Proposition 1. -/
theorem shortestPathDeltaSum_eq_sum_fin (σx σt : ℝ) (i j : V) :
    E.shortestPathDeltaSum σx σt i j =
      ∑ k : Fin (E.isTree.uniquePath i j).length,
        E.nodeSimilarity σx σt ((E.isTree.uniquePath i j).getVert k.castSucc)
          ((E.isTree.uniquePath i j).getVert k.succ) := by
  rw [E.shortestPathDeltaSum_eq_uniquePath_weight, walk_weight_eq_sum_fin]

/-- Each single edge similarity along `E.isTree.uniquePath i j` is bounded above by the total
shortest-path sum `E.shortestPathDeltaSum σx σt i j`. -/
theorem nodeSimilarity_getVert_le_shortestPathDeltaSum (σx σt : ℝ) (i j : V)
    (k : Fin (E.isTree.uniquePath i j).length) :
    E.nodeSimilarity σx σt ((E.isTree.uniquePath i j).getVert k.castSucc)
        ((E.isTree.uniquePath i j).getVert k.succ) ≤
      E.shortestPathDeltaSum σx σt i j := by
  rw [E.shortestPathDeltaSum_eq_sum_fin]
  exact Finset.single_le_sum
    (f := fun m : Fin (E.isTree.uniquePath i j).length ↦
      E.nodeSimilarity σx σt ((E.isTree.uniquePath i j).getVert m.castSucc)
        ((E.isTree.uniquePath i j).getVert m.succ))
    (fun m _ ↦ E.nodeSimilarity_nonneg σx σt _ _) (Finset.mem_univ k)

/-- For any two distinct vertices `i ≠ j` and scale ratio lower bound `0 < k₁`, there exist
constants `C > 0` and `σ₀ > 0` such that `C * σx ≤ E.shortestPathDeltaSum σx σt i j` whenever
`0 < σx ≤ σ₀` and `k₁ * σx ≤ σt`. -/
theorem exists_const_mul_le_shortestPathDeltaSum_of_ne {i j : V} (hne : i ≠ j)
    {k₁ : ℝ} (hk₁ : 0 < k₁) :
    ∃ C > 0, ∃ σ₀ > 0, ∀ ⦃σx σt : ℝ⦄,
      0 < σx → σx ≤ σ₀ → k₁ * σx ≤ σt → C * σx ≤ E.shortestPathDeltaSum σx σt i j := by
  have hlen_pos : 0 < (E.isTree.uniquePath i j).length := by
    generalize hp : E.isTree.uniquePath i j = p
    cases p with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  let k₀ : Fin (E.isTree.uniquePath i j).length := ⟨0, hlen_pos⟩
  have hadj : E.T.Adj ((E.isTree.uniquePath i j).getVert k₀.castSucc)
      ((E.isTree.uniquePath i j).getVert k₀.succ) := by
    simpa [Fin.val_castSucc] using (E.isTree.uniquePath i j).adj_getVert_succ k₀.isLt
  obtain ⟨C, hC, σ₀, hσ₀, hbound⟩ := E.exists_const_mul_le_nodeSimilarity_of_adj hadj hk₁
  exact ⟨C, hC, σ₀, hσ₀, fun σx σt h1 h2 h3 ↦
    (hbound h1 h2 h3).trans (E.nodeSimilarity_getVert_le_shortestPathDeltaSum σx σt i j k₀)⟩

/-! ### 5. Decomposition of Suffix Varifold Inner Products into Edge Sums -/

private theorem varifoldInner_edgeCurve_step_left (σx σt : ℝ) (γ : SmoothRegularCurve n)
    {m w u : V} (hmw : IsParent E.isTree E.r m w) (hw_u : E.isTree.IsAncestor E.r w u) :
    varifoldInner σx σt (E.edgeCurve m u) γ =
      varifoldInner σx σt (E.edgeCurve m w) γ + varifoldInner σx σt (E.edgeCurve w u) γ := by
  have hbm_lt_bw : (E.rootCurve m).b < (E.rootCurve w).b := E.rootCurve_b_lt_of_isParent hmw
  have hbw_le_bu : (E.rootCurve w).b ≤ (E.rootCurve u).b := E.rootCurve_b_le_of_mem_support hw_u
  have hbm_le_bu : (E.rootCurve m).b ≤ (E.rootCurve u).b := hbm_lt_bw.le.trans hbw_le_bu
  have hcw : (E.rootCurve w).b ∈ Set.Icc (E.edgeCurve m u).a (E.edgeCurve m u).b := by
    rw [E.edgeCurve_a_of_le hbm_le_bu, E.edgeCurve_b]; exact ⟨hbm_lt_bw.le, hbw_le_bu⟩
  rw [varifoldInner_split_left σx σt (E.edgeCurve m u) γ hcw]
  congr 1
  · refine varifoldInner_congr σx σt ?_ ?_ ?_ ?_ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · rw [SmoothRegularCurve.restrict_a, E.edgeCurve_a_of_le hbm_le_bu, E.edgeCurve_a hmw]
    · rw [SmoothRegularCurve.restrict_b, E.edgeCurve_b]
    · intro s hs
      rw [SmoothRegularCurve.restrict_a, SmoothRegularCurve.restrict_b,
        E.edgeCurve_a_of_le hbm_le_bu] at hs
      rw [SmoothRegularCurve.restrict_toFun, E.edgeCurve_toFun, E.edgeCurve_toFun]
      exact E.rootCurve_toFun_eq_of_mem_support hw_u s ⟨(E.rootCurve_b_nonneg m).trans hs.1, hs.2⟩
    · intro s hs
      rw [SmoothRegularCurve.restrict_a, SmoothRegularCurve.restrict_b,
        E.edgeCurve_a_of_le hbm_le_bu] at hs
      rw [SmoothRegularCurve.restrict_toFun, E.edgeCurve_toFun, E.edgeCurve_toFun]
      exact E.rootCurve_deriv_eq_of_mem_support hw_u s ⟨(E.rootCurve_b_nonneg m).trans hs.1, hs.2⟩
  · have h_right :
        (E.edgeCurve m u).restrict (E.rootCurve w).b (E.edgeCurve m u).b hcw.1 hcw.2 le_rfl =
          E.edgeCurve w u := by ext <;> simp [E.edgeCurve_a_of_le hbw_le_bu]
    rw [h_right]

private theorem varifoldInner_edgeCurve_eq_walkWeight_aux (σx σt : ℝ)
    (γ : SmoothRegularCurve n) {m u : V} (q : E.T.Walk m u)
    (hq : E.isTree.uniquePath E.r u = (E.isTree.uniquePath E.r m).append q) :
    varifoldInner σx σt (E.edgeCurve m u) γ =
      q.weight (fun a b ↦ varifoldInner σx σt (E.edgeCurve a b) γ) := by
  induction q with
  | nil =>
    rw [Walk.weight_nil]
    exact varifoldInner_of_a_eq_b_left σx σt (E.edgeCurve_self_a_eq_b _) γ
  | @cons m w u hadj q' ih =>
    obtain ⟨hmw, _, hq'⟩ := isChild_of_uniquePath_eq_append_cons E.isTree hadj q' hq
    have hw_u : E.isTree.IsAncestor E.r w u := by
      rw [SimpleGraph.IsTree.isAncestor_def, hq', Walk.mem_support_append_iff]
      exact Or.inl (Walk.end_mem_support _)
    rw [Walk.weight_cons, E.varifoldInner_edgeCurve_step_left σx σt γ hmw hw_u, ih hq']

/-- For any ancestor `m` of `u` and any test curve `γ`, the varifold inner product
`varifoldInner σx σt (E.edgeCurve m u) γ` decomposes as the walk weight sum of
`varifoldInner σx σt (E.edgeCurve a b) γ` over the edges of `E.isTree.uniquePath m u`. -/
theorem varifoldInner_edgeCurve_eq_walkWeight (σx σt : ℝ) (γ : SmoothRegularCurve n)
    {m u : V} (hm : E.isTree.IsAncestor E.r m u) :
    varifoldInner σx σt (E.edgeCurve m u) γ =
      (E.isTree.uniquePath m u).weight (fun a b ↦ varifoldInner σx σt (E.edgeCurve a b) γ) :=
  E.varifoldInner_edgeCurve_eq_walkWeight_aux σx σt γ (E.isTree.uniquePath m u)
    (E.isTree.uniquePath_append_of_mem_support hm).symm

/-- Indexed finite-sum form of `varifoldInner_edgeCurve_eq_walkWeight`. -/
theorem varifoldInner_edgeCurve_eq_sum_fin (σx σt : ℝ) (γ : SmoothRegularCurve n)
    {m u : V} (hm : E.isTree.IsAncestor E.r m u) :
    varifoldInner σx σt (E.edgeCurve m u) γ =
      ∑ k : Fin (E.isTree.uniquePath m u).length,
        varifoldInner σx σt
          (E.edgeCurve ((E.isTree.uniquePath m u).getVert k.castSucc)
            ((E.isTree.uniquePath m u).getVert k.succ)) γ := by
  rw [E.varifoldInner_edgeCurve_eq_walkWeight σx σt γ hm, walk_weight_eq_sum_fin]

/-- Bilinear edge expansion of `varifoldInner σx σt (E.edgeCurve m i) (E.edgeCurve m j)` for a
common ancestor `m` of `i` and `j`. -/
theorem varifoldInner_edgeCurve_eq_double_sum_fin (σx σt : ℝ) {m i j : V}
    (hmi : E.isTree.IsAncestor E.r m i) (hmj : E.isTree.IsAncestor E.r m j) :
    varifoldInner σx σt (E.edgeCurve m i) (E.edgeCurve m j) =
      ∑ k₁ : Fin (E.isTree.uniquePath m i).length,
        ∑ k₂ : Fin (E.isTree.uniquePath m j).length,
          varifoldInner σx σt
            (E.edgeCurve ((E.isTree.uniquePath m i).getVert k₁.castSucc)
              ((E.isTree.uniquePath m i).getVert k₁.succ))
            (E.edgeCurve ((E.isTree.uniquePath m j).getVert k₂.castSucc)
              ((E.isTree.uniquePath m j).getVert k₂.succ)) := by
  rw [E.varifoldInner_edgeCurve_eq_sum_fin σx σt (E.edgeCurve m j) hmi]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [varifoldInner_comm σx σt _ (E.edgeCurve m j),
    E.varifoldInner_edgeCurve_eq_sum_fin σx σt _ hmj]
  exact Finset.sum_congr rfl fun k₂ _ ↦ varifoldInner_comm σx σt _ _

/-- For any ancestor `m` of `u`, the difference between the squared varifold norm of the suffix
curve `E.edgeCurve m u` and `E.shortestPathDeltaSum σx σt m u` equals the sum of off-diagonal
varifold inner products over pairs of distinct edges `k₁ ≠ k₂` along `E.isTree.uniquePath m u`. -/
theorem varifoldNormSq_edgeCurve_sub_shortestPathDeltaSum_eq_offDiag_sum (σx σt : ℝ)
    {m u : V} (hm : E.isTree.IsAncestor E.r m u) :
    varifoldNormSq σx σt (E.edgeCurve m u) - E.shortestPathDeltaSum σx σt m u =
      ∑ k₁ : Fin (E.isTree.uniquePath m u).length,
        ∑ k₂ ∈ Finset.univ.erase k₁,
          varifoldInner σx σt
            (E.edgeCurve ((E.isTree.uniquePath m u).getVert k₁.castSucc)
              ((E.isTree.uniquePath m u).getVert k₁.succ))
            (E.edgeCurve ((E.isTree.uniquePath m u).getVert k₂.castSucc)
              ((E.isTree.uniquePath m u).getVert k₂.succ)) := by
  classical
  let p := E.isTree.uniquePath m u
  let F : Fin p.length → Fin p.length → ℝ := fun k₁ k₂ ↦
    varifoldInner σx σt (E.edgeCurve (p.getVert k₁.castSucc) (p.getVert k₁.succ))
      (E.edgeCurve (p.getVert k₂.castSucc) (p.getVert k₂.succ))
  have hnorm :
      varifoldNormSq σx σt (E.edgeCurve m u) =
        ∑ k₁ : Fin p.length, ∑ k₂ : Fin p.length, F k₁ k₂ := by
    rw [varifoldNormSq_def]
    exact E.varifoldInner_edgeCurve_eq_double_sum_fin σx σt hm hm
  have hdiag : E.shortestPathDeltaSum σx σt m u = ∑ k₁ : Fin p.length, F k₁ k₁ := by
    rw [E.shortestPathDeltaSum_eq_sum_fin]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [E.nodeSimilarity_of_isParent σx σt
      (isChild_getVert_uniquePath_of_mem_support E.isTree hm k₁), varifoldNormSq_def]
  rw [hnorm, hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (F k₁) (Finset.mem_univ k₁), add_sub_cancel_left]

/-- Exact LCA decomposition of `E.nodeSimilarity σx σt i j - E.shortestPathDeltaSum σx σt i j`:
for any common ancestor `m` of `i` and `j` lying on `E.isTree.uniquePath i j`, canceling the shared
root-to-`m` curve prefix expresses the difference as a finite linear combination of off-diagonal
varifold inner products over pairs of distinct parent-child edges along `E.isTree.uniquePath m i`
and `E.isTree.uniquePath m j`. -/
theorem nodeSimilarity_sub_shortestPathDeltaSum_eq_of_common_ancestor (σx σt : ℝ)
    {m i j : V} (hmi : E.isTree.IsAncestor E.r m i)
    (hmj : E.isTree.IsAncestor E.r m j) (hm_ij : m ∈ (E.isTree.uniquePath i j).support) :
    E.nodeSimilarity σx σt i j - E.shortestPathDeltaSum σx σt i j =
      (∑ k₁ : Fin (E.isTree.uniquePath m i).length,
        ∑ k₂ ∈ Finset.univ.erase k₁,
          varifoldInner σx σt
            (E.edgeCurve ((E.isTree.uniquePath m i).getVert k₁.castSucc)
              ((E.isTree.uniquePath m i).getVert k₁.succ))
            (E.edgeCurve ((E.isTree.uniquePath m i).getVert k₂.castSucc)
              ((E.isTree.uniquePath m i).getVert k₂.succ))) +
      (∑ k₁ : Fin (E.isTree.uniquePath m j).length,
        ∑ k₂ ∈ Finset.univ.erase k₁,
          varifoldInner σx σt
            (E.edgeCurve ((E.isTree.uniquePath m j).getVert k₁.castSucc)
              ((E.isTree.uniquePath m j).getVert k₁.succ))
            (E.edgeCurve ((E.isTree.uniquePath m j).getVert k₂.castSucc)
              ((E.isTree.uniquePath m j).getVert k₂.succ))) -
      2 * (∑ k₁ : Fin (E.isTree.uniquePath m i).length,
        ∑ k₂ : Fin (E.isTree.uniquePath m j).length,
          varifoldInner σx σt
            (E.edgeCurve ((E.isTree.uniquePath m i).getVert k₁.castSucc)
              ((E.isTree.uniquePath m i).getVert k₁.succ))
            (E.edgeCurve ((E.isTree.uniquePath m j).getVert k₂.castSucc)
              ((E.isTree.uniquePath m j).getVert k₂.succ))) := by
  have h_sim := E.nodeSimilarity_eq_varifoldDistSq_edgeCurve_of_common_ancestor σx σt hmi hmj
  rw [varifoldDistSq_def] at h_sim
  have h_delta :
      E.shortestPathDeltaSum σx σt i j =
        E.shortestPathDeltaSum σx σt m i + E.shortestPathDeltaSum σx σt m j := by
    rw [E.shortestPathDeltaSum_eq_add_of_mem_support σx σt hm_ij,
      E.shortestPathDeltaSum_comm σx σt i m]
  rw [h_sim, h_delta,
    ← E.varifoldNormSq_edgeCurve_sub_shortestPathDeltaSum_eq_offDiag_sum σx σt hmi,
    ← E.varifoldNormSq_edgeCurve_sub_shortestPathDeltaSum_eq_offDiag_sum σx σt hmj,
    ← E.varifoldInner_edgeCurve_eq_double_sum_fin σx σt hmi hmj]
  ring

/-! ### 6. Proof of Proposition 1 -/

private theorem isLittleO_finset_sum {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {g : α → ℝ} (hf : ∀ i ∈ s, (f i) =o[l] g) :
    (fun p ↦ ∑ i ∈ s, f i p) =o[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h_eq : (fun p ↦ ∑ i ∈ insert a s, f i p) = (fun p ↦ f a p + ∑ i ∈ s, f i p) := by
      ext p; exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isLittleO_of_abs_le {α : Type*} {l : Filter α}
    {f₁ f₂ g : α → ℝ} (h : ∀ p, |f₁ p| ≤ |f₂ p|) (hf₂ : f₂ =o[l] g) : f₁ =o[l] g :=
  (Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun p ↦ by
    simpa [Real.norm_eq_abs] using h p⟩).trans_isLittleO hf₂

private theorem varifoldNormSq_edge_add_isBigO_shortestPathDeltaSum
    {m i j : V} (hm_ij : m ∈ (E.isTree.uniquePath i j).support) {a₁ b₁ a₂ b₂ : V}
    (hp₁ : IsParent E.isTree E.r a₁ b₁) (hp₂ : IsParent E.isTree E.r a₂ b₂)
    (hle₁ : ∀ σx σt, E.nodeSimilarity σx σt a₁ b₁ ≤
      E.shortestPathDeltaSum σx σt m i + E.shortestPathDeltaSum σx σt m j)
    (hle₂ : ∀ σx σt, E.nodeSimilarity σx σt a₂ b₂ ≤
      E.shortestPathDeltaSum σx σt m i + E.shortestPathDeltaSum σx σt m j) (k₁ k₂ : ℝ) :
    (fun p : ℝ × ℝ ↦
        varifoldNormSq p.1 p.2 (E.edgeCurve a₁ b₁) + varifoldNormSq p.1 p.2 (E.edgeCurve a₂ b₂))
      =O[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦ E.shortestPathDeltaSum p.1 p.2 i j) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun p ↦ ?_)
  have h_sum_nonneg : 0 ≤ E.shortestPathDeltaSum p.1 p.2 i j :=
    E.shortestPathDeltaSum_nonneg p.1 p.2 i j
  have h_lhs_nonneg :
      0 ≤ varifoldNormSq p.1 p.2 (E.edgeCurve a₁ b₁) +
        varifoldNormSq p.1 p.2 (E.edgeCurve a₂ b₂) :=
    add_nonneg (varifoldNormSq_nonneg _ _ _) (varifoldNormSq_nonneg _ _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg h_lhs_nonneg, Real.norm_eq_abs, abs_of_nonneg h_sum_nonneg,
    ← E.nodeSimilarity_of_isParent p.1 p.2 hp₁, ← E.nodeSimilarity_of_isParent p.1 p.2 hp₂,
    E.shortestPathDeltaSum_eq_add_of_mem_support p.1 p.2 hm_ij,
    E.shortestPathDeltaSum_comm p.1 p.2 i m]
  linarith [hle₁ p.1 p.2, hle₂ p.1 p.2]

private theorem offDiag_varifoldInner_sum_isLittleO
    (hA1 : E.SatisfiesAssumption1) (hA2 : E.SatisfiesAssumption2) (hA3 : E.SatisfiesAssumption3)
    {m u i j : V} (hmu : E.isTree.IsAncestor E.r m u)
    (hm_ij : m ∈ (E.isTree.uniquePath i j).support)
    (hle_u : ∀ σx σt, E.shortestPathDeltaSum σx σt m u ≤
      E.shortestPathDeltaSum σx σt m i + E.shortestPathDeltaSum σx σt m j)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦
        ∑ idx₁ : Fin (E.isTree.uniquePath m u).length, ∑ idx₂ ∈ Finset.univ.erase idx₁,
          varifoldInner p.1 p.2
            (E.edgeCurve ((E.isTree.uniquePath m u).getVert idx₁.castSucc)
              ((E.isTree.uniquePath m u).getVert idx₁.succ))
            (E.edgeCurve ((E.isTree.uniquePath m u).getVert idx₂.castSucc)
              ((E.isTree.uniquePath m u).getVert idx₂.succ)))
      =o[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦ E.shortestPathDeltaSum p.1 p.2 i j) := by
  classical
  refine isLittleO_finset_sum Finset.univ fun idx₁ _ ↦
    isLittleO_finset_sum (Finset.univ.erase idx₁) fun idx₂ hidx₂ ↦ ?_
  have hne_idx : idx₁ ≠ idx₂ := (Finset.ne_of_mem_erase hidx₂).symm
  have hp₁ := isChild_getVert_uniquePath_of_mem_support E.isTree hmu idx₁
  have hp₂ := isChild_getVert_uniquePath_of_mem_support E.isTree hmu idx₂
  have ho := E.varifoldInner_distinct_edges_isLittleO hA1 hA2 hA3 hp₁ hp₂
    (uniquePath_getVert_pair_ne_of_ne E.isTree m u hne_idx) hk₁ hk₁₂
  exact ho.trans_isBigO (E.varifoldNormSq_edge_add_isBigO_shortestPathDeltaSum hm_ij hp₁ hp₂
    (fun σx σt ↦ (E.nodeSimilarity_getVert_le_shortestPathDeltaSum σx σt m u idx₁).trans
      (hle_u σx σt))
    (fun σx σt ↦ (E.nodeSimilarity_getVert_le_shortestPathDeltaSum σx σt m u idx₂).trans
      (hle_u σx σt)) k₁ k₂)

/-- **Proposition 1 (Remainder Form)**: Under Assumptions 1, 2, and 3, the difference between the
node similarity $\Delta(i, j)$ and the shortest-path sum $\sum_{k=1}^{N-1} \Delta(i_k, i_{k+1})$ is
$o\left(\sum_{k=1}^{N-1} \Delta(i_k, i_{k+1})\right)$ as $(\sigma_x, \sigma_t) \to (0, 0)$ with
$k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$. -/
theorem nodeSimilarity_sub_shortestPathDeltaSum_isLittleO
    (hA1 : E.SatisfiesAssumption1) (hA2 : E.SatisfiesAssumption2) (hA3 : E.SatisfiesAssumption3)
    (i j : V) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦ E.nodeSimilarity p.1 p.2 i j - E.shortestPathDeltaSum p.1 p.2 i j)
      =o[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦ E.shortestPathDeltaSum p.1 p.2 i j) := by
  classical
  obtain ⟨m, hmi, hmj, hm_ij, _, hinter⟩ := exists_common_ancestor_uniquePath E.isTree E.r i j
  let pi := E.isTree.uniquePath m i
  let pj := E.isTree.uniquePath m j
  let G : ℝ × ℝ → ℝ := fun p ↦ E.shortestPathDeltaSum p.1 p.2 i j
  have h_eq :
      (fun p : ℝ × ℝ ↦ E.nodeSimilarity p.1 p.2 i j - E.shortestPathDeltaSum p.1 p.2 i j) =
      (fun p : ℝ × ℝ ↦
        (∑ idx₁ : Fin pi.length, ∑ idx₂ ∈ Finset.univ.erase idx₁,
          varifoldInner p.1 p.2 (E.edgeCurve (pi.getVert idx₁.castSucc) (pi.getVert idx₁.succ))
            (E.edgeCurve (pi.getVert idx₂.castSucc) (pi.getVert idx₂.succ))) +
        (∑ idx₁ : Fin pj.length, ∑ idx₂ ∈ Finset.univ.erase idx₁,
          varifoldInner p.1 p.2 (E.edgeCurve (pj.getVert idx₁.castSucc) (pj.getVert idx₁.succ))
            (E.edgeCurve (pj.getVert idx₂.castSucc) (pj.getVert idx₂.succ))) -
        2 * (∑ idx₁ : Fin pi.length, ∑ idx₂ : Fin pj.length,
          varifoldInner p.1 p.2 (E.edgeCurve (pi.getVert idx₁.castSucc) (pi.getVert idx₁.succ))
            (E.edgeCurve (pj.getVert idx₂.castSucc) (pj.getVert idx₂.succ)))) := by
    ext p
    exact E.nodeSimilarity_sub_shortestPathDeltaSum_eq_of_common_ancestor p.1 p.2 hmi hmj hm_ij
  rw [h_eq]
  have h_term_i := E.offDiag_varifoldInner_sum_isLittleO hA1 hA2 hA3 hmi hm_ij
    (fun σx σt ↦ le_add_of_nonneg_right (E.shortestPathDeltaSum_nonneg σx σt m j)) hk₁ hk₁₂
  have h_term_j := E.offDiag_varifoldInner_sum_isLittleO hA1 hA2 hA3 hmj hm_ij
    (fun σx σt ↦ le_add_of_nonneg_left (E.shortestPathDeltaSum_nonneg σx σt m i)) hk₁ hk₁₂
  have h_term_cross :
      (fun p : ℝ × ℝ ↦
        ∑ idx₁ : Fin pi.length, ∑ idx₂ : Fin pj.length,
          varifoldInner p.1 p.2 (E.edgeCurve (pi.getVert idx₁.castSucc) (pi.getVert idx₁.succ))
            (E.edgeCurve (pj.getVert idx₂.castSucc) (pj.getVert idx₂.succ)))
        =o[varifoldScaleFilter k₁ k₂] G := by
    refine isLittleO_finset_sum Finset.univ fun idx₁ _ ↦
      isLittleO_finset_sum Finset.univ fun idx₂ _ ↦ ?_
    have hp₁ := isChild_getVert_uniquePath_of_mem_support E.isTree hmi idx₁
    have hp₂ := isChild_getVert_uniquePath_of_mem_support E.isTree hmj idx₂
    have ho := E.varifoldInner_distinct_edges_isLittleO hA1 hA2 hA3 hp₁ hp₂
      (uniquePath_getVert_pair_ne_of_common_ancestor E.isTree hinter idx₁ idx₂) hk₁ hk₁₂
    exact ho.trans_isBigO (E.varifoldNormSq_edge_add_isBigO_shortestPathDeltaSum hm_ij hp₁ hp₂
      (fun σx σt ↦ (E.nodeSimilarity_getVert_le_shortestPathDeltaSum σx σt m i idx₁).trans
        (le_add_of_nonneg_right (E.shortestPathDeltaSum_nonneg σx σt m j)))
      (fun σx σt ↦ (E.nodeSimilarity_getVert_le_shortestPathDeltaSum σx σt m j idx₂).trans
        (le_add_of_nonneg_left (E.shortestPathDeltaSum_nonneg σx σt m i))) k₁ k₂)
  exact (h_term_i.add h_term_j).sub (h_term_cross.const_mul_left 2)

/-- **Proposition 1**: Under Assumptions 1, 2, and 3, for
any two nodes `i, j` of `T`, the varifold node similarity $\Delta(i, j)$ is asymptotically
equivalent to the shortest-path sum `E.shortestPathDeltaSum` as $(\sigma_x, \sigma_t) \to (0, 0)$
with $k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$. -/
theorem nodeSimilarity_isEquivalent_shortestPathDeltaSum
    (hA1 : E.SatisfiesAssumption1) (hA2 : E.SatisfiesAssumption2) (hA3 : E.SatisfiesAssumption3)
    (i j : V) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦ E.nodeSimilarity p.1 p.2 i j)
      ~[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦ E.shortestPathDeltaSum p.1 p.2 i j) :=
  E.nodeSimilarity_sub_shortestPathDeltaSum_isLittleO hA1 hA2 hA3 i j hk₁ hk₁₂

/-- **Proposition 1 (Indexed Shortest-Path Sum Form)**: Under Assumptions 1, 2, and 3, for any two
nodes `i, j` of `T` with unique tree path $i = i_1, \dots, i_N = j$ (`E.isTree.uniquePath i j`),
$\Delta(i, j) \sim \sum_{k=1}^{N-1} \Delta(i_k, i_{k+1})$ as $(\sigma_x, \sigma_t) \to (0, 0)$ with
$k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$. -/
theorem nodeSimilarity_isEquivalent_sum_shortestPath
    (hA1 : E.SatisfiesAssumption1) (hA2 : E.SatisfiesAssumption2) (hA3 : E.SatisfiesAssumption3)
    (i j : V) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦ E.nodeSimilarity p.1 p.2 i j)
      ~[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦
      ∑ k : Fin (E.isTree.uniquePath i j).length,
        E.nodeSimilarity p.1 p.2 ((E.isTree.uniquePath i j).getVert k.castSucc)
          ((E.isTree.uniquePath i j).getVert k.succ)) := by
  have heq :
      (fun p : ℝ × ℝ ↦
        ∑ k : Fin (E.isTree.uniquePath i j).length,
          E.nodeSimilarity p.1 p.2 ((E.isTree.uniquePath i j).getVert k.castSucc)
            ((E.isTree.uniquePath i j).getVert k.succ)) =
      (fun p : ℝ × ℝ ↦ E.shortestPathDeltaSum p.1 p.2 i j) := by
    ext p; exact (E.shortestPathDeltaSum_eq_sum_fin p.1 p.2 i j).symm
  rw [heq]
  exact E.nodeSimilarity_isEquivalent_shortestPathDeltaSum hA1 hA2 hA3 i j hk₁ hk₁₂

/-- Quotient limit form of Proposition 1: for any two distinct nodes `i ≠ j`, the ratio
$\Delta(i, j) / \sum_{k=1}^{N-1} \Delta(i_k, i_{k+1})$ converges to $1$ along
`varifoldScaleFilter k₁ k₂`. -/
theorem tendsto_nodeSimilarity_div_shortestPathDeltaSum
    (hA1 : E.SatisfiesAssumption1) (hA2 : E.SatisfiesAssumption2) (hA3 : E.SatisfiesAssumption3)
    {i j : V} (hne : i ≠ j) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    Tendsto (fun p : ℝ × ℝ ↦ E.nodeSimilarity p.1 p.2 i j / E.shortestPathDeltaSum p.1 p.2 i j)
      (varifoldScaleFilter k₁ k₂) (𝓝 1) := by
  have h_ne_zero : ∀ p : ℝ × ℝ, E.shortestPathDeltaSum p.1 p.2 i j ≠ 0 := fun p ↦
    (E.shortestPathDeltaSum_pos_of_ne p.1 p.2 hne).ne'
  have h_div_zero := (E.nodeSimilarity_sub_shortestPathDeltaSum_isLittleO
    hA1 hA2 hA3 i j hk₁ hk₁₂).tendsto_div_nhds_zero
  have h_add := tendsto_const_nhds (x := (1 : ℝ)).add h_div_zero
  rw [add_zero] at h_add
  refine h_add.congr fun p ↦ ?_
  rw [sub_div, div_self (h_ne_zero p)]
  ring

/-! ### 7. Asymptotic Triangle Inequality (Eq. 9) and Asymptotic Four-Point Condition (Eq. 10) -/

private theorem zero_le_fold_max {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => simp [le_max_of_le_right ih]

private theorem le_fold_max_of_mem {α : Type*} (s : Finset α) (f : α → ℝ)
    {a : α} (ha : a ∈ s) : f a ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert b s _ ih =>
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · simp
    · simp [le_max_of_le_right (ih ha')]

private theorem fold_max_le_of_forall_le {α : Type*} (s : Finset α) (f : α → ℝ)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ a ∈ s, f a ≤ B) : s.fold max 0 f ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB₀
  | insert a s _ ih =>
    simp only [Finset.fold_insert_idem, max_le_iff]
    exact ⟨hB a (Finset.mem_insert_self a s),
      ih fun x hx ↦ hB x (Finset.mem_insert_of_mem hx)⟩

/-- The maximum edge similarity $\sup_{e \in E} \Delta(e)$ across all edges of a finite embedded
tree $T$. -/
noncomputable def maxEdgeDelta [Fintype V] (σx σt : ℝ) : ℝ := by
  classical
  exact Finset.univ.fold max 0
    (fun p : V × V ↦ if E.T.Adj p.1 p.2 then E.nodeSimilarity σx σt p.1 p.2 else 0)

theorem maxEdgeDelta_nonneg [Fintype V] (σx σt : ℝ) : 0 ≤ E.maxEdgeDelta σx σt :=
  zero_le_fold_max _ _

/-- Every adjacent vertex pair `u, v` (`E.T.Adj u v`) has node similarity bounded above by
`E.maxEdgeDelta σx σt`. -/
theorem nodeSimilarity_le_maxEdgeDelta_of_adj [Fintype V] (σx σt : ℝ) {u v : V}
    (hadj : E.T.Adj u v) : E.nodeSimilarity σx σt u v ≤ E.maxEdgeDelta σx σt := by
  classical
  have h := le_fold_max_of_mem Finset.univ
    (fun p : V × V ↦ if E.T.Adj p.1 p.2 then E.nodeSimilarity σx σt p.1 p.2 else 0)
    (Finset.mem_univ (u, v))
  simpa [maxEdgeDelta, hadj] using h

/-- If `E.T` has at least one edge, then `E.maxEdgeDelta σx σt` is strictly positive. -/
theorem maxEdgeDelta_pos_of_exists_adj [Fintype V] (σx σt : ℝ)
    (h : ∃ u v : V, E.T.Adj u v) : 0 < E.maxEdgeDelta σx σt := by
  obtain ⟨u, v, hadj⟩ := h
  exact lt_of_lt_of_le (E.nodeSimilarity_pos_of_adj σx σt hadj)
    (E.nodeSimilarity_le_maxEdgeDelta_of_adj σx σt hadj)

/-- Least-upper-bound characterization of `E.maxEdgeDelta σx σt`. -/
theorem maxEdgeDelta_le_iff [Fintype V] (σx σt : ℝ) {B : ℝ} :
    E.maxEdgeDelta σx σt ≤ B ↔
      0 ≤ B ∧ ∀ u v : V, E.T.Adj u v → E.nodeSimilarity σx σt u v ≤ B := by
  classical
  refine ⟨fun h ↦ ⟨(E.maxEdgeDelta_nonneg σx σt).trans h, fun u v hadj ↦
    (E.nodeSimilarity_le_maxEdgeDelta_of_adj σx σt hadj).trans h⟩, ?_⟩
  rintro ⟨hB₀, hB⟩
  refine fold_max_le_of_forall_le Finset.univ _ hB₀ fun p _ ↦ ?_
  split_ifs with hadj
  · exact hB p.1 p.2 hadj
  · exact hB₀

/-- The shortest-path sum `E.shortestPathDeltaSum σx σt i j` is bounded above by the combinatorial
path length `(E.isTree.uniquePath i j).length` times `E.maxEdgeDelta σx σt`. -/
theorem shortestPathDeltaSum_le_length_mul_maxEdgeDelta [Fintype V] (σx σt : ℝ) (i j : V) :
    E.shortestPathDeltaSum σx σt i j ≤
      ((E.isTree.uniquePath i j).length : ℝ) * E.maxEdgeDelta σx σt := by
  rw [E.shortestPathDeltaSum_eq_sum_fin]
  have hsum :
      (∑ k : Fin (E.isTree.uniquePath i j).length,
        E.nodeSimilarity σx σt ((E.isTree.uniquePath i j).getVert k.castSucc)
          ((E.isTree.uniquePath i j).getVert k.succ)) ≤
      ∑ _k : Fin (E.isTree.uniquePath i j).length, E.maxEdgeDelta σx σt := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hadj : E.T.Adj ((E.isTree.uniquePath i j).getVert k.castSucc)
        ((E.isTree.uniquePath i j).getVert k.succ) := by
      simpa [Fin.val_castSucc] using (E.isTree.uniquePath i j).adj_getVert_succ k.isLt
    exact E.nodeSimilarity_le_maxEdgeDelta_of_adj σx σt hadj
  simpa using hsum

/-- On a finite embedded tree, the difference between $\Delta(i, j)$ and the shortest-path sum
`E.shortestPathDeltaSum` is $o\left(\sup_{e \in E} \Delta(e)\right)$ as
$(\sigma_x, \sigma_t) \to (0, 0)$ with $k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$. -/
theorem nodeSimilarity_sub_shortestPathDeltaSum_isLittleO_maxEdgeDelta [Fintype V]
    (hA1 : E.SatisfiesAssumption1) (hA2 : E.SatisfiesAssumption2) (hA3 : E.SatisfiesAssumption3)
    (i j : V) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦ E.nodeSimilarity p.1 p.2 i j - E.shortestPathDeltaSum p.1 p.2 i j)
      =o[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦ E.maxEdgeDelta p.1 p.2) := by
  refine (E.nodeSimilarity_sub_shortestPathDeltaSum_isLittleO
    hA1 hA2 hA3 i j hk₁ hk₁₂).trans_isBigO
    (Asymptotics.IsBigO.of_bound ((E.isTree.uniquePath i j).length : ℝ)
      (Filter.Eventually.of_forall fun p ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (E.shortestPathDeltaSum_nonneg p.1 p.2 i j),
    Real.norm_eq_abs, abs_of_nonneg (E.maxEdgeDelta_nonneg p.1 p.2)]
  exact E.shortestPathDeltaSum_le_length_mul_maxEdgeDelta p.1 p.2 i j

/-- **Asymptotic Triangle Inequality** (Equation 9): under Assumptions 1, 2, and 3, the positive
part of the triangle inequality violation $\max(0, \Delta(i, k) - (\Delta(i, j) + \Delta(j, k)))$ is
$o\left(\sup_{e \in E} \Delta(e)\right)$ as $(\sigma_x, \sigma_t) \to (0, 0)$ with
$k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$. -/
theorem nodeSimilarity_triangle_violation_isLittleO [Fintype V]
    (hA1 : E.SatisfiesAssumption1) (hA2 : E.SatisfiesAssumption2) (hA3 : E.SatisfiesAssumption3)
    (i j k : V) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦
        max 0 (E.nodeSimilarity p.1 p.2 i k -
          (E.nodeSimilarity p.1 p.2 i j + E.nodeSimilarity p.1 p.2 j k)))
      =o[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦ E.maxEdgeDelta p.1 p.2) := by
  have hik :=
    E.nodeSimilarity_sub_shortestPathDeltaSum_isLittleO_maxEdgeDelta hA1 hA2 hA3 i k hk₁ hk₁₂
  have hij :=
    E.nodeSimilarity_sub_shortestPathDeltaSum_isLittleO_maxEdgeDelta hA1 hA2 hA3 i j hk₁ hk₁₂
  have hjk :=
    E.nodeSimilarity_sub_shortestPathDeltaSum_isLittleO_maxEdgeDelta hA1 hA2 hA3 j k hk₁ hk₁₂
  refine isLittleO_of_abs_le (fun p ↦ ?_) ((hik.sub hij).sub hjk)
  have htri := E.shortestPathDeltaSum_triangle p.1 p.2 i j k
  have hle :
      E.nodeSimilarity p.1 p.2 i k -
          (E.nodeSimilarity p.1 p.2 i j + E.nodeSimilarity p.1 p.2 j k) ≤
        (E.nodeSimilarity p.1 p.2 i k - E.shortestPathDeltaSum p.1 p.2 i k) -
          (E.nodeSimilarity p.1 p.2 i j - E.shortestPathDeltaSum p.1 p.2 i j) -
          (E.nodeSimilarity p.1 p.2 j k - E.shortestPathDeltaSum p.1 p.2 j k) := by
    linarith
  rw [abs_of_nonneg (le_max_left 0 _)]
  exact max_le (abs_nonneg _) (hle.trans (le_abs_self _))

/-- Existential remainder form of the **Asymptotic Triangle Inequality** (Equation 9): there exists
a remainder $R = o\left(\sup_{e \in E} \Delta(e)\right)$ such that
$\Delta(i, k) \le \Delta(i, j) + \Delta(j, k) + R(\sigma_x, \sigma_t)$. -/
theorem exists_isLittleO_nodeSimilarity_triangle [Fintype V]
    (hA1 : E.SatisfiesAssumption1) (hA2 : E.SatisfiesAssumption2) (hA3 : E.SatisfiesAssumption3)
    (i j k : V) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    ∃ R : ℝ × ℝ → ℝ,
      R =o[varifoldScaleFilter k₁ k₂] (fun p ↦ E.maxEdgeDelta p.1 p.2) ∧
      ∀ p : ℝ × ℝ,
        E.nodeSimilarity p.1 p.2 i k ≤
          E.nodeSimilarity p.1 p.2 i j + E.nodeSimilarity p.1 p.2 j k + R p := by
  refine ⟨fun p ↦ max 0 (E.nodeSimilarity p.1 p.2 i k -
      (E.nodeSimilarity p.1 p.2 i j + E.nodeSimilarity p.1 p.2 j k)),
    E.nodeSimilarity_triangle_violation_isLittleO hA1 hA2 hA3 i j k hk₁ hk₁₂, fun p ↦ ?_⟩
  linarith [le_max_right 0 (E.nodeSimilarity p.1 p.2 i k -
    (E.nodeSimilarity p.1 p.2 i j + E.nodeSimilarity p.1 p.2 j k))]

/-- **Asymptotic Four-Point Condition** (Equation 10): under Assumptions 1, 2, and 3, the positive
part of the four-point condition violation
$\max(0, \Delta(i, k) + \Delta(j, l) -
\max(\Delta(i, j) + \Delta(k, l), \Delta(j, k) + \Delta(l, i)))$
is $o\left(\sup_{e \in E} \Delta(e)\right)$ as $(\sigma_x, \sigma_t) \to (0, 0)$ with
$k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$. -/
theorem nodeSimilarity_four_point_violation_isLittleO [Fintype V]
    (hA1 : E.SatisfiesAssumption1) (hA2 : E.SatisfiesAssumption2) (hA3 : E.SatisfiesAssumption3)
    (i j k l : V) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦
        max 0 (E.nodeSimilarity p.1 p.2 i k + E.nodeSimilarity p.1 p.2 j l -
          max (E.nodeSimilarity p.1 p.2 i j + E.nodeSimilarity p.1 p.2 k l)
            (E.nodeSimilarity p.1 p.2 j k + E.nodeSimilarity p.1 p.2 l i)))
      =o[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦ E.maxEdgeDelta p.1 p.2) := by
  have hik := (E.nodeSimilarity_sub_shortestPathDeltaSum_isLittleO_maxEdgeDelta
    hA1 hA2 hA3 i k hk₁ hk₁₂).norm_left
  have hjl := (E.nodeSimilarity_sub_shortestPathDeltaSum_isLittleO_maxEdgeDelta
    hA1 hA2 hA3 j l hk₁ hk₁₂).norm_left
  have hij := (E.nodeSimilarity_sub_shortestPathDeltaSum_isLittleO_maxEdgeDelta
    hA1 hA2 hA3 i j hk₁ hk₁₂).norm_left
  have hkl := (E.nodeSimilarity_sub_shortestPathDeltaSum_isLittleO_maxEdgeDelta
    hA1 hA2 hA3 k l hk₁ hk₁₂).norm_left
  have hjk := (E.nodeSimilarity_sub_shortestPathDeltaSum_isLittleO_maxEdgeDelta
    hA1 hA2 hA3 j k hk₁ hk₁₂).norm_left
  have hli := (E.nodeSimilarity_sub_shortestPathDeltaSum_isLittleO_maxEdgeDelta
    hA1 hA2 hA3 l i hk₁ hk₁₂).norm_left
  refine isLittleO_of_abs_le (fun p ↦ ?_) (((((hik.add hjl).add hij).add hkl).add hjk).add hli)
  have hfp := E.shortestPathDeltaSum_four_point p.1 p.2 i j k l
  let e := fun u v ↦ E.nodeSimilarity p.1 p.2 u v - E.shortestPathDeltaSum p.1 p.2 u v
  have h_le_norm (x : ℝ) : x ≤ ‖x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self x
  have h_neg_le_norm (x : ℝ) : -x ≤ ‖x‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs x
  have h_def (u v : V) :
      E.nodeSimilarity p.1 p.2 u v = E.shortestPathDeltaSum p.1 p.2 u v + e u v := by
    dsimp [e]; ring
  have h_sum_nonneg :
      0 ≤ ‖e i k‖ + ‖e j l‖ + ‖e i j‖ + ‖e k l‖ + ‖e j k‖ + ‖e l i‖ := by positivity
  have h_diff_le :
      E.nodeSimilarity p.1 p.2 i k + E.nodeSimilarity p.1 p.2 j l -
        max (E.nodeSimilarity p.1 p.2 i j + E.nodeSimilarity p.1 p.2 k l)
          (E.nodeSimilarity p.1 p.2 j k + E.nodeSimilarity p.1 p.2 l i) ≤
      ‖e i k‖ + ‖e j l‖ + ‖e i j‖ + ‖e k l‖ + ‖e j k‖ + ‖e l i‖ := by
    have hmax₁ := le_max_left
      (E.nodeSimilarity p.1 p.2 i j + E.nodeSimilarity p.1 p.2 k l)
      (E.nodeSimilarity p.1 p.2 j k + E.nodeSimilarity p.1 p.2 l i)
    have hmax₂ := le_max_right
      (E.nodeSimilarity p.1 p.2 i j + E.nodeSimilarity p.1 p.2 k l)
      (E.nodeSimilarity p.1 p.2 j k + E.nodeSimilarity p.1 p.2 l i)
    have := h_le_norm (e i k); have := h_le_norm (e j l)
    have := h_neg_le_norm (e i j); have := h_neg_le_norm (e k l)
    have := h_neg_le_norm (e j k); have := h_neg_le_norm (e l i)
    have := norm_nonneg (e i k); have := norm_nonneg (e j l)
    have := norm_nonneg (e i j); have := norm_nonneg (e k l)
    have := norm_nonneg (e j k); have := norm_nonneg (e l i)
    have := h_def i k; have := h_def j l; have := h_def i j
    have := h_def k l; have := h_def j k; have := h_def l i
    rcases max_cases
      (E.shortestPathDeltaSum p.1 p.2 i j + E.shortestPathDeltaSum p.1 p.2 k l)
      (E.shortestPathDeltaSum p.1 p.2 j k + E.shortestPathDeltaSum p.1 p.2 l i) with
      ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  rw [abs_of_nonneg (le_max_left 0 _), abs_of_nonneg h_sum_nonneg]
  exact max_le h_sum_nonneg h_diff_le

/-- Existential remainder form of the **Asymptotic Four-Point Condition** (Equation 10): there
exists a remainder $R = o\left(\sup_{e \in E} \Delta(e)\right)$ such that
$\Delta(i, k) + \Delta(j, l) \le \max(\Delta(i, j) + \Delta(k, l), \Delta(j, k) + \Delta(l, i)) +
R(\sigma_x, \sigma_t)$. -/
theorem exists_isLittleO_nodeSimilarity_four_point [Fintype V]
    (hA1 : E.SatisfiesAssumption1) (hA2 : E.SatisfiesAssumption2) (hA3 : E.SatisfiesAssumption3)
    (i j k l : V) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    ∃ R : ℝ × ℝ → ℝ,
      R =o[varifoldScaleFilter k₁ k₂] (fun p ↦ E.maxEdgeDelta p.1 p.2) ∧
      ∀ p : ℝ × ℝ,
        E.nodeSimilarity p.1 p.2 i k + E.nodeSimilarity p.1 p.2 j l ≤
          max (E.nodeSimilarity p.1 p.2 i j + E.nodeSimilarity p.1 p.2 k l)
            (E.nodeSimilarity p.1 p.2 j k + E.nodeSimilarity p.1 p.2 l i) + R p := by
  refine ⟨fun p ↦ max 0 (E.nodeSimilarity p.1 p.2 i k + E.nodeSimilarity p.1 p.2 j l -
      max (E.nodeSimilarity p.1 p.2 i j + E.nodeSimilarity p.1 p.2 k l)
        (E.nodeSimilarity p.1 p.2 j k + E.nodeSimilarity p.1 p.2 l i)),
    E.nodeSimilarity_four_point_violation_isLittleO hA1 hA2 hA3 i j k l hk₁ hk₁₂, fun p ↦ ?_⟩
  linarith [le_max_right 0 (E.nodeSimilarity p.1 p.2 i k + E.nodeSimilarity p.1 p.2 j l -
    max (E.nodeSimilarity p.1 p.2 i j + E.nodeSimilarity p.1 p.2 k l)
      (E.nodeSimilarity p.1 p.2 j k + E.nodeSimilarity p.1 p.2 l i))]

end EmbeddedRootedTree

end Papers.arxiv_2507_11313
