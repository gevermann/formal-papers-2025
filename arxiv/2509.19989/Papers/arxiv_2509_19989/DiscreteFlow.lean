module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuliang Bai, Rui Li, Shuang Liu, Xin Lai,
   "Ricci Flow on Weighted Digraphs with Balancing Factor", arXiv:2509.19989v1,
   https://arxiv.org/abs/2509.19989v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19989.Curvature

/-!
# Discrete Ricci Flow and Limit-Free $*$-Coupling Curvature

This module formalizes Section 5 of Bai, Li, Liu, and Lai (*Ricci Flow on Weighted Digraphs with
Balancing Factor*, `arXiv:2509.19989v1`), developing:

1. **Limit-free $*$-coupling curvature (`IsStarCoupling`, `starCurvature`)**:
   formalizes $*$-couplings between lazy transition distributions at distinct nodes $x \neq y$,
   proves the diagonal marginal identities and the discrete Laplacian pairing identity, and
   establishes full Kantorovich–Rubinstein duality
   $\kappa^\ast(x, y) = \kappa(x, y)$ (`starCurvature_eq_llyCurvature`) with the directed
   Lin–Lu–Yau Ricci curvature via optimal transport plans and the $\alpha \to 1^-$ limit.
2. **Discrete Ricci flow on directed graphs (`discreteFlowStep`, `discreteFlowIter`,
   `sigmaDiscreteFlowStep`, `sigmaDiscreteFlowIter`)**:
   formalizes both unit-volume and general $\sigma$-volume discrete Ricci flow iterations directly
   on the shared directed-edge API (`DigraphEdge`, `edgeCurvature`, `avgCurvature`,
   `sigmaAvgCurvature`, `curvatureLipBound`) from `Curvature.lean`, proves the exact algebraic
   characterizations $w_e^{t+1} \ge 0 \iff 1 - s(\kappa_e^t - \overline{\kappa}^t) \ge 0$ and
   $w_e^{t+1} > 0 \iff 1 - s(\kappa_e^t - \overline{\kappa}^t) > 0$ for positive weights, proves
   weight nonnegativity and strict positivity under $2Ks \le 1$ and $2Ks < 1$ (equivalently
   $s \le 1/(2K)$ and $s < 1/(2K)$), and establishes exact volume preservation across all discrete
   time steps.

## Main declarations

- `IsStarCoupling`, `isStarCoupling_def`, `isStarCoupling_iff`, `IsLiteralStarCoupling`,
  `isLiteralStarCoupling_def`, `isLiteralStarCoupling_iff`, `lazyProbDist_zero`,
  `sum_row_self_of_isStarCoupling`, `sum_col_self_of_isStarCoupling`,
  `sum_mul_sub_eq_laplaceOp_sub`, `not_isLiteralStarCoupling`, `starCurvature`, `starCurvature_def`,
  `literalStarCurvature`, `literalStarCurvature_def`, `literalStarCurvature_eq_zero`,
  `exists_isStarCoupling`, `starCurvature_eq_llyCurvature`
- `discreteFlowStep`, `discreteFlowStep_def`, `sigmaDiscreteFlowStep`,
  `sigmaDiscreteFlowStep_def`, `sigmaDiscreteFlowStep_one`, `discreteFlowIter`,
  `discreteFlowIter_zero`, `discreteFlowIter_succ`, `sigmaDiscreteFlowIter`,
  `sigmaDiscreteFlowIter_zero`, `sigmaDiscreteFlowIter_succ`, `sigmaDiscreteFlowIter_one`,
  `discreteFlowStepFun`, `discreteFlowStepFun_def`, `sigmaDiscreteFlowStepFun`,
  `sigmaDiscreteFlowStepFun_def`, `discreteFlowIterFun`, `discreteFlowIterFun_def`,
  `sigmaDiscreteFlowIterFun`, `sigmaDiscreteFlowIterFun_def`
- `curvatureLipBound_eq_sup'`, `edgeCurvature_sub_sigmaAvgCurvature_le`,
  `edgeCurvature_sub_avgCurvature_le`, `sigmaDiscreteFlowStep_nonneg_iff`,
  `discreteFlowStep_nonneg_iff`, `forall_sigmaDiscreteFlowStep_nonneg_iff`,
  `forall_discreteFlowStep_nonneg_iff`, `sigmaDiscreteFlowStep_pos_iff`,
  `discreteFlowStep_pos_iff`, `forall_sigmaDiscreteFlowStep_pos_iff`,
  `forall_discreteFlowStep_pos_iff`, `sigmaDiscreteFlowStep_nonneg`,
  `sigmaDiscreteFlowStep_nonneg_of_le_div`, `discreteFlowStep_nonneg`,
  `discreteFlowStep_nonneg_of_le_div`, `sigmaDiscreteFlowStep_pos`,
  `sigmaDiscreteFlowStep_pos_of_lt_div`, `sigmaDiscreteFlowStep_pos_of_sub_nonpos`,
  `discreteFlowStep_pos_of_sub_nonpos`, `discreteFlowStep_pos`, `discreteFlowStep_pos_of_lt_div`,
  `sum_sigmaDiscreteFlowStep_eq_sigma`, `sum_discreteFlowStep_eq_one`,
  `sigmaDiscreteFlowIter_pos_and_sum_eq_sigma`,
  `sigmaDiscreteFlowIter_pos_and_sum_eq_sigma_of_lt_div`,
  `discreteFlowIter_pos_and_sum_eq_one`, `discreteFlowIter_pos_and_sum_eq_one_of_lt_div`,
  `sigmaDiscreteFlowIterFun_pos_and_sum_eq_sigma`, `discreteFlowIterFun_pos_and_sum_eq_one`

## Source correspondence

- `main.tex` (`arXiv:2509.19989v1`, Section 5):
  - Definition 5.1: `IsStarCoupling`, `starCurvature`,
    `exists_isStarCoupling`, `starCurvature_eq_llyCurvature`.
  - Definition 5.2, Remark 5.3, and Remark 5.4:
    `discreteFlowStep`, `discreteFlowIter`, `sigmaDiscreteFlowStep`, `sigmaDiscreteFlowIter`,
    `curvatureLipBound_eq_sup'`, `sigmaDiscreteFlowStep_nonneg_iff`,
    `discreteFlowStep_nonneg_iff`, `forall_sigmaDiscreteFlowStep_nonneg_iff`,
    `forall_discreteFlowStep_nonneg_iff`, `sigmaDiscreteFlowStep_pos_iff`,
    `discreteFlowStep_pos_iff`, `discreteFlowStep_nonneg`, `discreteFlowStep_pos`,
    `sum_discreteFlowStep_eq_one`, `sum_sigmaDiscreteFlowStep_eq_sigma`,
    `discreteFlowIter_pos_and_sum_eq_one`, `sigmaDiscreteFlowIter_pos_and_sum_eq_sigma`.

## Formalization Notes

In condition (4) of the $*$-coupling definition, the source writes
the column sum as $\sum_{v \in \mathcal{V}} B(u, v) = -\mu_y(v)$ rather than
$\sum_{u \in \mathcal{V}} B(u, v) = -\mu_y(v)$. With `v` as the summation variable, no matrix can
satisfy all conditions on a nontrivial strongly connected loopless digraph
(`not_isLiteralStarCoupling`), so `IsStarCoupling` formalizes the column sum over `u` while
`IsLiteralStarCoupling` records the literal condition for counterexample verification.
-/

public section

open Digraph Filter Finset Function Relation Set TauCeti
open scoped BigOperators Topology

namespace Papers.arxiv_2509_19989

/-! ### 1. Limit-Free $*$-Coupling Curvature and Duality -/

section StarCoupling

private lemma sum_self_eq_one_sub {V : Type*} [Fintype V] (g : V → V → ℝ) (μ : V → ℝ) (z₀ : V)
    (hall : ∑ a : V, ∑ b : V, g a b = 0) (hmarg : ∀ a : V, a ≠ z₀ → ∑ b : V, g a b = -μ a)
    (hμ : ∑ a : V, μ a = 1) : ∑ b : V, g z₀ b = 1 - μ z₀ := by
  classical
  have hsplit_g : (∑ b : V, g z₀ b) + ∑ a ∈ Finset.univ.erase z₀, ∑ b : V, g a b = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun a ↦ ∑ b : V, g a b) (Finset.mem_univ z₀), hall]
  have herase_g :
      ∑ a ∈ Finset.univ.erase z₀, ∑ b : V, g a b = - ∑ a ∈ Finset.univ.erase z₀, μ a := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a ha ↦ hmarg a (Finset.ne_of_mem_erase ha)
  have hsplit_μ : μ z₀ + ∑ a ∈ Finset.univ.erase z₀, μ a = 1 := by
    rw [Finset.add_sum_erase Finset.univ μ (Finset.mem_univ z₀), hμ]
  linarith

private lemma sum_mul_eq_sub_of_marginal {V : Type*} [Fintype V] (g : V → V → ℝ) (μ : V → ℝ)
    (z₀ : V) (hall : ∑ a : V, ∑ b : V, g a b = 0)
    (hmarg : ∀ a : V, a ≠ z₀ → ∑ b : V, g a b = -μ a) (hμ : ∑ a : V, μ a = 1) (f : V → ℝ) :
    ∑ a : V, (∑ b : V, g a b) * f a = f z₀ - ∑ a : V, f a * μ a := by
  classical
  have hz₀ : ∑ b : V, g z₀ b = 1 - μ z₀ := sum_self_eq_one_sub g μ z₀ hall hmarg hμ
  have herase_mul :
      ∑ a ∈ Finset.univ.erase z₀, (∑ b : V, g a b) * f a =
        - ∑ a ∈ Finset.univ.erase z₀, f a * μ a := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [hmarg a (Finset.ne_of_mem_erase ha)]; ring
  have hsplit_fμ : f z₀ * μ z₀ + ∑ a ∈ Finset.univ.erase z₀, f a * μ a = ∑ a : V, f a * μ a :=
    Finset.add_sum_erase Finset.univ (fun a ↦ f a * μ a) (Finset.mem_univ z₀)
  rw [← Finset.add_sum_erase Finset.univ (fun a ↦ (∑ b : V, g a b) * f a)
    (Finset.mem_univ z₀), hz₀, herase_mul]
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
  (w : V → V → ℝ) (β : V → ℝ)

/-- A $*$-coupling between the lazy transition distributions at vertices `x` and `y` on `D`. -/
@[ext]
structure IsStarCoupling (x y : V) (B : V → V → ℝ) : Prop where
  /-- Strict positivity at the designated pair `(x, y)`. -/
  pos_at : 0 < B x y
  /-- Nonpositivity on all pairs `(u, v) ≠ (x, y)`. -/
  nonpos_off : ∀ u v : V, (u ≠ x ∨ v ≠ y) → B u v ≤ 0
  /-- Total mass balance over all vertex pairs. -/
  sum_all : ∑ u : V, ∑ v : V, B u v = 0
  /-- Row-sum marginal condition for rows `u ≠ x`. -/
  sum_row : ∀ u : V, u ≠ x → ∑ v : V, B u v = -lazyProbDist D w β x 0 u
  /-- Column-sum marginal condition for columns `v ≠ y`. -/
  sum_col : ∀ v : V, v ≠ y → ∑ u : V, B u v = -lazyProbDist D w β y 0 v

/-- Definitional unfolding of `IsStarCoupling`. -/
theorem isStarCoupling_def (x y : V) (B : V → V → ℝ) :
    IsStarCoupling D w β x y B =
      (0 < B x y ∧ (∀ u v : V, (u ≠ x ∨ v ≠ y) → B u v ≤ 0) ∧
        (∑ u : V, ∑ v : V, B u v = 0) ∧
        (∀ u : V, u ≠ x → ∑ v : V, B u v = -lazyProbDist D w β x 0 u) ∧
        (∀ v : V, v ≠ y → ∑ u : V, B u v = -lazyProbDist D w β y 0 v)) :=
  propext ⟨fun h ↦ ⟨h.pos_at, h.nonpos_off, h.sum_all, h.sum_row, h.sum_col⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Characterization of `IsStarCoupling`. -/
@[simp]
theorem isStarCoupling_iff (x y : V) (B : V → V → ℝ) :
    IsStarCoupling D w β x y B ↔
      0 < B x y ∧ (∀ u v : V, (u ≠ x ∨ v ≠ y) → B u v ≤ 0) ∧
        (∑ u : V, ∑ v : V, B u v = 0) ∧
        (∀ u : V, u ≠ x → ∑ v : V, B u v = -lazyProbDist D w β x 0 u) ∧
        (∀ v : V, v ≠ y → ∑ u : V, B u v = -lazyProbDist D w β y 0 v) :=
  ⟨fun h ↦ ⟨h.pos_at, h.nonpos_off, h.sum_all, h.sum_row, h.sum_col⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Literal $*$-coupling predicate preserving the source summation-variable typo where the column
sum sums over `v` rather than `u`. -/
@[ext]
structure IsLiteralStarCoupling (x y : V) (B : V → V → ℝ) : Prop where
  /-- Strict positivity at the designated pair `(x, y)`. -/
  pos_at : 0 < B x y
  /-- Nonpositivity on all pairs `(u, v) ≠ (x, y)`. -/
  nonpos_off : ∀ u v : V, (u ≠ x ∨ v ≠ y) → B u v ≤ 0
  /-- Total mass balance over all vertex pairs. -/
  sum_all : ∑ u : V, ∑ v : V, B u v = 0
  /-- Row-sum marginal condition for rows `u ≠ x`. -/
  sum_row : ∀ u : V, u ≠ x → ∑ v : V, B u v = -lazyProbDist D w β x 0 u
  /-- Literal column-sum condition summing over `v` instead of `u`. -/
  sum_col : ∀ u v : V, v ≠ y → ∑ v' : V, B u v' = -lazyProbDist D w β y 0 v

/-- Definitional unfolding of `IsLiteralStarCoupling`. -/
theorem isLiteralStarCoupling_def (x y : V) (B : V → V → ℝ) :
    IsLiteralStarCoupling D w β x y B =
      (0 < B x y ∧ (∀ u v : V, (u ≠ x ∨ v ≠ y) → B u v ≤ 0) ∧
        (∑ u : V, ∑ v : V, B u v = 0) ∧
        (∀ u : V, u ≠ x → ∑ v : V, B u v = -lazyProbDist D w β x 0 u) ∧
        (∀ u v : V, v ≠ y → ∑ v' : V, B u v' = -lazyProbDist D w β y 0 v)) :=
  propext ⟨fun h ↦ ⟨h.pos_at, h.nonpos_off, h.sum_all, h.sum_row, h.sum_col⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Characterization of `IsLiteralStarCoupling`. -/
@[simp]
theorem isLiteralStarCoupling_iff (x y : V) (B : V → V → ℝ) :
    IsLiteralStarCoupling D w β x y B ↔
      0 < B x y ∧ (∀ u v : V, (u ≠ x ∨ v ≠ y) → B u v ≤ 0) ∧
        (∑ u : V, ∑ v : V, B u v = 0) ∧
        (∀ u : V, u ≠ x → ∑ v : V, B u v = -lazyProbDist D w β x 0 u) ∧
        (∀ u v : V, v ≠ y → ∑ v' : V, B u v' = -lazyProbDist D w β y 0 v) :=
  ⟨fun h ↦ ⟨h.pos_at, h.nonpos_off, h.sum_all, h.sum_row, h.sum_col⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- At `α = 0`, `lazyProbDist D w β x 0` agrees everywhere with `balancingProbKernel D w β x`. -/
@[simp]
theorem lazyProbDist_zero (x z : V) :
    lazyProbDist D w β x 0 z = balancingProbKernel D w β x z := by
  rw [lazyProbDist_def]; split_ifs with h <;> [subst h; skip] <;> ring

/-- On a loopless digraph with stochastic `balancingProbKernel` at `x`, the `x`-row sum of any
$*$-coupling equals `1`. -/
theorem sum_row_self_of_isStarCoupling (hloop : D.IsLoopless) {x y : V}
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    {B : V → V → ℝ} (hB : IsStarCoupling D w β x y B) : ∑ v : V, B x v = 1 := by
  have hμx : ∑ u : V, lazyProbDist D w β x 0 u = 1 := by
    simpa only [lazyProbDist_zero] using hPx_sum
  rw [sum_self_eq_one_sub B (lazyProbDist D w β x 0) x hB.sum_all hB.sum_row hμx,
    lazyProbDist_self D hloop w β x 0, sub_zero]

/-- On a loopless digraph with stochastic `balancingProbKernel` at `y`, the `y`-column sum of any
$*$-coupling equals `1`. -/
theorem sum_col_self_of_isStarCoupling (hloop : D.IsLoopless) {x y : V}
    (hPy_sum : ∑ z : V, balancingProbKernel D w β y z = 1)
    {B : V → V → ℝ} (hB : IsStarCoupling D w β x y B) : ∑ u : V, B u y = 1 := by
  have hμy : ∑ v : V, lazyProbDist D w β y 0 v = 1 := by
    simpa only [lazyProbDist_zero] using hPy_sum
  have hall_swap : ∑ v : V, ∑ u : V, B u v = 0 := by rw [Finset.sum_comm]; exact hB.sum_all
  rw [sum_self_eq_one_sub (fun v u ↦ B u v) (lazyProbDist D w β y 0) y hall_swap hB.sum_col hμy,
    lazyProbDist_self D hloop w β y 0, sub_zero]

/-- Fundamental Laplacian pairing identity for a $*$-coupling `B`:
`∑ u, ∑ v, B u v * (f v - f u) = laplaceOp D w β f y - laplaceOp D w β f x`. -/
theorem sum_mul_sub_eq_laplaceOp_sub {x y : V}
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    (hPy_sum : ∑ z : V, balancingProbKernel D w β y z = 1)
    {B : V → V → ℝ} (hB : IsStarCoupling D w β x y B) (f : V → ℝ) :
    ∑ u : V, ∑ v : V, B u v * (f v - f u) = laplaceOp D w β f y - laplaceOp D w β f x := by
  have hμx : ∑ u : V, lazyProbDist D w β x 0 u = 1 := by
    simpa only [lazyProbDist_zero] using hPx_sum
  have hμy : ∑ v : V, lazyProbDist D w β y 0 v = 1 := by
    simpa only [lazyProbDist_zero] using hPy_sum
  have hall_swap : ∑ v : V, ∑ u : V, B u v = 0 := by rw [Finset.sum_comm]; exact hB.sum_all
  have hrow_pair : ∑ u : V, (∑ v : V, B u v) * f u = laplaceOp D w β f x := by
    rw [sum_mul_eq_sub_of_marginal B (lazyProbDist D w β x 0) x hB.sum_all hB.sum_row hμx f,
      sum_mul_lazyProbDist_eq_sub_laplaceOp D w β f x 0]; ring
  have hcol_pair : ∑ v : V, (∑ u : V, B u v) * f v = laplaceOp D w β f y := by
    rw [sum_mul_eq_sub_of_marginal (fun v u ↦ B u v) (lazyProbDist D w β y 0) y
        hall_swap hB.sum_col hμy f,
      sum_mul_lazyProbDist_eq_sub_laplaceOp D w β f y 0]; ring
  have hsplit : ∑ u : V, ∑ v : V, B u v * (f v - f u) =
      (∑ v : V, (∑ u : V, B u v) * f v) - (∑ u : V, (∑ v : V, B u v) * f u) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun u v ↦ B u v * f v)]; simp_rw [← Finset.sum_mul]
  rw [hsplit, hcol_pair, hrow_pair]

/-- On any nontrivial strongly connected loopless digraph with positive weights, no matrix can
satisfy `IsLiteralStarCoupling` for distinct `x ≠ y`. -/
theorem not_isLiteralStarCoupling [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 < w u v)
    (β : V → ℝ) {x y : V} (hxy : x ≠ y) (B : V → V → ℝ) :
    ¬ IsLiteralStarCoupling D w β x y B := by
  intro hB
  have hall : ∑ u : V, ∑ v' : V, B u v' = -((Fintype.card V : ℝ) * lazyProbDist D w β y 0 x) := by
    simp_rw [fun u ↦ hB.sum_col u x hxy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hyx : lazyProbDist D w β y 0 x = 0 := by
    rcases mul_eq_zero.1 (neg_eq_zero.1 (hall.symm.trans hB.sum_all)) with hcard | hyx
    · exact (hcard_ne hcard).elim
    · exact hyx
  have hzero_all : ∀ z : V, lazyProbDist D w β y 0 z = 0 := fun z ↦ by
    by_cases hzy : z = y
    · subst hzy; exact lazyProbDist_self D hloop w β z 0
    · have hx0 : ∑ v' : V, B x v' = 0 := by rw [hB.sum_col x x hxy, hyx, neg_zero]
      have hxz : ∑ v' : V, B x v' = -lazyProbDist D w β y 0 z := hB.sum_col x z hzy
      linarith
  have hsum_zero : ∑ z : V, lazyProbDist D w β y 0 z = 0 :=
    Finset.sum_eq_zero fun z _ ↦ hzero_all z
  have hsum_one : ∑ z : V, lazyProbDist D w β y 0 z = 1 := by
    simpa only [lazyProbDist_zero] using sum_balancingProbKernel_eq_one D hD hw β y
  linarith

/-- Limit-free $*$-coupling Lin–Lu–Yau curvature
`κ*(x, y) = (1 / d(x, y)) * sup_B ∑ u, ∑ v, B(u, v) d(u, v)`. -/
noncomputable def starCurvature (d : V → V → ℝ) (x y : V) : ℝ :=
  (1 / d x y) *
    sSup ((fun B ↦ ∑ u : V, ∑ v : V, B u v * d u v) '' { B | IsStarCoupling D w β x y B })

/-- Definitional unfolding of `starCurvature`. -/
theorem starCurvature_def (d : V → V → ℝ) (x y : V) :
    starCurvature D w β d x y = (1 / d x y) *
      sSup ((fun B ↦ ∑ u : V, ∑ v : V, B u v * d u v) ''
        { B | IsStarCoupling D w β x y B }) := by rfl

/-- Limit-free curvature using `IsLiteralStarCoupling` (for counterexample verification). -/
noncomputable def literalStarCurvature (d : V → V → ℝ) (x y : V) : ℝ :=
  (1 / d x y) *
    sSup ((fun B ↦ ∑ u : V, ∑ v : V, B u v * d u v) ''
      { B | IsLiteralStarCoupling D w β x y B })

/-- Definitional unfolding of `literalStarCurvature`. -/
theorem literalStarCurvature_def (d : V → V → ℝ) (x y : V) :
    literalStarCurvature D w β d x y = (1 / d x y) *
      sSup ((fun B ↦ ∑ u : V, ∑ v : V, B u v * d u v) ''
        { B | IsLiteralStarCoupling D w β x y B }) := by rfl

/-- On any nontrivial strongly connected loopless digraph with positive weights,
`literalStarCurvature` vanishes identically off the diagonal. -/
theorem literalStarCurvature_eq_zero [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 < w u v)
    (β : V → ℝ) (d : V → V → ℝ) {x y : V} (hxy : x ≠ y) :
    literalStarCurvature D w β d x y = 0 := by
  have hempty : { B | IsLiteralStarCoupling D w β x y B } = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun B hB ↦ not_isLiteralStarCoupling D hD hloop hw β hxy B hB
  rw [literalStarCurvature_def, hempty, Set.image_empty, Real.sSup_empty, mul_zero]

private lemma isStarCoupling_of_isDiscreteCoupling (hloop : D.IsLoopless) {x y : V}
    (hPx_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {π : V → V → ℝ}
    (hπ : MeasureTheory.IsDiscreteCoupling
      (lazyProbDist D w β x α) (lazyProbDist D w β y α) π) :
    IsStarCoupling D w β x y
      (fun u v ↦ ((if u = x ∧ v = y then (1 : ℝ) else 0) - π u v) / (1 - α)) := by
  have h1α_pos : 0 < 1 - α := sub_pos.2 hα.2
  have h1α_ne : 1 - α ≠ 0 := h1α_pos.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hle_sum : π x y ≤ ∑ v : V, π x v :=
      Finset.single_le_sum (fun v _ ↦ hπ.1 x v) (Finset.mem_univ y)
    have hπ_le : π x y ≤ α := by
      rw [hπ.2.1 x, lazyProbDist_self D hloop w β x α] at hle_sum; exact hle_sum
    have hif : (if x = x ∧ y = y then (1 : ℝ) else 0) = 1 := by simp
    rw [hif]; exact div_pos (sub_pos.2 (hπ_le.trans_lt hα.2)) h1α_pos
  · intro u v huv
    have hif : (if u = x ∧ v = y then (1 : ℝ) else 0) = 0 := ite_eq_right (not_and_or.2 huv)
    rw [hif, zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hπ.1 u v)) h1α_pos.le
  · have hind : ∑ u : V, ∑ v : V, (if u = x ∧ v = y then (1 : ℝ) else 0) = 1 := by
      have hrow : ∀ u : V, ∑ v : V, (if u = x ∧ v = y then (1 : ℝ) else 0) =
          if u = x then (1 : ℝ) else 0 := fun u ↦ by by_cases hu : u = x <;> simp [hu]
      simp_rw [hrow]; simp
    have hπ_sum : ∑ u : V, ∑ v : V, π u v = 1 := by
      simp_rw [hπ.2.1]
      exact (isProbDist_lazyProbDist D w β hPx_nonneg hPx_sum ⟨hα.1, hα.2.le⟩).2
    simp_rw [← Finset.sum_div, Finset.sum_sub_distrib]
    rw [hind, hπ_sum, sub_self, zero_div]
  · intro u hu
    calc ∑ v : V, ((if u = x ∧ v = y then (1 : ℝ) else 0) - π u v) / (1 - α)
        = ∑ v : V, (0 - π u v) / (1 - α) :=
            Finset.sum_congr rfl fun v _ ↦ by simp [show ¬(u = x ∧ v = y) from fun h ↦ hu h.1]
      _ = -(∑ v : V, π u v) / (1 - α) := by
          simp_rw [zero_sub, ← Finset.sum_div, ← Finset.sum_neg_distrib]
      _ = -((1 - α) * balancingProbKernel D w β x u) / (1 - α) := by
          rw [hπ.2.1 u, lazyProbDist_ne D w β hu α]
      _ = -lazyProbDist D w β x 0 u := by rw [lazyProbDist_ne D w β hu 0]; field_simp; ring
  · intro v hv
    calc ∑ u : V, ((if u = x ∧ v = y then (1 : ℝ) else 0) - π u v) / (1 - α)
        = ∑ u : V, (0 - π u v) / (1 - α) :=
            Finset.sum_congr rfl fun u _ ↦ by simp [show ¬(u = x ∧ v = y) from fun h ↦ hv h.2]
      _ = -(∑ u : V, π u v) / (1 - α) := by
          simp_rw [zero_sub, ← Finset.sum_div, ← Finset.sum_neg_distrib]
      _ = -((1 - α) * balancingProbKernel D w β y v) / (1 - α) := by
          rw [hπ.2.2 v, lazyProbDist_ne D w β hv α]
      _ = -lazyProbDist D w β y 0 v := by rw [lazyProbDist_ne D w β hv 0]; field_simp; ring

private lemma starCoupling_cost_eq_alphaRicci_div (d : V → V → ℝ) [IsDirectedMetric d]
    {x y : V} (hxy : x ≠ y)
    (hPx_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    (hPy_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β y z)
    (hPy_sum : ∑ z : V, balancingProbKernel D w β y z = 1)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {π : V → V → ℝ}
    (hcost : ∑ u : V, ∑ v : V, π u v * d u v =
      probWassersteinDist d (lazyProbDist D w β x α) (lazyProbDist D w β y α)) :
    (1 / d x y) * ∑ u : V, ∑ v : V,
        (((if u = x ∧ v = y then (1 : ℝ) else 0) - π u v) / (1 - α)) * d u v =
      alphaRicciCurvature D w β d x y α / (1 - α) := by
  have hd_ne : d x y ≠ 0 := (IsDirectedMetric.pos_of_ne hxy).ne'
  have h1α_ne : 1 - α ≠ 0 := (sub_pos.2 hα.2).ne'
  have hterm : ∀ u v : V,
      (((if u = x ∧ v = y then (1 : ℝ) else 0) - π u v) / (1 - α)) * d u v =
        ((if u = x ∧ v = y then d u v else 0) - π u v * d u v) / (1 - α) := by
    intro u v; by_cases h : u = x ∧ v = y <;> simp [h] <;> ring
  have hdsum : ∑ u : V, ∑ v : V, (if u = x ∧ v = y then d u v else 0) = d x y := by
    have hrow : ∀ u : V, ∑ v : V, (if u = x ∧ v = y then d u v else 0) =
        if u = x then d x y else 0 := fun u ↦ by
      by_cases hu : u = x
      · subst hu; simp
      · simp [hu]
    simp_rw [hrow]; simp
  calc (1 / d x y) * ∑ u : V, ∑ v : V,
        (((if u = x ∧ v = y then (1 : ℝ) else 0) - π u v) / (1 - α)) * d u v
      = (1 / d x y) * ∑ u : V, ∑ v : V,
          ((if u = x ∧ v = y then d u v else 0) - π u v * d u v) / (1 - α) := by simp_rw [hterm]
    _ = (1 / d x y) * ((∑ u : V, ∑ v : V, if u = x ∧ v = y then d u v else 0) -
          ∑ u : V, ∑ v : V, π u v * d u v) / (1 - α) := by
        simp_rw [← Finset.sum_div, Finset.sum_sub_distrib]; ring
    _ = (1 / d x y) * (d x y -
          probWassersteinDist d (lazyProbDist D w β x α) (lazyProbDist D w β y α)) /
            (1 - α) := by rw [hdsum, hcost]
    _ = alphaRicciCurvature D w β d x y α / (1 - α) := by
        rw [alphaRicciCurvature_eq_prob D w β d x y hPx_nonneg hPx_sum hPy_nonneg hPy_sum
          ⟨hα.1, hα.2.le⟩]
        field_simp

/-- Existence of a $*$-coupling on a loopless digraph with stochastic `balancingProbKernel`. -/
theorem exists_isStarCoupling (hloop : D.IsLoopless) {x y : V}
    (hPx_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    (hPy_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β y z)
    (hPy_sum : ∑ z : V, balancingProbKernel D w β y z = 1) :
    ∃ B : V → V → ℝ, IsStarCoupling D w β x y B := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact ⟨_, isStarCoupling_of_isDiscreteCoupling D w β hloop hPx_nonneg hPx_sum
    ⟨le_rfl, zero_lt_one⟩
    (isDiscreteCoupling_mul_of_isProbDist (isProbDist_lazyProbDist D w β hPx_nonneg hPx_sum h0)
      (isProbDist_lazyProbDist D w β hPy_nonneg hPy_sum h0))⟩

private lemma starCoupling_sum_le_directedGradient_laplaceOp
    (d : V → V → ℝ) [IsDirectedMetric d] {x y : V} (hxy : x ≠ y)
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    (hPy_sum : ∑ z : V, balancingProbKernel D w β y z = 1)
    {B : V → V → ℝ} (hB : IsStarCoupling D w β x y B) {f : V → ℝ} (hf : f ∈ gradOneLip d x y) :
    (1 / d x y) * ∑ u : V, ∑ v : V, B u v * d u v ≤
      directedGradient d (laplaceOp D w β f) x y := by
  have hd_pos : 0 < d x y := IsDirectedMetric.pos_of_ne hxy
  rw [mem_gradOneLip_iff, mem_lipOne_iff, directedLipschitz_iff, directedGradient_eq] at hf
  have hfyx : f y - f x = d x y := (div_eq_one_iff_eq hd_pos.ne').1 hf.2
  have hpoint : ∀ u v : V, B u v * d u v ≤ B u v * (f v - f u) := fun u v ↦ by
    by_cases huv : u = x ∧ v = y
    · obtain ⟨rfl, rfl⟩ := huv; rw [hfyx]
    · exact mul_le_mul_of_nonpos_left (by simpa only [one_mul] using hf.1 u v)
        (hB.nonpos_off u v (not_and_or.1 huv))
  have hsum_le : ∑ u : V, ∑ v : V, B u v * d u v ≤ laplaceOp D w β f y - laplaceOp D w β f x := by
    rw [← sum_mul_sub_eq_laplaceOp_sub D w β hPx_sum hPy_sum hB f]
    exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpoint u v
  rw [directedGradient_eq, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum_le hd_pos.le

/-- **Duality theorem for $*$-coupling curvature**: on a finite strongly connected loopless digraph
with `[Nontrivial V]`, positive arc weights, `β z ∈ [0, 1]`, and a directed metric `d`,
`starCurvature D w β d x y = llyCurvature D w β d x y` for all distinct `x ≠ y`. -/
theorem starCurvature_eq_llyCurvature [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 < w u v)
    {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] {x y : V} (hxy : x ≠ y) :
    starCurvature D w β d x y = llyCurvature D w β d x y := by
  have hd_pos : 0 < d x y := IsDirectedMetric.pos_of_ne hxy
  have hP_nonneg : ∀ z u, 0 ≤ balancingProbKernel D w β z u :=
    fun z ↦ balancingProbKernel_nonneg D (fun u v h ↦ (hw u v h).le) (hβ z)
  have hP_sum : ∀ z, ∑ u : V, balancingProbKernel D w β z u = 1 :=
    fun z ↦ sum_balancingProbKernel_eq_one D hD hw β z
  let S : Set ℝ :=
    (fun B ↦ ∑ u : V, ∑ v : V, B u v * d u v) '' { B | IsStarCoupling D w β x y B }
  let T : Set ℝ :=
    (fun f : V → ℝ ↦ directedGradient d (laplaceOp D w β f) x y) '' gradOneLip d x y
  have hT_ne : T.Nonempty := by
    obtain ⟨f, hf⟩ := nonempty_gradOneLipBase d hxy
    exact ⟨_, f, hf.1, rfl⟩
  have h_each_le : ∀ B : V → V → ℝ, IsStarCoupling D w β x y B →
      ∑ u : V, ∑ v : V, B u v * d u v ≤ d x y * llyCurvature D w β d x y := fun B hB ↦ by
    have hdiv_le : (1 / d x y) * ∑ u : V, ∑ v : V, B u v * d u v ≤ llyCurvature D w β d x y := by
      rw [llyCurvature_eq_sInf D w β d hxy hP_nonneg hP_sum]
      refine le_csInf hT_ne ?_; rintro r ⟨f, hf, rfl⟩
      exact starCoupling_sum_le_directedGradient_laplaceOp D w β d hxy (hP_sum x) (hP_sum y) hB hf
    exact (div_le_iff₀' hd_pos).1 (by simpa only [one_div_mul_eq_div] using hdiv_le)
  have hS_ne : S.Nonempty := by
    obtain ⟨B₀, hB₀⟩ :=
      exists_isStarCoupling D w β hloop (hP_nonneg x) (hP_sum x) (hP_nonneg y) (hP_sum y)
    exact ⟨_, B₀, hB₀, rfl⟩
  have hS_bdd : BddAbove S :=
    ⟨d x y * llyCurvature D w β d x y, by rintro r ⟨B, hB, rfl⟩; exact h_each_le B hB⟩
  have h_le : starCurvature D w β d x y ≤ llyCurvature D w β d x y := by
    rw [starCurvature_def, one_div_mul_eq_div, div_le_iff₀' hd_pos]
    exact csSup_le hS_ne (by rintro r ⟨B, hB, rfl⟩; exact h_each_le B hB)
  have h_ge : llyCurvature D w β d x y ≤ starCurvature D w β d x y := by
    have hquot_le : ∀ α ∈ Set.Ico (0 : ℝ) 1,
        alphaRicciCurvature D w β d x y α / (1 - α) ≤ starCurvature D w β d x y := fun α hα ↦ by
      have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1, hα.2.le⟩
      obtain ⟨π, hπ, hcost⟩ := exists_optimalTransportPlan_of_isProbDist d
        (isProbDist_lazyProbDist D w β (hP_nonneg x) (hP_sum x) hα_icc)
        (isProbDist_lazyProbDist D w β (hP_nonneg y) (hP_sum y) hα_icc)
      have hB := isStarCoupling_of_isDiscreteCoupling D w β hloop (hP_nonneg x) (hP_sum x) hα hπ
      have hcost_eq := starCoupling_cost_eq_alphaRicci_div D w β d hxy
        (hP_nonneg x) (hP_sum x) (hP_nonneg y) (hP_sum y) hα hcost
      rw [← hcost_eq, starCurvature_def]
      exact mul_le_mul_of_nonneg_left (le_csSup hS_bdd ⟨_, hB, rfl⟩) (by positivity)
    exact le_of_tendsto (tendsto_alphaRicciCurvature_div D w β d hxy
      (hP_nonneg x) (hP_sum x) (hP_nonneg y) (hP_sum y))
      (Eventually.mono (Ico_mem_nhdsLT zero_lt_one) hquot_le)
  exact le_antisymm h_le h_ge

end StarCoupling

/-! ### 2. Discrete Ricci Flow, Step-Size Positivity Bound, and Volume Preservation -/

section DiscreteRicciFlow

section FlowDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]

/-- One step of the unit-volume discrete Ricci flow:
`w_e^{t+1} = w_e^t - w_e^t * s * (κ_e^t - κ̄^t)`. -/
noncomputable def discreteFlowStep (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w : DigraphEdge D → ℝ) (e : DigraphEdge D) : ℝ :=
  w e - w e * s * (edgeCurvature D β d w e - avgCurvature D β d w)

/-- Definitional unfolding of `discreteFlowStep`. -/
theorem discreteFlowStep_def (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w : DigraphEdge D → ℝ) (e : DigraphEdge D) :
    discreteFlowStep D β d s w e =
      w e - w e * s * (edgeCurvature D β d w e - avgCurvature D β d w) := by rfl

/-- One step of the `σ`-volume discrete Ricci flow:
`w_e^{t+1} = w_e^t - w_e^t * s * (κ_e^t - κ̄_σ^t)`. -/
noncomputable def sigmaDiscreteFlowStep (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w : DigraphEdge D → ℝ) (e : DigraphEdge D) : ℝ :=
  w e - w e * s * (edgeCurvature D β d w e - sigmaAvgCurvature D β d σ w)

/-- Definitional unfolding of `sigmaDiscreteFlowStep`. -/
theorem sigmaDiscreteFlowStep_def (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w : DigraphEdge D → ℝ) (e : DigraphEdge D) :
    sigmaDiscreteFlowStep D σ β d s w e =
      w e - w e * s * (edgeCurvature D β d w e - sigmaAvgCurvature D β d σ w) := by rfl

/-- At `σ = 1`, `sigmaDiscreteFlowStep` reduces to `discreteFlowStep`. -/
@[simp]
theorem sigmaDiscreteFlowStep_one (β : V → ℝ) (d : V → V → ℝ) (s : ℝ) (w : DigraphEdge D → ℝ) :
    sigmaDiscreteFlowStep D 1 β d s w = discreteFlowStep D β d s w := by
  ext e; rw [sigmaDiscreteFlowStep_def, discreteFlowStep_def, sigmaAvgCurvature_one]

/-- Discrete-time unit-volume Ricci flow trajectory `t ↦ w^t` starting from `w₀`. -/
noncomputable def discreteFlowIter (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w₀ : DigraphEdge D → ℝ) : ℕ → DigraphEdge D → ℝ
  | 0 => w₀
  | t + 1 => discreteFlowStep D β d s (discreteFlowIter β d s w₀ t)

/-- Initial condition `w^0 = w₀` for `discreteFlowIter`. -/
@[simp]
theorem discreteFlowIter_zero (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w₀ : DigraphEdge D → ℝ) : discreteFlowIter D β d s w₀ 0 = w₀ := by rfl

/-- Recursive step `w^{t+1} = discreteFlowStep D β d s w^t` for `discreteFlowIter`. -/
@[simp]
theorem discreteFlowIter_succ (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w₀ : DigraphEdge D → ℝ) (t : ℕ) :
    discreteFlowIter D β d s w₀ (t + 1) =
      discreteFlowStep D β d s (discreteFlowIter D β d s w₀ t) := by rfl

/-- Discrete-time `σ`-volume Ricci flow trajectory `t ↦ w^t` starting from `w₀`. -/
noncomputable def sigmaDiscreteFlowIter (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w₀ : DigraphEdge D → ℝ) : ℕ → DigraphEdge D → ℝ
  | 0 => w₀
  | t + 1 => sigmaDiscreteFlowStep D σ β d s (sigmaDiscreteFlowIter σ β d s w₀ t)

/-- Initial condition `w^0 = w₀` for `sigmaDiscreteFlowIter`. -/
@[simp]
theorem sigmaDiscreteFlowIter_zero (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w₀ : DigraphEdge D → ℝ) : sigmaDiscreteFlowIter D σ β d s w₀ 0 = w₀ := by rfl

/-- Recursive step `w^{t+1} = sigmaDiscreteFlowStep D σ β d s w^t` for `sigmaDiscreteFlowIter`. -/
@[simp]
theorem sigmaDiscreteFlowIter_succ (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w₀ : DigraphEdge D → ℝ) (t : ℕ) :
    sigmaDiscreteFlowIter D σ β d s w₀ (t + 1) =
      sigmaDiscreteFlowStep D σ β d s (sigmaDiscreteFlowIter D σ β d s w₀ t) := by rfl

/-- At `σ = 1`, `sigmaDiscreteFlowIter` reduces to `discreteFlowIter`. -/
@[simp]
theorem sigmaDiscreteFlowIter_one (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w₀ : DigraphEdge D → ℝ) (t : ℕ) :
    sigmaDiscreteFlowIter D 1 β d s w₀ t = discreteFlowIter D β d s w₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sigmaDiscreteFlowIter_succ, discreteFlowIter_succ, ih, sigmaDiscreteFlowStep_one]

/-- Pair-indexed wrapper for one step of the unit-volume discrete Ricci flow. -/
noncomputable def discreteFlowStepFun (β : V → ℝ) (d : V → V → ℝ) (s : ℝ) (w : V → V → ℝ) :
    V → V → ℝ :=
  edgeWeightMatrix D (discreteFlowStep D β d s (matrixEdgeWeight D w))

/-- Definitional unfolding of `discreteFlowStepFun`. -/
theorem discreteFlowStepFun_def (β : V → ℝ) (d : V → V → ℝ) (s : ℝ) (w : V → V → ℝ) :
    discreteFlowStepFun D β d s w =
      edgeWeightMatrix D (discreteFlowStep D β d s (matrixEdgeWeight D w)) := by rfl

/-- Pair-indexed wrapper for one step of the `σ`-volume discrete Ricci flow. -/
noncomputable def sigmaDiscreteFlowStepFun (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w : V → V → ℝ) : V → V → ℝ :=
  edgeWeightMatrix D (sigmaDiscreteFlowStep D σ β d s (matrixEdgeWeight D w))

/-- Definitional unfolding of `sigmaDiscreteFlowStepFun`. -/
theorem sigmaDiscreteFlowStepFun_def (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w : V → V → ℝ) :
    sigmaDiscreteFlowStepFun D σ β d s w =
      edgeWeightMatrix D (sigmaDiscreteFlowStep D σ β d s (matrixEdgeWeight D w)) := by rfl

/-- Pair-indexed wrapper for the unit-volume discrete Ricci flow trajectory. -/
noncomputable def discreteFlowIterFun (β : V → ℝ) (d : V → V → ℝ) (s : ℝ) (w₀ : V → V → ℝ)
    (t : ℕ) : V → V → ℝ :=
  edgeWeightMatrix D (discreteFlowIter D β d s (matrixEdgeWeight D w₀) t)

/-- Definitional unfolding of `discreteFlowIterFun`. -/
theorem discreteFlowIterFun_def (β : V → ℝ) (d : V → V → ℝ) (s : ℝ) (w₀ : V → V → ℝ) (t : ℕ) :
    discreteFlowIterFun D β d s w₀ t =
      edgeWeightMatrix D (discreteFlowIter D β d s (matrixEdgeWeight D w₀) t) := by rfl

/-- Pair-indexed wrapper for the `σ`-volume discrete Ricci flow trajectory. -/
noncomputable def sigmaDiscreteFlowIterFun (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w₀ : V → V → ℝ) (t : ℕ) : V → V → ℝ :=
  edgeWeightMatrix D (sigmaDiscreteFlowIter D σ β d s (matrixEdgeWeight D w₀) t)

/-- Definitional unfolding of `sigmaDiscreteFlowIterFun`. -/
theorem sigmaDiscreteFlowIterFun_def (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w₀ : V → V → ℝ) (t : ℕ) :
    sigmaDiscreteFlowIterFun D σ β d s w₀ t =
      edgeWeightMatrix D (sigmaDiscreteFlowIter D σ β d s (matrixEdgeWeight D w₀) t) := by rfl

end FlowDefs

section FlowTheorems

variable {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]

/-- Supremum characterization `K = sup_{e ∈ E} (2 * directedDiam d / d(e))`. -/
theorem curvatureLipBound_eq_sup' (d : V → V → ℝ) [IsDirectedMetric d] (hloop : D.IsLoopless)
    (hne : (Finset.univ : Finset (DigraphEdge D)).Nonempty) :
    curvatureLipBound D d =
      Finset.univ.sup' hne (fun e : DigraphEdge D ↦ 2 * directedDiam d / d e.1.1 e.1.2) := by
  rw [curvatureLipBound_eq_of_nonempty D d hne]
  set m : ℝ := Finset.univ.inf' hne (fun e : DigraphEdge D ↦ d e.1.1 e.1.2)
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff hne).2 fun e _ ↦
      IsDirectedMetric.pos_of_ne (DigraphEdge.ne_of_isLoopless hloop e)
  have hdiam_nonneg : 0 ≤ 2 * directedDiam d := mul_nonneg zero_le_two (directedDiam_nonneg d)
  refine le_antisymm ?_ ?_
  · obtain ⟨e₀, he₀, hm_eq⟩ :=
      Finset.exists_mem_eq_inf' hne (fun e : DigraphEdge D ↦ d e.1.1 e.1.2)
    have hm_val : m = d e₀.1.1 e₀.1.2 := hm_eq
    rw [hm_val]
    exact Finset.le_sup' (fun e : DigraphEdge D ↦ 2 * directedDiam d / d e.1.1 e.1.2) he₀
  · exact Finset.sup'_le hne _ fun e he ↦
      div_le_div_of_nonneg_left hdiam_nonneg hm_pos (Finset.inf'_le _ he)

variable [DecidableEq V]

/-- **Curvature deviation bound**: for positive edge weights summing to `σ`,
`κ_e - κ̄_σ ≤ 2 * K` for every edge `e`. -/
theorem edgeCurvature_sub_sigmaAvgCurvature_le [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {σ : ℝ} {w : DigraphEdge D → ℝ} (hw : ∀ e : DigraphEdge D, 0 < w e)
    (hsum : ∑ e : DigraphEdge D, w e = σ) {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] (e : DigraphEdge D) :
    edgeCurvature D β d w e - sigmaAvgCurvature D β d σ w ≤ 2 * curvatureLipBound D d := by
  set K := curvatureLipBound D d
  have hσ_pos : 0 < σ := by
    rw [← hsum]; exact Finset.sum_pos (fun e' _ ↦ hw e') (univ_digraphEdge_nonempty D hD)
  have hbound : ∀ e' : DigraphEdge D, |edgeCurvature D β d w e'| ≤ K :=
    fun e' ↦ abs_edgeCurvature_le_curvatureLipBound D hD hloop β hβ d hw e'
  have hsum_ge : -K * σ ≤ ∑ e' : DigraphEdge D, edgeCurvature D β d w e' * w e' := by
    calc -K * σ = ∑ e' : DigraphEdge D, (-K) * w e' := by rw [← Finset.mul_sum, hsum]
      _ ≤ ∑ e' : DigraphEdge D, edgeCurvature D β d w e' * w e' := Finset.sum_le_sum fun e' _ ↦
          mul_le_mul_of_nonneg_right (abs_le.1 (hbound e')).1 (hw e').le
  have havg_ge : -K ≤ sigmaAvgCurvature D β d σ w := by
    rw [sigmaAvgCurvature_def, avgCurvature_def]
    calc -K = (1 / σ) * (-K * σ) := by field_simp
      _ ≤ (1 / σ) * ∑ e' : DigraphEdge D, edgeCurvature D β d w e' * w e' :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have he_le : edgeCurvature D β d w e ≤ K := (abs_le.1 (hbound e)).2
  linarith

/-- Unit-volume curvature deviation bound `κ_e - κ̄ ≤ 2 * K`. -/
theorem edgeCurvature_sub_avgCurvature_le [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {w : DigraphEdge D → ℝ} (hw : ∀ e : DigraphEdge D, 0 < w e)
    (hsum : ∑ e : DigraphEdge D, w e = 1) {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] (e : DigraphEdge D) :
    edgeCurvature D β d w e - avgCurvature D β d w ≤ 2 * curvatureLipBound D d := by
  rw [← sigmaAvgCurvature_one]
  exact edgeCurvature_sub_sigmaAvgCurvature_le D hD hloop hw hsum hβ d e

private lemma sub_mul_mul_eq_mul_one_sub (a s δ : ℝ) : a - a * s * δ = a * (1 - s * δ) := by ring

/-- For an edge `e` with positive weight `w e > 0`, the `σ`-volume discrete Ricci flow update at
`e` is nonnegative if and only if `1 - s * (κ_e - κ̄_σ) ≥ 0`. -/
theorem sigmaDiscreteFlowStep_nonneg_iff (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    {w : DigraphEdge D → ℝ} {e : DigraphEdge D} (hwe : 0 < w e) :
    0 ≤ sigmaDiscreteFlowStep D σ β d s w e ↔
      0 ≤ 1 - s * (edgeCurvature D β d w e - sigmaAvgCurvature D β d σ w) := by
  rw [sigmaDiscreteFlowStep_def, sub_mul_mul_eq_mul_one_sub]
  exact mul_nonneg_iff_of_pos_left hwe

/-- For an edge `e` with positive weight `w e > 0`, the unit-volume discrete Ricci flow update at
`e` is nonnegative if and only if `1 - s * (κ_e - κ̄) ≥ 0`. -/
theorem discreteFlowStep_nonneg_iff (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    {w : DigraphEdge D → ℝ} {e : DigraphEdge D} (hwe : 0 < w e) :
    0 ≤ discreteFlowStep D β d s w e ↔
      0 ≤ 1 - s * (edgeCurvature D β d w e - avgCurvature D β d w) := by
  rw [← sigmaDiscreteFlowStep_one, ← sigmaAvgCurvature_one]
  exact sigmaDiscreteFlowStep_nonneg_iff D 1 β d s hwe

/-- Under strictly positive edge weights `w > 0`, all `σ`-volume discrete Ricci flow updates are
nonnegative if and only if `1 - s * (κ_e - κ̄_σ) ≥ 0` holds for every directed edge `e`. -/
theorem forall_sigmaDiscreteFlowStep_nonneg_iff (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    {w : DigraphEdge D → ℝ} (hw : ∀ e : DigraphEdge D, 0 < w e) :
    (∀ e : DigraphEdge D, 0 ≤ sigmaDiscreteFlowStep D σ β d s w e) ↔
      ∀ e : DigraphEdge D,
        0 ≤ 1 - s * (edgeCurvature D β d w e - sigmaAvgCurvature D β d σ w) :=
  forall_congr' fun e ↦ sigmaDiscreteFlowStep_nonneg_iff D σ β d s (hw e)

/-- Under strictly positive edge weights `w > 0`, all unit-volume discrete Ricci flow updates are
nonnegative if and only if `1 - s * (κ_e - κ̄) ≥ 0` holds for every directed edge `e`. -/
theorem forall_discreteFlowStep_nonneg_iff (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    {w : DigraphEdge D → ℝ} (hw : ∀ e : DigraphEdge D, 0 < w e) :
    (∀ e : DigraphEdge D, 0 ≤ discreteFlowStep D β d s w e) ↔
      ∀ e : DigraphEdge D, 0 ≤ 1 - s * (edgeCurvature D β d w e - avgCurvature D β d w) :=
  forall_congr' fun e ↦ discreteFlowStep_nonneg_iff D β d s (hw e)

/-- For an edge `e` with positive weight `w e > 0`, the `σ`-volume discrete Ricci flow update at
`e` is strictly positive if and only if `1 - s * (κ_e - κ̄_σ) > 0`. -/
theorem sigmaDiscreteFlowStep_pos_iff (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    {w : DigraphEdge D → ℝ} {e : DigraphEdge D} (hwe : 0 < w e) :
    0 < sigmaDiscreteFlowStep D σ β d s w e ↔
      0 < 1 - s * (edgeCurvature D β d w e - sigmaAvgCurvature D β d σ w) := by
  rw [sigmaDiscreteFlowStep_def, sub_mul_mul_eq_mul_one_sub]
  exact mul_pos_iff_of_pos_left hwe

/-- For an edge `e` with positive weight `w e > 0`, the unit-volume discrete Ricci flow update at
`e` is strictly positive if and only if `1 - s * (κ_e - κ̄) > 0`. -/
theorem discreteFlowStep_pos_iff (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    {w : DigraphEdge D → ℝ} {e : DigraphEdge D} (hwe : 0 < w e) :
    0 < discreteFlowStep D β d s w e ↔
      0 < 1 - s * (edgeCurvature D β d w e - avgCurvature D β d w) := by
  rw [← sigmaDiscreteFlowStep_one, ← sigmaAvgCurvature_one]
  exact sigmaDiscreteFlowStep_pos_iff D 1 β d s hwe

/-- Under strictly positive edge weights `w > 0`, all `σ`-volume discrete Ricci flow updates are
strictly positive if and only if `1 - s * (κ_e - κ̄_σ) > 0` holds for every directed edge `e`. -/
theorem forall_sigmaDiscreteFlowStep_pos_iff (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    {w : DigraphEdge D → ℝ} (hw : ∀ e : DigraphEdge D, 0 < w e) :
    (∀ e : DigraphEdge D, 0 < sigmaDiscreteFlowStep D σ β d s w e) ↔
      ∀ e : DigraphEdge D,
        0 < 1 - s * (edgeCurvature D β d w e - sigmaAvgCurvature D β d σ w) :=
  forall_congr' fun e ↦ sigmaDiscreteFlowStep_pos_iff D σ β d s (hw e)

/-- Under strictly positive edge weights `w > 0`, all unit-volume discrete Ricci flow updates are
strictly positive if and only if `1 - s * (κ_e - κ̄) > 0` holds for every directed edge `e`. -/
theorem forall_discreteFlowStep_pos_iff (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    {w : DigraphEdge D → ℝ} (hw : ∀ e : DigraphEdge D, 0 < w e) :
    (∀ e : DigraphEdge D, 0 < discreteFlowStep D β d s w e) ↔
      ∀ e : DigraphEdge D, 0 < 1 - s * (edgeCurvature D β d w e - avgCurvature D β d w) :=
  forall_congr' fun e ↦ discreteFlowStep_pos_iff D β d s (hw e)

/-- **Nonnegativity of `σ`-volume discrete Ricci flow**: when `0 < s` and `2 * K * s ≤ 1`,
every edge weight remains nonnegative after one step. -/
theorem sigmaDiscreteFlowStep_nonneg [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {σ : ℝ} {w : DigraphEdge D → ℝ} (hw : ∀ e : DigraphEdge D, 0 < w e)
    (hsum : ∑ e : DigraphEdge D, w e = σ) {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] {s : ℝ} (hs_pos : 0 < s)
    (hs_le : 2 * curvatureLipBound D d * s ≤ 1) (e : DigraphEdge D) :
    0 ≤ sigmaDiscreteFlowStep D σ β d s w e := by
  have hdev := edgeCurvature_sub_sigmaAvgCurvature_le D hD hloop hw hsum hβ d e
  have hmul : s * (edgeCurvature D β d w e - sigmaAvgCurvature D β d σ w) ≤
      2 * curvatureLipBound D d * s :=
    (mul_le_mul_of_nonneg_left hdev hs_pos.le).trans_eq (by ring)
  exact (sigmaDiscreteFlowStep_nonneg_iff D σ β d s (hw e)).2 (by linarith)

/-- Nonnegativity of `σ`-volume discrete Ricci flow under `s ≤ 1 / (2 * K)`. -/
theorem sigmaDiscreteFlowStep_nonneg_of_le_div [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {σ : ℝ} {w : DigraphEdge D → ℝ} (hw : ∀ e : DigraphEdge D, 0 < w e)
    (hsum : ∑ e : DigraphEdge D, w e = σ) {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] {s : ℝ} (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / (2 * curvatureLipBound D d)) (e : DigraphEdge D) :
    0 ≤ sigmaDiscreteFlowStep D σ β d s w e := by
  have hK_pos : 0 < curvatureLipBound D d := curvatureLipBound_pos D hD hloop d
  exact sigmaDiscreteFlowStep_nonneg D hD hloop hw hsum hβ d hs_pos
    (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).1 hs_le) e

/-- **Nonnegativity of unit-volume discrete Ricci flow**: when `0 < s` and `2 * K * s ≤ 1`,
every edge weight remains nonnegative after one step. -/
theorem discreteFlowStep_nonneg [Nontrivial V] (hD : D.IsStronglyConnected) (hloop : D.IsLoopless)
    {w : DigraphEdge D → ℝ} (hw : ∀ e : DigraphEdge D, 0 < w e)
    (hsum : ∑ e : DigraphEdge D, w e = 1) {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] {s : ℝ} (hs_pos : 0 < s)
    (hs_le : 2 * curvatureLipBound D d * s ≤ 1) (e : DigraphEdge D) :
    0 ≤ discreteFlowStep D β d s w e := by
  rw [← sigmaDiscreteFlowStep_one]
  exact sigmaDiscreteFlowStep_nonneg D hD hloop hw hsum hβ d hs_pos hs_le e

/-- Nonnegativity of unit-volume discrete Ricci flow under `s ≤ 1 / (2 * K)`. -/
theorem discreteFlowStep_nonneg_of_le_div [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {w : DigraphEdge D → ℝ} (hw : ∀ e : DigraphEdge D, 0 < w e)
    (hsum : ∑ e : DigraphEdge D, w e = 1) {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] {s : ℝ} (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / (2 * curvatureLipBound D d)) (e : DigraphEdge D) :
    0 ≤ discreteFlowStep D β d s w e := by
  rw [← sigmaDiscreteFlowStep_one]
  exact sigmaDiscreteFlowStep_nonneg_of_le_div D hD hloop hw hsum hβ d hs_pos hs_le e

/-- **Strict positivity of `σ`-volume discrete Ricci flow**: when `0 < s` and `2 * K * s < 1`,
every edge weight remains strictly positive after one step. -/
theorem sigmaDiscreteFlowStep_pos [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {σ : ℝ} {w : DigraphEdge D → ℝ} (hw : ∀ e : DigraphEdge D, 0 < w e)
    (hsum : ∑ e : DigraphEdge D, w e = σ) {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] {s : ℝ} (hs_pos : 0 < s)
    (hs_lt : 2 * curvatureLipBound D d * s < 1) (e : DigraphEdge D) :
    0 < sigmaDiscreteFlowStep D σ β d s w e := by
  have hdev := edgeCurvature_sub_sigmaAvgCurvature_le D hD hloop hw hsum hβ d e
  have hmul : s * (edgeCurvature D β d w e - sigmaAvgCurvature D β d σ w) ≤
      2 * curvatureLipBound D d * s :=
    (mul_le_mul_of_nonneg_left hdev hs_pos.le).trans_eq (by ring)
  exact (sigmaDiscreteFlowStep_pos_iff D σ β d s (hw e)).2 (by linarith)

/-- Strict positivity of `σ`-volume discrete Ricci flow under `s < 1 / (2 * K)`. -/
theorem sigmaDiscreteFlowStep_pos_of_lt_div [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {σ : ℝ} {w : DigraphEdge D → ℝ} (hw : ∀ e : DigraphEdge D, 0 < w e)
    (hsum : ∑ e : DigraphEdge D, w e = σ) {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] {s : ℝ} (hs_pos : 0 < s)
    (hs_lt : s < 1 / (2 * curvatureLipBound D d)) (e : DigraphEdge D) :
    0 < sigmaDiscreteFlowStep D σ β d s w e := by
  have hK_pos : 0 < curvatureLipBound D d := curvatureLipBound_pos D hD hloop d
  exact sigmaDiscreteFlowStep_pos D hD hloop hw hsum hβ d hs_pos
    (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).1 hs_lt) e

/-- Strict positivity of `σ`-volume discrete Ricci flow when `κ_e - κ̄_σ ≤ 0` (for any `s > 0`).
-/
theorem sigmaDiscreteFlowStep_pos_of_sub_nonpos (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) {s : ℝ}
    (hs_pos : 0 < s) {w : DigraphEdge D → ℝ} {e : DigraphEdge D} (hwe : 0 < w e)
    (hnonpos : edgeCurvature D β d w e - sigmaAvgCurvature D β d σ w ≤ 0) :
    0 < sigmaDiscreteFlowStep D σ β d s w e := by
  have hmul := mul_nonpos_of_nonneg_of_nonpos hs_pos.le hnonpos
  exact (sigmaDiscreteFlowStep_pos_iff D σ β d s hwe).2 (by linarith)

/-- Strict positivity of unit-volume discrete Ricci flow when `κ_e - κ̄ ≤ 0` (for any `s > 0`). -/
theorem discreteFlowStep_pos_of_sub_nonpos (β : V → ℝ) (d : V → V → ℝ) {s : ℝ}
    (hs_pos : 0 < s) {w : DigraphEdge D → ℝ} {e : DigraphEdge D} (hwe : 0 < w e)
    (hnonpos : edgeCurvature D β d w e - avgCurvature D β d w ≤ 0) :
    0 < discreteFlowStep D β d s w e := by
  rw [← sigmaDiscreteFlowStep_one]
  exact sigmaDiscreteFlowStep_pos_of_sub_nonpos D 1 β d hs_pos hwe
    (by simpa only [sigmaAvgCurvature_one] using hnonpos)

/-- **Strict positivity of unit-volume discrete Ricci flow**: when `0 < s` and `2 * K * s < 1`,
every edge weight remains strictly positive after one step. -/
theorem discreteFlowStep_pos [Nontrivial V] (hD : D.IsStronglyConnected) (hloop : D.IsLoopless)
    {w : DigraphEdge D → ℝ} (hw : ∀ e : DigraphEdge D, 0 < w e)
    (hsum : ∑ e : DigraphEdge D, w e = 1) {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] {s : ℝ} (hs_pos : 0 < s)
    (hs_lt : 2 * curvatureLipBound D d * s < 1) (e : DigraphEdge D) :
    0 < discreteFlowStep D β d s w e := by
  rw [← sigmaDiscreteFlowStep_one]
  exact sigmaDiscreteFlowStep_pos D hD hloop hw hsum hβ d hs_pos hs_lt e

/-- Strict positivity of unit-volume discrete Ricci flow under `s < 1 / (2 * K)`. -/
theorem discreteFlowStep_pos_of_lt_div [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {w : DigraphEdge D → ℝ} (hw : ∀ e : DigraphEdge D, 0 < w e)
    (hsum : ∑ e : DigraphEdge D, w e = 1) {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] {s : ℝ} (hs_pos : 0 < s)
    (hs_lt : s < 1 / (2 * curvatureLipBound D d)) (e : DigraphEdge D) :
    0 < discreteFlowStep D β d s w e := by
  rw [← sigmaDiscreteFlowStep_one]
  exact sigmaDiscreteFlowStep_pos_of_lt_div D hD hloop hw hsum hβ d hs_pos hs_lt e

/-- **Volume preservation for `σ`-volume discrete Ricci flow**: if `∑ e, w e = σ` (`σ ≠ 0`),
then `∑ e, sigmaDiscreteFlowStep D σ β d s w e = σ`. -/
theorem sum_sigmaDiscreteFlowStep_eq_sigma (σ : ℝ) (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w : DigraphEdge D → ℝ) (hsum : ∑ e : DigraphEdge D, w e = σ) (hσ : σ ≠ 0) :
    ∑ e : DigraphEdge D, sigmaDiscreteFlowStep D σ β d s w e = σ := by
  have hterm : ∀ e : DigraphEdge D, sigmaDiscreteFlowStep D σ β d s w e =
      w e - s * (edgeCurvature D β d w e * w e) +
        (s * sigmaAvgCurvature D β d σ w) * w e := fun e ↦ by
    rw [sigmaDiscreteFlowStep_def]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  rw [sigmaAvgCurvature_def, avgCurvature_def]; field_simp; ring

/-- **Volume preservation for unit-volume discrete Ricci flow**: if `∑ e, w e = 1`, then
`∑ e, discreteFlowStep D β d s w e = 1`. -/
theorem sum_discreteFlowStep_eq_one (β : V → ℝ) (d : V → V → ℝ) (s : ℝ)
    (w : DigraphEdge D → ℝ) (hsum : ∑ e : DigraphEdge D, w e = 1) :
    ∑ e : DigraphEdge D, discreteFlowStep D β d s w e = 1 := by
  simp_rw [← sigmaDiscreteFlowStep_one]
  exact sum_sigmaDiscreteFlowStep_eq_sigma D 1 β d s w hsum one_ne_zero

/-- **Global positivity and volume conservation for `σ`-volume discrete Ricci flow**:
when `0 < s` and `2 * K * s < 1`, for every discrete time `t : ℕ`, all edge weights `w^t e`
remain strictly positive and their total sum equals `σ`. -/
theorem sigmaDiscreteFlowIter_pos_and_sum_eq_sigma [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {σ : ℝ} {w₀ : DigraphEdge D → ℝ}
    (hw₀ : ∀ e : DigraphEdge D, 0 < w₀ e) (hsum₀ : ∑ e : DigraphEdge D, w₀ e = σ)
    {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) (d : V → V → ℝ) [IsDirectedMetric d]
    {s : ℝ} (hs_pos : 0 < s) (hs_lt : 2 * curvatureLipBound D d * s < 1) (t : ℕ) :
    (∀ e : DigraphEdge D, 0 < sigmaDiscreteFlowIter D σ β d s w₀ t e) ∧
      ∑ e : DigraphEdge D, sigmaDiscreteFlowIter D σ β d s w₀ t e = σ := by
  have hσ_ne : σ ≠ 0 := by
    rw [← hsum₀]; exact (Finset.sum_pos (fun e _ ↦ hw₀ e) (univ_digraphEdge_nonempty D hD)).ne'
  induction t with
  | zero => exact ⟨hw₀, hsum₀⟩
  | succ t ih =>
    rw [sigmaDiscreteFlowIter_succ]
    exact ⟨sigmaDiscreteFlowStep_pos D hD hloop ih.1 ih.2 hβ d hs_pos hs_lt,
      sum_sigmaDiscreteFlowStep_eq_sigma D σ β d s _ ih.2 hσ_ne⟩

/-- Global positivity and volume conservation for `σ`-volume discrete Ricci flow under
`s < 1 / (2 * K)`. -/
theorem sigmaDiscreteFlowIter_pos_and_sum_eq_sigma_of_lt_div [Nontrivial V]
    (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) {σ : ℝ} {w₀ : DigraphEdge D → ℝ}
    (hw₀ : ∀ e : DigraphEdge D, 0 < w₀ e) (hsum₀ : ∑ e : DigraphEdge D, w₀ e = σ)
    {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) (d : V → V → ℝ) [IsDirectedMetric d]
    {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 1 / (2 * curvatureLipBound D d)) (t : ℕ) :
    (∀ e : DigraphEdge D, 0 < sigmaDiscreteFlowIter D σ β d s w₀ t e) ∧
      ∑ e : DigraphEdge D, sigmaDiscreteFlowIter D σ β d s w₀ t e = σ := by
  have hK_pos : 0 < curvatureLipBound D d := curvatureLipBound_pos D hD hloop d
  exact sigmaDiscreteFlowIter_pos_and_sum_eq_sigma D hD hloop hw₀ hsum₀ hβ d hs_pos
    (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).1 hs_lt) t

/-- **Global positivity and volume conservation for unit-volume discrete Ricci flow**:
when `0 < s` and `2 * K * s < 1`, for every discrete time `t : ℕ`, all edge weights `w^t e`
remain strictly positive and their total sum equals `1`. -/
theorem discreteFlowIter_pos_and_sum_eq_one [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {w₀ : DigraphEdge D → ℝ} (hw₀ : ∀ e : DigraphEdge D, 0 < w₀ e)
    (hsum₀ : ∑ e : DigraphEdge D, w₀ e = 1) {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] {s : ℝ} (hs_pos : 0 < s)
    (hs_lt : 2 * curvatureLipBound D d * s < 1) (t : ℕ) :
    (∀ e : DigraphEdge D, 0 < discreteFlowIter D β d s w₀ t e) ∧
      ∑ e : DigraphEdge D, discreteFlowIter D β d s w₀ t e = 1 := by
  simp_rw [← sigmaDiscreteFlowIter_one]
  exact sigmaDiscreteFlowIter_pos_and_sum_eq_sigma D hD hloop hw₀ hsum₀ hβ d hs_pos hs_lt t

/-- Global positivity and volume conservation for unit-volume discrete Ricci flow under
`s < 1 / (2 * K)`. -/
theorem discreteFlowIter_pos_and_sum_eq_one_of_lt_div [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {w₀ : DigraphEdge D → ℝ} (hw₀ : ∀ e : DigraphEdge D, 0 < w₀ e)
    (hsum₀ : ∑ e : DigraphEdge D, w₀ e = 1) {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d] {s : ℝ} (hs_pos : 0 < s)
    (hs_lt : s < 1 / (2 * curvatureLipBound D d)) (t : ℕ) :
    (∀ e : DigraphEdge D, 0 < discreteFlowIter D β d s w₀ t e) ∧
      ∑ e : DigraphEdge D, discreteFlowIter D β d s w₀ t e = 1 := by
  simp_rw [← sigmaDiscreteFlowIter_one]
  exact sigmaDiscreteFlowIter_pos_and_sum_eq_sigma_of_lt_div D hD hloop hw₀ hsum₀ hβ d
    hs_pos hs_lt t

/-- Global positivity and volume conservation for the pair-indexed `σ`-volume discrete Ricci flow
trajectory `sigmaDiscreteFlowIterFun`. -/
theorem sigmaDiscreteFlowIterFun_pos_and_sum_eq_sigma [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {σ : ℝ} {w₀ : V → V → ℝ} (hw₀ : ∀ u v, D.Adj u v → 0 < w₀ u v)
    (hsum₀ : ∑ e : DigraphEdge D, w₀ e.1.1 e.1.2 = σ)
    {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) (d : V → V → ℝ) [IsDirectedMetric d]
    {s : ℝ} (hs_pos : 0 < s) (hs_lt : 2 * curvatureLipBound D d * s < 1) (t : ℕ) :
    (∀ u v, D.Adj u v → 0 < sigmaDiscreteFlowIterFun D σ β d s w₀ t u v) ∧
      ∑ e : DigraphEdge D, sigmaDiscreteFlowIterFun D σ β d s w₀ t e.1.1 e.1.2 = σ := by
  have h := sigmaDiscreteFlowIter_pos_and_sum_eq_sigma D hD hloop
    (w₀ := matrixEdgeWeight D w₀)
    (fun e ↦ by rw [matrixEdgeWeight_apply]; exact hw₀ e.1.1 e.1.2 e.2)
    (by simpa only [matrixEdgeWeight_apply] using hsum₀) hβ d hs_pos hs_lt t
  refine ⟨fun u v hadj ↦ ?_, ?_⟩
  · rw [sigmaDiscreteFlowIterFun_def, edgeWeightMatrix_adj D _ hadj]
    exact h.1 ⟨(u, v), hadj⟩
  · exact (Finset.sum_congr rfl fun e _ ↦ by
      rw [sigmaDiscreteFlowIterFun_def, edgeWeightMatrix_adj D _ e.2]; rfl).trans h.2

/-- Global positivity and volume conservation for the pair-indexed unit-volume discrete Ricci flow
trajectory `discreteFlowIterFun`. -/
theorem discreteFlowIterFun_pos_and_sum_eq_one [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {w₀ : V → V → ℝ} (hw₀ : ∀ u v, D.Adj u v → 0 < w₀ u v)
    (hsum₀ : ∑ e : DigraphEdge D, w₀ e.1.1 e.1.2 = 1)
    {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) (d : V → V → ℝ) [IsDirectedMetric d]
    {s : ℝ} (hs_pos : 0 < s) (hs_lt : 2 * curvatureLipBound D d * s < 1) (t : ℕ) :
    (∀ u v, D.Adj u v → 0 < discreteFlowIterFun D β d s w₀ t u v) ∧
      ∑ e : DigraphEdge D, discreteFlowIterFun D β d s w₀ t e.1.1 e.1.2 = 1 := by
  have h := discreteFlowIter_pos_and_sum_eq_one D hD hloop
    (w₀ := matrixEdgeWeight D w₀)
    (fun e ↦ by rw [matrixEdgeWeight_apply]; exact hw₀ e.1.1 e.1.2 e.2)
    (by simpa only [matrixEdgeWeight_apply] using hsum₀) hβ d hs_pos hs_lt t
  refine ⟨fun u v hadj ↦ ?_, ?_⟩
  · rw [discreteFlowIterFun_def, edgeWeightMatrix_adj D _ hadj]
    exact h.1 ⟨(u, v), hadj⟩
  · exact (Finset.sum_congr rfl fun e _ ↦ by
      rw [discreteFlowIterFun_def, edgeWeightMatrix_adj D _ e.2]; rfl).trans h.2

end FlowTheorems

end DiscreteRicciFlow

end Papers.arxiv_2509_19989
