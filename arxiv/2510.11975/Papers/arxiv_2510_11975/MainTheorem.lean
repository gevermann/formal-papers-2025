module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zouaoui Bekri and Nicola Fabiano, "Fixed Point Theory For Singh-Chatterjea Type Contractive
Mappings", arXiv:2510.11975 (v1, 2025-10-13), https://arxiv.org/abs/2510.11975. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.IteratedContraction

/-!
# Section 3: Main Singh–Chatterjea Fixed-Point Theorem

Formalization of the main Singh–Chatterjea fixed-point theorem from Section 3 of Zouaoui Bekri and
Nicola Fabiano, *Fixed Point Theory For Singh-Chatterjea Type Contractive Mappings*
(`arXiv:2510.11975v1`, `CS-NZ-preprint.tex`, lines 103–172).

Given a nonempty complete metric space $(X, d)$ (making explicit standard metric-space
nonemptiness via `[Nonempty X]`, as used in Step 1) and a self-mapping $T : X \to X$ whose $p$-th
iterate $T^{[p]}$ satisfies the Chatterjea-type cross-distance contraction
$$d(T^{[p]} x, T^{[p]} y) \le \alpha \bigl(d(x, T^{[p]} y) + d(y, T^{[p]} x)\bigr)$$
with $\alpha \in (0, 1/2)$ (or more generally $\alpha \in [0, 1/2)$), $T$ admits a unique fixed
point $x^\ast \in X$, every Picard orbit $T^{[n]} x_0$ converges to $x^\ast$, and the $p$-step
block iterates decay geometrically with ratio $r = \frac{\alpha}{1 - \alpha} \in [0, 1)$. Both the
positive-integer formulation $1 \le p$ (`singhChatterjea_fixedPoint_theorem`, matching Step 8) and
the arbitrary-$p \in \mathbb{N}$ formulation including $p = 0$
(`singhChatterjea_fixedPoint_any_nat`) are provided.

## Main declarations

- `Papers.«arxiv-2510.11975».singhChatterjea_fixedPoint_theorem`: exact statement of the main
  Singh–Chatterjea fixed-point theorem for $1 \le p$ and $\alpha \in (0, 1/2)$ on a nonempty
  complete metric space, yielding a unique fixed point $x^\ast$ of $T$ and full-orbit convergence
  $T^{[n]} x_0 \to x^\ast$ for every $x_0 \in X$.
- `Papers.«arxiv-2510.11975».singhChatterjea_fixedPoint_of_isSinghChatterjeaContraction`:
  bundled-predicate generalization via `IsSinghChatterjeaContraction p α T` ($1 \le p$,
  $0 \le \alpha < 1/2$) identifying the limit with `h.fixedPoint`.
- `Papers.«arxiv-2510.11975».singhChatterjea_fixedPoint_any_nat`: order-unrestricted fixed-point
  and full-orbit convergence theorem for arbitrary $p \in \mathbb{N}$ (including $p = 0$) and
  $0 \le \alpha < 1/2$.
- `Papers.«arxiv-2510.11975».singhChatterjea_step_ratio_lt_one`,
  `Papers.«arxiv-2510.11975».singhChatterjea_iterate_block_rate`: explicit contraction ratio bounds
  $0 \le \frac{\alpha}{1 - \alpha} < 1$ (with strict positivity when $0 < \alpha$) and the
  geometric block-iterate error bound
  $d(T^{[p n]} x_0, x^\ast) \le \bigl(\frac{\alpha}{1 - \alpha}\bigr)^n d(x_0, x^\ast)$.
- `Papers.«arxiv-2510.11975».exists_nontrivial_singhChatterjea_theorem_witness`: non-vacuity
  witness on $\mathbb{R}$ using `singhChatterjeaSepMap` with $p = 2$ and $\alpha = 1/4$,
  demonstrating joint satisfiability of all hypotheses by a discontinuous map that is neither a
  Banach, Kannan, nor Chatterjea contraction.

## Source correspondence

- Source file: `CS-NZ-preprint.tex`
- `\label{sec:main}` (lines 103–106): Section 3 introduction of Singh–Chatterjea contractions.
- Lines 107–113 (main Singh–Chatterjea fixed-point theorem):
  `Papers.«arxiv-2510.11975».singhChatterjea_fixedPoint_theorem`,
  `Papers.«arxiv-2510.11975».singhChatterjea_fixedPoint_of_isSinghChatterjeaContraction`,
  `Papers.«arxiv-2510.11975».singhChatterjea_fixedPoint_any_nat`.
- Lines 115–172 (8-step proof: successive-difference ratio $r = \frac{\alpha}{1 - \alpha}$,
  geometric block rate, unique fixed point of $S = T^p$, transfer to $T$, and full-orbit
  convergence):
  `Papers.«arxiv-2510.11975».singhChatterjea_step_ratio_lt_one`,
  `Papers.«arxiv-2510.11975».singhChatterjea_iterate_block_rate`,
  `Papers.«arxiv-2510.11975».exists_nontrivial_singhChatterjea_theorem_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2510_11975

open Filter Function
open scoped Topology NNReal

/-- For $\alpha \in [0, 1/2)$, the successive-difference contraction ratio
$r = \frac{\alpha}{1 - \alpha}$ satisfies $0 \le r < 1$, and $0 < r$ whenever $0 < \alpha$. -/
theorem singhChatterjea_step_ratio_lt_one {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2) :
    0 ≤ α / (1 - α) ∧ α / (1 - α) < 1 ∧ (0 < α → 0 < α / (1 - α)) := by
  have hden : 0 < 1 - α := by linarith
  exact ⟨div_nonneg hα₀ hden.le, (div_lt_one hden).mpr (by linarith),
    fun hpos ↦ div_pos hpos hden⟩

/-- Geometric convergence rate of the $p$-step block iterates of a Singh–Chatterjea contraction
`h : IsSinghChatterjeaContraction p α T` on a nonempty complete metric space: for every initial
point $x_0 \in X$ and block index $n \in \mathbb{N}$,
$d(T^{[p n]} x_0, x^\ast) \le \bigl(\frac{\alpha}{1 - \alpha}\bigr)^n d(x_0, x^\ast)$,
together with the successive-step contraction bound
$d(T^{[p]} x, T^{[p]} (T^{[p]} x)) \le \frac{\alpha}{1 - \alpha} d(x, T^{[p]} x)$. -/
theorem singhChatterjea_iterate_block_rate {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {p : ℕ} {α : ℝ} {T : X → X} (h : IsSinghChatterjeaContraction p α T) :
    0 ≤ α / (1 - α) ∧ α / (1 - α) < 1 ∧
      (∀ x : X, dist (T^[p] x) (T^[p] (T^[p] x)) ≤ α / (1 - α) * dist x (T^[p] x)) ∧
      ∀ (x₀ : X) (n : ℕ),
        dist (T^[p * n] x₀) h.fixedPoint ≤ (α / (1 - α)) ^ n * dist x₀ h.fixedPoint := by
  have hCh := h.isChatterjeaContraction
  have hα := isChatterjeaContraction_iff.mp hCh
  obtain ⟨hr₀, hr₁, _⟩ := singhChatterjea_step_ratio_lt_one hα.1 hα.2.1
  exact ⟨hr₀, hr₁, hCh.step_dist_le, h.dist_iterate_mul_le_pow_mul⟩

/-- Generalized Singh–Chatterjea fixed-point theorem for a bundled
`IsSinghChatterjeaContraction p α T` ($1 \le p$, $0 \le \alpha < 1/2$) on a nonempty complete
metric space: `h.fixedPoint` is the unique fixed point of $T$, and every Picard orbit
$T^{[n]} x_0$ converges to `h.fixedPoint`. -/
theorem singhChatterjea_fixedPoint_of_isSinghChatterjeaContraction {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {p : ℕ} {α : ℝ} {T : X → X}
    (h : IsSinghChatterjeaContraction p α T) :
    IsFixedPt T h.fixedPoint ∧ (∀ y : X, IsFixedPt T y → y = h.fixedPoint) ∧
      ∀ x₀ : X, Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 h.fixedPoint) :=
  ⟨h.isFixedPt_fixedPoint, fun _ hy ↦ h.eq_fixedPoint_of_isFixedPt hy, h.tendsto_iterate⟩

/-- Singh–Chatterjea fixed-point theorem on a nonempty complete metric space: if there exist
$p \ge 1$ and $\alpha \in (0, 1/2)$ such that
$d(T^{[p]} x, T^{[p]} y) \le \alpha \bigl(d(x, T^{[p]} y) + d(y, T^{[p]} x)\bigr)$ for all
$x, y \in X$, then $T$ admits a unique fixed point $x^\ast \in X$ and for every initial point
$x_0 \in X$ the Picard sequence $(T^{[n]} x_0)_{n \in \mathbb{N}}$ converges to $x^\ast$. -/
theorem singhChatterjea_fixedPoint_theorem {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T : X → X}
    (hT : ∃ (p : ℕ) (α : ℝ), 1 ≤ p ∧ 0 < α ∧ α < 1 / 2 ∧
      ∀ x y : X, dist (T^[p] x) (T^[p] y) ≤ α * (dist x (T^[p] y) + dist y (T^[p] x))) :
    ∃ xStar : X, IsFixedPt T xStar ∧ (∀ y : X, IsFixedPt T y → y = xStar) ∧
      ∀ x₀ : X, Filter.Tendsto (fun n ↦ T^[n] x₀) Filter.atTop (nhds xStar) := by
  obtain ⟨p, α, hp, hα₀, hα₁, hineq⟩ := hT
  have hSC : IsSinghChatterjeaContraction p α T :=
    isSinghChatterjeaContraction_iff.mpr ⟨hp, isChatterjeaContraction_iff.mpr ⟨hα₀.le, hα₁, hineq⟩⟩
  exact ⟨hSC.fixedPoint, singhChatterjea_fixedPoint_of_isSinghChatterjeaContraction hSC⟩

/-- Order-unrestricted Singh–Chatterjea fixed-point theorem for arbitrary $p \in \mathbb{N}$
(including $p = 0$) and $\alpha \in [0, 1/2)$ on a nonempty complete metric space: if
$d(T^{[p]} x, T^{[p]} y) \le \alpha \bigl(d(x, T^{[p]} y) + d(y, T^{[p]} x)\bigr)$ for all
$x, y \in X$, then $T$ admits a unique fixed point $x^\ast \in X$ and every Picard orbit
$T^{[n]} x_0$ converges to $x^\ast$. -/
theorem singhChatterjea_fixedPoint_any_nat {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T : X → X} (p : ℕ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2)
    (hT : ∀ x y : X, dist (T^[p] x) (T^[p] y) ≤ α * (dist x (T^[p] y) + dist y (T^[p] x))) :
    ∃ xStar : X, IsFixedPt T xStar ∧ (∀ y : X, IsFixedPt T y → y = xStar) ∧
      ∀ x₀ : X, Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 xStar) := by
  have hCh : IsChatterjeaContraction α (T^[p]) :=
    isChatterjeaContraction_iff.mpr ⟨hα₀, hα₁, hT⟩
  have hfix : IsFixedPt T hCh.fixedPoint :=
    isFixedPt_of_isFixedPt_iterate_unique hCh.isFixedPt_fixedPoint
      fun _ hy ↦ hCh.eq_fixedPoint_of_isFixedPt hy
  exact ⟨hCh.fixedPoint, hfix, fun _ hy ↦ hCh.eq_fixedPoint_of_isFixedPt (hy.iterate p),
    tendsto_iterate_of_isChatterjeaContraction_iterate hCh⟩

/-- Non-vacuity witness for `singhChatterjea_fixedPoint_theorem`: on the nontrivial complete metric
space $\mathbb{R}$, the discontinuous map `singhChatterjeaSepMap` satisfies all hypotheses of
`singhChatterjea_fixedPoint_theorem` with $p = 2$ and $\alpha = 1/4$, while failing continuity as
well as the Banach, Kannan, and Chatterjea contraction conditions of order $1$. -/
theorem exists_nontrivial_singhChatterjea_theorem_witness :
    ∃ (X : Type) (m : MetricSpace X) (_ : @CompleteSpace X m.toUniformSpace) (_ : Nonempty X)
      (T : X → X),
      Nontrivial X ∧
      ¬ Continuous[m.toUniformSpace.toTopologicalSpace, m.toUniformSpace.toTopologicalSpace] T ∧
      (∀ K : ℝ≥0, ¬ @ContractingWith X m.toEMetricSpace K T) ∧
      (∀ a : ℝ, ¬ @IsKannanContraction X m.toPseudoMetricSpace a T) ∧
      (∀ b : ℝ, ¬ @IsChatterjeaContraction X m.toPseudoMetricSpace b T) ∧
      ∃ (p : ℕ) (α : ℝ), 1 ≤ p ∧ 0 < α ∧ α < 1 / 2 ∧
        ∀ x y : X, m.dist (T^[p] x) (T^[p] y) ≤
          α * (m.dist x (T^[p] y) + m.dist y (T^[p] x)) := by
  have hSC := isSinghChatterjeaContraction_singhChatterjeaSepMap (b := 1 / 4)
    (by norm_num) (by norm_num)
  have hCh := isChatterjeaContraction_iff.mp hSC.isChatterjeaContraction
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, singhChatterjeaSepMap, inferInstance,
    not_continuous_singhChatterjeaSepMap, not_contractingWith_singhChatterjeaSepMap,
    not_isKannanContraction_singhChatterjeaSepMap,
    not_isChatterjeaContraction_singhChatterjeaSepMap,
    2, 1 / 4, hSC.pos_order, by norm_num, hCh.2.1, hCh.2.2⟩

end Papers.arxiv_2510_11975
