module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bekir Danış, "General contractions in new
   type perturbed metric spaces", arXiv:2505.22681 (v1), https://arxiv.org/abs/2505.22681v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22681.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed Point Theorems for New Type Perturbed Kannan Mappings

Formalizes Section 2 of Bekir Danış, *"General contractions in new type perturbed metric
spaces"* (`arXiv:2505.22681v1`), including the Picard sequence bounds, new type perturbed
Cauchyness, unconditional uniqueness of fixed points, the repaired existence-and-uniqueness
theorem for new type perturbed Kannan mappings under $d$-continuity of $D(\cdot, y)$ (and
$P(\cdot, y)$), and a concrete non-constant-perturbation example on $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2505_22681.IsNewTypePerturbedKannan.picard_dist_succ_bound`: exact-metric
  step bound $d(x_n, x_{n+1}) \le \frac{\beta^n}{c} D(x_0, T x_0)$.
- `Papers.arxiv_2505_22681.IsNewTypePerturbedKannan.picard_dist_add_bound`: geometric-tail
  bound $d(x_n, x_{n+k}) \le \frac{\beta^n}{(1 - \beta) c} D(x_0, T x_0)$.
- `Papers.arxiv_2505_22681.IsNewTypePerturbedKannan.picard_isNewTypePerturbedCauchy`:
  Cauchyness of Picard iterates in $(X, D, P)$.
- `Papers.arxiv_2505_22681.IsNewTypePerturbedKannan.fixedPoint_unique`: unconditional
  uniqueness of fixed points of a new type perturbed Kannan mapping.
- `Papers.arxiv_2505_22681.newTypePerturbedKannan_existsUnique_fixedPoint`: repaired
  Theorem 2.2 assuming continuity of $x \mapsto D(x, y)$ in the exact metric $d$.
- `newTypePerturbedKannan_existsUnique_fixedPoint_of_continuous_perturbation`: corollary when
  $x \mapsto P(x, y)$ is continuous in the exact metric $d$.

## Source correspondence

- `tex.tex` (`arXiv:2505.22681v1`):
  - Section 2, Theorem 2.2 proof step (`tex.tex:120`): `picard_dist_succ_bound`.
  - Section 2, Theorem 2.2 proof step (`tex.tex:124-129`): `picard_dist_add_bound`.
  - Section 2, Theorem 2.2 proof step (`tex.tex:122-132`):
    `picard_isNewTypePerturbedCauchy`, `exists_picard_limit`.
  - Section 2, Theorem 2.2 uniqueness (`tex.tex:146-150`): `fixedPoint_unique`.
  - Section 2, Theorem 2.2 (`tex.tex:103-105`, repaired):
    `newTypePerturbedKannan_existsUnique_fixedPoint`,
    `newTypePerturbedKannan_existsUnique_fixedPoint_of_continuous_perturbation`.

## Formalization Notes

Theorem 2.2 (`tex.tex:103-105`) omits a continuity hypothesis on $D(\cdot, y)$ (or $P(\cdot, y)$)
with respect to the exact metric $d = D / P$; see `README.md#formalization-notes` and
`Papers/arxiv_2505_22681/Errata.lean`.
-/

public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2505_22681

/-! ### Picard Sequence Estimates and Cauchyness (Section 2, Proof of Theorem 2.2) -/

section PicardEstimates

variable {X : Type*} {D P : X → X → ℝ} {α : ℝ} {T : X → X}

/-- Exact-metric step bound (`tex.tex:120`): along a Picard sequence $x_n = T^{[n]} x_0$ of a new
type perturbed Kannan mapping with $P(x, y) \ge c > 0$,
$$d(x_n, x_{n+1}) \le \frac{(\alpha / (1 - \alpha))^n}{c} D(x_0, T x_0).$$ -/
theorem IsNewTypePerturbedKannan.picard_dist_succ_bound
    (h : IsNewTypePerturbedMetric D P) (hT : IsNewTypePerturbedKannan D α T)
    {c : ℝ} (hc : 0 < c) (hP : ∀ u v : X, c ≤ P u v) (x₀ : X) (n : ℕ) :
    h.metricSpace.dist (T^[n] x₀) (T^[n + 1] x₀) ≤
      (α / (1 - α)) ^ n / c * D x₀ (T x₀) := by
  calc h.metricSpace.dist (T^[n] x₀) (T^[n + 1] x₀)
      ≤ D (T^[n] x₀) (T^[n + 1] x₀) / c := h.dist_le_div hc hP _ _
    _ ≤ ((α / (1 - α)) ^ n * D x₀ (T x₀)) / c :=
        div_le_div_of_nonneg_right (hT.iterate_bound x₀ n) hc.le
    _ = (α / (1 - α)) ^ n / c * D x₀ (T x₀) := by ring

/-- Geometric-tail distance bound (`tex.tex:124-129`): for
$\beta = \alpha / (1 - \alpha) \in [0, 1)$ and any $n, k \in \mathbb{N}$,
$$d(x_n, x_{n+k}) \le \frac{\beta^n}{(1 - \beta) c} D(x_0, T x_0).$$ -/
theorem IsNewTypePerturbedKannan.picard_dist_add_bound
    (h : IsNewTypePerturbedMetric D P) (hT : IsNewTypePerturbedKannan D α T)
    {c : ℝ} (hc : 0 < c) (hP : ∀ u v : X, c ≤ P u v) (x₀ : X) (n k : ℕ) :
    h.metricSpace.dist (T^[n] x₀) (T^[n + k] x₀) ≤
      (α / (1 - α)) ^ n / ((1 - α / (1 - α)) * c) * D x₀ (T x₀) := by
  obtain ⟨hα₀, hα₁, _⟩ := isNewTypePerturbedKannan_iff.mp hT
  let m : MetricSpace X := h.metricSpace
  let β : ℝ := α / (1 - α)
  have h1α : 0 < 1 - α := by linarith
  have hβ₀ : 0 ≤ β := div_nonneg hα₀ h1α.le
  have hβ₁ : β < 1 := by
    rw [div_lt_one h1α]
    linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hD₀ : 0 ≤ D x₀ (T x₀) := h.D_nonneg x₀ (T x₀)
  have htri : m.dist (T^[n] x₀) (T^[n + k] x₀) ≤
      ∑ j ∈ range k, m.dist (T^[n + j] x₀) (T^[n + j + 1] x₀) := by
    induction k with
    | zero =>
      simp only [add_zero, range_zero, sum_empty]
      exact (@dist_self X m.toPseudoMetricSpace (T^[n] x₀)).le
    | succ k ih =>
      rw [sum_range_succ, ← add_assoc]
      exact (@dist_triangle X m.toPseudoMetricSpace
        (T^[n] x₀) (T^[n + k] x₀) (T^[n + k + 1] x₀)).trans (add_le_add ih le_rfl)
  have hsum_step : ∑ j ∈ range k, m.dist (T^[n + j] x₀) (T^[n + j + 1] x₀) ≤
      ∑ j ∈ range k, β ^ (n + j) / c * D x₀ (T x₀) := by
    refine sum_le_sum fun j _ ↦ ?_
    exact hT.picard_dist_succ_bound h hc hP x₀ (n + j)
  have hfactor : ∑ j ∈ range k, β ^ (n + j) / c * D x₀ (T x₀) =
      (β ^ n / c * D x₀ (T x₀)) * ∑ j ∈ range k, β ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]
    ring
  have hgeom : ∑ j ∈ range k, β ^ j ≤ 1 / (1 - β) := by
    have hgeom_eq : (∑ j ∈ range k, β ^ j) * (1 - β) = 1 - β ^ k := by
      have hne : β ≠ 1 := hβ₁.ne
      rw [geom_sum_eq hne]
      field_simp [sub_ne_zero.mpr hne]
      ring
    rw [le_div_iff₀ h1β, hgeom_eq]
    linarith [pow_nonneg hβ₀ k]
  calc m.dist (T^[n] x₀) (T^[n + k] x₀)
      ≤ ∑ j ∈ range k, m.dist (T^[n + j] x₀) (T^[n + j + 1] x₀) := htri
    _ ≤ ∑ j ∈ range k, β ^ (n + j) / c * D x₀ (T x₀) := hsum_step
    _ = (β ^ n / c * D x₀ (T x₀)) * ∑ j ∈ range k, β ^ j := hfactor
    _ ≤ (β ^ n / c * D x₀ (T x₀)) * (1 / (1 - β)) :=
        mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg (div_nonneg (pow_nonneg hβ₀ n) hc.le) hD₀)
    _ = β ^ n / ((1 - β) * c) * D x₀ (T x₀) := by
        field_simp [h1β.ne', hc.ne']

/-- Every Picard sequence $x_n = T^{[n]} x_0$ of a new type perturbed Kannan mapping is a new
type perturbed Cauchy sequence in $(X, D, P)$ (`tex.tex:122-132`). -/
theorem IsNewTypePerturbedKannan.picard_isNewTypePerturbedCauchy
    (h : IsNewTypePerturbedMetric D P) (hT : IsNewTypePerturbedKannan D α T) (x₀ : X) :
    IsNewTypePerturbedCauchy h (fun n ↦ T^[n] x₀) := by
  obtain ⟨hα₀, hα₁, _⟩ := isNewTypePerturbedKannan_iff.mp hT
  let m : MetricSpace X := h.metricSpace
  let β : ℝ := α / (1 - α)
  have h1α : 0 < 1 - α := by linarith
  have hβ₀ : 0 ≤ β := div_nonneg hα₀ h1α.le
  have hβ₁ : β < 1 := by
    rw [div_lt_one h1α]
    linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  obtain ⟨c, hc, hP⟩ := h.exists_lower_bound
  have hD₀ : 0 ≤ D x₀ (T x₀) := h.D_nonneg x₀ (T x₀)
  rw [isNewTypePerturbedCauchy_iff, @Metric.cauchySeq_iff X ℕ m.toPseudoMetricSpace]
  intro ε hε
  have htend : Tendsto (fun n : ℕ ↦ β ^ n / ((1 - β) * c) * D x₀ (T x₀)) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ β ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁
    simpa using (hpow.div_const ((1 - β) * c)).mul_const (D x₀ (T x₀))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  wlog hij : i ≤ j generalizing i j
  · rw [@dist_comm X m.toPseudoMetricSpace]
    exact this j hj i hi (le_of_not_ge hij)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hbound := hT.picard_dist_add_bound h hc hP x₀ i k
  have hnonneg : 0 ≤ β ^ i / ((1 - β) * c) * D x₀ (T x₀) :=
    mul_nonneg (div_nonneg (pow_nonneg hβ₀ i) (mul_pos h1β hc).le) hD₀
  have hN_i := hN i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hN_i
  exact hbound.trans_lt hN_i

/-- Existence of a limit $x^* \in X$ in the exact metric for every Picard sequence in a complete
new type perturbed metric space (`\eqref{eq4}`, `tex.tex:132`). -/
theorem IsNewTypePerturbedKannan.exists_picard_limit
    (h : IsNewTypePerturbedMetric D P) (hcomp : IsNewTypePerturbedComplete h)
    (hT : IsNewTypePerturbedKannan D α T) (x₀ : X) :
    ∃ xStar : X, IsNewTypePerturbedConvergent h (fun n ↦ T^[n] x₀) xStar := by
  let m : MetricSpace X := h.metricSpace
  have hcomp' : @CompleteSpace X m.toUniformSpace := (isNewTypePerturbedComplete_iff h).mp hcomp
  have hcauchy : @CauchySeq X ℕ m.toUniformSpace _ (fun n ↦ T^[n] x₀) :=
    (isNewTypePerturbedCauchy_iff h (fun n ↦ T^[n] x₀)).mp (hT.picard_isNewTypePerturbedCauchy h x₀)
  obtain ⟨xStar, hxStar⟩ := @cauchySeq_tendsto_of_complete X ℕ m.toUniformSpace _ hcomp' _ hcauchy
  exact ⟨xStar, (isNewTypePerturbedConvergent_iff h (fun n ↦ T^[n] x₀) xStar).mpr hxStar⟩

/-- Unconditional uniqueness of fixed points (`tex.tex:146-150`): any new type perturbed Kannan
mapping $T$ has at most one fixed point in $(X, D, P)$. -/
theorem IsNewTypePerturbedKannan.fixedPoint_unique
    (h : IsNewTypePerturbedMetric D P) (hT : IsNewTypePerturbedKannan D α T)
    {x y : X} (hx : T x = x) (hy : T y = y) :
    x = y := by
  obtain ⟨_, _, hcontr⟩ := isNewTypePerturbedKannan_iff.mp hT
  have hbound : D x y ≤ α * (D x (T x) + D y (T y)) := by
    simpa [hx, hy] using hcontr x y
  rw [hx, hy, h.D_self x, h.D_self y, add_zero, mul_zero] at hbound
  have hzero : D x y = 0 := le_antisymm hbound (h.D_nonneg x y)
  exact (h.D_eq_zero_iff x y).mp hzero

end PicardEstimates

/-! ### Repaired Fixed Point Theorem for New Type Perturbed Kannan Mappings (Theorem 2.2) -/

section MainTheorem

variable {X : Type*} {D P : X → X → ℝ} {α : ℝ} {T : X → X}

/-- **Theorem 2.2 (repaired)**: if $(X, D, P)$ is a complete new type perturbed metric space,
$T : X \to X$ is a new type perturbed Kannan mapping, and $x \mapsto D(x, y)$ is continuous with
respect to the exact metric $d = D / P$ for every $y \in X$, then $T$ admits a unique fixed point.
(The continuity hypothesis on $D(\cdot, y)$ repairs the implicit limit step
$\lim_{n \to \infty} D(T x_n, T x^*) = D(x^*, T x^*)$ in `tex.tex:138-140`.) -/
theorem newTypePerturbedKannan_existsUnique_fixedPoint
    (h : IsNewTypePerturbedMetric D P) (hcomp : IsNewTypePerturbedComplete h)
    (hT : IsNewTypePerturbedKannan D α T)
    (hDcont : ∀ y : X, @Continuous X ℝ
      h.metricSpace.toUniformSpace.toTopologicalSpace _ (fun x ↦ D x y)) :
    ∃! xStar : X, T xStar = xStar := by
  obtain ⟨hα₀, hα₁, hcontr⟩ := isNewTypePerturbedKannan_iff.mp hT
  obtain ⟨x₀⟩ := h.nonempty
  obtain ⟨xStar, hxStar⟩ := hT.exists_picard_limit h hcomp x₀
  let m : MetricSpace X := h.metricSpace
  have hxStar' : Tendsto (fun n ↦ T^[n] x₀) atTop
      (@nhds X m.toUniformSpace.toTopologicalSpace xStar) :=
    (isNewTypePerturbedConvergent_iff h (fun n ↦ T^[n] x₀) xStar).mp hxStar
  have h1α : 0 < 1 - α := by linarith
  have hβ₀ : 0 ≤ α / (1 - α) := div_nonneg hα₀ h1α.le
  have hβ₁ : α / (1 - α) < 1 := by
    rw [div_lt_one h1α]
    linarith
  have hxStar_succ : Tendsto (fun n ↦ T^[n + 1] x₀) atTop
      (@nhds X m.toUniformSpace.toTopologicalSpace xStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr hxStar'
  have hLHS : Tendsto (fun n ↦ D (T^[n + 1] x₀) (T xStar)) atTop
      (nhds (D xStar (T xStar))) :=
    (hDcont (T xStar)).continuousAt.tendsto.comp hxStar_succ
  have hstep_zero : Tendsto (fun n ↦ D (T^[n] x₀) (T^[n + 1] x₀)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ h.D_nonneg _ _) (fun n ↦ hT.iterate_bound x₀ n)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const (D x₀ (T x₀))
  have hRHS : Tendsto (fun n ↦ α * (D (T^[n] x₀) (T^[n + 1] x₀) + D xStar (T xStar)))
      atTop (nhds (α * D xStar (T xStar))) := by
    have hsum := hstep_zero.add_const (D xStar (T xStar))
    rw [zero_add] at hsum
    exact tendsto_const_nhds.mul hsum
  have hle : D xStar (T xStar) ≤ α * D xStar (T xStar) := by
    refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    have hiter : T^[n + 1] x₀ = T (T^[n] x₀) := Function.iterate_succ_apply' T n x₀
    rw [hiter]
    exact hcontr (T^[n] x₀) xStar
  have hD_zero : D xStar (T xStar) = 0 := by
    have hnonneg : 0 ≤ D xStar (T xStar) := h.D_nonneg xStar (T xStar)
    nlinarith
  have hfix : T xStar = xStar := ((h.D_eq_zero_iff xStar (T xStar)).mp hD_zero).symm
  exact ⟨xStar, hfix, fun y hy ↦ hT.fixedPoint_unique h hy hfix⟩

/-- Corollary of `newTypePerturbedKannan_existsUnique_fixedPoint` when the perturbation function
$x \mapsto P(x, y)$ is continuous with respect to the exact metric $d = D / P$ for every $y \in X$.
-/
theorem newTypePerturbedKannan_existsUnique_fixedPoint_of_continuous_perturbation
    (h : IsNewTypePerturbedMetric D P) (hcomp : IsNewTypePerturbedComplete h)
    (hT : IsNewTypePerturbedKannan D α T)
    (hPcont : ∀ y : X, @Continuous X ℝ
      h.metricSpace.toUniformSpace.toTopologicalSpace _ (fun x ↦ P x y)) :
    ∃! xStar : X, T xStar = xStar := by
  refine newTypePerturbedKannan_existsUnique_fixedPoint h hcomp hT fun y ↦ ?_
  let m : MetricSpace X := h.metricSpace
  have heq : (fun x ↦ D x y) = fun x ↦ P x y * m.dist x y := by
    ext x
    exact h.D_eq_P_mul_dist x y
  rw [heq]
  have hdist_cont : @Continuous X ℝ m.toUniformSpace.toTopologicalSpace _ (fun x ↦ m.dist x y) := by
    rw [@Metric.continuous_iff X ℝ m.toPseudoMetricSpace _]
    intro x ε hε
    refine ⟨ε, hε, fun x' hx' ↦ ?_⟩
    rw [Real.dist_eq]
    exact (@abs_dist_sub_le X m.toPseudoMetricSpace x' x y).trans_lt hx'
  exact (hPcont y).mul hdist_cont

end MainTheorem

/-! ### Genuine Non-Constant-Perturbation Instantiation on ℝ -/

section ConcreteExample

/-- Non-constant perturbation $P(x, y) = 1 + |x| + |y| \ge 1$ on $\mathbb{R}$. -/
noncomputable def examplePerturbation (x y : ℝ) : ℝ :=
  1 + |x| + |y|

/-- Perturbed distance $D(x, y) = (1 + |x| + |y|) |x - y|$ on $\mathbb{R}$. -/
noncomputable def examplePerturbedDist (x y : ℝ) : ℝ :=
  examplePerturbation x y * dist x y

/-- Discontinuous self-map on $\mathbb{R}$: $T(x) = 0$ for $x \le 1$, and $T(x) = 1 / 4$ for
$x > 1$. -/
noncomputable def exampleKannanMap (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else 1 / 4

/-- `examplePerturbedDist` and `examplePerturbation` form a complete new type perturbed metric
space on $\mathbb{R}$ whose perturbation $P(\cdot, y)$ is continuous in the exact metric. -/
theorem example_isCompleteNewTypePerturbedMetric :
    ∃ h : IsNewTypePerturbedMetric examplePerturbedDist examplePerturbation,
      IsNewTypePerturbedComplete h ∧
      (∀ y : ℝ, @Continuous ℝ ℝ
        h.metricSpace.toUniformSpace.toTopologicalSpace _ (fun x ↦ examplePerturbation x y)) := by
  have hP : ∀ x y : ℝ, 1 ≤ examplePerturbation x y := fun x y ↦ by
    unfold examplePerturbation
    linarith [abs_nonneg x, abs_nonneg y]
  let h : IsNewTypePerturbedMetric examplePerturbedDist examplePerturbation :=
    @IsNewTypePerturbedMetric.ofMetricSpace ℝ inferInstance ⟨0⟩ examplePerturbation 1
      zero_lt_one hP
  have hm : h.metricSpace = (inferInstance : MetricSpace ℝ) :=
    @IsNewTypePerturbedMetric.metricSpace_ofMetricSpace ℝ inferInstance ⟨0⟩ examplePerturbation 1
      zero_lt_one hP
  refine ⟨h, ?_, ?_⟩
  · rw [isNewTypePerturbedComplete_iff h, hm]
    infer_instance
  · intro y
    rw [hm]
    unfold examplePerturbation
    exact (continuous_const.add continuous_abs).add continuous_const

/-- `exampleKannanMap` is a new type perturbed Kannan mapping with $\alpha = 1 / 3$ and has a
unique fixed point ($x^* = 0$). -/
theorem exampleKannanMap_existsUnique_fixedPoint :
    IsNewTypePerturbedKannan examplePerturbedDist (1 / 3) exampleKannanMap ∧
      ∃! xStar : ℝ, exampleKannanMap xStar = xStar := by
  have hK : IsNewTypePerturbedKannan examplePerturbedDist (1 / 3) exampleKannanMap := by
    refine isNewTypePerturbedKannan_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
    unfold examplePerturbedDist examplePerturbation exampleKannanMap
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
    split_ifs with hx hy hy
    · simp only [sub_self, abs_zero, mul_zero]
      positivity
    · have hy1 : 1 < y := lt_of_not_ge hy
      have hy0 : 0 ≤ y := by linarith
      have hy14 : 0 ≤ y - 1 / 4 := by linarith
      have hx_nonneg : 0 ≤ (1 + |x| + |0|) * |x - 0| := by positivity
      rw [abs_of_nonneg hy0, abs_of_nonneg hy14]
      have h1 : |0 - (1 / 4 : ℝ)| = 1 / 4 := by norm_num
      have h2 : |(1 / 4 : ℝ)| = 1 / 4 := by norm_num
      rw [h1, h2, abs_zero]
      rw [abs_zero] at hx_nonneg
      nlinarith
    · have hx1 : 1 < x := lt_of_not_ge hx
      have hx0 : 0 ≤ x := by linarith
      have hx14 : 0 ≤ x - 1 / 4 := by linarith
      have hy_nonneg : 0 ≤ (1 + |y| + |0|) * |y - 0| := by positivity
      rw [abs_of_nonneg hx0, abs_of_nonneg hx14]
      have h1 : |(1 / 4 : ℝ) - 0| = 1 / 4 := by norm_num
      have h2 : |(1 / 4 : ℝ)| = 1 / 4 := by norm_num
      rw [h1, h2, abs_zero]
      rw [abs_zero] at hy_nonneg
      nlinarith
    · simp only [sub_self, abs_zero, mul_zero]
      positivity
  obtain ⟨h, hcomp, hPcont⟩ := example_isCompleteNewTypePerturbedMetric
  exact ⟨hK, newTypePerturbedKannan_existsUnique_fixedPoint_of_continuous_perturbation
    h hcomp hK hPcont⟩

end ConcreteExample

end Papers.arxiv_2505_22681
