module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-fan Wang, Yu Tu, Kai Zhang, Dai Zhou,
   Onur Bilgen, "An adaptive switch strategy for acquisition functions in Bayesian optimization
   of wind farm layout", arXiv:2502.10778 (v1), https://arxiv.org/abs/2502.10778v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10778.KrigingSampling
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constraint Penalty Formulation and Ackley Benchmark Functions

This module formalizes under standard Lean axioms the multiplicative penalty formulation for
constrained maximization and the general and standard $d$-dimensional Ackley benchmark test
functions from Wang, Tu, Zhang, Zhou, and Bilgen, `arXiv:2502.10778v1`:

1. **Multiplicative constraint penalty (`penalizedObj`, `IsAdmissiblePenalty`)**: pointwise
   reduction off $D$ for positive objectives, constrained-vs-unconstrained global maximum
   equivalence under strict domination (`sSup`, global upper bound, and indicator zero-penalty),
   and a negative-objective sign warning and counterexample showing why positivity (e.g. AEP) is
   needed.
2. **General and standard Ackley functions (`ackleyGen`, `ackley`, `ackley4D`, `ackley10D`,
   `ackleyDomain`)**: constants $a = 20$, $b = 1/5$, $c = 2\pi$ on $[-32.768, 32.768]^d$,
   nonnegativity, upper bound $a + e$, unique global minimum at $0$ for $d \ge 1$, symmetries, and
   integer-diagonal evaluations.
3. **Multimodality (`exists_strict_localMin_ackley_near_one`, `exists_orthant_localMin_ackley`)**:
   first-derivative barrier proof that for every $d \ge 1$, `ackley d` admits a strict positive
   local minimum in $(5/6, 7/6)^d \subseteq (2/3, 4/3)^d \subseteq [-32.768, 32.768]^d$, yielding
   $2^d$ distinct local minima across orthants (specialized to `ackley4D` and `ackley10D`).

## Main declarations

* Penalty: `penalizedObj`, `IsAdmissiblePenalty`, `penalizedObj_eq_of_mem`,
  `penalizedObj_lt_of_not_mem`, `isMaxOn_penalizedObj_of_isMaxOn`,
  `isMaxOn_penalizedObj_univ_iff`, `isMaxOn_penalizedObj_univ_iff_of_sSup_lt`,
  `isMaxOn_penalizedObj_univ_iff_of_global_upper`, `isMaxOn_penalizedObj_indicator_iff`,
  `iSup_penalizedObj_indicator_eq_sSup`, `obj_lt_penalizedObj_of_neg`.
* Ackley: `ackleyGen`, `ackleyA`, `ackleyB`, `ackleyC`, `ackleyBound`, `ackley`, `ackley4D`,
  `ackley10D`, `ackleyDomain`, `ackleyGen_zero`, `ackleyGen_nonneg`, `ackleyGen_eq_zero_iff`,
  `ackley_eq_zero_iff`, `ackleyGen_le`, `ackleyGen_neg`, `ackleyGen_comp_perm`,
  `zero_mem_ackleyDomain`, `isMinOn_ackley_zero`, `compact_ackleyDomain`.
* Multimodality: `exists_strict_localMin_ackley_near_one_tight`,
  `exists_strict_localMin_ackley_near_one`, `exists_strict_localMin_ackley4D`,
  `exists_strict_localMin_ackley10D`, `exists_orthant_localMin_ackley`.

## Source correspondence

* `\label{sec:penalty}` (`main.tex` lines 329–338): `penalizedObj`, `IsAdmissiblePenalty`,
  `penalizedObj_eq_of_mem`, `penalizedObj_lt_of_not_mem`, `isMaxOn_penalizedObj_of_isMaxOn`,
  `isMaxOn_penalizedObj_univ_iff`, `isMaxOn_penalizedObj_univ_iff_of_sSup_lt`,
  `isMaxOn_penalizedObj_univ_iff_of_global_upper`, `isMaxOn_penalizedObj_indicator_iff`,
  `obj_lt_penalizedObj_of_neg`.
* `\label{sec:experiments}` (`main.tex` lines 395–438): `ackleyGen`, `ackleyA`, `ackleyB`,
  `ackleyC`, `ackleyBound`, `ackley`, `ackley4D`, `ackley10D`, `ackleyDomain`, `ackleyGen_zero`,
  `ackleyGen_nonneg`, `ackleyGen_eq_zero_iff`, `ackley_eq_zero_iff`, `ackleyGen_le`,
  `ackleyGen_neg`, `ackleyGen_comp_perm`, `zero_mem_ackleyDomain`, `isMinOn_ackley_zero`,
  `compact_ackleyDomain`, `exists_strict_localMin_ackley_near_one`,
  `exists_strict_localMin_ackley4D`, `exists_strict_localMin_ackley10D`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2502_10778

/-! ### Multiplicative constraint penalty formulation -/

section ConstraintPenalty

/-- Multiplicatively penalized objective $\lambda(x) \cdot \mathrm{obj}(x)$. -/
def penalizedObj {α : Type*} (obj penalty : α → ℝ) (x : α) : ℝ := penalty x * obj x

lemma penalizedObj_def {α : Type*} (obj penalty : α → ℝ) (x : α) :
    penalizedObj obj penalty x = penalty x * obj x := rfl

@[simp, grind =] theorem penalizedObj_apply {α : Type*} (obj penalty : α → ℝ) (x : α) :
    penalizedObj obj penalty x = penalty x * obj x := rfl

/-- Admissibility condition for a multiplicative constraint penalty relative to feasible set $D$:
$\lambda(x) = 1$ on $D$ and $\lambda(x) < 1$ outside $D$. -/
def IsAdmissiblePenalty {α : Type*} (D : Set α) (penalty : α → ℝ) : Prop :=
  (∀ x ∈ D, penalty x = 1) ∧ (∀ x ∉ D, penalty x < 1)

lemma isAdmissiblePenalty_def {α : Type*} (D : Set α) (penalty : α → ℝ) :
    IsAdmissiblePenalty D penalty = ((∀ x ∈ D, penalty x = 1) ∧ (∀ x ∉ D, penalty x < 1)) := rfl

@[grind =] theorem isAdmissiblePenalty_iff {α : Type*} {D : Set α} {penalty : α → ℝ} :
    IsAdmissiblePenalty D penalty ↔
      (∀ x ∈ D, penalty x = 1) ∧ (∀ x ∉ D, penalty x < 1) := Iff.rfl

theorem IsAdmissiblePenalty.eq_one_of_mem {α : Type*} {D : Set α} {penalty : α → ℝ}
    (hpen : IsAdmissiblePenalty D penalty) {x : α} (hx : x ∈ D) : penalty x = 1 := hpen.1 x hx

theorem IsAdmissiblePenalty.lt_one_of_not_mem {α : Type*} {D : Set α} {penalty : α → ℝ}
    (hpen : IsAdmissiblePenalty D penalty) {x : α} (hx : x ∉ D) : penalty x < 1 := hpen.2 x hx

/-- On feasible points $x \in D$, an admissible penalized objective agrees with `obj`. -/
theorem penalizedObj_eq_of_mem {α : Type*} {D : Set α} {obj penalty : α → ℝ}
    (hpen : IsAdmissiblePenalty D penalty) {x : α} (hx : x ∈ D) :
    penalizedObj obj penalty x = obj x := by
  rw [penalizedObj_def, hpen.eq_one_of_mem hx, one_mul]

/-- If $0 < \mathrm{obj}(x)$ and $\lambda(x) < 1$, the penalized objective strictly reduces
$\mathrm{obj}(x)$. -/
theorem penalizedObj_lt_of_lt_one {α : Type*} {obj penalty : α → ℝ} {x : α}
    (hobj : 0 < obj x) (hlam : penalty x < 1) : penalizedObj obj penalty x < obj x :=
  mul_lt_of_lt_one_left hobj hlam

/-- Outside $D$, any strictly positive objective is strictly reduced by an admissible penalty
factor $\lambda(x) < 1$. -/
theorem penalizedObj_lt_of_not_mem {α : Type*} {D : Set α} {obj penalty : α → ℝ}
    (hpen : IsAdmissiblePenalty D penalty) {x : α} (hx : x ∉ D) (hobj : 0 < obj x) :
    penalizedObj obj penalty x < obj x :=
  penalizedObj_lt_of_lt_one hobj (hpen.lt_one_of_not_mem hx)

/-- Outside $D$, any nonnegative objective satisfies `penalizedObj obj penalty x ≤ obj x` under an
admissible penalty. -/
theorem penalizedObj_le_of_not_mem {α : Type*} {D : Set α} {obj penalty : α → ℝ}
    (hpen : IsAdmissiblePenalty D penalty) {x : α} (hx : x ∉ D) (hobj : 0 ≤ obj x) :
    penalizedObj obj penalty x ≤ obj x :=
  mul_le_of_le_one_left hobj (hpen.lt_one_of_not_mem hx).le

/-- Everywhere on $\alpha$, if `0 ≤ obj x` and `penalty` is admissible on $D$, then
`penalizedObj obj penalty x ≤ obj x`. -/
theorem penalizedObj_le_obj_of_nonneg {α : Type*} {D : Set α} {obj penalty : α → ℝ}
    (hpen : IsAdmissiblePenalty D penalty) {x : α} (hobj : 0 ≤ obj x) :
    penalizedObj obj penalty x ≤ obj x := by
  by_cases hx : x ∈ D
  · exact (penalizedObj_eq_of_mem hpen hx).le
  · exact penalizedObj_le_of_not_mem hpen hx hobj

/-- Forward global-maximum preservation: if $x_0 \in D$ maximizes `obj` over $D$, `penalty` is
admissible on $D$, and the penalized objective outside $D$ never exceeds `obj x₀`, then $x_0$
maximizes `penalizedObj obj penalty` over `Set.univ`. -/
theorem isMaxOn_penalizedObj_of_isMaxOn {α : Type*} {D : Set α} {obj penalty : α → ℝ}
    (hpen : IsAdmissiblePenalty D penalty) {x₀ : α} (hx₀ : x₀ ∈ D) (hmax : IsMaxOn obj D x₀)
    (hoff : ∀ x ∉ D, penalizedObj obj penalty x ≤ obj x₀) :
    IsMaxOn (penalizedObj obj penalty) Set.univ x₀ := by
  rw [isMaxOn_iff]; intro x _; rw [penalizedObj_eq_of_mem hpen hx₀]
  by_cases hx : x ∈ D
  · rw [penalizedObj_eq_of_mem hpen hx]; exact isMaxOn_iff.mp hmax x hx
  · exact hoff x hx

/-- Converse optimality recovery: if `penalty` is admissible on $D$ and every infeasible point has
its penalized objective strictly beaten by some feasible point, then every global maximizer of
`penalizedObj obj penalty` over `Set.univ` lies in $D$ and maximizes `obj` over $D$. -/
theorem isMaxOn_of_isMaxOn_penalizedObj_of_exists_gt {α : Type*} {D : Set α} {obj penalty : α → ℝ}
    (hpen : IsAdmissiblePenalty D penalty)
    (hdom : ∀ x ∉ D, ∃ y ∈ D, penalizedObj obj penalty x < obj y) {xStar : α}
    (hmax : IsMaxOn (penalizedObj obj penalty) Set.univ xStar) :
    xStar ∈ D ∧ IsMaxOn obj D xStar := by
  have hxStar : xStar ∈ D := by
    by_contra hnot
    obtain ⟨y, hyD, hy⟩ := hdom xStar hnot
    have hle := isMaxOn_iff.mp hmax y (Set.mem_univ y)
    rw [penalizedObj_eq_of_mem hpen hyD] at hle; linarith
  refine ⟨hxStar, isMaxOn_iff.mpr fun y hyD ↦ ?_⟩
  have hle := isMaxOn_iff.mp hmax y (Set.mem_univ y)
  rwa [penalizedObj_eq_of_mem hpen hyD, penalizedObj_eq_of_mem hpen hxStar] at hle

/-- Exact equivalence between unconstrained maximization of `penalizedObj obj penalty` and
constrained maximization of `obj` on $D$ whenever `penalty` is admissible on $D$ and every
infeasible point is strictly dominated by some feasible objective value. -/
theorem isMaxOn_penalizedObj_univ_iff {α : Type*} {D : Set α} {obj penalty : α → ℝ}
    (hpen : IsAdmissiblePenalty D penalty)
    (hdom : ∀ x ∉ D, ∃ y ∈ D, penalizedObj obj penalty x < obj y) {x₀ : α} :
    IsMaxOn (penalizedObj obj penalty) Set.univ x₀ ↔ x₀ ∈ D ∧ IsMaxOn obj D x₀ := by
  refine ⟨isMaxOn_of_isMaxOn_penalizedObj_of_exists_gt hpen hdom, fun ⟨hx₀, hmax⟩ ↦ ?_⟩
  refine isMaxOn_penalizedObj_of_isMaxOn hpen hx₀ hmax fun x hx ↦ ?_
  obtain ⟨y, hyD, hy⟩ := hdom x hx
  exact hy.le.trans (isMaxOn_iff.mp hmax y hyD)

/-- Exact equivalence between unconstrained penalized maximization and constrained maximization over
$D$ under a strict `sSup (obj '' D)` penalty bound off $D$. -/
theorem isMaxOn_penalizedObj_univ_iff_of_sSup_lt {α : Type*} {D : Set α}
    {obj penalty : α → ℝ} (hD : D.Nonempty) (hpen : IsAdmissiblePenalty D penalty)
    (hsSup : ∀ x ∉ D, penalizedObj obj penalty x < sSup (obj '' D)) {x₀ : α} :
    IsMaxOn (penalizedObj obj penalty) Set.univ x₀ ↔ x₀ ∈ D ∧ IsMaxOn obj D x₀ :=
  isMaxOn_penalizedObj_univ_iff hpen fun x hx ↦ by
    obtain ⟨_, ⟨y, hyD, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (hD.image obj) (hsSup x hx)
    exact ⟨y, hyD, hr⟩

/-- Converse recovery from a strict `sSup` penalty bound: if $D$ is nonempty, `penalty` is
admissible on $D$, and `penalizedObj obj penalty x < sSup (obj '' D)` for all $x \notin D$, then
any unconstrained maximizer `xStar` lies in $D$ and maximizes `obj` over $D$. -/
theorem isMaxOn_of_isMaxOn_penalizedObj_of_sSup_lt {α : Type*} {D : Set α}
    {obj penalty : α → ℝ} (hD : D.Nonempty) (hpen : IsAdmissiblePenalty D penalty)
    (hsSup : ∀ x ∉ D, penalizedObj obj penalty x < sSup (obj '' D)) {xStar : α}
    (hmax : IsMaxOn (penalizedObj obj penalty) Set.univ xStar) :
    xStar ∈ D ∧ IsMaxOn obj D xStar :=
  (isMaxOn_penalizedObj_univ_iff_of_sSup_lt hD hpen hsSup).mp hmax

/-- Converse feasibility and optimality for an unconstrained maximizer `xStar` when `0 < obj xStar`
and `obj xStar ≤ sSup (obj '' D)`: under `IsAdmissiblePenalty D penalty`, `xStar` belongs to $D$
and maximizes `obj` over $D$. -/
theorem mem_and_isMaxOn_of_isMaxOn_penalizedObj_of_pos {α : Type*} {D : Set α}
    {obj penalty : α → ℝ} (hD : D.Nonempty) (hpen : IsAdmissiblePenalty D penalty) {xStar : α}
    (hmax : IsMaxOn (penalizedObj obj penalty) Set.univ xStar) (hobj_pos : 0 < obj xStar)
    (hle_sup : obj xStar ≤ sSup (obj '' D)) : xStar ∈ D ∧ IsMaxOn obj D xStar := by
  have hxStar : xStar ∈ D := by
    by_contra hnot
    have hlt_sup := (penalizedObj_lt_of_not_mem hpen hnot hobj_pos).trans_le hle_sup
    obtain ⟨_, ⟨y, hyD, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (hD.image obj) hlt_sup
    have hle := isMaxOn_iff.mp hmax y (Set.mem_univ y)
    rw [penalizedObj_eq_of_mem hpen hyD] at hle; linarith
  refine ⟨hxStar, isMaxOn_iff.mpr fun y hyD ↦ ?_⟩
  have hle := isMaxOn_iff.mp hmax y (Set.mem_univ y)
  rwa [penalizedObj_eq_of_mem hpen hyD, penalizedObj_eq_of_mem hpen hxStar] at hle

/-- Unconstrained maximizer recovery when `0 < sSup (obj '' D)`, `penalty` is admissible and
nonnegative off $D$, and infeasible objectives never exceed `sSup (obj '' D)`. -/
theorem mem_and_isMaxOn_of_isMaxOn_penalizedObj_of_sSup_pos {α : Type*} {D : Set α}
    {obj penalty : α → ℝ} (hD : D.Nonempty) (hpen : IsAdmissiblePenalty D penalty)
    (hsup_pos : 0 < sSup (obj '' D)) (hoff_nonneg : ∀ x ∉ D, 0 ≤ penalty x)
    (hoff_le : ∀ x ∉ D, obj x ≤ sSup (obj '' D)) {xStar : α}
    (hmax : IsMaxOn (penalizedObj obj penalty) Set.univ xStar) :
    xStar ∈ D ∧ IsMaxOn obj D xStar := by
  refine isMaxOn_of_isMaxOn_penalizedObj_of_sSup_lt hD hpen (fun x hx ↦ ?_) hmax
  rcases le_or_gt (obj x) 0 with hle0 | hpos
  · exact (mul_nonpos_of_nonneg_of_nonpos (hoff_nonneg x hx) hle0).trans_lt hsup_pos
  · exact (penalizedObj_lt_of_not_mem hpen hx hpos).trans_le (hoff_le x hx)

/-- Global upper-bound penalty criterion: if `obj x ≤ M` globally with $0 < M$, some feasible point
$y_0 \in D$ attains $0 < M_{\mathrm{feas}} \le \mathrm{obj}(y_0)$, `penalty` is admissible on $D$,
and $0 \le \lambda(x) < M_{\mathrm{feas}} / M$ for all $x \notin D$, then unconstrained maximization
of `penalizedObj obj penalty` is equivalent to constrained maximization of `obj` over $D$. -/
theorem isMaxOn_penalizedObj_univ_iff_of_global_upper {α : Type*} {D : Set α}
    {obj penalty : α → ℝ} {M M_feas : ℝ} (hM_pos : 0 < M) (hM_feas_pos : 0 < M_feas)
    (hobj_le : ∀ x, obj x ≤ M) {y₀ : α} (hy₀ : y₀ ∈ D) (hy₀_ge : M_feas ≤ obj y₀)
    (hpen : IsAdmissiblePenalty D penalty)
    (hoff : ∀ x ∉ D, 0 ≤ penalty x ∧ penalty x < M_feas / M) {x₀ : α} :
    IsMaxOn (penalizedObj obj penalty) Set.univ x₀ ↔ x₀ ∈ D ∧ IsMaxOn obj D x₀ := by
  refine isMaxOn_penalizedObj_univ_iff hpen fun x hx ↦ ⟨y₀, hy₀, ?_⟩
  obtain ⟨hnonneg, hlt⟩ := hoff x hx
  rw [penalizedObj_def]
  rcases le_or_gt (obj x) 0 with hle0 | hpos
  · exact (mul_nonpos_of_nonneg_of_nonpos hnonneg hle0).trans_lt (lt_of_lt_of_le hM_feas_pos hy₀_ge)
  · have hmul_le := mul_le_mul_of_nonneg_left (hobj_le x) hnonneg
    have hmul_lt := mul_lt_mul_of_pos_right hlt hM_pos
    rw [div_mul_cancel₀ _ hM_pos.ne'] at hmul_lt; linarith

/-- The feasible-set indicator `D.indicator (fun _ ↦ 1)` is an admissible penalty on $D$. -/
theorem isAdmissiblePenalty_indicator {α : Type*} (D : Set α) :
    IsAdmissiblePenalty D (D.indicator fun _ ↦ (1 : ℝ)) :=
  ⟨fun _ hx ↦ Set.indicator_of_mem hx _,
    fun _ hx ↦ by rw [Set.indicator_of_notMem hx]; norm_num⟩

/-- The `if x ∈ D then 1 else 0` penalty is an admissible penalty on $D$. -/
theorem isAdmissiblePenalty_ite {α : Type*} (D : Set α) [DecidablePred (· ∈ D)] :
    IsAdmissiblePenalty D (fun x ↦ if x ∈ D then (1 : ℝ) else 0) :=
  ⟨fun _ hx ↦ by simp [hx], fun _ hx ↦ by simp [hx]⟩

/-- Forward equivalence for zero-off-$D$ penalty factors when `0 ≤ obj` on $D$. -/
theorem isMaxOn_penalizedObj_univ_of_zero_off {α : Type*} {D : Set α} {obj penalty : α → ℝ}
    (hmem : ∀ x ∈ D, penalty x = 1) (hoff : ∀ x ∉ D, penalty x = 0)
    (hnonneg : ∀ x ∈ D, 0 ≤ obj x) {x₀ : α} (hx₀ : x₀ ∈ D) (hmax : IsMaxOn obj D x₀) :
    IsMaxOn (penalizedObj obj penalty) Set.univ x₀ := by
  have hpen : IsAdmissiblePenalty D penalty := ⟨hmem, fun x hx ↦ by rw [hoff x hx]; norm_num⟩
  refine isMaxOn_penalizedObj_of_isMaxOn hpen hx₀ hmax fun x hx ↦ ?_
  rw [penalizedObj_def, hoff x hx, zero_mul]; exact hnonneg x₀ hx₀

/-- For fixed $x_0 \in D$, maximizing a nonnegative-on-$D$ objective over $D$ is equivalent to
maximizing its zero-off-$D$ penalized objective over `Set.univ`. -/
theorem isMaxOn_penalizedObj_univ_iff_isMaxOn_of_mem_of_zero_off {α : Type*} {D : Set α}
    {obj penalty : α → ℝ} (hmem : ∀ x ∈ D, penalty x = 1) (hoff : ∀ x ∉ D, penalty x = 0)
    (hnonneg : ∀ x ∈ D, 0 ≤ obj x) {x₀ : α} (hx₀ : x₀ ∈ D) :
    IsMaxOn (penalizedObj obj penalty) Set.univ x₀ ↔ IsMaxOn obj D x₀ := by
  refine ⟨fun hmax ↦ isMaxOn_iff.mpr fun y hyD ↦ ?_,
    isMaxOn_penalizedObj_univ_of_zero_off hmem hoff hnonneg hx₀⟩
  have hle := isMaxOn_iff.mp hmax y (Set.mem_univ y)
  rwa [penalizedObj_def, penalizedObj_def, hmem y hyD, hmem x₀ hx₀, one_mul, one_mul] at hle

/-- Full unconstrained equivalence for zero-off-$D$ penalties whenever at least one feasible point
satisfies `0 < obj`. -/
theorem isMaxOn_penalizedObj_univ_iff_of_zero_off_of_pos {α : Type*} {D : Set α}
    {obj penalty : α → ℝ} (hmem : ∀ x ∈ D, penalty x = 1) (hoff : ∀ x ∉ D, penalty x = 0)
    (hpos : ∃ y ∈ D, 0 < obj y) {x₀ : α} :
    IsMaxOn (penalizedObj obj penalty) Set.univ x₀ ↔ x₀ ∈ D ∧ IsMaxOn obj D x₀ := by
  have hpen : IsAdmissiblePenalty D penalty := ⟨hmem, fun x hx ↦ by rw [hoff x hx]; norm_num⟩
  obtain ⟨y, hyD, hy_pos⟩ := hpos
  refine isMaxOn_penalizedObj_univ_iff hpen fun x hx ↦ ⟨y, hyD, ?_⟩
  rw [penalizedObj_def, hoff x hx, zero_mul]; exact hy_pos

/-- Exact equivalence between unconstrained maximization with `D.indicator (fun _ ↦ 1)` and
constrained maximization on $D$ when at least one feasible point has `0 < obj`. -/
theorem isMaxOn_penalizedObj_indicator_iff {α : Type*} {D : Set α} {obj : α → ℝ}
    (hpos : ∃ y ∈ D, 0 < obj y) {x₀ : α} :
    IsMaxOn (penalizedObj obj (D.indicator fun _ ↦ (1 : ℝ))) Set.univ x₀ ↔
      x₀ ∈ D ∧ IsMaxOn obj D x₀ :=
  isMaxOn_penalizedObj_univ_iff_of_zero_off_of_pos
    (fun _ hx ↦ Set.indicator_of_mem hx _) (fun _ hx ↦ Set.indicator_of_notMem hx _) hpos

/-- Exact equivalence for the decidable piecewise penalty `if x ∈ D then 1 else 0`. -/
theorem isMaxOn_penalizedObj_ite_iff {α : Type*} {D : Set α} [DecidablePred (· ∈ D)]
    {obj : α → ℝ} (hpos : ∃ y ∈ D, 0 < obj y) {x₀ : α} :
    IsMaxOn (penalizedObj obj (fun x ↦ if x ∈ D then (1 : ℝ) else 0)) Set.univ x₀ ↔
      x₀ ∈ D ∧ IsMaxOn obj D x₀ :=
  isMaxOn_penalizedObj_univ_iff_of_zero_off_of_pos
    (fun _ hx ↦ by simp [hx]) (fun _ hx ↦ by simp [hx]) hpos

/-- For the indicator zero-penalty, the global supremum of `penalizedObj` equals `sSup (obj '' D)`
whenever $D$ is nonempty, `obj '' D` is bounded above, and `0 ≤ obj` on $D$. -/
theorem iSup_penalizedObj_indicator_eq_sSup {α : Type*} {D : Set α} {obj : α → ℝ}
    (hD : D.Nonempty) (hbdd : BddAbove (obj '' D)) (hnonneg : ∀ x ∈ D, 0 ≤ obj x) :
    ⨆ x, penalizedObj obj (D.indicator fun _ ↦ (1 : ℝ)) x = sSup (obj '' D) := by
  have : Nonempty α := ⟨hD.some⟩
  have hsup_nonneg : 0 ≤ sSup (obj '' D) :=
    (hnonneg _ hD.some_mem).trans (le_csSup hbdd ⟨_, hD.some_mem, rfl⟩)
  have hle_sup : ∀ y, penalizedObj obj (D.indicator fun _ ↦ (1 : ℝ)) y ≤ sSup (obj '' D) := by
    intro y
    by_cases hy : y ∈ D
    · rw [penalizedObj_def, Set.indicator_of_mem hy, one_mul]; exact le_csSup hbdd ⟨y, hy, rfl⟩
    · rw [penalizedObj_def, Set.indicator_of_notMem hy, zero_mul]; exact hsup_nonneg
  refine le_antisymm (ciSup_le hle_sup) (csSup_le (hD.image obj) ?_)
  rintro _ ⟨x, hxD, rfl⟩
  calc
    obj x = penalizedObj obj (D.indicator fun _ ↦ (1 : ℝ)) x := by
      rw [penalizedObj_def, Set.indicator_of_mem hxD, one_mul]
    _ ≤ ⨆ y, penalizedObj obj (D.indicator fun _ ↦ (1 : ℝ)) y :=
      le_ciSup ⟨sSup (obj '' D), by rintro _ ⟨y, rfl⟩; exact hle_sup y⟩ x

/-- Sign-condition warning: if `obj x < 0` and `penalty x < 1`, then `obj x < penalizedObj x`, so
multiplying by $\lambda(x) < 1$ increases a negative objective; positive annual energy production
(`0 < obj`) is therefore required for $\lambda(x) < 1$ to act as a downward penalty. -/
theorem obj_lt_penalizedObj_of_neg {α : Type*} {obj penalty : α → ℝ} {x : α}
    (hlam : penalty x < 1) (hobj : obj x < 0) : obj x < penalizedObj obj penalty x := by
  rw [penalizedObj_def]; nlinarith

/-- Negative-objective counterexample to unconstrained maximization equivalence under an admissible
positive penalty: on `D = {0}` with `obj x = -1` and `λ(0) = 1`, `λ(x) = 1/2` ($x \ne 0$), `0`
maximizes `obj` over `D` yet fails to maximize `penalizedObj obj penalty` over `Set.univ`. -/
theorem exists_neg_obj_admissiblePenalty_not_isMaxOn :
    ∃ (D : Set ℝ) (obj penalty : ℝ → ℝ),
      IsAdmissiblePenalty D penalty ∧ (∀ x, 0 < penalty x) ∧
        IsMaxOn obj D 0 ∧ ¬ IsMaxOn (penalizedObj obj penalty) Set.univ 0 := by
  classical
  refine ⟨({0} : Set ℝ), fun _ ↦ -1, fun x ↦ if x = 0 then 1 else 1 / 2,
    ⟨fun x hx ↦ by simp [Set.mem_singleton_iff.mp hx],
      fun x hx ↦ by dsimp only; simp [show x ≠ 0 by simpa using hx]; norm_num⟩,
    fun x ↦ by dsimp only; split_ifs <;> norm_num, fun _ _ ↦ le_rfl, fun hmax ↦ ?_⟩
  have hle := isMaxOn_iff.mp hmax (1 : ℝ) (Set.mem_univ 1)
  simp only [penalizedObj_def] at hle; norm_num at hle

end ConstraintPenalty

/-! ### General and standard $d$-dimensional Ackley benchmark functions -/

section AckleyBenchmark

/-- General $d$-dimensional Ackley benchmark function
$$f(\boldsymbol{x}) = -a \exp\!\left(-b \sqrt{\frac{1}{d}\sum_{i=1}^d x_i^2}\right)
  - \exp\!\left(\frac{1}{d}\sum_{i=1}^d \cos(c x_i)\right) + a + e.$$ -/
noncomputable def ackleyGen (d : ℕ) (a b c : ℝ) (x : Fin d → ℝ) : ℝ :=
  -a * Real.exp (-b * √((d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2)) -
    Real.exp ((d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (c * x i)) + a + Real.exp 1

lemma ackleyGen_def (d : ℕ) (a b c : ℝ) (x : Fin d → ℝ) :
    ackleyGen d a b c x =
      -a * Real.exp (-b * √((d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2)) -
        Real.exp ((d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (c * x i)) + a + Real.exp 1 := rfl

/-- Standard Ackley amplitude constant $a = 20$. -/
def ackleyA : ℝ := 20
@[simp, grind =] theorem ackleyA_eq : ackleyA = 20 := rfl
theorem ackleyA_pos : 0 < ackleyA := by norm_num [ackleyA]

/-- Standard Ackley radial decay constant $b = 0.2 = 1 / 5$. -/
noncomputable def ackleyB : ℝ := 1 / 5
@[simp, grind =] theorem ackleyB_eq : ackleyB = 1 / 5 := rfl
theorem ackleyB_pos : 0 < ackleyB := by norm_num [ackleyB]

/-- Standard Ackley cosine frequency $c = 2\pi$. -/
noncomputable def ackleyC : ℝ := 2 * Real.pi
@[simp, grind =] theorem ackleyC_eq : ackleyC = 2 * Real.pi := rfl
theorem ackleyC_pos : 0 < ackleyC := Real.two_pi_pos
theorem ackleyC_ne_zero : ackleyC ≠ 0 := ackleyC_pos.ne'

/-- Standard Ackley hypercube half-width $32.768$. -/
noncomputable def ackleyBound : ℝ := 32768 / 1000
@[simp, grind =] theorem ackleyBound_eq : ackleyBound = 32.768 := by norm_num [ackleyBound]
theorem ackleyBound_pos : 0 < ackleyBound := by norm_num [ackleyBound]

/-- Standard $d$-dimensional Ackley benchmark function with $a = 20$, $b = 0.2$, $c = 2\pi$. -/
noncomputable def ackley (d : ℕ) (x : Fin d → ℝ) : ℝ := ackleyGen d ackleyA ackleyB ackleyC x
lemma ackley_def (d : ℕ) (x : Fin d → ℝ) : ackley d x = ackleyGen d ackleyA ackleyB ackleyC x := rfl

/-- Standard 4-dimensional Ackley benchmark function. -/
noncomputable def ackley4D (x : Fin 4 → ℝ) : ℝ := ackley 4 x
@[simp, grind =] theorem ackley4D_def (x : Fin 4 → ℝ) : ackley4D x = ackley 4 x := rfl

/-- Standard 10-dimensional Ackley benchmark function. -/
noncomputable def ackley10D (x : Fin 10 → ℝ) : ℝ := ackley 10 x
@[simp, grind =] theorem ackley10D_def (x : Fin 10 → ℝ) : ackley10D x = ackley 10 x := rfl

/-- Standard $d$-dimensional Ackley search domain $[-32.768, 32.768]^d$. -/
noncomputable def ackleyDomain (d : ℕ) : Set (Fin d → ℝ) :=
  rectBox (fun _ ↦ -ackleyBound) (fun _ ↦ ackleyBound)
lemma ackleyDomain_def (d : ℕ) :
    ackleyDomain d = rectBox (fun _ ↦ -ackleyBound) (fun _ ↦ ackleyBound) := rfl
@[simp, grind =] theorem mem_ackleyDomain {d : ℕ} {x : Fin d → ℝ} :
    x ∈ ackleyDomain d ↔ ∀ i : Fin d, -ackleyBound ≤ x i ∧ x i ≤ ackleyBound := Iff.rfl
theorem mem_ackleyDomain_iff_abs {d : ℕ} {x : Fin d → ℝ} :
    x ∈ ackleyDomain d ↔ ∀ i : Fin d, |x i| ≤ ackleyBound := by simp only [mem_ackleyDomain, abs_le]
theorem ackleyDomain_eq_Icc (d : ℕ) :
    ackleyDomain d = Set.Icc (fun _ ↦ -ackleyBound) (fun _ ↦ ackleyBound) := rectBox_eq_Icc _ _

/-- The origin $0$ lies in `ackleyDomain d`. -/
theorem zero_mem_ackleyDomain (d : ℕ) : (0 : Fin d → ℝ) ∈ ackleyDomain d := by
  rw [mem_ackleyDomain]; intro _; have hb := ackleyBound_pos.le
  exact ⟨neg_nonpos.mpr hb, hb⟩

theorem nonempty_ackleyDomain (d : ℕ) : (ackleyDomain d).Nonempty := ⟨0, zero_mem_ackleyDomain d⟩

/-- `ackleyDomain d` is compact for every dimension $d$. -/
theorem compact_ackleyDomain (d : ℕ) : IsCompact (ackleyDomain d) := by
  rw [ackleyDomain_eq_Icc]; exact isCompact_Icc

/-- Nonnegative-summand decomposition $a (1 - \exp(-b r)) + (e - \exp(\bar{c}))$. -/
theorem ackleyGen_eq_add (d : ℕ) (a b c : ℝ) (x : Fin d → ℝ) :
    ackleyGen d a b c x =
      a * (1 - Real.exp (-b * √((d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2))) +
        (Real.exp 1 - Real.exp ((d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (c * x i))) := by
  rw [ackleyGen_def]; ring

/-- Value at the origin: for every $d \ge 1$, `ackleyGen d a b c 0 = 0`. -/
theorem ackleyGen_zero {d : ℕ} (hd : 0 < d) (a b c : ℝ) : ackleyGen d a b c 0 = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [ackleyGen_def]; simp [hd_ne]; ring

@[simp] theorem ackley_zero {d : ℕ} (hd : 0 < d) : ackley d 0 = 0 :=
  ackleyGen_zero hd ackleyA ackleyB ackleyC
/-- The 4-dimensional Ackley function vanishes at the origin. -/
theorem ackley4D_zero : ackley4D 0 = 0 := ackley_zero (by decide)
/-- The 10-dimensional Ackley function vanishes at the origin. -/
theorem ackley10D_zero : ackley10D 0 = 0 := ackley_zero (by decide)

private lemma inv_nat_mul_sum_cos_le_one (d : ℕ) (c : ℝ) (x : Fin d → ℝ) :
    (d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (c * x i) ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hsum : ∑ i : Fin d, Real.cos (c * x i) ≤ d :=
      (Finset.sum_le_sum fun i _ ↦ Real.cos_le_one (c * x i)).trans (by simp)
    calc
      (d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (c * x i) ≤ (d : ℝ)⁻¹ * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd_pos.le)
      _ = 1 := inv_mul_cancel₀ hd_pos.ne'

/-- Global nonnegativity of `ackleyGen` for $a \ge 0$ and $b \ge 0$. -/
theorem ackleyGen_nonneg {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ)
    (x : Fin d → ℝ) : 0 ≤ ackleyGen d a b c x := by
  rw [ackleyGen_eq_add]
  have hexp1 : Real.exp (-b * √((d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (Real.sqrt_nonneg _)
  have hexp2 : Real.exp ((d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (c * x i)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (inv_nat_mul_sum_cos_le_one d c x)
  exact add_nonneg (mul_nonneg ha (sub_nonneg.mpr hexp1)) (sub_nonneg.mpr hexp2)

theorem ackley_nonneg (d : ℕ) (x : Fin d → ℝ) : 0 ≤ ackley d x :=
  ackleyGen_nonneg ackleyA_pos.le ackleyB_pos.le ackleyC x
theorem ackley4D_nonneg (x : Fin 4 → ℝ) : 0 ≤ ackley4D x := ackley_nonneg 4 x
theorem ackley10D_nonneg (x : Fin 10 → ℝ) : 0 ≤ ackley10D x := ackley_nonneg 10 x

/-- Unique global minimum characterization for `ackleyGen`: whenever $d \ge 1$, $a > 0$, and
$b > 0$, `ackleyGen d a b c x = 0` holds if and only if $x = 0$. -/
theorem ackleyGen_eq_zero_iff {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c : ℝ) (x : Fin d → ℝ) : ackleyGen d a b c x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ ackleyGen_zero hd a b c⟩
  rw [ackleyGen_eq_add] at h0
  have hexp1_le : Real.exp (-b * √((d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (Real.sqrt_nonneg _)
  have ht1_nonneg := mul_nonneg ha.le (sub_nonneg.mpr hexp1_le)
  have ht2_nonneg := sub_nonneg.mpr (Real.exp_le_exp.mpr (inv_nat_mul_sum_cos_le_one d c x))
  have ht1_zero : a * (1 - Real.exp (-b * √((d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2))) = 0 := by
    linarith
  have hexp_eq : Real.exp (-b * √((d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2)) = 1 := by
    have hsub := (mul_eq_zero.mp ht1_zero).resolve_left ha.ne'; linarith
  rw [Real.exp_eq_one_iff] at hexp_eq
  have hsqrt_zero := (mul_eq_zero.mp hexp_eq).resolve_left (neg_ne_zero.mpr hb.ne')
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have havg_nonneg : 0 ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hd_pos.le) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))
  have hsum_zero := (mul_eq_zero.mp ((Real.sqrt_eq_zero havg_nonneg).mp hsqrt_zero)).resolve_left
    (inv_ne_zero hd_pos.ne')
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i))] at hsum_zero
  ext i; exact sq_eq_zero_iff.mp (hsum_zero i (Finset.mem_univ i))

/-- Unique global minimum characterization for `ackley d` when $d \ge 1$. -/
theorem ackley_eq_zero_iff {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) : ackley d x = 0 ↔ x = 0 :=
  ackleyGen_eq_zero_iff hd ackleyA_pos ackleyB_pos ackleyC x
theorem ackley4D_eq_zero_iff (x : Fin 4 → ℝ) : ackley4D x = 0 ↔ x = 0 :=
  ackley_eq_zero_iff (by decide) x
theorem ackley10D_eq_zero_iff (x : Fin 10 → ℝ) : ackley10D x = 0 ↔ x = 0 :=
  ackley_eq_zero_iff (by decide) x

/-- Strict positivity of `ackleyGen` away from $0$ when $d \ge 1$, $a > 0$, and $b > 0$. -/
theorem ackleyGen_pos_of_ne_zero {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c : ℝ) {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < ackleyGen d a b c x :=
  lt_of_le_of_ne (ackleyGen_nonneg ha.le hb.le c x)
    (Ne.symm (mt (ackleyGen_eq_zero_iff hd ha hb c x).mp hx))

theorem ackley_pos_of_ne_zero {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < ackley d x := ackleyGen_pos_of_ne_zero hd ackleyA_pos ackleyB_pos ackleyC hx

/-- Strict upper bound `ackleyGen d a b c x < a + Real.exp 1` whenever $a \ge 0$. -/
theorem ackleyGen_lt_add_exp {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) (x : Fin d → ℝ) :
    ackleyGen d a b c x < a + Real.exp 1 := by
  rw [ackleyGen_def]
  have h1 := mul_nonneg ha (Real.exp_pos (-b * √((d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2))).le
  have h2 := Real.exp_pos ((d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (c * x i))
  linarith

/-- Global upper bound `ackleyGen d a b c x ≤ a + Real.exp 1` whenever $a \ge 0$. -/
theorem ackleyGen_le {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) (x : Fin d → ℝ) :
    ackleyGen d a b c x ≤ a + Real.exp 1 := (ackleyGen_lt_add_exp ha b c x).le

theorem ackley_lt (d : ℕ) (x : Fin d → ℝ) : ackley d x < 20 + Real.exp 1 := by
  simpa [ackley_def, ackleyA_eq] using ackleyGen_lt_add_exp ackleyA_pos.le ackleyB ackleyC x
theorem ackley_le (d : ℕ) (x : Fin d → ℝ) : ackley d x ≤ 20 + Real.exp 1 := (ackley_lt d x).le

/-- Absolute-value coordinate invariance of `ackleyGen`. -/
theorem ackleyGen_abs (d : ℕ) (a b c : ℝ) (x : Fin d → ℝ) :
    ackleyGen d a b c (fun i ↦ |x i|) = ackleyGen d a b c x := by
  have hcos : ∑ i : Fin d, Real.cos (c * |x i|) = ∑ i : Fin d, Real.cos (c * x i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rcases le_total 0 (x i) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  rw [ackleyGen_def, ackleyGen_def]; simp_rw [sq_abs]; rw [hcos]

/-- Even symmetry `ackleyGen d a b c (-x) = ackleyGen d a b c x`. -/
theorem ackleyGen_neg (d : ℕ) (a b c : ℝ) (x : Fin d → ℝ) :
    ackleyGen d a b c (-x) = ackleyGen d a b c x := by
  simp only [ackleyGen_def, Pi.neg_apply, neg_sq, mul_neg, Real.cos_neg]

/-- Arbitrary coordinatewise sign-flip invariance of `ackleyGen` when $|s_i| = 1$. -/
theorem ackleyGen_signFlip (d : ℕ) (a b c : ℝ) {s : Fin d → ℝ} (hs : ∀ i, |s i| = 1)
    (x : Fin d → ℝ) : ackleyGen d a b c (fun i ↦ s i * x i) = ackleyGen d a b c x := by
  rw [← ackleyGen_abs]
  have habs : (fun i ↦ |s i * x i|) = (fun i ↦ |x i|) := by ext i; rw [abs_mul, hs i, one_mul]
  rw [habs, ackleyGen_abs]

/-- Coordinate permutation invariance of `ackleyGen`. -/
theorem ackleyGen_comp_perm (d : ℕ) (a b c : ℝ) (x : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    ackleyGen d a b c (x ∘ σ) = ackleyGen d a b c x := by
  simp only [ackleyGen_def, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i ↦ x i ^ 2), Equiv.sum_comp σ (fun i ↦ Real.cos (c * x i))]

theorem ackley_abs (d : ℕ) (x : Fin d → ℝ) : ackley d (fun i ↦ |x i|) = ackley d x :=
  ackleyGen_abs d ackleyA ackleyB ackleyC x
theorem ackley_neg (d : ℕ) (x : Fin d → ℝ) : ackley d (-x) = ackley d x :=
  ackleyGen_neg d ackleyA ackleyB ackleyC x
theorem ackley_signFlip (d : ℕ) {s : Fin d → ℝ} (hs : ∀ i, |s i| = 1) (x : Fin d → ℝ) :
    ackley d (fun i ↦ s i * x i) = ackley d x := ackleyGen_signFlip d ackleyA ackleyB ackleyC hs x
theorem ackley_comp_perm (d : ℕ) (x : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    ackley d (x ∘ σ) = ackley d x := ackleyGen_comp_perm d ackleyA ackleyB ackleyC x σ

/-- Exact evaluation of `ackley d` on integer diagonal points $(k, \dots, k)$ for $d \ge 1$. -/
theorem ackley_int_const {d : ℕ} (hd : 0 < d) (k : ℤ) :
    ackley d (fun _ ↦ (k : ℝ)) = 20 * (1 - Real.exp (-(1 / 5) * |(k : ℝ)|)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [ackley_def, ackleyGen_eq_add, ackleyA_eq, ackleyB_eq, ackleyC_eq]
  have hcos : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
    rw [mul_comm (2 * Real.pi) (k : ℝ)]; exact Real.cos_int_mul_two_pi k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcos, mul_one,
    ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul, Real.sqrt_sq_eq_abs, sub_self, add_zero]

theorem ackley_ones_eq {d : ℕ} (hd : 0 < d) :
    ackley d (fun _ ↦ (1 : ℝ)) = 20 * (1 - Real.exp (-(1 / 5))) := by
  simpa using ackley_int_const hd 1

theorem ackley_ones_pos_and_lt_four {d : ℕ} (hd : 0 < d) :
    0 < ackley d (fun _ ↦ (1 : ℝ)) ∧ ackley d (fun _ ↦ (1 : ℝ)) < 4 := by
  rw [ackley_ones_eq hd]
  exact ⟨by linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 5 : ℝ) < 0)],
    by linarith [Real.add_one_lt_exp (by norm_num : -(1 / 5 : ℝ) ≠ 0)]⟩

/-- Continuity of `ackleyGen d a b c` on $\mathbb{R}^d$. -/
theorem continuous_ackleyGen (d : ℕ) (a b c : ℝ) : Continuous (ackleyGen d a b c) := by
  unfold ackleyGen
  have hsum1 : Continuous (fun x : Fin d → ℝ ↦ ∑ i : Fin d, x i ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).pow 2
  have hsum2 : Continuous (fun x : Fin d → ℝ ↦ ∑ i : Fin d, Real.cos (c * x i)) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      Real.continuous_cos.comp (continuous_const.mul (continuous_apply i))
  exact (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
    (Real.continuous_sqrt.comp (continuous_const.mul hsum1))))).sub
      (Real.continuous_exp.comp (continuous_const.mul hsum2))).add continuous_const).add
    continuous_const

theorem continuous_ackley (d : ℕ) : Continuous (ackley d) :=
  continuous_ackleyGen d ackleyA ackleyB ackleyC

/-- Global minimization of `ackleyGen d a b c` at $0$ on any set $S$ when $d \ge 1$,
$a \ge 0$, and $b \ge 0$. -/
theorem isMinOn_ackleyGen_zero {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : ℝ) (S : Set (Fin d → ℝ)) : IsMinOn (ackleyGen d a b c) S 0 := by
  intro x _; change ackleyGen d a b c 0 ≤ ackleyGen d a b c x
  rw [ackleyGen_zero hd a b c]; exact ackleyGen_nonneg ha hb c x

/-- The origin $0$ minimizes `ackley d` on `ackleyDomain d` for every $d \ge 1$. -/
theorem isMinOn_ackley_zero {d : ℕ} (hd : 0 < d) : IsMinOn (ackley d) (ackleyDomain d) 0 :=
  isMinOn_ackleyGen_zero hd ackleyA_pos.le ackleyB_pos.le ackleyC (ackleyDomain d)
theorem isMinOn_ackley_univ_zero {d : ℕ} (hd : 0 < d) : IsMinOn (ackley d) Set.univ 0 :=
  isMinOn_ackleyGen_zero hd ackleyA_pos.le ackleyB_pos.le ackleyC Set.univ
theorem isMinOn_ackley4D_zero : IsMinOn ackley4D (ackleyDomain 4) 0 :=
  isMinOn_ackley_zero (by decide)
theorem isMinOn_ackley10D_zero : IsMinOn ackley10D (ackleyDomain 10) 0 :=
  isMinOn_ackley_zero (by decide)

/-- Uniqueness of the global minimizer of `ackleyGen` on any set $S$ containing $0$ when $d \ge 1$,
$a > 0$, and $b > 0$. -/
theorem eq_zero_of_isMinOn_ackleyGen {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c : ℝ) {S : Set (Fin d → ℝ)} (h0 : 0 ∈ S) {x : Fin d → ℝ}
    (hmin : IsMinOn (ackleyGen d a b c) S x) : x = 0 := by
  have hle := isMinOn_iff.mp hmin 0 h0
  rw [ackleyGen_zero hd a b c] at hle
  exact (ackleyGen_eq_zero_iff hd ha hb c x).mp (le_antisymm hle (ackleyGen_nonneg ha.le hb.le c x))

theorem eq_zero_of_isMinOn_ackley {d : ℕ} (hd : 0 < d) {S : Set (Fin d → ℝ)} (h0 : 0 ∈ S)
    {x : Fin d → ℝ} (hmin : IsMinOn (ackley d) S x) : x = 0 :=
  eq_zero_of_isMinOn_ackleyGen hd ackleyA_pos ackleyB_pos ackleyC h0 hmin

end AckleyBenchmark

/-! ### Multimodality and strict positive interior local minima -/

section AckleyMultimodality

private noncomputable def ackleyUnitBox (d : ℕ) : Set (Fin d → ℝ) :=
  rectBox (fun _ ↦ (5 / 6 : ℝ)) (fun _ ↦ 7 / 6)

private lemma ackleyUnitBox_subset_ackleyDomain (d : ℕ) : ackleyUnitBox d ⊆ ackleyDomain d := by
  intro x hx; rw [mem_ackleyDomain]; intro i
  have hi := (mem_rectBox.mp hx) i; rw [ackleyBound_eq]; exact ⟨by linarith, by linarith⟩

private lemma ones_mem_ackleyUnitBox (d : ℕ) : (fun _ : Fin d ↦ (1 : ℝ)) ∈ ackleyUnitBox d :=
  fun _ ↦ by norm_num

private lemma cos_two_pi_mul_ge_half {y : ℝ} (hy_lo : (5 / 6 : ℝ) ≤ y) (hy_hi : y ≤ 7 / 6) :
    (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * y) := by
  have heq : 2 * Real.pi * y = 2 * Real.pi * (y - 1) + 2 * Real.pi := by ring
  have hy_abs : |y - 1| ≤ 1 / 6 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs : |2 * Real.pi * (y - 1)| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.pi_pos]
  rw [heq, Real.cos_add_two_pi, ← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs

private lemma inv_nat_mul_sum_ge {d : ℕ} (hd : 0 < d) (f : Fin d → ℝ) {c : ℝ}
    (hf : ∀ i, c ≤ f i) : c ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, f i := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsum : (d : ℝ) * c ≤ ∑ i : Fin d, f i :=
    (by simp : (d : ℝ) * c = ∑ _i : Fin d, c).trans_le (Finset.sum_le_sum fun i _ ↦ hf i)
  calc
    c = (d : ℝ)⁻¹ * ((d : ℝ) * c) := by rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
    _ ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, f i := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd_pos.le)

private lemma avg_sq_pos_of_mem_ackleyUnitBox {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ}
    (hx : x ∈ ackleyUnitBox d) (j : Fin d) {t : ℝ} (ht_lo : (5 / 6 : ℝ) ≤ t) :
    (25 / 36 : ℝ) ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, Function.update x j t i ^ 2 := by
  refine inv_nat_mul_sum_ge hd _ fun i ↦ ?_
  by_cases hi : i = j
  · subst hi; simp only [Function.update_self]; nlinarith
  · rw [Function.update_of_ne hi]; have hxi := ((mem_rectBox.mp hx) i).1; nlinarith

private lemma avg_cos_ge_half_of_mem_ackleyUnitBox {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ}
    (hx : x ∈ ackleyUnitBox d) (j : Fin d) {t : ℝ} (ht_lo : (5 / 6 : ℝ) ≤ t)
    (ht_hi : t ≤ 7 / 6) :
    (1 / 2 : ℝ) ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (2 * Real.pi * Function.update x j t i) := by
  refine inv_nat_mul_sum_ge hd _ fun i ↦ ?_
  by_cases hi : i = j
  · subst hi; simp only [Function.update_self]; exact cos_two_pi_mul_ge_half ht_lo ht_hi
  · rw [Function.update_of_ne hi]
    have hxi := (mem_rectBox.mp hx) i; exact cos_two_pi_mul_ge_half hxi.1 hxi.2

private lemma sum_update_eq {d : ℕ} (x : Fin d → ℝ) (j : Fin d) (t : ℝ) (f : ℝ → ℝ) :
    ∑ i : Fin d, f (Function.update x j t i) =
      f t + ∑ i ∈ Finset.univ.erase j, f (x i) := by
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ f (Function.update x j t i))
    (Finset.mem_univ j), Function.update_self]
  exact congrArg (f t + ·)
    (Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1])

private lemma hasDerivAt_ackley_update {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ}
    (hx : x ∈ ackleyUnitBox d) (j : Fin d) {t : ℝ} (ht_lo : (5 / 6 : ℝ) ≤ t) :
    HasDerivAt (fun s ↦ ackley d (Function.update x j s))
      ((d : ℝ)⁻¹ *
        (4 * Real.exp (-(1 / 5) * √((d : ℝ)⁻¹ * ∑ i : Fin d, Function.update x j t i ^ 2)) *
            (t / √((d : ℝ)⁻¹ * ∑ i : Fin d, Function.update x j t i ^ 2)) +
          2 * Real.pi *
            Real.exp ((d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (2 * Real.pi * Function.update x j t i)) *
            Real.sin (2 * Real.pi * t))) t := by
  let K1 : ℝ := ∑ i ∈ Finset.univ.erase j, x i ^ 2
  let K2 : ℝ := ∑ i ∈ Finset.univ.erase j, Real.cos (2 * Real.pi * x i)
  let S : ℝ → ℝ := fun s ↦ (d : ℝ)⁻¹ * (s ^ 2 + K1)
  let C : ℝ → ℝ := fun s ↦ (d : ℝ)⁻¹ * (Real.cos (2 * Real.pi * s) + K2)
  have hS_eq : ∀ s, (d : ℝ)⁻¹ * ∑ i : Fin d, Function.update x j s i ^ 2 = S s := fun s ↦ by
    dsimp only [S, K1]; rw [sum_update_eq x j s (fun z ↦ z ^ 2)]
  have hC_eq : ∀ s,
      (d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (2 * Real.pi * Function.update x j s i) = C s :=
    fun s ↦ by dsimp only [C, K2]; rw [sum_update_eq x j s (fun z ↦ Real.cos (2 * Real.pi * z))]
  have hS_pos : 0 < S t := by
    rw [← hS_eq t]
    exact lt_of_lt_of_le (by norm_num) (avg_sq_pos_of_mem_ackleyUnitBox hd hx j ht_lo)
  have hS_deriv : HasDerivAt S ((d : ℝ)⁻¹ * (2 * t)) t := by
    convert ((hasDerivAt_pow 2 t).add_const K1).const_mul (d : ℝ)⁻¹ using 1; norm_num
  have hR_deriv : HasDerivAt (fun s ↦ √(S s)) ((d : ℝ)⁻¹ * (t / √(S t))) t := by
    convert hS_deriv.sqrt hS_pos.ne' using 1; ring
  have hexpR := ((hR_deriv.const_mul (-(1 / 5 : ℝ))).exp).const_mul (-20 : ℝ)
  have hcos : HasDerivAt (fun s ↦ Real.cos (2 * Real.pi * s) + K2)
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    simpa using ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hmul).add_const K2
  have htot := ((hexpR.sub (hcos.const_mul (d : ℝ)⁻¹).exp).add_const (20 : ℝ)).add_const
    (Real.exp 1)
  have hfun : (fun s ↦ ackley d (Function.update x j s)) =
      fun s ↦ -20 * Real.exp (-(1 / 5) * √(S s)) - Real.exp (C s) + 20 + Real.exp 1 := by
    ext s; rw [ackley_def, ackleyGen_def, ackleyA_eq, ackleyB_eq, ackleyC_eq, hS_eq s, hC_eq s]
  rw [hfun]; convert htot using 1; rw [hS_eq t, hC_eq t]; ring

private lemma ackley_update_deriv_five_sixths_neg {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ}
    (hx : x ∈ ackleyUnitBox d) (j : Fin d) :
    ∃ L < 0, HasDerivAt (fun s ↦ ackley d (Function.update x j s)) L (5 / 6) := by
  let R := √((d : ℝ)⁻¹ * ∑ i : Fin d, Function.update x j (5 / 6) i ^ 2)
  let C := (d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (2 * Real.pi * Function.update x j (5 / 6) i)
  refine ⟨(d : ℝ)⁻¹ * (4 * Real.exp (-(1 / 5) * R) * ((5 / 6 : ℝ) / R) +
      2 * Real.pi * Real.exp C * Real.sin (2 * Real.pi * (5 / 6))), ?_,
    hasDerivAt_ackley_update hd hx j (by norm_num)⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hR_ge : (5 / 6 : ℝ) ≤ R := Real.le_sqrt_of_sq_le (by
    linarith [avg_sq_pos_of_mem_ackleyUnitBox hd hx j (by norm_num : (5 / 6 : ℝ) ≤ 5 / 6)])
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) hR_ge
  have hexpR_le : Real.exp (-(1 / 5) * R) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hdiv_le : (5 / 6 : ℝ) / R ≤ 1 := (div_le_one hR_pos).mpr hR_ge
  have ht1_le : 4 * Real.exp (-(1 / 5) * R) * ((5 / 6 : ℝ) / R) ≤ 4 := by
    have hnonneg : 0 ≤ (5 / 6 : ℝ) / R := div_nonneg (by norm_num) hR_pos.le
    exact (by gcongr : 4 * Real.exp (-(1 / 5) * R) * ((5 / 6 : ℝ) / R) ≤ 4 * 1 * 1).trans_eq
      (by ring)
  have hexpC_gt : (3 / 2 : ℝ) < Real.exp C :=
    (by linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)] :
      (3 / 2 : ℝ) < Real.exp (1 / 2)).trans_le (Real.exp_le_exp.mpr
        (avg_cos_ge_half_of_mem_ackleyUnitBox hd hx j (by norm_num) (by norm_num)))
  have hsin_eq : Real.sin (2 * Real.pi * (5 / 6)) = -(√3 / 2) := by
    rw [show 2 * Real.pi * (5 / 6 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.sin_two_pi_sub, Real.sin_pi_div_three]
  have hsqrt3_gt : (3 / 4 : ℝ) < √3 / 2 := by
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (3 / 2 : ℝ) ^ 2 < 3)]
  have hpi_gt : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h1 : (6 : ℝ) * (3 / 2 : ℝ) < 2 * Real.pi * Real.exp C := by nlinarith [Real.exp_pos C]
  have hprod_gt : (27 / 4 : ℝ) < 2 * Real.pi * Real.exp C * (√3 / 2) := by nlinarith
  have hneg_inner : 4 * Real.exp (-(1 / 5) * R) * ((5 / 6 : ℝ) / R) +
      2 * Real.pi * Real.exp C * Real.sin (2 * Real.pi * (5 / 6)) < 0 := by
    rw [hsin_eq, mul_neg]; linarith
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hd_pos) hneg_inner

private lemma ackley_update_deriv_seven_sixths_pos {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ}
    (hx : x ∈ ackleyUnitBox d) (j : Fin d) :
    ∃ L > 0, HasDerivAt (fun s ↦ ackley d (Function.update x j s)) L (7 / 6) := by
  let R := √((d : ℝ)⁻¹ * ∑ i : Fin d, Function.update x j (7 / 6) i ^ 2)
  let C := (d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (2 * Real.pi * Function.update x j (7 / 6) i)
  refine ⟨(d : ℝ)⁻¹ * (4 * Real.exp (-(1 / 5) * R) * ((7 / 6 : ℝ) / R) +
      2 * Real.pi * Real.exp C * Real.sin (2 * Real.pi * (7 / 6))), ?_,
    hasDerivAt_ackley_update hd hx j (by norm_num)⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num)
    (avg_sq_pos_of_mem_ackleyUnitBox hd hx j (by norm_num : (5 / 6 : ℝ) ≤ 7 / 6)))
  have hsin_eq : Real.sin (2 * Real.pi * (7 / 6)) = √3 / 2 := by
    rw [show 2 * Real.pi * (7 / 6 : ℝ) = Real.pi / 3 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_three]
  rw [hsin_eq]; have := Real.two_pi_pos; positivity

private lemma exists_lt_of_hasDerivAt_neg_right {g : ℝ → ℝ} {a b L : ℝ}
    (hab : a < b) (hL : L < 0) (hg : HasDerivAt g L a) : ∃ t ∈ Set.Ioo a b, g t < g a := by
  have htend := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2
  have hlt_b : ∀ᶠ t in 𝓝[>] a, t < b := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hab)
  have hgt_a : ∀ᶠ t in 𝓝[>] a, a < t := self_mem_nhdsWithin
  obtain ⟨t, ht_neg, ht_b, ht_a⟩ :=
    ((htend.eventually (gt_mem_nhds hL)).and (hlt_b.and hgt_a)).exists
  rw [slope_def_field] at ht_neg
  have hnum_neg := (div_neg_iff.mp ht_neg).elim
    (fun ⟨_, h⟩ ↦ absurd h (sub_pos.mpr ht_a).not_gt) (fun ⟨h, _⟩ ↦ h)
  exact ⟨t, ⟨ht_a, ht_b⟩, sub_neg.mp hnum_neg⟩

private lemma exists_lt_of_hasDerivAt_pos_left {g : ℝ → ℝ} {a b L : ℝ}
    (hab : a < b) (hL : 0 < L) (hg : HasDerivAt g L b) : ∃ t ∈ Set.Ioo a b, g t < g b := by
  have htend := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).1
  have hgt_a : ∀ᶠ t in 𝓝[<] b, a < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab)
  have hlt_b : ∀ᶠ t in 𝓝[<] b, t < b := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, ht_a, ht_b⟩ :=
    ((htend.eventually (lt_mem_nhds hL)).and (hgt_a.and hlt_b)).exists
  rw [slope_def_field] at ht_pos
  have hnum_neg := (div_pos_iff.mp ht_pos).elim
    (fun ⟨_, h⟩ ↦ absurd h (sub_neg.mpr ht_b).not_gt) (fun ⟨h, _⟩ ↦ h)
  exact ⟨t, ⟨ht_a, ht_b⟩, sub_neg.mp hnum_neg⟩

private lemma update_mem_ackleyUnitBox {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ ackleyUnitBox d)
    (j : Fin d) {t : ℝ} (ht : t ∈ Set.Ioo (5 / 6 : ℝ) (7 / 6)) :
    Function.update x j t ∈ ackleyUnitBox d := fun i ↦ by
  by_cases hi : i = j
  · subst hi; simp only [Function.update_self]; exact Set.Ioo_subset_Icc_self ht
  · rw [Function.update_of_ne hi]; exact (mem_rectBox.mp hx) i

/-- Tight interior local minimum theorem: for every dimension $d \ge 1$, the standard Ackley
function has a minimizer `xLocal` of $[5/6, 7/6]^d$ whose coordinates all lie strictly inside
$(5/6, 7/6)$, making `xLocal` a strict positive interior local minimum inside `ackleyDomain d` with
value strictly below $4$. -/
theorem exists_strict_localMin_ackley_near_one_tight {d : ℕ} (hd : 0 < d) :
    ∃ xLocal : Fin d → ℝ,
      xLocal ∈ ackleyDomain d ∧
      (∀ i : Fin d, (5 / 6 : ℝ) < xLocal i ∧ xLocal i < 7 / 6) ∧
      xLocal ≠ 0 ∧ 0 < ackley d xLocal ∧
      ackley d xLocal ≤ ackley d (fun _ ↦ 1) ∧ ackley d xLocal < 4 ∧
      IsMinOn (ackley d) (rectBox (fun _ ↦ (5 / 6 : ℝ)) (fun _ ↦ 7 / 6)) xLocal ∧
      IsLocalMin (ackley d) xLocal := by
  have hcomp : IsCompact (ackleyUnitBox d) := by
    rw [ackleyUnitBox, rectBox_eq_Icc]; exact isCompact_Icc
  obtain ⟨xLocal, hx_mem, hx_min⟩ := hcomp.exists_isMinOn
    ⟨fun _ ↦ 1, ones_mem_ackleyUnitBox d⟩ (continuous_ackley d).continuousOn
  have hx_open : ∀ j : Fin d, (5 / 6 : ℝ) < xLocal j ∧ xLocal j < 7 / 6 := fun j ↦ by
    have hbounds := (mem_rectBox.mp hx_mem) j
    refine ⟨lt_of_le_of_ne hbounds.1 fun heq ↦ ?_, lt_of_le_of_ne hbounds.2 fun heq ↦ ?_⟩
    · obtain ⟨L, hL, hg⟩ := ackley_update_deriv_five_sixths_neg hd hx_mem j
      obtain ⟨t, ht_oo, hlt⟩ := exists_lt_of_hasDerivAt_neg_right
        (by norm_num : (5 / 6 : ℝ) < 7 / 6) hL hg
      have hmin_t := isMinOn_iff.mp hx_min _ (update_mem_ackleyUnitBox hx_mem j ht_oo)
      rw [heq, Function.update_eq_self] at hlt; linarith
    · obtain ⟨L, hL, hg⟩ := ackley_update_deriv_seven_sixths_pos hd hx_mem j
      obtain ⟨t, ht_oo, hlt⟩ := exists_lt_of_hasDerivAt_pos_left
        (by norm_num : (5 / 6 : ℝ) < 7 / 6) hL hg
      have hmin_t := isMinOn_iff.mp hx_min _ (update_mem_ackleyUnitBox hx_mem j ht_oo)
      rw [← heq, Function.update_eq_self] at hlt; linarith
  have hx_ne : xLocal ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 ⟨0, hd⟩; simp only [Pi.zero_apply] at h00
    linarith [(hx_open ⟨0, hd⟩).1]
  have hx_le_ones := isMinOn_iff.mp hx_min _ (ones_mem_ackleyUnitBox d)
  have hlocal : IsLocalMin (ackley d) xLocal := by
    let U : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (5 / 6 : ℝ) (7 / 6)
    have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    exact Filter.eventually_of_mem (hU_open.mem_nhds fun i _ ↦ hx_open i) fun y hy ↦
      isMinOn_iff.mp hx_min y fun i ↦ Set.Ioo_subset_Icc_self (hy i (Set.mem_univ i))
  exact ⟨xLocal, ackleyUnitBox_subset_ackleyDomain d hx_mem, hx_open, hx_ne,
    ackley_pos_of_ne_zero hd hx_ne, hx_le_ones,
    hx_le_ones.trans_lt (ackley_ones_pos_and_lt_four hd).2, hx_min, hlocal⟩

/-- Multimodality theorem for all dimensions $d \ge 1$: the standard Ackley function admits a
strictly positive interior local minimum `xLocal` in
$(2/3, 4/3)^d \subseteq \mathrm{ackleyDomain}\,d$, distinct from the global minimum $0$. -/
theorem exists_strict_localMin_ackley_near_one {d : ℕ} (hd : 0 < d) :
    ∃ xLocal : Fin d → ℝ,
      xLocal ∈ ackleyDomain d ∧
      (∀ i : Fin d, (2 / 3 : ℝ) < xLocal i ∧ xLocal i < 4 / 3) ∧
      xLocal ≠ 0 ∧ 0 < ackley d xLocal ∧ IsLocalMin (ackley d) xLocal := by
  obtain ⟨xLocal, hx_dom, hx_open, hx_ne, hx_pos, _, _, _, hlocal⟩ :=
    exists_strict_localMin_ackley_near_one_tight hd
  exact ⟨xLocal, hx_dom, fun i ↦ ⟨by linarith [(hx_open i).1], by linarith [(hx_open i).2]⟩,
    hx_ne, hx_pos, hlocal⟩

/-- 4-dimensional Ackley multimodality check. -/
theorem exists_strict_localMin_ackley4D :
    ∃ xLocal : Fin 4 → ℝ,
      xLocal ∈ ackleyDomain 4 ∧ (∀ i : Fin 4, (2 / 3 : ℝ) < xLocal i ∧ xLocal i < 4 / 3) ∧
      xLocal ≠ 0 ∧ 0 < ackley4D xLocal ∧ IsLocalMin ackley4D xLocal := by
  rw [show ackley4D = ackley 4 from rfl]; exact exists_strict_localMin_ackley_near_one (by decide)

/-- 10-dimensional Ackley multimodality check. -/
theorem exists_strict_localMin_ackley10D :
    ∃ xLocal : Fin 10 → ℝ,
      xLocal ∈ ackleyDomain 10 ∧ (∀ i : Fin 10, (2 / 3 : ℝ) < xLocal i ∧ xLocal i < 4 / 3) ∧
      xLocal ≠ 0 ∧ 0 < ackley10D xLocal ∧ IsLocalMin ackley10D xLocal := by
  rw [show ackley10D = ackley 10 from rfl]; exact exists_strict_localMin_ackley_near_one (by decide)

/-- Exponential orthant multiplicity of local optima: for every $d \ge 1$, reflecting a positive
local minimum across all $2^d$ orthant sign vectors `Fin d → Bool` yields an injective family of
$2^d$ pairwise distinct strictly positive local minima of `ackley d` inside `ackleyDomain d`. -/
theorem exists_orthant_localMin_ackley {d : ℕ} (hd : 0 < d) :
    ∃ loc : (Fin d → Bool) → (Fin d → ℝ),
      Function.Injective loc ∧
      ∀ b : Fin d → Bool,
        loc b ∈ ackleyDomain d ∧ loc b ≠ 0 ∧ 0 < ackley d (loc b) ∧
          IsLocalMin (ackley d) (loc b) := by
  obtain ⟨xLocal, hx_dom, hx_open, _, hx_pos, _, _, _, hlocal⟩ :=
    exists_strict_localMin_ackley_near_one_tight hd
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let loc : (Fin d → Bool) → (Fin d → ℝ) := fun b i ↦ sgn (b i) * xLocal i
  have hsgn_abs : ∀ c : Bool, |sgn c| = 1 := fun c ↦ by cases c <;> norm_num [sgn]
  have hsgn_sq : ∀ c : Bool, sgn c * sgn c = 1 := fun c ↦ by cases c <;> norm_num [sgn]
  refine ⟨loc, ?_, fun b ↦ ?_⟩
  · intro b₁ b₂ hloc; ext i
    have hsgn := mul_right_cancel₀ (by linarith [(hx_open i).1] : xLocal i ≠ 0) (congrFun hloc i)
    cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp only [hb₁, hb₂, sgn] at hsgn ⊢
    all_goals norm_num at hsgn
  · have hmem : loc b ∈ ackleyDomain d := mem_ackleyDomain_iff_abs.mpr fun i ↦ by
      simpa [loc, abs_mul, hsgn_abs] using (mem_ackleyDomain_iff_abs.mp hx_dom) i
    have hne : loc b ≠ 0 := fun h0 ↦ by
      have h00 := congrFun h0 ⟨0, hd⟩
      have hxi_ne : xLocal ⟨0, hd⟩ ≠ 0 := by linarith [(hx_open ⟨0, hd⟩).1]
      rcases mul_eq_zero.mp h00 with hs0 | hx0
      · have habs := hsgn_abs (b ⟨0, hd⟩); rw [hs0, abs_zero] at habs; norm_num at habs
      · exact hxi_ne hx0
    have hval := ackley_signFlip d (fun i ↦ hsgn_abs (b i)) xLocal
    have hloc_min : IsLocalMin (ackley d) (loc b) := by
      let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun z i ↦ sgn (b i) * z i
      have hφ_idem : φ (loc b) = xLocal := by
        ext i; simp only [φ, loc, ← mul_assoc, hsgn_sq, one_mul]
      have htend : Filter.Tendsto φ (𝓝 (loc b)) (𝓝 xLocal) :=
        hφ_idem ▸ (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousAt
      refine (htend.eventually hlocal).mono fun z hz ↦ ?_
      linarith [hz, hval, ackley_signFlip d (fun i ↦ hsgn_abs (b i)) z]
    exact ⟨hmem, hne, hval ▸ hx_pos, hloc_min⟩

end AckleyMultimodality

end Papers.arxiv_2502_10778
