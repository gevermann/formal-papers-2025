module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Stefan Mazzadi, Carl D.
   Laird, Ignacio E. Grossmann, Joshua L. Pulsipher, "Event Constrained Programming",
   arXiv:2501.06353, https://arxiv.org/abs/2501.06353v1, DOI:
   https://doi.org/10.1016/j.compchemeng.2025.109145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Complementarity Reformulations and Smooth-Max MPCC Approximations

Pointwise mathematical programming with complementarity constraints (MPCC) representations of
binary indicator variables, exact max-complementarity reformulations, smooth-max NLP relaxations,
and Big-$M$ MPCC tolerance bounds for event-constrained optimization (`arXiv:2501.06353v1`,
Section 2.4 and Section 4.2.3), proved under standard Lean axioms.

## Main declarations

- **Binary complementarity representation**: `Papers.arxiv_2501_06353.IsMPCCBinary`,
  `Papers.arxiv_2501_06353.isMPCCBinary_iff_isBinary`,
  `Papers.arxiv_2501_06353.isMPCCBinary_iff_eq_pairs`,
  `Papers.arxiv_2501_06353.isMPCCBinary_iff_mul_eq_zero_and_add_eq_one`.
- **Exact max-complementarity reformulation**: `Papers.arxiv_2501_06353.maxCompResidual`,
  `Papers.arxiv_2501_06353.maxCompResidual_eq_min`,
  `Papers.arxiv_2501_06353.maxCompResidual_eq_zero_iff`,
  `Papers.arxiv_2501_06353.isMPCCBinary_iff_maxCompResidual`,
  `Papers.arxiv_2501_06353.isMPCCBinary_iff_maxCompResidual_eq_zero_and_add_eq_one`.
- **Printed smooth-max discrepancy and counterexamples**:
  `Papers.arxiv_2501_06353.printedSmoothMaxResidual`,
  `Papers.arxiv_2501_06353.printedSmoothMaxResidual_zero`,
  `Papers.arxiv_2501_06353.IsPrintedRelaxedMPCC`,
  `Papers.arxiv_2501_06353.printedSmoothMaxResidual_lt_zero`,
  `Papers.arxiv_2501_06353.printedSmoothMaxResidual_ne_zero`,
  `Papers.arxiv_2501_06353.printedSmoothMaxResidual_pos_neg_witness`,
  `Papers.arxiv_2501_06353.isPrintedRelaxedMPCC_half_of_le`,
  `Papers.arxiv_2501_06353.isPrintedRelaxedMPCC_half_self`,
  `Papers.arxiv_2501_06353.exists_nonbinary_isPrintedRelaxedMPCC_of_mem_Ioc`.
- **Repaired smooth-max residual, smoothness, and sharp convergence bounds**:
  `Papers.arxiv_2501_06353.smoothMaxResidual`, `Papers.arxiv_2501_06353.smoothMaxResidual_zero`,
  `Papers.arxiv_2501_06353.contDiff_smoothMaxResidual`,
  `Papers.arxiv_2501_06353.not_differentiableAt_smoothMaxResidual_zero`,
  `Papers.arxiv_2501_06353.smoothMaxResidual_eq_zero_iff_mul_eq`,
  `Papers.arxiv_2501_06353.min_sub_abs_div_two_le_smoothMaxResidual`,
  `Papers.arxiv_2501_06353.smoothMaxResidual_le_min`,
  `Papers.arxiv_2501_06353.abs_smoothMaxResidual_sub_min_le`,
  `Papers.arxiv_2501_06353.IsSmoothMaxMPCC`,
  `Papers.arxiv_2501_06353.IsSmoothMaxMPCC.min_le`,
  `Papers.arxiv_2501_06353.IsSmoothMaxMPCC.mul_le`,
  `Papers.arxiv_2501_06353.IsSmoothMaxMPCC.binary_dist_le`,
  `Papers.arxiv_2501_06353.IsSmoothMaxMPCC.min_abs_binary_dist_le`,
  `Papers.arxiv_2501_06353.not_isSmoothMaxMPCC_half_of_lt`,
  `Papers.arxiv_2501_06353.isSmoothMaxMPCC_zero_iff_isMPCCBinary`,
  `Papers.arxiv_2501_06353.IsMPCCBinary.isSmoothMaxMPCC_of_abs_div_two_le`,
  `Papers.arxiv_2501_06353.exists_isMPCCBinary_and_isSmoothMaxMPCC`.
- **Pointwise Big-$M$ MPCC exactness and tolerance-proportional violation**:
  `Papers.arxiv_2501_06353.IsPointwiseMPCCBigM`,
  `Papers.arxiv_2501_06353.isPointwiseMPCCBigM_zero_iff`,
  `Papers.arxiv_2501_06353.IsPointwiseMPCCBigM.le_or_le_mul_tolerance`,
  `Papers.arxiv_2501_06353.isPointwiseMPCCBigM_mul_eps_of_abs_div_two_le`,
  `Papers.arxiv_2501_06353.exists_isPointwiseMPCCBigM_violating`,
  `Papers.arxiv_2501_06353.exists_isPointwiseMPCCBigM_violating_of_abs_div_two_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.06353v1`):
- `\label{sec:mpcc}`, `\eqref{eq:complementarity_constraints}`, and
  `\eqref{eq:binary_complementarity_constraints}` (lines 375--395):
  `IsMPCCBinary`, `isMPCCBinary_iff_isBinary`.
- `\eqref{eq:max_cc_reformulation}` (lines 397--400): `maxCompResidual`,
  `maxCompResidual_eq_min`, `maxCompResidual_eq_zero_iff`, `isMPCCBinary_iff_maxCompResidual`.
- `\eqref{eq:max_cc_approximation}` and `\eqref{eq:binary_complementarity_constraints_approx}`
  (lines 401--417): `printedSmoothMaxResidual`, `IsPrintedRelaxedMPCC`, `smoothMaxResidual`,
  `contDiff_smoothMaxResidual`, `IsSmoothMaxMPCC`, `IsSmoothMaxMPCC.binary_dist_le`,
  `isSmoothMaxMPCC_zero_iff_isMPCCBinary`.
- `\label{sec:infinte_mpcc}`, `\eqref{eq:bigm_mpcc}`, and tolerance-violation discussion
  (lines 791--818): `IsPointwiseMPCCBigM`, `isPointwiseMPCCBigM_zero_iff`,
  `IsPointwiseMPCCBigM.le_or_le_mul_tolerance`, `exists_isPointwiseMPCCBigM_violating`.

## Formalization Notes

- **Typographical sign inside the square root in `\eqref{eq:max_cc_approximation}` and
  `\eqref{eq:binary_complementarity_constraints_approx}` (`main.tex`, lines 403 and 411)**:
  Smoothing $\max(0, x) \approx \frac{1}{2}(x + \sqrt{x^2 + \delta^2})$ at $x = y^1 - y^0$ in
  $y^1 - \max(0, y^1 - y^0)$ gives $\frac{1}{2}(y^1 + y^0 - \sqrt{(y^1 - y^0)^2 + \delta^2})$
  (`smoothMaxResidual`), whereas `\eqref{eq:max_cc_approximation}` and
  `\eqref{eq:binary_complementarity_constraints_approx}` print $(y^1 + y^0)^2 + \delta^2$ under the
  radical (`printedSmoothMaxResidual`). With $(y^1 + y^0)^2 + \delta^2$:
  (1) for $\delta \neq 0$, `printedSmoothMaxResidual δ y₀ y₁ < 0` on all of $\mathbb{R}^2$, making
  `= 0` in `\eqref{eq:max_cc_approximation}` unsatisfiable (`printedSmoothMaxResidual_lt_zero`);
  (2) at $\delta = 0$, the printed residual vanishes whenever $y_0 + y_1 \ge 0$, so $(1/2, 1/2)$
  satisfies `y₀ + y₁ = 1` and zero residual (`printedSmoothMaxResidual_pos_neg_witness`); and
  (3) for every $\varepsilon \in (0, 1]$ and $0 \le \delta \le 2\sqrt{\varepsilon}$ (in particular
  $\delta = \varepsilon$), $(1/2, 1/2)$ satisfies `IsPrintedRelaxedMPCC`
  (`isPrintedRelaxedMPCC_half_of_le`). Replacing $(y^1 + y^0)^2$ by $(y^1 - y^0)^2$ restores
  $|\delta|/2$ sandwich bounds and $O(\varepsilon + |\delta|)$ convergence to $\{0, 1\}$.
-/

public section

namespace Papers.arxiv_2501_06353

/-! ### 1. Binary Complementarity Representation -/

section BinaryComplementarity

/-- Pointwise binary complementarity constraints for continuous complementary indicators
`(y₀, y₁) ∈ ℝ²`: nonnegativity `0 ≤ y₀` and `0 ≤ y₁`, complementarity `y₀ * y₁ = 0`,
exclusivity `y₀ + y₁ = 1`, and unit upper bounds `y₀ ≤ 1` and `y₁ ≤ 1`. -/
def IsMPCCBinary (y₀ y₁ : ℝ) : Prop :=
  0 ≤ y₀ ∧ 0 ≤ y₁ ∧ y₀ * y₁ = 0 ∧ y₀ + y₁ = 1 ∧ y₀ ≤ 1 ∧ y₁ ≤ 1

lemma isMPCCBinary_def (y₀ y₁ : ℝ) :
    IsMPCCBinary y₀ y₁ = (0 ≤ y₀ ∧ 0 ≤ y₁ ∧ y₀ * y₁ = 0 ∧ y₀ + y₁ = 1 ∧ y₀ ≤ 1 ∧ y₁ ≤ 1) := by rfl

@[simp, grind =]
lemma isMPCCBinary_iff (y₀ y₁ : ℝ) :
    IsMPCCBinary y₀ y₁ ↔ 0 ≤ y₀ ∧ 0 ≤ y₁ ∧ y₀ * y₁ = 0 ∧ y₀ + y₁ = 1 ∧ y₀ ≤ 1 ∧ y₁ ≤ 1 := by
  exact Iff.rfl

lemma IsMPCCBinary.nonneg_left {y₀ y₁ : ℝ} (h : IsMPCCBinary y₀ y₁) : 0 ≤ y₀ := by exact h.1
lemma IsMPCCBinary.nonneg_right {y₀ y₁ : ℝ} (h : IsMPCCBinary y₀ y₁) : 0 ≤ y₁ := by exact h.2.1
lemma IsMPCCBinary.mul_eq_zero {y₀ y₁ : ℝ} (h : IsMPCCBinary y₀ y₁) : y₀ * y₁ = 0 := by
  exact h.2.2.1
lemma IsMPCCBinary.add_eq_one {y₀ y₁ : ℝ} (h : IsMPCCBinary y₀ y₁) : y₀ + y₁ = 1 := by
  exact h.2.2.2.1
lemma IsMPCCBinary.le_one_left {y₀ y₁ : ℝ} (h : IsMPCCBinary y₀ y₁) : y₀ ≤ 1 := by
  exact h.2.2.2.2.1
lemma IsMPCCBinary.le_one_right {y₀ y₁ : ℝ} (h : IsMPCCBinary y₀ y₁) : y₁ ≤ 1 := by
  exact h.2.2.2.2.2

/-- `IsMPCCBinary` is symmetric in its two arguments. -/
theorem IsMPCCBinary.symm {y₀ y₁ : ℝ} (h : IsMPCCBinary y₀ y₁) : IsMPCCBinary y₁ y₀ :=
  ⟨h.nonneg_right, h.nonneg_left, by rw [mul_comm, h.mul_eq_zero],
    by rw [add_comm, h.add_eq_one], h.le_one_right, h.le_one_left⟩

/-- Symmetry equivalence for `IsMPCCBinary`. -/
theorem isMPCCBinary_comm {y₀ y₁ : ℝ} : IsMPCCBinary y₀ y₁ ↔ IsMPCCBinary y₁ y₀ :=
  ⟨IsMPCCBinary.symm, IsMPCCBinary.symm⟩

/-- The pair `(1, 0)` satisfies `IsMPCCBinary`. -/
theorem isMPCCBinary_one_zero : IsMPCCBinary 1 0 := by simp

/-- The pair `(0, 1)` satisfies `IsMPCCBinary`. -/
theorem isMPCCBinary_zero_one : IsMPCCBinary 0 1 := by simp

/-- The continuous complementarity system `IsMPCCBinary y₀ y₁` holds if and only if `y₁` is a
binary scalar (`y₁ ∈ {0, 1}`) and `y₀ = 1 - y₁`. -/
theorem isMPCCBinary_iff_isBinary {y₀ y₁ : ℝ} :
    IsMPCCBinary y₀ y₁ ↔ Optimization.IsBinary y₁ ∧ y₀ = 1 - y₁ := by
  rw [isMPCCBinary_iff, Optimization.isBinary_iff]
  refine ⟨fun ⟨_, _, hmul, hadd, _, _⟩ ↦ ?_, by rintro ⟨rfl | rfl, rfl⟩ <;> norm_num⟩
  rcases mul_eq_zero.mp hmul with rfl | rfl <;>
    [exact ⟨Or.inr (by linarith), by linarith⟩; exact ⟨Or.inl rfl, by linarith⟩]

/-- If `IsMPCCBinary y₀ y₁`, then `y₁` is binary. -/
theorem IsMPCCBinary.isBinary_right {y₀ y₁ : ℝ} (h : IsMPCCBinary y₀ y₁) :
    Optimization.IsBinary y₁ := (isMPCCBinary_iff_isBinary.mp h).1

/-- If `IsMPCCBinary y₀ y₁`, then `y₀` is binary. -/
theorem IsMPCCBinary.isBinary_left {y₀ y₁ : ℝ} (h : IsMPCCBinary y₀ y₁) :
    Optimization.IsBinary y₀ := h.symm.isBinary_right

/-- `IsMPCCBinary y₀ y₁` holds if and only if `(y₀, y₁) = (1, 0)` or `(y₀, y₁) = (0, 1)`. -/
theorem isMPCCBinary_iff_eq_pairs {y₀ y₁ : ℝ} :
    IsMPCCBinary y₀ y₁ ↔ (y₀ = 1 ∧ y₁ = 0) ∨ (y₀ = 0 ∧ y₁ = 1) := by
  rw [isMPCCBinary_iff_isBinary, Optimization.isBinary_iff]
  constructor
  · rintro ⟨rfl | rfl, rfl⟩ <;> [exact Or.inl ⟨by norm_num, rfl⟩; exact Or.inr ⟨by norm_num, rfl⟩]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Complementarity `y₀ * y₁ = 0` together with exclusivity `y₀ + y₁ = 1` already forces the box
bounds `0 ≤ y₀ ≤ 1` and `0 ≤ y₁ ≤ 1`, so `IsMPCCBinary y₀ y₁ ↔ y₀ * y₁ = 0 ∧ y₀ + y₁ = 1`. -/
theorem isMPCCBinary_iff_mul_eq_zero_and_add_eq_one {y₀ y₁ : ℝ} :
    IsMPCCBinary y₀ y₁ ↔ y₀ * y₁ = 0 ∧ y₀ + y₁ = 1 := by
  rw [isMPCCBinary_iff_eq_pairs]
  refine ⟨by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num, fun ⟨hmul, hadd⟩ ↦ ?_⟩
  rcases mul_eq_zero.mp hmul with rfl | rfl
  · exact Or.inr ⟨rfl, by linarith⟩
  · exact Or.inl ⟨by linarith, rfl⟩

end BinaryComplementarity

/-! ### 2. Exact Max-Complementarity Reformulation -/

section MaxComplementarity

/-- Exact nonsmooth max-complementarity residual `y₁ - max 0 (y₁ - y₀)`. -/
def maxCompResidual (y₀ y₁ : ℝ) : ℝ := y₁ - max 0 (y₁ - y₀)

lemma maxCompResidual_def (y₀ y₁ : ℝ) : maxCompResidual y₀ y₁ = y₁ - max 0 (y₁ - y₀) := by rfl

/-- For all real scalars `y₀, y₁`, `y₁ - max 0 (y₁ - y₀) = min y₀ y₁`. -/
@[simp, grind =]
theorem maxCompResidual_eq_min (y₀ y₁ : ℝ) : maxCompResidual y₀ y₁ = min y₀ y₁ := by
  rw [maxCompResidual_def]
  rcases le_total y₀ y₁ with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), min_eq_left h]; ring
  · rw [max_eq_left (sub_nonpos.mpr h), min_eq_right h, sub_zero]

/-- `maxCompResidual` is symmetric in `y₀` and `y₁`. -/
theorem maxCompResidual_comm (y₀ y₁ : ℝ) : maxCompResidual y₀ y₁ = maxCompResidual y₁ y₀ := by
  simp only [maxCompResidual_eq_min, min_comm]

/-- On the nonnegative orthant `0 ≤ y₀, 0 ≤ y₁`, `maxCompResidual y₀ y₁` is nonnegative. -/
theorem maxCompResidual_nonneg {y₀ y₁ : ℝ} (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) :
    0 ≤ maxCompResidual y₀ y₁ := by
  rw [maxCompResidual_eq_min]; exact le_min hy₀ hy₁

/-- On the nonnegative orthant `0 ≤ y₀` and `0 ≤ y₁`, `maxCompResidual y₀ y₁ = 0` holds if and
only if `y₀ * y₁ = 0`. -/
theorem maxCompResidual_eq_zero_iff {y₀ y₁ : ℝ} (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) :
    maxCompResidual y₀ y₁ = 0 ↔ y₀ * y₁ = 0 := by
  rw [maxCompResidual_eq_min, mul_eq_zero]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · rcases min_choice y₀ y₁ with h | h <;> [exact Or.inl (h ▸ hmin); exact Or.inr (h ▸ hmin)]
  · rintro (rfl | rfl) <;> [exact min_eq_left hy₁; exact min_eq_right hy₀]

/-- Replacing bilinear complementarity `y₀ * y₁ = 0` in `IsMPCCBinary` by the max-complementarity
equation `maxCompResidual y₀ y₁ = 0` yields an equivalent binary representation. -/
theorem isMPCCBinary_iff_maxCompResidual {y₀ y₁ : ℝ} :
    IsMPCCBinary y₀ y₁ ↔
      0 ≤ y₀ ∧ 0 ≤ y₁ ∧ maxCompResidual y₀ y₁ = 0 ∧ y₀ + y₁ = 1 ∧ y₀ ≤ 1 ∧ y₁ ≤ 1 := by
  rw [isMPCCBinary_iff]
  exact ⟨fun ⟨hy₀, hy₁, hmul, hadd, hle₀, hle₁⟩ ↦
      ⟨hy₀, hy₁, (maxCompResidual_eq_zero_iff hy₀ hy₁).mpr hmul, hadd, hle₀, hle₁⟩,
    fun ⟨hy₀, hy₁, hmax, hadd, hle₀, hle₁⟩ ↦
      ⟨hy₀, hy₁, (maxCompResidual_eq_zero_iff hy₀ hy₁).mp hmax, hadd, hle₀, hle₁⟩⟩

/-- Minimal max-complementarity characterization: `maxCompResidual y₀ y₁ = 0` and `y₀ + y₁ = 1`
already force `IsMPCCBinary y₀ y₁` without separate box-bound assumptions. -/
theorem isMPCCBinary_iff_maxCompResidual_eq_zero_and_add_eq_one {y₀ y₁ : ℝ} :
    IsMPCCBinary y₀ y₁ ↔ maxCompResidual y₀ y₁ = 0 ∧ y₀ + y₁ = 1 := by
  rw [isMPCCBinary_iff_eq_pairs, maxCompResidual_eq_min]
  refine ⟨by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp, fun ⟨hmin, hadd⟩ ↦ ?_⟩
  rcases min_choice y₀ y₁ with h | h
  · exact Or.inr ⟨h ▸ hmin, by linarith [h ▸ hmin]⟩
  · exact Or.inl ⟨by linarith [h ▸ hmin], h ▸ hmin⟩

end MaxComplementarity

/-! ### 3. Printed Smooth-Max Discrepancy and Repaired Smooth-Max Convergence -/

section PrintedSmoothMaxErratum

/-- Literal smooth-max residual expression `(1 / 2) * (y₁ + y₀ - √((y₁ + y₀)² + δ²))` with
`(y₁ + y₀)²` inside the radical. -/
noncomputable def printedSmoothMaxResidual (δ y₀ y₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (y₁ + y₀ - Real.sqrt ((y₁ + y₀) ^ 2 + δ ^ 2))

lemma printedSmoothMaxResidual_def (δ y₀ y₁ : ℝ) :
    printedSmoothMaxResidual δ y₀ y₁ =
      (1 / 2 : ℝ) * (y₁ + y₀ - Real.sqrt ((y₁ + y₀) ^ 2 + δ ^ 2)) := by rfl

/-- At `δ = 0`, `printedSmoothMaxResidual 0 y₀ y₁` collapses to `min (y₀ + y₁) 0`. -/
@[simp, grind =]
theorem printedSmoothMaxResidual_zero (y₀ y₁ : ℝ) :
    printedSmoothMaxResidual 0 y₀ y₁ = min (y₀ + y₁) 0 := by
  rw [printedSmoothMaxResidual_def]
  have hsq : (y₁ + y₀) ^ 2 + (0 : ℝ) ^ 2 = (y₀ + y₁) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs]
  rcases le_total 0 (y₀ + y₁) with h | h
  · rw [abs_of_nonneg h, min_eq_right h]; ring
  · rw [abs_of_nonpos h, min_eq_left h]; ring

/-- At `δ = 0`, `printedSmoothMaxResidual 0 y₀ y₁ = 0` identically whenever `0 ≤ y₀ + y₁`. -/
theorem printedSmoothMaxResidual_zero_eq_zero_of_add_nonneg {y₀ y₁ : ℝ} (hs : 0 ≤ y₀ + y₁) :
    printedSmoothMaxResidual 0 y₀ y₁ = 0 := by
  rw [printedSmoothMaxResidual_zero, min_eq_right hs]

/-- Relaxed MPCC feasibility predicate using the literal `printedSmoothMaxResidual` expression. -/
def IsPrintedRelaxedMPCC (δ ε y₀ y₁ : ℝ) : Prop :=
  -ε ≤ printedSmoothMaxResidual δ y₀ y₁ ∧ printedSmoothMaxResidual δ y₀ y₁ ≤ ε ∧
    1 - ε ≤ y₀ + y₁ ∧ y₀ + y₁ ≤ 1 + ε ∧ 0 ≤ y₀ ∧ y₀ ≤ 1 ∧ 0 ≤ y₁ ∧ y₁ ≤ 1

lemma isPrintedRelaxedMPCC_def (δ ε y₀ y₁ : ℝ) :
    IsPrintedRelaxedMPCC δ ε y₀ y₁ =
      (-ε ≤ printedSmoothMaxResidual δ y₀ y₁ ∧ printedSmoothMaxResidual δ y₀ y₁ ≤ ε ∧
        1 - ε ≤ y₀ + y₁ ∧ y₀ + y₁ ≤ 1 + ε ∧ 0 ≤ y₀ ∧ y₀ ≤ 1 ∧ 0 ≤ y₁ ∧ y₁ ≤ 1) := by rfl

@[simp, grind =]
lemma isPrintedRelaxedMPCC_iff (δ ε y₀ y₁ : ℝ) :
    IsPrintedRelaxedMPCC δ ε y₀ y₁ ↔
      -ε ≤ printedSmoothMaxResidual δ y₀ y₁ ∧ printedSmoothMaxResidual δ y₀ y₁ ≤ ε ∧
        1 - ε ≤ y₀ + y₁ ∧ y₀ + y₁ ≤ 1 + ε ∧ 0 ≤ y₀ ∧ y₀ ≤ 1 ∧ 0 ≤ y₁ ∧ y₁ ≤ 1 := by exact Iff.rfl

/-- At `δ = 0`, the interior midpoint `(y₀, y₁) = (1 / 2, 1 / 2)` satisfies
`printedSmoothMaxResidual 0 (1 / 2) (1 / 2) = 0` and `y₀ + y₁ = 1`, yet violates both
`IsMPCCBinary (1 / 2) (1 / 2)` and `Optimization.IsBinary (1 / 2)`. -/
theorem printedSmoothMaxResidual_pos_neg_witness :
    printedSmoothMaxResidual 0 (1 / 2) (1 / 2) = 0 ∧ (1 / 2 : ℝ) + 1 / 2 = 1 ∧
      ¬ IsMPCCBinary (1 / 2) (1 / 2) ∧ ¬ Optimization.IsBinary (1 / 2) := by
  refine ⟨by rw [printedSmoothMaxResidual_zero]; norm_num, by norm_num, ?_, ?_⟩
  · rw [isMPCCBinary_iff]; norm_num
  · rw [Optimization.isBinary_iff]; norm_num

/-- For every tolerance `ε ∈ (0, 1]` and every `δ` with `0 ≤ δ ≤ 2 * √ε`, the non-binary midpoint
`(1 / 2, 1 / 2)` satisfies `IsPrintedRelaxedMPCC δ ε (1 / 2) (1 / 2)`. -/
theorem isPrintedRelaxedMPCC_half_of_le {δ ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 2 * Real.sqrt ε) :
    IsPrintedRelaxedMPCC δ ε (1 / 2) (1 / 2) := by
  have hε0 : 0 ≤ ε := hε.1.le
  rw [isPrintedRelaxedMPCC_iff, printedSmoothMaxResidual_def,
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1), one_pow]
  have hge1 : 1 ≤ Real.sqrt (1 + δ ^ 2) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg δ]))
  have hδsq : δ ^ 2 ≤ 4 * ε := by nlinarith [Real.sq_sqrt hε0, Real.sqrt_nonneg ε]
  have hle_sqrt : Real.sqrt (1 + δ ^ 2) ≤ 1 + 2 * ε :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by norm_num⟩

/-- Setting `δ = ε` for any `ε ∈ (0, 1]` satisfies `IsPrintedRelaxedMPCC ε ε (1 / 2) (1 / 2)`,
so shrinking `δ = ε → 0⁺` never excludes `(1 / 2, 1 / 2)`. -/
theorem isPrintedRelaxedMPCC_half_self {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    IsPrintedRelaxedMPCC ε ε (1 / 2) (1 / 2) :=
  isPrintedRelaxedMPCC_half_of_le hε hε.1.le
    (by nlinarith [Real.sq_sqrt hε.1.le, Real.sqrt_nonneg ε, Real.sqrt_le_one.mpr hε.2])

/-- For every `ε ∈ (0, 1]`, there exist `y₀, y₁ ∈ [0, 1]` and `δ ∈ (0, ε]` satisfying
`IsPrintedRelaxedMPCC δ ε y₀ y₁` while `y₀ * y₁ = 1 / 4` and `¬ Optimization.IsBinary y₁`. -/
theorem exists_nonbinary_isPrintedRelaxedMPCC_of_mem_Ioc {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ y₀ y₁ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ IsPrintedRelaxedMPCC δ ε y₀ y₁ ∧
      y₀ * y₁ = 1 / 4 ∧ ¬ Optimization.IsBinary y₁ :=
  ⟨1 / 2, 1 / 2, ε, hε.1, le_rfl, isPrintedRelaxedMPCC_half_self hε, by norm_num,
    by rw [Optimization.isBinary_iff]; norm_num⟩

/-- Whenever `δ ≠ 0`, `printedSmoothMaxResidual δ y₀ y₁ < 0` for all `y₀, y₁ : ℝ` (and in
particular whenever `0 ≤ y₀ + y₁`). -/
theorem printedSmoothMaxResidual_lt_zero {δ : ℝ} (hδ : δ ≠ 0) (y₀ y₁ : ℝ) :
    printedSmoothMaxResidual δ y₀ y₁ < 0 := by
  rw [printedSmoothMaxResidual_def]
  have hlt : |y₁ + y₀| < Real.sqrt ((y₁ + y₀) ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_ne_zero hδ))
  linarith [le_abs_self (y₁ + y₀)]

/-- Whenever `δ ≠ 0`, the equation `printedSmoothMaxResidual δ y₀ y₁ = 0` has no real solutions. -/
theorem printedSmoothMaxResidual_ne_zero {δ : ℝ} (hδ : δ ≠ 0) (y₀ y₁ : ℝ) :
    printedSmoothMaxResidual δ y₀ y₁ ≠ 0 :=
  (printedSmoothMaxResidual_lt_zero hδ y₀ y₁).ne

end PrintedSmoothMaxErratum

section SmoothMaxConvergence

/-- Repaired Chen–Harker–Kanzow–Smale smooth-max complementarity residual
`(1 / 2) * (y₁ + y₀ - √((y₁ - y₀)² + δ²))`, obtained by smoothing `max(0, x)` as
`(1 / 2) * (x + √(x² + δ²))` at `x = y₁ - y₀` inside `y₁ - max(0, y₁ - y₀)`. -/
noncomputable def smoothMaxResidual (δ y₀ y₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (y₁ + y₀ - Real.sqrt ((y₁ - y₀) ^ 2 + δ ^ 2))

lemma smoothMaxResidual_def (δ y₀ y₁ : ℝ) :
    smoothMaxResidual δ y₀ y₁ =
      (1 / 2 : ℝ) * (y₁ + y₀ - Real.sqrt ((y₁ - y₀) ^ 2 + δ ^ 2)) := by rfl

private lemma half_add_sub_abs_eq_min (y₀ y₁ : ℝ) :
    (1 / 2 : ℝ) * (y₁ + y₀ - |y₁ - y₀|) = min y₀ y₁ := by
  rcases le_total y₀ y₁ with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_left h]; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_right h]; ring

/-- At `δ = 0`, `smoothMaxResidual 0 y₀ y₁` equals `min y₀ y₁`. -/
@[simp, grind =]
theorem smoothMaxResidual_zero (y₀ y₁ : ℝ) : smoothMaxResidual 0 y₀ y₁ = min y₀ y₁ := by
  rw [smoothMaxResidual_def]
  have hsq : (y₁ - y₀) ^ 2 + (0 : ℝ) ^ 2 = (y₁ - y₀) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs, half_add_sub_abs_eq_min]

/-- At `δ = 0`, `smoothMaxResidual 0 y₀ y₁` agrees identically with `maxCompResidual y₀ y₁`. -/
theorem smoothMaxResidual_zero_eq_maxCompResidual (y₀ y₁ : ℝ) :
    smoothMaxResidual 0 y₀ y₁ = maxCompResidual y₀ y₁ := by
  rw [smoothMaxResidual_zero, maxCompResidual_eq_min]

/-- `smoothMaxResidual δ` is symmetric in `y₀` and `y₁`. -/
theorem smoothMaxResidual_comm (δ y₀ y₁ : ℝ) :
    smoothMaxResidual δ y₀ y₁ = smoothMaxResidual δ y₁ y₀ := by
  rw [smoothMaxResidual_def, smoothMaxResidual_def]
  have hsq : (y₁ - y₀) ^ 2 = (y₀ - y₁) ^ 2 := by ring
  rw [hsq, add_comm y₁ y₀]

/-- Along the diagonal `y₀ = y₁ = y`, `smoothMaxResidual δ y y = y - |δ| / 2`. -/
theorem smoothMaxResidual_self (δ y : ℝ) : smoothMaxResidual δ y y = y - |δ| / 2 := by
  rw [smoothMaxResidual_def, sub_self]
  have hsq : (0 : ℝ) ^ 2 + δ ^ 2 = δ ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs]; ring

/-- For every nonzero tolerance `δ ≠ 0` and smoothness order `n`, `(y₀, y₁) ↦ smoothMaxResidual δ`
is `C^n` (in particular `C^∞`, ensuring continuous first- and second-order derivatives). -/
theorem contDiff_smoothMaxResidual {δ : ℝ} (hδ : δ ≠ 0) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ smoothMaxResidual δ p.1 p.2) := by
  have hrad : ContDiff ℝ n (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2 + δ ^ 2) :=
    ((contDiff_snd.sub contDiff_fst).pow 2).add contDiff_const
  have hne : ∀ p : ℝ × ℝ, (p.2 - p.1) ^ 2 + δ ^ 2 ≠ 0 := fun p ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hδ)).ne'
  exact contDiff_const.mul ((contDiff_snd.add contDiff_fst).sub (hrad.sqrt hne))

/-- At `δ = 0`, `y₁ ↦ smoothMaxResidual 0 0 y₁` is not differentiable at `y₁ = 0`, showing that
`δ ≠ 0` is necessary for smoothness. -/
theorem not_differentiableAt_smoothMaxResidual_zero :
    ¬ DifferentiableAt ℝ (fun y₁ : ℝ ↦ smoothMaxResidual 0 0 y₁) 0 := by
  intro hf
  have hd : HasDerivAt (fun y₁ : ℝ ↦ min (0 : ℝ) y₁)
      (deriv (fun y₁ : ℝ ↦ smoothMaxResidual 0 0 y₁) 0) 0 := by
    simpa only [smoothMaxResidual_zero] using hf.hasDerivAt
  have hright : HasDerivWithinAt (fun y₁ : ℝ ↦ min (0 : ℝ) y₁) 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)).congr
      (fun x hx ↦ min_eq_left hx) (by simp)
  have hleft : HasDerivWithinAt (fun y₁ : ℝ ↦ min (0 : ℝ) y₁) 1 (Set.Iic 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Iic (0 : ℝ))).congr
      (fun x hx ↦ min_eq_right hx) (by simp)
  have eq0 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici 0 0 le_rfl) hd.hasDerivWithinAt hright
  have eq1 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Iic 0 0 le_rfl) hd.hasDerivWithinAt hleft
  linarith

/-- Whenever `0 ≤ y₀ + y₁`, the repaired smooth-max equation `smoothMaxResidual δ y₀ y₁ = 0` holds
if and only if `(y₀, y₁)` lies on the smoothed complementarity hyperbola `y₀ * y₁ = δ ^ 2 / 4`. -/
theorem smoothMaxResidual_eq_zero_iff_mul_eq {δ y₀ y₁ : ℝ} (hs : 0 ≤ y₀ + y₁) :
    smoothMaxResidual δ y₀ y₁ = 0 ↔ y₀ * y₁ = δ ^ 2 / 4 := by
  rw [smoothMaxResidual_def]
  have hnonneg : 0 ≤ (y₁ - y₀) ^ 2 + δ ^ 2 := by positivity
  refine ⟨fun h0 ↦ ?_, fun hmul ↦ ?_⟩
  · have hsqrt : Real.sqrt ((y₁ - y₀) ^ 2 + δ ^ 2) = y₁ + y₀ := by linarith
    have hsq : (y₁ - y₀) ^ 2 + δ ^ 2 = (y₁ + y₀) ^ 2 := by rw [← Real.sq_sqrt hnonneg, hsqrt]
    linarith
  · have hsq : (y₁ - y₀) ^ 2 + δ ^ 2 = (y₀ + y₁) ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq hs]; ring

/-- Sharp lower bound `min y₀ y₁ - |δ| / 2 ≤ smoothMaxResidual δ y₀ y₁` for all `δ, y₀, y₁ : ℝ`. -/
theorem min_sub_abs_div_two_le_smoothMaxResidual (δ y₀ y₁ : ℝ) :
    min y₀ y₁ - |δ| / 2 ≤ smoothMaxResidual δ y₀ y₁ := by
  rw [smoothMaxResidual_def, ← half_add_sub_abs_eq_min]
  have hrad : Real.sqrt ((y₁ - y₀) ^ 2 + δ ^ 2) ≤ |y₁ - y₀| + |δ| := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |y₁ - y₀| + |δ|)]
    have hprod : 0 ≤ 2 * |y₁ - y₀| * |δ| := by positivity
    exact Real.sqrt_le_sqrt (by nlinarith [sq_abs (y₁ - y₀), sq_abs δ])
  linarith

/-- Sharp upper bound `smoothMaxResidual δ y₀ y₁ ≤ min y₀ y₁` for all `δ, y₀, y₁ : ℝ`. -/
theorem smoothMaxResidual_le_min (δ y₀ y₁ : ℝ) :
    smoothMaxResidual δ y₀ y₁ ≤ min y₀ y₁ := by
  rw [smoothMaxResidual_def, ← half_add_sub_abs_eq_min]
  have hrad : |y₁ - y₀| ≤ Real.sqrt ((y₁ - y₀) ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
  linarith

/-- Uniform approximation bound: `smoothMaxResidual δ` approximates `min y₀ y₁` uniformly on `ℝ²`
within `|δ| / 2`. -/
theorem abs_smoothMaxResidual_sub_min_le (δ y₀ y₁ : ℝ) :
    |smoothMaxResidual δ y₀ y₁ - min y₀ y₁| ≤ |δ| / 2 := by
  rw [abs_le]
  exact ⟨by linarith [min_sub_abs_div_two_le_smoothMaxResidual δ y₀ y₁],
    by linarith [smoothMaxResidual_le_min δ y₀ y₁, abs_nonneg δ]⟩

/-- Repaired relaxed smooth-max MPCC binary complementarity constraints with smoothing parameter
`δ` and relaxation tolerance `ε`. -/
def IsSmoothMaxMPCC (δ ε y₀ y₁ : ℝ) : Prop :=
  -ε ≤ smoothMaxResidual δ y₀ y₁ ∧ smoothMaxResidual δ y₀ y₁ ≤ ε ∧
    1 - ε ≤ y₀ + y₁ ∧ y₀ + y₁ ≤ 1 + ε ∧ 0 ≤ y₀ ∧ y₀ ≤ 1 ∧ 0 ≤ y₁ ∧ y₁ ≤ 1

lemma isSmoothMaxMPCC_def (δ ε y₀ y₁ : ℝ) :
    IsSmoothMaxMPCC δ ε y₀ y₁ =
      (-ε ≤ smoothMaxResidual δ y₀ y₁ ∧ smoothMaxResidual δ y₀ y₁ ≤ ε ∧
        1 - ε ≤ y₀ + y₁ ∧ y₀ + y₁ ≤ 1 + ε ∧ 0 ≤ y₀ ∧ y₀ ≤ 1 ∧ 0 ≤ y₁ ∧ y₁ ≤ 1) := by rfl

@[simp, grind =]
lemma isSmoothMaxMPCC_iff (δ ε y₀ y₁ : ℝ) :
    IsSmoothMaxMPCC δ ε y₀ y₁ ↔
      -ε ≤ smoothMaxResidual δ y₀ y₁ ∧ smoothMaxResidual δ y₀ y₁ ≤ ε ∧
        1 - ε ≤ y₀ + y₁ ∧ y₀ + y₁ ≤ 1 + ε ∧ 0 ≤ y₀ ∧ y₀ ≤ 1 ∧ 0 ≤ y₁ ∧ y₁ ≤ 1 := by exact Iff.rfl

/-- `IsSmoothMaxMPCC` is symmetric in `y₀` and `y₁`. -/
theorem IsSmoothMaxMPCC.symm {δ ε y₀ y₁ : ℝ} (h : IsSmoothMaxMPCC δ ε y₀ y₁) :
    IsSmoothMaxMPCC δ ε y₁ y₀ := by
  rw [isSmoothMaxMPCC_iff] at h ⊢
  rcases h with ⟨h1, h2, h3, h4, hy₀0, hy₀1, hy₁0, hy₁1⟩
  rw [smoothMaxResidual_comm δ y₁ y₀, add_comm y₁ y₀]
  exact ⟨h1, h2, h3, h4, hy₁0, hy₁1, hy₀0, hy₀1⟩

/-- Symmetry equivalence for `IsSmoothMaxMPCC`. -/
theorem isSmoothMaxMPCC_comm {δ ε y₀ y₁ : ℝ} :
    IsSmoothMaxMPCC δ ε y₀ y₁ ↔ IsSmoothMaxMPCC δ ε y₁ y₀ :=
  ⟨IsSmoothMaxMPCC.symm, IsSmoothMaxMPCC.symm⟩

/-- Feasibility of `IsSmoothMaxMPCC δ ε y₀ y₁` implies `0 ≤ ε`. -/
theorem IsSmoothMaxMPCC.eps_nonneg {δ ε y₀ y₁ : ℝ} (h : IsSmoothMaxMPCC δ ε y₀ y₁) : 0 ≤ ε := by
  rw [isSmoothMaxMPCC_iff] at h; linarith [h.1, h.2.1]

/-- Increasing the relaxation tolerance `ε` preserves `IsSmoothMaxMPCC`. -/
theorem IsSmoothMaxMPCC.mono_eps {δ ε₁ ε₂ y₀ y₁ : ℝ} (h : IsSmoothMaxMPCC δ ε₁ y₀ y₁)
    (hε : ε₁ ≤ ε₂) : IsSmoothMaxMPCC δ ε₂ y₀ y₁ := by
  rw [isSmoothMaxMPCC_iff] at h ⊢
  rcases h with ⟨h1, h2, h3, h4, hy₀0, hy₀1, hy₁0, hy₁1⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, hy₀0, hy₀1, hy₁0, hy₁1⟩

/-- Under `IsSmoothMaxMPCC δ ε y₀ y₁`, `min y₀ y₁ ≤ ε + |δ| / 2`. -/
theorem IsSmoothMaxMPCC.min_le {δ ε y₀ y₁ : ℝ} (h : IsSmoothMaxMPCC δ ε y₀ y₁) :
    min y₀ y₁ ≤ ε + |δ| / 2 := by
  rw [isSmoothMaxMPCC_iff] at h
  linarith [min_sub_abs_div_two_le_smoothMaxResidual δ y₀ y₁, h.2.1]

/-- Under `IsSmoothMaxMPCC δ ε y₀ y₁`, the complementarity product satisfies
`y₀ * y₁ ≤ ε + |δ| / 2`. -/
theorem IsSmoothMaxMPCC.mul_le {δ ε y₀ y₁ : ℝ} (h : IsSmoothMaxMPCC δ ε y₀ y₁) :
    y₀ * y₁ ≤ ε + |δ| / 2 := by
  have hmin := h.min_le
  rw [isSmoothMaxMPCC_iff] at h
  rcases h with ⟨_, _, _, _, hy₀0, hy₀1, hy₁0, hy₁1⟩
  rcases min_choice y₀ y₁ with hchoice | hchoice
  · exact (mul_le_mul_of_nonneg_left hy₁1 hy₀0).trans (by linarith [hchoice ▸ hmin])
  · exact (mul_le_mul_of_nonneg_right hy₀1 hy₁0).trans (by linarith [hchoice ▸ hmin])

/-- Quantitative binary convergence of `IsSmoothMaxMPCC`: either `y₁ ≤ ε + |δ| / 2` (near `0`) or
`1 - y₁ ≤ 2 * ε + |δ| / 2` (near `1`). -/
theorem IsSmoothMaxMPCC.binary_dist_le {δ ε y₀ y₁ : ℝ} (h : IsSmoothMaxMPCC δ ε y₀ y₁) :
    y₁ ≤ ε + |δ| / 2 ∨ 1 - y₁ ≤ 2 * ε + |δ| / 2 := by
  have hmin := h.min_le
  rw [isSmoothMaxMPCC_iff] at h
  rcases h with ⟨_, _, hsum_lo, _, _⟩
  rcases min_choice y₀ y₁ with hchoice | hchoice
  · exact Or.inr (by linarith [hchoice ▸ hmin])
  · exact Or.inl (hchoice ▸ hmin)

/-- Distance from `y₁` to `{0, 1}` under `IsSmoothMaxMPCC`:
`min |y₁| |1 - y₁| ≤ 2 * ε + |δ| / 2`. -/
theorem IsSmoothMaxMPCC.min_abs_binary_dist_le {δ ε y₀ y₁ : ℝ}
    (h : IsSmoothMaxMPCC δ ε y₀ y₁) :
    min |y₁| |1 - y₁| ≤ 2 * ε + |δ| / 2 := by
  have hε : 0 ≤ ε := h.eps_nonneg
  have hdist := h.binary_dist_le
  rw [isSmoothMaxMPCC_iff] at h
  rcases h with ⟨_, _, _, _, _, _, hy₁0, hy₁1⟩
  rw [abs_of_nonneg hy₁0, abs_of_nonneg (sub_nonneg.mpr hy₁1)]
  rcases hdist with h0 | h1
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans h1

/-- Unlike `IsPrintedRelaxedMPCC`, the repaired system `IsSmoothMaxMPCC δ ε` strictly excludes the
midpoint `(1 / 2, 1 / 2)` whenever `ε + |δ| / 2 < 1 / 2`. -/
theorem not_isSmoothMaxMPCC_half_of_lt {δ ε : ℝ} (h : ε + |δ| / 2 < 1 / 2) :
    ¬ IsSmoothMaxMPCC δ ε (1 / 2) (1 / 2) := fun hmpcc ↦ by
  have hmin := hmpcc.min_le; rw [min_self] at hmin; linarith

/-- At `δ = 0` and `ε = 0`, `IsSmoothMaxMPCC 0 0 y₀ y₁` is exact and equivalent to
`IsMPCCBinary y₀ y₁`. -/
theorem isSmoothMaxMPCC_zero_iff_isMPCCBinary {y₀ y₁ : ℝ} :
    IsSmoothMaxMPCC 0 0 y₀ y₁ ↔ IsMPCCBinary y₀ y₁ := by
  rw [isSmoothMaxMPCC_iff, smoothMaxResidual_zero_eq_maxCompResidual,
    isMPCCBinary_iff_maxCompResidual]
  exact ⟨fun ⟨h1, h2, h3, h4, hy₀0, hy₀1, hy₁0, hy₁1⟩ ↦
      ⟨hy₀0, hy₁0, by linarith, by linarith, hy₀1, hy₁1⟩,
    fun ⟨hy₀0, hy₁0, hmax, hadd, hy₀1, hy₁1⟩ ↦
      ⟨by linarith, by linarith, by linarith, by linarith, hy₀0, hy₀1, hy₁0, hy₁1⟩⟩

/-- Every exact binary pair `(y₀, y₁)` satisfying `IsMPCCBinary y₀ y₁` is feasible for the
repaired relaxed system `IsSmoothMaxMPCC δ ε y₀ y₁` whenever `|δ| / 2 ≤ ε`. -/
theorem IsMPCCBinary.isSmoothMaxMPCC_of_abs_div_two_le {δ ε y₀ y₁ : ℝ} (h : IsMPCCBinary y₀ y₁)
    (hδε : |δ| / 2 ≤ ε) : IsSmoothMaxMPCC δ ε y₀ y₁ := by
  have hmin0 : min y₀ y₁ = 0 := by
    rw [← maxCompResidual_eq_min]; exact (isMPCCBinary_iff_maxCompResidual.mp h).2.2.1
  have hlow := min_sub_abs_div_two_le_smoothMaxResidual δ y₀ y₁
  have hupp := smoothMaxResidual_le_min δ y₀ y₁
  rw [hmin0] at hlow hupp
  rw [isSmoothMaxMPCC_iff]
  exact ⟨by linarith, by linarith, by linarith [h.add_eq_one, abs_nonneg δ],
    by linarith [h.add_eq_one, abs_nonneg δ],
    h.nonneg_left, h.le_one_left, h.nonneg_right, h.le_one_right⟩

/-- For any binary indicator `y₁ ∈ {0, 1}` and tolerances `|δ| / 2 ≤ ε`, `(1 - y₁, y₁)` satisfies
`IsSmoothMaxMPCC δ ε (1 - y₁) y₁`. -/
theorem isSmoothMaxMPCC_of_isBinary {δ ε y₁ : ℝ} (hy₁ : Optimization.IsBinary y₁)
    (hδε : |δ| / 2 ≤ ε) : IsSmoothMaxMPCC δ ε (1 - y₁) y₁ :=
  (isMPCCBinary_iff_isBinary.mpr ⟨hy₁, rfl⟩).isSmoothMaxMPCC_of_abs_div_two_le hδε

/-- Non-emptiness of `IsSmoothMaxMPCC δ ε` via binary complementarity pairs whenever
`|δ| / 2 ≤ ε`. -/
theorem exists_isMPCCBinary_and_isSmoothMaxMPCC {δ ε : ℝ} (hδε : |δ| / 2 ≤ ε) :
    ∃ y₀ y₁ : ℝ, IsMPCCBinary y₀ y₁ ∧ IsSmoothMaxMPCC δ ε y₀ y₁ :=
  ⟨1, 0, isMPCCBinary_one_zero, isMPCCBinary_one_zero.isSmoothMaxMPCC_of_abs_div_two_le hδε⟩

end SmoothMaxConvergence

/-! ### 4. Pointwise Big-$M$ MPCC vs Binary Big-$M$ and Tolerance-Violation Bounds -/

section PointwiseBigMMPCC

/-- Pointwise relaxed smooth-max Big-$M$ MPCC constraint system coupling the one-sided Big-$M$
inequality `h ≤ M * (1 - y₁)` with `IsSmoothMaxMPCC δ ε y₀ y₁`. -/
def IsPointwiseMPCCBigM (h M δ ε y₀ y₁ : ℝ) : Prop :=
  h ≤ M * (1 - y₁) ∧ IsSmoothMaxMPCC δ ε y₀ y₁

lemma isPointwiseMPCCBigM_def (h M δ ε y₀ y₁ : ℝ) :
    IsPointwiseMPCCBigM h M δ ε y₀ y₁ = (h ≤ M * (1 - y₁) ∧ IsSmoothMaxMPCC δ ε y₀ y₁) := by rfl

@[simp, grind =]
lemma isPointwiseMPCCBigM_iff (h M δ ε y₀ y₁ : ℝ) :
    IsPointwiseMPCCBigM h M δ ε y₀ y₁ ↔ h ≤ M * (1 - y₁) ∧ IsSmoothMaxMPCC δ ε y₀ y₁ := by
  exact Iff.rfl

/-- At `δ = 0` and `ε = 0`, `IsPointwiseMPCCBigM h M 0 0 y₀ y₁` is equivalent to the exact binary
Big-$M$ system `Optimization.IsBinary y₁ ∧ h ≤ M * (1 - y₁) ∧ y₀ = 1 - y₁`. -/
theorem isPointwiseMPCCBigM_zero_iff {h M y₀ y₁ : ℝ} :
    IsPointwiseMPCCBigM h M 0 0 y₀ y₁ ↔
      Optimization.IsBinary y₁ ∧ h ≤ M * (1 - y₁) ∧ y₀ = 1 - y₁ := by
  rw [isPointwiseMPCCBigM_iff, isSmoothMaxMPCC_zero_iff_isMPCCBinary, isMPCCBinary_iff_isBinary]
  tauto

/-- Whenever `y₁ = 1`, `IsPointwiseMPCCBigM h M δ ε y₀ 1` enforces `h ≤ 0`. -/
theorem IsPointwiseMPCCBigM.le_zero_of_eq_one {h M δ ε y₀ : ℝ}
    (hp : IsPointwiseMPCCBigM h M δ ε y₀ 1) : h ≤ 0 := by linarith [hp.1]

/-- Quantitative tolerance-violation bound: under `IsPointwiseMPCCBigM h M δ ε y₀ y₁` with
`0 ≤ M`, either `y₁ ≤ ε + |δ| / 2` (near-inactive indicator) or `h ≤ M * (2 * ε + |δ| / 2)`
(violation bounded in proportion to `(ε, |δ|)`). -/
theorem IsPointwiseMPCCBigM.le_or_le_mul_tolerance {h M δ ε y₀ y₁ : ℝ}
    (hp : IsPointwiseMPCCBigM h M δ ε y₀ y₁) (hM : 0 ≤ M) :
    y₁ ≤ ε + |δ| / 2 ∨ h ≤ M * (2 * ε + |δ| / 2) :=
  hp.2.binary_dist_le.imp id (fun h1 ↦ hp.1.trans (mul_le_mul_of_nonneg_left h1 hM))

/-- When `M ≤ 0`, `IsPointwiseMPCCBigM h M δ ε y₀ y₁` always forces `h ≤ 0`, showing that `0 < M`
is necessary for any positive constraint violation `0 < h`. -/
theorem IsPointwiseMPCCBigM.nonpos_of_nonpos {h M δ ε y₀ y₁ : ℝ}
    (hp : IsPointwiseMPCCBigM h M δ ε y₀ y₁) (hM : M ≤ 0) : h ≤ 0 := by
  have hy₁1 : y₁ ≤ 1 := ((isSmoothMaxMPCC_iff δ ε y₀ y₁).mp hp.2).2.2.2.2.2.2.2
  exact hp.1.trans (mul_nonpos_of_nonpos_of_nonneg hM (sub_nonneg.mpr hy₁1))

/-- Explicit tolerance-proportional violation family: for any `M : ℝ`, `ε ∈ [0, 1]`, and
`|δ| / 2 ≤ ε`, setting `y₀ = ε`, `y₁ = 1 - ε`, and `h = M * ε` satisfies
`IsPointwiseMPCCBigM (M * ε) M δ ε ε (1 - ε)`. -/
theorem isPointwiseMPCCBigM_mul_eps_of_abs_div_two_le {M δ ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hδ : |δ| / 2 ≤ ε) :
    IsPointwiseMPCCBigM (M * ε) M δ ε ε (1 - ε) := by
  refine ⟨by linarith, (isSmoothMaxMPCC_iff δ ε ε (1 - ε)).mpr ?_⟩
  have hmin0 : 0 ≤ min ε (1 - ε) := le_min hε.1 (sub_nonneg.mpr hε.2)
  exact ⟨by linarith [min_sub_abs_div_two_le_smoothMaxResidual δ ε (1 - ε)],
    by linarith [smoothMaxResidual_le_min δ ε (1 - ε), min_le_left ε (1 - ε)],
    by linarith [hε.1], by linarith [hε.1], hε.1, hε.2, sub_nonneg.mpr hε.2, by linarith [hε.1]⟩

/-- Generalization of `exists_isPointwiseMPCCBigM_violating` to nonzero smoothing parameters `δ`
satisfying `|δ| / 2 ≤ ε`. -/
theorem exists_isPointwiseMPCCBigM_violating_of_abs_div_two_le {M δ ε : ℝ} (hM : 0 < M)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : |δ| / 2 ≤ ε) :
    ∃ h y₀ y₁ : ℝ, IsPointwiseMPCCBigM h M δ ε y₀ y₁ ∧
      y₀ = ε ∧ y₁ = 1 - ε ∧ h = M * ε ∧ 0 < h ∧ 0 < y₁ :=
  ⟨M * ε, ε, 1 - ε, isPointwiseMPCCBigM_mul_eps_of_abs_div_two_le ⟨hε.1.le, hε.2.le⟩ hδ,
    rfl, rfl, rfl, mul_pos hM hε.1, sub_pos.mpr hε.2⟩

/-- For any `M > 0` and `ε ∈ (0, 1)` at `δ = 0`, taking `y₀ = ε`, `y₁ = 1 - ε > 0`, and
`h = M * ε > 0` satisfies `IsPointwiseMPCCBigM h M 0 ε y₀ y₁`, demonstrating that the relaxed MPCC
system permits positive constraint violations `h > 0` proportional to `ε` even when `y₁` is
arbitrarily close to `1`. -/
theorem exists_isPointwiseMPCCBigM_violating {M ε : ℝ} (hM : 0 < M) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ h y₀ y₁ : ℝ, IsPointwiseMPCCBigM h M 0 ε y₀ y₁ ∧
      y₀ = ε ∧ y₁ = 1 - ε ∧ h = M * ε ∧ 0 < h ∧ 0 < y₁ :=
  exists_isPointwiseMPCCBigM_violating_of_abs_div_two_le hM hε (by simp [hε.1.le])

end PointwiseBigMMPCC

end Papers.arxiv_2501_06353
