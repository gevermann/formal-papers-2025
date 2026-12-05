module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, "A $\sqrt{2}$-accelerated
   FISTA for composite strongly convex problems", arXiv:2509.09295,
   https://arxiv.org/abs/2509.09295. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Ring.Star

/-!
# Parameter Schedules, Proximal Well-Definedness, and Growth Bounds for SR2 FISTA

This module formalizes the discrete time/weight schedule `{A_k}_{k ≥ 0}`, proximal step parameters
`(B_{k+1}, η_{k+1})`, proximal well-definedness conditions, growth bounds, and sharp
rational-in-`√r` scalar estimates for Kansei Ushiyama, *A $\sqrt{2}$-accelerated FISTA for
composite strongly convex problems* (`arXiv:2509.09295`), proved under standard Lean axioms.

## Main declarations

* **Admissible sequences and Algorithm 1 schedule**:
  `IsAdmissibleStepSeq`, `isAdmissibleStepSeq_def`,
  `isAdmissibleStepSeq_iff`, `sr2StepNext`,
  `sr2StepNext_def`, `sr2WeightSeq`, `sr2WeightSeq_def`,
  `sr2WeightSeq_zero`, `sr2WeightSeq_succ`,
  `sr2WeightSeq_one`, `sr2StepNext_quad_eq`,
  `sr2StepNext_mono`, `lt_sr2StepNext`,
  `isAdmissibleStepSeq_sr2WeightSeq`, `sr2CoeffB`,
  `sr2CoeffB_def`, `sr2ProxStep`, `sr2ProxStep_def`,
  `sr2CoeffB_zero_of_eq`, `sr2ProxStep_zero_of_eq`,
  `sr2CoeffB_sr2WeightSeq_zero`, `sr2ProxStep_sr2WeightSeq_zero`.
* **Proximal well-definedness (Appendix B repairs and counterexample)**:
  `one_add_mul_sr2ProxStep_eq_div`, `one_add_mul_sr2ProxStep_pos_iff`,
  `sr2CoeffB_pos_of_nonneg`, `sr2ProxStep_pos_of_nonneg`,
  `one_add_mul_sr2ProxStep_pos_of_nonneg`,
  `sr2CoeffB_pos_of_isAdmissibleStepSeq`,
  `sr2ProxStep_pos_of_isAdmissibleStepSeq`,
  `one_add_mul_sr2ProxStep_pos_of_isAdmissibleStepSeq`,
  `sr2CoeffB_sr2WeightSeq_pos`, `sr2ProxStep_sr2WeightSeq_pos`,
  `one_add_mul_sr2ProxStep_sr2WeightSeq_pos`,
  `not_lemma7_unconstrained_of_neg_mu_g`.
* **Exponential, quadratic, and $\sqrt{2}$-rate growth bounds**:
  `sr2GrowthFactor`, `sr2GrowthFactor_def`,
  `sr2GrowthFactor_apply`, `sr2GrowthFactor_eq_div`,
  `one_lt_sr2GrowthFactor`, `mul_sr2GrowthFactor_le_sr2WeightSeq_succ`,
  `exp_growth_le_sr2WeightSeq`, `quad_growth_sub_le_sr2WeightSeq`,
  `quad_growth_le_sr2WeightSeq_of_nonneg`,
  `sr2WeightSeq_four_lt_quad_lg`, `lemma8_sqrt_two_rate_ineq`,
  `sr2GrowthFactor_gt_one_add_sqrt_two`.
* **Sharp rational-in-`√r` estimates**:
  `sr2GrowthFactor_sub_one_sq_mul`,
  `mu_div_sub_eq_sqrt_sr2GrowthFactor`,
  `add_div_sub_eq_sqrt_sr2GrowthFactor`, `e1Fac_eq_sqrt_sr2GrowthFactor`,
  `e1Fac_pos`, `le_sr2StepNext_of_quad_nonpos`,
  `mul_sr2WeightSeq_two_ge`, `mul_sr2WeightSeq_three_ge`,
  `sr2WeightSeq_one_div_sqrt_le`, `telescoping_sqrt_bound`,
  `sharp_lyapunov_to_exp_rate`.

## Source correspondence

Anchored to `main.tex`:

* `\label{cord21}` (lines 200–215): `sr2GrowthFactor`,
  `one_lt_sr2GrowthFactor`, `sharp_lyapunov_to_exp_rate`.
* `\label{A}` (lines 651–659): `IsAdmissibleStepSeq`,
  `isAdmissibleStepSeq_sr2WeightSeq`.
* `\label{Aschedule}`, `\label{algA}` (lines 660–664, 679): `sr2StepNext`,
  `sr2WeightSeq`, `sr2StepNext_quad_eq`, `sr2WeightSeq_one`.
* `\label{line:6}` (lines 680, 690–699): `sr2CoeffB`, `sr2ProxStep`.
* `\label{app:welldef}` (lines 1056–1087): `one_add_mul_sr2ProxStep_eq_div`,
  `one_add_mul_sr2ProxStep_pos_iff`,
  `one_add_mul_sr2ProxStep_pos_of_nonneg`,
  `one_add_mul_sr2ProxStep_pos_of_isAdmissibleStepSeq`,
  `not_lemma7_unconstrained_of_neg_mu_g`.
* `\label{sec:convergence}` growth bounds (lines 907–920):
  `mul_sr2GrowthFactor_le_sr2WeightSeq_succ`,
  `exp_growth_le_sr2WeightSeq`, `quad_growth_sub_le_sr2WeightSeq`,
  `quad_growth_le_sr2WeightSeq_of_nonneg`,
  `sr2WeightSeq_four_lt_quad_lg`.
* `\label{q1rate}`, `\label{app:rate}` (lines 922–927, 1089–1114):
  `lemma8_sqrt_two_rate_ineq`, `sr2GrowthFactor_gt_one_add_sqrt_two`.

## Formalization Notes

Two understated statement discrepancies appear in `main.tex`:

1. **Unconstrained Lemma 7 in Appendix B (`\label{app:welldef}`, lines 1061–1070)**:
   The lemma asserts `μ_h * (A_{k+1} - A_k) / (2 * (1 + μ * A_k) * B_{k+1}) + 1 > 0` for any
   strictly increasing nonnegative sequence `{A_k}` whenever `μ = μ_g + μ_h ≥ 0`. Its proof divides
   through by `B_{k+1}` without verifying `B_{k+1} > 0`. When `μ_g < 0`, `B_{k+1}` can be
   negative and the conclusion fails (`not_lemma7_unconstrained_of_neg_mu_g` at
   `μ_g = -1`, `μ_h = 2`, `A k = 4 * k`). The statement holds when either `0 ≤ μ_g`
   (`one_add_mul_sr2ProxStep_pos_of_nonneg`, covering all weakly convex `h`) or
   `{A_k}` satisfies `\label{A}` with `0 < L_g`
   (`one_add_mul_sr2ProxStep_pos_of_isAdmissibleStepSeq`, covering all `μ_g < L_g`).
2. **Quadratic growth in Theorem 6 (`\label{sec:convergence}`, lines 909–912)**:
   From `\label{Aschedule}`, the proof states `A_{k+1} ≥ A_k + 1 / L_g + √(2 * A_k / L_g)` and
   concludes `A_k ≥ k ^ 2 / (2 * L_g)`, implicitly using `L_g - μ_g ≤ L_g` (i.e., `0 ≤ μ_g`). For
   general `μ_g < L_g` with `0 ≤ μ_g + μ_h`, the tight bound is `A_k ≥ k ^ 2 / (2 * (L_g - μ_g))`
   (`quad_growth_sub_le_sr2WeightSeq`), yielding `k ^ 2 / (2 * L_g)` when `0 ≤ μ_g`
   (`quad_growth_le_sr2WeightSeq_of_nonneg`), whereas `A_4 < 4 ^ 2 / (2 * L_g)` can
   occur when `μ_g < 0` (`sr2WeightSeq_four_lt_quad_lg` at `L_g = 1`, `μ_g = -1`,
   `μ_h = 1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2509_09295

/-! ### 1. Admissible step-size condition and Algorithm 1 schedule -/

section ScheduleDefs

/-- Discrete-time step-size admissibility condition for SR2 strongly convex FISTA:
`A 0 = 0`, `StrictMono A`, and
`(L_g - μ_g) * (A (k + 1) - A k) ^ 2 - 2 * (1 + (μ_g + μ_h) * A k) * A (k + 1) ≤ 0`. -/
def IsAdmissibleStepSeq (L_g μ_g μ_h : ℝ) (A : ℕ → ℝ) : Prop :=
  A 0 = 0 ∧ StrictMono A ∧
    ∀ k : ℕ, (L_g - μ_g) * (A (k + 1) - A k) ^ 2 - 2 * (1 + (μ_g + μ_h) * A k) * A (k + 1) ≤ 0

/-- Definitional characterization of `IsAdmissibleStepSeq`. -/
theorem isAdmissibleStepSeq_def (L_g μ_g μ_h : ℝ) (A : ℕ → ℝ) :
    IsAdmissibleStepSeq L_g μ_g μ_h A ↔
      A 0 = 0 ∧ StrictMono A ∧
        ∀ k : ℕ, (L_g - μ_g) * (A (k + 1) - A k) ^ 2 -
          2 * (1 + (μ_g + μ_h) * A k) * A (k + 1) ≤ 0 :=
  Iff.rfl

@[simp, grind =]
theorem isAdmissibleStepSeq_iff {L_g μ_g μ_h : ℝ} {A : ℕ → ℝ} :
    IsAdmissibleStepSeq L_g μ_g μ_h A ↔
      A 0 = 0 ∧ StrictMono A ∧
        ∀ k : ℕ, (L_g - μ_g) * (A (k + 1) - A k) ^ 2 -
          2 * (1 + (μ_g + μ_h) * A k) * A (k + 1) ≤ 0 :=
  Iff.rfl

namespace IsAdmissibleStepSeq

/-- Initial weight `A 0 = 0` of an admissible step sequence. -/
theorem zero {L_g μ_g μ_h : ℝ} {A : ℕ → ℝ} (h : IsAdmissibleStepSeq L_g μ_g μ_h A) : A 0 = 0 :=
  h.1

/-- Strict monotonicity of an admissible step sequence. -/
theorem strictMono {L_g μ_g μ_h : ℝ} {A : ℕ → ℝ} (h : IsAdmissibleStepSeq L_g μ_g μ_h A) :
    StrictMono A := h.2.1

/-- Nonnegativity `0 ≤ A k` for all `k : ℕ` in an admissible step sequence. -/
theorem nonneg {L_g μ_g μ_h : ℝ} {A : ℕ → ℝ} (h : IsAdmissibleStepSeq L_g μ_g μ_h A) (k : ℕ) :
    0 ≤ A k :=
  h.zero ▸ h.strictMono.monotone (Nat.zero_le k)

/-- Strict positivity `0 < A (k + 1)` for all `k : ℕ` in an admissible step sequence. -/
theorem pos_succ {L_g μ_g μ_h : ℝ} {A : ℕ → ℝ} (h : IsAdmissibleStepSeq L_g μ_g μ_h A) (k : ℕ) :
    0 < A (k + 1) :=
  h.zero ▸ h.strictMono (Nat.succ_pos k)

/-- Positive step increment `0 < A (k + 1) - A k` for all `k : ℕ`. -/
theorem sub_pos {L_g μ_g μ_h : ℝ} {A : ℕ → ℝ} (h : IsAdmissibleStepSeq L_g μ_g μ_h A) (k : ℕ) :
    0 < A (k + 1) - A k :=
  _root_.sub_pos.2 (h.strictMono (Nat.lt_succ_self k))

/-- One-step quadratic admissibility inequality at index `k`. -/
theorem step_le {L_g μ_g μ_h : ℝ} {A : ℕ → ℝ} (h : IsAdmissibleStepSeq L_g μ_g μ_h A) (k : ℕ) :
    (L_g - μ_g) * (A (k + 1) - A k) ^ 2 - 2 * (1 + (μ_g + μ_h) * A k) * A (k + 1) ≤ 0 :=
  h.2.2 k

end IsAdmissibleStepSeq

/-- One-step weight update solving the SR2 admissibility quadratic with equality. -/
def sr2StepNext (L_g μ_g μ_h a : ℝ) : ℝ :=
  ((L_g + μ_h) * a + 1 +
    Real.sqrt ((μ_g + μ_h) * (2 * L_g - μ_g + μ_h) * a ^ 2 + 2 * (L_g + μ_h) * a + 1)) /
    (L_g - μ_g)

/-- Definitional formula for `sr2StepNext`. -/
theorem sr2StepNext_def (L_g μ_g μ_h a : ℝ) :
    sr2StepNext L_g μ_g μ_h a =
      ((L_g + μ_h) * a + 1 +
        Real.sqrt ((μ_g + μ_h) * (2 * L_g - μ_g + μ_h) * a ^ 2 + 2 * (L_g + μ_h) * a + 1)) /
        (L_g - μ_g) := rfl

@[simp, grind =]
theorem sr2StepNext_zero (L_g μ_g μ_h : ℝ) :
    sr2StepNext L_g μ_g μ_h 0 = 2 / (L_g - μ_g) := by
  rw [sr2StepNext_def]
  simp only [mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, Real.sqrt_one]
  ring

/-- Canonical SR2 FISTA weight sequence `{A_k}_{k ≥ 0}` defined recursively by
`A_0 = 0` and `A_{k+1} = sr2StepNext L_g μ_g μ_h A_k`. -/
def sr2WeightSeq (L_g μ_g μ_h : ℝ) : ℕ → ℝ :=
  Nat.rec 0 fun _ a ↦ sr2StepNext L_g μ_g μ_h a

/-- Definitional recursion for `sr2WeightSeq`. -/
theorem sr2WeightSeq_def (L_g μ_g μ_h : ℝ) (k : ℕ) :
    sr2WeightSeq L_g μ_g μ_h k = Nat.rec 0 (fun _ a ↦ sr2StepNext L_g μ_g μ_h a) k := rfl

@[simp, grind =]
theorem sr2WeightSeq_zero (L_g μ_g μ_h : ℝ) : sr2WeightSeq L_g μ_g μ_h 0 = 0 := rfl

@[simp, grind =]
theorem sr2WeightSeq_succ (L_g μ_g μ_h : ℝ) (k : ℕ) :
    sr2WeightSeq L_g μ_g μ_h (k + 1) = sr2StepNext L_g μ_g μ_h (sr2WeightSeq L_g μ_g μ_h k) := rfl

/-- First positive step weight `A_1 = 2 / (L_g - μ_g)`. -/
theorem sr2WeightSeq_one (L_g μ_g μ_h : ℝ) :
    sr2WeightSeq L_g μ_g μ_h 1 = 2 / (L_g - μ_g) := by
  rw [sr2WeightSeq_succ, sr2WeightSeq_zero, sr2StepNext_zero]

private lemma sr2_disc_ge_one {L_g μ_g μ_h a : ℝ} (hμL : μ_g < L_g) (hμ : 0 ≤ μ_g + μ_h)
    (ha : 0 ≤ a) :
    1 ≤ (μ_g + μ_h) * (2 * L_g - μ_g + μ_h) * a ^ 2 + 2 * (L_g + μ_h) * a + 1 := by
  have hM : 0 < L_g + μ_h := by linarith
  have h2 : 0 < 2 * L_g - μ_g + μ_h := by linarith
  have hsq : 0 ≤ (μ_g + μ_h) * (2 * L_g - μ_g + μ_h) * a ^ 2 := by positivity
  have hlin : 0 ≤ 2 * (L_g + μ_h) * a := by positivity
  linarith

/-- Exact quadratic identity satisfied by `sr2StepNext`. -/
theorem sr2StepNext_quad_eq {L_g μ_g μ_h a : ℝ} (hμL : μ_g < L_g) (hμ : 0 ≤ μ_g + μ_h)
    (ha : 0 ≤ a) :
    (L_g - μ_g) * (sr2StepNext L_g μ_g μ_h a - a) ^ 2 -
      2 * (1 + (μ_g + μ_h) * a) * sr2StepNext L_g μ_g μ_h a = 0 := by
  have hLbar : L_g - μ_g ≠ 0 := sub_ne_zero.2 hμL.ne'
  set D := (μ_g + μ_h) * (2 * L_g - μ_g + μ_h) * a ^ 2 + 2 * (L_g + μ_h) * a + 1
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_trans zero_le_one (sr2_disc_ge_one hμL hμ ha))
  rw [sr2StepNext_def]
  change (L_g - μ_g) * (((L_g + μ_h) * a + 1 + Real.sqrt D) / (L_g - μ_g) - a) ^ 2 -
    2 * (1 + (μ_g + μ_h) * a) * (((L_g + μ_h) * a + 1 + Real.sqrt D) / (L_g - μ_g)) = 0
  field_simp [hLbar]
  ring_nf
  rw [hsq]
  ring

/-- Monotonicity of `sr2StepNext` in the current weight `a ≥ 0`. -/
theorem sr2StepNext_mono {L_g μ_g μ_h a b : ℝ} (hμL : μ_g < L_g) (hμ : 0 ≤ μ_g + μ_h)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    sr2StepNext L_g μ_g μ_h a ≤ sr2StepNext L_g μ_g μ_h b := by
  have hLbar : 0 < L_g - μ_g := sub_pos.2 hμL
  have hM : 0 < L_g + μ_h := by linarith
  have h2 : 0 < 2 * L_g - μ_g + μ_h := by linarith
  have hquad : 0 ≤ (μ_g + μ_h) * (2 * L_g - μ_g + μ_h) := by positivity
  rw [sr2StepNext_def, sr2StepNext_def]
  refine div_le_div_of_nonneg_right (add_le_add (by nlinarith) (Real.sqrt_le_sqrt ?_)) hLbar.le
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
  nlinarith

/-- Lower step-growth bound `a + 2 / (L_g - μ_g) ≤ sr2StepNext L_g μ_g μ_h a` for `a ≥ 0`. -/
theorem lt_sr2StepNext {L_g μ_g μ_h a : ℝ} (hμL : μ_g < L_g) (hμ : 0 ≤ μ_g + μ_h)
    (ha : 0 ≤ a) :
    a + 2 / (L_g - μ_g) ≤ sr2StepNext L_g μ_g μ_h a := by
  have hLbar : 0 < L_g - μ_g := sub_pos.2 hμL
  have hD1 : 1 ≤ Real.sqrt ((μ_g + μ_h) * (2 * L_g - μ_g + μ_h) * a ^ 2 +
      2 * (L_g + μ_h) * a + 1) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (sr2_disc_ge_one hμL hμ ha)
  rw [sr2StepNext_def, le_div_iff₀ hLbar]
  have hmul : (a + 2 / (L_g - μ_g)) * (L_g - μ_g) = (L_g - μ_g) * a + 2 := by
    field_simp [hLbar.ne']
  have hμa : 0 ≤ (μ_g + μ_h) * a := mul_nonneg hμ ha
  linarith

/-- Nonnegativity `0 ≤ sr2WeightSeq L_g μ_g μ_h k` for all `k : ℕ`. -/
theorem sr2WeightSeq_nonneg {L_g μ_g μ_h : ℝ} (hμL : μ_g < L_g) (hμ : 0 ≤ μ_g + μ_h)
    (k : ℕ) : 0 ≤ sr2WeightSeq L_g μ_g μ_h k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := lt_sr2StepNext hμL hμ ih
    have hpos : 0 < 2 / (L_g - μ_g) := div_pos two_pos (sub_pos.2 hμL)
    rw [sr2WeightSeq_succ]; linarith

/-- Strict positivity `0 < sr2WeightSeq L_g μ_g μ_h (k + 1)` for all `k : ℕ`. -/
theorem sr2WeightSeq_pos_succ {L_g μ_g μ_h : ℝ} (hμL : μ_g < L_g) (hμ : 0 ≤ μ_g + μ_h)
    (k : ℕ) : 0 < sr2WeightSeq L_g μ_g μ_h (k + 1) := by
  have hstep := lt_sr2StepNext hμL hμ (sr2WeightSeq_nonneg hμL hμ k)
  have hpos : 0 < 2 / (L_g - μ_g) := div_pos two_pos (sub_pos.2 hμL)
  have hk := sr2WeightSeq_nonneg hμL hμ k
  rw [sr2WeightSeq_succ]; linarith

/-- Strict monotonicity of `sr2WeightSeq`. -/
theorem sr2WeightSeq_strictMono {L_g μ_g μ_h : ℝ} (hμL : μ_g < L_g) (hμ : 0 ≤ μ_g + μ_h) :
    StrictMono (sr2WeightSeq L_g μ_g μ_h) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hstep := lt_sr2StepNext hμL hμ (sr2WeightSeq_nonneg hμL hμ k)
  have hpos : 0 < 2 / (L_g - μ_g) := div_pos two_pos (sub_pos.2 hμL)
  rw [sr2WeightSeq_succ]; linarith

/-- The canonical schedule `sr2WeightSeq` satisfies
`IsAdmissibleStepSeq`. -/
theorem isAdmissibleStepSeq_sr2WeightSeq {L_g μ_g μ_h : ℝ} (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) :
    IsAdmissibleStepSeq L_g μ_g μ_h (sr2WeightSeq L_g μ_g μ_h) := by
  refine ⟨sr2WeightSeq_zero L_g μ_g μ_h, sr2WeightSeq_strictMono hμL hμ, fun k ↦ ?_⟩
  rw [sr2WeightSeq_succ, sr2StepNext_quad_eq hμL hμ (sr2WeightSeq_nonneg hμL hμ k)]

/-- Auxiliary coefficient `B_{k+1}` in the explicit SR2 Strongly Convex FISTA step. -/
def sr2CoeffB (μ_g μ_h : ℝ) (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  A (k + 1) / (A (k + 1) - A k) +
    (μ_g * A (k + 1) + μ_h * A k) / (2 * (1 + (μ_g + μ_h) * A k))

/-- Definitional formula for `sr2CoeffB`. -/
theorem sr2CoeffB_def (μ_g μ_h : ℝ) (A : ℕ → ℝ) (k : ℕ) :
    sr2CoeffB μ_g μ_h A k =
      A (k + 1) / (A (k + 1) - A k) +
        (μ_g * A (k + 1) + μ_h * A k) / (2 * (1 + (μ_g + μ_h) * A k)) := rfl

/-- Proximal step-size `η_{k+1}` in the explicit SR2 Strongly Convex FISTA update. -/
def sr2ProxStep (μ_g μ_h : ℝ) (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  (A (k + 1) - A k) / (2 * (1 + (μ_g + μ_h) * A k) * sr2CoeffB μ_g μ_h A k)

/-- Definitional formula for `sr2ProxStep`. -/
theorem sr2ProxStep_def (μ_g μ_h : ℝ) (A : ℕ → ℝ) (k : ℕ) :
    sr2ProxStep μ_g μ_h A k =
      (A (k + 1) - A k) / (2 * (1 + (μ_g + μ_h) * A k) * sr2CoeffB μ_g μ_h A k) := rfl

/-- Initial value `B_1 = L_g / (L_g - μ_g)` for any sequence with `A 0 = 0` and
`A 1 = 2 / (L_g - μ_g)` when `μ_g < L_g`. -/
theorem sr2CoeffB_zero_of_eq {L_g μ_g μ_h : ℝ} {A : ℕ → ℝ} (hμL : μ_g < L_g)
    (hA0 : A 0 = 0) (hA1 : A 1 = 2 / (L_g - μ_g)) :
    sr2CoeffB μ_g μ_h A 0 = L_g / (L_g - μ_g) := by
  have hsub : L_g - μ_g ≠ 0 := sub_ne_zero.2 hμL.ne'
  rw [sr2CoeffB_def, hA0, hA1]
  field_simp [hsub]
  ring

/-- Initial proximal step-size `η_1 = 1 / L_g` for any sequence with `A 0 = 0` and
`A 1 = 2 / (L_g - μ_g)` when `0 < L_g` and `μ_g < L_g`. -/
theorem sr2ProxStep_zero_of_eq {L_g μ_g μ_h : ℝ} {A : ℕ → ℝ} (hL : 0 < L_g)
    (hμL : μ_g < L_g) (hA0 : A 0 = 0) (hA1 : A 1 = 2 / (L_g - μ_g)) :
    sr2ProxStep μ_g μ_h A 0 = 1 / L_g := by
  have hsub : L_g - μ_g ≠ 0 := sub_ne_zero.2 hμL.ne'
  rw [sr2ProxStep_def, sr2CoeffB_zero_of_eq hμL hA0 hA1, hA0, hA1]
  field_simp [hL.ne', hsub]
  ring

@[simp, grind =]
theorem sr2CoeffB_sr2WeightSeq_zero {L_g μ_g μ_h : ℝ} (hμL : μ_g < L_g) :
    sr2CoeffB μ_g μ_h (sr2WeightSeq L_g μ_g μ_h) 0 = L_g / (L_g - μ_g) :=
  sr2CoeffB_zero_of_eq hμL (sr2WeightSeq_zero L_g μ_g μ_h) (sr2WeightSeq_one L_g μ_g μ_h)

@[simp, grind =]
theorem sr2ProxStep_sr2WeightSeq_zero {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g) :
    sr2ProxStep μ_g μ_h (sr2WeightSeq L_g μ_g μ_h) 0 = 1 / L_g :=
  sr2ProxStep_zero_of_eq hL hμL (sr2WeightSeq_zero L_g μ_g μ_h) (sr2WeightSeq_one L_g μ_g μ_h)

end ScheduleDefs

/-! ### 2. Proximal well-definedness (Appendix B repairs and counterexample) -/

section WellDefinedness

/-- Exact numerator/denominator identity for `μ_h * η_{k+1} + 1` whenever `0 ≤ A k`,
`A k < A (k + 1)`, `0 ≤ μ_g + μ_h`, and `B_{k+1} ≠ 0`. -/
theorem one_add_mul_sr2ProxStep_eq_div {μ_g μ_h : ℝ} {A : ℕ → ℝ} {k : ℕ}
    (hAk : 0 ≤ A k) (hAk_lt : A k < A (k + 1)) (hμ : 0 ≤ μ_g + μ_h)
    (hB : sr2CoeffB μ_g μ_h A k ≠ 0) :
    μ_h * sr2ProxStep μ_g μ_h A k + 1 =
      A (k + 1) * (2 + (μ_g + μ_h) * (A (k + 1) + A k)) /
        (2 * (1 + (μ_g + μ_h) * A k) * (A (k + 1) - A k) * sr2CoeffB μ_g μ_h A k) := by
  have hsub : A (k + 1) - A k ≠ 0 := (sub_pos.2 hAk_lt).ne'
  have h1μ : 1 + (μ_g + μ_h) * A k ≠ 0 := by positivity
  have hB_mul :
      2 * (1 + (μ_g + μ_h) * A k) * (A (k + 1) - A k) * sr2CoeffB μ_g μ_h A k =
        2 * (1 + (μ_g + μ_h) * A k) * A (k + 1) +
          (A (k + 1) - A k) * (μ_g * A (k + 1) + μ_h * A k) := by
    rw [sr2CoeffB_def]; field_simp [hsub, h1μ]
  rw [sr2ProxStep_def]
  field_simp [hsub, h1μ, hB]
  calc
    (A (k + 1) - A k) * (μ_h * (A (k + 1) - A k) +
        2 * (1 + A k * (μ_g + μ_h)) * sr2CoeffB μ_g μ_h A k)
      = μ_h * (A (k + 1) - A k) ^ 2 +
          2 * (1 + (μ_g + μ_h) * A k) * (A (k + 1) - A k) * sr2CoeffB μ_g μ_h A k := by ring
    _ = A (k + 1) * (2 + (μ_g + μ_h) * (A (k + 1) + A k)) := by rw [hB_mul]; ring

/-- Exact sign equivalence for `μ_h * η_{k+1} + 1 > 0` when `StrictMono A`, `0 ≤ A 0`,
`0 ≤ μ_g + μ_h`, and `B_{k+1} ≠ 0`. -/
theorem one_add_mul_sr2ProxStep_pos_iff {μ_g μ_h : ℝ} {A : ℕ → ℝ} {k : ℕ}
    (hA : StrictMono A) (hA0 : 0 ≤ A 0) (hμ : 0 ≤ μ_g + μ_h)
    (hB : sr2CoeffB μ_g μ_h A k ≠ 0) :
    0 < μ_h * sr2ProxStep μ_g μ_h A k + 1 ↔ 0 < sr2CoeffB μ_g μ_h A k := by
  have hAk : 0 ≤ A k := hA0.trans (hA.monotone (Nat.zero_le k))
  have hAk_lt : A k < A (k + 1) := hA (Nat.lt_succ_self k)
  have hAk1_pos : 0 < A (k + 1) := lt_of_le_of_lt hAk hAk_lt
  have hsub_pos : 0 < A (k + 1) - A k := sub_pos.2 hAk_lt
  have h1μ_pos : 0 < 1 + (μ_g + μ_h) * A k := by positivity
  have hnum_pos : 0 < A (k + 1) * (2 + (μ_g + μ_h) * (A (k + 1) + A k)) := by positivity
  have hfac_pos : 0 < 2 * (1 + (μ_g + μ_h) * A k) * (A (k + 1) - A k) := by positivity
  rw [one_add_mul_sr2ProxStep_eq_div hAk hAk_lt hμ hB, div_pos_iff_of_pos_left hnum_pos,
    mul_pos_iff_of_pos_left hfac_pos]

/-- When `0 ≤ μ_g`, `0 ≤ μ_g + μ_h`, `StrictMono A`, and `0 ≤ A 0`, the auxiliary coefficient
satisfies `1 ≤ sr2CoeffB μ_g μ_h A k`. -/
theorem one_le_sr2CoeffB_of_nonneg {μ_g μ_h : ℝ} {A : ℕ → ℝ} (hμg : 0 ≤ μ_g)
    (hμ : 0 ≤ μ_g + μ_h) (hA : StrictMono A) (hA0 : 0 ≤ A 0) (k : ℕ) :
    1 ≤ sr2CoeffB μ_g μ_h A k := by
  have hAk : 0 ≤ A k := hA0.trans (hA.monotone (Nat.zero_le k))
  have hsub_pos : 0 < A (k + 1) - A k := sub_pos.2 (hA (Nat.lt_succ_self k))
  have h1μ_pos : 0 < 1 + (μ_g + μ_h) * A k := by positivity
  have hnum2 : 0 ≤ μ_g * A (k + 1) + μ_h * A k := by
    rw [show μ_g * A (k + 1) + μ_h * A k = μ_g * (A (k + 1) - A k) + (μ_g + μ_h) * A k by ring]
    positivity
  have hfirst : 1 ≤ A (k + 1) / (A (k + 1) - A k) := (le_div_iff₀ hsub_pos).2 (by linarith)
  have hsecond : 0 ≤ (μ_g * A (k + 1) + μ_h * A k) / (2 * (1 + (μ_g + μ_h) * A k)) :=
    div_nonneg hnum2 (by positivity)
  rw [sr2CoeffB_def]; linarith

/-- Positivity `0 < sr2CoeffB μ_g μ_h A k` for any strictly increasing nonnegative sequence `A`
when `0 ≤ μ_g` and `0 ≤ μ_g + μ_h`. -/
theorem sr2CoeffB_pos_of_nonneg {μ_g μ_h : ℝ} {A : ℕ → ℝ} (hμg : 0 ≤ μ_g)
    (hμ : 0 ≤ μ_g + μ_h) (hA : StrictMono A) (hA0 : 0 ≤ A 0) (k : ℕ) :
    0 < sr2CoeffB μ_g μ_h A k :=
  lt_of_lt_of_le zero_lt_one (one_le_sr2CoeffB_of_nonneg hμg hμ hA hA0 k)

/-- Positivity `0 < sr2ProxStep μ_g μ_h A k` for any strictly increasing nonnegative sequence `A`
when `0 ≤ μ_g` and `0 ≤ μ_g + μ_h`. -/
theorem sr2ProxStep_pos_of_nonneg {μ_g μ_h : ℝ} {A : ℕ → ℝ} (hμg : 0 ≤ μ_g)
    (hμ : 0 ≤ μ_g + μ_h) (hA : StrictMono A) (hA0 : 0 ≤ A 0) (k : ℕ) :
    0 < sr2ProxStep μ_g μ_h A k := by
  have hAk : 0 ≤ A k := hA0.trans (hA.monotone (Nat.zero_le k))
  have hsub_pos : 0 < A (k + 1) - A k := sub_pos.2 (hA (Nat.lt_succ_self k))
  have hB_pos : 0 < sr2CoeffB μ_g μ_h A k := sr2CoeffB_pos_of_nonneg hμg hμ hA hA0 k
  rw [sr2ProxStep_def]; positivity

/-- Proximal step well-definedness `0 < μ_h * sr2ProxStep μ_g μ_h A k + 1` for any strictly
increasing nonnegative sequence `A` when `0 ≤ μ_g` and `0 ≤ μ_g + μ_h`. -/
theorem one_add_mul_sr2ProxStep_pos_of_nonneg {μ_g μ_h : ℝ} {A : ℕ → ℝ} (hμg : 0 ≤ μ_g)
    (hμ : 0 ≤ μ_g + μ_h) (hA : StrictMono A) (hA0 : 0 ≤ A 0) (k : ℕ) :
    0 < μ_h * sr2ProxStep μ_g μ_h A k + 1 := by
  have hB_pos : 0 < sr2CoeffB μ_g μ_h A k := sr2CoeffB_pos_of_nonneg hμg hμ hA hA0 k
  exact (one_add_mul_sr2ProxStep_pos_iff hA hA0 hμ hB_pos.ne').2 hB_pos

/-- Positivity `0 < sr2CoeffB μ_g μ_h A k` for any admissible step sequence
`IsAdmissibleStepSeq L_g μ_g μ_h A` with `0 < L_g` and `0 ≤ μ_g + μ_h` (allowing `μ_g < 0`). -/
theorem sr2CoeffB_pos_of_isAdmissibleStepSeq {L_g μ_g μ_h : ℝ} {A : ℕ → ℝ} (hL : 0 < L_g)
    (hμ : 0 ≤ μ_g + μ_h) (hA : IsAdmissibleStepSeq L_g μ_g μ_h A) (k : ℕ) :
    0 < sr2CoeffB μ_g μ_h A k := by
  have hAk : 0 ≤ A k := hA.nonneg k
  have hsub_pos : 0 < A (k + 1) - A k := hA.sub_pos k
  have h1μ_pos : 0 < 1 + (μ_g + μ_h) * A k := by positivity
  have hnum_id :
      (L_g - μ_g) * (A (k + 1) - A k) ^ 2 + (A (k + 1) - A k) * (μ_g * A (k + 1) + μ_h * A k) =
        (A (k + 1) - A k) * (L_g * (A (k + 1) - A k) + (μ_g + μ_h) * A k) := by ring
  have hnum_pos :
      0 < 2 * (1 + (μ_g + μ_h) * A k) * A (k + 1) +
        (A (k + 1) - A k) * (μ_g * A (k + 1) + μ_h * A k) := by
    have hrhs_pos : 0 < (A (k + 1) - A k) * (L_g * (A (k + 1) - A k) + (μ_g + μ_h) * A k) := by
      positivity
    linarith [hA.step_le k, hnum_id]
  have hden_pos : 0 < 2 * (1 + (μ_g + μ_h) * A k) * (A (k + 1) - A k) := by positivity
  have hB_eq : sr2CoeffB μ_g μ_h A k =
      (2 * (1 + (μ_g + μ_h) * A k) * A (k + 1) +
        (A (k + 1) - A k) * (μ_g * A (k + 1) + μ_h * A k)) /
        (2 * (1 + (μ_g + μ_h) * A k) * (A (k + 1) - A k)) := by
    rw [sr2CoeffB_def]; field_simp [hsub_pos.ne', h1μ_pos.ne']
  rw [hB_eq]
  exact div_pos hnum_pos hden_pos

/-- Positivity `0 < sr2ProxStep μ_g μ_h A k` for any admissible step sequence
`IsAdmissibleStepSeq L_g μ_g μ_h A` with `0 < L_g` and `0 ≤ μ_g + μ_h`. -/
theorem sr2ProxStep_pos_of_isAdmissibleStepSeq {L_g μ_g μ_h : ℝ} {A : ℕ → ℝ} (hL : 0 < L_g)
    (hμ : 0 ≤ μ_g + μ_h) (hA : IsAdmissibleStepSeq L_g μ_g μ_h A) (k : ℕ) :
    0 < sr2ProxStep μ_g μ_h A k := by
  have hAk : 0 ≤ A k := hA.nonneg k
  have hsub_pos : 0 < A (k + 1) - A k := hA.sub_pos k
  have hB_pos : 0 < sr2CoeffB μ_g μ_h A k := sr2CoeffB_pos_of_isAdmissibleStepSeq hL hμ hA k
  rw [sr2ProxStep_def]; positivity

/-- Proximal step well-definedness `0 < μ_h * sr2ProxStep μ_g μ_h A k + 1` for any admissible step
sequence `IsAdmissibleStepSeq L_g μ_g μ_h A` with `0 < L_g` and `0 ≤ μ_g + μ_h`. -/
theorem one_add_mul_sr2ProxStep_pos_of_isAdmissibleStepSeq {L_g μ_g μ_h : ℝ} {A : ℕ → ℝ}
    (hL : 0 < L_g) (hμ : 0 ≤ μ_g + μ_h) (hA : IsAdmissibleStepSeq L_g μ_g μ_h A) (k : ℕ) :
    0 < μ_h * sr2ProxStep μ_g μ_h A k + 1 := by
  have hB_pos : 0 < sr2CoeffB μ_g μ_h A k := sr2CoeffB_pos_of_isAdmissibleStepSeq hL hμ hA k
  exact (one_add_mul_sr2ProxStep_pos_iff hA.strictMono (hA.nonneg 0) hμ hB_pos.ne').2 hB_pos

/-- Positivity of `B_{k+1}` along the canonical schedule `sr2WeightSeq`. -/
theorem sr2CoeffB_sr2WeightSeq_pos {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) (k : ℕ) :
    0 < sr2CoeffB μ_g μ_h (sr2WeightSeq L_g μ_g μ_h) k :=
  sr2CoeffB_pos_of_isAdmissibleStepSeq hL hμ (isAdmissibleStepSeq_sr2WeightSeq hμL hμ) k

/-- Positivity of `η_{k+1}` along the canonical schedule `sr2WeightSeq`. -/
theorem sr2ProxStep_sr2WeightSeq_pos {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) (k : ℕ) :
    0 < sr2ProxStep μ_g μ_h (sr2WeightSeq L_g μ_g μ_h) k :=
  sr2ProxStep_pos_of_isAdmissibleStepSeq hL hμ (isAdmissibleStepSeq_sr2WeightSeq hμL hμ) k

/-- Proximal well-definedness `0 < μ_h * η_{k+1} + 1` along `sr2WeightSeq`. -/
theorem one_add_mul_sr2ProxStep_sr2WeightSeq_pos {L_g μ_g μ_h : ℝ} (hL : 0 < L_g)
    (hμL : μ_g < L_g) (hμ : 0 ≤ μ_g + μ_h) (k : ℕ) :
    0 < μ_h * sr2ProxStep μ_g μ_h (sr2WeightSeq L_g μ_g μ_h) k + 1 :=
  one_add_mul_sr2ProxStep_pos_of_isAdmissibleStepSeq hL hμ
    (isAdmissibleStepSeq_sr2WeightSeq hμL hμ) k

/-- Counterexample showing that `0 < μ_h * η_{k+1} + 1` can fail for an unconstrained strictly
increasing nonnegative sequence `{A_k}` when `μ_g < 0`: for `μ_g = -1`, `μ_h = 2`
(`μ_g + μ_h = 1 ≥ 0`), and `A k = 4 * k`, at `k = 0` we obtain `B_1 = -1` and
`μ_h * η_1 + 1 = -3 < 0`. -/
theorem not_lemma7_unconstrained_of_neg_mu_g :
    let A : ℕ → ℝ := fun k ↦ (4 * k : ℝ)
    (0 : ℝ) ≤ -1 + 2 ∧ StrictMono A ∧ (∀ k : ℕ, 0 ≤ A k) ∧
      sr2CoeffB (-1) 2 A 0 = -1 ∧
      2 * ((A 1 - A 0) / (2 * (1 + (-1 + 2) * A 0) * sr2CoeffB (-1) 2 A 0)) + 1 = -3 ∧
      ¬ (0 < 2 * sr2ProxStep (-1) 2 A 0 + 1) := by
  intro A
  have hstrict : StrictMono A := fun m n hmn ↦ by
    dsimp [A]; have : (m : ℝ) < n := Nat.cast_lt.2 hmn; linarith
  have hnonneg : ∀ k : ℕ, 0 ≤ A k := fun k ↦ by dsimp [A]; positivity
  have hA0 : A 0 = 0 := by simp [A]
  have hA1 : A 1 = 4 := by norm_num [A]
  have hB : sr2CoeffB (-1) 2 A 0 = -1 := by rw [sr2CoeffB_def, hA0, hA1]; norm_num
  have hval : 2 * ((A 1 - A 0) / (2 * (1 + (-1 + 2) * A 0) * sr2CoeffB (-1) 2 A 0)) + 1 = -3 := by
    rw [hB, hA0, hA1]; norm_num
  have hnot : ¬ (0 < 2 * sr2ProxStep (-1) 2 A 0 + 1) := by rw [sr2ProxStep_def, hval]; norm_num
  exact ⟨by norm_num, hstrict, hnonneg, hB, hval, hnot⟩

end WellDefinedness

/-! ### 3. Growth bounds and Appendix C rate comparison -/

section GrowthBounds

/-- Exponential growth factor `r` of SR2 strongly convex FISTA defined via
`q₁ = μ_g / L_g` and `q₂ = μ_h / L_g`. -/
def sr2GrowthFactor (L_g μ_g μ_h : ℝ) : ℝ :=
  let q₁ := μ_g / L_g
  let q₂ := μ_h / L_g
  (1 + q₂ + Real.sqrt ((q₁ + q₂) * (2 - q₁ + q₂))) / (1 - q₁)

/-- Definitional formula for `sr2GrowthFactor`. -/
theorem sr2GrowthFactor_def (L_g μ_g μ_h : ℝ) :
    sr2GrowthFactor L_g μ_g μ_h =
      let q₁ := μ_g / L_g
      let q₂ := μ_h / L_g
      (1 + q₂ + Real.sqrt ((q₁ + q₂) * (2 - q₁ + q₂))) / (1 - q₁) := rfl

@[simp, grind =]
theorem sr2GrowthFactor_apply (L_g μ_g μ_h : ℝ) :
    sr2GrowthFactor L_g μ_g μ_h =
      (1 + μ_h / L_g + Real.sqrt ((μ_g / L_g + μ_h / L_g) * (2 - μ_g / L_g + μ_h / L_g))) /
        (1 - μ_g / L_g) := rfl

/-- Unnormalized quotient form of `sr2GrowthFactor` for `0 < L_g`. -/
theorem sr2GrowthFactor_eq_div {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) :
    sr2GrowthFactor L_g μ_g μ_h =
      (L_g + μ_h + Real.sqrt ((μ_g + μ_h) * (2 * L_g - μ_g + μ_h))) / (L_g - μ_g) := by
  have hsq :
      (μ_g / L_g + μ_h / L_g) * (2 - μ_g / L_g + μ_h / L_g) =
        ((μ_g + μ_h) * (2 * L_g - μ_g + μ_h)) / L_g ^ 2 := by
    field_simp [hL.ne']
  rw [sr2GrowthFactor_apply, hsq, Real.sqrt_div' _ (sq_nonneg L_g), Real.sqrt_sq hL.le]
  field_simp [hL.ne']

/-- Non-contractive bound `1 ≤ sr2GrowthFactor L_g μ_g μ_h` when `0 < L_g`, `μ_g < L_g`,
and `0 ≤ μ_g + μ_h`. -/
theorem one_le_sr2GrowthFactor {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) :
    1 ≤ sr2GrowthFactor L_g μ_g μ_h := by
  rw [sr2GrowthFactor_eq_div hL, le_div_iff₀ (sub_pos.2 hμL)]
  linarith [Real.sqrt_nonneg ((μ_g + μ_h) * (2 * L_g - μ_g + μ_h))]

/-- Strict growth `1 < sr2GrowthFactor L_g μ_g μ_h` when `0 < L_g`, `μ_g < L_g`,
and `0 < μ_g + μ_h`. -/
theorem one_lt_sr2GrowthFactor {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g)
    (hμ : 0 < μ_g + μ_h) :
    1 < sr2GrowthFactor L_g μ_g μ_h := by
  rw [sr2GrowthFactor_eq_div hL, lt_div_iff₀ (sub_pos.2 hμL)]
  linarith [Real.sqrt_nonneg ((μ_g + μ_h) * (2 * L_g - μ_g + μ_h))]

/-- One-step exponential growth `r * A_k ≤ A_{k+1}` along `sr2WeightSeq`. -/
theorem mul_sr2GrowthFactor_le_sr2WeightSeq_succ {L_g μ_g μ_h : ℝ} (hL : 0 < L_g)
    (hμL : μ_g < L_g) (hμ : 0 ≤ μ_g + μ_h) (k : ℕ) :
    sr2GrowthFactor L_g μ_g μ_h * sr2WeightSeq L_g μ_g μ_h k ≤
      sr2WeightSeq L_g μ_g μ_h (k + 1) := by
  have hLbar : 0 < L_g - μ_g := sub_pos.2 hμL
  have hM : 0 < L_g + μ_h := by linarith
  have ha : 0 ≤ sr2WeightSeq L_g μ_g μ_h k := sr2WeightSeq_nonneg hμL hμ k
  set a := sr2WeightSeq L_g μ_g μ_h k
  set c := (μ_g + μ_h) * (2 * L_g - μ_g + μ_h)
  rw [sr2GrowthFactor_eq_div hL, sr2WeightSeq_succ, sr2StepNext_def, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hLbar.le
  have hmul : a * Real.sqrt c = Real.sqrt (c * a ^ 2) :=
    calc a * Real.sqrt c = Real.sqrt (a ^ 2) * Real.sqrt c := by rw [Real.sqrt_sq ha]
      _ = Real.sqrt (c * a ^ 2) := by rw [← Real.sqrt_mul (sq_nonneg a), mul_comm]
  have hlin : 0 ≤ 2 * (L_g + μ_h) * a + 1 := by positivity
  have hrad : Real.sqrt (c * a ^ 2) ≤ Real.sqrt (c * a ^ 2 + 2 * (L_g + μ_h) * a + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Multi-step exponential growth `A_m * r ^ n ≤ A_{m + n}` along `sr2WeightSeq`. -/
theorem sr2WeightSeq_mul_pow_le_add {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) (m n : ℕ) :
    sr2WeightSeq L_g μ_g μ_h m * sr2GrowthFactor L_g μ_g μ_h ^ n ≤
      sr2WeightSeq L_g μ_g μ_h (m + n) := by
  have hr : 0 ≤ sr2GrowthFactor L_g μ_g μ_h :=
    le_trans zero_le_one (one_le_sr2GrowthFactor hL hμL hμ)
  induction n with
  | zero => simp
  | succ n ih =>
    calc sr2WeightSeq L_g μ_g μ_h m * sr2GrowthFactor L_g μ_g μ_h ^ (n + 1)
        = sr2GrowthFactor L_g μ_g μ_h *
            (sr2WeightSeq L_g μ_g μ_h m * sr2GrowthFactor L_g μ_g μ_h ^ n) := by ring
      _ ≤ sr2GrowthFactor L_g μ_g μ_h * sr2WeightSeq L_g μ_g μ_h (m + n) :=
        mul_le_mul_of_nonneg_left ih hr
      _ ≤ sr2WeightSeq L_g μ_g μ_h (m + (n + 1)) := by
        rw [← Nat.add_assoc]; exact mul_sr2GrowthFactor_le_sr2WeightSeq_succ hL hμL hμ (m + n)

/-- Exponential lower bound `2 / (L_g - μ_g) * r ^ (k - 1) ≤ A_k` for all `k ≥ 1`. -/
theorem exp_growth_le_sr2WeightSeq {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) {k : ℕ} (hk : 1 ≤ k) :
    2 / (L_g - μ_g) * sr2GrowthFactor L_g μ_g μ_h ^ (k - 1) ≤
      sr2WeightSeq L_g μ_g μ_h k := by
  have h := sr2WeightSeq_mul_pow_le_add hL hμL hμ 1 (k - 1)
  rwa [sr2WeightSeq_one, show 1 + (k - 1) = k by omega] at h

/-- Sharp general quadratic growth `(k : ℝ) ^ 2 / (2 * (L_g - μ_g)) ≤ A_k` for all `μ_g < L_g`
and `0 ≤ μ_g + μ_h` (including `μ_g < 0`). -/
theorem quad_growth_sub_le_sr2WeightSeq {L_g μ_g μ_h : ℝ} (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) (k : ℕ) :
    (k : ℝ) ^ 2 / (2 * (L_g - μ_g)) ≤ sr2WeightSeq L_g μ_g μ_h k := by
  have hLbar : 0 < L_g - μ_g := sub_pos.2 hμL
  have hM : L_g - μ_g ≤ L_g + μ_h := by linarith
  have h2 : 0 < 2 * L_g - μ_g + μ_h := by linarith
  have hkey : (k : ℝ) ^ 2 ≤ 2 * (L_g - μ_g) * sr2WeightSeq L_g μ_g μ_h k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_nonneg : 0 ≤ sr2WeightSeq L_g μ_g μ_h k := sr2WeightSeq_nonneg hμL hμ k
      have hdisc : 2 * (L_g - μ_g) * sr2WeightSeq L_g μ_g μ_h k ≤
          (μ_g + μ_h) * (2 * L_g - μ_g + μ_h) * sr2WeightSeq L_g μ_g μ_h k ^ 2 +
            2 * (L_g + μ_h) * sr2WeightSeq L_g μ_g μ_h k + 1 := by
        have hq : 0 ≤ (μ_g + μ_h) * (2 * L_g - μ_g + μ_h) *
            sr2WeightSeq L_g μ_g μ_h k ^ 2 := by positivity
        nlinarith
      have hsqrt_le : (k : ℝ) ≤
          Real.sqrt ((μ_g + μ_h) * (2 * L_g - μ_g + μ_h) * sr2WeightSeq L_g μ_g μ_h k ^ 2 +
            2 * (L_g + μ_h) * sr2WeightSeq L_g μ_g μ_h k + 1) := by
        calc (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg k)).symm
          _ ≤ Real.sqrt (2 * (L_g - μ_g) * sr2WeightSeq L_g μ_g μ_h k) := Real.sqrt_le_sqrt ih
          _ ≤ _ := Real.sqrt_le_sqrt hdisc
      have hmul_eq : 2 * (L_g - μ_g) * sr2WeightSeq L_g μ_g μ_h (k + 1) =
          2 * ((L_g + μ_h) * sr2WeightSeq L_g μ_g μ_h k + 1 +
            Real.sqrt ((μ_g + μ_h) * (2 * L_g - μ_g + μ_h) * sr2WeightSeq L_g μ_g μ_h k ^ 2 +
              2 * (L_g + μ_h) * sr2WeightSeq L_g μ_g μ_h k + 1)) := by
        rw [sr2WeightSeq_succ, sr2StepNext_def]; field_simp [hLbar.ne']
      rw [Nat.cast_succ, hmul_eq]; nlinarith
  rwa [div_le_iff₀ (by positivity), mul_comm (sr2WeightSeq L_g μ_g μ_h k) _]

/-- Quadratic lower bound `(k : ℝ) ^ 2 / (2 * L_g) ≤ A_k` when `0 ≤ μ_g`, `μ_g < L_g`, and
`0 ≤ μ_g + μ_h`. -/
theorem quad_growth_le_sr2WeightSeq_of_nonneg {L_g μ_g μ_h : ℝ} (hμg : 0 ≤ μ_g)
    (hμL : μ_g < L_g) (hμ : 0 ≤ μ_g + μ_h) (k : ℕ) :
    (k : ℝ) ^ 2 / (2 * L_g) ≤ sr2WeightSeq L_g μ_g μ_h k := by
  have hLbar : 0 < L_g - μ_g := sub_pos.2 hμL
  have hdiv : (k : ℝ) ^ 2 / (2 * L_g) ≤ (k : ℝ) ^ 2 / (2 * (L_g - μ_g)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  exact hdiv.trans (quad_growth_sub_le_sr2WeightSeq hμL hμ k)

/-- Counterexample showing that `A_k ≥ k ^ 2 / (2 * L_g)` can fail when `μ_g < 0`:
for `L_g = 1`, `μ_g = -1`, `μ_h = 1` (`μ_g + μ_h = 0`), we have
`sr2WeightSeq 1 (-1) 1 4 < 4 ^ 2 / (2 * 1) = 8`. -/
theorem sr2WeightSeq_four_lt_quad_lg :
    sr2WeightSeq 1 (-1) 1 4 < (4 : ℝ) ^ 2 / (2 * 1) := by
  have h1 : sr2WeightSeq 1 (-1) 1 1 = 1 := by rw [sr2WeightSeq_one]; norm_num
  have hstep : ∀ a : ℝ, sr2StepNext 1 (-1) 1 a = a + (1 + Real.sqrt (4 * a + 1)) / 2 := by
    intro a; rw [sr2StepNext_def]; ring_nf
  have hsqrt5 : Real.sqrt 5 < 9 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : sr2WeightSeq 1 (-1) 1 2 < 21 / 8 := by
    rw [sr2WeightSeq_succ, hstep, h1]; norm_num at *; linarith
  have hsqrt2 : Real.sqrt (4 * sr2WeightSeq 1 (-1) 1 2 + 1) < 17 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h3 : sr2WeightSeq 1 (-1) 1 3 < 193 / 40 := by rw [sr2WeightSeq_succ, hstep]; linarith
  have hsqrt3 : Real.sqrt (4 * sr2WeightSeq 1 (-1) 1 3 + 1) < 91 / 20 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h4 : sr2WeightSeq 1 (-1) 1 4 < 38 / 5 := by rw [sr2WeightSeq_succ, hstep]; linarith
  linarith

/-- Strict growth-factor inequality: for `0 < q < 1`,
`1 + Real.sqrt (2 * q) + q < (1 + Real.sqrt (2 * q - q ^ 2)) / (1 - q)`. -/
theorem lemma8_sqrt_two_rate_ineq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 + Real.sqrt (2 * q) + q < (1 + Real.sqrt (2 * q - q ^ 2)) / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have h2q : 0 < 2 - q := by linarith
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsq2q : 0 < Real.sqrt (2 - q) := Real.sqrt_pos.2 h2q
  have hprod1 : Real.sqrt (2 * q) = Real.sqrt 2 * Real.sqrt q := Real.sqrt_mul two_pos.le q
  have hprod2 : Real.sqrt (2 * q - q ^ 2) = Real.sqrt (2 - q) * Real.sqrt q := by
    rw [show 2 * q - q ^ 2 = (2 - q) * q by ring, Real.sqrt_mul h2q.le]
  have hrationalize :
      Real.sqrt 2 - Real.sqrt (2 - q) = q / (Real.sqrt 2 + Real.sqrt (2 - q)) := by
    have hden : Real.sqrt 2 + Real.sqrt (2 - q) ≠ 0 := by positivity
    field_simp [hden]; ring_nf; rw [Real.sq_sqrt two_pos.le, Real.sq_sqrt h2q.le]; ring
  have hbound1 : Real.sqrt 2 - Real.sqrt (2 - q) < q / Real.sqrt 2 :=
    hrationalize ▸ div_lt_div_of_pos_left hq0 hsq2 (by linarith)
  have hbound2 : q / Real.sqrt 2 < Real.sqrt 2 * q := by
    rw [div_lt_iff₀ hsq2]
    nlinarith [Real.mul_self_sqrt two_pos.le]
  have hkey : Real.sqrt 2 - Real.sqrt (2 - q) < Real.sqrt 2 * q + q * Real.sqrt q := by
    have hnonneg : 0 ≤ q * Real.sqrt q := by positivity
    linarith
  have hstep : Real.sqrt (2 * q) - Real.sqrt (2 * q - q ^ 2) <
      q * Real.sqrt (2 * q) + q ^ 2 := by
    have hmul_q := mul_lt_mul_of_pos_right hkey hsqq
    rw [sub_mul, ← hprod1, ← hprod2] at hmul_q
    have hsq_eq : (Real.sqrt 2 * q + q * Real.sqrt q) * Real.sqrt q =
        q * Real.sqrt (2 * q) + q ^ 2 :=
      calc (Real.sqrt 2 * q + q * Real.sqrt q) * Real.sqrt q
          = q * (Real.sqrt 2 * Real.sqrt q) + q * (Real.sqrt q * Real.sqrt q) := by ring
        _ = q * Real.sqrt (2 * q) + q ^ 2 := by
          rw [← hprod1, Real.mul_self_sqrt hq0.le, sq]
    linarith
  have hident : (1 + Real.sqrt (2 * q) + q) * (1 - q) =
      1 + Real.sqrt (2 * q) - q * Real.sqrt (2 * q) - q ^ 2 := by ring
  exact (lt_div_iff₀ h1q).2 (by linarith)

/-- Rate comparison for composite strongly convex optimization with `μ_g > 0` and `μ_h = 0`:
`1 + Real.sqrt (2 * (μ_g / L_g)) + μ_g / L_g < sr2GrowthFactor L_g μ_g 0`. -/
theorem sr2GrowthFactor_gt_one_add_sqrt_two {L_g μ_g : ℝ} (hμg : 0 < μ_g) (hμL : μ_g < L_g) :
    1 + Real.sqrt (2 * (μ_g / L_g)) + μ_g / L_g < sr2GrowthFactor L_g μ_g 0 := by
  have hL : 0 < L_g := lt_trans hμg hμL
  have hr : sr2GrowthFactor L_g μ_g 0 =
      (1 + Real.sqrt (2 * (μ_g / L_g) - (μ_g / L_g) ^ 2)) / (1 - μ_g / L_g) := by
    rw [sr2GrowthFactor_apply]; ring_nf
  rw [hr]
  exact lemma8_sqrt_two_rate_ineq (div_pos hμg hL) ((div_lt_one hL).2 hμL)

end GrowthBounds

/-! ### 4. Sharp rational-in-`√r` schedule estimates -/

section SharpScheduleEstimates

/-- Exact quadratic identity for the growth factor `r = sr2GrowthFactor L_g μ_g μ_h`:
`(L_g - μ_g) * (r - 1) ^ 2 = 2 * (μ_g + μ_h) * r`. -/
theorem sr2GrowthFactor_sub_one_sq_mul {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) :
    (L_g - μ_g) * (sr2GrowthFactor L_g μ_g μ_h - 1) ^ 2 =
      2 * (μ_g + μ_h) * sr2GrowthFactor L_g μ_g μ_h := by
  set r := sr2GrowthFactor L_g μ_g μ_h
  have hLbar : 0 < L_g - μ_g := sub_pos.2 hμL
  have h2 : 0 < 2 * L_g - μ_g + μ_h := by linarith
  have hD : 0 ≤ (μ_g + μ_h) * (2 * L_g - μ_g + μ_h) := by positivity
  have hr_eq : (L_g - μ_g) * r - (L_g + μ_h) =
      Real.sqrt ((μ_g + μ_h) * (2 * L_g - μ_g + μ_h)) := by
    have hmul : (L_g - μ_g) * r =
        L_g + μ_h + Real.sqrt ((μ_g + μ_h) * (2 * L_g - μ_g + μ_h)) := by
      rw [show r = _ from sr2GrowthFactor_eq_div hL]; field_simp [hLbar.ne']
    linarith
  have hsq : ((L_g - μ_g) * r - (L_g + μ_h)) ^ 2 = (μ_g + μ_h) * (2 * L_g - μ_g + μ_h) := by
    rw [hr_eq, Real.sq_sqrt hD]
  have hbal :
      (L_g - μ_g) * ((L_g - μ_g) * (r - 1) ^ 2 - 2 * (μ_g + μ_h) * r) =
        ((L_g - μ_g) * r - (L_g + μ_h)) ^ 2 - (μ_g + μ_h) * (2 * L_g - μ_g + μ_h) := by ring
  have hzero : (L_g - μ_g) * ((L_g - μ_g) * (r - 1) ^ 2 - 2 * (μ_g + μ_h) * r) = 0 := by
    linarith
  rcases mul_eq_zero.1 hzero with h0 | h0
  · exact absurd h0 hLbar.ne'
  · linarith

/-- Rational parameterization of `(μ_g + μ_h) / (L_g - μ_g)` in `s = Real.sqrt r`. -/
theorem mu_div_sub_eq_sqrt_sr2GrowthFactor {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) :
    (μ_g + μ_h) / (L_g - μ_g) =
      (Real.sqrt (sr2GrowthFactor L_g μ_g μ_h) ^ 2 - 1) ^ 2 /
        (2 * Real.sqrt (sr2GrowthFactor L_g μ_g μ_h) ^ 2) := by
  have hLbar : L_g - μ_g ≠ 0 := (sub_pos.2 hμL).ne'
  have hr1 : 1 ≤ sr2GrowthFactor L_g μ_g μ_h := one_le_sr2GrowthFactor hL hμL hμ
  have hquad := sr2GrowthFactor_sub_one_sq_mul hL hμL hμ
  rw [Real.sq_sqrt (le_trans zero_le_one hr1)]
  field_simp [hLbar, (lt_of_lt_of_le zero_lt_one hr1).ne']
  linarith

/-- Rational parameterization of `(L_g + μ_h) / (L_g - μ_g)` in `s = Real.sqrt r`. -/
theorem add_div_sub_eq_sqrt_sr2GrowthFactor {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) :
    (L_g + μ_h) / (L_g - μ_g) =
      (Real.sqrt (sr2GrowthFactor L_g μ_g μ_h) ^ 4 + 1) /
        (2 * Real.sqrt (sr2GrowthFactor L_g μ_g μ_h) ^ 2) := by
  have hLbar : L_g - μ_g ≠ 0 := (sub_pos.2 hμL).ne'
  have hr1 : 1 ≤ sr2GrowthFactor L_g μ_g μ_h := one_le_sr2GrowthFactor hL hμL hμ
  have hs2 : Real.sqrt (sr2GrowthFactor L_g μ_g μ_h) ^ 2 ≠ 0 := by
    rw [Real.sq_sqrt (le_trans zero_le_one hr1)]; linarith
  have hsplit : (L_g + μ_h) / (L_g - μ_g) = 1 + (μ_g + μ_h) / (L_g - μ_g) := by
    field_simp [hLbar]; ring
  rw [hsplit, mu_div_sub_eq_sqrt_sr2GrowthFactor hL hμL hμ]
  field_simp [hs2]; ring

/-- Rational parameterization of `1 - (μ_g + μ_h) ^ 2 / (L_g + μ_h) ^ 2` in `s = Real.sqrt r`. -/
theorem e1Fac_eq_sqrt_sr2GrowthFactor {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) :
    1 - (μ_g + μ_h) ^ 2 / (L_g + μ_h) ^ 2 =
      4 * Real.sqrt (sr2GrowthFactor L_g μ_g μ_h) ^ 2 *
        (Real.sqrt (sr2GrowthFactor L_g μ_g μ_h) ^ 4 -
          Real.sqrt (sr2GrowthFactor L_g μ_g μ_h) ^ 2 + 1) /
        (Real.sqrt (sr2GrowthFactor L_g μ_g μ_h) ^ 4 + 1) ^ 2 := by
  have hLbar : L_g - μ_g ≠ 0 := (sub_pos.2 hμL).ne'
  have hM : L_g + μ_h ≠ 0 := by linarith
  have hr1 : 1 ≤ sr2GrowthFactor L_g μ_g μ_h := one_le_sr2GrowthFactor hL hμL hμ
  set s := Real.sqrt (sr2GrowthFactor L_g μ_g μ_h)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hr1)
  have hratio : (μ_g + μ_h) / (L_g + μ_h) =
      ((μ_g + μ_h) / (L_g - μ_g)) / ((L_g + μ_h) / (L_g - μ_g)) := by field_simp [hLbar, hM]
  rw [show 1 - (μ_g + μ_h) ^ 2 / (L_g + μ_h) ^ 2 = 1 - ((μ_g + μ_h) / (L_g + μ_h)) ^ 2 by
      rw [div_pow], hratio, mu_div_sub_eq_sqrt_sr2GrowthFactor hL hμL hμ,
    add_div_sub_eq_sqrt_sr2GrowthFactor hL hμL hμ]
  have hs4 : s ^ 4 + 1 ≠ 0 := by positivity
  field_simp [hs_pos.ne', hs4]; ring

/-- Positivity `0 < 1 - (μ_g + μ_h) ^ 2 / (L_g + μ_h) ^ 2` for `μ_g < L_g` and `0 ≤ μ_g + μ_h`. -/
theorem e1Fac_pos {L_g μ_g μ_h : ℝ} (hμL : μ_g < L_g) (hμ : 0 ≤ μ_g + μ_h) :
    0 < 1 - (μ_g + μ_h) ^ 2 / (L_g + μ_h) ^ 2 := by
  have hM : 0 < L_g + μ_h := by linarith
  exact sub_pos.2 ((div_lt_one (sq_pos_of_pos hM)).2 (by nlinarith))

/-- Quadratic lower-bound certificate for `sr2StepNext`:
if `Lbar * (y - a) ^ 2 - 2 * (1 + μ * a) * y ≤ 0` with `0 ≤ a`, then
`y ≤ sr2StepNext L_g μ_g μ_h a`. -/
theorem le_sr2StepNext_of_quad_nonpos {L_g μ_g μ_h a y : ℝ} (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) (ha : 0 ≤ a)
    (hy : (L_g - μ_g) * (y - a) ^ 2 - 2 * (1 + (μ_g + μ_h) * a) * y ≤ 0) :
    y ≤ sr2StepNext L_g μ_g μ_h a := by
  by_contra hlt
  push Not at hlt
  set x := sr2StepNext L_g μ_g μ_h a
  have hLbar : 0 < L_g - μ_g := sub_pos.2 hμL
  have hD : 1 ≤ Real.sqrt ((μ_g + μ_h) * (2 * L_g - μ_g + μ_h) * a ^ 2 +
      2 * (L_g + μ_h) * a + 1) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (sr2_disc_ge_one hμL hμ ha)
  have hx_eq := sr2StepNext_quad_eq hμL hμ ha
  have hx_slope : 1 + (μ_g + μ_h) * a < (L_g - μ_g) * (x - a) := by
    have hmul : (L_g - μ_g) * x = (L_g + μ_h) * a + 1 +
        Real.sqrt ((μ_g + μ_h) * (2 * L_g - μ_g + μ_h) * a ^ 2 + 2 * (L_g + μ_h) * a + 1) := by
      dsimp [x]; rw [sr2StepNext_def]; field_simp [hLbar.ne']
    linarith
  have hdiff_id :
      ((L_g - μ_g) * (y - a) ^ 2 - 2 * (1 + (μ_g + μ_h) * a) * y) -
        ((L_g - μ_g) * (x - a) ^ 2 - 2 * (1 + (μ_g + μ_h) * a) * x) =
      2 * ((L_g - μ_g) * (x - a) - (1 + (μ_g + μ_h) * a)) * (y - x) +
        (L_g - μ_g) * (y - x) ^ 2 := by ring
  have h1 : 0 < (L_g - μ_g) * (x - a) - (1 + (μ_g + μ_h) * a) := sub_pos.2 hx_slope
  have h2 : 0 < y - x := sub_pos.2 hlt
  have hpos : 0 < 2 * ((L_g - μ_g) * (x - a) - (1 + (μ_g + μ_h) * a)) * (y - x) +
      (L_g - μ_g) * (y - x) ^ 2 := by positivity
  linarith

/-- Sharp rational-in-`√r` lower bound on `A_2`:
`2 * (s ^ 2 + 1) ≤ (L_g - μ_g) * sr2WeightSeq L_g μ_g μ_h 2`. -/
theorem mul_sr2WeightSeq_two_ge {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) :
    2 * (Real.sqrt (sr2GrowthFactor L_g μ_g μ_h) ^ 2 + 1) ≤
      (L_g - μ_g) * sr2WeightSeq L_g μ_g μ_h 2 := by
  have hLbar : 0 < L_g - μ_g := sub_pos.2 hμL
  have hr1 : 1 ≤ sr2GrowthFactor L_g μ_g μ_h := one_le_sr2GrowthFactor hL hμL hμ
  set s := Real.sqrt (sr2GrowthFactor L_g μ_g μ_h)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hr1)
  have hμ_eq : (μ_g + μ_h) / (L_g - μ_g) = (s ^ 2 - 1) ^ 2 / (2 * s ^ 2) :=
    mu_div_sub_eq_sqrt_sr2GrowthFactor hL hμL hμ
  set L2 := 2 * (s ^ 2 + 1)
  have hq :
      (L_g - μ_g) * (L2 / (L_g - μ_g) - 2 / (L_g - μ_g)) ^ 2 -
        2 * (1 + (μ_g + μ_h) * (2 / (L_g - μ_g))) * (L2 / (L_g - μ_g)) ≤ 0 := by
    have hbal :
        (L_g - μ_g) * ((L_g - μ_g) * (L2 / (L_g - μ_g) - 2 / (L_g - μ_g)) ^ 2 -
          2 * (1 + (μ_g + μ_h) * (2 / (L_g - μ_g))) * (L2 / (L_g - μ_g))) =
        (L2 - 2) ^ 2 - 2 * (1 + 2 * ((μ_g + μ_h) / (L_g - μ_g))) * L2 := by
      field_simp [hLbar.ne']
    have hval : (L2 - 2) ^ 2 - 2 * (1 + 2 * ((μ_g + μ_h) / (L_g - μ_g))) * L2 = -4 / s ^ 2 := by
      rw [hμ_eq]; dsimp [L2]; field_simp [hs_pos.ne']; ring
    have hneg : -4 / s ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg s)
    exact nonpos_of_mul_nonpos_right (by linarith [hbal, hval, hneg]) hLbar
  have hle : L2 / (L_g - μ_g) ≤ sr2WeightSeq L_g μ_g μ_h 2 := by
    rw [sr2WeightSeq_succ, sr2WeightSeq_one]
    exact le_sr2StepNext_of_quad_nonpos hμL hμ (div_nonneg two_pos.le hLbar.le) hq
  exact (div_le_iff₀' hLbar).1 hle

/-- Sharp rational-in-`√r` lower bound on `A_3`:
`2 * (s ^ 4 + s ^ 2 + 1) + 1 / s ^ 4 ≤ (L_g - μ_g) * sr2WeightSeq L_g μ_g μ_h 3`. -/
theorem mul_sr2WeightSeq_three_ge {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) :
    2 * (Real.sqrt (sr2GrowthFactor L_g μ_g μ_h) ^ 4 +
        Real.sqrt (sr2GrowthFactor L_g μ_g μ_h) ^ 2 + 1) +
      1 / Real.sqrt (sr2GrowthFactor L_g μ_g μ_h) ^ 4 ≤
      (L_g - μ_g) * sr2WeightSeq L_g μ_g μ_h 3 := by
  have hLbar : 0 < L_g - μ_g := sub_pos.2 hμL
  have hr1 : 1 ≤ sr2GrowthFactor L_g μ_g μ_h := one_le_sr2GrowthFactor hL hμL hμ
  set s := Real.sqrt (sr2GrowthFactor L_g μ_g μ_h)
  have hs1 : 1 ≤ s := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt hr1
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hμ_eq : (μ_g + μ_h) / (L_g - μ_g) = (s ^ 2 - 1) ^ 2 / (2 * s ^ 2) :=
    mu_div_sub_eq_sqrt_sr2GrowthFactor hL hμL hμ
  set L2 := 2 * (s ^ 2 + 1)
  set L3 := 2 * (s ^ 4 + s ^ 2 + 1) + 1 / s ^ 4
  have hA2 : L2 / (L_g - μ_g) ≤ sr2WeightSeq L_g μ_g μ_h 2 :=
    (div_le_iff₀' hLbar).2 (mul_sr2WeightSeq_two_ge hL hμL hμ)
  have hL2_nonneg : 0 ≤ L2 / (L_g - μ_g) := by positivity
  have hq :
      (L_g - μ_g) * (L3 / (L_g - μ_g) - L2 / (L_g - μ_g)) ^ 2 -
        2 * (1 + (μ_g + μ_h) * (L2 / (L_g - μ_g))) * (L3 / (L_g - μ_g)) ≤ 0 := by
    have hbal :
        (L_g - μ_g) * ((L_g - μ_g) * (L3 / (L_g - μ_g) - L2 / (L_g - μ_g)) ^ 2 -
          2 * (1 + (μ_g + μ_h) * (L2 / (L_g - μ_g))) * (L3 / (L_g - μ_g))) =
        (L3 - L2) ^ 2 - 2 * (1 + ((μ_g + μ_h) / (L_g - μ_g)) * L2) * L3 := by
      field_simp [hLbar.ne']
    have hval : (L3 - L2) ^ 2 - 2 * (1 + ((μ_g + μ_h) / (L_g - μ_g)) * L2) * L3 =
        -(2 * s ^ 8 + 2 * s ^ 6 + 2 * s ^ 2 - 1) / s ^ 8 := by
      rw [hμ_eq]; dsimp [L2, L3]; field_simp [hs_pos.ne']; ring
    have hnum_pos : 0 < 2 * s ^ 8 + 2 * s ^ 6 + 2 * s ^ 2 - 1 := by
      have hs2 : 1 ≤ s ^ 2 := by nlinarith
      nlinarith [sq_nonneg (s ^ 2), sq_nonneg (s ^ 3)]
    have hneg : -(2 * s ^ 8 + 2 * s ^ 6 + 2 * s ^ 2 - 1) / s ^ 8 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hs_pos.le 8)
    exact nonpos_of_mul_nonpos_right (by linarith [hbal, hval, hneg]) hLbar
  have hle1 := le_sr2StepNext_of_quad_nonpos hμL hμ hL2_nonneg hq
  have hle2 := sr2StepNext_mono hμL hμ hL2_nonneg hA2
  exact (div_le_iff₀' hLbar).1 (hle1.trans (by simpa only [sr2WeightSeq_succ] using hle2))

/-- Sharp `k = 1` base bound without the `1 / √r` factor:
`(A_1 - A_0) / √(1 + μ * A_1) ≤ √(A_1 / μ)`. -/
theorem sr2WeightSeq_one_div_sqrt_le {L_g μ_g μ_h : ℝ} (hμL : μ_g < L_g)
    (hμ : 0 < μ_g + μ_h) :
    (sr2WeightSeq L_g μ_g μ_h 1 - sr2WeightSeq L_g μ_g μ_h 0) /
        Real.sqrt (1 + (μ_g + μ_h) * sr2WeightSeq L_g μ_g μ_h 1) ≤
      Real.sqrt (sr2WeightSeq L_g μ_g μ_h 1 / (μ_g + μ_h)) := by
  have hA0 : sr2WeightSeq L_g μ_g μ_h 0 = 0 := sr2WeightSeq_zero L_g μ_g μ_h
  have hA1 : 0 < sr2WeightSeq L_g μ_g μ_h 1 := sr2WeightSeq_pos_succ hμL hμ.le 0
  have hdiv : sr2WeightSeq L_g μ_g μ_h 1 /
        Real.sqrt (1 + (μ_g + μ_h) * sr2WeightSeq L_g μ_g μ_h 1) ≤
      sr2WeightSeq L_g μ_g μ_h 1 / Real.sqrt ((μ_g + μ_h) * sr2WeightSeq L_g μ_g μ_h 1) :=
    div_le_div_of_nonneg_left hA1.le (Real.sqrt_pos.2 (mul_pos hμ hA1))
      (Real.sqrt_le_sqrt (by linarith))
  have heq : sr2WeightSeq L_g μ_g μ_h 1 / Real.sqrt ((μ_g + μ_h) * sr2WeightSeq L_g μ_g μ_h 1) =
      Real.sqrt (sr2WeightSeq L_g μ_g μ_h 1 / (μ_g + μ_h)) := by
    rw [Real.sqrt_mul hμ.le, Real.sqrt_div hA1.le, mul_comm (Real.sqrt (μ_g + μ_h)),
      ← div_div, Real.div_sqrt]
  rw [hA0, sub_zero]
  exact hdiv.trans_eq heq

/-- Inductive telescoping sum bound for the iterate-deviation series: for all `k ≥ 1`,
`∑ j ∈ Finset.range k, (A (j + 1) - A j) / √(1 + μ * A (j + 1)) ≤ (1 + 1 / √r) * √(A k / μ)`. -/
theorem telescoping_sqrt_bound {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g)
    (hμ : 0 < μ_g + μ_h) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k,
        (sr2WeightSeq L_g μ_g μ_h (j + 1) - sr2WeightSeq L_g μ_g μ_h j) /
          Real.sqrt (1 + (μ_g + μ_h) * sr2WeightSeq L_g μ_g μ_h (j + 1)) ≤
      (1 + 1 / Real.sqrt (sr2GrowthFactor L_g μ_g μ_h)) *
        Real.sqrt (sr2WeightSeq L_g μ_g μ_h k / (μ_g + μ_h)) := by
  set A := sr2WeightSeq L_g μ_g μ_h
  set μ := μ_g + μ_h
  set r := sr2GrowthFactor L_g μ_g μ_h
  set s := Real.sqrt r
  have hr1 : 1 < r := one_lt_sr2GrowthFactor hL hμL hμ
  have hs1 : 1 < s := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < _ := Real.sqrt_lt_sqrt zero_le_one hr1
  have hs_pos : 0 < s := lt_trans zero_lt_one hs1
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_one]
    exact (sr2WeightSeq_one_div_sqrt_le hμL hμ).trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith [div_pos one_pos hs_pos]))
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have hAm : 0 < A m := by
      rw [show m = m - 1 + 1 by omega]; exact sr2WeightSeq_pos_succ hμL hμ.le (m - 1)
    have hAm1 : 0 < A (m + 1) := sr2WeightSeq_pos_succ hμL hμ.le m
    have hsub : 0 < A (m + 1) - A m :=
      sub_pos.2 (sr2WeightSeq_strictMono hμL hμ.le (Nat.lt_succ_self m))
    have hstep_le : (A (m + 1) - A m) / Real.sqrt (1 + μ * A (m + 1)) ≤
        (A (m + 1) - A m) / Real.sqrt (μ * A (m + 1)) :=
      div_le_div_of_nonneg_left hsub.le (Real.sqrt_pos.2 (mul_pos hμ hAm1))
        (Real.sqrt_le_sqrt (by linarith))
    set t := Real.sqrt (A m / A (m + 1))
    set R := Real.sqrt (A (m + 1) / μ)
    have hR_pos : 0 < R := Real.sqrt_pos.2 (div_pos hAm1 hμ)
    have hAm_sqrt : Real.sqrt (A m / μ) = t * R := by
      rw [← Real.sqrt_mul (div_nonneg hAm.le hAm1.le)]
      congr 1; field_simp [hAm1.ne', hμ.ne']
    have hstep_eq : (A (m + 1) - A m) / Real.sqrt (μ * A (m + 1)) = (1 - t ^ 2) * R := by
      have ht2 : t ^ 2 = A m / A (m + 1) := Real.sq_sqrt (div_nonneg hAm.le hAm1.le)
      have hdivA : A (m + 1) / Real.sqrt (A (m + 1)) = Real.sqrt (A (m + 1)) := Real.div_sqrt
      rw [ht2, Real.sqrt_mul hμ.le]
      dsimp [R]
      rw [Real.sqrt_div hAm1.le]
      calc (A (m + 1) - A m) / (Real.sqrt μ * Real.sqrt (A (m + 1)))
          = ((A (m + 1) - A m) / A (m + 1)) * (A (m + 1) / Real.sqrt (A (m + 1))) /
              Real.sqrt μ := by field_simp [hAm1.ne', (Real.sqrt_pos.2 hAm1).ne']
        _ = (1 - A m / A (m + 1)) * (Real.sqrt (A (m + 1)) / Real.sqrt μ) := by
          rw [hdivA]; field_simp [hAm1.ne', (Real.sqrt_pos.2 hμ).ne']
    have ht_le : t ≤ 1 / s := by
      have hmul := mul_sr2GrowthFactor_le_sr2WeightSeq_succ hL hμL hμ.le m
      have hdiv : A m / A (m + 1) ≤ (1 / s) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (zero_le_one.trans hr1.le),
          div_le_div_iff₀ hAm1 (zero_lt_one.trans hr1)]
        linarith
      have h1s_nonneg : 0 ≤ 1 / s := by positivity
      calc t ≤ Real.sqrt ((1 / s) ^ 2) := Real.sqrt_le_sqrt hdiv
        _ = 1 / s := Real.sqrt_sq h1s_nonneg
    have hpoly : (1 + 1 / s) * t + (1 - t ^ 2) ≤ 1 + 1 / s := by
      have h1t : 0 ≤ 1 - t := by linarith [(div_lt_one hs_pos).2 hs1]
      have hst : 0 ≤ 1 / s - t := sub_nonneg.2 ht_le
      nlinarith [mul_nonneg h1t hst]
    have hcomb := add_le_add ih hstep_le
    rw [hAm_sqrt, hstep_eq] at hcomb
    calc
      ∑ j ∈ Finset.range m, (A (j + 1) - A j) / Real.sqrt (1 + μ * A (j + 1)) +
          (A (m + 1) - A m) / Real.sqrt (1 + μ * A (m + 1))
        ≤ ((1 + 1 / s) * t + (1 - t ^ 2)) * R := by linarith
      _ ≤ (1 + 1 / s) * R := mul_le_mul_of_nonneg_right hpoly hR_pos.le

private lemma quad_ratio_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    x / (1 + 2 * x - x ^ 2) ≤ y / (1 + 2 * y - y ^ 2) := by
  have hdx : 0 < 1 + 2 * x - x ^ 2 := by nlinarith
  have hdy : 0 < 1 + 2 * y - y ^ 2 := by nlinarith
  have hy0 : 0 ≤ y := hx0.trans hxy
  rw [div_le_div_iff₀ hdx hdy]
  have hpos : 0 ≤ (y - x) * (1 + x * y) := mul_nonneg (sub_nonneg.2 hxy) (by positivity)
  linarith

private lemma quad_complete_sq_bound {α c w : ℝ} (hc1 : c ^ 2 ≤ 1) :
    2 * (1 - w ^ 2) + (α * c + (1 - c ^ 2) * w) ^ 2 ≤
      2 * (1 + α ^ 2 * c ^ 2 / (1 + 2 * c ^ 2 - c ^ 4)) := by
  set p := 1 - c ^ 2
  have hden : 0 < 2 - p ^ 2 := by
    have hp : 0 ≤ p := sub_nonneg.2 hc1
    have hp1 : p ≤ 1 := by linarith [sq_nonneg c]
    nlinarith
  have hden_eq : 2 - p ^ 2 = 1 + 2 * c ^ 2 - c ^ 4 := by dsimp [p]; ring
  have hid : (2 - p ^ 2) * (2 * (1 - w ^ 2) + (α * c + p * w) ^ 2) =
      2 * (2 - p ^ 2 + α ^ 2 * c ^ 2) - ((2 - p ^ 2) * w - α * c * p) ^ 2 := by ring
  have hmul_le : (2 - p ^ 2) * (2 * (1 - w ^ 2) + (α * c + p * w) ^ 2) ≤
      2 * (2 - p ^ 2 + α ^ 2 * c ^ 2) := by
    linarith [hid, sq_nonneg ((2 - p ^ 2) * w - α * c * p)]
  rw [← le_div_iff₀' hden] at hmul_le
  have hrhs : 2 * (2 - p ^ 2 + α ^ 2 * c ^ 2) / (2 - p ^ 2) =
      2 * (1 + α ^ 2 * c ^ 2 / (1 + 2 * c ^ 2 - c ^ 4)) := by
    rw [hden_eq]; field_simp [(hden_eq ▸ hden).ne']
  exact hmul_le.trans_eq hrhs

private lemma lyapunov_step_rat_bound {A_prev A_curr μ E S_prev u α s : ℝ}
    (hA_prev : 0 < A_prev) (hA_lt : A_prev < A_curr) (hμ : 0 < μ) (hE : 0 < E)
    (hS0 : 0 ≤ S_prev) (hS_le : S_prev ≤ α * Real.sqrt (E * A_prev / μ)) (hu0 : 0 ≤ u)
    (hs : 1 < s) (hrat : A_prev / A_curr ≤ 1 / s ^ 2) :
    (E - (1 + μ * A_curr) * u ^ 2) / A_curr +
        (μ / 2) * ((S_prev + (A_curr - A_prev) * u) / A_curr) ^ 2 ≤
      (E / A_curr) * ((s ^ 4 + (α ^ 2 + 2) * s ^ 2 - 1) / (s ^ 4 + 2 * s ^ 2 - 1)) := by
  have hA_curr : 0 < A_curr := lt_trans hA_prev hA_lt
  have hs_pos : 0 < s := lt_trans zero_lt_one hs
  set c := Real.sqrt (A_prev / A_curr)
  set B := Real.sqrt E
  set w := Real.sqrt (μ * A_curr) * (u / B)
  have hB_pos : 0 < B := Real.sqrt_pos.2 hE
  have hB_sq : B ^ 2 = E := Real.sq_sqrt hE.le
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = A_prev / A_curr := Real.sq_sqrt (div_nonneg hA_prev.le hA_curr.le)
  have hc2_le1 : c ^ 2 ≤ 1 := hc_sq ▸ (div_le_one hA_curr).2 hA_lt.le
  have h1 : (E - (1 + μ * A_curr) * u ^ 2) / A_curr ≤ (E / (2 * A_curr)) * (2 * (1 - w ^ 2)) := by
    have hdrop : (E - (1 + μ * A_curr) * u ^ 2) / A_curr ≤ (E - μ * A_curr * u ^ 2) / A_curr :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg u]) hA_curr.le
    have heq : (E - μ * A_curr * u ^ 2) / A_curr = (E / (2 * A_curr)) * (2 * (1 - w ^ 2)) := by
      dsimp [w]; rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hμ.le hA_curr.le), hB_sq]
      field_simp [hA_curr.ne', hE.ne']
    exact hdrop.trans_eq heq
  have h2 : (μ / 2) * ((S_prev + (A_curr - A_prev) * u) / A_curr) ^ 2 ≤
      (E / (2 * A_curr)) * (α * c + (1 - c ^ 2) * w) ^ 2 := by
    have hsub_nonneg : 0 ≤ (A_curr - A_prev) * u := mul_nonneg (sub_nonneg.2 hA_lt.le) hu0
    have hsum_le : S_prev + (A_curr - A_prev) * u ≤
        α * Real.sqrt (E * A_prev / μ) + (A_curr - A_prev) * u := add_le_add hS_le le_rfl
    have hsum_nonneg : 0 ≤ S_prev + (A_curr - A_prev) * u := add_nonneg hS0 hsub_nonneg
    have hmul_sq : (μ / 2) * ((S_prev + (A_curr - A_prev) * u) / A_curr) ^ 2 ≤
        (μ / 2) * ((α * Real.sqrt (E * A_prev / μ) + (A_curr - A_prev) * u) / A_curr) ^ 2 := by
      gcongr
    have hsqrt_id : Real.sqrt (E * A_prev / μ) = A_curr * B / Real.sqrt (μ * A_curr) * c := by
      have hsq_eq : (A_curr * B / Real.sqrt (μ * A_curr) * c) ^ 2 = E * A_prev / μ := by
        rw [mul_pow, div_pow, mul_pow, hB_sq, hc_sq, Real.sq_sqrt (mul_nonneg hμ.le hA_curr.le)]
        field_simp [hA_curr.ne', hμ.ne']
      rw [← hsq_eq, Real.sqrt_sq (by positivity)]
    have hu_id : u = B / Real.sqrt (μ * A_curr) * w := by
      dsimp [w]; field_simp [(Real.sqrt_pos.2 (mul_pos hμ hA_curr)).ne', hB_pos.ne']
    have hlin_id : (α * Real.sqrt (E * A_prev / μ) + (A_curr - A_prev) * u) / A_curr =
        (B / Real.sqrt (μ * A_curr)) * (α * c + (1 - c ^ 2) * w) := by
      rw [hsqrt_id]; conv_lhs => lhs; rhs; rw [hu_id]
      rw [hc_sq]; field_simp [hA_curr.ne', (Real.sqrt_pos.2 (mul_pos hμ hA_curr)).ne']
    have heq2 : (μ / 2) * ((α * Real.sqrt (E * A_prev / μ) + (A_curr - A_prev) * u) / A_curr) ^ 2 =
        (E / (2 * A_curr)) * (α * c + (1 - c ^ 2) * w) ^ 2 := by
      rw [hlin_id, mul_pow, div_pow, hB_sq, Real.sq_sqrt (mul_nonneg hμ.le hA_curr.le)]
      field_simp [hμ.ne', hA_curr.ne']
    exact hmul_sq.trans_eq heq2
  have h3 : (E - (1 + μ * A_curr) * u ^ 2) / A_curr +
      (μ / 2) * ((S_prev + (A_curr - A_prev) * u) / A_curr) ^ 2 ≤
      (E / A_curr) * (1 + α ^ 2 * (A_prev / A_curr) /
        (1 + 2 * (A_prev / A_curr) - (A_prev / A_curr) ^ 2)) := by
    calc _ ≤ (E / (2 * A_curr)) * (2 * (1 - w ^ 2) + (α * c + (1 - c ^ 2) * w) ^ 2) := by
          linarith
      _ ≤ (E / (2 * A_curr)) * (2 * (1 + α ^ 2 * c ^ 2 / (1 + 2 * c ^ 2 - c ^ 4))) :=
        mul_le_mul_of_nonneg_left (quad_complete_sq_bound hc2_le1) (by positivity)
      _ = (E / A_curr) * (1 + α ^ 2 * (A_prev / A_curr) /
            (1 + 2 * (A_prev / A_curr) - (A_prev / A_curr) ^ 2)) := by
        rw [← hc_sq]; ring
  have hqm := quad_ratio_mono (div_nonneg hA_prev.le hA_curr.le) hrat
    ((div_le_one hA_curr).2 hA_lt.le) (by rw [div_le_one (sq_pos_of_pos hs_pos)]; nlinarith)
  have hden_pos : 0 < s ^ 4 + 2 * s ^ 2 - 1 := by nlinarith [sq_nonneg s]
  have hq_id : 1 + α ^ 2 * ((1 / s ^ 2) / (1 + 2 * (1 / s ^ 2) - (1 / s ^ 2) ^ 2)) =
      (s ^ 4 + (α ^ 2 + 2) * s ^ 2 - 1) / (s ^ 4 + 2 * s ^ 2 - 1) := by
    have h1 : (1 / s ^ 2) / (1 + 2 * (1 / s ^ 2) - (1 / s ^ 2) ^ 2) =
        s ^ 2 / (s ^ 4 + 2 * s ^ 2 - 1) := by
      field_simp [hs_pos.ne', hden_pos.ne']
    rw [h1, ← mul_div_assoc, one_add_div hden_pos.ne']
    congr 1; ring
  have hle_fac : 1 + α ^ 2 * (A_prev / A_curr) /
        (1 + 2 * (A_prev / A_curr) - (A_prev / A_curr) ^ 2) ≤
      (s ^ 4 + (α ^ 2 + 2) * s ^ 2 - 1) / (s ^ 4 + 2 * s ^ 2 - 1) := by
    rw [mul_div_assoc, ← hq_id]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hqm (sq_nonneg α))
  exact h3.trans (mul_le_mul_of_nonneg_left hle_fac (by positivity))

private lemma poly_k2_nonneg (t : ℝ) (ht : 1 < t) :
    4 * t ^ 2 * (t ^ 2 - t + 1) * (t ^ 2 + 3 * t - 1) ≤
      (t + 1) * (t ^ 2 + 1) ^ 2 * (t ^ 2 + 2 * t - 1) := by
  set d := t - 1
  have hd : 0 < d := sub_pos.2 ht
  have hdiff :
      (t + 1) * (t ^ 2 + 1) ^ 2 * (t ^ 2 + 2 * t - 1) -
        4 * t ^ 2 * (t ^ 2 - t + 1) * (t ^ 2 + 3 * t - 1) =
      4 + 16 * d + 24 * d ^ 2 + 20 * d ^ 3 + 12 * d ^ 4 + 10 * d ^ 5 + 6 * d ^ 6 + d ^ 7 := by
    rw [show t = 1 + d by ring]; ring
  have hpos : 0 ≤ 4 + 16 * d + 24 * d ^ 2 + 20 * d ^ 3 + 12 * d ^ 4 + 10 * d ^ 5 +
      6 * d ^ 6 + d ^ 7 := by positivity
  linarith

private lemma poly_k3_nonneg (s : ℝ) (hs : 1 < s) :
    8 * s ^ 11 * (s ^ 4 - s ^ 2 + 1) * (s ^ 3 + 3 * s + 2) ≤
      (2 * s ^ 8 + 2 * s ^ 6 + 2 * s ^ 4 + 1) * (s ^ 4 + 1) ^ 2 * (s ^ 4 + 2 * s ^ 2 - 1) := by
  set d := s - 1
  have hd : 0 < d := sub_pos.2 hs
  have hdiff :
      (2 * s ^ 8 + 2 * s ^ 6 + 2 * s ^ 4 + 1) * (s ^ 4 + 1) ^ 2 * (s ^ 4 + 2 * s ^ 2 - 1) -
        8 * s ^ 11 * (s ^ 4 - s ^ 2 + 1) * (s ^ 3 + 3 * s + 2) =
      d * (4 - 105 * d ^ 3) ^ 2 + (2 - 140 * d ^ 4) ^ 2 + d * (6 - 365 * d ^ 4) ^ 2 +
        (6 * d - 25 * d ^ 4) ^ 2 + d ^ 2 * (12 - 205 * d ^ 4) ^ 2 +
        (4 + 12 * d + 4 * d ^ 2 + 48 * d ^ 3 + 12 * d ^ 4 + 56 * d ^ 5 + 16 * d ^ 6 +
          591 * d ^ 7 + 39437 * d ^ 8 + 1295 * d ^ 9 + 161311 * d ^ 10 + 227460 * d ^ 11 +
          195895 * d ^ 12 + 132180 * d ^ 13 + 70230 * d ^ 14 + 29232 * d ^ 15 + 9376 * d ^ 16 +
          2244 * d ^ 17 + 378 * d ^ 18 + 40 * d ^ 19 + 2 * d ^ 20) := by
    rw [show s = 1 + d by ring]; ring
  have hpos : 0 ≤ d * (4 - 105 * d ^ 3) ^ 2 + (2 - 140 * d ^ 4) ^ 2 +
      d * (6 - 365 * d ^ 4) ^ 2 + (6 * d - 25 * d ^ 4) ^ 2 + d ^ 2 * (12 - 205 * d ^ 4) ^ 2 +
      (4 + 12 * d + 4 * d ^ 2 + 48 * d ^ 3 + 12 * d ^ 4 + 56 * d ^ 5 + 16 * d ^ 6 +
        591 * d ^ 7 + 39437 * d ^ 8 + 1295 * d ^ 9 + 161311 * d ^ 10 + 227460 * d ^ 11 +
        195895 * d ^ 12 + 132180 * d ^ 13 + 70230 * d ^ 14 + 29232 * d ^ 15 + 9376 * d ^ 16 +
        2244 * d ^ 17 + 378 * d ^ 18 + 40 * d ^ 19 + 2 * d ^ 20) := by positivity
  linarith

/-- Combined scalar rate estimate turning the `O(1)` Lyapunov bound and iterate-deviation
telescoping sum into the sharp `(L_g - μ_g) / 2 * r ^ (-(k : ℤ) + 1)` exponential rate. -/
theorem sharp_lyapunov_to_exp_rate {L_g μ_g μ_h : ℝ} (hL : 0 < L_g) (hμL : μ_g < L_g)
    (hμ : 0 < μ_g + μ_h) {k : ℕ} (hk : 1 ≤ k) {S_prev u : ℝ} (hS0 : 0 ≤ S_prev)
    (hS_bound :
      (k = 1 → S_prev = 0) ∧
      (k = 2 → S_prev ≤ Real.sqrt ((1 - (μ_g + μ_h) ^ 2 / (L_g + μ_h) ^ 2) *
        sr2WeightSeq L_g μ_g μ_h 1 / (μ_g + μ_h))) ∧
      (3 ≤ k → S_prev ≤ (1 + 1 / Real.sqrt (sr2GrowthFactor L_g μ_g μ_h)) *
        Real.sqrt ((1 - (μ_g + μ_h) ^ 2 / (L_g + μ_h) ^ 2) *
          sr2WeightSeq L_g μ_g μ_h (k - 1) / (μ_g + μ_h))))
    (hu0 : 0 ≤ u) :
    ((1 - (μ_g + μ_h) ^ 2 / (L_g + μ_h) ^ 2) -
        (1 + (μ_g + μ_h) * sr2WeightSeq L_g μ_g μ_h k) * u ^ 2) /
        sr2WeightSeq L_g μ_g μ_h k +
      ((μ_g + μ_h) / 2) *
        ((S_prev + (sr2WeightSeq L_g μ_g μ_h k - sr2WeightSeq L_g μ_g μ_h (k - 1)) * u) /
          sr2WeightSeq L_g μ_g μ_h k) ^ 2 ≤
      ((L_g - μ_g) / 2) * (sr2GrowthFactor L_g μ_g μ_h ^ (k - 1))⁻¹ := by
  set A := sr2WeightSeq L_g μ_g μ_h
  set μ := μ_g + μ_h
  set Lbar := L_g - μ_g
  set r := sr2GrowthFactor L_g μ_g μ_h
  set s := Real.sqrt r
  set E := 1 - μ ^ 2 / (L_g + μ_h) ^ 2
  have hLbar : 0 < Lbar := sub_pos.2 hμL
  have hr1 : 1 < r := one_lt_sr2GrowthFactor hL hμL hμ
  have hs1 : 1 < s := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < _ := Real.sqrt_lt_sqrt zero_le_one hr1
  have hs_pos : 0 < s := lt_trans zero_lt_one hs1
  have hs_sq : s ^ 2 = r := Real.sq_sqrt (le_trans zero_le_one hr1.le)
  have hE_pos : 0 < E := e1Fac_pos hμL hμ.le
  have hE_eq : E = 4 * s ^ 2 * (s ^ 4 - s ^ 2 + 1) / (s ^ 4 + 1) ^ 2 :=
    e1Fac_eq_sqrt_sr2GrowthFactor hL hμL hμ.le
  have hE_le1 : E ≤ 1 := by dsimp [E]; linarith [show 0 ≤ μ ^ 2 / (L_g + μ_h) ^ 2 by positivity]
  rcases Nat.lt_trichotomy k 2 with hk1 | rfl | hk3
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    have hS_zero : S_prev = 0 := hS_bound.1 rfl
    have hA0 : A 0 = 0 := sr2WeightSeq_zero L_g μ_g μ_h
    have hA1 : A 1 = 2 / Lbar := sr2WeightSeq_one L_g μ_g μ_h
    have hA1_pos : 0 < A 1 := by rw [hA1]; positivity
    rw [hS_zero, Nat.sub_self, pow_zero, inv_one, mul_one, hA0, sub_zero, zero_add]
    have hsimpl : (E - (1 + μ * A 1) * u ^ 2) / A 1 + (μ / 2) * ((A 1 * u) / A 1) ^ 2 =
        E / A 1 - (1 / A 1 + μ / 2) * u ^ 2 := by field_simp [hA1_pos.ne']; ring
    have hquad_nonneg : 0 ≤ (1 / A 1 + μ / 2) * u ^ 2 := by positivity
    have hE_bound : E / A 1 ≤ Lbar / 2 := by
      have hdiv : E / (2 / Lbar) = E * (Lbar / 2) := by field_simp [hLbar.ne']
      rw [hA1, hdiv]
      nlinarith
    linarith
  · have hA1_pos : 0 < A 1 := sr2WeightSeq_pos_succ hμL hμ.le 0
    have hA2_pos : 0 < A 2 := sr2WeightSeq_pos_succ hμL hμ.le 1
    have hA_lt : A 1 < A 2 := sr2WeightSeq_strictMono hμL hμ.le (by omega)
    have hrat : A 1 / A 2 ≤ 1 / s ^ 2 := by
      rw [hs_sq, div_le_div_iff₀ hA2_pos (zero_lt_one.trans hr1)]
      linarith [mul_sr2GrowthFactor_le_sr2WeightSeq_succ hL hμL hμ.le 1]
    have hS2 : S_prev ≤ (1 : ℝ) * Real.sqrt (E * A 1 / μ) := by
      rw [one_mul]; exact hS_bound.2.1 rfl
    have hred := lyapunov_step_rat_bound hA1_pos hA_lt hμ hE_pos hS0 hS2 hu0 hs1 hrat
    have hA2_inv : 1 / A 2 ≤ Lbar / (2 * (s ^ 2 + 1)) := by
      rw [div_le_div_iff₀ hA2_pos (by positivity)]
      linarith [mul_sr2WeightSeq_two_ge hL hμL hμ.le]
    have hden_pos : 0 < s ^ 4 + 2 * s ^ 2 - 1 := by nlinarith [sq_nonneg s]
    have hnum_nonneg : 0 ≤ (s ^ 4 + (1 ^ 2 + 2) * s ^ 2 - 1) / (s ^ 4 + 2 * s ^ 2 - 1) := by
      have hnum : 0 < s ^ 4 + (1 ^ 2 + 2) * s ^ 2 - 1 := by nlinarith [sq_nonneg s]
      positivity
    have hstep1 : (E / A 2) * ((s ^ 4 + (1 ^ 2 + 2) * s ^ 2 - 1) / (s ^ 4 + 2 * s ^ 2 - 1)) ≤
        (Lbar / 2) * (4 * s ^ 2 * (s ^ 4 - s ^ 2 + 1) * (s ^ 4 + 3 * s ^ 2 - 1) /
          ((s ^ 2 + 1) * (s ^ 4 + 1) ^ 2 * (s ^ 4 + 2 * s ^ 2 - 1))) := by
      have hE_inv : E / A 2 ≤ (Lbar / 2) *
          (4 * s ^ 2 * (s ^ 4 - s ^ 2 + 1) / ((s ^ 2 + 1) * (s ^ 4 + 1) ^ 2)) := by
        calc E / A 2 = E * (1 / A 2) := by ring
          _ ≤ E * (Lbar / (2 * (s ^ 2 + 1))) := mul_le_mul_of_nonneg_left hA2_inv hE_pos.le
          _ = _ := by rw [hE_eq]; field_simp
      have hmul := mul_le_mul_of_nonneg_right hE_inv hnum_nonneg
      exact hmul.trans_eq (by field_simp [hden_pos.ne']; ring)
    have hpoly : 4 * s ^ 2 * (s ^ 4 - s ^ 2 + 1) * (s ^ 4 + 3 * s ^ 2 - 1) /
          ((s ^ 2 + 1) * (s ^ 4 + 1) ^ 2 * (s ^ 4 + 2 * s ^ 2 - 1)) ≤ (r ^ (2 - 1))⁻¹ := by
      have hden : 0 < (s ^ 2 + 1) * (s ^ 4 + 1) ^ 2 * (s ^ 4 + 2 * s ^ 2 - 1) := by positivity
      rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one, ← hs_sq, inv_eq_one_div,
        div_le_div_iff₀ hden (sq_pos_of_pos hs_pos)]
      have ht := poly_k2_nonneg (s ^ 2) (by nlinarith)
      linarith [show (s ^ 2) ^ 2 = s ^ 4 by ring]
    exact hred.trans (hstep1.trans (mul_le_mul_of_nonneg_left hpoly (by positivity)))
  · have hAm_pos : 0 < A (k - 1) := by
      rw [show k - 1 = k - 2 + 1 by omega]; exact sr2WeightSeq_pos_succ hμL hμ.le (k - 2)
    have hk_eq : k - 1 + 1 = k := by omega
    have hAk_pos : 0 < A k := by rw [← hk_eq]; exact sr2WeightSeq_pos_succ hμL hμ.le (k - 1)
    have hA_lt : A (k - 1) < A k := by
      rw [← hk_eq]; exact sr2WeightSeq_strictMono hμL hμ.le (Nat.lt_succ_self (k - 1))
    have hrat : A (k - 1) / A k ≤ 1 / s ^ 2 := by
      have hmul := mul_sr2GrowthFactor_le_sr2WeightSeq_succ hL hμL hμ.le (k - 1)
      rw [hk_eq] at hmul
      rw [hs_sq, div_le_div_iff₀ hAk_pos (zero_lt_one.trans hr1)]
      linarith
    have hred := lyapunov_step_rat_bound hAm_pos hA_lt hμ hE_pos hS0 (hS_bound.2.2 hk3) hu0 hs1 hrat
    set L3 := 2 * (s ^ 4 + s ^ 2 + 1) + 1 / s ^ 4
    have hL3_pos : 0 < L3 := by positivity
    have hAk_ge : L3 * r ^ (k - 3) ≤ Lbar * A k := by
      have hmul := sr2WeightSeq_mul_pow_le_add hL hμL hμ.le 3 (k - 3)
      rw [show 3 + (k - 3) = k by omega] at hmul
      calc L3 * r ^ (k - 3) ≤ (Lbar * A 3) * r ^ (k - 3) :=
          mul_le_mul_of_nonneg_right (mul_sr2WeightSeq_three_ge hL hμL hμ.le)
            (pow_nonneg (zero_le_one.trans hr1.le) _)
        _ = Lbar * (A 3 * r ^ (k - 3)) := by ring
        _ ≤ Lbar * A k := mul_le_mul_of_nonneg_left hmul hLbar.le
    have hAk_inv : 1 / A k ≤ Lbar / (L3 * r ^ (k - 3)) := by
      rw [div_le_div_iff₀ hAk_pos (mul_pos hL3_pos (pow_pos (zero_lt_one.trans hr1) _))]
      linarith
    have hden_pos : 0 < s ^ 4 + 2 * s ^ 2 - 1 := by nlinarith [sq_nonneg s]
    have hnum_eq : s ^ 4 + ((1 + 1 / s) ^ 2 + 2) * s ^ 2 - 1 = s ^ 4 + 3 * s ^ 2 + 2 * s := by
      field_simp [hs_pos.ne']; ring
    have hnum_pos : 0 < s ^ 4 + ((1 + 1 / s) ^ 2 + 2) * s ^ 2 - 1 := by
      rw [hnum_eq]; positivity
    have hfac_bound :
        E * ((s ^ 4 + ((1 + 1 / s) ^ 2 + 2) * s ^ 2 - 1) / (s ^ 4 + 2 * s ^ 2 - 1)) ≤
          L3 / (2 * s ^ 4) := by
      rw [hnum_eq, hE_eq]
      have hL3_eq : L3 = (2 * s ^ 8 + 2 * s ^ 6 + 2 * s ^ 4 + 1) / s ^ 4 := by
        dsimp [L3]; field_simp [hs_pos.ne']
      rw [hL3_eq, div_div, div_mul_div_comm,
        div_le_div_iff₀ (mul_pos (by positivity) hden_pos) (by positivity)]
      have hp3 := poly_k3_nonneg s hs1
      linarith [show 4 * s ^ 2 * (s ^ 4 - s ^ 2 + 1) * (s ^ 4 + 3 * s ^ 2 + 2 * s) *
            (s ^ 4 * (2 * s ^ 4)) =
          8 * s ^ 11 * (s ^ 4 - s ^ 2 + 1) * (s ^ 3 + 3 * s + 2) by ring]
    have hrk_eq : r ^ (k - 1) = s ^ 4 * r ^ (k - 3) := by
      rw [show k - 1 = 2 + (k - 3) by omega, pow_add, ← hs_sq]; ring
    have hpow_pos : 0 < r ^ (k - 3) := pow_pos (zero_lt_one.trans hr1) _
    have hstep1 : (E / A k) * ((s ^ 4 + ((1 + 1 / s) ^ 2 + 2) * s ^ 2 - 1) /
          (s ^ 4 + 2 * s ^ 2 - 1)) ≤ (Lbar / 2) * (r ^ (k - 1))⁻¹ := by
      calc _ = (1 / A k) * (E * ((s ^ 4 + ((1 + 1 / s) ^ 2 + 2) * s ^ 2 - 1) /
              (s ^ 4 + 2 * s ^ 2 - 1))) := by ring
        _ ≤ (Lbar / (L3 * r ^ (k - 3))) * (L3 / (2 * s ^ 4)) :=
          mul_le_mul hAk_inv hfac_bound (by positivity) (by positivity)
        _ = (Lbar / 2) * (r ^ (k - 1))⁻¹ := by
          rw [hrk_eq, inv_eq_one_div]
          field_simp [hL3_pos.ne', hpow_pos.ne', hs_pos.ne']
    exact hred.trans hstep1

end SharpScheduleEstimates

end Papers.arxiv_2509_09295

end

end
