module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Hien Quoc Ngo, Ardavan
   Rahimian, Anvar Tukmanov, David Townend, Michail Matthaiou, Simon L. Cotton, "Hybrid
   centralized-distributed precoding in fronthaul-constrained CF-mMIMO systems",
   arXiv:2510.12406 (v1), https://arxiv.org/abs/2510.12406v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12406.PowerAllocation
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Defs.Filter
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Convexity, Non-Concavity Refutations, and SCA Convergence

This module formalizes the convexity, concavity, non-concavity, global-maximizer refutation,
QoS pre-log counterexample, and successive convex approximation (SCA) convergence results for
the hybrid centralized-distributed power allocation problem in `arXiv:2510.12406v1` (Section
III-B), proved entirely under standard Lean axioms.

## Main Results

* `convexOn_sq_div`: convexity of $(x, y) \mapsto x^2 / y$ on the open upper half-plane $y > 0$.
* `convex_scaCentralizedConstraint`, `convex_scaDistributedConstraint`,
  `convex_p3RepairedFeasibleSet`, `convex_p3PrintedFeasibleSet`: convexity of every SCA surrogate
  constraint and of the full feasible sets of the approximate subproblem $\mathcal{P}.3$.
* `concaveOn_p2LogSumObjective`: concavity of the repaired logarithmic-sum slack objective.
* `not_concaveOn_p2PrintedObjective_of_two_le_card_left`,
  `not_concaveOn_p2PrintedObjective_of_two_le_card_right`,
  `not_concaveOn_p2ProductObjective_of_two_le_card`: non-concavity of the printed sum-of-products
  objective whenever $|\mathcal{K}_{\mathrm{c}}| \ge 2$ or $|\mathcal{K}_{\mathrm{d}}| \ge 2$, and
  of the product-of-products objective whenever
  $|\mathcal{K}_{\mathrm{c}}| + |\mathcal{K}_{\mathrm{d}}| \ge 2$.
* `p2Printed_globalMax_not_p1_optimal`: concrete intended-domain hybrid system where a global
  maximizer of the printed $\mathcal{P}.2$ objective exists, yet every global maximizer over
  either the printed or repaired feasible set is strictly suboptimal for sum spectral efficiency.
* `p2PrintedFeasible_not_implies_p1Feasible_counterexample`: concrete intended-domain hybrid
  system demonstrating that omitting the coherence-block pre-log factor $(1 - \tau_{\mathrm{u}} /
  \tau)$ from the per-user QoS constraints admits allocations infeasible for $\mathcal{P}.1$.
* `sumSpectralEfficiency_le_bound`, `sca_sequence_converges`: explicit uniform upper bound on
  feasible sum spectral efficiency and monotone convergence of the SCA objective sequence.

## Source correspondence

* `Final_Submission.tex` (`arXiv:2510.12406v1`), Section III-B, lines 481–576, Equations
  (10a)–(17b): convexity of $x^2 / y$ ($y > 0$), convexity of the
  SCA surrogate constraints and approximate subproblem $\mathcal{P}.3$, and convergence of the SCA
  procedure.

## Formalization Notes

* Strengthens the Section III-B errata documented in `README.md#formalization-notes`:
  `p2Printed_globalMax_not_p1_optimal` refutes global-maximizer equivalence for Equation (10a),
  `p2PrintedFeasible_not_implies_p1Feasible_counterexample` refutes feasibility equivalence for
  Equation (10d) without $(1 - \tau_{\mathrm{u}}/\tau)$, and
  `not_concaveOn_p2PrintedObjective_of_two_le_card_left`,
  `not_concaveOn_p2PrintedObjective_of_two_le_card_right`, and
  `not_concaveOn_p2ProductObjective_of_two_le_card` show that raw product objectives in Equation
  (17a) are not concave (whereas `p2LogSumObjective` is concave via `concaveOn_p2LogSumObjective`).
-/

public section

namespace Papers.arxiv_2510_12406

open Finset

/-! ### Convexity of the Quadratic-over-Linear Function -/

private theorem convex_snd_pos : Convex ℝ {p : ℝ × ℝ | 0 < p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp₁ hp₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, one_mul, zero_add]; exact hp₂
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hp₁) (mul_nonneg hb (le_of_lt hp₂))

/-- The quadratic-over-linear function $(x, y) \mapsto x^2 / y$ is convex on the open half-plane
$\{(x, y) \in \mathbb{R}^2 \mid y > 0\}$. -/
theorem convexOn_sq_div : ConvexOn ℝ {p : ℝ × ℝ | 0 < p.2} (fun p ↦ p.1 ^ 2 / p.2) := by
  refine ⟨convex_snd_pos, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hDen : 0 < a * p₁.2 + b * p₂.2 := by
    simpa [smul_eq_mul] using convex_snd_pos hp₁ hp₂ ha hb hab
  have hId :
      a * (p₁.1 ^ 2 / p₁.2) + b * (p₂.1 ^ 2 / p₂.2) -
        (a * p₁.1 + b * p₂.1) ^ 2 / (a * p₁.2 + b * p₂.2) =
      a * b * (p₁.1 * p₂.2 - p₂.1 * p₁.2) ^ 2 /
        (p₁.2 * p₂.2 * (a * p₁.2 + b * p₂.2)) := by
    have hy₁ : p₁.2 ≠ 0 := ne_of_gt hp₁
    have hy₂ : p₂.2 ≠ 0 := ne_of_gt hp₂
    have hD : a * p₁.2 + b * p₂.2 ≠ 0 := ne_of_gt hDen
    field_simp; ring
  have hNonneg :
      0 ≤ a * b * (p₁.1 * p₂.2 - p₂.1 * p₁.2) ^ 2 /
        (p₁.2 * p₂.2 * (a * p₁.2 + b * p₂.2)) :=
    div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
      (le_of_lt (mul_pos (mul_pos hp₁ hp₂) hDen))
  linarith

/-! ### Convexity of the Approximate Subproblem Constraints and Feasible Sets -/

/-- Joint optimization variable space $(\eta^{\mathrm{c}}, \eta^{\mathrm{d}}, t^{\mathrm{c}},
t^{\mathrm{d}})$ for the approximate convex subproblem. -/
abbrev P3Var (M K : ℕ) :=
  (Fin K → ℝ) × (Fin M → Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ)

attribute [nolint defsWithUnderscore] P3Var

private theorem sca_quad_term_convex_le {a b : ℝ} (x₁ x₂ y₁ y₂ c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a * x₁ + b * x₂) + (a * y₁ + b * y₂)) ^ 2 -
        c * (2 * ((a * x₁ + b * x₂) - (a * y₁ + b * y₂)) - c) ≤
      a * ((x₁ + y₁) ^ 2 - c * (2 * (x₁ - y₁) - c)) +
        b * ((x₂ + y₂) ^ 2 - c * (2 * (x₂ - y₂) - c)) := by
  have hId :
      (a * ((x₁ + y₁) ^ 2 - c * (2 * (x₁ - y₁) - c)) +
          b * ((x₂ + y₂) ^ 2 - c * (2 * (x₂ - y₂) - c))) -
        (((a * x₁ + b * x₂) + (a * y₁ + b * y₂)) ^ 2 -
          c * (2 * ((a * x₁ + b * x₂) - (a * y₁ + b * y₂)) - c)) =
      a * b * ((x₁ + y₁) - (x₂ + y₂)) ^ 2 := by
    rw [show a = 1 - b by linarith]; ring
  have hNonneg : 0 ≤ a * b * ((x₁ + y₁) - (x₂ + y₂)) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private theorem logb_two_one_add_concave {a b : ℝ} (x₁ x₂ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx₁ : -1 < x₁) (hx₂ : -1 < x₂) :
    a * Real.logb 2 (1 + x₁) + b * Real.logb 2 (1 + x₂) ≤
      Real.logb 2 (1 + (a * x₁ + b * x₂)) := by
  have hLogConc := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < 1 + x₁))
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < 1 + x₂)) ha hb hab
  simp only [smul_eq_mul] at hLogConc
  have hArg : a * (1 + x₁) + b * (1 + x₂) = 1 + (a * x₁ + b * x₂) := by
    calc a * (1 + x₁) + b * (1 + x₂) = (a + b) + (a * x₁ + b * x₂) := by ring
      _ = 1 + (a * x₁ + b * x₂) := by rw [hab]
  rw [hArg] at hLogConc
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb, Real.logb]
  have hDiv := div_le_div_of_nonneg_right hLogConc (le_of_lt hLog2Pos)
  linarith [add_div (a * Real.log (1 + x₁)) (b * Real.log (1 + x₂)) (Real.log 2),
    mul_div_assoc a (Real.log (1 + x₁)) (Real.log 2),
    mul_div_assoc b (Real.log (1 + x₂)) (Real.log 2)]

/-- Convexity of the SCA centralized SINR surrogate constraint in the joint optimization
variables $(\eta^{\mathrm{c}}, \eta^{\mathrm{d}}, t^{\mathrm{c}}, t^{\mathrm{d}})$. -/
theorem convex_scaCentralizedConstraint {M K : ℕ} (Kc Kd : Finset (Fin K))
    {β γ μ ηdPrev : Fin M → Fin K → ℝ} {ηcPrev tcPrev : Fin K → ℝ} {k : Fin K}
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t) (hβ : ∀ m : Fin M, 0 ≤ β m k)
    (hγβ : ∀ m : Fin M, γ m k ≤ β m k) :
    Convex ℝ {v : P3Var M K |
      scaCentralizedConstraint Kc Kd β γ μ v.2.1 ηdPrev v.1 v.2.2.1 ηcPrev tcPrev k} := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, scaCentralizedConstraint_def, vDiff_def, zDiff_def] at hv₁ hv₂ ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hSum1 :
      (∑ t ∈ Kc, uCoeff β γ μ t k *
          (((a * v₁.2.2.1 k + b * v₂.2.2.1 k) + (a * v₁.1 t + b * v₂.1 t)) ^ 2 -
            (tcPrev k - ηcPrev t) *
              (2 * ((a * v₁.2.2.1 k + b * v₂.2.2.1 k) - (a * v₁.1 t + b * v₂.1 t)) -
                (tcPrev k - ηcPrev t)))) ≤
        a * (∑ t ∈ Kc, uCoeff β γ μ t k *
          ((v₁.2.2.1 k + v₁.1 t) ^ 2 -
            (tcPrev k - ηcPrev t) * (2 * (v₁.2.2.1 k - v₁.1 t) - (tcPrev k - ηcPrev t)))) +
        b * (∑ t ∈ Kc, uCoeff β γ μ t k *
          ((v₂.2.2.1 k + v₂.1 t) ^ 2 -
            (tcPrev k - ηcPrev t) * (2 * (v₂.2.2.1 k - v₂.1 t) - (tcPrev k - ηcPrev t)))) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t ht ↦ ?_
    have hMul := mul_le_mul_of_nonneg_left
      (sca_quad_term_convex_le (v₁.2.2.1 k) (v₂.2.2.1 k) (v₁.1 t) (v₂.1 t)
        (tcPrev k - ηcPrev t) ha hb hab) (uCoeff_nonneg (fun m ↦ hμ m t ht) hγβ)
    linarith
  have hSum2 :
      (∑ t ∈ Kd, ∑ m : Fin M, β m k *
          (((a * v₁.2.2.1 k + b * v₂.2.2.1 k) + (a * v₁.2.1 m t + b * v₂.2.1 m t)) ^ 2 -
            (tcPrev k - ηdPrev m t) *
              (2 * ((a * v₁.2.2.1 k + b * v₂.2.2.1 k) - (a * v₁.2.1 m t + b * v₂.2.1 m t)) -
                (tcPrev k - ηdPrev m t)))) ≤
        a * (∑ t ∈ Kd, ∑ m : Fin M, β m k *
          ((v₁.2.2.1 k + v₁.2.1 m t) ^ 2 -
            (tcPrev k - ηdPrev m t) *
              (2 * (v₁.2.2.1 k - v₁.2.1 m t) - (tcPrev k - ηdPrev m t)))) +
        b * (∑ t ∈ Kd, ∑ m : Fin M, β m k *
          ((v₂.2.2.1 k + v₂.2.1 m t) ^ 2 -
            (tcPrev k - ηdPrev m t) *
              (2 * (v₂.2.2.1 k - v₂.2.1 m t) - (tcPrev k - ηdPrev m t)))) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ ↦ ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun m _ ↦ ?_
    have hMul := mul_le_mul_of_nonneg_left
      (sca_quad_term_convex_le (v₁.2.2.1 k) (v₂.2.2.1 k) (v₁.2.1 m t) (v₂.2.1 m t)
        (tcPrev k - ηdPrev m t) ha hb hab) (hβ m)
    linarith
  have hComb := add_le_add (mul_le_mul_of_nonneg_left hv₁ ha) (mul_le_mul_of_nonneg_left hv₂ hb)
  linarith

/-- Convexity of the SCA distributed SINR surrogate constraint (together with nonnegativity of
$\eta_{mk}^{\mathrm{d}}$) in the joint optimization variables, derived from the concavity of
$\sqrt{\cdot}$ on $[0, \infty)$. -/
theorem convex_scaDistributedConstraint {M K : ℕ} {L : ℕ} (Kc Kd : Finset (Fin K))
    (hLKd : Kd.card ≤ L) {β γ μ ηdPrev : Fin M → Fin K → ℝ} {tdPrev : Fin K → ℝ} {k : Fin K}
    (hγ : ∀ m : Fin M, 0 ≤ γ m k) (htdPrev : 0 ≤ tdPrev k) :
    Convex ℝ {v : P3Var M K |
      (∀ m : Fin M, 0 ≤ v.2.1 m k) ∧
        scaDistributedConstraint L Kc Kd β γ μ v.2.1 ηdPrev v.1 v.2.2.2 tdPrev k} := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, scaDistributedConstraint_def, sinrDistributedDenom_def] at hv₁ hv₂ ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  refine ⟨fun m ↦ add_nonneg (mul_nonneg ha (hv₁.1 m)) (mul_nonneg hb (hv₂.1 m)), ?_⟩
  have hSub : 0 ≤ (L : ℝ) - (Kd.card : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hLKd)
  have hDenEq :
      (∑ t ∈ Kc, (a * v₁.1 t + b * v₂.1 t) * ∑ m : Fin M, μ m t * β m k) +
          (∑ t ∈ Kd, ∑ m : Fin M, (a * v₁.2.1 m t + b * v₂.2.1 m t) * (β m k - γ m k)) + 1 =
        a * ((∑ t ∈ Kc, v₁.1 t * ∑ m : Fin M, μ m t * β m k) +
          (∑ t ∈ Kd, ∑ m : Fin M, v₁.2.1 m t * (β m k - γ m k)) + 1) +
        b * ((∑ t ∈ Kc, v₂.1 t * ∑ m : Fin M, μ m t * β m k) +
          (∑ t ∈ Kd, ∑ m : Fin M, v₂.2.1 m t * (β m k - γ m k)) + 1) := by
    have h1 :
        (∑ t ∈ Kc, (a * v₁.1 t + b * v₂.1 t) * ∑ m : Fin M, μ m t * β m k) =
          a * (∑ t ∈ Kc, v₁.1 t * ∑ m : Fin M, μ m t * β m k) +
          b * (∑ t ∈ Kc, v₂.1 t * ∑ m : Fin M, μ m t * β m k) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun t _ ↦ by ring
    have h2 :
        (∑ t ∈ Kd, ∑ m : Fin M, (a * v₁.2.1 m t + b * v₂.2.1 m t) * (β m k - γ m k)) =
          a * (∑ t ∈ Kd, ∑ m : Fin M, v₁.2.1 m t * (β m k - γ m k)) +
          b * (∑ t ∈ Kd, ∑ m : Fin M, v₂.2.1 m t * (β m k - γ m k)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun m _ ↦ by ring
    rw [h1, h2]
    calc _ = a * ((∑ t ∈ Kc, v₁.1 t * ∑ m : Fin M, μ m t * β m k) +
              (∑ t ∈ Kd, ∑ m : Fin M, v₁.2.1 m t * (β m k - γ m k))) +
            b * ((∑ t ∈ Kc, v₂.1 t * ∑ m : Fin M, μ m t * β m k) +
              (∑ t ∈ Kd, ∑ m : Fin M, v₂.2.1 m t * (β m k - γ m k))) + (a + b) := by
          rw [hab]; ring
      _ = _ := by ring
  have hSqrtSum :
      a * (∑ m : Fin M, Real.sqrt (((L : ℝ) - (Kd.card : ℝ)) * v₁.2.1 m k * γ m k)) +
        b * (∑ m : Fin M, Real.sqrt (((L : ℝ) - (Kd.card : ℝ)) * v₂.2.1 m k * γ m k)) ≤
        ∑ m : Fin M,
          Real.sqrt (((L : ℝ) - (Kd.card : ℝ)) * (a * v₁.2.1 m k + b * v₂.2.1 m k) * γ m k) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun m _ ↦ ?_
    have hConc := Real.strictConcaveOn_sqrt.concaveOn.2
      (Set.mem_Ici.mpr (mul_nonneg (mul_nonneg hSub (hv₁.1 m)) (hγ m)))
      (Set.mem_Ici.mpr (mul_nonneg (mul_nonneg hSub (hv₂.1 m)) (hγ m))) ha hb hab
    simp only [smul_eq_mul] at hConc
    have hArg :
        a * (((L : ℝ) - (Kd.card : ℝ)) * v₁.2.1 m k * γ m k) +
            b * (((L : ℝ) - (Kd.card : ℝ)) * v₂.2.1 m k * γ m k) =
          ((L : ℝ) - (Kd.card : ℝ)) * (a * v₁.2.1 m k + b * v₂.2.1 m k) * γ m k := by ring
    rwa [hArg] at hConc
  have hq : 0 ≤ qIterate L Kd.card γ ηdPrev tdPrev k :=
    qIterate_nonneg L Kd.card γ ηdPrev htdPrev
  have hScaled := mul_le_mul_of_nonneg_left hSqrtSum (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq)
  have hComb := add_le_add (mul_le_mul_of_nonneg_left hv₁.2 ha) (mul_le_mul_of_nonneg_left hv₂.2 hb)
  linarith

private theorem power_budget_convex_comb {M K : ℕ} {Kc Kd : Finset (Fin K)}
    {μ : Fin M → Fin K → ℝ} {ρ a b : ℝ} {v₁ v₂ : P3Var M K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hPow₁ : ∀ m : Fin M, (∑ k ∈ Kc, v₁.1 k * μ m k) + (∑ k ∈ Kd, v₁.2.1 m k) ≤ ρ)
    (hPow₂ : ∀ m : Fin M, (∑ k ∈ Kc, v₂.1 k * μ m k) + (∑ k ∈ Kd, v₂.2.1 m k) ≤ ρ) (m : Fin M) :
    (∑ k ∈ Kc, (a • v₁ + b • v₂).1 k * μ m k) + (∑ k ∈ Kd, (a • v₁ + b • v₂).2.1 m k) ≤ ρ := by
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ k ∈ Kc, (a * v₁.1 k + b * v₂.1 k) * μ m k) =
      a * (∑ k ∈ Kc, v₁.1 k * μ m k) + b * (∑ k ∈ Kc, v₂.1 k * μ m k) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ by ring
  have h2 : (∑ k ∈ Kd, (a * v₁.2.1 m k + b * v₂.2.1 m k)) =
      a * (∑ k ∈ Kd, v₁.2.1 m k) + b * (∑ k ∈ Kd, v₂.2.1 m k) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
  rw [h1, h2]
  have hComb := add_le_add (mul_le_mul_of_nonneg_left (hPow₁ m) ha)
    (mul_le_mul_of_nonneg_left (hPow₂ m) hb)
  calc _ ≤ a * ρ + b * ρ := by linarith
    _ = (a + b) * ρ := by ring
    _ = ρ := by rw [hab, one_mul]

/-- The repaired feasible set of the approximate convex subproblem is convex in the joint
variables $(\eta^{\mathrm{c}}, \eta^{\mathrm{d}}, t^{\mathrm{c}}, t^{\mathrm{d}})$. -/
theorem convex_p3RepairedFeasibleSet {M K : ℕ} {τu τ : ℝ} (hτuτ : τu ≤ τ) (hτ : 0 < τ)
    {L : ℕ} (ρ : ℝ) (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηdPrev : Fin M → Fin K → ℝ} {Sc Sd ηcPrev tcPrev tdPrev : Fin K → ℝ}
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hγ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ γ m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k)
    (htdPrev : ∀ k ∈ Kd, 0 ≤ tdPrev k) :
    Convex ℝ {v : P3Var M K |
      P3RepairedFeasible τu τ L ρ Kc Kd β γ μ v.2.1 ηdPrev v.1 Sc Sd
        v.2.2.1 v.2.2.2 ηcPrev tcPrev tdPrev} := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, p3RepairedFeasible_def] at hv₁ hv₂ ⊢
  rcases hv₁ with ⟨hηc₁, hηd₁, htc₁, htd₁, hScaC₁, hScaD₁, hSc₁, hSd₁, hPow₁⟩
  rcases hv₂ with ⟨hηc₂, hηd₂, htc₂, htd₂, hScaC₂, hScaD₂, hSc₂, hSd₂, hPow₂⟩
  have hβ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ β m k := fun m k ↦ le_trans (hγ m k) (hγβ m k)
  have hPrelog : 0 ≤ 1 - τu / τ := sub_nonneg.mpr ((div_le_one hτ).mpr hτuτ)
  refine ⟨fun k hk ↦ add_nonneg (mul_nonneg ha (hηc₁ k hk)) (mul_nonneg hb (hηc₂ k hk)),
    fun m k hk ↦ add_nonneg (mul_nonneg ha (hηd₁ m k hk)) (mul_nonneg hb (hηd₂ m k hk)),
    fun k hk ↦ add_nonneg (mul_nonneg ha (htc₁ k hk)) (mul_nonneg hb (htc₂ k hk)),
    fun k hk ↦ add_nonneg (mul_nonneg ha (htd₁ k hk)) (mul_nonneg hb (htd₂ k hk)),
    fun k hk ↦ convex_scaCentralizedConstraint Kc Kd hμ (fun m ↦ hβ m k) (fun m ↦ hγβ m k)
      (hScaC₁ k hk) (hScaC₂ k hk) ha hb hab,
    fun k hk ↦ (convex_scaDistributedConstraint Kc Kd hLKd (fun m ↦ hγ m k) (htdPrev k hk)
      ⟨fun m ↦ hηd₁ m k hk, hScaD₁ k hk⟩ ⟨fun m ↦ hηd₂ m k hk, hScaD₂ k hk⟩ ha hb hab).2,
    fun k hk ↦ ?_, fun k hk ↦ ?_, power_budget_convex_comb ha hb hab hPow₁ hPow₂⟩
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, spectralEfficiency_def]
    have h1 := hSc₁ k hk; have h2 := hSc₂ k hk; rw [spectralEfficiency_def] at h1 h2
    have hMul := mul_le_mul_of_nonneg_left
      (logb_two_one_add_concave (v₁.2.2.1 k) (v₂.2.2.1 k) ha hb hab
        (by linarith [htc₁ k hk]) (by linarith [htc₂ k hk])) hPrelog
    have hComb : Sc k = a * Sc k + b * Sc k := by
      calc Sc k = (a + b) * Sc k := by rw [hab, one_mul]
        _ = _ := by ring
    nlinarith
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      spectralEfficiency_def]
    have h1 := hSd₁ k hk; have h2 := hSd₂ k hk; rw [spectralEfficiency_def] at h1 h2
    have hMul := mul_le_mul_of_nonneg_left
      (logb_two_one_add_concave (v₁.2.2.2 k) (v₂.2.2.2 k) ha hb hab
        (by linarith [htd₁ k hk]) (by linarith [htd₂ k hk])) hPrelog
    have hComb : Sd k = a * Sd k + b * Sd k := by
      calc Sd k = (a + b) * Sd k := by rw [hab, one_mul]
        _ = _ := by ring
    nlinarith

/-- The printed feasible set of the approximate convex subproblem is convex in the joint
variables $(\eta^{\mathrm{c}}, \eta^{\mathrm{d}}, t^{\mathrm{c}}, t^{\mathrm{d}})$. -/
theorem convex_p3PrintedFeasibleSet {M K : ℕ} {L : ℕ} (ρ : ℝ) (Kc Kd : Finset (Fin K))
    (hLKd : Kd.card ≤ L) {β γ μ ηdPrev : Fin M → Fin K → ℝ}
    {Sc Sd ηcPrev tcPrev tdPrev : Fin K → ℝ}
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hγ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ γ m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k)
    (htdPrev : ∀ k ∈ Kd, 0 ≤ tdPrev k) :
    Convex ℝ {v : P3Var M K |
      P3PrintedFeasible L ρ Kc Kd β γ μ v.2.1 ηdPrev v.1 Sc Sd
        v.2.2.1 v.2.2.2 ηcPrev tcPrev tdPrev} := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, p3PrintedFeasible_def] at hv₁ hv₂ ⊢
  rcases hv₁ with ⟨hηc₁, hηd₁, htc₁, htd₁, hScaC₁, hScaD₁, hSc₁, hSd₁, hPow₁⟩
  rcases hv₂ with ⟨hηc₂, hηd₂, htc₂, htd₂, hScaC₂, hScaD₂, hSc₂, hSd₂, hPow₂⟩
  have hβ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ β m k := fun m k ↦ le_trans (hγ m k) (hγβ m k)
  refine ⟨fun k hk ↦ add_nonneg (mul_nonneg ha (hηc₁ k hk)) (mul_nonneg hb (hηc₂ k hk)),
    fun m k hk ↦ add_nonneg (mul_nonneg ha (hηd₁ m k hk)) (mul_nonneg hb (hηd₂ m k hk)),
    fun k hk ↦ add_nonneg (mul_nonneg ha (htc₁ k hk)) (mul_nonneg hb (htc₂ k hk)),
    fun k hk ↦ add_nonneg (mul_nonneg ha (htd₁ k hk)) (mul_nonneg hb (htd₂ k hk)),
    fun k hk ↦ convex_scaCentralizedConstraint Kc Kd hμ (fun m ↦ hβ m k) (fun m ↦ hγβ m k)
      (hScaC₁ k hk) (hScaC₂ k hk) ha hb hab,
    fun k hk ↦ (convex_scaDistributedConstraint Kc Kd hLKd (fun m ↦ hγ m k) (htdPrev k hk)
      ⟨fun m ↦ hηd₁ m k hk, hScaD₁ k hk⟩ ⟨fun m ↦ hηd₂ m k hk, hScaD₂ k hk⟩ ha hb hab).2,
    fun k hk ↦ ?_, fun k hk ↦ ?_, power_budget_convex_comb ha hb hab hPow₁ hPow₂⟩
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hLog := logb_two_one_add_concave (v₁.2.2.1 k) (v₂.2.2.1 k) ha hb hab
      (by linarith [htc₁ k hk]) (by linarith [htc₂ k hk])
    have hComb : Sc k = a * Sc k + b * Sc k := by
      calc Sc k = (a + b) * Sc k := by rw [hab, one_mul]
        _ = _ := by ring
    nlinarith [hSc₁ k hk, hSc₂ k hk]
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hLog := logb_two_one_add_concave (v₁.2.2.2 k) (v₂.2.2.2 k) ha hb hab
      (by linarith [htd₁ k hk]) (by linarith [htd₂ k hk])
    have hComb : Sd k = a * Sd k + b * Sd k := by
      calc Sd k = (a + b) * Sd k := by rw [hab, one_mul]
        _ = _ := by ring
    nlinarith [hSd₁ k hk, hSd₂ k hk]

/-! ### Concavity of the Repaired Objective and Non-Concavity of Product Objectives -/

/-- The repaired logarithmic-sum objective `p2LogSumObjective` is concave on the open domain
where $1 + t_k^{\mathrm{c}} > 0$ and $1 + t_k^{\mathrm{d}} > 0$. -/
theorem concaveOn_p2LogSumObjective {K : ℕ} {τu τ : ℝ} (hτuτ : τu ≤ τ) (hτ : 0 < τ)
    (Kc Kd : Finset (Fin K)) :
    ConcaveOn ℝ {p : (Fin K → ℝ) × (Fin K → ℝ) |
      (∀ k ∈ Kc, -1 < p.1 k) ∧ (∀ k ∈ Kd, -1 < p.2 k)}
      (fun p ↦ p2LogSumObjective τu τ Kc Kd p.1 p.2) := by
  have hConv : Convex ℝ {p : (Fin K → ℝ) × (Fin K → ℝ) |
      (∀ k ∈ Kc, -1 < p.1 k) ∧ (∀ k ∈ Kd, -1 < p.2 k)} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp₁ hp₂ ⊢
    have hStep : ∀ x₁ x₂ : ℝ, -1 < x₁ → -1 < x₂ → -1 < a * x₁ + b * x₂ := fun x₁ x₂ hx₁ hx₂ ↦ by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1, zero_mul, one_mul, zero_add]; exact hx₂
      · linarith [mul_lt_mul_of_pos_left hx₁ ha',
          mul_le_mul_of_nonneg_left (le_of_lt hx₂) hb]
    exact ⟨fun k hk ↦ hStep _ _ (hp₁.1 k hk) (hp₂.1 k hk),
      fun k hk ↦ hStep _ _ (hp₁.2 k hk) (hp₂.2 k hk)⟩
  refine ⟨hConv, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂
  simp only [p2LogSumObjective_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hPrelog : 0 ≤ 1 - τu / τ := sub_nonneg.mpr ((div_le_one hτ).mpr hτuτ)
  have hSum1 :
      a * (∑ k ∈ Kc, Real.logb 2 (1 + p₁.1 k)) + b * (∑ k ∈ Kc, Real.logb 2 (1 + p₂.1 k)) ≤
        ∑ k ∈ Kc, Real.logb 2 (1 + (a * p₁.1 k + b * p₂.1 k)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k hk ↦
      logb_two_one_add_concave (p₁.1 k) (p₂.1 k) ha hb hab (hp₁.1 k hk) (hp₂.1 k hk)
  have hSum2 :
      a * (∑ k ∈ Kd, Real.logb 2 (1 + p₁.2 k)) + b * (∑ k ∈ Kd, Real.logb 2 (1 + p₂.2 k)) ≤
        ∑ k ∈ Kd, Real.logb 2 (1 + (a * p₁.2 k + b * p₂.2 k)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k hk ↦
      logb_two_one_add_concave (p₁.2 k) (p₂.2 k) ha hb hab (hp₁.2 k hk) (hp₂.2 k hk)
  have hMul := mul_le_mul_of_nonneg_left (add_le_add hSum1 hSum2) hPrelog
  linarith

private theorem prod_indicator_two {K : ℕ} {s : Finset (Fin K)} {k₁ k₂ : Fin K}
    (hk₁ : k₁ ∈ s) (hk₂ : k₂ ∈ s) (hne : k₁ ≠ k₂) (c : ℝ) :
    ∏ k ∈ s, (1 + (if k = k₁ ∨ k = k₂ then c else 0)) = (1 + c) ^ 2 := by
  have hk₂' : k₂ ∈ s.erase k₁ := mem_erase.mpr ⟨hne.symm, hk₂⟩
  rw [← mul_prod_erase s _ hk₁, ← mul_prod_erase (s.erase k₁) _ hk₂']
  have hRest :
      ∏ k ∈ (s.erase k₁).erase k₂, (1 + (if k = k₁ ∨ k = k₂ then c else 0)) = 1 :=
    prod_eq_one fun k hk ↦ by
      have hk2 : k ≠ k₂ := (mem_erase.mp hk).1
      have hk1 : k ≠ k₁ := (mem_erase.mp (mem_erase.mp hk).2).1
      simp [hk1, hk2]
  rw [hRest, mul_one]; simp only [true_or, or_true, ite_true]; ring

private theorem prod_indicator_one {K : ℕ} {s : Finset (Fin K)} {k₀ : Fin K}
    (hk₀ : k₀ ∈ s) (c : ℝ) :
    ∏ k ∈ s, (1 + (if k = k₀ then c else 0)) = 1 + c := by
  rw [← mul_prod_erase s _ hk₀]
  have hRest : ∏ k ∈ s.erase k₀, (1 + (if k = k₀ then c else 0)) = 1 :=
    prod_eq_one fun k hk ↦ by simp [(mem_erase.mp hk).1]
  rw [hRest, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private theorem prod_half_indicator_two {K : ℕ} {s : Finset (Fin K)} {k₁ k₂ : Fin K}
    (hk₁ : k₁ ∈ s) (hk₂ : k₂ ∈ s) (hne : k₁ ≠ k₂) :
    ∏ k ∈ s, (1 + ((1 / 2 : ℝ) • (0 : Fin K → ℝ) +
      (1 / 2 : ℝ) • (fun k ↦ if k = k₁ ∨ k = k₂ then (2 : ℝ) else 0)) k) = 4 := by
  have hFun : ∀ k ∈ s,
      (1 + ((1 / 2 : ℝ) • (0 : Fin K → ℝ) +
        (1 / 2 : ℝ) • (fun k ↦ if k = k₁ ∨ k = k₂ then (2 : ℝ) else 0)) k) =
        1 + (if k = k₁ ∨ k = k₂ then (1 : ℝ) else 0) := fun k _ ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    split_ifs <;> norm_num
  rw [prod_congr rfl hFun, prod_indicator_two hk₁ hk₂ hne 1]; norm_num

private theorem prod_half_indicator_one {K : ℕ} {s : Finset (Fin K)} {k₀ : Fin K} (hk₀ : k₀ ∈ s) :
    ∏ k ∈ s, (1 + ((1 / 2 : ℝ) • (0 : Fin K → ℝ) +
      (1 / 2 : ℝ) • (fun k ↦ if k = k₀ then (2 : ℝ) else 0)) k) = 2 := by
  have hFun : ∀ k ∈ s,
      (1 + ((1 / 2 : ℝ) • (0 : Fin K → ℝ) +
        (1 / 2 : ℝ) • (fun k ↦ if k = k₀ then (2 : ℝ) else 0)) k) =
        1 + (if k = k₀ then (1 : ℝ) else 0) := fun k _ ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    split_ifs <;> norm_num
  rw [prod_congr rfl hFun, prod_indicator_one hk₀ 1]; norm_num

/-- Whenever at least two users belong to $\mathcal{K}_{\mathrm{c}}$, the printed sum-of-products
objective is not concave on the nonnegative orthant. -/
theorem not_concaveOn_p2PrintedObjective_of_two_le_card_left {K : ℕ} {Kc Kd : Finset (Fin K)}
    (hKc : 2 ≤ Kc.card) :
    ¬ ConcaveOn ℝ {p : (Fin K → ℝ) × (Fin K → ℝ) |
      (∀ k ∈ Kc, 0 ≤ p.1 k) ∧ (∀ k ∈ Kd, 0 ≤ p.2 k)}
      (fun p ↦ p2PrintedObjective Kc Kd p.1 p.2) := by
  intro hConc
  obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Kc.card)
  let p₁ : (Fin K → ℝ) × (Fin K → ℝ) := (0, 0)
  let p₂ : (Fin K → ℝ) × (Fin K → ℝ) := (fun k ↦ if k = k₁ ∨ k = k₂ then (2 : ℝ) else 0, 0)
  have hp₁ : p₁ ∈ {p : (Fin K → ℝ) × (Fin K → ℝ) |
      (∀ k ∈ Kc, 0 ≤ p.1 k) ∧ (∀ k ∈ Kd, 0 ≤ p.2 k)} :=
    ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have hp₂ : p₂ ∈ {p : (Fin K → ℝ) × (Fin K → ℝ) |
      (∀ k ∈ Kc, 0 ≤ p.1 k) ∧ (∀ k ∈ Kd, 0 ≤ p.2 k)} :=
    ⟨fun k _ ↦ by dsimp [p₂]; split_ifs <;> norm_num, fun _ _ ↦ le_rfl⟩
  have hIneq := hConc.2 hp₁ hp₂
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hf1 : p2PrintedObjective Kc Kd p₁.1 p₁.2 = 2 := by
    rw [p2PrintedObjective_def]; simp [p₁]; norm_num
  have hf2 : p2PrintedObjective Kc Kd p₂.1 p₂.2 = 10 := by
    rw [p2PrintedObjective_def, prod_indicator_two hk₁ hk₂ hne 2]; simp [p₂]; norm_num
  have hfMid : p2PrintedObjective Kc Kd ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1
      ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 = 5 := by
    rw [p2PrintedObjective_def]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, p₁, p₂]
    rw [prod_half_indicator_two hk₁ hk₂ hne]
    simp; norm_num
  simp only [smul_eq_mul] at hIneq; linarith

/-- Whenever at least two users belong to $\mathcal{K}_{\mathrm{d}}$, the printed sum-of-products
objective is not concave on the nonnegative orthant. -/
theorem not_concaveOn_p2PrintedObjective_of_two_le_card_right {K : ℕ} {Kc Kd : Finset (Fin K)}
    (hKd : 2 ≤ Kd.card) :
    ¬ ConcaveOn ℝ {p : (Fin K → ℝ) × (Fin K → ℝ) |
      (∀ k ∈ Kc, 0 ≤ p.1 k) ∧ (∀ k ∈ Kd, 0 ≤ p.2 k)}
      (fun p ↦ p2PrintedObjective Kc Kd p.1 p.2) := by
  intro hConc
  obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Kd.card)
  let p₁ : (Fin K → ℝ) × (Fin K → ℝ) := (0, 0)
  let p₂ : (Fin K → ℝ) × (Fin K → ℝ) := (0, fun k ↦ if k = k₁ ∨ k = k₂ then (2 : ℝ) else 0)
  have hp₁ : p₁ ∈ {p : (Fin K → ℝ) × (Fin K → ℝ) |
      (∀ k ∈ Kc, 0 ≤ p.1 k) ∧ (∀ k ∈ Kd, 0 ≤ p.2 k)} :=
    ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have hp₂ : p₂ ∈ {p : (Fin K → ℝ) × (Fin K → ℝ) |
      (∀ k ∈ Kc, 0 ≤ p.1 k) ∧ (∀ k ∈ Kd, 0 ≤ p.2 k)} :=
    ⟨fun _ _ ↦ le_rfl, fun k _ ↦ by dsimp [p₂]; split_ifs <;> norm_num⟩
  have hIneq := hConc.2 hp₁ hp₂
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hf1 : p2PrintedObjective Kc Kd p₁.1 p₁.2 = 2 := by
    rw [p2PrintedObjective_def]; simp [p₁]; norm_num
  have hf2 : p2PrintedObjective Kc Kd p₂.1 p₂.2 = 10 := by
    rw [p2PrintedObjective_def, prod_indicator_two hk₁ hk₂ hne 2]; simp [p₂]; norm_num
  have hfMid : p2PrintedObjective Kc Kd ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1
      ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 = 5 := by
    rw [p2PrintedObjective_def]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, p₁, p₂]
    rw [prod_half_indicator_two hk₁ hk₂ hne]
    simp; norm_num
  simp only [smul_eq_mul] at hIneq; linarith

/-- Whenever the total number of users across $\mathcal{K}_{\mathrm{c}}$ and
$\mathcal{K}_{\mathrm{d}}$ is at least $2$, the product-of-products objective
`p2ProductObjective` is not concave on the nonnegative orthant, explaining why disciplined
convex solvers require the logarithmic-sum form `p2LogSumObjective` (or geometric mean). -/
theorem not_concaveOn_p2ProductObjective_of_two_le_card {K : ℕ} {Kc Kd : Finset (Fin K)}
    (hCard : 2 ≤ Kc.card + Kd.card) :
    ¬ ConcaveOn ℝ {p : (Fin K → ℝ) × (Fin K → ℝ) |
      (∀ k ∈ Kc, 0 ≤ p.1 k) ∧ (∀ k ∈ Kd, 0 ≤ p.2 k)}
      (fun p ↦ p2ProductObjective Kc Kd p.1 p.2) := by
  intro hConc
  let p₁ : (Fin K → ℝ) × (Fin K → ℝ) := (0, 0)
  have hp₁ : p₁ ∈ {p : (Fin K → ℝ) × (Fin K → ℝ) |
      (∀ k ∈ Kc, 0 ≤ p.1 k) ∧ (∀ k ∈ Kd, 0 ≤ p.2 k)} :=
    ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have hf1 : p2ProductObjective Kc Kd p₁.1 p₁.2 = 1 := by rw [p2ProductObjective_def]; simp [p₁]
  by_cases hKc : 2 ≤ Kc.card
  · obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Kc.card)
    let p₂ : (Fin K → ℝ) × (Fin K → ℝ) := (fun k ↦ if k = k₁ ∨ k = k₂ then (2 : ℝ) else 0, 0)
    have hp₂ : p₂ ∈ {p : (Fin K → ℝ) × (Fin K → ℝ) |
        (∀ k ∈ Kc, 0 ≤ p.1 k) ∧ (∀ k ∈ Kd, 0 ≤ p.2 k)} :=
      ⟨fun k _ ↦ by dsimp [p₂]; split_ifs <;> norm_num, fun _ _ ↦ le_rfl⟩
    have hIneq := hConc.2 hp₁ hp₂
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hf2 : p2ProductObjective Kc Kd p₂.1 p₂.2 = 9 := by
      rw [p2ProductObjective_def, prod_indicator_two hk₁ hk₂ hne 2]; simp [p₂]; norm_num
    have hfMid : p2ProductObjective Kc Kd ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1
        ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 = 4 := by
      rw [p2ProductObjective_def]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, p₁, p₂]
      rw [prod_half_indicator_two hk₁ hk₂ hne]; simp
    simp only [smul_eq_mul] at hIneq; linarith
  · by_cases hKd : 2 ≤ Kd.card
    · obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Kd.card)
      let p₂ : (Fin K → ℝ) × (Fin K → ℝ) := (0, fun k ↦ if k = k₁ ∨ k = k₂ then (2 : ℝ) else 0)
      have hp₂ : p₂ ∈ {p : (Fin K → ℝ) × (Fin K → ℝ) |
          (∀ k ∈ Kc, 0 ≤ p.1 k) ∧ (∀ k ∈ Kd, 0 ≤ p.2 k)} :=
        ⟨fun _ _ ↦ le_rfl, fun k _ ↦ by dsimp [p₂]; split_ifs <;> norm_num⟩
      have hIneq := hConc.2 hp₁ hp₂
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hf2 : p2ProductObjective Kc Kd p₂.1 p₂.2 = 9 := by
        rw [p2ProductObjective_def, prod_indicator_two hk₁ hk₂ hne 2]; simp [p₂]; norm_num
      have hfMid : p2ProductObjective Kc Kd ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1
          ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 = 4 := by
        rw [p2ProductObjective_def]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, p₁, p₂]
        rw [prod_half_indicator_two hk₁ hk₂ hne]; simp
      simp only [smul_eq_mul] at hIneq; linarith
    · obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp (by omega : 0 < Kc.card)
      obtain ⟨k₂, hk₂⟩ := Finset.card_pos.mp (by omega : 0 < Kd.card)
      let p₂ : (Fin K → ℝ) × (Fin K → ℝ) :=
        (fun k ↦ if k = k₁ then (2 : ℝ) else 0, fun k ↦ if k = k₂ then (2 : ℝ) else 0)
      have hp₂ : p₂ ∈ {p : (Fin K → ℝ) × (Fin K → ℝ) |
          (∀ k ∈ Kc, 0 ≤ p.1 k) ∧ (∀ k ∈ Kd, 0 ≤ p.2 k)} :=
        ⟨fun k _ ↦ by dsimp [p₂]; split_ifs <;> norm_num,
          fun k _ ↦ by dsimp [p₂]; split_ifs <;> norm_num⟩
      have hIneq := hConc.2 hp₁ hp₂
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hf2 : p2ProductObjective Kc Kd p₂.1 p₂.2 = 9 := by
        rw [p2ProductObjective_def, prod_indicator_one hk₁ 2, prod_indicator_one hk₂ 2]; norm_num
      have hfMid : p2ProductObjective Kc Kd ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1
          ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 = 4 := by
        rw [p2ProductObjective_def]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, p₁, p₂]
        rw [prod_half_indicator_one hk₁, prod_half_indicator_one hk₂]; norm_num
      simp only [smul_eq_mul] at hIneq; linarith

/-! ### Global-Maximizer Refutation of Printed Sum-of-Products Objective -/

/-- Strong global-maximizer refutation of the printed sum-of-products objective: there exists a
valid intended-domain hybrid CF-mMIMO system ($M = 1, K = 2, L = 11$, $\mathcal{K}_{\mathrm{c}} =
\{0\}$, $\mathcal{K}_{\mathrm{d}} = \{1\}$, $\tau_{\mathrm{u}} = 2 < \tau = 2000$,
$\rho_{\mathrm{u}} = 5/2$, $\rho = 10$, $\beta = 1/5$, $\gamma = \mathrm{mmseVar}(\tau_{\mathrm{u}},
\rho_{\mathrm{u}}, \beta) = 1/10$, $\mu = 1$, $\mathcal{S}^{\mathrm{c}} = \mathcal{S}^{\mathrm{d}}
= 0$) such that a global maximizer of `p2PrintedObjective` exists over both `P2PrintedFeasible`
and `P2RepairedFeasible`, yet every global maximizer over either feasible set is strictly
dominated in sum spectral efficiency by a strictly positive feasible allocation for
`P1Feasible`. -/
theorem p2Printed_globalMax_not_p1_optimal :
    ∃ (τu τ ρu ρ : ℝ) (Kc Kd : Finset (Fin 2)) (β γ μ : Fin 1 → Fin 2 → ℝ) (Sc Sd : Fin 2 → ℝ),
      (2 : ℝ) ≤ τu ∧ τu < τ ∧ 0 < ρu ∧ 0 < ρ ∧
      Kc.Nonempty ∧ Kd.Nonempty ∧ Disjoint Kc Kd ∧ Kc ∪ Kd = univ ∧ Kd.card < 11 ∧
      (∀ m k, 0 < β m k) ∧ (∀ m k, γ m k = mmseVar τu ρu (β m k)) ∧
      (∀ m k, 0 < γ m k ∧ γ m k < β m k) ∧ (∀ m k, 0 < μ m k) ∧
      (∀ k ∈ Kc, 0 ≤ Sc k) ∧ (∀ k ∈ Kd, 0 ≤ Sd k) ∧
      (∃ (ηcMax tcMax tdMax : Fin 2 → ℝ) (ηdMax : Fin 1 → Fin 2 → ℝ),
        P2RepairedFeasible τu τ 11 ρ Kc Kd β γ μ ηdMax ηcMax Sc Sd tcMax tdMax ∧
        P2PrintedFeasible 11 ρ Kc Kd β γ μ ηdMax ηcMax Sc Sd tcMax tdMax ∧
        ∀ ηd ηc tc td, P2PrintedFeasible 11 ρ Kc Kd β γ μ ηd ηc Sc Sd tc td →
          p2PrintedObjective Kc Kd tc td ≤ p2PrintedObjective Kc Kd tcMax tdMax) ∧
      (∀ ηdStar ηcStar tcStar tdStar,
        P2PrintedFeasible 11 ρ Kc Kd β γ μ ηdStar ηcStar Sc Sd tcStar tdStar →
        (∀ ηd ηc tc td, P2PrintedFeasible 11 ρ Kc Kd β γ μ ηd ηc Sc Sd tc td →
          p2PrintedObjective Kc Kd tc td ≤ p2PrintedObjective Kc Kd tcStar tdStar) →
        ∃ ηdBetter ηcBetter,
          (∀ k ∈ Kc, 0 < ηcBetter k) ∧ (∀ m, ∀ k ∈ Kd, 0 < ηdBetter m k) ∧
          P1Feasible τu τ 11 ρ Kc Kd β γ μ ηdBetter ηcBetter Sc Sd ∧
          sumSpectralEfficiency τu τ 11 Kc Kd β γ μ ηdStar ηcStar <
            sumSpectralEfficiency τu τ 11 Kc Kd β γ μ ηdBetter ηcBetter) ∧
      (∀ ηdStar ηcStar tcStar tdStar,
        P2RepairedFeasible τu τ 11 ρ Kc Kd β γ μ ηdStar ηcStar Sc Sd tcStar tdStar →
        (∀ ηd ηc tc td, P2RepairedFeasible τu τ 11 ρ Kc Kd β γ μ ηd ηc Sc Sd tc td →
          p2PrintedObjective Kc Kd tc td ≤ p2PrintedObjective Kc Kd tcStar tdStar) →
        ∃ ηdBetter ηcBetter,
          (∀ k ∈ Kc, 0 < ηcBetter k) ∧ (∀ m, ∀ k ∈ Kd, 0 < ηdBetter m k) ∧
          P1Feasible τu τ 11 ρ Kc Kd β γ μ ηdBetter ηcBetter Sc Sd ∧
          sumSpectralEfficiency τu τ 11 Kc Kd β γ μ ηdStar ηcStar <
            sumSpectralEfficiency τu τ 11 Kc Kd β γ μ ηdBetter ηcBetter) := by
  let τu : ℝ := 2; let τ : ℝ := 2000; let ρu : ℝ := 5 / 2; let ρ : ℝ := 10
  let Kc : Finset (Fin 2) := {0}; let Kd : Finset (Fin 2) := {1}
  let β : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 5
  let γ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 10
  let μ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  let Sc : Fin 2 → ℝ := fun _ ↦ 0; let Sd : Fin 2 → ℝ := fun _ ↦ 0
  have hSinrC : ∀ (ηd : Fin 1 → Fin 2 → ℝ) (ηc : Fin 2 → ℝ),
      sinrCentralized Kc Kd β γ μ ηd ηc 0 = ηc 0 / (ηc 0 / 10 + ηd 0 1 / 5 + 1) := by
    intro ηd ηc
    rw [sinrCentralized_def, sinrCentralizedDenom_def]
    simp only [Kc, Kd, sum_singleton, Fin.sum_univ_one, β, γ, μ]; ring
  have hSinrD : ∀ (ηd : Fin 1 → Fin 2 → ℝ) (ηc : Fin 2 → ℝ), 0 ≤ ηd 0 1 →
      sinrDistributed 11 Kc Kd β γ μ ηd ηc 1 = ηd 0 1 / (ηc 0 / 5 + ηd 0 1 / 10 + 1) := by
    intro ηd ηc hy
    rw [sinrDistributed_def, sinrDistributedNum_def, sinrDistributedDenom_def]
    simp only [Kc, Kd, card_singleton, sum_singleton, Fin.sum_univ_one, β, γ, μ]
    rw [Real.sq_sqrt (mul_nonneg hy (by norm_num))]; ring
  have hObjLeSeven : ∀ (ηd : Fin 1 → Fin 2 → ℝ) (ηc tc td : Fin 2 → ℝ),
      P2PrintedFeasible 11 ρ Kc Kd β γ μ ηd ηc Sc Sd tc td →
        p2PrintedObjective Kc Kd tc td ≤ 7 := by
    intro ηd ηc tc td hF
    rw [p2PrintedFeasible_def] at hF
    rcases hF with ⟨hηc, hηd, _, _, htcS, htdS, _, _, hPow⟩
    have hx : 0 ≤ ηc 0 := hηc 0 (mem_singleton_self 0)
    have hy : 0 ≤ ηd 0 1 := hηd 0 1 (mem_singleton_self 1)
    have hxy : ηc 0 + ηd 0 1 ≤ 10 := by
      simpa [Kc, Kd, μ, ρ] using hPow 0
    have hDenS : 0 < (ηc 0 + ηd 0 1) / 10 + 1 := by linarith
    have htcLe : tc 0 ≤ ηc 0 / ((ηc 0 + ηd 0 1) / 10 + 1) := by
      have h1 := htcS 0 (mem_singleton_self 0); rw [hSinrC] at h1
      exact le_trans h1 (div_le_div_of_nonneg_left hx hDenS (by linarith))
    have htdLe : td 1 ≤ ηd 0 1 / ((ηc 0 + ηd 0 1) / 10 + 1) := by
      have h1 := htdS 1 (mem_singleton_self 1); rw [hSinrD ηd ηc hy] at h1
      exact le_trans h1 (div_le_div_of_nonneg_left hy hDenS (by linarith))
    have hSumLe : (ηc 0 + ηd 0 1) / ((ηc 0 + ηd 0 1) / 10 + 1) ≤ 5 := by
      rw [div_le_iff₀ hDenS]; linarith
    rw [p2PrintedObjective_def]; simp only [Kc, Kd, prod_singleton]
    linarith [add_div (ηc 0) (ηd 0 1) ((ηc 0 + ηd 0 1) / 10 + 1)]
  let ηcMax : Fin 2 → ℝ := fun _ ↦ 10; let ηdMax : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 0
  let tcMax : Fin 2 → ℝ := fun _ ↦ 5; let tdMax : Fin 2 → ℝ := fun _ ↦ 0
  have hMaxRep : P2RepairedFeasible τu τ 11 ρ Kc Kd β γ μ ηdMax ηcMax Sc Sd tcMax tdMax := by
    rw [p2RepairedFeasible_def]
    refine ⟨fun _ _ ↦ by norm_num [ηcMax], fun _ _ _ ↦ by norm_num [ηdMax],
      fun _ _ ↦ by norm_num [tcMax], fun _ _ ↦ by norm_num [tdMax],
      fun k hk ↦ by rw [mem_singleton.mp hk, hSinrC]; norm_num [ηcMax, ηdMax, tcMax],
      fun k hk ↦ by
        rw [mem_singleton.mp hk, hSinrD _ _ (by norm_num [ηdMax])]; norm_num [ηcMax, ηdMax, tdMax],
      fun _ _ ↦ spectralEfficiency_nonneg (by norm_num [τu, τ]) (by norm_num [τ])
        (by norm_num [tcMax]),
      fun _ _ ↦ spectralEfficiency_nonneg (by norm_num [τu, τ]) (by norm_num [τ])
        (by norm_num [tdMax]),
      fun m ↦ by simp [Kc, Kd, ηcMax, ηdMax, μ, ρ]⟩
  have hMaxPr := p2RepairedFeasible_implies_p2PrintedFeasible (by norm_num [τu]) (by norm_num [τ])
    11 ρ Kc Kd β γ μ ηdMax ηcMax Sc Sd tcMax tdMax hMaxRep
  have hMaxVal : p2PrintedObjective Kc Kd tcMax tdMax = 7 := by
    rw [p2PrintedObjective_def]; simp [Kc, Kd, tcMax, tdMax]; norm_num
  let ηcBetter : Fin 2 → ℝ := fun _ ↦ 5; let ηdBetter : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 5
  have hBetterP1 : P1Feasible τu τ 11 ρ Kc Kd β γ μ ηdBetter ηcBetter Sc Sd := by
    rw [p1Feasible_def]
    refine ⟨fun _ _ ↦ by norm_num [ηcBetter], fun _ _ _ ↦ by norm_num [ηdBetter],
      fun k hk ↦ by
        rw [mem_singleton.mp hk, seCentralized_def, hSinrC]
        exact spectralEfficiency_nonneg (by norm_num [τu, τ]) (by norm_num [τ])
          (by norm_num [ηcBetter, ηdBetter]),
      fun k hk ↦ by
        rw [mem_singleton.mp hk, seDistributed_def, hSinrD _ _ (by norm_num [ηdBetter])]
        exact spectralEfficiency_nonneg (by norm_num [τu, τ]) (by norm_num [τ])
          (by norm_num [ηcBetter, ηdBetter]),
      fun m ↦ by simp [Kc, Kd, ηcBetter, ηdBetter, μ, ρ]; norm_num⟩
  have hBetterSE :
      sumSpectralEfficiency τu τ 11 Kc Kd β γ μ ηdBetter ηcBetter =
        (1 - τu / τ) * Real.logb 2 9 := by
    rw [sumSpectralEfficiency_def]
    simp only [Kc, Kd, sum_singleton, seCentralized_def, seDistributed_def, spectralEfficiency_def]
    rw [hSinrC, hSinrD _ _ (by norm_num [ηdBetter])]
    have hC : (1 : ℝ) + ηcBetter 0 / (ηcBetter 0 / 10 + ηdBetter 0 1 / 5 + 1) = 3 := by
      norm_num [ηcBetter, ηdBetter]
    have hD : (1 : ℝ) + ηdBetter 0 1 / (ηcBetter 0 / 5 + ηdBetter 0 1 / 10 + 1) = 3 := by
      norm_num [ηcBetter, ηdBetter]
    rw [hC, hD, ← mul_add, ← Real.logb_mul (by norm_num) (by norm_num)]; norm_num
  have hSubopt : ∀ (ηdStar : Fin 1 → Fin 2 → ℝ) (ηcStar tcStar tdStar : Fin 2 → ℝ),
      P2PrintedFeasible 11 ρ Kc Kd β γ μ ηdStar ηcStar Sc Sd tcStar tdStar →
      7 ≤ p2PrintedObjective Kc Kd tcStar tdStar →
      sumSpectralEfficiency τu τ 11 Kc Kd β γ μ ηdStar ηcStar <
        sumSpectralEfficiency τu τ 11 Kc Kd β γ μ ηdBetter ηcBetter := by
    intro ηdStar ηcStar tcStar tdStar hF hGe7
    rw [p2PrintedFeasible_def] at hF
    rcases hF with ⟨hηc, hηd, _, _, htcS, htdS, _, _, hPow⟩
    have hx : 0 ≤ ηcStar 0 := hηc 0 (mem_singleton_self 0)
    have hy : 0 ≤ ηdStar 0 1 := hηd 0 1 (mem_singleton_self 1)
    have hxy : ηcStar 0 + ηdStar 0 1 ≤ 10 := by simpa [Kc, Kd, μ, ρ] using hPow 0
    have hCorner : ηcStar 0 = 0 ∨ ηdStar 0 1 = 0 := by
      by_contra hNot; push Not at hNot
      have hyPos : 0 < ηdStar 0 1 := lt_of_le_of_ne hy (Ne.symm hNot.2)
      have hDenS : 0 < (ηcStar 0 + ηdStar 0 1) / 10 + 1 := by linarith
      have htcLt : tcStar 0 < ηcStar 0 / ((ηcStar 0 + ηdStar 0 1) / 10 + 1) := by
        have h1 := htcS 0 (mem_singleton_self 0); rw [hSinrC] at h1
        exact lt_of_le_of_lt h1
          (div_lt_div_of_pos_left (lt_of_le_of_ne hx (Ne.symm hNot.1)) hDenS (by linarith))
      have htdLe : tdStar 1 ≤ ηdStar 0 1 / ((ηcStar 0 + ηdStar 0 1) / 10 + 1) := by
        have h1 := htdS 1 (mem_singleton_self 1); rw [hSinrD _ _ hy] at h1
        exact le_trans h1 (div_le_div_of_nonneg_left hy hDenS (by linarith))
      have hSumLe : (ηcStar 0 + ηdStar 0 1) / ((ηcStar 0 + ηdStar 0 1) / 10 + 1) ≤ 5 := by
        rw [div_le_iff₀ hDenS]; linarith
      rw [p2PrintedObjective_def] at hGe7; simp only [Kc, Kd, prod_singleton] at hGe7
      linarith [add_div (ηcStar 0) (ηdStar 0 1) ((ηcStar 0 + ηdStar 0 1) / 10 + 1)]
    have hProdLeSix :
        (1 + sinrCentralized Kc Kd β γ μ ηdStar ηcStar 0) *
          (1 + sinrDistributed 11 Kc Kd β γ μ ηdStar ηcStar 1) ≤ 6 := by
      rw [hSinrC, hSinrD _ _ hy]
      rcases hCorner with hx0 | hy0
      · simp only [hx0, zero_div, add_zero, one_mul]
        have hLe : ηdStar 0 1 / (0 + ηdStar 0 1 / 10 + 1) ≤ 5 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      · simp only [hy0, zero_div, add_zero, mul_one]
        have hLe : ηcStar 0 / (ηcStar 0 / 10 + 1) ≤ 5 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        linarith
    have hC0 : 0 < 1 + sinrCentralized Kc Kd β γ μ ηdStar ηcStar 0 := by
      rw [hSinrC]
      linarith [div_nonneg hx (by linarith : (0 : ℝ) ≤ ηcStar 0 / 10 + ηdStar 0 1 / 5 + 1)]
    have hD0 : 0 < 1 + sinrDistributed 11 Kc Kd β γ μ ηdStar ηcStar 1 := by
      rw [hSinrD _ _ hy]
      linarith [div_nonneg hy (by linarith : (0 : ℝ) ≤ ηcStar 0 / 5 + ηdStar 0 1 / 10 + 1)]
    have hStarSE :
        sumSpectralEfficiency τu τ 11 Kc Kd β γ μ ηdStar ηcStar =
          (1 - τu / τ) *
            Real.logb 2 ((1 + sinrCentralized Kc Kd β γ μ ηdStar ηcStar 0) *
              (1 + sinrDistributed 11 Kc Kd β γ μ ηdStar ηcStar 1)) := by
      rw [sumSpectralEfficiency_def]
      simp only [Kc, Kd, sum_singleton, seCentralized_def, seDistributed_def,
        spectralEfficiency_def]
      rw [← mul_add, ← Real.logb_mul (ne_of_gt hC0) (ne_of_gt hD0)]
    rw [hStarSE, hBetterSE]
    exact mul_lt_mul_of_pos_left
      (Real.logb_lt_logb (by norm_num) (mul_pos hC0 hD0) (by linarith)) (by norm_num [τu, τ])
  refine ⟨τu, τ, ρu, ρ, Kc, Kd, β, γ, μ, Sc, Sd,
    by norm_num [τu], by norm_num [τu, τ], by norm_num [ρu], by norm_num [ρ],
    ⟨0, mem_singleton_self 0⟩, ⟨1, mem_singleton_self 1⟩, by simp [Kc, Kd],
    by ext i; fin_cases i <;> simp [Kc, Kd], by simp [Kd],
    fun _ _ ↦ by norm_num [β], fun _ _ ↦ by rw [mmseVar_def]; norm_num [τu, ρu, β, γ],
    fun _ _ ↦ by norm_num [β, γ], fun _ _ ↦ by norm_num [μ],
    fun _ _ ↦ by norm_num [Sc], fun _ _ ↦ by norm_num [Sd],
    ⟨ηcMax, tcMax, tdMax, ηdMax, hMaxRep, hMaxPr, fun ηd ηc tc td hF ↦ by
      rw [hMaxVal]; exact hObjLeSeven ηd ηc tc td hF⟩,
    fun ηdStar ηcStar tcStar tdStar hFeas hOpt ↦
      ⟨ηdBetter, ηcBetter, fun _ _ ↦ by norm_num [ηcBetter],
        fun _ _ _ ↦ by norm_num [ηdBetter], hBetterP1,
        hSubopt ηdStar ηcStar tcStar tdStar hFeas
          (by rw [← hMaxVal]; exact hOpt ηdMax ηcMax tcMax tdMax hMaxPr)⟩,
    fun ηdStar ηcStar tcStar tdStar hFeas hOpt ↦
      ⟨ηdBetter, ηcBetter, fun _ _ ↦ by norm_num [ηcBetter],
        fun _ _ _ ↦ by norm_num [ηdBetter], hBetterP1,
        hSubopt ηdStar ηcStar tcStar tdStar
          (p2RepairedFeasible_implies_p2PrintedFeasible (by norm_num [τu]) (by norm_num [τ])
            11 ρ Kc Kd β γ μ ηdStar ηcStar Sc Sd tcStar tdStar hFeas)
          (by rw [← hMaxVal]; exact hOpt ηdMax ηcMax tcMax tdMax hMaxRep)⟩⟩

/-! ### Counterexample to QoS Pre-Log Factor Omission -/

/-- Counterexample showing that omitting the coherence-block pre-log factor
$(1 - \tau_{\mathrm{u}} / \tau)$ from the slack QoS constraints strictly enlarges the feasible
set: there exists a valid intended-domain hybrid system ($M = 1, K = 2, L = 3$, $\tau_{\mathrm{u}}
= 2 < \tau = 2000$, $\rho_{\mathrm{u}} = 2$, $\rho = 32$, $\beta = 1/4$, $\gamma =
\mathrm{mmseVar}(\tau_{\mathrm{u}}, \rho_{\mathrm{u}}, \beta) = 1/8$, $\mu = 1$,
$\mathcal{S}^{\mathrm{c}} = \mathcal{S}^{\mathrm{d}} = 1$) and a strictly positive tight
allocation $(\eta^{\mathrm{c}}, \eta^{\mathrm{d}}, t^{\mathrm{c}}, t^{\mathrm{d}})$ satisfying
`P2PrintedFeasible` while violating `P1Feasible` (and `P2RepairedFeasible`). -/
theorem p2PrintedFeasible_not_implies_p1Feasible_counterexample :
    ∃ (τu τ ρu ρ : ℝ) (Kc Kd : Finset (Fin 2)) (β γ μ ηd : Fin 1 → Fin 2 → ℝ)
      (ηc Sc Sd tc td : Fin 2 → ℝ),
      (2 : ℝ) ≤ τu ∧ τu < τ ∧ 0 < ρu ∧ 0 < ρ ∧
      Kc.Nonempty ∧ Kd.Nonempty ∧ Disjoint Kc Kd ∧ Kc ∪ Kd = univ ∧ Kd.card < 3 ∧
      (∀ m k, 0 < β m k) ∧ (∀ m k, γ m k = mmseVar τu ρu (β m k)) ∧
      (∀ m k, 0 < γ m k ∧ γ m k < β m k) ∧ (∀ m k, 0 < μ m k) ∧
      (∀ k ∈ Kc, 0 < ηc k ∧ 0 < tc k ∧ 0 < Sc k) ∧
      (∀ m, ∀ k ∈ Kd, 0 < ηd m k ∧ 0 < td k ∧ 0 < Sd k) ∧
      (∀ k ∈ Kc, tc k = sinrCentralized Kc Kd β γ μ ηd ηc k) ∧
      (∀ k ∈ Kd, td k = sinrDistributed 3 Kc Kd β γ μ ηd ηc k) ∧
      P2PrintedFeasible 3 ρ Kc Kd β γ μ ηd ηc Sc Sd tc td ∧
      ¬ P1Feasible τu τ 3 ρ Kc Kd β γ μ ηd ηc Sc Sd ∧
      ¬ P2RepairedFeasible τu τ 3 ρ Kc Kd β γ μ ηd ηc Sc Sd tc td := by
  let τu : ℝ := 2; let τ : ℝ := 2000; let ρu : ℝ := 2; let ρ : ℝ := 32
  let Kc : Finset (Fin 2) := {0}; let Kd : Finset (Fin 2) := {1}
  let β : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 4; let γ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 8
  let μ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  let Sc : Fin 2 → ℝ := fun _ ↦ 1; let Sd : Fin 2 → ℝ := fun _ ↦ 1
  let ηc : Fin 2 → ℝ := fun _ ↦ 8; let ηd : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 24
  let tc : Fin 2 → ℝ := fun _ ↦ 1; let td : Fin 2 → ℝ := fun _ ↦ 1
  have hSinrC : sinrCentralized Kc Kd β γ μ ηd ηc 0 = 1 := by
    rw [sinrCentralized_def, sinrCentralizedDenom_def]
    simp only [Kc, Kd, sum_singleton, Fin.sum_univ_one, β, γ, μ, ηd, ηc]; norm_num
  have hSinrD : sinrDistributed 3 Kc Kd β γ μ ηd ηc 1 = 1 := by
    rw [sinrDistributed_def, sinrDistributedNum_def, sinrDistributedDenom_def]
    simp only [Kc, Kd, card_singleton, sum_singleton, Fin.sum_univ_one, β, γ, μ, ηd, ηc]
    have hSq : (Real.sqrt ((24 : ℝ) * (1 / 8))) ^ 2 = 3 := by
      rw [show (24 : ℝ) * (1 / 8) = 3 by norm_num]; exact Real.sq_sqrt (by norm_num)
    rw [hSq]; norm_num
  have hLog2 : Real.logb 2 (1 + 1) = 1 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
  have hP2Pr : P2PrintedFeasible 3 ρ Kc Kd β γ μ ηd ηc Sc Sd tc td := by
    rw [p2PrintedFeasible_def]
    refine ⟨fun _ _ ↦ by norm_num [ηc], fun _ _ _ ↦ by norm_num [ηd],
      fun _ _ ↦ by norm_num [tc], fun _ _ ↦ by norm_num [td],
      fun k hk ↦ by rw [mem_singleton.mp hk, hSinrC],
      fun k hk ↦ by rw [mem_singleton.mp hk, hSinrD],
      fun _ _ ↦ le_of_eq hLog2.symm, fun _ _ ↦ le_of_eq hLog2.symm,
      fun m ↦ by simp [Kc, Kd, ηc, ηd, μ, ρ]; norm_num⟩
  have hNotP1 : ¬ P1Feasible τu τ 3 ρ Kc Kd β γ μ ηd ηc Sc Sd := by
    intro hF
    rw [p1Feasible_def] at hF
    rcases hF with ⟨_, _, hSc, _, _⟩
    have h0 := hSc 0 (mem_singleton_self 0)
    rw [seCentralized_def, hSinrC, spectralEfficiency_def, hLog2] at h0
    norm_num [Sc, τu, τ] at h0
  exact ⟨τu, τ, ρu, ρ, Kc, Kd, β, γ, μ, ηd, ηc, Sc, Sd, tc, td,
    by norm_num [τu], by norm_num [τu, τ], by norm_num [ρu], by norm_num [ρ],
    ⟨0, mem_singleton_self 0⟩, ⟨1, mem_singleton_self 1⟩, by simp [Kc, Kd],
    by ext i; fin_cases i <;> simp [Kc, Kd], by simp [Kd],
    fun _ _ ↦ by norm_num [β], fun _ _ ↦ by rw [mmseVar_def]; norm_num [τu, ρu, β, γ],
    fun _ _ ↦ by norm_num [β, γ], fun _ _ ↦ by norm_num [μ],
    fun _ _ ↦ by norm_num [ηc, tc, Sc], fun _ _ _ ↦ by norm_num [ηd, td, Sd],
    fun k hk ↦ by rw [mem_singleton.mp hk, hSinrC],
    fun k hk ↦ by rw [mem_singleton.mp hk, hSinrD],
    hP2Pr, hNotP1, fun hRep ↦ hNotP1 (p2RepairedFeasible_implies_p1Feasible (by norm_num [τu, τ])
      (by norm_num [τ]) 3 ρ Kc Kd β γ μ ηd ηc Sc Sd tc td hRep)⟩

/-! ### Uniform Sum Spectral Efficiency Bound and SCA Sequence Convergence -/

/-- Uniform upper bound on the sum spectral efficiency over all feasible power allocations of
`P1Feasible`, under the standing power budget and nonnegativity assumptions together with the
condition that each centralized user has strictly positive precoding weight $\mu_{mk} > 0$ at some
access point. -/
theorem sumSpectralEfficiency_le_bound {M K : ℕ} {τu τ : ℝ} (hτuτ : τu ≤ τ) (hτ : 0 < τ)
    {L : ℕ} (ρ : ℝ) (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ : Fin M → Fin K → ℝ} {Sc Sd : Fin K → ℝ}
    (hβ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ β m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hμPos : ∀ k ∈ Kc, ∃ m : Fin M, 0 < μ m k) :
    ∃ B : ℝ, ∀ (ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ),
      P1Feasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd →
        sumSpectralEfficiency τu τ L Kc Kd β γ μ ηd ηc ≤ B := by
  classical
  let mWit : (k : Fin K) → k ∈ Kc → Fin M := fun k hk ↦ Classical.choose (hμPos k hk)
  let cBound : Fin K → ℝ := fun k ↦
    if hk : k ∈ Kc then max 0 (ρ / μ (mWit k hk) k) else 0
  let dBound : Fin K → ℝ := fun k ↦
    ((L : ℝ) - (Kd.card : ℝ)) * (∑ m : Fin M, Real.sqrt (max 0 ρ * max 0 (γ m k))) ^ 2
  refine ⟨(∑ k ∈ Kc, spectralEfficiency τu τ (cBound k)) +
      (∑ k ∈ Kd, spectralEfficiency τu τ (dBound k)), fun ηd ηc hP1 ↦ ?_⟩
  rw [p1Feasible_def] at hP1
  rcases hP1 with ⟨hηc, hηd, _, _, hPow⟩
  rw [sumSpectralEfficiency_def]
  refine add_le_add (sum_le_sum fun k hk ↦ ?_) (sum_le_sum fun k hk ↦ ?_)
  · rw [seCentralized_def]
    have hSinr0 := sinrCentralized_nonneg Kc Kd (hηc k hk) hηc hηd hμ
      (fun m ↦ hβ m k) (fun m ↦ hγβ m k)
    have hDenGe := sinrCentralizedDenom_ge_one Kc Kd hηc hηd hμ
      (fun m ↦ hβ m k) (fun m ↦ hγβ m k)
    have hmPos : 0 < μ (mWit k hk) k := Classical.choose_spec (hμPos k hk)
    have hTermLe : ηc k * μ (mWit k hk) k ≤ ρ := by
      have hSingle : ηc k * μ (mWit k hk) k ≤ ∑ t ∈ Kc, ηc t * μ (mWit k hk) t :=
        single_le_sum (fun t ht ↦ mul_nonneg (hηc t ht) (hμ (mWit k hk) t ht)) hk
      have hSumD : 0 ≤ ∑ t ∈ Kd, ηd (mWit k hk) t :=
        sum_nonneg fun t ht ↦ hηd (mWit k hk) t ht
      linarith [hPow (mWit k hk)]
    have hSinrLe : sinrCentralized Kc Kd β γ μ ηd ηc k ≤ cBound k := by
      rw [sinrCentralized_def]
      have hDivLe := div_le_self (hηc k hk) hDenGe
      have hηcLe : ηc k ≤ ρ / μ (mWit k hk) k := (le_div_iff₀ hmPos).mpr hTermLe
      simp only [cBound, hk, ↓reduceDIte]
      exact le_trans hDivLe (le_trans hηcLe (le_max_right _ _))
    exact spectralEfficiency_mono_sinr hτuτ hτ (by linarith [hSinr0]) hSinrLe
  · rw [seDistributed_def]
    have hSinr0 := sinrDistributed_nonneg Kc Kd hLKd hηc hηd hμ
      (fun m ↦ hβ m k) (fun m ↦ hγβ m k)
    have hDenGe := sinrDistributedDenom_ge_one Kc Kd hηc hηd hμ
      (fun m ↦ hβ m k) (fun m ↦ hγβ m k)
    have hSub : 0 ≤ (L : ℝ) - (Kd.card : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hLKd)
    have hSqrtSumLe :
        ∑ m : Fin M, Real.sqrt (ηd m k * γ m k) ≤
          ∑ m : Fin M, Real.sqrt (max 0 ρ * max 0 (γ m k)) := by
      refine sum_le_sum fun m _ ↦ Real.sqrt_le_sqrt ?_
      have hηdLe : ηd m k ≤ ρ := by
        have hSumC : 0 ≤ ∑ t ∈ Kc, ηc t * μ m t :=
          sum_nonneg fun t ht ↦ mul_nonneg (hηc t ht) (hμ m t ht)
        have hSingle : ηd m k ≤ ∑ t ∈ Kd, ηd m t :=
          single_le_sum (fun t ht ↦ hηd m t ht) hk
        linarith [hPow m]
      calc ηd m k * γ m k ≤ ηd m k * max 0 (γ m k) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (hηd m k hk)
        _ ≤ max 0 ρ * max 0 (γ m k) :=
            mul_le_mul_of_nonneg_right (le_trans hηdLe (le_max_right _ _)) (le_max_left _ _)
    have hSqLe := pow_le_pow_left₀ (sum_nonneg fun m _ ↦ Real.sqrt_nonneg _) hSqrtSumLe 2
    have hSinrLe : sinrDistributed L Kc Kd β γ μ ηd ηc k ≤ dBound k := by
      rw [sinrDistributed_def]
      exact le_trans (div_le_self (sinrDistributedNum_nonneg hLKd γ ηd k) hDenGe)
        (by rw [sinrDistributedNum_def]; exact mul_le_mul_of_nonneg_left hSqLe hSub)
    exact spectralEfficiency_mono_sinr hτuτ hτ (by linarith [hSinr0]) hSinrLe

/-- Global convergence of the successive convex approximation (SCA) objective sequence: starting
from a feasible iterate of `P2RepairedFeasible`, if each iterate `(n + 1)` maximizes
`p2LogSumObjective` over `P3RepairedFeasible` centered at iterate `n` (with positive distributed
slack variables), then every iterate remains feasible for `P2RepairedFeasible` and `P1Feasible`,
the objective sequence is monotone non-decreasing, and it converges to a finite real limit. -/
theorem sca_sequence_converges {M K : ℕ} {τu τ : ℝ} (hτuτ : τu ≤ τ) (hτ : 0 < τ)
    {L : ℕ} (ρ : ℝ) (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ : Fin M → Fin K → ℝ} {Sc Sd : Fin K → ℝ}
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hγ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ γ m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k)
    (hμPos : ∀ k ∈ Kc, ∃ m : Fin M, 0 < μ m k)
    (ηd : ℕ → Fin M → Fin K → ℝ) (ηc tc td : ℕ → Fin K → ℝ)
    (h0 : P2RepairedFeasible τu τ L ρ Kc Kd β γ μ (ηd 0) (ηc 0) Sc Sd (tc 0) (td 0))
    (htdPos : ∀ n, ∀ k ∈ Kd, 0 < td n k)
    (hStepFeas : ∀ n,
      P3RepairedFeasible τu τ L ρ Kc Kd β γ μ (ηd (n + 1)) (ηd n) (ηc (n + 1)) Sc Sd
        (tc (n + 1)) (td (n + 1)) (ηc n) (tc n) (td n))
    (hStepOpt : ∀ n (ηd' : Fin M → Fin K → ℝ) (ηc' tc' td' : Fin K → ℝ),
      P3RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd' (ηd n) ηc' Sc Sd tc' td'
        (ηc n) (tc n) (td n) →
        p2LogSumObjective τu τ Kc Kd tc' td' ≤
          p2LogSumObjective τu τ Kc Kd (tc (n + 1)) (td (n + 1))) :
    (∀ n, P2RepairedFeasible τu τ L ρ Kc Kd β γ μ (ηd n) (ηc n) Sc Sd (tc n) (td n) ∧
        P1Feasible τu τ L ρ Kc Kd β γ μ (ηd n) (ηc n) Sc Sd) ∧
      Monotone (fun n ↦ p2LogSumObjective τu τ Kc Kd (tc n) (td n)) ∧
      ∃ L_lim : ℝ,
        Filter.Tendsto (fun n ↦ p2LogSumObjective τu τ Kc Kd (tc n) (td n))
          Filter.atTop (nhds L_lim) := by
  have hFeasAll : ∀ n,
      P2RepairedFeasible τu τ L ρ Kc Kd β γ μ (ηd n) (ηc n) Sc Sd (tc n) (td n) ∧
        P1Feasible τu τ L ρ Kc Kd β γ μ (ηd n) (ηc n) Sc Sd := by
    intro n
    induction n with
    | zero =>
      exact ⟨h0, p2RepairedFeasible_implies_p1Feasible hτuτ hτ L ρ Kc Kd β γ μ
        (ηd 0) (ηc 0) Sc Sd (tc 0) (td 0) h0⟩
    | succ n ih =>
      have hStep := sca_iteration_monotonicity hτuτ hτ ρ Kc Kd hLKd
        (htdPos n) (htdPos (n + 1)) hμ hγ hγβ ih.1 (hStepFeas n) (hStepOpt n)
      exact ⟨hStep.1, hStep.2.1⟩
  have hMono : Monotone (fun n ↦ p2LogSumObjective τu τ Kc Kd (tc n) (td n)) :=
    monotone_nat_of_le_succ fun n ↦
      (sca_iteration_monotonicity hτuτ hτ ρ Kc Kd hLKd
        (htdPos n) (htdPos (n + 1)) hμ hγ hγβ (hFeasAll n).1 (hStepFeas n) (hStepOpt n)).2.2.1
  have hβ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ β m k := fun m k ↦ le_trans (hγ m k) (hγβ m k)
  obtain ⟨B, hB⟩ := sumSpectralEfficiency_le_bound hτuτ hτ ρ Kc Kd hLKd hβ hγβ hμ hμPos (Sc := Sc)
    (Sd := Sd)
  have hBdd : BddAbove (Set.range (fun n ↦ p2LogSumObjective τu τ Kc Kd (tc n) (td n))) := by
    refine ⟨B, ?_⟩
    rintro y ⟨n, rfl⟩
    exact le_trans
      (p2RepairedFeasible_sumSpectralEfficiency_ge hτuτ hτ L ρ Kc Kd β γ μ
        (ηd n) (ηc n) Sc Sd (tc n) (td n) (hFeasAll n).1)
      (hB (ηd n) (ηc n) (hFeasAll n).2)
  exact ⟨hFeasAll, hMono, ⟨⨆ n, p2LogSumObjective τu τ Kc Kd (tc n) (td n),
    tendsto_atTop_ciSup hMono hBdd⟩⟩

end Papers.arxiv_2510_12406
