/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Selim Aktas, Christian Kroer,
   "Strongly Convex Maximization via the Frank-Wolfe Algorithm with the Kurdyka-Łojasiewicz
   Inequality", arXiv:2505.00221, https://arxiv.org/abs/2505.00221. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Papers.arxiv_2505_00221.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Gradient-Like Descent Sequences and Global KL Convergence of Greedy Frank-Wolfe

This module formalizes Sections 2.3 and 3 of Aktaş and Kroer (`arXiv:2505.00221`), establishing
global last-iterate convergence and asymptotic convergence rates for the Greedy Frank-Wolfe
(`GFW`) algorithm under the Kurdyka–Łojasiewicz (`KL`) property:

1. **Gradient-like descent sequences and abstract KL convergence (Section 2.3)**:
   `critSet`, `IsGradientLikeDescentSeq` (conditions `(C1)`–`(C3)`),
   `global_convergence_of_gradientLikeDescentSeq` (finite-length property and convergence to a
   critical point), and `convergence_rate_of_gradientLikeDescentSeq` (finite, R-linear, and
   sublinear rate trichotomy for power desingularizers $\varphi(s) = c s^{1-\theta}$).
2. **GFW as a gradient-like descent sequence and global KL theorems (Section 3)**:
   `gfw_isGradientLikeDescentSeq`, `gfw_global_convergence` (including the sharpened extreme-hull
   critical point characterization $\mathrm{crit}^* F$), and `gfw_convergence_rate`.

## Main declarations

- `Papers.arxiv_2505_00221.critSet`,
  `Papers.arxiv_2505_00221.IsGradientLikeDescentSeq`,
  `Papers.arxiv_2505_00221.global_convergence_of_gradientLikeDescentSeq`,
  `Papers.arxiv_2505_00221.convergence_rate_of_gradientLikeDescentSeq`.
- `Papers.arxiv_2505_00221.gfw_isGradientLikeDescentSeq`,
  `Papers.arxiv_2505_00221.gfw_global_convergence`,
  `Papers.arxiv_2505_00221.gfw_convergence_rate`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.00221`):
- `\label{eq:set_of_critical}`: `critSet`.
- `\label{def:grad_descent_seq}`:
  `IsGradientLikeDescentSeq`.
- `\label{def:kl_property}`: `VariationalAnalysis.SatisfiesSubdiffKLOn`,
  `VariationalAnalysis.HasLocalSubdiffKLAt`, `VariationalAnalysis.IsSubdiffKLFun`.
- `\label{thm:global_convergence}`: `global_convergence_of_gradientLikeDescentSeq`.
- `\label{thm:convergence_rate}`: `convergence_rate_of_gradientLikeDescentSeq`.
- `\label{eq:optimization_model_canon}`,
  `\label{lemma:gfw_grad_descent}`: `gfw_isGradientLikeDescentSeq`.
- `\label{thm:global_convergence_gfw}` and `\label{eq:set_of_critical_extreme}`:
  `gfw_global_convergence`.
- `\label{thm:convergence_rate_gfw}`:
  `gfw_convergence_rate`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology VariationalAnalysis
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2505_00221

/-! ### Gradient-Like Descent Sequences and Bolte–Sabach–Teboulle Convergence (Section 2.3) -/

section GradientLikeDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of limiting critical points $\mathrm{crit}\,F = \{x \in E : 0 \in \partial F(x)\}$
of an extended-real functional `F : E → EReal`. -/
def critSet (F : E → EReal) : Set E :=
  {x : E | (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff F x}

/-- Simplification equivalence for `critSet`. -/
@[simp, grind =]
theorem mem_critSet_iff {F : E → EReal} {x : E} :
    x ∈ critSet F ↔ (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff F x :=
  Iff.rfl

/-- **Definition 2.5 (`def:grad_descent_seq`)**: A sequence `x : ℕ → E` is a **gradient-like
descent sequence** for minimizing a proper functional `F : E → EReal` if:
- `(C1)` Sufficient decrease: there exists `ρ₁ > 0` such that `F (x k)` is finite and
  `ρ₁ * ‖x (k + 1) - x k‖ ^ 2 ≤ (F (x k)).toReal - (F (x (k + 1))).toReal` for all `k : ℕ`;
- `(C2)` Relative subgradient error: there exists `ρ₂ > 0` such that for all `k : ℕ`, there exists
  `w ∈ limitingSubdiff F (x (k + 1))` with `‖w‖ ≤ ρ₂ * ‖x (k + 1) - x k‖`;
- `(C3)` Continuity along convergent subsequences: whenever `x ∘ φ` converges to `xBar` along a
  strictly increasing `φ : ℕ → ℕ`, `F xBar` is finite and
  `Tendsto (fun k ↦ (F (x (φ k))).toReal) atTop (𝓝 (F xBar).toReal)`. -/
def IsGradientLikeDescentSeq (F : E → EReal) (x : ℕ → E) : Prop :=
  (∃ ρ₁ > (0 : ℝ), ∀ k : ℕ, F (x k) ≠ ⊥ ∧ F (x k) ≠ ⊤ ∧
    ρ₁ * ‖x (k + 1) - x k‖ ^ 2 ≤ (F (x k)).toReal - (F (x (k + 1))).toReal) ∧
  (∃ ρ₂ > (0 : ℝ), ∀ k : ℕ,
    ∃ w ∈ limitingSubdiff F (x (k + 1)), ‖w‖ ≤ ρ₂ * ‖x (k + 1) - x k‖) ∧
  (∀ (φ : ℕ → ℕ) (xBar : E), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 xBar) →
    F xBar ≠ ⊥ ∧ F xBar ≠ ⊤ ∧
      Tendsto (fun k ↦ (F (x (φ k))).toReal) atTop (𝓝 (F xBar).toReal))

/-- Definitional unfolding of `IsGradientLikeDescentSeq`. -/
theorem isGradientLikeDescentSeq_def (F : E → EReal) (x : ℕ → E) :
    IsGradientLikeDescentSeq F x =
      ((∃ ρ₁ > (0 : ℝ), ∀ k : ℕ, F (x k) ≠ ⊥ ∧ F (x k) ≠ ⊤ ∧
          ρ₁ * ‖x (k + 1) - x k‖ ^ 2 ≤ (F (x k)).toReal - (F (x (k + 1))).toReal) ∧
        (∃ ρ₂ > (0 : ℝ), ∀ k : ℕ,
          ∃ w ∈ limitingSubdiff F (x (k + 1)), ‖w‖ ≤ ρ₂ * ‖x (k + 1) - x k‖) ∧
        (∀ (φ : ℕ → ℕ) (xBar : E), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 xBar) →
          F xBar ≠ ⊥ ∧ F xBar ≠ ⊤ ∧
            Tendsto (fun k ↦ (F (x (φ k))).toReal) atTop (𝓝 (F xBar).toReal))) :=
  rfl

/-- Simplification equivalence for `IsGradientLikeDescentSeq`. -/
@[simp, grind =]
theorem isGradientLikeDescentSeq_iff {F : E → EReal} {x : ℕ → E} :
    IsGradientLikeDescentSeq F x ↔
      (∃ ρ₁ > (0 : ℝ), ∀ k : ℕ, F (x k) ≠ ⊥ ∧ F (x k) ≠ ⊤ ∧
        ρ₁ * ‖x (k + 1) - x k‖ ^ 2 ≤ (F (x k)).toReal - (F (x (k + 1))).toReal) ∧
      (∃ ρ₂ > (0 : ℝ), ∀ k : ℕ,
        ∃ w ∈ limitingSubdiff F (x (k + 1)), ‖w‖ ≤ ρ₂ * ‖x (k + 1) - x k‖) ∧
      (∀ (φ : ℕ → ℕ) (xBar : E), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 xBar) →
        F xBar ≠ ⊥ ∧ F xBar ≠ ⊤ ∧
          Tendsto (fun k ↦ (F (x (φ k))).toReal) atTop (𝓝 (F xBar).toReal)) :=
  Iff.rfl

omit [NormedSpace ℝ E] in
/-- Helper: partial sum bound for squared step lengths under `(C1)`. -/
private lemma sum_sq_step_le_of_c1 {F : E → EReal} {x : ℕ → E} {ρ₁ : ℝ}
    (hρ₁ : 0 < ρ₁)
    (hc1 : ∀ k : ℕ, F (x k) ≠ ⊥ ∧ F (x k) ≠ ⊤ ∧
      ρ₁ * ‖x (k + 1) - x k‖ ^ 2 ≤ (F (x k)).toReal - (F (x (k + 1))).toReal)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 ≤
      ((F (x 0)).toReal - (F (x N)).toReal) / ρ₁ := by
  rw [le_div_iff₀ hρ₁, Finset.sum_mul]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep := (hc1 N).2.2
    linarith

/-- Helper: single-step Attouch–Bolte–Redont–Soubeyran KL inequality
`2 * ‖x (k + 2) - x (k + 1)‖ ≤ ‖x (k + 1) - x k‖ + (ρ₂ / ρ₁) * (ψ (E (k + 1)) - ψ (E (k + 2)))`. -/
private lemma kl_two_step_descent {F : E → EReal} {x : ℕ → E}
    {w : ℕ → E →L[ℝ] ℝ} {U : Set E} {cStar η ρ₁ ρ₂ : ℝ} {ψ : ℝ → ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hkl : SatisfiesSubdiffKLOn F U cStar η ψ)
    (hc1 : ∀ k : ℕ, F (x k) ≠ ⊥ ∧ F (x k) ≠ ⊤ ∧
      ρ₁ * ‖x (k + 1) - x k‖ ^ 2 ≤ (F (x k)).toReal - (F (x (k + 1))).toReal)
    (hw_mem : ∀ k : ℕ, w k ∈ limitingSubdiff F (x (k + 1)))
    (hw_norm : ∀ k : ℕ, ‖w k‖ ≤ ρ₂ * ‖x (k + 1) - x k‖)
    (hge : ∀ k : ℕ, cStar ≤ (F (x k)).toReal)
    {k : ℕ} (hk1_mem : x (k + 1) ∈ U)
    (hE1_lt : (F (x (k + 1))).toReal - cStar < η) :
    2 * ‖x (k + 2) - x (k + 1)‖ ≤
      ‖x (k + 1) - x k‖ +
        (ρ₂ / ρ₁) * (ψ ((F (x (k + 1))).toReal - cStar) - ψ ((F (x (k + 2))).toReal - cStar)) := by
  let d : ℕ → ℝ := fun j ↦ ‖x (j + 1) - x j‖
  let E_val : ℕ → ℝ := fun j ↦ (F (x j)).toReal - cStar
  have hE_nn : ∀ j : ℕ, 0 ≤ E_val j := fun j ↦ sub_nonneg.2 (hge j)
  have hE_anti : Antitone E_val := by
    refine antitone_nat_of_succ_le fun j ↦ ?_
    have hstep := (hc1 j).2.2
    have hsq : 0 ≤ ρ₁ * d j ^ 2 := mul_nonneg hρ₁.le (sq_nonneg _)
    dsimp only [E_val]
    linarith
  change 2 * d (k + 1) ≤ d k + (ρ₂ / ρ₁) * (ψ (E_val (k + 1)) - ψ (E_val (k + 2)))
  rcases eq_or_lt_of_le (hE_nn (k + 1)) with hE0 | hE_pos
  · have hE2_0 : E_val (k + 2) = 0 :=
      le_antisymm (hE0 ▸ hE_anti (Nat.le_succ (k + 1))) (hE_nn (k + 2))
    have hdiff0 : (F (x (k + 1))).toReal - (F (x (k + 2))).toReal = 0 := by
      linarith
    have hd1_0 : d (k + 1) = 0 := by
      have hc := (hc1 (k + 1)).2.2
      have hsq0 : d (k + 1) ^ 2 = 0 := by nlinarith [sq_nonneg (d (k + 1))]
      exact sq_eq_zero_iff.1 hsq0
    have hanti_ψ : ψ (E_val (k + 2)) ≤ ψ (E_val (k + 1)) :=
      hkl.1.strictMonoOn.monotoneOn
        ⟨hE_nn (k + 2), (hE_anti (Nat.le_succ (k + 1))).trans_lt hE1_lt⟩
        ⟨hE_nn (k + 1), hE1_lt⟩
        (hE_anti (Nat.le_succ (k + 1)))
    have h1 : 0 ≤ (ρ₂ / ρ₁) * (ψ (E_val (k + 1)) - ψ (E_val (k + 2))) :=
      mul_nonneg (div_pos hρ₂ hρ₁).le (sub_nonneg.2 hanti_ψ)
    have h2 : 0 ≤ d k := norm_nonneg _
    linarith
  · have hφ_mem : (F (x (k + 1))).toReal ∈ Set.Ioo cStar (cStar + η) :=
      ⟨by linarith [show 0 < (F (x (k + 1))).toReal - cStar from hE_pos],
       by linarith [show (F (x (k + 1))).toReal - cStar < η from hE1_lt]⟩
    have hkl_k := hkl.2 (x (k + 1)) hk1_mem (hc1 (k + 1)).1 (hc1 (k + 1)).2.1
      hφ_mem (w k) (hw_mem k)
    rw [show (F (x (k + 1))).toReal - cStar = E_val (k + 1) from rfl] at hkl_k
    have hderiv_pos : 0 < deriv ψ (E_val (k + 1)) := hkl.1.deriv_pos ⟨hE_pos, hE1_lt⟩
    have h1 : 1 ≤ deriv ψ (E_val (k + 1)) * (ρ₂ * d k) :=
      hkl_k.trans (mul_le_mul_of_nonneg_left (hw_norm k) hderiv_pos.le)
    have hconc := hkl.1.mul_sub_le_sub (hE_nn (k + 2))
      (hE_anti (Nat.le_succ (k + 1))) hE1_lt hE_pos
    have hdec_k : ρ₁ * d (k + 1) ^ 2 ≤ E_val (k + 1) - E_val (k + 2) := by
      have hc := (hc1 (k + 1)).2.2
      dsimp only [E_val, d]
      linarith
    have hsq_le : d (k + 1) ^ 2 ≤
        d k * ((ρ₂ / ρ₁) * (ψ (E_val (k + 1)) - ψ (E_val (k + 2)))) := by
      rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hρ₁]
      calc d (k + 1) ^ 2 * ρ₁
          = ρ₁ * d (k + 1) ^ 2 := mul_comm _ _
        _ ≤ E_val (k + 1) - E_val (k + 2) := hdec_k
        _ ≤ (deriv ψ (E_val (k + 1)) * (ρ₂ * d k)) * (E_val (k + 1) - E_val (k + 2)) :=
            le_mul_of_one_le_left (sub_nonneg.2 (hE_anti (Nat.le_succ (k + 1)))) h1
        _ = ρ₂ * d k * (deriv ψ (E_val (k + 1)) * (E_val (k + 1) - E_val (k + 2))) := by
            ring
        _ ≤ ρ₂ * d k * (ψ (E_val (k + 1)) - ψ (E_val (k + 2))) :=
            mul_le_mul_of_nonneg_left hconc (mul_nonneg hρ₂.le (norm_nonneg _))
        _ = d k * (ρ₂ * (ψ (E_val (k + 1)) - ψ (E_val (k + 2)))) := by
            ring
    have hb : 0 ≤ (ρ₂ / ρ₁) * (ψ (E_val (k + 1)) - ψ (E_val (k + 2))) :=
      mul_nonneg (div_pos hρ₂ hρ₁).le
        (le_trans (mul_nonneg hderiv_pos.le (sub_nonneg.2 (hE_anti (Nat.le_succ (k + 1))))) hconc)
    nlinarith [sq_nonneg (d k - (ρ₂ / ρ₁) * (ψ (E_val (k + 1)) - ψ (E_val (k + 2)))),
      hsq_le, norm_nonneg (x (k + 2) - x (k + 1)), norm_nonneg (x (k + 1) - x k), hb]

/-- Helper: inductive Attouch–Bolte–Redont–Soubeyran KL length bound from `k₀`. -/
private lemma kl_inductive_step_bound {F : E → EReal} {x : ℕ → E}
    {w : ℕ → E →L[ℝ] ℝ} {U : Set E} {xStar : E} {η ρ₁ ρ₂ : ℝ} {ψ : ℝ → ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hkl : SatisfiesSubdiffKLOn F U (F xStar).toReal η ψ)
    (hc1 : ∀ k : ℕ, F (x k) ≠ ⊥ ∧ F (x k) ≠ ⊤ ∧
      ρ₁ * ‖x (k + 1) - x k‖ ^ 2 ≤ (F (x k)).toReal - (F (x (k + 1))).toReal)
    (hw_mem : ∀ k : ℕ, w k ∈ limitingSubdiff F (x (k + 1)))
    (hw_norm : ∀ k : ℕ, ‖w k‖ ≤ ρ₂ * ‖x (k + 1) - x k‖)
    (hge : ∀ k : ℕ, (F xStar).toReal ≤ (F (x k)).toReal)
    {r : ℝ} (hrU : Metric.closedBall xStar r ⊆ U)
    {k₀ : ℕ} (hE_lt : (F (x k₀)).toReal - (F xStar).toReal < η)
    (hinit : ‖x k₀ - xStar‖ + 2 * ‖x (k₀ + 1) - x k₀‖ +
      (ρ₂ / ρ₁) * ψ ((F (x k₀)).toReal - (F xStar).toReal) < r) :
    ∀ n : ℕ,
      x (k₀ + n) ∈ Metric.closedBall xStar r ∧
        ∑ j ∈ Finset.range n, ‖x (k₀ + j + 1) - x (k₀ + j)‖ ≤
          2 * ‖x (k₀ + 1) - x k₀‖ +
            (ρ₂ / ρ₁) * (ψ ((F (x k₀)).toReal - (F xStar).toReal) -
              ψ ((F (x (k₀ + n))).toReal - (F xStar).toReal)) := by
  let d : ℕ → ℝ := fun k ↦ ‖x (k + 1) - x k‖
  let E_val : ℕ → ℝ := fun k ↦ (F (x k)).toReal - (F xStar).toReal
  have hE_nn : ∀ k : ℕ, 0 ≤ E_val k := fun k ↦ sub_nonneg.2 (hge k)
  have hE_anti : Antitone E_val := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hstep := (hc1 k).2.2
    have hsq : 0 ≤ ρ₁ * d k ^ 2 := mul_nonneg hρ₁.le (sq_nonneg _)
    dsimp only [E_val]
    linarith
  have hψ_nonneg : ∀ k ≥ k₀, 0 ≤ ψ (E_val k) := fun k hk ↦
    hkl.1.nonneg ⟨hE_nn k, (hE_anti hk).trans_lt hE_lt⟩
  have hstrong : ∀ m : ℕ,
      x (k₀ + (m + 1)) ∈ Metric.closedBall xStar r ∧
        ∑ j ∈ Finset.range (m + 1), d (k₀ + j) + d (k₀ + m) ≤
          2 * d k₀ + (ρ₂ / ρ₁) * (ψ (E_val k₀) - ψ (E_val (k₀ + m + 1))) := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, Nat.add_zero, Finset.range_one, Finset.sum_singleton]
      have hanti_ψ : ψ (E_val (k₀ + 1)) ≤ ψ (E_val k₀) :=
        hkl.1.strictMonoOn.monotoneOn ⟨hE_nn (k₀ + 1), (hE_anti (Nat.le_succ k₀)).trans_lt hE_lt⟩
          ⟨hE_nn k₀, hE_lt⟩ (hE_anti (Nat.le_succ k₀))
      have hterm : 0 ≤ (ρ₂ / ρ₁) * (ψ (E_val k₀) - ψ (E_val (k₀ + 1))) :=
        mul_nonneg (div_pos hρ₂ hρ₁).le (sub_nonneg.2 hanti_ψ)
      have hsum0 : d k₀ + d k₀ ≤
          2 * d k₀ + (ρ₂ / ρ₁) * (ψ (E_val k₀) - ψ (E_val (k₀ + 1))) := by linarith
      have hball1 : x (k₀ + 1) ∈ Metric.closedBall xStar r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖x (k₀ + 1) - xStar‖ ≤ ‖x (k₀ + 1) - x k₀‖ + ‖x k₀ - xStar‖ := by
          have heq : x (k₀ + 1) - xStar = (x (k₀ + 1) - x k₀) + (x k₀ - xStar) := by abel
          rw [heq]
          exact norm_add_le _ _
        have hd0 : 0 ≤ d k₀ := norm_nonneg _
        have hψ1 : 0 ≤ (ρ₂ / ρ₁) * ψ (E_val (k₀ + 1)) :=
          mul_nonneg (div_pos hρ₂ hρ₁).le (hψ_nonneg (k₀ + 1) (Nat.le_succ k₀))
        dsimp only [d, E_val] at hinit hsum0 hd0 hψ1
        linarith
      exact ⟨hball1, hsum0⟩
    | succ m ih =>
      have hball_m1 : x (k₀ + (m + 1)) ∈ Metric.closedBall xStar r := ih.1
      let k : ℕ := k₀ + m
      have hk_ge : k₀ ≤ k := Nat.le_add_right k₀ m
      have hk1_mem : x (k + 1) ∈ U := by
        apply hrU
        rw [show k + 1 = k₀ + (m + 1) by omega]
        exact hball_m1
      have hstep_bound : 2 * d (k + 1) ≤
          d k + (ρ₂ / ρ₁) * (ψ (E_val (k + 1)) - ψ (E_val (k + 2))) :=
        kl_two_step_descent hρ₁ hρ₂ hkl hc1 hw_mem hw_norm hge hk1_mem
          ((hE_anti (hk_ge.trans (Nat.le_succ k))).trans_lt hE_lt)
      have hsum_m : ∑ j ∈ Finset.range (m + 1), d (k₀ + j) + d k ≤
          2 * d k₀ + (ρ₂ / ρ₁) * (ψ (E_val k₀) - ψ (E_val (k + 1))) := by
        simpa [k, add_assoc] using ih.2
      have hsum_m1 : ∑ j ∈ Finset.range (m + 1 + 1), d (k₀ + j) + d (k₀ + (m + 1)) ≤
          2 * d k₀ + (ρ₂ / ρ₁) * (ψ (E_val k₀) - ψ (E_val (k₀ + (m + 1) + 1))) := by
        rw [Finset.sum_range_succ,
          show k₀ + (m + 1) = k + 1 by omega,
          show k + 1 + 1 = k + 2 by omega]
        let S_m : ℝ := ∑ j ∈ Finset.range (m + 1), d (k₀ + j)
        change S_m + d (k + 1) + d (k + 1) ≤
          2 * d k₀ + (ρ₂ / ρ₁) * (ψ (E_val k₀) - ψ (E_val (k + 2)))
        change S_m + d k ≤
          2 * d k₀ + (ρ₂ / ρ₁) * (ψ (E_val k₀) - ψ (E_val (k + 1))) at hsum_m
        have hmul_sub : (ρ₂ / ρ₁) * (ψ (E_val k₀) - ψ (E_val (k + 2))) =
            (ρ₂ / ρ₁) * (ψ (E_val k₀) - ψ (E_val (k + 1))) +
              (ρ₂ / ρ₁) * (ψ (E_val (k + 1)) - ψ (E_val (k + 2))) := by ring
        linarith
      have hdist_le : ‖x (k₀ + (m + 1 + 1)) - x k₀‖ ≤
          ∑ j ∈ Finset.range (m + 1 + 1), d (k₀ + j) := by
        clear ih hsum_m1 hsum_m hball_m1
        generalize m + 1 = p
        induction p with
        | zero => simp [d]
        | succ q ihq =>
          rw [Finset.sum_range_succ]
          have htri : ‖x (k₀ + (q + 1 + 1)) - x k₀‖ ≤
              ‖x (k₀ + (q + 1)) - x k₀‖ + d (k₀ + (q + 1)) := by
            have heq : x (k₀ + (q + 1 + 1)) - x k₀ =
                (x (k₀ + (q + 1)) - x k₀) + (x (k₀ + (q + 1 + 1)) - x (k₀ + (q + 1))) := by abel
            rw [heq]
            exact norm_add_le _ _
          linarith
      have hball_m2 : x (k₀ + (m + 1 + 1)) ∈ Metric.closedBall xStar r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖x (k₀ + (m + 1 + 1)) - xStar‖ ≤
            ‖x (k₀ + (m + 1 + 1)) - x k₀‖ + ‖x k₀ - xStar‖ := by
          have heq : x (k₀ + (m + 1 + 1)) - xStar =
              (x (k₀ + (m + 1 + 1)) - x k₀) + (x k₀ - xStar) := by abel
          rw [heq]
          exact norm_add_le _ _
        have hdk1_nn : 0 ≤ d (k₀ + (m + 1)) := norm_nonneg _
        have hψ_m2 : 0 ≤ (ρ₂ / ρ₁) * ψ (E_val (k₀ + (m + 1) + 1)) :=
          mul_nonneg (div_pos hρ₂ hρ₁).le (hψ_nonneg (k₀ + (m + 1) + 1) (by omega))
        dsimp only [d, E_val] at hinit hsum_m1 hdist_le hdk1_nn hψ_m2
        linarith
      exact ⟨hball_m2, hsum_m1⟩
  intro n
  rcases n with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty, sub_self, mul_zero, add_zero]
    refine ⟨Metric.mem_closedBall.2 (le_of_lt ?_), by positivity⟩
    rw [dist_eq_norm]
    have hd0 : 0 ≤ d k₀ := norm_nonneg _
    have hψ0 : 0 ≤ (ρ₂ / ρ₁) * ψ (E_val k₀) := mul_nonneg (div_pos hρ₂ hρ₁).le (hψ_nonneg k₀ le_rfl)
    dsimp only [d, E_val] at hd0 hψ0
    linarith
  · obtain ⟨hb, hs⟩ := hstrong m
    have hdm_nn : 0 ≤ d (k₀ + m) := norm_nonneg _
    rw [← add_assoc]
    dsimp only [d, E_val] at hs hdm_nn
    exact ⟨hb, by linarith⟩

/-- Helper: an antitone sequence `u : ℕ → ℝ` with a subsequence converging to `L` converges to `L`
and satisfies `L ≤ u k` for all `k`. -/
private lemma antitone_tendsto_of_subseq {u : ℕ → ℝ} {φ : ℕ → ℕ} {L : ℝ}
    (hu : Antitone u) (hφ : StrictMono φ) (hsub : Tendsto (u ∘ φ) atTop (𝓝 L)) :
    (∀ k : ℕ, L ≤ u k) ∧ Tendsto u atTop (𝓝 L) := by
  have hge : ∀ k : ℕ, L ≤ u k := fun k ↦
    le_of_tendsto hsub (eventually_atTop.2 ⟨k, fun m hm ↦ hu (hm.trans (hφ.id_le m))⟩)
  have hbdd : BddBelow (range u) := ⟨L, by rintro _ ⟨k, rfl⟩; exact hge k⟩
  have htend_inf : Tendsto u atTop (𝓝 (⨅ k, u k)) := tendsto_atTop_ciInf hu hbdd
  have heq : (⨅ k, u k) = L :=
    tendsto_nhds_unique (htend_inf.comp hφ.tendsto_atTop) hsub
  exact ⟨hge, heq ▸ htend_inf⟩

/-- **Theorem 2.6 (`thm:global_convergence`)**: Let `E` be a complete proper normed space (such as
`ℝ^d`) and let `{x k}` be a bounded gradient-like descent sequence for minimizing a functional
`F : E → EReal` satisfying the Kurdyka–Łojasiewicz property (`IsSubdiffKLFun F`). Then `{x k}`
has finite length (`Summable (fun k ↦ ‖x (k + 1) - x k‖)`) and converges to a critical point
`xStar ∈ critSet F`, with `(F (x k)).toReal` decreasing to `(F xStar).toReal`. -/
theorem global_convergence_of_gradientLikeDescentSeq [CompleteSpace E] [ProperSpace E]
    {F : E → EReal} (hkl_fun : IsSubdiffKLFun F)
    {x : ℕ → E} (hbdd : Bornology.IsBounded (range x))
    (hgd : IsGradientLikeDescentSeq F x) :
    Summable (fun k : ℕ ↦ ‖x (k + 1) - x k‖) ∧
      ∃ xStar ∈ critSet F, Tendsto x atTop (𝓝 xStar) ∧
        Antitone (fun k ↦ (F (x k)).toReal) ∧
        (∀ k : ℕ, (F xStar).toReal ≤ (F (x k)).toReal) ∧
        Tendsto (fun k ↦ (F (x k)).toReal) atTop (𝓝 (F xStar).toReal) := by
  rcases hgd with ⟨⟨ρ₁, hρ₁, hc1⟩, ⟨ρ₂, hρ₂, hc2⟩, hc3⟩
  choose w hw_mem hw_norm using hc2
  let d : ℕ → ℝ := fun k ↦ ‖x (k + 1) - x k‖
  have hF_anti : Antitone (fun k ↦ (F (x k)).toReal) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hstep := (hc1 k).2.2
    have hsq : 0 ≤ ρ₁ * d k ^ 2 := mul_nonneg hρ₁.le (sq_nonneg _)
    linarith
  have hcomp_cl : IsCompact (closure (range x)) := hbdd.isCompact_closure
  obtain ⟨xStar, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_cl.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
  rcases hc3 φ xStar hφ_mono hφ_lim with ⟨hxStar_bot, hxStar_top, hF_subseq⟩
  obtain ⟨hge, hF_tend⟩ := antitone_tendsto_of_subseq hF_anti hφ_mono hF_subseq
  have hsq_summ : Summable (fun k ↦ d k ^ 2) := by
    refine summable_of_sum_range_le (c := ((F (x 0)).toReal - (F xStar).toReal) / ρ₁)
      (fun k ↦ sq_nonneg _) fun N ↦ ?_
    calc ∑ k ∈ Finset.range N, d k ^ 2
        ≤ ((F (x 0)).toReal - (F (x N)).toReal) / ρ₁ := sum_sq_step_le_of_c1 hρ₁ hc1 N
      _ ≤ ((F (x 0)).toReal - (F xStar).toReal) / ρ₁ :=
          div_le_div_of_nonneg_right (sub_le_sub_left (hge N) _) hρ₁.le
  have hd_tend0 : Tendsto d atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun k ↦ d k ^ 2) atTop (𝓝 0) := hsq_summ.tendsto_atTop_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hsq0.sqrt) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    rw [Real.sqrt_sq (norm_nonneg _)]
  have hcrit : xStar ∈ critSet F := by
    rw [mem_critSet_iff]
    refine mem_limitingSubdiff_of_tendsto hxStar_bot hxStar_top (fun m ↦ hw_mem (φ m)) ?_ ?_ ?_
    · have hd_sub : Tendsto (fun m ↦ x (φ m + 1) - x (φ m)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact hd_tend0.comp hφ_mono.tendsto_atTop
      simpa using hφ_lim.add hd_sub
    · exact hF_tend.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have hmul_lim : Tendsto (fun m ↦ ρ₂ * d (φ m)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := ρ₂)).mul (hd_tend0.comp hφ_mono.tendsto_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hmul_lim (fun _ ↦ norm_nonneg _) (fun m ↦ hw_norm (φ m))
  obtain ⟨_, _, U, hU, η, ψ, hkl⟩ := hkl_fun xStar ⟨(0 : E →L[ℝ] ℝ), hcrit⟩
  obtain ⟨r, hr_pos, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  let E_val : ℕ → ℝ := fun k ↦ (F (x k)).toReal - (F xStar).toReal
  have hE_tend0 : Tendsto E_val atTop (𝓝 0) := by
    simpa [E_val] using hF_tend.sub_const (F xStar).toReal
  have hψ_tend0 : Tendsto (fun k ↦ ψ (E_val k)) atTop (𝓝 0) := by
    have hcont0 : ContinuousWithinAt ψ (Ico 0 η) 0 :=
      hkl.1.continuousOn 0 ⟨le_rfl, hkl.1.eta_pos⟩
    rw [← hkl.1.map_zero]
    refine hcont0.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hE_tend0, ?_⟩)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hE_tend0 (Iio_mem_nhds hkl.1.eta_pos))
    exact eventually_atTop.2 ⟨N₀, fun k hk ↦ ⟨sub_nonneg.2 (hge k), hN₀ k hk⟩⟩
  have hsmall_ev : ∀ᶠ k in atTop,
      E_val k < η ∧ 2 * d k + (ρ₂ / ρ₁) * ψ (E_val k) < r / 2 := by
    have h1 : ∀ᶠ k in atTop, E_val k < η := hE_tend0 (Iio_mem_nhds hkl.1.eta_pos)
    have h2_lim : Tendsto (fun k ↦ 2 * d k + (ρ₂ / ρ₁) * ψ (E_val k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hd_tend0).add (tendsto_const_nhds.mul hψ_tend0)
    have h2 : ∀ᶠ k in atTop, 2 * d k + (ρ₂ / ρ₁) * ψ (E_val k) < r / 2 :=
      h2_lim (Iio_mem_nhds (half_pos hr_pos))
    exact h1.and h2
  have hclose_freq : ∃ᶠ k in atTop, ‖x k - xStar‖ < r / 2 := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hφ_lim (Metric.ball_mem_nhds xStar (half_pos hr_pos)))
    refine ⟨φ (max N m), le_trans (le_max_left N m) (hφ_mono.id_le _), ?_⟩
    have hball : (x ∘ φ) (max N m) ∈ Metric.ball xStar (r / 2) :=
      hm (max N m) (le_max_right N m)
    rw [Function.comp_apply, Metric.mem_ball, dist_eq_norm] at hball
    exact hball
  obtain ⟨k₀, hclose, hE_lt, hsmall⟩ := (hclose_freq.and_eventually hsmall_ev).exists
  have hinit : ‖x k₀ - xStar‖ + 2 * d k₀ + (ρ₂ / ρ₁) * ψ (E_val k₀) < r := by linarith
  have hind := kl_inductive_step_bound hρ₁ hρ₂ hkl hc1 hw_mem hw_norm hge hrU hE_lt hinit
  have hd_tail_summ : Summable (fun j : ℕ ↦ d (k₀ + j)) := by
    refine summable_of_sum_range_le (c := 2 * d k₀ + (ρ₂ / ρ₁) * ψ (E_val k₀))
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have h2 := (hind n).2
    have hψ_nn : 0 ≤ (ρ₂ / ρ₁) * ψ (E_val (k₀ + n)) :=
      mul_nonneg (div_pos hρ₂ hρ₁).le
        (hkl.1.nonneg ⟨sub_nonneg.2 (hge (k₀ + n)),
          (sub_le_sub_right (hF_anti (Nat.le_add_right k₀ n)) _).trans_lt hE_lt⟩)
    dsimp only [d, E_val] at h2 hψ_nn ⊢
    linarith
  have hd_summ : Summable d :=
    (summable_nat_add_iff k₀).1 (hd_tail_summ.congr fun j ↦ by simp [Nat.add_comm])
  have hx_cauchy : CauchySeq x :=
    cauchySeq_of_summable_dist (hd_summ.congr fun k ↦ by rw [dist_eq_norm, norm_sub_rev])
  obtain ⟨xLim, hxLim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have heq_lim : xLim = xStar :=
    tendsto_nhds_unique (hxLim.comp hφ_mono.tendsto_atTop) hφ_lim
  rw [heq_lim] at hxLim
  exact ⟨hd_summ, xStar, hcrit, hxLim, hF_anti, hge, hF_tend⟩

/-- **Theorem 2.7 (`thm:convergence_rate`)**: Let `E` be a real normed space and let `{x k}` be a
gradient-like descent sequence for minimizing `F : E → EReal` converging to `xBar`. Suppose `F`
satisfies the KL property around the limit `xBar` with power desingularizing function
`φ(s) = c * s ^ (1 - θ)` (`c > 0`, `θ ∈ [0, 1)`). Then:
1. If `θ = 0`, `{x k}` converges in finitely many steps (`∃ k₀, ∀ k ≥ k₀, x k = xBar`);
2. If `θ ∈ (0, 1 / 2]`, `{x k}` converges R-linearly to `xBar`;
3. If `θ ∈ (1 / 2, 1)`, there exist `ω > 0` and `k₀ : ℕ` such that
   `‖x k - xBar‖ ≤ ω * (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))` for all `k ≥ k₀`. -/
theorem convergence_rate_of_gradientLikeDescentSeq
    {F : E → EReal} {x : ℕ → E} {xBar : E} {c θ : ℝ}
    (hc : 0 < c) (hθ : θ ∈ Set.Ico 0 1)
    (hx_lim : Tendsto x atTop (𝓝 xBar))
    (hgd : IsGradientLikeDescentSeq F x)
    (hkl_pow : ∃ U ∈ 𝓝 xBar, ∃ η > (0 : ℝ),
      SatisfiesSubdiffKLOn F U (F xBar).toReal η (fun s ↦ c * s ^ (1 - θ))) :
    (θ = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, x k = xBar) ∧
    (θ ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo x xBar) ∧
    (θ ∈ Set.Ioo (1 / 2) 1 →
      ∃ ω > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
        ‖x k - xBar‖ ≤ ω * (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  rcases hgd with ⟨⟨ρ₁, hρ₁, hc1⟩, ⟨ρ₂, hρ₂, hc2⟩, hc3⟩
  rcases hkl_pow with ⟨U, hU, η, _, hkl⟩
  choose w hw_mem hw_norm using hc2
  obtain ⟨r, hr_pos, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  rcases hc3 id xBar strictMono_id (by simpa using hx_lim) with ⟨hxBar_bot, hxBar_top, hF_lim⟩
  let d : ℕ → ℝ := fun k ↦ ‖x (k + 1) - x k‖
  let E_val : ℕ → ℝ := fun k ↦ (F (x k)).toReal - (F xBar).toReal
  let ψ : ℝ → ℝ := fun s ↦ c * s ^ (1 - θ)
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hF_anti : Antitone (fun k ↦ (F (x k)).toReal) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hstep := (hc1 k).2.2
    have hsq : 0 ≤ ρ₁ * d k ^ 2 := mul_nonneg hρ₁.le (sq_nonneg _)
    linarith
  have hge : ∀ k : ℕ, (F xBar).toReal ≤ (F (x k)).toReal := fun k ↦
    le_of_tendsto hF_lim (eventually_atTop.2 ⟨k, fun _ hm ↦ hF_anti hm⟩)
  have hE_nn : ∀ k : ℕ, 0 ≤ E_val k := fun k ↦ sub_nonneg.2 (hge k)
  have hE_anti : Antitone E_val := fun _ _ hmn ↦ sub_le_sub_right (hF_anti hmn) _
  have hE_lim : Tendsto E_val atTop (𝓝 0) := by
    simpa [E_val] using hF_lim.sub_const (F xBar).toReal
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := hx_lim.comp (tendsto_add_atTop_nat 1)
    simpa [d] using (h1.sub hx_lim).norm
  have hψ_lim : Tendsto (fun k ↦ ψ (E_val k)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k ↦ E_val k ^ (1 - θ)) atTop (𝓝 ((0 : ℝ) ^ (1 - θ))) :=
      (Real.continuous_rpow_const h1θ.le).continuousAt.tendsto.comp hE_lim
    rw [Real.zero_rpow h1θ.ne'] at hpow
    simpa [ψ] using hpow.const_mul c
  have hsmall_ev : ∀ᶠ k in atTop,
      E_val k < η ∧
        ‖x k - xBar‖ + 2 * d k + (ρ₂ / ρ₁) * ψ (E_val k) < r ∧
        x (k + 1) ∈ U := by
    have h1 : ∀ᶠ k in atTop, E_val k < η := hE_lim (Iio_mem_nhds hkl.1.eta_pos)
    have hlim_sum : Tendsto (fun k ↦ ‖x k - xBar‖ + 2 * d k + (ρ₂ / ρ₁) * ψ (E_val k))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ ‖x k - xBar‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 hx_lim
      simpa using (h0.add (tendsto_const_nhds.mul hd_lim)).add (tendsto_const_nhds.mul hψ_lim)
    have h2 : ∀ᶠ k in atTop, ‖x k - xBar‖ + 2 * d k + (ρ₂ / ρ₁) * ψ (E_val k) < r :=
      hlim_sum (Iio_mem_nhds hr_pos)
    have h3 : ∀ᶠ k in atTop, x (k + 1) ∈ U := (hx_lim.comp (tendsto_add_atTop_nat 1)) hU
    exact h1.and (h2.and h3)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hsmall_ev
  have hind := kl_inductive_step_bound hρ₁ hρ₂ hkl hc1 hw_mem hw_norm hge hrU
    (hN₀ N₀ le_rfl).1 (hN₀ N₀ le_rfl).2.1
  have hd_tail_summ : Summable (fun j : ℕ ↦ d (N₀ + j)) := by
    refine summable_of_sum_range_le (c := 2 * d N₀ + (ρ₂ / ρ₁) * ψ (E_val N₀))
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have h2 := (hind n).2
    have hψ_nn : 0 ≤ (ρ₂ / ρ₁) * ψ (E_val (N₀ + n)) :=
      mul_nonneg (div_pos hρ₂ hρ₁).le
        (mul_nonneg hc.le (Real.rpow_nonneg (hE_nn (N₀ + n)) (1 - θ)))
    dsimp only [d, E_val, ψ] at h2 hψ_nn ⊢
    linarith
  have hd_summ : Summable d :=
    (summable_nat_add_iff N₀).1 (hd_tail_summ.congr fun j ↦ by simp [Nat.add_comm])
  let S : ℕ → ℝ := fun k ↦ ∑' j : ℕ, d (k + j)
  have hS_summ : ∀ k : ℕ, Summable (fun j : ℕ ↦ d (k + j)) := fun k ↦
    hd_summ.comp_injective (add_right_injective k)
  have hS_nn : ∀ k : ℕ, 0 ≤ S k := fun k ↦ tsum_nonneg fun _ ↦ norm_nonneg _
  have hS_step_eq : ∀ k : ℕ, S k = d k + S (k + 1) := fun k ↦ by
    simpa [S, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (hS_summ k).tsum_eq_zero_add
  have hS_anti : Antitone S := antitone_nat_of_succ_le fun k ↦ by
    have hd0 : 0 ≤ d k := norm_nonneg _
    linarith [hS_step_eq k]
  have hS_lim : Tendsto S atTop (𝓝 0) := by
    have hS_eq : S = fun k ↦ (∑' j : ℕ, d j) - ∑ j ∈ Finset.range k, d j := by
      ext k
      have hsplit := hd_summ.sum_add_tsum_nat_add k
      have hcomm : (∑' j : ℕ, d (j + k)) = S k := by
        dsimp [S]; congr 1 with j; rw [Nat.add_comm]
      linarith
    rw [hS_eq]
    simpa using (tendsto_const_nhds (x := ∑' j : ℕ, d j)).sub hd_summ.tendsto_sum_tsum_nat
  have hnorm_le_S : ∀ k : ℕ, ‖x k - xBar‖ ≤ S k := by
    intro k
    have hlim_sub : Tendsto (fun M ↦ ‖x k - x (k + M)‖) atTop (𝓝 ‖x k - xBar‖) := by
      have h1 : Tendsto (fun M ↦ x (k + M)) atTop (𝓝 xBar) :=
        (hx_lim.comp (tendsto_add_atTop_nat k)).congr fun M ↦ by simp [Nat.add_comm]
      exact (tendsto_const_nhds.sub h1).norm
    refine le_of_tendsto' hlim_sub fun M ↦ ?_
    have htri : ‖x k - x (k + M)‖ ≤ ∑ j ∈ Finset.range M, d (k + j) := by
      induction M with
      | zero => simp
      | succ M ihM =>
        rw [Finset.sum_range_succ, ← Nat.add_assoc]
        have htri1 : ‖x k - x (k + M + 1)‖ ≤ ‖x k - x (k + M)‖ + d (k + M) := by
          have heq : x k - x (k + M + 1) = (x k - x (k + M)) + (x (k + M) - x (k + M + 1)) := by
            abel
          rw [heq]
          exact (norm_add_le _ _).trans
            (by dsimp [d]; rw [norm_sub_rev (x (k + M)) (x (k + M + 1))])
        linarith
    exact htri.trans ((hS_summ k).sum_le_tsum (Finset.range M) fun _ _ ↦ norm_nonneg _)
  have htwo_step : ∀ k ≥ N₀,
      2 * d (k + 1) ≤ d k + (ρ₂ / ρ₁) * (ψ (E_val (k + 1)) - ψ (E_val (k + 2))) := fun k hk ↦
    kl_two_step_descent hρ₁ hρ₂ hkl hc1 hw_mem hw_norm hge (hN₀ k hk).2.2 (hN₀ (k + 1) (by omega)).1
  have hS_bound : ∀ k ≥ N₀, S (k + 1) ≤ (S k - S (k + 1)) + (ρ₂ / ρ₁) * ψ (E_val (k + 1)) := by
    intro k hk
    have hsum_lim : Tendsto (fun M ↦ 2 * ∑ j ∈ Finset.range M, d (k + 1 + j)) atTop
        (𝓝 (2 * S (k + 1))) :=
      (tendsto_const_nhds.mul (hS_summ (k + 1)).tendsto_sum_tsum_nat)
    have hrhs_lim : Tendsto (fun M ↦ ∑ j ∈ Finset.range M, d (k + j) +
        (ρ₂ / ρ₁) * ψ (E_val (k + 1))) atTop (𝓝 (S k + (ρ₂ / ρ₁) * ψ (E_val (k + 1)))) :=
      (hS_summ k).tendsto_sum_tsum_nat.add tendsto_const_nhds
    have hψ_nn : ∀ M : ℕ, 0 ≤ (ρ₂ / ρ₁) * ψ (E_val (k + M + 1)) := fun M ↦
      mul_nonneg (div_pos hρ₂ hρ₁).le
        (mul_nonneg hc.le (Real.rpow_nonneg (hE_nn (k + M + 1)) (1 - θ)))
    have hle_sum : 2 * S (k + 1) ≤ S k + (ρ₂ / ρ₁) * ψ (E_val (k + 1)) := by
      refine le_of_tendsto_of_tendsto' hsum_lim hrhs_lim fun M ↦ ?_
      have htele : 2 * ∑ j ∈ Finset.range M, d (k + 1 + j) ≤
          ∑ j ∈ Finset.range M, d (k + j) +
            (ρ₂ / ρ₁) * (ψ (E_val (k + 1)) - ψ (E_val (k + M + 1))) := by
        induction M with
        | zero => simp
        | succ M ihM =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hs := htwo_step (k + M) (by omega)
          have h_id1 : k + 1 + M = k + M + 1 := by omega
          have h_id2 : k + (M + 1) + 1 = k + M + 2 := by omega
          rw [h_id1, h_id2]
          linarith
      have hψM := hψ_nn M
      linarith
    linarith [hS_step_eq k]
  have hkl_tail : ∀ k ≥ N₀, 0 < E_val (k + 1) →
      1 ≤ c * (1 - θ) * E_val (k + 1) ^ (-θ) * (ρ₂ * (S k - S (k + 1))) := by
    intro k hk hE1_pos
    have hE1_lt : E_val (k + 1) < η := (hN₀ (k + 1) (by omega)).1
    have hφ_mem : (F (x (k + 1))).toReal ∈ Set.Ioo (F xBar).toReal ((F xBar).toReal + η) :=
      ⟨by dsimp only [E_val] at hE1_pos; linarith, by dsimp only [E_val] at hE1_lt; linarith⟩
    have hkl_k := hkl.2 (x (k + 1)) (hN₀ k hk).2.2 (hc1 (k + 1)).1 (hc1 (k + 1)).2.1
      hφ_mem (w k) (hw_mem k)
    rw [show (F (x (k + 1))).toReal - (F xBar).toReal = E_val (k + 1) from rfl] at hkl_k
    have hderiv_eq : deriv ψ (E_val (k + 1)) = c * (1 - θ) * E_val (k + 1) ^ (-θ) := by
      have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ (1 - θ))
          (c * ((1 - θ) * E_val (k + 1) ^ (1 - θ - 1))) (E_val (k + 1)) :=
        (Real.hasDerivAt_rpow_const (x := E_val (k + 1)) (p := 1 - θ)
          (Or.inl hE1_pos.ne')).const_mul c
      have heq : c * ((1 - θ) * E_val (k + 1) ^ (1 - θ - 1)) =
          c * (1 - θ) * E_val (k + 1) ^ (-θ) := by
        rw [mul_assoc, show (1 - θ - 1 : ℝ) = -θ by ring]
      rw [heq] at hd
      exact hd.deriv
    rw [hderiv_eq] at hkl_k
    have hcoeff_nn : 0 ≤ c * (1 - θ) * E_val (k + 1) ^ (-θ) :=
      mul_nonneg (mul_nonneg hc.le h1θ.le) (Real.rpow_nonneg hE1_pos.le (-θ))
    have hw_S : ‖w k‖ ≤ ρ₂ * (S k - S (k + 1)) := by
      have heq : d k = S k - S (k + 1) := by linarith [hS_step_eq k]
      rw [← heq]
      exact hw_norm k
    exact hkl_k.trans (mul_le_mul_of_nonneg_left hw_S hcoeff_nn)
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hfin := Optimization.exists_forall_eq_zero_of_pos_imp_const_le_sub_succ
      (E := fun k ↦ E_val (k + 1)) (Δ := S) (c := (c * ρ₂)⁻¹) (N := N₀)
      (inv_pos.2 (mul_pos hc hρ₂))
      (fun k _ ↦ hE_nn (k + 1))
      (fun k _ ↦ hE_anti (Nat.le_succ (k + 1)))
      (fun k _ ↦ hS_nn k)
      fun k hk hpos ↦ by
        have h1 := hkl_tail k hk hpos
        simp only [sub_zero, neg_zero, Real.rpow_zero, mul_one] at h1
        rw [inv_le_iff_one_le_mul₀' (mul_pos hc hρ₂)]
        linarith
    obtain ⟨k₁, _, hk₁⟩ := hfin
    refine ⟨k₁ + 1, fun k hk ↦ ?_⟩
    have hconst : ∀ m : ℕ, x (k₁ + 1 + m) = x (k₁ + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hE0_1 : E_val (k₁ + m + 1) = 0 := hk₁ (k₁ + m) (Nat.le_add_right k₁ m)
        have hE0_2 : E_val (k₁ + m + 2) = 0 := hk₁ (k₁ + m + 1) (by omega)
        have hc_step := (hc1 (k₁ + m + 1)).2.2
        have hdiff0 : (F (x (k₁ + m + 1))).toReal - (F (x (k₁ + m + 2))).toReal = 0 := by
          dsimp only [E_val] at hE0_1 hE0_2
          linarith
        have hd0 : ‖x (k₁ + m + 1 + 1) - x (k₁ + 1 + m)‖ = 0 := by
          rw [show k₁ + 1 + m = k₁ + m + 1 by omega]
          have hsq0 : d (k₁ + m + 1) ^ 2 = 0 := by nlinarith [sq_nonneg (d (k₁ + m + 1))]
          exact sq_eq_zero_iff.1 hsq0
        have heq_step : x (k₁ + 1 + (m + 1)) = x (k₁ + 1 + m) := by
          rw [show k₁ + 1 + (m + 1) = k₁ + m + 1 + 1 by omega]
          exact sub_eq_zero.1 (norm_eq_zero.1 hd0)
        rw [heq_step, ihm]
    have hx_eq_lim : xBar = x (k₁ + 1) := by
      have hlim1 : Tendsto (fun m ↦ x (k₁ + 1 + m)) atTop (𝓝 xBar) :=
        (hx_lim.comp (tendsto_add_atTop_nat (k₁ + 1))).congr fun m ↦ by simp [Nat.add_comm]
      have hlim2 : Tendsto (fun _ : ℕ ↦ x (k₁ + 1)) atTop (𝓝 (x (k₁ + 1))) := tendsto_const_nhds
      rw [funext hconst] at hlim1
      exact tendsto_nhds_unique hlim1 hlim2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [hconst m, hx_eq_lim]
  · intro hθ_ioc
    have hθ_pos : 0 < θ := hθ_ioc.1
    have hθ_half : θ ≤ 1 / 2 := hθ_ioc.2
    let C₁ : ℝ := c * (1 - θ) * ρ₂
    have hC₁_pos : 0 < C₁ := by positivity
    let C : ℝ := 1 + (ρ₂ / ρ₁) * c * C₁
    have hC_pos : 0 < C := by positivity
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      ((by simpa using (tendsto_const_nhds (x := C₁)).mul hd_lim :
        Tendsto (fun k ↦ C₁ * d k) atTop (𝓝 0)) (Iic_mem_nhds zero_lt_one))
    let M₀ : ℕ := max N₀ N₁
    have hS_rlin : Optimization.ConvergesRLinearlyTo S 0 := by
      refine Optimization.convergesRLinearlyTo_of_rpow_le_sub_succ_Ioc
        (α := 1) (C := C + 1) (N := M₀) ⟨zero_lt_one, le_rfl⟩ (by positivity)
        (fun k _ ↦ hS_nn k) (fun k _ ↦ hS_anti (Nat.le_succ k)) hS_lim
        fun k hk _ ↦ ?_
      rw [Real.rpow_one]
      have hkN₀ : N₀ ≤ k := (le_max_left N₀ N₁).trans hk
      have hkN₁ : N₁ ≤ k := (le_max_right N₀ N₁).trans hk
      have hψ_le : ψ (E_val (k + 1)) ≤ c * C₁ * (S k - S (k + 1)) := by
        rcases eq_or_lt_of_le (hE_nn (k + 1)) with hE0 | hE_pos
        · have h0 : ψ (E_val (k + 1)) = 0 := by simp [ψ, ← hE0, Real.zero_rpow h1θ.ne']
          rw [h0]
          exact mul_nonneg (by positivity) (sub_nonneg.2 (hS_anti (Nat.le_succ k)))
        · have h1 := hkl_tail k hkN₀ hE_pos
          have hEθ : E_val (k + 1) ^ θ ≤ C₁ * (S k - S (k + 1)) := by
            have hmul : E_val (k + 1) ^ θ ≤
                E_val (k + 1) ^ θ *
                  (c * (1 - θ) * E_val (k + 1) ^ (-θ) * (ρ₂ * (S k - S (k + 1)))) :=
              le_mul_of_one_le_right (Real.rpow_nonneg hE_pos.le θ) h1
            have hcancel : E_val (k + 1) ^ θ *
                (c * (1 - θ) * E_val (k + 1) ^ (-θ) * (ρ₂ * (S k - S (k + 1)))) =
                C₁ * (S k - S (k + 1)) := by
              calc E_val (k + 1) ^ θ *
                    (c * (1 - θ) * E_val (k + 1) ^ (-θ) * (ρ₂ * (S k - S (k + 1))))
                  = C₁ * ((E_val (k + 1) ^ θ * E_val (k + 1) ^ (-θ)) * (S k - S (k + 1))) := by
                    dsimp [C₁]; ring
                _ = C₁ * (1 * (S k - S (k + 1))) := by
                    rw [← Real.rpow_add hE_pos, add_neg_cancel, Real.rpow_zero]
                _ = C₁ * (S k - S (k + 1)) := by rw [one_mul]
            rwa [hcancel] at hmul
          have hexp_pos : 0 < (1 - θ) / θ := div_pos h1θ hθ_pos
          have hexp_ge1 : 1 ≤ (1 - θ) / θ := by
            rw [le_div_iff₀ hθ_pos]
            linarith
          have hE1θ : E_val (k + 1) ^ (1 - θ) ≤ (C₁ * (S k - S (k + 1))) ^ ((1 - θ) / θ) := by
            calc E_val (k + 1) ^ (1 - θ)
                = (E_val (k + 1) ^ θ) ^ ((1 - θ) / θ) := by
                  rw [← Real.rpow_mul hE_pos.le, mul_div_cancel₀ _ hθ_pos.ne']
              _ ≤ (C₁ * (S k - S (k + 1))) ^ ((1 - θ) / θ) :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hE_pos.le θ) hEθ hexp_pos.le
          have hprod_le1 : C₁ * (S k - S (k + 1)) ≤ 1 := by
            have heq : S k - S (k + 1) = d k := by linarith [hS_step_eq k]
            rw [heq]
            exact hN₁ k hkN₁
          have hprod_nn : 0 ≤ C₁ * (S k - S (k + 1)) :=
            mul_nonneg hC₁_pos.le (sub_nonneg.2 (hS_anti (Nat.le_succ k)))
          have hrpow_le :
              (C₁ * (S k - S (k + 1))) ^ ((1 - θ) / θ) ≤ C₁ * (S k - S (k + 1)) := by
            rcases eq_or_lt_of_le hprod_nn with h0 | hpos
            · rw [← h0, Real.zero_rpow hexp_pos.ne']
            · simpa [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_ge hpos hprod_le1 hexp_ge1
          dsimp [ψ]
          calc c * E_val (k + 1) ^ (1 - θ)
              ≤ c * (C₁ * (S k - S (k + 1))) ^ ((1 - θ) / θ) :=
                mul_le_mul_of_nonneg_left hE1θ hc.le
            _ ≤ c * (C₁ * (S k - S (k + 1))) :=
                mul_le_mul_of_nonneg_left hrpow_le hc.le
            _ = c * C₁ * (S k - S (k + 1)) := by ring
      have hS1 := hS_bound k hkN₀
      have hmul_ψ : (ρ₂ / ρ₁) * ψ (E_val (k + 1)) ≤
          (ρ₂ / ρ₁) * (c * C₁ * (S k - S (k + 1))) :=
        mul_le_mul_of_nonneg_left hψ_le (div_pos hρ₂ hρ₁).le
      have hSk1_le : S (k + 1) ≤ C * (S k - S (k + 1)) := by
        have hring : C * (S k - S (k + 1)) =
            (S k - S (k + 1)) + (ρ₂ / ρ₁) * (c * C₁ * (S k - S (k + 1))) := by
          dsimp [C]; ring
        linarith
      linarith
    rcases hS_rlin with ⟨μ, hμ, C₀, hC₀, k₀, hk₀⟩
    refine ⟨μ, hμ, C₀, hC₀, k₀, fun k hk ↦ ?_⟩
    have hSk := hk₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hS_nn k)] at hSk
    rw [dist_eq_norm]
    exact (hnorm_le_S k).trans hSk
  · intro hθ_ioo
    have hθ_pos : 0 < θ := by linarith [hθ_ioo.1]
    have h2θ : 0 < 2 * θ - 1 := by linarith [hθ_ioo.1]
    let α : ℝ := θ / (1 - θ)
    have hα_gt1 : 1 < α := by
      dsimp [α]
      rw [one_lt_div h1θ]
      linarith [hθ_ioo.1]
    let C₁ : ℝ := c * (1 - θ) * ρ₂
    have hC₁_pos : 0 < C₁ := by positivity
    let B : ℝ := 1 + (ρ₂ / ρ₁) * c * C₁ ^ ((1 - θ) / θ)
    have hB_pos : 0 < B := by positivity
    let C : ℝ := max 2 ((2 : ℝ) ^ α * B ^ α)
    have hC_pos : 0 < C := lt_of_lt_of_le two_pos (le_max_left _ _)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hd_lim (Iic_mem_nhds zero_lt_one))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hS_lim (Iic_mem_nhds zero_lt_one))
    let M₀ : ℕ := max N₀ (max N₁ N₂)
    have htail_poly := Optimization.rpow_tail_le_of_rpow_le_sub_succ_gt_one
      (Δ := S) (α := α) (C := C) (N := M₀)
      hα_gt1 hC_pos (fun k _ ↦ hS_nn k)
      (fun k _ ↦ hS_anti (Nat.le_succ k))
      fun k hk hSk_pos ↦ ?_
    · have hexp_eq : -(1 / (α - 1)) = -((1 - θ) / (2 * θ - 1)) := by
        dsimp [α]
        have hne1 : 1 - θ ≠ 0 := h1θ.ne'
        have hne2 : 2 * θ - 1 ≠ 0 := h2θ.ne'
        field_simp [hne1, hne2]
        ring
      let c₀ : ℝ := (α - 1) / (2 * C)
      have hc₀_pos : 0 < c₀ := div_pos (sub_pos.2 hα_gt1) (mul_pos two_pos hC_pos)
      refine ⟨c₀ ^ (-(1 / (α - 1))), Real.rpow_pos_of_pos hc₀_pos _,
        max (2 * M₀) 1, fun k hk ↦ ?_⟩
      calc ‖x k - xBar‖ ≤ S k := hnorm_le_S k
        _ ≤ c₀ ^ (-(1 / (α - 1))) * (k : ℝ) ^ (-(1 / (α - 1))) := htail_poly k hk
        _ = c₀ ^ (-(1 / (α - 1))) * (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1))) := by
            rw [hexp_eq]
    · have hkN₀ : N₀ ≤ k := (le_max_left _ _).trans hk
      have hkN₁ : N₁ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
      have hkN₂ : N₂ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
      have hdiff_nn : 0 ≤ S k - S (k + 1) := sub_nonneg.2 (hS_anti (Nat.le_succ k))
      have hdiff_le1 : S k - S (k + 1) ≤ 1 := by
        have heq : S k - S (k + 1) = d k := by linarith [hS_step_eq k]
        rw [heq]
        exact hN₁ k hkN₁
      have hinvα : 1 / α = (1 - θ) / θ := by
        dsimp [α]
        field_simp [h1θ.ne', hθ_pos.ne']
      have hinvα_pos : 0 < 1 / α := div_pos zero_lt_one (zero_lt_one.trans hα_gt1)
      have hinvα_le1 : 1 / α ≤ 1 := (div_le_one (zero_lt_one.trans hα_gt1)).2 hα_gt1.le
      have hdiff_le_rpow : S k - S (k + 1) ≤ (S k - S (k + 1)) ^ (1 / α) := by
        rcases eq_or_lt_of_le hdiff_nn with h0 | hpos
        · rw [← h0, Real.zero_rpow hinvα_pos.ne']
        · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hdiff_le1 hinvα_le1
      have hψ_le : ψ (E_val (k + 1)) ≤ c * C₁ ^ ((1 - θ) / θ) * (S k - S (k + 1)) ^ (1 / α) := by
        rcases eq_or_lt_of_le (hE_nn (k + 1)) with hE0 | hE_pos
        · have h0 : ψ (E_val (k + 1)) = 0 := by simp [ψ, ← hE0, Real.zero_rpow h1θ.ne']
          rw [h0]
          exact mul_nonneg (by positivity) (Real.rpow_nonneg hdiff_nn _)
        · have h1 := hkl_tail k hkN₀ hE_pos
          have hEθ : E_val (k + 1) ^ θ ≤ C₁ * (S k - S (k + 1)) := by
            have hmul : E_val (k + 1) ^ θ ≤
                E_val (k + 1) ^ θ *
                  (c * (1 - θ) * E_val (k + 1) ^ (-θ) * (ρ₂ * (S k - S (k + 1)))) :=
              le_mul_of_one_le_right (Real.rpow_nonneg hE_pos.le θ) h1
            have hcancel : E_val (k + 1) ^ θ *
                (c * (1 - θ) * E_val (k + 1) ^ (-θ) * (ρ₂ * (S k - S (k + 1)))) =
                C₁ * (S k - S (k + 1)) := by
              calc E_val (k + 1) ^ θ *
                    (c * (1 - θ) * E_val (k + 1) ^ (-θ) * (ρ₂ * (S k - S (k + 1))))
                  = C₁ * ((E_val (k + 1) ^ θ * E_val (k + 1) ^ (-θ)) * (S k - S (k + 1))) := by
                    dsimp [C₁]; ring
                _ = C₁ * (1 * (S k - S (k + 1))) := by
                    rw [← Real.rpow_add hE_pos, add_neg_cancel, Real.rpow_zero]
                _ = C₁ * (S k - S (k + 1)) := by rw [one_mul]
            rwa [hcancel] at hmul
          have hE1θ : E_val (k + 1) ^ (1 - θ) ≤ (C₁ * (S k - S (k + 1))) ^ (1 / α) := by
            rw [hinvα]
            calc E_val (k + 1) ^ (1 - θ)
                = (E_val (k + 1) ^ θ) ^ ((1 - θ) / θ) := by
                  rw [← Real.rpow_mul hE_pos.le, mul_div_cancel₀ _ hθ_pos.ne']
              _ ≤ (C₁ * (S k - S (k + 1))) ^ ((1 - θ) / θ) :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hE_pos.le θ) hEθ (div_pos h1θ hθ_pos).le
          dsimp [ψ]
          calc c * E_val (k + 1) ^ (1 - θ)
              ≤ c * (C₁ * (S k - S (k + 1))) ^ (1 / α) :=
                mul_le_mul_of_nonneg_left hE1θ hc.le
            _ = c * (C₁ ^ ((1 - θ) / θ) * (S k - S (k + 1)) ^ (1 / α)) := by
                rw [Real.mul_rpow hC₁_pos.le hdiff_nn, hinvα]
            _ = c * C₁ ^ ((1 - θ) / θ) * (S k - S (k + 1)) ^ (1 / α) := by ring
      have hSk1_le : S (k + 1) ≤ B * (S k - S (k + 1)) ^ (1 / α) := by
        have hS1 := hS_bound k hkN₀
        have hrpow_nn : 0 ≤ (S k - S (k + 1)) ^ (1 / α) := Real.rpow_nonneg hdiff_nn _
        have hmul_le : (ρ₂ / ρ₁) * ψ (E_val (k + 1)) ≤
            (ρ₂ / ρ₁) * (c * C₁ ^ ((1 - θ) / θ) * (S k - S (k + 1)) ^ (1 / α)) :=
          mul_le_mul_of_nonneg_left hψ_le (div_pos hρ₂ hρ₁).le
        dsimp [B]
        linarith
      have hSk1_rpow : S (k + 1) ^ α ≤ B ^ α * (S k - S (k + 1)) := by
        calc S (k + 1) ^ α ≤ (B * (S k - S (k + 1)) ^ (1 / α)) ^ α :=
              Real.rpow_le_rpow (hS_nn (k + 1)) hSk1_le (zero_lt_one.trans hα_gt1).le
          _ = B ^ α * ((S k - S (k + 1)) ^ (1 / α)) ^ α := by
              rw [Real.mul_rpow hB_pos.le (Real.rpow_nonneg hdiff_nn _)]
          _ = B ^ α * (S k - S (k + 1)) := by
              rw [← Real.rpow_mul hdiff_nn, one_div_mul_cancel (zero_lt_one.trans hα_gt1).ne',
                Real.rpow_one]
      by_cases hhalf : 2 * S (k + 1) ≤ S k
      · have hSk_le1 : S k ≤ 1 := hN₂ k hkN₂
        have hSk_rpow : S k ^ α ≤ S k := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hSk_pos hSk_le1 hα_gt1.le
        have hSk_le_diff : S k ≤ 2 * (S k - S (k + 1)) := by linarith
        exact hSk_rpow.trans (hSk_le_diff.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hdiff_nn))
      · push Not at hhalf
        have hSk_rpow : S k ^ α ≤ (2 * S (k + 1)) ^ α :=
          Real.rpow_le_rpow hSk_pos.le hhalf.le (zero_lt_one.trans hα_gt1).le
        calc S k ^ α ≤ (2 * S (k + 1)) ^ α := hSk_rpow
          _ = (2 : ℝ) ^ α * S (k + 1) ^ α := Real.mul_rpow zero_le_two (hS_nn (k + 1))
          _ ≤ (2 : ℝ) ^ α * (B ^ α * (S k - S (k + 1))) :=
              mul_le_mul_of_nonneg_left hSk1_rpow (Real.rpow_nonneg zero_le_two α)
          _ = ((2 : ℝ) ^ α * B ^ α) * (S k - S (k + 1)) := by ring
          _ ≤ C * (S k - S (k + 1)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hdiff_nn

end GradientLikeDescent

/-! ### Global Convergence and Convergence Rate of GFW under KL (Section 3) -/

section GFWGlobalKL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Lemma 3.1 (`lemma:gfw_grad_descent`)**: Under Assumption 1.1 (`g : E → ℝ` `m`-strongly
convex with `m > 0` and differentiable with `L`-Lipschitz gradient on a nonempty compact set `X`),
any GFW sequence `{x k}` for maximizing `g` over `X` is a gradient-like descent sequence for
minimizing `F(x) = charIndicator X x + (-g x : EReal)` with constants `ρ₁ = m / 2` and `ρ₂ = L`. -/
theorem gfw_isGradientLikeDescentSeq {g : E → ℝ} {X : Set E} {m : ℝ} {L : NNReal}
    (hX : IsCompact X) (hm : 0 < m) (hg_sc : StrongConvexOn univ m g)
    (hg_diff : ∀ x : E, DifferentiableAt ℝ g x)
    (hg_lip : LipschitzWith L (gradient g))
    {x : ℕ → E} (hx : IsGFWSequence g X x) :
    IsGradientLikeDescentSeq (fun y ↦ charIndicator X y + (-g y : EReal)) x := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun y ↦ (hg_diff y).continuousAt
  refine ⟨⟨m / 2, half_pos hm, fun k ↦ ?_⟩,
    ⟨(L : ℝ) + 1, by positivity, fun k ↦ ?_⟩,
    fun φ xBar _ hφ_lim ↦ ?_⟩
  · have hmem_k : x k ∈ X := hx.mem k
    have hmem_k1 : x (k + 1) ∈ X := hx.mem (k + 1)
    have hFk : charIndicator X (x k) + (-g (x k) : EReal) = ((-g (x k) : ℝ) : EReal) := by
      simp [charIndicator_of_mem hmem_k]
    have hFk1 : charIndicator X (x (k + 1)) + (-g (x (k + 1)) : EReal) =
        ((-g (x (k + 1)) : ℝ) : EReal) := by
      simp [charIndicator_of_mem hmem_k1]
    dsimp only
    refine ⟨by rw [hFk]; exact EReal.coe_ne_bot _, by rw [hFk]; exact EReal.coe_ne_top _, ?_⟩
    rw [hFk, hFk1, EReal.toReal_coe, EReal.toReal_coe]
    have hconn := gfw_iterate_connection hX hg_sc (fun y _ ↦ hg_diff y) hx k
    linarith
  · let f : E → ℝ := fun y ↦ -g y
    have hf_diff : ∀ y : E, DifferentiableAt ℝ f y := fun y ↦ (hg_diff y).neg
    have hf_fderiv : ∀ y : E, fderiv ℝ f y = -InnerProductSpace.toDual ℝ E (gradient g y) :=
      fun y ↦ HasFDerivAt.fderiv ((hg_diff y).hasGradientAt.neg)
    have hf_cont : Continuous (fderiv ℝ f) := by
      rw [funext hf_fderiv]
      exact (InnerProductSpace.toDual ℝ E).continuous.comp hg_lip.continuous |>.neg
    have hmin : IsMinOn (fderiv ℝ f (x k)) X (x (k + 1)) := by
      intro y hy
      rw [hf_fderiv]
      simp only [neg_apply, InnerProductSpace.toDual_apply_apply, neg_le_neg_iff]
      exact hx.inner_grad_le k hy
    have hnorm_cone : -fderiv ℝ f (x k) ∈ limitingNormalCone X (x (k + 1)) :=
      frechetNormalCone_subset_limitingNormalCone
        (S := X) (x := x (k + 1))
        (neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt (hx.mem (k + 1))
          (hmin.isLocalMinOn) (fderiv ℝ f (x k)).hasFDerivAt)
    have hind_sub : -fderiv ℝ f (x k) ∈ limitingSubdiff (charIndicator X) (x (k + 1)) :=
      (mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone (hx.mem (k + 1))).2 hnorm_cone
    let w : E →L[ℝ] ℝ := fderiv ℝ f (x (k + 1)) - fderiv ℝ f (x k)
    have hw_sub : w ∈ limitingSubdiff (fun y ↦ charIndicator X y + (f y : EReal)) (x (k + 1)) := by
      rw [mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt (hf_diff (x (k + 1))).hasFDerivAt
        (Eventually.of_forall hf_diff) hf_cont.continuousAt]
      simpa [w] using hind_sub
    refine ⟨w, hw_sub, ?_⟩
    have hw_eq : w = -InnerProductSpace.toDual ℝ E (gradient g (x (k + 1)) - gradient g (x k)) := by
      dsimp only [w]
      rw [hf_fderiv, hf_fderiv, map_sub]
      abel
    rw [hw_eq, norm_neg, LinearIsometryEquiv.norm_map]
    have hlip := hg_lip.norm_sub_le (x (k + 1)) (x k)
    nlinarith [norm_nonneg (x (k + 1) - x k)]
  · have hxBar_mem : xBar ∈ X :=
      hX.isClosed.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hx.mem (φ k))
    have hFBar : charIndicator X xBar + (-g xBar : EReal) = ((-g xBar : ℝ) : EReal) := by
      simp [charIndicator_of_mem hxBar_mem]
    dsimp only
    refine ⟨by rw [hFBar]; exact EReal.coe_ne_bot _, by rw [hFBar]; exact EReal.coe_ne_top _, ?_⟩
    rw [hFBar, EReal.toReal_coe]
    have hseq_eq : (fun k ↦ (charIndicator X (x (φ k)) + (-g (x (φ k)) : EReal)).toReal) =
        fun k ↦ -g (x (φ k)) := by
      ext k
      simp [charIndicator_of_mem (hx.mem (φ k))]
    rw [hseq_eq]
    exact (hg_cont.neg.tendsto xBar).comp hφ_lim

/-- **Theorem 3.2 (`thm:global_convergence_gfw`) and Extreme-Hull Sharpening
(`\eqref{eq:set_of_critical_extreme}`)**: Under Assumption 1.1 on a proper inner product space `E`,
if `F(x) = charIndicator X x + (-g x : EReal)` satisfies the Kurdyka–Łojasiewicz property
(`IsSubdiffKLFun F`), then any GFW sequence `{x k}` for `g` on `X` has finite length
`Summable (fun k ↦ ‖x (k + 1) - x k‖)` and converges to a point `xStar ∈ X` belonging to both
`critSet F` and the sharpened convex-hull critical set
`critSet (fun y ↦ charIndicator (convexHull ℝ X) y + (-g y : EReal))`. -/
theorem gfw_global_convergence [ProperSpace E]
    {g : E → ℝ} {X : Set E} {m : ℝ} {L : NNReal}
    (hX : IsCompact X) (hm : 0 < m) (hg_sc : StrongConvexOn univ m g)
    (hg_diff : ∀ x : E, DifferentiableAt ℝ g x)
    (hg_lip : LipschitzWith L (gradient g))
    (hkl_fun : IsSubdiffKLFun (fun y ↦ charIndicator X y + (-g y : EReal)))
    {x : ℕ → E} (hx : IsGFWSequence g X x) :
    Summable (fun k : ℕ ↦ ‖x (k + 1) - x k‖) ∧
      ∃ xStar ∈ X, Tendsto x atTop (𝓝 xStar) ∧
        xStar ∈ critSet (fun y ↦ charIndicator X y + (-g y : EReal)) ∧
        xStar ∈ critSet (fun y ↦ charIndicator (convexHull ℝ X) y + (-g y : EReal)) := by
  have hbdd : Bornology.IsBounded (range x) :=
    hX.isBounded.subset (range_subset_iff.2 hx.mem)
  have hgd := gfw_isGradientLikeDescentSeq hX hm hg_sc hg_diff hg_lip hx
  obtain ⟨hsumm, xStar, hcrit, hx_lim, _, _, _⟩ :=
    global_convergence_of_gradientLikeDescentSeq hkl_fun hbdd hgd
  have hxStar_mem : xStar ∈ X :=
    hX.isClosed.mem_of_tendsto hx_lim (Eventually.of_forall hx.mem)
  have hx_hull : IsGFWSequence g (convexHull ℝ X) x :=
    (isGFWSequence_convexHull_iff hx.1).1 hx
  have hcrit_hull :
      xStar ∈ critSet (fun y ↦ charIndicator (convexHull ℝ X) y + (-g y : EReal)) := by
    let f : E → ℝ := fun y ↦ -g y
    have hf_diff : ∀ y : E, DifferentiableAt ℝ f y := fun y ↦ (hg_diff y).neg
    have hf_fderiv : ∀ y : E, fderiv ℝ f y = -InnerProductSpace.toDual ℝ E (gradient g y) :=
      fun y ↦ HasFDerivAt.fderiv ((hg_diff y).hasGradientAt.neg)
    have hf_cont : Continuous (fderiv ℝ f) := by
      rw [funext hf_fderiv]
      exact (InnerProductSpace.toDual ℝ E).continuous.comp hg_lip.continuous |>.neg
    have hstep_sub : ∀ k : ℕ,
        fderiv ℝ f (x (k + 1)) - fderiv ℝ f (x k) ∈
          limitingSubdiff (fun y ↦ charIndicator (convexHull ℝ X) y + (f y : EReal))
            (x (k + 1)) := by
      intro k
      have hmin : IsMinOn (fderiv ℝ f (x k)) (convexHull ℝ X) (x (k + 1)) := by
        intro y hy
        rw [hf_fderiv]
        simp only [neg_apply, InnerProductSpace.toDual_apply_apply, neg_le_neg_iff]
        exact hx_hull.inner_grad_le k hy
      have hnorm_cone : -fderiv ℝ f (x k) ∈ limitingNormalCone (convexHull ℝ X) (x (k + 1)) :=
        frechetNormalCone_subset_limitingNormalCone
          (S := convexHull ℝ X) (x := x (k + 1))
          (neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt (hx_hull.mem (k + 1))
            (hmin.isLocalMinOn) (fderiv ℝ f (x k)).hasFDerivAt)
      have hind_sub : -fderiv ℝ f (x k) ∈
          limitingSubdiff (charIndicator (convexHull ℝ X)) (x (k + 1)) :=
        (mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone
          (hx_hull.mem (k + 1))).2 hnorm_cone
      rw [mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt (hf_diff (x (k + 1))).hasFDerivAt
        (Eventually.of_forall hf_diff) hf_cont.continuousAt]
      simpa using hind_sub
    have hxStar_hull : xStar ∈ convexHull ℝ X := subset_convexHull ℝ X hxStar_mem
    have hFBar : charIndicator (convexHull ℝ X) xStar + (f xStar : EReal) =
        ((f xStar : ℝ) : EReal) := by
      simp [charIndicator_of_mem hxStar_hull]
    have hval_tend : Tendsto
        (fun k ↦ (charIndicator (convexHull ℝ X) (x (k + 1)) + (f (x (k + 1)) : EReal)).toReal)
        atTop (𝓝 (charIndicator (convexHull ℝ X) xStar + (f xStar : EReal)).toReal) := by
      rw [hFBar, EReal.toReal_coe]
      have hseq : (fun k ↦
          (charIndicator (convexHull ℝ X) (x (k + 1)) + (f (x (k + 1)) : EReal)).toReal) =
          fun k ↦ f (x (k + 1)) := by
        ext k; simp [charIndicator_of_mem (hx_hull.mem (k + 1))]
      rw [hseq]
      have hf_cont0 : Continuous f := continuous_iff_continuousAt.2 fun y ↦ (hf_diff y).continuousAt
      exact (hf_cont0.tendsto xStar).comp (hx_lim.comp (tendsto_add_atTop_nat 1))
    have hw_tend0 : Tendsto (fun k ↦ fderiv ℝ f (x (k + 1)) - fderiv ℝ f (x k)) atTop (𝓝 0) := by
      have h1 := (hf_cont.tendsto xStar).comp (hx_lim.comp (tendsto_add_atTop_nat 1))
      have h2 := (hf_cont.tendsto xStar).comp hx_lim
      simpa using h1.sub h2
    exact mem_limitingSubdiff_of_tendsto (by rw [hFBar]; exact EReal.coe_ne_bot _)
      (by rw [hFBar]; exact EReal.coe_ne_top _) hstep_sub
      (hx_lim.comp (tendsto_add_atTop_nat 1)) hval_tend hw_tend0
  exact ⟨hsumm, xStar, hxStar_mem, hx_lim, hcrit, hcrit_hull⟩

/-- **Theorem 3.3 (`thm:convergence_rate_gfw`)**: Under Assumption 1.1 on an inner product space
`E`, suppose `F(x) = charIndicator X x + (-g x : EReal)` satisfies the KL property around the
limit `xBar` of a GFW sequence `{x k}` with power desingularizer `φ(s) = c * s ^ (1 - θ)`
(`c > 0`, `θ ∈ [0, 1)`). Then:
1. If `θ = 0`, `{x k}` converges in finitely many steps;
2. If `θ ∈ (0, 1 / 2]`, `{x k}` converges R-linearly to `xBar`;
3. If `θ ∈ (1 / 2, 1)`, there exist `ω > 0` and `k₀ : ℕ` such that
   `‖x k - xBar‖ ≤ ω * (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))` for all `k ≥ k₀`. -/
theorem gfw_convergence_rate
    {g : E → ℝ} {X : Set E} {m : ℝ} {L : NNReal}
    (hX : IsCompact X) (hm : 0 < m) (hg_sc : StrongConvexOn univ m g)
    (hg_diff : ∀ x : E, DifferentiableAt ℝ g x)
    (hg_lip : LipschitzWith L (gradient g))
    {x : ℕ → E} (hx : IsGFWSequence g X x)
    {xBar : E} {c θ : ℝ} (hc : 0 < c) (hθ : θ ∈ Set.Ico 0 1)
    (hx_lim : Tendsto x atTop (𝓝 xBar))
    (hkl_pow : ∃ U ∈ 𝓝 xBar, ∃ η > (0 : ℝ),
      SatisfiesSubdiffKLOn (fun y ↦ charIndicator X y + (-g y : EReal)) U
        ((fun y ↦ charIndicator X y + (-g y : EReal)) xBar).toReal η
        (fun s ↦ c * s ^ (1 - θ))) :
    (θ = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, x k = xBar) ∧
    (θ ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo x xBar) ∧
    (θ ∈ Set.Ioo (1 / 2) 1 →
      ∃ ω > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
        ‖x k - xBar‖ ≤ ω * (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) :=
  convergence_rate_of_gradientLikeDescentSeq hc hθ hx_lim
    (gfw_isGradientLikeDescentSeq hX hm hg_sc hg_diff hg_lip hx) hkl_pow

end GFWGlobalKL

/-- Bridge from `TauCeti.lojasiewiczProfile c θ` (with `0 < c`, `θ ∈ [0, 1)`) to the un-branched
power desingularizing function `s ↦ (c / (1 - θ)) * s ^ (1 - θ)` on `[0, η)`. -/
theorem satisfiesSubdiffKLOn_pow_of_lojasiewiczProfile
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {U : Set E} {c_star η c θ : ℝ}
    (hc : 0 < c) (hθ : θ ∈ Set.Ico 0 1)
    (hkl : SatisfiesSubdiffKLOn φ U c_star η (TauCeti.lojasiewiczProfile c θ)) :
    SatisfiesSubdiffKLOn φ U c_star η (fun s ↦ (c / (1 - θ)) * s ^ (1 - θ)) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hderiv_eq : ∀ r : ℝ, 0 < r →
      deriv (fun s ↦ (c / (1 - θ)) * s ^ (1 - θ)) r = c * r ^ (-θ) := by
    intro r hr
    have hd : HasDerivAt (fun s ↦ (c / (1 - θ)) * s ^ (1 - θ)) (c * r ^ (-θ)) r := by
      convert ((Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl hr.ne')).const_mul
        (c / (1 - θ))) using 1
      have hne : 1 - θ ≠ 0 := h1θ.ne'
      have hexp : 1 - θ - 1 = -θ := by ring
      rw [hexp]
      field_simp [hne]
    exact hd.deriv
  refine ⟨⟨hkl.1.eta_pos, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [Real.zero_rpow h1θ.ne']
  · exact (continuous_const.mul (Real.continuous_rpow_const h1θ.le)).continuousOn
  · have heq : Set.EqOn (TauCeti.lojasiewiczProfile c θ)
        (fun s ↦ (c / (1 - θ)) * s ^ (1 - θ)) (Set.Ico 0 η) := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hpos
      · simp [TauCeti.lojasiewiczProfile_def, Real.zero_rpow h1θ.ne']
      · exact TauCeti.lojasiewiczProfile_of_pos hpos
    exact hkl.1.concaveOn.congr heq
  · intro r hr
    have hdiff_r := (Real.differentiableAt_rpow_const_of_ne (1 - θ) hr.1.ne').const_mul
      (c / (1 - θ))
    refine ⟨hdiff_r, ?_⟩
    rw [hderiv_eq r hr.1]
    exact mul_pos hc (Real.rpow_pos_of_pos hr.1 _)
  · intro x hx hxbot hxtop hyval ξ hξ
    have ht : 0 < (φ x).toReal - c_star := sub_pos.2 hyval.1
    have hbase := hkl.2 x hx hxbot hxtop hyval ξ hξ
    rw [TauCeti.deriv_lojasiewiczProfile hθ.2 ht] at hbase
    rw [hderiv_eq _ ht]
    exact hbase

end Papers.arxiv_2505_00221
