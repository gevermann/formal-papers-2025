module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ni Ding, Farhad Farokhi, Tao Guo, Yinfei
   Xu, Xiang Zhang, "$α$-leakage Interpretation of Rényi Capacity", arXiv:2510.06622 (v1),
   https://arxiv.org/abs/2510.06622v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06622.CapacityBA
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Generalized Blahut–Arimoto Alternating Maximization and Convergence

This module formalizes the generalized Blahut–Arimoto alternating maximization algorithm of
Section IV-C (eqs. (32)–(33)) of Ding, Farokhi, Guo, Xu, and Zhang,
*"$\alpha$-leakage Interpretation of Rényi Capacity"* (`arXiv:2510.06622v1`), and proves its
monotone convergence with an explicit $O(1/t)$ Lyapunov rate to Rényi capacity $C_\alpha(P_{Y|X})$
for every order $\alpha > 0$ (Arimoto 1976, Theorem 3) under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2510_06622.genBAInputIter`, `Papers.arxiv_2510_06622.genBADecisionIter`,
  `Papers.arxiv_2510_06622.genBAObj`: alternating maximization iterates $(P_X^{(t)},
  P_{\hat{X}|Y}^{(t)})$ and objective sequence
  $\tilde{D}_\alpha(P_{\hat{X}|Y=y}^{(t)} \| P_X^{(t)} \mid P_{Y|X} \otimes P_X^{(t)})$.
* `Papers.arxiv_2510_06622.genBAObj_eq_pmfSibsonMutualInfo`,
  `Papers.arxiv_2510_06622.genBAInputIter_ne_zero`,
  `Papers.arxiv_2510_06622.support_genBAInputIter`,
  `Papers.arxiv_2510_06622.genBAObj_le_mid_step`,
  `Papers.arxiv_2510_06622.mid_step_le_genBAObj_succ`,
  `Papers.arxiv_2510_06622.monotone_genBAObj`,
  `Papers.arxiv_2510_06622.genBAObj_le_renyiCapacity`: full-support invariance, alternating
  ascent, and monotonicity across all $\alpha \ge 0$.
* `Papers.arxiv_2510_06622.renyiCapacity_sub_genBAObj_le_of_pos`,
  `Papers.arxiv_2510_06622.tendsto_genBAObj_renyiCapacity`: explicit $O(1/t)$ KL-Lyapunov rate
  and monotone convergence to $C_\alpha(P_{Y|X})$ for all $\alpha > 0$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_06622

variable {X Y : Type*}

/-! ### Section IV-C: Generalized Blahut–Arimoto Alternating Maximization Definitions -/

/-- Channel input distribution iterate $P_X^{(t)}$ of the generalized Blahut–Arimoto alternating
maximization algorithm at order $\alpha$, initialized at `p₀ : PMF X`. -/
def genBAInputIter [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y)
    (p₀ : PMF X) : ℕ → PMF X
  | 0 => p₀
  | t + 1 => baInputStep α W (optDecisionPMF α (genBAInputIter α W p₀ t) W)

/-- Adversary estimation decision iterate $P_{\hat{X}|Y}^{(t)}$ maximizing
$\tilde{D}_\alpha(\cdot \| P_X^{(t)} \mid W \otimes P_X^{(t)})$ at step `t`. -/
def genBADecisionIter [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y)
    (p₀ : PMF X) (t : ℕ) : DiscreteChannel Y X :=
  optDecisionPMF α (genBAInputIter α W p₀ t) W

/-- Objective value $\tilde{D}_\alpha(P_{\hat{X}|Y}^{(t)} \| P_X^{(t)} \mid W \otimes P_X^{(t)})$
at iteration `t` of the generalized Blahut–Arimoto algorithm. -/
def genBAObj [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y)
    (p₀ : PMF X) (t : ℕ) : ℝ :=
  jointFMeanDiv α (genBAInputIter α W p₀ t) W (genBADecisionIter α W p₀ t)

/-- Initial iterate of `genBAInputIter`. -/
@[simp, grind =]
theorem genBAInputIter_zero [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ)
    (W : DiscreteChannel X Y) (p₀ : PMF X) :
    genBAInputIter α W p₀ 0 = p₀ := by rfl

/-- Step recurrence of `genBAInputIter`. -/
@[simp, grind =]
theorem genBAInputIter_succ [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ)
    (W : DiscreteChannel X Y) (p₀ : PMF X) (t : ℕ) :
    genBAInputIter α W p₀ (t + 1) = baInputStep α W (genBADecisionIter α W p₀ t) := by rfl

/-- Definitional unfolding of `genBADecisionIter`. -/
theorem genBADecisionIter_def [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ)
    (W : DiscreteChannel X Y) (p₀ : PMF X) (t : ℕ) :
    genBADecisionIter α W p₀ t = optDecisionPMF α (genBAInputIter α W p₀ t) W := by rfl

/-- Definitional unfolding of `genBAObj`. -/
theorem genBAObj_def [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ)
    (W : DiscreteChannel X Y) (p₀ : PMF X) (t : ℕ) :
    genBAObj α W p₀ t =
      jointFMeanDiv α (genBAInputIter α W p₀ t) W (genBADecisionIter α W p₀ t) := by rfl

/-! ### Support Invariance, Objective Identity, and Monotonicity ($\alpha \ge 0$) -/

/-- At every iteration `t`, the alternating maximization objective equals the Sibson mutual
information $I_\alpha^{\mathrm{S}}(P_X^{(t)}, W)$ for all $\alpha \ge 0$. -/
theorem genBAObj_eq_pmfSibsonMutualInfo [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ}
    (hα : 0 ≤ α) (W : DiscreteChannel X Y) (p₀ : PMF X) (t : ℕ) :
    genBAObj α W p₀ t = pmfSibsonMutualInfo α (genBAInputIter α W p₀ t) W := by
  rw [genBAObj_def, genBADecisionIter_def]
  exact jointFMeanDiv_optDecisionPMF hα _ W

private lemma channelOutputPMF_ne_zero_of_mul [Finite X] {p : PMF X} {W : DiscreteChannel X Y}
    {x : X} {y : Y} (hpx : p x ≠ 0) (hWxy : W x y ≠ 0) :
    channelOutputPMF p W y ≠ 0 := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [channelOutputPMF_apply_fintype]
  intro h0
  exact mul_ne_zero hpx hWxy ((Finset.sum_eq_zero_iff.1 h0) x (Finset.mem_univ x))

private lemma optDecisionPMF_ne_zero_of_fullSupport [Fintype X] (α : ℝ) {p : PMF X}
    (hp : ∀ x, p x ≠ 0) (W : DiscreteChannel X Y) {x : X} {y : Y} (hWxy : W x y ≠ 0) :
    optDecisionPMF α p W y x ≠ 0 := by
  have hy : channelOutputPMF p W y ≠ 0 := channelOutputPMF_ne_zero_of_mul (hp x) hWxy
  have hmem : x ∈ (optDecisionPMF α p W y).support := by
    rw [support_optDecisionPMF, PMF.mem_support_iff, posteriorPMF_apply_of_ne_zero hy]
    exact ENNReal.div_ne_zero.2 ⟨mul_ne_zero (hp x) hWxy, PMF.apply_ne_top _ y⟩
  exact (PMF.mem_support_iff _ _).1 hmem

/-- Full-support invariance of `genBAInputIter`: if `p₀` puts strictly positive mass on every
input symbol, then so does `genBAInputIter α W p₀ t` for every `t : ℕ`. -/
theorem genBAInputIter_ne_zero [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ)
    (W : DiscreteChannel X Y) (p₀ : PMF X) (hp₀ : ∀ x, p₀ x ≠ 0) (t : ℕ) (x : X) :
    genBAInputIter α W p₀ t x ≠ 0 := by
  induction t generalizing x with
  | zero => exact hp₀ x
  | succ t ih =>
    rw [genBAInputIter_succ, genBADecisionIter_def]
    exact baInputStep_ne_zero α W _
      (fun x' y' hW ↦ optDecisionPMF_ne_zero_of_fullSupport α ih W hW) x

/-- Support characterization `(genBAInputIter α W p₀ t).support = Set.univ` under full-support
initialization. -/
theorem support_genBAInputIter [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ)
    (W : DiscreteChannel X Y) (p₀ : PMF X) (hp₀ : ∀ x, p₀ x ≠ 0) (t : ℕ) :
    (genBAInputIter α W p₀ t).support = Set.univ := by
  ext x
  simp [PMF.mem_support_iff, genBAInputIter_ne_zero α W p₀ hp₀ t x]

/-- Every decision iterate `genBADecisionIter α W p₀ t` covers the support of the channel `W`
under full-support initialization. -/
theorem genBADecisionIter_ne_zero [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ)
    (W : DiscreteChannel X Y) (p₀ : PMF X) (hp₀ : ∀ x, p₀ x ≠ 0) (t : ℕ) (x : X) (y : Y)
    (hWxy : W x y ≠ 0) :
    genBADecisionIter α W p₀ t y x ≠ 0 := by
  rw [genBADecisionIter_def]
  exact optDecisionPMF_ne_zero_of_fullSupport α (genBAInputIter_ne_zero α W p₀ hp₀ t) W hWxy

/-- First half-step ascent: updating $P_X^{(t)}$ to $P_X^{(t+1)}$ at fixed decision
$P_{\hat{X}|Y}^{(t)}$ cannot decrease the joint $\tilde{f}$-mean objective. -/
theorem genBAObj_le_mid_step [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (W : DiscreteChannel X Y) (p₀ : PMF X) (hp₀ : ∀ x, p₀ x ≠ 0) (t : ℕ) :
    genBAObj α W p₀ t ≤
      jointFMeanDiv α (genBAInputIter α W p₀ (t + 1)) W (genBADecisionIter α W p₀ t) := by
  rw [genBAObj_def, genBAInputIter_succ]
  exact jointFMeanDiv_le_baInputStep hα _ W _ (genBADecisionIter_ne_zero α W p₀ hp₀ t)

/-- Exact log-partition evaluation of the intermediate step objective. -/
theorem mid_step_eq_log_baInputPartition [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ}
    (hα : 0 ≤ α) (W : DiscreteChannel X Y) (p₀ : PMF X) (hp₀ : ∀ x, p₀ x ≠ 0) (t : ℕ) :
    jointFMeanDiv α (genBAInputIter α W p₀ (t + 1)) W (genBADecisionIter α W p₀ t) =
      Real.log (baInputPartition α W (genBADecisionIter α W p₀ t)) := by
  rw [genBAInputIter_succ]
  exact jointFMeanDiv_baInputStep hα W _ (genBADecisionIter_ne_zero α W p₀ hp₀ t)

/-- Second half-step ascent: updating $P_{\hat{X}|Y}^{(t)}$ to $P_{\hat{X}|Y}^{(t+1)}$ at fixed
input $P_X^{(t+1)}$ cannot decrease the joint $\tilde{f}$-mean objective. -/
theorem mid_step_le_genBAObj_succ [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (W : DiscreteChannel X Y) (p₀ : PMF X) (hp₀ : ∀ x, p₀ x ≠ 0) (t : ℕ) :
    jointFMeanDiv α (genBAInputIter α W p₀ (t + 1)) W (genBADecisionIter α W p₀ t) ≤
      genBAObj α W p₀ (t + 1) := by
  rw [genBAObj_eq_pmfSibsonMutualInfo hα]
  refine jointFMeanDiv_le_pmfSibsonMutualInfo hα _ W _ fun y hy x hx ↦ ?_
  rw [PMF.mem_support_iff] at hx ⊢
  have hy0 : channelOutputPMF (genBAInputIter α W p₀ (t + 1)) W y ≠ 0 :=
    mem_suppFinset_iff_ne_zero.1 hy
  rw [posteriorPMF_apply_of_ne_zero hy0] at hx
  have hmul : genBAInputIter α W p₀ (t + 1) x * W x y ≠ 0 := fun h ↦ by
    rw [h, ENNReal.zero_div] at hx
    exact hx rfl
  exact genBADecisionIter_ne_zero α W p₀ hp₀ t x y (right_ne_zero_of_mul hmul)

/-- Single-step monotonicity `genBAObj α W p₀ t ≤ genBAObj α W p₀ (t + 1)`. -/
theorem genBAObj_le_succ [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (W : DiscreteChannel X Y) (p₀ : PMF X) (hp₀ : ∀ x, p₀ x ≠ 0) (t : ℕ) :
    genBAObj α W p₀ t ≤ genBAObj α W p₀ (t + 1) :=
  (genBAObj_le_mid_step hα W p₀ hp₀ t).trans (mid_step_le_genBAObj_succ hα W p₀ hp₀ t)

/-- Monotonicity of the generalized Blahut–Arimoto objective sequence across all orders
$\alpha \ge 0$ under full-support initialization. -/
theorem monotone_genBAObj [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (W : DiscreteChannel X Y) (p₀ : PMF X) (hp₀ : ∀ x, p₀ x ≠ 0) :
    Monotone (genBAObj α W p₀) :=
  monotone_nat_of_le_succ fun t ↦ genBAObj_le_succ hα W p₀ hp₀ t

/-- Every iterate objective is bounded above by Rényi capacity $C_\alpha(W)$. -/
theorem genBAObj_le_renyiCapacity [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (W : DiscreteChannel X Y) (p₀ : PMF X) (t : ℕ) :
    genBAObj α W p₀ t ≤ renyiCapacity α W := by
  rw [genBAObj_eq_pmfSibsonMutualInfo hα]
  exact pmfSibsonMutualInfo_le_renyiCapacity hα _ W

/-! ### KL Lyapunov Helpers and Case $\alpha = 1$ -/

private lemma sum_toReal_suppFinset [Fintype X] (p : PMF X) :
    ∑ x ∈ suppFinset p, (p x).toReal = 1 := by
  simpa [sum_toReal_pmf] using sum_suppFinset_toReal_mul p (fun _ ↦ 1)

private lemma kl_lyapunov_diff [Fintype X] (pStar p q : PMF X)
    (hp : ∀ x, p x ≠ 0) (hq : ∀ x, q x ≠ 0) :
    pmfRenyiDiv 1 pStar p - pmfRenyiDiv 1 pStar q =
      ∑ x ∈ suppFinset pStar, (pStar x).toReal * Real.log ((q x).toReal / (p x).toReal) := by
  simp only [pmfRenyiDiv_one, discreteKLDiv_eq_sum]
  rw [← sum_suppFinset_toReal_mul pStar, ← sum_suppFinset_toReal_mul pStar,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hs_pos : 0 < (pStar x).toReal := mem_suppFinset_iff.1 hx
  have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos (hp x) (p.apply_ne_top x)
  have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos (hq x) (q.apply_ne_top x)
  rw [← mul_sub, Real.log_div hs_pos.ne' hp_pos.ne', Real.log_div hs_pos.ne' hq_pos.ne',
    Real.log_div hq_pos.ne' hp_pos.ne']
  ring

private lemma log_baInputWeight_one_optDecision [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : PMF X) (hq : ∀ x, q x ≠ 0) (x : X) :
    Real.log (baInputWeight 1 W (optDecisionPMF 1 q W) x) =
      Real.log (q x).toReal + pmfRenyiDiv 1 (W x) (channelOutputPMF q W) := by
  rw [baInputWeight_one, Real.log_exp, pmfRenyiDiv_one, discreteKLDiv_eq_sum,
    ← sum_suppFinset_toReal_mul (W x), ← sum_suppFinset_toReal_mul (W x)]
  have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos (hq x) (q.apply_ne_top x)
  have hconst : Real.log (q x).toReal =
      ∑ y ∈ suppFinset (W x), (W x y).toReal * Real.log (q x).toReal := by
    rw [← Finset.sum_mul, sum_toReal_suppFinset, one_mul]
  rw [hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hWxy : W x y ≠ 0 := mem_suppFinset_iff_ne_zero.1 hy
  have hW_pos : 0 < (W x y).toReal := mem_suppFinset_iff.1 hy
  have hy_out : channelOutputPMF q W y ≠ 0 := channelOutputPMF_ne_zero_of_mul (hq x) hWxy
  have hpy_pos : 0 < (channelOutputPMF q W y).toReal :=
    ENNReal.toReal_pos hy_out (PMF.apply_ne_top _ y)
  have hQeq : (optDecisionPMF 1 q W y x).toReal =
      (q x).toReal * ((W x y).toReal / (channelOutputPMF q W y).toReal) := by
    rw [optDecisionPMF_apply, optPosteriorTiltPMF_one (support_posteriorPMF_subset q W y),
      toReal_posteriorPMF_apply_of_ne_zero hy_out x, mul_div_assoc]
  rw [hQeq, Real.log_mul hq_pos.ne' (div_pos hW_pos hpy_pos).ne', mul_add]

private lemma sum_pmfRenyiDiv_channel_eq [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (pStar q : PMF X) (hq : ∀ x, q x ≠ 0) :
    ∑ x : X, (pStar x).toReal * pmfRenyiDiv 1 (W x) (channelOutputPMF q W) =
      pmfSibsonMutualInfo 1 pStar W +
        pmfRenyiDiv 1 (channelOutputPMF pStar W) (channelOutputPMF q W) := by
  rw [pmfSibsonMutualInfo_one_eq_sum_pmfRenyiDiv]
  have hdiff :
      (∑ x : X, (pStar x).toReal * pmfRenyiDiv 1 (W x) (channelOutputPMF q W)) -
        (∑ x : X, (pStar x).toReal * pmfRenyiDiv 1 (W x) (channelOutputPMF pStar W)) =
      pmfRenyiDiv 1 (channelOutputPMF pStar W) (channelOutputPMF q W) := by
    simp only [pmfRenyiDiv_one, discreteKLDiv_eq_sum]
    rw [← Finset.sum_sub_distrib]
    have hinner :
        (∑ x : X, ((pStar x).toReal *
            ∑ y : Y, (W x y).toReal * Real.log ((W x y).toReal / (channelOutputPMF q W y).toReal) -
          (pStar x).toReal *
            ∑ y : Y, (W x y).toReal *
              Real.log ((W x y).toReal / (channelOutputPMF pStar W y).toReal))) =
        ∑ x : X, ∑ y : Y, (pStar x).toReal * (W x y).toReal *
          Real.log ((channelOutputPMF pStar W y).toReal / (channelOutputPMF q W y).toReal) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hpx : pStar x = 0
      · simp [hpx]
      · rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hWxy : W x y = 0
        · simp [hWxy]
        · have hW_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hWxy ((W x).apply_ne_top y)
          have hy_s : channelOutputPMF pStar W y ≠ 0 := channelOutputPMF_ne_zero_of_mul hpx hWxy
          have hy_q : channelOutputPMF q W y ≠ 0 := channelOutputPMF_ne_zero_of_mul (hq x) hWxy
          have hys_pos : 0 < (channelOutputPMF pStar W y).toReal :=
            ENNReal.toReal_pos hy_s (PMF.apply_ne_top _ y)
          have hyq_pos : 0 < (channelOutputPMF q W y).toReal :=
            ENNReal.toReal_pos hy_q (PMF.apply_ne_top _ y)
          rw [← mul_sub, Real.log_div hW_pos.ne' hyq_pos.ne', Real.log_div hW_pos.ne' hys_pos.ne',
            Real.log_div hys_pos.ne' hyq_pos.ne']
          ring
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [channelOutputPMF_apply_fintype,
      ENNReal.toReal_sum
        (fun x _ ↦ ENNReal.mul_ne_top (pStar.apply_ne_top x) ((W x).apply_ne_top y))]
    exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul.symm
  linarith

private lemma lyapunov_step_one [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y)
    (p₀ pStar : PMF X) (hp₀ : ∀ x, p₀ x ≠ 0)
    (hpStar : pmfSibsonMutualInfo 1 pStar W = renyiCapacity 1 W) (t : ℕ) :
    renyiCapacity 1 W - genBAObj 1 W p₀ (t + 1) ≤
      pmfRenyiDiv 1 pStar (genBAInputIter 1 W p₀ t) -
        pmfRenyiDiv 1 pStar (genBAInputIter 1 W p₀ (t + 1)) := by
  set p := genBAInputIter 1 W p₀ t
  set p' := genBAInputIter 1 W p₀ (t + 1)
  set Q := genBADecisionIter 1 W p₀ t
  have hp : ∀ x, p x ≠ 0 := genBAInputIter_ne_zero 1 W p₀ hp₀ t
  have hp' : ∀ x, p' x ≠ 0 := genBAInputIter_ne_zero 1 W p₀ hp₀ (t + 1)
  have hQ : ∀ x y, W x y ≠ 0 → Q y x ≠ 0 := genBADecisionIter_ne_zero 1 W p₀ hp₀ t
  have hZ_pos : 0 < baInputPartition 1 W Q := baInputPartition_pos 1 W Q hQ
  have hVdiff :
      pmfRenyiDiv 1 pStar p - pmfRenyiDiv 1 pStar p' =
        (∑ x : X, (pStar x).toReal * pmfRenyiDiv 1 (W x) (channelOutputPMF p W)) -
          Real.log (baInputPartition 1 W Q) := by
    rw [kl_lyapunov_diff pStar p p' hp hp', ← sum_suppFinset_toReal_mul pStar]
    have hlogZ : Real.log (baInputPartition 1 W Q) =
        ∑ x ∈ suppFinset pStar, (pStar x).toReal * Real.log (baInputPartition 1 W Q) := by
      rw [← Finset.sum_mul, sum_toReal_suppFinset, one_mul]
    rw [hlogZ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_sub]
    congr 1
    have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos (hp x) (p.apply_ne_top x)
    have hw_pos : 0 < baInputWeight 1 W Q x := baInputWeight_pos 1 W Q x (hQ x)
    have hp'_eq : (p' x).toReal = baInputWeight 1 W Q x / baInputPartition 1 W Q :=
      toReal_baInputStep_apply 1 W Q hQ x
    rw [hp'_eq, Real.log_div (div_pos hw_pos hZ_pos).ne' hp_pos.ne',
      Real.log_div hw_pos.ne' hZ_pos.ne']
    have hlw := log_baInputWeight_one_optDecision W p hp x
    change Real.log (baInputWeight 1 W Q x) = _ at hlw
    linarith
  have hKL_nn : 0 ≤ pmfRenyiDiv 1 (channelOutputPMF pStar W) (channelOutputPMF p W) := by
    refine pmfRenyiDiv_nonneg zero_le_one fun y hy ↦ ?_
    rw [PMF.mem_support_iff] at hy ⊢
    rw [channelOutputPMF_apply_fintype] at hy
    by_contra h0
    apply hy
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hWxy : W x y = 0 := by
      by_contra hne
      exact channelOutputPMF_ne_zero_of_mul (hp x) hne h0
    simp [hWxy]
  have hlogZ_le : Real.log (baInputPartition 1 W Q) ≤ genBAObj 1 W p₀ (t + 1) := by
    rw [← mid_step_eq_log_baInputPartition zero_le_one W p₀ hp₀ t]
    exact mid_step_le_genBAObj_succ zero_le_one W p₀ hp₀ t
  rw [hVdiff, sum_pmfRenyiDiv_channel_eq W pStar p hp, hpStar]
  linarith

/-! ### Column Sums, Row Factors, and Case $\alpha > 0, \alpha \ne 1$ -/

private def sibsonCol [Fintype X] (α : ℝ) (W : DiscreteChannel X Y) (q : PMF X) (y : Y) : ℝ :=
  ∑ x : X, (q x).toReal * (W x y).toReal ^ α

private def baRowFactor [Fintype X] [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y) (q : PMF X)
    (x : X) : ℝ :=
  ∑ y ∈ suppFinset (W x), (W x y).toReal ^ α * (sibsonCol α W q y) ^ ((1 - α) / α)

private lemma sibsonCol_nonneg [Fintype X] (α : ℝ) (W : DiscreteChannel X Y) (q : PMF X) (y : Y) :
    0 ≤ sibsonCol α W q y :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)

private lemma sibsonCol_pos_of_mul [Fintype X] (α : ℝ) (W : DiscreteChannel X Y) (q : PMF X)
    {x : X} {y : Y} (hqx : q x ≠ 0) (hWxy : W x y ≠ 0) :
    0 < sibsonCol α W q y := by
  have hterm : 0 < (q x).toReal * (W x y).toReal ^ α :=
    mul_pos (ENNReal.toReal_pos hqx (q.apply_ne_top x))
      (Real.rpow_pos_of_pos (ENNReal.toReal_pos hWxy ((W x).apply_ne_top y)) α)
  exact hterm.trans_le (Finset.single_le_sum
    (f := fun x' : X ↦ (q x').toReal * (W x' y).toReal ^ α)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α))
    (Finset.mem_univ x))

private lemma sibsonCol_pos_of_channelOutput [Fintype X] (α : ℝ) (W : DiscreteChannel X Y)
    (q : PMF X) {y : Y} (hy : channelOutputPMF q W y ≠ 0) :
    0 < sibsonCol α W q y := by
  rw [channelOutputPMF_apply_fintype] at hy
  have hex : ∃ x ∈ (Finset.univ : Finset X), q x * W x y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy (Finset.sum_eq_zero hall)
  obtain ⟨x, _, hmul⟩ := hex
  exact sibsonCol_pos_of_mul α W q (left_ne_zero_of_mul hmul) (right_ne_zero_of_mul hmul)

private lemma pmfSibsonPartition_pos [Fintype X] [Fintype Y] (α : ℝ) (q : PMF X)
    (W : DiscreteChannel X Y) :
    0 < pmfSibsonPartition α q W := by
  rw [pmfSibsonPartition_def]
  obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty q
  obtain ⟨y₀, hy₀⟩ := suppFinset_nonempty (W x₀)
  have hc_pos : 0 < sibsonCol α W q y₀ :=
    sibsonCol_pos_of_mul α W q (mem_suppFinset_iff_ne_zero.1 hx₀) (mem_suppFinset_iff_ne_zero.1 hy₀)
  exact (Real.rpow_pos_of_pos hc_pos α⁻¹).trans_le (Finset.single_le_sum
    (f := fun y : Y ↦ (sibsonCol α W q y) ^ α⁻¹)
    (fun y _ ↦ Real.rpow_nonneg (sibsonCol_nonneg α W q y) _) (Finset.mem_univ y₀))

private lemma baRowFactor_pos [Fintype X] [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y)
    (q : PMF X) (hq : ∀ x, q x ≠ 0) (x : X) :
    0 < baRowFactor α W q x := by
  refine Finset.sum_pos (fun y hy ↦ ?_) (suppFinset_nonempty (W x))
  have hW_pos : 0 < (W x y).toReal := mem_suppFinset_iff.1 hy
  have hc_pos : 0 < sibsonCol α W q y :=
    sibsonCol_pos_of_mul α W q (hq x) (mem_suppFinset_iff_ne_zero.1 hy)
  exact mul_pos (Real.rpow_pos_of_pos hW_pos α) (Real.rpow_pos_of_pos hc_pos _)

private lemma toReal_optDecisionPMF_eq_div_sibsonCol [Fintype X] {α : ℝ} (hα : 0 < α)
    (q : PMF X) (W : DiscreteChannel X Y) {y : Y} (hy : channelOutputPMF q W y ≠ 0) (x : X) :
    (optDecisionPMF α q W y x).toReal =
      (q x).toReal * (W x y).toReal ^ α / sibsonCol α W q y := by
  rw [toReal_optDecisionPMF_apply hα q W y x]
  have hpy_pos : 0 < (channelOutputPMF q W y).toReal :=
    ENNReal.toReal_pos hy (PMF.apply_ne_top _ y)
  have hpy_pow : 0 < (channelOutputPMF q W y).toReal ^ α := Real.rpow_pos_of_pos hpy_pos α
  have hterm : ∀ x' : X,
      (posteriorPMF q W y x').toReal ^ α / (q x').toReal ^ (α - 1) =
        ((q x').toReal * (W x' y).toReal ^ α) / (channelOutputPMF q W y).toReal ^ α := fun x' ↦ by
    rw [toReal_posteriorPMF_apply_of_ne_zero hy x']
    by_cases hqx' : q x' = 0
    · simp [hqx', Real.zero_rpow hα.ne']
    · have hq_pos : 0 < (q x').toReal := ENNReal.toReal_pos hqx' (q.apply_ne_top x')
      rw [Real.div_rpow (mul_nonneg hq_pos.le ENNReal.toReal_nonneg) hpy_pos.le,
        Real.mul_rpow hq_pos.le ENNReal.toReal_nonneg]
      have hdiv_pow : (q x').toReal ^ α / (q x').toReal ^ (α - 1) = (q x').toReal := by
        rw [← Real.rpow_sub hq_pos, sub_sub_cancel, Real.rpow_one]
      calc
        (q x').toReal ^ α * (W x' y).toReal ^ α / (channelOutputPMF q W y).toReal ^ α /
            (q x').toReal ^ (α - 1)
            = ((q x').toReal ^ α / (q x').toReal ^ (α - 1)) * (W x' y).toReal ^ α /
                (channelOutputPMF q W y).toReal ^ α := by ring
        _ = (q x').toReal * (W x' y).toReal ^ α / (channelOutputPMF q W y).toReal ^ α := by
            rw [hdiv_pow]
  simp_rw [hterm]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hpy_pow.ne']
  rfl

private lemma baInputWeight_optDecision_eq [Fintype X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≠ 1) (W : DiscreteChannel X Y) (q : PMF X) (hq : ∀ x, q x ≠ 0) (x : X) :
    baInputWeight α W (optDecisionPMF α q W) x =
      (q x).toReal * (baRowFactor α W q x) ^ (α / (α - 1)) := by
  rw [baInputWeight_of_ne hα₀.ne' hα₁, ← sum_suppFinset_toReal_mul (W x)]
  have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos (hq x) (q.apply_ne_top x)
  have hinner :
      (∑ y ∈ suppFinset (W x),
          (W x y).toReal * (optDecisionPMF α q W y x).toReal ^ ((α - 1) / α)) =
        (q x).toReal ^ ((α - 1) / α) * baRowFactor α W q x := by
    rw [baRowFactor, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hWxy : W x y ≠ 0 := mem_suppFinset_iff_ne_zero.1 hy
    have hW_pos : 0 < (W x y).toReal := mem_suppFinset_iff.1 hy
    have hy_out : channelOutputPMF q W y ≠ 0 := channelOutputPMF_ne_zero_of_mul (hq x) hWxy
    have hc_pos : 0 < sibsonCol α W q y := sibsonCol_pos_of_mul α W q (hq x) hWxy
    rw [toReal_optDecisionPMF_eq_div_sibsonCol hα₀ q W hy_out x,
      Real.div_rpow (mul_nonneg hq_pos.le (Real.rpow_nonneg hW_pos.le α)) hc_pos.le,
      Real.mul_rpow hq_pos.le (Real.rpow_nonneg hW_pos.le α),
      ← Real.rpow_mul hW_pos.le, mul_div_cancel₀ _ hα₀.ne']
    have hWpow : (W x y).toReal * (W x y).toReal ^ (α - 1) = (W x y).toReal ^ α := by
      nth_rw 1 [← Real.rpow_one (W x y).toReal]
      rw [← Real.rpow_add hW_pos, add_sub_cancel]
    have hcpow : ((sibsonCol α W q y) ^ ((α - 1) / α))⁻¹ =
        (sibsonCol α W q y) ^ ((1 - α) / α) := by
      rw [← Real.rpow_neg hc_pos.le]
      congr 1
      ring
    calc
      (W x y).toReal *
          ((q x).toReal ^ ((α - 1) / α) * (W x y).toReal ^ (α - 1) /
            (sibsonCol α W q y) ^ ((α - 1) / α))
          = (q x).toReal ^ ((α - 1) / α) *
              (((W x y).toReal * (W x y).toReal ^ (α - 1)) *
                ((sibsonCol α W q y) ^ ((α - 1) / α))⁻¹) := by ring
      _ = (q x).toReal ^ ((α - 1) / α) *
            ((W x y).toReal ^ α * (sibsonCol α W q y) ^ ((1 - α) / α)) := by
          rw [hWpow, hcpow]
  rw [hinner,
    Real.mul_rpow (Real.rpow_nonneg hq_pos.le _) (baRowFactor_pos α W q hq x).le,
    ← Real.rpow_mul hq_pos.le]
  have hexp : ((α - 1) / α) * (α / (α - 1)) = 1 := by
    field_simp [hα₀.ne', sub_ne_zero.2 hα₁]
  rw [hexp, Real.rpow_one]

private lemma lyapunov_diff_of_ne_one [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (W : DiscreteChannel X Y) (p₀ pStar : PMF X)
    (hp₀ : ∀ x, p₀ x ≠ 0) (t : ℕ) :
    pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ t) -
        pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ (t + 1)) =
      (α / (α - 1)) *
        (∑ x ∈ suppFinset pStar,
          (pStar x).toReal * Real.log (baRowFactor α W (genBAInputIter α W p₀ t) x)) -
        Real.log (baInputPartition α W (genBADecisionIter α W p₀ t)) := by
  set p := genBAInputIter α W p₀ t
  set p' := genBAInputIter α W p₀ (t + 1)
  set Q := genBADecisionIter α W p₀ t
  have hp : ∀ x, p x ≠ 0 := genBAInputIter_ne_zero α W p₀ hp₀ t
  have hp' : ∀ x, p' x ≠ 0 := genBAInputIter_ne_zero α W p₀ hp₀ (t + 1)
  have hQ : ∀ x y, W x y ≠ 0 → Q y x ≠ 0 := genBADecisionIter_ne_zero α W p₀ hp₀ t
  have hZ_pos : 0 < baInputPartition α W Q := baInputPartition_pos α W Q hQ
  rw [kl_lyapunov_diff pStar p p' hp hp', Finset.mul_sum]
  have hlogZ : Real.log (baInputPartition α W Q) =
      ∑ x ∈ suppFinset pStar, (pStar x).toReal * Real.log (baInputPartition α W Q) := by
    rw [← Finset.sum_mul, sum_toReal_suppFinset, one_mul]
  rw [hlogZ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos (hp x) (p.apply_ne_top x)
  have hA_pos : 0 < baRowFactor α W p x := baRowFactor_pos α W p hp x
  have hp'_ratio : (p' x).toReal / (p x).toReal =
      (baRowFactor α W p x) ^ (α / (α - 1)) / baInputPartition α W Q := by
    have h1 : (p' x).toReal = baInputWeight α W Q x / baInputPartition α W Q :=
      toReal_baInputStep_apply α W Q hQ x
    have h2 : baInputWeight α W Q x = (p x).toReal * (baRowFactor α W p x) ^ (α / (α - 1)) :=
      baInputWeight_optDecision_eq hα₀ hα₁ W p hp x
    rw [h1, h2]
    field_simp [hp_pos.ne', hZ_pos.ne']
  rw [hp'_ratio, Real.log_div (Real.rpow_pos_of_pos hA_pos _).ne' hZ_pos.ne',
    Real.log_rpow hA_pos]
  ring

private lemma sum_toReal_mul_baRowFactor [Fintype X] [Fintype Y] {α : ℝ} (hα : 0 < α)
    (W : DiscreteChannel X Y) (q₁ q₂ : PMF X) :
    ∑ x ∈ suppFinset q₁, (q₁ x).toReal * baRowFactor α W q₂ x =
      ∑ y : Y, sibsonCol α W q₁ y * (sibsonCol α W q₂ y) ^ ((1 - α) / α) := by
  rw [sum_suppFinset_toReal_mul]
  have hrow : ∀ x : X,
      baRowFactor α W q₂ x =
        ∑ y : Y, (W x y).toReal ^ α * (sibsonCol α W q₂ y) ^ ((1 - α) / α) := fun x ↦ by
    rw [baRowFactor]
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
    rw [mem_suppFinset_iff_ne_zero, not_not] at hy
    simp [hy, Real.zero_rpow hα.ne']
  simp_rw [hrow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only [sibsonCol]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

private lemma sum_toReal_mul_baRowFactor_self [Fintype X] [Fintype Y] {α : ℝ} (hα : 0 < α)
    (W : DiscreteChannel X Y) (q : PMF X) :
    ∑ x ∈ suppFinset q, (q x).toReal * baRowFactor α W q x = pmfSibsonPartition α q W := by
  rw [sum_toReal_mul_baRowFactor hα W q q, pmfSibsonPartition_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change sibsonCol α W q y * (sibsonCol α W q y) ^ ((1 - α) / α) = (sibsonCol α W q y) ^ α⁻¹
  rcases eq_or_lt_of_le (sibsonCol_nonneg α W q y) with hc0 | hc_pos
  · rw [← hc0, zero_mul, Real.zero_rpow (inv_ne_zero hα.ne')]
  · nth_rw 1 [← Real.rpow_one (sibsonCol α W q y)]
    rw [← Real.rpow_add hc_pos]
    congr 1
    field_simp [hα.ne']
    ring

/-! ### Subcase $0 < \alpha < 1$ via Jensen and Hölder -/

private lemma sum_sibsonCol_le_holder [Fintype X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (W : DiscreteChannel X Y) (pStar q : PMF X) :
    ∑ y : Y, sibsonCol α W pStar y * (sibsonCol α W q y) ^ ((1 - α) / α) ≤
      (pmfSibsonPartition α pStar W) ^ α * (pmfSibsonPartition α q W) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  have hconj : Real.HolderConjugate (1 / α) (1 / (1 - α)) := by
    refine Real.holderConjugate_iff.2 ⟨(one_lt_div hα₀).2 hα₁, ?_⟩
    field_simp [hα₀.ne', h1α.ne']
    ring
  have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset Y)
    (fun y ↦ sibsonCol α W pStar y)
    (fun y ↦ (sibsonCol α W q y) ^ ((1 - α) / α)) hconj
  have hleft :
      (∑ y : Y, |sibsonCol α W pStar y| ^ (1 / α)) ^ (1 / (1 / α)) =
        (pmfSibsonPartition α pStar W) ^ α := by
    rw [one_div_one_div, pmfSibsonPartition_def]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [abs_of_nonneg (sibsonCol_nonneg α W pStar y), one_div]
    rfl
  have hright :
      (∑ y : Y, |(sibsonCol α W q y) ^ ((1 - α) / α)| ^ (1 / (1 - α))) ^ (1 / (1 / (1 - α))) =
        (pmfSibsonPartition α q W) ^ (1 - α) := by
    rw [one_div_one_div, pmfSibsonPartition_def]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (sibsonCol_nonneg α W q y) _),
      ← Real.rpow_mul (sibsonCol_nonneg α W q y)]
    have hexp : (1 - α) / α * (1 / (1 - α)) = α⁻¹ := by field_simp [hα₀.ne', h1α.ne']
    rw [hexp]
    rfl
  rw [hleft, hright] at hholder
  exact hholder

private lemma lyapunov_step_lt_one [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (W : DiscreteChannel X Y) (p₀ pStar : PMF X)
    (hp₀ : ∀ x, p₀ x ≠ 0) (hpStar : pmfSibsonMutualInfo α pStar W = renyiCapacity α W) (t : ℕ) :
    α * (renyiCapacity α W - genBAObj α W p₀ (t + 1)) ≤
      (pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ t) -
          pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ (t + 1))) +
        (1 - α) * (genBAObj α W p₀ (t + 1) - genBAObj α W p₀ t) := by
  set p := genBAInputIter α W p₀ t
  set Q := genBADecisionIter α W p₀ t
  have hp : ∀ x, p x ≠ 0 := genBAInputIter_ne_zero α W p₀ hp₀ t
  have hne1 : α ≠ 1 := hα₁.ne
  have hVdiff := lyapunov_diff_of_ne_one hα₀ hne1 W p₀ pStar hp₀ t
  have hjensen :
      ∑ x ∈ suppFinset pStar, (pStar x).toReal * Real.log (baRowFactor α W p x) ≤
        Real.log (∑ x ∈ suppFinset pStar, (pStar x).toReal * baRowFactor α W p x) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := suppFinset pStar) (w := fun x ↦ (pStar x).toReal) (p := fun x ↦ baRowFactor α W p x)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (sum_toReal_suppFinset pStar)
      (fun x _ ↦ baRowFactor_pos α W p hp x)
    simpa only [smul_eq_mul] using h
  have hsum_pos : 0 < ∑ x ∈ suppFinset pStar, (pStar x).toReal * baRowFactor α W p x :=
    Finset.sum_pos (fun x hx ↦ mul_pos (mem_suppFinset_iff.1 hx) (baRowFactor_pos α W p hp x))
      (suppFinset_nonempty pStar)
  have hSStar_pos : 0 < pmfSibsonPartition α pStar W := pmfSibsonPartition_pos α pStar W
  have hSp_pos : 0 < pmfSibsonPartition α p W := pmfSibsonPartition_pos α p W
  have hlog_le :
      Real.log (∑ x ∈ suppFinset pStar, (pStar x).toReal * baRowFactor α W p x) ≤
        α * Real.log (pmfSibsonPartition α pStar W) +
          (1 - α) * Real.log (pmfSibsonPartition α p W) := by
    calc
      Real.log (∑ x ∈ suppFinset pStar, (pStar x).toReal * baRowFactor α W p x)
          ≤ Real.log ((pmfSibsonPartition α pStar W) ^ α *
              (pmfSibsonPartition α p W) ^ (1 - α)) := by
            refine Real.log_le_log hsum_pos ?_
            rw [sum_toReal_mul_baRowFactor hα₀ W pStar p]
            exact sum_sibsonCol_le_holder hα₀ hα₁ W pStar p
      _ = α * Real.log (pmfSibsonPartition α pStar W) +
            (1 - α) * Real.log (pmfSibsonPartition α p W) := by
            rw [Real.log_mul (Real.rpow_pos_of_pos hSStar_pos _).ne'
              (Real.rpow_pos_of_pos hSp_pos _).ne',
              Real.log_rpow hSStar_pos, Real.log_rpow hSp_pos]
  have hcoef_neg : α / (α - 1) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos hα₀.le (sub_nonpos.2 hα₁.le)
  have hmul_ge :
      α * renyiCapacity α W + (1 - α) * genBAObj α W p₀ t ≤
        (α / (α - 1)) *
          ∑ x ∈ suppFinset pStar, (pStar x).toReal * Real.log (baRowFactor α W p x) := by
    have h1 := mul_le_mul_of_nonpos_left (hjensen.trans hlog_le) hcoef_neg
    have hrhs :
        (α / (α - 1)) * (α * Real.log (pmfSibsonPartition α pStar W) +
            (1 - α) * Real.log (pmfSibsonPartition α p W)) =
          α * renyiCapacity α W + (1 - α) * genBAObj α W p₀ t := by
      rw [← hpStar, genBAObj_eq_pmfSibsonMutualInfo hα₀.le,
        pmfSibsonMutualInfo_of_ne hα₀.ne' hne1, pmfSibsonMutualInfo_of_ne hα₀.ne' hne1]
      ring
    linarith
  have hlogZ_le : Real.log (baInputPartition α W Q) ≤ genBAObj α W p₀ (t + 1) := by
    rw [← mid_step_eq_log_baInputPartition hα₀.le W p₀ hp₀ t]
    exact mid_step_le_genBAObj_succ hα₀.le W p₀ hp₀ t
  linarith

/-! ### Subcase $1 < \alpha$: KKT Stationarity and KL Descent -/

private lemma baRowFactor_eq_of_max_pair [Fintype X] [Fintype Y] {α : ℝ} (hα₁ : 1 < α)
    (W : DiscreteChannel X Y) (pStar : PMF X)
    (hpStar : pmfSibsonMutualInfo α pStar W = renyiCapacity α W)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ suppFinset pStar) (hx₂ : x₂ ∈ suppFinset pStar) :
    baRowFactor α W pStar x₁ = baRowFactor α W pStar x₂ := by
  classical
  by_cases hxeq : x₁ = x₂
  · rw [hxeq]
  have hα₀ : 0 < α := zero_lt_one.trans hα₁
  let d : Y → ℝ := fun y ↦ (W x₁ y).toReal ^ α - (W x₂ y).toReal ^ α
  let g : ℝ → ℝ := fun ε ↦ ∑ y : Y, (sibsonCol α W pStar y + ε * d y) ^ α⁻¹
  have hg0 : g 0 = pmfSibsonPartition α pStar W := by
    simp [g, pmfSibsonPartition_def, sibsonCol]
  have hmax : IsLocalMax g 0 := by
    set δ := min (pStar x₁).toReal (pStar x₂).toReal
    have hδ_pos : 0 < δ := lt_min (mem_suppFinset_iff.1 hx₁) (mem_suppFinset_iff.1 hx₂)
    refine Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.2 hδ_pos) hδ_pos) fun ε hε ↦ ?_
    change g ε ≤ g 0
    let w : X → ℝ := fun x ↦
      (pStar x).toReal + (if x = x₁ then ε else 0) - (if x = x₂ then ε else 0)
    have hw_prob : IsProbDist w := by
      rw [isProbDist_iff]
      refine ⟨fun x ↦ ?_, ?_⟩
      · dsimp only [w]
        by_cases h1 : x = x₁
        · subst h1
          simp only [↓reduceIte, hxeq, sub_zero]
          have : δ ≤ (pStar x).toReal := min_le_left _ _
          linarith [hε.1]
        · by_cases h2 : x = x₂
          · subst h2
            simp only [↓reduceIte, Ne.symm hxeq, add_zero]
            have : δ ≤ (pStar x).toReal := min_le_right _ _
            linarith [hε.2]
          · simp only [h1, ↓reduceIte, h2, add_zero, sub_zero]
            exact ENNReal.toReal_nonneg
      · dsimp only [w]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp [sum_toReal_pmf]
    let q : PMF X := hw_prob.toPMF
    have hq_part : pmfSibsonPartition α q W = g ε := by
      rw [pmfSibsonPartition_def]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      congr 1
      have hcol : ∑ x : X, (q x).toReal * (W x y).toReal ^ α =
          sibsonCol α W pStar y + ε * d y := by
        dsimp only [q]
        simp_rw [hw_prob.toReal_toPMF_apply]
        dsimp only [w, d]
        have hexp : ∀ x : X,
            ((pStar x).toReal + (if x = x₁ then ε else 0) - (if x = x₂ then ε else 0)) *
              (W x y).toReal ^ α =
            (pStar x).toReal * (W x y).toReal ^ α +
              (if x = x₁ then ε * (W x y).toReal ^ α else 0) -
              (if x = x₂ then ε * (W x y).toReal ^ α else 0) := fun x ↦ by
          split_ifs <;> ring
        simp_rw [hexp]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp [sibsonCol, mul_sub]
        ring
      exact hcol
    have hle_I : pmfSibsonMutualInfo α q W ≤ pmfSibsonMutualInfo α pStar W := by
      rw [hpStar]
      exact pmfSibsonMutualInfo_le_renyiCapacity hα₀.le q W
    rw [pmfSibsonMutualInfo_of_ne hα₀.ne' hα₁.ne', pmfSibsonMutualInfo_of_ne hα₀.ne' hα₁.ne',
      hq_part, ← hg0] at hle_I
    have hcoef_pos : 0 < α / (α - 1) := div_pos hα₀ (sub_pos.2 hα₁)
    have hlog_le : Real.log (g ε) ≤ Real.log (g 0) := le_of_mul_le_mul_left hle_I hcoef_pos
    have hgε_pos : 0 < g ε := hq_part ▸ pmfSibsonPartition_pos α q W
    have hg0_pos : 0 < g 0 := hg0 ▸ pmfSibsonPartition_pos α pStar W
    exact (Real.log_le_log_iff hgε_pos hg0_pos).1 hlog_le
  let term : Y → ℝ := fun y ↦
    if 0 < sibsonCol α W pStar y then α⁻¹ * (sibsonCol α W pStar y) ^ ((1 - α) / α) * d y else 0
  have hderiv : HasDerivAt g (∑ y : Y, term y) 0 := by
    have hfun : ∀ y ∈ (Finset.univ : Finset Y),
        HasDerivAt (fun ε ↦ (sibsonCol α W pStar y + ε * d y) ^ α⁻¹) (term y) 0 := fun y _ ↦ by
      rcases eq_or_lt_of_le (sibsonCol_nonneg α W pStar y) with hc0 | hc_pos
      · have hnot : ¬ (0 < sibsonCol α W pStar y) := by linarith
        have hzero : ∀ x ∈ suppFinset pStar, (W x y).toReal ^ α = 0 := fun x hx ↦ by
          have hsum0 : ∑ x' : X, (pStar x').toReal * (W x' y).toReal ^ α = 0 := hc0.symm
          have hterm0 : (pStar x).toReal * (W x y).toReal ^ α = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
              mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α))).1
              hsum0 x (Finset.mem_univ x)
          exact (mul_eq_zero.1 hterm0).resolve_left (mem_suppFinset_iff.1 hx).ne'
        have hd0 : d y = 0 := by
          dsimp only [d]
          rw [hzero x₁ hx₁, hzero x₂ hx₂, sub_self]
        have hconst : (fun ε : ℝ ↦ (sibsonCol α W pStar y + ε * d y) ^ α⁻¹) = fun _ ↦ 0 := by
          ext ε
          rw [← hc0, hd0, mul_zero, add_zero, Real.zero_rpow (inv_ne_zero hα₀.ne')]
        rw [hconst]
        simpa [term, hnot] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · have hlin : HasDerivAt (fun ε : ℝ ↦ sibsonCol α W pStar y + ε * d y) (d y) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d y)).const_add (sibsonCol α W pStar y)
        have hpow := hlin.rpow_const (p := α⁻¹) (Or.inl (by simpa using hc_pos.ne'))
        have hexp : α⁻¹ - 1 = (1 - α) / α := by field_simp [hα₀.ne']
        have hval : d y * α⁻¹ * (sibsonCol α W pStar y + 0 * d y) ^ (α⁻¹ - 1) = term y := by
          simp only [term, hc_pos, ↓reduceIte, zero_mul, add_zero, hexp]
          ring
        rwa [hval] at hpow
    simpa [g] using HasDerivAt.fun_sum hfun
  have hsum_eq : ∑ y : Y, term y =
      α⁻¹ * (baRowFactor α W pStar x₁ - baRowFactor α W pStar x₂) := by
    have hsplit : ∀ x ∈ suppFinset pStar,
        baRowFactor α W pStar x =
          ∑ y : Y, if 0 < sibsonCol α W pStar y then
            (W x y).toReal ^ α * (sibsonCol α W pStar y) ^ ((1 - α) / α) else 0 := fun x hx ↦ by
      rw [baRowFactor]
      calc
        ∑ y ∈ suppFinset (W x), (W x y).toReal ^ α * (sibsonCol α W pStar y) ^ ((1 - α) / α)
            = ∑ y ∈ suppFinset (W x),
                if 0 < sibsonCol α W pStar y then
                  (W x y).toReal ^ α * (sibsonCol α W pStar y) ^ ((1 - α) / α) else 0 := by
              refine Finset.sum_congr rfl fun y hy ↦ ?_
              have hc := sibsonCol_pos_of_mul α W pStar
                (mem_suppFinset_iff_ne_zero.1 hx) (mem_suppFinset_iff_ne_zero.1 hy)
              simp [hc]
        _ = ∑ y : Y, if 0 < sibsonCol α W pStar y then
              (W x y).toReal ^ α * (sibsonCol α W pStar y) ^ ((1 - α) / α) else 0 := by
              refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
              rw [mem_suppFinset_iff_ne_zero, not_not] at hy
              simp [hy, Real.zero_rpow hα₀.ne']
    rw [hsplit x₁ hx₁, hsplit x₂ hx₂, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [term, d]
    split_ifs <;> ring
  have hzero := hmax.hasDerivAt_eq_zero hderiv
  rw [hsum_eq] at hzero
  have hsub0 : baRowFactor α W pStar x₁ - baRowFactor α W pStar x₂ = 0 :=
    (mul_eq_zero.1 hzero).resolve_left (inv_ne_zero hα₀.ne')
  linarith

private lemma baRowFactor_eq_pmfSibsonPartition_of_max [Fintype X] [Fintype Y] {α : ℝ}
    (hα₁ : 1 < α) (W : DiscreteChannel X Y) (pStar : PMF X)
    (hpStar : pmfSibsonMutualInfo α pStar W = renyiCapacity α W)
    {x : X} (hx : x ∈ suppFinset pStar) :
    baRowFactor α W pStar x = pmfSibsonPartition α pStar W := by
  have hα₀ : 0 < α := zero_lt_one.trans hα₁
  rw [← sum_toReal_mul_baRowFactor_self hα₀ W pStar]
  calc
    baRowFactor α W pStar x =
        (∑ x' ∈ suppFinset pStar, (pStar x').toReal) * baRowFactor α W pStar x := by
          rw [sum_toReal_suppFinset, one_mul]
    _ = ∑ x' ∈ suppFinset pStar, (pStar x').toReal * baRowFactor α W pStar x := Finset.sum_mul _ _ _
    _ = ∑ x' ∈ suppFinset pStar, (pStar x').toReal * baRowFactor α W pStar x' := by
          refine Finset.sum_congr rfl fun x' hx' ↦ ?_
          rw [baRowFactor_eq_of_max_pair hα₁ W pStar hpStar hx hx']

private lemma sum_log_baRowFactor_div_nonneg [Fintype X] [Fintype Y] {α : ℝ} (hα₁ : 1 < α)
    (W : DiscreteChannel X Y) (pStar q : PMF X) (hq : ∀ x, q x ≠ 0)
    (hpStar : pmfSibsonMutualInfo α pStar W = renyiCapacity α W) :
    0 ≤ (α / (α - 1)) *
      ∑ x ∈ suppFinset pStar,
        (pStar x).toReal * Real.log (baRowFactor α W q x / pmfSibsonPartition α pStar W) := by
  classical
  have hα₀ : 0 < α := zero_lt_one.trans hα₁
  have hsub_pos : 0 < α - 1 := sub_pos.2 hα₁
  have hcoef_pos : 0 < α / (α - 1) := div_pos hα₀ hsub_pos
  set SStar := pmfSibsonPartition α pStar W
  set Sq := pmfSibsonPartition α q W
  have hSStar_pos : 0 < SStar := pmfSibsonPartition_pos α pStar W
  have hSq_pos : 0 < Sq := pmfSibsonPartition_pos α q W
  let μ : X → Y → ℝ := fun x y ↦
    (W x y).toReal ^ α * (sibsonCol α W pStar y) ^ ((1 - α) / α) / SStar
  have hrow_ge : ∀ x ∈ suppFinset pStar,
      ∑ y ∈ suppFinset (W x), μ x y * Real.log (sibsonCol α W pStar y / sibsonCol α W q y) ≤
        (α / (α - 1)) * Real.log (baRowFactor α W q x / SStar) := fun x hx ↦ by
    have hsum_μ : ∑ y ∈ suppFinset (W x), μ x y = 1 := by
      dsimp only [μ]
      rw [← Finset.sum_div]
      change baRowFactor α W pStar x / SStar = 1
      rw [baRowFactor_eq_pmfSibsonPartition_of_max hα₁ W pStar hpStar hx, div_self hSStar_pos.ne']
    have hμ_nn : ∀ y ∈ suppFinset (W x), 0 ≤ μ x y := fun y _ ↦
      div_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
        (Real.rpow_nonneg (sibsonCol_nonneg α W pStar y) _)) hSStar_pos.le
    have hratio_pos : ∀ y ∈ suppFinset (W x),
        0 < (sibsonCol α W q y / sibsonCol α W pStar y) ^ ((1 - α) / α) := fun y hy ↦ by
      have hWxy : W x y ≠ 0 := mem_suppFinset_iff_ne_zero.1 hy
      have hcStar := sibsonCol_pos_of_mul α W pStar (mem_suppFinset_iff_ne_zero.1 hx) hWxy
      have hcq := sibsonCol_pos_of_mul α W q (hq x) hWxy
      exact Real.rpow_pos_of_pos (div_pos hcq hcStar) _
    have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := suppFinset (W x)) (w := μ x)
      (p := fun y ↦ (sibsonCol α W q y / sibsonCol α W pStar y) ^ ((1 - α) / α))
      hμ_nn hsum_μ hratio_pos
    simp only [smul_eq_mul] at hj
    have hsum_val :
        ∑ y ∈ suppFinset (W x),
          μ x y * (sibsonCol α W q y / sibsonCol α W pStar y) ^ ((1 - α) / α) =
        baRowFactor α W q x / SStar := by
      rw [baRowFactor, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hWxy : W x y ≠ 0 := mem_suppFinset_iff_ne_zero.1 hy
      have hcStar := sibsonCol_pos_of_mul α W pStar (mem_suppFinset_iff_ne_zero.1 hx) hWxy
      have hcq := sibsonCol_pos_of_mul α W q (hq x) hWxy
      dsimp only [μ]
      rw [Real.div_rpow hcq.le hcStar.le]
      field_simp [hSStar_pos.ne', (Real.rpow_pos_of_pos hcStar ((1 - α) / α)).ne']
    rw [hsum_val] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hcoef_pos.le
    refine (le_of_eq ?_).trans hmul
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hWxy : W x y ≠ 0 := mem_suppFinset_iff_ne_zero.1 hy
    have hcStar := sibsonCol_pos_of_mul α W pStar (mem_suppFinset_iff_ne_zero.1 hx) hWxy
    have hcq := sibsonCol_pos_of_mul α W q (hq x) hWxy
    rw [Real.log_rpow (div_pos hcq hcStar), Real.log_div hcq.ne' hcStar.ne',
      Real.log_div hcStar.ne' hcq.ne']
    field_simp [hα₀.ne', hsub_pos.ne']
    ring
  let YStar : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < sibsonCol α W pStar y)
  let qStar : Y → ℝ := fun y ↦ (sibsonCol α W pStar y) ^ α⁻¹ / SStar
  let qq : Y → ℝ := fun y ↦ (sibsonCol α W q y) ^ α⁻¹ / Sq
  have hsum_qStar : ∑ y : Y, qStar y = 1 := by
    dsimp only [qStar]
    rw [← Finset.sum_div]
    have hS : ∑ y : Y, (sibsonCol α W pStar y) ^ α⁻¹ = SStar :=
      (pmfSibsonPartition_def α pStar W).symm
    rw [hS, div_self hSStar_pos.ne']
  have hsum_qq : ∑ y : Y, qq y = 1 := by
    dsimp only [qq]
    rw [← Finset.sum_div]
    have hS : ∑ y : Y, (sibsonCol α W q y) ^ α⁻¹ = Sq :=
      (pmfSibsonPartition_def α q W).symm
    rw [hS, div_self hSq_pos.ne']
  have hsum_qStar_Y : ∑ y ∈ YStar, qStar y = 1 := by
    rw [← hsum_qStar]
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
    simp only [YStar, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
    have hc0 : sibsonCol α W pStar y = 0 := le_antisymm hy (sibsonCol_nonneg α W pStar y)
    simp [qStar, hc0, Real.zero_rpow (inv_ne_zero hα₀.ne')]
  have hKL_nn : 0 ≤ discreteKLDiv qStar qq := by
    refine discreteKLDiv_nonneg
      (fun y ↦ div_nonneg (Real.rpow_nonneg (sibsonCol_nonneg α W pStar y) _) hSStar_pos.le)
      (fun y ↦ div_nonneg (Real.rpow_nonneg (sibsonCol_nonneg α W q y) _) hSq_pos.le)
      hsum_qStar hsum_qq fun y hqq0 ↦ ?_
    have hcq0 : sibsonCol α W q y = 0 := by
      by_contra hne
      have hpos : 0 < sibsonCol α W q y :=
        lt_of_le_of_ne (sibsonCol_nonneg α W q y) (Ne.symm hne)
      exact (div_pos (Real.rpow_pos_of_pos hpos α⁻¹) hSq_pos).ne' hqq0
    have hcStar0 : sibsonCol α W pStar y = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hterm0 : (q x).toReal * (W x y).toReal ^ α = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α))).1
          hcq0 x (Finset.mem_univ x)
      have hW0 : (W x y).toReal ^ α = 0 :=
        (mul_eq_zero.1 hterm0).resolve_left (ENNReal.toReal_pos (hq x) (q.apply_ne_top x)).ne'
      rw [hW0, mul_zero]
    simp [qStar, hcStar0, Real.zero_rpow (inv_ne_zero hα₀.ne')]
  have hlogS_nn : 0 ≤ Real.log (SStar / Sq) := by
    have hle_I : pmfSibsonMutualInfo α q W ≤ pmfSibsonMutualInfo α pStar W := by
      rw [hpStar]
      exact pmfSibsonMutualInfo_le_renyiCapacity hα₀.le q W
    rw [pmfSibsonMutualInfo_of_ne hα₀.ne' hα₁.ne',
      pmfSibsonMutualInfo_of_ne hα₀.ne' hα₁.ne'] at hle_I
    have hlog_le : Real.log Sq ≤ Real.log SStar := le_of_mul_le_mul_left hle_I hcoef_pos
    rw [Real.log_div hSStar_pos.ne' hSq_pos.ne']
    linarith
  have htotal :
      α * Real.log (SStar / Sq) + α * discreteKLDiv qStar qq ≤
        (α / (α - 1)) * ∑ x ∈ suppFinset pStar,
          (pStar x).toReal * Real.log (baRowFactor α W q x / SStar) := by
    have hstep1 :
        ∑ x ∈ suppFinset pStar, (pStar x).toReal *
          ∑ y ∈ suppFinset (W x), μ x y * Real.log (sibsonCol α W pStar y / sibsonCol α W q y) ≤
        (α / (α - 1)) * ∑ x ∈ suppFinset pStar,
          (pStar x).toReal * Real.log (baRowFactor α W q x / SStar) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hle := mul_le_mul_of_nonneg_left (hrow_ge x hx) (toReal_pmf_nonneg pStar x)
      linarith
    refine (le_of_eq ?_).trans hstep1
    have hexpand :
        ∑ x ∈ suppFinset pStar, (pStar x).toReal *
          ∑ y ∈ suppFinset (W x), μ x y * Real.log (sibsonCol α W pStar y / sibsonCol α W q y) =
        ∑ y ∈ YStar, qStar y * Real.log (sibsonCol α W pStar y / sibsonCol α W q y) := by
      have hsub : ∀ x ∈ suppFinset pStar,
          ∑ y ∈ suppFinset (W x), μ x y * Real.log (sibsonCol α W pStar y / sibsonCol α W q y) =
          ∑ y ∈ YStar, μ x y * Real.log (sibsonCol α W pStar y / sibsonCol α W q y) := fun x hx ↦ by
        refine Finset.sum_subset (fun y hy ↦ ?_) fun y _ hy ↦ ?_
        · simp only [YStar, Finset.mem_filter, Finset.mem_univ, true_and]
          exact sibsonCol_pos_of_mul α W pStar
            (mem_suppFinset_iff_ne_zero.1 hx) (mem_suppFinset_iff_ne_zero.1 hy)
        · rw [mem_suppFinset_iff_ne_zero, not_not] at hy
          simp [μ, hy, Real.zero_rpow hα₀.ne']
      calc
        ∑ x ∈ suppFinset pStar, (pStar x).toReal *
            ∑ y ∈ suppFinset (W x), μ x y * Real.log (sibsonCol α W pStar y / sibsonCol α W q y)
            = ∑ x ∈ suppFinset pStar, ∑ y ∈ YStar,
                (pStar x).toReal *
                  (μ x y * Real.log (sibsonCol α W pStar y / sibsonCol α W q y)) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [hsub x hx, Finset.mul_sum]
        _ = ∑ y ∈ YStar, (∑ x ∈ suppFinset pStar, (pStar x).toReal * μ x y) *
              Real.log (sibsonCol α W pStar y / sibsonCol α W q y) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = ∑ y ∈ YStar, qStar y * Real.log (sibsonCol α W pStar y / sibsonCol α W q y) := by
              refine Finset.sum_congr rfl fun y hy ↦ ?_
              congr 1
              simp only [YStar, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              dsimp only [μ, qStar]
              have hcol_supp : ∑ x ∈ suppFinset pStar, (pStar x).toReal * (W x y).toReal ^ α =
                  sibsonCol α W pStar y := sum_suppFinset_toReal_mul pStar _
              calc
                ∑ x ∈ suppFinset pStar,
                    (pStar x).toReal *
                      ((W x y).toReal ^ α * (sibsonCol α W pStar y) ^ ((1 - α) / α) / SStar)
                    = (∑ x ∈ suppFinset pStar, (pStar x).toReal * (W x y).toReal ^ α) *
                        ((sibsonCol α W pStar y) ^ ((1 - α) / α) / SStar) := by
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun x _ ↦ by ring
                _ = sibsonCol α W pStar y * (sibsonCol α W pStar y) ^ ((1 - α) / α) / SStar := by
                      rw [hcol_supp, mul_div_assoc]
                _ = (sibsonCol α W pStar y) ^ α⁻¹ / SStar := by
                      congr 1
                      nth_rw 1 [← Real.rpow_one (sibsonCol α W pStar y)]
                      rw [← Real.rpow_add hy]
                      congr 1
                      field_simp [hα₀.ne']
                      ring
    rw [hexpand, discreteKLDiv_eq_sum]
    have hKL_sub : ∑ y : Y, qStar y * Real.log (qStar y / qq y) =
        ∑ y ∈ YStar, qStar y * Real.log (qStar y / qq y) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_).symm
      simp only [YStar, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
      have hc0 : sibsonCol α W pStar y = 0 := le_antisymm hy (sibsonCol_nonneg α W pStar y)
      simp [qStar, hc0, Real.zero_rpow (inv_ne_zero hα₀.ne')]
    rw [hKL_sub, Finset.mul_sum]
    have hconst : α * Real.log (SStar / Sq) =
        ∑ y ∈ YStar, qStar y * (α * Real.log (SStar / Sq)) := by
      rw [← Finset.sum_mul, hsum_qStar_Y, one_mul]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [YStar, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hcq_pos : 0 < sibsonCol α W q y := by
      by_contra hle
      push Not at hle
      have hcq0 : sibsonCol α W q y = 0 := le_antisymm hle (sibsonCol_nonneg α W q y)
      have hcStar0 : sibsonCol α W pStar y = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hterm0 : (q x).toReal * (W x y).toReal ^ α = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α))).1
            hcq0 x (Finset.mem_univ x)
        have hW0 : (W x y).toReal ^ α = 0 :=
          (mul_eq_zero.1 hterm0).resolve_left (ENNReal.toReal_pos (hq x) (q.apply_ne_top x)).ne'
        rw [hW0, mul_zero]
      linarith
    have hqS_pos : 0 < qStar y := div_pos (Real.rpow_pos_of_pos hy α⁻¹) hSStar_pos
    have hqq_pos : 0 < qq y := div_pos (Real.rpow_pos_of_pos hcq_pos α⁻¹) hSq_pos
    have hlog_eq : Real.log (sibsonCol α W pStar y / sibsonCol α W q y) =
        α * Real.log (SStar / Sq) + α * Real.log (qStar y / qq y) := by
      have hc1 : sibsonCol α W pStar y = (SStar * qStar y) ^ α := by
        dsimp only [qStar]
        rw [mul_div_cancel₀ _ hSStar_pos.ne', ← Real.rpow_mul hy.le, inv_mul_cancel₀ hα₀.ne',
          Real.rpow_one]
      have hc2 : sibsonCol α W q y = (Sq * qq y) ^ α := by
        dsimp only [qq]
        rw [mul_div_cancel₀ _ hSq_pos.ne', ← Real.rpow_mul hcq_pos.le, inv_mul_cancel₀ hα₀.ne',
          Real.rpow_one]
      rw [hc1, hc2, ← Real.div_rpow (mul_pos hSStar_pos hqS_pos).le (mul_pos hSq_pos hqq_pos).le,
        Real.log_rpow (div_pos (mul_pos hSStar_pos hqS_pos) (mul_pos hSq_pos hqq_pos)),
        Real.log_div (mul_pos hSStar_pos hqS_pos).ne' (mul_pos hSq_pos hqq_pos).ne',
        Real.log_mul hSStar_pos.ne' hqS_pos.ne', Real.log_mul hSq_pos.ne' hqq_pos.ne',
        Real.log_div hSStar_pos.ne' hSq_pos.ne', Real.log_div hqS_pos.ne' hqq_pos.ne']
      ring
    rw [hlog_eq]
    ring
  linarith [mul_nonneg hα₀.le hlogS_nn, mul_nonneg hα₀.le hKL_nn]

private lemma lyapunov_step_one_lt [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα₁ : 1 < α)
    (W : DiscreteChannel X Y) (p₀ pStar : PMF X) (hp₀ : ∀ x, p₀ x ≠ 0)
    (hpStar : pmfSibsonMutualInfo α pStar W = renyiCapacity α W) (t : ℕ) :
    renyiCapacity α W - genBAObj α W p₀ (t + 1) ≤
      pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ t) -
        pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ (t + 1)) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα₁
  set p := genBAInputIter α W p₀ t
  set Q := genBADecisionIter α W p₀ t
  have hp : ∀ x, p x ≠ 0 := genBAInputIter_ne_zero α W p₀ hp₀ t
  have hSStar_pos : 0 < pmfSibsonPartition α pStar W := pmfSibsonPartition_pos α pStar W
  have hVdiff := lyapunov_diff_of_ne_one hα₀ hα₁.ne' W p₀ pStar hp₀ t
  have hsplit :
      (α / (α - 1)) *
          (∑ x ∈ suppFinset pStar, (pStar x).toReal * Real.log (baRowFactor α W p x)) =
        renyiCapacity α W + (α / (α - 1)) *
          (∑ x ∈ suppFinset pStar,
            (pStar x).toReal * Real.log (baRowFactor α W p x / pmfSibsonPartition α pStar W)) := by
    rw [← hpStar, pmfSibsonMutualInfo_of_ne hα₀.ne' hα₁.ne', ← mul_add]
    congr 1
    have hconst : Real.log (pmfSibsonPartition α pStar W) =
        ∑ x ∈ suppFinset pStar, (pStar x).toReal * Real.log (pmfSibsonPartition α pStar W) := by
      rw [← Finset.sum_mul, sum_toReal_suppFinset, one_mul]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hA_pos : 0 < baRowFactor α W p x := baRowFactor_pos α W p hp x
    rw [Real.log_div hA_pos.ne' hSStar_pos.ne']
    ring
  have hnn := sum_log_baRowFactor_div_nonneg hα₁ W pStar p hp hpStar
  have hlogZ_le : Real.log (baInputPartition α W Q) ≤ genBAObj α W p₀ (t + 1) := by
    rw [← mid_step_eq_log_baInputPartition hα₀.le W p₀ hp₀ t]
    exact mid_step_le_genBAObj_succ hα₀.le W p₀ hp₀ t
  linarith

/-! ### Explicit $O(1/t)$ Lyapunov Rate and Convergence to Rényi Capacity ($\alpha > 0$) -/

private lemma sum_telescope_sub (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (f t - f (t + 1)) = f 0 - f T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **Explicit $O(1/t)$ KL-Lyapunov convergence rate for generalized Blahut–Arimoto** at every
order $\alpha > 0$: for any capacity-achieving input distribution `pStar` and any full-support
initial distribution `p₀`,
$$C_\alpha(W) - \tilde{D}_\alpha(P_{\hat{X}|Y}^{(t)} \| P_X^{(t)} \mid W \otimes P_X^{(t)})
  \le \frac{D_1(p^* \| p_0) + \max(1 - \alpha, 0)\, C_\alpha(W)}{\min(\alpha, 1)\, t}$$
for all $t \ge 1$. -/
theorem renyiCapacity_sub_genBAObj_le_of_pos [Fintype X] [Nonempty X] [Fintype Y]
    {α : ℝ} (hα : 0 < α) (W : DiscreteChannel X Y) (p₀ pStar : PMF X)
    (hp₀ : ∀ x, p₀ x ≠ 0) (hpStar : pmfSibsonMutualInfo α pStar W = renyiCapacity α W)
    {t : ℕ} (ht : 0 < t) :
    renyiCapacity α W - genBAObj α W p₀ t ≤
      (pmfRenyiDiv 1 pStar p₀ + max (1 - α) 0 * renyiCapacity α W) / (min α 1 * t) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have hmin_pos : 0 < min α 1 := lt_min hα zero_lt_one
  have hVT_nn : 0 ≤ pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ t) :=
    pmfRenyiDiv_nonneg zero_le_one
      (by rw [support_genBAInputIter α W p₀ hp₀ t]; exact subset_univ _)
  have hmono : Monotone (genBAObj α W p₀) := monotone_genBAObj hα.le W p₀ hp₀
  have hsum_ge :
      (t : ℝ) * (renyiCapacity α W - genBAObj α W p₀ t) ≤
        ∑ k ∈ Finset.range t, (renyiCapacity α W - genBAObj α W p₀ (k + 1)) := by
    calc
      (t : ℝ) * (renyiCapacity α W - genBAObj α W p₀ t)
          = ∑ _k ∈ Finset.range t, (renyiCapacity α W - genBAObj α W p₀ t) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range t, (renyiCapacity α W - genBAObj α W p₀ (k + 1)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : k + 1 ≤ t := Nat.succ_le_of_lt (Finset.mem_range.1 hk)
            linarith [hmono hk_le]
  rw [le_div_iff₀ (mul_pos hmin_pos ht_pos)]
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · have hmin_eq : min α 1 = α := min_eq_left hlt.le
    have hmax_eq : max (1 - α) 0 = 1 - α := max_eq_left (sub_nonneg.2 hlt.le)
    rw [hmin_eq, hmax_eq]
    have hsum_step :
        α * ∑ k ∈ Finset.range t, (renyiCapacity α W - genBAObj α W p₀ (k + 1)) ≤
          (pmfRenyiDiv 1 pStar p₀ - pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ t)) +
            (1 - α) * (genBAObj α W p₀ t - genBAObj α W p₀ 0) := by
      rw [Finset.mul_sum]
      calc
        ∑ k ∈ Finset.range t, α * (renyiCapacity α W - genBAObj α W p₀ (k + 1))
            ≤ ∑ k ∈ Finset.range t,
                ((pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ k) -
                    pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ (k + 1))) +
                  (1 - α) * (genBAObj α W p₀ (k + 1) - genBAObj α W p₀ k)) :=
              Finset.sum_le_sum fun k _ ↦ lyapunov_step_lt_one hα hlt W p₀ pStar hp₀ hpStar k
        _ = (∑ k ∈ Finset.range t,
                (pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ k) -
                  pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ (k + 1)))) +
              (1 - α) * ∑ k ∈ Finset.range t, (genBAObj α W p₀ (k + 1) - genBAObj α W p₀ k) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = (pmfRenyiDiv 1 pStar p₀ - pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ t)) +
              (1 - α) * (genBAObj α W p₀ t - genBAObj α W p₀ 0) := by
              rw [sum_telescope_sub (fun k ↦ pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ k)) t,
                genBAInputIter_zero]
              have hI_tel :
                  ∑ k ∈ Finset.range t, (genBAObj α W p₀ (k + 1) - genBAObj α W p₀ k) =
                    genBAObj α W p₀ t - genBAObj α W p₀ 0 := by
                have h := sum_telescope_sub (fun k ↦ -genBAObj α W p₀ k) t
                simp only [neg_sub_neg] at h
                linarith
              rw [hI_tel]
    have hI0_nn : 0 ≤ genBAObj α W p₀ 0 := by
      rw [genBAObj_eq_pmfSibsonMutualInfo hα.le]
      exact pmfSibsonMutualInfo_nonneg hα.le _ W
    have hIt_le : genBAObj α W p₀ t ≤ renyiCapacity α W := genBAObj_le_renyiCapacity hα.le W p₀ t
    have h1α_pos : 0 ≤ 1 - α := sub_nonneg.2 hlt.le
    have hmul_sum := mul_le_mul_of_nonneg_left hsum_ge hα.le
    nlinarith
  · have hmin_eq : min (1 : ℝ) 1 = 1 := min_self 1
    have hmax_eq : max (1 - (1 : ℝ)) 0 = 0 := by norm_num
    rw [hmin_eq, hmax_eq, zero_mul, add_zero, one_mul]
    have hsum_step :
        ∑ k ∈ Finset.range t, (renyiCapacity 1 W - genBAObj 1 W p₀ (k + 1)) ≤
          pmfRenyiDiv 1 pStar p₀ - pmfRenyiDiv 1 pStar (genBAInputIter 1 W p₀ t) := by
      calc
        ∑ k ∈ Finset.range t, (renyiCapacity 1 W - genBAObj 1 W p₀ (k + 1))
            ≤ ∑ k ∈ Finset.range t,
                (pmfRenyiDiv 1 pStar (genBAInputIter 1 W p₀ k) -
                  pmfRenyiDiv 1 pStar (genBAInputIter 1 W p₀ (k + 1))) :=
              Finset.sum_le_sum fun k _ ↦ lyapunov_step_one W p₀ pStar hp₀ hpStar k
        _ = pmfRenyiDiv 1 pStar p₀ - pmfRenyiDiv 1 pStar (genBAInputIter 1 W p₀ t) := by
              rw [sum_telescope_sub (fun k ↦ pmfRenyiDiv 1 pStar (genBAInputIter 1 W p₀ k)) t,
                genBAInputIter_zero]
    linarith
  · have hmin_eq : min α 1 = 1 := min_eq_right hgt.le
    have hmax_eq : max (1 - α) 0 = 0 := max_eq_right (sub_nonpos.2 hgt.le)
    rw [hmin_eq, hmax_eq, zero_mul, add_zero, one_mul]
    have hsum_step :
        ∑ k ∈ Finset.range t, (renyiCapacity α W - genBAObj α W p₀ (k + 1)) ≤
          pmfRenyiDiv 1 pStar p₀ - pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ t) := by
      calc
        ∑ k ∈ Finset.range t, (renyiCapacity α W - genBAObj α W p₀ (k + 1))
            ≤ ∑ k ∈ Finset.range t,
                (pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ k) -
                  pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ (k + 1))) :=
              Finset.sum_le_sum fun k _ ↦ lyapunov_step_one_lt hgt W p₀ pStar hp₀ hpStar k
        _ = pmfRenyiDiv 1 pStar p₀ - pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ t) := by
              rw [sum_telescope_sub (fun k ↦ pmfRenyiDiv 1 pStar (genBAInputIter α W p₀ k)) t,
                genBAInputIter_zero]
    linarith

/-- **Monotone convergence of the generalized Blahut–Arimoto algorithm to Rényi capacity**
(Arimoto 1976, Theorem 3): for every order $\alpha > 0$, every discrete channel
`W : DiscreteChannel X Y`, and every full-support initial distribution `p₀ : PMF X`, the objective
sequence `genBAObj α W p₀` converges to `renyiCapacity α W`. -/
theorem tendsto_genBAObj_renyiCapacity [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ}
    (hα : 0 < α) (W : DiscreteChannel X Y) (p₀ : PMF X) (hp₀ : ∀ x, p₀ x ≠ 0) :
    Tendsto (genBAObj α W p₀) atTop (nhds (renyiCapacity α W)) := by
  obtain ⟨pStar, hpStar⟩ := exists_pmfSibsonMutualInfo_eq_renyiCapacity hα.le W
  set M := (pmfRenyiDiv 1 pStar p₀ + max (1 - α) 0 * renyiCapacity α W) / min α 1
  have hupper : Tendsto (fun t : ℕ ↦ renyiCapacity α W - M / (t : ℝ)) atTop
      (nhds (renyiCapacity α W)) := by
    have h0 : Tendsto (fun t : ℕ ↦ M / (t : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat M
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hupper tendsto_const_nhds ?_ ?_
  · refine (Filter.eventually_ge_atTop 1).mono fun t ht ↦ ?_
    have hbound := renyiCapacity_sub_genBAObj_le_of_pos hα W p₀ pStar hp₀ hpStar
      (Nat.succ_le_iff.1 ht)
    have hdiv_eq :
        (pmfRenyiDiv 1 pStar p₀ + max (1 - α) 0 * renyiCapacity α W) / (min α 1 * (t : ℝ)) =
          M / (t : ℝ) := by
      dsimp only [M]
      rw [div_div]
    rw [hdiv_eq] at hbound
    linarith
  · exact Filter.Eventually.of_forall fun t ↦ genBAObj_le_renyiCapacity hα.le W p₀ t

end Papers.arxiv_2510_06622
