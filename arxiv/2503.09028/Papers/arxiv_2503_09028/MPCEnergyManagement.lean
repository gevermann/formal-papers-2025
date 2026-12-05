module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, "Degradation-based Energy
   Management for Microgrids in the Presence of Energy Storage Elements", arXiv:2503.09028 (v1),
   https://arxiv.org/abs/2503.09028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_09028.Preliminaries

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Model Predictive Energy Management and Distributed Dual Decomposition

Formalization of the centralized heuristics-based Model Predictive Energy Management (MPEM)
problem and distributed multi-PGM/PCM dual decomposition from Chapter 5 of Satish Vedula,
*Degradation-based Energy Management for Microgrids in the Presence of Energy Storage Elements*
(`arXiv:2503.09028v1`).

## Main declarations

- `mpemFeasibleSet`, `mpemObjective`, `convex_mpemFeasibleSet`, `isClosed_mpemFeasibleSet`,
  `isCompact_mpemFeasibleSet`, `continuous_mpemObjective`, `convexOn_mpemObjective`,
  `strongConvexOn_mpemObjective`, `exists_isMinOn_mpem`, `unique_isMinOn_mpem_of_beta_pos`,
  `mpem_feasible_nontrivial_witness`: centralized MPEM polytope, quadratic objective, existence,
  uniqueness under `β > 0`, and intended-domain non-vacuity witness.
- `mpcLagrangian`, `mpcLagrangian_separable`, `IsNodeMin`, `mpcLagrangian_isMin_iff_nodal`,
  `mpc_weak_duality`, `mpcPowerResidual`, `mpcDualAscentStep`, `mpcDualFun`,
  `mpcDualFun_supergradient`, `concaveOn_mpcDualFun`, `mpc_zero_residual_optimal`:
  distributed Lagrangian, exact dual decomposition, weak duality, supergradient/concavity, and
  zero-residual strong duality (KKT sufficiency).
- `pgmNodeCost`, `pcmNodeCost`, `pgmNodeMin_variational`, `pgmNodeMin_lipschitz`,
  `pgmNodeMin_unique`, `pcmNodeMin_lipschitz`, `pcmNodeMin_unique`: quadratic PGM and PCM nodal
  uniqueness and Lipschitz sensitivity with respect to the dual multiplier.

## Source correspondence

From `chapter5.tex` (`arXiv:2503.09028v1`):
- Lines 116-157 (`\label{ramp-limitations}`, `\label{safety-cons}`, `\label{soc-balance}`,
  `\label{power-balance}`, `\label{MPEM_prb}`): Part 1 centralized MPEM formulation and theory.
- Lines 359-471 (`\label{MPC_main}`, `\label{Full_MPC}`, `\label{Lagrangian_MPC}`,
  `\label{Iteration_Updates_1}`, `\label{eqn:dual_ascent1}`, `\label{Iteration_Updates}`,
  `\label{PGM_Node}`, `\label{PCM_Node}`): Part 2 distributed multi-PGM/PCM dual decomposition.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_09028

open Real Set Finset
open scoped RealInnerProductSpace BigOperators

/-! ### Part 1: Centralized Heuristics-Based MPC Problem -/

section CentralizedMPEM

variable {h : ℕ}

/-- Feasible polytope for the centralized heuristics-based MPEM problem over horizon `h`,
consisting of `(p_g, p_b, q)` satisfying ramp limits, safety box bounds, discrete SoC dynamics,
and instantaneous power balance. -/
def mpemFeasibleSet
    (p_g_prev p_b_prev q_init p_L r_g r_b p_g_min p_g_max p_b_min p_b_max q_min q_max κ : ℝ) :
    Set (EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h)) :=
  {x |
    ((h0 : 0 < h) → |x.1 ⟨0, h0⟩ - p_g_prev| ≤ r_g) ∧
    (∀ k : Fin h, (hk : k.val + 1 < h) → |x.1 ⟨k.val + 1, hk⟩ - x.1 k| ≤ r_g) ∧
    ((h0 : 0 < h) → |x.2.1 ⟨0, h0⟩ - p_b_prev| ≤ r_b) ∧
    (∀ k : Fin h, (hk : k.val + 1 < h) → |x.2.1 ⟨k.val + 1, hk⟩ - x.2.1 k| ≤ r_b) ∧
    (∀ k : Fin h, p_g_min ≤ x.1 k ∧ x.1 k ≤ p_g_max) ∧
    (∀ k : Fin h, p_b_min ≤ x.2.1 k ∧ x.2.1 k ≤ p_b_max) ∧
    (∀ k : Fin h, q_min ≤ x.2.2 k ∧ x.2.2 k ≤ q_max) ∧
    ((h0 : 0 < h) → x.2.2 ⟨0, h0⟩ = q_init) ∧
    (∀ k : Fin h, (hk : k.val + 1 < h) → x.2.2 ⟨k.val + 1, hk⟩ = x.2.2 k - κ * x.2.1 k) ∧
    (∀ k : Fin h, x.1 k + x.2.1 k = p_L)}

theorem mpemFeasibleSet_def
    (p_g_prev p_b_prev q_init p_L r_g r_b p_g_min p_g_max p_b_min p_b_max q_min q_max κ : ℝ) :
    mpemFeasibleSet (h := h) p_g_prev p_b_prev q_init p_L r_g r_b
        p_g_min p_g_max p_b_min p_b_max q_min q_max κ =
      {x |
        ((h0 : 0 < h) → |x.1 ⟨0, h0⟩ - p_g_prev| ≤ r_g) ∧
        (∀ k : Fin h, (hk : k.val + 1 < h) → |x.1 ⟨k.val + 1, hk⟩ - x.1 k| ≤ r_g) ∧
        ((h0 : 0 < h) → |x.2.1 ⟨0, h0⟩ - p_b_prev| ≤ r_b) ∧
        (∀ k : Fin h, (hk : k.val + 1 < h) → |x.2.1 ⟨k.val + 1, hk⟩ - x.2.1 k| ≤ r_b) ∧
        (∀ k : Fin h, p_g_min ≤ x.1 k ∧ x.1 k ≤ p_g_max) ∧
        (∀ k : Fin h, p_b_min ≤ x.2.1 k ∧ x.2.1 k ≤ p_b_max) ∧
        (∀ k : Fin h, q_min ≤ x.2.2 k ∧ x.2.2 k ≤ q_max) ∧
        ((h0 : 0 < h) → x.2.2 ⟨0, h0⟩ = q_init) ∧
        (∀ k : Fin h, (hk : k.val + 1 < h) → x.2.2 ⟨k.val + 1, hk⟩ = x.2.2 k - κ * x.2.1 k) ∧
        (∀ k : Fin h, x.1 k + x.2.1 k = p_L)} := by rfl

/-- Quadratic objective function of the centralized heuristics-based MPEM problem. -/
noncomputable def mpemObjective (β γ_p γ_q : ℝ) (p_g_r q_0 : EuclideanSpace ℝ (Fin h))
    (x : EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h)) : ℝ :=
  (β / 2) * ‖x.1 - p_g_r‖ ^ 2 + (γ_p / 2) * ‖x.2.1‖ ^ 2 + (γ_q / 2) * ‖x.2.2 - q_0‖ ^ 2

theorem mpemObjective_def (β γ_p γ_q : ℝ) (p_g_r q_0 : EuclideanSpace ℝ (Fin h))
    (x : EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h)) :
    mpemObjective β γ_p γ_q p_g_r q_0 x =
      (β / 2) * ‖x.1 - p_g_r‖ ^ 2 + (γ_p / 2) * ‖x.2.1‖ ^ 2 +
        (γ_q / 2) * ‖x.2.2 - q_0‖ ^ 2 := by rfl

private lemma abs_convex_comb_le {a b u v r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : |u| ≤ r) (hv : |v| ≤ r) : |a * u + b * v| ≤ r := by
  calc |a * u + b * v|
      ≤ |a * u| + |b * v| := abs_add_le _ _
    _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hu ha)
        (mul_le_mul_of_nonneg_left hv hb)
    _ = r := by rw [← add_mul, hab, one_mul]

private lemma box_convex_comb {a b u v lo hi : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : lo ≤ u ∧ u ≤ hi) (hv : lo ≤ v ∧ v ≤ hi) :
    lo ≤ a * u + b * v ∧ a * u + b * v ≤ hi :=
  ⟨by linarith [mul_le_mul_of_nonneg_left hu.1 ha, mul_le_mul_of_nonneg_left hv.1 hb,
        show a * lo + b * lo = lo by linear_combination lo * hab],
   by linarith [mul_le_mul_of_nonneg_left hu.2 ha, mul_le_mul_of_nonneg_left hv.2 hb,
        show a * hi + b * hi = hi by linear_combination hi * hab]⟩

private lemma norm_sq_convex_comb_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v c : E) {a b : ℝ} (hab : a + b = 1) :
    ‖(a • u + b • v) - c‖ ^ 2 = a * ‖u - c‖ ^ 2 + b * ‖v - c‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  have h1 : (a • u + b • v) - c = a • (u - c) + b • (v - c) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  have h2 : (u - c) - (v - c) = u - v := by abel
  rw [h1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
  have h3 : ‖u - v‖ ^ 2 = ‖u - c‖ ^ 2 - 2 * ⟪u - c, v - c⟫ + ‖v - c‖ ^ 2 := by
    rw [← h2, norm_sub_sq_real]
  simp only [conj_trivial]
  rw [h3]
  linear_combination (a * ‖u - c‖ ^ 2 + b * ‖v - c‖ ^ 2) * hab

private lemma coord_norm_bound {v : EuclideanSpace ℝ (Fin h)} {lo hi : ℝ}
    (hv : ∀ k : Fin h, lo ≤ v k ∧ v k ≤ hi) :
    ‖v‖ ≤ Real.sqrt (h : ℝ) * max |lo| |hi| := by
  set M : ℝ := max |lo| |hi|
  have hM : 0 ≤ M := le_trans (abs_nonneg lo) (le_max_left _ _)
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (h : ℝ) * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg h)]
    calc ∑ k : Fin h, ‖v k‖ ^ 2
        ≤ ∑ _k : Fin h, M ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [Real.norm_eq_abs]
          have habs : |v k| ≤ M := abs_le.mpr
            ⟨le_trans (by linarith [neg_abs_le lo, le_max_left |lo| |hi|]) (hv k).1,
             le_trans (hv k).2 (le_trans (le_abs_self hi) (le_max_right _ _))⟩
          nlinarith [abs_nonneg (v k)]
      _ = (h : ℝ) * M ^ 2 := by simp
  nlinarith [norm_nonneg v, mul_nonneg (Real.sqrt_nonneg (h : ℝ)) hM]

private lemma max_sq_le_add_sq (u v : ℝ) : (max u v) ^ 2 ≤ u ^ 2 + v ^ 2 := by
  rcases le_total u v with hle | hle
  · rw [max_eq_right hle]; nlinarith [sq_nonneg u]
  · rw [max_eq_left hle]; nlinarith [sq_nonneg v]

private lemma isClosed_setOf_forall {α : Type*} [TopologicalSpace α] {ι : Sort*}
    {p : ι → α → Prop} (hp : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  simpa only [Set.ofPred_forall] using isClosed_iInter hp

private lemma isClosed_setOf_and {α : Type*} [TopologicalSpace α] {p q : α → Prop}
    (hp : IsClosed {x | p x}) (hq : IsClosed {x | q x}) : IsClosed {x | p x ∧ q x} :=
  hp.inter hq

/-- The centralized MPEM feasible polytope is convex. -/
theorem convex_mpemFeasibleSet
    (p_g_prev p_b_prev q_init p_L r_g r_b p_g_min p_g_max p_b_min p_b_max q_min q_max κ : ℝ) :
    Convex ℝ (mpemFeasibleSet (h := h) p_g_prev p_b_prev q_init p_L r_g r_b
      p_g_min p_g_max p_b_min p_b_max q_min q_max κ) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hxg0, hxg, hxb0, hxb, hxgb, hxbb, hxqb, hxq0, hxq, hxbal⟩
  rcases hy with ⟨hyg0, hyg, hyb0, hyb, hygb, hybb, hyqb, hyq0, hyq, hybal⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    rw [show (a • x + b • y).1 ⟨0, h0⟩ - p_g_prev =
        a * (x.1 ⟨0, h0⟩ - p_g_prev) + b * (y.1 ⟨0, h0⟩ - p_g_prev) by
      simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination p_g_prev * hab]
    exact abs_convex_comb_le ha hb hab (hxg0 h0) (hyg0 h0)
  · intro k hk
    rw [show (a • x + b • y).1 ⟨k.val + 1, hk⟩ - (a • x + b • y).1 k =
        a * (x.1 ⟨k.val + 1, hk⟩ - x.1 k) + b * (y.1 ⟨k.val + 1, hk⟩ - y.1 k) by
      simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring]
    exact abs_convex_comb_le ha hb hab (hxg k hk) (hyg k hk)
  · intro h0
    rw [show (a • x + b • y).2.1 ⟨0, h0⟩ - p_b_prev =
        a * (x.2.1 ⟨0, h0⟩ - p_b_prev) + b * (y.2.1 ⟨0, h0⟩ - p_b_prev) by
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      linear_combination p_b_prev * hab]
    exact abs_convex_comb_le ha hb hab (hxb0 h0) (hyb0 h0)
  · intro k hk
    rw [show (a • x + b • y).2.1 ⟨k.val + 1, hk⟩ - (a • x + b • y).2.1 k =
        a * (x.2.1 ⟨k.val + 1, hk⟩ - x.2.1 k) + b * (y.2.1 ⟨k.val + 1, hk⟩ - y.2.1 k) by
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]; ring]
    exact abs_convex_comb_le ha hb hab (hxb k hk) (hyb k hk)
  · intro k
    simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact box_convex_comb ha hb hab (hxgb k) (hygb k)
  · intro k
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact box_convex_comb ha hb hab (hxbb k) (hybb k)
  · intro k
    simp only [Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact box_convex_comb ha hb hab (hxqb k) (hyqb k)
  · intro h0
    simp only [Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hxq0 h0, hyq0 h0]
    linear_combination q_init * hab
  · intro k hk
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, hxq k hk, hyq k hk]
    ring
  · intro k
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    linear_combination a * hxbal k + b * hybal k + p_L * hab

/-- The centralized MPEM feasible polytope is closed. -/
theorem isClosed_mpemFeasibleSet
    (p_g_prev p_b_prev q_init p_L r_g r_b p_g_min p_g_max p_b_min p_b_max q_min q_max κ : ℝ) :
    IsClosed (mpemFeasibleSet (h := h) p_g_prev p_b_prev q_init p_L r_g r_b
      p_g_min p_g_max p_b_min p_b_max q_min q_max κ) := by
  have cg : ∀ k : Fin h, Continuous (fun x : EuclideanSpace ℝ (Fin h) ×
      EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h) ↦ (x.1 k : ℝ)) :=
    fun k ↦ (EuclideanSpace.proj k).continuous.comp continuous_fst
  have cb : ∀ k : Fin h, Continuous (fun x : EuclideanSpace ℝ (Fin h) ×
      EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h) ↦ (x.2.1 k : ℝ)) :=
    fun k ↦ (EuclideanSpace.proj k).continuous.comp (continuous_fst.comp continuous_snd)
  have cq : ∀ k : Fin h, Continuous (fun x : EuclideanSpace ℝ (Fin h) ×
      EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h) ↦ (x.2.2 k : ℝ)) :=
    fun k ↦ (EuclideanSpace.proj k).continuous.comp (continuous_snd.comp continuous_snd)
  rw [mpemFeasibleSet_def]
  apply isClosed_setOf_and
  · exact isClosed_setOf_forall fun h0 ↦
      isClosed_le (((cg ⟨0, h0⟩).sub continuous_const).abs) continuous_const
  apply isClosed_setOf_and
  · exact isClosed_setOf_forall fun k ↦ isClosed_setOf_forall fun hk ↦
      isClosed_le (((cg ⟨k.val + 1, hk⟩).sub (cg k)).abs) continuous_const
  apply isClosed_setOf_and
  · exact isClosed_setOf_forall fun h0 ↦
      isClosed_le (((cb ⟨0, h0⟩).sub continuous_const).abs) continuous_const
  apply isClosed_setOf_and
  · exact isClosed_setOf_forall fun k ↦ isClosed_setOf_forall fun hk ↦
      isClosed_le (((cb ⟨k.val + 1, hk⟩).sub (cb k)).abs) continuous_const
  apply isClosed_setOf_and
  · exact isClosed_setOf_forall fun k ↦
      (isClosed_le continuous_const (cg k)).inter (isClosed_le (cg k) continuous_const)
  apply isClosed_setOf_and
  · exact isClosed_setOf_forall fun k ↦
      (isClosed_le continuous_const (cb k)).inter (isClosed_le (cb k) continuous_const)
  apply isClosed_setOf_and
  · exact isClosed_setOf_forall fun k ↦
      (isClosed_le continuous_const (cq k)).inter (isClosed_le (cq k) continuous_const)
  apply isClosed_setOf_and
  · exact isClosed_setOf_forall fun h0 ↦ isClosed_eq (cq ⟨0, h0⟩) continuous_const
  apply isClosed_setOf_and
  · exact isClosed_setOf_forall fun k ↦ isClosed_setOf_forall fun hk ↦
      isClosed_eq (cq ⟨k.val + 1, hk⟩) ((cq k).sub (continuous_const.mul (cb k)))
  exact isClosed_setOf_forall fun k ↦ isClosed_eq ((cg k).add (cb k)) continuous_const

/-- The centralized MPEM feasible polytope is compact. -/
theorem isCompact_mpemFeasibleSet
    (p_g_prev p_b_prev q_init p_L r_g r_b p_g_min p_g_max p_b_min p_b_max q_min q_max κ : ℝ) :
    IsCompact (mpemFeasibleSet (h := h) p_g_prev p_b_prev q_init p_L r_g r_b
      p_g_min p_g_max p_b_min p_b_max q_min q_max κ) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_mpemFeasibleSet p_g_prev p_b_prev q_init p_L r_g r_b
      p_g_min p_g_max p_b_min p_b_max q_min q_max κ) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin h) ×
    EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h))]
  set R : ℝ := Real.sqrt (h : ℝ) *
    max (max |p_g_min| |p_g_max|) (max (max |p_b_min| |p_b_max|) (max |q_min| |q_max|))
  refine ⟨R, fun x hx ↦ ?_⟩
  rcases hx with ⟨_, _, _, _, hgb, hbb, hqb, _, _, _⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
  exact max_le
    (le_trans (coord_norm_bound hgb)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)))
    (max_le
      (le_trans (coord_norm_bound hbb)
        (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _))
          (Real.sqrt_nonneg _)))
      (le_trans (coord_norm_bound hqb)
        (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _))
          (Real.sqrt_nonneg _))))

/-- The centralized MPEM quadratic objective is continuous. -/
theorem continuous_mpemObjective (β γ_p γ_q : ℝ) (p_g_r q_0 : EuclideanSpace ℝ (Fin h)) :
    Continuous (mpemObjective β γ_p γ_q p_g_r q_0) := by
  rw [show mpemObjective β γ_p γ_q p_g_r q_0 = fun x ↦
    (β / 2) * ‖x.1 - p_g_r‖ ^ 2 + (γ_p / 2) * ‖x.2.1‖ ^ 2 + (γ_q / 2) * ‖x.2.2 - q_0‖ ^ 2 by rfl]
  fun_prop

/-- The centralized MPEM objective is strongly convex with modulus `min β (min γ_p γ_q)` for all
nonnegative weights `β, γ_p, γ_q ≥ 0` (strictly positive when `0 < β, 0 < γ_p, 0 < γ_q`). -/
theorem strongConvexOn_mpemObjective {β γ_p γ_q : ℝ}
    (hβ : 0 ≤ β) (hγp : 0 ≤ γ_p) (hγq : 0 ≤ γ_q) (p_g_r q_0 : EuclideanSpace ℝ (Fin h)) :
    StrongConvexOn Set.univ (min β (min γ_p γ_q)) (mpemObjective β γ_p γ_q p_g_r q_0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [mpemObjective_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  have h1 := norm_sq_convex_comb_sub x.1 y.1 p_g_r hab
  have h2 := norm_sq_convex_comb_sub x.2.1 y.2.1 0 hab
  have h3 := norm_sq_convex_comb_sub x.2.2 y.2.2 q_0 hab
  simp only [sub_zero] at h2
  rw [h1, h2, h3]
  set m : ℝ := min β (min γ_p γ_q)
  have hm0 : 0 ≤ m := le_min hβ (le_min hγp hγq)
  have hnorm_sq : ‖x - y‖ ^ 2 ≤ ‖x.1 - y.1‖ ^ 2 + ‖x.2.1 - y.2.1‖ ^ 2 + ‖x.2.2 - y.2.2‖ ^ 2 := by
    rw [Prod.norm_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub]
    linarith [max_sq_le_add_sq ‖x.1 - y.1‖ (max ‖x.2.1 - y.2.1‖ ‖x.2.2 - y.2.2‖),
      max_sq_le_add_sq ‖x.2.1 - y.2.1‖ ‖x.2.2 - y.2.2‖]
  have hquad : m / 2 * ‖x - y‖ ^ 2 ≤
      (β / 2) * ‖x.1 - y.1‖ ^ 2 + (γ_p / 2) * ‖x.2.1 - y.2.1‖ ^ 2 +
        (γ_q / 2) * ‖x.2.2 - y.2.2‖ ^ 2 := by
    have hmul1 := mul_le_mul_of_nonneg_left hnorm_sq (show 0 ≤ m / 2 by linarith)
    have hq1 := mul_le_mul_of_nonneg_right
      (show m / 2 ≤ β / 2 by linarith [min_le_left β (min γ_p γ_q)]) (sq_nonneg ‖x.1 - y.1‖)
    have hq2 := mul_le_mul_of_nonneg_right
      (show m / 2 ≤ γ_p / 2 by
        linarith [le_trans (min_le_right β (min γ_p γ_q)) (min_le_left γ_p γ_q)])
      (sq_nonneg ‖x.2.1 - y.2.1‖)
    have hq3 := mul_le_mul_of_nonneg_right
      (show m / 2 ≤ γ_q / 2 by
        linarith [le_trans (min_le_right β (min γ_p γ_q)) (min_le_right γ_p γ_q)])
      (sq_nonneg ‖x.2.2 - y.2.2‖)
    linarith
  linarith [mul_le_mul_of_nonneg_left hquad (mul_nonneg ha hb)]

/-- The centralized MPEM objective is convex for all nonnegative weights `β, γ_p, γ_q ≥ 0`. -/
theorem convexOn_mpemObjective {β γ_p γ_q : ℝ}
    (hβ : 0 ≤ β) (hγp : 0 ≤ γ_p) (hγq : 0 ≤ γ_q) (p_g_r q_0 : EuclideanSpace ℝ (Fin h)) :
    ConvexOn ℝ Set.univ (mpemObjective β γ_p γ_q p_g_r q_0) := by
  rw [← strongConvexOn_zero]
  exact (strongConvexOn_mpemObjective hβ hγp hγq p_g_r q_0).mono (le_min hβ (le_min hγp hγq))

/-- Whenever the centralized MPEM feasible polytope is nonempty, a global minimizer exists. -/
theorem exists_isMinOn_mpem
    {p_g_prev p_b_prev q_init p_L r_g r_b p_g_min p_g_max p_b_min p_b_max q_min q_max κ : ℝ}
    (β γ_p γ_q : ℝ) (p_g_r q_0 : EuclideanSpace ℝ (Fin h))
    (hne : (mpemFeasibleSet (h := h) p_g_prev p_b_prev q_init p_L r_g r_b
      p_g_min p_g_max p_b_min p_b_max q_min q_max κ).Nonempty) :
    ∃ x ∈ mpemFeasibleSet (h := h) p_g_prev p_b_prev q_init p_L r_g r_b
        p_g_min p_g_max p_b_min p_b_max q_min q_max κ,
      IsMinOn (mpemObjective β γ_p γ_q p_g_r q_0)
        (mpemFeasibleSet (h := h) p_g_prev p_b_prev q_init p_L r_g r_b
          p_g_min p_g_max p_b_min p_b_max q_min q_max κ) x :=
  (isCompact_mpemFeasibleSet p_g_prev p_b_prev q_init p_L r_g r_b
    p_g_min p_g_max p_b_min p_b_max q_min q_max κ).exists_isMinOn hne
    (continuous_mpemObjective β γ_p γ_q p_g_r q_0).continuousOn

/-- Whenever `0 < β` and `0 ≤ γ_p, γ_q`, the global minimizer of the centralized MPEM problem is
unique (including scenarios where `γ_p = 0` or `γ_q = 0`, since power balance determines `p_b`
from `p_g` and the discrete SoC recursion determines `q` from `q_init` and `p_b`). -/
theorem unique_isMinOn_mpem_of_beta_pos
    {p_g_prev p_b_prev q_init p_L r_g r_b p_g_min p_g_max p_b_min p_b_max q_min q_max κ : ℝ}
    {β γ_p γ_q : ℝ} (hβ : 0 < β) (hγp : 0 ≤ γ_p) (hγq : 0 ≤ γ_q)
    (p_g_r q_0 : EuclideanSpace ℝ (Fin h))
    {x y : EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h)}
    (hx : x ∈ mpemFeasibleSet (h := h) p_g_prev p_b_prev q_init p_L r_g r_b
      p_g_min p_g_max p_b_min p_b_max q_min q_max κ)
    (hy : y ∈ mpemFeasibleSet (h := h) p_g_prev p_b_prev q_init p_L r_g r_b
      p_g_min p_g_max p_b_min p_b_max q_min q_max κ)
    (hminx : IsMinOn (mpemObjective β γ_p γ_q p_g_r q_0)
      (mpemFeasibleSet (h := h) p_g_prev p_b_prev q_init p_L r_g r_b
        p_g_min p_g_max p_b_min p_b_max q_min q_max κ) x)
    (hminy : IsMinOn (mpemObjective β γ_p γ_q p_g_r q_0)
      (mpemFeasibleSet (h := h) p_g_prev p_b_prev q_init p_L r_g r_b
        p_g_min p_g_max p_b_min p_b_max q_min q_max κ) y) :
    x = y := by
  let z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hz := convex_mpemFeasibleSet p_g_prev p_b_prev q_init p_L r_g r_b
    p_g_min p_g_max p_b_min p_b_max q_min q_max κ hx hy
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hle_xy : mpemObjective β γ_p γ_q p_g_r q_0 x ≤ mpemObjective β γ_p γ_q p_g_r q_0 y :=
    hminx hy
  have hle_yx : mpemObjective β γ_p γ_q p_g_r q_0 y ≤ mpemObjective β γ_p γ_q p_g_r q_0 x :=
    hminy hx
  have hle_xz : mpemObjective β γ_p γ_q p_g_r q_0 x ≤ mpemObjective β γ_p γ_q p_g_r q_0 z :=
    hminx hz
  have hmid : mpemObjective β γ_p γ_q p_g_r q_0 z =
      (1 / 2 : ℝ) * mpemObjective β γ_p γ_q p_g_r q_0 x +
      (1 / 2 : ℝ) * mpemObjective β γ_p γ_q p_g_r q_0 y -
      (β / 8) * ‖x.1 - y.1‖ ^ 2 - (γ_p / 8) * ‖x.2.1 - y.2.1‖ ^ 2 -
      (γ_q / 8) * ‖x.2.2 - y.2.2‖ ^ 2 := by
    simp only [z, mpemObjective_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    have h1 := norm_sq_convex_comb_sub x.1 y.1 p_g_r (a := 1 / 2) (b := 1 / 2) (by norm_num)
    have h2 := norm_sq_convex_comb_sub x.2.1 y.2.1 0 (a := 1 / 2) (b := 1 / 2) (by norm_num)
    have h3 := norm_sq_convex_comb_sub x.2.2 y.2.2 q_0 (a := 1 / 2) (b := 1 / 2) (by norm_num)
    simp only [sub_zero] at h2
    rw [h1, h2, h3]; ring
  have hpg_sq : ‖x.1 - y.1‖ ^ 2 = 0 := by
    have hmul0 : (β / 8) * ‖x.1 - y.1‖ ^ 2 = 0 := le_antisymm
      (by linarith [mul_nonneg (show 0 ≤ γ_p / 8 by linarith) (sq_nonneg ‖x.2.1 - y.2.1‖),
        mul_nonneg (show 0 ≤ γ_q / 8 by linarith) (sq_nonneg ‖x.2.2 - y.2.2‖)])
      (mul_nonneg (by linarith) (sq_nonneg _))
    rcases mul_eq_zero.mp hmul0 with hβ0 | hsq0
    · linarith
    · exact hsq0
  have hpg_eq : x.1 = y.1 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hpg_sq))
  rcases hx with ⟨_, _, _, _, _, _, _, hxq0, hxq, hxbal⟩
  rcases hy with ⟨_, _, _, _, _, _, _, hyq0, hyq, hybal⟩
  have hpb_eq : x.2.1 = y.2.1 := by
    ext k
    have hpgk : x.1 k = y.1 k := congr_arg (fun v : EuclideanSpace ℝ (Fin h) ↦ v k) hpg_eq
    linarith [hxbal k, hybal k]
  have hq_eq : x.2.2 = y.2.2 := by
    ext k
    suffices ∀ m (hm : m < h), x.2.2 ⟨m, hm⟩ = y.2.2 ⟨m, hm⟩ from this k.val k.isLt
    intro m
    induction m with
    | zero => intro h0; rw [hxq0 h0, hyq0 h0]
    | succ m ih =>
      intro hm
      have hm' : m < h := Nat.lt_of_succ_lt hm
      have hpbk : x.2.1 ⟨m, hm'⟩ = y.2.1 ⟨m, hm'⟩ :=
        congr_arg (fun v : EuclideanSpace ℝ (Fin h) ↦ v ⟨m, hm'⟩) hpb_eq
      rw [hxq ⟨m, hm'⟩ hm, hyq ⟨m, hm'⟩ hm, ih hm', hpbk]
  exact Prod.ext hpg_eq (Prod.ext hpb_eq hq_eq)

/-- Intended-domain non-vacuity witness on a two-step horizon (`h = 2`) with physically realistic
limits (`0.2 ≤ p_g ≤ 28`, `-10 ≤ p_b ≤ 10`, `0.7 ≤ q ≤ 0.8`, `p_L = 15`, `q_init = 0.75`),
showing the MPEM feasible polytope contains at least two distinct feasible trajectories. -/
theorem mpem_feasible_nontrivial_witness :
    let S := mpemFeasibleSet (h := 2) 15 0 (0.75 : ℝ) 15 2 5 (0.2 : ℝ) 28 (-10) 10
      (0.7 : ℝ) (0.8 : ℝ) (0.001 : ℝ)
    ∃ x y, x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  dsimp only
  let x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (WithLp.toLp 2 ![15, 15], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0.75, 0.75])
  let y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (WithLp.toLp 2 ![14, 15], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0.75, 0.749])
  refine ⟨x, y, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ by norm_num [x], fun k hk ↦ ?_, fun _ ↦ by norm_num [x], fun k hk ↦ ?_,
      fun k ↦ by fin_cases k <;> norm_num [x], fun k ↦ by fin_cases k <;> norm_num [x],
      fun k ↦ by fin_cases k <;> norm_num [x], fun _ ↦ by norm_num [x], fun k hk ↦ ?_,
      fun k ↦ by fin_cases k <;> norm_num [x]⟩
    · fin_cases k
      · norm_num [x]
      · simp at hk
    · fin_cases k
      · norm_num [x]
      · simp at hk
    · fin_cases k
      · norm_num [x]
      · simp at hk
  · refine ⟨fun _ ↦ by norm_num [y], fun k hk ↦ ?_, fun _ ↦ by norm_num [y], fun k hk ↦ ?_,
      fun k ↦ by fin_cases k <;> norm_num [y], fun k ↦ by fin_cases k <;> norm_num [y],
      fun k ↦ by fin_cases k <;> norm_num [y], fun _ ↦ by norm_num [y], fun k hk ↦ ?_,
      fun k ↦ by fin_cases k <;> norm_num [y]⟩
    · fin_cases k
      · norm_num [y]
      · simp at hk
    · fin_cases k
      · norm_num [y]
      · simp at hk
    · fin_cases k
      · norm_num [y]
      · simp at hk
  · intro hxy
    have h0 := congr_arg
      (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) ↦ z.1 0) hxy
    norm_num [x, y] at h0

end CentralizedMPEM

/-! ### Part 2: Distributed Multi-PGM/PCM MPC and Dual Decomposition -/

section DistributedMPC

variable {n_g n_b h : ℕ}

/-- Coupled Lagrangian for the distributed multi-PGM / multi-PCM MPC problem with power-balance
multiplier `lam`. -/
noncomputable def mpcLagrangian
    (C_g : Fin n_g → EuclideanSpace ℝ (Fin h) → ℝ)
    (C_b : Fin n_b → EuclideanSpace ℝ (Fin h) → ℝ)
    (p_f : EuclideanSpace ℝ (Fin h))
    (p_g : Fin n_g → EuclideanSpace ℝ (Fin h))
    (p_b : Fin n_b → EuclideanSpace ℝ (Fin h))
    (lam : EuclideanSpace ℝ (Fin h)) : ℝ :=
  (∑ i : Fin n_g, C_g i (p_g i)) + (∑ j : Fin n_b, C_b j (p_b j)) +
    ⟪lam, (∑ i : Fin n_g, p_g i) + (∑ j : Fin n_b, p_b j) - p_f⟫

theorem mpcLagrangian_def
    (C_g : Fin n_g → EuclideanSpace ℝ (Fin h) → ℝ)
    (C_b : Fin n_b → EuclideanSpace ℝ (Fin h) → ℝ)
    (p_f : EuclideanSpace ℝ (Fin h))
    (p_g : Fin n_g → EuclideanSpace ℝ (Fin h))
    (p_b : Fin n_b → EuclideanSpace ℝ (Fin h))
    (lam : EuclideanSpace ℝ (Fin h)) :
    mpcLagrangian C_g C_b p_f p_g p_b lam =
      (∑ i : Fin n_g, C_g i (p_g i)) + (∑ j : Fin n_b, C_b j (p_b j)) +
        ⟪lam, (∑ i : Fin n_g, p_g i) + (∑ j : Fin n_b, p_b j) - p_f⟫ := by rfl

/-- Additive separability of the multi-PGM/PCM Lagrangian across generator and battery nodes. -/
theorem mpcLagrangian_separable
    (C_g : Fin n_g → EuclideanSpace ℝ (Fin h) → ℝ)
    (C_b : Fin n_b → EuclideanSpace ℝ (Fin h) → ℝ)
    (p_f : EuclideanSpace ℝ (Fin h))
    (p_g : Fin n_g → EuclideanSpace ℝ (Fin h))
    (p_b : Fin n_b → EuclideanSpace ℝ (Fin h))
    (lam : EuclideanSpace ℝ (Fin h)) :
    mpcLagrangian C_g C_b p_f p_g p_b lam =
      (∑ i : Fin n_g, (C_g i (p_g i) + ⟪lam, p_g i⟫)) +
      (∑ j : Fin n_b, (C_b j (p_b j) + ⟪lam, p_b j⟫)) - ⟪lam, p_f⟫ := by
  rw [mpcLagrangian_def, inner_sub_right, inner_add_right, inner_sum, inner_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- Nodal optimality predicate: `xStar` minimizes `x ↦ C x + ⟪lam, x⟫` over the local constraint
set `X`. -/
def IsNodeMin (C : EuclideanSpace ℝ (Fin h) → ℝ) (X : Set (EuclideanSpace ℝ (Fin h)))
    (lam xStar : EuclideanSpace ℝ (Fin h)) : Prop :=
  xStar ∈ X ∧ ∀ x ∈ X, C xStar + ⟪lam, xStar⟫ ≤ C x + ⟪lam, x⟫

@[simp]
theorem isNodeMin_iff (C : EuclideanSpace ℝ (Fin h) → ℝ) (X : Set (EuclideanSpace ℝ (Fin h)))
    (lam xStar : EuclideanSpace ℝ (Fin h)) :
    IsNodeMin C X lam xStar ↔
      xStar ∈ X ∧ ∀ x ∈ X, C xStar + ⟪lam, xStar⟫ ≤ C x + ⟪lam, x⟫ := by rfl

private lemma single_coord_le_of_sum_update_le {n : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin h) → ℝ) (u : Fin n → EuclideanSpace ℝ (Fin h))
    (i₀ : Fin n) (x : EuclideanSpace ℝ (Fin h))
    (hle : ∑ i : Fin n, f i (u i) ≤ ∑ i : Fin n, f i (Function.update u i₀ x i)) :
    f i₀ (u i₀) ≤ f i₀ x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hle
  have herase : ∑ i ∈ Finset.univ.erase i₀, f i (Function.update u i₀ x i) =
      ∑ i ∈ Finset.univ.erase i₀, f i (u i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [herase, Function.update_self] at hle
  linarith

/-- Exact dual decomposition: `(p_g_star, p_b_star)` minimizes `mpcLagrangian` jointly over the
product of local constraint sets iff each PGM node and each PCM node solves its nodal subproblem.
-/
theorem mpcLagrangian_isMin_iff_nodal
    (C_g : Fin n_g → EuclideanSpace ℝ (Fin h) → ℝ)
    (C_b : Fin n_b → EuclideanSpace ℝ (Fin h) → ℝ)
    (X_g : Fin n_g → Set (EuclideanSpace ℝ (Fin h)))
    (X_b : Fin n_b → Set (EuclideanSpace ℝ (Fin h)))
    (p_f lam : EuclideanSpace ℝ (Fin h))
    (p_g_star : Fin n_g → EuclideanSpace ℝ (Fin h))
    (p_b_star : Fin n_b → EuclideanSpace ℝ (Fin h)) :
    ((∀ i, p_g_star i ∈ X_g i) ∧ (∀ j, p_b_star j ∈ X_b j) ∧
      ∀ p_g p_b, (∀ i, p_g i ∈ X_g i) → (∀ j, p_b j ∈ X_b j) →
        mpcLagrangian C_g C_b p_f p_g_star p_b_star lam ≤
          mpcLagrangian C_g C_b p_f p_g p_b lam) ↔
    ((∀ i, IsNodeMin (C_g i) (X_g i) lam (p_g_star i)) ∧
      (∀ j, IsNodeMin (C_b j) (X_b j) lam (p_b_star j))) := by
  constructor
  · rintro ⟨hg_mem, hb_mem, hmin⟩
    refine ⟨fun i₀ ↦ ⟨hg_mem i₀, fun x hx ↦ ?_⟩, fun j₀ ↦ ⟨hb_mem j₀, fun y hy ↦ ?_⟩⟩
    · have hupd : ∀ i, Function.update p_g_star i₀ x i ∈ X_g i := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simpa using hx
        · simpa [Function.update_of_ne hi] using hg_mem i
      have hle := hmin (Function.update p_g_star i₀ x) p_b_star hupd hb_mem
      rw [mpcLagrangian_separable, mpcLagrangian_separable] at hle
      exact single_coord_le_of_sum_update_le (fun i v ↦ C_g i v + ⟪lam, v⟫) p_g_star i₀ x
        (by linarith)
    · have hupd : ∀ j, Function.update p_b_star j₀ y j ∈ X_b j := fun j ↦ by
        by_cases hj : j = j₀
        · subst hj; simpa using hy
        · simpa [Function.update_of_ne hj] using hb_mem j
      have hle := hmin p_g_star (Function.update p_b_star j₀ y) hg_mem hupd
      rw [mpcLagrangian_separable, mpcLagrangian_separable] at hle
      exact single_coord_le_of_sum_update_le (fun j v ↦ C_b j v + ⟪lam, v⟫) p_b_star j₀ y
        (by linarith)
  · rintro ⟨hgn, hbn⟩
    refine ⟨fun i ↦ (hgn i).1, fun j ↦ (hbn j).1, fun p_g p_b hg_mem hb_mem ↦ ?_⟩
    rw [mpcLagrangian_separable, mpcLagrangian_separable]
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hgn i).2 (p_g i) (hg_mem i),
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (hbn j).2 (p_b j) (hb_mem j)]

/-- Weak duality for the distributed multi-PGM/PCM MPC problem. -/
theorem mpc_weak_duality
    {C_g : Fin n_g → EuclideanSpace ℝ (Fin h) → ℝ}
    {C_b : Fin n_b → EuclideanSpace ℝ (Fin h) → ℝ}
    {X_g : Fin n_g → Set (EuclideanSpace ℝ (Fin h))}
    {X_b : Fin n_b → Set (EuclideanSpace ℝ (Fin h))}
    {p_f lam : EuclideanSpace ℝ (Fin h)}
    {p_g_star p_g : Fin n_g → EuclideanSpace ℝ (Fin h)}
    {p_b_star p_b : Fin n_b → EuclideanSpace ℝ (Fin h)}
    (hgn : ∀ i, IsNodeMin (C_g i) (X_g i) lam (p_g_star i))
    (hbn : ∀ j, IsNodeMin (C_b j) (X_b j) lam (p_b_star j))
    (hg_mem : ∀ i, p_g i ∈ X_g i) (hb_mem : ∀ j, p_b j ∈ X_b j)
    (hbal : (∑ i : Fin n_g, p_g i) + (∑ j : Fin n_b, p_b j) = p_f) :
    mpcLagrangian C_g C_b p_f p_g_star p_b_star lam ≤
      (∑ i : Fin n_g, C_g i (p_g i)) + (∑ j : Fin n_b, C_b j (p_b j)) := by
  calc mpcLagrangian C_g C_b p_f p_g_star p_b_star lam
      ≤ mpcLagrangian C_g C_b p_f p_g p_b lam :=
        ((mpcLagrangian_isMin_iff_nodal C_g C_b X_g X_b p_f lam p_g_star p_b_star).mpr
          ⟨hgn, hbn⟩).2.2 p_g p_b hg_mem hb_mem
    _ = (∑ i : Fin n_g, C_g i (p_g i)) + (∑ j : Fin n_b, C_b j (p_b j)) := by
        rw [mpcLagrangian_def, hbal, sub_self, inner_zero_right, add_zero]

/-- Power-balance residual `∑ i, p_g i + ∑ j, p_b j - p_f` driving the dual ascent update. -/
def mpcPowerResidual (p_f : EuclideanSpace ℝ (Fin h))
    (p_g : Fin n_g → EuclideanSpace ℝ (Fin h))
    (p_b : Fin n_b → EuclideanSpace ℝ (Fin h)) : EuclideanSpace ℝ (Fin h) :=
  (∑ i : Fin n_g, p_g i) + (∑ j : Fin n_b, p_b j) - p_f

theorem mpcPowerResidual_def (p_f : EuclideanSpace ℝ (Fin h))
    (p_g : Fin n_g → EuclideanSpace ℝ (Fin h))
    (p_b : Fin n_b → EuclideanSpace ℝ (Fin h)) :
    mpcPowerResidual p_f p_g p_b =
      (∑ i : Fin n_g, p_g i) + (∑ j : Fin n_b, p_b j) - p_f := by rfl

/-- Dual ascent multiplier update `lam + α • (∑ i, p_g i + ∑ j, p_b j - p_f)`. -/
def mpcDualAscentStep (α : ℝ) (p_f : EuclideanSpace ℝ (Fin h))
    (p_g : Fin n_g → EuclideanSpace ℝ (Fin h))
    (p_b : Fin n_b → EuclideanSpace ℝ (Fin h))
    (lam : EuclideanSpace ℝ (Fin h)) : EuclideanSpace ℝ (Fin h) :=
  lam + α • mpcPowerResidual p_f p_g p_b

theorem mpcDualAscentStep_def (α : ℝ) (p_f : EuclideanSpace ℝ (Fin h))
    (p_g : Fin n_g → EuclideanSpace ℝ (Fin h))
    (p_b : Fin n_b → EuclideanSpace ℝ (Fin h))
    (lam : EuclideanSpace ℝ (Fin h)) :
    mpcDualAscentStep α p_f p_g p_b lam = lam + α • mpcPowerResidual p_f p_g p_b := by rfl

/-- Dual function `d(lam) = L(p_g*(lam), p_b*(lam), lam)` evaluated at nodal minimizers. -/
noncomputable def mpcDualFun
    (C_g : Fin n_g → EuclideanSpace ℝ (Fin h) → ℝ)
    (C_b : Fin n_b → EuclideanSpace ℝ (Fin h) → ℝ)
    (p_f : EuclideanSpace ℝ (Fin h))
    (p_g_star : EuclideanSpace ℝ (Fin h) → Fin n_g → EuclideanSpace ℝ (Fin h))
    (p_b_star : EuclideanSpace ℝ (Fin h) → Fin n_b → EuclideanSpace ℝ (Fin h))
    (lam : EuclideanSpace ℝ (Fin h)) : ℝ :=
  mpcLagrangian C_g C_b p_f (p_g_star lam) (p_b_star lam) lam

theorem mpcDualFun_def
    (C_g : Fin n_g → EuclideanSpace ℝ (Fin h) → ℝ)
    (C_b : Fin n_b → EuclideanSpace ℝ (Fin h) → ℝ)
    (p_f : EuclideanSpace ℝ (Fin h))
    (p_g_star : EuclideanSpace ℝ (Fin h) → Fin n_g → EuclideanSpace ℝ (Fin h))
    (p_b_star : EuclideanSpace ℝ (Fin h) → Fin n_b → EuclideanSpace ℝ (Fin h))
    (lam : EuclideanSpace ℝ (Fin h)) :
    mpcDualFun C_g C_b p_f p_g_star p_b_star lam =
      mpcLagrangian C_g C_b p_f (p_g_star lam) (p_b_star lam) lam := by rfl

/-- Supergradient inequality for the dual function: the power-balance residual at `lam` is a
supergradient of `d` at `lam`, justifying the dual ascent direction. -/
theorem mpcDualFun_supergradient
    {C_g : Fin n_g → EuclideanSpace ℝ (Fin h) → ℝ}
    {C_b : Fin n_b → EuclideanSpace ℝ (Fin h) → ℝ}
    {X_g : Fin n_g → Set (EuclideanSpace ℝ (Fin h))}
    {X_b : Fin n_b → Set (EuclideanSpace ℝ (Fin h))}
    (p_f : EuclideanSpace ℝ (Fin h))
    {p_g_star : EuclideanSpace ℝ (Fin h) → Fin n_g → EuclideanSpace ℝ (Fin h)}
    {p_b_star : EuclideanSpace ℝ (Fin h) → Fin n_b → EuclideanSpace ℝ (Fin h)}
    (hopt : ∀ ν, (∀ i, IsNodeMin (C_g i) (X_g i) ν (p_g_star ν i)) ∧
      (∀ j, IsNodeMin (C_b j) (X_b j) ν (p_b_star ν j)))
    (lam mu : EuclideanSpace ℝ (Fin h)) :
    mpcDualFun C_g C_b p_f p_g_star p_b_star mu ≤
      mpcDualFun C_g C_b p_f p_g_star p_b_star lam +
        ⟪(∑ i : Fin n_g, p_g_star lam i) + (∑ j : Fin n_b, p_b_star lam j) - p_f,
          mu - lam⟫ := by
  have hmin_mu := ((mpcLagrangian_isMin_iff_nodal C_g C_b X_g X_b p_f mu
    (p_g_star mu) (p_b_star mu)).mpr (hopt mu)).2.2
    (p_g_star lam) (p_b_star lam)
    (fun i ↦ ((hopt lam).1 i).1) (fun j ↦ ((hopt lam).2 j).1)
  rw [mpcDualFun_def, mpcDualFun_def]
  calc mpcLagrangian C_g C_b p_f (p_g_star mu) (p_b_star mu) mu
      ≤ mpcLagrangian C_g C_b p_f (p_g_star lam) (p_b_star lam) mu := hmin_mu
    _ = mpcLagrangian C_g C_b p_f (p_g_star lam) (p_b_star lam) lam +
          ⟪(∑ i : Fin n_g, p_g_star lam i) + (∑ j : Fin n_b, p_b_star lam j) - p_f,
            mu - lam⟫ := by
        rw [mpcLagrangian_def, mpcLagrangian_def,
          real_inner_comm (mu - lam) ((∑ i, p_g_star lam i) + (∑ j, p_b_star lam j) - p_f),
          inner_sub_left]
        ring

/-- The dual function `mpcDualFun` is concave on the entire multiplier space. -/
theorem concaveOn_mpcDualFun
    {C_g : Fin n_g → EuclideanSpace ℝ (Fin h) → ℝ}
    {C_b : Fin n_b → EuclideanSpace ℝ (Fin h) → ℝ}
    {X_g : Fin n_g → Set (EuclideanSpace ℝ (Fin h))}
    {X_b : Fin n_b → Set (EuclideanSpace ℝ (Fin h))}
    (p_f : EuclideanSpace ℝ (Fin h))
    {p_g_star : EuclideanSpace ℝ (Fin h) → Fin n_g → EuclideanSpace ℝ (Fin h)}
    {p_b_star : EuclideanSpace ℝ (Fin h) → Fin n_b → EuclideanSpace ℝ (Fin h)}
    (hopt : ∀ ν, (∀ i, IsNodeMin (C_g i) (X_g i) ν (p_g_star ν i)) ∧
      (∀ j, IsNodeMin (C_b j) (X_b j) ν (p_b_star ν j))) :
    ConcaveOn ℝ Set.univ (mpcDualFun C_g C_b p_f p_g_star p_b_star) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  set lam := a • lam₁ + b • lam₂
  set d := mpcDualFun C_g C_b p_f p_g_star p_b_star
  set r := (∑ i : Fin n_g, p_g_star lam i) + (∑ j : Fin n_b, p_b_star lam j) - p_f
  have h1 : d lam₁ ≤ d lam + ⟪r, lam₁ - lam⟫ := mpcDualFun_supergradient p_f hopt lam lam₁
  have h2 : d lam₂ ≤ d lam + ⟪r, lam₂ - lam⟫ := mpcDualFun_supergradient p_f hopt lam lam₂
  have hcomb : a • (lam₁ - lam) + b • (lam₂ - lam) = 0 := by
    simp only [lam, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
  have hlin : a * ⟪r, lam₁ - lam⟫ + b * ⟪r, lam₂ - lam⟫ = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hcomb, inner_zero_right]
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
    show a * d lam + b * d lam = d lam by linear_combination d lam * hab]

/-- Zero-residual optimality (saddle-point / KKT sufficiency and strong duality): if the nodal
minimizers at `lam` satisfy power balance, then `(p_g_star lam, p_b_star lam)` is globally
primal-optimal, `lam` maximizes the dual function, and strong duality holds with zero gap. -/
theorem mpc_zero_residual_optimal
    {C_g : Fin n_g → EuclideanSpace ℝ (Fin h) → ℝ}
    {C_b : Fin n_b → EuclideanSpace ℝ (Fin h) → ℝ}
    {X_g : Fin n_g → Set (EuclideanSpace ℝ (Fin h))}
    {X_b : Fin n_b → Set (EuclideanSpace ℝ (Fin h))}
    {p_f : EuclideanSpace ℝ (Fin h)}
    {p_g_star : EuclideanSpace ℝ (Fin h) → Fin n_g → EuclideanSpace ℝ (Fin h)}
    {p_b_star : EuclideanSpace ℝ (Fin h) → Fin n_b → EuclideanSpace ℝ (Fin h)}
    (hopt : ∀ ν, (∀ i, IsNodeMin (C_g i) (X_g i) ν (p_g_star ν i)) ∧
      (∀ j, IsNodeMin (C_b j) (X_b j) ν (p_b_star ν j)))
    {lam : EuclideanSpace ℝ (Fin h)}
    (hres : (∑ i : Fin n_g, p_g_star lam i) + (∑ j : Fin n_b, p_b_star lam j) = p_f) :
    (∀ (p_g : Fin n_g → EuclideanSpace ℝ (Fin h)) (p_b : Fin n_b → EuclideanSpace ℝ (Fin h)),
      (∀ i, p_g i ∈ X_g i) → (∀ j, p_b j ∈ X_b j) →
      (∑ i : Fin n_g, p_g i) + (∑ j : Fin n_b, p_b j) = p_f →
      (∑ i : Fin n_g, C_g i (p_g_star lam i)) + (∑ j : Fin n_b, C_b j (p_b_star lam j)) ≤
        (∑ i : Fin n_g, C_g i (p_g i)) + (∑ j : Fin n_b, C_b j (p_b j))) ∧
    (∀ mu, mpcDualFun C_g C_b p_f p_g_star p_b_star mu ≤
      mpcDualFun C_g C_b p_f p_g_star p_b_star lam) ∧
    mpcDualFun C_g C_b p_f p_g_star p_b_star lam =
      (∑ i : Fin n_g, C_g i (p_g_star lam i)) + (∑ j : Fin n_b, C_b j (p_b_star lam j)) := by
  have hgap : mpcDualFun C_g C_b p_f p_g_star p_b_star lam =
      (∑ i : Fin n_g, C_g i (p_g_star lam i)) + (∑ j : Fin n_b, C_b j (p_b_star lam j)) := by
    rw [mpcDualFun_def, mpcLagrangian_def, hres, sub_self, inner_zero_right, add_zero]
  refine ⟨?_, ?_, hgap⟩
  · intro p_g p_b hg_mem hb_mem hbal
    have hweak := mpc_weak_duality (hopt lam).1 (hopt lam).2 hg_mem hb_mem hbal
    rw [← mpcDualFun_def, hgap] at hweak
    exact hweak
  · intro mu
    have hsup := mpcDualFun_supergradient p_f hopt lam mu
    rw [hres, sub_self, inner_zero_left, add_zero] at hsup
    exact hsup

/-! ### Quadratic PGM and PCM Nodal Subproblems: Uniqueness and Lipschitz Sensitivity -/

/-- Quadratic PGM nodal cost `p ↦ (β / 2) ‖p - p_r‖²`. -/
noncomputable def pgmNodeCost (β : ℝ) (p_r p : EuclideanSpace ℝ (Fin h)) : ℝ :=
  (β / 2) * ‖p - p_r‖ ^ 2

theorem pgmNodeCost_def (β : ℝ) (p_r p : EuclideanSpace ℝ (Fin h)) :
    pgmNodeCost β p_r p = (β / 2) * ‖p - p_r‖ ^ 2 := by rfl

/-- Quadratic PCM nodal cost `p ↦ (γ / 2) ‖p‖²`. -/
noncomputable def pcmNodeCost (γ : ℝ) (p : EuclideanSpace ℝ (Fin h)) : ℝ :=
  (γ / 2) * ‖p‖ ^ 2

theorem pcmNodeCost_def (γ : ℝ) (p : EuclideanSpace ℝ (Fin h)) :
    pcmNodeCost γ p = (γ / 2) * ‖p‖ ^ 2 := by rfl

private lemma pgmNodeCost_zero_eq_pcmNodeCost (γ : ℝ) :
    pgmNodeCost γ (0 : EuclideanSpace ℝ (Fin h)) = pcmNodeCost γ := by
  ext p; simp [pgmNodeCost_def, pcmNodeCost_def]

/-- First-order variational inequality characterizing any minimizer of a strongly convex
quadratic PGM nodal subproblem over a convex constraint set `X`. -/
theorem pgmNodeMin_variational {β : ℝ} (hβ : 0 < β)
    {p_r lam xStar : EuclideanSpace ℝ (Fin h)} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hX : Convex ℝ X) (hmin : IsNodeMin (pgmNodeCost β p_r) X lam xStar)
    {x : EuclideanSpace ℝ (Fin h)} (hx : x ∈ X) :
    0 ≤ ⟪β • (xStar - p_r) + lam, x - xStar⟫ := by
  by_contra hlt
  push Not at hlt
  set g : ℝ := ⟪β • (xStar - p_r) + lam, x - xStar⟫
  set c : ℝ := (β / 2) * ‖x - xStar‖ ^ 2
  have hc : 0 ≤ c := mul_nonneg (by linarith) (sq_nonneg _)
  set t : ℝ := min 1 ((-g) / (2 * c + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have hle := hmin.2 _ (hX hmin.1 hx (a := 1 - t) (b := t)
    (by linarith [min_le_left 1 ((-g) / (2 * c + 1))]) ht_pos.le (by ring))
  have hz_eq : (1 - t) • xStar + t • x = xStar + t • (x - xStar) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hdiff : pgmNodeCost β p_r ((1 - t) • xStar + t • x) +
        ⟪lam, (1 - t) • xStar + t • x⟫ -
      (pgmNodeCost β p_r xStar + ⟪lam, xStar⟫) = t * g + t ^ 2 * c := by
    rw [hz_eq, pgmNodeCost_def, pgmNodeCost_def]
    have hshift : xStar + t • (x - xStar) - p_r = (xStar - p_r) + t • (x - xStar) := by abel
    rw [hshift, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
      inner_add_right, inner_smul_right, inner_smul_right]
    have hg_eq : g = β * ⟪xStar - p_r, x - xStar⟫ + ⟪lam, x - xStar⟫ := by
      simp only [g, inner_add_left, inner_smul_left, conj_trivial]
    rw [hg_eq]; simp only [c]; ring
  have hdiv : 0 ≤ g + t * c := nonneg_of_mul_nonneg_right (by nlinarith) ht_pos
  have htc : t * c ≤ (-g) / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right 1 ((-g) / (2 * c + 1))) hc
    have h2 : ((-g) / (2 * c + 1)) * c ≤ (-g) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * c + 1) (by norm_num)]
      nlinarith
    linarith
  linarith

/-- Lipschitz sensitivity of the quadratic PGM nodal minimizer with respect to the dual
multiplier `lam`: `‖x₁ - x₂‖ ≤ β⁻¹ ‖lam₁ - lam₂‖`. -/
theorem pgmNodeMin_lipschitz {β : ℝ} (hβ : 0 < β)
    {p_r lam₁ lam₂ x₁ x₂ : EuclideanSpace ℝ (Fin h)} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hX : Convex ℝ X)
    (hmin₁ : IsNodeMin (pgmNodeCost β p_r) X lam₁ x₁)
    (hmin₂ : IsNodeMin (pgmNodeCost β p_r) X lam₂ x₂) :
    ‖x₁ - x₂‖ ≤ β⁻¹ * ‖lam₁ - lam₂‖ := by
  have h1 := pgmNodeMin_variational hβ hX hmin₁ hmin₂.1
  have h2 := pgmNodeMin_variational hβ hX hmin₂ hmin₁.1
  have hsum : β * ‖x₁ - x₂‖ ^ 2 ≤ ⟪lam₂ - lam₁, x₁ - x₂⟫ := by
    have hrew1 : ⟪β • (x₁ - p_r) + lam₁, x₂ - x₁⟫ =
        -⟪β • (x₁ - p_r) + lam₁, x₁ - x₂⟫ := by
      rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right]
    have hrew2 : ⟪β • (x₂ - p_r) + lam₂, x₁ - x₂⟫ - ⟪β • (x₁ - p_r) + lam₁, x₁ - x₂⟫ =
        -β * ‖x₁ - x₂‖ ^ 2 + ⟪lam₂ - lam₁, x₁ - x₂⟫ := by
      rw [← inner_sub_left]
      have hvec : (β • (x₂ - p_r) + lam₂) - (β • (x₁ - p_r) + lam₁) =
          -(β • (x₁ - x₂)) + (lam₂ - lam₁) := by
        rw [smul_sub, smul_sub, smul_sub]; abel
      rw [hvec, inner_add_left, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]; ring
    linarith
  have hcs : ⟪lam₂ - lam₁, x₁ - x₂⟫ ≤ ‖lam₁ - lam₂‖ * ‖x₁ - x₂‖ := by
    rw [norm_sub_rev lam₁ lam₂]
    exact real_inner_le_norm (lam₂ - lam₁) (x₁ - x₂)
  have hmul : β * ‖x₁ - x₂‖ ≤ ‖lam₁ - lam₂‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂)) with h0 | hpos
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · nlinarith
  have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hβ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at hinv

/-- Uniqueness of the quadratic PGM nodal minimizer on any convex constraint set `X` for `β > 0`.
-/
theorem pgmNodeMin_unique {β : ℝ} (hβ : 0 < β)
    {p_r lam x₁ x₂ : EuclideanSpace ℝ (Fin h)} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hX : Convex ℝ X)
    (hmin₁ : IsNodeMin (pgmNodeCost β p_r) X lam x₁)
    (hmin₂ : IsNodeMin (pgmNodeCost β p_r) X lam x₂) :
    x₁ = x₂ := by
  have hlip := pgmNodeMin_lipschitz hβ hX hmin₁ hmin₂
  rw [sub_self, norm_zero, mul_zero] at hlip
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hlip)

/-- Lipschitz sensitivity of the quadratic PCM nodal minimizer with respect to the dual
multiplier `lam`: `‖x₁ - x₂‖ ≤ γ⁻¹ ‖lam₁ - lam₂‖`. -/
theorem pcmNodeMin_lipschitz {γ : ℝ} (hγ : 0 < γ)
    {lam₁ lam₂ x₁ x₂ : EuclideanSpace ℝ (Fin h)} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hX : Convex ℝ X)
    (hmin₁ : IsNodeMin (pcmNodeCost γ) X lam₁ x₁)
    (hmin₂ : IsNodeMin (pcmNodeCost γ) X lam₂ x₂) :
    ‖x₁ - x₂‖ ≤ γ⁻¹ * ‖lam₁ - lam₂‖ := by
  rw [← pgmNodeCost_zero_eq_pcmNodeCost] at hmin₁ hmin₂
  exact pgmNodeMin_lipschitz hγ hX hmin₁ hmin₂

/-- Uniqueness of the quadratic PCM nodal minimizer on any convex constraint set `X` for `γ > 0`.
-/
theorem pcmNodeMin_unique {γ : ℝ} (hγ : 0 < γ)
    {lam x₁ x₂ : EuclideanSpace ℝ (Fin h)} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hX : Convex ℝ X)
    (hmin₁ : IsNodeMin (pcmNodeCost γ) X lam x₁)
    (hmin₂ : IsNodeMin (pcmNodeCost γ) X lam x₂) :
    x₁ = x₂ := by
  rw [← pgmNodeCost_zero_eq_pcmNodeCost] at hmin₁ hmin₂
  exact pgmNodeMin_unique hγ hX hmin₁ hmin₂

end DistributedMPC

end Papers.arxiv_2503_09028
