module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin,
   "Frank-Wolfe Algorithms for (L0, L1)-smooth functions", arXiv:2510.16468,
   https://arxiv.org/abs/2510.16468, DOI: https://doi.org/10.23952/jnva.10.2026.3.05. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.AffineSmoothness
public import Papers.arxiv_2510_16468.AdaptiveSteps
public import Papers.arxiv_2510_16468.Geometry
public import Papers.arxiv_2510_16468.Smoothness

import Mathlib.Analysis.Convex.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Adaptive $(L_0, L_1)$-Frank–Wolfe Trajectory Specification, Invariants, and Existence

Formalization of the adaptive $(L_0, L_1)$-Frank–Wolfe trajectory predicate, invariant parameter
and feasibility bounds, inner-loop termination, and trajectory existence on compact convex sets
from Algorithm 2 of A. A. Vyguzov and F. S. Stonyakin, *Frank-Wolfe Algorithms for
$(L_0, L_1)$-smooth functions* (`arXiv:2510.16468`, compiled source
`FW_L0,L1.tex`), on general real Hilbert spaces `E`.

## Main declarations

- **Trajectory specification**: `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj`
  (`isAdaptL0L1FWTraj_def`, `isAdaptL0L1FWTraj_iff`, `.x0_mem`, `.L₀In_zero`, `.L₁In_zero`,
  `.togIn_zero`, `.s_mem`, `.isLMO`, `.step_spec`).
- **Trajectory invariants**: `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj.nonneg_bounds_in_out`,
  `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj.pos_bounds_in_out`,
  `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj.mem`,
  `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj.pos_L₀Out`,
  `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj.pos_L₁Out`,
  `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj.le_max_L₀Out`,
  `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj.le_max_L₁Out`.
- **Inner-loop termination and trajectory existence**:
  `Papers.«arxiv-2510.16468».exists_adapt_inner_break_of_isLocalL0L1Smooth`,
  `Papers.«arxiv-2510.16468».exists_adapt_inner_break_of_isL0L1Smooth`,
  `Papers.«arxiv-2510.16468».exists_isAdaptL0L1FWTraj_of_isCompact`,
  `Papers.«arxiv-2510.16468».exists_isAdaptL0L1FWTraj_of_isL0L1Smooth_isCompact`.

## Source correspondence

- Section 4, Algorithm 2 (`\label{alg:fw_l0l1_adapt}` in `FW_L0,L1.tex`, `arXiv:2510.16468v5`;
  formalized here with explicit upper caps `L₀Max, L₁Max` to guarantee inner-loop termination,
  whereas the v5 TeX listing leaves the updates uncapped):
  `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj`,
  `Papers.«arxiv-2510.16468».exists_adapt_inner_break_of_isLocalL0L1Smooth`,
  `Papers.«arxiv-2510.16468».exists_adapt_inner_break_of_isL0L1Smooth`,
  `Papers.«arxiv-2510.16468».exists_isAdaptL0L1FWTraj_of_isCompact`,
  `Papers.«arxiv-2510.16468».exists_isAdaptL0L1FWTraj_of_isL0L1Smooth_isCompact`.
-/

public section

namespace Papers.arxiv_2510_16468

open Optimization Filter Metric Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### Adaptive trajectory specification -/

section TrajectoryDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Adaptive `(L₀, L₁)`-Frank–Wolfe trajectory predicate**:
starting from `x 0 ∈ Q`, `L₀In 0 = L₀₀`, `L₁In 0 = L₁₀`, `togIn 0 = false`, at every step `k`
`s k ∈ Q` solves the linear minimization oracle over `Q`, and `nChecks k = t + 1` where `t` is the
first inner-loop index at which `adaptCheckPasses` succeeds starting from `(L₀d, L₁d, togIn k)`. -/
def IsAdaptL0L1FWTraj (Q : Set E) (f : E → ℝ) (rho L₀Max L₁Max L₀₀ L₁₀ : ℝ)
    (x s : ℕ → E) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ) (nChecks : ℕ → ℕ)
    (togIn : ℕ → Bool) : Prop :=
  x 0 ∈ Q ∧ L₀In 0 = L₀₀ ∧ L₁In 0 = L₁₀ ∧ togIn 0 = false ∧
    ∀ k : ℕ, s k ∈ Q ∧ (∀ z ∈ Q, ⟪gradient f (x k), s k⟫_ℝ ≤ ⟪gradient f (x k), z⟫_ℝ) ∧
      ∃ t : ℕ, nChecks k = t + 1 ∧
        (let L₀d := adaptDivL₀ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
         let L₁d := adaptDivL₁ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
         let trace := adaptInnerTrace ‖gradient f (x k)‖ rho L₀Max L₁Max L₀d L₁d (togIn k)
         adaptCheckPasses f (x k) (s k) (trace t).1 (trace t).2.1 ∧
           (∀ j < t, ¬ adaptCheckPasses f (x k) (s k) (trace j).1 (trace j).2.1) ∧
           L₀Out k = (trace t).1 ∧ L₁Out k = (trace t).2.1 ∧
           L₀In (k + 1) = L₀Out k ∧ L₁In (k + 1) = L₁Out k ∧
           togIn (k + 1) = (trace t).2.2 ∧
           x (k + 1) = x k + adaptStepSize f (L₀Out k) (L₁Out k) (x k) (s k) • (s k - x k))

/-- Definitional unfolding of `IsAdaptL0L1FWTraj`. -/
theorem isAdaptL0L1FWTraj_def (Q : Set E) (f : E → ℝ) (rho L₀Max L₁Max L₀₀ L₁₀ : ℝ)
    (x s : ℕ → E) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ) (nChecks : ℕ → ℕ) (togIn : ℕ → Bool) :
    IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn =
      (x 0 ∈ Q ∧ L₀In 0 = L₀₀ ∧ L₁In 0 = L₁₀ ∧ togIn 0 = false ∧
        ∀ k : ℕ, s k ∈ Q ∧ (∀ z ∈ Q, ⟪gradient f (x k), s k⟫_ℝ ≤ ⟪gradient f (x k), z⟫_ℝ) ∧
          ∃ t : ℕ, nChecks k = t + 1 ∧
            (let L₀d := adaptDivL₀ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
             let L₁d := adaptDivL₁ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
             let trace := adaptInnerTrace ‖gradient f (x k)‖ rho L₀Max L₁Max L₀d L₁d (togIn k)
             adaptCheckPasses f (x k) (s k) (trace t).1 (trace t).2.1 ∧
               (∀ j < t, ¬ adaptCheckPasses f (x k) (s k) (trace j).1 (trace j).2.1) ∧
               L₀Out k = (trace t).1 ∧ L₁Out k = (trace t).2.1 ∧
               L₀In (k + 1) = L₀Out k ∧ L₁In (k + 1) = L₁Out k ∧
               togIn (k + 1) = (trace t).2.2 ∧
               x (k + 1) =
                 x k + adaptStepSize f (L₀Out k) (L₁Out k) (x k) (s k) • (s k - x k))) :=
  by rfl

/-- Characterization of `IsAdaptL0L1FWTraj`. -/
@[simp, grind =]
theorem isAdaptL0L1FWTraj_iff {Q : Set E} {f : E → ℝ} {rho L₀Max L₁Max L₀₀ L₁₀ : ℝ}
    {x s : ℕ → E} {L₀In L₁In L₀Out L₁Out : ℕ → ℝ} {nChecks : ℕ → ℕ} {togIn : ℕ → Bool} :
    IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn ↔
      x 0 ∈ Q ∧ L₀In 0 = L₀₀ ∧ L₁In 0 = L₁₀ ∧ togIn 0 = false ∧
        ∀ k : ℕ, s k ∈ Q ∧ (∀ z ∈ Q, ⟪gradient f (x k), s k⟫_ℝ ≤ ⟪gradient f (x k), z⟫_ℝ) ∧
          ∃ t : ℕ, nChecks k = t + 1 ∧
            (let L₀d := adaptDivL₀ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
             let L₁d := adaptDivL₁ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
             let trace := adaptInnerTrace ‖gradient f (x k)‖ rho L₀Max L₁Max L₀d L₁d (togIn k)
             adaptCheckPasses f (x k) (s k) (trace t).1 (trace t).2.1 ∧
               (∀ j < t, ¬ adaptCheckPasses f (x k) (s k) (trace j).1 (trace j).2.1) ∧
               L₀Out k = (trace t).1 ∧ L₁Out k = (trace t).2.1 ∧
               L₀In (k + 1) = L₀Out k ∧ L₁In (k + 1) = L₁Out k ∧
               togIn (k + 1) = (trace t).2.2 ∧
               x (k + 1) =
                 x k + adaptStepSize f (L₀Out k) (L₁Out k) (x k) (s k) • (s k - x k)) :=
  Iff.rfl

end TrajectoryDefs

/-! ### Trajectory invariants, inner-loop termination, and existence -/

section TrajectoryInvariants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section TrajHelpers

variable {Q : Set E} {f : E → ℝ} {rho L₀Max L₁Max L₀₀ L₁₀ : ℝ} {x s : ℕ → E}
  {L₀In L₁In L₀Out L₁Out : ℕ → ℝ} {nChecks : ℕ → ℕ} {togIn : ℕ → Bool}

namespace IsAdaptL0L1FWTraj

/-- Initial iterate feasibility `x 0 ∈ Q` along an adaptive Frank–Wolfe trajectory. -/
theorem x0_mem
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    : x 0 ∈ Q := htraj.1

/-- Initial value `L₀In 0 = L₀₀` along an adaptive Frank–Wolfe trajectory. -/
theorem L₀In_zero
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    : L₀In 0 = L₀₀ := htraj.2.1

/-- Initial value `L₁In 0 = L₁₀` along an adaptive Frank–Wolfe trajectory. -/
theorem L₁In_zero
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    : L₁In 0 = L₁₀ := htraj.2.2.1

/-- Initial toggle value `togIn 0 = false` along an adaptive Frank–Wolfe trajectory. -/
theorem togIn_zero
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    : togIn 0 = false := htraj.2.2.2.1

/-- Oracle point membership `s k ∈ Q` along an adaptive Frank–Wolfe trajectory. -/
theorem s_mem
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (k : ℕ) : s k ∈ Q := (htraj.2.2.2.2 k).1

/-- Linear minimization oracle optimality along an adaptive Frank–Wolfe trajectory. -/
theorem isLMO
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (k : ℕ) : ∀ z ∈ Q, ⟪gradient f (x k), s k⟫_ℝ ≤ ⟪gradient f (x k), z⟫_ℝ :=
  (htraj.2.2.2.2 k).2.1

/-- Inner-loop termination and step-update specification at outer iteration `k` along an adaptive
Frank–Wolfe trajectory. -/
theorem step_spec
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (k : ℕ) :
    ∃ t : ℕ, nChecks k = t + 1 ∧
      (let L₀d := adaptDivL₀ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
       let L₁d := adaptDivL₁ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
       let trace := adaptInnerTrace ‖gradient f (x k)‖ rho L₀Max L₁Max L₀d L₁d (togIn k)
       adaptCheckPasses f (x k) (s k) (trace t).1 (trace t).2.1 ∧
         (∀ j < t, ¬ adaptCheckPasses f (x k) (s k) (trace j).1 (trace j).2.1) ∧
         L₀Out k = (trace t).1 ∧ L₁Out k = (trace t).2.1 ∧
         L₀In (k + 1) = L₀Out k ∧ L₁In (k + 1) = L₁Out k ∧
         togIn (k + 1) = (trace t).2.2 ∧
         x (k + 1) = x k + adaptStepSize f (L₀Out k) (L₁Out k) (x k) (s k) • (s k - x k)) :=
  (htraj.2.2.2.2 k).2.2

private theorem bounds_in_out_ind {P : ℝ → Prop}
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (h0 : P L₀₀ ∧ L₀₀ ≤ L₀Max ∧ P L₁₀ ∧ L₁₀ ≤ L₁Max)
    (hstep : ∀ n : ℕ, P (L₀In n) ∧ L₀In n ≤ L₀Max ∧ P (L₁In n) ∧ L₁In n ≤ L₁Max →
      P (L₀Out n) ∧ L₀Out n ≤ L₀Max ∧ P (L₁Out n) ∧ L₁Out n ≤ L₁Max) (k : ℕ) :
    P (L₀In k) ∧ L₀In k ≤ L₀Max ∧ P (L₁In k) ∧ L₁In k ≤ L₁Max ∧
      P (L₀Out k) ∧ L₀Out k ≤ L₀Max ∧ P (L₁Out k) ∧ L₁Out k ≤ L₁Max := by
  have hin : ∀ n : ℕ, P (L₀In n) ∧ L₀In n ≤ L₀Max ∧ P (L₁In n) ∧ L₁In n ≤ L₁Max := fun n ↦ by
    induction n with
    | zero => rw [htraj.L₀In_zero, htraj.L₁In_zero]; exact h0
    | succ m ih =>
      obtain ⟨_, _, _, _, _, _, hL0, hL1, _⟩ := htraj.step_spec m
      rw [hL0, hL1]; exact hstep m ih
  exact ⟨(hin k).1, (hin k).2.1, (hin k).2.2.1, (hin k).2.2.2, hstep k (hin k)⟩

/-- Nonnegativity and upper-cap invariance of `(L₀In k, L₁In k, L₀Out k, L₁Out k)` along an
adaptive trajectory when `1 ≤ rho`, `0 ≤ L₀₀ ≤ L₀Max`, and `0 ≤ L₁₀ ≤ L₁Max`. -/
theorem nonneg_bounds_in_out
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hrho : 1 ≤ rho) (hL₀₀ : 0 ≤ L₀₀) (hL₀Max : L₀₀ ≤ L₀Max)
    (hL₁₀ : 0 ≤ L₁₀) (hL₁Max : L₁₀ ≤ L₁Max) (k : ℕ) :
    0 ≤ L₀In k ∧ L₀In k ≤ L₀Max ∧ 0 ≤ L₁In k ∧ L₁In k ≤ L₁Max ∧
      0 ≤ L₀Out k ∧ L₀Out k ≤ L₀Max ∧ 0 ≤ L₁Out k ∧ L₁Out k ≤ L₁Max :=
  bounds_in_out_ind htraj ⟨hL₀₀, hL₀Max, hL₁₀, hL₁Max⟩ (fun n ⟨ha, ham, hb, hbm⟩ ↦ by
    obtain ⟨t, _, _, _, hL₀eq, hL₁eq, _⟩ := htraj.step_spec n
    have hg := norm_nonneg (gradient f (x n)); rw [hL₀eq, hL₁eq]
    exact adaptInnerTrace_inv_nonneg (togIn n) hg hrho
      (by rw [adaptDivL₀_def]; exact div_nonneg ha (by positivity))
      ((adaptDivL₀_le ha hb hg hrho).trans ham)
      (by rw [adaptDivL₁_def]; exact div_nonneg hb (by positivity))
      ((adaptDivL₁_le ha hb hg hrho).trans hbm) t) k

/-- Strict positivity and upper-cap invariance of `(L₀In k, L₁In k, L₀Out k, L₁Out k)` along an
adaptive trajectory when `1 < rho`, `0 < L₀₀ ≤ L₀Max`, and `0 < L₁₀ ≤ L₁Max`. -/
theorem pos_bounds_in_out
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hrho : 1 < rho) (hL₀₀ : 0 < L₀₀) (hL₀Max : L₀₀ ≤ L₀Max)
    (hL₁₀ : 0 < L₁₀) (hL₁Max : L₁₀ ≤ L₁Max) (k : ℕ) :
    0 < L₀In k ∧ L₀In k ≤ L₀Max ∧ 0 < L₁In k ∧ L₁In k ≤ L₁Max ∧
      0 < L₀Out k ∧ L₀Out k ≤ L₀Max ∧ 0 < L₁Out k ∧ L₁Out k ≤ L₁Max :=
  bounds_in_out_ind htraj ⟨hL₀₀, hL₀Max, hL₁₀, hL₁Max⟩ (fun n ⟨ha, ham, hb, hbm⟩ ↦ by
    obtain ⟨t, _, _, _, hL₀eq, hL₁eq, _⟩ := htraj.step_spec n
    have hg := norm_nonneg (gradient f (x n)); rw [hL₀eq, hL₁eq]
    exact adaptInnerTrace_inv (togIn n) hg hrho
      (adaptDivL₀_pos ha hb.le hg (by linarith))
      ((adaptDivL₀_le ha.le hb.le hg hrho.le).trans ham)
      (adaptDivL₁_pos ha.le hb hg (by linarith))
      ((adaptDivL₁_le ha.le hb.le hg hrho.le).trans hbm) t) k

/-- Iterate feasibility `x k ∈ Q` along an adaptive `(L₀, L₁)`-Frank–Wolfe trajectory on a convex
set `Q` whenever `1 ≤ rho`, `0 < L₀₀ ≤ L₀Max`, and `0 < L₁₀ ≤ L₁Max`. -/
theorem mem
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hrho : 1 ≤ rho) (hL₀₀ : 0 < L₀₀) (hL₀Max : L₀₀ ≤ L₀Max)
    (hL₁₀ : 0 < L₁₀) (hL₁Max : L₁₀ ≤ L₁Max) (k : ℕ) : x k ∈ Q := by
  induction k with
  | zero => exact htraj.x0_mem
  | succ m ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hx_next⟩ := htraj.step_spec m
    have hb := htraj.nonneg_bounds_in_out hrho hL₀₀.le hL₀Max hL₁₀.le hL₁Max m
    rw [hx_next]; exact hQ.add_smul_sub_mem ih (htraj.s_mem m)
      ⟨adaptStepSize_nonneg_of_isLMO hb.2.2.2.2.1 hb.2.2.2.2.2.2.1 ih (htraj.isLMO m),
        adaptStepSize_le_one _ _ _ _ _⟩

/-- Strict positivity of `L₀Out k` along an adaptive trajectory when `1 < rho`, `0 < L₀₀ ≤ L₀Max`,
and `0 < L₁₀ ≤ L₁Max`. -/
theorem pos_L₀Out
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hrho : 1 < rho) (hL₀₀ : 0 < L₀₀) (hL₀Max : L₀₀ ≤ L₀Max)
    (hL₁₀ : 0 < L₁₀) (hL₁Max : L₁₀ ≤ L₁Max) (k : ℕ) : 0 < L₀Out k :=
  (htraj.pos_bounds_in_out hrho hL₀₀ hL₀Max hL₁₀ hL₁Max k).2.2.2.2.1

/-- Strict positivity of `L₁Out k` along an adaptive trajectory when `1 < rho`, `0 < L₀₀ ≤ L₀Max`,
and `0 < L₁₀ ≤ L₁Max`. -/
theorem pos_L₁Out
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hrho : 1 < rho) (hL₀₀ : 0 < L₀₀) (hL₀Max : L₀₀ ≤ L₀Max)
    (hL₁₀ : 0 < L₁₀) (hL₁Max : L₁₀ ≤ L₁Max) (k : ℕ) : 0 < L₁Out k :=
  (htraj.pos_bounds_in_out hrho hL₀₀ hL₀Max hL₁₀ hL₁Max k).2.2.2.2.2.2.1

/-- Upper bound `L₀Out k ≤ L₀Max` along an adaptive trajectory when `1 ≤ rho`, `0 < L₀₀ ≤ L₀Max`,
and `0 < L₁₀ ≤ L₁Max`. -/
theorem le_max_L₀Out
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hrho : 1 ≤ rho) (hL₀₀ : 0 < L₀₀) (hL₀Max : L₀₀ ≤ L₀Max)
    (hL₁₀ : 0 < L₁₀) (hL₁Max : L₁₀ ≤ L₁Max) (k : ℕ) : L₀Out k ≤ L₀Max :=
  (htraj.nonneg_bounds_in_out hrho hL₀₀.le hL₀Max hL₁₀.le hL₁Max k).2.2.2.2.2.1

/-- Upper bound `L₁Out k ≤ L₁Max` along an adaptive trajectory when `1 ≤ rho`, `0 < L₀₀ ≤ L₀Max`,
and `0 < L₁₀ ≤ L₁Max`. -/
theorem le_max_L₁Out
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hrho : 1 ≤ rho) (hL₀₀ : 0 < L₀₀) (hL₀Max : L₀₀ ≤ L₀Max)
    (hL₁₀ : 0 < L₁₀) (hL₁Max : L₁₀ ≤ L₁Max) (k : ℕ) : L₁Out k ≤ L₁Max :=
  (htraj.nonneg_bounds_in_out hrho hL₀₀.le hL₀Max hL₁₀.le hL₁Max k).2.2.2.2.2.2.2

end IsAdaptL0L1FWTraj

end TrajHelpers

private theorem exists_adapt_inner_break_of_quad_exp_bnd {L₀ L₁ rho L₀Max L₁Max L₀d L₁d : ℝ}
    {f : E → ℝ} {x s : E} (tog_init : Bool) (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁)
    (hL₀ : L₀ ≤ L₀Max) (hL₁ : L₁ ≤ L₁Max) (hrho : 2 < rho) (hL₀d : 0 < L₀d)
    (hL₀d_le : L₀d ≤ L₀Max) (hL₁d : 0 < L₁d) (hL₁d_le : L₁d ≤ L₁Max)
    (hinner : ⟪gradient f x, s - x⟫_ℝ ≤ 0)
    (hub : ∀ y : E, f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      (L₀ + L₁ * ‖gradient f x‖) / 2 * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ ^ 2) :
    ∃ t : ℕ,
      let trace := adaptInnerTrace ‖gradient f x‖ rho L₀Max L₁Max L₀d L₁d tog_init
      adaptCheckPasses f x s (trace t).1 (trace t).2.1 ∧
        ∀ j < t, ¬ adaptCheckPasses f x s (trace j).1 (trace j).2.1 := by
  classical
  have hg := norm_nonneg (gradient f x)
  have hr : 1 < rho - 1 := by linarith
  have hrho1 : 1 < rho := by linarith
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (L₀Max / L₀d) hr
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt (L₁Max / L₁d) hr
  set m := max m₀ m₁; let tr := adaptInnerTrace ‖gradient f x‖ rho L₀Max L₁Max L₀d L₁d tog_init
  have hev := adaptInnerTrace_even_ge tog_init hg hrho hL₀d hL₀d_le hL₁d hL₁d_le m
  have hinv := adaptInnerTrace_inv tog_init hg hrho1 hL₀d hL₀d_le hL₁d hL₁d_le (2 * m)
  have hm_L₀ := (div_le_iff₀ hL₀d).1 ((pow_le_pow_right₀ hr.le (le_max_left m₀ m₁)).trans' hm₀.le)
  have hm_L₁ := (div_le_iff₀ hL₁d).1 ((pow_le_pow_right₀ hr.le (le_max_right m₀ m₁)).trans' hm₁.le)
  have h1 : L₀Max ≤ (tr (2 * m)).1 := by have := hev.1; rwa [min_eq_right hm_L₀] at this
  have h2 : L₁Max ≤ (tr (2 * m)).2.1 := by have := hev.2; rwa [min_eq_right hm_L₁] at this
  have hex : ∃ n : ℕ, adaptCheckPasses f x s (tr n).1 (tr n).2.1 :=
    ⟨2 * m, adaptCheckPasses_of_quad_exp_bnd hL₀_nn hL₁_nn (hL₀.trans h1) (hL₁.trans h2)
      hinv.1 hinv.2.2.1 hinner hub⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩

/-- **Inner-loop termination under local `(L₀, L₁)`-smoothness**: for `2 < rho`,
`0 < L₀d ≤ L₀Max`, `0 < L₁d ≤ L₁Max`, `L₀ ≤ L₀Max`, `L₁ ≤ L₁Max`, and
`⟪gradient f x, s - x⟫_ℝ ≤ 0`, the adaptive inner loop terminates at a unique minimal step `t`. -/
theorem exists_adapt_inner_break_of_isLocalL0L1Smooth {L₀ L₁ rho L₀Max L₁Max L₀d L₁d : ℝ}
    {f : E → ℝ} {x s : E} (tog_init : Bool) (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hL₀ : L₀ ≤ L₀Max) (hL₁ : L₁ ≤ L₁Max) (hrho : 2 < rho) (hL₀d : 0 < L₀d)
    (hL₀d_le : L₀d ≤ L₀Max) (hL₁d : 0 < L₁d) (hL₁d_le : L₁d ≤ L₁Max)
    (hinner : ⟪gradient f x, s - x⟫_ℝ ≤ 0) :
    ∃ t : ℕ,
      let trace := adaptInnerTrace ‖gradient f x‖ rho L₀Max L₁Max L₀d L₁d tog_init
      adaptCheckPasses f x s (trace t).1 (trace t).2.1 ∧
        ∀ j < t, ¬ adaptCheckPasses f x s (trace j).1 (trace j).2.1 :=
  exists_adapt_inner_break_of_quad_exp_bnd tog_init hf.nonneg_left hf.nonneg_right hL₀ hL₁ hrho
    hL₀d hL₀d_le hL₁d hL₁d_le hinner (hf.apply_le_add_inner_add_exp_mul_norm_sq x)

/-- **Inner-loop termination under `IsL0L1Smooth`**. -/
theorem exists_adapt_inner_break_of_isL0L1Smooth {L₀ L₁ rho L₀Max L₁Max L₀d L₁d : ℝ}
    {f : E → ℝ} {x s : E} (tog_init : Bool) (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁) (hL₀ : L₀ ≤ L₀Max) (hL₁ : L₁ ≤ L₁Max)
    (hrho : 2 < rho) (hL₀d : 0 < L₀d) (hL₀d_le : L₀d ≤ L₀Max)
    (hL₁d : 0 < L₁d) (hL₁d_le : L₁d ≤ L₁Max) (hinner : ⟪gradient f x, s - x⟫_ℝ ≤ 0) :
    ∃ t : ℕ,
      let trace := adaptInnerTrace ‖gradient f x‖ rho L₀Max L₁Max L₀d L₁d tog_init
      adaptCheckPasses f x s (trace t).1 (trace t).2.1 ∧
        ∀ j < t, ¬ adaptCheckPasses f x s (trace j).1 (trace j).2.1 :=
  exists_adapt_inner_break_of_quad_exp_bnd tog_init hL₀_nn hL₁_nn hL₀ hL₁ hrho
    hL₀d hL₀d_le hL₁d hL₁d_le hinner
    (isL0L1Smooth_apply_le_add_inner_add_exp_mul_norm_sq hf hL₀_nn hL₁_nn x)

private theorem exists_isAdaptL0L1FWTraj_of_quad_exp_bnd {Q : Set E} {f : E → ℝ}
    {L₀ L₁ rho L₀Max L₁Max L₀₀ L₁₀ : ℝ} {x₀ : E}
    (hQ : Convex ℝ Q) (hcomp : IsCompact Q) (hx₀ : x₀ ∈ Q)
    (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁) (hL₀ : L₀ ≤ L₀Max) (hL₁ : L₁ ≤ L₁Max)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₀₀Max : L₀₀ ≤ L₀Max)
    (hL₁₀ : 0 < L₁₀) (hL₁₀Max : L₁₀ ≤ L₁Max)
    (hub : ∀ x y : E, f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      (L₀ + L₁ * ‖gradient f x‖) / 2 * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ ^ 2) :
    ∃ (x s : ℕ → E) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ) (nChecks : ℕ → ℕ) (togIn : ℕ → Bool),
      x 0 = x₀ ∧
        IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn := by
  classical
  have hrho0 : 0 < rho := by linarith
  have hrho1 : 1 ≤ rho := by linarith
  have hrho1' : 1 < rho := by linarith
  let State := {st : E × ℝ × ℝ × Bool //
    st.1 ∈ Q ∧ 0 < st.2.1 ∧ st.2.1 ≤ L₀Max ∧ 0 < st.2.2.1 ∧ st.2.2.1 ≤ L₁Max}
  have hlmo_all : ∀ x : E, ∃ s ∈ Q, ∀ z ∈ Q, ⟪gradient f x, s⟫_ℝ ≤ ⟪gradient f x, z⟫_ℝ :=
    fun x ↦ exists_isLMO_of_isCompact hcomp ⟨x₀, hx₀⟩ (gradient f x)
  let sChoice : State → E := fun st ↦ Classical.choose (hlmo_all st.1.1)
  have hsM := fun st : State ↦ (Classical.choose_spec (hlmo_all st.1.1)).1
  have hsL := fun st : State ↦ (Classical.choose_spec (hlmo_all st.1.1)).2
  let d₀ := fun st : State ↦ adaptDivL₀ st.1.2.1 st.1.2.2.1 ‖gradient f st.1.1‖ rho
  let d₁ := fun st : State ↦ adaptDivL₁ st.1.2.1 st.1.2.2.1 ‖gradient f st.1.1‖ rho
  have hex_state : ∀ st : State, ∃ t : ℕ,
      let tr := adaptInnerTrace ‖gradient f st.1.1‖ rho L₀Max L₁Max (d₀ st) (d₁ st) st.1.2.2.2
      adaptCheckPasses f st.1.1 (sChoice st) (tr t).1 (tr t).2.1 ∧
        ∀ j < t, ¬ adaptCheckPasses f st.1.1 (sChoice st) (tr j).1 (tr j).2.1 := fun st ↦
    exists_adapt_inner_break_of_quad_exp_bnd st.1.2.2.2 hL₀_nn hL₁_nn hL₀ hL₁ hrho
      (adaptDivL₀_pos st.2.2.1 st.2.2.2.2.1.le (norm_nonneg _) hrho0)
      ((adaptDivL₀_le st.2.2.1.le st.2.2.2.2.1.le (norm_nonneg _) hrho1).trans st.2.2.2.1)
      (adaptDivL₁_pos st.2.2.1.le st.2.2.2.2.1 (norm_nonneg _) hrho0)
      ((adaptDivL₁_le st.2.2.1.le st.2.2.2.2.1.le (norm_nonneg _) hrho1).trans st.2.2.2.2.2)
      (by rw [inner_sub_right]; linarith [hsL st st.1.1 st.2.1]) (hub st.1.1)
  let tChoice : State → ℕ := fun st ↦ Classical.choose (hex_state st)
  let seq : ℕ → State := fun k ↦ Nat.rec
    ⟨(x₀, L₀₀, L₁₀, false), hx₀, hL₀₀, hL₀₀Max, hL₁₀, hL₁₀Max⟩ (fun _ st ↦
      let out := adaptInnerTrace ‖gradient f st.1.1‖ rho L₀Max L₁Max (d₀ st) (d₁ st)
        st.1.2.2.2 (tChoice st)
      have hinv := adaptInnerTrace_inv st.1.2.2.2 (norm_nonneg _) hrho1'
        (adaptDivL₀_pos st.2.2.1 st.2.2.2.2.1.le (norm_nonneg _) hrho0)
        ((adaptDivL₀_le st.2.2.1.le st.2.2.2.2.1.le (norm_nonneg _) hrho1).trans st.2.2.2.1)
        (adaptDivL₁_pos st.2.2.1.le st.2.2.2.2.1 (norm_nonneg _) hrho0)
        ((adaptDivL₁_le st.2.2.1.le st.2.2.2.2.1.le (norm_nonneg _) hrho1).trans st.2.2.2.2.2)
        (tChoice st)
      ⟨(st.1.1 + adaptStepSize f out.1 out.2.1 st.1.1 (sChoice st) • (sChoice st - st.1.1),
        out.1, out.2.1, out.2.2), hQ.add_smul_sub_mem st.2.1 (hsM st)
        ⟨adaptStepSize_nonneg_of_isLMO hinv.1.le hinv.2.2.1.le st.2.1 (hsL st),
         adaptStepSize_le_one _ _ _ _ _⟩, hinv⟩) k
  let stOut := fun k ↦ adaptInnerTrace ‖gradient f (seq k).1.1‖ rho L₀Max L₁Max
    (d₀ (seq k)) (d₁ (seq k)) (seq k).1.2.2.2 (tChoice (seq k))
  refine ⟨fun k ↦ (seq k).1.1, fun k ↦ sChoice (seq k), fun k ↦ (seq k).1.2.1,
    fun k ↦ (seq k).1.2.2.1, fun k ↦ (stOut k).1, fun k ↦ (stOut k).2.1,
    fun k ↦ tChoice (seq k) + 1, fun k ↦ (seq k).1.2.2.2, rfl, hx₀, rfl, rfl, rfl, fun k ↦ ?_⟩
  have hsp := Classical.choose_spec (hex_state (seq k))
  exact ⟨hsM (seq k), hsL (seq k), tChoice (seq k), rfl, hsp.1, hsp.2, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Existence of an adaptive `(L₀, L₁)`-Frank–Wolfe trajectory** on any compact convex set `Q`
for a locally `(L₀, L₁)`-smooth objective `f`, given `x₀ ∈ Q`, `2 < rho`, `0 < L₀₀ ≤ L₀Max`,
`0 < L₁₀ ≤ L₁Max`, `L₀ ≤ L₀Max`, and `L₁ ≤ L₁Max`. -/
theorem exists_isAdaptL0L1FWTraj_of_isCompact {Q : Set E} {f : E → ℝ}
    {L₀ L₁ rho L₀Max L₁Max L₀₀ L₁₀ : ℝ} {x₀ : E}
    (hQ : Convex ℝ Q) (hcomp : IsCompact Q) (hx₀ : x₀ ∈ Q)
    (hf : IsLocalL0L1Smooth L₀ L₁ f) (hL₀ : L₀ ≤ L₀Max) (hL₁ : L₁ ≤ L₁Max)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₀₀Max : L₀₀ ≤ L₀Max)
    (hL₁₀ : 0 < L₁₀) (hL₁₀Max : L₁₀ ≤ L₁Max) :
    ∃ (x s : ℕ → E) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ) (nChecks : ℕ → ℕ) (togIn : ℕ → Bool),
      x 0 = x₀ ∧
        IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn :=
  exists_isAdaptL0L1FWTraj_of_quad_exp_bnd hQ hcomp hx₀ hf.nonneg_left hf.nonneg_right hL₀ hL₁
    hrho hL₀₀ hL₀₀Max hL₁₀ hL₁₀Max (hf.apply_le_add_inner_add_exp_mul_norm_sq)

/-- **Existence of an adaptive `(L₀, L₁)`-Frank–Wolfe trajectory** on a compact convex set `Q`
for an `IsL0L1Smooth` objective `f`. -/
theorem exists_isAdaptL0L1FWTraj_of_isL0L1Smooth_isCompact {Q : Set E} {f : E → ℝ}
    {L₀ L₁ rho L₀Max L₁Max L₀₀ L₁₀ : ℝ} {x₀ : E}
    (hQ : Convex ℝ Q) (hcomp : IsCompact Q) (hx₀ : x₀ ∈ Q)
    (hf : IsL0L1Smooth L₀ L₁ f) (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁)
    (hL₀ : L₀ ≤ L₀Max) (hL₁ : L₁ ≤ L₁Max)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₀₀Max : L₀₀ ≤ L₀Max)
    (hL₁₀ : 0 < L₁₀) (hL₁₀Max : L₁₀ ≤ L₁Max) :
    ∃ (x s : ℕ → E) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ) (nChecks : ℕ → ℕ) (togIn : ℕ → Bool),
      x 0 = x₀ ∧
        IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn :=
  exists_isAdaptL0L1FWTraj_of_quad_exp_bnd hQ hcomp hx₀ hL₀_nn hL₁_nn hL₀ hL₁
    hrho hL₀₀ hL₀₀Max hL₁₀ hL₁₀Max
    (isL0L1Smooth_apply_le_add_inner_add_exp_mul_norm_sq hf hL₀_nn hL₁_nn)

end TrajectoryInvariants

end Papers.arxiv_2510_16468

end
