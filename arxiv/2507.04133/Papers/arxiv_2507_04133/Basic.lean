module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Shah, Purna Chandrasekhar, Rahul
   Vaze, "Online Convex Optimization with Switching Cost with Only One Single Gradient
   Evaluation", arXiv:2507.04133, https://arxiv.org/abs/2507.04133. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Foundations for Single-Gradient Online Convex Optimization with Switching Cost

Core system-model definitions, assumptions (`asm:a1`–`asm:a4`), the Approximate Online Balanced
Descent (`A-OBD`) update rule (`alg:AOBD`, `alg:subroutine-AOBD`), potential function bounds
(`lemma:delphi2`), and offline optimal trajectory existence for `arXiv:2507.04133`.

## Main declarations

- `Papers.arxiv_2507_04133.totalCost`, `hittingCost`, `switchingCost`, `optCost`
- `Papers.arxiv_2507_04133.IsSmoothConvexCost`, `SatisfiesA1`, `SatisfiesA2`, `SatisfiesA3`,
  `SatisfiesA4`
- `Papers.arxiv_2507_04133.aobdStep`, `aobdFreshTrajectory`, `aobdStaleTrajectory`,
  `aobdNoisyFreshTrajectory`
- `Papers.arxiv_2507_04133.potential`, `deltaPhi`, `deltaPhi_le_add`, `deltaPhi_le_sub_of_lt`

## Source correspondence

- System model & costs: `IEEE-SingleGradient-OCO.tex`
  (`eq:total-cost`, `setting:fresh-grad`, `setting:stale-grad`, `setting:noisy-grad`)
- Algorithm `A-OBD`: `alg:AOBD`, `alg:subroutine-AOBD`, `eq:balancedpoint`
- Assumptions: `asm:a1`, `asm:a2`, `asm:a3`, `asm:a4`
- Potential bounds: `ineq:delphi_gen`, `lemma:delphi2`
-/

namespace Papers.arxiv_2507_04133

@[expose] public section

/-- The hitting cost `f_t(x_t)` incurred at discrete time step `t`. -/
def hittingCost (f : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  f t (x t)

theorem hittingCost_def (f : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (t : ℕ) :
    hittingCost f x t = f t (x t) := rfl

/-- The linear switching (movement) cost `|x_t - x_{t-1}|` incurred at discrete time step `t`. -/
def switchingCost (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  |x t - x (t - 1)|

theorem switchingCost_def (x : ℕ → ℝ) (t : ℕ) :
    switchingCost x t = |x t - x (t - 1)| := rfl

/-- Total hitting plus linear switching cost over `t = 1, ..., T`. -/
def totalCost (f : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, (hittingCost f x t + switchingCost x t)

theorem totalCost_def (f : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (T : ℕ) :
    totalCost f x T = ∑ t ∈ Finset.Icc 1 T, (f t (x t) + |x t - x (t - 1)|) := rfl

/-- A trajectory `y : ℕ → ℝ` is feasible on `[0, 1]` from initial state `x₀` over horizon `T`
if `y 0 = x₀` and `y t ∈ [0, 1]` for all `1 ≤ t ≤ T`. -/
def IsFeasibleTrajectory (x₀ : ℝ) (T : ℕ) (y : ℕ → ℝ) : Prop :=
  y 0 = x₀ ∧ ∀ t ∈ Finset.Icc 1 T, y t ∈ Set.Icc (0 : ℝ) 1

/-- A single-step cost function `f : ℝ → ℝ` with derivative `f'` on `[0, 1]` satisfies the
paper's standing convexity, `M`-smoothness, non-negativity, and zero-minimum conditions
(`asm:a1`). -/
structure IsSmoothConvexCost (M : ℝ) (f f' : ℝ → ℝ) : Prop where
  /-- Non-negativity of the smoothness parameter `M`. -/
  smooth_nonneg : 0 ≤ M
  /-- Convexity of `f` on `[0, 1]`. -/
  convexOn : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f
  /-- First-order differentiability of `f` on `[0, 1]` with derivative `f'`. -/
  hasDerivWithinAt : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc (0 : ℝ) 1) x
  /-- `M`-Lipschitz continuity of `f'` on `[0, 1]`. -/
  deriv_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f' x - f' y| ≤ M * |x - y|
  /-- Non-negativity of `f` on `[0, 1]`. -/
  nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x
  /-- Attainment of zero minimum on `[0, 1]`. -/
  exists_min_zero : ∃ xStar ∈ Set.Icc (0 : ℝ) 1, f xStar = 0

/-- Assumption A1 (`asm:a1`): every cost function `f_t` (`1 ≤ t ≤ T`) is `M`-smooth, convex,
non-negative on `[0, 1]`, and vanishes at its minimizer. -/
def SatisfiesA1 (M : ℝ) (f f' : ℕ → ℝ → ℝ) (T : ℕ) : Prop :=
  ∀ t ∈ Finset.Icc 1 T, IsSmoothConvexCost M (f t) (f' t)

/-- Assumption A2 (`asm:a2`): every cost function `f_t` (`1 ≤ t ≤ T`) is `L`-Lipschitz on
`[0, 1]`. -/
def SatisfiesA2 (L : ℝ) (f : ℕ → ℝ → ℝ) (T : ℕ) : Prop :=
  0 ≤ L ∧ ∀ t ∈ Finset.Icc 1 T, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    |f t x - f t y| ≤ L * |x - y|

/-- Assumption A3 (`asm:a3`): the magnitude of every received gradient estimate is bounded
above by `G`. -/
def SatisfiesA3 (G : ℝ) (gradAvl : ℕ → ℝ) (T : ℕ) : Prop :=
  0 ≤ G ∧ ∀ t ∈ Finset.Icc 1 T, |gradAvl t| ≤ G

/-- Assumption A4 (`asm:a4`): the noise tolerance `α` is strictly smaller than the true gradient
magnitude `|f'_t(x_{t-1})|` at every step `1 ≤ t ≤ T`. -/
def SatisfiesA4 (α : ℝ) (f' : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (T : ℕ) : Prop :=
  0 ≤ α ∧ ∀ t ∈ Finset.Icc 1 T, α < |f' t (x (t - 1))|

/-- First-order approximation line `L_1(x) = f^{avl} + ∇^{avl} · (x - x_{t-1})` in `A-OBD`. -/
def aobdLine1 (fVal grad xPrev x : ℝ) : ℝ :=
  fVal + grad * (x - xPrev)

theorem aobdLine1_def (fVal grad xPrev x : ℝ) :
    aobdLine1 fVal grad xPrev x = fVal + grad * (x - xPrev) := rfl

/-- Switching-balance line `L_2(x) = δ · sign(-∇^{avl}) · (x - x_{t-1})` in `A-OBD`. -/
noncomputable def aobdLine2 (grad xPrev δ x : ℝ) : ℝ :=
  δ * Real.sign (-grad) * (x - xPrev)

theorem aobdLine2_def (grad xPrev δ x : ℝ) :
    aobdLine2 grad xPrev δ x = δ * Real.sign (-grad) * (x - xPrev) := rfl

/-- Single-step `A-OBD` update (`alg:AOBD`, `alg:subroutine-AOBD`), computing the intersection of
`L_1` and `L_2`. -/
noncomputable def aobdStep (fVal grad xPrev δ : ℝ) : ℝ :=
  xPrev - fVal * Real.sign grad / (δ + |grad|)

theorem aobdStep_def (fVal grad xPrev δ : ℝ) :
    aobdStep fVal grad xPrev δ = xPrev - fVal * Real.sign grad / (δ + |grad|) := rfl

/-- Trajectory produced by `A-OBD(δ)` in the fresh-gradient setting (`setting:fresh-grad`). -/
noncomputable def aobdFreshTrajectory (f : ℕ → ℝ → ℝ) (f' : ℕ → ℝ → ℝ) (x₀ δ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 =>
    let xPrev := aobdFreshTrajectory f f' x₀ δ t
    aobdStep (f (t + 1) xPrev) (f' (t + 1) xPrev) xPrev δ

@[simp]
theorem aobdFreshTrajectory_zero (f : ℕ → ℝ → ℝ) (f' : ℕ → ℝ → ℝ) (x₀ δ : ℝ) :
    aobdFreshTrajectory f f' x₀ δ 0 = x₀ := rfl

@[simp]
theorem aobdFreshTrajectory_succ (f : ℕ → ℝ → ℝ) (f' : ℕ → ℝ → ℝ) (x₀ δ : ℝ) (t : ℕ) :
    aobdFreshTrajectory f f' x₀ δ (t + 1) =
      let xPrev := aobdFreshTrajectory f f' x₀ δ t
      aobdStep (f (t + 1) xPrev) (f' (t + 1) xPrev) xPrev δ := rfl

/-- Trajectory produced by `A-OBD(δ)` in the stale-gradient setting (`setting:stale-grad`),
remaining at `x₀` at `t = 1` before any prior gradient is revealed and applying `A-OBD` to
`(f_{t-1}(x_{t-1}), f'_{t-1}(x_{t-1}))` for `t ≥ 2`. -/
noncomputable def aobdStaleTrajectory (f : ℕ → ℝ → ℝ) (f' : ℕ → ℝ → ℝ) (x₀ δ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | 1 => x₀
  | t + 2 =>
    let xPrev := aobdStaleTrajectory f f' x₀ δ (t + 1)
    aobdStep (f (t + 1) xPrev) (f' (t + 1) xPrev) xPrev δ

@[simp]
theorem aobdStaleTrajectory_zero (f : ℕ → ℝ → ℝ) (f' : ℕ → ℝ → ℝ) (x₀ δ : ℝ) :
    aobdStaleTrajectory f f' x₀ δ 0 = x₀ := rfl

@[simp]
theorem aobdStaleTrajectory_one (f : ℕ → ℝ → ℝ) (f' : ℕ → ℝ → ℝ) (x₀ δ : ℝ) :
    aobdStaleTrajectory f f' x₀ δ 1 = x₀ := rfl

/-- Trajectory produced by `A-OBD(δ_t)` in the noisy fresh-gradient setting (`setting:noisy-grad`),
given a noisy gradient oracle `gradOracle t x` queried at `(t, x_{t-1})` and step-dependent
parameter `δ t`. -/
noncomputable def aobdNoisyFreshTrajectory (f : ℕ → ℝ → ℝ) (gradOracle : ℕ → ℝ → ℝ) (x₀ : ℝ)
    (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 =>
    let xPrev := aobdNoisyFreshTrajectory f gradOracle x₀ δ t
    aobdStep (f (t + 1) xPrev) (gradOracle (t + 1) xPrev) xPrev (δ (t + 1))

@[simp]
theorem aobdNoisyFreshTrajectory_zero (f : ℕ → ℝ → ℝ) (gradOracle : ℕ → ℝ → ℝ) (x₀ : ℝ)
    (δ : ℕ → ℝ) : aobdNoisyFreshTrajectory f gradOracle x₀ δ 0 = x₀ := rfl

@[simp]
theorem aobdNoisyFreshTrajectory_succ (f : ℕ → ℝ → ℝ) (gradOracle : ℕ → ℝ → ℝ) (x₀ : ℝ)
    (δ : ℕ → ℝ) (t : ℕ) :
    aobdNoisyFreshTrajectory f gradOracle x₀ δ (t + 1) =
      let xPrev := aobdNoisyFreshTrajectory f gradOracle x₀ δ t
      aobdStep (f (t + 1) xPrev) (gradOracle (t + 1) xPrev) xPrev (δ (t + 1)) := rfl

/-- Potential function `ϕ(x, x^{OPT}) = γ |x - x^{OPT}|` used in the competitive-ratio
analysis (`proof:theorem-1`). -/
def potential (γ x xOpt : ℝ) : ℝ :=
  γ * |x - xOpt|

/-- One-step potential difference `Δϕ_t = ϕ(x_t, x_t^{OPT}) - ϕ(x_{t-1}, x_{t-1}^{OPT})`. -/
def deltaPhi (γ : ℝ) (x xOpt : ℕ → ℝ) (t : ℕ) : ℝ :=
  potential γ (x t) (xOpt t) - potential γ (x (t - 1)) (xOpt (t - 1))

end

public section

/-- Offline optimal total cost `C_OPT` over all feasible action sequences in `[0, 1]` starting
from `x₀`. -/
noncomputable def optCost (f : ℕ → ℝ → ℝ) (x₀ : ℝ) (T : ℕ) : ℝ :=
  sInf { c : ℝ | ∃ y : ℕ → ℝ, IsFeasibleTrajectory x₀ T y ∧ totalCost f y T = c }

/-! ### Basic properties of `optCost` and offline optimal trajectories -/

/-- Non-negativity of `totalCost` when stage costs are non-negative on `[0, 1]`. -/
theorem totalCost_nonneg {f : ℕ → ℝ → ℝ} {x : ℕ → ℝ} {x₀ : ℝ} {T : ℕ}
    (hf : ∀ t ∈ Finset.Icc 1 T, ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t z)
    (hx : IsFeasibleTrajectory x₀ T x) : 0 ≤ totalCost f x T := by
  unfold totalCost hittingCost switchingCost
  refine Finset.sum_nonneg fun t ht ↦ ?_
  have h1 := hf t ht (x t) (hx.2 t ht)
  have h2 : 0 ≤ |x t - x (t - 1)| := abs_nonneg _
  linarith

/-- Non-negativity of `optCost` when `x₀ ∈ [0, 1]` and stage costs are non-negative. -/
theorem optCost_nonneg {f : ℕ → ℝ → ℝ} {x₀ : ℝ} {T : ℕ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ t ∈ Finset.Icc 1 T, ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t z) :
    0 ≤ optCost f x₀ T := by
  unfold optCost
  refine le_csInf ?_ ?_
  · refine ⟨totalCost f (fun _ ↦ x₀) T, ⟨fun _ ↦ x₀, ⟨rfl, fun _ _ ↦ hx₀⟩, rfl⟩⟩
  · rintro c ⟨y, hy, rfl⟩
    exact totalCost_nonneg hf hy

/-- `optCost` is bounded above by the cost of any feasible trajectory `y`. -/
theorem optCost_le_totalCost {f : ℕ → ℝ → ℝ} {x₀ : ℝ} {T : ℕ} {y : ℕ → ℝ}
    (hf : ∀ t ∈ Finset.Icc 1 T, ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t z)
    (hy : IsFeasibleTrajectory x₀ T y) :
    optCost f x₀ T ≤ totalCost f y T := by
  unfold optCost
  refine csInf_le ?_ ⟨y, hy, rfl⟩
  exact ⟨0, by rintro c ⟨z, hz, rfl⟩; exact totalCost_nonneg hf hz⟩

private noncomputable def embedFinTrajectory (x₀ : ℝ) (u : ℕ → Set.Icc (0 : ℝ) 1) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => (u t).1

private lemma embedFinTrajectory_feasible (x₀ : ℝ) (T : ℕ) (u : ℕ → Set.Icc (0 : ℝ) 1) :
    IsFeasibleTrajectory x₀ T (embedFinTrajectory x₀ u) := by
  refine ⟨rfl, fun t ht ↦ ?_⟩
  rcases Finset.mem_Icc.mp ht with ⟨ht1, _⟩
  cases t with
  | zero => omega
  | succ k => exact (u k).2

/-- Existence of an offline optimal trajectory `x^{OPT}` attaining `optCost` when each `f_t` is
continuous and non-negative on `[0, 1]`. -/
theorem exists_optTrajectory {f : ℕ → ℝ → ℝ} {x₀ : ℝ} {T : ℕ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hf_nonneg : ∀ t ∈ Finset.Icc 1 T, ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t z)
    (hf_cont : ∀ t ∈ Finset.Icc 1 T, ContinuousOn (f t) (Set.Icc (0 : ℝ) 1)) :
    ∃ xOpt : ℕ → ℝ, IsFeasibleTrajectory x₀ T xOpt ∧ totalCost f xOpt T = optCost f x₀ T := by
  let obj : (ℕ → Set.Icc (0 : ℝ) 1) → ℝ := fun u ↦ totalCost f (embedFinTrajectory x₀ u) T
  have hcont_obj : Continuous obj := by
    unfold obj totalCost hittingCost switchingCost
    refine continuous_finsetSum (Finset.Icc 1 T) fun t ht ↦ Continuous.add ?_ ?_
    · rcases Finset.mem_Icc.mp ht with ⟨ht1, _⟩
      cases t with
      | zero => omega
      | succ k =>
        exact (hf_cont (k + 1) ht).comp_continuous
          (continuous_subtype_val.comp (continuous_apply k)) (fun u ↦ (u k).2)
    · refine Continuous.abs (Continuous.sub ?_ ?_)
      · cases t with
        | zero => exact continuous_const
        | succ k => exact continuous_subtype_val.comp (continuous_apply k)
      · cases t - 1 with
        | zero => exact continuous_const
        | succ k => exact continuous_subtype_val.comp (continuous_apply k)
  obtain ⟨uOpt, -, huOpt⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_obj.continuousOn
  refine ⟨embedFinTrajectory x₀ uOpt, embedFinTrajectory_feasible x₀ T uOpt, ?_⟩
  apply le_antisymm
  · unfold optCost
    refine le_csInf ?_ ?_
    · exact ⟨obj uOpt, ⟨embedFinTrajectory x₀ uOpt, embedFinTrajectory_feasible x₀ T uOpt, rfl⟩⟩
    · rintro c ⟨y, hy, rfl⟩
      let u : ℕ → Set.Icc (0 : ℝ) 1 := fun k ↦
        if hk : k + 1 ∈ Finset.Icc 1 T then ⟨y (k + 1), hy.2 (k + 1) hk⟩ else ⟨x₀, hx₀⟩
      have heq : totalCost f (embedFinTrajectory x₀ u) T = totalCost f y T := by
        unfold totalCost hittingCost switchingCost
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hstep (s : ℕ) (hs : s ≤ T) : embedFinTrajectory x₀ u s = y s := by
          cases s with
          | zero => exact hy.1.symm
          | succ k =>
            have hk : k + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, hs⟩
            dsimp only [embedFinTrajectory, u]
            rw [dite_eq_left_of_eq_true (eq_true hk)]
        rcases Finset.mem_Icc.mp ht with ⟨_, htT⟩
        rw [hstep t htT, hstep (t - 1) (by omega)]
      rw [← heq]
      exact huOpt (Set.mem_univ u)
  · exact optCost_le_totalCost hf_nonneg (embedFinTrajectory_feasible x₀ T uOpt)

/-! ### Analytical properties of `M`-smooth convex functions on `[0, 1]` -/

/-- Continuity of `f` on `[0, 1]` from `IsSmoothConvexCost`. -/
theorem IsSmoothConvexCost.continuousOn {M : ℝ} {f f' : ℝ → ℝ}
    (hf : IsSmoothConvexCost M f f') : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
  fun x hx ↦ (hf.hasDerivWithinAt x hx).continuousWithinAt

/-- First-order convexity lower bound `f(x) + f'(x)(y - x) ≤ f(y)` on `[0, 1]`. -/
theorem IsSmoothConvexCost.tangent_le {M : ℝ} {f f' : ℝ → ℝ}
    (hf : IsSmoothConvexCost M f f') {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    f x + f' x * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsl := hf.convexOn.le_slope_of_hasDerivWithinAt hx hy hxy (hf.hasDerivWithinAt x hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hsl
    linarith
  · simp
  · have hsl := hf.convexOn.slope_le_of_hasDerivWithinAt hy hx hyx (hf.hasDerivWithinAt x hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at hsl
    linarith

private lemma hasDerivAt_quad_sub (M x s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (M / 2) * (u - x) ^ 2) (M * (s - x)) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u - x) 1 s := (hasDerivAt_id s).sub_const x
  have h2 : HasDerivAt (fun u : ℝ ↦ (u - x) ^ 2) (2 * (s - x) ^ 1 * 1) s := h1.pow 2
  convert h2.const_mul (M / 2) using 1
  ring

private lemma hasDerivAt_quad_sub_rev (M x s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (M / 2) * (x - u) ^ 2) (-M * (x - s)) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ x - u) (-1) s :=
    ((hasDerivAt_const s x).fun_sub (hasDerivAt_id s)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ (x - u) ^ 2) (2 * (x - s) ^ 1 * (-1)) s := h1.pow 2
  convert h2.const_mul (M / 2) using 1
  ring

private lemma hasDerivAt_linear_rem {f : ℝ → ℝ} {f's f'x fx x s : ℝ}
    (hfs : HasDerivAt f f's s) :
    HasDerivAt (fun u : ℝ ↦ f u - fx - f'x * (u - x)) (f's - f'x) s := by
  have hlin : HasDerivAt (fun u : ℝ ↦ f'x * (u - x)) (f'x * 1) s :=
    ((hasDerivAt_id s).sub_const x).const_mul f'x
  convert (hfs.sub_const fx).sub hlin using 1
  ring

/-- Descent upper bound `f(y) - (f(x) + f'(x)(y - x)) ≤ (M / 2) * (y - x)^2` on `[0, 1]`. -/
theorem IsSmoothConvexCost.sub_tangent_le {M : ℝ} {f f' : ℝ → ℝ}
    (hf : IsSmoothConvexCost M f f') {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    f y - (f x + f' x * (y - x)) ≤ (M / 2) * (y - x) ^ 2 := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · let g : ℝ → ℝ := fun s ↦ (M / 2) * (s - x) ^ 2 - (f s - f x - f' x * (s - x))
    have hsub : Set.Icc x y ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hx.1 hy.2
    have hg_cont : ContinuousOn g (Set.Icc x y) := by
      have hq : ContinuousOn (fun s : ℝ ↦ (M / 2) * (s - x) ^ 2) (Set.Icc x y) :=
        continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)
      have hl : ContinuousOn (fun s : ℝ ↦ f s - f x - f' x * (s - x)) (Set.Icc x y) :=
        ((hf.continuousOn.mono hsub).sub continuousOn_const).sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      exact hq.sub hl
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc x y)) := by
      rw [interior_Icc]
      intro s hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := hsub (Set.Ioo_subset_Icc_self hs)
      have hfs : HasDerivAt f (f' s) s :=
        ((hf.hasDerivWithinAt s hs01).mono hsub).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      have hdg : HasDerivAt g (M * (s - x) - (f' s - f' x)) s :=
        (hasDerivAt_quad_sub M x s).sub (hasDerivAt_linear_rem hfs)
      exact hdg.differentiableAt.differentiableWithinAt
    have hg_nonneg : ∀ s ∈ interior (Set.Icc x y), 0 ≤ deriv g s := by
      rw [interior_Icc]
      intro s hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := hsub (Set.Ioo_subset_Icc_self hs)
      have hfs : HasDerivAt f (f' s) s :=
        ((hf.hasDerivWithinAt s hs01).mono hsub).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      have hdg : HasDerivAt g (M * (s - x) - (f' s - f' x)) s :=
        (hasDerivAt_quad_sub M x s).sub (hasDerivAt_linear_rem hfs)
      rw [hdg.deriv]
      have hlip := hf.deriv_lip s hs01 x hx
      rw [abs_of_pos (sub_pos.mpr hs.1)] at hlip
      have habs : f' s - f' x ≤ |f' s - f' x| := le_abs_self _
      linarith
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc x y) hg_cont hg_diff hg_nonneg
    have hle := hmono (Set.left_mem_Icc.mpr (le_of_lt hxy))
      (Set.right_mem_Icc.mpr (le_of_lt hxy)) (le_of_lt hxy)
    dsimp [g] at hle
    linarith
  · simp
  · let g : ℝ → ℝ := fun s ↦ (M / 2) * (x - s) ^ 2 - (f s - f x - f' x * (s - x))
    have hsub : Set.Icc y x ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hy.1 hx.2
    have hg_cont : ContinuousOn g (Set.Icc y x) := by
      have hq : ContinuousOn (fun s : ℝ ↦ (M / 2) * (x - s) ^ 2) (Set.Icc y x) :=
        continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)
      have hl : ContinuousOn (fun s : ℝ ↦ f s - f x - f' x * (s - x)) (Set.Icc y x) :=
        ((hf.continuousOn.mono hsub).sub continuousOn_const).sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      exact hq.sub hl
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc y x)) := by
      rw [interior_Icc]
      intro s hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := hsub (Set.Ioo_subset_Icc_self hs)
      have hfs : HasDerivAt f (f' s) s :=
        ((hf.hasDerivWithinAt s hs01).mono hsub).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      have hdg : HasDerivAt g (-M * (x - s) - (f' s - f' x)) s :=
        (hasDerivAt_quad_sub_rev M x s).sub (hasDerivAt_linear_rem hfs)
      exact hdg.differentiableAt.differentiableWithinAt
    have hg_nonpos : ∀ s ∈ interior (Set.Icc y x), deriv g s ≤ 0 := by
      rw [interior_Icc]
      intro s hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := hsub (Set.Ioo_subset_Icc_self hs)
      have hfs : HasDerivAt f (f' s) s :=
        ((hf.hasDerivWithinAt s hs01).mono hsub).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      have hdg : HasDerivAt g (-M * (x - s) - (f' s - f' x)) s :=
        (hasDerivAt_quad_sub_rev M x s).sub (hasDerivAt_linear_rem hfs)
      rw [hdg.deriv]
      have hlip := hf.deriv_lip x hx s hs01
      rw [abs_of_pos (sub_pos.mpr hs.2)] at hlip
      have habs : f' x - f' s ≤ |f' x - f' s| := le_abs_self _
      linarith
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc y x) hg_cont hg_diff hg_nonpos
    have hle := hanti (Set.left_mem_Icc.mpr (le_of_lt hyx))
      (Set.right_mem_Icc.mpr (le_of_lt hyx)) (le_of_lt hyx)
    dsimp [g] at hle
    have hsq : (x - y) ^ 2 = (y - x) ^ 2 := by ring
    linarith

/-- On `[0, x*]`, a convex non-negative function with `f(x*) = 0` is antitone (`f(b) ≤ f(a)` for
`a ≤ b ≤ x*`). -/
theorem IsSmoothConvexCost.antitoneOn_Iic_min {M : ℝ} {f f' : ℝ → ℝ}
    (hf : IsSmoothConvexCost M f f') {xStar a b : ℝ}
    (hxStar : xStar ∈ Set.Icc (0 : ℝ) 1) (hmin : f xStar = 0)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hab : a ≤ b) (hbx : b ≤ xStar) : f b ≤ f a := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · exact le_rfl
  rcases eq_or_lt_of_le hbx with rfl | hbx'
  · rw [hmin]; exact hf.nonneg a ha
  have hax : 0 < xStar - a := by linarith
  let t : ℝ := (xStar - b) / (xStar - a)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hax)
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hax).mpr (by linarith)
    linarith
  have hcomb : t • a + (1 - t) • xStar = b := by
    dsimp [t, smul_eq_mul]
    field_simp [ne_of_gt hax]
    ring
  have hconv := hf.convexOn.2 ha hxStar ht0 ht1 (by linarith)
  rw [hcomb, hmin, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hconv
  have htle : t ≤ 1 := (div_le_one hax).mpr (by linarith)
  nlinarith [hf.nonneg a ha]

/-- On `[x*, 1]`, a convex non-negative function with `f(x*) = 0` is monotone (`f(a) ≤ f(b)` for
`x* ≤ a ≤ b`). -/
theorem IsSmoothConvexCost.monotoneOn_Ici_min {M : ℝ} {f f' : ℝ → ℝ}
    (hf : IsSmoothConvexCost M f f') {xStar a b : ℝ}
    (hxStar : xStar ∈ Set.Icc (0 : ℝ) 1) (hmin : f xStar = 0)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hxa : xStar ≤ a) (hab : a ≤ b) : f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · exact le_rfl
  rcases eq_or_lt_of_le hxa with rfl | hxa'
  · rw [hmin]; exact hf.nonneg b hb
  have hxb : 0 < b - xStar := by linarith
  let t : ℝ := (b - a) / (b - xStar)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hxb)
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hxb).mpr (by linarith)
    linarith
  have hcomb : t • xStar + (1 - t) • b = a := by
    dsimp [t, smul_eq_mul]
    field_simp [ne_of_gt hxb]
    ring
  have hconv := hf.convexOn.2 hxStar hb ht0 ht1 (by linarith)
  rw [hcomb, hmin, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hconv
  have h1tle : 1 - t ≤ 1 := by linarith
  nlinarith [hf.nonneg b hb]

/-! ### `A-OBD` step geometry, feasibility, and potential bounds -/

/-- `aobdStep` solves `L_1(x) = L_2(x)` for every `δ > 0` (when `grad = 0 → fVal = 0`). -/
theorem aobdLine1_eq_line2_aobdStep (fVal grad xPrev δ : ℝ) (hδ : 0 < δ)
    (hzero : grad = 0 → fVal = 0) :
    aobdLine1 fVal grad xPrev (aobdStep fVal grad xPrev δ) =
      aobdLine2 grad xPrev δ (aobdStep fVal grad xPrev δ) := by
  have hden : δ + |grad| ≠ 0 := by linarith [abs_nonneg grad]
  unfold aobdLine1 aobdLine2 aobdStep
  rcases lt_trichotomy grad 0 with hg | rfl | hg
  · have hs1 : Real.sign grad = -1 := Real.sign_of_neg hg
    have hs2 : Real.sign (-grad) = 1 := Real.sign_of_pos (neg_pos.mpr hg)
    rw [abs_of_neg hg] at hden
    rw [hs1, hs2, abs_of_neg hg]
    field_simp [hden]
    ring
  · simp [hzero rfl]
  · have hs1 : Real.sign grad = 1 := Real.sign_of_pos hg
    have hs2 : Real.sign (-grad) = -1 := Real.sign_of_neg (neg_neg_of_pos hg)
    rw [abs_of_pos hg] at hden
    rw [hs1, hs2, abs_of_pos hg]
    field_simp [hden]
    ring

/-- The step size `|aobdStep fVal grad xPrev δ - xPrev|` equals `fVal / (δ + |grad|)` when
`0 ≤ fVal`, `0 < δ`, and `grad ≠ 0`. -/
theorem aobdStep_dist {fVal grad xPrev δ : ℝ} (hf : 0 ≤ fVal) (hδ : 0 < δ) (hg : grad ≠ 0) :
    |aobdStep fVal grad xPrev δ - xPrev| = fVal / (δ + |grad|) := by
  have hden : 0 < δ + |grad| := by linarith [abs_nonneg grad]
  unfold aobdStep
  rcases lt_or_gt_of_ne hg with hneg | hpos
  · rw [Real.sign_of_neg hneg]
    have hval : xPrev - fVal * (-1) / (δ + |grad|) - xPrev = fVal / (δ + |grad|) := by ring
    rw [hval, abs_of_nonneg (div_nonneg hf (le_of_lt hden))]
  · rw [Real.sign_of_pos hpos]
    have hval : xPrev - fVal * 1 / (δ + |grad|) - xPrev = -(fVal / (δ + |grad|)) := by ring
    rw [hval, abs_neg, abs_of_nonneg (div_nonneg hf (le_of_lt hden))]

/-- When `grad = 0`, `aobdStep` stays at `xPrev`. -/
@[simp]
theorem aobdStep_zero_grad (fVal xPrev δ : ℝ) :
    aobdStep fVal 0 xPrev δ = xPrev := by
  simp [aobdStep]

/-- Under `IsSmoothConvexCost`, if `grad` has the same strict sign as `f' xPrev` (or both are zero)
and `|f' xPrev| ≤ δ + |grad|`, then `aobdStep (f xPrev) grad xPrev δ` lies between `xPrev` and
any zero minimizer `xStar ∈ [0, 1]`. -/
theorem aobdStep_between_min {M : ℝ} {f f' : ℝ → ℝ}
    (hf : IsSmoothConvexCost M f f') {xPrev xStar grad δ : ℝ}
    (hxPrev : xPrev ∈ Set.Icc (0 : ℝ) 1) (hxStar : xStar ∈ Set.Icc (0 : ℝ) 1)
    (hmin : f xStar = 0) (hδ : 0 < δ)
    (hsign : (f' xPrev = 0 ∧ grad = 0) ∨
      (f' xPrev < 0 ∧ grad < 0) ∨ (0 < f' xPrev ∧ 0 < grad))
    (hstep_scale : |f' xPrev| ≤ δ + |grad|) :
    (xPrev ≤ aobdStep (f xPrev) grad xPrev δ ∧ aobdStep (f xPrev) grad xPrev δ ≤ xStar) ∨
    (xStar ≤ aobdStep (f xPrev) grad xPrev δ ∧ aobdStep (f xPrev) grad xPrev δ ≤ xPrev) := by
  have hconv := hf.tangent_le hxPrev hxStar
  rw [hmin] at hconv
  have hf_nonneg := hf.nonneg xPrev hxPrev
  have hden : 0 < δ + |grad| := by linarith [abs_nonneg grad]
  rcases hsign with ⟨_, rfl⟩ | ⟨hneg1, hneg2⟩ | ⟨hpos1, hpos2⟩
  · simp only [aobdStep_zero_grad]
    rcases le_total xPrev xStar with h | h
    · exact Or.inl ⟨le_rfl, h⟩
    · exact Or.inr ⟨h, le_rfl⟩
  · left
    unfold aobdStep
    rw [Real.sign_of_neg hneg2]
    have hstep_eq : xPrev - f xPrev * (-1) / (δ + |grad|) = xPrev + f xPrev / (δ + |grad|) := by
      ring
    rw [hstep_eq]
    have hdiv_nonneg : 0 ≤ f xPrev / (δ + |grad|) := div_nonneg hf_nonneg (le_of_lt hden)
    have hslope : f xPrev ≤ (-f' xPrev) * (xStar - xPrev) := by linarith
    have habs1 : |f' xPrev| = -f' xPrev := abs_of_neg hneg1
    have hxx : 0 ≤ xStar - xPrev := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have hdiv : f xPrev / (δ + |grad|) ≤ xStar - xPrev := by
      rw [div_le_iff₀ hden]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  · right
    unfold aobdStep
    rw [Real.sign_of_pos hpos2]
    have hstep_eq : xPrev - f xPrev * 1 / (δ + |grad|) = xPrev - f xPrev / (δ + |grad|) := by
      ring
    rw [hstep_eq]
    have hdiv_nonneg : 0 ≤ f xPrev / (δ + |grad|) := div_nonneg hf_nonneg (le_of_lt hden)
    have hslope : f xPrev ≤ f' xPrev * (xPrev - xStar) := by linarith
    have habs1 : |f' xPrev| = f' xPrev := abs_of_pos hpos1
    have hxx : 0 ≤ xPrev - xStar := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have hdiv : f xPrev / (δ + |grad|) ≤ xPrev - xStar := by
      rw [div_le_iff₀ hden]
      nlinarith
    exact ⟨by linarith, by linarith⟩

/-- In the fresh setting (`grad = f' xPrev`), `aobdStep (f xPrev) (f' xPrev) xPrev δ` lies in
`[0, 1]` whenever `f` satisfies `IsSmoothConvexCost M`, `xPrev ∈ [0, 1]`, and `0 < δ`. -/
theorem aobdStep_fresh_mem_Icc {M : ℝ} {f f' : ℝ → ℝ}
    (hf : IsSmoothConvexCost M f f') {xPrev δ : ℝ}
    (hxPrev : xPrev ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ) :
    aobdStep (f xPrev) (f' xPrev) xPrev δ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨xStar, hxStar, hmin⟩ := hf.exists_min_zero
  have hsign : (f' xPrev = 0 ∧ f' xPrev = 0) ∨
      (f' xPrev < 0 ∧ f' xPrev < 0) ∨ (0 < f' xPrev ∧ 0 < f' xPrev) := by
    rcases lt_trichotomy (f' xPrev) 0 with h | h | h
    · exact Or.inr (Or.inl ⟨h, h⟩)
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr (Or.inr ⟨h, h⟩)
  have hscale : |f' xPrev| ≤ δ + |f' xPrev| := by linarith
  rcases aobdStep_between_min hf hxPrev hxStar hmin hδ hsign hscale with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨le_trans hxPrev.1 h1, le_trans h2 hxStar.2⟩
  · exact ⟨le_trans hxStar.1 h1, le_trans h2 hxPrev.2⟩

/-- Feasibility of `aobdFreshTrajectory` on `[0, 1]` over `1 ≤ t ≤ T` under A1 and `0 < δ`. -/
theorem aobdFreshTrajectory_feasible {M : ℝ} {f f' : ℕ → ℝ → ℝ} {x₀ δ : ℝ} {T : ℕ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hA1 : SatisfiesA1 M f f' T) (hδ : 0 < δ) :
    IsFeasibleTrajectory x₀ T (aobdFreshTrajectory f f' x₀ δ) := by
  refine ⟨rfl, ?_⟩
  suffices h : ∀ t ≤ T, aobdFreshTrajectory f f' x₀ δ t ∈ Set.Icc (0 : ℝ) 1 from
    fun t ht ↦ h t (Finset.mem_Icc.mp ht).2
  intro t
  induction t with
  | zero => intro _; exact hx₀
  | succ k ih =>
    intro hk
    have hkT : k + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    exact aobdStep_fresh_mem_Icc (hA1 (k + 1) hkT) (ih (by omega)) hδ

/-- Time-shift identity between stale and fresh `A-OBD` trajectories (`proof:Theorem-3`):
`x_{t+1}^{stale} = x_t^{fresh}` for all `t : ℕ`. -/
theorem aobdStaleTrajectory_succ_eq_fresh (f : ℕ → ℝ → ℝ) (f' : ℕ → ℝ → ℝ) (x₀ δ : ℝ) :
    ∀ t : ℕ, aobdStaleTrajectory f f' x₀ δ (t + 1) = aobdFreshTrajectory f f' x₀ δ t
  | 0 => rfl
  | t + 1 => by
    simp only [aobdStaleTrajectory, aobdFreshTrajectory]
    rw [aobdStaleTrajectory_succ_eq_fresh f f' x₀ δ t]

/-- Feasibility of `aobdStaleTrajectory` on `[0, 1]` over `1 ≤ t ≤ T` under A1 and `0 < δ`. -/
theorem aobdStaleTrajectory_feasible {M : ℝ} {f f' : ℕ → ℝ → ℝ} {x₀ δ : ℝ} {T : ℕ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hA1 : SatisfiesA1 M f f' T) (hδ : 0 < δ) :
    IsFeasibleTrajectory x₀ T (aobdStaleTrajectory f f' x₀ δ) := by
  refine ⟨rfl, fun t ht ↦ ?_⟩
  rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
  cases t with
  | zero => omega
  | succ k =>
    rw [aobdStaleTrajectory_succ_eq_fresh]
    by_cases hk0 : k = 0
    · subst hk0; exact hx₀
    · exact (aobdFreshTrajectory_feasible hx₀ hA1 hδ).2 k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- General triangle-inequality potential bound (`ineq:delphi_gen`):
`Δϕ_t ≤ γ M_t + γ M_t^{OPT}` for `0 ≤ γ`. -/
theorem deltaPhi_le_add {γ : ℝ} (hγ : 0 ≤ γ) (x xOpt : ℕ → ℝ) (t : ℕ) :
    deltaPhi γ x xOpt t ≤ γ * switchingCost x t + γ * switchingCost xOpt t := by
  unfold deltaPhi potential switchingCost
  have htri : |x t - xOpt t| ≤ |x t - x (t - 1)| + |x (t - 1) - xOpt (t - 1)| +
      |xOpt t - xOpt (t - 1)| := by
    calc |x t - xOpt t|
        = |(x t - x (t - 1)) + (x (t - 1) - xOpt (t - 1)) - (xOpt t - xOpt (t - 1))| := by
          ring_nf
      _ ≤ |(x t - x (t - 1)) + (x (t - 1) - xOpt (t - 1))| + |xOpt t - xOpt (t - 1)| :=
          abs_sub _ _
      _ ≤ |x t - x (t - 1)| + |x (t - 1) - xOpt (t - 1)| + |xOpt t - xOpt (t - 1)| := by
          linarith [abs_add_le (x t - x (t - 1)) (x (t - 1) - xOpt (t - 1))]
  nlinarith

/-- Refined potential bound (`lemma:delphi2`): when `x_t` lies between `x_{t-1}` and the minimizer
`x*_t` of `f_t` and `H_t^{OPT} < H_t`, `x_t` lies between `x_{t-1}` and `x_t^{OPT}`, yielding
`Δϕ_t ≤ γ M_t^{OPT} - γ M_t`. -/
theorem deltaPhi_le_sub_of_lt {M γ : ℝ} {f f' : ℕ → ℝ → ℝ} {x xOpt : ℕ → ℝ} {t : ℕ}
    (hγ : 0 ≤ γ) (hf : IsSmoothConvexCost M (f t) (f' t))
    {xStar : ℝ} (hxStar : xStar ∈ Set.Icc (0 : ℝ) 1) (hmin : f t xStar = 0)
    (hxPrev : x (t - 1) ∈ Set.Icc (0 : ℝ) 1)
    (hxOpt : xOpt t ∈ Set.Icc (0 : ℝ) 1)
    (hbetween : (x (t - 1) ≤ x t ∧ x t ≤ xStar) ∨ (xStar ≤ x t ∧ x t ≤ x (t - 1)))
    (hH : hittingCost f xOpt t < hittingCost f x t) :
    deltaPhi γ x xOpt t ≤ γ * switchingCost xOpt t - γ * switchingCost x t := by
  unfold hittingCost at hH
  have hbetween_opt :
      (x (t - 1) ≤ x t ∧ x t ≤ xOpt t) ∨ (xOpt t ≤ x t ∧ x t ≤ x (t - 1)) := by
    rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1, ?_⟩
      by_contra hlt
      push Not at hlt
      have hxt : x t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hxPrev.1 h1, le_trans h2 hxStar.2⟩
      have hmono := hf.antitoneOn_Iic_min hxStar hmin hxOpt hxt (le_of_lt hlt) h2
      linarith
    · refine Or.inr ⟨?_, h2⟩
      by_contra hlt
      push Not at hlt
      have hxt : x t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hxStar.1 h1, le_trans h2 hxPrev.2⟩
      have hmono := hf.monotoneOn_Ici_min hxStar hmin hxt hxOpt h1 (le_of_lt hlt)
      linarith
  have habs_eq : |x t - xOpt t| - |x (t - 1) - xOpt t| = -|x t - x (t - 1)| := by
    rcases hbetween_opt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
  have htri2 : |x (t - 1) - xOpt t| ≤ |x (t - 1) - xOpt (t - 1)| + |xOpt t - xOpt (t - 1)| := by
    calc |x (t - 1) - xOpt t|
        = |(x (t - 1) - xOpt (t - 1)) - (xOpt t - xOpt (t - 1))| := by ring_nf
      _ ≤ |x (t - 1) - xOpt (t - 1)| + |xOpt t - xOpt (t - 1)| := abs_sub _ _
  unfold deltaPhi potential switchingCost
  nlinarith

/-- Telescoping sum of `deltaPhi` over `t = 1, ..., T` is non-negative when `0 ≤ γ` and
`xOpt 0 = x 0`. -/
theorem sum_deltaPhi_nonneg {γ : ℝ} (hγ : 0 ≤ γ) {x xOpt : ℕ → ℝ}
    (hx0 : xOpt 0 = x 0) (T : ℕ) :
    0 ≤ ∑ t ∈ Finset.Icc 1 T, deltaPhi γ x xOpt t := by
  have htele : ∀ n : ℕ, ∑ t ∈ Finset.Icc 1 n, deltaPhi γ x xOpt t =
      potential γ (x n) (xOpt n) - potential γ (x 0) (xOpt 0) := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsp, Finset.sum_insert (by simp), ihm]
      simp [deltaPhi]
  rw [htele]
  simp [potential, hx0, mul_nonneg hγ (abs_nonneg _)]

end

end Papers.arxiv_2507_04133
