module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Aritra Mitra, Lintao Ye,
   Vijay Gupta, "Power-Constrained Policy Gradient Methods for LQR", arXiv:2507.15806,
   https://arxiv.org/abs/2507.15806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2507_15806.PowerAllocation

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Smooth Polyak–Łojasiewicz Convergence of Power-Allocated Gradient Descent

This module formalizes in Lean with standard axioms the analog encoder-channel-decoder
architecture, the Power-Allocated Gradient Descent (`PAGD`) iteration on $\mathbb{R}^d$, the
channel-noise and objective-regularity predicates, and finite-horizon expected suboptimality
bounds under constant and geometric transmission power schedules.

As noted in Remark 1 of `arXiv:2507.15806`, gradient boundedness $\|\nabla f(x_t)\| \le G$ is
required only along the optimization trajectory to certify the average transmit-power bound, while
the expected suboptimality recursion holds for every gain $G > 0$. Combining global $L$-smoothness,
global $\mu$-PL dominance, and globally bounded gradients on $\mathbb{R}^d$ forces $f$ to be
constant (`eq_of_isSmoothObjective_of_satisfiesPL_of_hasBoundedGradOn_univ`), so proving both
positive-gain / trajectory-bounded theorems and global-domain Problem $\mathcal{P}_1$
specializations ensures exact source correspondence and non-vacuity on quadratic objectives.

## Main declarations

* `Papers.arxiv_2507_15806.pagdEncode`, `Papers.arxiv_2507_15806.pagdDecode`,
  `Papers.arxiv_2507_15806.pagdStep`, `Papers.arxiv_2507_15806.pagdIter`,
  `Papers.arxiv_2507_15806.pagdFinIter`, `Papers.arxiv_2507_15806.pagdTraj`.
* `Papers.arxiv_2507_15806.IsZeroMeanBoundedVarNoise`,
  `Papers.arxiv_2507_15806.IsSmoothObjective`, `Papers.arxiv_2507_15806.SatisfiesPL`,
  `Papers.arxiv_2507_15806.HasBoundedGradOn`, `Papers.arxiv_2507_15806.indepFun_pagdIter_noise`,
  `Papers.arxiv_2507_15806.indepFun_pagdFinIter_noise`.
* `Papers.arxiv_2507_15806.avg_expected_encode_power_le`,
  `Papers.arxiv_2507_15806.constant_power_pagd_suboptimality_le`,
  `Papers.arxiv_2507_15806.prop_constant_power_pagd`,
  `Papers.arxiv_2507_15806.geom_power_pagd_suboptimality_le_sum`,
  `Papers.arxiv_2507_15806.geom_power_pagd_suboptimality_le`,
  `Papers.arxiv_2507_15806.thm_geom_power_pagd`.
* `Papers.arxiv_2507_15806.RademacherSpace`, `Papers.arxiv_2507_15806.rademacherMeasure`,
  `Papers.arxiv_2507_15806.rademacherNoise`, `Papers.arxiv_2507_15806.quadObj`,
  `Papers.arxiv_2507_15806.quadGrad`,
  `Papers.arxiv_2507_15806.exists_nonvacuous_global_pagd_witness`.

## Source correspondence

* `arXiv:2507.15806v1`, Algorithm 1, Eq. (4): `pagdEncode`, `pagdDecode`,
  `pagdDecode_pagdEncode_add`, `pagdStep`, `pagdStep_eq`, `pagdIter`, `pagdFinIter`, `pagdTraj`.
* `arXiv:2507.15806v1`, Assumption 1: `IsZeroMeanBoundedVarNoise`,
  `indepFun_pagdIter_noise`, `indepFun_pagdFinIter_noise`, `rademacherNoise`,
  `isZeroMeanBoundedVarNoise_rademacherNoise`.
* `arXiv:2507.15806v1`, Assumptions 3–5: `IsSmoothObjective`, `SatisfiesPL`, `HasBoundedGradOn`,
  `avg_expected_encode_power_le`,
  `eq_of_isSmoothObjective_of_satisfiesPL_of_hasBoundedGradOn_univ`.
* `arXiv:2507.15806v1`, Section III-A, Proposition 3: `constant_power_pagd_suboptimality_le`,
  `prop_constant_power_pagd`.
* `arXiv:2507.15806v1`, Section III-A, Theorem 4: `pagdFinIter_expected_sub_le`,
  `geom_power_pagd_suboptimality_le_sum`, `geom_power_pagd_suboptimality_le`,
  `geom_power_sum_bound_le`, `thm_geom_power_pagd`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2507_15806

/-! ### Analog Encoder, Noisy Channel, Decoder, and PAGD Rollout -/

/-- Analog transmitter encoding $\mathrm{enc}(g) = (\sigma_t / G) g$ on $\mathbb{R}^d$. -/
noncomputable def pagdEncode (d : ℕ) (σ_t G : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := (σ_t / G) • g
/-- Analog receiver decoding $\mathrm{dec}(y) = (G / \sigma_t) y$ on $\mathbb{R}^d$. -/
noncomputable def pagdDecode (d : ℕ) (σ_t G : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := (G / σ_t) • y
/-- Single iteration $x - \eta\,\mathrm{dec}(\mathrm{enc}(\nabla f(x)) + n_t)$ of `PAGD`. -/
noncomputable def pagdStep (d : ℕ) (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η G σ_t : ℝ) (x n_t : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - η • pagdDecode d σ_t G (pagdEncode d σ_t G (grad x) + n_t)
/-- Infinite-horizon `PAGD` iterate sequence generated by schedule `σ : ℕ → ℝ`, initial point
`x₀`, and additive channel noise sequence `noise : ℕ → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def pagdIter (d : ℕ) (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η G : ℝ) (σ : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (noise : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 => pagdStep d grad η G (σ t) (pagdIter d grad η G σ x₀ noise t) (noise t)
/-- Finite-horizon `PAGD` iterate sequence associated with a horizon-`T` power schedule
`σ : Fin T → ℝ` (extended by zero past `T`), so `pagdFinIter ... T` is the output iterate $x_T$. -/
noncomputable def pagdFinIter (d T : ℕ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η G : ℝ) (σ : Fin T → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (noise : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d) :=
  pagdIter d grad η G (fun t ↦ if h : t < T then σ ⟨t, h⟩ else 0) x₀ noise
/-- Indexed finite-horizon trajectory `Fin (T + 1) → EuclideanSpace ℝ (Fin d)` of `PAGD`. -/
noncomputable def pagdTraj (d T : ℕ) (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η G : ℝ) (σ : Fin T → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (noise : ℕ → EuclideanSpace ℝ (Fin d)) (t : Fin (T + 1)) : EuclideanSpace ℝ (Fin d) :=
  pagdFinIter d T grad η G σ x₀ noise (t : ℕ)

section StepAPI
variable (d : ℕ) (σ_t G : ℝ) (g y : EuclideanSpace ℝ (Fin d))
/-- Unfolding identity for `pagdEncode`. -/
theorem pagdEncode_def : pagdEncode d σ_t G g = (σ_t / G) • g := rfl
/-- Encoding the zero vector yields zero. -/
@[simp, grind =] theorem pagdEncode_zero : pagdEncode d σ_t G 0 = 0 := by simp [pagdEncode]
/-- Encoding at zero transmission amplitude yields zero. -/
@[simp, grind =] theorem pagdEncode_zero_power : pagdEncode d 0 G g = 0 := by simp [pagdEncode]
/-- Coordinatewise evaluation of `pagdEncode`. -/
@[simp, grind =] theorem pagdEncode_apply (i : Fin d) : pagdEncode d σ_t G g i = (σ_t / G) * g i :=
  rfl
/-- Euclidean norm of `pagdEncode`. -/
theorem norm_pagdEncode : ‖pagdEncode d σ_t G g‖ = |σ_t| / |G| * ‖g‖ := by
  rw [pagdEncode_def, norm_smul, Real.norm_eq_abs, abs_div]
/-- Unfolding identity for `pagdDecode`. -/
theorem pagdDecode_def : pagdDecode d σ_t G y = (G / σ_t) • y := rfl
/-- Decoding the zero vector yields zero. -/
@[simp, grind =] theorem pagdDecode_zero : pagdDecode d σ_t G 0 = 0 := by simp [pagdDecode]
/-- Coordinatewise evaluation of `pagdDecode`. -/
@[simp, grind =] theorem pagdDecode_apply (i : Fin d) : pagdDecode d σ_t G y i = (G / σ_t) * y i :=
  rfl
end StepAPI

/-- When $\|g\| \le G$ and $G > 0$, `‖pagdEncode d σ_t G g‖ ^ 2 ≤ σ_t ^ 2`. -/
theorem norm_pagdEncode_sq_le {d : ℕ} (σ_t : ℝ) {G : ℝ} {g : EuclideanSpace ℝ (Fin d)}
    (hG : 0 < G) (hg : ‖g‖ ≤ G) : ‖pagdEncode d σ_t G g‖ ^ 2 ≤ σ_t ^ 2 := by
  have hle : ‖pagdEncode d σ_t G g‖ ≤ |σ_t| := by
    rw [norm_pagdEncode, abs_of_pos hG, div_mul_eq_mul_div, div_le_iff₀ hG]
    exact mul_le_mul_of_nonneg_left hg (abs_nonneg σ_t)
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (sq_abs σ_t)
/-- Exact encode-channel-decode identity: for $\sigma_t \ne 0$ and $G \ne 0$,
$\mathrm{dec}(\mathrm{enc}(g) + n_t) = g + (G / \sigma_t) n_t$. -/
theorem pagdDecode_pagdEncode_add {d : ℕ} {σ_t G : ℝ} (hσ : σ_t ≠ 0) (hG : G ≠ 0)
    (g n_t : EuclideanSpace ℝ (Fin d)) :
    pagdDecode d σ_t G (pagdEncode d σ_t G g + n_t) = g + (G / σ_t) • n_t := by
  rw [pagdDecode_def, pagdEncode_def, smul_add, smul_smul]
  rw [show G / σ_t * (σ_t / G) = 1 by field_simp, one_smul]
/-- Unfolding identity for `pagdStep`. -/
theorem pagdStep_def (d : ℕ) (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η G σ_t : ℝ) (x n_t : EuclideanSpace ℝ (Fin d)) :
    pagdStep d grad η G σ_t x n_t =
      x - η • pagdDecode d σ_t G (pagdEncode d σ_t G (grad x) + n_t) := rfl
/-- At zero step-size $\eta = 0$, `pagdStep` fixes the iterate `x`. -/
@[simp, grind =] theorem pagdStep_zero_stepsize (d : ℕ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G σ_t : ℝ) (x n_t : EuclideanSpace ℝ (Fin d)) : pagdStep d grad 0 G σ_t x n_t = x := by
  simp [pagdStep]
/-- Decoded update rule $x_{t+1} = x_t - \eta (\nabla f(x_t) + \frac{G}{\sigma_t} n_t)$ when
$G \ne 0$ and $\sigma_t \ne 0$. -/
theorem pagdStep_eq {d : ℕ} (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) {G σ_t : ℝ} (hG : G ≠ 0) (hσ : σ_t ≠ 0) (x n_t : EuclideanSpace ℝ (Fin d)) :
    pagdStep d grad η G σ_t x n_t = x - η • (grad x + (G / σ_t) • n_t) := by
  rw [pagdStep_def, pagdDecode_pagdEncode_add hσ hG]
/-- Step-displacement norm bound $\|x_{t+1} - x_t\| \le \eta \|\nabla f(x_t)\| +
\frac{G\eta}{\sigma_t} \|n_t\|$ for $\eta \ge 0$, $G > 0$, and $\sigma_t > 0$. -/
theorem norm_pagdStep_sub_le {d : ℕ} (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {η G σ_t : ℝ} (hη : 0 ≤ η) (hG : 0 < G) (hσ : 0 < σ_t) (x n_t : EuclideanSpace ℝ (Fin d)) :
    ‖pagdStep d grad η G σ_t x n_t - x‖ ≤ η * ‖grad x‖ + (G * η / σ_t) * ‖n_t‖ := by
  rw [pagdStep_eq grad η hG.ne' hσ.ne', sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hη]
  calc η * ‖grad x + (G / σ_t) • n_t‖
      ≤ η * (‖grad x‖ + ‖(G / σ_t) • n_t‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hη
    _ = η * ‖grad x‖ + (G * η / σ_t) * ‖n_t‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hG hσ).le]; ring
/-- Joint Borel measurability of `pagdStep` when `grad` is Borel measurable. -/
theorem measurable_pagdStep_uncurry {d : ℕ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgrad : Measurable grad)
    (η G σ_t : ℝ) : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pagdStep d grad η G σ_t p.1 p.2 := by
  dsimp only [pagdStep, pagdDecode, pagdEncode]; fun_prop

section RolloutEqs
variable (d T : ℕ) (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η G : ℝ)
  (σ_nat : ℕ → ℝ) (σ : Fin T → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
  (noise : ℕ → EuclideanSpace ℝ (Fin d))
/-- Initial condition `pagdIter ... 0 = x₀`. -/
@[simp, grind =] theorem pagdIter_zero : pagdIter d grad η G σ_nat x₀ noise 0 = x₀ := rfl
/-- One-step recursion for `pagdIter`. -/
@[simp, grind =] theorem pagdIter_succ (t : ℕ) : pagdIter d grad η G σ_nat x₀ noise (t + 1) =
    pagdStep d grad η G (σ_nat t) (pagdIter d grad η G σ_nat x₀ noise t) (noise t) := rfl
/-- Unfolding identity for `pagdFinIter`. -/
theorem pagdFinIter_def : pagdFinIter d T grad η G σ x₀ noise =
    pagdIter d grad η G (fun t ↦ if h : t < T then σ ⟨t, h⟩ else 0) x₀ noise := rfl
/-- Initial condition `pagdFinIter ... 0 = x₀`. -/
@[simp, grind =] theorem pagdFinIter_zero : pagdFinIter d T grad η G σ x₀ noise 0 = x₀ := rfl
/-- For `t < T`, `pagdFinIter` advances via `pagdStep` with power coefficient `σ ⟨t, ht⟩`. -/
@[simp, grind =] theorem pagdFinIter_succ_of_lt {t : ℕ} (ht : t < T) :
    pagdFinIter d T grad η G σ x₀ noise (t + 1) =
      pagdStep d grad η G (σ ⟨t, ht⟩) (pagdFinIter d T grad η G σ x₀ noise t) (noise t) := by
  simp [pagdFinIter, ht]
/-- Unfolding identity for `pagdTraj`. -/
theorem pagdTraj_def (t : Fin (T + 1)) :
    pagdTraj d T grad η G σ x₀ noise t = pagdFinIter d T grad η G σ x₀ noise (t : ℕ) := rfl
/-- Initial iterate of `pagdTraj`. -/
@[simp, grind =] theorem pagdTraj_zero : pagdTraj d T grad η G σ x₀ noise 0 = x₀ := rfl
/-- Successor step along `pagdTraj` for `t : Fin T`. -/
@[simp, grind =] theorem pagdTraj_succ (t : Fin T) : pagdTraj d T grad η G σ x₀ noise t.succ =
    pagdStep d grad η G (σ t) (pagdTraj d T grad η G σ x₀ noise t.castSucc) (noise (t : ℕ)) := by
  simp [pagdTraj, Fin.val_succ, Fin.val_castSucc, t.isLt]
/-- Terminal iterate `pagdTraj ... (Fin.last T)` agrees with `pagdFinIter ... T`. -/
@[simp, grind =] theorem pagdTraj_last :
    pagdTraj d T grad η G σ x₀ noise (Fin.last T) = pagdFinIter d T grad η G σ x₀ noise T := rfl
end RolloutEqs

/-! ### Stochastic Channel Noise, Measurability, and Prefix Independence -/

/-- Independent zero-mean channel noise sequence $\{n_t\}_{t \ge 0}$ with second moment
$\mathbb{E}[\|n_t\|^2] = \sigma_N^2$ (`MemLp (noise t) 2 μP` ensures $L^1$/$L^2$ integrability). -/
def IsZeroMeanBoundedVarNoise (d : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) (noise : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (σ_N : ℝ) : Prop :=
  0 ≤ σ_N ∧ iIndepFun noise μP ∧ (∀ t : ℕ, MemLp (noise t) 2 μP) ∧
    (∀ t : ℕ, ∫ ω, noise t ω ∂μP = 0) ∧ ∀ t : ℕ, ∫ ω, ‖noise t ω‖ ^ 2 ∂μP = σ_N ^ 2
/-- Unfolding identity for `IsZeroMeanBoundedVarNoise`. -/
theorem isZeroMeanBoundedVarNoise_def (d : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) (noise : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (σ_N : ℝ) :
    IsZeroMeanBoundedVarNoise d μP noise σ_N =
      (0 ≤ σ_N ∧ iIndepFun noise μP ∧ (∀ t : ℕ, MemLp (noise t) 2 μP) ∧
        (∀ t : ℕ, ∫ ω, noise t ω ∂μP = 0) ∧ ∀ t : ℕ, ∫ ω, ‖noise t ω‖ ^ 2 ∂μP = σ_N ^ 2) := rfl

section NoiseProps
variable {d T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
  {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {noise : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σ_N : ℝ}
/-- Equivalence unfolding `IsZeroMeanBoundedVarNoise`. -/
@[simp, grind =] theorem isZeroMeanBoundedVarNoise_iff :
    IsZeroMeanBoundedVarNoise d μP noise σ_N ↔
      0 ≤ σ_N ∧ iIndepFun noise μP ∧ (∀ t : ℕ, MemLp (noise t) 2 μP) ∧
        (∀ t : ℕ, ∫ ω, noise t ω ∂μP = 0) ∧ ∀ t : ℕ, ∫ ω, ‖noise t ω‖ ^ 2 ∂μP = σ_N ^ 2 := Iff.rfl
/-- Any measure supporting `IsZeroMeanBoundedVarNoise` is a probability measure. -/
theorem IsZeroMeanBoundedVarNoise.isProbabilityMeasure
    (h : IsZeroMeanBoundedVarNoise d μP noise σ_N) : IsProbabilityMeasure μP :=
  h.2.1.isProbabilityMeasure
/-- Almost-everywhere measurability of each noise vector under `IsZeroMeanBoundedVarNoise`. -/
theorem IsZeroMeanBoundedVarNoise.aemeasurable
    (h : IsZeroMeanBoundedVarNoise d μP noise σ_N) (t : ℕ) : AEMeasurable (noise t) μP :=
  (h.2.2.1 t).aestronglyMeasurable.aemeasurable
/-- Bochner integrability of each noise vector under `IsZeroMeanBoundedVarNoise`. -/
theorem IsZeroMeanBoundedVarNoise.integrable
    (h : IsZeroMeanBoundedVarNoise d μP noise σ_N) (t : ℕ) : Integrable (noise t) μP := by
  have := h.isProbabilityMeasure; exact (h.2.2.1 t).integrable one_le_two
/-- Integrability of `ω ↦ ‖noise t ω‖ ^ 2` under `IsZeroMeanBoundedVarNoise`. -/
theorem IsZeroMeanBoundedVarNoise.integrable_norm_sq
    (h : IsZeroMeanBoundedVarNoise d μP noise σ_N) (t : ℕ) :
    Integrable (fun ω ↦ ‖noise t ω‖ ^ 2) μP :=
  (memLp_two_iff_integrable_sq_norm (h.2.2.1 t).aestronglyMeasurable).mp (h.2.2.1 t)

private noncomputable def pagdPrefixMap (d : ℕ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η G : ℝ) (σ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (t : ℕ) → (Finset.range t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ x₀
  | t + 1 => fun w ↦ pagdStep d grad η G (σ t)
      (pagdPrefixMap d grad η G σ x₀ t fun j ↦
        w ⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp j.2))⟩)
      (w ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩)

private lemma pagdPrefixMap_eq_pagdIter (d : ℕ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η G : ℝ) (σ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ns : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    pagdPrefixMap d grad η G σ x₀ t (fun j : Finset.range t ↦ ns j.1) =
      pagdIter d grad η G σ x₀ ns t := by
  induction t with | zero => rfl | succ t ih => simp [pagdPrefixMap, ih]

private lemma measurable_pagdPrefixMap (hgrad : Measurable grad) (η G : ℝ) (σ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : Measurable (pagdPrefixMap d grad η G σ x₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
      have hres : Measurable
          (fun (w : Finset.range (t + 1) → EuclideanSpace ℝ (Fin d)) (j : Finset.range t) ↦
            w ⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp j.2))⟩) :=
        measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have hlast : Measurable fun w : Finset.range (t + 1) → EuclideanSpace ℝ (Fin d) ↦
          w ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩ := measurable_pi_apply _
      exact (measurable_pagdStep_uncurry hgrad η G (σ t)).comp ((ih.comp hres).prodMk hlast)

/-- Almost-everywhere measurability of `pagdIter` at step `t` when `grad` is Borel measurable
and each noise term is a.e.-measurable. -/
theorem aemeasurable_pagdIter (hgrad : Measurable grad) (η G : ℝ) (σ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hnoise : ∀ s, AEMeasurable (noise s) μP) (t : ℕ) :
    AEMeasurable (fun ω ↦ pagdIter d grad η G σ x₀ (fun s ↦ noise s ω) t) μP := by
  induction t with
  | zero => exact aemeasurable_const
  | succ t ih =>
      exact (measurable_pagdStep_uncurry hgrad η G (σ t)).comp_aemeasurable
        (ih.prodMk (hnoise t))
/-- Almost-everywhere measurability of `pagdFinIter` at step `t`. -/
theorem aemeasurable_pagdFinIter (hgrad : Measurable grad) (η G : ℝ) (σ : Fin T → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hnoise : ∀ s, AEMeasurable (noise s) μP) (t : ℕ) :
    AEMeasurable (fun ω ↦ pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) t) μP :=
  aemeasurable_pagdIter hgrad η G _ x₀ hnoise t
/-- Stochastic independence between the time-`t` iterate `pagdIter ... t` and `noise t`. -/
theorem indepFun_pagdIter_noise (hgrad : Measurable grad) (η G : ℝ) (σ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hindep : iIndepFun noise μP)
    (hnoise : ∀ s, AEMeasurable (noise s) μP) (t : ℕ) :
    (fun ω ↦ pagdIter d grad η G σ x₀ (fun s ↦ noise s ω) t) ⟂ᵢ[μP] (noise t) := by
  have hdisj := Finset.disjoint_singleton_right.mpr (Finset.notMem_range_self (n := t))
  have hcomp := (hindep.indepFun_finset₀ (Finset.range t) ({t} : Finset ℕ) hdisj hnoise).comp
    (measurable_pagdPrefixMap hgrad η G σ x₀ t)
    (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ)))
  exact hcomp.congr (Filter.Eventually.of_forall fun ω ↦
    pagdPrefixMap_eq_pagdIter d grad η G σ x₀ (fun s ↦ noise s ω) t)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
/-- Stochastic independence between the time-`t` iterate `pagdFinIter ... t` and `noise t`. -/
theorem indepFun_pagdFinIter_noise (hgrad : Measurable grad) (η G : ℝ) (σ : Fin T → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hindep : iIndepFun noise μP)
    (hnoise : ∀ s, AEMeasurable (noise s) μP) (t : ℕ) :
    (fun ω ↦ pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) t) ⟂ᵢ[μP] (noise t) :=
  indepFun_pagdIter_noise hgrad η G _ x₀ hindep hnoise t
/-- Reusable expectation identity $\mathbb{E}[\langle U, N \rangle] = 0$ for independent
integrable random vectors $U, N$ in $\mathbb{R}^d$ when $\mathbb{E}[N] = 0$. -/
theorem integral_inner_eq_zero_of_indepFun {U N : Ω → EuclideanSpace ℝ (Fin d)}
    (hUN : U ⟂ᵢ[μP] N) (hU : Integrable U μP) (hN : Integrable N μP)
    (hmean : ∫ ω, N ω ∂μP = 0) : ∫ ω, ⟪U ω, N ω⟫ ∂μP = 0 := by
  change ∫ ω, (innerSL ℝ (U ω)) (N ω) ∂μP = 0
  rw [hUN.integral_bilin hU hN (innerSL ℝ), hmean, map_zero]
end NoiseProps

/-! ### Global Smoothness, Polyak–Łojasiewicz, and Bounded-Gradient Predicates -/

/-- Global $L$-smoothness ($L > 0$) of $f : \mathbb{R}^d \to \mathbb{R}$ with gradient `grad`. -/
def IsSmoothObjective (d : ℕ) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < L ∧ (∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧ ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖
/-- Unfolding identity for `IsSmoothObjective`. -/
theorem isSmoothObjective_def (d : ℕ) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsSmoothObjective d L f grad = (0 < L ∧ (∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
      ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖) := rfl
/-- Polyak–Łojasiewicz ($\mu$-PL) gradient-dominance condition $f(x) - f^\star \le
\frac{1}{2\mu}\|\nabla f(x)\|^2$ for all $x \in \mathcal{X}$ with $\mu > 0$. -/
def SatisfiesPL (d : ℕ) (μ f_star : ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < μ ∧ ∀ x ∈ X, f x - f_star ≤ 1 / (2 * μ) * ‖grad x‖ ^ 2
/-- Unfolding identity for `SatisfiesPL`. -/
theorem satisfiesPL_def (d : ℕ) (μ f_star : ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    SatisfiesPL d μ f_star X f grad =
      (0 < μ ∧ ∀ x ∈ X, f x - f_star ≤ 1 / (2 * μ) * ‖grad x‖ ^ 2) := rfl
/-- Uniform gradient norm bound $\|\nabla f(x)\| \le G$ ($G > 0$) over $\mathcal{X}$. -/
def HasBoundedGradOn (d : ℕ) (G : ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < G ∧ ∀ x ∈ X, ‖grad x‖ ≤ G
/-- Unfolding identity for `HasBoundedGradOn`. -/
theorem hasBoundedGradOn_def (d : ℕ) (G : ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasBoundedGradOn d G X grad = (0 < G ∧ ∀ x ∈ X, ‖grad x‖ ≤ G) := rfl

section RegularityProps
variable {d : ℕ} {L μ f_star G : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
  {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
/-- Equivalence unfolding `IsSmoothObjective`. -/
@[simp, grind =] theorem isSmoothObjective_iff : IsSmoothObjective d L f grad ↔
    0 < L ∧ (∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
      ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖ := Iff.rfl
/-- Bridge from `IsSmoothObjective` to `TauCeti.HasLipschitzGrad`. -/
theorem IsSmoothObjective.hasLipschitzGrad (h : IsSmoothObjective d L f grad) :
    TauCeti.HasLipschitzGrad L f grad := ⟨h.1.le, h.2.1, h.2.2⟩
/-- Equivalence between `IsSmoothObjective` and `0 < L ∧ TauCeti.HasLipschitzGrad L f grad`. -/
theorem isSmoothObjective_iff_hasLipschitzGrad :
    IsSmoothObjective d L f grad ↔ 0 < L ∧ TauCeti.HasLipschitzGrad L f grad :=
  ⟨fun h ↦ ⟨h.1, h.hasLipschitzGrad⟩, fun ⟨hL, h⟩ ↦ ⟨hL, h.2.1, h.2.2⟩⟩
/-- Continuity of `f` under `IsSmoothObjective`. -/
theorem IsSmoothObjective.continuous (h : IsSmoothObjective d L f grad) : Continuous f :=
  h.hasLipschitzGrad.continuous
/-- Continuity of `grad` under `IsSmoothObjective`. -/
theorem IsSmoothObjective.continuous_grad (h : IsSmoothObjective d L f grad) : Continuous grad :=
  h.hasLipschitzGrad.continuous_grad
/-- Borel measurability of `grad` under `IsSmoothObjective`. -/
theorem IsSmoothObjective.measurable_grad (h : IsSmoothObjective d L f grad) : Measurable grad :=
  h.continuous_grad.measurable
/-- Quadratic descent upper bound under `IsSmoothObjective`. -/
theorem IsSmoothObjective.descent_le (h : IsSmoothObjective d L f grad)
    (x y : EuclideanSpace ℝ (Fin d)) : f y ≤ f x + ⟪grad x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  h.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq x y
/-- Equivalence unfolding `SatisfiesPL`. -/
@[simp, grind =] theorem satisfiesPL_iff : SatisfiesPL d μ f_star X f grad ↔
    0 < μ ∧ ∀ x ∈ X, f x - f_star ≤ 1 / (2 * μ) * ‖grad x‖ ^ 2 := Iff.rfl
/-- Rearranged gradient-dominance inequality $2\mu(f(x) - f^\star) \le \|\nabla f(x)\|^2$. -/
theorem SatisfiesPL.two_mul_sub_le_norm_sq (h : SatisfiesPL d μ f_star X f grad)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) : 2 * μ * (f x - f_star) ≤ ‖grad x‖ ^ 2 := by
  have h2μ : 0 < 2 * μ := by linarith [h.1]
  have hmul := mul_le_mul_of_nonneg_left (h.2 x hx) h2μ.le
  rwa [← mul_assoc, mul_one_div_cancel h2μ.ne', one_mul] at hmul
/-- Equivalence unfolding `HasBoundedGradOn`. -/
@[simp, grind =] theorem hasBoundedGradOn_iff :
    HasBoundedGradOn d G X grad ↔ 0 < G ∧ ∀ x ∈ X, ‖grad x‖ ≤ G := Iff.rfl
/-- For any non-constant global $L$-smooth $\mu$-PL function with global minimizer `x_star`,
the PL constant satisfies $\mu \le L$. -/
theorem pl_le_smooth_of_ne {x_star x : EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothObjective d L f grad) (hmin : IsMinOn f univ x_star)
    (hPL : SatisfiesPL d μ (f x_star) univ f grad) (hne : f x ≠ f x_star) : μ ≤ L := by
  have hpos : 0 < f x - f x_star := sub_pos.mpr (lt_of_le_of_ne (hmin (mem_univ x)) hne.symm)
  nlinarith [hPL.two_mul_sub_le_norm_sq (mem_univ x),
    hsmooth.hasLipschitzGrad.norm_grad_sq_le_two_mul_sub_of_isMin hmin x]
/-- Any function simultaneously satisfying global $L$-smoothness, global $\mu$-PL dominance at a
global minimizer, and uniformly bounded gradients over $\mathbb{R}^d$ is constant. -/
theorem eq_of_isSmoothObjective_of_satisfiesPL_of_hasBoundedGradOn_univ
    {x_star : EuclideanSpace ℝ (Fin d)} (hsmooth : IsSmoothObjective d L f grad)
    (hmin : IsMinOn f univ x_star) (hPL : SatisfiesPL d μ (f x_star) univ f grad)
    (hbdd : HasBoundedGradOn d G univ grad) (x : EuclideanSpace ℝ (Fin d)) :
    f x = f x_star := by
  have hL : 0 < L := hsmooth.1; have hμ : 0 < μ := hPL.1
  have hub : ∀ y, f y ≤ f x_star + G ^ 2 / (2 * μ) := fun y ↦ by
    have h2 : ‖grad y‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbdd.2 y (mem_univ y)) 2
    have h3 := (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (2 * μ))).trans_eq
      (one_div_mul_eq_div _ _)
    linarith [hPL.2 y (mem_univ y)]
  let M := sSup (range f)
  have hle_M : ∀ y, f y ≤ M := fun y ↦
    le_csSup ⟨f x_star + G ^ 2 / (2 * μ), by rintro _ ⟨z, rfl⟩; exact hub z⟩ ⟨y, rfl⟩
  have hgrad_le_sup : ∀ y, ‖grad y‖ ^ 2 ≤ 2 * L * (M - f y) := fun y ↦ by
    have hstep := hsmooth.hasLipschitzGrad.neg.apply_le_add_inner_add_div_norm_sq y
      (y + (1 / L) • grad y)
    simp only [Pi.neg_apply, add_sub_cancel_left, inner_neg_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hL).le] at hstep
    rw [mul_pow] at hstep
    have htmp : -(1 / L * ‖grad y‖ ^ 2) + L / 2 * ((1 / L) ^ 2 * ‖grad y‖ ^ 2) =
        -(1 / (2 * L)) * ‖grad y‖ ^ 2 := by field_simp; ring
    have hdiv : (1 / (2 * L)) * ‖grad y‖ ^ 2 ≤ M - f y := by linarith [hle_M (y + (1 / L) • grad y)]
    have h2L : 0 < 2 * L := by positivity
    have hmul := mul_le_mul_of_nonneg_left hdiv h2L.le
    rwa [← mul_assoc, mul_one_div_cancel h2L.ne', one_mul] at hmul
  have hM_le : M ≤ (2 * L * M + 2 * μ * f x_star) / (2 * μ + 2 * L) :=
    csSup_le ⟨f x_star, x_star, rfl⟩ (by
      rintro _ ⟨y, rfl⟩; rw [le_div_iff₀ (by positivity)]
      linarith [hPL.two_mul_sub_le_norm_sq (mem_univ y), hgrad_le_sup y])
  rw [le_div_iff₀ (by positivity)] at hM_le
  exact le_antisymm ((hle_M x).trans (by nlinarith)) (hmin (mem_univ x))
end RegularityProps

/-! ### Moment Bounds, Transmitted Power, and Expected Suboptimality Recursions -/

section Convergence
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
  {L μ η G Pavg Pavgcoeff σ_N : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {x_star : EuclideanSpace ℝ (Fin d)} {noise : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
private lemma memLp_grad_comp [IsFiniteMeasure μP] (hsmooth : IsSmoothObjective d L f grad)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μP) : MemLp (fun ω ↦ grad (X ω)) 2 μP := by
  have hlip : LipschitzWith (Real.toNNReal L) (fun x ↦ grad x - grad 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hsmooth.1.le] using hsmooth.2.2 x y
  convert (hlip.comp_memLp (sub_self _) hX).add (memLp_const (grad 0)) using 1; ext ω; simp
private lemma memLp_pagdIter [IsFiniteMeasure μP] (hsmooth : IsSmoothObjective d L f grad)
    (σ : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (hnoise : ∀ s, MemLp (noise s) 2 μP) (t : ℕ) :
    MemLp (fun ω ↦ pagdIter d grad η G σ x₀ (fun s ↦ noise s ω) t) 2 μP := by
  induction t with
  | zero => exact memLp_const x₀
  | succ t ih => exact ih.sub ((((memLp_grad_comp hsmooth ih).const_smul (σ t / G)).add
      (hnoise t)).const_smul (G / σ t) |>.const_smul η)
private lemma integrable_obj_comp [IsFiniteMeasure μP] (hsmooth : IsSmoothObjective d L f grad)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μP) : Integrable (fun ω ↦ f (X ω)) μP := by
  have hX1 : Integrable (fun ω ↦ ‖X ω‖) μP := (hX.integrable one_le_two).norm
  have hX2 := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX
  have hdom : Integrable (fun ω ↦ |f 0| + ‖grad 0‖ * ‖X ω‖ + L / 2 * ‖X ω‖ ^ 2) μP :=
    ((integrable_const |f 0|).add (hX1.const_mul ‖grad 0‖)).add (hX2.const_mul (L / 2))
  refine hdom.mono' (hsmooth.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hs := hsmooth.hasLipschitzGrad.abs_sub_sub_inner_le 0 (X ω); rw [sub_zero] at hs
  have hin := abs_real_inner_le_norm (grad 0) (X ω); rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [abs_le.mp hs, abs_le.mp hin, neg_abs_le (f 0)],
    by linarith [abs_le.mp hs, abs_le.mp hin, le_abs_self (f 0)]⟩
private lemma const_or_pl_le_smooth (hsmooth : IsSmoothObjective d L f grad)
    (hmin : IsMinOn f univ x_star) (hPL : SatisfiesPL d μ (f x_star) univ f grad) :
    (∀ x, f x = f x_star) ∨ μ ≤ L := by
  by_cases h : ∃ x, f x ≠ f x_star
  · obtain ⟨x, hx⟩ := h; exact Or.inr (pl_le_smooth_of_ne hsmooth hmin hPL hx)
  · push Not at h; exact Or.inl h

/-- Average expected transmitted-signal power bound
$\frac{1}{T}\sum_{t=0}^{T-1} \mathbb{E}[\|\mathrm{enc}(\nabla f(x_t))\|^2] \le \bar{\sigma}_p^2$
whenever `σ` satisfies `SatisfiesAvgPower T Pavg σ` and $\|\nabla f(x_t)\| \le G$ holds a.s.
along the `PAGD` trajectory. -/
theorem avg_expected_encode_power_le {T : ℕ} [IsProbabilityMeasure μP] (hgrad : Measurable grad)
    {σ : Fin T → ℝ} (x₀ : EuclideanSpace ℝ (Fin d))
    (hnoise : ∀ s, AEMeasurable (noise s) μP) (hG : 0 < G) (havg : SatisfiesAvgPower T Pavg σ)
    (htraj : ∀ t : Fin T, ∀ᵐ ω ∂μP,
      ‖grad (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) (t : ℕ))‖ ≤ G) :
    (∑ t : Fin T, ∫ ω, ‖pagdEncode d (σ t) G
      (grad (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) (t : ℕ)))‖ ^ 2 ∂μP) /
        (T : ℝ) ≤ Pavg := by
  have hterm : ∀ t : Fin T, ∫ ω, ‖pagdEncode d (σ t) G
      (grad (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) (t : ℕ)))‖ ^ 2 ∂μP ≤ (σ t) ^ 2 :=
    fun t ↦ by
      let phi : EuclideanSpace ℝ (Fin d) → ℝ := fun g ↦ ‖pagdEncode d (σ t) G g‖ ^ 2
      have hphi : Continuous phi := by dsimp only [phi, pagdEncode]; fun_prop
      let encFn : Ω → ℝ := fun ω ↦
        phi (grad (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) (t : ℕ)))
      have haesm := hphi.comp_aestronglyMeasurable (hgrad.comp_aemeasurable
        (aemeasurable_pagdFinIter hgrad η G σ x₀ hnoise (t : ℕ))).aestronglyMeasurable
      have hbd : ∀ᵐ ω ∂μP, encFn ω ≤ (σ t) ^ 2 := by
        filter_upwards [htraj t] with ω hω; exact norm_pagdEncode_sq_le (σ t) hG hω
      have hint : Integrable encFn μP := (integrable_const ((σ t) ^ 2)).mono' haesm
        (by filter_upwards [hbd] with ω hω; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
      exact (integral_mono_ae hint (integrable_const _) hbd).trans_eq (by simp)
  exact (div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ hterm t)
    (Nat.cast_nonneg T)).trans havg

private lemma pagdFinIter_expected_sub_step_le {T : ℕ} {σ : Fin T → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (hsmooth : IsSmoothObjective d L f grad)
    (hPL : SatisfiesPL d μ (f x_star) univ f grad) (hG : 0 < G) (hη0 : 0 < η) (hηL : η ≤ 1 / L)
    (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N) {t : ℕ} (ht : t < T)
    (hσt : 0 < σ ⟨t, ht⟩) :
    ∫ ω, (f (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) (t + 1)) - f x_star) ∂μP ≤
      (1 - μ * η) * ∫ ω, (f (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) t) - f x_star) ∂μP +
        (L * G ^ 2 * η ^ 2 / 2) * (σ_N ^ 2 / (σ ⟨t, ht⟩) ^ 2) := by
  have := hnoise.isProbabilityMeasure
  let X_t : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ pagdFinIter d T grad η G σ x₀ (noise · ω) t
  let X_next : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ pagdFinIter d T grad η G σ x₀ (noise · ω) (t + 1)
  let U : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ grad (X_t ω)
  let N : Ω → EuclideanSpace ℝ (Fin d) := noise t; let c : ℝ := G / σ ⟨t, ht⟩
  have hLp_X : MemLp X_t 2 μP := memLp_pagdIter hsmooth _ x₀ hnoise.2.2.1 t
  have hLp_next : MemLp X_next 2 μP := memLp_pagdIter hsmooth _ x₀ hnoise.2.2.1 (t + 1)
  have hLp_U : MemLp U 2 μP := memLp_grad_comp hsmooth hLp_X
  let t1 : Ω → ℝ := fun ω ↦ f (X_t ω) - f x_star
  let t2 : Ω → ℝ := fun ω ↦ -(η * (1 - L * η / 2) * ‖U ω‖ ^ 2)
  let t3 : Ω → ℝ := fun ω ↦ (-η * c + L * η ^ 2 * c) * ⟪U ω, N ω⟫
  let t4 : Ω → ℝ := fun ω ↦ (L * η ^ 2 * c ^ 2 / 2) * ‖N ω‖ ^ 2
  have hint_Z : Integrable t1 μP := (integrable_obj_comp hsmooth hLp_X).sub (integrable_const _)
  have hint_Znext : Integrable (fun ω ↦ f (X_next ω) - f x_star) μP :=
    (integrable_obj_comp hsmooth hLp_next).sub (integrable_const _)
  have hint_Usq : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μP :=
    (memLp_two_iff_integrable_sq_norm hLp_U.aestronglyMeasurable).mp hLp_U
  have hint_Nsq : Integrable (fun ω ↦ ‖N ω‖ ^ 2) μP := hnoise.integrable_norm_sq t
  have hindep_UN : U ⟂ᵢ[μP] N := (indepFun_pagdFinIter_noise hsmooth.measurable_grad η G σ x₀
    hnoise.2.1 hnoise.aemeasurable t).comp hsmooth.measurable_grad measurable_id
  have hint_U := hLp_U.integrable one_le_two; have hint_N := hnoise.integrable t
  have hint_inner : Integrable (fun ω ↦ ⟪U ω, N ω⟫) μP :=
    hindep_UN.integrable_bilin hint_U hint_N (innerSL ℝ)
  have hmean_inner := integral_inner_eq_zero_of_indepFun hindep_UN hint_U hint_N (hnoise.2.2.2.1 t)
  have ht2 : Integrable t2 μP := (hint_Usq.const_mul (η * (1 - L * η / 2))).neg
  have ht3 : Integrable t3 μP := hint_inner.const_mul (-η * c + L * η ^ 2 * c)
  have ht4 : Integrable t4 μP := hint_Nsq.const_mul (L * η ^ 2 * c ^ 2 / 2)
  have hpt : ∀ ω : Ω, f (X_next ω) - f x_star ≤ (t1 ω + t2 ω) + (t3 ω + t4 ω) := fun ω ↦ by
    have hstep : X_next ω = X_t ω - η • (U ω + c • N ω) := by
      dsimp only [X_next, X_t, U, N, c]
      rw [pagdFinIter_succ_of_lt _ _ _ _ _ _ _ _ ht, pagdStep_eq grad η hG.ne' hσt.ne']
    have hdesc := hsmooth.descent_le (X_t ω) (X_next ω)
    rw [show X_next ω - X_t ω = -(η • (U ω + c • N ω)) by rw [hstep]; abel,
      inner_neg_right, real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg hη0.le, mul_pow,
      norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (div_pos hG hσt).le, mul_pow] at hdesc
    dsimp only [t1, t2, t3, t4]; linarith
  have h12 : Integrable (fun ω ↦ t1 ω + t2 ω) μP := hint_Z.add ht2
  have h34 : Integrable (fun ω ↦ t3 ω + t4 ω) μP := ht3.add ht4
  have hint_ineq : ∫ x, f (X_next x) - f x_star ∂μP ≤ ∫ x, (t1 x + t2 x) + (t3 x + t4 x) ∂μP :=
    integral_mono hint_Znext (h12.add h34) hpt
  rw [integral_add h12 h34, integral_add hint_Z ht2, integral_add ht3 ht4,
    show ∫ ω, t2 ω ∂μP = -(η * (1 - L * η / 2) * ∫ ω, ‖U ω‖ ^ 2 ∂μP) by
      dsimp only [t2]; rw [integral_neg, integral_const_mul],
    show ∫ ω, t3 ω ∂μP = 0 by dsimp only [t3]; rw [integral_const_mul, hmean_inner, mul_zero],
    show ∫ ω, t4 ω ∂μP = (L * G ^ 2 * η ^ 2 / 2) * (σ_N ^ 2 / (σ ⟨t, ht⟩) ^ 2) by
      dsimp only [t4, c]; rw [integral_const_mul, hnoise.2.2.2.2 t]; ring] at hint_ineq
  have hLη : L * η ≤ 1 := (le_div_iff₀' hsmooth.1).mp hηL
  have hUsq_nn : 0 ≤ ∫ ω, ‖U ω‖ ^ 2 ∂μP := integral_nonneg fun _ ↦ sq_nonneg _
  have hpl_int : 2 * μ * ∫ ω, t1 ω ∂μP ≤ ∫ ω, ‖U ω‖ ^ 2 ∂μP := by
    rw [← integral_const_mul]
    exact integral_mono (hint_Z.const_mul _) hint_Usq fun _ ↦
      hPL.two_mul_sub_le_norm_sq (mem_univ _)
  have hdrop : μ * η * ∫ ω, t1 ω ∂μP ≤ η * (1 - L * η / 2) * ∫ ω, ‖U ω‖ ^ 2 ∂μP :=
    (show μ * η * ∫ ω, t1 ω ∂μP = (η / 2) * (2 * μ * ∫ ω, t1 ω ∂μP) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hpl_int (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) hUsq_nn))
  linarith

private lemma pagdFinIter_unroll_le_of_le {T : ℕ} {σ : Fin T → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (hsmooth : IsSmoothObjective d L f grad)
    (hPL : SatisfiesPL d μ (f x_star) univ f grad) (hG : 0 < G) (hη0 : 0 < η) (hηL : η ≤ 1 / L)
    (hμη : μ * η ≤ 1) (hσ : ∀ t : Fin T, 0 < σ t)
    (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N) (k : ℕ) (hk : k ≤ T) :
    ∫ ω, (f (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) k) - f x_star) ∂μP ≤
      (1 - μ * η) ^ k * (f x₀ - f x_star) + (L * G ^ 2 * η ^ 2 / 2) * σ_N ^ 2 *
        ∑ j ∈ Finset.range k,
          (1 - μ * η) ^ (k - 1 - j) / (if hj : j < T then σ ⟨j, hj⟩ else 1) ^ 2 := by
  have := hnoise.isProbabilityMeasure
  induction k with
  | zero => simp
  | succ k ih =>
      have hk_lt : k < T := Nat.lt_of_succ_le hk
      have hstep := pagdFinIter_expected_sub_step_le x₀ hsmooth hPL hG hη0 hηL hnoise hk_lt
        (hσ ⟨k, hk_lt⟩)
      have hmul := mul_le_mul_of_nonneg_left (ih hk_lt.le) (sub_nonneg.mpr hμη)
      have hsum_eq : ∑ j ∈ Finset.range (k + 1),
          (1 - μ * η) ^ (k - j) / (if hj : j < T then σ ⟨j, hj⟩ else 1) ^ 2 =
        (1 - μ * η) * (∑ j ∈ Finset.range k,
          (1 - μ * η) ^ (k - 1 - j) / (if hj : j < T then σ ⟨j, hj⟩ else 1) ^ 2) +
            1 / (σ ⟨k, hk_lt⟩) ^ 2 := by
        rw [Finset.sum_range_succ, Finset.mul_sum]
        have hcongr : ∑ x ∈ Finset.range k,
            (1 - μ * η) ^ (k - x) / (if hj : x < T then σ ⟨x, hj⟩ else 1) ^ 2 =
          ∑ x ∈ Finset.range k, (1 - μ * η) * ((1 - μ * η) ^ (k - 1 - x) /
              (if hj : x < T then σ ⟨x, hj⟩ else 1) ^ 2) :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hx_lt := Finset.mem_range.mp hx
            rw [show k - x = (k - 1 - x) + 1 by omega, pow_succ', mul_div_assoc]
        rw [hcongr, show (1 - μ * η) ^ (k - k) / (if hj : k < T then σ ⟨k, hj⟩ else 1) ^ 2 =
            1 / (σ ⟨k, hk_lt⟩) ^ 2 by simp [hk_lt]]
      simp only [Nat.add_sub_cancel]; rw [hsum_eq, pow_succ']
      have hring : (1 - μ * η) * ((1 - μ * η) ^ k * (f x₀ - f x_star) +
          (L * G ^ 2 * η ^ 2 / 2) * σ_N ^ 2 * ∑ j ∈ Finset.range k,
            (1 - μ * η) ^ (k - 1 - j) / (if hj : j < T then σ ⟨j, hj⟩ else 1) ^ 2) +
          (L * G ^ 2 * η ^ 2 / 2) * (σ_N ^ 2 / (σ ⟨k, hk_lt⟩) ^ 2) =
        (1 - μ * η) * (1 - μ * η) ^ k * (f x₀ - f x_star) +
          (L * G ^ 2 * η ^ 2 / 2) * σ_N ^ 2 * ((1 - μ * η) * ∑ j ∈ Finset.range k,
            (1 - μ * η) ^ (k - 1 - j) / (if hj : j < T then σ ⟨j, hj⟩ else 1) ^ 2 +
              1 / (σ ⟨k, hk_lt⟩) ^ 2) := by ring
      linarith

/-- Unrolled expected suboptimality bound for `PAGD` under an arbitrary positive power schedule
`σ : Fin T → ℝ` when $\eta \in (0, 1 / L]$. -/
theorem pagdFinIter_expected_sub_le {T : ℕ} {σ : Fin T → ℝ}
    (hsmooth : IsSmoothObjective d L f grad) (hmin : IsMinOn f univ x_star)
    (hPL : SatisfiesPL d μ (f x_star) univ f grad) (hG : 0 < G) (hη0 : 0 < η) (hηL : η ≤ 1 / L)
    (hσ : ∀ t : Fin T, 0 < σ t) (x₀ : EuclideanSpace ℝ (Fin d))
    (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N) :
    ∫ ω, (f (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) T) - f x_star) ∂μP ≤
      (1 - μ * η) ^ T * (f x₀ - f x_star) + (L * G ^ 2 * η ^ 2 / 2) * σ_N ^ 2 *
        ∑ t : Fin T, (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))) / (σ t) ^ 2 := by
  rcases const_or_pl_le_smooth hsmooth hmin hPL with hconst | hμL
  · have hL := hsmooth.1; simp only [hconst, sub_self, integral_zero, mul_zero, zero_add]
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg σ_N))
      (Finset.sum_nonneg fun _ _ ↦ div_nonneg (pow_nonneg (contrFactor_nonneg μ η) _) (sq_nonneg _))
  · have hμη : μ * η ≤ 1 := (mul_le_mul_of_nonneg_right hμL hη0.le).trans
      ((mul_le_mul_of_nonneg_left hηL hsmooth.1.le).trans_eq (mul_one_div_cancel hsmooth.1.ne'))
    have hunroll := pagdFinIter_unroll_le_of_le x₀ hsmooth hPL hG hη0 hηL hμη hσ hnoise T le_rfl
    have hsum_eq : ∑ j ∈ Finset.range T,
        (1 - μ * η) ^ (T - 1 - j) / (if hj : j < T then σ ⟨j, hj⟩ else 1) ^ 2 =
      ∑ t : Fin T, (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))) / (σ t) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [show (if hj : (t : ℕ) < T then σ ⟨(t : ℕ), hj⟩ else 1) = σ t by simp [t.isLt],
        pow_mul, contrFactor_sq hμη]
    rwa [hsum_eq] at hunroll

/-! ### Constant Power Allocation Convergence -/

/-- Expected last-iterate suboptimality bound under constant power allocation
$\sigma_t = \bar{\sigma}_p > 0$ for $\eta \in (0, 1 / L)$ and positive gain $G > 0$. -/
theorem constant_power_pagd_suboptimality_le (T : ℕ)
    (hsmooth : IsSmoothObjective d L f grad) (hmin : IsMinOn f univ x_star)
    (hPL : SatisfiesPL d μ (f x_star) univ f grad) (hG : 0 < G) (hη : η ∈ Ioo 0 (1 / L))
    (hP : 0 < Pavgcoeff) (x₀ : EuclideanSpace ℝ (Fin d))
    (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N) :
    ∫ ω, (f (pagdFinIter d T grad η G (fun _ ↦ Pavgcoeff) x₀ (fun s ↦ noise s ω) T) -
        f x_star) ∂μP ≤
      (1 - μ * η) ^ T * (f x₀ - f x_star) + (L * G ^ 2 * η / μ) * (σ_N ^ 2 / Pavgcoeff ^ 2) := by
  have hL := hsmooth.1; have hμ := hPL.1; have hη0 := hη.1
  rcases const_or_pl_le_smooth hsmooth hmin hPL with hconst | hμL
  · simp only [hconst, sub_self, integral_zero, mul_zero, zero_add]; positivity
  · have hμη_lt : μ * η < 1 := (mul_le_mul_of_nonneg_right hμL hη0.le).trans_lt
      ((mul_lt_mul_of_pos_left hη.2 hL).trans_eq (mul_one_div_cancel hL.ne'))
    have hunroll := pagdFinIter_expected_sub_le (T := T) (σ := fun _ ↦ Pavgcoeff)
      hsmooth hmin hPL hG hη0 hη.2.le (fun _ ↦ hP) x₀ hnoise
    have hgeom_le : ∑ t : Fin T, (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))) / Pavgcoeff ^ 2 ≤
        1 / (μ * η * Pavgcoeff ^ 2) := by
      have h1 : ∑ t : Fin T, (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))) =
          ∑ k ∈ Finset.range T, (1 - μ * η) ^ k :=
        (Finset.sum_congr rfl fun t _ ↦ by rw [pow_mul, contrFactor_sq hμη_lt.le]).trans
          ((Fin.sum_univ_eq_sum_range (fun s ↦ (1 - μ * η) ^ (T - 1 - s)) T).trans
            (Finset.sum_range_reflect _ T))
      have hsum_le : ∑ k ∈ Finset.range T, (1 - μ * η) ^ k ≤ 1 / (μ * η) := by
        rw [le_div_iff₀ (mul_pos hμ hη0)]
        linarith [geom_sum_mul_neg (1 - μ * η) T, pow_nonneg (sub_nonneg.mpr hμη_lt.le) T]
      rw [show ∑ t : Fin T, (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))) / Pavgcoeff ^ 2 =
          (∑ k ∈ Finset.range T, (1 - μ * η) ^ k) / Pavgcoeff ^ 2 by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, h1]]
      exact (div_le_div_of_nonneg_right hsum_le (sq_nonneg Pavgcoeff)).trans_eq (div_div _ _ _)
    have hnoise_term : (L * G ^ 2 * η ^ 2 / 2) * σ_N ^ 2 *
          ∑ t : Fin T, (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))) / Pavgcoeff ^ 2 ≤
        (L * G ^ 2 * η / μ) * (σ_N ^ 2 / Pavgcoeff ^ 2) :=
      (mul_le_mul_of_nonneg_left hgeom_le (by positivity)).trans
        ((show (L * G ^ 2 * η ^ 2 / 2) * σ_N ^ 2 * (1 / (μ * η * Pavgcoeff ^ 2)) =
          (1 / 2) * ((L * G ^ 2 * η / μ) * (σ_N ^ 2 / Pavgcoeff ^ 2)) by field_simp).trans_le
          (by linarith [show 0 ≤ (L * G ^ 2 * η / μ) * (σ_N ^ 2 / Pavgcoeff ^ 2) by positivity]))
    linarith

/-- Global-domain specialization of constant-power `PAGD` convergence assuming
`HasBoundedGradOn d G univ grad`. -/
theorem prop_constant_power_pagd (T : ℕ)
    (hsmooth : IsSmoothObjective d L f grad) (hmin : IsMinOn f univ x_star)
    (hPL : SatisfiesPL d μ (f x_star) univ f grad) (hbdd : HasBoundedGradOn d G univ grad)
    (hη : η ∈ Ioo 0 (1 / L)) (hP : 0 < Pavgcoeff)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N) :
    ∫ ω, (f (pagdFinIter d T grad η G (fun _ ↦ Pavgcoeff) x₀ (fun s ↦ noise s ω) T) -
        f x_star) ∂μP ≤
      (1 - μ * η) ^ T * (f x₀ - f x_star) + (L * G ^ 2 * η / μ) * (σ_N ^ 2 / Pavgcoeff ^ 2) :=
  constant_power_pagd_suboptimality_le T hsmooth hmin hPL hbdd.1 hη hP x₀ hnoise

/-! ### Optimal Geometric Power Allocation Convergence -/

/-- Algebraic comparison between the exact geometric-sum noise bound and the horizon-$O(1/T)$
bound when $\mu \eta \le 1$. -/
theorem geom_power_sum_bound_le (T : ℕ)
    (hL : 0 ≤ L) (hμ : 0 < μ) (hη : 0 < η) (hμη : μ * η ≤ 1) (hP : 0 < Pavg) (x₀_gap : ℝ) :
    (1 - μ * η) ^ T * x₀_gap + ((∑ k : Fin T, (contrFactor μ η) ^ (k : ℕ)) ^ 2 / (T : ℝ)) *
        (L * G ^ 2 * η ^ 2 * σ_N ^ 2 / Pavg) ≤
      (1 - μ * η) ^ T * x₀_gap + (4 / (T : ℝ)) * (L * G ^ 2 / μ ^ 2) * (σ_N ^ 2 / Pavg) := by
  have hmul := mul_le_mul_of_nonneg_right (sq_sum_contrFactor_div_le T hμ hη hμη)
    (by positivity : 0 ≤ L * G ^ 2 * η ^ 2 * σ_N ^ 2 / Pavg)
  have heq : (4 / ((T : ℝ) * μ ^ 2 * η ^ 2)) * (L * G ^ 2 * η ^ 2 * σ_N ^ 2 / Pavg) =
      (4 / (T : ℝ)) * (L * G ^ 2 / μ ^ 2) * (σ_N ^ 2 / Pavg) := by
    have hη_ne := hη.ne'; have hμ_ne := hμ.ne'; have hP_ne := hP.ne'
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'; field_simp
  linarith

/-- First expected last-iterate suboptimality inequality under geometric power allocation
`geomPower T Pavg μ η` for $\eta \in (0, 1 / (2L))$ and positive gain $G > 0$. -/
theorem geom_power_pagd_suboptimality_le_sum (T : ℕ) [NeZero T]
    (hsmooth : IsSmoothObjective d L f grad) (hmin : IsMinOn f univ x_star)
    (hPL : SatisfiesPL d μ (f x_star) univ f grad) (hG : 0 < G) (hη : η ∈ Ioo 0 (1 / (2 * L)))
    (hP : 0 < Pavg) (x₀ : EuclideanSpace ℝ (Fin d))
    (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N) :
    ∫ ω, (f (pagdFinIter d T grad η G (geomPower T Pavg μ η) x₀ (fun s ↦ noise s ω) T) -
        f x_star) ∂μP ≤
      (1 - μ * η) ^ T * (f x₀ - f x_star) +
        ((∑ k : Fin T, (contrFactor μ η) ^ (k : ℕ)) ^ 2 / (T : ℝ)) *
          (L * G ^ 2 * η ^ 2 * σ_N ^ 2 / Pavg) := by
  have hL : 0 < L := hsmooth.1
  have hηL : η ≤ 1 / L := hη.2.le.trans (one_div_le_one_div_of_le hL (by linarith))
  rcases const_or_pl_le_smooth hsmooth hmin hPL with hconst | hμL
  · simp only [hconst, sub_self, integral_zero, mul_zero, zero_add]; positivity
  · have hμη_lt : μ * η < 1 := by
      have h1 := (mul_le_mul_of_nonneg_right hμL hη.1.le).trans_lt (mul_lt_mul_of_pos_left hη.2 hL)
      linarith [show L * (1 / (2 * L)) = 1 / 2 by field_simp]
    have hγ := contrFactor_pos hμη_lt
    have hunroll := pagdFinIter_expected_sub_le (T := T) hsmooth hmin hPL hG hη.1 hηL
      (geomPower_pos (T := T) hγ hP) x₀ hnoise
    rw [sum_div_sq_geomPower hγ hP] at hunroll
    have hrw : (L * G ^ 2 * η ^ 2 / 2) * σ_N ^ 2 *
          ((∑ k : Fin T, (contrFactor μ η) ^ (k : ℕ)) ^ 2 / ((T : ℝ) * Pavg)) =
        (1 / 2) * (((∑ k : Fin T, (contrFactor μ η) ^ (k : ℕ)) ^ 2 / (T : ℝ)) *
          (L * G ^ 2 * η ^ 2 * σ_N ^ 2 / Pavg)) := by
      have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos T)).ne'
      have hP_ne := hP.ne'; field_simp
    linarith [show 0 ≤ ((∑ k : Fin T, (contrFactor μ η) ^ (k : ℕ)) ^ 2 / (T : ℝ)) *
        (L * G ^ 2 * η ^ 2 * σ_N ^ 2 / Pavg) by positivity]

/-- Closed-form $O(1 / T)$ expected last-iterate suboptimality bound under geometric power
allocation `geomPower T Pavg μ η` for $\eta \in (0, 1 / (2L))$ and positive gain $G > 0$. -/
theorem geom_power_pagd_suboptimality_le (T : ℕ) [NeZero T]
    (hsmooth : IsSmoothObjective d L f grad) (hmin : IsMinOn f univ x_star)
    (hPL : SatisfiesPL d μ (f x_star) univ f grad) (hG : 0 < G) (hη : η ∈ Ioo 0 (1 / (2 * L)))
    (hP : 0 < Pavg) (x₀ : EuclideanSpace ℝ (Fin d))
    (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N) :
    ∫ ω, (f (pagdFinIter d T grad η G (geomPower T Pavg μ η) x₀ (fun s ↦ noise s ω) T) -
        f x_star) ∂μP ≤
      (1 - μ * η) ^ T * (f x₀ - f x_star) +
        (4 / (T : ℝ)) * (L * G ^ 2 / μ ^ 2) * (σ_N ^ 2 / Pavg) := by
  have hL := hsmooth.1; have hμ := hPL.1
  rcases const_or_pl_le_smooth hsmooth hmin hPL with hconst | hμL
  · simp only [hconst, sub_self, integral_zero, mul_zero, zero_add]; positivity
  · have hμη_le : μ * η ≤ 1 := by
      have h1 := (mul_le_mul_of_nonneg_right hμL hη.1.le).trans
        (mul_le_mul_of_nonneg_left hη.2.le hL.le)
      linarith [show L * (1 / (2 * L)) = 1 / 2 by field_simp]
    exact (geom_power_pagd_suboptimality_le_sum T hsmooth hmin hPL hG hη hP x₀ hnoise).trans
      (geom_power_sum_bound_le T hL.le hμ hη.1 hμη_le hP (f x₀ - f x_star))

/-- Global-domain specialization of geometric-power `PAGD` convergence assuming
`HasBoundedGradOn d G univ grad`. -/
theorem thm_geom_power_pagd (T : ℕ) [NeZero T]
    (hsmooth : IsSmoothObjective d L f grad) (hmin : IsMinOn f univ x_star)
    (hPL : SatisfiesPL d μ (f x_star) univ f grad) (hbdd : HasBoundedGradOn d G univ grad)
    (hη : η ∈ Ioo 0 (1 / (2 * L))) (hP : 0 < Pavg)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N) :
    (∫ ω, (f (pagdFinIter d T grad η G (geomPower T Pavg μ η) x₀
        (fun s ↦ noise s ω) T) - f x_star) ∂μP ≤
      (1 - μ * η) ^ T * (f x₀ - f x_star) +
        ((∑ k : Fin T, (contrFactor μ η) ^ (k : ℕ)) ^ 2 / (T : ℝ)) *
          (L * G ^ 2 * η ^ 2 * σ_N ^ 2 / Pavg)) ∧
    ∫ ω, (f (pagdFinIter d T grad η G (geomPower T Pavg μ η) x₀
        (fun s ↦ noise s ω) T) - f x_star) ∂μP ≤
      (1 - μ * η) ^ T * (f x₀ - f x_star) +
        (4 / (T : ℝ)) * (L * G ^ 2 / μ ^ 2) * (σ_N ^ 2 / Pavg) :=
  ⟨geom_power_pagd_suboptimality_le_sum T hsmooth hmin hPL hbdd.1 hη hP x₀ hnoise,
    geom_power_pagd_suboptimality_le T hsmooth hmin hPL hbdd.1 hη hP x₀ hnoise⟩
end Convergence

/-! ### Reusable Rademacher Noise Process and Multidimensional Quadratic Benchmark -/

/-- Infinite product sample space `ℕ → Bool` for independent symmetric sign flips. -/
abbrev RademacherSpace : Type := ℕ → Bool
/-- Product probability measure of independent fair coin flips on `RademacherSpace`. -/
noncomputable def rademacherMeasure : Measure RademacherSpace :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
/-- `rademacherMeasure` is a probability measure. -/
instance : IsProbabilityMeasure rademacherMeasure := by unfold rademacherMeasure; infer_instance
/-- Symmetric vector Rademacher noise sequence $n_t(\omega) = \pm v_0$ on $\mathbb{R}^d$. -/
def rademacherNoise (d : ℕ) (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : RademacherSpace) : EuclideanSpace ℝ (Fin d) := if ω t then v₀ else -v₀
/-- Unfolding identity for `rademacherNoise`. -/
theorem rademacherNoise_def (d : ℕ) (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : RademacherSpace) : rademacherNoise d v₀ t ω = if ω t then v₀ else -v₀ := rfl
/-- Pointwise constant Euclidean norm `‖rademacherNoise d v₀ t ω‖ = ‖v₀‖` for every `t` and `ω`. -/
@[simp, grind =] theorem norm_rademacherNoise (d : ℕ) (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : RademacherSpace) : ‖rademacherNoise d v₀ t ω‖ = ‖v₀‖ := by
  rw [rademacherNoise_def]; split_ifs <;> simp
/-- Borel measurability of each `rademacherNoise d v₀ t`. -/
theorem measurable_rademacherNoise (d : ℕ) (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable (rademacherNoise d v₀ t) :=
  (measurable_of_countable fun b : Bool ↦ if b then v₀ else -v₀).comp (measurable_pi_apply t)
/-- Exact probability `1 / 2` of a positive flip `ω t = true` under `rademacherMeasure`. -/
theorem rademacherMeasure_eval_true (t : ℕ) :
    rademacherMeasure {ω : RademacherSpace | ω t = true} = ENNReal.ofReal (1 / 2) := by
  let coin := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have hmap : rademacherMeasure.map (fun ω : RademacherSpace ↦ ω t) = coin :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ coin) t
  rw [show {ω : RademacherSpace | ω t = true} = (fun ω : RademacherSpace ↦ ω t) ⁻¹' {true} from rfl,
    ← Measure.map_apply (measurable_pi_apply t) (MeasurableSet.singleton true), hmap]
  simp [coin, ENNReal.coe_nnreal_eq]
/-- For every vector $v_0 \in \mathbb{R}^d$, `rademacherNoise d v₀` satisfies
`IsZeroMeanBoundedVarNoise` with standard deviation $\sigma_N = \|v_0\|$. -/
theorem isZeroMeanBoundedVarNoise_rademacherNoise (d : ℕ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    IsZeroMeanBoundedVarNoise d rademacherMeasure (rademacherNoise d v₀) ‖v₀‖ := by
  let coin := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let stepFn : Bool → EuclideanSpace ℝ (Fin d) := fun b ↦ if b then v₀ else -v₀
  refine ⟨norm_nonneg v₀,
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ stepFn) (fun _ ↦ measurable_of_countable _),
    fun t ↦ MemLp.of_bound (measurable_rademacherNoise d v₀ t).aestronglyMeasurable ‖v₀‖
      (Filter.Eventually.of_forall fun ω ↦ (norm_rademacherNoise d v₀ t ω).le),
    fun t ↦ ?_, fun _ ↦ by simp⟩
  have hmap : rademacherMeasure.map (fun ω : RademacherSpace ↦ ω t) = coin :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ coin) t
  have hint : ∫ ω, rademacherNoise d v₀ t ω ∂rademacherMeasure =
      ∫ b, stepFn b ∂(rademacherMeasure.map (fun ω : RademacherSpace ↦ ω t)) := by
    rw [integral_map (measurable_pi_apply t).aemeasurable
      (measurable_of_countable stepFn).aestronglyMeasurable]; rfl
  rw [hint, hmap, integral_bernoulliMeasure]
  change (1 / 2 : ℝ) • v₀ + (1 - (1 / 2 : ℝ)) • (-v₀) = 0; norm_num [smul_neg, sub_self]

/-- Canonical strongly convex quadratic objective $f(x) = \frac{1}{2}\|x\|^2$ on $\mathbb{R}^d$. -/
noncomputable def quadObj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / 2) * ‖x‖ ^ 2
/-- Gradient map $\nabla f(x) = x$ of `quadObj`. -/
def quadGrad (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := x
/-- `quadObj d` is globally $1$-smooth with gradient `quadGrad d`. -/
theorem isSmoothObjective_quadObj (d : ℕ) : IsSmoothObjective d 1 (quadObj d) (quadGrad d) := by
  rw [isSmoothObjective_iff_hasLipschitzGrad]; refine ⟨zero_lt_one, ?_⟩
  have h := TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin d))
  rwa [show (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2) = quadObj d by
    ext x; unfold quadObj; ring] at h
/-- The origin `0` is the global minimizer of `quadObj d`. -/
theorem isMinOn_quadObj_zero (d : ℕ) : IsMinOn (quadObj d) univ 0 := by
  rw [isMinOn_iff]; intro x _
  simp only [quadObj, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero]; positivity
/-- `quadObj d` satisfies the global $1$-PL condition with $f(0) = 0$. -/
theorem satisfiesPL_quadObj (d : ℕ) :
    SatisfiesPL d 1 (quadObj d 0) univ (quadObj d) (quadGrad d) :=
  ⟨zero_lt_one, fun x _ ↦ by simp [quadObj, quadGrad]⟩

/-- Concrete non-vacuity witness on $\mathbb{R}^2$ over horizon $T = 2$ with non-zero Rademacher
channel noise ($\sigma_N = 1 / 4 > 0$) and $x_0 = e_0$, inhabiting `IsSmoothObjective`,
`SatisfiesPL`, `IsZeroMeanBoundedVarNoise`, trajectory-wise gradient boundedness, average
transmitted power $\le 1$, and geometric-power `PAGD` convergence. -/
theorem exists_nonvacuous_global_pagd_witness :
    let v₀ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (1 : Fin 2) (1 / 4 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
    let σ := geomPower 2 1 1 (1 / 4); let G : ℝ := 4
    0 < ‖v₀‖ ∧ quadObj 2 x₀ ≠ quadObj 2 0 ∧
      IsSmoothObjective 2 1 (quadObj 2) (quadGrad 2) ∧
      SatisfiesPL 2 1 (quadObj 2 0) univ (quadObj 2) (quadGrad 2) ∧
      IsZeroMeanBoundedVarNoise 2 rademacherMeasure (rademacherNoise 2 v₀) ‖v₀‖ ∧
      (∀ t : Fin 2, ∀ᵐ ω ∂rademacherMeasure, ‖quadGrad 2 (pagdFinIter 2 2 (quadGrad 2) (1 / 4) G σ
        x₀ (fun s ↦ rademacherNoise 2 v₀ s ω) (t : ℕ))‖ ≤ G) ∧
      ((∑ t : Fin 2, ∫ ω, ‖pagdEncode 2 (σ t) G (quadGrad 2 (pagdFinIter 2 2 (quadGrad 2) (1 / 4) G
        σ x₀ (fun s ↦ rademacherNoise 2 v₀ s ω) (t : ℕ)))‖ ^ 2 ∂rademacherMeasure) / (2 : ℝ) ≤ 1) ∧
      ∫ ω, (quadObj 2 (pagdFinIter 2 2 (quadGrad 2) (1 / 4) G σ x₀
          (fun s ↦ rademacherNoise 2 v₀ s ω) 2) - quadObj 2 0) ∂rademacherMeasure ≤
        (1 - 1 * (1 / 4 : ℝ)) ^ 2 * (quadObj 2 x₀ - quadObj 2 0) +
          (4 / (2 : ℝ)) * (1 * G ^ 2 / 1 ^ 2) * (‖v₀‖ ^ 2 / 1) := by
  intro v₀ x₀ σ G
  have hv₀ : ‖v₀‖ = 1 / 4 := by simp [v₀, PiLp.norm_single]
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀, PiLp.norm_single]
  have hγ_pos : 0 < contrFactor 1 (1 / 4) := contrFactor_pos (by norm_num)
  have hσ0_pos : 0 < σ 0 := geomPower_pos (T := 2) hγ_pos zero_lt_one 0
  have hσ0_sq : 3 / 7 ≤ (σ 0) ^ 2 := by
    have hsq : (σ 0) ^ 2 = geomPowerSq 2 1 1 (1 / 4) 0 :=
      Real.sq_sqrt (geomPowerSq_pos (T := 2) hγ_pos zero_lt_one 0).le
    rw [hsq, geomPowerSq_def]
    have hsum : ∑ k : Fin 2, (contrFactor 1 (1 / 4)) ^ (k : ℕ) = 1 + contrFactor 1 (1 / 4) := by
      rw [Fin.sum_univ_two]; simp
    change 3 / 7 ≤ ((contrFactor 1 (1 / 4)) ^ 1 /
        ∑ k : Fin 2, (contrFactor 1 (1 / 4)) ^ (k : ℕ)) * ((2 : ℝ) * 1)
    rw [pow_one, hsum]
    have hγ_ge : (3 / 4 : ℝ) ≤ contrFactor 1 (1 / 4) := by
      rw [contrFactor_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
  have hσ0_ge : (1 / 2 : ℝ) ≤ σ 0 := by nlinarith
  have htraj : ∀ t : Fin 2, ∀ᵐ ω ∂rademacherMeasure, ‖quadGrad 2 (pagdFinIter 2 2 (quadGrad 2)
      (1 / 4) G σ x₀ (fun s ↦ rademacherNoise 2 v₀ s ω) (t : ℕ))‖ ≤ G := fun t ↦
    Filter.Eventually.of_forall fun ω ↦ by
      fin_cases t
      · simp [quadGrad, hx₀, G]
      · change ‖pagdFinIter 2 2 (quadGrad 2) (1 / 4) G σ x₀
            (fun s ↦ rademacherNoise 2 v₀ s ω) (0 + 1)‖ ≤ G
        rw [pagdFinIter_succ_of_lt _ _ _ _ _ _ _ _ (by norm_num : 0 < 2), pagdFinIter_zero,
          show (⟨0, by norm_num⟩ : Fin 2) = 0 from rfl]
        have hdisp := norm_pagdStep_sub_le (quadGrad 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (0 : ℝ) < G) hσ0_pos x₀ (rademacherNoise 2 v₀ 0 ω)
        have htri := norm_le_insert' (pagdStep 2 (quadGrad 2) (1 / 4) G (σ 0) x₀
          (rademacherNoise 2 v₀ 0 ω)) x₀
        rw [quadGrad, hx₀, norm_rademacherNoise, hv₀] at hdisp
        have hdiv : G * (1 / 4) / σ 0 ≤ 2 := by rw [div_le_iff₀ hσ0_pos]; dsimp only [G]; linarith
        rw [hx₀] at htri; dsimp only [G] at htri hdisp ⊢; linarith
  have hnoise := isZeroMeanBoundedVarNoise_rademacherNoise 2 v₀
  have hpwr := avg_expected_encode_power_le (isSmoothObjective_quadObj 2).measurable_grad x₀
    hnoise.aemeasurable (by norm_num : (0 : ℝ) < G)
    (geomPower_satisfiesAvgPower (T := 2) hγ_pos zero_lt_one.le) htraj
  have hη : (1 / 4 : ℝ) ∈ Ioo 0 (1 / (2 * (1 : ℝ))) := ⟨by norm_num, by norm_num⟩
  have hsub := geom_power_pagd_suboptimality_le 2 (isSmoothObjective_quadObj 2)
    (isMinOn_quadObj_zero 2) (satisfiesPL_quadObj 2) (by norm_num : (0 : ℝ) < G) hη
    zero_lt_one x₀ hnoise
  exact ⟨by rw [hv₀]; norm_num, by simp [quadObj, hx₀], isSmoothObjective_quadObj 2,
    satisfiesPL_quadObj 2, hnoise, htraj, hpwr, hsub⟩

end Papers.arxiv_2507_15806
